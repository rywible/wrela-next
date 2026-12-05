//! GPU timestamp queries, timing spans, gap analysis, frame counters, and display pacing.

use super::*;

/// Timestamp queries the timer starts with (two per timed pass).
pub(super) const TIMESTAMP_QUERIES: u32 = 512;
/// The most the timer grows to: 2,048 timed passes between two readings (32 KB of samples, the
/// least a Metal counter sample buffer is held to).
pub(super) const TIMESTAMP_QUERIES_MOST: u32 = 4096;

/// One pipeline's GPU tally counters read back for a completed frame (for `wrela-sim` and
/// `wrela-host --serve` per-slot race-free telemetry).
#[derive(Clone, Debug)]
pub struct TallyRow {
    pub pipeline: String,
    pub work: u64,
    pub invocations: u64,
    pub stream: u64,
    pub mem_bytes: u64,
    pub tex_ops: u64,
    pub atomic_ops: u64,
    pub lines_64: u64,
    pub lines_128: u64,
    pub tex_lines: u64,
    pub transient_render: bool,
}

/// One timed piece of GPU work, from timestamp queries.
#[derive(Clone, Debug, PartialEq)]
pub struct GpuTiming {
    /// Index of the frame in the run.
    pub frame: usize,
    /// The name the program gave it (`std::gpu::label`), else the dispatch's pipeline name, or
    /// `screen pass` or `pass`.
    pub label: String,
    /// Its duration, `end - start`.
    pub nanos: f64,
    /// When it started and ended on the GPU's clock, in nanoseconds from an origin of its own:
    /// a frame's span is its first start to its last end.
    pub start: f64,
    pub end: f64,
    /// Which submission it ran in, counted from 0 over the run (the serial mode submits each
    /// pass alone).
    pub submission: usize,
}

/// Each frame's span in `timings` (ms): from its first timed piece's start to its last's end,
/// by frame, for the frames that have any.
pub fn frame_spans(timings: &[GpuTiming]) -> Vec<(usize, f64)> {
    let mut spans: std::collections::BTreeMap<usize, (f64, f64)> = Default::default();
    for t in timings {
        let e = spans.entry(t.frame).or_insert((t.start, t.end));
        e.0 = e.0.min(t.start);
        e.1 = e.1.max(t.end);
    }
    spans.into_iter().map(|(k, (a, b))| (k, (b - a) / 1e6)).collect()
}

/// A gap in a frame's timed work: its length (ms) and the labels of the pieces that end before
/// it and begin after it.
pub type Gap = (f64, String, String);

/// Each frame's idle time inside its span (ms: the span less the union of its timed pieces), and
/// its longest gaps, longest first ([`GAPS_SAID`] at most). What a span holds besides work: the
/// GPU waiting on the CPU between submissions.
pub fn frame_gaps(timings: &[GpuTiming]) -> Vec<(usize, f64, Vec<Gap>)> {
    let mut by: std::collections::BTreeMap<usize, Vec<&GpuTiming>> = Default::default();
    for t in timings {
        by.entry(t.frame).or_default().push(t);
    }
    let mut out = Vec::new();
    for (frame, mut ts) in by {
        ts.sort_by(|a, b| a.start.total_cmp(&b.start));
        let mut end = ts[0].end;
        let mut end_label = ts[0].label.clone();
        let mut idle = 0.0;
        let mut gaps: Vec<Gap> = Vec::new();
        for t in &ts[1..] {
            if t.start > end {
                let g = t.start - end;
                idle += g;
                gaps.push((g / 1e6, end_label.clone(), t.label.clone()));
            }
            if t.end > end {
                end = t.end;
                end_label = t.label.clone();
            }
        }
        gaps.sort_by(|a, b| b.0.total_cmp(&a.0));
        gaps.truncate(GAPS_SAID);
        out.push((frame, idle / 1e6, gaps));
    }
    out
}

/// How many of a frame's longest gaps `frame_gaps` says.
pub const GAPS_SAID: usize = 5;

pub(super) struct Timer {
    pub(super) queries: wrela_gpu::QuerySet,
    /// How many queries `queries` holds.
    pub(super) capacity: u32,
    /// Reused after each collection has finished reading its result.
    pub(super) resolved: wrela_gpu::Buffer,
    pub(super) readback: wrela_gpu::Buffer,
    /// What each pair of queries in this submission times.
    pub(super) pending: Vec<Timed>,
    pub(super) results: Vec<GpuTiming>,
    /// Whether every timing is kept for [`Gpu::take_timings`] (a run timed from its start): a
    /// timer the program started (`std::gpu::timed`) keeps only what answers its asks.
    pub(super) keep: bool,
    /// The passes and dispatches timed so far: where an ask starts ([`Ask::from`]).
    pub(super) noted: u64,
    /// Each pass and dispatch submitted and waited for alone, so none overlaps another: each
    /// one's own time (the serial mode).
    pub(super) serial: bool,
    /// The submissions timed so far.
    pub(super) submissions: usize,
}

/// A pass or dispatch timed in this submission, the frame and the call it's in, and its place
/// among those timed ([`Timer::noted`] before it).
pub(super) struct Timed {
    pub(super) frame: usize,
    pub(super) call: usize,
    pub(super) label: String,
    pub(super) at: u64,
}

/// A program's settled read (`std::gpu::read_settled`): its copy, made after the work recorded
/// before it, and the submission it is in, once submitted.
pub(super) struct Settling {
    pub(super) request: u32,
    pub(super) staging: wrela_gpu::Buffer,
    pub(super) size: u64,
    pub(super) done_at: Option<wrela_gpu::SubmissionIndex>,
    /// The device it was copied on was lost.
    pub(super) lost: bool,
    /// The frame it was asked in.
    pub(super) frame: usize,
}

/// A program's ask for a label's time (`std::gpu::timed`).
pub(super) struct Ask {
    pub(super) request: u32,
    pub(super) label: String,
    /// The passes and dispatches timed before it ([`Timer::noted`]): it times only its label's
    /// after it, in the order the program recorded them.
    pub(super) from: u64,
    /// Its answer, once some of that work is read back: the first call that ran some, and the
    /// first start and the last end of its work in that call (nanoseconds, the device's clock).
    /// Passes and dispatches of one submission overlap on the GPU (on Apple GPUs a pass's start
    /// is near its submission's), so their spans can't be summed: the work took from the first
    /// one's start to the last one's end.
    pub(super) time: Option<(usize, f64, f64)>,
}

/// What the executor did below the recorded stream, since its counters were last taken: the
/// physical half of a frame's draw count (G-draws), as the browser's `counters.json` has it. A
/// multi-draw is one `draw_calls` and its `count` `draws`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    pub compute_passes: u64,
    pub render_passes: u64,
    pub dispatches: u64,
    pub draws: u64,
    pub draw_calls: u64,
    pub write_buffers: u64,
    pub write_buffer_bytes: u64,
    pub write_textures: u64,
    pub bind_groups: u64,
    pub pipelines: u64,
}

impl Counters {
    pub(super) fn add(&mut self, o: &Counters) {
        self.compute_passes += o.compute_passes;
        self.render_passes += o.render_passes;
        self.dispatches += o.dispatches;
        self.draws += o.draws;
        self.draw_calls += o.draw_calls;
        self.write_buffers += o.write_buffers;
        self.write_buffer_bytes += o.write_buffer_bytes;
        self.write_textures += o.write_textures;
        self.bind_groups += o.bind_groups;
        self.pipelines += o.pipelines;
    }

    /// Its fields by name, in order: what reports and tests list.
    pub fn fields(&self) -> [(&'static str, u64); 10] {
        [
            ("compute_passes", self.compute_passes),
            ("render_passes", self.render_passes),
            ("dispatches", self.dispatches),
            ("draws", self.draws),
            ("draw_calls", self.draw_calls),
            ("write_buffers", self.write_buffers),
            ("write_buffer_bytes", self.write_buffer_bytes),
            ("write_textures", self.write_textures),
            ("bind_groups", self.bind_groups),
            ("pipelines", self.pipelines),
        ]
    }
}

/// The display's guard. A run whose frames the GPU can't keep up with starves the display: on
/// 2026-11-13 and 2026-11-15 dispatches that ran for seconds, queued one behind another, made the
/// GPU restart and WindowServer's watchdog end every app on the machine (docs/dead-ends.md, "The
/// toolchain and the GPU"). So a run never has more than [`Behind::MOST`] frames' work
/// outstanding (it waits for the oldest), and it stops when a frame's work is still not done
/// [`Behind::limit`] after it was submitted. Neither changes a run the GPU keeps up with.
pub(super) struct Behind {
    /// The frames submitted and not yet seen done, oldest first: which, the submission that
    /// ends it, and when.
    pub(super) waiting: std::collections::VecDeque<(u64, wrela_gpu::SubmissionIndex, std::time::Instant)>,
    /// How many frames were submitted.
    pub(super) count: u64,
    /// The longest a frame's work may be outstanding: `WRELA_GPU_BEHIND` seconds, else 1.5;
    /// `None` (0) for no limit.
    pub(super) limit: Option<std::time::Duration>,
}

impl Behind {
    /// The most frames' work outstanding before a run waits for the oldest.
    const MOST: usize = 3;

    pub(super) fn new() -> Self {
        let seconds = std::env::var("WRELA_GPU_BEHIND")
            .ok()
            .and_then(|v| v.trim().parse::<f64>().ok())
            .unwrap_or(1.5);
        Self {
            waiting: std::collections::VecDeque::new(),
            count: 0,
            limit: (seconds > 0.0).then(|| std::time::Duration::from_secs_f64(seconds)),
        }
    }

    /// A frame's work was submitted to `device`: its last submission is the device's latest.
    pub(super) fn submitted(&mut self, device: &wrela_gpu::Device) {
        if self.limit.is_none() {
            return;
        }
        self.count += 1;
        self.waiting.push_back((self.count, device.submitted(), std::time::Instant::now()));
    }

    /// Waits while more than [`Self::MOST`] frames are outstanding, and fails when the oldest
    /// has been outstanding longer than the limit.
    pub(super) fn check(&mut self, device: &wrela_gpu::Device) -> Result<()> {
        let Some(limit) = self.limit else { return Ok(()) };
        loop {
            let done = device.completed();
            while self.waiting.front().is_some_and(|(_, s, _)| *s <= done) {
                self.waiting.pop_front();
            }
            let Some((frame, _, at)) = self.waiting.front().copied() else { return Ok(()) };
            let age = at.elapsed();
            if age > limit {
                return Err(Error::Gpu(format!(
                    "the GPU fell behind: frame {} of this run isn't done {:.1} s after it was \
                     submitted (the limit is {:.1} s, WRELA_GPU_BEHIND). The run stops here, \
                     before it starves the display. A dispatch or a pass is too heavy: cut it \
                     into parts spread over frames, or make it smaller",
                    frame - 1,
                    age.as_secs_f64(),
                    limit.as_secs_f64(),
                )));
            }
            if self.waiting.len() <= Self::MOST {
                return Ok(());
            }
            crate::cpu_time::blocked(|| std::thread::sleep(std::time::Duration::from_micros(200)));
        }
    }
}

/// How many pieces measured alone the guard's timestamps ring holds (each a pair of queries): a
/// slot is read once its submission is done, and given to no other piece before
/// (`Gpu::stamp_held`).
pub(super) const STAMP_RING: u32 = 256;

/// The guard's timestamps of pieces measured alone: a ring of [`STAMP_RING`] query pairs, and
/// the buffers one pair is resolved into and read back through.
pub(super) struct Stamps {
    pub(super) queries: wrela_gpu::QuerySet,
    pub(super) resolved: wrela_gpu::Buffer,
    pub(super) readback: wrela_gpu::Buffer,
}

impl Timer {
    pub(super) fn new(device: &wrela_gpu::Device, serial: bool, keep: bool) -> Timer {
        let (resolved, readback) = query_buffers(device, TIMESTAMP_QUERIES);
        Timer {
            serial,
            keep,
            noted: 0,
            queries: device
                .create_query_set(TIMESTAMP_QUERIES)
                .expect("a device with timestamp queries makes a query set"),
            capacity: TIMESTAMP_QUERIES,
            resolved,
            readback,
            pending: Vec::new(),
            results: Vec::new(),
            submissions: 0,
        }
    }

    /// Twice the queries, up to `TIMESTAMP_QUERIES_MOST`, once every query is read (`pending`
    /// empty); as it was where the device makes no larger set.
    pub(super) fn grow(&mut self, device: &wrela_gpu::Device) {
        let want = (self.capacity * 2).min(TIMESTAMP_QUERIES_MOST);
        if want <= self.capacity || !self.pending.is_empty() {
            return;
        }
        if let Ok(queries) = device.create_query_set(want) {
            (self.resolved, self.readback) = query_buffers(device, want);
            self.queries = queries;
            self.capacity = want;
        }
    }

    /// Notes a pass or dispatch about to be timed, if it is, and returns the first of its two
    /// query indices: a timed run times every one; a program's asks (`asked`, `ask_time`) only
    /// their labels'. [`Gpu::reserve_timestamps`] must have made room.
    pub(super) fn next_if(&mut self, asked: &[Ask], frame: usize, call: usize, label: &str) -> Option<u32> {
        if !self.keep && !asked.iter().any(|a| a.label == label) {
            return None;
        }
        self.pending.push(Timed { frame, call, label: label.to_string(), at: self.noted });
        self.noted += 1;
        Some((self.pending.len() as u32 - 1) * 2)
    }

    /// Reads back the timestamps of the submissions made since the last call, adding each to
    /// the answers of the asks before it. The span mode calls it at every flush, so it measures
    /// GPU durations, not throughput; the serial mode, which waits after each pass anyway, once
    /// a frame.
    pub(super) fn collect(&mut self, device: &wrela_gpu::Device, asked: &mut [Ask]) -> Result<()> {
        let times = read_timestamp_spans(
            device,
            &self.queries,
            &self.resolved,
            &self.readback,
            self.pending.len() as u32,
        )?;
        for (timed, (start, end)) in self.pending.drain(..).zip(times) {
            let Timed { frame, call, label, at } = timed;
            let submission = self.submissions;
            let nanos = end - start;
            for ask in asked.iter_mut().filter(|a| a.label == label && a.from <= at) {
                match &mut ask.time {
                    None => ask.time = Some((call, start, end)),
                    Some((c, s, e)) if *c == call => {
                        *s = s.min(start);
                        *e = e.max(end);
                    }
                    Some(_) => {}
                }
            }
            if self.keep {
                self.results.push(GpuTiming { frame, label, nanos, start, end, submission });
            }
            if self.serial {
                self.submissions += 1;
            }
        }
        if !self.serial {
            self.submissions += 1;
        }
        Ok(())
    }
}

/// The starts and ends of `passes` timed passes, in nanoseconds on the GPU's clock (an end before
/// its start, as a clock that wrapped, is taken as the start). Pass `i` wrote queries `2i`
/// (start) and `2i + 1` (end) of `queries`, in a submission already made. Waits for the GPU.
///
/// The queries are resolved in a later submission, after the timed one completes: on Apple GPUs
/// a resolve in the same command buffer as the passes it times can read the previous
/// submission's values.
pub(super) fn read_timestamp_spans(
    device: &wrela_gpu::Device,
    queries: &wrela_gpu::QuerySet,
    resolved: &wrela_gpu::Buffer,
    readback: &wrela_gpu::Buffer,
    passes: u32,
) -> Result<Vec<(f64, f64)>> {
    let ticks = resolve(device, queries, resolved, readback, 0, passes * 2)?;
    let period = f64::from(device.timestamp_period());
    Ok(ticks
        .chunks_exact(2)
        .map(|pair| (pair[0] as f64 * period, pair[0].max(pair[1]) as f64 * period))
        .collect())
}

/// Storage for resolving and reading back `n` timestamp queries.
pub(super) fn query_buffers(device: &wrela_gpu::Device, n: u32) -> (wrela_gpu::Buffer, wrela_gpu::Buffer) {
    let size = u64::from(n) * 8;
    let resolved =
        device.create_buffer(&wrela_gpu::BufferDesc { label: "queries", size, mappable: false });
    let readback = device.create_buffer(&wrela_gpu::BufferDesc {
        label: "queries readback",
        size,
        mappable: true,
    });
    (resolved, readback)
}

/// The values of `n` timestamp queries from `first`, in a submission already made. Waits for
/// the GPU, then resolves them and reads them back.
pub(super) fn resolve(
    device: &wrela_gpu::Device,
    queries: &wrela_gpu::QuerySet,
    resolved: &wrela_gpu::Buffer,
    readback: &wrela_gpu::Buffer,
    first: u32,
    n: u32,
) -> Result<Vec<u64>> {
    if n == 0 {
        return Ok(Vec::new());
    }
    wait(device);
    let size = u64::from(n) * 8;
    let mut encoder = device.create_command_encoder("resolve timestamps");
    encoder.resolve_query_set(queries, first, n, resolved, 0);
    encoder.copy_buffer_to_buffer(resolved, 0, readback, 0, size);
    device.submit(vec![encoder.finish()]);
    map_read_with(device, readback, size, |bytes| {
        bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).collect()
    })
}

/// A piece's own time (ms) from the guard's stamps: its pass's begin and end (slot `slot`, a
/// submission already done), on the GPU's clock. None where the stamps don't read as a time.
pub(super) fn stamped_ms(device: &wrela_gpu::Device, stamps: &Stamps, slot: u32) -> Option<f64> {
    let Stamps { queries, resolved, readback } = stamps;
    let ticks = resolve(device, queries, resolved, readback, 2 * slot, 2).ok()?;
    let period = f64::from(device.timestamp_period());
    let (begin, end) = (ticks[0], ticks[1]);
    (begin > 0 && end >= begin).then(|| (end - begin) as f64 * period / 1.0e6)
}
