//! Command submission, frame-budget splitting guard, compute dispatches, and render passes.

use super::*;

/// The names of the passes the program named none: on the screen, and into textures.
pub(super) static UNNAMED_PASSES: std::sync::LazyLock<(Arc<str>, Arc<str>)> =
    std::sync::LazyLock::new(|| (Arc::from("screen pass"), Arc::from("pass")));

pub(super) enum DrawHow {
    Direct {
        vertices: u32,
        instances: u32,
    },
    Indirect {
        buffer: u32,
        offset: u32,
    },
    /// `u32` indices from `at` in buffer `indices`.
    IndexedIndirect {
        indices: u32,
        at: u32,
        buffer: u32,
        offset: u32,
    },
    Indexed {
        indices: u32,
        at: u32,
        count: u32,
        instances: u32,
        first: u32,
        base_vertex: i32,
        first_instance: u32,
    },
    /// `count` indirect draws, their arguments one after another from `offset`, indexed when
    /// it has `indices` (`[handle, at]`).
    Multi {
        indices: Option<[u32; 2]>,
        buffer: u32,
        offset: u32,
        count: u32,
    },
}

/// What a pass records, in order: draws, and the scissors and viewports set between them.
pub(super) enum PassItem {
    Draw(PendingDraw),
    Scissor([u32; 4]),
    Viewport([f32; 6]),
}

pub(super) struct PendingDraw {
    pub(super) pipeline: u32,
    pub(super) how: DrawHow,
    pub(super) bindings: Vec<Binding>,
    pub(super) uniforms: Vec<u8>,
}

/// A pass between its beginning and `Present` or `EndPass`, and the name the program gave it.
pub(super) struct OpenPass {
    pub(super) pass: Pass,
    pub(super) draws: Vec<PassItem>,
    pub(super) label: Option<Arc<str>>,
    /// Built only when another pass asks to join; extended with each compatible join.
    pub(super) uses: Option<HashMap<u32, bool>>,
    /// Whether its draws set a scissor or a viewport.
    pub(super) rect_set: bool,
}

/// The most work one submission may hold, by what bounds it: past either, what's recorded is
/// submitted first (`Gpu::room`). A submission is one job to the GPU's driver, and a driver
/// resets a GPU whose job runs too long (amdgpu: 10 s; a Metal command buffer of seconds hung
/// the M4's display twice): the step guard (`crate::step`) bounds each dispatch, these bound
/// the job. On 2026-11-19 a frame of 4,500 dispatches of a 512-step march (the engine's hole
/// audit, 640x360), each well within the guard, made one job of seconds on the Radeon once the
/// uniform ring stopped splitting frames (4f7fb1b), and amdgpu reset the GPU four times.
///
/// The guard's bounds of the dispatches queued, summed, as lines (`Gpu::line_ms`, the step's
/// limit, `WRELA_GPU_STEP` where it lowers it): two, what `Gpu::judge` holds a submission of
/// dispatches to.
pub(super) const SUBMIT_LINES: f64 = 2.0;
/// The dispatches and passes queued: a pass has no bound the host knows, and by AGENTS.md's
/// rule each holds the GPU at most about a step (50 ms), so 64 of them about 3 s at most.
pub(super) const SUBMIT_COMMANDS: u32 = 64;

/// What the submission being recorded holds (`SUBMIT_LINES`, `SUBMIT_COMMANDS`).
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Queued {
    pub(super) commands: u32,
    pub(super) bound_ms: f64,
    /// What the light passes in it took when last measured (ms): held under `LIGHT_JOB` of the
    /// line.
    pub(super) passes_ms: f64,
}

impl Queued {
    /// Whether one more dispatch (its guard bound `ms`) or pass (0) would take it past either,
    /// its summed bounds past `most` ms: never one with nothing in it (a dispatch alone is the
    /// guard's to refuse).
    pub(super) fn full(self, ms: f64, most: f64) -> bool {
        self.commands > 0 && (self.commands >= SUBMIT_COMMANDS || self.bound_ms + ms > most)
    }
}

/// A submission, timed on the GPU's clock once it's done (`Device::gpu_ms`), and the part of a
/// render pass it held, if any: what the host learns a pass's cost from and holds to the line.
pub(super) struct Job {
    pub(super) index: wrela_gpu::SubmissionIndex,
    /// The program's frame, and the host's count of frames ended (`Gpu::calls`) when it was
    /// made.
    pub(super) frame: usize,
    pub(super) call: usize,
    /// What of passes it holds: a piece alone (`alone`), or light passes among other work; and
    /// whether it holds dispatches.
    pub(super) pieces: Vec<Piece>,
    pub(super) alone: bool,
    pub(super) dispatches: bool,
    /// A piece alone's own begin and end on the GPU's clock: its slot in `Gpu::stamps`.
    pub(super) stamp: Option<u32>,
}

/// What of a pass's draws a submission holds: a pass that took an eighth of the line or less
/// when last measured (`LIGHT`) shares a submission with what's recorded around it; any other
/// is a submission of its own, or several, one a piece. (A sixteenth put the Radeon's `picture`
/// of SCENE 0, 3.2 ms, in one of its own every frame: +0.1 to 0.2 ms a frame.)
pub(super) const LIGHT: f64 = 1.0 / 8.0;
/// How many lines a piece alone may take, once, before the run ends: past it, at once (a real
/// runaway), within it, only when the next piece of its pass alone is over the line too.
pub(super) const RECHECK_LINES: f64 = 4.0;
/// How many times its usual a pass's draws must take before the guard says so, naming the GPU's
/// idle before it.
pub(super) const USUAL_TIMES: f64 = 3.0;
/// What the light passes of one submission may have taken, summed, as a share of the line.
pub(super) const LIGHT_JOB: f64 = 1.0 / 4.0;
/// How many frames a light pass measured alone is drawn shared before a long submission sends it
/// to be measured alone again: a submission long for its dispatches would send it every other
/// frame (the Radeon's SCENE 0: +0.09 ms a frame).
pub(super) const AGAIN_AFTER: usize = 32;

/// Draws `draws` (of `of`) of a pass labelled `label`.
#[derive(Clone, Debug)]
pub(super) struct Piece {
    pub(super) label: Arc<str>,
    pub(super) draws: std::ops::Range<u32>,
    pub(super) of: u32,
}

/// What a pass's draws cost, by its label: the most a draw took (a piece's time over its draws)
/// in the last frame measured and in the one being measured (ms), by the host's count of frames
/// (`Gpu::calls`), and the worst it has taken lately (falling a tenth a frame: a pass whose
/// draws are cheap some frames and heavy others, the engine's reference bands over sky and
/// over things, is costed by its heavy frames); whether it's to be measured alone again (it was
/// drawn as a light pass in a submission that took long), and when it last was; and whether a
/// piece of it alone was last measured over the line (`suspect`: the next over ends the run).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Cost {
    pub(super) call: usize,
    pub(super) last: f64,
    pub(super) now: f64,
    pub(super) worst: f64,
    pub(super) again: bool,
    pub(super) alone: usize,
    pub(super) suspect: bool,
    /// The least a draw of it took measured alone and under the line (ms; 0 before one was):
    /// its usual, which a pass run at a lowered clock is told against.
    pub(super) usual: f64,
}

impl Cost {
    pub(super) fn per_draw(self) -> f64 {
        self.last.max(self.now).max(self.worst)
    }

    /// Moved on to frame `call` (`Gpu::calls`): the last frame's worst kept, falling.
    fn at(&mut self, call: usize) {
        if call > self.call {
            let fall = 0.9f64.powi((call - self.call).min(64) as i32);
            *self = Cost {
                call,
                last: self.now,
                now: 0.0,
                worst: self.worst.max(self.now) * fall,
                ..*self
            };
        }
    }
}

/// A split forced on render passes by `WRELA_GPU_SPLIT`: `<k>` cuts every pass of two draws or
/// more into `k` pieces (as many as it has draws, at most), `<label>:<k>` only the passes so
/// labelled. What a test of the split (the picture the same to the bit) and a measure of its
/// cost (each piece loads and stores its targets) set; a run never needs it.
pub(super) fn forced_split() -> Option<(Option<String>, u32)> {
    let v = std::env::var("WRELA_GPU_SPLIT").ok()?;
    let (label, k) = match v.rsplit_once(':') {
        Some((l, k)) => (Some(l.to_string()), k),
        None => (None, v.as_str()),
    };
    let k: u32 = k.trim().parse().ok()?;
    (k >= 2).then_some((label, k))
}

/// The pieces of a pass of `draws` draws whose cost is `cost` (none known: each draw alone),
/// each at most `room` ms by it; a pass of no draws is one piece.
pub(super) fn pieces(draws: u32, cost: Option<Cost>, room: f64) -> Vec<std::ops::Range<u32>> {
    let size = match cost {
        None => 1,
        Some(c) if c.per_draw() <= 0.0 => draws.max(1),
        Some(c) => ((room / c.per_draw()).floor() as u32).clamp(1, draws.max(1)),
    };
    if draws == 0 {
        return vec![0..0];
    }
    (0..draws.div_ceil(size)).map(|k| k * size..((k + 1) * size).min(draws)).collect()
}

/// The invocations a dispatch of `p` over `groups` runs: an indirect dispatch's, its stated most
/// groups' (`most:`), else unknown (the GPU's to hold).
pub(super) fn invocations(p: &Pipeline, groups: Result<[u32; 3], (u32, u32, u32)>) -> Option<u64> {
    match groups {
        Ok([x, y, z]) => Some(u64::from(x) * u64::from(y) * u64::from(z) * p.per_group),
        Err((_, _, stated)) if stated > 0 => Some(u64::from(stated) * p.per_group),
        Err(_) => None,
    }
}

impl Gpu {
    /// A texture pass's targets' size: its first colour target's level, or its depth's.
    pub(super) fn pass_size(&self, pass: &Pass) -> (u32, u32) {
        let (handle, level) = match pass.colors().first() {
            Some(c) => (c.texture, c.level),
            None => (pass.depth, 0),
        };
        let t = &self.texture(handle).texture;
        stream::level_size(t.width(), t.height(), level)
    }

    /// The pending command encoder, taken out so a pass can record into it while `self` is
    /// borrowed. Put it back (`self.encoder = Some(..)`) before anything can flush.
    pub(super) fn take_encoder(&mut self) -> wrela_gpu::CommandEncoder {
        self.encoder.take().unwrap_or_else(|| self.device.create_command_encoder("frame"))
    }

    /// Submits everything recorded so far, after writing its uniform bytes (a pass that ended
    /// and waits is recorded first).
    pub(crate) fn flush(&mut self) -> Result<()> {
        self.submit(true)
    }

    /// [`Gpu::flush`]; with `collect` false, a timed run's timestamps wait for the next flush
    /// that collects (a submission split off by its budget, `Gpu::room`, adds no wait for them to
    /// a frame, so its span is the GPU's as it was in one submission).
    pub(super) fn submit(&mut self, collect: bool) -> Result<()> {
        self.record_ended()?;
        let queued = std::mem::take(&mut self.queued);
        let Some(encoder) = self.encoder.take() else {
            debug_assert!(self.ring.staging.is_empty() && self.upload.staging.is_empty());
            return Ok(());
        };
        self.ring.write(&self.device, &mut self.counters);
        self.upload.write(&self.device, &mut self.counters);
        let index = self.device.submit(vec![encoder.finish()]);
        self.submissions += 1;
        for s in self.settling.iter_mut().filter(|s| s.done_at.is_none()) {
            s.done_at = Some(index);
        }
        if self.device.has_clock() {
            let (alone, pieces) = match self.job_piece.take() {
                Some(p) => (true, vec![p]),
                None => (false, std::mem::take(&mut self.job_light)),
            };
            let dispatches = queued.bound_ms > 0.0;
            let stamp = if alone { self.job_stamp.take() } else { None };
            let job = Job {
                index,
                frame: self.frame,
                call: self.calls,
                pieces,
                alone,
                dispatches,
                stamp,
            };
            self.jobs.push_back(job);
        }
        self.measure()?;
        self.largest.commands = self.largest.commands.max(queued.commands);
        self.largest.bound_ms = self.largest.bound_ms.max(queued.bound_ms);
        if crate::step::logging() {
            eprintln!(
                "step frame {} submit | dispatches and passes {} bound {:.1} ms",
                self.frame, queued.commands, queued.bound_ms
            );
        }
        // The serial mode reads its timestamps once a frame (`collect`), so nothing waits
        // between its submissions and the GPU keeps its clocks.
        if collect && self.timer.as_ref().is_some_and(|t| !t.serial) {
            self.collect()?;
        }
        Ok(())
    }

    /// Starts capturing the device's work to `path`, a `.gputrace` ([`crate::capture`]): what's
    /// recorded so far is submitted first, so the capture holds only what comes after.
    pub(crate) fn begin_capture(&mut self, path: &std::path::Path) -> Result<()> {
        self.flush()?;
        crate::capture::start(&self.device, path).map_err(Error::Gpu)
    }

    /// Submits what's recorded, waits for the GPU to finish it, and stops the capture, which
    /// writes its file.
    pub(crate) fn end_capture(&mut self) -> Result<()> {
        let done = self.flush().map(|()| wait(&self.device));
        crate::capture::stop(&self.device);
        done
    }

    /// Reads back the timestamps of the submissions made since the last call.
    pub(super) fn collect(&mut self) -> Result<()> {
        if let Some(timer) = &mut self.timer
            && !timer.pending.is_empty()
        {
            timer.collect(&self.device, &mut self.asked)?;
        }
        Ok(())
    }

    /// Reads the time of every submission done and not yet measured, and holds each to the line.
    pub(super) fn measure(&mut self) -> Result<()> {
        let done = self.device.completed();
        while self.jobs.front().is_some_and(|j| j.index <= done) {
            let job = self.jobs.pop_front().expect("checked above");
            let stamp = job.stamp;
            let judged = match self.device.gpu_ms(job.index) {
                Some(ms) => self.judge(job, ms),
                None => Ok(()),
            };
            // Its stamps are read: the slot may take another piece's.
            if let Some(slot) = stamp {
                self.stamp_held[slot as usize] = false;
            }
            judged?;
        }
        Ok(())
    }

    /// Learns a piece's cost from its time `ms`, and fails a job over the line: a piece of a
    /// pass alone over it (the host cut the pass by what its draws took before, and they took
    /// far more), or a submission of other work over `SUBMIT_LINES` lines (what `Gpu::room`
    /// holds dispatches to). The light passes of a submission over a quarter of the line are each
    /// measured alone at their next drawing.
    pub(super) fn judge(&mut self, job: Job, ms: f64) -> Result<()> {
        #[cfg(test)]
        self.measured.push((job.alone.then(|| job.pieces[0].clone()), ms));
        let line = self.line_ms;
        if !job.alone {
            // Light passes that took long together: each is measured alone at its next drawing
            // (at once where the submission held nothing else, else at most once in
            // `AGAIN_AFTER` frames: dispatches may be what took long); over the line, each is
            // costed as if it took the whole of it, so none shares a submission again until it
            // is measured alone.
            if ms > LIGHT_JOB * line {
                for p in &job.pieces {
                    let c = self.costs.entry(p.label.clone()).or_default();
                    c.at(job.call);
                    if !job.dispatches || job.call >= c.alone + AGAIN_AFTER {
                        c.again = true;
                    }
                    if ms > line {
                        c.worst = c.worst.max(ms / f64::from(p.of.max(1)));
                    }
                }
            }
            // A submission of dispatches is held to `SUBMIT_LINES` lines by their bounds: past
            // them, a bound didn't hold. (Passes that grew past what they took are cut from next
            // time.)
            if ms > SUBMIT_LINES * line && job.pieces.is_empty() {
                return Err(Error::Gpu(format!(
                    "a submission of frame {} held the GPU {ms:.1} ms, over twice the line of \
                     {line:.0} ms (AGENTS.md, rule 2), with no passes. The run stops here: a \
                     dispatch's bound didn't hold it",
                    job.frame
                )));
            }
            return Ok(());
        }
        // Over the line by its submission's span: judged by its pass's own begin and end where it
        // was stamped (on Metal the span starts near the commit, so a wait before the pass ran,
        // the GPU waking after a long stretch of CPU work, is in the span and not in the pass).
        let ms = match (ms > line, job.stamp, &self.stamps) {
            (true, Some(slot), Some(stamps)) => match stamped_ms(&self.device, stamps, slot) {
                Some(own) => {
                    if own <= line {
                        eprintln!(
                            "gpu: the pass `{}` took {own:.1} ms of its submission's {ms:.1} on the \
                             GPU's clock (frame {}): judged by its own",
                            job.pieces[0].label, job.frame
                        );
                    }
                    own.min(ms)
                }
                None => ms,
            },
            _ => ms,
        };
        let p = &job.pieces[0];
        let n = p.draws.len().max(1) as f64;
        let idle = self.device.idle_before_ms(job.index);
        let c = self.costs.entry(p.label.clone()).or_default();
        c.at(job.call);
        if ms <= line {
            c.usual = if c.usual > 0.0 { c.usual.min(ms / n) } else { ms / n };
        }
        // Far over what it usually takes: said, with how long the GPU had been idle before it
        // (a GPU left idle lowers its clock, and its next pass runs slow for real).
        let usual = if c.usual > 0.0 && ms / n >= USUAL_TIMES * c.usual {
            format!(
                ". It ran {:.0} times its usual {:.2} ms a draw{}",
                ms / n / c.usual,
                c.usual,
                idle.map_or(String::new(), |i| format!(
                    ": the GPU had been idle {i:.0} ms before it (an idle GPU lowers its clock; \
                     --keep-clocked keeps it up)"
                ))
            )
        } else {
            String::new()
        };
        c.now = c.now.max(ms / n);
        c.again = false;
        c.alone = job.call;
        // A piece alone over the line, but not by much, is measured alone again before the run
        // ends: a submission's span on the M4's clock starts near its commit, so a wait before
        // the pass ran (the GPU waking after a long stretch of CPU work, another app's work, the
        // compositor) is charged to it, a fixed 50-60 ms whatever the pass draws (the engine's
        // judge, 2026-11-20: a draw scissored to 32 px "held the GPU 59 ms"). Twice running,
        // or once over `RECHECK_LINES` lines, it's the pass's own.
        if ms > line && ms <= RECHECK_LINES * line && !c.suspect {
            c.suspect = true;
            eprintln!(
                "gpu: the pass `{}` took {ms:.1} ms in frame {} on the GPU's clock, over the line \
                 of {line:.0} ms: measured alone again before the run ends (a wait in its span is \
                 charged to it){usual}",
                p.label, job.frame
            );
            return Ok(());
        }
        if ms <= line {
            c.suspect = false;
        }
        if ms > line {
            let which = if p.draws.len() == 1 {
                format!("draw {} of its {}", p.draws.start, p.of)
            } else {
                format!("draws {}..{} of its {}", p.draws.start, p.draws.end, p.of)
            };
            let cut = if p.draws.len() == 1 {
                "One draw can't be cut by the host: draw less in it (fewer pixels, or less work \
                 a pixel), or draw it over frames"
            } else {
                "The host cut the pass by what its draws took before; these took far more"
            };
            return Err(Error::Gpu(format!(
                "the pass `{}` held the GPU {ms:.1} ms in frame {} ({which}), over the line of \
                 {line:.0} ms (AGENTS.md, rule 2){usual}. The run stops here, so it can't again. \
                 {cut}",
                p.label, job.frame
            )));
        }
        Ok(())
    }

    /// Makes room for one timed pass's queries in this submission, flushing first if they're
    /// used up. Call before recording the pass (a flush submits what's recorded).
    pub(super) fn reserve_timestamps(&mut self) -> Result<()> {
        if self.timer.as_ref().is_some_and(|t| t.pending.len() as u32 * 2 >= t.capacity) {
            self.flush()?;
            self.collect()?;
            // Grown whenever it runs out, as the uniform ring is: a frame that used every query
            // waited for the GPU in its middle, the GPU then idle while the CPU recorded the rest
            // (SCENE 10's 269 timed passes a frame: 1.7 to 2.8 ms of idle after the sun's
            // certificates, inside its span, where 309 had put the wait where little followed).
            let device = &self.device;
            if let Some(t) = &mut self.timer {
                t.grow(device);
            }
        }
        Ok(())
    }

    pub(super) fn dispatch(
        &mut self,
        pipeline: u32,
        groups: Result<[u32; 3], (u32, u32, u32)>,
        bindings: &[Binding],
        uniforms: &[u8],
    ) -> Result<()> {
        self.ensure_pipeline(pipeline)?;
        self.label_fresh = false;
        // Weighed before anything is recorded: a dispatch that could hold the GPU too long never
        // reaches it (`crate::step`).
        self.weigh(pipeline, groups)?;
        // Everything that can flush happens before anything is recorded for this dispatch, and
        // the submission's room last: a flush resets what the submission has booked, so a room
        // taken before a reserve that flushes would leave this dispatch uncounted in the next.
        let ms = self.bound_ms(pipeline, groups);
        self.reserve_uniforms(Opcode::Dispatch, self.aligned(uniforms.len()))?;
        self.reserve_timestamps()?;
        self.room(ms)?;
        let offset = self.push_uniforms(uniforms);
        let bind_group = self.bind_group(pipeline, bindings);
        if let Some(lbl) = &self.label {
            let slots = &self.pipelines[pipeline as usize].bindings;
            let mut has_any = false;
            for (b, slot) in bindings.iter().zip(slots) {
                if !matches!(
                    slot.kind,
                    BindingKind::Read
                        | BindingKind::ReadWrite
                        | BindingKind::Sampler
                        | BindingKind::ComparisonSampler
                ) && let Some(Made::Texture { writable: true, .. }) = self.made.get(&b.handle)
                {
                    has_any = true;
                    break;
                }
            }
            if has_any {
                let entry = match self.labelled_storage.get_mut(lbl) {
                    Some(v) => {
                        v.clear();
                        v
                    }
                    None => self.labelled_storage.entry(lbl.clone()).or_default(),
                };
                for (b, slot) in bindings.iter().zip(slots) {
                    if !matches!(
                        slot.kind,
                        BindingKind::Read
                            | BindingKind::ReadWrite
                            | BindingKind::Sampler
                            | BindingKind::ComparisonSampler
                    ) && let Some(Made::Texture { writable: true, .. }) =
                        self.made.get(&b.handle)
                    {
                        entry.push(b.handle);
                    }
                }
            }
        }
        let mut encoder = self.take_encoder();
        // An indirect dispatch's groups are checked on the GPU first, in its own pass
        // (`step::Indirect`): it reads the checked ones, none where they're past what its
        // kernel's bound allows.
        // (An empty run's, `empty_from`, launch nothing, and no arguments are checked: none of this
        // frame's were worked out.)
        let empty = self.empty_from.is_some_and(|f| self.frame >= f);
        let groups = match groups {
            _ if empty => Ok([0, 0, 0]),
            Ok(g) => Ok(g),
            Err((buffer, at, stated)) => {
                let p = &self.pipelines[pipeline as usize];
                let crate::step::Bound::Most(most) = p.bound else {
                    unreachable!("`weigh` refused a kernel without a bound");
                };
                // The groups the GPU lets through: what the limit allows, and no more than the
                // program said it asks (`most:`), which is what it was weighed and booked as.
                let most = crate::step::most_groups(most, p.per_group, wrela_abi::Target::HERE);
                let most = if stated > 0 { most.min(u64::from(stated)) } else { most };
                let name = p.name.clone();
                let source = self.buffer(buffer).clone();
                let device = self.device.clone();
                match self.indirect.prepare(&device, &name, (buffer, &source, at), most) {
                    Ok(checked) => Err(checked),
                    Err(e) => {
                        self.encoder = Some(encoder);
                        return Err(e);
                    }
                }
            }
        };
        if let Some(f) = &mut self.debug_flag {
            let p = &self.pipelines[pipeline as usize];
            let l = self.label.clone().unwrap_or_else(|| p.name.clone());
            f.labels.insert(pipeline, l);
        }
        let p = &self.pipelines[pipeline as usize];
        let label = self.label.as_deref().unwrap_or(&p.name);
        // In a timed span, a dispatch of the label whose timed run is open joins it (a backend
        // that can: Metal's), timed with it; in a serial run each is alone.
        let joins = self.timer.as_ref().is_some_and(|t| !t.serial && t.keep)
            && self.timed_run.as_deref() == Some(label)
            && encoder.timed_compute_open();
        let timestamps = if joins {
            None
        } else {
            self.timer.as_mut().and_then(|t| t.next_if(&self.asked, self.frame, self.calls, label))
        };
        if timestamps.is_some() {
            self.timed_run = Some(Arc::from(label));
        }
        let Kind::Compute(compute) = &p.kind else {
            unreachable!("the checker checked the kind");
        };
        // The indirect check's own dispatch, before the kernel's (a barrier between them).
        if let Err(checked) = &groups {
            let mut check = encoder.begin_compute_pass("indirect check", None);
            self.indirect.record(&mut check, checked);
        }
        let mut pass = encoder.begin_compute_pass(
            &p.name,
            timestamps.zip(self.timer.as_ref()).map(|(i, t)| wrela_gpu::PassTimestamps {
                queries: &t.queries,
                begin: i,
                end: i + 1,
            }),
        );
        pass.set_pipeline(compute);
        pass.set_bind_group(&bind_group, offset.as_slice());
        self.counters.compute_passes += 1;
        self.counters.dispatches += 1;
        self.counters.pipelines += 1;
        self.counters.bind_groups += 1;
        match groups {
            Ok([x, y, z]) => pass.dispatch(x, y, z),
            Err(checked) => pass.dispatch_indirect(&checked.args, checked.at),
        }
        drop(pass);
        self.encoder = Some(encoder);
        self.alone()
    }

    /// Whether a dispatch of `pipeline` over `groups` (or an indirect dispatch's, read on the
    /// GPU) may run: its kernel's bound times its invocations within the limit (`crate::step`).
    pub(super) fn weigh(&self, pipeline: u32, groups: Result<[u32; 3], (u32, u32, u32)>) -> Result<()> {
        let p = &self.pipelines[pipeline as usize];
        let invocations = invocations(p, groups);
        if crate::step::logging() {
            let label = self.label.as_deref().unwrap_or(&p.name);
            let n = invocations.map_or_else(|| "indirect".to_string(), |n| n.to_string());
            eprintln!(
                "step frame {} dispatch {label} | {} | invocations {n} bound {}",
                self.frame,
                p.name,
                p.bound.shown()
            );
        }
        crate::step::check(&p.name, &p.bound, invocations, wrela_abi::Target::HERE)
    }

    /// The guard's bound of a dispatch of `pipeline` over `groups`, in ms (`crate::step`): an
    /// indirect dispatch's, the limit, which the GPU holds it to.
    pub(super) fn bound_ms(&self, pipeline: u32, groups: Result<[u32; 3], (u32, u32, u32)>) -> f64 {
        let p = &self.pipelines[pipeline as usize];
        // An indirect dispatch whose most groups are stated is booked as that many, so a few
        // small ones share a submission as direct ones do (backend.md 72: booked at the limit,
        // every second one closed a submission).
        match (&p.bound, invocations(p, groups)) {
            (crate::step::Bound::Most(most), Some(n)) => {
                crate::step::ms_of(*most, n, wrela_abi::Target::HERE)
            }
            _ => crate::step::limit_ms(),
        }
    }

    /// Makes room in the submission being recorded for one more dispatch (its guard bound `ms`)
    /// or pass (0): what's recorded is submitted first where it would pass `SUBMIT_LINES` or
    /// `SUBMIT_COMMANDS`.
    pub(super) fn room(&mut self, ms: f64) -> Result<()> {
        if self.queued.full(ms, SUBMIT_LINES * self.line_ms) {
            self.submit(false)?;
        }
        self.queued.commands += 1;
        self.queued.bound_ms += ms;
        Ok(())
    }

    /// How many submissions have been made, and the most any has held.
    #[cfg(test)]
    pub(crate) fn submissions(&self) -> (u64, Queued) {
        (self.submissions, self.largest)
    }

    /// In the serial mode, submits what's recorded and waits for the GPU to finish it, so the
    /// next pass or dispatch starts alone. (Submissions alone aren't enough: on Apple GPUs a
    /// render pass overlaps the kernel submitted before it.) Its timestamps are read once a
    /// frame, so only the wait comes between the submissions. With `--steps`, the wait's wall
    /// time is written after its step, so a run cut short by its timeout names the dispatch
    /// that was slow before the frame's timestamps are read.
    pub(super) fn alone(&mut self) -> Result<()> {
        if self.timer.as_ref().is_some_and(|t| t.serial) {
            self.flush()?;
            let start = std::time::Instant::now();
            wait(&self.device);
            if crate::step::logging() {
                eprintln!("step waited {:.3} ms", start.elapsed().as_secs_f64() * 1e3);
            }
        }
        Ok(())
    }

    /// Opens `pass`, named by the label in force.
    pub(super) fn begin_pass(&mut self, pass: Pass) {
        self.label_fresh = false;
        let label = self.label.clone();
        self.pass = Some(OpenPass { pass, draws: Vec::new(), label, uses: None, rect_set: false });
    }

    pub(super) fn draw(&mut self, pipeline: u32, how: DrawHow, bindings: &[Binding], uniforms: &[u8]) {
        if let Some(f) = &mut self.debug_flag {
            let p = &self.pipelines[pipeline as usize];
            let l = self.pass.as_ref().and_then(|o| o.label.clone());
            f.labels.insert(pipeline, l.unwrap_or_else(|| p.name.clone()));
        }
        if crate::step::logging() {
            let p = &self.pipelines[pipeline as usize];
            let label = self.pass.as_ref().and_then(|o| o.label.as_deref()).unwrap_or(&p.name);
            let n = match how {
                DrawHow::Direct { vertices, instances } => format!("{vertices} x {instances}"),
                _ => "indirect".to_string(),
            };
            eprintln!("step frame {} draw {label} | {} | vertices {n}", self.frame, p.name);
        }
        let draw =
            PendingDraw { pipeline, how, bindings: bindings.to_vec(), uniforms: uniforms.to_vec() };
        self.pass_item(PassItem::Draw(draw));
    }

    pub(super) fn pass_item(&mut self, item: PassItem) {
        let open = self.pass.as_mut().expect("the sequencer checked a pass is open");
        open.rect_set |= matches!(item, PassItem::Scissor(_) | PassItem::Viewport(_));
        open.draws.push(item);
    }

    /// A pass joins one of the same label, so its time and target are that label's. Joining
    /// keeps WebGPU's resource usage scope too. Two individually valid passes may disagree on
    /// whether a buffer is read-only or read-write, including indirect arguments and indices,
    /// which are read-only. Decide after both passes' draws are known.
    pub(super) fn can_join(&self, ended: &mut OpenPass, next: &OpenPass) -> bool {
        if !next.pass.joins(&ended.pass) || next.label != ended.label {
            return false;
        }
        if ended.uses.is_none() {
            let mut uses = HashMap::new();
            if !self.add_uses(&ended.draws, &mut uses) {
                return false;
            }
            ended.uses = Some(uses);
        }
        self.add_uses(&next.draws, ended.uses.as_mut().expect("built above"))
    }

    pub(super) fn add_uses(&self, draws: &[PassItem], uses: &mut HashMap<u32, bool>) -> bool {
        let mut compatible = |handle, write| match uses.insert(handle, write) {
            Some(before) => before == write,
            None => true,
        };
        for item in draws {
            let PassItem::Draw(draw) = item else { continue };
            for (binding, slot) in
                draw.bindings.iter().zip(&self.pipelines[draw.pipeline as usize].bindings)
            {
                if !matches!(
                    slot.kind,
                    BindingKind::Sampler
                        | BindingKind::ComparisonSampler
                        | BindingKind::NonFilteringSampler
                ) && !compatible(
                    binding.handle,
                    slot.kind == BindingKind::ReadWrite || slot.kind.is_storage(),
                ) {
                    return false;
                }
            }
            match draw.how {
                DrawHow::Direct { .. } => {}
                DrawHow::Indirect { buffer, .. } => {
                    if !compatible(buffer, false) {
                        return false;
                    }
                }
                DrawHow::IndexedIndirect { indices, buffer, .. } => {
                    if !compatible(indices, false) || !compatible(buffer, false) {
                        return false;
                    }
                }
                DrawHow::Indexed { indices, .. } => {
                    if !compatible(indices, false) {
                        return false;
                    }
                }
                DrawHow::Multi { indices, buffer, .. } => {
                    if !compatible(buffer, false)
                        || indices.is_some_and(|i| !compatible(i[0], false))
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Ends the open pass: on the screen (`Present`) it's recorded; into textures (`EndPass`),
    /// it waits for the next command, which may continue it (`Pass::joins`, the same label),
    /// unless the timing is serial.
    pub(super) fn end_pass(&mut self, op: Opcode) -> Result<()> {
        let Some(mut open) = self.pass.take() else {
            unreachable!("the sequencer checked a pass is open");
        };
        let serial = self.timer.as_ref().is_some_and(|t| t.serial);
        if op == Opcode::EndPass && !serial {
            if let Some(mut ended) = self.ended.take() {
                if self.can_join(&mut ended, &open) {
                    // A pass begins with the whole target its scissor and viewport: where the
                    // one it joins set either, the joined draws start from the whole target.
                    if ended.rect_set {
                        let (w, h) = self.pass_size(&ended.pass);
                        ended.draws.push(PassItem::Scissor([0, 0, w, h]));
                        ended
                            .draws
                            .push(PassItem::Viewport([0.0, 0.0, w as f32, h as f32, 0.0, 1.0]));
                    }
                    ended.draws.append(&mut open.draws);
                    ended.rect_set |= open.rect_set;
                    self.ended = Some(ended);
                    return Ok(());
                }
                self.record_pass(Opcode::EndPass, ended)?;
            }
            self.ended = Some(open);
            return Ok(());
        }
        self.record_pass(op, open)
    }

    /// Records the pass that ended and waits (`ended`), if there is one.
    pub(super) fn record_ended(&mut self) -> Result<()> {
        match self.ended.take() {
            Some(open) => self.record_pass(Opcode::EndPass, open),
            None => Ok(()),
        }
    }

    /// Records a pass's draws: one render pass in a submission of its own, or, where what its
    /// draws took before says it would hold the GPU past a quarter of the line, several, each
    /// a piece of its draws on the target as the one before left it, in its own submission. A
    /// pass whose draws weren't measured yet draws each alone. So no job the GPU runs holds
    /// many heavy draws (2026-11-19: a pass of 18 bodies' edge rays, over the whole screen, held
    /// the Radeon 65 ms in one job; render passes were counted, not weighed).
    pub(super) fn record_pass(&mut self, op: Opcode, open: OpenPass) -> Result<()> {
        let pass = open.pass;
        let on_screen = pass.on_screen();
        if on_screen && self.screen.is_none() {
            return Err(Error::command(
                op,
                "there's no screen: the host draws only while running frames",
            ));
        }
        let colors: Vec<TextureFormat> = pass
            .colors()
            .iter()
            .map(|c| {
                if c.texture == stream::SCREEN {
                    self.screen_format()
                } else {
                    self.texture(c.texture).format
                }
            })
            .collect();
        let depth_format = (pass.depth != stream::NONE).then(|| self.texture(pass.depth).format);
        // Each draw's pipeline has a variant for these targets, made at load: the checker
        // checked they're among its manifest's.
        let formats = (colors, depth_format);
        let name = open.label.clone().unwrap_or_else(|| {
            let (screen, texture) = &*UNNAMED_PASSES;
            if on_screen { screen } else { texture }.clone()
        });
        let target = match (pass.colors().first(), pass.depth) {
            (Some(c), _) if c.texture == stream::SCREEN => None,
            (Some(c), _) => Some((c.texture, c.level, c.layer)),
            (None, stream::NONE) => None,
            (None, depth) => Some((depth, 0, pass.depth_layer)),
        };
        if let (Some(name), Some(target)) = (&open.label, target) {
            self.labelled.insert(name.clone(), target);
            self.labelled_order.retain(|l| l != name);
            self.labelled_order.push(name.clone());
        }
        let draws = open.draws.iter().filter(|d| matches!(d, PassItem::Draw(_))).count() as u32;
        let cost = self.costs.get(&name).copied();
        let light = cost.filter(|c| !c.again).map(|c| c.per_draw() * f64::from(draws));
        let light = light.filter(|&ms| ms <= LIGHT * self.line_ms);
        let forced = self
            .forced
            .as_ref()
            .filter(|(l, _)| l.as_deref().is_none_or(|l| l == &*name))
            .map(|(_, k)| (*k).min(draws))
            .filter(|&k| k >= 2);
        if forced.is_none() && (draws == 0 || !self.device.has_clock() || light.is_some()) {
            let ms = light.unwrap_or(0.0);
            // Its submission holds light passes that took a quarter of the line at most.
            if self.queued.passes_ms + ms > LIGHT_JOB * self.line_ms {
                self.submit(false)?;
            }
            self.record_piece(op, &pass, &formats, &name, open.draws, true, true, false)?;
            self.queued.passes_ms += ms;
            if light.is_some() {
                self.job_light.push(Piece { label: name, draws: 0..draws, of: draws });
            }
            self.counters.render_passes += 1;
            return if on_screen { self.flush() } else { self.alone() };
        }
        let ranges = match forced {
            Some(k) => (0..k).map(|j| j * draws / k..(j + 1) * draws / k).collect(),
            None => pieces(draws, cost, self.line_ms / 4.0),
        };
        // What's recorded before it is a submission of its own.
        self.submit(false)?;
        // Each piece's items: the scissor and viewport in force where it starts, then its own.
        let mut parts: Vec<Vec<PassItem>> = vec![Vec::new()];
        let (mut scissor, mut viewport) = (None, None);
        let mut drawn = 0;
        let mut at = 0;
        for item in open.draws {
            match &item {
                PassItem::Scissor(r) => scissor = Some(*r),
                PassItem::Viewport(v) => viewport = Some(*v),
                PassItem::Draw(_) => {
                    if drawn == ranges[at].end {
                        at += 1;
                        let mut next = Vec::new();
                        next.extend(scissor.map(PassItem::Scissor));
                        next.extend(viewport.map(PassItem::Viewport));
                        parts.push(next);
                    }
                    drawn += 1;
                }
            }
            parts.last_mut().expect("one at least").push(item);
        }
        let last = parts.len() - 1;
        for (k, (items, range)) in parts.into_iter().zip(ranges).enumerate() {
            self.record_piece(op, &pass, &formats, &name, items, k == 0, k == last, true)?;
            self.job_piece = Some(Piece { label: name.clone(), draws: range, of: draws });
            self.submit(on_screen && k == last)?;
            if k != last {
                self.alone()?;
            }
        }
        self.counters.render_passes += 1;
        if on_screen { Ok(()) } else { self.alone() }
    }

    /// Records `items` as one render pass of `pass` into the pending encoder: the first piece
    /// of a pass loads its targets as the pass says, every later one keeps what's there.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_piece(
        &mut self,
        op: Opcode,
        pass: &Pass,
        formats: &Targets,
        label: &str,
        items: Vec<PassItem>,
        first: bool,
        last: bool,
        alone: bool,
    ) -> Result<()> {
        for item in &items {
            if let PassItem::Draw(d) = item {
                self.ensure_pipeline(d.pipeline)?;
            }
        }
        // Everything that can flush happens before anything is recorded for this pass.
        let total = items
            .iter()
            .map(|d| match d {
                PassItem::Draw(d) => self.aligned(d.uniforms.len()),
                _ => 0,
            })
            .sum();
        self.reserve_uniforms(op, total)?;
        self.reserve_timestamps()?;
        // The submission's room last, as a dispatch's (`Gpu::dispatch`): a flush resets what it
        // has booked.
        self.room(0.0)?;
        let timestamps =
            self.timer.as_mut().and_then(|t| t.next_if(&self.asked, self.frame, self.calls, label));
        // A piece measured alone, where no timer stamps it, is stamped for the guard: its pass's
        // own begin and end, without what the GPU did or waited for before it ran.
        // A slot still held by a piece not yet measured (more than `STAMP_RING` pieces in
        // flight) isn't given: this piece goes unstamped, judged by its span.
        let free = !self.stamp_held[self.stamp_next as usize];
        let guard_stamp =
            (alone && timestamps.is_none() && self.stamps.is_some() && free).then(|| {
                let slot = self.stamp_next;
                self.stamp_held[slot as usize] = true;
                self.stamp_next = (self.stamp_next + 1) % STAMP_RING;
                slot
            });
        self.job_stamp = guard_stamp;
        let mut prepared = std::mem::take(&mut self.draw_scratch);
        prepared.clear();
        for d in &items {
            if let PassItem::Draw(d) = d {
                let offset = self.push_uniforms(&d.uniforms);
                let bind_group = self.bind_group(d.pipeline, &d.bindings);
                prepared.push((bind_group, offset));
            }
        }
        let mut encoder = self.take_encoder();
        let colors = pass.colors();
        let n_colors = colors.len();
        let mut color_views: [Option<wrela_gpu::TextureView>; 8] = [const { None }; 8];
        for (k, c) in colors.iter().enumerate() {
            color_views[k] = Some(match c.texture {
                stream::SCREEN => self.screen.as_ref().expect("checked above").view.clone(),
                h => self.texture(h).target(c.level, c.layer),
            });
        }
        let depth_view = (pass.depth != stream::NONE)
            .then(|| self.texture(pass.depth).target(0, pass.depth_layer));
        let make_color_att = |k: usize| -> wrela_gpu::ColorAttachment<'_> {
            let c = &colors[k];
            let load = if c.keep || !first {
                wrela_gpu::LoadOp::Load
            } else {
                wrela_gpu::LoadOp::Clear(c.clear.map(f64::from))
            };
            let store = if last && ((pass.discard_colors >> k) & 1 != 0) {
                wrela_gpu::StoreOp::DontCare
            } else {
                wrela_gpu::StoreOp::Store
            };
            wrela_gpu::ColorAttachment {
                view: color_views[k].as_ref().expect("filled above"),
                load,
                store,
            }
        };
        let att1;
        let att2;
        let att3;
        let att4;
        let att_vec;
        let color_attachments: &[wrela_gpu::ColorAttachment<'_>] = match n_colors {
            0 => &[],
            1 => {
                att1 = [make_color_att(0)];
                &att1
            }
            2 => {
                att2 = [make_color_att(0), make_color_att(1)];
                &att2
            }
            3 => {
                att3 = [make_color_att(0), make_color_att(1), make_color_att(2)];
                &att3
            }
            4 => {
                att4 = [make_color_att(0), make_color_att(1), make_color_att(2), make_color_att(3)];
                &att4
            }
            _ => {
                att_vec = (0..n_colors).map(make_color_att).collect::<Vec<_>>();
                &att_vec
            }
        };
        let depth_attachment = depth_view.as_ref().map(|view| {
            let load = if pass.keep_depth || !first {
                wrela_gpu::LoadOp::Load
            } else {
                wrela_gpu::LoadOp::Clear(pass.clear_depth)
            };
            let store = if last && pass.discard_depth {
                wrela_gpu::StoreOp::DontCare
            } else {
                wrela_gpu::StoreOp::Store
            };
            wrela_gpu::DepthAttachment { view, load, store }
        });
        // Counted here, and added once the pass, which borrows the executor, has ended.
        let mut counters = Counters::default();
        // The GPU's name for it says its frame, so a failed command buffer names the frame.
        let mut named = std::mem::take(&mut self.label_scratch);
        named.clear();
        let _ = std::fmt::Write::write_fmt(&mut named, format_args!("{label} (frame {})", self.frame));
        let mut rp = encoder.begin_render_pass(&wrela_gpu::RenderPassDesc {
            label: &named,
            colors: color_attachments,
            depth: depth_attachment,
            timestamps: match (timestamps, guard_stamp) {
                (Some(i), _) => self.timer.as_ref().map(|t| wrela_gpu::PassTimestamps {
                    queries: &t.queries,
                    begin: i,
                    end: i + 1,
                }),
                (None, Some(slot)) => self.stamps.as_ref().map(|s| wrela_gpu::PassTimestamps {
                    queries: &s.queries,
                    begin: 2 * slot,
                    end: 2 * slot + 1,
                }),
                (None, None) => None,
            },
        });
        let mut prepared_iter = prepared.iter();
        let empty = self.empty_from.is_some_and(|f| self.frame >= f);
        let mut cur_pipeline: Option<u32> = None;
        let mut cur_index: Option<(u32, u32)> = None;
        let mut draw_err: Option<Error> = None;
        for item in &items {
            let d = match item {
                PassItem::Scissor([x, y, w, h]) => {
                    rp.set_scissor_rect(*x, *y, *w, *h);
                    continue;
                }
                PassItem::Viewport([x, y, w, h, min, max]) => {
                    rp.set_viewport(*x, *y, *w, *h, *min, *max);
                    continue;
                }
                PassItem::Draw(d) => d,
            };
            let (bind_group, offset) = prepared_iter.next().expect("prepared for each draw");
            if cur_pipeline != Some(d.pipeline) {
                let Kind::Render { variants, .. } = &self.pipelines[d.pipeline as usize].kind
                else {
                    unreachable!("the checker checked the kind");
                };
                let Some(variant) = variants.get(formats) else {
                    draw_err = Some(Error::Gpu(format!(
                        "`{}` has no pipeline for its targets {formats:?}",
                        self.pipelines[d.pipeline as usize].name
                    )));
                    break;
                };
                rp.set_pipeline(variant);
                cur_pipeline = Some(d.pipeline);
                counters.pipelines += 1;
            }
            rp.set_bind_group(bind_group, offset.as_slice());
            counters.bind_groups += 1;
            counters.draw_calls += 1;
            counters.draws += match d.how {
                DrawHow::Multi { count, .. } => u64::from(count),
                _ => 1,
            };
            let mut index = |rp: &mut wrela_gpu::RenderPass<'_>, indices: u32, at: u32| {
                if cur_index != Some((indices, at)) {
                    rp.set_index_buffer(self.buffer(indices), u64::from(at));
                    cur_index = Some((indices, at));
                }
            };
            match d.how {
                _ if empty => {}
                DrawHow::Direct { vertices, instances } => rp.draw(0..vertices, 0..instances),
                DrawHow::Indirect { buffer, offset } => {
                    rp.draw_indirect(self.buffer(buffer), u64::from(offset));
                }
                DrawHow::IndexedIndirect { indices, at, buffer, offset } => {
                    index(&mut rp, indices, at);
                    rp.draw_indexed_indirect(self.buffer(buffer), u64::from(offset));
                }
                DrawHow::Indexed {
                    indices,
                    at,
                    count,
                    instances,
                    first,
                    base_vertex,
                    first_instance,
                } => {
                    index(&mut rp, indices, at);
                    rp.draw_indexed(
                        first..first + count,
                        base_vertex,
                        first_instance..first_instance + instances,
                    );
                }
                DrawHow::Multi { indices, buffer, offset, count } => match indices {
                    Some([h, at]) => {
                        index(&mut rp, h, at);
                        rp.multi_draw_indexed_indirect(
                            self.buffer(buffer),
                            u64::from(offset),
                            count,
                        );
                    }
                    None => rp.multi_draw_indirect(self.buffer(buffer), u64::from(offset), count),
                },
            }
        }
        drop(rp);
        prepared.clear();
        self.draw_scratch = prepared;
        self.label_scratch = named;
        if let Some(err) = draw_err {
            return Err(err);
        }
        // A counting run's indirect draws: each one's arguments copied, after its pass, into the
        // flag's buffer, read back with the tallies (`drawn frame` lines): how many vertices and
        // instances each drew, which tools/cost prices.
        let copies: Vec<(u32, u32, u64, u64)> = match &mut self.debug_flag {
            Some(f) if f.words > f.tally => {
                let mut out = Vec::new();
                for item in &items {
                    let PassItem::Draw(d) = item else { continue };
                    let (buffer, offset, indexed) = match d.how {
                        DrawHow::Indirect { buffer, offset } => (buffer, offset, false),
                        DrawHow::IndexedIndirect { buffer, offset, .. } => (buffer, offset, true),
                        _ => continue,
                    };
                    let slot = f.drawn.len() as u64;
                    if slot >= DRAWN_MOST {
                        break;
                    }
                    f.drawn.push((d.pipeline, Arc::from(label), indexed));
                    let bytes = if indexed { 20 } else { 16 };
                    out.push((buffer, offset, bytes, 4 * (f.tally + DRAWN_WORDS * slot)));
                }
                out
            }
            _ => Vec::new(),
        };
        if let Some(f) = &self.debug_flag {
            for (buffer, offset, bytes, at) in copies {
                encoder.copy_buffer_to_buffer(
                    self.buffer(buffer),
                    u64::from(offset),
                    &f.buffer,
                    at,
                    bytes,
                );
            }
        }
        self.counters.add(&counters);
        self.encoder = Some(encoder);
        Ok(())
    }

}
