//! The GPU side: carries out decoded commands on the machine's own GPU API (`wrela_gpu`: Metal
//! or Vulkan), headless.
//!
//! The "screen" is an offscreen [`wrela_abi::manifest::SCREEN_FORMAT`] texture that can be read
//! back. How commands map to the GPU (the browser runtime's decoder does the same with WebGPU):
//!
//! - Work is recorded into one pending command encoder and submitted ("flushed") at the end of
//!   a pass on the screen, before a large upload (so earlier work sees the old contents), before
//!   a readback, and at the end of each call. Smaller buffer and texture writes use ordered
//!   copies from an upload ring. Each dispatch gets its own compute pass.
//! - A pass's draws are collected and recorded into one render pass when it ends (`Present` or
//!   `EndPass`), since a pass can span batches. A pass that may join the one before (`join`), and
//!   begins right after it ended on the same targets, keeping what's in them, under the same
//!   label (a `Label` between ends the first), runs as part of it, unless the timing is serial:
//!   on a tile-based GPU each pass stores its targets to memory and the next loads them back.
//!   Only a pass the program marks: a pass's geometry is binned before its tiles are drawn, so
//!   two heavy passes made one wait longer than they save.
//! - A render pipeline is made at load for each of its manifest's `targets` (the passes the
//!   program draws it in): the screen's or a texture's colour format, and a depth format or
//!   none. With depth, a fragment is kept where its depth is less than what's there, which it
//!   replaces.
//! - Uniform bytes go into a ring buffer bound with dynamic offsets (aligned to the device's
//!   offset alignment, 256 by default). The ring is staged on the CPU and written just before
//!   each flush, so every command in a submission has its own slice. It grows (after a flush)
//!   when one submission needs more than it holds.
//! - Bind group 0 of each pipeline is made from the manifest: the uniform block (dynamic offset)
//!   and the bindings, in order. Bind groups are cached per (pipeline, bindings), until one of
//!   their resources is destroyed.
//! - Destroying a resource drops this host's reference to it; `wrela_gpu` keeps it alive for
//!   work already recorded.
//!
//! Commands arrive decoded, sequenced and checked ([`wrela_abi::check`]); an error the GPU
//! reports here (Vulkan's validation layer, a failed command buffer) is a host bug, reported as
//! [`Error::Gpu`].

use crate::Timing;
use crate::error::{Error, Result};
use crate::program::Executor;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use wrela_abi::hash::StateHash;
use wrela_abi::manifest::{
    BindingKind, Blend, Cull, DepthBias, DepthState, Manifest, ResourceBinding, Stage, UniformSpace,
};
use wrela_abi::stream::{
    self, Binding, Command, Compare, Opcode, Pass, TexelRect, TextureFormat, TextureKind, View,
};

mod calibrate;
mod dispatch;
mod pipelines;
mod present;
mod readback;
mod resources;
#[cfg(test)]
mod strict_ops;
mod telemetry;
#[cfg(test)]
mod tests;

pub use calibrate::keep_clocked;
#[cfg(test)]
use calibrate::measured_unit;
use calibrate::{Warmer, ensure_unit};
pub(crate) use dispatch::Queued;
use dispatch::*;
pub use pipelines::SharedGpuPool;
pub(crate) use pipelines::{Builder, Pipeline, Ready, layout_entries, pipeline_key};
use pipelines::*;
use present::{Presenter, draw_presented, present_pipeline};
use readback::*;
use resources::*;
pub use telemetry::{Counters, GpuTiming, TallyRow, frame_gaps, frame_spans};
use telemetry::*;

/// The screen's format: `SCREEN_FORMAT` (rgba8unorm).
const SCREEN_FORMAT: TextureFormat = wrela_gpu::SCREEN_FORMAT;

/// The feature bits a program sees (`wrela_abi::Limits::features`) of a device with these
/// features: the required ones, and the rest only where `kept` (test mode's mask: a program's
/// fallback paths, measured).
fn feature_bits(features: &wrela_gpu::Features, kept: impl Fn(&str) -> bool) -> u32 {
    wrela_abi::FEATURES
        .iter()
        .filter(|name| features.has(name))
        .filter_map(|name| {
            let bit = wrela_abi::feature_bit(name)?;
            (bit & wrela_abi::REQUIRED_FEATURES != 0 || kept(name)).then_some(bit)
        })
        .fold(0, |a, b| a | b)
}

struct Screen {
    texture: wrela_gpu::Texture,
    view: wrela_gpu::TextureView,
    /// `rgba8unorm` (SDR), or `rgba16float` (HDR: linear, 1.0 SDR white).
    format: TextureFormat,
    width: u32,
    height: u32,
}

/// Whether an error the GPU reported is the device lost (as either backend says it, or a
/// hang that ended its work).
fn says_lost(e: &Error) -> bool {
    let s = e.to_string();
    s.contains("lost the device")
        || s.contains("device was lost")
        || s.contains("device lost")
        || s.contains("Device is invalid")
        || s.contains("Hang")
}

pub(crate) struct Gpu {
    counters: Counters,
    /// The longest any submission holding a pass may take on the GPU (ms): `crate::step`'s
    /// limit, AGENTS.md's 50 ms. A pass is cut into pieces of at most a quarter of it by what its
    /// draws took before; a piece measured over it ends the run.
    line_ms: f64,
    /// What each label's draws cost, learned from the pieces measured.
    costs: HashMap<Arc<str>, Cost>,
    /// A split forced on passes (`WRELA_GPU_SPLIT`, for tests and measures): the label it's
    /// forced on (every label, `None`) and how many pieces.
    forced: Option<(Option<String>, u32)>,
    /// The submissions not yet measured, oldest first.
    jobs: std::collections::VecDeque<Job>,
    /// The piece the next submission holds alone, or the light passes it holds.
    job_piece: Option<Piece>,
    job_light: Vec<Piece>,
    /// Timestamps of pieces measured alone (where the device has them and no timer stamps
    /// passes): a ring of query pairs, the next slot, and the slot the next submission's piece
    /// holds. The guard judges a piece over the line by its pass's own time from these.
    stamps: Option<Stamps>,
    stamp_next: u32,
    /// Which slots a piece not yet measured holds: never given another before it's read.
    stamp_held: Vec<bool>,
    job_stamp: Option<u32>,
    /// Every measured job's piece and time, for tests.
    #[cfg(test)]
    measured: Vec<(Option<Piece>, f64)>,
    /// What the submission being recorded holds, and how many submissions have been made.
    queued: Queued,
    submissions: u64,
    /// The most any submission has held: its commands, and (apart) its summed bound.
    largest: Queued,
    /// What it was made with, kept to make it again on a new device when this one is lost
    /// (`Gpu::recover`): the build, how it times, and each live resource's making.
    manifest: Manifest,
    shaders: Vec<Arc<[u8]>>,
    timing: Timing,
    made: HashMap<u32, Made>,
    device: wrela_gpu::Device,
    limits: wrela_gpu::Limits,
    align: u64,
    pipelines: Vec<Pipeline>,
    /// Each pipeline's key (`pipeline_key`): a hot reload keeps a pipeline whose manifest entry
    /// and WGSL are the same.
    pipeline_keys: Vec<u64>,
    /// Pipelines no running build uses, by key, kept for the next: those another build was
    /// got ready with (`std::reload::prepare`; `true`), kept until it starts or is let go, and
    /// the last build's that the running one doesn't use (`false`), kept until the next swap.
    spare: HashMap<u64, (Pipeline, bool)>,
    /// How many pipelines it has built, here or on a [`Builder`]'s thread: for a test or a
    /// timing of what a swap built.
    built: Arc<AtomicUsize>,
    /// The wall time it has spent building the builds' pipelines it took (ms), all threads at
    /// once: a load's pipeline creation, as `--cpu` reports it.
    build_ms: f64,
    /// Whether each pipeline it builds is reported on stderr ([`crate::pipeline_report`]).
    report: bool,
    resources: HashMap<u32, Resource>,
    /// Each pipeline's cached bind groups, by the bindings they hold.
    bind_groups: Vec<HashMap<Arc<[Binding]>, wrela_gpu::BindGroup>>,
    /// For each resource, the cached bind groups it's in: destroying it drops them.
    bound_in: HashMap<u32, HashSet<BindGroupKey>>,
    /// Handles destroyed, with the frame and the call they were destroyed in, so a command that
    /// names one after says when it went (`no_buffer`); the oldest forgotten past `GONE_KEPT`.
    gone: HashMap<u32, (usize, usize)>,
    /// The uniform ring, bound with dynamic offsets, and the upload ring.
    ring: Ring,
    upload: Ring,
    encoder: Option<wrela_gpu::CommandEncoder>,
    pass: Option<OpenPass>,
    /// A pass that ended, not yet recorded: the next pass continues it if it begins on the same
    /// targets, keeps them (`Pass::joins`) and has the same label, with no `Label` between.
    ended: Option<OpenPass>,
    screen: Option<Screen>,
    /// The screen's format, and that of the screen made next ([`Gpu::show_screen`]):
    /// [`SCREEN_FORMAT`], or `rgba16float` once the program asks HDR and is let have it.
    screen_format: TextureFormat,
    /// Reused between buffer reads: mapping is finished before the next copy uses it. A build
    /// that retires lets it go.
    buffer_readback: Option<wrela_gpu::Buffer>,
    /// Reused between captures of the screen and of passes' targets: mapping is finished before
    /// the next copy uses it. A build that retires lets it go.
    image_readback: Option<wrela_gpu::Buffer>,
    /// Each label's pass's target, the last pass of that label that drew into a texture: its
    /// colour, else its depth, as (texture, level, layer) ([`Gpu::read_target`], a test's
    /// golden of a pass).
    labelled: HashMap<Arc<str>, (u32, u32, u32)>,
    /// The labels in `labelled`, in the order their passes last drew: a comparison's order.
    labelled_order: Vec<Arc<str>>,
    /// Last storage texture written by each compute pass label (for gated `--aov-dir` export).
    labelled_storage: HashMap<Arc<str>, Vec<u32>>,
    /// Live `vram_alias` transient/reusable GPU texture pool keyed by descriptor.
    transient_tex_pool: HashMap<([u32; 3], TextureFormat, bool, bool, TextureKind, u32), Vec<wrela_gpu::Texture>>,
    /// Live `vram_alias` transient/reusable GPU buffer pool keyed by byte size.
    transient_buf_pool: HashMap<u32, Vec<wrela_gpu::Buffer>>,
    /// Cumulative bytes reused from the live `vram_alias` transient resource pool.
    vram_alias_reused_bytes: u64,
    /// The program's asks for a label's time (`std::gpu::timed`) not yet answered.
    asked: Vec<Ask>,
    /// The program's settled reads (`std::gpu::read_settled`) not yet answered, in the order
    /// asked.
    settling: Vec<Settling>,
    /// `WRELA_READS_AFTER`: a settled read is answered this many frames after the frame that
    /// asked it, no sooner and no later (its work waited for), so a run's readbacks fall on the
    /// same frames every time and a judge's meshes settle in as few frames as it says; `None`
    /// (unset) answers each once the GPU has done its work, as a game's run does.
    reads_after: Option<usize>,
    /// `WRELA_EMPTY_WORK=N`: from frame `N` on, every dispatch is recorded with no groups and
    /// every draw left out, its passes kept as they are: a frame's span is then what submitting
    /// and scheduling its passes cost alone, the schedule floor. The frames before it run whole (a start's checks read their work back), and after it
    /// every buffer keeps what it last held, so the program makes the passes it made then. The
    /// picture is nothing; only a measurement of time reads such a run.
    empty_from: Option<usize>,
    /// The calls ended so far: a timing's call, and an ask's.
    calls: usize,
    /// The display's guard: how far behind the GPU is on this run's frames.
    behind: Behind,
    /// The GPU's check of indirect dispatches' groups (`crate::step`).
    indirect: crate::step::Indirect,
    timer: Option<Timer>,
    /// The name the program gave the passes and dispatches after it in this frame (`Label`).
    label: Option<Arc<str>>,
    /// Whether that name was given since the last pass or dispatch: a screen pass takes it then,
    /// and else ends it (named `screen pass`), so its time is never summed into the label of
    /// the work before it.
    label_fresh: bool,
    /// The label of the timed compute run the encoder has open (`CommandEncoder::
    /// timed_compute_open`): a timed span's dispatches of one label in a row are timed as one
    /// run, with no encoder of their own each.
    timed_run: Option<Arc<str>>,
    frame: usize,
    /// A debug build's: the flag its pipelines' bounds checks set (the manifest's
    /// `debug_flag`), read after each frame.
    debug_flag: Option<DebugFlag>,
    /// The limits the program sees (`wrela.limit`), with its optional features
    /// ([`feature_bits`]) and, with subgroups, their sizes.
    program_limits: wrela_abi::Limits,
    /// Per-instance peak GPU memory tracked across this `Gpu` (isolated from other slots sharing
    /// the same `SharedGpuPool` device).
    vram_peak_bytes: u64,
    /// The window the screen is shown in, when there is one ([`Gpu::attach_window`]).
    presenter: Option<Presenter>,
    /// How the program last asked to show the screen (`ConfigureScreen`), done between frames.
    screen_asked: Option<(bool, bool)>,
    /// Whether an offscreen screen goes HDR when asked (a test's `hdr=1`): else it stays SDR.
    offscreen_hdr: bool,
    /// Keeps this device clocked while the program works on the CPU (`--keep-clocked`).
    warmer: Option<Warmer>,
    /// The frame at whose end the device is reported lost (`WRELA_GPU_LOSE_AT`), if one is
    /// given: how a lost device's handling is tested on a machine whose GPU can't be made to
    /// lose it safely.
    lose_at: Option<usize>,
    /// Most recent complete frame's GPU tally rows (race-free per-slot snapshot for `--serve`).
    last_tallies: Vec<TallyRow>,
    /// Optional shared GPU device + compiled pipeline cache (used by `wrela-host --serve`).
    shared_pool: Option<Arc<SharedGpuPool>>,
}

/// Adaptive physical VRAM budget (MiB) exposed to programs via `std::gpu::limits().vram_budget_mib`:
/// - `WRELA_VRAM_MIB` overrides for testing constrained tiers (e.g. `256`, `512`, `1024`).
/// - Strict core / small-buffer adapters (`max_buffer_size <= 256 MiB`) -> 256 MiB tier.
/// - Integrated GPUs on <= 20 GiB unified-memory hosts -> 512 MiB tier.
/// - Discrete GPUs and > 20 GiB unified-memory workstations -> 1024 MiB tier.
pub(crate) fn vram_budget_mib_for(
    info: &wrela_gpu::AdapterInfo,
    limits: &wrela_gpu::Limits,
) -> u32 {
    if let Ok(raw) = std::env::var("WRELA_VRAM_MIB")
        && let Ok(v) = raw.trim().parse::<u32>()
        && v >= 128
    {
        return v;
    }
    if limits.max_buffer_size <= 256 * 1024 * 1024 {
        return 256;
    }
    if info.device_type == wrela_gpu::DeviceType::IntegratedGpu {
        let low_unified = crate::system_memory_mb().is_none_or(|(total_mb, _)| total_mb <= 20_480);
        if low_unified {
            return 512;
        }
    }
    1024
}

/// The limits a program sees, from the device's.
pub(crate) fn limits_of(l: &wrela_gpu::Limits) -> wrela_abi::Limits {
    let clamp = |x: u64| u32::try_from(x).unwrap_or(u32::MAX);
    wrela_abi::Limits {
        max_texture_size: l.max_texture_dimension_2d,
        max_buffer_size: clamp(l.max_buffer_size.min(l.max_storage_buffer_binding_size)),
        max_storage_buffers_per_stage: l.max_storage_buffers_per_shader_stage,
        max_uniform_buffer_binding_size: clamp(l.max_uniform_buffer_binding_size),
        max_workgroup_storage_size: l.max_compute_workgroup_storage_size,
        max_workgroup_invocations: l.max_compute_invocations_per_workgroup,
        max_workgroup_size: l.max_compute_workgroup_size,
        max_workgroups_per_dimension: l.max_compute_workgroups_per_dimension,
        ..wrela_abi::Limits::HERE
    }
}

/// Waits for the device to finish its work, counted as time blocked on the GPU
/// ([`crate::cpu_time`]).
fn wait(device: &wrela_gpu::Device) {
    crate::cpu_time::blocked(|| device.wait(device.submitted()));
}

/// Opens the machine's GPU (`wrela_gpu`: Metal, or Vulkan) with its optional features (those
/// `keep` names, or all), as the browser runtime asks for them: the program sees the GPU's real
/// limits (`wrela.limit`). A hardware GPU (a discrete one before an integrated one), never a
/// software one (Mesa's llvmpipe is a Vulkan device too) unless `WRELA_ALLOW_SOFTWARE` says so.
pub fn open_device(label: &str, keep: Option<Vec<String>>) -> Result<wrela_gpu::Device> {
    let device = wrela_gpu::Device::open(&wrela_gpu::DeviceOptions {
        label: label.to_string(),
        allow_software: crate::software_allowed(),
        features: keep,
        core_only: crate::webgpu_core_only(),
    })
    .map_err(|e| Error::Gpu(e.0))?;
    let info = device.info();
    admits(&info.name, info.device_type, crate::software_allowed())?;
    Ok(device)
}

/// `wrela-host --adapter`: the machine's GPU as `wrela_gpu` opens it: its name, driver, features
/// (one a line, WebGPU's names) and limits (one a line).
pub fn adapter_report() -> Result<String> {
    use std::fmt::Write as _;
    let device = open_device("adapter", None)?;
    let info = device.info();
    let mut s = String::new();
    let _ = writeln!(s, "adapter {} ({:?}, {:?})", info.name, info.backend, info.device_type);
    let _ = writeln!(s, "driver {} {}", info.driver, info.driver_info);
    let _ = writeln!(s, "subgroups {} to {}", info.subgroup_min_size, info.subgroup_max_size);
    s.push_str(&device.report());
    let _ = writeln!(s, "\nfeatures");
    for name in &device.features().0 {
        let _ = writeln!(s, "  {name}");
    }
    let _ = writeln!(s, "\nlimits");
    let limits = format!("{:#?}", device.limits());
    for line in limits.lines().filter(|l| l.starts_with("    ")) {
        let _ = writeln!(s, "  {}", line.trim().trim_end_matches(','));
    }
    Ok(s)
}

/// Whether a device of `kind` may run a build: a hardware GPU always, a software one (`Cpu`)
/// only where `software` allows it, and a virtual or unknown one never.
fn admits(name: &str, kind: wrela_gpu::DeviceType, software: bool) -> Result<()> {
    match kind {
        wrela_gpu::DeviceType::IntegratedGpu | wrela_gpu::DeviceType::DiscreteGpu => Ok(()),
        wrela_gpu::DeviceType::Cpu if software => Ok(()),
        wrela_gpu::DeviceType::Cpu => Err(Error::Gpu(format!(
            "hardware GPU required; {name} reports {kind:?} (set {}=1 to run on it: its timings are a CPU's)",
            crate::ALLOW_SOFTWARE
        ))),
        _ => Err(Error::Gpu(format!("hardware GPU required; {name} reports {kind:?}"))),
    }
}

/// A texture made as `desc` says (2D, one level and one layer: a pass's target), and its view.
fn attachment(
    device: &wrela_gpu::Device,
    desc: &wrela_gpu::TextureDesc<'_>,
) -> (wrela_gpu::Texture, wrela_gpu::TextureView) {
    let texture = device.create_texture(desc);
    let view = texture.create_view(&wrela_gpu::ViewDesc {
        dimension: wrela_gpu::ViewDimension::D2,
        base_level: 0,
        level_count: Some(1),
        base_layer: 0,
        layer_count: Some(1),
    });
    (texture, view)
}

impl Gpu {
    /// The device lost (`e` says how): a new one, every pipeline built again, every buffer,
    /// texture and sampler made again at its handle and size (zeroed: what the GPU and the
    /// program wrote is gone), the screen again at its size, and the epoch one more
    /// (`std::gpu::device_epoch`): the program writes again what it holds and builds its
    /// caches as on its first frame. A window's surface is made again on the new device at its
    /// size (the old one let go first: a window holds one swapchain), and the screen as the
    /// program last asked (HDR, Display P3) is asked again.
    fn recover(&mut self, e: &Error) -> Result<()> {
        let began = std::time::Instant::now();
        let mut fresh = Gpu::new(&self.manifest, &self.shaders, self.timing, self.report)?;
        if let Some(p) = self.presenter.take() {
            let (window, config, next_id) = (p.window.clone(), p.config, p.next_id);
            drop(p);
            fresh.attach_window(window, config.width, config.height, config.present)?;
            // The new surface's ids follow the old one's (the window's pacing reads them rising).
            if let Some(q) = &mut fresh.presenter {
                (q.id_base, q.next_id) = (next_id, next_id);
            }
        }
        let mut made: Vec<(u32, Made)> = self.made.iter().map(|(&h, &m)| (h, m)).collect();
        made.sort_by_key(|&(h, _)| h);
        for (h, m) in made {
            match m {
                Made::Buffer { size } => fresh.create_buffer(h, size),
                Made::Texture { size, format, writable, transient, kind, levels } => {
                    fresh.create_texture(h, size, format, writable, transient, kind, levels)
                }
                Made::Sampler { linear, repeat, compare, mip_linear, anisotropy } => {
                    fresh.create_sampler(h, linear, repeat, compare, mip_linear, anisotropy)
                }
            }
        }
        // In the plain format: a screen asked HDR becomes so again at the frame's end
        // (`show_screen`), its pipelines' variants built on the new device.
        if let Some(s) = &self.screen {
            fresh.make_screen(s.width, s.height);
        }
        let bits = self.program_limits.screen;
        if bits != 0 {
            fresh.screen_asked = Some((bits & 1 != 0, bits & 2 != 0));
        }
        fresh.frame = self.frame;
        fresh.calls = self.calls;
        fresh.labelled = std::mem::take(&mut self.labelled);
        fresh.labelled_order = std::mem::take(&mut self.labelled_order);
        fresh.asked = std::mem::take(&mut self.asked);
        // A settled read's copy was on the lost device: it says so, on the next call.
        fresh.settling = std::mem::take(&mut self.settling)
            .into_iter()
            .map(|s| Settling { lost: true, ..s })
            .collect();
        // An ask not yet answered times its label's work on the new device: the program's own
        // timer (`ask_time`) is made again there, and each ask starts at what that timer has
        // noted (the old timer's count means nothing to it).
        if fresh.timer.is_none()
            && fresh.asked.iter().any(|a| a.time.is_none())
            && fresh.device.features().has("timestamp-query")
        {
            fresh.timer = Some(Timer::new(&fresh.device, false, false));
        }
        if let Some(t) = &fresh.timer {
            for a in fresh.asked.iter_mut().filter(|a| a.time.is_none()) {
                a.from = t.noted;
            }
        }
        fresh.screen_asked = self.screen_asked.or(fresh.screen_asked);
        fresh.offscreen_hdr = self.offscreen_hdr;
        fresh.program_limits.screen = self.program_limits.screen;
        fresh.program_limits.headroom = self.program_limits.headroom;
        fresh.program_limits.epoch = self.program_limits.epoch + 1;
        fresh.submissions = self.submissions;
        // What passes cost is the scene's, not the device's.
        fresh.costs = std::mem::take(&mut self.costs);
        fresh.line_ms = self.line_ms;
        if let (Some(old), Some(new)) = (&mut self.timer, &mut fresh.timer) {
            new.results = std::mem::take(&mut old.results);
        }
        eprintln!(
            "wrela-host: {e}\nwrela-host: the device was made again at frame {} (epoch {}): {} buffers, textures and samplers, zeroed, in {:.0} ms",
            self.frame,
            fresh.program_limits.epoch,
            fresh.made.len(),
            began.elapsed().as_secs_f64() * 1000.0
        );
        *self = fresh;
        Ok(())
    }

    /// [`Gpu::end_frame`] on this device.
    fn end_frame_on_device(&mut self) -> Result<()> {
        self.record_ended()?;
        let mut encoder = self.take_encoder();
        self.indirect.end_frame(&self.device, &mut encoder);
        self.copy_flag(&mut encoder);
        self.encoder = Some(encoder);
        self.flush()?;
        self.upload.shrink_if_over(&self.device, UPLOAD_RING_CAP);
        self.record_vram_peak();
        self.flag_submitted();
        self.behind.submitted(&self.device);
        self.collect()?;
        self.calls += 1;
        // A loss on demand (`WRELA_GPU_LOSE_AT=<frame>`), reported as a real one is: the
        // host's handling of it is tested so.
        if self.lose_at == Some(self.frame) && self.program_limits.epoch == 0 {
            self.device.lose();
        }
        self.check_errors()?;
        self.behind.check(&self.device)?;
        self.indirect.read(&self.device)?;
        self.check_debug_flag()?;
        self.show_screen()
    }
}

impl Executor for Gpu {
    fn begin_frame(&mut self) {
        self.label = None;
    }

    fn execute(&mut self, cmd: &Command<'_>) -> Result<()> {
        // A pass that ended waits only for one that may continue it: a `Label` records it too,
        // since a pass joins only one of its own label.
        if let Some(ended) = &self.ended {
            match cmd {
                Command::BeginPass(next) if next.joins(&ended.pass) => {}
                Command::EndPass if self.pass.is_some() => {}
                c if c.opcode().in_pass() && self.pass.is_some() => {}
                _ => self.record_ended()?,
            }
        }
        match cmd {
            Command::CreateBuffer { handle, size } => self.create_buffer(*handle, *size),
            Command::CreateTexture {
                handle,
                width,
                height,
                format,
                writable,
                transient,
                kind,
                layers,
                levels,
            } => self.create_texture(
                *handle,
                [*width, *height, *layers],
                *format,
                *writable,
                *transient,
                *kind,
                *levels,
            ),
            Command::CreateSampler { handle, linear, repeat, compare, mip_linear, anisotropy } => {
                self.create_sampler(*handle, *linear, *repeat, *compare, *mip_linear, *anisotropy)
            }
            Command::WriteBuffer { handle, offset, data } => {
                return self.write_buffer(*handle, *offset, data);
            }
            Command::WriteTexture { handle, level, layer, x, y, width, height, data } => {
                return self.write_texture(
                    *handle,
                    *level,
                    *layer,
                    [*x, *y],
                    [*width, *height],
                    data,
                );
            }
            Command::CopyTexture { source, destination } => self.copy_texture(source, destination),
            Command::CopyTextureToBuffer { source, buffer, offset, bytes_per_row } => {
                self.copy_rows(source, *buffer, *offset, *bytes_per_row, true)
            }
            Command::CopyBufferToTexture { buffer, offset, bytes_per_row, destination } => {
                self.copy_rows(destination, *buffer, *offset, *bytes_per_row, false)
            }
            Command::SetScissor { x, y, width, height } => {
                self.pass_item(PassItem::Scissor([*x, *y, *width, *height]))
            }
            // Done between frames ([`Gpu::show_screen`]).
            Command::ConfigureScreen { hdr, gamut } => {
                self.screen_asked = Some((*hdr, *gamut == 1));
            }
            Command::SetViewport { rect: [x, y, w, h], min_depth, max_depth } => {
                self.pass_item(PassItem::Viewport([*x, *y, *w, *h, *min_depth, *max_depth]))
            }
            Command::DrawIndexed {
                pipeline,
                indices,
                index_offset,
                index_count,
                instances,
                first_index,
                base_vertex,
                first_instance,
                bindings,
                uniforms,
                ..
            } => {
                // Its ranges' ends are `u32`s, as a draw takes them.
                if first_instance.checked_add(*instances).is_none() {
                    return Err(Error::command(
                        cmd.opcode(),
                        format!(
                            "{instances} instances from {first_instance} run past instance {}",
                            u32::MAX
                        ),
                    ));
                }
                if first_index.checked_add(*index_count).is_none() {
                    return Err(Error::command(
                        cmd.opcode(),
                        format!(
                            "{index_count} indices from {first_index} run past index {}",
                            u32::MAX
                        ),
                    ));
                }
                let how = DrawHow::Indexed {
                    indices: *indices,
                    at: *index_offset,
                    count: *index_count,
                    instances: *instances,
                    first: *first_index,
                    base_vertex: *base_vertex,
                    first_instance: *first_instance,
                };
                self.draw(*pipeline, how, bindings, uniforms);
            }
            Command::MultiDrawIndirect {
                pipeline,
                indices,
                arguments,
                offset,
                count,
                count_buffer,
                bindings,
                uniforms,
                ..
            } => {
                if *count_buffer != stream::NONE {
                    return Err(Error::command(
                        cmd.opcode(),
                        "a draw count read from a buffer isn't supported: give the count",
                    ));
                }
                let how = DrawHow::Multi {
                    indices: indices.map(|[h, at, _]| [h, at]),
                    buffer: *arguments,
                    offset: *offset,
                    count: *count,
                };
                self.draw(*pipeline, how, bindings, uniforms);
            }
            Command::CopyBuffer {
                source,
                source_offset,
                destination,
                destination_offset,
                size,
            } => {
                self.copy_buffer(*source, *source_offset, *destination, *destination_offset, *size)
            }
            Command::Dispatch { pipeline, groups, bindings, uniforms } => {
                return self.dispatch(*pipeline, Ok(*groups), bindings, uniforms);
            }
            Command::DispatchIndirect { pipeline, arguments, offset, most, bindings, uniforms } => {
                return self.dispatch(
                    *pipeline,
                    Err((*arguments, *offset, *most)),
                    bindings,
                    uniforms,
                );
            }
            Command::BeginScreenPass { clear } => {
                if !self.label_fresh {
                    self.label = None;
                }
                self.begin_pass(Pass::one(stream::SCREEN, false, *clear))
            }
            // Its room in the submission is made where it's recorded (`Gpu::record_piece`).
            Command::BeginPass(pass) => self.begin_pass(*pass),
            Command::Draw { pipeline, vertices, instances, bindings, uniforms } => {
                let how = DrawHow::Direct { vertices: *vertices, instances: *instances };
                self.draw(*pipeline, how, bindings, uniforms);
            }
            Command::DrawIndirect { pipeline, arguments, offset, bindings, uniforms } => {
                let how = DrawHow::Indirect { buffer: *arguments, offset: *offset };
                self.draw(*pipeline, how, bindings, uniforms);
            }
            Command::DrawIndexedIndirect {
                pipeline,
                indices,
                index_offset,
                arguments,
                offset,
                bindings,
                uniforms,
                ..
            } => {
                let how = DrawHow::IndexedIndirect {
                    indices: *indices,
                    at: *index_offset,
                    buffer: *arguments,
                    offset: *offset,
                };
                self.draw(*pipeline, how, bindings, uniforms);
            }
            Command::Present => return self.end_pass(Opcode::Present),
            Command::EndPass => return self.end_pass(Opcode::EndPass),
            Command::DestroyBuffer { handle }
            | Command::DestroyTexture { handle }
            | Command::DestroySampler { handle } => self.destroy(*handle),
            // Requests are the program's host's business (`program`), not the GPU's.
            Command::ReadBuffer { .. }
            | Command::ReadSettled { .. }
            | Command::StorageRead { .. }
            | Command::StorageWrite { .. }
            | Command::Fetch { .. }
            | Command::Post { .. }
            | Command::HostRequest { .. }
            | Command::Prepare { .. }
            | Command::Unprepare { .. }
            | Command::HandOver { .. }
            | Command::Timed { .. } => {}
            // The passes and dispatches after it share it; a name given again is kept.
            Command::Label { name } => {
                if self.label.as_deref() != Some(*name) {
                    self.label = Some(Arc::from(*name));
                }
                self.label_fresh = true;
            }
        }
        Ok(())
    }

    fn end_frame(&mut self) -> Result<()> {
        match self.end_frame_on_device() {
            Err(e) if says_lost(&e) => self.recover(&e),
            done => done,
        }
    }

    /// A program's ask for `label`'s time (`std::gpu::timed`): from it on, until it's answered,
    /// the passes and dispatches labelled `label` are timed, and nothing else is (outside a run
    /// timed from its start), so a frame that times nothing doesn't wait for its timestamps.
    /// Its answer is that work's alone, in the first call that has some: what the program
    /// recorded before the ask doesn't count, even in the same call.
    fn ask_time(&mut self, request: u32, label: &str) -> std::result::Result<(), String> {
        let timer = match &mut self.timer {
            Some(t) => t,
            None => {
                if !self.device.features().has("timestamp-query") {
                    return Err("this GPU can't time its work: it has no timestamp queries".into());
                }
                self.timer.insert(Timer::new(&self.device, false, false))
            }
        };
        let ask = Ask { request, label: label.to_string(), from: timer.noted, time: None };
        self.asked.push(ask);
        Ok(())
    }

    fn times(&mut self) -> Vec<(u32, std::result::Result<Vec<u8>, String>)> {
        let mut answered = Vec::new();
        // A call's work is all read back once it has ended.
        let ended = self.calls;
        self.asked.retain(|ask| match ask.time {
            Some((call, start, end)) if call < ended => {
                let nanos = (end - start).max(0.0);
                answered.push((ask.request, Ok(((nanos / 1000.0) as f32).to_le_bytes().to_vec())));
                false
            }
            _ => true,
        });
        answered
    }

    fn read_back(&mut self, handle: u32, offset: u32, size: u32) -> Result<Vec<u8>> {
        self.read_range(handle, offset, size)
    }

    /// Copies the range, after the work recorded so far, into a buffer of its own, and answers
    /// once its submission is done ([`Executor::settled`]): nothing waits for the GPU.
    fn read_settled(
        &mut self,
        request: u32,
        handle: u32,
        offset: u32,
        size: u32,
    ) -> Option<Result<Vec<u8>>> {
        if let Err(e) = self.record_ended() {
            return Some(Err(e));
        }
        let Some(Resource::Buffer(buffer)) = self.resources.get(&handle) else {
            return Some(Err(self.no_buffer(handle)));
        };
        let buffer = buffer.clone();
        let staging = readback_buffer(&self.device, u64::from(size.max(4)));
        let mut encoder = self.take_encoder();
        encoder.copy_buffer_to_buffer(&buffer, u64::from(offset), &staging, 0, u64::from(size));
        self.encoder = Some(encoder);
        self.settling.push(Settling {
            request,
            staging,
            size: u64::from(size),
            done_at: None,
            lost: false,
            frame: self.frame,
        });
        None
    }

    fn settled(&mut self) -> Vec<(u32, std::result::Result<Vec<u8>, String>)> {
        // At a fixed number of frames (`reads_after`): the reads due are waited for, the rest
        // held back though their work is done.
        let frame = self.frame;
        if let Some(after) = self.reads_after {
            let due = self
                .settling
                .iter()
                .filter(|s| !s.lost && frame >= s.frame + after)
                .filter_map(|s| s.done_at)
                .max();
            if let Some(at) = due {
                self.device.wait(at);
            }
        }
        let after = self.reads_after;
        let done = self.device.completed();
        let mut answered = Vec::new();
        self.settling.retain(|s| {
            let answer = if s.lost {
                Err("the device was lost before the read's work was done".to_string())
            } else {
                match s.done_at {
                    Some(at) if at <= done && after.is_none_or(|n| frame >= s.frame + n) => {
                        // Its submission is done: mapping it doesn't wait.
                        let mapped = align_to(s.size, wrela_gpu::COPY_BUFFER_ALIGNMENT)
                            .clamp(4, s.staging.size());
                        s.staging
                            .read(0, mapped)
                            .map(|bytes| bytes[..s.size as usize].to_vec())
                            .map_err(|e| e.0)
                    }
                    _ => return true,
                }
            };
            answered.push((s.request, answer));
            false
        });
        answered
    }

    fn limits(&self) -> wrela_abi::Limits {
        self.program_limits
    }

    /// Finishes the old build's work, forgets its resources, and takes the new build's
    /// pipelines. The device, the screen and the rings stay.
    fn reload(&mut self, manifest: &Manifest, shaders: &[Arc<[u8]>]) -> Result<()> {
        self.finish_build()?;
        self.take_build(manifest, shaders)
    }
}

impl Gpu {
    /// Opens the GPU and builds every pipeline. `shaders[i]` is pipeline `i`'s WGSL source.
    /// `timing` says whether passes are timed, and how; `report`, whether each pipeline built
    /// is reported on stderr ([`crate::pipeline_report`]).
    pub(crate) fn new<S: AsRef<[u8]>>(
        manifest: &Manifest,
        shaders: &[S],
        timing: Timing,
        report: bool,
    ) -> Result<Gpu> {
        let shared: Vec<Arc<[u8]>> = shaders.iter().map(|s| Arc::<[u8]>::from(s.as_ref())).collect();
        Self::new_with_pool(manifest, &shared, timing, report, None)
    }

    pub(crate) fn new_with_pool(
        manifest: &Manifest,
        shaders: &[Arc<[u8]>],
        timing: Timing,
        report: bool,
        shared_pool: Option<Arc<SharedGpuPool>>,
    ) -> Result<Gpu> {
        Self::new_with_pool_and_f16(
            manifest,
            shaders,
            &HashMap::new(),
            timing,
            report,
            shared_pool,
        )
    }

    pub(crate) fn new_with_pool_and_f16(
        manifest: &Manifest,
        shaders: &[Arc<[u8]>],
        f16_shaders: &HashMap<String, Arc<[u8]>>,
        timing: Timing,
        report: bool,
        shared_pool: Option<Arc<SharedGpuPool>>,
    ) -> Result<Gpu> {
        let timestamps = timing != Timing::Off;
        // Shaders are handed over as the target's own (`passthrough`): a build for another
        // machine can't run here.
        if manifest.target != wrela_abi::Target::HERE {
            return Err(Error::Gpu(format!(
                "this is a build for {}, and this machine runs {} (wrela build --target {})",
                manifest.target.name(),
                wrela_abi::Target::HERE.name(),
                wrela_abi::Target::HERE.name()
            )));
        }
        // Every optional feature wherever the device has it (timestamps too: a program may ask
        // for its work's time). `WRELA_FEATURES` (`none`, or a comma list of the ones to keep)
        // masks them, as test mode's `features=` does in a browser: the device is opened without
        // the masked ones, so its pipelines and commands are a device's without them, though the
        // GPU has them. Timestamps stay, which a profile's timing needs.
        let keep: Option<Vec<String>> = std::env::var("WRELA_FEATURES").ok().map(|v| {
            if v == "none" {
                Vec::new()
            } else {
                v.split(',').map(|f| f.trim().to_string()).collect()
            }
        });
        let kept = |name: &str| keep.as_ref().is_none_or(|k| k.iter().any(|x| x == name));
        let asked: Vec<String> = if crate::webgpu_core_only() {
            Vec::new()
        } else {
            wrela_abi::FEATURES
                .iter()
                .filter(|f| **f == "timestamp-query" || **f == "indirect-first-instance" || kept(f))
                .map(|f| f.to_string())
                .collect()
        };
        let device = match &shared_pool {
            Some(pool) => pool.device.clone(),
            None => open_device("wrela-host", Some(asked))?,
        };
        // Promote `f16_variant` pipelines when the adapter supports `shader-f16` (and not core-only).
        let (promoted_manifest, promoted_shaders);
        let (manifest, shaders) = if !crate::webgpu_core_only()
            && device.features().has("shader-f16")
            && !f16_shaders.is_empty()
            && manifest.pipelines.iter().any(|p| p.f16_variant.is_some())
        {
            let mut m = manifest.clone();
            let mut s = shaders.to_vec();
            for (idx, p) in m.pipelines.iter_mut().enumerate() {
                if let Some(v) = p.f16_variant.clone()
                    && let Some(bytes) = f16_shaders.get(&v.shader)
                {
                    p.shader = v.shader;
                    match (&mut p.stage, v.entry_points.as_slice()) {
                        (Stage::Compute { entry, .. }, [e]) => *entry = e.clone(),
                        (
                            Stage::Render { vertex_entry, fragment_entry, .. },
                            [ve, fe],
                        ) => {
                            *vertex_entry = ve.clone();
                            *fragment_entry = fe.clone();
                        }
                        _ => {}
                    }
                    if idx < s.len() {
                        s[idx] = Arc::clone(bytes);
                    }
                }
            }
            promoted_manifest = m;
            promoted_shaders = s;
            (&promoted_manifest, promoted_shaders.as_slice())
        } else {
            (manifest, shaders)
        };
        if timestamps && !device.features().has("timestamp-query") {
            return Err(Error::Gpu(format!("{} doesn't support timestamp-query", device.info().name)));
        }
        let indirect = crate::step::Indirect::new(&device)?;
        // Pipelines are compiled for their target's limits: a device with less of any can't run
        // them.
        let need = &manifest.target.limits().device;
        if let Some(short) = limits_of(device.limits()).short_of(need) {
            return Err(Error::Gpu(format!(
                "the device's {short} is less than the machine's that pipelines are compiled for ({})",
                device.info().name
            )));
        }

        // The guard's unit on this device (not in a test: each test opens its own device).
        if !cfg!(test) {
            ensure_unit(&device.info())?;
        }
        let limits = device.limits().clone();
        let info = device.info();
        let mut program_limits = limits_of(&limits);
        program_limits.features = feature_bits(device.features(), kept);
        program_limits.step_work = crate::step::step_work(wrela_abi::Target::HERE);
        program_limits.lane_work = wrela_abi::lane_work(
            program_limits.step_work,
            crate::step::width(wrela_abi::Target::HERE) as u32,
        );
        program_limits.vram_budget_mib = vram_budget_mib_for(&info, &limits);
        if program_limits.has("subgroups") {
            program_limits.subgroup_min_size = info.subgroup_min_size;
            program_limits.subgroup_max_size = info.subgroup_max_size;
        }
        let align = u64::from(
            limits
                .min_uniform_buffer_offset_alignment
                .max(limits.min_storage_buffer_offset_alignment),
        );
        let ring = Ring::new(&device, "uniform ring", RING_START);
        let upload = Ring::new(&device, "upload ring", u64::from(stream::UPLOAD_START));
        let timer = timestamps.then(|| Timer::new(&device, timing == Timing::Serial, true));
        let mut gpu = Gpu {
            counters: Counters::default(),
            line_ms: crate::step::limit_ms(),
            forced: forced_split(),
            costs: HashMap::new(),
            jobs: std::collections::VecDeque::new(),
            job_piece: None,
            job_light: Vec::new(),
            stamps: if device.features().has("timestamp-query") {
                device.create_query_set(2 * STAMP_RING).ok().map(|queries| {
                    let (resolved, readback) = query_buffers(&device, 2);
                    Stamps { queries, resolved, readback }
                })
            } else {
                None
            },
            stamp_next: 0,
            stamp_held: vec![false; STAMP_RING as usize],
            job_stamp: None,
            #[cfg(test)]
            measured: Vec::new(),
            queued: Queued::default(),
            submissions: 0,
            largest: Queued::default(),
            manifest: manifest.clone(),
            shaders: shaders.to_vec(),
            timing,
            made: HashMap::new(),
            device,
            limits,
            align,
            pipelines: Vec::new(),
            pipeline_keys: Vec::new(),
            spare: HashMap::new(),
            built: Arc::new(AtomicUsize::new(0)),
            build_ms: 0.0,
            report,
            resources: HashMap::new(),
            bind_groups: vec![HashMap::new(); manifest.pipelines.len()],
            bound_in: HashMap::new(),
            gone: HashMap::new(),
            ring,
            upload,
            encoder: None,
            pass: None,
            ended: None,
            screen: None,
            screen_format: SCREEN_FORMAT,
            buffer_readback: None,
            image_readback: None,
            labelled: HashMap::new(),
            labelled_order: Vec::new(),
            labelled_storage: HashMap::new(),
            transient_tex_pool: HashMap::new(),
            transient_buf_pool: HashMap::new(),
            vram_alias_reused_bytes: 0,
            asked: Vec::new(),
            settling: Vec::new(),
            empty_from: std::env::var("WRELA_EMPTY_WORK")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok()),
            reads_after: std::env::var("WRELA_READS_AFTER")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok())
                .filter(|n| *n > 0),
            calls: 0,
            behind: Behind::new(),
            indirect,
            timer,
            label: None,
            label_fresh: false,
            timed_run: None,
            frame: 0,
            debug_flag: None,
            program_limits,
            vram_peak_bytes: 0,
            presenter: None,
            screen_asked: None,
            offscreen_hdr: false,
            warmer: None,
            lose_at: std::env::var("WRELA_GPU_LOSE_AT").ok().and_then(|v| v.trim().parse().ok()),
            last_tallies: Vec::new(),
            shared_pool,
        };
        gpu.take_pipelines(manifest, shaders)?;
        gpu.warmer = Warmer::for_device(&gpu.device);
        Ok(gpu)
    }

    /// Makes the screen `width` x `height` in its format ([`Gpu::screen_format`]), a new, cleared
    /// texture.
    fn make_screen(&mut self, width: u32, height: u32) {
        let format = self.screen_format;
        let (texture, view) = attachment(
            &self.device,
            &wrela_gpu::TextureDesc {
                label: "screen",
                width,
                height,
                depth_or_layers: 1,
                levels: 1,
                dimension: wrela_gpu::TextureDimension::D2,
                format,
                usage: wrela_gpu::TextureUsage {
                    render: true,
                    copy_src: true,
                    ..Default::default()
                },
            },
        );
        self.screen = Some(Screen { texture, view, width, height, format });
    }

    /// The screen's format: what it is, or is made in once there's one.
    fn screen_format(&self) -> TextureFormat {
        self.screen_format
    }

    /// Makes the screen `width` x `height` (a new, cleared texture if the size changed).
    pub(crate) fn set_screen(&mut self, width: u32, height: u32) -> Result<()> {
        let max = self.limits.max_texture_dimension_2d;
        if width == 0 || height == 0 || width > max || height > max {
            return Err(Error::Gpu(format!(
                "a {width}x{height} screen is outside 1..={max} in each dimension"
            )));
        }
        if self.screen.as_ref().is_some_and(|s| (s.width, s.height) == (width, height)) {
            return Ok(());
        }
        self.make_screen(width, height);
        Ok(())
    }

    /// How the screen is shown now: `SCREEN_LIMIT`'s bits.
    pub(crate) fn screen_bits(&self) -> u32 {
        self.program_limits.screen
    }

    /// Lets an offscreen screen go HDR when the program asks (a test's `hdr=1`): else, with no
    /// window, it stays SDR in sRGB and the program's goldens with it.
    pub(crate) fn allow_offscreen_hdr(&mut self, on: bool) {
        self.offscreen_hdr = on;
    }

    /// Between frames: the screen shown as the program last asked (`ConfigureScreen`), as far as
    /// the window (or, offscreen, a test) allows. HDR, its screen is half floats, every render
    /// pipeline that draws it built for them first; then `screen_is` says what's done.
    fn show_screen(&mut self) -> Result<()> {
        let Some((hdr, p3)) = self.screen_asked.take() else { return Ok(()) };
        let device = self.device.clone();
        let (hdr, p3) = match &mut self.presenter {
            Some(p) => {
                let done = p.surface.set_space(hdr, p3);
                // The present pass draws the surface's frames: in their new format, if it moved.
                let sf = p.surface.surface_format();
                if sf != p.format {
                    let (pipeline, layout) = present_pipeline(&device, sf)?;
                    (p.pipeline, p.layout, p.format) = (pipeline, layout, sf);
                }
                done
            }
            None if self.offscreen_hdr => (hdr, p3),
            None => (false, false),
        };
        let format = if hdr { TextureFormat::Rgba16Float } else { SCREEN_FORMAT };
        if format != self.screen_format {
            // Every pipeline that draws the screen, built for its new format first; a screen not
            // made yet is made in it (`Gpu::set_screen`).
            self.screen_format = format;
            self.screen_variants()?;
            if let Some(screen) = &self.screen {
                let (w, h) = (screen.width, screen.height);
                self.screen = None;
                self.make_screen(w, h);
            }
        }
        self.program_limits.screen = u32::from(hdr) | u32::from(p3) << 1;
        if !hdr {
            self.program_limits.headroom = 1000;
        }
        Ok(())
    }

    /// Shows the screen in `window` from now on, `width` × `height`, presenting as `present`
    /// says: each frame, [`Gpu::present`] draws it into the window's next frame.
    pub(crate) fn attach_window(
        &mut self,
        window: Arc<dyn wrela_gpu::Window>,
        width: u32,
        height: u32,
        present: wrela_gpu::PresentMode,
    ) -> Result<()> {
        let gpu_err = |e: wrela_gpu::Error| Error::Gpu(e.0);
        let mut surface = self.device.create_surface(window.clone()).map_err(gpu_err)?;
        let config = wrela_gpu::SurfaceConfig { width, height, present, frames: 3 };
        surface.configure(&config).map_err(gpu_err)?;
        let format = surface.surface_format();
        let (pipeline, layout) = present_pipeline(&self.device, format)?;
        self.presenter = Some(Presenter {
            window,
            id_base: 0,
            next_id: 0,
            surface,
            format,
            config,
            pipeline,
            layout,
        });
        Ok(())
    }

    /// The window is now `width` × `height`.
    pub(crate) fn resize_window(&mut self, width: u32, height: u32) -> Result<()> {
        let Some(p) = &mut self.presenter else { return Ok(()) };
        if (p.config.width, p.config.height) == (width, height) || width == 0 || height == 0 {
            return Ok(());
        }
        p.config.width = width;
        p.config.height = height;
        p.surface.configure(&p.config).map_err(|e| Error::Gpu(e.0))
    }

    /// The frames the window showed since the last take: each one's id ([`Gpu::present`]) and
    /// when it reached the display.
    pub(crate) fn take_presented(&mut self) -> Vec<(u64, std::time::Instant)> {
        self.presenter
            .as_mut()
            .map(|p| {
                let base = p.id_base;
                p.surface.take_presented().into_iter().map(|(id, at)| (id + base, at)).collect()
            })
            .unwrap_or_default()
    }

    /// Draws the screen into the window's next frame and shows it: the frame's id (`None` when
    /// the window changed and the frame was skipped).
    pub(crate) fn present(&mut self) -> Result<Option<u64>> {
        self.flush()?;
        let device = self.device.clone();
        let (Some(p), Some(screen)) = (&mut self.presenter, &self.screen) else {
            return Ok(None);
        };
        let gpu_err = |e: wrela_gpu::Error| Error::Gpu(e.0);
        let frame = match p.surface.acquire() {
            Ok(f) => f,
            // The window changed under it: configured again, the frame is skipped.
            Err(_) => {
                return p.surface.configure(&p.config).map(|()| None).map_err(gpu_err);
            }
        };
        if self.program_limits.screen & 1 != 0 {
            self.program_limits.headroom = (p.surface.headroom().max(1.0) * 1000.0) as u32;
        }
        let cb = draw_presented(&device, &p.pipeline, &p.layout, &screen.view, &frame.view);
        device.submit_frame(vec![cb], &frame);
        let id = p.surface.present(frame).map_err(gpu_err)? + p.id_base;
        p.next_id = id + 1;
        Ok(Some(id))
    }

    /// How many times the device has been made again (`std::gpu::device_epoch`).
    pub(crate) fn device_epoch(&self) -> u32 {
        self.program_limits.epoch
    }

    /// Destroys the active `wgpu::Device` to trigger real WebGPU `device.lost` recovery.
    pub(crate) fn trigger_device_lost(&mut self) {
        self.device.trigger_device_lost();
    }

    /// A frame begins: no label carries over from the last one.
    pub(crate) fn set_frame(&mut self, frame: usize) {
        self.frame = frame;
        self.label = None;
    }

    /// What it did since the last take.
    pub(crate) fn take_counters(&mut self) -> Counters {
        std::mem::take(&mut self.counters)
    }

    pub(crate) fn take_timings(&mut self) -> Result<Vec<GpuTiming>> {
        self.flush()?;
        self.collect()?;
        Ok(self.timer.as_mut().map(|t| std::mem::take(&mut t.results)).unwrap_or_default())
    }

    /// The GPU's name, API, device type, PCI IDs and driver.
    pub(crate) fn adapter(&self) -> String {
        let info = self.device.info();
        format!(
            "{} ({:?}, {:?}, {:04x}:{:04x}; {}, {})",
            info.name,
            info.backend,
            info.device_type,
            info.vendor,
            info.device,
            info.driver,
            info.driver_info
        )
    }

    /// Reports (and clears) errors the GPU reported: a failed command buffer, a validation
    /// layer's message, a lost device.
    fn check_errors(&self) -> Result<()> {
        let errors = self.device.take_errors();
        if errors.is_empty() {
            return Ok(());
        }
        Err(Error::Gpu(errors.join("\n")))
    }

}
