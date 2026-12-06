//! The single WebGPU backend, built directly on `wgpu` 30.
//!
//! Runs standard WGSL modules on Metal (macOS) and Vulkan (Linux) with WebGPU validation,
//! optional `--webgpu-core-only` mode (`wgpu::Limits::default()`, `wgpu::Features::empty()`),
//! hardware timestamp clocks, transient attachments, and clean surface presentation.

use crate::{
    AdapterInfo, Backend, BindGroupEntry, BindingType, BufferCopy, BufferDesc, CLOCK_KEPT,
    ColorTarget, Compare, ComputePipelineDesc, DepthDesc, DeviceOptions, DeviceType, Error,
    Features, LayoutEntry, Limits, LoadOp, PassTimestamps, PresentMode, RenderPassDesc,
    RenderPipelineDesc, Resource, Result, SampleType, SamplerDesc, Stages, StoreOp,
    SubmissionIndex, SurfaceConfig, TextureCopy, TextureDesc, TextureDimension, TextureFormat,
    ViewDesc, ViewDimension, VramStats, VramTag, Window, lock,
};
use std::collections::{HashMap, VecDeque};
use std::future::Future;
use std::num::NonZeroU64;
use std::pin::pin;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Instant;
use wrela_abi::manifest::{Blend, Cull};

// ---- tiny stdlib executor -----------------------------------------------------------------------

struct ThreadWaker(std::thread::Thread);

impl Wake for ThreadWaker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(fut: F) -> F::Output {
    let waker = Waker::from(Arc::new(ThreadWaker(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut fut = pin!(fut);
    loop {
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(out) => return out,
            Poll::Pending => std::thread::park(),
        }
    }
}

/// Strips `enable subgroups;\n` when targeting wgpu/naga 30, which supports WGSL subgroup builtins
/// natively without parsing the directive. Emitted `.wgsl` files keep the standard W3C directive
/// for browsers (Chrome/Dawn, Safari) and future naga releases.
///
/// Scans only the leading WGSL directive header (`enable ...;` / blank lines) so modules without
/// `enable subgroups;` return `Cow::Borrowed` in O(1) without scanning megabytes of WGSL text.
fn strip_naga30_subgroups_enable(wgsl: &str) -> std::borrow::Cow<'_, str> {
    let mut pos = 0usize;
    let bytes = wgsl.as_bytes();
    while pos < bytes.len() {
        let line_end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |off| pos + off + 1);
        let line = wgsl[pos..line_end].trim();
        if line.is_empty() {
            pos = line_end;
            continue;
        }
        if !line.starts_with("enable ") {
            break;
        }
        if line == "enable subgroups;" {
            let mut out = String::with_capacity(wgsl.len() - (line_end - pos));
            out.push_str(&wgsl[..pos]);
            out.push_str(&wgsl[line_end..]);
            return std::borrow::Cow::Owned(out);
        }
        pos = line_end;
    }
    std::borrow::Cow::Borrowed(wgsl)
}

/// Fast 128-bit + length content fingerprint for WGSL shader module deduplication (8 bytes/step).
fn fast_shader_hash(bytes: &[u8]) -> (usize, u64, u64) {
    const K1: u64 = 0x517c_c1b7_2722_0a95;
    const K2: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut h1 = 0xcbf2_9ce4_8422_2325u64 ^ (bytes.len() as u64);
    let mut h2 = 0x8422_2325_cbf2_9ce4u64 ^ (bytes.len() as u64).rotate_left(32);
    let mut chunks = bytes.chunks_exact(8);
    for c in &mut chunks {
        let w = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
        h1 = (h1.rotate_left(5) ^ w).wrapping_mul(K1);
        h2 = (h2.rotate_left(7) ^ w.swap_bytes()).wrapping_mul(K2);
    }
    let rem = chunks.remainder();
    if !rem.is_empty() {
        let mut tail = [0u8; 8];
        tail[..rem.len()].copy_from_slice(rem);
        let w = u64::from_le_bytes(tail);
        h1 = (h1.rotate_left(5) ^ w).wrapping_mul(K1);
        h2 = (h2.rotate_left(7) ^ w.swap_bytes()).wrapping_mul(K2);
    }
    (bytes.len(), h1 ^ (h1 >> 33), h2 ^ (h2 >> 33))
}

// ---- conversion helpers -------------------------------------------------------------------------

fn to_wgpu_format(f: TextureFormat) -> wgpu::TextureFormat {
    match f {
        TextureFormat::Rgba8 => wgpu::TextureFormat::Rgba8Unorm,
        TextureFormat::Rgba16Float => wgpu::TextureFormat::Rgba16Float,
        TextureFormat::Depth32Float => wgpu::TextureFormat::Depth32Float,
        TextureFormat::R16Float => wgpu::TextureFormat::R16Float,
        TextureFormat::Rg16Float => wgpu::TextureFormat::Rg16Float,
        TextureFormat::R32Float => wgpu::TextureFormat::R32Float,
        TextureFormat::R32Uint => wgpu::TextureFormat::R32Uint,
        TextureFormat::R8 => wgpu::TextureFormat::R8Unorm,
        TextureFormat::Rg8 => wgpu::TextureFormat::Rg8Unorm,
        TextureFormat::Rgb10a2 => wgpu::TextureFormat::Rgb10a2Unorm,
        TextureFormat::Rg32Float => wgpu::TextureFormat::Rg32Float,
        TextureFormat::Rgba32Float => wgpu::TextureFormat::Rgba32Float,
        TextureFormat::Rg32Uint => wgpu::TextureFormat::Rg32Uint,
        TextureFormat::Rg11b10Float => wgpu::TextureFormat::Rg11b10Ufloat,
        TextureFormat::Bc1 => wgpu::TextureFormat::Bc1RgbaUnorm,
        TextureFormat::Bc4 => wgpu::TextureFormat::Bc4RUnorm,
        TextureFormat::Bc5 => wgpu::TextureFormat::Bc5RgUnorm,
        TextureFormat::Bc7 => wgpu::TextureFormat::Bc7RgbaUnorm,
        TextureFormat::Etc2Rgb8 => wgpu::TextureFormat::Etc2Rgb8Unorm,
        TextureFormat::Astc4x4 => wgpu::TextureFormat::Astc {
            block: wgpu::AstcBlock::B4x4,
            channel: wgpu::AstcChannel::Unorm,
        },
    }
}

fn to_wgpu_view_dim(d: ViewDimension) -> wgpu::TextureViewDimension {
    match d {
        ViewDimension::D2 => wgpu::TextureViewDimension::D2,
        ViewDimension::D2Array => wgpu::TextureViewDimension::D2Array,
        ViewDimension::Cube => wgpu::TextureViewDimension::Cube,
        ViewDimension::D3 => wgpu::TextureViewDimension::D3,
    }
}

fn to_wgpu_compare(c: Compare) -> wgpu::CompareFunction {
    match c {
        Compare::Less => wgpu::CompareFunction::Less,
        Compare::LessEqual => wgpu::CompareFunction::LessEqual,
        Compare::Greater => wgpu::CompareFunction::Greater,
        Compare::GreaterEqual => wgpu::CompareFunction::GreaterEqual,
        Compare::Equal => wgpu::CompareFunction::Equal,
        Compare::NotEqual => wgpu::CompareFunction::NotEqual,
        Compare::Always => wgpu::CompareFunction::Always,
        Compare::Never => wgpu::CompareFunction::Never,
    }
}

fn to_wgpu_stages(s: Stages) -> wgpu::ShaderStages {
    let mut out = wgpu::ShaderStages::empty();
    if s.vertex {
        out |= wgpu::ShaderStages::VERTEX;
    }
    if s.fragment {
        out |= wgpu::ShaderStages::FRAGMENT;
    }
    if s.compute {
        out |= wgpu::ShaderStages::COMPUTE;
    }
    out
}

fn to_wgpu_blend(b: Blend) -> Option<wgpu::BlendState> {
    let same = |c: wgpu::BlendComponent| Some(wgpu::BlendState { color: c, alpha: c });
    match b {
        Blend::Replace => None,
        Blend::Over => Some(wgpu::BlendState::ALPHA_BLENDING),
        Blend::Premultiplied => Some(wgpu::BlendState::PREMULTIPLIED_ALPHA_BLENDING),
        Blend::Add => same(wgpu::BlendComponent {
            src_factor: wgpu::BlendFactor::One,
            dst_factor: wgpu::BlendFactor::One,
            operation: wgpu::BlendOperation::Add,
        }),
        Blend::Multiply => same(wgpu::BlendComponent {
            src_factor: wgpu::BlendFactor::Dst,
            dst_factor: wgpu::BlendFactor::Zero,
            operation: wgpu::BlendOperation::Add,
        }),
        Blend::Min => same(wgpu::BlendComponent {
            src_factor: wgpu::BlendFactor::One,
            dst_factor: wgpu::BlendFactor::One,
            operation: wgpu::BlendOperation::Min,
        }),
        Blend::Max => same(wgpu::BlendComponent {
            src_factor: wgpu::BlendFactor::One,
            dst_factor: wgpu::BlendFactor::One,
            operation: wgpu::BlendOperation::Max,
        }),
    }
}

fn to_wgpu_cull(c: Cull) -> Option<wgpu::Face> {
    match c {
        Cull::None => None,
        Cull::Back => Some(wgpu::Face::Back),
        Cull::Front => Some(wgpu::Face::Front),
    }
}

fn to_wgpu_present(p: PresentMode) -> wgpu::PresentMode {
    match p {
        PresentMode::Fifo => wgpu::PresentMode::Fifo,
        PresentMode::FifoRelaxed => wgpu::PresentMode::FifoRelaxed,
        PresentMode::Mailbox => wgpu::PresentMode::Mailbox,
        PresentMode::Immediate => wgpu::PresentMode::Immediate,
    }
}

fn limits_from_wgpu(l: &wgpu::Limits) -> Limits {
    Limits {
        max_texture_dimension_2d: l.max_texture_dimension_2d,
        max_texture_dimension_3d: l.max_texture_dimension_3d,
        max_texture_array_layers: l.max_texture_array_layers,
        max_buffer_size: l.max_buffer_size,
        max_storage_buffer_binding_size: u64::from(l.max_storage_buffer_binding_size),
        max_uniform_buffer_binding_size: u64::from(l.max_uniform_buffer_binding_size),
        max_storage_buffers_per_shader_stage: l.max_storage_buffers_per_shader_stage,
        max_sampled_textures_per_shader_stage: l.max_sampled_textures_per_shader_stage,
        max_samplers_per_shader_stage: l.max_samplers_per_shader_stage,
        max_storage_textures_per_shader_stage: l.max_storage_textures_per_shader_stage,
        max_color_attachments: l.max_color_attachments,
        max_color_attachment_bytes_per_sample: l.max_color_attachment_bytes_per_sample,
        min_uniform_buffer_offset_alignment: l.min_uniform_buffer_offset_alignment,
        min_storage_buffer_offset_alignment: l.min_storage_buffer_offset_alignment,
        max_compute_workgroup_storage_size: l.max_compute_workgroup_storage_size,
        max_compute_invocations_per_workgroup: l.max_compute_invocations_per_workgroup,
        max_compute_workgroup_size: [
            l.max_compute_workgroup_size_x,
            l.max_compute_workgroup_size_y,
            l.max_compute_workgroup_size_z,
        ],
        max_compute_workgroups_per_dimension: l.max_compute_workgroups_per_dimension,
    }
}

// ---- submission clock ---------------------------------------------------------------------------

const CLOCK_SLOTS: u32 = 256;

struct ClockState {
    queries: wgpu::QuerySet,
    resolve: wgpu::Buffer,
    next_slot: AtomicU64,
    free_readbacks: Mutex<Vec<wgpu::Buffer>>,
    /// Maps submission index -> (gpu_ms, idle_before_ms).
    times: Mutex<ClockTimes>,
}

#[derive(Default)]
struct ClockTimes {
    entries: HashMap<SubmissionIndex, (f64, Option<f64>)>,
    order: VecDeque<SubmissionIndex>,
    last_end_tick: Option<u64>,
}

impl ClockTimes {
    fn record(&mut self, index: SubmissionIndex, begin: u64, end: u64, period_ns: f64) {
        let gpu_ms = end.saturating_sub(begin) as f64 * period_ns / 1e6;
        let idle = self
            .last_end_tick
            .map(|prev| begin.saturating_sub(prev) as f64 * period_ns / 1e6);
        self.last_end_tick = Some(end);
        self.entries.insert(index, (gpu_ms, idle));
        self.order.push_back(index);
        while self.order.len() > CLOCK_KEPT {
            if let Some(old) = self.order.pop_front() {
                self.entries.remove(&old);
            }
        }
    }
}

impl ClockState {
    fn new(device: &wgpu::Device) -> Self {
        let queries = device.create_query_set(&wgpu::QuerySetDescriptor {
            label: Some("wrela-clock"),
            ty: wgpu::QueryType::Timestamp,
            count: CLOCK_SLOTS * 2,
        });
        let resolve = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("wrela-clock-resolve"),
            size: u64::from(CLOCK_SLOTS) * wgpu::QUERY_RESOLVE_BUFFER_ALIGNMENT,
            usage: wgpu::BufferUsages::QUERY_RESOLVE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        Self {
            queries,
            resolve,
            next_slot: AtomicU64::new(0),
            free_readbacks: Mutex::new(Vec::new()),
            times: Mutex::new(ClockTimes::default()),
        }
    }

    fn take_readback(&self, device: &wgpu::Device) -> wgpu::Buffer {
        if let Some(buf) = lock(&self.free_readbacks).pop() {
            return buf;
        }
        device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("wrela-clock-readback"),
            size: 16,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        })
    }

    fn alloc_slot(&self) -> u32 {
        (self.next_slot.fetch_add(1, Ordering::Relaxed) % u64::from(CLOCK_SLOTS)) as u32
    }
}

// ---- device -------------------------------------------------------------------------------------

/// Pool key for host-side lifetime-aliased transient 2D render targets (`VramAliasPlan`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct TexturePoolKey {
    width: u32,
    height: u32,
    layers: u32,
    levels: u32,
    format: TextureFormat,
    usage_bits: u32,
}

/// Maximum number of pooled transient target textures kept warm for zero-churn aliasing.
const MAX_POOLED_TARGETS: usize = 16;

struct VramLedger {
    live_bytes: u64,
    peak_bytes: u64,
    by_tag: [u64; 6],
    /// Resources dropped during command recording; `.destroy()` is called right after
    /// `queue.submit()` so unsubmitted command encoders never reference a destroyed resource.
    pending_buffers: Vec<wgpu::Buffer>,
    pending_textures: Vec<wgpu::Texture>,
    /// Transient 2D targets dropped during the current batch, promoted into `target_pool` once
    /// `queue.submit()` completes (`flush_destroys`) so aliases never overlap in-flight passes.
    pending_pool: Vec<(TexturePoolKey, wgpu::Texture, u64)>,
    target_pool: HashMap<TexturePoolKey, Vec<(wgpu::Texture, u64)>>,
    pooled_count: usize,
    pool_hits: u64,
    pool_misses: u64,
}

impl VramLedger {
    fn new() -> Self {
        Self {
            live_bytes: 0,
            peak_bytes: 0,
            by_tag: [0; 6],
            pending_buffers: Vec::new(),
            pending_textures: Vec::new(),
            pending_pool: Vec::new(),
            target_pool: HashMap::new(),
            pooled_count: 0,
            pool_hits: 0,
            pool_misses: 0,
        }
    }

    fn acquire_pooled_target(&mut self, key: TexturePoolKey) -> Option<(wgpu::Texture, u64)> {
        if let Some(bucket) = self.target_pool.get_mut(&key)
            && let Some(entry) = bucket.pop()
        {
            self.pooled_count = self.pooled_count.saturating_sub(1);
            self.pool_hits = self.pool_hits.saturating_add(1);
            return Some(entry);
        }
        self.pool_misses = self.pool_misses.saturating_add(1);
        None
    }

    fn defer_recycle_target(&mut self, key: TexturePoolKey, tex: wgpu::Texture, bytes: u64) {
        self.pending_pool.push((key, tex, bytes));
    }

    fn trim_pool(&mut self) {
        for (_, mut bucket) in self.target_pool.drain() {
            for (t, _) in bucket.drain(..) {
                t.destroy();
            }
        }
        self.pooled_count = 0;
    }

    fn alloc(&mut self, tag: VramTag, bytes: u64) {
        if bytes == 0 {
            return;
        }
        self.live_bytes = self.live_bytes.saturating_add(bytes);
        self.by_tag[tag as usize] = self.by_tag[tag as usize].saturating_add(bytes);
        if self.live_bytes > self.peak_bytes {
            self.peak_bytes = self.live_bytes;
        }
    }

    fn free(&mut self, tag: VramTag, bytes: u64) {
        if bytes == 0 {
            return;
        }
        self.live_bytes = self.live_bytes.saturating_sub(bytes);
        self.by_tag[tag as usize] = self.by_tag[tag as usize].saturating_sub(bytes);
    }

    fn defer_buffer(&mut self, buf: wgpu::Buffer) {
        self.pending_buffers.push(buf);
    }

    fn defer_texture(&mut self, tex: wgpu::Texture) {
        self.pending_textures.push(tex);
    }

    fn flush_destroys(&mut self) {
        for b in self.pending_buffers.drain(..) {
            b.destroy();
        }
        for t in self.pending_textures.drain(..) {
            t.destroy();
        }
        for (key, tex, bytes) in self.pending_pool.drain(..) {
            if self.pooled_count >= MAX_POOLED_TARGETS {
                tex.destroy();
            } else {
                self.target_pool.entry(key).or_default().push((tex, bytes));
                self.pooled_count += 1;
            }
        }
    }

    fn snapshot(&self) -> VramStats {
        VramStats { live_bytes: self.live_bytes, peak_bytes: self.peak_bytes, by_tag: self.by_tag }
    }

    fn reset_peak(&mut self) {
        self.peak_bytes = self.live_bytes;
    }
}

fn classify_buffer(desc: &BufferDesc<'_>, bytes: u64) -> VramTag {
    let l = desc.label;
    if desc.mappable || l.contains("staging") || l.contains("uniform") || l.contains("ring") || l.contains("readback") {
        VramTag::Scratch
    } else if l.contains("rc_") || l.contains("radiance") {
        VramTag::RadianceCache
    } else if bytes >= (1 << 20) || l.contains("store") || l.contains("index") || l.contains("tape") {
        VramTag::Index
    } else {
        VramTag::Scratch
    }
}

fn classify_texture(desc: &TextureDesc<'_>) -> (VramTag, u64) {
    if desc.usage.transient {
        return (VramTag::Targets, 0);
    }
    let bpp = u64::from(desc.format.bytes_per_texel().max(1));
    let levels = desc.levels.max(1);
    let layers = u64::from(desc.depth_or_layers.max(1));
    let mut total: u64 = 0;
    for lvl in 0..levels {
        let w = u64::from((desc.width.max(1) >> lvl).max(1));
        let h = u64::from((desc.height.max(1) >> lvl).max(1));
        let d = match desc.dimension {
            TextureDimension::D3 => (layers >> lvl).max(1),
            TextureDimension::D2 => layers,
        };
        total = total.saturating_add(w * h * d * bpp);
    }
    let tag = match desc.dimension {
        TextureDimension::D3 => match desc.format {
            TextureFormat::R16Float => VramTag::Atlas,
            TextureFormat::Rgba8 => VramTag::Substance,
            TextureFormat::Rgba16Float
                if (desc.width == 32 || desc.width == 128 || desc.width == 256)
                    && (desc.height == 128 || desc.height == 256) =>
            {
                VramTag::RadianceCache
            }
            TextureFormat::Rgba16Float => VramTag::Substance,
            TextureFormat::Rg32Uint | TextureFormat::Rgba32Float | TextureFormat::R32Float => {
                VramTag::RadianceCache
            }
            _ => VramTag::Substance,
        },
        TextureDimension::D2 => VramTag::Targets,
    };
    (tag, total)
}

struct TrackedBuffer {
    raw: wgpu::Buffer,
    tag: VramTag,
    bytes: u64,
    ledger: Arc<Mutex<VramLedger>>,
}

impl std::ops::Deref for TrackedBuffer {
    type Target = wgpu::Buffer;
    fn deref(&self) -> &wgpu::Buffer {
        &self.raw
    }
}

impl Drop for TrackedBuffer {
    fn drop(&mut self) {
        let mut ledger = lock(&self.ledger);
        ledger.free(self.tag, self.bytes);
        ledger.defer_buffer(self.raw.clone());
    }
}

struct TrackedTexture {
    raw: wgpu::Texture,
    tag: VramTag,
    bytes: u64,
    owned: bool,
    pool_key: Option<TexturePoolKey>,
    ledger: Option<Arc<Mutex<VramLedger>>>,
}

impl std::ops::Deref for TrackedTexture {
    type Target = wgpu::Texture;
    fn deref(&self) -> &wgpu::Texture {
        &self.raw
    }
}

impl Drop for TrackedTexture {
    fn drop(&mut self) {
        if let Some(ledger) = &self.ledger {
            let mut l = lock(ledger);
            l.free(self.tag, self.bytes);
            if self.owned {
                if let Some(key) = self.pool_key {
                    l.defer_recycle_target(key, self.raw.clone(), self.bytes);
                } else {
                    l.defer_texture(self.raw.clone());
                }
            }
        } else if self.owned {
            self.raw.destroy();
        }
    }
}

struct Inner {
    instance: wgpu::Instance,
    adapter: wgpu::Adapter,
    device: wgpu::Device,
    queue: wgpu::Queue,
    info: AdapterInfo,
    limits: Limits,
    features: Features,
    wgpu_features: wgpu::Features,
    timestamp_period: f32,
    core_only: bool,
    submitted: AtomicU64,
    completed: Arc<AtomicU64>,
    submissions: Mutex<VecDeque<(SubmissionIndex, wgpu::SubmissionIndex)>>,
    errors: Arc<Mutex<Vec<String>>>,
    lost: Arc<AtomicBool>,
    clock: Option<Arc<ClockState>>,
    /// Live and peak GPU VRAM ledger tracked by [`VramTag`].
    vram: Arc<Mutex<VramLedger>>,
    /// Cached `wgpu::ShaderModule`s keyed by `(label, source_hash)` so multi-entry WGSL modules
    /// are parsed once across all pipelines sharing that module.
    shader_cache: Mutex<HashMap<(usize, u64, u64), ShaderModule>>,
    /// Cached `BindGroupLayout` + `PipelineLayout` pairs keyed by exact layout entries so
    /// pipelines with matching bindings share one layout object.
    bgl_cache: Mutex<HashMap<Vec<LayoutEntry>, BindGroupLayout>>,
}

#[derive(Clone)]
pub struct Device(Arc<Inner>);

impl Device {
    pub fn open(options: &DeviceOptions) -> Result<Device> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter = block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
            power_preference: wgpu::PowerPreference::HighPerformance,
            compatible_surface: None,
            force_fallback_adapter: false,
            apply_limit_buckets: false,
        }))
        .or_else(|e| {
            if options.allow_software {
                block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::LowPower,
                    compatible_surface: None,
                    force_fallback_adapter: true,
                    apply_limit_buckets: false,
                }))
                .map_err(|_| e)
            } else {
                Err(e)
            }
        })
        .map_err(|e| Error(format!("no WebGPU adapter: {e}")))?;

        let raw_info = adapter.get_info();
        let device_type = match raw_info.device_type {
            wgpu::DeviceType::IntegratedGpu => DeviceType::IntegratedGpu,
            wgpu::DeviceType::DiscreteGpu => DeviceType::DiscreteGpu,
            wgpu::DeviceType::VirtualGpu => DeviceType::VirtualGpu,
            wgpu::DeviceType::Cpu => DeviceType::Cpu,
            wgpu::DeviceType::Other => DeviceType::Other,
        };
        if !options.allow_software && matches!(device_type, DeviceType::Cpu | DeviceType::VirtualGpu)
        {
            return Err(Error(format!(
                "refusing software adapter `{}` without allow_software",
                raw_info.name
            )));
        }

        let avail = adapter.features();
        let adapter_limits = adapter.limits();

        // Check R16Float storage support (WebGPU `texture-formats-tier1`).
        let r16_storage = avail.contains(wgpu::Features::TEXTURE_ADAPTER_SPECIFIC_FORMAT_FEATURES)
            && adapter
                .get_texture_format_features(wgpu::TextureFormat::R16Float)
                .allowed_usages
                .contains(wgpu::TextureUsages::STORAGE_BINDING);

        let mut found: Vec<&'static str> = Vec::new();
        if avail.contains(wgpu::Features::SHADER_F16) {
            found.push("shader-f16");
        }
        if avail.contains(wgpu::Features::SUBGROUP) {
            found.push("subgroups");
        }
        if avail.contains(wgpu::Features::TEXTURE_COMPRESSION_BC) {
            found.push("texture-compression-bc");
        }
        if avail.contains(wgpu::Features::TEXTURE_COMPRESSION_ETC2) {
            found.push("texture-compression-etc2");
        }
        if avail.contains(wgpu::Features::TEXTURE_COMPRESSION_ASTC) {
            found.push("texture-compression-astc");
        }
        if avail.contains(wgpu::Features::FLOAT32_FILTERABLE) {
            found.push("float32-filterable");
        }
        if avail.contains(wgpu::Features::FLOAT32_BLENDABLE) {
            found.push("float32-blendable");
        }
        if avail.contains(wgpu::Features::RG11B10UFLOAT_RENDERABLE) {
            found.push("rg11b10ufloat-renderable");
        }
        if avail.contains(wgpu::Features::BGRA8UNORM_STORAGE) {
            found.push("bgra8unorm-storage");
        }
        if avail.contains(wgpu::Features::TIMESTAMP_QUERY) {
            found.push("timestamp-query");
        }
        if avail.contains(wgpu::Features::MULTI_DRAW_INDIRECT_COUNT) {
            found.push("chromium-experimental-multi-draw-indirect");
        }
        if avail.contains(wgpu::Features::INDIRECT_FIRST_INSTANCE) {
            found.push("indirect-first-instance");
        }
        if r16_storage {
            found.push("texture-formats-tier1");
        }
        if avail.contains(wgpu::Features::PRIMITIVE_INDEX) {
            found.push("primitive-index");
        }

        let features = options.features_of(found);

        let (required_features, required_limits) = if options.core_only {
            (wgpu::Features::empty(), wgpu::Limits::default())
        } else {
            let mut req = wgpu::Features::empty();
            if features.has("shader-f16") {
                req |= wgpu::Features::SHADER_F16;
            }
            if features.has("subgroups") {
                req |= wgpu::Features::SUBGROUP;
            }
            if features.has("texture-compression-bc") {
                req |= wgpu::Features::TEXTURE_COMPRESSION_BC;
            }
            if features.has("texture-compression-etc2") {
                req |= wgpu::Features::TEXTURE_COMPRESSION_ETC2;
            }
            if features.has("texture-compression-astc") {
                req |= wgpu::Features::TEXTURE_COMPRESSION_ASTC;
            }
            if features.has("float32-filterable") {
                req |= wgpu::Features::FLOAT32_FILTERABLE;
            }
            if features.has("float32-blendable") {
                req |= wgpu::Features::FLOAT32_BLENDABLE;
            }
            if features.has("rg11b10ufloat-renderable") {
                req |= wgpu::Features::RG11B10UFLOAT_RENDERABLE;
            }
            if features.has("bgra8unorm-storage") {
                req |= wgpu::Features::BGRA8UNORM_STORAGE;
            }
            if features.has("timestamp-query") {
                req |= wgpu::Features::TIMESTAMP_QUERY;
                if avail.contains(wgpu::Features::TIMESTAMP_QUERY_INSIDE_ENCODERS) {
                    req |= wgpu::Features::TIMESTAMP_QUERY_INSIDE_ENCODERS;
                }
            }
            if features.has("chromium-experimental-multi-draw-indirect") {
                req |= wgpu::Features::MULTI_DRAW_INDIRECT_COUNT;
            }
            if features.has("indirect-first-instance") {
                req |= wgpu::Features::INDIRECT_FIRST_INSTANCE;
            }
            if features.has("texture-formats-tier1") {
                req |= wgpu::Features::TEXTURE_ADAPTER_SPECIFIC_FORMAT_FEATURES;
            }
            if features.has("primitive-index") {
                req |= wgpu::Features::PRIMITIVE_INDEX;
            }
            (req, adapter_limits.clone())
        };

        let (device, queue) = block_on(adapter.request_device(&wgpu::DeviceDescriptor {
            label: if options.label.is_empty() { None } else { Some(&options.label) },
            required_features,
            required_limits,
            experimental_features: wgpu::ExperimentalFeatures::disabled(),
            memory_hints: wgpu::MemoryHints::Performance,
            trace: wgpu::Trace::Off,
        }))
        .map_err(|e| Error(format!("request WebGPU device failed: {e}")))?;

        let errors: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let err_sink = Arc::clone(&errors);
        device.on_uncaptured_error(Arc::new(move |err| {
            lock(&err_sink).push(err.to_string());
        }));

        let lost = Arc::new(AtomicBool::new(false));
        let lost_flag = Arc::clone(&lost);
        let lost_err = Arc::clone(&errors);
        device.set_device_lost_callback(move |reason, msg| {
            lost_flag.store(true, Ordering::Release);
            lock(&lost_err).push(format!("device lost ({reason:?}): {msg}"));
        });

        let wgpu_features = device.features();
        let dev_limits = device.limits();
        let limits = limits_from_wgpu(&dev_limits);
        let timestamp_period = if wgpu_features.contains(wgpu::Features::TIMESTAMP_QUERY) {
            queue.get_timestamp_period()
        } else {
            0.0
        };
        let clock = if wgpu_features.contains(wgpu::Features::TIMESTAMP_QUERY_INSIDE_ENCODERS)
            && timestamp_period > 0.0
        {
            Some(Arc::new(ClockState::new(&device)))
        } else {
            None
        };

        let backend = match raw_info.backend {
            wgpu::Backend::Metal => Backend::Metal,
            wgpu::Backend::Vulkan => Backend::Vulkan,
            _ => Backend::WebGpu,
        };
        let (subgroup_min_size, subgroup_max_size) = if features.has("subgroups") {
            (raw_info.subgroup_min_size, raw_info.subgroup_max_size)
        } else {
            (0, 0)
        };
        let info = AdapterInfo {
            name: raw_info.name,
            backend,
            device_type,
            vendor: raw_info.vendor,
            device: raw_info.device,
            driver: raw_info.driver,
            driver_info: raw_info.driver_info,
            subgroup_min_size,
            subgroup_max_size,
        };

        Ok(Device(Arc::new(Inner {
            instance,
            adapter,
            device,
            queue,
            info,
            limits,
            features,
            wgpu_features,
            timestamp_period,
            core_only: options.core_only,
            submitted: AtomicU64::new(0),
            completed: Arc::new(AtomicU64::new(0)),
            submissions: Mutex::new(VecDeque::new()),
            errors,
            lost,
            clock,
            vram: Arc::new(Mutex::new(VramLedger::new())),
            shader_cache: Mutex::new(HashMap::new()),
            bgl_cache: Mutex::new(HashMap::new()),
        })))
    }

    pub fn vram_stats(&self) -> VramStats {
        lock(&self.0.vram).snapshot()
    }

    pub fn reset_vram_peak(&self) {
        let mut l = lock(&self.0.vram);
        l.trim_pool();
        l.reset_peak();
    }

    /// Destroys the underlying `wgpu::Device` and marks it lost (synthetic `device.lost` recovery testing).
    pub fn trigger_device_lost(&self) {
        self.0.lost.store(true, Ordering::Release);
        self.0.device.destroy();
    }

    pub fn info(&self) -> &AdapterInfo {
        &self.0.info
    }

    pub fn limits(&self) -> &Limits {
        &self.0.limits
    }

    pub fn features(&self) -> &Features {
        &self.0.features
    }

    pub fn timestamp_period(&self) -> f32 {
        self.0.timestamp_period
    }

    pub fn report(&self) -> String {
        let i = &self.0.info;
        let mode = if self.0.core_only { "webgpu-core-only" } else { "webgpu" };
        format!(
            "runtime {mode} ({:?})\ndriver {} ({})\nsubgroups {} to {}\n",
            i.backend, i.driver, i.driver_info, i.subgroup_min_size, i.subgroup_max_size
        )
    }

    pub fn create_buffer(&self, desc: &BufferDesc<'_>) -> Buffer {
        // WebGPU forbids zero-sized buffers; clamp to 4 bytes while keeping logical size.
        let alloc_size = desc.size.max(4).next_multiple_of(4);
        let usage = if desc.mappable {
            wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST
        } else {
            wgpu::BufferUsages::STORAGE
                | wgpu::BufferUsages::UNIFORM
                | wgpu::BufferUsages::INDEX
                | wgpu::BufferUsages::INDIRECT
                | wgpu::BufferUsages::QUERY_RESOLVE
                | wgpu::BufferUsages::COPY_SRC
                | wgpu::BufferUsages::COPY_DST
        };
        let raw = self.0.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some(desc.label),
            size: alloc_size,
            usage,
            mapped_at_creation: false,
        });
        let tag = classify_buffer(desc, alloc_size);
        lock(&self.0.vram).alloc(tag, alloc_size);
        Buffer {
            raw: Arc::new(TrackedBuffer {
                raw,
                tag,
                bytes: alloc_size,
                ledger: Arc::clone(&self.0.vram),
            }),
            size: desc.size,
            device: self.clone(),
        }
    }

    pub fn create_texture(&self, desc: &TextureDesc<'_>) -> Texture {
        let layers = desc.depth_or_layers.max(1);
        let levels = desc.levels.max(1);
        let dimension = match desc.dimension {
            TextureDimension::D2 => wgpu::TextureDimension::D2,
            TextureDimension::D3 => wgpu::TextureDimension::D3,
        };
        let usage = if desc.usage.transient {
            wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::TRANSIENT_ATTACHMENT
        } else {
            let mut u = wgpu::TextureUsages::empty();
            if desc.usage.sampled {
                u |= wgpu::TextureUsages::TEXTURE_BINDING;
            }
            if desc.usage.storage {
                u |= wgpu::TextureUsages::STORAGE_BINDING;
            }
            if desc.usage.render {
                u |= wgpu::TextureUsages::RENDER_ATTACHMENT;
            }
            if desc.usage.copy_src {
                u |= wgpu::TextureUsages::COPY_SRC;
            }
            if desc.usage.copy_dst {
                u |= wgpu::TextureUsages::COPY_DST;
            }
            u
        };
        let (tag, bytes) = classify_texture(desc);
        let pool_key = if tag == VramTag::Targets
            && !desc.usage.transient
            && desc.dimension == TextureDimension::D2
            && desc.width > 1
            && desc.height > 1
        {
            Some(TexturePoolKey {
                width: desc.width,
                height: desc.height,
                layers,
                levels,
                format: desc.format,
                usage_bits: usage.bits(),
            })
        } else {
            None
        };
        let raw = if let Some(key) = pool_key {
            let reused = lock(&self.0.vram).acquire_pooled_target(key);
            if let Some((tex, _)) = reused {
                tex
            } else {
                self.0.device.create_texture(&wgpu::TextureDescriptor {
                    label: Some(desc.label),
                    size: wgpu::Extent3d {
                        width: desc.width.max(1),
                        height: desc.height.max(1),
                        depth_or_array_layers: layers,
                    },
                    mip_level_count: levels,
                    sample_count: 1,
                    dimension,
                    format: to_wgpu_format(desc.format),
                    usage,
                    view_formats: &[],
                })
            }
        } else {
            self.0.device.create_texture(&wgpu::TextureDescriptor {
                label: Some(desc.label),
                size: wgpu::Extent3d {
                    width: desc.width.max(1),
                    height: desc.height.max(1),
                    depth_or_array_layers: layers,
                },
                mip_level_count: levels,
                sample_count: 1,
                dimension,
                format: to_wgpu_format(desc.format),
                usage,
                view_formats: &[],
            })
        };
        lock(&self.0.vram).alloc(tag, bytes);
        Texture {
            raw: Arc::new(TrackedTexture {
                raw,
                tag,
                bytes,
                owned: true,
                pool_key,
                ledger: Some(Arc::clone(&self.0.vram)),
            }),
            width: desc.width,
            height: desc.height,
            depth_or_layers: layers,
            levels,
            format: desc.format,
            transient: desc.usage.transient,
        }
    }

    pub fn create_sampler(&self, desc: &SamplerDesc) -> Sampler {
        let filter = if desc.linear { wgpu::FilterMode::Linear } else { wgpu::FilterMode::Nearest };
        let mip =
            if desc.mip_linear { wgpu::MipmapFilterMode::Linear } else { wgpu::MipmapFilterMode::Nearest };
        let address =
            if desc.repeat { wgpu::AddressMode::Repeat } else { wgpu::AddressMode::ClampToEdge };
        // WebGPU requires linear mag/min/mipmap filters when anisotropy > 1.
        let anisotropy_clamp = if desc.linear && desc.mip_linear {
            desc.anisotropy.clamp(1, 16)
        } else {
            1
        };
        let raw = self.0.device.create_sampler(&wgpu::SamplerDescriptor {
            label: None,
            address_mode_u: address,
            address_mode_v: address,
            address_mode_w: address,
            mag_filter: filter,
            min_filter: filter,
            mipmap_filter: mip,
            lod_min_clamp: 0.0,
            lod_max_clamp: 32.0,
            compare: desc.compare.map(to_wgpu_compare),
            anisotropy_clamp,
            border_color: None,
        });
        Sampler { raw: Arc::new(raw) }
    }

    pub fn create_query_set(&self, count: u32) -> Result<QuerySet> {
        if !self.0.wgpu_features.contains(wgpu::Features::TIMESTAMP_QUERY) {
            return Err("this GPU writes no timestamps".into());
        }
        let raw = self.0.device.create_query_set(&wgpu::QuerySetDescriptor {
            label: Some("wrela-timestamps"),
            ty: wgpu::QueryType::Timestamp,
            count,
        });
        Ok(QuerySet { raw: Arc::new(raw), count })
    }

    pub fn create_bind_group_layout(&self, entries: &[LayoutEntry]) -> BindGroupLayout {
        if let Some(hit) = lock(&self.0.bgl_cache).get(entries) {
            return hit.clone();
        }
        let wgpu_entries: Vec<wgpu::BindGroupLayoutEntry> = entries
            .iter()
            .map(|e| {
                let ty = match e.ty {
                    BindingType::Uniform { dynamic, size } => wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: dynamic,
                        min_binding_size: NonZeroU64::new(size),
                    },
                    BindingType::Storage { read_only, dynamic, size } => {
                        wgpu::BindingType::Buffer {
                            ty: wgpu::BufferBindingType::Storage { read_only },
                            has_dynamic_offset: dynamic,
                            min_binding_size: NonZeroU64::new(size),
                        }
                    }
                    BindingType::Texture { sample_type, dimension } => {
                        let st = match sample_type {
                            SampleType::Float { filterable } => {
                                wgpu::TextureSampleType::Float { filterable }
                            }
                            SampleType::Uint => wgpu::TextureSampleType::Uint,
                            SampleType::Depth => wgpu::TextureSampleType::Depth,
                        };
                        wgpu::BindingType::Texture {
                            sample_type: st,
                            view_dimension: to_wgpu_view_dim(dimension),
                            multisampled: false,
                        }
                    }
                    BindingType::StorageTexture { format, dimension } => {
                        wgpu::BindingType::StorageTexture {
                            access: wgpu::StorageTextureAccess::WriteOnly,
                            format: to_wgpu_format(format),
                            view_dimension: to_wgpu_view_dim(dimension),
                        }
                    }
                    BindingType::Sampler { comparison, filtering } => {
                        let st = if comparison {
                            wgpu::SamplerBindingType::Comparison
                        } else if filtering {
                            wgpu::SamplerBindingType::Filtering
                        } else {
                            wgpu::SamplerBindingType::NonFiltering
                        };
                        wgpu::BindingType::Sampler(st)
                    }
                };
                wgpu::BindGroupLayoutEntry {
                    binding: e.binding,
                    visibility: to_wgpu_stages(e.visibility),
                    ty,
                    count: None,
                }
            })
            .collect();

        let bgl = self.0.device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: None,
            entries: &wgpu_entries,
        });
        let pipeline_layout =
            self.0.device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
                label: None,
                bind_group_layouts: &[Some(&bgl)],
                immediate_size: 0,
            });
        let built =
            BindGroupLayout { bgl: Arc::new(bgl), pipeline_layout: Arc::new(pipeline_layout) };
        let mut cache = lock(&self.0.bgl_cache);
        if cache.len() >= 512 {
            cache.clear();
        }
        cache.insert(entries.to_vec(), built.clone());
        built
    }

    pub fn create_bind_group(
        &self,
        layout: &BindGroupLayout,
        entries: &[BindGroupEntry<'_>],
    ) -> BindGroup {
        let wgpu_entries: Vec<wgpu::BindGroupEntry<'_>> = entries
            .iter()
            .map(|e| {
                let resource = match &e.resource {
                    Resource::Buffer { buffer, offset, size } => {
                        wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: &buffer.raw,
                            offset: *offset,
                            size: size.and_then(NonZeroU64::new),
                        })
                    }
                    Resource::View(v) => wgpu::BindingResource::TextureView(&v.raw),
                    Resource::Sampler(s) => wgpu::BindingResource::Sampler(&s.raw),
                };
                wgpu::BindGroupEntry { binding: e.binding, resource }
            })
            .collect();

        let raw = self.0.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &layout.bgl,
            entries: &wgpu_entries,
        });
        BindGroup { raw: Arc::new(raw) }
    }

    pub fn create_shader_module(&self, label: &str, source: &[u8]) -> Result<ShaderModule> {
        let key = fast_shader_hash(source);
        if let Some(hit) = lock(&self.0.shader_cache).get(&key) {
            return Ok(hit.clone());
        }
        let text = std::str::from_utf8(source)
            .map_err(|e| Error(format!("{label}: WGSL is not UTF-8: {e}")))?;
        let text = strip_naga30_subgroups_enable(text);
        let guard = self.0.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let raw = self.0.device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some(label),
            source: wgpu::ShaderSource::Wgsl(text),
        });
        if let Some(err) = block_on(guard.pop()) {
            return Err(Error(format!("{label}: {err}")));
        }
        let module = ShaderModule { raw: Arc::new(raw) };
        let mut cache = lock(&self.0.shader_cache);
        if cache.len() >= 64 {
            cache.clear();
        }
        cache.insert(key, module.clone());
        Ok(module)
    }

    pub fn with_compile_cache<R>(&self, f: impl FnOnce() -> R) -> R {
        f()
    }

    pub fn flush_pipeline_cache(&self) {
        lock(&self.0.shader_cache).clear();
    }

    pub fn create_compute_pipeline(
        &self,
        desc: &ComputePipelineDesc<'_>,
    ) -> Result<ComputePipeline> {
        let guard = self.0.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let raw = self.0.device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some(desc.label),
            layout: Some(&desc.layout.pipeline_layout),
            module: &desc.module.raw,
            entry_point: Some(desc.entry),
            compilation_options: wgpu::PipelineCompilationOptions {
                constants: desc.overrides,
                ..Default::default()
            },
            cache: None,
        });
        if let Some(err) = block_on(guard.pop()) {
            return Err(Error(format!("{}: {err}", desc.label)));
        }
        Ok(ComputePipeline { raw: Arc::new(raw) })
    }

    pub fn compute_executable_stats(
        &self,
        _pipeline: &ComputePipeline,
    ) -> Vec<(String, String)> {
        Vec::new()
    }

    pub fn create_render_pipeline(&self, desc: &RenderPipelineDesc<'_>) -> Result<RenderPipeline> {
        let targets: Vec<Option<wgpu::ColorTargetState>> = desc
            .colors
            .iter()
            .map(|c: &ColorTarget| {
                Some(wgpu::ColorTargetState {
                    format: to_wgpu_format(c.format),
                    blend: to_wgpu_blend(c.blend),
                    write_mask: wgpu::ColorWrites::ALL,
                })
            })
            .collect();
        self.create_render_pipeline_with_targets(desc, &targets)
    }

    /// Creates a render pipeline targeting a swapchain surface's exact native format (including
    /// `Bgra8Unorm` on Metal/Vulkan/Windows when `Rgba8Unorm` is not offered by the surface).
    pub fn create_surface_render_pipeline(
        &self,
        desc: &RenderPipelineDesc<'_>,
        target_format: SurfaceFormat,
    ) -> Result<RenderPipeline> {
        let targets: Vec<Option<wgpu::ColorTargetState>> = desc
            .colors
            .iter()
            .enumerate()
            .map(|(i, c): (usize, &ColorTarget)| {
                Some(wgpu::ColorTargetState {
                    format: if i == 0 { target_format.0 } else { to_wgpu_format(c.format) },
                    blend: to_wgpu_blend(c.blend),
                    write_mask: wgpu::ColorWrites::ALL,
                })
            })
            .collect();
        self.create_render_pipeline_with_targets(desc, &targets)
    }

    fn create_render_pipeline_with_targets(
        &self,
        desc: &RenderPipelineDesc<'_>,
        targets: &[Option<wgpu::ColorTargetState>],
    ) -> Result<RenderPipeline> {
        let depth_stencil = desc.depth.map(|d: DepthDesc| wgpu::DepthStencilState {
            format: to_wgpu_format(d.format),
            depth_write_enabled: Some(d.state.write),
            depth_compare: Some(to_wgpu_compare(d.state.compare)),
            stencil: wgpu::StencilState::default(),
            bias: wgpu::DepthBiasState {
                constant: d.bias.constant,
                slope_scale: d.bias.slope_scale,
                clamp: d.bias.clamp,
            },
        });

        let guard = self.0.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let raw = self.0.device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
            label: Some(desc.label),
            layout: Some(&desc.layout.pipeline_layout),
            vertex: wgpu::VertexState {
                module: &desc.module.raw,
                entry_point: Some(desc.vertex_entry),
                compilation_options: wgpu::PipelineCompilationOptions {
                constants: desc.overrides,
                ..Default::default()
            },
                buffers: &[],
            },
            primitive: wgpu::PrimitiveState {
                topology: wgpu::PrimitiveTopology::TriangleList,
                strip_index_format: None,
                front_face: wgpu::FrontFace::Ccw,
                cull_mode: to_wgpu_cull(desc.cull),
                unclipped_depth: false,
                polygon_mode: wgpu::PolygonMode::Fill,
                conservative: false,
            },
            depth_stencil,
            multisample: wgpu::MultisampleState::default(),
            fragment: Some(wgpu::FragmentState {
                module: &desc.module.raw,
                entry_point: Some(desc.fragment_entry),
                compilation_options: wgpu::PipelineCompilationOptions {
                constants: desc.overrides,
                ..Default::default()
            },
                targets: &targets,
            }),
            multiview_mask: None,
            cache: None,
        });
        if let Some(err) = block_on(guard.pop()) {
            return Err(Error(format!("{}: {err}", desc.label)));
        }
        Ok(RenderPipeline { raw: Arc::new(raw) })
    }

    pub fn create_command_encoder(&self, label: &str) -> CommandEncoder {
        let mut raw = self
            .0
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor { label: Some(label) });
        let clock_slot = self.0.clock.as_ref().map(|c| {
            let slot = c.alloc_slot();
            raw.write_timestamp(&c.queries, slot * 2);
            slot
        });
        CommandEncoder { raw, device: self.clone(), clock_slot }
    }

    pub fn write_buffer(&self, buffer: &Buffer, offset: u64, data: &[u8]) {
        if data.is_empty() {
            return;
        }
        self.0.queue.write_buffer(&buffer.raw, offset, data);
    }

    pub fn write_texture(
        &self,
        at: TextureCopy<'_>,
        data: &[u8],
        bytes_per_row: u32,
        rows_per_image: u32,
        extent: [u32; 3],
    ) {
        if data.is_empty() || extent.contains(&0) {
            return;
        }
        self.0.queue.write_texture(
            wgpu::TexelCopyTextureInfo {
                texture: &at.texture.raw,
                mip_level: at.level,
                origin: wgpu::Origin3d { x: at.origin[0], y: at.origin[1], z: at.origin[2] },
                aspect: wgpu::TextureAspect::All,
            },
            data,
            wgpu::TexelCopyBufferLayout {
                offset: 0,
                bytes_per_row: Some(bytes_per_row),
                rows_per_image: Some(rows_per_image),
            },
            wgpu::Extent3d {
                width: extent[0],
                height: extent[1],
                depth_or_array_layers: extent[2],
            },
        );
    }

    pub fn submit(&self, buffers: Vec<CommandBuffer>) -> SubmissionIndex {
        let mut readbacks: Vec<wgpu::Buffer> = Vec::new();
        let raw_cbs: Vec<wgpu::CommandBuffer> = buffers
            .into_iter()
            .map(|cb| {
                if let Some(rb) = cb.clock_readback {
                    readbacks.push(rb);
                }
                cb.raw
            })
            .collect();
        let index = self.0.submitted.fetch_add(1, Ordering::AcqRel) + 1;
        let wgpu_idx = self.0.queue.submit(raw_cbs);
        // Safe to call `.destroy()` on resources dropped during command encoding now that
        // `queue.submit` has taken ownership of all referenced command buffers.
        lock(&self.0.vram).flush_destroys();
        {
            let mut subs = lock(&self.0.submissions);
            subs.push_back((index, wgpu_idx));
            while subs.len() > 256 {
                subs.pop_front();
            }
        }
        let completed = Arc::clone(&self.0.completed);
        self.0.queue.on_submitted_work_done(move || {
            completed.fetch_max(index, Ordering::AcqRel);
        });

        // Map any submission-clock readbacks asynchronously so `gpu_ms(index)` is populated
        // as soon as `poll` processes completion, without stalling the submit path.
        if let Some(clock) = &self.0.clock {
            let period_ns = f64::from(self.0.timestamp_period);
            let total = readbacks.len();
            if total == 1 {
                // Fast path for single-command-buffer submissions: no shared accumulator mutex.
                let rb = readbacks.into_iter().next().expect("checked total == 1");
                let clock_c = Arc::clone(clock);
                let rb_arc = Arc::new(rb);
                let rb_cb = Arc::clone(&rb_arc);
                rb_arc.slice(..).map_async(wgpu::MapMode::Read, move |res| {
                    if res.is_ok() {
                        let mut sample: Option<(u64, u64)> = None;
                        if let Ok(range) = rb_cb.slice(..).get_mapped_range() {
                            if range.len() >= 16 {
                                let t0 = u64::from_le_bytes(range[0..8].try_into().unwrap());
                                let t1 = u64::from_le_bytes(range[8..16].try_into().unwrap());
                                sample = Some((t0, t1));
                            }
                            drop(range);
                        }
                        rb_cb.unmap();
                        if let Some((t0, t1)) = sample
                            && t0 <= t1
                        {
                            lock(&clock_c.times).record(index, t0, t1, period_ns);
                        }
                    }
                    if let Ok(owned) = Arc::try_unwrap(rb_cb) {
                        let mut pool = lock(&clock_c.free_readbacks);
                        if pool.len() < 32 {
                            pool.push(owned);
                        }
                    }
                });
            } else if total > 1 {
                // Accumulate the full span [min(t0), max(t1)] across all command buffers in the
                // submission so multi-command-buffer submissions never under-report GPU time.
                let acc: Arc<Mutex<(usize, u64, u64)>> =
                    Arc::new(Mutex::new((total, u64::MAX, 0u64)));
                for rb in readbacks {
                    let clock_c = Arc::clone(clock);
                    let acc_c = Arc::clone(&acc);
                    let rb_arc = Arc::new(rb);
                    let rb_cb = Arc::clone(&rb_arc);
                    rb_arc.slice(..).map_async(wgpu::MapMode::Read, move |res| {
                        let mut sample: Option<(u64, u64)> = None;
                        if res.is_ok() {
                            if let Ok(range) = rb_cb.slice(..).get_mapped_range() {
                                if range.len() >= 16 {
                                    let t0 = u64::from_le_bytes(range[0..8].try_into().unwrap());
                                    let t1 = u64::from_le_bytes(range[8..16].try_into().unwrap());
                                    sample = Some((t0, t1));
                                }
                                drop(range);
                            }
                            rb_cb.unmap();
                        }
                        {
                            let mut st = lock(&acc_c);
                            if let Some((t0, t1)) = sample {
                                st.1 = st.1.min(t0);
                                st.2 = st.2.max(t1);
                            }
                            st.0 = st.0.saturating_sub(1);
                            if st.0 == 0 && st.1 <= st.2 {
                                lock(&clock_c.times).record(index, st.1, st.2, period_ns);
                            }
                        }
                        if let Ok(owned) = Arc::try_unwrap(rb_cb) {
                            let mut pool = lock(&clock_c.free_readbacks);
                            if pool.len() < 32 {
                                pool.push(owned);
                            }
                        }
                    });
                }
            }
        }

        index
    }

    pub fn submit_frame(
        &self,
        buffers: Vec<CommandBuffer>,
        _frame: &SurfaceTexture,
    ) -> SubmissionIndex {
        self.submit(buffers)
    }

    pub fn has_clock(&self) -> bool {
        self.0.clock.is_some()
    }

    pub fn gpu_ms(&self, index: SubmissionIndex) -> Option<f64> {
        let _ = self.0.device.poll(wgpu::PollType::Poll);
        let clock = self.0.clock.as_ref()?;
        lock(&clock.times).entries.get(&index).map(|(ms, _)| *ms)
    }

    pub fn idle_before_ms(&self, index: SubmissionIndex) -> Option<f64> {
        let _ = self.0.device.poll(wgpu::PollType::Poll);
        let clock = self.0.clock.as_ref()?;
        lock(&clock.times).entries.get(&index).and_then(|(_, idle)| *idle)
    }

    pub fn completed(&self) -> SubmissionIndex {
        let _ = self.0.device.poll(wgpu::PollType::Poll);
        self.0.completed.load(Ordering::Acquire)
    }

    pub fn submitted(&self) -> SubmissionIndex {
        self.0.submitted.load(Ordering::Acquire)
    }

    pub fn wait(&self, index: SubmissionIndex) {
        if self.completed() >= index {
            return;
        }
        let target = {
            let subs = lock(&self.0.submissions);
            subs.iter().find(|(i, _)| *i == index).map(|(_, wi)| wi.clone())
        };
        let _ = self.0.device.poll(wgpu::PollType::Wait {
            submission_index: target,
            timeout: None,
        });
    }

    pub fn wait_idle(&self) {
        let _ = self.0.device.poll(wgpu::PollType::wait_indefinitely());
    }

    pub fn take_errors(&self) -> Vec<String> {
        let _ = self.0.device.poll(wgpu::PollType::Poll);
        std::mem::take(&mut *lock(&self.0.errors))
    }

    pub fn lose(&self) {
        self.0.lost.store(true, Ordering::Release);
        self.0.device.destroy();
    }

    pub fn create_surface(&self, window: Arc<dyn Window>) -> Result<Surface> {
        let display = window.display_handle().map_err(|e| Error(format!("the window: {e}")))?;
        let handle = window.window_handle().map_err(|e| Error(format!("the window: {e}")))?;
        // SAFETY: `Surface` holds `_window: Arc<dyn Window>` declared after `raw`, so the window
        // handles stay valid until after the `wgpu::Surface` is dropped.
        let raw = unsafe {
            self.0.instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::RawHandle {
                raw_display_handle: Some(display.as_raw()),
                raw_window_handle: handle.as_raw(),
            })
        }
        .map_err(|e| Error(format!("create surface: {e}")))?;

        Ok(Surface {
            raw,
            device: self.clone(),
            config: None,
            asked: (false, false),
            done: (false, false),
            format: TextureFormat::Rgba8,
            raw_format: wgpu::TextureFormat::Rgba8Unorm,
            next_id: 1,
            presented: Vec::new(),
            _window: window,
        })
    }
}

// ---- resources ----------------------------------------------------------------------------------

#[derive(Clone)]
pub struct Buffer {
    raw: Arc<TrackedBuffer>,
    size: u64,
    device: Device,
}

impl Buffer {
    pub fn size(&self) -> u64 {
        self.size
    }

    pub fn same(&self, other: &Buffer) -> bool {
        Arc::ptr_eq(&self.raw, &other.raw)
    }

    pub fn read(&self, offset: u64, len: u64) -> Result<Vec<u8>> {
        self.read_with(offset, len, |bytes| bytes.to_vec())
    }

    /// Maps `offset..offset + len` for reading and invokes `f` directly over the mapped slice
    /// before unmapping, avoiding an intermediate staging-buffer copy.
    pub fn read_with<T>(&self, offset: u64, len: u64, f: impl FnOnce(&[u8]) -> T) -> Result<T> {
        if len == 0 {
            return Ok(f(&[]));
        }
        // WebGPU `mapAsync` requires offset to be 8-byte aligned and size 4-byte aligned.
        let map_start = offset & !7;
        let map_end = (offset + len).next_multiple_of(4).min(self.raw.size());
        let result: Arc<Mutex<Option<std::result::Result<(), wgpu::BufferAsyncError>>>> =
            Arc::new(Mutex::new(None));
        let done = Arc::clone(&result);
        self.raw.slice(map_start..map_end).map_async(wgpu::MapMode::Read, move |r| {
            *lock(&done) = Some(r);
        });
        let _ = self.device.0.device.poll(wgpu::PollType::wait_indefinitely());
        match lock(&result).take() {
            Some(Ok(())) => {
                let start = (offset - map_start) as usize;
                let end = start + len as usize;
                let range = self
                    .raw
                    .slice(map_start..map_end)
                    .get_mapped_range()
                    .map_err(|e| Error(format!("buffer mapped range: {e}")))?;
                let out = f(&range[start..end]);
                drop(range);
                self.raw.unmap();
                Ok(out)
            }
            Some(Err(e)) => Err(Error(format!("buffer read failed: {e}"))),
            None => Err(Error("buffer map callback did not fire".into())),
        }
    }
}

#[derive(Clone)]
pub struct Texture {
    raw: Arc<TrackedTexture>,
    width: u32,
    height: u32,
    depth_or_layers: u32,
    levels: u32,
    format: TextureFormat,
    transient: bool,
}

impl Texture {
    pub fn width(&self) -> u32 {
        self.width
    }

    pub fn height(&self) -> u32 {
        self.height
    }

    pub fn format(&self) -> TextureFormat {
        self.format
    }

    pub fn levels(&self) -> u32 {
        self.levels
    }

    pub fn depth_or_layers(&self) -> u32 {
        self.depth_or_layers
    }

    pub fn create_view(&self, desc: &ViewDesc) -> TextureView {
        let raw = self.raw.create_view(&wgpu::TextureViewDescriptor {
            label: None,
            format: None,
            dimension: Some(to_wgpu_view_dim(desc.dimension)),
            usage: None,
            aspect: wgpu::TextureAspect::All,
            base_mip_level: desc.base_level,
            mip_level_count: desc.level_count,
            base_array_layer: desc.base_layer,
            array_layer_count: desc.layer_count,
        });
        TextureView { raw: Arc::new(raw), transient: self.transient }
    }
}

#[derive(Clone)]
pub struct TextureView {
    raw: Arc<wgpu::TextureView>,
    transient: bool,
}

#[derive(Clone)]
pub struct Sampler {
    raw: Arc<wgpu::Sampler>,
}

#[derive(Clone)]
pub struct QuerySet {
    raw: Arc<wgpu::QuerySet>,
    count: u32,
}

impl QuerySet {
    pub fn count(&self) -> u32 {
        self.count
    }
}

#[derive(Clone)]
pub struct ShaderModule {
    raw: Arc<wgpu::ShaderModule>,
}

#[derive(Clone)]
pub struct BindGroupLayout {
    bgl: Arc<wgpu::BindGroupLayout>,
    pipeline_layout: Arc<wgpu::PipelineLayout>,
}

#[derive(Clone)]
pub struct BindGroup {
    raw: Arc<wgpu::BindGroup>,
}

#[derive(Clone)]
pub struct ComputePipeline {
    raw: Arc<wgpu::ComputePipeline>,
}

#[derive(Clone)]
pub struct RenderPipeline {
    raw: Arc<wgpu::RenderPipeline>,
}

// ---- commands -----------------------------------------------------------------------------------

pub struct CommandEncoder {
    raw: wgpu::CommandEncoder,
    device: Device,
    clock_slot: Option<u32>,
}

pub struct CommandBuffer {
    raw: wgpu::CommandBuffer,
    clock_readback: Option<wgpu::Buffer>,
}

impl CommandEncoder {
    pub fn copy_buffer_to_buffer(
        &mut self,
        src: &Buffer,
        src_offset: u64,
        dst: &Buffer,
        dst_offset: u64,
        size: u64,
    ) {
        if size == 0 {
            return;
        }
        self.raw.copy_buffer_to_buffer(&src.raw, src_offset, &dst.raw, dst_offset, size);
    }

    pub fn copy_buffer_to_texture(
        &mut self,
        src: BufferCopy<'_>,
        dst: TextureCopy<'_>,
        extent: [u32; 3],
    ) {
        if extent.contains(&0) {
            return;
        }
        self.raw.copy_buffer_to_texture(
            wgpu::TexelCopyBufferInfo {
                buffer: &src.buffer.raw,
                layout: wgpu::TexelCopyBufferLayout {
                    offset: src.offset,
                    bytes_per_row: Some(src.bytes_per_row),
                    rows_per_image: Some(src.rows_per_image),
                },
            },
            wgpu::TexelCopyTextureInfo {
                texture: &dst.texture.raw,
                mip_level: dst.level,
                origin: wgpu::Origin3d { x: dst.origin[0], y: dst.origin[1], z: dst.origin[2] },
                aspect: wgpu::TextureAspect::All,
            },
            wgpu::Extent3d {
                width: extent[0],
                height: extent[1],
                depth_or_array_layers: extent[2],
            },
        );
    }

    pub fn copy_texture_to_buffer(
        &mut self,
        src: TextureCopy<'_>,
        dst: BufferCopy<'_>,
        extent: [u32; 3],
    ) {
        if extent.contains(&0) {
            return;
        }
        self.raw.copy_texture_to_buffer(
            wgpu::TexelCopyTextureInfo {
                texture: &src.texture.raw,
                mip_level: src.level,
                origin: wgpu::Origin3d { x: src.origin[0], y: src.origin[1], z: src.origin[2] },
                aspect: wgpu::TextureAspect::All,
            },
            wgpu::TexelCopyBufferInfo {
                buffer: &dst.buffer.raw,
                layout: wgpu::TexelCopyBufferLayout {
                    offset: dst.offset,
                    bytes_per_row: Some(dst.bytes_per_row),
                    rows_per_image: Some(dst.rows_per_image),
                },
            },
            wgpu::Extent3d {
                width: extent[0],
                height: extent[1],
                depth_or_array_layers: extent[2],
            },
        );
    }

    pub fn copy_texture_to_texture(
        &mut self,
        src: TextureCopy<'_>,
        dst: TextureCopy<'_>,
        extent: [u32; 3],
    ) {
        if extent.contains(&0) {
            return;
        }
        self.raw.copy_texture_to_texture(
            wgpu::TexelCopyTextureInfo {
                texture: &src.texture.raw,
                mip_level: src.level,
                origin: wgpu::Origin3d { x: src.origin[0], y: src.origin[1], z: src.origin[2] },
                aspect: wgpu::TextureAspect::All,
            },
            wgpu::TexelCopyTextureInfo {
                texture: &dst.texture.raw,
                mip_level: dst.level,
                origin: wgpu::Origin3d { x: dst.origin[0], y: dst.origin[1], z: dst.origin[2] },
                aspect: wgpu::TextureAspect::All,
            },
            wgpu::Extent3d {
                width: extent[0],
                height: extent[1],
                depth_or_array_layers: extent[2],
            },
        );
    }

    pub fn resolve_query_set(
        &mut self,
        queries: &QuerySet,
        first: u32,
        count: u32,
        dst: &Buffer,
        offset: u64,
    ) {
        self.raw.resolve_query_set(&queries.raw, first..first + count, &dst.raw, offset);
    }

    pub fn timed_compute_open(&self) -> bool {
        false
    }

    pub fn begin_compute_pass(
        &mut self,
        label: &str,
        timestamps: Option<PassTimestamps<'_>>,
    ) -> ComputePass<'_> {
        let timestamp_writes = timestamps.map(|t| wgpu::ComputePassTimestampWrites {
            query_set: &t.queries.raw,
            beginning_of_pass_write_index: Some(t.begin),
            end_of_pass_write_index: Some(t.end),
        });
        let raw = self.raw.begin_compute_pass(&wgpu::ComputePassDescriptor {
            label: Some(label),
            timestamp_writes,
        });
        ComputePass { raw }
    }

    pub fn begin_render_pass(&mut self, desc: &RenderPassDesc<'_>) -> RenderPass<'_> {
        let multi_draw = self
            .device
            .0
            .wgpu_features
            .contains(wgpu::Features::MULTI_DRAW_INDIRECT_COUNT);
        fn make_color<'a>(
            c: &'a crate::ColorAttachment<'a>,
        ) -> Option<wgpu::RenderPassColorAttachment<'a>> {
            let load = match c.load {
                LoadOp::Load => wgpu::LoadOp::Load,
                LoadOp::Clear([r, g, b, a]) => {
                    wgpu::LoadOp::Clear(wgpu::Color { r, g, b, a })
                }
            };
            let store = if c.store == StoreOp::DontCare || c.view.transient {
                wgpu::StoreOp::Discard
            } else {
                wgpu::StoreOp::Store
            };
            Some(wgpu::RenderPassColorAttachment {
                view: &c.view.raw,
                depth_slice: None,
                resolve_target: None,
                ops: wgpu::Operations { load, store },
            })
        }
        let mut stack_colors: [Option<wgpu::RenderPassColorAttachment<'_>>; 8] = [const { None }; 8];
        let heap_colors: Vec<Option<wgpu::RenderPassColorAttachment<'_>>>;
        let color_attachments: &[Option<wgpu::RenderPassColorAttachment<'_>>] =
            if desc.colors.len() <= stack_colors.len() {
                for (dst, c) in stack_colors.iter_mut().zip(desc.colors) {
                    *dst = make_color(c);
                }
                &stack_colors[..desc.colors.len()]
            } else {
                heap_colors = desc.colors.iter().map(make_color).collect();
                &heap_colors
            };
        let depth_stencil_attachment = desc.depth.as_ref().map(|d| {
            let load = match d.load {
                LoadOp::Load => wgpu::LoadOp::Load,
                LoadOp::Clear(v) => wgpu::LoadOp::Clear(v),
            };
            let store = if d.store == StoreOp::DontCare || d.view.transient {
                wgpu::StoreOp::Discard
            } else {
                wgpu::StoreOp::Store
            };
            wgpu::RenderPassDepthStencilAttachment {
                view: &d.view.raw,
                depth_ops: Some(wgpu::Operations { load, store }),
                stencil_ops: None,
            }
        });
        let timestamp_writes = desc.timestamps.map(|t| wgpu::RenderPassTimestampWrites {
            query_set: &t.queries.raw,
            beginning_of_pass_write_index: Some(t.begin),
            end_of_pass_write_index: Some(t.end),
        });
        let raw = self.raw.begin_render_pass(&wgpu::RenderPassDescriptor {
            label: Some(desc.label),
            color_attachments: &color_attachments,
            depth_stencil_attachment,
            timestamp_writes,
            occlusion_query_set: None,
            multiview_mask: None,
        });
        RenderPass { raw, multi_draw }
    }

    pub fn finish(mut self) -> CommandBuffer {
        let clock_readback = if let (Some(slot), Some(clock)) = (self.clock_slot, &self.device.0.clock) {
            let begin = slot * 2;
            let end = begin + 1;
            self.raw.write_timestamp(&clock.queries, end);
            let byte_off = u64::from(slot) * wgpu::QUERY_RESOLVE_BUFFER_ALIGNMENT;
            self.raw.resolve_query_set(&clock.queries, begin..begin + 2, &clock.resolve, byte_off);
            let rb = clock.take_readback(&self.device.0.device);
            self.raw.copy_buffer_to_buffer(&clock.resolve, byte_off, &rb, 0, 16);
            Some(rb)
        } else {
            None
        };
        CommandBuffer { raw: self.raw.finish(), clock_readback }
    }
}

pub struct ComputePass<'a> {
    raw: wgpu::ComputePass<'a>,
}

impl ComputePass<'_> {
    pub fn set_pipeline(&mut self, p: &ComputePipeline) {
        self.raw.set_pipeline(&p.raw);
    }

    pub fn set_bind_group(&mut self, group: &BindGroup, offsets: &[u32]) {
        self.raw.set_bind_group(0, &*group.raw, offsets);
    }

    pub fn dispatch(&mut self, x: u32, y: u32, z: u32) {
        self.raw.dispatch_workgroups(x, y, z);
    }

    pub fn dispatch_indirect(&mut self, buffer: &Buffer, offset: u64) {
        self.raw.dispatch_workgroups_indirect(&buffer.raw, offset);
    }
}

pub struct RenderPass<'a> {
    raw: wgpu::RenderPass<'a>,
    multi_draw: bool,
}

impl RenderPass<'_> {
    pub fn set_pipeline(&mut self, p: &RenderPipeline) {
        self.raw.set_pipeline(&p.raw);
    }

    pub fn set_bind_group(&mut self, group: &BindGroup, offsets: &[u32]) {
        self.raw.set_bind_group(0, &*group.raw, offsets);
    }

    pub fn set_viewport(&mut self, x: f32, y: f32, w: f32, h: f32, min: f32, max: f32) {
        self.raw.set_viewport(x, y, w, h, min, max);
    }

    pub fn set_scissor_rect(&mut self, x: u32, y: u32, w: u32, h: u32) {
        self.raw.set_scissor_rect(x, y, w, h);
    }

    pub fn set_index_buffer(&mut self, buffer: &Buffer, offset: u64) {
        self.raw.set_index_buffer(buffer.raw.slice(offset..), wgpu::IndexFormat::Uint32);
    }

    pub fn draw(&mut self, vertices: std::ops::Range<u32>, instances: std::ops::Range<u32>) {
        self.raw.draw(vertices, instances);
    }

    pub fn draw_indexed(
        &mut self,
        indices: std::ops::Range<u32>,
        base_vertex: i32,
        instances: std::ops::Range<u32>,
    ) {
        self.raw.draw_indexed(indices, base_vertex, instances);
    }

    pub fn draw_indirect(&mut self, buffer: &Buffer, offset: u64) {
        self.raw.draw_indirect(&buffer.raw, offset);
    }

    pub fn draw_indexed_indirect(&mut self, buffer: &Buffer, offset: u64) {
        self.raw.draw_indexed_indirect(&buffer.raw, offset);
    }

    pub fn multi_draw_indirect(&mut self, buffer: &Buffer, offset: u64, count: u32) {
        if self.multi_draw {
            self.raw.multi_draw_indirect(&buffer.raw, offset, count);
        } else {
            for i in 0..count {
                self.raw.draw_indirect(&buffer.raw, offset + u64::from(i) * 16);
            }
        }
    }

    pub fn multi_draw_indexed_indirect(&mut self, buffer: &Buffer, offset: u64, count: u32) {
        if self.multi_draw {
            self.raw.multi_draw_indexed_indirect(&buffer.raw, offset, count);
        } else {
            for i in 0..count {
                self.raw.draw_indexed_indirect(&buffer.raw, offset + u64::from(i) * 20);
            }
        }
    }
}

// ---- surface ------------------------------------------------------------------------------------

/// Exact native swapchain format configured on a [`Surface`], preserving formats like `Bgra8Unorm`
/// that differ from the engine's canonical `Rgba8` offscreen screen format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SurfaceFormat(pub(crate) wgpu::TextureFormat);

impl From<TextureFormat> for SurfaceFormat {
    fn from(f: TextureFormat) -> Self {
        Self(to_wgpu_format(f))
    }
}

pub struct Surface {
    raw: wgpu::Surface<'static>,
    device: Device,
    config: Option<SurfaceConfig>,
    asked: (bool, bool),
    done: (bool, bool),
    format: TextureFormat,
    raw_format: wgpu::TextureFormat,
    next_id: u64,
    presented: Vec<(u64, Instant)>,
    // Kept alive until after `raw` is dropped.
    _window: Arc<dyn Window>,
}

pub struct SurfaceTexture {
    raw: wgpu::SurfaceTexture,
    pub texture: Texture,
    pub view: TextureView,
}

impl Surface {
    pub fn format(&self) -> TextureFormat {
        self.format
    }

    pub fn surface_format(&self) -> SurfaceFormat {
        SurfaceFormat(self.raw_format)
    }

    pub fn set_space(&mut self, hdr: bool, p3: bool) -> (bool, bool) {
        self.asked = (hdr, p3);
        if let Some(c) = self.config {
            let _ = self.configure(&c);
        }
        self.done
    }

    pub fn headroom(&self) -> f32 {
        let hdr = self.raw.display_hdr_info(&self.device.0.adapter);
        hdr.headroom.and_then(|h| h.current).unwrap_or(1.0)
    }

    pub fn configure(&mut self, c: &SurfaceConfig) -> Result<()> {
        self.config = Some(*c);
        let caps = self.raw.get_capabilities(&self.device.0.adapter);
        if caps.formats.is_empty() {
            return Err("surface supports no formats".into());
        }
        let want_hdr = self.asked.0 && caps.formats.contains(&wgpu::TextureFormat::Rgba16Float);
        let (fmt, color_space, out_fmt, got_hdr) = if want_hdr {
            (
                wgpu::TextureFormat::Rgba16Float,
                wgpu::SurfaceColorSpace::ExtendedSrgbLinear,
                TextureFormat::Rgba16Float,
                true,
            )
        } else if caps.formats.contains(&wgpu::TextureFormat::Rgba8Unorm) {
            (
                wgpu::TextureFormat::Rgba8Unorm,
                wgpu::SurfaceColorSpace::Auto,
                TextureFormat::Rgba8,
                false,
            )
        } else if caps.formats.contains(&wgpu::TextureFormat::Bgra8Unorm) {
            (
                wgpu::TextureFormat::Bgra8Unorm,
                wgpu::SurfaceColorSpace::Auto,
                TextureFormat::Rgba8,
                false,
            )
        } else {
            let f = caps.formats[0];
            let logical = if f == wgpu::TextureFormat::Rgba16Float {
                TextureFormat::Rgba16Float
            } else {
                TextureFormat::Rgba8
            };
            (f, wgpu::SurfaceColorSpace::Auto, logical, f == wgpu::TextureFormat::Rgba16Float)
        };
        let present_mode = {
            let want = to_wgpu_present(c.present);
            if caps.present_modes.contains(&want) {
                want
            } else {
                wgpu::PresentMode::Fifo
            }
        };
        self.raw.configure(
            &self.device.0.device,
            &wgpu::SurfaceConfiguration {
                usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
                format: fmt,
                color_space,
                width: c.width.max(1),
                height: c.height.max(1),
                present_mode,
                desired_maximum_frame_latency: c.frames.clamp(1, 3),
                alpha_mode: caps
                    .alpha_modes
                    .first()
                    .copied()
                    .unwrap_or(wgpu::CompositeAlphaMode::Auto),
                view_formats: Vec::new(),
            },
        );
        self.format = out_fmt;
        self.raw_format = fmt;
        self.done = (got_hdr, self.asked.1 && got_hdr);
        Ok(())
    }

    pub fn acquire(&mut self) -> Result<SurfaceTexture> {
        let frame = match self.raw.get_current_texture() {
            wgpu::CurrentSurfaceTexture::Success(t) | wgpu::CurrentSurfaceTexture::Suboptimal(t) => t,
            other => return Err(Error(format!("acquire surface texture: {other:?}"))),
        };
        let w = frame.texture.width();
        let h = frame.texture.height();
        let view_raw = frame.texture.create_view(&wgpu::TextureViewDescriptor::default());
        let texture = Texture {
            raw: Arc::new(TrackedTexture {
                raw: frame.texture.clone(),
                tag: VramTag::Targets,
                bytes: 0,
                owned: false,
                pool_key: None,
                ledger: None,
            }),
            width: w,
            height: h,
            depth_or_layers: 1,
            levels: 1,
            format: self.format,
            transient: false,
        };
        let view = TextureView { raw: Arc::new(view_raw), transient: false };
        Ok(SurfaceTexture { raw: frame, texture, view })
    }

    pub fn present(&mut self, frame: SurfaceTexture) -> Result<u64> {
        let id = self.next_id;
        self.next_id += 1;
        self.device.0.queue.present(frame.raw);
        self.presented.push((id, Instant::now()));
        Ok(id)
    }

    pub fn take_presented(&mut self) -> Vec<(u64, Instant)> {
        std::mem::take(&mut self.presented)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vram_ledger_and_texture_classification() {
        use crate::TextureUsage;
        let mut ledger = VramLedger::new();
        ledger.alloc(VramTag::Targets, 4 << 20);
        ledger.alloc(VramTag::Atlas, 46 << 20);
        assert_eq!(ledger.snapshot().live_bytes, 50 << 20);
        assert_eq!(ledger.snapshot().peak_bytes, 50 << 20);
        ledger.free(VramTag::Targets, 4 << 20);
        assert_eq!(ledger.snapshot().live_bytes, 46 << 20);
        assert_eq!(ledger.snapshot().peak_bytes, 50 << 20);
        ledger.reset_peak();
        assert_eq!(ledger.snapshot().peak_bytes, 46 << 20);

        let rc_desc = TextureDesc {
            label: "rc_rad",
            width: 256,
            height: 128,
            depth_or_layers: 4,
            levels: 1,
            dimension: TextureDimension::D3,
            format: TextureFormat::Rgba16Float,
            usage: TextureUsage {
                sampled: true,
                storage: true,
                render: false,
                copy_src: false,
                copy_dst: false,
                transient: false,
            },
        };
        let (tag, bytes) = classify_texture(&rc_desc);
        assert_eq!(tag, VramTag::RadianceCache);
        assert_eq!(bytes, 256 * 128 * 4 * 8);

        let mut trans_desc = rc_desc;
        trans_desc.dimension = TextureDimension::D2;
        trans_desc.usage.transient = true;
        assert_eq!(classify_texture(&trans_desc), (VramTag::Targets, 0));
    }
}
