//! GPU pipeline compilation, shared pool caching, hot-reload swapping, and render variants.

use super::*;

struct HashFmt<'a>(&'a mut StateHash);

impl std::fmt::Write for HashFmt<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.update(s.as_bytes());
        Ok(())
    }
}

/// FNV-1a 64 of a pipeline's manifest entry and its WGSL: what a hot reload compares, rather
/// than keeping a copy of every shader. Not its WGSL file's name, which is its place among the
/// build's pipelines (`pipeline_3.metal`): a pipeline added or dropped before it moves it, and the
/// next build keeps it all the same.
pub(crate) fn pipeline_key(p: &wrela_abi::manifest::Pipeline, source: &[u8]) -> u64 {
    use std::fmt::Write as _;
    let wrela_abi::manifest::Pipeline {
        name,
        shader: _,
        stage,
        uniform,
        bindings,
        debug_flag,
        requires,
        conditional,
        strict,
        standin,
        sizes,
        kept,
        work,
        unbounded,
        static_cost,
        overrides,
    } = p;
    let mut hash = StateHash::new();
    let mut w = HashFmt(&mut hash);
    let _ = write!(
        w,
        "{name:?}|{stage:?}|{uniform:?}|{bindings:?}|{debug_flag:?}|{requires:?}|{conditional}|{strict}|{standin:?}|{sizes:?}|{kept}|{work:?}|{unbounded:?}|{static_cost:?}|{overrides:?}\n"
    );
    hash.update(source);
    hash.value()
}

/// A colour texture binding's format, which the manifest's parser requires of it.
pub(super) fn colour_format(b: &ResourceBinding) -> TextureFormat {
    b.format.expect("the manifest's parser gives every colour texture binding its format")
}

/// A texture binding's view dimension.
pub(super) fn view_dimension(kind: BindingKind) -> wrela_gpu::ViewDimension {
    match kind.view_kind() {
        Some(TextureKind::D3) => wrela_gpu::ViewDimension::D3,
        Some(TextureKind::Array) => wrela_gpu::ViewDimension::D2Array,
        Some(TextureKind::Cube) => wrela_gpu::ViewDimension::Cube,
        Some(TextureKind::D2) | None => wrela_gpu::ViewDimension::D2,
    }
}

/// How a shader reads a colour texture of format `f`: filtered floats, unfiltered floats, or
/// unsigned integers.
pub(super) fn sample_type(f: TextureFormat) -> wrela_gpu::SampleType {
    if f.is_uint() {
        wrela_gpu::SampleType::Uint
    } else {
        wrela_gpu::SampleType::Float { filterable: f.filterable() }
    }
}

/// The target formats a render pipeline is made for: its colour formats (none in a pass that
/// draws only depths), and a depth format (or none).
pub(super) type Targets = (Vec<TextureFormat>, Option<TextureFormat>);

/// Shared GPU device and compiled pipeline cache across `wrela-host --serve` slots so concurrent
/// worktrees and scene slots reuse already-compiled SPIR-V/MSL pipelines instead of recompiling
/// all 114+ shaders on a new device.
pub struct SharedGpuPool {
    pub(super) device: wrela_gpu::Device,
    pub(super) pipelines: std::sync::RwLock<HashMap<u64, Pipeline>>,
}

impl std::fmt::Debug for SharedGpuPool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let count = self.pipelines.read().map(|g| g.len()).unwrap_or(0);
        f.debug_struct("SharedGpuPool").field("cached_pipelines", &count).finish()
    }
}

impl SharedGpuPool {
    fn new(device: wrela_gpu::Device) -> Self {
        Self { device, pipelines: std::sync::RwLock::new(HashMap::new()) }
    }

    fn get(&self, key: u64) -> Option<Pipeline> {
        self.pipelines.read().ok()?.get(&key).cloned()
    }

    fn insert_slice(&self, keys: &[u64], pipelines: &[Pipeline]) {
        let cap = std::env::var("WRELA_GPU_POOL_MAX")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n >= 32)
            .unwrap_or(80);
        if let Ok(mut guard) = self.pipelines.write() {
            let new_keys = keys
                .iter()
                .zip(pipelines)
                .filter(|&(k, p)| !matches!(p.kind, Kind::Pending) && !guard.contains_key(k))
                .count();
            if guard.len() + new_keys > cap {
                guard.clear();
            }
            for (&k, p) in keys.iter().zip(pipelines) {
                if !matches!(p.kind, Kind::Pending) && guard.len() < cap {
                    guard.insert(k, p.clone());
                }
            }
        }
    }

    pub fn cached_pipelines(&self) -> usize {
        self.pipelines.read().map(|g| g.len()).unwrap_or(0)
    }

    pub fn clear_unused(&self, keep: &HashSet<u64>) -> usize {
        if let Ok(mut guard) = self.pipelines.write() {
            let before = guard.len();
            guard.retain(|k, _| keep.contains(k));
            before.saturating_sub(guard.len())
        } else {
            0
        }
    }
}

#[derive(Clone)]
pub(crate) struct Pipeline {
    pub(super) name: Arc<str>,
    pub(super) kind: Kind,
    pub(super) layout: wrela_gpu::BindGroupLayout,
    /// The uniform block's binding and size, if it has one.
    pub(super) uniform: Option<(u32, u32)>,
    pub(super) bindings: Vec<ResourceBinding>,
    /// A debug build's: where its bounds checks' flag is bound.
    pub(super) debug_flag: Option<u32>,
    /// A compute pipeline's most work an invocation, as its build states it, which a dispatch is
    /// weighed by before it runs (`crate::step`).
    pub(super) bound: crate::step::Bound,
    /// A compute pipeline's invocations a workgroup (a render pipeline's is 1).
    pub(super) per_group: u64,
    /// A render pipeline's screen targets: whether each has depth. An HDR screen draws them
    /// with its own colour format.
    pub(super) screen_depths: Vec<bool>,
}

#[derive(Clone)]
pub(super) enum Kind {
    Compute(wrela_gpu::ComputePipeline),
    Render {
        module: wrela_gpu::ShaderModule,
        vertex: String,
        fragment: String,
        /// How each colour output meets its target's (the manifest's `blends`).
        blends: Vec<Blend>,
        /// The manifest's `cull`, `depth_bias` and `depth`.
        cull: Cull,
        depth_bias: DepthBias,
        depth: DepthState,
        overrides: Vec<(String, f64)>,
        variants: HashMap<Targets, wrela_gpu::RenderPipeline>,
    },
    /// Its shader needs device features this device hasn't (the manifest's `requires`): the
    /// checker refuses a command that records it.
    Unavailable,
    /// A conditional (tier-1) pipeline deferred until its first dispatch or draw.
    Pending,
}

/// Pipelines built for another build, by key (`std::reload::prepare`), and the device epoch
/// they were built on (`std::gpu::device_epoch`): another epoch's are another device's.
pub(crate) struct Ready {
    pub(super) epoch: u32,
    pub(super) pipelines: Vec<(u64, Pipeline)>,
}

/// Builds pipelines on a device: [`Gpu::builder`]'s, on a thread of its own while a program
/// runs (`std::reload::prepare`).
pub(crate) struct Builder {
    pub(super) device: wrela_gpu::Device,
    pub(super) limits: wrela_gpu::Limits,
    pub(super) built: Arc<AtomicUsize>,
    /// Whether each pipeline built is reported on stderr ([`crate::pipeline_report`]).
    pub(super) report: bool,
    /// The device epoch its device is ([`Ready::epoch`]).
    pub(super) epoch: u32,
}

impl Builder {
    /// Each of the build's pipelines that `have` doesn't hold (by key), built: with its key.
    pub(crate) fn build_all(
        &self,
        manifest: &Manifest,
        shaders: &[Arc<[u8]>],
        have: &HashSet<u64>,
    ) -> Result<Ready> {
        let mut keys = Vec::new();
        let mut missing = Vec::new();
        for (p, source) in manifest.pipelines.iter().zip(shaders) {
            let key = pipeline_key(p, source);
            if !have.contains(&key) && !keys.contains(&key) {
                keys.push(key);
                missing.push((p, source.as_ref()));
            }
        }
        let pipelines = keys.into_iter().zip(self.build_many(&missing)?).collect();
        Ok(Ready { epoch: self.epoch, pipelines })
    }

    /// Each of `jobs` built, in order, on as many threads as the machine has cores. Returns the
    /// first failure in order, if any.
    fn build_many(
        &self,
        jobs: &[(&wrela_abi::manifest::Pipeline, &[u8])],
    ) -> Result<Vec<Pipeline>> {
        let cores = std::env::var("WRELA_BUILD_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n >= 1)
            .unwrap_or_else(|| {
                let avail = std::thread::available_parallelism().map_or(1, |n| n.get());
                if crate::low_ram_machine() { avail.min(6) } else { avail }
            });
        // A report times each pipeline's build, so they're built one at a time.
        let threads = if self.report { 1 } else { cores.min(jobs.len()) };
        // Pre-parse each distinct multi-entry WGSL module once in parallel before worker threads
        // compile pipelines, so `create_shader_module` runs at most once per `.wgsl` file instead of
        // racing across threads.
        let features = self.device.features();
        let mut unique_modules: Vec<(&str, &[u8])> = Vec::new();
        {
            let mut seen_ptrs: HashSet<(usize, usize)> = HashSet::new();
            let mut seen_mods: HashSet<(&str, usize, u64)> = HashSet::new();
            for &(p, source) in jobs {
                if p.requires.iter().any(|f| !features.has(f)) {
                    continue;
                }
                if !seen_ptrs.insert((source.as_ptr() as usize, source.len())) {
                    continue;
                }
                let mut h = StateHash::new();
                h.update(source);
                if seen_mods.insert((p.shader.as_str(), source.len(), h.value())) {
                    unique_modules.push((p.shader.as_str(), source));
                }
            }
        }
        if unique_modules.len() == 1 && jobs.len() > 1 && threads > 1 {
            // Single shared multi-entry WGSL (common on hot-reload): pre-parse once before
            // spawning worker threads so all workers hit `shader_cache` instead of racing.
            let (label, src) = unique_modules[0];
            let _ = self.device.create_shader_module(label, src);
        } else if unique_modules.len() > 1 && threads > 1 {
            let mod_next = AtomicUsize::new(0);
            let mod_threads = threads.min(unique_modules.len());
            std::thread::scope(|scope| {
                for _ in 0..mod_threads {
                    scope.spawn(|| loop {
                        let i = mod_next.fetch_add(1, Ordering::Relaxed);
                        let Some(&(label, src)) = unique_modules.get(i) else { break };
                        let _ = self.device.create_shader_module(label, src);
                    });
                }
            });
        }
        if threads <= 1 {
            let out: Result<Vec<Pipeline>> =
                jobs.iter().map(|(p, source)| self.build(p, source)).collect();
            if !jobs.is_empty() {
                self.device.flush_pipeline_cache();
            }
            return out;
        }
        let next = AtomicUsize::new(0);
        let mut results: Vec<Option<Result<Pipeline>>> = (0..jobs.len()).map(|_| None).collect();
        let done = Mutex::new(&mut results);
        std::thread::scope(|scope| {
            for _ in 0..threads {
                scope.spawn(|| {
                    self.device.with_compile_cache(|| {
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            let Some((p, source)) = jobs.get(i) else { break };
                            let r = self.build(p, source);
                            crate::locked(&done)[i] = Some(r);
                        }
                    });
                });
            }
        });
        self.device.flush_pipeline_cache();
        results.into_iter().map(|r| r.expect("every job ran")).collect()
    }

    /// Builds metadata and bind group layout for a deferred tier-1 pipeline without compiling its
    /// shader until first use.
    fn stub(&self, p: &wrela_abi::manifest::Pipeline) -> Pipeline {
        let features = self.device.features();
        let unavailable = p.requires.iter().any(|f| !features.has(f));
        let layout = if unavailable {
            self.device.create_bind_group_layout(&[])
        } else {
            self.device.create_bind_group_layout(&layout_entries(p))
        };
        Pipeline {
            name: p.name.as_str().into(),
            kind: if unavailable { Kind::Unavailable } else { Kind::Pending },
            layout,
            uniform: p.uniform.as_ref().map(|u| (u.binding, u.size)),
            bindings: p.bindings.clone(),
            debug_flag: p.debug_flag,
            bound: crate::step::Bound::of(p),
            screen_depths: match &p.stage {
                Stage::Render { targets, .. } => {
                    targets.iter().filter(|t| t.screen).map(|t| t.depth).collect()
                }
                Stage::Compute { .. } => Vec::new(),
            },
            per_group: match &p.stage {
                Stage::Compute { workgroup_size, .. } => {
                    workgroup_size.iter().map(|&n| u64::from(n)).product()
                }
                Stage::Render { .. } => 1,
            },
        }
    }

    fn build(&self, p: &wrela_abi::manifest::Pipeline, source: &[u8]) -> Result<Pipeline> {
        self.built.fetch_add(1, Ordering::Relaxed);
        let began = std::time::Instant::now();
        let shader_err = |message: String| Error::Shader {
            pipeline: p.name.clone(),
            shader: p.shader.clone(),
            message,
        };
        if let Some(u) = &p.uniform {
            let limit = match u.space {
                UniformSpace::Uniform => self.limits.max_uniform_buffer_binding_size,
                UniformSpace::Storage => self.limits.max_storage_buffer_binding_size,
            };
            if u64::from(u.size) > limit {
                return Err(shader_err(format!(
                    "its uniform block is {} bytes; the limit is {limit}",
                    u.size
                )));
            }
        }
        // A shader that needs a feature this device hasn't isn't built: the checker refuses a
        // command that records it, naming the feature.
        let features = self.device.features();
        let unavailable = p.requires.iter().any(|f| !features.has(f));
        let layout = if unavailable {
            self.device.create_bind_group_layout(&[])
        } else {
            self.device.create_bind_group_layout(&layout_entries(p))
        };
        let overrides_vec: Vec<(String, f64)> =
            p.overrides.iter().map(|(k, &v)| (k.clone(), v)).collect();
        let overrides_ref: Vec<(&str, f64)> =
            overrides_vec.iter().map(|(k, v)| (k.as_str(), *v)).collect();
        let kind = if unavailable {
            Kind::Unavailable
        } else {
            // Its WGSL, as the compiler wrote it for WebGPU.
            let module =
                self.device.create_shader_module(&p.shader, source).map_err(|e| shader_err(e.0))?;
            match &p.stage {
                Stage::Compute { entry, workgroup_size } => Kind::Compute(
                    self.device
                        .create_compute_pipeline(&wrela_gpu::ComputePipelineDesc {
                            label: &p.name,
                            layout: &layout,
                            module: &module,
                            entry,
                            workgroup_size: *workgroup_size,
                            overrides: &overrides_ref,
                        })
                        .map_err(|e| shader_err(e.0))?,
                ),
                Stage::Render {
                    vertex_entry,
                    fragment_entry,
                    blends,
                    cull,
                    depth_bias,
                    depth,
                    targets,
                    ..
                } => {
                    let mut kind = Kind::Render {
                        module,
                        vertex: vertex_entry.clone(),
                        fragment: fragment_entry.clone(),
                        blends: blends.clone(),
                        cull: *cull,
                        depth_bias: *depth_bias,
                        depth: *depth,
                        overrides: overrides_vec,
                        variants: HashMap::new(),
                    };
                    // A variant for each of its targets (the passes the program draws it in, which
                    // the compiler knows), now: a shader's errors come at load, and no pass waits to
                    // compile one.
                    for t in targets {
                        // A target the device can't draw into (rg11b10ufloat without its feature)
                        // is one the checker refuses a pass of.
                        if t.colors().any(|c| !c.info().renderable.on(|f| features.has(f))) {
                            continue;
                        }
                        // Nor one it can't blend into as the pipeline blends (a 32-bit float
                        // target without float32-blendable): the checker refuses such a draw.
                        if t.colors().enumerate().any(|(k, c)| {
                            blends.get(k).is_some_and(|&b| b != Blend::Replace)
                                && !c.info().blendable.on(|f| features.has(f))
                        }) {
                            continue;
                        }
                        let depth = t.depth.then_some(TextureFormat::Depth32Float);
                        let colors = t.colors().collect();
                        render_variant(&self.device, &p.name, &layout, &mut kind, (colors, depth))
                            .map_err(shader_err)?;
                    }
                    kind
                }
            }
        };
        if self.report {
            self.report(p, source, &kind, began.elapsed().as_secs_f64() * 1000.0);
        }
        Ok(Pipeline {
            name: p.name.as_str().into(),
            kind,
            layout,
            uniform: p.uniform.as_ref().map(|u| (u.binding, u.size)),
            bindings: p.bindings.clone(),
            debug_flag: p.debug_flag,
            bound: crate::step::Bound::of(p),
            screen_depths: match &p.stage {
                Stage::Render { targets, .. } => {
                    targets.iter().filter(|t| t.screen).map(|t| t.depth).collect()
                }
                Stage::Compute { .. } => Vec::new(),
            },
            per_group: match &p.stage {
                Stage::Compute { workgroup_size, .. } => {
                    workgroup_size.iter().map(|&n| u64::from(n)).product()
                }
                Stage::Render { .. } => 1,
            },
        })
    }
}

/// Bind group 0's layout of pipeline `p`, matching WGSL `@group(0) @binding(b)`
/// (`wrela_abi::manifest::layout`).
pub(crate) fn layout_entries(p: &wrela_abi::manifest::Pipeline) -> Vec<wrela_gpu::LayoutEntry> {
    wrela_abi::manifest::layout(p)
        .iter()
        .map(|e| wrela_gpu::LayoutEntry {
            binding: e.binding,
            visibility: e.visibility,
            ty: binding_type(e, p),
            order_independent: matches!(e.entry, wrela_abi::manifest::LayoutBinding::DebugFlag),
        })
        .collect()
}

/// What a layout entry of pipeline `p` binds.
pub(super) fn binding_type(
    e: &wrela_abi::manifest::LayoutEntry,
    p: &wrela_abi::manifest::Pipeline,
) -> wrela_gpu::BindingType {
    use wrela_abi::manifest::LayoutBinding as Entry;
    use wrela_gpu::BindingType as T;
    match e.entry {
        Entry::Uniforms { space, size } => match space {
            UniformSpace::Uniform => T::Uniform { dynamic: true, size: u64::from(size) },
            UniformSpace::Storage => {
                T::Storage { read_only: true, dynamic: true, size: u64::from(size) }
            }
        },
        Entry::DebugFlag => T::Storage { read_only: false, dynamic: false, size: 0 },
        Entry::Binding(kind) => match kind {
            BindingKind::Read | BindingKind::ReadWrite => {
                T::Storage { read_only: kind == BindingKind::Read, dynamic: false, size: 0 }
            }
            BindingKind::Texture
            | BindingKind::DepthTexture
            | BindingKind::Texture3d
            | BindingKind::TextureArray
            | BindingKind::TextureCube
            | BindingKind::DepthTextureArray => {
                let b = p.bindings.iter().find(|b| b.binding == e.binding);
                let sample_type = match b {
                    _ if kind.is_depth() => wrela_gpu::SampleType::Depth,
                    Some(b) => sample_type(colour_format(b)),
                    None => wrela_gpu::SampleType::Float { filterable: true },
                };
                T::Texture { sample_type, dimension: view_dimension(kind) }
            }
            BindingKind::Sampler => T::Sampler { comparison: false, filtering: true },
            BindingKind::ComparisonSampler => T::Sampler { comparison: true, filtering: true },
            BindingKind::NonFilteringSampler => T::Sampler { comparison: false, filtering: false },
            BindingKind::StorageTexture
            | BindingKind::StorageTextureArray
            | BindingKind::StorageTexture3d => {
                let format = p
                    .bindings
                    .iter()
                    .find(|b| b.binding == e.binding)
                    .map_or(TextureFormat::Rgba8, colour_format);
                T::StorageTexture { format, dimension: view_dimension(kind) }
            }
        },
    }
}

impl Builder {
    /// Reports the pipeline built of `p` on stderr, in a line, as it's built
    /// ([`crate::pipeline_report`]).
    fn report(&self, p: &wrela_abi::manifest::Pipeline, source: &[u8], kind: &Kind, ms: f64) {
        use crate::pipeline_report::{Report, line};
        let report = match (&p.stage, kind) {
            (_, Kind::Unavailable) => Report::Unavailable { features: &p.requires },
            (Stage::Compute { workgroup_size, .. }, _) => Report::Compute {
                workgroup: *workgroup_size,
                metal: Err("webgpu runtime".into()),
                device_max: self.limits.max_compute_invocations_per_workgroup,
            },
            (Stage::Render { vertex_entry, fragment_entry, .. }, _) => Report::Render {
                vertex: vertex_entry,
                fragment: fragment_entry,
                variants: match kind {
                    Kind::Render { variants, .. } => variants.len(),
                    _ => 0,
                },
            },
        };
        let bytes = source.len();
        eprintln!(
            "{}  shader {bytes} B  built in {ms:.1} ms",
            line(&p.shader, &p.name, &report)
        );
    }
}

/// Makes a render pipeline's variant for `targets`, if it isn't made yet.
pub(super) fn render_variant(
    device: &wrela_gpu::Device,
    name: &str,
    layout: &wrela_gpu::BindGroupLayout,
    kind: &mut Kind,
    targets: Targets,
) -> std::result::Result<(), String> {
    let Kind::Render {
        module,
        vertex,
        fragment,
        blends,
        cull,
        depth_bias,
        depth,
        overrides,
        variants,
    } = kind
    else {
        return Ok(());
    };
    if variants.contains_key(&targets) {
        return Ok(());
    }
    let colors: Vec<wrela_gpu::ColorTarget> = targets
        .0
        .iter()
        .enumerate()
        .map(|(c, &format)| wrela_gpu::ColorTarget {
            format,
            blend: blends.get(c).copied().unwrap_or_default(),
        })
        .collect();
    let depth =
        targets.1.map(|format| wrela_gpu::DepthDesc { format, state: *depth, bias: *depth_bias });
    let overrides_ref: Vec<(&str, f64)> =
        overrides.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    // Triangle list, counter-clockwise front faces: WebGPU's defaults.
    let pipeline = device
        .create_render_pipeline(&wrela_gpu::RenderPipelineDesc {
            label: name,
            layout,
            module,
            vertex_entry: vertex,
            fragment_entry: fragment,
            colors: &colors,
            depth,
            cull: *cull,
            overrides: &overrides_ref,
        })
        .map_err(|e| e.0)?;
    variants.insert(targets, pipeline);
    Ok(())
}

impl Gpu {
    /// Builds the manifest's pipelines, keeping each of the ones it has whose manifest entry
    /// and WGSL are the same.
    pub(super) fn take_pipelines(&mut self, manifest: &Manifest, shaders: &[Arc<[u8]>]) -> Result<()> {
        if self.debug_flag.is_none() && manifest.pipelines.iter().any(|p| p.debug_flag.is_some()) {
            let tally = u64::from(manifest.tally_words.max(1));
            let words = if tally > 1 { tally + DRAWN_MOST * DRAWN_WORDS } else { tally };
            self.debug_flag = Some(DebugFlag {
                buffer: self.device.create_buffer(&wrela_gpu::BufferDesc {
                    label: "debug flag",
                    size: 4 * words,
                    mappable: false,
                }),
                ring: readback_buffer(&self.device, 4 * FLAG_RING * words),
                next: 0,
                queued: None,
                pending: std::collections::VecDeque::new(),
                labels: HashMap::new(),
                words,
                zeros: (words > 1).then(|| {
                    self.device.create_buffer(&wrela_gpu::BufferDesc {
                        label: "tally zeros",
                        size: 4 * (words - 1),
                        mappable: false,
                    })
                }),
                tally,
                drawn: Vec::new(),
            });
        }
        let old_keys = std::mem::take(&mut self.pipeline_keys);
        let mut old: HashMap<u64, Pipeline> =
            old_keys.into_iter().zip(std::mem::take(&mut self.pipelines)).collect();
        // The last build's spares go; those got ready for a build stay.
        self.spare.retain(|_, (_, prepared)| *prepared);
        let mut kept = Vec::new();
        let mut missing = Vec::new();
        let builder = self.builder();
        for (p, source) in manifest.pipelines.iter().zip(shaders) {
            let key = pipeline_key(p, source);
            let have = match (old.remove(&key), self.spare.remove(&key).map(|s| s.0)) {
                (Some(a), Some(b)) => {
                    if matches!(a.kind, Kind::Pending) && !matches!(b.kind, Kind::Pending) {
                        Some(b)
                    } else {
                        Some(a)
                    }
                }
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => self.shared_pool.as_ref().and_then(|pool| pool.get(key)),
            };
            if have.is_none() {
                if !self.report && p.conditional {
                    kept.push(Some(builder.stub(p)));
                } else {
                    missing.push((p, source.as_ref()));
                    kept.push(None);
                }
            } else {
                kept.push(have);
            }
            self.pipeline_keys.push(key);
        }
        let began = std::time::Instant::now();
        let mut built = builder.build_many(&missing)?.into_iter();
        self.build_ms += began.elapsed().as_secs_f64() * 1000.0;
        for have in kept {
            self.pipelines
                .push(have.unwrap_or_else(|| built.next().expect("one built for each missing")));
        }
        for (key, pipeline) in old {
            if !matches!(pipeline.kind, Kind::Pending) {
                self.spare.entry(key).or_insert((pipeline, false));
            }
        }
        self.bind_groups = vec![HashMap::new(); manifest.pipelines.len()];
        // Built for the screen as it is (a build taken while it's HDR draws it HDR).
        self.screen_variants()?;
        if let Some(ref pool) = self.shared_pool {
            pool.insert_slice(&self.pipeline_keys, &self.pipelines);
        }
        self.check_errors()
    }

    /// A fresh program on the same device: only immutable pipelines and upload allocations
    /// survive. In particular, a program that doesn't draw mustn't see the last one's screen.
    pub(crate) fn restart_build(
        &mut self,
        manifest: &Manifest,
        shaders: &[Arc<[u8]>],
    ) -> Result<()> {
        self.finish_build()?;
        // The screen as a new program's is: SDR, none made, and so the program is told; a window
        // shown HDR is set back at the frame's end unless the program asks it again.
        self.screen = None;
        self.screen_format = SCREEN_FORMAT;
        self.program_limits.screen = 0;
        self.program_limits.headroom = wrela_abi::Limits::HERE.headroom;
        self.screen_asked = Some((false, false));
        self.frame = 0;
        self.spare.clear();
        // A timer the host runs from the start begins again; one the last program asked for
        // goes with it.
        self.timer = match self.timer.take() {
            Some(t) if t.keep => Some(Timer::new(&self.device, t.serial, true)),
            _ => None,
        };
        self.take_build(manifest, shaders)
    }

    /// Takes the build `manifest` and `shaders` in place of the one whose work
    /// [`Gpu::finish_build`] finished: its pipelines, keeping each of the ones it has that are
    /// the same.
    pub(crate) fn take_build(&mut self, manifest: &Manifest, shaders: &[Arc<[u8]>]) -> Result<()> {
        self.manifest = manifest.clone();
        self.shaders = shaders.to_vec();
        self.take_pipelines(manifest, shaders)
    }

    /// Atomically swaps only changed pipelines on a live device while preserving VRAM resources.
    /// Flushes and waits for in-flight GPU work before touching pipelines, compiles all missing
    /// pipelines BEFORE mutating `self`, and leaves `self` completely intact if compilation fails.
    pub(crate) fn swap_pipelines_in_place(
        &mut self,
        manifest: &Manifest,
        shaders: &[Arc<[u8]>],
    ) -> Result<()> {
        self.pass = None;
        self.label = None;
        self.flush()?;
        self.collect()?;
        wait(&self.device);

        let builder = self.builder();
        let existing_keys: std::collections::HashSet<u64> = self
            .pipeline_keys
            .iter()
            .zip(&self.pipelines)
            .filter(|(_, p)| !matches!(p.kind, Kind::Pending))
            .map(|(&k, _)| k)
            .chain(self.spare.keys().copied())
            .collect();

        let mut new_keys = Vec::with_capacity(manifest.pipelines.len());
        let mut missing: Vec<(&wrela_abi::manifest::Pipeline, &[u8])> = Vec::new();
        let mut pooled: Vec<Option<Pipeline>> = Vec::with_capacity(manifest.pipelines.len());
        let mut need_built = Vec::with_capacity(manifest.pipelines.len());
        for (p, source) in manifest.pipelines.iter().zip(shaders) {
            let key = pipeline_key(p, source);
            new_keys.push(key);
            if existing_keys.contains(&key) {
                need_built.push(false);
                pooled.push(None);
            } else if let Some(hit) = self.shared_pool.as_ref().and_then(|pool| pool.get(key)) {
                need_built.push(false);
                pooled.push(Some(hit));
            } else if !self.report && p.conditional {
                need_built.push(false);
                pooled.push(None);
            } else {
                missing.push((p, source.as_ref()));
                need_built.push(true);
                pooled.push(None);
            }
        }

        let began = std::time::Instant::now();
        // Compile all missing pipelines BEFORE mutating any state on `self`.
        let mut built = builder.build_many(&missing)?.into_iter();
        self.build_ms += began.elapsed().as_secs_f64() * 1000.0;

        let old_keys = std::mem::take(&mut self.pipeline_keys);
        let mut old: HashMap<u64, Pipeline> =
            old_keys.into_iter().zip(std::mem::take(&mut self.pipelines)).collect();
        self.spare.retain(|_, (_, prepared)| *prepared);

        let mut new_pipelines = Vec::with_capacity(manifest.pipelines.len());
        for (((p, &key), &was_missing), pool_hit) in
            manifest.pipelines.iter().zip(&new_keys).zip(&need_built).zip(pooled)
        {
            if was_missing {
                new_pipelines.push(built.next().expect("one built for each missing"));
            } else if let Some(hit) = pool_hit {
                new_pipelines.push(hit);
            } else {
                let have = match (old.remove(&key), self.spare.remove(&key).map(|s| s.0)) {
                    (Some(a), Some(b)) => {
                        if matches!(a.kind, Kind::Pending) && !matches!(b.kind, Kind::Pending) {
                            Some(b)
                        } else {
                            Some(a)
                        }
                    }
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                };
                new_pipelines.push(have.unwrap_or_else(|| builder.stub(p)));
            }
        }
        for (key, pipeline) in old {
            if !matches!(pipeline.kind, Kind::Pending) {
                self.spare.entry(key).or_insert((pipeline, false));
            }
        }
        self.manifest = manifest.clone();
        self.shaders = shaders.to_vec();
        self.pipeline_keys = new_keys;
        self.pipelines = new_pipelines;
        self.bind_groups = vec![HashMap::new(); manifest.pipelines.len()];
        self.screen_variants()?;
        if let Some(ref pool) = self.shared_pool {
            pool.insert_slice(&self.pipeline_keys, &self.pipelines);
        }
        self.check_errors()
    }

    /// Finishes the retiring build's commands before releasing the resources they used.
    pub(super) fn finish_build(&mut self) -> Result<()> {
        self.pass = None;
        self.label = None;
        self.flush()?;
        self.collect()?;
        wait(&self.device);
        self.resources.clear();
        self.bound_in.clear();
        // What it made and destroyed goes too: a device made again later makes only the next
        // build's resources (`Gpu::recover`), and its handles name that build's.
        self.clear_made();
        self.gone.clear();
        self.debug_flag = None;
        // The retiring program's asks for a time and its labels' targets go with it: a later
        // build's requests reuse its numbers, and its handles name other resources.
        self.asked.clear();
        self.settling.clear();
        self.labelled.clear();
        self.labelled_order.clear();
        self.labelled_storage.clear();
        self.transient_tex_pool.clear();
        self.transient_buf_pool.clear();
        // Its largest read sized these; the next build makes its own as it reads.
        self.buffer_readback = None;
        self.image_readback = None;
        Ok(())
    }

    /// What builds pipelines on this device, on any thread.
    pub(crate) fn builder(&self) -> Builder {
        Builder {
            device: self.device.clone(),
            limits: self.limits.clone(),
            built: self.built.clone(),
            report: self.report,
            epoch: self.program_limits.epoch,
        }
    }

    /// Keeps `ready`, pipelines got ready for another build (`std::reload::prepare`), until a
    /// swap takes them or [`Gpu::let_go`] drops them; `keys` are all that build's pipelines',
    /// so the spares it would use are kept as long. One the running build has is dropped, and
    /// so is every one built on a device lost since (`Gpu::recover`): a swap builds those again.
    pub(crate) fn keep_ready(&mut self, ready: Ready, keys: &[u64]) {
        let pipelines =
            if ready.epoch == self.program_limits.epoch { ready.pipelines } else { Vec::new() };
        let compiled = self.compiled_pipeline_keys();
        for (key, pipeline) in pipelines {
            if !compiled.contains(&key) {
                self.spare.insert(key, (pipeline, true));
            }
        }
        for key in keys {
            if let Some(s) = self.spare.get_mut(key) {
                s.1 = true;
            }
        }
    }

    pub(super) fn compiled_pipeline_keys(&self) -> HashSet<u64> {
        self.pipeline_keys
            .iter()
            .zip(&self.pipelines)
            .filter(|(_, p)| !matches!(p.kind, Kind::Pending))
            .map(|(&k, _)| k)
            .collect()
    }

    /// The keys of the compiled pipelines it holds: the running build's (excluding deferred
    /// `Kind::Pending` stubs) and the spares.
    pub(crate) fn pipeline_keys(&self) -> HashSet<u64> {
        let mut keys = self.compiled_pipeline_keys();
        keys.extend(self.spare.keys().copied());
        keys
    }

    /// Drops the spare pipelines with these keys: those got ready for a build that's let go.
    pub(crate) fn let_go(&mut self, keys: &[u64]) {
        for key in keys {
            self.spare.remove(key);
        }
    }

    /// How many pipelines it has built since it was opened.
    pub(crate) fn pipelines_built(&self) -> usize {
        self.built.load(Ordering::Relaxed)
    }

    pub(crate) fn last_tallies(&self) -> &[TallyRow] {
        &self.last_tallies
    }

    /// Returns this executor's shared GPU pool (creating and seeding it from this device's
    /// compiled pipelines on first call).
    pub(crate) fn ensure_shared_pool(&mut self) -> Arc<SharedGpuPool> {
        if let Some(ref pool) = self.shared_pool {
            return Arc::clone(pool);
        }
        let pool = Arc::new(SharedGpuPool::new(self.device.clone()));
        pool.insert_slice(&self.pipeline_keys, &self.pipelines);
        self.shared_pool = Some(Arc::clone(&pool));
        pool
    }

    /// The wall time spent building the pipelines builds took, in milliseconds.
    pub(crate) fn pipelines_build_ms(&self) -> f64 {
        self.build_ms
    }
    /// Compiles a deferred conditional pipeline on its first dispatch or draw.
    pub(super) fn ensure_pipeline(&mut self, pipeline: u32) -> Result<()> {
        let i = pipeline as usize;
        if !matches!(self.pipelines[i].kind, Kind::Pending) {
            return Ok(());
        }
        let began = std::time::Instant::now();
        let mut built = self.builder().build(&self.manifest.pipelines[i], &self.shaders[i])?;
        self.build_ms += began.elapsed().as_secs_f64() * 1000.0;
        let depths = built.screen_depths.clone();
        for depth in depths {
            let targets = (vec![self.screen_format], depth.then_some(TextureFormat::Depth32Float));
            render_variant(&self.device, &built.name, &built.layout, &mut built.kind, targets)
                .map_err(|e| {
                    Error::Gpu(format!(
                        "`{}` for the {:?} screen: {e}",
                        built.name, self.screen_format
                    ))
                })?;
        }
        self.pipelines[i] = built;
        self.bind_groups[i].clear();
        Ok(())
    }

    /// Every render pipeline that draws the screen, built for the screen's format: those of a
    /// build taken after an HDR screen was shown, as well as those it was shown with.
    pub(super) fn screen_variants(&mut self) -> Result<()> {
        let (device, format) = (self.device.clone(), self.screen_format);
        for p in &mut self.pipelines {
            let depths = p.screen_depths.clone();
            for depth in depths {
                let targets = (vec![format], depth.then_some(TextureFormat::Depth32Float));
                render_variant(&device, &p.name, &p.layout, &mut p.kind, targets).map_err(|e| {
                    Error::Gpu(format!("`{}` for the {format:?} screen: {e}", p.name))
                })?;
            }
        }
        Ok(())
    }

}
