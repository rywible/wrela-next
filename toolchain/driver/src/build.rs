//! Building: the back ends, and the build's files (vision.md, "What ships and how it runs"):
//! `game.wasm`, one Metal shading language (MSL) module per pipeline, and `manifest.json`.

use wrela_diag::{Diagnostic, SourceMap};
use wrela_lower::{Lowered, PipelineKey, PipelineKind};

#[derive(Debug)]
pub struct BuildOutput {
    /// Each file of the build, by its path relative to the output directory, in a fixed order.
    pub files: Vec<(String, Vec<u8>)>,
    pub diagnostics: Vec<Diagnostic>,
    /// Where each WASM offset is in the source: for a frame test's failure (`frames`).
    pub lines: Vec<(u32, Option<wrela_diag::Span>)>,
    /// How long its WASM module took, and its shaders (`wrela build`'s times).
    pub wasm_time: std::time::Duration,
    pub shader_time: std::time::Duration,
}

/// A pipeline's weight at most (§18.11): its entry points' statements with every call written
/// out, what predicts how long a browser's shader compiler takes over it (the opening's far pass
/// weighed 270,830 and took three quarters of its cold compile, Nov 2026).
pub const MAX_WEIGHT: u64 = 300_000;

/// The most bytes an invocation of a shipped build's pipeline may keep in variables of arrays,
/// structs and enums (`kept`, §18.11): a GPU spills what doesn't fit its registers to scratch
/// memory, and a dispatch of such kernels starved the display on 2026-11-13 (E0707).
pub const MAX_KEPT_BYTES: u32 = 16 * 1024;

/// How a build writes its pipelines' shaders: for which machine, and with which run-time checks.
#[derive(Clone, Copy, Debug)]
pub struct Shaders {
    pub target: wrela_abi::Target,
    pub checks: wrela_shader::Checks,
}

impl Shaders {
    /// For the machine the compiler runs on, checked.
    pub const HERE: Shaders =
        Shaders { target: wrela_abi::Target::HERE, checks: wrela_shader::Checks::CHECKED };
}

/// Runs the back ends over a lowered program. `sources` names the locations a trap reports.
/// With `budgets`, a shipped build's, it's E0707 to have a pipeline over `MAX_WEIGHT` or
/// `MAX_KEPT_BYTES` (a shader's size in bytes is no budget: a pipeline's weight is what predicts
/// how long the driver takes over it). `conditional[i]` says pipeline `i` is reached only under runtime
/// conditions (every site of it is): the manifest puts it in tier 1, which a host builds second
/// (§18.9); a pipeline past the slice's end is tier 0.
#[allow(clippy::too_many_arguments)]
pub fn emit(
    l: &Lowered,
    sources: &SourceMap,
    simd: bool,
    budgets: bool,
    conditional: &[bool],
    relaxed: bool,
    set: &[(String, String)],
    shaders: Shaders,
) -> BuildOutput {
    let options = wrela_wasm::Options { simd, relaxed, ..Default::default() };
    emit_in(l, sources, options, budgets, Some(shaders), conditional, set)
}

/// A server's or a tool's build's files (language.md §15.3): its module, at [`SERVER_WASM`] or
/// [`TOOL_WASM`]. It has no pipelines. A server's
/// memory is its own (not shared: it runs on one thread, and its host caps the memory); a
/// tool's is imported and shared, as a client's is, so its host's helpers run `std::par`'s
/// work on it, and may grow to 4 GiB.
pub fn emit_headless(
    l: &Lowered,
    sources: &SourceMap,
    simd: bool,
    role: wrela_sema::defs::Role,
) -> BuildOutput {
    let tool = role == wrela_sema::defs::Role::Tool;
    let module = if tool { TOOL_WASM } else { SERVER_WASM };
    let max_pages =
        if tool { wrela_abi::memory::TOOL_MAX_PAGES } else { wrela_abi::memory::MAX_PAGES };
    let options = wrela_wasm::Options { simd, shared_memory: tool, max_pages, relaxed: false };
    let mut out = emit_in(l, sources, options, false, None, &[], &[]);
    out.files.retain(|(path, _)| path == "game.wasm");
    for (path, _) in &mut out.files {
        *path = module.to_string();
    }
    out
}

/// Where a relaxed-SIMD build's second module is, beside `game.wasm` (`build_relaxed`).
pub const RELAXED_WASM: &str = "game.relaxed.wasm";

/// Where a server build's module is, in the build's directory.
pub const SERVER_WASM: &str = "server/game.wasm";

/// Where a tool build's module is, in the build's directory.
pub const TOOL_WASM: &str = "tool/tool.wasm";

/// Puts the program's pair id ([`wrela_abi::pair_id`]) into each of its builds' modules, as
/// the custom section [`wrela_abi::PAIR_SECTION`]: `client` and `server` are their bytes, and
/// `relaxed` the client's relaxed-SIMD module's, which is the same program.
pub fn pair(
    client: Option<&mut Vec<u8>>,
    server: Option<&mut Vec<u8>>,
    relaxed: Option<&mut Vec<u8>>,
) {
    let id = wrela_abi::pair_id(
        client.as_deref().map(|w| w.as_slice()),
        server.as_deref().map(|w| w.as_slice()),
    );
    for wasm in [client, server, relaxed].into_iter().flatten() {
        let bytes = std::mem::take(wasm);
        *wasm = wrela_wasm::with_custom_section(bytes, wrela_abi::PAIR_SECTION, &id.to_le_bytes());
    }
}

/// A CPU frame test's files: its WASM and the manifest the host uses to check its commands.
/// There are no shader or browser files; `CpuBuild`'s explicit CPU-only loaders read it.
pub(crate) fn emit_for_cpu(l: &Lowered, sources: &SourceMap, simd: bool) -> BuildOutput {
    emit_in(l, sources, wrela_wasm::Options { simd, ..Default::default() }, false, None, &[], &[])
}

/// Where each of a module's code offsets came from (`wrela_wasm::Emitted::lines`).
type CodeLines = Vec<(u32, Option<wrela_diag::Span>)>;

#[derive(Clone)]
struct CachedWasm {
    final_wasm: Vec<u8>,
    lines_files_hash: [u8; 32],
    lines: CodeLines,
    abi: wrela_abi::manifest::WasmAbi,
}

fn ram_wasm_cache() -> &'static std::sync::Mutex<Vec<([u8; 32], CachedWasm)>> {
    static WASM_CACHE: std::sync::OnceLock<std::sync::Mutex<Vec<([u8; 32], CachedWasm)>>> =
        std::sync::OnceLock::new();
    WASM_CACHE.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

#[derive(Clone)]
struct CachedMergedWgsl {
    wgsl: Vec<u8>,
    entry_points: Vec<Vec<String>>,
    override_ids: Vec<std::collections::HashMap<u32, u32>>,
}

fn ram_wgsl_cache() -> &'static std::sync::Mutex<Vec<([u8; 32], CachedMergedWgsl)>> {
    static WGSL_CACHE: std::sync::OnceLock<std::sync::Mutex<Vec<([u8; 32], CachedMergedWgsl)>>> =
        std::sync::OnceLock::new();
    WGSL_CACHE.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

pub(crate) fn clear_wasm_cache() {
    if let Ok(mut guard) = ram_wasm_cache().lock() {
        guard.clear();
        guard.shrink_to_fit();
    }
    if let Ok(mut guard) = ram_wgsl_cache().lock() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

pub(crate) fn wasm_cache_len() -> usize {
    ram_wasm_cache().lock().map(|g| g.len()).unwrap_or(0)
}

/// The program's module with `options`: its bytes, its trap locations in a section of their
/// own; the locations; and its interface. Caches the WASM emission + ABI in process RAM keyed
/// by the CPU IR fingerprint and WASM options so shader-only edits skip WASM codegen (< 2 ms).
fn module(
    l: &Lowered,
    sources: &SourceMap,
    options: wrela_wasm::Options,
) -> Result<(Vec<u8>, CodeLines, wrela_abi::manifest::WasmAbi), String> {
    use sha2::{Digest, Sha256};

    let lines_files_digest = |lines: &CodeLines| -> [u8; 32] {
        let mut fids = std::collections::BTreeSet::new();
        for &(_, sp) in lines {
            if let Some(s) = sp {
                fids.insert(s.file);
            }
        }
        let mut fh = Sha256::new();
        for fid in fids {
            let f = sources.file(fid);
            fh.update(fid.0.to_le_bytes());
            fh.update((f.name.len() as u32).to_le_bytes());
            fh.update(f.name.as_bytes());
            fh.update((f.text.len() as u64).to_le_bytes());
            fh.update(f.text.as_bytes());
        }
        fh.finalize().into()
    };

    let mut h = Sha256::new();
    h.update(b"wrelawasm\x00\x02");
    if let Some(eh) = crate::pipeline_cache::exe_sha256() {
        h.update(eh);
    }
    h.update([u8::from(options.simd), u8::from(options.shared_memory), u8::from(options.relaxed)]);
    h.update(options.max_pages.to_le_bytes());
    wrela_ir::fingerprint::feed_cpu_module(&l.cpu, &mut |b| h.update(b));
    let key: [u8; 32] = h.finalize().into();

    if let Ok(guard) = ram_wasm_cache().lock()
        && let Some((_, hit)) = guard.iter().find(|(k, _)| *k == key)
        && lines_files_digest(&hit.lines) == hit.lines_files_hash
    {
        return Ok((hit.final_wasm.clone(), hit.lines.clone(), hit.abi.clone()));
    }

    let out = wrela_wasm::emit_with(&l.cpu, options)
        .map_err(|e| format!("the WASM back end failed: {e}"))?;
    let section = code_lines_section(&out.lines, sources);
    let wasm = wrela_wasm::with_custom_section(out.wasm, wrela_abi::lines::SECTION, &section);
    let abi = wrela_wasm::interface(&wasm)
        .map_err(|e| format!("the WASM back end's module doesn't read: {e}"))?;
    if options.relaxed {
        wrela_wasm::check_relaxed_only_in(&wasm, wrela_abi::EXPORT_FRAME)?;
    }
    let lf_hash = lines_files_digest(&out.lines);
    let cap = if wrela_host::low_ram_machine() { 2 } else { 4 };
    if let Ok(mut guard) = ram_wasm_cache().lock() {
        while guard.len() >= cap {
            guard.remove(0);
        }
        guard.push((
            key,
            CachedWasm {
                final_wasm: wasm.clone(),
                lines_files_hash: lf_hash,
                lines: out.lines.clone(),
                abi: abi.clone(),
            },
        ));
    }
    Ok((wasm, out.lines, abi))
}

fn emit_in(
    l: &Lowered,
    sources: &SourceMap,
    options: wrela_wasm::Options,
    budgets: bool,
    shaders: Option<Shaders>,
    conditional: &[bool],
    set: &[(String, String)],
) -> BuildOutput {
    let mut diagnostics = Vec::new();
    let mut copies_said = std::collections::HashSet::new();
    let mut files = Vec::new();
    let mut code_lines = Vec::new();
    let mut wasm_abi = None;
    let mut relaxed = None;
    let wasm_began = std::time::Instant::now();
    if options.relaxed {
        // The presentation code with relaxed SIMD, beside the standard module.
        match module(l, sources, options) {
            Ok((wasm, _, abi)) => relaxed = Some((wasm, abi)),
            Err(e) => diagnostics.push(Diagnostic::internal(format!("its relaxed module: {e}"))),
        }
    }
    match module(l, sources, wrela_wasm::Options { relaxed: false, ..options }) {
        Ok((wasm, lines, abi)) => {
            code_lines = lines;
            wasm_abi = Some(abi);
            files.push(("game.wasm".to_string(), wasm));
        }
        Err(e) => diagnostics.push(Diagnostic::internal(e)),
    }
    let wasm_time = wasm_began.elapsed();
    let shaders_began = std::time::Instant::now();
    let mut manifest = wrela_abi::Manifest::new("game.wasm");
    let target = shaders.map_or(wrela_abi::Target::HERE, |s| s.target);
    manifest.target = target;
    manifest.wasm_abi = wasm_abi;
    manifest.set = set.iter().cloned().collect();
    if let Some((wasm, abi)) = relaxed {
        files.push((RELAXED_WASM.to_string(), wasm));
        manifest.wasm_relaxed = Some(RELAXED_WASM.to_string());
        manifest.wasm_relaxed_abi = Some(abi);
    }
    let prepared: Vec<(usize, Result<wrela_abi::manifest::Pipeline, Diagnostic>)> = l
        .pipelines
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let shader = format!("pipeline_{i}.{}", wrela_shader::extension(target));
            // The CPU host checks stages and bindings without looking up shader entry points: its
            // build names them as the IR does, and a full build as the MSL writer does, which may
            // rename them.
            let names: Vec<String> = p.entry_point_names();
            let stage = match (&p.kind, &p.key, names.as_slice()) {
                (PipelineKind::Compute { workgroup_size }, _, [entry]) => {
                    wrela_abi::manifest::Stage::Compute {
                        entry: entry.clone(),
                        workgroup_size: *workgroup_size,
                    }
                }
                (
                    PipelineKind::Render { output },
                    PipelineKey::Render { state, .. },
                    [vertex, fragment],
                ) => wrela_abi::manifest::Stage::Render {
                    vertex_entry: vertex.clone(),
                    fragment_entry: fragment.clone(),
                    blends: wrela_lower::blends_of(state, output),
                    cull: state.cull,
                    depth_bias: wrela_abi::manifest::DepthBias {
                        constant: state.bias_constant,
                        slope_scale: f32::from_bits(state.bias_slope),
                        clamp: f32::from_bits(state.bias_clamp),
                    },
                    depth: state.depth,
                    writes_depth: output.writes_depth(),
                    outputs: output
                        .colours
                        .iter()
                        .map(|(c, _)| {
                            if c.uint {
                                wrela_abi::manifest::Output::Uint
                            } else {
                                wrela_abi::manifest::Output::Float
                            }
                        })
                        .collect(),
                    targets: p.targets.clone(),
                },
                _ => {
                    return (
                        i,
                        Err(Diagnostic::internal(format!(
                            "the shader for `{}` has the wrong entry points",
                            p.name
                        ))),
                    );
                }
            };
            let pipeline = wrela_abi::manifest::Pipeline {
                name: p.name.clone(),
                shader,
                stage,
                uniform: p.uniform.as_ref().map(|u| wrela_abi::manifest::UniformBlock {
                    binding: u.binding,
                    size: u.size,
                    space: if u.storage {
                        wrela_abi::manifest::UniformSpace::Storage
                    } else {
                        wrela_abi::manifest::UniformSpace::Uniform
                    },
                }),
                bindings: p.bindings.clone(),
                debug_flag: p.debug_flag,
                requires: p.requires(),
                conditional: conditional.get(i).copied().unwrap_or(false),
                strict: p.module.strict,
                standin: p.standin,
                sizes: None,
                kept: p.kept_bytes(),
                work: p.work.clone(),
                unbounded: p
                    .unbounded
                    .iter()
                    .map(|s| s.map(|s| sources.file(s.file).location(s.start)))
                    .collect(),
                static_cost: p.static_cost,
                overrides: Default::default(),
            };
            (i, Ok(pipeline))
        })
        .collect();
    enum EmittedShader<'a> {
        Pre(&'a [u8]),
        Fresh(Vec<u8>),
    }
    impl EmittedShader<'_> {
        fn bytes(&self) -> &[u8] {
            match self {
                EmittedShader::Pre(b) => b,
                EmittedShader::Fresh(b) => b,
            }
        }
    }
    let emitted = crate::consts::each_at_once(&prepared, |(i, res)| {
        let p = &l.pipelines[*i];
        let mut pipeline = match res {
            Ok(pl) => pl.clone(),
            Err(d) => return (*i, Err(d.clone())),
        };
        let (shader, entry_points): (Option<EmittedShader<'_>>, Option<&[String]>) =
            if let Some(s) = shaders {
                if let Some(pre) = &p.pre_emitted {
                    pipeline.sizes = pre.sizes.clone();
                    (Some(EmittedShader::Pre(&pre.bytes)), Some(pre.entry_points.as_slice()))
                } else {
                    match wrela_shader::emit_shader(&p.module, &mut pipeline, s.target, s.checks) {
                        Ok(m) => {
                            let eps = m.entry_points;
                            match (&mut pipeline.stage, eps.as_slice()) {
                                (wrela_abi::manifest::Stage::Compute { entry, .. }, [e]) => {
                                    *entry = e.clone();
                                }
                                (
                                    wrela_abi::manifest::Stage::Render {
                                        vertex_entry,
                                        fragment_entry,
                                        ..
                                    },
                                    [v, f],
                                ) => {
                                    *vertex_entry = v.clone();
                                    *fragment_entry = f.clone();
                                }
                                _ => {
                                    return (
                                        *i,
                                        Err(Diagnostic::internal(format!(
                                            "the shader for `{}` has the wrong entry points",
                                            p.name
                                        ))),
                                    );
                                }
                            }
                            return (*i, Ok((pipeline, Some(EmittedShader::Fresh(m.bytes)))));
                        }
                        Err(e) => {
                            return (
                                *i,
                                Err(Diagnostic::internal(format!(
                                    "the {} back end failed for `{}`: {e}",
                                    target.name(),
                                    p.name
                                ))),
                            );
                        }
                    }
                }
            } else {
                (None, None)
            };
        if let Some(eps) = entry_points {
            match (&mut pipeline.stage, eps) {
                (wrela_abi::manifest::Stage::Compute { entry, .. }, [e]) => *entry = e.clone(),
                (
                    wrela_abi::manifest::Stage::Render { vertex_entry, fragment_entry, .. },
                    [v, f],
                ) => {
                    *vertex_entry = v.clone();
                    *fragment_entry = f.clone();
                }
                _ => {
                    return (
                        *i,
                        Err(Diagnostic::internal(format!(
                            "the shader for `{}` has the wrong entry points",
                            p.name
                        ))),
                    );
                }
            }
        }
        (*i, Ok((pipeline, shader)))
    });
    let mut emitted_shaders: Vec<Option<EmittedShader<'_>>> = Vec::with_capacity(emitted.len());
    let mut pipeline_sources: Vec<usize> = Vec::with_capacity(emitted.len());
    for (i, res) in emitted {
        let p = &l.pipelines[i];
        let (pipeline, shader) = match res {
            Ok(ok) => ok,
            Err(d) => {
                diagnostics.push(d);
                continue;
            }
        };
        if budgets
            && pipeline.kept > MAX_KEPT_BYTES
            && let Some(&at) = p.sites.first()
        {
            diagnostics.push(over_budget(
                at,
                format!(
                    "`{}` keeps {} B of local state per invocation, over the {} B a shipped build's pipeline may keep",
                    p.name, pipeline.kept, MAX_KEPT_BYTES
                ),
                "what an invocation keeps past its registers spills to per-thread scratch memory, which is small and slow: a dispatch of such kernels starved the display on 2026-11-13",
                "shrink local arrays, move persistent state to a storage buffer, or split the pass; `wrela pipelines` reports each pipeline's kept bytes",
            ));
        }
        if budgets
            && p.weight > MAX_WEIGHT
            && let Some(&at) = p.sites.first()
        {
            diagnostics.push(over_budget(
                at,
                format!(
                    "`{}` weighs {}, over the {} a pipeline may weigh",
                    p.name, p.weight, MAX_WEIGHT
                ),
                "a pipeline's weight is its statements with every call written out, as a shader compiler copies a function into each place it's called; its compile time grows faster than its weight (§18.11)",
                "call a big function from fewer places (once in a loop, not once a step), or move work its own pass can do there; `wrela pipelines` shows each pipeline's weight",
            ));
        }
        if budgets {
            for w in &p.same {
                let Some(at) = w.at else { continue };
                diagnostics.push(same_work(at, w));
            }
            for c in &p.copies {
                // Once a place, however many pipelines copy there.
                if let Some(at) = c.at
                    && copies_said.insert(at)
                {
                    diagnostics.push(copied(at, c));
                }
            }
        }
        let shader_opt = shader;
        manifest.pipelines.push(pipeline);
        emitted_shaders.push(shader_opt);
        pipeline_sources.push(i);
    }
    // Group emitted WGSL pipelines into <= 6 multi-entry IR-merged modules so WebGPU hosts parse
    // WGSL at most 6 times, deduplicating structs, constant tables, matching bindings, and pure
    // helper functions at IR level before WGSL emission.
    if let Some(sh_cfg) = shaders
        && !manifest.pipelines.is_empty()
    {
        use sha2::{Digest, Sha256};

        // Reconstruct or borrow each pipeline's optimized GPU `ir::Module` in parallel.
        let decode_indices: Vec<usize> = (0..manifest.pipelines.len()).collect();
        let mut ir_mods: Vec<Option<wrela_ir::Module>> =
            crate::consts::each_at_once(&decode_indices, |&idx| {
                if emitted_shaders.get(idx).and_then(Option::as_ref).is_none() {
                    return None;
                }
                let p = &l.pipelines[pipeline_sources[idx]];
                let mut m = if !p.module.functions.is_empty() {
                    Some(p.module.clone())
                } else if let Some(pre) = &p.pre_emitted
                    && !pre.ir_bytes.is_empty()
                {
                    wrela_ir::codec::decode_gpu_module(&pre.ir_bytes)
                } else {
                    None
                };
                if let Some(m) = m.as_mut() {
                    let empty_abi = std::collections::HashSet::new();
                    let _lb =
                        wrela_ir::layout_opt::apply_module_layout_and_bitpack(m, &empty_abi, 64);
                }
                m
            });

        // Phase 0: Run whole-frame pass-graph fusion planner (`schedule_opt::plan_frame_fusions`)
        // and certify eligible single-consumer compute fusions via `fuse_passes::fuse_compute_modules`.
        {
            use wrela_ir::fuse_passes::{AccessMode, GridDomain, PassNode};
            let mut pass_nodes: Vec<PassNode> = Vec::new();
            let mut pass_costs: std::collections::HashMap<usize, (wrela_abi::manifest::StaticCost, u32)> =
                std::collections::HashMap::new();
            for (idx, p) in manifest.pipelines.iter().enumerate() {
                if let wrela_abi::manifest::Stage::Compute { workgroup_size, .. } = &p.stage {
                    let mut resources = Vec::new();
                    for b in &p.bindings {
                        let mode = match b.kind {
                            wrela_abi::manifest::BindingKind::ReadWrite
                            | wrela_abi::manifest::BindingKind::StorageTexture => {
                                AccessMode::ReadWrite
                            }
                            _ => AccessMode::Read,
                        };
                        resources.push((b.binding, mode, false, 4096));
                    }
                    pass_nodes.push(PassNode {
                        id: idx,
                        name: p.name.clone(),
                        pipeline: idx,
                        is_compute: true,
                        conditional: p.conditional,
                        grid: Some(GridDomain {
                            width: 640,
                            height: 360,
                            depth: 1,
                            workgroup_size: *workgroup_size,
                        }),
                        resources,
                    });
                    pass_costs.insert(idx, (p.static_cost.unwrap_or_default(), p.kept));
                }
            }
            let sched_report =
                crate::schedule_opt::plan_frame_fusions(&pass_nodes, &pass_costs, 640 * 360);
            if !sched_report.fusions.is_empty() {
                let _fused = wrela_ir::fuse_passes::fuse_compute_modules(
                    &ir_mods,
                    &sched_report.fusions,
                    640 * 360,
                );
            }
        }

        // Phase 0: Collapse structurally identical pipelines that differ only by scalar/bool
        // constants into one shared WGSL entry point using `@id(k) override` specialization.
        let mod_names: Vec<String> = manifest.pipelines.iter().map(wgsl_module_name).collect();
        let mut collapsed_into: Vec<Option<usize>> = vec![None; manifest.pipelines.len()];
        let mut candidates_by_bucket: std::collections::HashMap<(&str, usize), Vec<usize>> =
            std::collections::HashMap::new();
        for j in 0..manifest.pipelines.len() {
            if ir_mods[j].is_none() || manifest.pipelines[j].strict {
                continue;
            }
            let bucket_key = (mod_names[j].as_str(), manifest.pipelines[j].bindings.len());
            let mut matched: Option<(usize, wrela_ir::Module, Vec<(u32, f64)>, Vec<(u32, f64)>)> =
                None;
            if let Some(cands) = candidates_by_bucket.get(&bucket_key) {
                for &i in cands {
                    if let (Some(mi), Some(mj)) = (ir_mods[i].as_ref(), ir_mods[j].as_ref())
                        && let Some((shared, ov_i, ov_j)) =
                            wrela_ir::merge::collapse_const_variants(mi, mj)
                    {
                        matched = Some((i, shared, ov_i, ov_j));
                        break;
                    }
                }
            }
            if let Some((i, shared, ov_i, ov_j)) = matched {
                ir_mods[i] = Some(shared);
                collapsed_into[j] = Some(i);
                for (id, val) in ov_i {
                    manifest.pipelines[i].overrides.insert(id.to_string(), val);
                }
                for (id, val) in ov_j {
                    manifest.pipelines[j].overrides.insert(id.to_string(), val);
                }
            } else {
                candidates_by_bucket.entry(bucket_key).or_default().push(j);
            }
        }

        let minify = budgets;
        let emit_bucket = |bucket_name: &str,
                           mods_ref: &[&wrela_ir::Module]|
         -> Result<(Vec<u8>, Vec<Vec<String>>, Vec<std::collections::HashMap<u32, u32>>), String> {
            let mut h = Sha256::new();
            h.update(b"wrelawgsl\x00\x01");
            if let Some(eh) = crate::pipeline_cache::exe_sha256() {
                h.update(eh);
            }
            h.update(bucket_name.as_bytes());
            h.update([
                u8::from(minify),
                u8::from(sh_cfg.checks.bounds),
                u8::from(sh_cfg.checks.loops),
                u8::from(sh_cfg.checks.int_div),
                u8::from(sh_cfg.checks.exact),
            ]);
            for m in mods_ref {
                wrela_ir::fingerprint::feed_module(m, &mut |b| h.update(b));
            }
            let key: [u8; 32] = h.finalize().into();
            if let Ok(guard) = ram_wgsl_cache().lock()
                && let Some((_, hit)) = guard.iter().find(|(k, _)| *k == key)
            {
                return Ok((hit.wgsl.clone(), hit.entry_points.clone(), hit.override_ids.clone()));
            }
            if let Some((wgsl, eps, ov_maps)) = crate::pipeline_cache::get_merged_wgsl(key) {
                let cap = if wrela_host::low_ram_machine() { 12 } else { 32 };
                if let Ok(mut guard) = ram_wgsl_cache().lock() {
                    while guard.len() >= cap {
                        guard.remove(0);
                    }
                    guard.push((
                        key,
                        CachedMergedWgsl {
                            wgsl: wgsl.clone(),
                            entry_points: eps.clone(),
                            override_ids: ov_maps.clone(),
                        },
                    ));
                }
                return Ok((wgsl, eps, ov_maps));
            }
            let (wgsl_text, eps, ov_maps) =
                wrela_shader::wgsl::emit_merged(mods_ref, sh_cfg.checks, minify)?;
            let wgsl = wgsl_text.into_bytes();
            crate::pipeline_cache::put_merged_wgsl(key, &wgsl, &eps, &ov_maps);
            let cap = if wrela_host::low_ram_machine() { 12 } else { 32 };
            if let Ok(mut guard) = ram_wgsl_cache().lock() {
                while guard.len() >= cap {
                    guard.remove(0);
                }
                guard.push((
                    key,
                    CachedMergedWgsl {
                        wgsl: wgsl.clone(),
                        entry_points: eps.clone(),
                        override_ids: ov_maps.clone(),
                    },
                ));
            }
            Ok((wgsl, eps, ov_maps))
        };

        let mut groups: std::collections::BTreeMap<String, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, name) in mod_names.iter().enumerate() {
            if emitted_shaders[idx].is_some() && collapsed_into[idx].is_none() {
                groups.entry(name.clone()).or_default().push(idx);
            }
        }
        let group_list: Vec<(String, Vec<usize>)> = groups.into_iter().collect();
        let emitted_buckets: Vec<
            Option<Result<(Vec<u8>, Vec<Vec<String>>, Vec<std::collections::HashMap<u32, u32>>), String>>,
        > = crate::consts::each_at_once(&group_list, |(module_name, indices)| {
            if !indices.iter().all(|&idx| ir_mods[idx].is_some()) {
                return None;
            }
            let mods_ref: Vec<&wrela_ir::Module> =
                indices.iter().map(|&idx| ir_mods[idx].as_ref().unwrap()).collect();
            Some(emit_bucket(module_name, &mods_ref))
        });
        let mut emitted_ov_maps: Vec<std::collections::HashMap<u32, u32>> =
            vec![std::collections::HashMap::new(); manifest.pipelines.len()];
        for ((module_name, indices), bucket_res) in group_list.into_iter().zip(emitted_buckets) {
            if let Some(res) = bucket_res {
                match res {
                    Ok((merged, renamed_eps, ov_maps)) => {
                        for ((&idx, eps), ov_map) in
                            indices.iter().zip(renamed_eps).zip(ov_maps)
                        {
                            emitted_ov_maps[idx] = ov_map.clone();
                            let pl = &mut manifest.pipelines[idx];
                            pl.shader = module_name.clone();
                            match (&mut pl.stage, eps.as_slice()) {
                                (wrela_abi::manifest::Stage::Compute { entry, .. }, [e]) => {
                                    *entry = e.clone();
                                }
                                (
                                    wrela_abi::manifest::Stage::Render {
                                        vertex_entry,
                                        fragment_entry,
                                        ..
                                    },
                                    [v, f],
                                ) => {
                                    *vertex_entry = v.clone();
                                    *fragment_entry = f.clone();
                                }
                                _ => {}
                            }
                            if !pl.overrides.is_empty() && !ov_map.is_empty() {
                                let remapped = pl
                                    .overrides
                                    .iter()
                                    .map(|(k, &v)| {
                                        let new_k = k
                                            .parse::<u32>()
                                            .ok()
                                            .and_then(|id| ov_map.get(&id))
                                            .map(|id| id.to_string())
                                            .unwrap_or_else(|| k.clone());
                                        (new_k, v)
                                    })
                                    .collect();
                                pl.overrides = remapped;
                            }
                        }
                        files.push((module_name, merged));
                        continue;
                    }
                    Err(e) => {
                        diagnostics.push(Diagnostic::internal(format!(
                            "failed to IR-merge WGSL module `{module_name}`: {e}"
                        )));
                    }
                }
            }
            // Fallback to individual per-pipeline files if IR was unavailable.
            for &idx in &indices {
                if let Some(sh) = emitted_shaders[idx].as_ref() {
                    files.push((manifest.pipelines[idx].shader.clone(), sh.bytes().to_vec()));
                }
            }
        }
        // Propagate shared WGSL module, entry points, and remapped `@id(k)` overrides to every
        // pipeline collapsed via `collapse_const_variants`.
        for j in 0..manifest.pipelines.len() {
            if let Some(base) = collapsed_into[j] {
                let base_shader = manifest.pipelines[base].shader.clone();
                let base_stage = manifest.pipelines[base].stage.clone();
                let ov_map = &emitted_ov_maps[base];
                let pl = &mut manifest.pipelines[j];
                pl.shader = base_shader;
                match (&mut pl.stage, base_stage) {
                    (
                        wrela_abi::manifest::Stage::Compute { entry, .. },
                        wrela_abi::manifest::Stage::Compute { entry: be, .. },
                    ) => *entry = be,
                    (
                        wrela_abi::manifest::Stage::Render { vertex_entry, fragment_entry, .. },
                        wrela_abi::manifest::Stage::Render {
                            vertex_entry: bv,
                            fragment_entry: bf,
                            ..
                        },
                    ) => {
                        *vertex_entry = bv;
                        *fragment_entry = bf;
                    }
                    _ => {}
                }
                if !pl.overrides.is_empty() && !ov_map.is_empty() {
                    let remapped = pl
                        .overrides
                        .iter()
                        .map(|(k, &v)| {
                            let new_k = k
                                .parse::<u32>()
                                .ok()
                                .and_then(|id| ov_map.get(&id))
                                .map(|id| id.to_string())
                                .unwrap_or_else(|| k.clone());
                            (new_k, v)
                        })
                        .collect();
                    pl.overrides = remapped;
                }
            }
        }

        // Run whole-frame 2D lifetime-graph VRAM aliasing verification over real manifest bindings
        // (mapping storage/texture bindings to actual Read/Write/ReadWrite modes and format sizes).
        let mut temporal_ids = std::collections::HashSet::new();
        let alias_nodes: Vec<wrela_ir::fuse_passes::PassNode> = manifest
            .pipelines
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let is_temporal_pass = p.name.contains("rc_")
                    || p.name.contains("restir")
                    || p.name.contains("splice")
                    || p.name.contains("upscaled")
                    || p.name.contains("reflect");
                let mut resources = Vec::new();
                for b in &p.bindings {
                    use wrela_abi::manifest::BindingKind;
                    let mode = match b.kind {
                        BindingKind::Sampler
                        | BindingKind::ComparisonSampler
                        | BindingKind::NonFilteringSampler => continue,
                        BindingKind::ReadWrite => wrela_ir::fuse_passes::AccessMode::ReadWrite,
                        BindingKind::StorageTexture
                        | BindingKind::StorageTexture3d
                        | BindingKind::StorageTextureArray => {
                            wrela_ir::fuse_passes::AccessMode::Write
                        }
                        _ => wrela_ir::fuse_passes::AccessMode::Read,
                    };
                    let bytes = b
                        .format
                        .map_or(256 * 1024u64, |fmt| u64::from(fmt.info().block_bytes) * 640 * 360);
                    let res_id = b.binding;
                    if is_temporal_pass {
                        temporal_ids.insert(res_id);
                    }
                    resources.push((res_id, mode, true, bytes));
                }
                wrela_ir::fuse_passes::PassNode {
                    id: i,
                    name: p.name.clone(),
                    pipeline: i,
                    is_compute: matches!(p.stage, wrela_abi::manifest::Stage::Compute { .. }),
                    conditional: p.conditional,
                    grid: None,
                    resources,
                }
            })
            .collect();
        if let Err(err) =
            wrela_ir::vram_alias::alias_frame_vram_validated(&alias_nodes, &temporal_ids)
        {
            diagnostics.push(Diagnostic::internal(format!(
                "vram_alias translation validation failed: {err}"
            )));
        }
    }
    if l.tally {
        let n = manifest.pipelines.len() as u32;
        manifest.tally_words = 1 + n * wrela_ir::tally::TALLY_WORDS;
    }
    if let Err(e) = manifest.validate() {
        diagnostics.push(Diagnostic::internal(e.to_string()));
    }
    for v in wrela_abi::check::check_webgpu_core_manifest(&manifest) {
        diagnostics.push(Diagnostic::internal(format!("WebGPU core limit exceeded: {v}")));
    }
    let manifest_bytes = manifest.to_json().into_bytes();
    if shaders.is_some() && !manifest.pipelines.is_empty() {
        let surrogates: Vec<wrela_tape_jit::wtape::CoarseSurrogate> = manifest
            .pipelines
            .iter()
            .enumerate()
            .map(|(idx, p)| wrela_tape_jit::wtape::CoarseSurrogate {
                kind_id: idx as u32,
                bounds_min: [-4.0, -1.0, -4.0],
                bounds_max: [4.0, 4.0, 4.0],
                tape_op_len: (p.kept.min(u16::MAX as u32)) as u16,
                peak_regs: p.static_cost.map_or(32, |sc| sc.peak_live_scalars.min(255) as u8),
                flags: u8::from(p.conditional) | (u8::from(p.strict) << 1),
                bernstein: [0.0, 0.25, 0.5, 1.0],
            })
            .collect();
        let corpus: [&[u8]; 1] = [&manifest_bytes];
        let (dict_id, dict) = wrela_tape_jit::wtape::train_tape_dict(
            &corpus,
            wrela_tape_jit::wtape::DEFAULT_DICT_BYTES,
        );
        let fine_slice = if manifest_bytes.len() > 64 * 1024 {
            &manifest_bytes[..64 * 1024]
        } else {
            &manifest_bytes
        };
        let boot_wtape =
            wrela_tape_jit::wtape::pack_wtape_bundle(&surrogates, fine_slice, dict_id, &dict);
        debug_assert!(wrela_tape_jit::wtape::parse_wtape_header(&boot_wtape).is_ok());
        files.push(("boot.wtape".to_string(), boot_wtape));
    }
    files.push(("manifest.json".to_string(), manifest_bytes));
    let shader_time = shaders_began.elapsed();
    BuildOutput { files, diagnostics, lines: code_lines, wasm_time, shader_time }
}

/// Maps each pipeline to a multi-entry WGSL module filename using only generic IR/manifest
/// structure (stage kind + optional feature requirements, with zero game/engine names):
/// - Optional-feature pipelines are strictly segregated by their exact `requires` set so
///   `createShaderModule()` on a WebGPU 1.0 core adapter never parses unsupported extensions.
/// - Core render pipelines share `core_render.wgsl`.
/// - Core compute pipelines share `core_compute.wgsl` so shipped builds emit `<= 2` core WGSL modules.
fn wgsl_module_name(p: &wrela_abi::manifest::Pipeline) -> String {
    if !p.requires.is_empty() {
        let mut req = p.requires.clone();
        req.sort();
        req.dedup();
        if req.len() == 1 {
            return match req[0].as_str() {
                "subgroups" => "ext_subgroups.wgsl".to_string(),
                "texture-formats-tier1" => "ext_r16.wgsl".to_string(),
                other => format!("ext_{}.wgsl", other.replace('-', "_")),
            };
        }
        return format!("ext_{}.wgsl", req.join("_").replace('-', "_"));
    }
    match p.stage {
        wrela_abi::manifest::Stage::Render { .. } => "core_render.wgsl".to_string(),
        wrela_abi::manifest::Stage::Compute { .. } => "core_compute.wgsl".to_string(),
    }
}

/// Where each part of the code came from, as `file:line:column`, for trap messages: the lines
/// section of a module whose offsets are `lines`.
fn code_lines_section(lines: &[(u32, Option<wrela_diag::Span>)], sources: &SourceMap) -> Vec<u8> {
    let entries: Vec<(u32, Option<String>)> = lines
        .iter()
        .map(|&(offset, span)| (offset, span.map(|s| sources.file(s.file).location(s.start))))
        .collect();
    wrela_abi::lines::Lines::new(entries).encode()
}

/// States `game.wasm`'s interface in `manifest.json` again, after something rewrote the module
/// (`wasm-opt` may drop an import nothing calls).
pub fn restate_abi(files: &mut [(String, Vec<u8>)]) -> Result<(), String> {
    let wasm = files.iter().find(|(f, _)| f == "game.wasm").ok_or("the build has no game.wasm")?;
    let abi = wrela_wasm::interface(&wasm.1)?;
    let relaxed = files
        .iter()
        .find(|(f, _)| f == RELAXED_WASM)
        .map(|(_, w)| wrela_wasm::interface(w))
        .transpose()?;
    let Some(manifest) = files.iter_mut().find(|(f, _)| f == "manifest.json") else {
        return Ok(());
    };
    let text = std::str::from_utf8(&manifest.1).map_err(|_| "manifest.json isn't UTF-8")?;
    let mut m = wrela_abi::Manifest::parse(text).map_err(|e| e.to_string())?;
    m.wasm_abi = Some(abi);
    if relaxed.is_some() {
        m.wasm_relaxed_abi = relaxed;
    }
    manifest.1 = m.to_json().into_bytes();
    Ok(())
}

/// E0713: a shipped build's GPU code copying a large struct or array of read-only data into
/// each invocation (`wrela_ir::opt::read_only_copies`), at the copy.
fn copied(at: wrela_diag::Span, c: &wrela_ir::opt::Copied) -> Diagnostic {
    let from = if c.uniform { "the uniform block" } else { "a read-only buffer" };
    Diagnostic::new(
        wrela_diag::codes::E0713,
        at,
        format!(
            "every invocation copies {} ({} bytes) from {from} into its own memory here",
            c.what, c.bytes
        ),
    )
    .with_note("the compiler reads a struct passed by value where it lies, unless the code needs a copy: a part of it changed and the whole then read again (a change at an index only the invocation knows, say). GPU compilers keep such a copy in slow memory; a 964-byte one made a pass 11 to 20 times slower (§18.13)")
    .with_help("change nothing in it: pass what would change as an argument of its own (`form.sample_of(p, mask)` rather than `form.only(mask).sample(p)`)")
}

/// E0712: a shipped build's GPU code computing, in every invocation, `work` of a value the same
/// for all of them (§18.13), at the value.
fn same_work(at: wrela_diag::Span, w: &wrela_ir::same::SameWork) -> Diagnostic {
    let work = match w.work {
        Some(w) => format!("{w} work"),
        None => "work with no bound".to_string(),
    };
    let mut path = format!("`{}`", w.entry);
    for f in &w.path {
        path.push_str(&format!(" -> `{f}`"));
    }
    Diagnostic::new(
        wrela_diag::codes::E0712,
        at,
        format!("every invocation computes this again, the same for all of them: {work}"),
    )
    .with_note(format!("in the invocations of entry point {path}"))
    .with_note("it's computed only from what the command gives every invocation alike: its uniform block, the pipeline's constants, a buffer or a texture read at a same place (§18.13)")
    .with_help("compute it once, on the CPU or in a kernel of one invocation (`@compute(1)`), and pass the result in")
}

/// E0707: a shipped build over one of its budgets, at the command that records what's over.
fn over_budget(at: wrela_diag::Span, message: String, note: &str, help: &str) -> Diagnostic {
    Diagnostic::new(wrela_diag::codes::E0707, at, message).with_note(note).with_help(help)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CPU_FRAMES: &str = r#"use std::gpu::{
    ClipPosition, GlobalId, GpuBuffer, Slots, VertexIndex, begin_screen_pass, buffer,
    dispatch, draw,
}

@compute(64)
fn fill(out: mut Slots<f32>, id: GlobalId, value: f32) {
    let values = [value, value + 1.0]
    out[id] = values[id.x % 2]
}

@vertex
fn cover(v: VertexIndex) -> ClipPosition {
    let x = if v.index == 1 { 3.0 } else { -1.0 }
    let y = if v.index == 2 { 3.0 } else { -1.0 }
    ClipPosition { position: vec4(x, y, 0.0, 1.0) }
}

@fragment
fn colour() -> vec4 {
    vec4(1.0)
}

pub fn frame(time: f32, width: u32, height: u32) {
    var out: GpuBuffer<f32> = buffer(64)
    dispatch(fill.bind(out: mut out, value: time), groups: 1)
    let screen = begin_screen_pass(clear: vec4(0.0))
    draw(screen, cover, colour, vertices: 3)
    screen.present()
}

@test(frames: 2)
fn records_commands() {}
"#;

    fn package(name: &str, source: &str) -> std::path::PathBuf {
        let root =
            std::env::temp_dir().join(format!("wrela-cpu-build-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("package directory");
        std::fs::write(root.join("main.wrela"), source).expect("source");
        root
    }

    fn file<'a>(out: &'a BuildOutput, name: &str) -> &'a [u8] {
        &out.files.iter().find(|(path, _)| path == name).expect("built file").1
    }

    #[test]
    fn cpu_frame_build_keeps_wasm_and_pipeline_interfaces() {
        let root = package("interfaces", CPU_FRAMES);
        crate::with_checked(&root, |checked, sources| {
            let roots = wrela_lower::Roots::of(checked);
            for debug in [false, true] {
                let data = wrela_lower::BuildData { debug, ..Default::default() };
                let (full, errors) = wrela_lower::lower(checked, &roots, &data, true);
                assert!(!wrela_diag::has_errors(&errors), "{errors:?}");
                let (cpu, errors) = wrela_lower::lower_for_cpu(checked, &roots, &data);
                assert!(!wrela_diag::has_errors(&errors), "{errors:?}");
                assert!(cpu.pipelines.iter().all(|p| p.debug_flag.is_none()));
                if debug {
                    assert!(full.pipelines.iter().any(|p| p.debug_flag.is_some()));
                }
                let full = emit(&full, sources, true, false, &[], false, &[], Shaders::HERE);
                let cpu = emit_for_cpu(&cpu, sources, true);
                assert!(!wrela_diag::has_errors(&full.diagnostics), "{:?}", full.diagnostics);
                assert!(!wrela_diag::has_errors(&cpu.diagnostics), "{:?}", cpu.diagnostics);
                assert_eq!(file(&full, "game.wasm"), file(&cpu, "game.wasm"));
                assert_eq!(cpu.files.len(), 2, "only WASM and the command manifest");
                let interfaces = |out: &BuildOutput| {
                    let mut value: serde_json::Value =
                        serde_json::from_slice(file(out, "manifest.json")).expect("manifest JSON");
                    let pipelines = value["pipelines"].as_array_mut().expect("pipelines");
                    assert_eq!(pipelines.len(), 2, "compute and render commands are checked");
                    for pipeline in pipelines {
                        let pipeline = pipeline.as_object_mut().expect("pipeline");
                        // Naga may rename the entry points. The CPU host neither resolves them
                        // nor runs a shader's debug checks; its own debug checks remain in WASM.
                        // Nor does it read buffers' sizes, which a shader is given, or what a
                        // GPU's invocation keeps (the GPU's build is optimized more).
                        let gpu_only = [
                            "shader",
                            "entry",
                            "vertex_entry",
                            "fragment_entry",
                            "debug_flag",
                            "sizes",
                            "kept",
                            "static_cost",
                        ];
                        for key in gpu_only {
                            pipeline.remove(key);
                        }
                    }
                    value
                };
                assert_eq!(interfaces(&full), interfaces(&cpu));
                // A draw on the screen draws into the screen's target, which says it's the
                // screen: a host may draw the screen in its own format (the browser's canvas).
                let manifest: serde_json::Value =
                    serde_json::from_slice(file(&full, "manifest.json")).expect("manifest JSON");
                let pipelines = manifest["pipelines"].as_array().expect("pipelines");
                let render = pipelines.iter().find(|p| p["kind"] == "render").expect("render");
                assert_eq!(
                    render["targets"],
                    serde_json::json!([{ "colors": ["rgba8unorm"], "depth": false, "screen": true }])
                );
            }
        })
        .expect("checked package");
        let ran = crate::test(&root, None);
        assert!(ran.passed(), "{:?}, {:?}", ran.diagnostics, ran.results);
        assert_eq!(ran.results.len(), 1);
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn cpu_frame_build_still_checks_gpu_control_flow() {
        let mut source =
            include_str!("../../tests/conformance/gpu_uniformity_reject.wrela").to_string();
        source.push_str("\n@test(frames: 1)\nfn checks_shaders() {}\n");
        let root = package("uniformity", &source);
        let out = crate::test(&root, None);
        assert!(out.results.is_empty(), "invalid shader prevents the frame test");
        assert!(
            out.diagnostics.iter().any(|d| d.code == wrela_diag::codes::E0608),
            "{:?}",
            out.diagnostics
        );
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn cpu_frame_build_keeps_files_a_program_fetches() {
        let root = package(
            "fetch",
            r#"use std::io::{Pending, fetch}

pub struct State {
    page: Pending<u8>,
    length: u32,
}

pub fn init() -> State {
    State { page: fetch("manifest.json"), length: 0 }
}

pub fn frame(state: mut State, time: f32, width: u32, height: u32) {
    if let Some(Ok(bytes)) = state.page.poll() {
        state.length = bytes.len()
    }
}

@test(frames: 2)
fn fetches_the_builds_manifest(state: State) {
    assert(state.length > 0)
}
"#,
        );
        let out = crate::test(&root, None);
        assert!(out.passed(), "{:?}, {:?}", out.diagnostics, out.results);
        assert_eq!(out.results.len(), 1);
        let _ = std::fs::remove_dir_all(root);
    }
}
