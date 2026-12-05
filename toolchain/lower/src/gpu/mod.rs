//! GPU pipelines: what CPU code records (`dispatch`, `draw`), and each pipeline's module, lowered
//! from its entry points with its parameters bound to resources (D-102). Effects are checked
//! here, per instantiation (§8).

mod derive;
mod entry;
mod hoist;
mod interface;
mod intrinsics;
mod pipeline;
mod record;

pub(crate) use entry::{bind_entry_params, check_standalone};
pub(crate) use hoist::record_hoisted_all;
pub(crate) use interface::{
    Interface, add_standins, group_field_names, group_fields, interface, is_resource_ty,
    match_standin,
};
pub(crate) use intrinsics::{
    check_derivative, intrinsic, lower_array_repeat, slot_index, try_gpu_encoding_call,
    with_call_chain,
};
pub(crate) use pipeline::{
    PipelineState, cache_eligible, from_cached, pipeline_stage1, pipeline_stage3_strict,
    pipeline_stage5_finish, prepare_pipeline,
};
pub use record::blends_of;
pub(crate) use record::{lower_dispatch, lower_draw};

use std::sync::Arc;
use wrela_abi::manifest::ResourceBinding;
use wrela_diag::{Diagnostic, Span};
use wrela_ir as ir;
use wrela_sema::defs::Entry;
use wrela_sema::gpu::FragmentOutput;
use wrela_sema::thir::ConstArg;
use wrela_sema::ty::{FnId, TyId};

/// A pipeline as CPU code names it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PipelineKey {
    Compute {
        kernel: FnId,
        substs: Vec<TyId>,
        /// Dispatched over a domain (`over:`): its uniform block holds the domain, and
        /// invocations past it return at once.
        over: bool,
        /// Dispatched with an origin (`origin:`): its uniform block holds it, and each
        /// invocation's `GlobalId` is it added to the invocation's place in the dispatch.
        origin: bool,
        /// Its `const` parameters' values (§18.1), as `(entry, parameter, value)`: one pipeline
        /// each set.
        consts: Vec<(usize, usize, ConstArg)>,
    },
    Render {
        vertex: (FnId, Vec<TyId>),
        fragment: (FnId, Vec<TyId>),
        /// Its cull mode and depth bias, written where it's drawn: one pipeline each.
        state: wrela_sema::thir::RenderState,
        /// Its shaders' `const` parameters' values, the vertex shader's entry 0.
        consts: Vec<(usize, usize, ConstArg)>,
    },
}

impl PipelineKey {
    /// Its `const` parameters' values, as `(entry, parameter, value)`.
    pub fn consts(&self) -> &[(usize, usize, ConstArg)] {
        match self {
            PipelineKey::Compute { consts, .. } | PipelineKey::Render { consts, .. } => consts,
        }
    }

    pub fn mentions(&self, f: FnId) -> bool {
        match self {
            PipelineKey::Compute { kernel, .. } => *kernel == f,
            PipelineKey::Render { vertex, fragment, .. } => vertex.0 == f || fragment.0 == f,
        }
    }
}

/// A pipeline's kind. Its entry points are the module's, in order: a kernel, or a vertex shader
/// then a fragment shader, and what that writes.
#[derive(Clone, Debug, PartialEq)]
pub enum PipelineKind {
    Compute { workgroup_size: [u32; 3] },
    Render { output: FragmentOutput },
}

#[derive(Clone, Debug, PartialEq)]
pub struct UniformOut {
    pub binding: u32,
    pub size: u32,
    /// The layout doesn't meet the uniform rules, so it's a read-only storage block.
    pub storage: bool,
}

/// A pipeline's shader already emitted (and its manifest-level metadata computed from the
/// flattened IR module), either restored from the persistent pipeline cache or emitted in
/// parallel during pipeline lowering.
#[derive(Clone, Debug)]
pub struct PreEmittedShader {
    pub bytes: Vec<u8>,
    /// Compact binary-encoded optimized GPU IR module (`wrela_ir::codec::encode_gpu_module`)
    /// so `build::emit` can run IR-level multi-entry merging and `f16` dual-variant emission even
    /// on disk-cached pipelines.
    pub ir_bytes: Vec<u8>,
    pub entry_points: Vec<String>,
    pub requires: Vec<String>,
    pub kept: u32,
    pub sizes: Option<wrela_abi::manifest::BufferSizes>,
}

/// Everything needed to restore a lowered, verified, analyzed and emitted pipeline from disk
/// without running the GPU optimizer or shader writer.
#[derive(Clone, Debug)]
pub struct CachedPipeline {
    pub uniform: Option<UniformOut>,
    pub bindings: Vec<ResourceBinding>,
    pub debug_flag: Option<u32>,
    pub work: Vec<Option<u64>>,
    pub unbounded: Vec<Option<Span>>,
    pub weight: u64,
    pub same: Vec<ir::same::SameWork>,
    pub costly: Vec<ir::rates::Costly>,
    pub copies: Vec<ir::opt::Copied>,
    pub hoisted: Vec<ir::hoist::Hoisted>,
    pub hoisted_types: Option<ir::Types>,
    pub uncounted_most: Option<u64>,
    pub static_cost: Option<wrela_abi::manifest::StaticCost>,
    pub shader: PreEmittedShader,
}

/// All inputs that determine a pipeline's optimized IR, diagnostics/analyses and emitted shader
/// (besides compiler binary identity, shader check flags, and std sources for `@strict`).
pub struct PipelineCacheKeyInput<'a> {
    pub module: &'a ir::Module,
    pub kind: &'a PipelineKind,
    pub uniform: &'a Option<UniformOut>,
    pub bindings: &'a [ResourceBinding],
    pub target: wrela_abi::Target,
    pub exact: bool,
    pub hoist: bool,
    pub tally: bool,
    /// Present for pipelines whose emitted shader depends on the pipeline's 1-based code (fuel
    /// debug flag or `--tally`).
    pub code: Option<u32>,
}

/// `TyId`-free snapshot of a [`PipelineKey`] for caching the CPU lowering phase across compiles.
#[derive(Clone, Debug)]
pub enum CachedPipelineKeyKind {
    Compute {
        kernel: FnId,
        over: bool,
        origin: bool,
        consts: Vec<(usize, usize, ConstArg)>,
    },
    Render {
        vertex: FnId,
        fragment: FnId,
        state: wrela_sema::thir::RenderState,
        consts: Vec<(usize, usize, ConstArg)>,
    },
}

/// One recorded pipeline's cached metadata from the CPU lowering phase.
#[derive(Clone, Debug)]
pub struct CachedPipelineSpec {
    pub kind: CachedPipelineKeyKind,
    pub substs: wrela_sema::OwnedTyTable,
    pub split_at: usize,
    pub sites: Vec<Span>,
    pub targets: Vec<ir::RenderTarget>,
}

/// Fast RAM cache entry for the entire CPU lowering phase (`cpu_drain` + `inline_cpu` +
/// `verify_cpu` + `recorded_pipelines_only`), bypassed completely on GPU-shader-only edits.
#[derive(Clone, Debug)]
pub struct CachedCpuPhase {
    pub cpu: ir::Module,
    pub diags: Vec<Diagnostic>,
    pub pipelines: Vec<CachedPipelineSpec>,
}

/// Fast pre-lower RAM cache entry for one GPU pipeline, bypassing MIR -> IR lowering completely
/// when no reachable definition, type, constant, or build flag changed.
#[derive(Clone, Debug)]
pub struct PreLowerHit {
    pub out: PipelineOut,
    pub diags: Vec<Diagnostic>,
    pub uncounted: Vec<(Span, String, u64)>,
}

/// Persistent cache of optimized GPU pipelines and their emitted shaders, provided by the driver.
pub trait PipelineCache: Sync {
    /// Returns the content-addressed key for `input`, or `None` if caching is disabled.
    fn key(&self, input: &PipelineCacheKeyInput<'_>) -> Option<String>;
    /// Looks up a cached pipeline and its emitted shader by `key`.
    fn get(&self, key: &str) -> Option<CachedPipeline>;
    /// Emits the shader for a freshly optimized pipeline, stores the result under `key`, and
    /// returns the emitted shader (or an error message if emission failed).
    fn emit_and_put(
        &self,
        key: &str,
        out: &PipelineOut,
        uncounted_most: Option<u64>,
    ) -> Option<Result<PreEmittedShader, String>>;
    /// Returns the content-addressed key for a `std::derive::work` / `strict_work` count.
    fn work_key(
        &self,
        _module: &ir::Module,
        _id: ir::FuncId,
        _strict: bool,
        _divides_by_std: bool,
    ) -> Option<String> {
        None
    }
    /// Looks up a cached `std::derive::work` / `strict_work` count by `key`.
    fn get_work(&self, _key: &str) -> Option<u32> {
        None
    }
    /// Stores a computed `std::derive::work` / `strict_work` count under `key`.
    fn put_work(&self, _key: &str, _work: u32) {}
    /// Inlines and optimizes the CPU IR module, optionally serving from an in-memory daemon cache
    /// keyed by the module's bit-exact fingerprint. Returns `Ok(true)` when restored from a
    /// pre-verified RAM cache entry so the caller can skip redundant `ir::verify`.
    fn inline_cpu(&self, module: &mut ir::Module) -> ir::Result<bool> {
        ir::opt::inline_cpu(module)?;
        Ok(false)
    }
    /// Computes a RAM cache key for the post-hoist CPU IR module (given pre-hoist `cpu` and all
    /// pipelines' hoisted recipes), returning `Some(key)` when caching is enabled.
    fn hoist_cpu_key(&self, _cpu: &ir::Module, _pipelines: &[PipelineOut]) -> Option<[u8; 32]> {
        None
    }
    /// Looks up a cached, already-verified post-hoist CPU IR module by `key`.
    fn get_hoisted_cpu(&self, _key: &[u8; 32]) -> Option<ir::Module> {
        None
    }
    /// Stores a verified post-hoist CPU IR module under `key`.
    fn put_hoisted_cpu(&self, _key: [u8; 32], _cpu: &ir::Module) {}
    /// Computes a per-compile digest of shared inputs for pre-lower semantic pipeline caching.
    fn pre_lower_env(
        &self,
        _checked: &wrela_sema::Checked,
        _data: &crate::BuildData,
    ) -> Option<[u8; 32]> {
        None
    }
    /// Computes a transitive semantic key for one pipeline directly from `Checked` (before
    /// MIR -> IR lowering).
    #[allow(clippy::too_many_arguments)]
    fn pre_lower_key(
        &self,
        _env: &[u8; 32],
        _checked: &wrela_sema::Checked,
        _data: &crate::BuildData,
        _key: &PipelineKey,
        _targets: &[ir::RenderTarget],
        _hoist: bool,
        _code: u32,
    ) -> Option<[u8; 32]> {
        None
    }
    /// Looks up a cached pre-lower pipeline by semantic key.
    fn get_pre_lower(&self, _key: &[u8; 32]) -> Option<PreLowerHit> {
        None
    }
    /// Stores a finished pipeline in the pre-lower RAM cache.
    fn put_pre_lower(&self, _key: [u8; 32], _hit: PreLowerHit) {}
    /// Computes a CPU-only semantic key (hashing CPU-reachable bodies and only GPU entry
    /// signatures) so shader-only edits bypass `cpu_drain` + `inline_cpu` + `verify_cpu`.
    fn cpu_phase_key(
        &self,
        _checked: &wrela_sema::Checked,
        _roots: &crate::Roots,
        _data: &crate::BuildData,
    ) -> Option<[u8; 32]> {
        None
    }
    /// Looks up a cached post-inline, verified CPU lowering phase by `key`.
    fn get_cpu_phase(&self, _key: &[u8; 32]) -> Option<CachedCpuPhase> {
        None
    }
    /// Stores a verified post-inline CPU lowering phase under `key`.
    fn put_cpu_phase(&self, _key: [u8; 32], _phase: CachedCpuPhase) {}
}

/// A lowered pipeline: its module and what the manifest says about it.
#[derive(Clone, Debug)]
pub struct PipelineOut {
    pub name: String,
    pub module: ir::Module,
    pub kind: PipelineKind,
    pub uniform: Option<UniformOut>,
    /// Each buffer, texture and sampler binding, in the order commands list them.
    pub bindings: Vec<ResourceBinding>,
    /// Which instantiation of its entry points it is.
    pub key: PipelineKey,
    /// Where CPU code dispatches or draws it, first seen first (the pipeline-count query, §18.9).
    pub sites: Vec<Span>,
    /// A debug build's: the binding of the flag its bounds checks set (`ir::bounds`).
    pub debug_flag: Option<u32>,
    /// A render pipeline's targets: what its draws' passes draw into, first drawn first.
    pub targets: Vec<wrela_abi::manifest::RenderTarget>,
    /// The functions its module instantiates, with their type arguments (`wrela query`).
    pub instances: Vec<(FnId, Vec<TyId>)>,
    /// Each entry point's work (§18.11), in the module's order: `None` when it has no bound.
    pub work: Vec<Option<u64>>,
    /// For each entry point whose work has no bound, the loop that has no sure exit.
    pub unbounded: Vec<Option<Span>>,
    /// Its entry points' weight together (§18.11): their statements with every call written
    /// out, what the browser's shader compiler works through.
    pub weight: u64,
    /// What its entry points compute in every invocation, more than [`MOST_SAME_WORK`] work of
    /// a value the same for all of them (§18.13): a shipped build's E0712.
    pub same: Vec<ir::same::SameWork>,
    /// For each entry point, the calls it makes with few numbers that vary, all else alike,
    /// costliest first (`ir::same::few_input_calls`, §18.13): what a table could replace.
    pub few: Vec<Vec<ir::same::FewInputs>>,
    /// The loops its invocations each run that flattening couldn't move and that cost
    /// (`ir::rates`, §18.13): a shipped build's W0014.
    pub costly: Vec<ir::rates::Costly>,
    /// Whole structs and arrays of read-only data its entry points still copy into each
    /// invocation's memory once flattened (`ir::opt::read_only_copies`): a shipped build's
    /// E0713.
    pub copies: Vec<ir::opt::Copied>,
    /// The pipeline of its entry point's `@standin` (§18.12): what the browser runs in its
    /// place until it's built.
    pub standin: Option<u32>,
    /// It's another pipeline's stand-in.
    pub stands_in: bool,
    /// The values its same work moved onto the CPU (`ir::hoist`, §18.13): its uniform block's
    /// last fields, which the CPU computes where it records each command.
    pub hoisted: Vec<ir::hoist::Hoisted>,
    /// Static machine-independent IR cost vector of the flattened pipeline (before instrumentation).
    pub static_cost: Option<wrela_abi::manifest::StaticCost>,
    /// Already-emitted shader and manifest metadata when served from or populated into the
    /// persistent pipeline cache.
    pub pre_emitted: Option<PreEmittedShader>,
}

impl PipelineOut {
    pub fn kept_bytes(&self) -> u32 {
        match &self.pre_emitted {
            Some(pre) => pre.kept,
            None => self.module.kept_bytes(),
        }
    }

    pub fn requires(&self) -> Vec<String> {
        match &self.pre_emitted {
            Some(pre) => pre.requires.clone(),
            None => self.module.requires(),
        }
    }

    pub fn entry_point_names(&self) -> Vec<String> {
        match &self.pre_emitted {
            Some(pre) => pre.entry_points.clone(),
            None => self.module.entry_points.iter().map(|e| e.name.clone()).collect(),
        }
    }
}

/// What a GPU module is for, while it's lowered.
#[derive(Clone, Debug)]
pub(crate) struct GpuCx {
    pub what: String,
    /// How the module's entry points receive their parameters (none for a `@gpu` function).
    pub iface: Arc<Interface>,
    /// The stage being lowered now (a render pipeline lowers its vertex shader first).
    pub stage: Option<Entry>,
    pub workgroup_size: [u32; 3],
    /// The private variable holding `num_workgroups`, for `Slots` indexing.
    pub num_workgroups: Option<ir::ResourceId>,
    /// The uniform block, whose fields are the interface's uniforms that have a runtime value.
    pub uniform: Option<ir::ResourceId>,
    /// For each of the interface's uniforms, its field in the block (`None`: no runtime value).
    pub uniform_fields: Vec<Option<u32>>,
    /// Over a domain: the block's field holding the domain's size.
    pub domain_field: Option<u32>,
    /// With an origin: the block's field holding it, which each `GlobalId` adds.
    pub origin_field: Option<u32>,
    /// A lifted build's literal table (§23): the storage buffer every pipeline binds last.
    pub literals: Option<ir::ResourceId>,
    /// A pipeline's `const` parameters' values, in the interface's order (§18.1): each folded
    /// into its shader where it's read. `None` for a module no pipeline's key made (a `@gpu`
    /// function's check), whose `const` parameters stand in as zeros.
    pub consts: Option<Vec<ir::Const>>,
}

impl GpuCx {
    /// A module for `what` (`the @compute kernel k`), lowered from the entry points of `iface`,
    /// starting with `stage`'s.
    pub fn new(what: String, iface: Arc<Interface>, stage: Option<Entry>) -> GpuCx {
        let workgroup_size = match stage {
            Some(Entry::Compute(wg)) => wg,
            _ => [1, 1, 1],
        };
        GpuCx {
            what,
            iface,
            stage,
            workgroup_size,
            num_workgroups: None,
            uniform: None,
            uniform_fields: Vec::new(),
            domain_field: None,
            origin_field: None,
            literals: None,
            consts: None,
        }
    }

    /// Which of the module's entry points `f` is.
    pub fn entry_index(&self, f: FnId) -> Option<usize> {
        self.iface.entries.iter().position(|e| e.func == f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;
    use std::sync::Arc;
    use wrela_diag::{FileId, codes};
    use wrela_sema::SourceUnit;

    fn lower_source(source: &str) -> (crate::Lowered, Vec<Diagnostic>) {
        let mut diags = Vec::new();
        let units: Vec<_> = wrela_sema::STD_SOURCES
            .iter()
            .map(|(name, text)| (0, *name, *text))
            .chain(std::iter::once((1, "main", source)))
            .enumerate()
            .map(|(i, (package, name, text))| {
                let parsed = wrela_syntax::parse(FileId(i as u32), text);
                diags.extend(parsed.diagnostics);
                SourceUnit {
                    path: name.split("::").map(str::to_owned).collect(),
                    ast: Arc::new(parsed.file),
                    package,
                    syntax_errors: Vec::new(),
                    text: Arc::from(text),
                }
            })
            .collect();
        assert!(!wrela_diag::has_errors(&diags), "syntax: {diags:?}");
        let checked = wrela_sema::check_program(units, &mut diags);
        assert!(!wrela_diag::has_blocking_errors(&diags), "semantics: {diags:?}");
        let roots = crate::Roots::of(&checked);
        crate::lower(&checked, &roots, &crate::BuildData::default(), false)
    }

    #[test]
    fn signed_vector_shifts_accept_scalar_u32_amounts() {
        let source = r#"
use std::gpu::{GlobalId, Slots, buffer, dispatch}

@compute(1)
fn shift(out: mut Slots<vec3i>, id: GlobalId) {
    let a = vec3i(1, -2, 3)
    out[id] = (a << 2) + (a >> 1)
}

pub fn frame(time: f32, width: u32, height: u32) {
    var out = buffer(1)
    dispatch(shift.bind(out: mut out), groups: 1)
}
"#;
        let (_, errors) = lower_source(source);
        assert!(!wrela_diag::has_errors(&errors), "lowering: {errors:?}");
    }

    #[test]
    fn oversized_workgroup_memory_reports_a_limit_error_without_overflow() {
        let source = r#"
use std::gpu::Shared

@compute(1)
fn oversized(first: mut Shared<u32, 536870912>, second: mut Shared<u32, 536870912>) {}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(source);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0602);
        assert!(errors[0].message.contains("workgroup memory"), "{errors:?}");
    }

    #[test]
    fn generic_vertex_outputs_obey_the_interstage_location_limit() {
        let source = r#"
use std::gpu::{ClipPosition, VertexIndex, begin_screen_pass, draw}

struct Output<T: Copy>: Copy {
    position: ClipPosition,
    values: T,
}

@vertex
fn cover<T: Copy>(vertex: VertexIndex, values: T) -> Output<T> {
    Output { position: ClipPosition { position: vec4(f32(vertex.index), 0.0, 0.5, 1.0) }, values }
}

@fragment
fn shade() -> vec4 { vec4(1.0) }

pub fn frame(time: f32, width: u32, height: u32) {
    let pass = begin_screen_pass(clear: vec4(0.0))
    draw(pass, cover.bind(values: (1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0,
        10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0)), shade, vertices: 3)
    pass.present()
}
"#;
        let (_, errors) = lower_source(&source.replace(", 17.0", ""));
        assert!(!wrela_diag::has_errors(&errors), "16 locations: {errors:?}");
        let (_, errors) = lower_source(source);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0602);
        assert!(errors[0].message.contains("passes 17 values"), "{errors:?}");
    }

    #[test]
    fn unused_kernels_check_workgroup_hazards_and_barrier_uniformity() {
        let source = r#"
use std::gpu::{LocalId, Shared, barrier}

@compute(64)
fn race(row: mut Shared<f32, 64>, lid: LocalId) {
    let mine = row.chunk(lid)
    row.write(mine, 0, 1.0)
    let _ = row.get(0)
}

@compute(64)
fn divergent(row: mut Shared<f32, 64>, lid: LocalId) {
    if lid.x < 32 { barrier(mut row) }
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(source);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors.iter().any(|d| d.code == codes::E0609), "{errors:?}");
        assert!(errors.iter().any(|d| d.code == codes::E0610), "{errors:?}");
    }

    #[test]
    fn a_branch_on_a_subgroups_vote_keeps_its_subgroup_together_but_not_its_workgroup() {
        // A loop that runs while any invocation of the subgroup has work: its subgroup
        // operations follow a `break` on `subgroup_any`, which is the same across the subgroup.
        let together = r#"
use std::gpu::{GlobalId, Slots, subgroup_any, subgroup_min, subgroup_shuffle}

@compute(64)
fn nearest_first(keys: [u32], out: mut Slots<u32>, id: GlobalId) {
    var key = keys[id.x]
    var taken: u32 = 0
    for _step in 0..32 {
        let m = subgroup_min(key)
        if !subgroup_any(key != 0xffffffff) {
            break
        }
        let from = m & 31
        taken += subgroup_shuffle(id.x, from)
        if key == m {
            key = 0xffffffff
        }
    }
    out[id] = taken
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(together);
        assert!(!wrela_diag::has_errors(&errors), "{errors:?}");
        // A barrier needs the whole workgroup: a subgroup's vote differs between subgroups.
        let barrier = r#"
use std::gpu::{LocalId, Shared, barrier, subgroup_any}

@compute(64)
fn waits(row: mut Shared<f32, 64>, lid: LocalId) {
    if subgroup_any(lid.x == 3) {
        barrier(mut row)
    }
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(barrier);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0610);
        // A shuffle from places that differ gives each invocation its own value.
        let own = r#"
use std::gpu::{GlobalId, Slots, subgroup_add, subgroup_shuffle}

@compute(64)
fn spread(out: mut Slots<u32>, id: GlobalId) {
    if subgroup_shuffle(id.x, id.x % 4) > 2 {
        out[id] = subgroup_add(id.x)
    }
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(own);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0610);
    }

    #[test]
    fn erased_projection_results_return_without_a_pointer_or_trap() {
        let source = r#"
fn project(value: ()) -> borrow () { value }

pub fn inspect() -> u32 {
    let unit = ()
    borrow held = project(unit)
    let _ = held
    1
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (lowered, errors) = lower_source(source);
        assert!(!wrela_diag::has_errors(&errors), "lowering: {errors:?}");
        let project = lowered
            .cpu
            .functions
            .iter()
            .find(|f| f.name.starts_with("project_"))
            .expect("lowered projection function");
        assert!(matches!(project.body.last(), Some(ir::Stmt::Return(None))), "{:?}", project.body);
    }

    #[test]
    fn erased_run_lengths_report_the_unsupported_type_once() {
        let source = r#"
struct Tag: Copy {}

fn count<T: Copy>(xs: [T]) -> u32 { xs.len() }

pub fn tags() -> u32 {
    count([Tag {}, Tag {}, Tag {}]) + count([(), ()])
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(source);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0702);
    }

    #[test]
    fn alpha_blending_requires_a_blendable_target() {
        let source = r#"
use std::gpu::{ClipPosition, Over, FORMAT, VertexIndex, begin_pass, draw, texture}

@vertex
fn cover(v: VertexIndex) -> ClipPosition {
    ClipPosition { position: vec4(f32(v.index), 0.0, 0.5, 1.0) }
}

@fragment
fn blend() -> Over {
    Over { color: vec4(1.0) }
}

pub fn frame(time: f32, width: u32, height: u32) {
    var target = texture::<FORMAT>(width: 4, height: 4)
    let pass = begin_pass(mut target)
    draw(pass, cover, blend, vertices: 3)
    pass.end()
}
"#;
        // A float32 format blends on a device with `float32-blendable`, which the host checks at
        // the draw; an integer one never does.
        for format in [
            "Rgba8",
            "Rgba16Float",
            "R16Float",
            "Rg16Float",
            "R8",
            "Rgb10a2",
            "R32Float",
            "R32Uint",
        ] {
            let (_, errors) = lower_source(&source.replace("FORMAT", format));
            let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
            if format == "R32Uint" {
                assert_eq!(errors.len(), 1, "{format}: {errors:?}");
                assert_eq!(errors[0].code, codes::E0603);
            } else {
                assert!(errors.is_empty(), "{format}: {errors:?}");
            }
        }
    }

    /// Evaluate the constant group-count expression in the lowered CPU function. This fixture
    /// never submits the oversized dispatch to a GPU; it checks the arithmetic before the host
    /// applies its device limits.
    fn constant_u32(v: ir::ValueId, lets: &HashMap<ir::ValueId, &ir::Expr>) -> u32 {
        match lets[&v] {
            ir::Expr::Const(ir::Const::U32(n)) => *n,
            ir::Expr::Binary(op, a, b) => {
                let (a, b) = (constant_u32(*a, lets), constant_u32(*b, lets));
                match op {
                    ir::BinOp::Add | ir::BinOp::WrappingAdd => a.wrapping_add(b),
                    ir::BinOp::Sub => a.wrapping_sub(b),
                    ir::BinOp::Div => a / b,
                    ir::BinOp::Rem => a % b,
                    _ => panic!("unexpected group-count operation: {op:?}"),
                }
            }
            ir::Expr::Builtin(ir::Builtin::Min, args) => {
                constant_u32(args[0], lets).min(constant_u32(args[1], lets))
            }
            other => panic!("unexpected group-count expression: {other:?}"),
        }
    }

    #[test]
    fn domain_group_count_does_not_wrap_at_u32_max() {
        let source = r#"
use std::gpu::{Atomics, GlobalId, buffer, dispatch}

@compute(64)
fn mark(out: mut Atomics<u32>, id: GlobalId) {
    let _ = out.add(i: id.x, value: 1)
}

fn run() {
    var out = buffer(1)
    dispatch(mark.bind(out: mut out), over: 4294967295)
}

pub fn frame(time: f32, width: u32, height: u32) {
    run()
}
"#;
        let (lowered, errors) = lower_source(source);
        assert!(!wrela_diag::has_errors(&errors), "lowering: {errors:?}");
        let run =
            lowered.cpu.functions.iter().find(|f| f.name.starts_with("run_")).expect("lowered run");
        let lets: HashMap<_, _> = run
            .body
            .iter()
            .filter_map(|s| match s {
                ir::Stmt::Let(v, e) => Some((*v, e)),
                _ => None,
            })
            .collect();
        let groups = run
            .body
            .iter()
            .find_map(|s| match s {
                ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::Dispatch { .. }, args)) => Some(args[0]),
                _ => None,
            })
            .expect("dispatch");
        assert_eq!(constant_u32(groups, &lets), 67_108_864);
    }

    /// A kernel of two-dimensional workgroups can't take a `SubgroupInvocation` (WebGPU numbers
    /// them only in one dimension), though nothing dispatches it; its `SubgroupSize` it can.
    #[test]
    fn a_subgroup_invocation_is_a_one_dimensional_workgroups() {
        let source = r#"
use std::gpu::{GlobalId, Slots, SubgroupInvocation, SubgroupSize}

@compute(8, 8)
fn tiles(out: mut Slots<u32>, lane: SubgroupInvocation, id: GlobalId) {
    out[id] = lane.index
}

@compute(8, 8)
fn widths(out: mut Slots<u32>, width: SubgroupSize, id: GlobalId) {
    out[id] = width.size
}

pub fn frame(time: f32, width: u32, height: u32) {}
"#;
        let (_, errors) = lower_source(source);
        let errors: Vec<_> = errors.into_iter().filter(Diagnostic::is_error).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, codes::E0602);
        assert!(errors[0].message.contains("are 8 by 8 by 1"), "{errors:?}");
    }

    /// An `f16` literal is the half nearest the number written, rounded once: 1.0004883 is
    /// nearer 1 + 2⁻¹⁰ than 1, though the `f32` it rounds to is halfway between them.
    #[test]
    fn half_literals_round_once_to_the_nearest_half() {
        let source = r#"
use std::gpu::{GlobalId, GpuBuffer, Slots, buffer, dispatch}

@compute(64)
fn halves(out: mut Slots<f32>, id: GlobalId) {
    let a: f16 = 1.0004883
    let b: f16 = 0.000030517578125
    let c: f16 = 2049.0
    out[id] = f32(a) + f32(b) + f32(c)
}

pub fn frame(time: f32, width: u32, height: u32) {
    var out: GpuBuffer<f32> = buffer(64)
    dispatch(halves.bind(mut out), groups: 1)
}
"#;
        let (lowered, errors) = lower_source(source);
        assert!(!wrela_diag::has_errors(&errors), "lowering: {errors:?}");
        let mut halves = Vec::new();
        for f in lowered.pipelines.iter().flat_map(|p| &p.module.functions) {
            ir::visit::walk(&f.body, &mut |s| {
                if let ir::Stmt::Let(_, ir::Expr::Const(ir::Const::F16(x))) = s {
                    halves.push(*x);
                }
            });
        }
        // 2⁻¹⁵, a subnormal half, is exact; 2049 is a tie, to the even 2048.
        assert_eq!(halves, [1.0 + 1.0 / 1024.0, 1.0 / 32768.0, 2048.0]);
    }
}
