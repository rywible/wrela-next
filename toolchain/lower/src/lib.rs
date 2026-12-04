//! Lowering: checked wrela to IR, monomorphized (language.md §7: generics are always
//! monomorphized).
//!
//! - **Instances.** A function is lowered once per [`InstanceKey`]: its generic arguments, the
//!   closures or functions passed for its `fn(...)` parameters (each closure is its own
//!   instance, so closures are inlined away), and on the GPU the resources bound to its run and
//!   `Slots` parameters.
//! - **Targets.** The CPU program is one IR module; each GPU pipeline (a `dispatch`ed kernel, or
//!   a `draw`'s vertex and fragment shaders) is its own module, lowered from its entry points.
//! - **Effects per instantiation** (§8): GPU code can't record GPU work (`host`), recurse, or use
//!   CPU-only types; derivatives only exist in fragment shaders. These are found while lowering
//!   each GPU pipeline and reported with the call chain.

mod assoc;
mod body;
mod consts;
mod derive;
mod eval;
mod glue;
mod gpu;
pub use gpu::blends_of;
mod instance;
mod job;
mod lift;
mod mem;
pub mod pack_bindings;
mod par;
mod task;
mod ty;

pub use eval::{
    BuildData, ConstLowering, ConstModule, Embeds, MAX_CONST_VALUE_DEPTH, Memory, ReadError,
    TestModule, Value, Values, is_computed, lower_consts, lower_tests, read_value,
};
pub use gpu::{
    CachedCpuPhase, CachedPipeline, CachedPipelineKeyKind, CachedPipelineSpec, PipelineCache,
    PipelineCacheKeyInput, PipelineKey, PipelineKind, PipelineOut, PreEmittedShader, PreLowerHit,
    UniformOut,
};
pub use instance::{Callable, InstanceKey};
pub use lift::{LiftTable, LiftedFile, LiftedLiteral, candidates};

use std::collections::{HashMap, VecDeque};
use std::sync::Arc;
use wrela_diag::{Diagnostic, Span};
use wrela_ir as ir;
use wrela_sema::Checked;
use wrela_sema::builtins::BuiltinFn;
use wrela_sema::defs::{Entry, Lang, TraitRef};
use wrela_sema::program::Program;
use wrela_sema::ty::{FnId, TyId, TyKind};

/// The program, lowered: the CPU module and one module per GPU pipeline.
#[derive(Debug)]
pub struct Lowered {
    pub cpu: ir::Module,
    pub pipelines: Vec<PipelineOut>,
    /// The functions the CPU module instantiates, each with its type arguments (its owner's,
    /// then its own): for tools (`wrela query`). A pipeline's are its own.
    pub instances: Vec<(FnId, Vec<TyId>)>,
    /// A counting build's ([`BuildData::tally`]): the manifest says how many words its flag's
    /// buffer holds.
    pub tally: bool,
}

/// What to lower.
pub struct Roots {
    /// Functions exported from the CPU module: the entry module's `pub fn`s.
    pub exports: Vec<FnId>,
    /// Functions to check on the GPU even if nothing dispatches them, so their effects are
    /// checked where they're defined: non-generic entry points, and `@gpu` functions, each
    /// with the type arguments to check it with (a generic one's are [`stand_ins`]).
    pub gpu_checks: Vec<(FnId, Vec<TyId>)>,
    /// Functions lowered for the CPU though nothing exports them: for tests, so code that
    /// nothing calls still goes through lowering and the back ends.
    pub also: Vec<FnId>,
    /// Frame tests (§13), each exported as `test.<index>`, with the program's state when it
    /// takes it: a name no wrela function has.
    pub tests: Vec<FnId>,
    /// Tool tests (§13.2): each exported as [`TOOL_TEST`] with `.<index>`, a tool's entry that
    /// runs it. A tool build with them exports neither the program's own `tool` nor anything
    /// else.
    pub tool_tests: Vec<FnId>,
}

/// The export, `tool_test.<index>`, that runs tool test `index` (§13.2): as `tool`, it returns
/// the exit status, 0 once the test has ended.
pub const TOOL_TEST: &str = "tool_test";

impl Roots {
    /// The default roots: the entry module's public functions; every non-generic entry point
    /// and every `@gpu` function in the package.
    pub fn of(checked: &Checked) -> Roots {
        let p = &checked.program;
        let mut exports = Vec::new();
        let mut gpu_checks = Vec::new();
        for (i, f) in p.fns.iter().enumerate() {
            let id = FnId(i as u32);
            if p.is_std(f.module) || !checked.mir.contains_key(&id) {
                continue;
            }
            let generic = !p.fn_all_generics(id).is_empty();
            // A generic one too: it's reported (the host can't choose its types). Not a job,
            // which the program starts and resumes (§16.3).
            if Some(f.module) == p.main
                && f.public
                && f.owner == wrela_sema::defs::FnOwner::Free
                && f.attrs.entry.is_none()
                && f.attrs.job.is_none()
            {
                exports.push(id);
            }
            if f.attrs.entry.is_some() && !generic {
                gpu_checks.push((id, Vec::new()));
            } else if f.attrs.gpu.is_some()
                && let Some(substs) = stand_ins(p, id)
            {
                gpu_checks.push((id, substs));
            }
        }
        Roots { exports, gpu_checks, also: Vec::new(), tests: Vec::new(), tool_tests: Vec::new() }
    }

    /// [`Roots::of`], and every other function of the package that can be lowered on its own:
    /// one that isn't generic, isn't GPU code, and takes no closure or function (lowered for
    /// the one each call passes).
    pub fn every_fn(checked: &Checked) -> Roots {
        let p = &checked.program;
        let mut roots = Roots::of(checked);
        for (i, f) in p.fns.iter().enumerate() {
            let id = FnId(i as u32);
            if !p.is_std(f.module)
                && checked.mir.contains_key(&id)
                && !matches!(f.owner, wrela_sema::defs::FnOwner::Const(_))
                && p.fn_all_generics(id).is_empty()
                && f.attrs.entry.is_none()
                && f.attrs.gpu.is_none()
                && !f.attrs.intrinsic
                && !f.params.iter().any(|ps| wrela_sema::mir::is_callable(&p.types, ps.ty))
                && !roots.exports.contains(&id)
            {
                roots.also.push(id);
            }
        }
        roots
    }
}

/// Type arguments to check a `@gpu` function with: for each generic parameter, a type GPU code
/// can hold that has the parameter's bounds. `f32` has every structural trait (`Copy`, `Clone`,
/// `GpuData`); a parameter bounded by a declared trait (a trait method's `Self`, say) takes
/// the first type the program implements it for. `None` when some parameter has none: then no
/// GPU code can call the function either.
fn stand_ins(p: &Program, f: FnId) -> Option<Vec<TyId>> {
    let mut out = Vec::new();
    for g in p.fn_all_generics(f) {
        let bounds = wrela_sema::resolve::param_bounds_closure(p, g);
        if bounds.iter().any(|b| b.args.iter().any(|&a| p.types.has_params(a))) {
            return None;
        }
        let structural = |b: &&TraitRef| p.trait_(b.trait_).lang.is_some_and(Lang::is_structural);
        let candidates: Vec<TyId> = match bounds.iter().find(|b| !structural(b)) {
            None => vec![p.types.f32],
            Some(b) => p
                .impls_of(b.trait_)
                .iter()
                .map(|&i| p.impl_(i))
                .filter(|imp| imp.generics.is_empty())
                .map(|imp| imp.self_ty)
                .collect(),
        };
        let fits = |t: TyId| {
            on_gpu(p, t) && bounds.iter().all(|b| wrela_sema::traits::implements(p, t, b))
        };
        out.push(candidates.into_iter().find(|&t| fits(t))?);
    }
    Some(out)
}

/// Whether GPU code can hold a value of type `t`: no CPU-only scalars, runs or functions.
fn on_gpu(p: &Program, t: TyId) -> bool {
    on_gpu_in(p, t, &mut HashMap::new())
}

/// [`on_gpu`], each part a type shares decided once (`known`).
fn on_gpu_in(p: &Program, t: TyId, known: &mut HashMap<TyId, bool>) -> bool {
    if let Some(&k) = known.get(&t) {
        return k;
    }
    let ok = match p.types.kind(t) {
        TyKind::Bool | TyKind::Mat(..) => true,
        TyKind::Vec(e, _) => e.on_gpu(),
        TyKind::Int(i) => i.on_gpu(),
        TyKind::Float(f) => *f == wrela_sema::ty::FloatTy::F32,
        TyKind::Array(e, n) => *n > 0 && on_gpu_in(p, *e, known),
        TyKind::Tuple(ts) => ts.iter().all(|&e| on_gpu_in(p, e, known)),
        TyKind::Adt(a, args) => {
            // A struct's fields, or each variant's; an enum without variants has no values.
            let variants = p.field_lists(*a);
            !variants.is_empty()
                && variants
                    .into_iter()
                    .all(|v| p.fields_of(*a, args, v).into_iter().all(|ft| on_gpu_in(p, ft, known)))
        }
        _ => false,
    };
    known.insert(t, ok);
    ok
}

/// std's thread entries (`@thread_entry`) the program uses: each one whose module the program
/// uses, by any of the module's other functions (std's `std::par` for the helpers' `worker`,
/// `std::audio` for `audio`, `std::tick` for `tick`). Each is lowered and exported as `__` and
/// its name (wrela_abi `memory`'s threads). A `@tool` entry is a tool build's alone, and there
/// takes the place of its module's others (`std::par`'s `tool_worker`, the tool's helpers').
pub(crate) fn thread_entries(cx: &mut Cx, cpu: &mut ModuleBuilder) {
    use wrela_sema::defs::Role;
    let p = &cx.checked.program;
    let tool_entry = |f: FnId| p.func(f).attrs.role.is_some_and(|(r, _)| r == Role::Tool);
    let all: Vec<FnId> = (0..p.fns.len() as u32)
        .map(FnId)
        .filter(|f| p.func(*f).attrs.thread_entry.is_some() && cx.checked.mir.contains_key(f))
        .collect();
    let tool = cx.data.role == Role::Tool;
    let entries: Vec<(FnId, String, wrela_sema::ty::ModuleId)> = all
        .iter()
        .copied()
        .filter(|&f| {
            if tool_entry(f) {
                return tool;
            }
            let module = p.func(f).module;
            !(tool && all.iter().any(|&g| tool_entry(g) && p.func(g).module == module))
        })
        .map(|f| (f, p.func(f).name.clone(), p.func(f).module))
        .collect();
    let mut done = Vec::new();
    loop {
        let mut added = false;
        for (e, name, module) in &entries {
            if done.contains(e) {
                continue;
            }
            let p = &cx.checked.program;
            let used = cpu
                .instances
                .keys()
                .filter_map(InstanceKey::source_fn)
                .any(|f| f != *e && p.func(f).module == *module);
            if !used {
                continue;
            }
            let def = p.func(*e);
            let u32s = def.params.iter().all(|ps| ps.ty == p.types.u32);
            if def.params.is_empty() || !u32s || !p.types.is_unit(def.ret) {
                cx.err(Diagnostic::internal(format!(
                    "the thread entry `{name}` must take `u32`s (the thread's number first) and return nothing"
                )));
            }
            let id = cx.instance(cpu, InstanceKey::plain(*e, Vec::new()), None);
            cpu.m.thread_entries.push((name.clone(), id));
            done.push(*e);
            added = true;
        }
        if !added {
            break;
        }
        cx.drain(cpu);
    }
}

/// What a debug build's NaN check panics with (§11).
pub(crate) const NAN_MESSAGE: &str = "debug build: a float operation created a NaN";

/// A debug build's NaN checks: `NAN_MESSAGE`, and with `WRELA_NAN_WHERE` set, a text for each
/// function naming it (`ir::Module::nan_where`), for the compiler's own debugging of derived
/// code, whose operations carry no span of their own.
pub(crate) fn nan_messages(cx: &mut Cx, mb: &mut ModuleBuilder) {
    mb.m.nan_message = Some(cx.text_data(mb, NAN_MESSAGE));
    if std::env::var_os("WRELA_NAN_WHERE").is_some() {
        let names: Vec<String> = mb.m.functions.iter().map(|f| f.name.clone()).collect();
        mb.m.nan_where =
            names.iter().map(|n| cx.text_data(mb, &format!("{NAN_MESSAGE} in `{n}`"))).collect();
        // `WRELA_NAN_FN=<name>`: that function's each float operation named, by its value.
        if let Ok(want) = std::env::var("WRELA_NAN_FN") {
            let mut found: Vec<(u32, u32, String)> = Vec::new();
            for (fi, f) in mb.m.functions.iter().enumerate() {
                if f.name != want {
                    continue;
                }
                ir::visit::walk(&f.body, &mut |st| {
                    if let ir::Stmt::Let(v, e) = st
                        && matches!(e, ir::Expr::Binary(..) | ir::Expr::Builtin(..))
                    {
                        found.push((
                            fi as u32,
                            v.0,
                            format!("{NAN_MESSAGE} in `{want}` at v{}: {e:?}", v.0),
                        ));
                    }
                });
            }
            mb.m.nan_values =
                found.into_iter().map(|(fi, v, t)| (fi, v, cx.text_data(mb, &t))).collect();
        }
        // And `WRELA_NAN_WHERE=<file>` writes the module there, to read the named function in.
        if let Some(path) = std::env::var_os("WRELA_NAN_WHERE").filter(|p| p.len() > 1) {
            let _ = std::fs::write(path, ir::print::print(&mb.m));
        }
    }
}

/// What a command too large for the host's command buffer panics with: std writes buffers and
/// textures in pieces, and refuses a request over it by name, so this is the backstop.
pub(crate) const COMMAND_MESSAGE: &str =
    "a GPU or IO command larger than the host's command buffer (1 MiB): send its bytes in pieces";

/// Shared state while lowering every module of one program.
pub(crate) struct Cx<'a> {
    pub checked: &'a Checked,
    /// The values of the constants the build has computed, and the files `embed` reads.
    pub data: &'a BuildData,
    /// Whether a failure is explained: a failed `assert` shows its operands' values. In a
    /// debug build, and in the modules that compute constants and run tests (§13).
    pub explain: bool,
    /// Computed constants whose values were needed but aren't in `values` yet.
    pub missing: std::collections::BTreeSet<wrela_sema::ty::ConstId>,
    /// The `GpuData` structs whose padding is checked (W0007), once each.
    pub padded: std::collections::HashSet<wrela_sema::ty::AdtId>,
    /// Whether GPU modules will be emitted; only then are they flattened and instrumented.
    pub emit: bool,
    pub diags: Vec<Diagnostic>,
    /// Pipelines discovered by CPU code, deduplicated, in discovery order, with their
    /// interfaces.
    pub pipelines: Vec<(gpu::PipelineKey, Arc<gpu::Interface>)>,
    /// Where CPU code dispatches or draws each of `pipelines`.
    pub pipeline_sites: Vec<Vec<Span>>,
    /// What each render pipeline of `pipelines` is drawn into, first drawn first (the
    /// manifest's `targets`): from the draws left in the optimized CPU code, once it's emitted.
    pub pipeline_targets: Vec<Vec<ir::RenderTarget>>,
    /// Draws left as written whose lanes may do more than their fuel (`gpu::fuel`): where each
    /// is recorded, its name, and its bound. Named together, a warning a place (W0016).
    pub uncounted: Vec<(Span, String, u64)>,
    /// A lifted build's literals (§23): only the program's own modules read them, never the
    /// modules that compute constants or run tests.
    pub lift: Option<&'a LiftTable>,
    /// Whether the pipeline being lowered moves its same work onto the CPU (`ir::hoist`): not a
    /// stand-in's pair, whose commands both must bind alike.
    pub hoist: bool,
    /// `std::derive::work`'s count of each callable it was asked of (`None`: it can't be GPU
    /// code), once a build.
    pub works: HashMap<(InstanceKey, bool), Option<u32>>,
    /// Optional persistent cache for GPU pipelines and `std::derive::work` counts.
    pub pipeline_cache: Option<&'a dyn gpu::PipelineCache>,
}

/// One target module being built: the CPU module by default.
#[derive(Default)]
pub(crate) struct ModuleBuilder {
    pub m: ir::Module,
    pub instances: HashMap<InstanceKey, ir::FuncId>,
    pub queue: VecDeque<(InstanceKey, ir::FuncId)>,
    pub type_cache: HashMap<TyId, Option<ir::TypeId>>,
    /// A GPU module: what it's for, to check effects with context.
    pub gpu: Option<gpu::GpuCx>,
    /// The first caller of each instance, for call chains in diagnostics.
    pub callers: HashMap<ir::FuncId, (ir::FuncId, Span)>,
    /// Each instance's source name (`Sphere::distance`, `main`'s closure), for diagnostics.
    pub source_names: HashMap<ir::FuncId, String>,
    /// How many instantiations each instance is from a root (an export or entry point),
    /// counting only those that specialize a function ([`InstanceKey::specializes`]).
    pub depth: HashMap<ir::FuncId, u32>,
    /// Whether the instantiation limit has been reported in this module.
    pub too_deep: bool,
    /// Every call between instances, for finding recursion on the GPU.
    pub edges: Vec<(ir::FuncId, ir::FuncId, Span)>,
    /// Derived functions built in this module.
    pub derived: ir::derive::DeriveCache,
    /// Where each derivative (`dpdx`, `dpdy`, `fwidth`) is in the source, by the value it
    /// defines, for E0608.
    pub derivatives: HashMap<(ir::FuncId, ir::ValueId), Span>,
    /// The constant data holding each table (CPU only).
    pub data: HashMap<wrela_sema::ty::ConstId, Option<ir::DataId>>,
    /// Derived instances waiting for what they derive from to be lowered.
    pub deriving: Vec<derive::Pending>,
    /// Build-time Tape ISA v3 programs awaiting module-wide SHA-256 subtape deduplication.
    pub tape_v3_pool: ir::derive::tape_v3::TapeV3Pool,
    /// The constant data holding each text (CPU only).
    pub texts: HashMap<String, ir::DataId>,
    /// A lifted build's table of literals, and what keeps its GPU copy (CPU only).
    pub lift: Option<lift::CpuTable>,
    /// Each job's value, as laid out (§16.3), by the job and its generics.
    pub jobs: HashMap<(FnId, Vec<TyId>), job::JobLayout>,
    /// The files `embed` read into this module's data, by path, in the order first read.
    pub embeds: Vec<std::sync::Arc<str>>,
}

impl ModuleBuilder {
    /// A GPU module, for `g`.
    pub fn gpu(g: gpu::GpuCx) -> ModuleBuilder {
        ModuleBuilder { gpu: Some(g), ..ModuleBuilder::default() }
    }

    pub fn target(&self) -> ir::Target {
        if self.gpu.is_some() { ir::Target::Gpu } else { ir::Target::Cpu }
    }

    /// What a derived interpretation widens for here: a strict pipeline's module computes as
    /// the CPU does, its subnormals flushed (`ir::Target::Strict`).
    pub fn derive_target(&self) -> ir::Target {
        match &self.gpu {
            Some(_) if self.m.strict => ir::Target::Strict,
            Some(_) => ir::Target::Gpu,
            None => ir::Target::Cpu,
        }
    }

    /// The functions this module instantiates, each with its type arguments, in order.
    pub fn fn_instances(&self) -> Vec<(FnId, Vec<TyId>)> {
        let mut out: Vec<(FnId, Vec<TyId>)> = self
            .instances
            .keys()
            .filter_map(|k| match k {
                InstanceKey::Fn { func, substs, .. } => Some((*func, substs.clone())),
                _ => None,
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// How diagnostics name an instance: its source name, else its IR name.
    pub fn display_name(&self, id: ir::FuncId) -> String {
        match self.source_names.get(&id) {
            Some(name) => name.clone(),
            None => self.m.functions[id.index()].name.clone(),
        }
    }
}

/// Lowers a checked program (with no errors) to IR. With `emit`, its modules are ready for
/// the back ends; without, lowering only checks (the GPU modules aren't flattened, which only
/// the WGSL back end needs and which finds nothing wrong with a program).
pub fn lower(
    checked: &Checked,
    roots: &Roots,
    data: &BuildData,
    emit: bool,
) -> (Lowered, Vec<Diagnostic>) {
    lower_in(checked, roots, data, emit, emit, None)
}

/// [`lower`], with an optional persistent pipeline cache that skips GPU optimization and shader
/// emission for pipelines whose pre-optimization IR and build flags match a cached entry.
pub fn lower_with_cache(
    checked: &Checked,
    roots: &Roots,
    data: &BuildData,
    emit: bool,
    cache: Option<&dyn PipelineCache>,
) -> (Lowered, Vec<Diagnostic>) {
    lower_in(checked, roots, data, emit, emit, cache)
}

/// Lowers a program for the CPU host's frame and tick tests. GPU code is still checked, and
/// its pipeline interfaces describe the commands the host checks, but its modules need no
/// optimization or GPU memory layout: no shader runs on that host. CPU code is emitted as in
/// a full build, including its debug checks.
pub fn lower_for_cpu(
    checked: &Checked,
    roots: &Roots,
    data: &BuildData,
) -> (Lowered, Vec<Diagnostic>) {
    lower_in(checked, roots, data, true, false, None)
}

fn lower_in(
    checked: &Checked,
    roots: &Roots,
    data: &BuildData,
    emit: bool,
    emit_gpu: bool,
    cache: Option<&dyn PipelineCache>,
) -> (Lowered, Vec<Diagnostic>) {
    let mut cx = Cx::new(checked, data, emit_gpu);
    cx.pipeline_cache = cache.filter(|_| std::env::var_os("WRELA_DUMP_IR").is_none());
    cx.lift = data.lift.as_ref().filter(|t| !t.literals.is_empty());
    let mut cpu = ModuleBuilder::default();
    let time_lower = std::env::var("WRELA_TIME").as_deref() == Ok("pipelines");
    let t_lower_start = std::time::Instant::now();
    let cpu_phase_key = (emit && !data.debug && data.lift.is_none())
        .then(|| cx.pipeline_cache.and_then(|c| c.cpu_phase_key(checked, roots, data)))
        .flatten();
    let t_cpu_drain;
    let mut t_inline = std::time::Duration::ZERO;
    let mut t_verify_cpu = std::time::Duration::ZERO;
    if let (Some(c), Some(ref key)) = (cx.pipeline_cache, cpu_phase_key)
        && let Some(phase) = c.get_cpu_phase(key)
    {
        cpu.m = phase.cpu;
        cx.diags.extend(phase.diags);
        for spec in phase.pipelines {
            let mut tys = spec.substs.restore(&checked.program.types);
            let pkey = match spec.kind {
                CachedPipelineKeyKind::Compute { kernel, over, origin, consts } => {
                    PipelineKey::Compute { kernel, substs: tys, over, origin, consts }
                }
                CachedPipelineKeyKind::Render { vertex, fragment, state, consts } => {
                    let frag_substs = tys.split_off(spec.split_at);
                    PipelineKey::Render {
                        vertex: (vertex, tys),
                        fragment: (fragment, frag_substs),
                        state,
                        consts,
                    }
                }
            };
            let iface = std::sync::Arc::new(gpu::interface(&mut cx, &pkey));
            cx.pipelines.push((pkey, iface));
            cx.pipeline_sites.push(spec.sites);
            cx.pipeline_targets.push(spec.targets);
        }
        t_cpu_drain = t_lower_start.elapsed();
    } else {
        cx.make_table(&mut cpu);
        let role = data.role;
        let mut has_entry = false;
        // What else the host runs (`mark_relaxable` keeps it strict).
        let mut also = Vec::new();
        for &f in &roots.also {
            // A job's body is lowered as its `resume` (§16.3).
            let key = if checked.program.func(f).attrs.job.is_some() {
                InstanceKey::JobResume { func: f, substs: Vec::new() }
            } else {
                InstanceKey::plain(f, Vec::new())
            };
            also.push(cx.instance(&mut cpu, key, None));
        }
        // The program's state (§15): what `init` returns (a server's `serve_init`), which the
        // other exports take first. A tool has none: `tool` runs the whole tool (§15.5).
        let state = state_type(checked, data.role);
        if let Some((init, s)) = state {
            let span = checked.program.func(init).sig_span;
            if let Some(t) = cx.lower_ty(&mut cpu, s, span) {
                let value = eval::zero(&cpu.m.types, t);
                cpu.m.state = Some(cpu.m.add_data(ir::Data { name: "state".into(), ty: t, value }));
            }
        }
        // A tool build for tool tests has their entries alone (§13.2).
        let exports: &[FnId] = if roots.tool_tests.is_empty() { &roots.exports } else { &[] };
        tool_test_entries(&mut cx, &mut cpu, &roots.tool_tests);
        for &f in exports {
            // A `@testing` export is a test build's only (§9).
            if checked.program.func(f).attrs.testing.is_some() && !data.testing {
                continue;
            }
            // A server build exports `serve_init` and `serve` alone, a tool build `tool`; a client
            // build every other export (§15.3).
            let def = checked.program.func(f);
            let name = &def.name;
            if export_role(name) != role {
                continue;
            }
            if let Some((only, _)) = def.attrs.role
                && only != data.role
            {
                cx.err(
                    Diagnostic::new(
                        wrela_diag::codes::E0708,
                        def.name_span,
                        format!(
                            "`{name}` runs only in a {} build, and this is the {} build's code",
                            only.name(),
                            data.role.name()
                        ),
                    )
                    .with_note("each build's exports are entry points for that role (§15.3)")
                    .with_help(format!(
                        "remove the export from this build, or mark it for the {} build",
                        data.role.name()
                    )),
                );
            }
            if !checked.program.fn_all_generics(f).is_empty() {
                // Reported; it has no types to be lowered with.
                cx.check_export(f, state.map(|s| s.1));
                continue;
            }
            let key = InstanceKey::plain(f, Vec::new());
            let id = cx.instance(&mut cpu, key, None);
            has_entry |= name == entry_export(role);
            if cx.check_export(f, state.map(|s| s.1)) {
                let id = enum_wrapper(&cx, &mut cpu, f, id);
                let id = match (cpu.m.state, state) {
                    (Some(d), Some((init, _))) if f == init => state_wrapper(&mut cpu, id, d, true),
                    (Some(d), Some((_, s))) if def.params.first().is_some_and(|p| p.ty == s) => {
                        state_wrapper(&mut cpu, id, d, false)
                    }
                    _ => id,
                };
                cpu.m.exports.push((name.clone(), id));
            }
        }
        for (i, &f) in roots.tests.iter().enumerate() {
            let id = cx.instance(&mut cpu, InstanceKey::plain(f, Vec::new()), None);
            let id = match (cpu.m.state, checked.program.func(f).params.is_empty()) {
                (Some(d), false) => state_wrapper(&mut cpu, id, d, false),
                _ => id,
            };
            cpu.m.exports.push((format!("test.{i}"), id));
        }
        if !has_entry && role == wrela_sema::defs::Role::Client {
            cx.no_frame();
        }
        cx.drain(&mut cpu);
        rewrite_cpu_math(&mut cx, &mut cpu);
        cx.drain(&mut cpu);
        check_deterministic(&mut cx, &cpu);
        if data.relaxed_simd {
            mark_relaxable(&cx, &mut cpu, role, also);
        }
        thread_entries(&mut cx, &mut cpu);
        mark_counted(&mut cx, &mut cpu);
        if data.debug {
            // Checked where floats are computed, by the back end.
            nan_messages(&mut cx, &mut cpu);
        }
        cpu.m.command_message = Some(cx.text_data(&mut cpu, COMMAND_MESSAGE));
        t_cpu_drain = t_lower_start.elapsed();
        let t_inline_start = std::time::Instant::now();
        let mut cpu_verified_from_cache = false;
        // Inlining finds no mistakes in the program, only makes its code faster, so a check (no
        // code emitted) skips it.
        if emit && !wrela_diag::has_errors(&cx.diags) {
            let res = match cache {
                Some(c) => c.inline_cpu(&mut cpu.m),
                None => ir::opt::inline_cpu(&mut cpu.m).map(|()| false),
            };
            match res {
                Ok(from_cache) => cpu_verified_from_cache = from_cache,
                Err(e) => cx.err(Diagnostic::internal(format!("inlining the CPU module: {e}"))),
            }
        }
        t_inline = t_inline_start.elapsed();
        // For the compiler's own debugging: `WRELA_DUMP_IR=cpu` prints the CPU module (`gpu`, each
        // pipeline's: `gpu::verify`); set to anything else, it's printed when it's malformed.
        let dump = std::env::var("WRELA_DUMP_IR").ok();
        if dump.as_deref() == Some("cpu") {
            eprintln!("{}", ir::print::print(&cpu.m));
        }
        let t_verify_start = std::time::Instant::now();
        if !cpu_verified_from_cache
            && !wrela_diag::has_errors(&cx.diags)
            && let Err(e) = ir::verify(&cpu.m)
        {
            if dump.is_some_and(|d| d != "cpu") {
                eprintln!("{}", ir::print::print(&cpu.m));
            }
            cx.err(Diagnostic::internal(format!("the CPU module's IR is malformed: {e}")));
        }
        // A pipeline no command left in the CPU code records isn't built: behind a constant branch
        // (`if test_build()`), it's out of the build with the code that recorded it.
        if emit && !wrela_diag::has_errors(&cx.diags) {
            recorded_pipelines_only(&mut cx, &mut cpu.m);
        }
        t_verify_cpu = t_verify_start.elapsed();
        if let (Some(c), Some(key)) = (cx.pipeline_cache, cpu_phase_key)
            && !wrela_diag::has_errors(&cx.diags)
        {
            let mut specs = Vec::with_capacity(cx.pipelines.len());
            let mut all_ok = true;
            for (idx, (pkey, _)) in cx.pipelines.iter().enumerate() {
                let (kind, raw_tys, split_at) = match pkey {
                    PipelineKey::Compute { kernel, substs, over, origin, consts } => (
                        CachedPipelineKeyKind::Compute {
                            kernel: *kernel,
                            over: *over,
                            origin: *origin,
                            consts: consts.clone(),
                        },
                        substs.clone(),
                        0,
                    ),
                    PipelineKey::Render { vertex, fragment, state, consts } => {
                        let mut all_tys = vertex.1.clone();
                        let split_at = all_tys.len();
                        all_tys.extend_from_slice(&fragment.1);
                        (
                            CachedPipelineKeyKind::Render {
                                vertex: vertex.0,
                                fragment: fragment.0,
                                state: *state,
                                consts: consts.clone(),
                            },
                            all_tys,
                            split_at,
                        )
                    }
                };
                if let Some(substs) =
                    wrela_sema::OwnedTyTable::capture(&checked.program.types, &raw_tys)
                {
                    specs.push(CachedPipelineSpec {
                        kind,
                        substs,
                        split_at,
                        sites: cx.pipeline_sites[idx].clone(),
                        targets: cx.pipeline_targets[idx].clone(),
                    });
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                c.put_cpu_phase(
                    key,
                    CachedCpuPhase {
                        cpu: cpu.m.clone(),
                        diags: cx.diags.clone(),
                        pipelines: specs,
                    },
                );
            }
        }
    }
    // Pipelines: those CPU code records and their stand-ins, then the standalone GPU checks.
    let t_pipes_start = std::time::Instant::now();
    let standins = gpu::add_standins(&mut cx);
    // Move any pipelines referenced ONLY by `KernelWork` (never dispatched, drawn, or a stand-in)
    // to the tail of `cx.pipelines` so truncating them after computing their `work` bound never
    // shifts the indices (or 1-based tally/debug codes) of real runtime pipelines.
    let real_pipelines = if emit && !wrela_diag::has_errors(&cx.diags) {
        partition_work_only_pipelines(&mut cx, &mut cpu.m, &standins)
    } else {
        cx.pipelines.len()
    };
    let mut pipelines = lower_pipelines_parallel(&mut cx, &standins, cache);
    gpu::name_uncounted(&mut cx);
    if emit && !wrela_diag::has_errors(&cx.diags) {
        known_dispatches_within_the_line(&mut cx, &cpu.m, &pipelines);
    }
    if pipelines.len() == cx.pipelines.len() {
        for &(i, j) in &standins {
            gpu::match_standin(&mut cx, &mut pipelines, i as usize, j as usize);
        }
    }
    let t_pipes = t_pipes_start.elapsed();
    let t_hoist_start = std::time::Instant::now();
    // What a pipeline moved onto the CPU (`ir::hoist`), computed where its commands are
    // recorded; then std's math for it, as for the rest of the CPU code.
    if emit && !wrela_diag::has_errors(&cx.diags) && pipelines.iter().any(|p| !p.hoisted.is_empty())
    {
        let hoist_key = cache.and_then(|c| c.hoist_cpu_key(&cpu.m, &pipelines));
        if let (Some(c), Some(ref key)) = (cache, hoist_key)
            && let Some(cached_cpu) = c.get_hoisted_cpu(key)
        {
            cpu.m = cached_cpu;
        } else {
            let mut touched = gpu::record_hoisted_all(&mut cx, &mut cpu.m, &pipelines);
            // Inlining renumbered the module's functions, so the instances it knew are stale:
            // std's math for this code is instantiated afresh, and the map put back for what
            // reads it. Only the functions touched by hoisting (plus newly instantiated math
            // helpers) need math rewriting and vector scalarization.
            if !touched.is_empty() {
                let known = std::mem::take(&mut cpu.instances);
                let mut next_new = cpu.m.functions.len();
                rewrite_cpu_math_in(&mut cx, &mut cpu, &touched);
                loop {
                    cx.drain(&mut cpu);
                    if cpu.m.functions.len() == next_new {
                        break;
                    }
                    let added: Vec<usize> = (next_new..cpu.m.functions.len()).collect();
                    next_new = cpu.m.functions.len();
                    rewrite_cpu_math_in(&mut cx, &mut cpu, &added);
                    touched.extend(added);
                }
                ir::scalarize::scalarize_vectors_in(&mut cpu.m, &touched);
                cpu.instances = known;
            }
            if let Err(e) = ir::verify(&cpu.m) {
                cx.err(Diagnostic::internal(format!("the CPU module's IR is malformed: {e}")));
            } else if let (Some(c), Some(key)) = (cache, hoist_key)
                && !wrela_diag::has_errors(&cx.diags)
            {
                c.put_hoisted_cpu(key, &cpu.m);
            }
        }
    }
    if emit && !wrela_diag::has_errors(&cx.diags) && real_pipelines < pipelines.len() {
        inline_and_drop_work_only(&mut cpu.m, &mut pipelines, real_pipelines);
    }
    let t_hoist = t_hoist_start.elapsed();
    let t_checks_start = std::time::Instant::now();
    for (f, substs) in &roots.gpu_checks {
        let already = cx.pipelines.iter().any(|(k, _)| k.mentions(*f));
        if already {
            continue;
        }
        let entry = cx.entry_of(*f);
        let before = cx.diags.len();
        gpu::check_standalone(&mut cx, *f, entry, substs);
        if !substs.is_empty() {
            // With stand-in types, only what the function's own code does is its error.
            let own = checked.program.func(*f).span;
            let found = cx.diags.split_off(before);
            let inside = |s: Span| s.file == own.file && s.start >= own.start && s.end <= own.end;
            cx.diags.extend(found.into_iter().filter(|d| d.span().is_some_and(inside)));
        }
    }
    let t_checks = t_checks_start.elapsed();
    if time_lower {
        eprintln!(
            "lower_in: cpu_drain {:.0} ms, inline_cpu {:.0} ms, verify_cpu {:.0} ms, pipelines {:.0} ms, hoist {:.0} ms, gpu_checks {:.0} ms",
            t_cpu_drain.as_secs_f64() * 1e3,
            t_inline.as_secs_f64() * 1e3,
            t_verify_cpu.as_secs_f64() * 1e3,
            t_pipes.as_secs_f64() * 1e3,
            t_hoist.as_secs_f64() * 1e3,
            t_checks.as_secs_f64() * 1e3,
        );
    }
    let instances = cpu.fn_instances();
    let lowered = Lowered { cpu: cpu.m, pipelines, instances, tally: data.tally };
    let mut diags = cx.diags;
    wrela_diag::sort_and_dedup(&mut diags);
    (lowered, diags)
}

/// Runs `f` over every item of `items` in parallel across up to `threads` worker threads (with
/// 64 MiB stacks), returning results in the original order.
fn par_map<T: Send, R: Send>(items: Vec<T>, threads: usize, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let n = items.len();
    let threads = threads.max(1).min(n.max(1));
    if threads <= 1 || n <= 1 {
        return items.into_iter().map(f).collect();
    }
    let mut inputs: Vec<Option<T>> = items.into_iter().map(Some).collect();
    let queue = Mutex::new(&mut inputs);
    let next = AtomicUsize::new(0);
    let mut outputs: Vec<Option<R>> = (0..n).map(|_| None).collect();
    let results = Mutex::new(&mut outputs);
    std::thread::scope(|s| {
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            let worker = std::thread::Builder::new()
                .name("wrela-pipe".into())
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= n {
                            break;
                        }
                        let item = queue.lock().unwrap_or_else(|p| p.into_inner())[k]
                            .take()
                            .expect("item taken once");
                        let r = f(item);
                        results.lock().unwrap_or_else(|p| p.into_inner())[k] = Some(r);
                    }
                })
                .expect("can't start pipeline worker thread");
            workers.push(worker);
        }
        for w in workers {
            w.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        }
    });
    outputs.into_iter().map(|r| r.expect("every item ran")).collect()
}

/// Lowers each recorded pipeline and its stand-ins across cores in five stages:
/// 1. Prepare MIR -> IR sequentially on `&Checked`.
/// 2. Parallel stage 1: verify, weight/work/budget, first GPU flatten and hoisting (all pipelines).
/// 3. Sequential `make_strict` on `@strict` pipelines (instantiates `std::math` calls only).
/// 4. Parallel stage 3: second GPU flatten on `@strict` pipelines (plus `same_work` on Vulkan).
/// 5. Sequential `strict_divisions` on Vulkan `@strict` pipelines, then parallel stage 5:
///    optional third flatten, GPU memory layout, verification, analysis and fuel/debug/tally.
fn lower_pipelines_parallel(
    cx: &mut Cx,
    standins: &[(u32, u32)],
    cache: Option<&dyn PipelineCache>,
) -> Vec<gpu::PipelineOut> {
    let n = cx.pipelines.len();
    if n == 0 {
        return Vec::new();
    }
    let time_pipelines = std::env::var("WRELA_TIME").as_deref() == Ok("pipelines");
    let threads = std::env::var("WRELA_BUILD_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |k| k.get()))
        .max(1);
    let active_cache = cache.filter(|_| std::env::var_os("WRELA_DUMP_IR").is_none());

    let mut done: Vec<Option<gpu::PipelineOut>> = vec![None; cx.pipelines.len()];
    let mut cache_hits = 0usize;
    let mut cache_misses = 0usize;
    let mut hit_uncounted: Vec<(usize, Vec<(Span, String, u64)>)> = Vec::new();
    let mut pre_keys: Vec<Option<[u8; 32]>> = vec![None; n];

    // Fast pre-lower RAM probe across all threads: unchanged pipelines skip `prepare_pipeline`
    // (MIR -> GPU IR lowering) completely!
    let pre_eligible = cx.emit && !cx.data.debug && !cx.data.few && cx.lift.is_none();
    let mut need_prep: Vec<usize> = Vec::new();
    if pre_eligible
        && let Some(c) = active_cache
        && let Some(env) = c.pre_lower_env(cx.checked, cx.data)
    {
        let checked = cx.checked;
        let data = cx.data;
        let probe_jobs: Vec<_> = (0..n)
            .map(|i| {
                let key = cx.pipelines[i].0.clone();
                let targets = cx.pipeline_targets[i].clone();
                let hoist = !standins.iter().any(|&(a, b)| a as usize == i || b as usize == i);
                (i, key, targets, hoist)
            })
            .collect();
        let pre_results = par_map(probe_jobs, threads, |(idx, key, targets, hoist)| {
            let pk = c.pre_lower_key(&env, checked, data, &key, &targets, hoist, idx as u32 + 1);
            let hit = pk.as_ref().and_then(|k| c.get_pre_lower(k));
            (idx, pk, hit)
        });
        for (idx, pk, hit) in pre_results {
            pre_keys[idx] = pk;
            if let Some(mut h) = hit {
                cache_hits += 1;
                h.out.key = cx.pipelines[idx].0.clone();
                h.out.sites = cx.pipeline_sites[idx].clone();
                h.out.targets = cx.pipeline_targets[idx].clone();
                h.out.instances.clear();
                done[idx] = Some(h.out);
                cx.diags.extend(h.diags);
                if !h.uncounted.is_empty() {
                    hit_uncounted.push((idx, h.uncounted));
                }
            } else {
                need_prep.push(idx);
            }
        }
    } else {
        need_prep.extend(0..n);
    }

    let div_by_std = divides_by_std(cx);
    // Stream misses in bounded batches so a full pipeline cache miss never holds all 114+
    // lowered GPU `ir::Module`s in RAM simultaneously (slashes peak HWM ~3x on low-RAM laptops
    // while keeping all worker threads saturated).
    let batch_size = std::env::var("WRELA_PIPELINE_BATCH")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| (threads * 3).clamp(12, 24));

    let mut t_prep = std::time::Duration::ZERO;
    let mut t_lookup = std::time::Duration::ZERO;
    let mut t_s1 = std::time::Duration::ZERO;
    let mut t_ms = std::time::Duration::ZERO;
    let mut t_s3 = std::time::Duration::ZERO;
    let mut t_sd = std::time::Duration::ZERO;
    let mut t_s5 = std::time::Duration::ZERO;
    let mut all_finished_meta: Vec<(usize, Vec<Diagnostic>, Vec<(Span, String, u64)>)> = Vec::new();

    for chunk in need_prep.chunks(batch_size) {
        let tb0 = std::time::Instant::now();
        let mut states: Vec<(usize, gpu::PipelineState)> = Vec::with_capacity(chunk.len());
        let mut prep_diags_by_idx: HashMap<usize, Vec<Diagnostic>> = HashMap::new();
        for &i in chunk {
            let (key, iface) = cx.pipelines[i].clone();
            let sites = cx.pipeline_sites[i].clone();
            let targets = cx.pipeline_targets[i].clone();
            cx.hoist = !standins.iter().any(|&(a, b)| a as usize == i || b as usize == i);
            let d_before = cx.diags.len();
            if let Some(st) = gpu::prepare_pipeline(cx, &key, iface, sites, targets, i as u32 + 1) {
                if cx.diags.len() > d_before {
                    prep_diags_by_idx.insert(i, cx.diags[d_before..].to_vec());
                }
                states.push((i, st));
            }
            cx.hoist = false;
        }
        t_prep += tb0.elapsed();

        let t_lookup_start = std::time::Instant::now();
        if let Some(c) = active_cache
            && !states.is_empty()
        {
            let probed = par_map(states, threads, |(idx, mut st)| {
                if gpu::cache_eligible(&st) {
                    let plain_key = if !st.tally {
                        let input = gpu::PipelineCacheKeyInput {
                            module: &st.mb.m,
                            kind: &st.kind,
                            uniform: &st.uniform,
                            bindings: &st.bindings,
                            target: st.target,
                            exact: st.exact,
                            hoist: st.hoist,
                            tally: false,
                            code: None,
                        };
                        c.key(&input)
                    } else {
                        None
                    };
                    if let Some(ref key) = plain_key
                        && let Some(cached) = c.get(key)
                    {
                        let (out, uncounted) = gpu::from_cached(st, cached);
                        return (idx, Ok((out, uncounted)));
                    }
                    let coded_input = gpu::PipelineCacheKeyInput {
                        module: &st.mb.m,
                        kind: &st.kind,
                        uniform: &st.uniform,
                        bindings: &st.bindings,
                        target: st.target,
                        exact: st.exact,
                        hoist: st.hoist,
                        tally: st.tally,
                        code: Some(st.code),
                    };
                    let coded_key = c.key(&coded_input);
                    if let Some(ref key) = coded_key
                        && let Some(cached) = c.get(key)
                    {
                        let (out, uncounted) = gpu::from_cached(st, cached);
                        return (idx, Ok((out, uncounted)));
                    }
                    st.cache_key = plain_key;
                    st.cache_key_coded = coded_key;
                }
                (idx, Err(st))
            });
            let mut misses = Vec::new();
            for (idx, res) in probed {
                match res {
                    Ok((out, uncounted)) => {
                        cache_hits += 1;
                        if let Some(pk) = pre_keys[idx] {
                            let diags = prep_diags_by_idx.get(&idx).cloned().unwrap_or_default();
                            if !wrela_diag::has_errors(&diags) {
                                c.put_pre_lower(
                                    pk,
                                    gpu::PreLowerHit {
                                        out: out.clone(),
                                        diags,
                                        uncounted: uncounted.clone(),
                                    },
                                );
                            }
                        }
                        done[idx] = Some(out);
                        if !uncounted.is_empty() {
                            hit_uncounted.push((idx, uncounted));
                        }
                    }
                    Err(st) => {
                        cache_misses += 1;
                        misses.push((idx, st));
                    }
                }
            }
            states = misses;
        }
        t_lookup += t_lookup_start.elapsed();

        if states.is_empty() {
            continue;
        }

        // Schedule largest pipelines first (LPT) so stragglers start at t=0; final results are
        // placed back at their original index `idx` so output order is completely unchanged.
        states.sort_by(|a, b| {
            let sz = |st: &gpu::PipelineState| -> usize {
                st.mb.m.functions.iter().map(|f| f.values.len() + f.body.len()).sum()
            };
            sz(&b.1).cmp(&sz(&a.1)).then(a.0.cmp(&b.0))
        });

        let t1 = std::time::Instant::now();
        let mut states = par_map(states, threads, |(idx, mut st)| {
            gpu::pipeline_stage1(&mut st);
            (idx, st)
        });
        t_s1 += t1.elapsed();

        let t2 = std::time::Instant::now();
        let mut any_strict = false;
        for (_, st) in &mut states {
            if st.emit && st.mb.m.strict && st.checked.is_ok() {
                any_strict = true;
                make_strict(cx, &mut st.mb);
            }
        }
        t_ms += t2.elapsed();

        let t3 = std::time::Instant::now();
        if any_strict {
            states = par_map(states, threads, |(idx, mut st)| {
                gpu::pipeline_stage3_strict(&mut st, div_by_std);
                (idx, st)
            });
        }
        t_s3 += t3.elapsed();

        let t4 = std::time::Instant::now();
        if any_strict && div_by_std {
            for (_, st) in &mut states {
                if st.emit && st.mb.m.strict && st.checked.is_ok() {
                    strict_divisions(cx, &mut st.mb);
                }
            }
        }
        t_sd += t4.elapsed();

        let t5 = std::time::Instant::now();
        let finished = par_map(states, threads, |(idx, st)| {
            let (out, diags, uncounted) = gpu::pipeline_stage5_finish(st, div_by_std, active_cache);
            (idx, out, diags, uncounted)
        });
        t_s5 += t5.elapsed();

        for (idx, mut out, diags, uncounted) in finished {
            if let Some(ref mut pout) = out
                && pout.pre_emitted.is_some()
            {
                // Drop full GPU IR functions immediately once the shader is pre-emitted, keeping
                // `module.types` only when hoisted recipes reference them.
                let keep_types = if !pout.hoisted.is_empty() {
                    std::mem::take(&mut pout.module.types)
                } else {
                    ir::Types::default()
                };
                let mut thin = ir::Module::default();
                thin.types = keep_types;
                thin.entry_points = std::mem::take(&mut pout.module.entry_points);
                thin.strict = pout.module.strict;
                thin.exact = pout.module.exact;
                pout.module = thin;
            }
            if let Some(c) = active_cache
                && let Some(pk) = pre_keys[idx]
                && let Some(ref pout) = out
                && !wrela_diag::has_errors(&diags)
            {
                let mut all_d = prep_diags_by_idx.get(&idx).cloned().unwrap_or_default();
                all_d.extend(diags.iter().cloned());
                if !wrela_diag::has_errors(&all_d) {
                    c.put_pre_lower(
                        pk,
                        gpu::PreLowerHit {
                            out: pout.clone(),
                            diags: all_d,
                            uncounted: uncounted.clone(),
                        },
                    );
                }
            }
            all_finished_meta.push((idx, diags, uncounted));
            done[idx] = out;
        }
    }

    all_finished_meta.sort_by_key(|(idx, _, _)| *idx);
    if time_pipelines {
        eprintln!(
            "pipelines ({} total, {} hits, {} misses, {} threads): prep {:.0} ms, lookup {:.0} ms, s1 {:.0} ms, make_strict {:.0} ms, s3 {:.0} ms, strict_div {:.0} ms, s5 {:.0} ms",
            cache_hits + all_finished_meta.len(),
            cache_hits,
            cache_misses,
            threads,
            t_prep.as_secs_f64() * 1e3,
            t_lookup.as_secs_f64() * 1e3,
            t_s1.as_secs_f64() * 1e3,
            t_ms.as_secs_f64() * 1e3,
            t_s3.as_secs_f64() * 1e3,
            t_sd.as_secs_f64() * 1e3,
            t_s5.as_secs_f64() * 1e3,
        );
    }

    for (_, uncounted) in hit_uncounted {
        cx.uncounted.extend(uncounted);
    }
    for (_, diags, uncounted) in all_finished_meta {
        for d in diags {
            if d.code == wrela_diag::codes::E0710
                && cx
                    .diags
                    .iter()
                    .any(|e| e.code == wrela_diag::codes::E0710 && e.span() == d.span())
            {
                continue;
            }
            cx.diags.push(d);
        }
        cx.uncounted.extend(uncounted);
    }
    done.into_iter().flatten().collect()
}

/// Drops the pipelines no dispatch, draw or `kernel_work` in `cpu` names, redirects `kernel_work`
/// queries whose compute kernel is already dispatched (with `over:`/`origin:`) to that dispatched
/// pipeline so no duplicate never-dispatched shader is compiled, and numbers the rest in order.
fn recorded_pipelines_only(cx: &mut Cx, cpu: &mut ir::Module) {
    let mut dispatched = vec![false; cx.pipelines.len()];
    let mut used = vec![false; cx.pipelines.len()];
    // Each render pipeline's targets, from the draws left: one a draw that's gone drew into
    // isn't made.
    let mut targets: Vec<Vec<ir::RenderTarget>> = vec![Vec::new(); cx.pipelines.len()];
    for f in &cpu.functions {
        ir::visit::walk(&f.body, &mut |s| match s.expr() {
            Some(ir::Expr::Host(ir::HostOp::Dispatch { pipeline, .. }, _)) => {
                dispatched[*pipeline as usize] = true;
                used[*pipeline as usize] = true;
            }
            Some(ir::Expr::Host(ir::HostOp::KernelWork { pipeline }, _)) => {
                used[*pipeline as usize] = true;
            }
            Some(ir::Expr::Host(ir::HostOp::Draw { pipeline, target, .. }, _)) => {
                dispatched[*pipeline as usize] = true;
                used[*pipeline as usize] = true;
                let ts = &mut targets[*pipeline as usize];
                if !ts.contains(target) {
                    ts.push(*target);
                }
            }
            _ => {}
        });
    }
    // Redirect any `KernelWork`-only compute pipeline to a matching dispatched compute pipeline
    // (same kernel, type arguments, and const arguments; only `over`/`origin` differs).
    let mut redirect: Vec<u32> = (0..cx.pipelines.len() as u32).collect();
    for i in 0..cx.pipelines.len() {
        if used[i] && !dispatched[i]
            && let PipelineKey::Compute { kernel, substs, consts, .. } = &cx.pipelines[i].0
            && let Some(j) = (0..cx.pipelines.len()).find(|&j| {
                dispatched[j]
                    && matches!(
                        &cx.pipelines[j].0,
                        PipelineKey::Compute { kernel: k2, substs: s2, consts: c2, .. }
                            if k2 == kernel && s2 == substs && c2 == consts
                    )
            })
        {
            redirect[i] = j as u32;
            used[i] = false;
        }
    }
    cx.pipeline_targets = targets;
    if used.iter().all(|&u| u) {
        return;
    }
    let mut renumber = vec![0u32; used.len()];
    let mut next = 0;
    for (i, &u) in used.iter().enumerate() {
        renumber[i] = next;
        next += u32::from(u);
    }
    for f in &mut cpu.functions {
        ir::visit::walk_mut(&mut f.body, &mut |s| {
            if let ir::Stmt::Let(_, e) | ir::Stmt::Eval(e) = s
                && let ir::Expr::Host(
                    ir::HostOp::Dispatch { pipeline, .. }
                    | ir::HostOp::Draw { pipeline, .. }
                    | ir::HostOp::KernelWork { pipeline },
                    _,
                ) = e
            {
                *pipeline = renumber[redirect[*pipeline as usize] as usize];
            }
        });
    }
    retain_used(&mut cx.pipelines, &used);
    retain_used(&mut cx.pipeline_sites, &used);
    retain_used(&mut cx.pipeline_targets, &used);
}

/// Moves pipelines referenced ONLY by `KernelWork` (never dispatched, drawn, or a stand-in) to
/// the end of `cx.pipelines` and updates `cpu` references. Returns the count of real pipelines
/// before the work-only tail. Skips reordering when stand-ins are present so stand-in pair indices
/// remain untouched.
fn partition_work_only_pipelines(
    cx: &mut Cx,
    cpu: &mut ir::Module,
    standins: &[(u32, u32)],
) -> usize {
    if !standins.is_empty() {
        return cx.pipelines.len();
    }
    let n = cx.pipelines.len();
    let mut real = vec![false; n];
    for f in &cpu.functions {
        ir::visit::walk(&f.body, &mut |s| match s.expr() {
            Some(ir::Expr::Host(
                ir::HostOp::Dispatch { pipeline, .. } | ir::HostOp::Draw { pipeline, .. },
                _,
            )) => {
                if (*pipeline as usize) < n {
                    real[*pipeline as usize] = true;
                }
            }
            _ => {}
        });
    }
    let real_count = real.iter().filter(|&&r| r).count();
    if real_count == n {
        return n;
    }
    let mut order = Vec::with_capacity(n);
    for (i, &r) in real.iter().enumerate() {
        if r {
            order.push(i);
        }
    }
    for (i, &r) in real.iter().enumerate() {
        if !r {
            order.push(i);
        }
    }
    let mut renumber = vec![0u32; n];
    for (new_idx, &old_idx) in order.iter().enumerate() {
        renumber[old_idx] = new_idx as u32;
    }
    for f in &mut cpu.functions {
        ir::visit::walk_mut(&mut f.body, &mut |s| {
            if let ir::Stmt::Let(_, e) | ir::Stmt::Eval(e) = s
                && let ir::Expr::Host(
                    ir::HostOp::Dispatch { pipeline, .. }
                    | ir::HostOp::Draw { pipeline, .. }
                    | ir::HostOp::KernelWork { pipeline },
                    _,
                ) = e
            {
                *pipeline = renumber[*pipeline as usize];
            }
        });
    }
    let old_pipes: Vec<_> = cx.pipelines.drain(..).map(Some).collect();
    let mut old_pipes = old_pipes;
    let mut old_sites: Vec<_> = cx.pipeline_sites.drain(..).map(Some).collect();
    let mut old_targets: Vec<_> = cx.pipeline_targets.drain(..).map(Some).collect();
    for &old_idx in &order {
        cx.pipelines.push(old_pipes[old_idx].take().unwrap());
        cx.pipeline_sites.push(old_sites[old_idx].take().unwrap());
        cx.pipeline_targets.push(old_targets[old_idx].take().unwrap());
    }
    real_count
}

/// Replaces `HostOp::KernelWork` targeting the work-only tail (`>= real_pipelines`) with its
/// compile-time constant `work` bound and drops those never-dispatched probe pipelines before
/// shader/manifest emission.
fn inline_and_drop_work_only(
    cpu: &mut ir::Module,
    pipelines: &mut Vec<gpu::PipelineOut>,
    real_pipelines: usize,
) {
    for f in &mut cpu.functions {
        ir::visit::walk_mut(&mut f.body, &mut |s| {
            if let ir::Stmt::Let(_, e) | ir::Stmt::Eval(e) = s
                && let ir::Expr::Host(ir::HostOp::KernelWork { pipeline }, _) = *e
                && (pipeline as usize) >= real_pipelines
            {
                let w = pipelines
                    .get(pipeline as usize)
                    .and_then(|p| p.work.first().copied().flatten())
                    .map_or(u32::MAX, |w| u32::try_from(w).unwrap_or(u32::MAX));
                *e = ir::Expr::Const(ir::Const::U32(w));
            }
        });
    }
    pipelines.truncate(real_pipelines);
}

/// E0714 at each dispatch whose size the build knows (every group count a constant of the CPU
/// code) and whose work, its kernel's bound times its invocations, is past the most one dispatch
/// may do on a target: the host's own arithmetic (`wrela-host`'s `step::ms_of`, never fewer
/// invocations than the target's `step_width`, at its `step_femtoseconds` a unit), against the
/// line of 50 ms, for both targets. The host refuses such a dispatch when it comes; the build
/// knows it first. A size known only as the program runs is the host's alone to refuse.
fn known_dispatches_within_the_line(cx: &mut Cx, cpu: &ir::Module, pipelines: &[gpu::PipelineOut]) {
    const LINE_MS: f64 = 50.0;
    let mut over: Vec<(u32, u64, u64, wrela_abi::Target, f64)> = Vec::new();
    for f in &cpu.functions {
        // The `u32`s the code knows as constants: literals, and the integer arithmetic of them
        // a dispatch's group counts are made of (`n / 64 + min(n % 64, 1)`), in code order.
        let mut consts: std::collections::HashMap<ir::ValueId, u32> = Default::default();
        ir::visit::walk(&f.body, &mut |s| {
            let ir::Stmt::Let(v, e) = s else { return };
            let known = |x: &ir::ValueId| consts.get(x).copied();
            let n = match e {
                ir::Expr::Const(ir::Const::U32(n)) => Some(*n),
                ir::Expr::Binary(op, a, b) => match (known(a), known(b)) {
                    (Some(a), Some(b)) => match op {
                        ir::BinOp::Add => a.checked_add(b),
                        ir::BinOp::Sub => a.checked_sub(b),
                        ir::BinOp::Mul => a.checked_mul(b),
                        ir::BinOp::Div => a.checked_div(b),
                        ir::BinOp::Rem => a.checked_rem(b),
                        _ => None,
                    },
                    _ => None,
                },
                ir::Expr::Builtin(ir::Builtin::Min, xs) if xs.len() == 2 => {
                    known(&xs[0]).zip(known(&xs[1])).map(|(a, b)| a.min(b))
                }
                ir::Expr::Builtin(ir::Builtin::Max, xs) if xs.len() == 2 => {
                    known(&xs[0]).zip(known(&xs[1])).map(|(a, b)| a.max(b))
                }
                _ => None,
            };
            if let Some(n) = n {
                consts.insert(*v, n);
            }
        });
        ir::visit::walk(&f.body, &mut |s| {
            let Some(ir::Expr::Host(ir::HostOp::Dispatch { pipeline, indirect: false, .. }, args)) =
                s.expr()
            else {
                return;
            };
            let Some(p) = pipelines.get(*pipeline as usize) else { return };
            let gpu::PipelineKind::Compute { workgroup_size } = p.kind else { return };
            let Some(Some(work)) = p.work.first() else { return };
            let groups: Option<Vec<u64>> =
                args.iter().take(3).map(|a| consts.get(a).map(|&n| u64::from(n))).collect();
            let Some(groups) = groups.filter(|g| g.len() == 3) else { return };
            let per_group: u64 = workgroup_size.iter().map(|&w| u64::from(w)).product();
            let invocations = groups.iter().product::<u64>() * per_group;
            for t in wrela_abi::Target::ALL {
                let l = t.limits();
                let ms = *work as f64
                    * invocations.max(u64::from(l.step_width)) as f64
                    * f64::from(l.step_femtoseconds)
                    * 1e-12;
                if ms > LINE_MS {
                    over.push((*pipeline, *work, invocations, t, ms));
                    break;
                }
            }
        });
    }
    over.sort_by_key(|o| (o.0, o.2));
    over.dedup_by_key(|o| (o.0, o.2));
    for (pipeline, work, invocations, t, ms) in over {
        let p = &pipelines[pipeline as usize];
        let Some(&at) = p.sites.first() else { continue };
        cx.err(
            Diagnostic::new(
                wrela_diag::codes::E0714,
                at,
                format!(
                    "a dispatch of `{}` over {invocations} invocations can hold the GPU {ms:.0} ms on {t:?}, past the 50 ms one dispatch may",
                    p.name
                ),
            )
            .with_note(format!(
                "its kernel's bound is {work} work an invocation; the host would refuse the dispatch when it came (§18.11)"
            ))
            .with_help("dispatch it in parts, each over fewer invocations (`std::gpu::kernel_work(kernel.bind(...))` gives its bound to size them by)"),
        );
    }
}

/// Keeps the items of `v` whose entry in `used` is true.
fn retain_used<T>(v: &mut Vec<T>, used: &[bool]) {
    let mut keep = used.iter();
    v.retain(|_| *keep.next().unwrap_or(&false));
}

impl<'a> Cx<'a> {
    pub fn new(checked: &'a Checked, data: &'a BuildData, emit: bool) -> Cx<'a> {
        Cx {
            checked,
            data,
            explain: data.debug,
            missing: Default::default(),
            padded: Default::default(),
            emit,
            diags: Vec::new(),
            pipelines: Vec::new(),
            pipeline_sites: Vec::new(),
            pipeline_targets: Vec::new(),
            uncounted: Vec::new(),
            lift: None,
            hoist: false,
            works: HashMap::new(),
            pipeline_cache: None,
        }
    }

    pub fn err(&mut self, d: Diagnostic) {
        self.diags.push(d);
    }

    /// The function for an instance, declaring it (and queueing its body) the first time.
    pub fn instance(
        &mut self,
        mb: &mut ModuleBuilder,
        key: InstanceKey,
        caller: Option<(ir::FuncId, Span)>,
    ) -> ir::FuncId {
        if let Some(&id) = mb.instances.get(&key) {
            if let Some((from, span)) = caller {
                mb.edges.push((from, id, span));
            }
            return id;
        }
        // Only an instance that specializes its function is a level deeper than its caller: a
        // chain of plain calls can't go on without end.
        let step = u32::from(key.specializes());
        let depth = caller.map_or(0, |(from, _)| mb.depth.get(&from).copied().unwrap_or(0) + step);
        let types = &self.checked.program.types;
        let huge = key.substs().iter().any(|&t| types.size(t) > wrela_sema::ty::MAX_TYPE_SIZE);
        if huge {
            // Its signature isn't made either: the types are too large to lower.
            let id = mb.m.add_function(ir::Function::new("too_large", Vec::new(), None));
            mb.m.functions[id.index()].body = vec![ir::Stmt::Trap];
            mb.instances.insert(key.clone(), id);
            if !mb.too_deep {
                mb.too_deep = true;
                self.report_too_deep(&key, caller.map(|c| c.1), true);
            }
            return id;
        }
        let mut f = self.signature(mb, &key);
        if let InstanceKey::Fn { func, .. } = &key {
            f.known = match self.checked.program.func(*func).lang {
                Some(Lang::Smin) => Some(ir::Known::Smin),
                Some(Lang::Smax) => Some(ir::Known::Smax),
                Some(Lang::WaveCos) => Some(ir::Known::WaveCos),
                Some(Lang::WaveSin) => Some(ir::Known::WaveSin),
                Some(Lang::Meet) => Some(ir::Known::Meet),
                Some(Lang::ValueNoise) => Some(ir::Known::ValueNoise),
                Some(Lang::ValueNoiseBox) => Some(ir::Known::ValueNoiseBox),
                Some(Lang::LatticeCoord) => Some(ir::Known::LatticeCoord),
                Some(Lang::Pcg) => Some(ir::Known::Pcg),
                _ => None,
            };
        }
        let id = mb.m.add_function(f);
        mb.instances.insert(key.clone(), id);
        if let Some(name) = self.source_name(&key) {
            mb.source_names.insert(id, name);
        }
        mb.depth.insert(id, depth);
        if let Some(c) = caller {
            mb.callers.insert(id, c);
            mb.edges.push((c.0, id, c.1));
        }
        if depth > MAX_INSTANCE_DEPTH {
            // Polymorphic recursion: each instance calls one with a bigger type. Its body is
            // never lowered, so the queue ends; the build stops on the error.
            if !mb.too_deep {
                mb.too_deep = true;
                self.report_too_deep(&key, caller.map(|c| c.1), false);
            }
            mb.m.functions[id.index()].body = vec![ir::Stmt::Trap];
            return id;
        }
        mb.queue.push_back((key, id));
        id
    }

    /// E0412, after [`MAX_INSTANCE_DEPTH`] levels or, if `huge`, at type arguments past
    /// `MAX_TYPE_SIZE`.
    fn report_too_deep(&mut self, key: &InstanceKey, at: Option<Span>, huge: bool) {
        let Some(func) = key.source_fn() else { return };
        let name = self.checked.program.fn_display_name(func);
        let args: Vec<String> =
            key.substs().iter().map(|&t| self.checked.program.display_ty(t)).collect();
        let span = at.unwrap_or(self.checked.program.func(func).sig_span);
        let when = if huge {
            format!(
                "its type arguments grew past {} parts: <{}>",
                wrela_sema::ty::MAX_TYPE_SIZE,
                args.join(", ")
            )
        } else {
            format!(
                "after {MAX_INSTANCE_DEPTH} levels it's instantiated with <{}>",
                args.join(", ")
            )
        };
        self.err(
            Diagnostic::new(
                wrela_diag::codes::E0412,
                span,
                format!("instantiating `{name}` never ends: each instance calls one with a larger type"),
            )
            .with_note(when)
            .with_note("generics are monomorphized (§7), so a generic function can't call itself with an ever-growing type")
            .with_help("give the recursion a fixed type: call it with the same type arguments, or keep the growing part in a `Vec`"),
        );
    }

    /// Lowers queued instance bodies until none are left. Derived instances are built when
    /// nothing else is, one at a time ([`derive::build_next`]).
    pub fn drain(&mut self, mb: &mut ModuleBuilder) {
        loop {
            while let Some((key, id)) = mb.queue.pop_front() {
                body::lower_body(self, mb, &key, id);
            }
            if mb.deriving.is_empty() {
                mb.tape_v3_pool.finalize(&mut mb.m);
                return;
            }
            derive::build_next(self, mb);
        }
    }

    /// Whether an exported function's signature can cross the WASM boundary: scalars and
    /// vectors in, and out a scalar, a vector, a struct, tuple or array of those (each its
    /// values, in order: [`export_values`]) or nothing. `frame` has the one signature the host
    /// calls, and no export takes the name of the program's memory.
    fn check_export(&mut self, f: FnId, state: Option<TyId>) -> bool {
        let def = self.checked.program.func(f);
        if def.name == wrela_abi::EXPORT_MEMORY {
            self.err(
                Diagnostic::new(
                    wrela_diag::codes::E0703,
                    def.name_span,
                    format!(
                        "`{}` can't be exported: the program exports its memory under that name",
                        def.name
                    ),
                )
                .with_help(
                    "rename it, or make it private (drop `pub`) if the host doesn't call it",
                ),
            );
            return false;
        }
        use wrela_sema::defs::{Mode, RetMode};
        if def.name == wrela_abi::EXPORT_SERVE_INIT || def.name == wrela_abi::EXPORT_SERVE {
            return self.check_server_export(f, state);
        }
        if def.name == wrela_abi::EXPORT_TOOL {
            return self.check_tool_export(f);
        }
        if def.name == wrela_abi::EXPORT_INIT {
            let t = &self.checked.program.types;
            let ok = def.params.is_empty()
                && !t.is_unit(def.ret)
                && def.ret_mode == RetMode::Owned
                && self.checked.program.fn_all_generics(f).is_empty();
            if !ok {
                self.err(
                    Diagnostic::new(wrela_diag::codes::E0703, def.sig_span, "`init`'s signature is `init() -> State`: it makes the program's state, which the host keeps")
                        .with_note("the host calls `init` once, then passes its result to `frame` and the other exports that take the state first (§15)")
                    .with_help("declare it as `pub fn init() -> State`, with no parameters"),
                );
            }
            return ok;
        }
        // An export may take the program's state first, as `mut` or borrowed.
        let takes_state = state.is_some_and(|s| def.params.first().is_some_and(|p| p.ty == s));
        if def.name == wrela_abi::EXPORT_FRAME {
            let t = &self.checked.program.types;
            let want = [t.f32, t.u32, t.u32];
            let rest = if takes_state { &def.params[1..] } else { &def.params[..] };
            let params_ok = rest.len() == want.len()
                && rest.iter().zip(want).all(|(p, w)| p.ty == w && p.mode == Mode::Borrow)
                && (takes_state || state.is_none())
                && (!takes_state || def.params[0].mode == Mode::Mut);
            if params_ok && def.ret == t.unit && def.ret_mode == RetMode::Owned {
                return true;
            }
            let msg = match state {
                Some(s) => format!(
                    "`frame`'s signature is `frame(state: mut {}, time: f32, width: u32, height: u32)`, with no result: the host calls it each frame",
                    self.checked.program.display_ty(s)
                ),
                None => "`frame`'s signature is `frame(time: f32, width: u32, height: u32)`, with no result: the host calls it each frame".into(),
            };
            self.err(
                Diagnostic::new(wrela_diag::codes::E0703, def.sig_span, msg)
                    .with_note("a host program exports `frame`: the time in seconds, and the screen's size in pixels; a program with `init` gets its state first (§15)")
                    .with_help("declare it with exactly that signature, and keep what it computes in the state"),
            );
            return false;
        }
        if !self.checked.program.fn_all_generics(f).is_empty() {
            self.err(
                Diagnostic::new(wrela_diag::codes::E0703, def.sig_span, format!("`{}` is exported, so it can't be generic: the host calls it with numbers, and can't choose its types", def.name))
                    .with_note("the entry module's `pub fn`s are the program's exports, called by the host")
                    .with_help("make it private (drop `pub`), and export a function that calls it with the types the host needs"),
            );
            return false;
        }
        let mut ok = true;
        if takes_state && def.params[0].mode == Mode::Take {
            let p = &def.params[0];
            ok = false;
            self.err(
                Diagnostic::new(
                    wrela_diag::codes::E0703,
                    p.span,
                    format!(
                        "`{}` takes the program's state, so `{}` must be borrowed or `mut`, not `take`",
                        def.name, p.name
                    ),
                )
                .with_note("the host keeps the state for later calls (§15)"),
            );
        }
        let skip = usize::from(takes_state);
        for p in &def.params[skip..] {
            let k = self.checked.program.types.kind(p.ty);
            let scalar =
                matches!(k, TyKind::Bool | TyKind::Int(_) | TyKind::Float(_) | TyKind::Vec(..));
            if !scalar && fieldless_enum(&self.checked.program, p.ty).is_none() {
                ok = false;
                let shown = self.checked.program.display_ty(p.ty);
                self.err(
                    Diagnostic::new(wrela_diag::codes::E0703, p.span, format!("`{}` is exported from the program, so its parameters are numbers, bools, vectors or enums whose variants hold nothing; `{}` is a `{shown}`", def.name, p.name))
                        .with_note("the entry module's `pub fn`s are the program's exports, called by the host")
                        .with_help("make it private (drop `pub`) if the host doesn't call it"),
                );
            } else if p.mode != wrela_sema::defs::Mode::Borrow {
                ok = false;
                let mode = p.mode.keyword();
                self.err(
                    Diagnostic::new(wrela_diag::codes::E0703, p.span, format!("`{}` is exported from the program, so its parameters are borrowed; `{}` is `{mode}`", def.name, p.name))
                        .with_note("the host passes each argument as a value, which has no place to change or to move from")
                        .with_help(format!("drop `{mode}`, or make the function private (drop `pub`) if the host doesn't call it")),
                );
            }
        }
        let values = export_values(&self.checked.program, def.ret);
        if !(self.checked.program.types.is_unit(def.ret)
            || values.is_some_and(|n| n <= MAX_EXPORT_VALUES))
            || def.ret_mode != wrela_sema::defs::RetMode::Owned
        {
            ok = false;
            let mode = match def.ret_mode {
                wrela_sema::defs::RetMode::Owned => "",
                wrela_sema::defs::RetMode::Borrow => "borrow ",
                wrela_sema::defs::RetMode::Mut => "mut ",
            };
            let shown = format!("{mode}{}", self.checked.program.display_ty(def.ret));
            let mut d = Diagnostic::new(
                wrela_diag::codes::E0703,
                def.sig_span,
                format!(
                    "`{}` is exported, so it returns a number, a `bool`, a vector, a struct, tuple or array of those, or nothing, not `{shown}`",
                    def.name
                ),
            );
            if values.is_some_and(|n| n > MAX_EXPORT_VALUES) {
                d = d.with_note(format!(
                    "it holds {} values, and an export returns at most {MAX_EXPORT_VALUES}",
                    values.unwrap_or(0)
                ));
            }
            if !mode.is_empty() {
                d = d.with_note(
                    "a projection points into the program's memory, which the host can't hold",
                );
            }
            self.err(d.with_help("make it private (drop `pub`) if the host doesn't call it"));
        }
        ok
    }

    /// A server build's export (§15): `serve_init() -> State`, then `serve(state: mut State,
    /// time: f32)` (`serve(time: f32)` without state). E0703 otherwise.
    fn check_server_export(&mut self, f: FnId, state: Option<TyId>) -> bool {
        use wrela_sema::defs::{Mode, RetMode};
        let def = self.checked.program.func(f);
        let t = &self.checked.program.types;
        let generic = !self.checked.program.fn_all_generics(f).is_empty();
        if def.name == wrela_abi::EXPORT_SERVE_INIT {
            let ok = def.params.is_empty()
                && !t.is_unit(def.ret)
                && def.ret_mode == RetMode::Owned
                && !generic;
            if !ok {
                self.err(
                    Diagnostic::new(wrela_diag::codes::E0703, def.sig_span, "`serve_init`'s signature is `serve_init() -> State`: it makes the server's state, which the host keeps")
                        .with_note("the server host calls `serve_init` once, then passes its result to `serve` (§15)"),
                );
            }
            return ok;
        }
        let takes_state = state.is_some_and(|s| def.params.first().is_some_and(|p| p.ty == s));
        let rest = if takes_state { &def.params[1..] } else { &def.params[..] };
        let ok = rest.len() == 1
            && rest[0].ty == t.f32
            && rest[0].mode == Mode::Borrow
            && (takes_state || state.is_none())
            && (!takes_state || def.params[0].mode == Mode::Mut)
            && def.ret == t.unit
            && def.ret_mode == RetMode::Owned
            && !generic;
        if !ok {
            let msg = match state {
                Some(s) => format!(
                    "`serve`'s signature is `serve(state: mut {}, time: f32)`, with no result: the server host calls it when something happens",
                    self.checked.program.display_ty(s)
                ),
                None => "`serve`'s signature is `serve(time: f32)`, with no result: the server host calls it when something happens".into(),
            };
            self.err(
                Diagnostic::new(wrela_diag::codes::E0703, def.sig_span, msg)
                    .with_note("a server program exports `serve`, and `serve_init` for its state; it reads what happened as events (§15)"),
            );
        }
        ok
    }

    /// A tool build's export (§15.5): `tool() -> u32`, which the tool host calls once. E0703
    /// otherwise.
    fn check_tool_export(&mut self, f: FnId) -> bool {
        use wrela_sema::defs::RetMode;
        let def = self.checked.program.func(f);
        let t = &self.checked.program.types;
        let generic = !self.checked.program.fn_all_generics(f).is_empty();
        let ok =
            def.params.is_empty() && def.ret == t.u32 && def.ret_mode == RetMode::Owned && !generic;
        if !ok {
            self.err(
                Diagnostic::new(
                    wrela_diag::codes::E0703,
                    def.sig_span,
                    "`tool`'s signature is `tool() -> u32`: the tool host calls it once, and its result is the exit status",
                )
                .with_note("a tool waits for its requests where it needs their answers (`call.wait()`), so it keeps its state in its own locals (§15.5)"),
            );
        }
        ok
    }

    /// E0703 for a program that doesn't export `frame`, which every host calls: at a private
    /// `frame`, else at the start of main.wrela.
    fn no_frame(&mut self) {
        let p = &self.checked.program;
        let Some(main) = p.main else { return };
        let private = p.fns.iter().find(|f| {
            f.module == main
                && f.owner == wrela_sema::defs::FnOwner::Free
                && f.name == wrela_abi::EXPORT_FRAME
        });
        let main_file = p.main_file.map(|f| Span::new(f, 0, 0));
        let (span, help) = match (private, main_file) {
            (Some(f), _) if !f.public => (f.name_span, "make it public: `pub fn frame`"),
            (Some(f), _) => (
                f.name_span,
                "the host calls it directly, so it can't be generic or a GPU entry point",
            ),
            (None, Some(s)) => {
                (s, "add `pub fn frame(time: f32, width: u32, height: u32) {}` to main.wrela")
            }
            (None, None) => return,
        };
        self.err(
            Diagnostic::new(
                wrela_diag::codes::E0703,
                span,
                "the program doesn't export `frame`, which the host calls each frame",
            )
            .with_help(help),
        );
    }

    /// An instance's function as the source names it: `Sphere::distance`, or `a closure in
    /// main`. `None` for a derived interpretation, which has no source of its own.
    pub fn source_name(&self, key: &InstanceKey) -> Option<String> {
        let p = &self.checked.program;
        match key {
            InstanceKey::Fn { func, .. } => Some(p.fn_display_name(*func)),
            InstanceKey::Closure { owner, .. } => {
                owner.source_fn().map(|f| format!("a closure in {}", p.fn_display_name(f)))
            }
            InstanceKey::JobResume { func, .. } => Some(p.fn_display_name(*func)),
            InstanceKey::Derived { .. } | InstanceKey::Glue { .. } => None,
        }
    }

    pub fn entry_of(&self, f: FnId) -> Option<Entry> {
        self.checked.program.func(f).attrs.entry.map(|e| e.0)
    }
}

/// Marks the CPU functions only a client's `frame` reaches relaxable (`--relaxed-simd`, §11.2):
/// presentation, whose results reach the simulation only as recorded input. What any other export
/// reaches (`init`, whose world the simulation starts from, the tests), what the host runs
/// besides (`also`: the jobs), an `@deterministic` function, an `@audio` entry point, a job's
/// resume or a task must be bit for bit the same on every engine, and stays strict. The calls
/// are the bodies' own, the math `rewrite_cpu_math` called in among them. A function inlined
/// later keeps its caller's flag.
fn mark_relaxable(
    cx: &Cx,
    mb: &mut ModuleBuilder,
    role: wrela_sema::defs::Role,
    mut strict: Vec<ir::FuncId>,
) {
    let p = &cx.checked.program;
    let presents =
        |name: &str| role == wrela_sema::defs::Role::Client && name == wrela_abi::EXPORT_FRAME;
    strict.extend(mb.m.exports.iter().filter(|(name, _)| !presents(name)).map(|&(_, id)| id));
    strict.extend(mb.instances.iter().filter_map(|(k, &id)| match k {
        InstanceKey::Fn { func, .. } => {
            let a = &p.func(*func).attrs;
            (a.deterministic.is_some() || a.audio.is_some()).then_some(id)
        }
        InstanceKey::JobResume { .. } => Some(id),
        _ => None,
    }));
    strict.extend(mb.m.tasks.iter().copied());
    let mut reached: std::collections::HashSet<ir::FuncId> = strict.iter().copied().collect();
    while let Some(at) = strict.pop() {
        ir::visit::walk(&mb.m.functions[at.index()].body, &mut |s| {
            if let Some(to) = s.expr().and_then(ir::Expr::callee)
                && reached.insert(to)
            {
                strict.push(to);
            }
        });
    }
    for (i, f) in mb.m.functions.iter_mut().enumerate() {
        f.relaxable = !reached.contains(&ir::FuncId(i as u32));
    }
}

/// E0600 for what a `@deterministic` function reaches through a call whose target only its
/// instantiation knows (a trait method of a generic parameter): sema checked every call it could
/// resolve, and this checks, instance by instance, each body the function's instances reach for
/// `io`, `nondet` or `host` (§12). Reported once for each place the effect happens.
fn check_deterministic(cx: &mut Cx, mb: &ModuleBuilder) {
    use wrela_sema::effects::{BodyId, DETERMINISTIC};
    let p = &cx.checked.program;
    let mut keys: HashMap<ir::FuncId, &InstanceKey> = HashMap::new();
    for (k, &id) in &mb.instances {
        keys.insert(id, k);
    }
    let body_of = |k: &InstanceKey| -> Option<BodyId> {
        match k {
            InstanceKey::Fn { func, .. } | InstanceKey::JobResume { func, .. } => {
                Some(BodyId { func: *func, closure: None })
            }
            InstanceKey::Closure { owner, id } => {
                owner.source_fn().map(|func| BodyId { func, closure: Some(*id) })
            }
            InstanceKey::Derived { .. } | InstanceKey::Glue { .. } => None,
        }
    };
    let mut calls: HashMap<ir::FuncId, Vec<ir::FuncId>> = HashMap::new();
    for &(from, to, _) in &mb.edges {
        calls.entry(from).or_default().push(to);
    }
    let mut roots: Vec<(ir::FuncId, FnId)> = mb
        .instances
        .iter()
        .filter_map(|(k, &id)| match k {
            InstanceKey::Fn { func, .. } if p.func(*func).attrs.deterministic.is_some() => {
                Some((id, *func))
            }
            _ => None,
        })
        .collect();
    roots.sort();
    let mut reported: std::collections::HashSet<Span> = std::collections::HashSet::new();
    let mut diags = Vec::new();
    for (root, root_fn) in roots {
        // Breadth first, so each body's chain from the root is a shortest one.
        let mut parent: HashMap<ir::FuncId, ir::FuncId> = HashMap::new();
        let mut queue = std::collections::VecDeque::from([root]);
        let mut seen = std::collections::HashSet::from([root]);
        while let Some(at) = queue.pop_front() {
            if let Some(body) = keys.get(&at).and_then(|k| body_of(k))
                && let Some(direct) = cx.checked.direct.get(&body)
            {
                for (e, span, what) in direct {
                    if !DETERMINISTIC.contains(e) || !reported.insert(*span) {
                        continue;
                    }
                    // The instances from the root to here.
                    let mut path = vec![at];
                    while let Some(&up) = parent.get(path.last().expect("not empty")) {
                        path.push(up);
                    }
                    path.reverse();
                    // As sema reports: where it happens in the program's own code, the effect
                    // or the call into std that does it; the chain stops at std.
                    let in_std = |id: &ir::FuncId| {
                        keys.get(id)
                            .and_then(|k| k.source_fn())
                            .is_some_and(|f| p.is_std(p.func(f).module))
                    };
                    let first_std = path.iter().position(in_std);
                    let (primary, here, shown) = match first_std {
                        Some(j) if j > 0 => {
                            let call = mb
                                .edges
                                .iter()
                                .find(|&&(from, to, _)| from == path[j - 1] && to == path[j])
                                .map_or(*span, |&(_, _, s)| s);
                            let name = mb.display_name(path[j]);
                            (call, format!("`{name}` {}", e.verb()), j + 1)
                        }
                        _ => (*span, format!("this {what}"), path.len()),
                    };
                    let mut chain: Vec<String> = Vec::new();
                    for &id in &path[..shown] {
                        let name = mb.display_name(id);
                        if chain.last() != Some(&name) {
                            chain.push(name);
                        }
                    }
                    let root_name = p.fn_display_name(root_fn);
                    let mut d = Diagnostic::new(
                        wrela_diag::codes::E0600,
                        primary,
                        format!(
                            "{here}, and `{root_name}` is `@deterministic`, which can't `{}`",
                            e.name()
                        ),
                    );
                    if chain.len() > 1 {
                        d = d.with_note(format!("the call chain: {}", chain.join(" → ")));
                    }
                    d = d.with_note("it's reached through a call that only the types it's instantiated with decide, such as a trait method of a generic parameter (§12)")
                        .with_help(wrela_sema::effects::effect_help(*e));
                    diags.push(d);
                }
            }
            for &next in calls.get(&at).map_or(&[][..], Vec::as_slice) {
                if seen.insert(next) {
                    parent.insert(next, at);
                    queue.push_back(next);
                }
            }
        }
    }
    for d in diags {
        cx.err(d);
    }
}

/// How many instantiations deep a call chain may go from an export or entry point, counting
/// those with type arguments or callables. Real programs are a few levels deep; only
/// polymorphic recursion gets near.
const MAX_INSTANCE_DEPTH: u32 = 256;

/// The role whose build has the export `name` (§15.3): `serve_init` and `serve` are a
/// server's, `tool` a tool's, and every other export a client's.
fn export_role(name: &str) -> wrela_sema::defs::Role {
    use wrela_sema::defs::Role;
    match name {
        wrela_abi::EXPORT_SERVE_INIT | wrela_abi::EXPORT_SERVE => Role::Server,
        wrela_abi::EXPORT_TOOL => Role::Tool,
        _ => Role::Client,
    }
}

/// The export a role's host calls again and again: `frame`, `serve` or `tool` (§15.3).
fn entry_export(role: wrela_sema::defs::Role) -> &'static str {
    match role {
        wrela_sema::defs::Role::Client => wrela_abi::EXPORT_FRAME,
        wrela_sema::defs::Role::Server => wrela_abi::EXPORT_SERVE,
        wrela_sema::defs::Role::Tool => wrela_abi::EXPORT_TOOL,
    }
}

/// The program's `init` (§15): `pub fn init() -> S` in main.wrela, and its state type `S`; for
/// a server build, its `serve_init`. A tool build has none.
fn state_type(checked: &Checked, role: wrela_sema::defs::Role) -> Option<(FnId, TyId)> {
    let p = &checked.program;
    let main = p.main?;
    let init = match role {
        wrela_sema::defs::Role::Client => wrela_abi::EXPORT_INIT,
        wrela_sema::defs::Role::Server => wrela_abi::EXPORT_SERVE_INIT,
        wrela_sema::defs::Role::Tool => return None,
    };
    p.fns.iter().enumerate().find_map(|(i, f)| {
        (f.module == main
            && f.public
            && f.owner == wrela_sema::defs::FnOwner::Free
            && f.name == init
            && f.params.is_empty()
            && f.generics.is_empty()
            && !p.types.is_unit(f.ret))
        .then_some((FnId(i as u32), f.ret))
    })
}

/// The enum `t` is, if its variants hold nothing: it crosses the WASM boundary as its `u32`
/// discriminant (§3).
fn fieldless_enum(p: &wrela_sema::program::Program, t: TyId) -> Option<wrela_sema::ty::AdtId> {
    let &TyKind::Adt(a, _) = p.types.kind(t) else { return None };
    p.adt(a).is_fieldless_enum().then_some(a)
}

/// An export whose enum parameters cross as their `u32` discriminants: it makes each enum from
/// its discriminant (a trap, for a number no variant has) and runs `inner`, export `f`'s code.
/// `inner` itself, if `f` takes no enum.
fn enum_wrapper(cx: &Cx, mb: &mut ModuleBuilder, f: FnId, inner: ir::FuncId) -> ir::FuncId {
    let p = &cx.checked.program;
    let enums: Vec<Option<Vec<u32>>> = p
        .func(f)
        .params
        .iter()
        .map(|ps| {
            let a = fieldless_enum(p, ps.ty)?;
            Some(p.adt(a).variants().iter().map(|v| v.discriminant).collect())
        })
        .collect();
    if enums.iter().all(Option::is_none) {
        return inner;
    }
    let u32_ty = mb.m.types.u32();
    let bool_ty = mb.m.types.bool();
    let g = &mb.m.functions[inner.index()];
    let name = format!("{}_enums", g.name);
    let (inner_params, ret, ret_ref) = (g.params.clone(), g.ret, g.ret_ref);
    let params: Vec<ir::Param> = inner_params
        .iter()
        .zip(&enums)
        .map(|(q, e)| match e {
            Some(_) => ir::Param::value(q.name.clone(), u32_ty),
            None => q.clone(),
        })
        .collect();
    let mut w = ir::Function::new(name, params, ret);
    w.ret_ref = ret_ref;
    let mut body = Vec::new();
    let mut args = Vec::new();
    for (i, (q, tags)) in inner_params.iter().zip(&enums).enumerate() {
        let Some(tags) = tags else {
            args.push(w.param_arg(i as u32, &mut body));
            continue;
        };
        // The variant whose discriminant the number is, into a local: a chain of tests, the
        // last a trap.
        let n = w.let_(&mut body, u32_ty, ir::Expr::Param(i as u32));
        let local = w.new_local(q.name.clone(), q.ty);
        let mut chain = vec![ir::Stmt::Trap];
        for (k, &tag) in tags.iter().enumerate().rev() {
            let mut test = Vec::new();
            let d = w.let_(&mut test, u32_ty, ir::Expr::Const(ir::Const::U32(tag)));
            let eq = w.let_(&mut test, bool_ty, ir::Expr::Binary(ir::BinOp::Eq, n, d));
            let mut then = Vec::new();
            let v = w.let_(&mut then, q.ty, ir::Expr::Variant(q.ty, k as u32, None));
            then.push(ir::Stmt::Store(ir::Place::local(local), v));
            test.push(ir::Stmt::If { cond: eq, then, else_: chain, results: Vec::new() });
            chain = test;
        }
        body.extend(chain);
        if q.by_ref {
            args.push(ir::Arg::Place(ir::Place::local(local)));
        } else {
            let v = w.let_(&mut body, q.ty, ir::Expr::Load(ir::Place::local(local)));
            args.push(ir::Arg::Value(v));
        }
    }
    add_wrapper(mb, w, body, inner, args)
}

/// Adds wrapper `w` to the module, its body `body` and then a call of `inner` with `args`,
/// returning what that returns: its id.
fn add_wrapper(
    mb: &mut ModuleBuilder,
    mut w: ir::Function,
    mut body: Vec<ir::Stmt>,
    inner: ir::FuncId,
    args: Vec<ir::Arg>,
) -> ir::FuncId {
    match w.ret {
        Some(t) => {
            let r = w.let_(&mut body, t, ir::Expr::Call(inner, args));
            body.push(ir::Stmt::Return(Some(r)));
        }
        None => {
            body.push(ir::Stmt::Eval(ir::Expr::Call(inner, args)));
            body.push(ir::Stmt::Return(None));
        }
    }
    w.body = body;
    mb.m.add_function(w)
}

/// The tool tests' entries (§13.2), the functions `tests`: test `i`'s `tool_test.<i>` calls it,
/// and returns 0 once it has ended.
fn tool_test_entries(cx: &mut Cx, mb: &mut ModuleBuilder, tests: &[FnId]) {
    let u32_ty = mb.m.types.u32();
    for (i, &f) in tests.iter().enumerate() {
        let test = cx.instance(mb, InstanceKey::plain(f, Vec::new()), None);
        let mut tool = ir::Function::new(format!("{TOOL_TEST}_{i}"), Vec::new(), Some(u32_ty));
        let mut body = vec![ir::Stmt::Eval(ir::Expr::Call(test, Vec::new()))];
        let done = tool.let_(&mut body, u32_ty, ir::Expr::Const(ir::Const::U32(0)));
        body.push(ir::Stmt::Return(Some(done)));
        tool.body = body;
        let tool = mb.m.add_function(tool);
        mb.m.exports.push((format!("{TOOL_TEST}.{i}"), tool));
    }
}

/// An export that runs `inner` on the program's state, in data `state`: with `init`, it stores
/// what `inner` returns there; otherwise it passes the state for `inner`'s first parameter.
fn state_wrapper(
    mb: &mut ModuleBuilder,
    inner: ir::FuncId,
    state: ir::DataId,
    init: bool,
) -> ir::FuncId {
    let f = &mb.m.functions[inner.index()];
    let name = format!("{}_export", f.name);
    let at = ir::Place::root(ir::PlaceRoot::Data(state));
    if init {
        let ret = f.ret;
        let mut w = ir::Function::new(name, Vec::new(), None);
        if let Some(t) = ret {
            let v = w.new_value(t);
            w.body = vec![
                ir::Stmt::Let(v, ir::Expr::Call(inner, Vec::new())),
                ir::Stmt::Store(at, v),
                ir::Stmt::Return(None),
            ];
        }
        return mb.m.add_function(w);
    }
    let (params, ret, first) = (f.params[1..].to_vec(), f.ret, f.params[0].clone());
    let mut w = ir::Function::new(name, params.clone(), ret);
    w.ret_ref = f.ret_ref;
    let mut body = Vec::new();
    let mut args = Vec::new();
    if first.by_ref {
        args.push(ir::Arg::Place(at));
    } else {
        let v = w.new_value(first.ty);
        body.push(ir::Stmt::Let(v, ir::Expr::Load(at)));
        args.push(ir::Arg::Value(v));
    }
    for i in 0..params.len() {
        args.push(w.param_arg(i as u32, &mut body));
    }
    add_wrapper(mb, w, body, inner, args)
}

/// Marks the recursive functions `@deterministic` code reaches (language.md §8): their depth is
/// counted, and a call past [`ir::RECURSION_LIMIT`] of them in progress panics, the same way on
/// every engine, before engines' different stack limits could matter. A function in a cycle of
/// calls is counted wherever it's called from. Drop and clone glue isn't: it follows the data.
fn mark_counted(cx: &mut Cx, mb: &mut ModuleBuilder) {
    let p = &cx.checked.program;
    let n = mb.m.functions.len();
    let mut adj = vec![Vec::new(); n];
    for &(a, b, _) in &mb.edges {
        adj[a.index()].push(b.index());
    }
    let mut glue = vec![false; n];
    let mut work = Vec::new();
    for (key, id) in &mb.instances {
        match key {
            InstanceKey::Fn { func, .. } if p.func(*func).attrs.deterministic.is_some() => {
                work.push(id.index());
            }
            InstanceKey::Glue { .. } => glue[id.index()] = true,
            _ => {}
        }
    }
    let mut reached = vec![false; n];
    while let Some(i) = work.pop() {
        if !std::mem::replace(&mut reached[i], true) {
            work.extend(&adj[i]);
        }
    }
    let mut any = false;
    for comp in wrela_sema::effects::sccs(&adj) {
        let cyclic = comp.len() > 1 || adj[comp[0]].contains(&comp[0]);
        for &f in comp.iter().filter(|&&f| cyclic && reached[f] && !glue[f]) {
            mb.m.functions[f].counted = true;
            any = true;
        }
    }
    if any {
        let msg = format!("recursion deeper than {} calls", ir::RECURSION_LIMIT);
        let (d, len) = cx.text_data(mb, &msg);
        mb.m.depth_message = Some((d, len));
    }
    let (d, len) = cx.text_data(
        mb,
        "the stack overflowed: calls too deep, or values too large for the thread's stack",
    );
    mb.m.stack_message = Some((d, len));
}

/// The std function implementing a transcendental builtin on the CPU (language.md §11): the
/// one the built-in function that lowers to it names.
pub(crate) fn cpu_math_lang(b: ir::Builtin) -> Option<Lang> {
    BuiltinFn::ALL.iter().find_map(|&f| match body::builtin_ir(f) {
        body::BuiltinIr::Math(m) if m == b => f.cpu_impl(),
        _ => None,
    })
}

/// A strict pipeline's module's transcendentals, square roots and float remainders made calls
/// to std's code, as the CPU computes them (language.md §11.3): the CPU's transcendentals,
/// `std::math::sqrt_rounded` and `std::math::rem_exact`, which are then lowered into the module
/// and made strict in turn (`ir::strict::lower_strict` wrote its other built-ins as the CPU
/// computes them when it was lowered). After the module is flattened and its same work moved
/// onto the CPU, which computes the built-ins with the same code.
pub(crate) fn make_strict(cx: &mut Cx, mb: &mut ModuleBuilder) {
    // A target whose GPU rounds its root as IEEE 754 does keeps it.
    mb.m.rounded_sqrt = cx.data.target.rounds_sqrt();
    let mut done = 0;
    while done < mb.m.functions.len() {
        let end = mb.m.functions.len();
        let mut i = done;
        while i < end {
            let mut f = std::mem::take(&mut mb.m.functions[i]);
            let mut body = std::mem::take(&mut f.body);
            let this = ir::FuncId(i as u32);
            ir::visit::expand(&mut body, &mut |s, out| {
                strict_math(cx, mb, this, &mut f, s, out, false)
            });
            f.body = body;
            mb.m.functions[i] = f;
            i += 1;
        }
        // The std functions the calls instantiated, lowered; then each new one made strict.
        cx.drain(mb);
        done = end;
    }
    // std's functions' own built-ins, as the CPU computes them.
    ir::strict::lower_strict(&mut mb.m);
}

/// Whether a strict module for this target has its divisions still to write
/// (`strict_divisions`): its GPU doesn't round a division as IEEE 754 does.
pub(crate) fn divides_by_std(cx: &Cx) -> bool {
    !cx.data.target.rounds_div()
}

/// A strict module's every `/` of f32s made a call to std's `div_rounded` (which asks the GPU's
/// own division only for the quotient of two significands), those `make_strict` wrote the
/// built-ins with too: for a target whose GPU doesn't round its division (`divides_by_std`).
/// After `make_strict`, and after the module's same work is counted (`MOST_SAME_WORK`): that
/// line is drawn by the work of the code as it is written, a division a division, so what a
/// program may do is the same for every target. (`div_rounded` and `div_from` are integer
/// arithmetic, a conversion each way and the one division: no built-in is left in them to write
/// as the CPU computes it.)
pub(crate) fn strict_divisions(cx: &mut Cx, mb: &mut ModuleBuilder) {
    for i in 0..mb.m.functions.len() {
        let mut f = std::mem::take(&mut mb.m.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        let this = ir::FuncId(i as u32);
        ir::visit::expand(&mut body, &mut |s, out| strict_math(cx, mb, this, &mut f, s, out, true));
        f.body = body;
        mb.m.functions[i] = f;
    }
    cx.drain(mb);
}

/// `s` into `out` in a strict module's function `this`: a transcendental built-in of f32s, a
/// square root or a float remainder becomes a call to std's (a call per component, for a
/// vector), but in std's function itself (`sqrt_rounded` starts from the GPU's own root). With
/// `divisions`, a division of f32s alone, to std's `div_rounded` (which starts from the GPU's
/// own quotient of two significands).
fn strict_math(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    this: ir::FuncId,
    f: &mut ir::Function,
    s: ir::Stmt,
    out: &mut ir::Block,
    divisions: bool,
) {
    let lang = match &s {
        ir::Stmt::Let(_, ir::Expr::Binary(ir::BinOp::Div, a, _)) if divisions => {
            (mb.m.types.element_scalar(f.value_ty(*a)) == Some(ir::Scalar::F32))
                .then_some(Lang::StrictDiv)
        }
        _ if divisions => None,
        ir::Stmt::Let(_, ir::Expr::Builtin(ir::Builtin::Sqrt, _)) if mb.m.rounded_sqrt => None,
        ir::Stmt::Let(_, ir::Expr::Builtin(ir::Builtin::Sqrt, _)) => Some(Lang::StrictSqrt),
        ir::Stmt::Let(_, ir::Expr::Builtin(op, _)) => cpu_math_lang(*op),
        ir::Stmt::Let(_, ir::Expr::Binary(ir::BinOp::Rem, a, _))
            if mb.m.types.element_scalar(f.value_ty(*a)) == Some(ir::Scalar::F32) =>
        {
            Some(Lang::StrictRem)
        }
        _ => None,
    };
    let (Some(l), ir::Stmt::Let(v, e)) = (lang, &s) else {
        out.push(s);
        return;
    };
    let args: Vec<ir::ValueId> = match e {
        ir::Expr::Builtin(_, args) => args.clone(),
        ir::Expr::Binary(_, a, b) => vec![*a, *b],
        _ => unreachable!(),
    };
    // Only f32s: an f64's is the CPU's alone, and nothing else has one.
    if mb.m.types.element_scalar(f.value_ty(args[0])) != Some(ir::Scalar::F32) {
        out.push(s);
        return;
    }
    let Some(func) = cx.checked.program.lang_fn(l) else {
        out.push(s);
        return;
    };
    let callee = cx.instance(mb, InstanceKey::plain(func, Vec::new()), None);
    if callee == this {
        out.push(s);
        return;
    }
    let ty = f.value_ty(*v);
    let f32 = mb.m.types.f32();
    let e = if let &ir::TypeDef::Vector(ir::Scalar::F32, n) = mb.m.types.get(ty) {
        let comps = (0..u32::from(n))
            .map(|c| {
                let parts = args
                    .iter()
                    .map(|&a| {
                        let arg = match mb.m.types.get(f.value_ty(a)) {
                            ir::TypeDef::Vector(..) => f.let_(out, f32, ir::Expr::Extract(a, c)),
                            _ => a,
                        };
                        ir::Arg::Value(arg)
                    })
                    .collect();
                f.let_(out, f32, ir::Expr::Call(callee, parts))
            })
            .collect();
        ir::Expr::Construct(ty, comps)
    } else {
        ir::Expr::Call(callee, args.iter().map(|&a| ir::Arg::Value(a)).collect())
    };
    out.push(ir::Stmt::Let(*v, e));
}

/// Replaces the CPU module's transcendental builtins by calls to std's wrela implementations,
/// per component for vectors; then makes the arithmetic of vectors of other components than
/// f32s a component at a time (`ir::scalarize`). Runs after derived interpretations, which
/// read the builtins.
fn rewrite_cpu_math(cx: &mut Cx, mb: &mut ModuleBuilder) {
    let mut i = 0;
    while i < mb.m.functions.len() {
        let mut f = std::mem::take(&mut mb.m.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        ir::visit::expand(&mut body, &mut |s, out| rewrite_math(cx, mb, &mut f, s, out));
        f.body = body;
        mb.m.functions[i] = f;
        i += 1;
    }
    // Vectors of other components than f32s compute a component at a time on the CPU.
    ir::scalarize::scalarize_vectors(&mut mb.m);
}

fn rewrite_cpu_math_in(cx: &mut Cx, mb: &mut ModuleBuilder, indices: &[usize]) {
    for &i in indices {
        let mut f = std::mem::take(&mut mb.m.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        ir::visit::expand(&mut body, &mut |s, out| rewrite_math(cx, mb, &mut f, s, out));
        f.body = body;
        mb.m.functions[i] = f;
    }
}

/// `s` into `out`; a transcendental builtin it computes becomes a call to std's (a call per
/// component, for a vector).
fn rewrite_math(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    f: &mut ir::Function,
    s: ir::Stmt,
    out: &mut ir::Block,
) {
    if let ir::Stmt::Let(v, ir::Expr::Builtin(op, args)) = &s
        && let Some(func) = cpu_math_lang(*op).and_then(|l| cx.checked.program.lang_fn(l))
    {
        let callee = cx.instance(mb, InstanceKey::plain(func, Vec::new()), None);
        let ty = f.value_ty(*v);
        let f32 = mb.m.types.f32();
        let e = if let &ir::TypeDef::Vector(ir::Scalar::F32, n) = mb.m.types.get(ty) {
            let comps = (0..u32::from(n))
                .map(|c| {
                    let parts = args
                        .iter()
                        .map(|&a| ir::Arg::Value(f.let_(out, f32, ir::Expr::Extract(a, c))))
                        .collect();
                    f.let_(out, f32, ir::Expr::Call(callee, parts))
                })
                .collect();
            ir::Expr::Construct(ty, comps)
        } else {
            ir::Expr::Call(callee, args.iter().map(|&a| ir::Arg::Value(a)).collect())
        };
        out.push(ir::Stmt::Let(*v, e));
    } else {
        out.push(s);
    }
}

/// The most values an export returns (WASM's multi-value results, each a number).
const MAX_EXPORT_VALUES: usize = 64;

/// How many values a value of type `t` crosses the WASM boundary as, if it can as an export's
/// result: one for a number or a `bool`, a vector's or a matrix's components, and its parts'
/// for a struct, a tuple or an array of those. Not an enum, nor a type the language or std
/// gives a meaning (`Text`, `Vec`, ...): none crosses as its bytes.
fn export_values(p: &wrela_sema::program::Program, t: TyId) -> Option<usize> {
    match p.types.kind(t) {
        TyKind::Bool | TyKind::Int(_) | TyKind::Float(_) => Some(1),
        TyKind::Vec(_, n) => Some(usize::from(*n)),
        TyKind::Mat(c, r) => Some(usize::from(*c) * usize::from(*r)),
        TyKind::Array(e, n) if *n > 0 => Some(export_values(p, *e)? * *n as usize),
        _ => p.plain_parts(t)?.into_iter().map(|e| export_values(p, e)).sum(),
    }
}
