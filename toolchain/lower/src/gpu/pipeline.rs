//! Parallel GPU pipeline lowering stages, instrumentation (fuel, debug bounds, tally), and
//! work/weight budget diagnostics (§18.11).

use super::entry::{
    iface_consts, non_filtering, prepare_compute, prepare_render, storage_buffers_per_stage_for,
};
use super::hoist::{MOST_SAME_WORK, hoist_same_for, hoisted_block_for};
use super::interface::Interface;
use super::{CachedPipeline, PipelineCache, PipelineKey, PipelineKind, PipelineOut, UniformOut};
use crate::{Cx, ModuleBuilder};
use std::sync::Arc;
use wrela_abi::manifest::ResourceBinding;
use wrela_diag::{Diagnostic, Span, codes};
use wrela_ir as ir;

// ---- GPU side: pipelines ------------------------------------------------------------------------

/// One pipeline progressing through the parallel lowering stages: prepared on the frontend
/// thread (using `&Checked`), then flattened, verified, analyzed and instrumented in parallel
/// across cores. Strict pipelines briefly re-enter the frontend thread between parallel flatten
/// passes only to instantiate `std::math` replacements.
pub(crate) struct PipelineState {
    pub name: String,
    pub label: String,
    pub mb: ModuleBuilder,
    pub uniform_res: Option<ir::ResourceId>,
    pub kind: PipelineKind,
    pub uniform: Option<UniformOut>,
    pub bindings: Vec<ResourceBinding>,
    pub key: PipelineKey,
    pub sites: Vec<Span>,
    pub targets: Vec<ir::RenderTarget>,
    pub target: wrela_abi::Target,
    pub emit: bool,
    pub debug: bool,
    pub exact: bool,
    pub tally: bool,
    pub few: bool,
    pub hoist: bool,
    pub code: u32,
    pub checked: ir::Result<()>,
    pub folded_branch: bool,
    pub work: Vec<Option<u64>>,
    pub unbounded: Vec<Option<Span>>,
    pub weight: u64,
    pub same: Vec<ir::same::SameWork>,
    pub same_as_written: Option<Vec<ir::same::SameWork>>,
    pub few_calls: Vec<Vec<ir::same::FewInputs>>,
    pub costly: Vec<ir::rates::Costly>,
    pub copies: Vec<ir::opt::Copied>,
    pub hoisted: Vec<ir::hoist::Hoisted>,
    pub quiet: std::collections::HashSet<Span>,
    pub heavy: Vec<ir::rates::HeavyCall>,
    pub diags: Vec<Diagnostic>,
    pub uncounted: Vec<(Span, String, u64)>,
    pub static_cost: Option<wrela_abi::manifest::StaticCost>,
    pub cache_key: Option<String>,
    pub cache_key_coded: Option<String>,
}

/// Restores a pipeline from a persistent cache hit, bypassing all GPU optimization and shader
/// emission stages.
pub(crate) fn from_cached(
    st: PipelineState,
    cached: CachedPipeline,
) -> (PipelineOut, Vec<(Span, String, u64)>) {
    let instances = st.mb.fn_instances();
    let strict = st.mb.m.strict;
    let mut module = ir::Module::default();
    module.strict = strict;
    if let Some(types) = cached.hoisted_types {
        module.types = types;
    }
    let mut uncounted = Vec::new();
    if let Some(most) = cached.uncounted_most
        && let Some(&at) = st.sites.first()
    {
        uncounted.push((at, st.name.clone(), most));
    }
    let out = PipelineOut {
        name: st.name,
        module,
        kind: st.kind,
        uniform: cached.uniform,
        bindings: cached.bindings,
        key: st.key,
        sites: st.sites,
        debug_flag: cached.debug_flag,
        targets: st.targets,
        instances,
        work: cached.work,
        unbounded: cached.unbounded,
        weight: cached.weight,
        same: cached.same,
        few: Vec::new(),
        costly: cached.costly,
        copies: cached.copies,
        standin: None,
        stands_in: false,
        hoisted: cached.hoisted,
        static_cost: cached.static_cost,
        pre_emitted: Some(cached.shader),
    };
    (out, uncounted)
}

/// Whether `st` is eligible to read from or populate the persistent pipeline cache.
pub(crate) fn cache_eligible(st: &PipelineState) -> bool {
    st.emit && !st.debug && !st.few
}

/// Prepares one pipeline on the frontend thread: lowers its entry points and reachable MIR to IR
/// and checks recursion, workgroup rules and uniformity.
pub(crate) fn prepare_pipeline(
    cx: &mut Cx,
    key: &PipelineKey,
    iface: Arc<Interface>,
    sites: Vec<Span>,
    targets: Vec<ir::RenderTarget>,
    code: u32,
) -> Option<PipelineState> {
    let consts = iface_consts(&iface, key);
    let prepared = match key {
        PipelineKey::Compute { .. } => prepare_compute(cx, iface.clone(), consts),
        PipelineKey::Render { state, .. } => {
            prepare_render(cx, iface.clone(), consts, state.depth.compare)
        }
    }?;
    if wrela_diag::has_errors(&cx.diags) {
        return None;
    }
    let (mb, name, label, kind, uniform, bindings) = prepared;
    let uniform_res = mb.gpu.as_ref().and_then(|g| g.uniform);
    Some(PipelineState {
        name,
        label,
        mb,
        uniform_res,
        kind,
        uniform,
        bindings,
        key: key.clone(),
        sites,
        targets,
        target: cx.data.target,
        emit: cx.emit,
        debug: cx.data.debug,
        exact: cx.data.exact,
        tally: cx.data.tally,
        few: cx.data.few,
        hoist: cx.hoist,
        code,
        checked: Ok(()),
        folded_branch: false,
        work: Vec::new(),
        unbounded: Vec::new(),
        weight: 0,
        same: Vec::new(),
        same_as_written: None,
        few_calls: Vec::new(),
        costly: Vec::new(),
        copies: Vec::new(),
        hoisted: Vec::new(),
        quiet: std::collections::HashSet::new(),
        heavy: Vec::new(),
        diags: Vec::new(),
        uncounted: Vec::new(),
        static_cost: None,
        cache_key: None,
        cache_key_coded: None,
    })
}

/// Parallel stage 1: pre-flatten verification, weight/work/budget checks, first GPU flatten and
/// uniform-work hoisting (and check-only analysis when `!emit`).
pub(crate) fn pipeline_stage1(st: &mut PipelineState) {
    st.checked = ir::verify(&st.mb.m);
    st.quiet = ir::rates::budgeted(&st.mb.m);
    if st.checked.is_ok() {
        for e in &st.mb.m.entry_points {
            st.weight = st.weight.saturating_add(ir::work::weight(&st.mb.m, e.function));
        }
        for (i, f) in st.mb.m.functions.iter().enumerate() {
            if let Some(ir::Budget { weight: Some(most), at, .. }) = f.budget {
                let w = ir::work::weight(&st.mb.m, ir::FuncId(i as u32));
                if w > most {
                    over_weight_budget_in(&mut st.diags, &f.name, w, most, at);
                }
            }
        }
        if st.few {
            let name = |id: ir::FuncId| match st.mb.source_names.get(&id) {
                Some(n) => n.clone(),
                None => untagged(&st.mb.m.functions[id.index()].name),
            };
            st.few_calls = ir::same::few_input_calls(&st.mb.m, FEW_INPUTS_LEAST, &name);
        }
        let (each, breaches) = ir::work::module_work(&st.mb.m);
        for b in &breaches {
            over_work_budget_in(&mut st.diags, b);
        }
        st.unbounded =
            each.iter().map(|w| if w.work.is_none() { w.unbounded } else { None }).collect();
        st.work = each.into_iter().map(|w| w.work).collect();
        st.heavy = ir::rates::heavy_calls(&st.mb.m, &st.work);
    }
    if st.emit {
        st.mb.m.exact = st.exact || st.mb.m.strict;
        let mut folded_branch = false;
        let hoist = st.hoist;
        let debug = st.debug;
        let uniform = st.uniform_res;
        let mut hoisted = Vec::new();
        st.checked = st
            .checked
            .clone()
            .and_then(|()| {
                folded_branch = ir::opt::flatten_gpu_folded(&mut st.mb.m)?;
                Ok(())
            })
            .map(|()| hoisted = hoist_same_for(hoist, debug, &mut st.mb.m, uniform));
        st.folded_branch = folded_branch;
        st.hoisted = hoisted;
    } else if st.checked.is_ok() {
        let mut flat = st.mb.m.clone();
        if ir::opt::flatten_gpu(&mut flat)
            .map(|()| {
                hoist_same_for(st.hoist, st.debug, &mut flat, st.uniform_res);
            })
            .and_then(|()| ir::gpu_memory::lay_out_gpu_memory(&mut flat))
            .is_ok()
        {
            st.weight = written_weight(&flat);
            st.same = ir::same::same_work(&flat, MOST_SAME_WORK + 1);
            st.copies = ir::opt::read_only_copies(&flat, ir::opt::MOST_COPIED_BYTES);
            st.costly = ir::rates::costly_loops(&flat, &st.quiet, &st.heavy);
        }
    }
}

/// Parallel stage 3 (strict pipelines only): flatten after `make_strict`, and record
/// `same_as_written` before `strict_divisions` when the target divides via std.
pub(crate) fn pipeline_stage3_strict(st: &mut PipelineState, divides_by_std: bool) {
    if !st.emit || !st.mb.m.strict || st.checked.is_err() {
        return;
    }
    st.checked = ir::opt::flatten_gpu(&mut st.mb.m);
    if st.checked.is_ok() && divides_by_std {
        st.same_as_written = Some(ir::same::same_work(&st.mb.m, MOST_SAME_WORK + 1));
    }
}

/// Parallel stage 5: optional third flatten after `strict_divisions`, GPU memory layout,
/// post-flatten verification and work/same/copy/costly analysis, plus fuel/debug/tally
/// instrumentation and optional parallel shader emission + cache store.
pub(crate) fn pipeline_stage5_finish(
    mut st: PipelineState,
    divides_by_std: bool,
    cache: Option<&dyn PipelineCache>,
) -> (Option<PipelineOut>, Vec<Diagnostic>, Vec<(Span, String, u64)>) {
    if st.emit && st.mb.m.strict && divides_by_std && st.checked.is_ok() {
        st.checked = ir::opt::flatten_gpu(&mut st.mb.m);
    }
    if st.emit {
        st.checked = st
            .checked
            .and_then(|()| ir::gpu_memory::lay_out_gpu_memory(&mut st.mb.m))
            .map(|()| {
                let _ = crate::pack_bindings::pack_module_bindings(&mut st.mb.m);
            })
            .and_then(|()| ir::verify(&st.mb.m));
        if st.checked.is_ok() {
            let (flat_each, _) = ir::work::module_work(&st.mb.m);
            let lost =
                flat_each.iter().zip(&st.work).any(|(fw, pre)| pre.is_some() && fw.work.is_none());
            if lost && let Some(f) = ir::endless_loop(&st.mb.m) {
                st.checked = Err(ir::Error::internal(format!(
                    "a loop of `{f}` has no break, return or trap left, where its source's work \
                     had a bound: a pass erased its exit"
                )));
            }
            for (idx, fw) in flat_each.into_iter().enumerate() {
                let Some(slot) = st.work.get_mut(idx) else { continue };
                match (*slot, fw.work) {
                    (_, None) if st.mb.m.strict => {
                        *slot = None;
                        if let Some(u) = st.unbounded.get_mut(idx) {
                            *u = fw.unbounded;
                        }
                    }
                    // The flattened code is the code that runs: its count is the kernel's
                    // bound. (The source's count, before inlining, follows branches the
                    // flattening folds away and work whose result nothing reads: `cull_bricks`'
                    // octant tests behind `steep(f)`, a steepness of one; a one-part field's
                    // `pruned` ranges where only its `live` is read.)
                    (_, Some(w)) if st.mb.m.strict => {
                        *slot = Some(w);
                        if let Some(u) = st.unbounded.get_mut(idx) {
                            *u = None;
                        }
                    }
                    (pre, Some(w)) if st.folded_branch => {
                        *slot = Some(pre.map_or(w, |pre| pre.min(w)));
                        if let Some(u) = st.unbounded.get_mut(idx) {
                            *u = None;
                        }
                    }
                    _ => {}
                }
            }
        }
        if st.checked.is_ok() {
            st.weight = written_weight(&st.mb.m);
            st.same = match st.same_as_written.take() {
                Some(same) => same,
                None => ir::same::same_work(&st.mb.m, MOST_SAME_WORK + 1),
            };
            st.copies = ir::opt::read_only_copies(&st.mb.m, ir::opt::MOST_COPIED_BYTES);
            st.costly = ir::rates::costly_loops(&st.mb.m, &st.quiet, &st.heavy);
            st.static_cost = Some(ir::work::static_cost(&st.mb.m));
            for nan in ir::ranges::find_definite_nans(&st.mb.m) {
                let at = nan.at.or_else(|| st.sites.first().copied()).unwrap_or_else(|| Span {
                    file: wrela_diag::FileId(0),
                    start: 0,
                    end: 0,
                });
                let d = Diagnostic::new(
                    codes::E0715,
                    at,
                    format!(
                        "`{}` definitely produces NaN or divides by zero: {}",
                        st.name, nan.detail
                    ),
                )
                .with_help(
                    "guard the operand with `max`, `clamp`, or a branch before the operation",
                );
                st.diags.push(d);
            }
        }
        if std::env::var("WRELA_DUMP_IR").as_deref() == Ok("gpu") {
            eprintln!("// {}\n{}", st.label, ir::print::print(&st.mb.m));
        }
        if std::env::var("WRELA_DUMP_IR").as_deref() == Ok("work") {
            for (k, e) in st.mb.m.entry_points.iter().enumerate() {
                let all = ir::work::work_by_function(&st.mb.m, e.function);
                let sum: u64 = all.iter().map(|r| r.2).sum();
                let bound = st.work.get(k).copied().flatten();
                eprintln!("work {} `{}`: bound {bound:?}, by function {sum}", st.label, e.name);
                for (f, times, w) in all.iter().take(25) {
                    let pct = 100.0 * *w as f64 / sum.max(1) as f64;
                    let n = &st.mb.m.functions[f.index()].name;
                    eprintln!("  {w:>10} {pct:5.1}% {times:>8}x {n}");
                }
            }
        }
    }
    if let Err(e) = st.checked {
        st.diags.push(Diagnostic::internal(format!("the IR for `{}` is malformed: {e}", st.label)));
        return (None, st.diags, st.uncounted);
    }
    if wrela_diag::has_errors(&st.diags) {
        return (None, st.diags, st.uncounted);
    }
    let instances = st.mb.fn_instances();
    let uniform =
        hoisted_block_for(st.target, &mut st.mb.m, st.uniform_res, st.uniform, &st.hoisted);
    non_filtering(&st.mb.m, &mut st.bindings);
    let mut out = PipelineOut {
        name: st.name,
        module: st.mb.m,
        kind: st.kind,
        uniform,
        bindings: st.bindings,
        key: st.key,
        sites: st.sites,
        debug_flag: None,
        targets: st.targets,
        instances,
        work: st.work,
        unbounded: st.unbounded,
        weight: st.weight,
        same: st.same,
        few: st.few_calls,
        costly: st.costly,
        copies: st.copies,
        standin: None,
        stands_in: false,
        hoisted: st.hoisted,
        static_cost: st.static_cost,
        pre_emitted: None,
    };
    if st.emit {
        fuel_in(st.target, &mut st.diags, &mut st.uncounted, &mut out, st.code);
    }
    if st.debug && st.emit {
        debug_checks_in(st.target, &mut st.diags, &mut out, st.code);
    }
    if st.tally && st.emit {
        tally_in(st.target, &mut st.diags, &mut out, st.code);
    }
    let store_key = if out.debug_flag.is_some() || st.tally {
        st.cache_key_coded.as_deref()
    } else {
        st.cache_key.as_deref()
    };
    if let (Some(cache), Some(key)) = (cache, store_key)
        && st.diags.is_empty()
    {
        let uncounted_most = st.uncounted.first().map(|x| x.2);
        match cache.emit_and_put(key, &out, uncounted_most) {
            Some(Ok(pre)) => out.pre_emitted = Some(pre),
            Some(Err(msg)) => st.diags.push(Diagnostic::internal(msg)),
            None => {}
        }
    }
    (Some(out), st.diags, st.uncounted)
}

/// Fuel (`ir::fuel`, AGENTS.md rule 2, language.md §18.11): no lane runs away. A render
/// pipeline with a loop the count can't bound, or whose lanes' bound is past the line's work at
/// the warm clock ([`wrela_abi::TargetLimits::lane_line_work`]), has its loops charged against
/// that same ceiling ([`wrela_abi::TargetLimits::lane_fuel`]), and a lane that runs out sets its
/// flag (the debug flag's binding) to `code | ir::fuel::FUEL_BIT`. One bounded within the line's
/// work is left as written: so no lane of any draw does more than the line's work, which at an
/// idle clock holds a tile at most the device's idle slowdown times the line, ended by the guard
/// after the fact. One whose bound is past the line's work at the idle clock
/// ([`wrela_abi::TargetLimits::lane_idle_work`]) is named (W0016): the list to bring within it. A compute pipeline is
/// left as written: the host weighs each dispatch by its kernel's bound before it runs, and
/// refuses one with none. One with the machine's limit of storage buffers has no binding left
/// for the flag: an error.
fn fuel_in(
    target: wrela_abi::Target,
    diags: &mut Vec<Diagnostic>,
    uncounted: &mut Vec<(Span, String, u64)>,
    out: &mut PipelineOut,
    code: u32,
) {
    if let PipelineKind::Compute { .. } = out.kind {
        return;
    }
    let limits = target.limits();
    let (fuel, line, idle_work) =
        (limits.lane_fuel(), limits.lane_line_work(), limits.lane_idle_work());
    // The least of two bounds of the same work: counted as the program reads (`out.work`), and
    // as written, flattened, with what its constants compute worked out (a loop of constants
    // is a number in the shader, and costs a lane nothing). Each bounds a lane; flattening can
    // count more where it copies code.
    let (each, _) = ir::work::module_work(&out.module);
    let work: Vec<Option<u64>> = each
        .into_iter()
        .zip(out.work.iter().copied().chain(std::iter::repeat(None)))
        .map(|(e, w)| match (e.work, w) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        })
        .collect();
    if work.iter().all(|w| w.is_some_and(|w| w <= line)) {
        let most = work.iter().flatten().copied().max().unwrap_or(0);
        if most > idle_work
            && let Some(&at) = out.sites.first()
        {
            uncounted.push((at, out.name.clone(), most));
        }
        return;
    }
    let binding = flag_binding_for(target, out);
    let mut module = out.module.clone();
    // Whether fuel is added doesn't depend on the flag's binding: with none left, the error.
    if ir::fuel::add_fuel(&mut module, fuel, binding.unwrap_or(0), code).is_none() {
        return;
    }
    let Some(binding) = binding else {
        diags.push(Diagnostic::internal(format!(
            "`{}`'s work a lane isn't bounded within its fuel ({fuel}), and it binds the machine's \
             limit of storage buffers, so there's no binding left for the flag its loops set when \
             a lane runs out: bind one fewer buffer",
            out.name
        )));
        return;
    };
    match ir::verify(&module) {
        Ok(()) => {
            out.module = module;
            out.debug_flag = Some(binding);
        }
        Err(e) => diags
            .push(Diagnostic::internal(format!("fuel for `{}` made malformed IR: {e}", out.name))),
    }
}

/// A counting build's tally of the work each invocation of `out` does, into its words of the
/// debug flag's buffer (`ir::tally`), for pipeline `code` (from 1).
fn tally_in(
    target: wrela_abi::Target,
    diags: &mut Vec<Diagnostic>,
    out: &mut PipelineOut,
    code: u32,
) {
    let Some(binding) = out.debug_flag.or_else(|| flag_binding_for(target, out)) else {
        diags.push(Diagnostic::internal(format!(
            "`{}` binds the machine's limit of storage buffers, so a counting build has no binding \
             left for its tally: bind one fewer buffer",
            out.name
        )));
        return;
    };
    let mut module = out.module.clone();
    if !ir::tally::add_tally(&mut module, binding, code) {
        return;
    }
    match ir::verify(&module) {
        Ok(()) => {
            out.module = module;
            out.debug_flag = Some(binding);
        }
        Err(e) => diags.push(Diagnostic::internal(format!(
            "the tally of `{}` made malformed IR: {e}",
            out.name
        ))),
    }
}

/// A debug build's bounds checks (`ir::bounds`), whose flag is pipeline number `code` (from
/// 1). A pipeline that already has the machine's limit of storage buffers isn't checked.
fn debug_checks_in(
    target: wrela_abi::Target,
    diags: &mut Vec<Diagnostic>,
    out: &mut PipelineOut,
    code: u32,
) {
    let Some(binding) = flag_binding_for(target, out) else { return };
    if ir::bounds::add_checks(&mut out.module, binding, code).is_none() {
        return;
    }
    match ir::verify(&out.module) {
        Ok(()) => out.debug_flag = Some(binding),
        Err(e) => diags.push(Diagnostic::internal(format!(
            "the bounds checks for `{}` made malformed IR: {e}",
            out.name
        ))),
    }
}

/// The binding a pipeline's flag (`fuel`'s, `debug_checks`') takes, the one after its last;
/// `None` when it already binds the machine's limit of storage buffers, leaving none for it.
fn flag_binding_for(target: wrela_abi::Target, out: &PipelineOut) -> Option<u32> {
    let storage = out.bindings.iter().filter(|b| b.kind.is_buffer()).count()
        + usize::from(out.uniform.as_ref().is_some_and(|u| u.storage));
    if storage >= storage_buffers_per_stage_for(target) {
        return None;
    }
    let used =
        out.bindings.iter().map(|b| b.binding).chain(out.uniform.as_ref().map(|u| u.binding));
    Some(used.max().map_or(0, |b| b + 1))
}

/// A function's IR name without the `_<n>` and `_d<n>` tags lowering gives each instance and
/// derivation (`Placed_F_seen_63_d3` is `Placed_F_seen`).
fn untagged(name: &str) -> String {
    let mut n = name;
    while let Some((head, tail)) = n.rsplit_once('_') {
        let digits = tail.strip_prefix('d').unwrap_or(tail);
        if head.is_empty() || digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
            break;
        }
        n = head;
    }
    n.to_string()
}

/// A flattened module's weight (§18.11): its entry points' statements with each call to a
/// function it keeps written out, as a browser's shader compiler writes them.
fn written_weight(m: &ir::Module) -> u64 {
    m.entry_points.iter().fold(0u64, |w, e| w.saturating_add(ir::work::weight(m, e.function)))
}

/// The least work an invocation's calls to one function, with few numbers that vary, must do
/// for `wrela pipelines` to show them (§18.13): a table read costs about 20.
pub const FEW_INPUTS_LEAST: u64 = 100;

/// E0710 for a function's weight over its `@budget(weight: n)` (§18.11), once.
fn over_weight_budget_in(diags: &mut Vec<Diagnostic>, name: &str, w: u64, most: u64, at: Span) {
    if diags.iter().any(|d| d.code == codes::E0710 && d.span() == Some(at)) {
        return;
    }
    let name = match name.rsplit_once('_') {
        Some((head, tail)) if !head.is_empty() && tail.chars().all(|c| c.is_ascii_digit()) => head,
        _ => name,
    };
    diags.push(
        Diagnostic::new(
            codes::E0710,
            at,
            format!("`{name}` weighs {w} with every call written out, over its budget of {most}"),
        )
        .with_note("a browser's shader compiler copies a function into each place it's called, so a big function called from many places weighs each time (§18.11)")
        .with_help("call the big functions from fewer places (once in a loop, not once a step), or raise the budget"),
    );
}

/// E0710: a function over its `@budget` (§18.11), once for each `@budget` however many
/// pipelines reach it.
fn over_work_budget_in(diags: &mut Vec<Diagnostic>, b: &ir::work::Breach) {
    if diags.iter().any(|d| d.code == codes::E0710 && d.span() == Some(b.at)) {
        return;
    }
    let plain = |n: &str| match n.rsplit_once('_') {
        Some((head, tail)) if !head.is_empty() && tail.chars().all(|c| c.is_ascii_digit()) => {
            head.to_string()
        }
        _ => n.to_string(),
    };
    let name = plain(&b.function);
    let mut d = match b.work {
        Some(w) => Diagnostic::new(
            codes::E0710,
            b.at,
            format!("`{name}` can do {w} work in one call, over its budget of {}", b.budget),
        ),
        None => Diagnostic::new(
            codes::E0710,
            b.at,
            format!(
                "`{name}`'s work has no bound, so it can't be held to its budget of {}",
                b.budget
            ),
        ),
    };
    if let Some(at) = b.unbounded {
        d = d.with_secondary(at, "this loop has no exit the count is sure of");
    }
    if !b.biggest.is_empty() {
        let parts: Vec<String> =
            b.biggest.iter().map(|(n, w)| format!("`{}` {w}", plain(n))).collect();
        d = d.with_note(format!("the calls that do the most of it: {}", parts.join(", ")));
    }
    d = d.with_note("work is counted from the code, the costlier side of each branch it can't decide and each pass of a loop: about one 32-bit operation on one invocation a unit (§18.11)");
    d = d.with_help(match b.work {
        Some(_) => "skip the costly calls where they can't matter (a test of a bound round them), or raise the budget",
        None => "give the loop a constant most passes: `for i in 0..64 { if done { break } ... }`",
    });
    diags.push(d);
}
