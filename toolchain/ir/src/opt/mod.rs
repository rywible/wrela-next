//! Flattening for GPU modules: every call inlined, reads of uniform data forwarded to the
//! uniform itself, and dead code removed.
//!
//! Why: a field's numbers arrive as one uniform block (D-070), and fields are built of small
//! methods that take the field by value. Emitted as is, each call copies its part of the
//! uniform into a function-local variable, and a loop over an array of parts (the grazer's
//! legs) indexes a private copy of the array. GPU compilers keep such copies in slow memory:
//! the grazer ran 19× slower than spike 01's hand-written kernel, which reads `G.parts[i]`
//! straight from the uniform. After flattening, the compiled kernel reads the uniform the same
//! way. The shader writers pass no pointers into uniform memory to functions (WGSL, which the
//! compiler once wrote, couldn't), which is why this inlines rather than passing places.
//!
//! GPU code has no recursion (E0600), so inlining terminates. Only GPU modules are flattened;
//! CPU code inlines small functions and those called from one place ([`inline_cpu`]).
//!
//! A function that takes no uniform data stays a call, when it's big (`outlined`): it takes
//! only scalars and vectors, so a call copies nothing slow, and its body appears once in the
//! WGSL rather than once per caller. That's what keeps nested derivations small (AC12): value
//! noise's derived versions are called from every octave, every gradient component and every
//! interval of a field.


mod const_fold;
mod cse;
mod dce;
mod if_convert;
mod inline;
mod locals;
mod range_simplify;

pub(crate) use cse::{cse, cse_gpu};
pub use dce::KEEP_BYTES;
pub(crate) use dce::dce;
pub(crate) use inline::{callee_order, size_of};
pub use inline::{clear_inline_cache, flattened_copy, inline_cache_len, inline_cpu};
pub(crate) use locals::address_taken;
pub use locals::{Copied, MOST_COPIED_BYTES, read_only_copies};

use const_fold::fold_constant_branches;
use dce::{compact_locals, drop_dead_values, keep_reachable, sink_values};
use if_convert::{collapse_rebuilds, if_convert};
use inline::{folded_fits, inline_all, outlined, retain_reached};
use locals::{
    Split, forward, forward_extracts, forward_stores, narrow_loads, promote, reuse_loads,
    scalarize_unit_enums, simplify_select_cmp, split_locals,
};
use range_simplify::range_simplify;

use crate::*;
/// Flattens a GPU module (see the module docs).
pub fn flatten_gpu(m: &mut Module) -> Result<()> {
    flatten_gpu_folded(m).map(|_| ())
}

/// Flattens a GPU module and reports whether constant-branch folding erased any dead branch.
pub fn flatten_gpu_folded(m: &mut Module) -> Result<bool> {
    let mut keep = outlined(m);
    let mut folded_branch = false;
    // Outlining is decided by size, and a pipeline's constants fold only once inlined: dead
    // option code would push a kernel over the limit and turn its helpers into calls (a spike's
    // kernel ran 5.33 ms as calls, 4.51 inlined). Where the first decision keeps calls, the
    // module is inlined whole on a copy, its constants and the branches on them folded, and
    // measured again: within the limit, every call is inlined.
    if keep.iter().any(|&k| k) && folded_fits(m)? {
        keep = vec![false; m.functions.len()];
    }
    inline_all(m, &keep)?;
    // The calls left are to the kept functions, which take values: only a store writes a
    // local. The entry points and the kept functions they reach are kept (and optimized).
    keep_reachable(m, &keep);
    let wprof = crate::pgo::Wprof::load_active();
    for i in 0..m.functions.len() {
        let mut f = std::mem::take(&mut m.functions[i]);
        crate::unroll::unroll(m, &mut f);
        // A large struct local is a local per field, so a copy of a uniform with a field
        // changed (`form.only(mask)`) reads the fields it didn't change where they lie.
        split_locals(m, &mut f, Split::Gpu);
        scalarize_unit_enums(m, &mut f);
        forward(m, &mut f);
        // A struct rebuilt from its split fields and taken apart again is those fields; what
        // they read, read where it lies too.
        forward_extracts(m, &mut f);
        forward(m, &mut f);
        promote(m, &mut f);
        forward_stores(m, &mut f);
        dce(&mut f);
        // A value built and passed through locals reaches its uses only now: a part taken of
        // it is that part, and a read-only aggregate loaded whole and only taken apart is read
        // part by part where used (E0713: a 976-byte field read from a buffer by index).
        forward_extracts(m, &mut f);
        narrow_loads(m, &mut f);
        dce(&mut f);
        // Phase 0 (SSA-first): promote whole-access control-flow locals into Structured SSA
        // (`If::results`, `Loop::iter_args`, `Loop::results`) *before* constant folding,
        // range simplification, branch folding, CSE, and if-conversion so all downstream
        // passes operate natively on SSA values.
        let mut ssa_changed = crate::ssa::promote_to_ssa(m, &mut f);
        // What's computed from constants is computed now, once (§18.13), and branches settled by
        // constants (e.g. build-time proven `FieldFacts`) are erased to fixpoint so cascading
        // dead paths and unused verifier/fallback branches vanish completely.
        for _ in 0..4 {
            let mut changed = crate::const_fold::fold_constants(m, &mut f);
            if range_simplify(m, &mut f) {
                changed = true;
            }
            if fold_constant_branches(m, &mut f) {
                folded_branch = true;
                forward_stores(m, &mut f);
                forward_extracts(m, &mut f);
                changed = true;
            }
            if !changed {
                break;
            }
            dce(&mut f);
        }
        // A table of constants read at a worked-out index is read where the module keeps it,
        // not built in each invocation's memory (§18.13).
        if crate::const_fold::keep_tables(m, &mut f) {
            dce(&mut f);
        }
        collapse_rebuilds(&mut f);
        cse_gpu(m, &mut f);
        dce(&mut f);
        if_convert(m, &mut f);
        if simplify_select_cmp(&mut f) {
            if fold_constant_branches(m, &mut f) {
                folded_branch = true;
            }
        }
        cse_gpu(m, &mut f);
        dce(&mut f);
        // Again, for what the passes since made of locals and copies (`narrow_loads`); a part
        // read whole into a local (an array a method indexes) is read where it lies too.
        forward_extracts(m, &mut f);
        narrow_loads(m, &mut f);
        forward(m, &mut f);
        narrow_loads(m, &mut f);
        dce(&mut f);
        // Catch any remaining locals made promotable by `narrow_loads` / `forward`, then run
        // rate lifting, ray-invariant lifting, and fuel-bounded E-Graph execution optimization.
        ssa_changed |= crate::ssa::promote_to_ssa(m, &mut f);
        let kprof = wprof.as_deref().and_then(|p| p.kernel(&f.name));
        let eg_iters = wprof
            .as_deref()
            .map(|p| p.egraph_iters_for(&f.name))
            .unwrap_or(crate::egraph::MAX_ITERS);
        let licm_hoisted = crate::rates_opt::hoist_loop_invariants_fn(m, &mut f);
        let rl_stats = crate::ray_lift::lift_ray_invariants(m, &mut f);
        let stab_stats = crate::egraph::optimize_stability(m, &mut f);
        let eg_stats = crate::egraph::optimize_execution_with_iters(m, &mut f, eg_iters);
        let erased_guards = erase_proven_refinement_guards(m, &mut f);
        if ssa_changed
            || licm_hoisted > 0
            || rl_stats.dots_lifted > 0
            || rl_stats.mats_lifted > 0
            || stab_stats.blocks_rewritten > 0
            || eg_stats.blocks_rewritten > 0
            || erased_guards > 0
        {
            cse_gpu(m, &mut f);
            dce(&mut f);
        }
        // Occupancy-aware live-range rematerialization guided by live `.wprof` + `wrela-sim` oracle.
        let _rp = crate::reg_pressure::schedule_register_pressure_pgo(m, &mut f, kprof);
        // Last: the calls left are the ones a browser's compiler writes out at each place.
        crate::merge_calls::merge_calls(m, &mut f);
        m.functions[i] = f;
    }
    // Drop outlined helpers whose only call sites were erased by constant-branch folding / DCE.
    let roots = m.entry_points.iter().map(|e| e.function.index()).collect();
    let remap = retain_reached(m, roots);
    for e in &mut m.entry_points {
        e.function = FuncId(remap[e.function.index()].expect("an entry point is kept"));
    }
    Ok(folded_branch)
}

/// Phase 11 (§18): Erased zero-cost refinement guard elimination on relaxed GPU shaders.
/// Uses `ValueFactMap` (`unit_norm`, `non_nan`, `[lo, hi]`) to erase provably redundant
/// `normalize(v)`, `saturate(x)`, and `clamp(x, a, b)` calls across the function body.
fn erase_proven_refinement_guards(m: &Module, f: &mut Function) -> usize {
    if m.exact {
        return 0;
    }
    let mut has_candidate = false;
    let mut has_clamp = false;
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(_, Expr::Builtin(b, _)) = s {
            match b {
                Builtin::Normalize | Builtin::Saturate => has_candidate = true,
                Builtin::Clamp => {
                    has_candidate = true;
                    has_clamp = true;
                }
                _ => {}
            }
        }
    });
    if !has_candidate {
        return 0;
    }
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.as_slice())
        .unwrap_or(&[]);
    let facts = crate::facts::ValueFactMap::analyze(m, f, inputs);
    let const_f: Vec<Option<f64>> = if has_clamp {
        let mut cf = vec![None; f.values.len()];
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Let(v, Expr::Const(Const::F32(x))) = s
                && x.is_finite()
            {
                cf[v.index()] = Some(f64::from(*x));
            }
        });
        cf
    } else {
        Vec::new()
    };

    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut count = 0usize;
    visit::walk(&f.body, &mut |s| {
        let Stmt::Let(v, Expr::Builtin(b, args)) = s else { return };
        match (b, args.as_slice()) {
            (Builtin::Normalize, [x]) if facts.get(*x).float_domain.unit_norm => {
                if rename[v.index()].replace(*x).is_none() {
                    count += 1;
                }
            }
            (Builtin::Saturate, [x]) => {
                let fd = facts.get(*x).float_domain;
                if fd.non_nan && fd.non_inf && fd.lo >= 0.0 && fd.hi <= 1.0 {
                    if rename[v.index()].replace(*x).is_none() {
                        count += 1;
                    }
                }
            }
            (Builtin::Clamp, [x, lo_v, hi_v]) => {
                let fd = facts.get(*x).float_domain;
                if fd.non_nan
                    && fd.non_inf
                    && let (Some(lo), Some(hi)) = (
                        const_f.get(lo_v.index()).copied().flatten(),
                        const_f.get(hi_v.index()).copied().flatten(),
                    )
                    && lo <= hi
                    && fd.lo >= lo
                    && fd.hi <= hi
                {
                    if rename[v.index()].replace(*x).is_none() {
                        count += 1;
                    }
                }
            }
            _ => {}
        }
    });
    if count == 0 {
        return 0;
    }
    let resolve = |mut v: ValueId| -> ValueId {
        for _ in 0..32 {
            match rename.get(v.index()).copied().flatten() {
                Some(next) if next != v => v = next,
                _ => break,
            }
        }
        v
    };
    visit::walk_mut(&mut f.body, &mut |s| {
        s.for_each_value_mut(&mut |v| *v = resolve(*v));
    });
    count
}


/// A CPU function's clean-up after inlining: its struct locals split, parts read through, loads
/// that read what's known reused, and what nothing uses dropped.
pub(super) fn tidy(m: &Module, f: &mut Function) {
    split_locals(m, f, Split::Cpu);
    scalarize_unit_enums(m, f);
    forward_extracts(m, f);
    reuse_loads(m, f);
    simplify_select_cmp(f);
    // Merging is safe where a merged expression could trap: the first, which is kept, runs
    // before any of the others.
    cse(f);
    drop_dead_values(m, f);
    sink_values(m, f);
    compact_locals(f);
}


#[cfg(test)]
mod tests {
    use super::*;
    use super::dce::retain_by_index;
    use super::inline::{CPU_SPREAD, CPU_SPREAD_LEAST, specialize_uniform_calls};
    use std::collections::HashMap;

    #[test]
    fn codegen_perf_compaction_keeps_order_indices_and_storage() {
        let mut items = vec!["a", "b", "c", "d", "e"];
        let ptr = items.as_ptr();
        let capacity = items.capacity();
        let remap = retain_by_index(&mut items, |i| i == 0 || i == 2 || i == 4);
        assert_eq!(items, ["a", "c", "e"]);
        assert_eq!(remap, [Some(0), None, Some(1), None, Some(2)]);
        assert_eq!(items.as_ptr(), ptr);
        assert_eq!(items.capacity(), capacity);
        assert_eq!(retain_by_index(&mut items, |_| false), [None; 3]);
        assert!(items.is_empty());
        assert_eq!(items.capacity(), 0);
        assert!(retain_by_index(&mut items, |_| true).is_empty());
    }

    /// A counted loop's exit test stays: the counter's range past the test (`i < n`) is not its
    /// range at the test, where it can be `n`. (A strict module is flattened again after its
    /// calls were merged into such loops, and its merged loops lost their tests to this: on
    /// 2026-11-25 a `solve_verts` kernel ran without end and stalled the M4's display.)
    #[test]
    fn a_counted_loop_keeps_its_exit_test() {
        let mut m = Module::default();
        let (u32t, boolt) = (m.types.u32(), m.types.bool());
        let mut f = Function::new("f", Vec::new(), None);
        let i = f.new_local("i", u32t);
        let mut body = Vec::new();
        let zero = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        body.push(Stmt::Store(Place::local(i), zero));
        let mut inner = Vec::new();
        let now = f.let_(&mut inner, u32t, Expr::Load(Place::local(i)));
        let n = f.let_(&mut inner, u32t, Expr::Const(Const::U32(2)));
        let done = f.let_(&mut inner, boolt, Expr::Binary(BinOp::Ge, now, n));
        inner.push(Stmt::If { cond: done, then: vec![Stmt::Break(Vec::new())], else_: Vec::new(), results: Vec::new() });
        // After the test, `i < 2` holds: a test of it there is settled.
        let after = f.let_(&mut inner, boolt, Expr::Binary(BinOp::Lt, now, n));
        inner.push(Stmt::Eval(Expr::Unary(UnOp::Not, after)));
        let mut continuing = Vec::new();
        let was = f.let_(&mut continuing, u32t, Expr::Load(Place::local(i)));
        let one = f.let_(&mut continuing, u32t, Expr::Const(Const::U32(1)));
        let next = f.let_(&mut continuing, u32t, Expr::Binary(BinOp::Add, was, one));
        continuing.push(Stmt::Store(Place::local(i), next));
        body.push(Stmt::Loop { body: inner, continuing, iter_args: Vec::new(), results: Vec::new() });
        body.push(Stmt::Return(None));
        f.body = body;
        range_simplify(&m, &mut f);
        let Some(Stmt::Loop { body, .. }) = f.body.iter().find(|s| matches!(s, Stmt::Loop { .. }))
        else {
            panic!("the loop is gone")
        };
        assert!(
            body.contains(&Stmt::Let(done, Expr::Binary(BinOp::Ge, now, n))),
            "the exit test was settled: {body:?}"
        );
        assert!(body.contains(&Stmt::Let(after, Expr::Const(Const::Bool(true)))), "{body:?}");
    }

    /// A dead chain through locals, as a run of `let`s makes it, goes in one pass; what the
    /// result needs stays.
    #[test]
    fn a_dead_chain_through_locals_goes_at_once() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let x_param = Param::value("x", f32t);
        let mut f = Function::new("f", vec![x_param], Some(f32t));
        let x = f.new_value(f32t);
        let mut body = vec![Stmt::Let(x, Expr::Param(0))];
        let mut prev = x;
        for i in 0..100 {
            let l = f.new_local(format!("v{i}"), f32t);
            body.push(Stmt::Store(Place::local(l), prev));
            let v = f.new_value(f32t);
            body.push(Stmt::Let(v, Expr::Load(Place::local(l))));
            let w = f.new_value(f32t);
            body.push(Stmt::Let(w, Expr::Binary(BinOp::Add, v, x)));
            prev = w;
        }
        body.push(Stmt::Return(Some(x)));
        f.body = body;
        dce(&mut f);
        assert_eq!(f.body, vec![Stmt::Let(x, Expr::Param(0)), Stmt::Return(Some(x))]);
        assert!(f.locals.is_empty());
    }

    /// Reaching a value through a local follows every store and its indices, including stores
    /// in branches and loops. Effects and control flow keep their operands independently.
    #[test]
    fn gpu_dead_graph_keeps_effects_control_and_index_dependencies() {
        let mut m = Module::default();
        let (f32t, u32t, boolt) = (m.types.f32(), m.types.u32(), m.types.bool());
        let array = m.types.intern(TypeDef::Array(f32t, 4));
        let mut f = Function::new("f", Vec::new(), Some(f32t));
        let dead = f.new_local("dead", array);
        let live = f.new_local("live", array);
        let held = f.new_local("held", f32t);
        let [x, spare, branch, loop_value, result, called] = [(); 6].map(|_| f.new_value(f32t));
        let [index, one, stored_index, dead_index] = [(); 4].map(|_| f.new_value(u32t));
        let cond = f.new_value(boolt);
        let at = |l, i| Place::local(l).with(Proj::Index(i));
        let branch_live = vec![
            Stmt::Let(branch, Expr::Binary(BinOp::Add, x, x)),
            Stmt::Store(at(live, one), branch),
        ];
        let loop_live = vec![
            Stmt::Let(loop_value, Expr::Load(at(live, index))),
            Stmt::Store(Place::local(held), loop_value),
            Stmt::Eval(Expr::Call(FuncId(0), vec![Arg::Place(Place::local(held))])),
            Stmt::Break(Vec::new()),
        ];
        let retained = vec![
            Stmt::Let(x, Expr::Const(Const::F32(2.0))),
            Stmt::Let(index, Expr::Const(Const::U32(0))),
            Stmt::Let(one, Expr::Const(Const::U32(1))),
            Stmt::Let(cond, Expr::Binary(BinOp::Lt, index, one)),
            Stmt::Let(stored_index, Expr::Binary(BinOp::WrappingAdd, index, one)),
            Stmt::Store(at(live, stored_index), x),
            Stmt::If { cond, then: branch_live, else_: Vec::new(), results: Vec::new() },
            Stmt::Loop { body: loop_live, continuing: Vec::new(), iter_args: Vec::new(), results: Vec::new() },
            Stmt::Let(called, Expr::Call(FuncId(0), vec![Arg::Value(x)])),
            Stmt::Store(Place::root(PlaceRoot::Resource(ResourceId(0))), x),
            Stmt::Let(result, Expr::Load(at(live, index))),
            Stmt::Return(Some(result)),
        ];
        f.body = retained.clone();
        f.body.splice(
            4..4,
            [
                Stmt::Let(spare, Expr::Binary(BinOp::Mul, x, x)),
                Stmt::Let(dead_index, Expr::Binary(BinOp::WrappingAdd, index, one)),
                Stmt::Store(at(dead, dead_index), spare),
            ],
        );
        let Some(Stmt::If { else_, .. }) = f.body.iter_mut().find(|s| matches!(s, Stmt::If { .. }))
        else {
            panic!("the branch")
        };
        else_.push(Stmt::Store(at(dead, dead_index), spare));
        dce(&mut f);
        // The dead local is removed, so the other locals' indices each shift by one.
        let mut expected = retained;
        visit::walk_mut(&mut expected, &mut |s| {
            s.for_each_place_mut(&mut |p| {
                if let PlaceRoot::Local(l) = &mut p.root {
                    l.0 -= 1;
                }
            });
        });
        assert_eq!(f.body, expected);
        assert_eq!(f.locals.len(), 2);
        assert_eq!(f.locals[0].name, "live");
        assert_eq!(f.locals[1].name, "held");
    }

    /// A `bool` local the loop's body stores late isn't known in its continuing block, which a
    /// `continue` before the store reaches too; one stored before the loop and not in it is.
    #[test]
    fn a_continue_keeps_a_local_unknown_in_the_continuing_block() {
        let mut m = Module::default();
        let boolt = m.types.bool();
        let param = Param::value("c", boolt);
        let mut f = Function::new("f", vec![param], None);
        let (flag, fixed) = (f.new_local("flag", boolt), f.new_local("fixed", boolt));
        let [c, yes, no, late, same] = [(); 5].map(|_| f.new_value(boolt));
        f.body = vec![
            Stmt::Let(c, Expr::Param(0)),
            Stmt::Let(no, Expr::Const(Const::Bool(false))),
            Stmt::Store(Place::local(flag), no),
            Stmt::Store(Place::local(fixed), no),
            Stmt::Loop {
                iter_args: Vec::new(),
                body: vec![
                    Stmt::If { cond: c, then: vec![Stmt::Continue(Vec::new())], else_: Vec::new(), results: Vec::new() },
                    Stmt::Let(yes, Expr::Const(Const::Bool(true))),
                    Stmt::Store(Place::local(flag), yes),
                ],
                continuing: vec![
                    Stmt::Let(late, Expr::Load(Place::local(flag))),
                    Stmt::Let(same, Expr::Load(Place::local(fixed))),
                ],
                results: Vec::new(),
            },
            Stmt::Return(None),
        ];
        fold_constant_branches(&m, &mut f);
        let Stmt::Loop { continuing, .. } = &f.body[4] else { panic!("{:?}", f.body) };
        assert_eq!(continuing[0], Stmt::Let(late, Expr::Load(Place::local(flag))));
        assert_eq!(continuing[1], Stmt::Let(same, Expr::Const(Const::Bool(false))));
    }

    /// A large branch whose sides compute the same expressions of different operands becomes
    /// those expressions computed once, of selected operands; one side's negation matches the
    /// other side's subtraction, as a subtraction from `-0.0`. A guard (one side empty) stays.
    #[test]
    fn a_large_branchs_sides_alike_are_computed_once() {
        const STEPS: usize = 20;
        let mut m = Module::default();
        let (f32t, boolt) = (m.types.f32(), m.types.bool());
        let param = |name: &str| Param::value(name, f32t);
        let mut f = Function::new("f", vec![param("x"), param("y")], Some(f32t));
        let (x, y, c) = (f.new_value(f32t), f.new_value(f32t), f.new_value(boolt));
        let (v, w) = (f.new_local("v", f32t), f.new_local("w", f32t));
        // if x > y { t = x; t = t * x + y (20 times); v = t; w = -(t * y) }
        // else { t = y; t = t * y + x (20 times); v = t; w = x - t * x }
        let mut side = |a: ValueId, b: ValueId, negate: bool| {
            let mut out = Vec::new();
            let mut t = a;
            for _ in 0..STEPS {
                let (prod, sum) = (f.new_value(f32t), f.new_value(f32t));
                out.push(Stmt::Let(prod, Expr::Binary(BinOp::Mul, t, a)));
                out.push(Stmt::Let(sum, Expr::Binary(BinOp::Add, prod, b)));
                t = sum;
            }
            out.push(Stmt::Store(Place::local(v), t));
            let (prod, r) = (f.new_value(f32t), f.new_value(f32t));
            out.push(Stmt::Let(prod, Expr::Binary(BinOp::Mul, t, b)));
            let last = match negate {
                true => Expr::Unary(UnOp::Neg, prod),
                false => Expr::Binary(BinOp::Sub, b, prod),
            };
            out.push(Stmt::Let(r, last));
            out.push(Stmt::Store(Place::local(w), r));
            out
        };
        let (then, else_) = (side(x, y, true), side(y, x, false));
        let guard = side(x, y, false);
        let out = f.new_value(f32t);
        f.body = vec![
            Stmt::Let(x, Expr::Param(0)),
            Stmt::Let(y, Expr::Param(1)),
            Stmt::Let(c, Expr::Binary(BinOp::Gt, x, y)),
            Stmt::If { cond: c, then, else_, results: Vec::new() },
            Stmt::If { cond: c, then: guard, else_: vec![], results: Vec::new() },
            Stmt::Let(out, Expr::Load(Place::local(w))),
            Stmt::Return(Some(out)),
        ];
        if_convert(&m, &mut f);
        let ifs = f.body.iter().filter(|st| matches!(st, Stmt::If { .. })).count();
        assert_eq!(ifs, 1, "the guard stays a branch, the other doesn't: {:?}", f.body);
        let mut exprs: HashMap<ValueId, Expr> = HashMap::new();
        let mut stores: HashMap<LocalId, ValueId> = HashMap::new();
        for st in f.body.iter().take_while(|st| !matches!(st, Stmt::If { .. })) {
            match st {
                Stmt::Let(v, e) => drop(exprs.insert(*v, e.clone())),
                Stmt::Store(p, v) => drop(stores.insert(p.root_local().expect("a local"), *v)),
                _ => {}
            }
        }
        let def = |v: ValueId| exprs[&v].clone();
        let select = |v: ValueId, yes: ValueId, no: ValueId| {
            assert_eq!(def(v), Expr::Select { cond: c, if_true: yes, if_false: no });
        };
        // v: the chain, of a and b selected once each.
        let Expr::Binary(BinOp::Add, prod, b) = def(stores[&v]) else { panic!("{:?}", f.body) };
        let Expr::Binary(BinOp::Mul, _, a) = def(prod) else { panic!("{:?}", f.body) };
        select(a, x, y);
        select(b, y, x);
        // w: (-0.0 or x) - (t * b).
        let Expr::Binary(BinOp::Sub, from, last) = def(stores[&w]) else { panic!("{:?}", f.body) };
        assert_eq!(def(last), Expr::Binary(BinOp::Mul, stores[&v], b));
        let Expr::Select { if_true: zero, if_false, .. } = def(from) else {
            panic!("{:?}", f.body)
        };
        assert_eq!(if_false, x);
        assert!(
            matches!(def(zero), Expr::Const(Const::F32(z)) if z.to_bits() == (-0.0f32).to_bits())
        );
        let muls = exprs.values().filter(|e| matches!(e, Expr::Binary(BinOp::Mul, ..))).count();
        assert_eq!(muls, STEPS + 1, "each product once: {:?}", f.body);
    }

    /// `if i > 0 { v = a[i - 1] }` stays a branch: as a select, `a[i - 1]` would be read where
    /// `i` is 0, out of range, where WGSL may end the invocation (and a debug build's bounds
    /// check fails). `a[3]`, known in range, is read anywhere: that branch becomes a select.
    #[test]
    fn a_guarded_index_stays_a_branch_and_a_constant_one_does_not() {
        for constant in [false, true] {
            let mut m = Module::default();
            let (f32t, u32t, boolt) = (m.types.f32(), m.types.u32(), m.types.bool());
            let table = m.types.intern(TypeDef::Array(f32t, 4));
            let param = Param::value("i", u32t);
            let mut f = Function::new("f", vec![param], Some(f32t));
            let (a, v) = (f.new_local("a", table), f.new_local("v", f32t));
            let [i, zero, one, prev] = [(); 4].map(|_| f.new_value(u32t));
            let (c, read, out, nothing) =
                (f.new_value(boolt), f.new_value(f32t), f.new_value(f32t), f.new_value(f32t));
            let index = match constant {
                true => Expr::Const(Const::U32(3)),
                false => Expr::Binary(BinOp::WrappingSub, i, one),
            };
            f.body = vec![
                Stmt::Let(i, Expr::Param(0)),
                Stmt::Let(zero, Expr::Const(Const::U32(0))),
                Stmt::Let(one, Expr::Const(Const::U32(1))),
                Stmt::Let(nothing, Expr::Const(Const::F32(0.0))),
                Stmt::Store(Place::local(v), nothing),
                Stmt::Let(c, Expr::Binary(BinOp::Gt, i, zero)),
                Stmt::If { cond: c,
                    then: vec![
                        Stmt::Let(prev, index),
                        Stmt::Let(read, Expr::Load(Place::local(a).with(Proj::Index(prev)))),
                        Stmt::Store(Place::local(v), read),
                    ],
                    else_: Vec::new(), results: Vec::new() },
                Stmt::Let(out, Expr::Load(Place::local(v))),
                Stmt::Return(Some(out)),
            ];
            if_convert(&m, &mut f);
            let ifs = f.body.iter().filter(|st| matches!(st, Stmt::If { .. })).count();
            assert_eq!(ifs, usize::from(!constant), "constant {constant}: {:?}", f.body);
        }
    }

    /// A function given the same large uniform data from two calls is copied once with that
    /// data read where it's used (`specialize_uniform_calls`), and both calls pass only the
    /// rest; a small piece of uniform data, passed in registers, isn't.
    #[test]
    fn calls_given_the_same_uniform_data_share_a_specialized_copy() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let table = m.types.intern(TypeDef::Array(f32t, 64));
        let block = m.types.intern(TypeDef::Struct {
            name: "Block".into(),
            fields: vec![("table".into(), table), ("scale".into(), f32t)],
        });
        let u = m.add_resource(Resource {
            name: "u".into(),
            binding: 0,
            kind: ResourceKind::Uniform { storage: true },
            ty: block,
        });
        let whole = Place::root(PlaceRoot::Resource(u)).with(Proj::Field(0));
        let scale = Place::root(PlaceRoot::Resource(u)).with(Proj::Field(1));
        // fn pick(t: [f32; 64], x: f32) -> f32 { x }, and fn twice(s: f32, x: f32) -> f32 { x }
        let callee = |m: &mut Module, name: &str, first: TypeId| {
            let ps = vec![Param::value("t", first), Param::value("x", f32t)];
            let mut f = Function::new(name, ps, Some(f32t));
            let (t, x) = (f.new_value(first), f.new_value(f32t));
            f.body = vec![
                Stmt::Let(t, Expr::Param(0)),
                Stmt::Let(x, Expr::Param(1)),
                Stmt::Return(Some(x)),
            ];
            m.add_function(f)
        };
        let pick = callee(&mut m, "pick", table);
        let twice = callee(&mut m, "twice", f32t);
        // fn main(x: f32) -> f32 { pick(u.table, pick(u.table, twice(u.scale, twice(u.scale, x)))) }
        let ps = vec![Param::value("x", f32t)];
        let mut main = Function::new("main", ps, Some(f32t));
        let x = main.new_value(f32t);
        let mut body = vec![Stmt::Let(x, Expr::Param(0))];
        let mut last = x;
        for (g, at, ty) in [
            (twice, &scale, f32t),
            (twice, &scale, f32t),
            (pick, &whole, table),
            (pick, &whole, table),
        ] {
            let (d, r) = (main.new_value(ty), main.new_value(f32t));
            body.push(Stmt::Let(d, Expr::Load(at.clone())));
            body.push(Stmt::Let(r, Expr::Call(g, vec![Arg::Value(d), Arg::Value(last)])));
            last = r;
        }
        body.push(Stmt::Return(Some(last)));
        main.body = body;
        let main = m.add_function(main);
        let copies = specialize_uniform_calls(&mut m);
        let names: Vec<&str> = m.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["pick", "twice", "main", "pick_u"]);
        assert_eq!(copies, [false, false, false, true]);
        let copy = &m.functions[3];
        assert_eq!(copy.params.len(), 1);
        assert_eq!(copy.body[0], Stmt::Let(ValueId(0), Expr::Load(whole.clone())));
        assert_eq!(copy.body[1], Stmt::Let(ValueId(1), Expr::Param(0)));
        let calls: Vec<(FuncId, usize)> = {
            let mut out = Vec::new();
            visit::walk(&m.functions[main.index()].body, &mut |s| {
                if let Some(Expr::Call(g, args)) = s.expr() {
                    out.push((*g, args.len()));
                }
            });
            out
        };
        assert_eq!(calls, [(twice, 2), (twice, 2), (FuncId(3), 1), (FuncId(3), 1)]);
    }

    /// A local stored with uniform data inside a branch holds it only there: a load after the
    /// branch, which control flow reaches without the store, isn't uniform data, so a call given
    /// it stays a call of the function it calls (`uniform_loads`). One in the branch is.
    #[test]
    fn a_store_in_a_branch_holds_uniform_data_only_in_it() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let boolt = m.types.bool();
        let table = m.types.intern(TypeDef::Array(f32t, 64));
        let block = m.types.intern(TypeDef::Struct {
            name: "Block".into(),
            fields: vec![("table".into(), table)],
        });
        let u = m.add_resource(Resource {
            name: "u".into(),
            binding: 0,
            kind: ResourceKind::Uniform { storage: true },
            ty: block,
        });
        let whole = Place::root(PlaceRoot::Resource(u)).with(Proj::Field(0));
        // fn pick(t: [f32; 64]) -> f32 { 1.0 }
        let ps = vec![Param::value("t", table)];
        let mut pick = Function::new("pick", ps, Some(f32t));
        let (t, one) = (pick.new_value(table), pick.new_value(f32t));
        pick.body = vec![
            Stmt::Let(t, Expr::Param(0)),
            Stmt::Let(one, Expr::Const(Const::F32(1.0))),
            Stmt::Return(Some(one)),
        ];
        let pick = m.add_function(pick);
        // fn main(c: bool) -> f32 { var l; if c { l = u.table; pick(l) } ; pick(l) }
        let ps = vec![Param::value("c", boolt)];
        let mut main = Function::new("main", ps, Some(f32t));
        let l = main.new_local("l", table);
        let c = main.new_value(boolt);
        let (d, inside, inner) =
            (main.new_value(table), main.new_value(table), main.new_value(f32t));
        let (after, outer) = (main.new_value(table), main.new_value(f32t));
        main.body = vec![
            Stmt::Let(c, Expr::Param(0)),
            Stmt::If { cond: c,
                then: vec![
                    Stmt::Let(d, Expr::Load(whole.clone())),
                    Stmt::Store(Place::local(l), d),
                    Stmt::Let(inside, Expr::Load(Place::local(l))),
                    Stmt::Let(inner, Expr::Call(pick, vec![Arg::Value(inside)])),
                ],
                else_: Vec::new(), results: Vec::new() },
            Stmt::Let(after, Expr::Load(Place::local(l))),
            Stmt::Let(outer, Expr::Call(pick, vec![Arg::Value(after)])),
            Stmt::Return(Some(outer)),
        ];
        let main = m.add_function(main);
        specialize_uniform_calls(&mut m);
        let mut calls = Vec::new();
        visit::walk(&m.functions[main.index()].body, &mut |s| {
            if let Some(Expr::Call(g, args)) = s.expr() {
                calls.push((*g, args.len()));
            }
        });
        // The call in the branch reads the uniform in a copy; the one after it doesn't.
        assert_eq!(calls, [(FuncId(2), 0), (pick, 1)], "{:?}", m.functions[main.index()].body);
    }

    fn param(m: &mut Module, by_ref: bool) -> Param {
        Param { name: "p".into(), ty: m.types.u32(), by_ref, mutable: by_ref }
    }

    fn loads(f: &Function) -> usize {
        let mut n = 0;
        visit::walk(&f.body, &mut |s| n += usize::from(matches!(s, Stmt::Let(_, Expr::Load(_)))));
        n
    }

    /// A load of what was loaded or stored already is that value, unless something between
    /// could write the place: a call, for a by-reference parameter's place; a store in a loop,
    /// for a load before it. A local's own storage, its address not taken, survives a call.
    #[test]
    fn a_load_is_reused_until_something_could_change_it() {
        let mut m = Module::default();
        let u32t = m.types.u32();
        let g = m.add_function(Function::new("g", Vec::new(), None));
        let p = param(&mut m, true);
        let mut f = Function::new("f", vec![p], Some(u32t));
        let l = f.new_local("l", u32t);
        let vs: Vec<ValueId> = (0..6).map(|_| f.new_value(u32t)).collect();
        let at_p = Place::root(PlaceRoot::Param(0));
        f.body = vec![
            Stmt::Let(vs[0], Expr::Load(at_p.clone())),
            Stmt::Store(Place::local(l), vs[0]),
            Stmt::Let(vs[1], Expr::Load(Place::local(l))),
            Stmt::Let(vs[2], Expr::Load(at_p.clone())), // reused
            Stmt::Eval(Expr::Call(g, Vec::new())),
            Stmt::Let(vs[3], Expr::Load(at_p)), // a call came between
            Stmt::Let(vs[4], Expr::Load(Place::local(l))), // stored: l's address isn't taken
            Stmt::Loop { body: vec![
                    Stmt::Let(vs[5], Expr::Load(Place::local(l))), // the loop stores l
                    Stmt::Store(Place::local(l), vs[5]),
                    Stmt::Break(Vec::new()),
                ],
                continuing: Vec::new(), iter_args: Vec::new(), results: Vec::new() },
            Stmt::Return(Some(vs[4])),
        ];
        reuse_loads(&m, &mut f);
        assert_eq!(loads(&f), 3, "{:?}", f.body);
        assert_eq!(f.body.last(), Some(&Stmt::Return(Some(vs[0]))));
    }

    /// A store through a run a local holds reads the local: the store that set the local
    /// stays, while a store to a local nothing reads goes.
    #[test]
    fn a_store_through_a_run_keeps_the_run() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let arr_t = m.types.intern(TypeDef::Array(f32t, 4));
        let run_t = m.types.intern(TypeDef::Run(f32t));
        let mut f = Function::new("f", Vec::new(), None);
        let (arr, view, dead) =
            (f.new_local("arr", arr_t), f.new_local("view", run_t), f.new_local("dead", f32t));
        let (z, r, i, x) =
            (f.new_value(arr_t), f.new_value(run_t), f.new_value(u32t), f.new_value(f32t));
        f.body = vec![
            Stmt::Let(z, Expr::Zero(arr_t)),
            Stmt::Store(Place::local(arr), z),
            Stmt::Let(r, Expr::Run(Place::local(arr))),
            Stmt::Store(Place::local(view), r),
            Stmt::Let(i, Expr::Const(Const::U32(1))),
            Stmt::Let(x, Expr::Const(Const::F32(2.0))),
            Stmt::Store(Place::local(view).with(Proj::Index(i)), x),
            Stmt::Store(Place::local(dead), x),
            Stmt::Return(None),
        ];
        reuse_loads(&m, &mut f);
        let stores = |l: LocalId| {
            let mut n = 0;
            visit::walk(&f.body, &mut |s| {
                n += usize::from(matches!(s, Stmt::Store(p, _) if p.root_local() == Some(l)));
            });
            n
        };
        assert_eq!((stores(view), stores(dead)), (2, 0), "{:?}", f.body);
    }

    /// Small callees are inlined, and go when nothing else calls them; a recursive function
    /// stays a call, and an inlined by-reference parameter is its argument's place.
    #[test]
    fn the_cpu_inlines_small_calls_but_not_recursive_ones() {
        let mut m = Module::default();
        let u32t = m.types.u32();
        // fn inc(&mut x) { x = x + 1 }
        let p = param(&mut m, true);
        let mut inc = Function::new("inc", vec![p], None);
        let (a, one, b) = (inc.new_value(u32t), inc.new_value(u32t), inc.new_value(u32t));
        inc.body = vec![
            Stmt::Let(a, Expr::Load(Place::root(PlaceRoot::Param(0)))),
            Stmt::Let(one, Expr::Const(Const::U32(1))),
            Stmt::Let(b, Expr::Binary(BinOp::Add, a, one)),
            Stmt::Store(Place::root(PlaceRoot::Param(0)), b),
            Stmt::Return(None),
        ];
        let inc = m.add_function(inc);
        // fn rec() { rec() }
        let mut rec = Function::new("rec", Vec::new(), None);
        rec.body = vec![Stmt::Eval(Expr::Call(FuncId(1), Vec::new())), Stmt::Return(None)];
        let rec = m.add_function(rec);
        assert_eq!(rec, FuncId(1));
        // export fn main() -> u32 { var n = 0; inc(mut n); rec(); n }
        let mut main = Function::new("main", Vec::new(), Some(u32t));
        let n = main.new_local("n", u32t);
        let (zero, out) = (main.new_value(u32t), main.new_value(u32t));
        main.body = vec![
            Stmt::Let(zero, Expr::Const(Const::U32(0))),
            Stmt::Store(Place::local(n), zero),
            Stmt::Eval(Expr::Call(inc, vec![Arg::Place(Place::local(n))])),
            Stmt::Eval(Expr::Call(rec, Vec::new())),
            Stmt::Let(out, Expr::Load(Place::local(n))),
            Stmt::Return(Some(out)),
        ];
        let main = m.add_function(main);
        m.exports.push(("main".into(), main));
        inline_cpu(&mut m).expect("inline");
        let names: Vec<&str> = m.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["rec", "main"]);
        let main = &m.functions[1];
        assert_eq!(visit::calls(&main.body), [FuncId(0)]);
        // `inc` wrote `n` itself: so `n` is the sum, which is returned, and isn't stored.
        let mut sum = None;
        visit::walk(&main.body, &mut |s| {
            if let Stmt::Let(v, Expr::Binary(BinOp::Add, ..)) = s {
                sum = Some(*v);
            }
        });
        assert!(sum.is_some() && main.body.last() == Some(&Stmt::Return(sum)), "{:?}", main.body);
        let stores_n = |s: &Stmt| matches!(s, Stmt::Store(p, _) if p.root_local() == Some(n));
        assert!(!visit::any(&main.body, &mut |s| stores_n(s)));
        crate::verify(&m).expect("a valid module");
    }

    /// A `(vec3, bool)` local, stored whole in each branch of an `if` and read back field by
    /// field (an inlined `mirrored`), becomes two locals; its parts are read through, and no
    /// tuple is built.
    #[test]
    fn a_struct_local_is_split_into_its_fields() {
        let mut m = Module::default();
        let (f32t, boolt) = (m.types.f32(), m.types.bool());
        let v3 = m.types.vector(3);
        let pair = m.types.intern(TypeDef::Struct {
            name: "(vec3, bool)".into(),
            fields: vec![(element_name(0), v3), (element_name(1), boolt)],
        });
        let mut f = Function::new("f", Vec::new(), Some(f32t));
        let l = f.new_local("q", pair);
        let (x, c) = (f.new_value(v3), f.new_value(boolt));
        let (t1, t2, back, q, img, out) = (
            f.new_value(pair),
            f.new_value(pair),
            f.new_value(pair),
            f.new_value(v3),
            f.new_value(boolt),
            f.new_value(f32t),
        );
        f.body = vec![
            Stmt::Let(x, Expr::Zero(v3)),
            Stmt::Let(c, Expr::Const(Const::Bool(true))),
            Stmt::If { cond: c,
                then: vec![
                    Stmt::Let(t1, Expr::Construct(pair, vec![x, c])),
                    Stmt::Store(Place::local(l), t1),
                ],
                else_: vec![
                    Stmt::Let(t2, Expr::Construct(pair, vec![x, c])),
                    Stmt::Store(Place::local(l), t2),
                ], results: Vec::new() },
            Stmt::Let(back, Expr::Load(Place::local(l))),
            Stmt::Let(q, Expr::Extract(back, 0)),
            Stmt::Let(img, Expr::Extract(back, 1)),
            Stmt::Let(out, Expr::Extract(q, 0)),
            Stmt::Return(Some(out)),
        ];
        tidy(&m, &mut f);
        // The vec3's local is left; the bool's went, since nothing reads it.
        assert_eq!(f.locals.iter().map(|l| l.ty).collect::<Vec<_>>(), [v3], "{:?}", f.locals);
        assert!(
            !visit::any(
                &f.body,
                &mut |s| matches!(s, Stmt::Let(_, Expr::Construct(t, _)) if *t == pair)
            ),
            "{:?}",
            f.body
        );
        let _ = img;
    }

    /// On the GPU, a large struct local read whole and passed on whole (to a function that
    /// stays a call) stays one local: split, it was built again from its fields at each read
    /// (the engine's picture, 2026-11-18). Read whole only to read its fields, it splits.
    #[test]
    fn a_gpu_struct_passed_on_whole_stays_whole() {
        let mut m = Module::default();
        let v4 = m.types.vector(4);
        let body = m.types.intern(TypeDef::Struct {
            name: "Body".into(),
            fields: (0..5).map(|k| (format!("f{k}"), v4)).collect(),
        });
        let locals_after = |m: &Module, passed: bool| {
            let mut f = Function::new("f", Vec::new(), Some(v4));
            let l = f.new_local("b", body);
            let (z, s, back, out) =
                (f.new_value(v4), f.new_value(body), f.new_value(body), f.new_value(v4));
            let read = if passed {
                Expr::Call(FuncId(0), vec![Arg::Value(back)])
            } else {
                Expr::Extract(back, 2)
            };
            f.body = vec![
                Stmt::Let(z, Expr::Zero(v4)),
                Stmt::Let(s, Expr::Construct(body, vec![z, z, z, z, z])),
                Stmt::Store(Place::local(l), s),
                Stmt::Store(Place::local(l).with(Proj::Field(1)), z),
                Stmt::Let(back, Expr::Load(Place::local(l))),
                Stmt::Let(out, read),
                Stmt::Return(Some(out)),
            ];
            split_locals(m, &mut f, Split::Gpu);
            let mut mentions = vec![0u32; f.locals.len()];
            visit::count_local_mentions(&f.body, &mut mentions);
            mentions.iter().filter(|&&n| n > 0).count()
        };
        assert_eq!(locals_after(&m, true), 1, "passed on whole: one local");
        assert!(locals_after(&m, false) > 1, "read for a field: split");
    }

    /// A value only one branch of a later `if` uses is computed in that branch; one both use,
    /// or the condition itself, stays.
    #[test]
    fn a_value_one_branch_uses_moves_into_it() {
        let mut m = Module::default();
        let (f32t, boolt) = (m.types.f32(), m.types.bool());
        let v2 = m.types.vector(2);
        let mut f = Function::new("f", Vec::new(), Some(f32t));
        let l = f.new_local("out", f32t);
        let (a, b, c, built, both, first) = (
            f.new_value(f32t),
            f.new_value(f32t),
            f.new_value(boolt),
            f.new_value(v2),
            f.new_value(f32t),
            f.new_value(f32t),
        );
        let out = f.new_value(f32t);
        f.body = vec![
            Stmt::Let(a, Expr::Const(Const::F32(1.0))),
            Stmt::Let(b, Expr::Const(Const::F32(2.0))),
            Stmt::Let(c, Expr::Binary(BinOp::Lt, a, b)),
            Stmt::Let(built, Expr::Construct(v2, vec![a, b])),
            Stmt::Let(both, Expr::Binary(BinOp::Add, a, b)),
            Stmt::If { cond: c,
                then: vec![Stmt::Store(Place::local(l), both)],
                else_: vec![
                    Stmt::Let(first, Expr::Extract(built, 0)),
                    Stmt::Store(Place::local(l), first),
                    Stmt::Store(Place::local(l), both),
                ], results: Vec::new() },
            Stmt::Let(out, Expr::Load(Place::local(l))),
            Stmt::Return(Some(out)),
        ];
        sink_values(&m, &mut f);
        let Stmt::If { else_, .. } = &f.body[4] else { panic!("{:?}", f.body) };
        assert!(matches!(else_[0], Stmt::Let(v, Expr::Construct(..)) if v == built), "{else_:?}");
        assert!(matches!(f.body[3], Stmt::Let(v, _) if v == both), "{:?}", f.body);
    }

    /// A value larger than any stack is made though nothing reads it: its function traps on
    /// entry (language.md §2).
    #[test]
    fn values_too_large_for_the_stack_stay() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let big = m.types.intern(TypeDef::Array(f32t, 1 << 20));
        let small = m.types.intern(TypeDef::Array(f32t, 4));
        let mut f = Function::new("f", Vec::new(), None);
        let (a, b) = (f.new_value(big), f.new_value(small));
        f.body = vec![
            Stmt::Let(a, Expr::Zero(big)),
            Stmt::Let(b, Expr::Zero(small)),
            Stmt::Return(None),
        ];
        drop_dead_values(&m, &mut f);
        assert_eq!(f.body, vec![Stmt::Let(a, Expr::Zero(big)), Stmt::Return(None)]);
    }

    /// Dead chains can share operands, live inputs and nested blocks. Checked arithmetic,
    /// indexed loads, branch conditions and returned values still keep everything they use.
    #[test]
    fn cpu_dead_chains_preserve_live_values_and_traps() {
        let mut m = Module::default();
        let (f32t, u32t, boolt) = (m.types.f32(), m.types.u32(), m.types.bool());
        let array = m.types.intern(TypeDef::Array(f32t, 4));
        let params = vec![Param::value("x", f32t), Param::value("i", u32t)];
        let mut f = Function::new("f", params, Some(f32t));
        let (x, i, cond, checked, indexed) = (
            f.new_value(f32t),
            f.new_value(u32t),
            f.new_value(boolt),
            f.new_value(u32t),
            f.new_value(f32t),
        );
        let local = f.new_local("array", array);
        let prefix = vec![
            Stmt::Let(x, Expr::Param(0)),
            Stmt::Let(i, Expr::Param(1)),
            Stmt::Let(cond, Expr::Binary(BinOp::Eq, i, i)),
            Stmt::Let(checked, Expr::Binary(BinOp::Add, i, i)),
            Stmt::Let(indexed, Expr::Load(Place::local(local).with(Proj::Index(i)))),
        ];
        let mut dead = Vec::new();
        let mut prev = x;
        for _ in 0..2048 {
            let v = f.new_value(f32t);
            dead.push(Stmt::Let(v, Expr::Binary(BinOp::Mul, prev, prev)));
            prev = v;
        }
        f.body = prefix.clone();
        f.body.push(Stmt::If { cond, then: dead, else_: Vec::new(), results: Vec::new() });
        f.body.push(Stmt::Return(Some(x)));
        drop_dead_values(&m, &mut f);
        let mut expected = prefix;
        expected.push(Stmt::If { cond, then: Vec::new(), else_: Vec::new(), results: Vec::new() });
        expected.push(Stmt::Return(Some(x)));
        assert_eq!(f.body, expected);
    }

    #[test]
    fn cpu_dead_float_values_still_check_nan_in_debug_builds() {
        let mut m = Module { nan_message: Some((DataId(0), 0)), ..Module::default() };
        let f32t = m.types.f32();
        let mut f = Function::new("f", Vec::new(), None);
        let (a, b, c) = (f.new_value(f32t), f.new_value(f32t), f.new_value(f32t));
        f.body = vec![
            Stmt::Let(a, Expr::Const(Const::F32(0.0))),
            Stmt::Let(b, Expr::Binary(BinOp::Div, a, a)),
            Stmt::Let(c, Expr::Binary(BinOp::Mul, b, b)),
            Stmt::Return(None),
        ];
        let expected = f.body.clone();
        drop_dead_values(&m, &mut f);
        assert_eq!(f.body, expected);
    }

    /// A body too large to inline everywhere is inlined where it's called in a loop, and stays
    /// a call elsewhere.
    #[test]
    fn a_call_in_a_loop_inlines_a_larger_body() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let x_param = Param::value("x", f32t);
        // fn g(x) -> f32: a chain of 300 additions.
        let mut g = Function::new("g", vec![x_param], Some(f32t));
        let x = g.new_value(f32t);
        let mut body = vec![Stmt::Let(x, Expr::Param(0))];
        let mut at = x;
        for _ in 0..300 {
            let v = g.new_value(f32t);
            body.push(Stmt::Let(v, Expr::Binary(BinOp::Mul, at, x)));
            at = v;
        }
        body.push(Stmt::Return(Some(at)));
        g.body = body;
        let g = m.add_function(g);
        // export fn main() -> f32 { g(1); loop { g(2); break } ... }
        let mut main = Function::new("main", Vec::new(), Some(f32t));
        let (one, two, a, b) = (
            main.new_value(f32t),
            main.new_value(f32t),
            main.new_value(f32t),
            main.new_value(f32t),
        );
        main.body = vec![
            Stmt::Let(one, Expr::Const(Const::F32(1.0))),
            Stmt::Let(a, Expr::Call(g, vec![Arg::Value(one)])),
            Stmt::Loop { body: vec![
                    Stmt::Let(two, Expr::Const(Const::F32(2.0))),
                    Stmt::Let(b, Expr::Call(g, vec![Arg::Value(two)])),
                    Stmt::Break(Vec::new()),
                ],
                continuing: Vec::new(), iter_args: Vec::new(), results: Vec::new() },
            Stmt::Return(Some(a)),
        ];
        let main = m.add_function(main);
        m.exports.push(("main".into(), main));
        let _ = b;
        inline_cpu(&mut m).expect("inline");
        let main = m.functions.iter().find(|f| f.name == "main").expect("main");
        let Stmt::Loop { body, .. } =
            main.body.iter().find(|s| matches!(s, Stmt::Loop { .. })).expect("the loop")
        else {
            unreachable!()
        };
        assert!(visit::calls(body).is_empty(), "the loop's call is inlined: {body:?}");
        assert_eq!(visit::calls(&main.body).len(), 1, "the call outside the loop stays");
        crate::verify(&m).expect("a valid module");
    }

    /// A module in which `outside` exported functions each call `g`, a chain of `len`
    /// multiplies, and `main` calls it once in a loop; after CPU inlining, how many calls the
    /// exported functions keep, and whether the loop's call was inlined.
    fn calls_kept(len: usize, outside: usize) -> (usize, bool) {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let p = Param::value("x", f32t);
        let mut g = Function::new("g", vec![p], Some(f32t));
        let x = g.new_value(f32t);
        let mut body = vec![Stmt::Let(x, Expr::Param(0))];
        let mut at = x;
        for _ in 0..len {
            let v = g.new_value(f32t);
            body.push(Stmt::Let(v, Expr::Binary(BinOp::Mul, at, x)));
            at = v;
        }
        body.push(Stmt::Return(Some(at)));
        g.body = body;
        let g = m.add_function(g);
        for k in 0..outside {
            let mut c = Function::new(format!("c{k}"), Vec::new(), Some(f32t));
            let (a, r) = (c.new_value(f32t), c.new_value(f32t));
            c.body = vec![
                Stmt::Let(a, Expr::Const(Const::F32(k as f32))),
                Stmt::Let(r, Expr::Call(g, vec![Arg::Value(a)])),
                Stmt::Return(Some(r)),
            ];
            let c = m.add_function(c);
            m.exports.push((format!("c{k}"), c));
        }
        let mut main = Function::new("main", Vec::new(), Some(f32t));
        let (one, two, b) = (main.new_value(f32t), main.new_value(f32t), main.new_value(f32t));
        main.body = vec![
            Stmt::Let(one, Expr::Const(Const::F32(1.0))),
            Stmt::Loop { body: vec![
                    Stmt::Let(two, Expr::Const(Const::F32(2.0))),
                    Stmt::Let(b, Expr::Call(g, vec![Arg::Value(two)])),
                    Stmt::Break(Vec::new()),
                ],
                continuing: Vec::new(), iter_args: Vec::new(), results: Vec::new() },
            Stmt::Return(Some(one)),
        ];
        let main = m.add_function(main);
        m.exports.push(("main".into(), main));
        let _ = b;
        inline_cpu(&mut m).expect("inline");
        crate::verify(&m).expect("a valid module");
        let kept = m.functions.iter().filter(|f| f.name.starts_with('c'));
        let kept = kept.map(|f| visit::calls(&f.body).len()).sum();
        let main = m.functions.iter().find(|f| f.name == "main").expect("main");
        (kept, visit::calls(&main.body).is_empty())
    }

    /// A small function is inlined at each call, unless its copies would add up past
    /// `CPU_SPREAD`: then only its calls in a loop are, and the rest stay calls. A body too small
    /// to be worth a call is inlined however many places call it.
    #[test]
    fn a_small_function_called_from_many_places_stays_a_call_outside_loops() {
        assert_eq!(calls_kept(40, 3), (0, true), "few calls: all inlined");
        let many = CPU_SPREAD / 40 + 1;
        assert_eq!(calls_kept(40, many), (many, true), "many calls: kept, but in the loop");
        let tiny = CPU_SPREAD_LEAST - 3;
        assert_eq!(
            calls_kept(tiny, CPU_SPREAD / tiny + 1),
            (0, true),
            "a tiny body: always inlined"
        );
    }
}

