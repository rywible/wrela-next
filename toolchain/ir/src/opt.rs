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

use crate::single_exit::{single_exit, single_exit_ro};
use crate::*;
use sha2::{Digest, Sha256};
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock, RwLock};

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
        cse(&mut f);
        dce(&mut f);
        if_convert(m, &mut f);
        if simplify_select_cmp(&mut f) {
            if fold_constant_branches(m, &mut f) {
                folded_branch = true;
            }
        }
        cse(&mut f);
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
        let ro_stats = crate::rates_opt::optimize_rates(m, &mut f, &crate::rates_opt::RateOptConfig::default());
        let rl_stats = crate::ray_lift::lift_ray_invariants(m, &mut f);
        let stab_stats = crate::egraph::optimize_stability(m, &mut f);
        let eg_stats = crate::egraph::optimize_execution_with_iters(m, &mut f, eg_iters);
        let erased_guards = erase_proven_refinement_guards(m, &mut f);
        if ssa_changed
            || ro_stats.licm_hoisted > 0
            || rl_stats.dots_lifted > 0
            || rl_stats.mats_lifted > 0
            || stab_stats.blocks_rewritten > 0
            || eg_stats.blocks_rewritten > 0
            || erased_guards > 0
        {
            cse(&mut f);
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
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.as_slice())
        .unwrap_or(&[]);
    let facts = crate::facts::ValueFactMap::analyze(m, f, inputs);
    let mut const_f: HashMap<ValueId, f64> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(v, Expr::Const(Const::F32(x))) = s
            && x.is_finite()
        {
            const_f.insert(*v, f64::from(*x));
        }
    });

    let mut rename: HashMap<ValueId, ValueId> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        let Stmt::Let(v, Expr::Builtin(b, args)) = s else { return };
        match (b, args.as_slice()) {
            (Builtin::Normalize, [x]) if facts.get(*x).float_domain.unit_norm => {
                rename.insert(*v, *x);
            }
            (Builtin::Saturate, [x]) => {
                let fd = facts.get(*x).float_domain;
                if fd.non_nan && fd.non_inf && fd.lo >= 0.0 && fd.hi <= 1.0 {
                    rename.insert(*v, *x);
                }
            }
            (Builtin::Clamp, [x, lo_v, hi_v]) => {
                let fd = facts.get(*x).float_domain;
                if fd.non_nan
                    && fd.non_inf
                    && let (Some(&lo), Some(&hi)) = (const_f.get(lo_v), const_f.get(hi_v))
                    && lo <= hi
                    && fd.lo >= lo
                    && fd.hi <= hi
                {
                    rename.insert(*v, *x);
                }
            }
            _ => {}
        }
    });

    if rename.is_empty() {
        return 0;
    }
    let count = rename.len();
    let resolve = |mut v: ValueId| -> ValueId {
        for _ in 0..32 {
            match rename.get(&v) {
                Some(&next) if next != v => v = next,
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

// ---- small branches as selects (GPU) ----------------------------------------------------------

/// The most statements a branch made into selects may have, both sides together. Where the
/// condition differs between a SIMD group's invocations (a point's own distances: `smin`'s
/// `d > 0`, a round cone's three regions), the group runs both sides anyway, one after the
/// other, with its invocations masked; as selects it runs them once, together. Where every
/// invocation agrees, it pays for the side none takes: a few statements.
const SELECT_SIZE: usize = 32;

/// The most statements a larger branch's sides may compute, together, for them to be matched
/// up ([`Merger`]).
const MERGE_SIZE: usize = 3 * SELECT_SIZE;

/// Makes each small `if` whose sides only compute and set local scalars or vectors into
/// straight-line code: both sides' values, then each local set to a `select` of them. A larger
/// one whose sides compute the same expressions of different operands (`smin`'s two sides, and
/// their derived gradients) computes them once, of selected operands. After every derivation,
/// so an interval still sees the branch (GPU only: computing a side that isn't taken can't trap
/// there). A side that indexes by a value not known to be in range stays a branch: a guarded
/// index (`i > 0 && a[i - 1] > 0.0`) computed where the guard fails is out of range, and WGSL
/// may end the invocation there (and a debug build's bounds check would fail).
fn if_convert(m: &Module, f: &mut Function) {
    let mut body = std::mem::take(&mut f.body);
    // The constant indices: an index known in range is computed safely anywhere.
    let mut known: HashMap<ValueId, u64> = HashMap::new();
    visit::walk(&body, &mut |s| {
        if let Stmt::Let(v, Expr::Const(c)) = s {
            let n = match c {
                Const::U32(n) => Some(u64::from(*n)),
                Const::I32(n) => u64::try_from(*n).ok(),
                Const::U64(n) => Some(*n),
                Const::I64(n) => u64::try_from(*n).ok(),
                _ => None,
            };
            if let Some(n) = n {
                known.insert(*v, n);
            }
        }
    });
    // The innermost first: a converted `if` makes the one around it straight too.
    visit::expand(&mut body, &mut |s, b| match s {
        Stmt::If { cond, then, else_, results } => {
            if results.is_empty() {
                match as_selects(m, f, cond, &then, &else_, &known) {
                    Some(straight) => b.extend(straight),
                    None => b.push(Stmt::If { cond, then, else_, results }),
                }
            } else {
                match as_ssa_selects(m, f, cond, &then, &else_, &results, &known) {
                    Some(straight) => b.extend(straight),
                    None => b.push(Stmt::If { cond, then, else_, results }),
                }
            }
        }
        s => b.push(s),
    });
    f.body = body;
}

/// Converts a pure Structured SSA `if cond { ..; yield t } else { ..; yield e } -> results`
/// directly into straight-line code + `Expr::Select` (small branches) or [`Merger`] (larger
/// alike branches), with zero mutable-local fallbacks.
fn as_ssa_selects(
    m: &Module,
    f: &mut Function,
    cond: ValueId,
    then: &Block,
    else_: &Block,
    results: &[ValueId],
    known: &HashMap<ValueId, u64>,
) -> Option<Block> {
    let comp_a = size_of(then);
    let comp_b = size_of(else_);
    let comp_total = comp_a + comp_b;
    if then.is_empty() || else_.is_empty() || comp_total > MERGE_SIZE {
        return None;
    }
    if !results.iter().all(|&rv| selectable(m, f.value_ty(rv))) {
        return None;
    }
    let (Some(Stmt::Yield(ty)), Some(Stmt::Yield(ey))) = (then.last(), else_.last()) else {
        return None;
    };
    if ty.len() != results.len() || ey.len() != results.len() {
        return None;
    }
    let check_side = |side: &Block| -> bool {
        side[..side.len() - 1].iter().all(|st| match st {
            Stmt::Let(_, e) => select_safe(m, f, e, known),
            Stmt::At(_) => true,
            _ => false,
        })
    };
    if !check_side(then) || !check_side(else_) {
        return None;
    }
    let has_sfu = |side: &Block| -> bool {
        side.iter().any(|st| {
            matches!(
                st,
                Stmt::Let(
                    _,
                    Expr::Builtin(
                        Builtin::Sin
                            | Builtin::Cos
                            | Builtin::Tan
                            | Builtin::Asin
                            | Builtin::Acos
                            | Builtin::Atan
                            | Builtin::Atan2
                            | Builtin::Exp
                            | Builtin::Exp2
                            | Builtin::Log
                            | Builtin::Log2
                            | Builtin::Pow
                            | Builtin::Sqrt
                            | Builtin::InverseSqrt,
                        _
                    )
                )
            )
        })
    };
    let size = then.len() + else_.len();
    if size <= SELECT_SIZE && !has_sfu(then) && !has_sfu(else_) {
        let mut out = Vec::with_capacity(comp_total + results.len());
        for st in then[..then.len() - 1].iter().chain(else_[..else_.len() - 1].iter()) {
            if matches!(st, Stmt::Let(..)) {
                out.push(st.clone());
            }
        }
        for (i, &rv) in results.iter().enumerate() {
            out.push(Stmt::Let(
                rv,
                Expr::Select { cond, if_true: ty[i], if_false: ey[i] },
            ));
        }
        return Some(out);
    }
    // Larger alike SSA branch: merge shared expressions via `Merger`.
    let (larger, smaller) = (comp_a.max(comp_b), comp_a.min(comp_b));
    let mark = f.values.len();
    let mut out: Block = then[..then.len() - 1]
        .iter()
        .chain(else_[..else_.len() - 1].iter())
        .filter(|st| matches!(st, Stmt::Let(..)))
        .cloned()
        .collect();
    let mut merger = Merger {
        m,
        cond,
        defs: [then, else_].map(|side| {
            side.iter()
                .filter_map(|st| match st {
                    Stmt::Let(v, e) => Some((*v, e)),
                    _ => None,
                })
                .collect()
        }),
        done: HashMap::new(),
        shared: 0,
    };
    let mut merged_lets = Vec::with_capacity(results.len());
    for (i, &rv) in results.iter().enumerate() {
        let Some(v) = merger.merge(f, &mut out, ty[i], ey[i]) else {
            f.values.truncate(mark);
            return None;
        };
        merged_lets.push((rv, v));
    }
    // Replace each merged value's defining `Stmt::Let(v, e)` or bind `rv` directly.
    let mut def_of: HashMap<ValueId, Expr> = HashMap::new();
    for st in &out {
        if let Stmt::Let(v, e) = st {
            def_of.insert(*v, e.clone());
        }
    }
    for (rv, v) in merged_lets {
        if let Some(expr) = def_of.get(&v).cloned() {
            out.push(Stmt::Let(rv, expr));
        } else {
            out.push(Stmt::Let(rv, Expr::Select { cond, if_true: v, if_false: v }));
        }
    }
    let keep_results: HashSet<ValueId> = results.iter().copied().collect();
    let mut used = keep_results;
    let mut trimmed = Vec::new();
    for st in out.into_iter().rev() {
        if let Stmt::Let(v, ref e) = st {
            if used.contains(&v) {
                e.for_each_value(&mut |x| {
                    used.insert(x);
                });
                trimmed.push(st);
            }
        }
    }
    trimmed.reverse();
    if merger.shared > 0
        && 3 * merger.shared >= 2 * smaller
        && trimmed.len() <= larger + SELECT_SIZE / 2
    {
        Some(trimmed)
    } else {
        f.values.truncate(mark);
        None
    }
}

/// `if cond { then } else { else_ }` as straight-line code, if its sides only compute (pure
/// expressions, loads of what neither side stores) and set whole scalar or vector locals, and
/// are small (both sides whole), or larger and alike (their expressions matched up).
fn as_selects(
    m: &Module,
    f: &mut Function,
    cond: ValueId,
    then: &Block,
    else_: &Block,
    known: &HashMap<ValueId, u64>,
) -> Option<Block> {
    // A small branch's size counts its sides' `At`s too, though they compute nothing: the
    // GPU ratios were measured with that count. A larger one's counts what its sides compute.
    let size = then.len() + else_.len();
    if size == 0 || size_of(then) + size_of(else_) > MERGE_SIZE {
        return None;
    }
    // Sides that only compute and set whole scalar or vector locals: the locals, in the order
    // first set.
    let mut stored: Vec<LocalId> = Vec::new();
    for st in then.iter().chain(else_) {
        match st {
            Stmt::Store(p, _) => {
                let l = p.whole_local()?;
                if !selectable(m, f.locals[l.index()].ty) {
                    return None;
                }
                if !stored.contains(&l) {
                    stored.push(l);
                }
            }
            Stmt::Let(_, e) if select_safe(m, f, e, known) => {}
            Stmt::At(_) => {}
            _ => return None,
        }
    }
    // A side's load of what it stored before reads that value.
    let forward = |side: &Block| -> Block {
        let mut known: HashMap<LocalId, ValueId> = HashMap::new();
        let mut rename: HashMap<ValueId, ValueId> = HashMap::new();
        let mut out = Vec::new();
        for st in side {
            let mut st = st.clone();
            st.for_each_value_mut(&mut |x| {
                if let Some(y) = rename.get(x) {
                    *x = *y;
                }
            });
            match &st {
                Stmt::Store(p, v) if p.path.is_empty() => {
                    if let Some(l) = p.root_local() {
                        known.insert(l, *v);
                    }
                }
                Stmt::Let(v, Expr::Load(p)) if p.path.is_empty() => {
                    if let Some(&w) = p.root_local().and_then(|l| known.get(&l)) {
                        rename.insert(*v, w);
                        continue;
                    }
                }
                _ => {}
            }
            out.push(st);
        }
        out
    };
    let (then, else_) = (&forward(then), &forward(else_));
    // What each side stores: its last value for each local.
    let sides: [HashMap<LocalId, ValueId>; 2] = [then, else_].map(|side| {
        side.iter()
            .filter_map(|st| match st {
                Stmt::Store(p, v) => Some((p.root_local()?, *v)),
                _ => None,
            })
            .collect()
    });
    // A side's load of a local either side stores would read it too soon.
    let reads_stored = [then, else_].into_iter().flatten().any(|st| match st {
        Stmt::Let(_, Expr::Load(p)) => p.root_local().is_some_and(|l| stored.contains(&l)),
        _ => false,
    });
    if reads_stored {
        return None;
    }
    let mut out: Block = [then, else_]
        .into_iter()
        .flatten()
        .filter(|st| matches!(st, Stmt::Let(..)))
        .cloned()
        .collect();
    // Each local's value from each side: what it stores, or what the local holds.
    let side = |f: &mut Function, k: usize, l: LocalId, out: &mut Block| match sides[k].get(&l) {
        Some(&v) => v,
        None => {
            let t = f.locals[l.index()].ty;
            f.let_(out, t, Expr::Load(Place::local(l)))
        }
    };
    if size <= SELECT_SIZE {
        // Both sides whole, each local set to a select of its two values.
        for l in stored {
            let (yes, no) = (side(f, 0, l, &mut out), side(f, 1, l, &mut out));
            let t = f.locals[l.index()].ty;
            let v = f.let_(&mut out, t, Expr::Select { cond, if_true: yes, if_false: no });
            out.push(Stmt::Store(Place::local(l), v));
        }
        return Some(out);
    }
    // A larger branch, where its sides are one computation of different operands: they share
    // at least two thirds of the smaller side ([`Merger`]), and the straight-line code computes
    // at most a small branch's worth more than the larger side alone (what a SIMD group whose
    // invocations agree runs). A guard's sides share nothing: it stays a branch.
    let (a, b) = (size_of(then), size_of(else_));
    let (larger, smaller) = (a.max(b), a.min(b));
    let mark = f.values.len();
    let mut merger = Merger {
        m,
        cond,
        defs: [then, else_].map(|side| {
            side.iter()
                .filter_map(|st| match st {
                    Stmt::Let(v, e) => Some((*v, e)),
                    _ => None,
                })
                .collect()
        }),
        done: HashMap::new(),
        shared: 0,
    };
    let mut stores = Vec::new();
    for l in stored {
        let (yes, no) = (side(f, 0, l, &mut out), side(f, 1, l, &mut out));
        let Some(v) = merger.merge(f, &mut out, yes, no) else {
            f.values.truncate(mark);
            return None;
        };
        stores.push(Stmt::Store(Place::local(l), v));
    }
    out.extend(stores);
    let out = live(out);
    if merger.shared > 0
        && 3 * merger.shared >= 2 * smaller
        && out.len() <= larger + SELECT_SIZE / 2
    {
        Some(out)
    } else {
        // Nothing made is used.
        f.values.truncate(mark);
        None
    }
}

/// Whether a select can choose between values of type `t`: scalars and vectors.
fn selectable(m: &Module, t: TypeId) -> bool {
    matches!(m.types.get(t), TypeDef::Scalar(_) | TypeDef::Vector(..))
}

/// Matches up the two sides of a branch made into selects: a value of each side, defined by the
/// same expression of (possibly) different operands, is that expression of their operands
/// matched up, computed once; values that differ otherwise are selected between.
struct Merger<'a> {
    m: &'a Module,
    cond: ValueId,
    /// Each side's definitions.
    defs: [HashMap<ValueId, &'a Expr>; 2],
    /// The value made for each pair already matched up.
    done: HashMap<(ValueId, ValueId), ValueId>,
    /// How many expressions the two sides share (each computed once, not twice).
    shared: usize,
}

impl Merger<'_> {
    /// The value that is `yes` where the condition holds and `no` where it doesn't, its
    /// statements appended to `out`; `None` where a select can't be made (a struct, or values
    /// of two types).
    fn merge(
        &mut self,
        f: &mut Function,
        out: &mut Block,
        yes: ValueId,
        no: ValueId,
    ) -> Option<ValueId> {
        if yes == no {
            return Some(yes);
        }
        if let Some(&v) = self.done.get(&(yes, no)) {
            return Some(v);
        }
        let t = f.values[yes.index()];
        if f.values[no.index()] != t {
            return None;
        }
        // GPU code has no `f64`s.
        let float = self.m.types.as_scalar(t) == Some(Scalar::F32);
        let shared = match (self.defs[0].get(&yes).copied(), self.defs[1].get(&no).copied()) {
            (Some(a), Some(b)) if same_shape(a, b) => Some((a.clone(), operands(a), operands(b))),
            // `-y` is `-0.0 - y`, exactly: a side that subtracts from what the other negates
            // (a derived gradient's `0 - y`, simplified) matches it.
            (Some(Expr::Unary(UnOp::Neg, y)), Some(Expr::Binary(BinOp::Sub, x2, y2))) if float => {
                let zero = f.let_(out, t, Expr::Const(Const::F32(-0.0)));
                Some((Expr::Binary(BinOp::Sub, zero, *y), vec![zero, *y], vec![*x2, *y2]))
            }
            (Some(Expr::Binary(BinOp::Sub, x1, y1)), Some(Expr::Unary(UnOp::Neg, y))) if float => {
                let zero = f.let_(out, t, Expr::Const(Const::F32(-0.0)));
                Some((Expr::Binary(BinOp::Sub, *x1, *y1), vec![*x1, *y1], vec![zero, *y]))
            }
            _ => None,
        };
        let e = match shared {
            Some((mut e, ours, theirs)) => {
                let mut merged = Vec::with_capacity(ours.len());
                for (a, b) in ours.into_iter().zip(theirs) {
                    merged.push(self.merge(f, out, a, b)?);
                }
                let mut merged = merged.into_iter();
                e.for_each_value_mut(&mut |x| *x = merged.next().expect("as many operands"));
                self.shared += 1;
                e
            }
            None if selectable(self.m, t) => {
                Expr::Select { cond: self.cond, if_true: yes, if_false: no }
            }
            None => return None,
        };
        let v = f.let_(out, t, e);
        self.done.insert((yes, no), v);
        Some(v)
    }
}

/// An expression's operands, in order.
fn operands(e: &Expr) -> Vec<ValueId> {
    let mut out = Vec::new();
    e.for_each_value(&mut |x| out.push(x));
    out
}

/// Whether two expressions are the same but for their operands. Float constants are the same
/// bit for bit (`0.0` isn't `-0.0`).
fn same_shape(a: &Expr, b: &Expr) -> bool {
    let blank = |e: &Expr| {
        let mut e = e.clone();
        e.for_each_value_mut(&mut |x| *x = ValueId(0));
        e
    };
    match (a, b) {
        (Expr::Const(x), Expr::Const(y)) => same_const(x, y),
        _ => blank(a) == blank(b),
    }
}

/// Whether two constants are the same, floats bit for bit (`0.0` isn't `-0.0`).
fn same_const(a: &Const, b: &Const) -> bool {
    match (a, b) {
        (Const::F32(x), Const::F32(y)) => x.to_bits() == y.to_bits(),
        (Const::F64(x), Const::F64(y)) => x.to_bits() == y.to_bits(),
        (Const::F16(x), Const::F16(y)) => x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

/// The statements of straight-line code that its stores need, in order: it has no other effect,
/// and its values are its own.
fn live(code: Block) -> Block {
    let mut needed: HashSet<ValueId> = HashSet::new();
    let mut keep = vec![false; code.len()];
    for (i, st) in code.iter().enumerate().rev() {
        let used = match st {
            Stmt::Let(v, _) => needed.contains(v),
            _ => true,
        };
        if used {
            keep[i] = true;
            st.for_each_value(&mut |x| {
                needed.insert(x);
            });
        }
    }
    code.into_iter().zip(keep).filter_map(|(st, k)| k.then_some(st)).collect()
}

/// Whether an expression can be computed where its branch isn't taken: it does nothing but
/// compute, reads only locals and uniforms, indexes only by constants in range (`known`), and
/// isn't a derivative (which wants the uniform control flow it's in).
fn select_safe(m: &Module, f: &Function, e: &Expr, known: &HashMap<ValueId, u64>) -> bool {
    // An index into a value of type `t` that's known in range.
    let in_range = |i: &ValueId, t: TypeId| {
        let n = m.types.index_len(t);
        known.get(i).zip(n).is_some_and(|(&k, n)| k < u64::from(n))
    };
    match e {
        Expr::Builtin(Builtin::Dpdx | Builtin::Dpdy | Builtin::Fwidth, _) => false,
        Expr::ExtractDyn(x, i) => in_range(i, f.value_ty(*x)),
        Expr::Load(p) if p.has_index() => {
            let Some((mut t, path)) = m.place_start(f, p) else { return false };
            for proj in path {
                if let Proj::Index(i) = proj
                    && !in_range(i, t)
                {
                    return false;
                }
                let Some(next) = m.proj_ty(t, proj) else { return false };
                t = next;
            }
            select_safe_root(m, p)
        }
        Expr::Load(p) => select_safe_root(m, p),
        e => e.only_computes(),
    }
}

/// Whether a load from `p`'s root can be computed anywhere: a local's, constant data's or a
/// uniform's.
fn select_safe_root(m: &Module, p: &Place) -> bool {
    match p.root {
        PlaceRoot::Local(_) | PlaceRoot::Data(_) => true,
        PlaceRoot::Resource(r) => {
            matches!(m.resources[r.index()].kind, ResourceKind::Uniform { .. })
        }
        _ => false,
    }
}

/// A value built of another's parts, all of them in order (`Construct(t, [x.0, x.1, ...])`
/// with `x` of type `t`), is that value: derived code rewraps its dual numbers so at each step,
/// and in WGSL each rewrap is a statement and a copy. (`x` is defined before its parts, so it's
/// visible wherever the rebuilt value is.)
fn collapse_rebuilds(f: &mut Function) {
    let mut extract: HashMap<ValueId, (ValueId, u32)> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(v, Expr::Extract(x, i)) = s {
            extract.insert(*v, (*x, *i));
        }
    });
    if extract.is_empty() {
        return;
    }
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(w, Expr::Construct(t, parts)) = s
            && let Some(&(x, 0)) = parts.first().and_then(|p| extract.get(p))
            && f.values[x.index()] == *t
            && parts.iter().enumerate().all(|(i, p)| extract.get(p) == Some(&(x, i as u32)))
        {
            rename[w.index()] = Some(x);
        }
    });
    if !rename.iter().any(Option::is_some) {
        return;
    }
    // A rebuilt value of a rebuilt value is the first.
    visit::walk_mut(&mut f.body, &mut |s| s.for_each_value_mut(&mut |x| *x = resolve(&rename, *x)));
}

// ---- common subexpressions -------------------------------------------------------------------

/// Gives a pure expression computed twice, where the first is visible, the first's value: the
/// same constant made again, or the same product of an interval's corners. Loads and calls
/// aren't merged, nor is anything with an effect.
pub(crate) fn cse(f: &mut Function) {
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    cse_block(&mut body, &mut rename, &mut HashMap::new());
    f.body = body;
}

/// An expression as `cse` tells them apart: as `==` does, but with float constants the same bit
/// for bit (`0.0` isn't `-0.0`).
struct CseKey(Expr);

impl PartialEq for CseKey {
    fn eq(&self, other: &CseKey) -> bool {
        match (&self.0, &other.0) {
            (Expr::Const(a), Expr::Const(b)) => same_const(a, b),
            (a, b) => a == b,
        }
    }
}

impl Eq for CseKey {}

impl Hash for CseKey {
    fn hash<H: Hasher>(&self, h: &mut H) {
        std::mem::discriminant(&self.0).hash(h);
        match &self.0 {
            Expr::Const(c) => match *c {
                Const::Bool(b) => b.hash(h),
                Const::I32(x) => x.hash(h),
                Const::U32(x) => x.hash(h),
                Const::I64(x) => x.hash(h),
                Const::U64(x) => x.hash(h),
                Const::Small(s, x) => (s, x).hash(h),
                Const::F32(x) => x.to_bits().hash(h),
                Const::F64(x) => x.to_bits().hash(h),
                Const::F16(x) => x.to_bits().hash(h),
            },
            Expr::Zero(t) => t.hash(h),
            // The operation too, as `==` compares it: `a + b` and `a * b` hash apart.
            Expr::Unary(op, x) => (op, x).hash(h),
            Expr::Binary(op, a, b) => (op, a, b).hash(h),
            Expr::Builtin(b, xs) => (b, xs).hash(h),
            Expr::Construct(t, xs) => (t, xs).hash(h),
            Expr::Extract(x, k) => (x, k).hash(h),
            Expr::Splat(x, n) => (x, n).hash(h),
            Expr::Swizzle(x, cs) => (x, cs).hash(h),
            Expr::Convert(x, s) | Expr::Bitcast(x, s) => (x, s).hash(h),
            e => e.for_each_value(&mut |v| v.hash(h)),
        }
    }
}

/// `seen`: the expressions computed in `b` and in the blocks around it, which its statements can
/// use. What `b` adds goes again when it ends.
fn cse_block(b: &mut Block, rename: &mut [Option<ValueId>], seen: &mut HashMap<CseKey, ValueId>) {
    let mut added = Vec::new();
    let old = std::mem::take(b);
    for mut s in old {
        s.for_each_value_mut(&mut |x| {
            if let Some(Some(y)) = rename.get(x.index()) {
                *x = *y;
            }
        });
        match s {
            Stmt::Let(v, Expr::Select { if_true, if_false, .. }) if if_true == if_false => {
                rename[v.index()] = Some(if_true);
            }
            Stmt::Let(v, ref e) if e.only_computes() => match seen.entry(CseKey(e.clone())) {
                Entry::Occupied(o) => rename[v.index()] = Some(*o.get()),
                Entry::Vacant(slot) => {
                    added.push(CseKey(e.clone()));
                    slot.insert(v);
                    b.push(s);
                }
            },
            Stmt::If { cond, mut then, mut else_, results } => {
                cse_block(&mut then, rename, seen);
                cse_block(&mut else_, rename, seen);
                if !results.is_empty()
                    && let (Some(Stmt::Yield(ty)), Some(Stmt::Yield(ey))) =
                        (then.last(), else_.last())
                    && ty.len() == results.len()
                    && ey.len() == results.len()
                {
                    // Any SSA result that yields the exact same outer ValueId on both sides can be
                    // renamed directly without depending on the branch merge.
                    let mut keep_indices = Vec::new();
                    for (i, &rv) in results.iter().enumerate() {
                        if ty[i] == ey[i] {
                            rename[rv.index()] = Some(ty[i]);
                        } else {
                            keep_indices.push(i);
                        }
                    }
                    if keep_indices.len() < results.len() {
                        let new_results: Vec<ValueId> =
                            keep_indices.iter().map(|&i| results[i]).collect();
                        if let Some(Stmt::Yield(ty_m)) = then.last_mut() {
                            *ty_m = keep_indices.iter().map(|&i| ty_m[i]).collect();
                            if ty_m.is_empty() {
                                then.pop();
                            }
                        }
                        if let Some(Stmt::Yield(ey_m)) = else_.last_mut() {
                            *ey_m = keep_indices.iter().map(|&i| ey_m[i]).collect();
                            if ey_m.is_empty() {
                                else_.pop();
                            }
                        }
                        b.push(Stmt::If { cond, then, else_, results: new_results });
                    } else {
                        b.push(Stmt::If { cond, then, else_, results });
                    }
                } else {
                    b.push(Stmt::If { cond, then, else_, results });
                }
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                cse_block(&mut body, rename, seen);
                // `continuing` sees the body's top-level values, which the body's own merging
                // already renamed: what it adds isn't known here, so it starts from the outside.
                cse_block(&mut continuing, rename, seen);
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => b.push(other),
        }
    }
    for k in added {
        seen.remove(&k);
    }
}

// ---- forwarding stores to the loads after them -------------------------------------------

/// Reads each local written whole as the value last stored, where that store is in the same
/// straight-line run of code or one around it: a local written more than once is a value
/// between its writes (an accumulator, `n += part.items()`, as a walk over a type's fields or an
/// unrolled loop leaves it), so what's computed from it folds as values do, and the stores no
/// load reads go (`dce`). A branch or a loop that writes the local ends what's known of it. A
/// local whose address is taken, or that's written in part, isn't read this way.
fn forward_stores(m: &Module, f: &mut Function) {
    let (_, excluded) = local_writes(f);
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    store_block(m, f, &mut body, &excluded, &mut HashMap::new(), &mut rename);
    f.body = body;
}

/// By local: how many stores write it whole, and whether it's written in part or lent (its
/// address or its run taken).
fn local_writes(f: &Function) -> (Vec<u32>, Vec<bool>) {
    let mut whole_stores = vec![0u32; f.locals.len()];
    let mut excluded = vec![false; f.locals.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local() {
                if p.path.is_empty() {
                    whole_stores[l.index()] += 1;
                } else {
                    excluded[l.index()] = true;
                }
            }
        }
        Stmt::Let(_, Expr::Addr(p) | Expr::Run(p)) => {
            if let Some(l) = p.root_local() {
                excluded[l.index()] = true;
            }
        }
        _ => {}
    });
    (whole_stores, excluded)
}

/// `x` as `rename` renames it (once).
fn renamed(rename: &[Option<ValueId>], x: ValueId) -> ValueId {
    rename.get(x.index()).copied().flatten().unwrap_or(x)
}

/// A load of `p`, a path of fields and components into a local that holds `at`, as an extract
/// of `at` for each projection, appended to `b`: the last defines `v`, and `made` is given each
/// value defined.
fn extract_path(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    mut at: ValueId,
    p: &Place,
    v: ValueId,
    made: &mut impl FnMut(ValueId),
) {
    for (k, proj) in p.path.iter().enumerate() {
        let i = match proj {
            Proj::Field(i) => *i,
            Proj::Comp(c) => u32::from(*c),
            Proj::Index(_) => unreachable!("a path without an index"),
        };
        let t = m.proj_ty(f.value_ty(at), proj).unwrap_or(f.value_ty(v));
        let w = if k + 1 == p.path.len() { v } else { f.new_value(t) };
        b.push(Stmt::Let(w, Expr::Extract(at, i)));
        made(w);
        at = w;
    }
}

/// The locals a block writes whole, anywhere in it.
fn stored_locals(b: &Block, out: &mut HashSet<LocalId>) {
    visit::walk(b, &mut |s| {
        if let Stmt::Store(p, _) = s
            && let Some(l) = p.root_local()
        {
            out.insert(l);
        }
    });
}

/// `known`: each local's value as last stored, where every statement from here on in this run
/// sees it.
fn store_block(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    excluded: &[bool],
    known: &mut HashMap<LocalId, ValueId>,
    rename: &mut Vec<Option<ValueId>>,
) {
    let old = std::mem::take(b);
    for mut s in old {
        s.for_each_value_mut(&mut |x| *x = renamed(rename, *x));
        match s {
            Stmt::Store(ref p, v) if p.path.is_empty() => {
                if let Some(l) = p.root_local() {
                    if excluded[l.index()] {
                        known.remove(&l);
                    } else {
                        known.insert(l, v);
                    }
                }
                b.push(s);
            }
            Stmt::Let(v, Expr::Load(ref p))
                if !p.has_index() && p.root_local().is_some_and(|l| known.contains_key(&l)) =>
            {
                let at = known[&p.root_local().expect("a local")];
                if p.path.is_empty() {
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    rename[v.index()] = Some(at);
                    continue;
                }
                extract_path(m, f, b, at, p, v, &mut |_| {});
                if rename.len() < f.values.len() {
                    rename.resize(f.values.len(), None);
                }
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                let mut in_then = known.clone();
                store_block(m, f, &mut then, excluded, &mut in_then, rename);
                let mut in_else = known.clone();
                store_block(m, f, &mut else_, excluded, &mut in_else, rename);
                let mut written = HashSet::new();
                stored_locals(&then, &mut written);
                stored_locals(&else_, &mut written);
                for l in written {
                    known.remove(&l);
                }
                b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                // What the loop writes is what an earlier pass left, not what's known here.
                let mut written = HashSet::new();
                stored_locals(&body, &mut written);
                stored_locals(&continuing, &mut written);
                for l in &written {
                    known.remove(l);
                }
                let mut inside = known.clone();
                store_block(m, f, &mut body, excluded, &mut inside, rename);
                let mut cont = known.clone();
                store_block(m, f, &mut continuing, excluded, &mut cont, rename);
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            s => b.push(s),
        }
    }
}

// ---- promoting `let` bindings to values ----------------------------------------------------

/// Replaces reads of locals written once, whole, before every read (a `let` binding's local)
/// with the value written, or a part of it: so a binding is a value, not a variable that's
/// stored and loaded at every use. (After `forward`, which leaves reads of read-only resources
/// going to the resource.) A read with an index that depends on a value stays a load.
fn promote(m: &Module, f: &mut Function) {
    let ok = forwardable_locals(f);
    if ok.is_empty() {
        return;
    }
    let mut stored: HashMap<LocalId, ValueId> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Store(p, v) = s
            && p.path.is_empty()
            && let Some(l) = p.root_local()
            && ok.contains(&l)
        {
            stored.insert(l, *v);
        }
    });
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    promote_block(m, f, &mut body, &stored, &mut rename, &mut HashSet::new());
    f.body = body;
}

/// `visible`: the values defined in `b` and in the blocks around it, which its statements can
/// use. What `b` adds goes again when it ends.
fn promote_block(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    stored: &HashMap<LocalId, ValueId>,
    rename: &mut Vec<Option<ValueId>>,
    visible: &mut HashSet<ValueId>,
) {
    let mut added = Vec::new();
    let old = std::mem::take(b);
    // A value passed down through inlined calls is a local read from a local read from a
    // local: a value stored is read as it's renamed, so one pass follows the whole chain.
    for mut s in old {
        s.for_each_value_mut(&mut |x| *x = renamed(rename, *x));
        match s {
            Stmt::Let(v, Expr::Load(ref p))
                if p.root_local()
                    .and_then(|l| stored.get(&l))
                    .is_some_and(|&x| visible.contains(&renamed(rename, x)))
                    && !p.has_index() =>
            {
                let at = renamed(rename, stored[&p.root_local().expect("a local")]);
                if p.path.is_empty() {
                    rename[v.index()] = Some(at);
                    continue;
                }
                extract_path(m, f, b, at, p, v, &mut |w| {
                    visible.insert(w);
                    added.push(w);
                });
                if rename.len() < f.values.len() {
                    rename.resize(f.values.len(), None);
                }
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                promote_block(m, f, &mut then, stored, rename, visible);
                promote_block(m, f, &mut else_, stored, rename, visible);
                for &r in &results {
                    visible.insert(r);
                    added.push(r);
                }
                b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                for &(_, param) in &iter_args {
                    visible.insert(param);
                }
                promote_block(m, f, &mut body, stored, rename, visible);
                // `continuing` sees what the body defines at its top level (WGSL's rule).
                let body_values: Vec<ValueId> = body
                    .iter()
                    .filter_map(|st| if let Stmt::Let(v, _) = st { Some(*v) } else { None })
                    .collect();
                visible.extend(&body_values);
                promote_block(m, f, &mut continuing, stored, rename, visible);
                for v in &body_values {
                    visible.remove(v);
                }
                for &(_, param) in &iter_args {
                    visible.remove(&param);
                }
                for &r in &results {
                    visible.insert(r);
                    added.push(r);
                }
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => {
                if let Stmt::Let(v, _) = &other {
                    visible.insert(*v);
                    added.push(*v);
                }
                b.push(other);
            }
        }
    }
    for v in added {
        visible.remove(&v);
    }
}

// ---- inlining -------------------------------------------------------------------------------

/// The smallest body, in statements once its own callees are inlined, that stays a call.
const OUTLINE_SIZE: usize = 48;

/// The size from which a function that takes few arguments stays a call (see `outlined`).
const OUTLINE_SMALL: usize = 24;

/// The most scalars a function's arguments (and its result) hold for it to stay a call by size
/// alone: a few registers.
const SMALL_ARGS: usize = 48;

/// How many scalars a value of type `t` holds, if a call passes it in registers: a scalar, a
/// vector, or a struct or enum of them, nested less than 8 deep. `None` for any other type: an
/// array passed by value is a private copy, which a GPU indexes slowly (why GPU code was all
/// inlined to begin with).
fn scalars(m: &Module, t: TypeId, depth: u32) -> Option<usize> {
    match m.types.get(t) {
        TypeDef::Scalar(_) => Some(1),
        TypeDef::Vector(_, n) => Some(*n as usize),
        TypeDef::Struct { fields, .. } if depth < 8 => fields
            .iter()
            .try_fold(0usize, |n, (_, ft)| Some(n.saturating_add(scalars(m, *ft, depth + 1)?))),
        TypeDef::Enum { variants, .. } if depth < 8 => {
            variants.iter().try_fold(1usize, |n, (_, p)| match p {
                Some(pt) => Some(n.saturating_add(scalars(m, *pt, depth + 1)?)),
                None => Some(n),
            })
        }
        _ => None,
    }
}

/// Callees first: an order in which every function comes after those it calls; and how many
/// calls each function has.
pub(crate) fn callee_order(m: &Module) -> Result<(Vec<usize>, Vec<u32>)> {
    let n = m.functions.len();
    let mut order = Vec::new();
    let mut state = vec![0u8; n]; // 0 new, 1 visiting, 2 done
    let mut calls = vec![0u32; n];
    fn visit(
        m: &Module,
        f: usize,
        state: &mut [u8],
        calls: &mut [u32],
        order: &mut Vec<usize>,
    ) -> Result<()> {
        match state[f] {
            2 => return Ok(()),
            1 => {
                return Err(Error::internal(format!(
                    "`{}` is recursive on the GPU",
                    m.functions[f].name
                )));
            }
            _ => {}
        }
        state[f] = 1;
        for g in visit::calls(&m.functions[f].body) {
            calls[g.index()] += 1;
            visit(m, g.index(), state, calls, order)?;
        }
        state[f] = 2;
        order.push(f);
        Ok(())
    }
    for f in 0..n {
        visit(m, f, &mut state, &mut calls, &mut order)?;
    }
    Ok((order, calls))
}

/// Which functions stay calls: big interval derivations that take and return only values a
/// call passes in registers (scalars, vectors, and structs of them without arrays), and whose
/// code, with what it inlines, only computes: no entry point's inputs, barriers, atomics or
/// textures, and no resources but the uniform data a specialized copy reads
/// (`specialize_uniform_calls`). (Entry points are written whole.)
fn outlined(m: &mut Module) -> Vec<bool> {
    // Small arguments' functions stay calls only where the inlined shader would be too big
    // to write (a creature's): elsewhere every call is inlined, as M1 measured
    // fastest (a branch-free kernel the GPU compiler sees whole). There, a function given the
    // same uniform data from several places is specialized to it first, so it can stay a call.
    let Ok((order, calls)) = callee_order(m) else { return vec![false; m.functions.len()] };
    let (keep, biggest) = outlined_with(m, &order, &calls, false, &[]);
    if biggest <= INLINE_LIMIT {
        return keep;
    }
    let (keep, _) = outlined_with(m, &order, &calls, true, &[]);
    if flattened_size(m, &order, &keep) <= SPECIALIZE_LIMIT {
        return keep;
    }
    let copies = specialize_uniform_calls(m);
    let Ok((order, calls)) = callee_order(m) else { return vec![false; m.functions.len()] };
    outlined_with(m, &order, &calls, true, &copies).0
}

/// Where a module calls a function with uniform data (a `load` of a read-only resource at a
/// fixed place), the function is copied once for that data, read where it's used, and each
/// call passes it the rest of its arguments; then the copies' own calls likewise, until none
/// is left. A copy reads the uniform as an inlined call would, and can stay a call
/// (`outlined_with`), so a function given the same data from several places appears once in
/// the WGSL rather than at each call: a creature's fold, called from a block's corners and from
/// each edge's root search, with the creature's numbers in the uniform.
fn specialize_uniform_calls(m: &mut Module) -> Vec<bool> {
    type Key = (usize, Vec<(usize, Place)>);
    // Whether the copy for a key reads parameter `i` from uniform data.
    let gone = |k: &Key, i: usize| k.1.iter().any(|(j, _)| *j == i);
    // A call's key: its callee, and its arguments that are uniform data too big to pass in
    // registers, by position. (A function given a few numbers, a part's shape, is one function
    // for every part already.)
    let key = |m: &Module,
               loads: &HashMap<ValueId, Place>,
               g: FuncId,
               args: &[Arg]|
     -> Option<Key> {
        let callee = &m.functions[g.index()];
        let big = |k: usize| {
            callee.params.get(k).is_some_and(|p| scalars(m, p.ty, 0).is_none_or(|n| n > SMALL_ARGS))
        };
        let spec: Vec<(usize, Place)> = args
            .iter()
            .enumerate()
            .filter_map(|(k, a)| match a {
                Arg::Value(v) if big(k) && callee.params.get(k).is_some_and(|p| !p.by_ref) => {
                    loads.get(v).map(|p| (k, p.clone()))
                }
                Arg::Place(p)
                    if !p.has_index()
                        && read_only(m, p)
                        && callee.params.get(k).is_some_and(|par| par.by_ref && !par.mutable) =>
                {
                    Some((k, p.clone()))
                }
                _ => None,
            })
            .collect();
        (!spec.is_empty()).then_some((g.index(), spec))
    };
    // The values that are uniform data at a fixed place: a load, a struct's field of one, or
    // a load from a local that holds one (a parameter kept in a local: stored once, whole, and
    // never written again or lent). A local holds it only after its store: in the rest of the
    // store's block and the blocks in it, which control flow can't reach without the store.
    let loads_of = |m: &Module, f: &Function| {
        let lent = address_taken(f);
        let mut stores = vec![0u32; f.locals.len()];
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Store(p, _) = s
                && let PlaceRoot::Local(l) = p.root
            {
                stores[l.index()] += 1;
            }
        });
        let mut loads: HashMap<ValueId, Place> = HashMap::new();
        uniform_loads(m, f, &f.body, &lent, &stores, &mut loads, &mut HashMap::new());
        loads
    };
    // Each function's, found once: a call changed to call a copy leaves them as they were.
    let mut loads: Vec<HashMap<ValueId, Place>> =
        m.functions.iter().map(|f| loads_of(m, f)).collect();
    let mut made: HashMap<Key, FuncId> = HashMap::new();
    // GPU code doesn't recurse, and each copy has a parameter fewer: this ends.
    loop {
        // Each call given uniform data calls its copy, if one is made; else a copy is made for
        // it, which the next round calls. The keys new this round, in the order first found.
        let mut fresh: HashMap<Key, usize> = HashMap::new();
        for (i, loads) in loads.iter().enumerate() {
            let mut body = std::mem::take(&mut m.functions[i].body);
            visit::walk_mut(&mut body, &mut |s| {
                let (Stmt::Let(_, e) | Stmt::Eval(e)) = s else { return };
                let Expr::Call(g, args) = e else { return };
                let Some(k) = key(m, loads, *g, args) else { return };
                match made.get(&k) {
                    Some(&h) => {
                        retain_by_index(args, |j| !gone(&k, j));
                        *g = h;
                    }
                    None => {
                        let next = fresh.len();
                        fresh.entry(k).or_insert(next);
                    }
                }
            });
            m.functions[i].body = body;
        }
        if fresh.is_empty() {
            break;
        }
        let mut fresh: Vec<(Key, usize)> = fresh.into_iter().collect();
        fresh.sort_unstable_by_key(|(_, at)| *at);
        for (k, _) in fresh {
            let mut g = m.functions[k.0].clone();
            let kept = retain_by_index(&mut g.params, |i| !gone(&k, i));
            let kept = |j: u32| kept[j as usize].expect("a kept parameter");
            visit::walk_mut(&mut g.body, &mut |s| {
                if let Stmt::Let(_, e) = s
                    && let Expr::Param(j) = *e
                {
                    *e = match k.1.iter().find(|(i, _)| *i as u32 == j) {
                        Some((_, p)) => Expr::Load(p.clone()),
                        None => Expr::Param(kept(j)),
                    };
                }
                // By-reference parameters are places, named by number too.
                s.for_each_place_mut(&mut |p| {
                    if let PlaceRoot::Param(j) = p.root {
                        if let Some((_, repl)) = k.1.iter().find(|(i, _)| *i as u32 == j) {
                            let mut new_p = repl.clone();
                            new_p.path.extend(p.path.iter().cloned());
                            *p = new_p;
                        } else {
                            p.root = PlaceRoot::Param(kept(j));
                        }
                    }
                });
            });
            g.name = format!("{}_u", g.name);
            loads.push(loads_of(m, &g));
            m.functions.push(g);
            made.insert(k, FuncId(m.functions.len() as u32 - 1));
        }
    }
    let mut copies = vec![false; m.functions.len()];
    for h in made.values() {
        copies[h.index()] = true;
    }
    copies
}

/// `specialize_uniform_calls`' scan of block `b`: each value that's uniform data at a fixed
/// place into `loads`, with `held` the locals that hold some where `b` starts. What a store in
/// `b` makes a local hold, it holds in the rest of `b` and the blocks in it, not after `b`.
fn uniform_loads(
    m: &Module,
    f: &Function,
    b: &Block,
    lent: &[bool],
    stores: &[u32],
    loads: &mut HashMap<ValueId, Place>,
    held: &mut HashMap<LocalId, Place>,
) {
    for s in b {
        match s {
            Stmt::Let(v, Expr::Load(p)) if !p.has_index() => {
                if read_only(m, p) {
                    loads.insert(*v, p.clone());
                } else if let PlaceRoot::Local(l) = p.root
                    && let Some(at) = held.get(&l)
                {
                    let mut at = at.clone();
                    at.path.extend(p.path.iter().cloned());
                    loads.insert(*v, at);
                }
            }
            Stmt::Let(v, Expr::Extract(base, k))
                if matches!(m.types.get(f.values[base.index()]), TypeDef::Struct { .. }) =>
            {
                if let Some(p) = loads.get(base).map(|p| p.with(Proj::Field(*k))) {
                    loads.insert(*v, p);
                }
            }
            Stmt::Store(p, v) if p.path.is_empty() => {
                if let PlaceRoot::Local(l) = p.root
                    && stores[l.index()] == 1
                    && !lent[l.index()]
                    && let Some(at) = loads.get(v)
                {
                    held.insert(l, at.clone());
                }
            }
            _ => {}
        }
        for inner in s.blocks() {
            let mut inside = held.clone();
            uniform_loads(m, f, inner, lent, stores, loads, &mut inside);
        }
    }
}

/// The size of an entry point inlined whole, in statements, past which functions that take
/// few arguments stay calls. M1's fields are at most half of it; sketch 02's shaders and the
/// wolf's are over (up to twelve times), and would be MBs of WGSL.
const INLINE_LIMIT: usize = 3500;

/// The size of a flattened module (`flattened_size`), in statements, past which functions given
/// uniform data are specialized to it (`specialize_uniform_calls`): a 70-part creature's
/// realization and shading (31,000 to 79,000 statements), whose WGSL was up to nine times the
/// 256 KiB budget. Below it (the herd's, at most 15,300), specialized calls cost the vertex pass
/// a fifth of its time, kept as calls where they were inlined.
const SPECIALIZE_LIMIT: usize = 5000;

/// Which functions stay calls (see `outlined`), with small arguments' functions too if
/// `small_calls`; and the biggest entry point's size with what it inlines. `order` and `calls`
/// are `callee_order`'s. A copy specialized to uniform data (`copies`) stays a call only where
/// two calls or more share it: called once, it's inlined, as the function it copies would have
/// been.
fn outlined_with(
    m: &Module,
    order: &[usize],
    calls: &[u32],
    small_calls: bool,
    copies: &[bool],
) -> (Vec<bool>, usize) {
    let n = m.functions.len();
    let mut keep = vec![false; n];
    let entry: HashSet<usize> = m.entry_points.iter().map(|e| e.function.index()).collect();
    // A body's size with its inlined callees, whether it only computes, and whether it does real
    // arithmetic/loops (pure metadata/facts combinators stay inlined so constant folding can erase
    // dead solver/material branches before shader emission).
    let mut size = vec![0usize; n];
    let mut pure = vec![false; n];
    let mut math = vec![false; n];
    for &f in order {
        let func = &m.functions[f];
        let (mut sz, mut ok, mut has_math) = (0usize, true, false);
        visit::walk(&func.body, &mut |s| {
            sz += 1;
            if matches!(s, Stmt::Loop { .. }) {
                has_math = true;
            }
            if let Stmt::Store(p, _) = s
                && !matches!(p.root, PlaceRoot::Local(_) | PlaceRoot::Param(_))
            {
                ok = false;
            }
            if let Some(e) = s.expr() {
                match e {
                    Expr::Call(g, _) => {
                        if !keep[g.index()] {
                            sz += size[g.index()];
                            ok &= pure[g.index()];
                            has_math |= math[g.index()];
                        } else {
                            has_math = true;
                        }
                    }
                    Expr::Binary(op, a, _)
                        if !matches!(
                            op,
                            BinOp::And
                                | BinOp::Or
                                | BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                        ) && !(matches!(op, BinOp::Add | BinOp::Sub)
                            && !m.types.has_float(func.value_ty(*a))) =>
                    {
                        has_math = true;
                    }
                    Expr::Builtin(b, _) if !matches!(b, Builtin::Min | Builtin::Max) => {
                        has_math = true;
                    }
                    Expr::Texture(op, ..)
                        if small_calls
                            && !matches!(
                                op,
                                TextureOp::Sample
                                    | TextureOp::SampleBias
                                    | TextureOp::SampleCompare
                            ) =>
                    {
                        has_math = true;
                    }
                    Expr::ArrayLength(p)
                        if small_calls
                            && matches!(p.root, PlaceRoot::Resource(_))
                            && read_only(m, p) =>
                    {
                        has_math = true;
                    }
                    Expr::EntryInput(_)
                    | Expr::Barrier
                    | Expr::Subgroup(..)
                    | Expr::Discard
                    | Expr::Atomic(..)
                    | Expr::Texture(..)
                    | Expr::TextureStore(..)
                    | Expr::Host(..)
                    | Expr::Mem(..)
                    | Expr::Addr(_)
                    | Expr::Run(_)
                    | Expr::ArrayLength(_) => ok = false,
                    _ => {}
                }
                e.for_each_place(&mut |p| match p.root {
                    PlaceRoot::Local(_) | PlaceRoot::Data(_) => {}
                    // A by-reference parameter is the caller's place, which the caller's call
                    // checks (a kept function has none: `signature`).
                    PlaceRoot::Param(_) => {}
                    // A copy specialized to uniform/storage-read data reads it directly from
                    // module-scope WGSL bindings (`specialize_uniform_calls`).
                    PlaceRoot::Resource(_)
                        if small_calls
                            && matches!(e, Expr::Load(_) | Expr::ArrayLength(_))
                            && read_only(m, p) =>
                    {
                        has_math = true;
                    }
                    _ => ok = false,
                });
            }
        });
        size[f] = sz;
        pure[f] = ok;
        math[f] = has_math;
        // How many scalars the arguments and the result hold: `None` if one isn't passed in
        // registers (or is passed by reference).
        let args = func.params.iter().try_fold(0usize, |n, p| {
            if p.by_ref { None } else { Some(n.saturating_add(scalars(m, p.ty, 0)?)) }
        });
        let ret = func.ret.map_or(Some(0), |t| scalars(m, t, 0));
        let signature = args.is_some() && ret.is_some() && !func.ret_ref;
        // Interval derivations: they're what nested derivations call from many places. And
        // any other big function whose arguments are a few registers' worth (value noise, a
        // part's shape): its body appears once, where inlined it would appear at every use of
        // the field (its distance, its gradient, its parts). Other code stays inlined, as M1
        // measured it: a field's parts called in a loop (the grazer's legs) ran slower as
        // calls, each copying its share of the uniform.
        let small = args.is_some_and(|n| n <= SMALL_ARGS) && ret.is_some_and(|n| n <= SMALL_ARGS);
        let big = if func.interval {
            sz >= OUTLINE_SIZE
        } else {
            small_calls && small && sz >= OUTLINE_SMALL
        };
        let shared = !copies.get(f).copied().unwrap_or(false) || calls[f] >= 2;
        keep[f] = !entry.contains(&f) && ok && has_math && signature && big && shared;
    }
    let biggest = entry.iter().map(|&e| size[e]).max().unwrap_or(0);
    (keep, biggest)
}

/// Inlines every call but those to `keep`'s functions, callees first.
fn inline_all(m: &mut Module, keep: &[bool]) -> Result<()> {
    let (order, calls) = callee_order(m)?;
    let n = m.functions.len();
    let mut exits: Vec<Option<Function>> = vec![None; n];
    for f in order {
        inline_into(m, f, &mut exits, keep, &[], None)?;
        if calls[f] > 0 {
            exits[f] = exit_form(m, f);
        }
    }
    Ok(())
}

/// A copy of function `f` with every call it makes written in, callees first, its counted loops
/// written out (`unroll`), and its small struct locals split into a local a field (`split_locals`, the CPU's sizes), the parts of a struct it
/// builds read where they're built (`forward_extracts`): what a derivation that reads floats and
/// conditions alone can follow where `f` itself passes a struct of both through a call (a kit
/// outline's `Signed2` and `Near2`). The functions `f` reaches are copied, the copies calling
/// copies, so nothing else changes; the copies are left unreached. `None` where `f` reaches a
/// recursive call.
pub fn flattened_copy(m: &mut Module, f: FuncId) -> Option<FuncId> {
    let reach = visit::reachable(m, f, &[]);
    // A copy of each, by the function it copies.
    let mut copy: HashMap<FuncId, FuncId> = HashMap::new();
    for &g in &reach {
        let mut c = m.functions[g.index()].clone();
        c.name = format!("{}_flat", c.name);
        let id = m.add_function(c);
        copy.insert(g, id);
    }
    for &g in &reach {
        let id = copy[&g];
        let mut body = std::mem::take(&mut m.functions[id.index()].body);
        visit::walk_mut(&mut body, &mut |s| {
            if let Stmt::Let(_, Expr::Call(h, _)) | Stmt::Eval(Expr::Call(h, _)) = s
                && let Some(&c) = copy.get(h)
            {
                *h = c;
            }
        });
        m.functions[id.index()].body = body;
    }
    // Callees first; a cycle among them is a recursion, which stays as it is.
    let copies: Vec<usize> = reach.iter().map(|g| copy[g].index()).collect();
    let mut order = Vec::new();
    let mut state: HashMap<usize, u8> = HashMap::new();
    fn visit_copy(
        m: &Module,
        f: usize,
        state: &mut HashMap<usize, u8>,
        order: &mut Vec<usize>,
    ) -> bool {
        match state.get(&f) {
            Some(2) => return true,
            Some(1) => return false,
            _ => {}
        }
        state.insert(f, 1);
        for g in visit::calls(&m.functions[f].body) {
            if !visit_copy(m, g.index(), state, order) {
                return false;
            }
        }
        state.insert(f, 2);
        order.push(f);
        true
    }
    for &c in &copies {
        if !visit_copy(m, c, &mut state, &mut order) {
            return None;
        }
    }
    let n = m.functions.len();
    let keep = vec![false; n];
    let mut exits: Vec<Option<Function>> = vec![None; n];
    for c in order {
        inline_into(m, c, &mut exits, &keep, &[], None).ok()?;
        exits[c] = exit_form(m, c);
    }
    let fc = copy[&f];
    let mut func = std::mem::take(&mut m.functions[fc.index()]);
    // A counted loop written out, as a GPU module's is: a form carried round a loop is the hull
    // of its passes, so a sentinel it starts from (an outline's `none()`, 1e30 apart) was in
    // every pass's.
    crate::unroll::unroll(m, &mut func);
    split_locals(m, &mut func, Split::Cpu);
    scalarize_unit_enums(m, &mut func);
    forward(m, &mut func);
    forward_extracts(m, &mut func);
    forward(m, &mut func);
    promote(m, &mut func);
    forward_stores(m, &mut func);
    dce(&mut func);
    forward_extracts(m, &mut func);
    for _ in 0..4 {
        let mut changed = crate::const_fold::fold_constants(m, &mut func);
        if fold_constant_branches(m, &mut func) {
            forward_stores(m, &mut func);
            forward_extracts(m, &mut func);
            changed = true;
        }
        if !changed {
            break;
        }
        dce(&mut func);
    }
    cse(&mut func);
    dce(&mut func);
    m.functions[fc.index()] = func;
    Some(fc)
}

/// `f`'s single-exit form, for inlining: `None` when its body has one exit already.
fn exit_form(m: &mut Module, f: usize) -> Option<Function> {
    let func = std::mem::take(&mut m.functions[f]);
    let form = single_exit(m, &func).map(|(nf, _)| nf);
    m.functions[f] = func;
    form
}

/// Read-only-module version of [`inline_into`] for parallel wave execution in [`inline_by_size`].
fn inline_into_ro(
    m: &Module,
    orig: &Function,
    exits: &[Option<Function>],
    keep: &[bool],
    in_loops: &[bool],
    budget: Option<(usize, &[usize])>,
) -> Result<Function> {
    let mut func = orig.clone();
    let body = std::mem::take(&mut func.body);
    let rename = vec![None; func.values.len()];
    let size = budget.map_or(0, |_| size_of(&body));
    let mut cx = Inliner {
        m,
        exits,
        f: &mut func,
        rename,
        keep,
        in_loops,
        loops: 0,
        budget,
        size,
        at: None,
    };
    let body = cx.block(body);
    func.body = body?;
    Ok(func)
}

/// Inlines `f`'s calls to the functions `keep` doesn't hold for, whose bodies are flattened
/// already: `exits` has each one's single-exit form (`None`: its body has one exit already).
/// With a `budget`, a call is inlined only while the body stays that many statements or fewer.
fn inline_into(
    m: &mut Module,
    f: usize,
    exits: &mut [Option<Function>],
    keep: &[bool],
    in_loops: &[bool],
    budget: Option<(usize, &[usize])>,
) -> Result<()> {
    let mut func = std::mem::take(&mut m.functions[f]);
    let body = std::mem::take(&mut func.body);
    let rename = vec![None; func.values.len()];
    let size = budget.map_or(0, |_| size_of(&body));
    let mut cx = Inliner {
        m,
        exits,
        f: &mut func,
        rename,
        keep,
        in_loops,
        loops: 0,
        budget,
        size,
        at: None,
    };
    let body = cx.block(body);
    func.body = body?;
    m.functions[f] = func;
    Ok(())
}

/// A body's size: its statements, at every depth, but source locations.
pub(crate) fn size_of(b: &Block) -> usize {
    let mut n = 0;
    visit::walk(b, &mut |s| n += usize::from(!matches!(s, Stmt::At(_))));
    n
}

struct Inliner<'a> {
    m: &'a Module,
    exits: &'a [Option<Function>],
    f: &'a mut Function,
    /// Values of the function being flattened that now go by another name (a call's result),
    /// by `ValueId`.
    rename: Vec<Option<ValueId>>,
    /// The functions that stay calls.
    keep: &'a [bool],
    /// The functions of those that are inlined where they're called in a loop (none, if it's
    /// empty).
    in_loops: &'a [bool],
    /// How many loops the code being copied is in.
    loops: u32,
    /// The most statements the body may grow to, and each function's size (see `inline_into`).
    budget: Option<(usize, &'a [usize])>,
    /// The body's size so far, with what's inlined into it.
    size: usize,
    /// The caller's last source location, which its code after an inlined body is at again.
    at: Option<wrela_diag::Span>,
}

impl Inliner<'_> {
    /// Whether a call to `g` is inlined: it's not kept, it fits the budget (whose size it then
    /// takes), and it's not strict code called from relaxable code.
    fn inlines(&mut self, g: FuncId) -> bool {
        // Strict code stays a call in presentation code (a relaxed build's, lowering's
        // `mark_relaxable`): inlined, relaxed SIMD would reach what it computes.
        if self.f.relaxable && !self.m.functions[g.index()].relaxable {
            return false;
        }
        let in_loop = self.loops > 0 && self.in_loops.get(g.index()).copied().unwrap_or(false);
        if self.keep[g.index()] && !in_loop {
            return false;
        }
        match self.budget {
            None => true,
            Some((most, sizes)) => {
                let grown = self.size + sizes[g.index()];
                let fits = grown <= most;
                if fits {
                    self.size = grown;
                }
                fits
            }
        }
    }

    fn block(&mut self, b: Block) -> Result<Block> {
        let mut out = Vec::new();
        for mut s in b {
            let rename = &self.rename;
            s.for_each_value_mut(&mut |x| *x = rename[x.index()].unwrap_or(*x));
            match s {
                Stmt::Let(_, Expr::Call(g, _)) | Stmt::Eval(Expr::Call(g, _))
                    if !self.inlines(g) =>
                {
                    out.push(s);
                }
                Stmt::Let(v, Expr::Call(g, args)) => {
                    let ty = self.f.value_ty(v);
                    self.rename[v.index()] = self.inline(g, &args, Some(ty), &mut out)?;
                    out.extend(self.at.map(Stmt::At));
                }
                Stmt::Eval(Expr::Call(g, args)) => {
                    self.inline(g, &args, None, &mut out)?;
                    out.extend(self.at.map(Stmt::At));
                }
                Stmt::At(span) => {
                    self.at = Some(span);
                    out.push(s);
                }
                Stmt::If { cond, then, else_, results } => {
                    let then = self.block(then)?;
                    let else_ = self.block(else_)?;
                    out.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    self.loops += 1;
                    let body = self.block(body);
                    let continuing = self.block(continuing);
                    self.loops -= 1;
                    out.push(Stmt::Loop { iter_args, body: body?, continuing: continuing?, results });
                }
                other => out.push(other),
            }
        }
        Ok(out)
    }

    /// Copies `g`'s body (already flattened) into `out`, returning the value its result now is.
    /// `ty` is the result's type (a pointer, for a projection).
    fn inline(
        &mut self,
        g: FuncId,
        args: &[Arg],
        ty: Option<TypeId>,
        out: &mut Block,
    ) -> Result<Option<ValueId>> {
        let callee = self.exits[g.index()].as_ref().unwrap_or(&self.m.functions[g.index()]);
        let locals = callee.locals.iter().map(|l| self.f.new_local(l.name.clone(), l.ty)).collect();
        let values = vec![None; callee.values.len()];
        let mut cx = Copier { callee, caller: self.f, args, values, locals, result: None };
        let copied = cx.block(&callee.body)?;
        let result = cx.result;
        // In a loop, the calls the body kept are in the loop now: those a loop inlines are.
        let copied = if self.loops > 0
            && !self.in_loops.is_empty()
            && visit::any(&copied, &mut |s| s.expr().and_then(Expr::callee).is_some())
        {
            self.rename.resize(self.f.values.len(), None);
            self.block(copied)?
        } else {
            copied
        };
        out.extend(copied);
        // The result, if a call inlined just now gave it.
        let result = result.map(|r| resolve(&self.rename, r));
        // A body that never ends (it loops forever, or traps) has no `return` to take the
        // result from: what follows the call never runs, but needs a value.
        Ok(match (result, ty) {
            (None, Some(t)) => Some(self.f.let_(out, t, Expr::Zero(t))),
            (r, _) => r,
        })
    }
}

/// A callee's body, copied into its caller with the call's arguments for its parameters.
struct Copier<'a> {
    callee: &'a Function,
    caller: &'a mut Function,
    args: &'a [Arg],
    /// The caller's value for each of the callee's, by `ValueId`, once it's defined.
    values: Vec<Option<ValueId>>,
    /// The caller's local for each of the callee's, by `LocalId`.
    locals: Vec<LocalId>,
    /// The value the callee returns.
    result: Option<ValueId>,
}

impl Copier<'_> {
    fn block(&mut self, b: &Block) -> Result<Block> {
        let mut out = Vec::new();
        for s in b {
            match s {
                Stmt::Let(v, Expr::Param(i)) => match &self.args[*i as usize] {
                    // A by-value parameter is the argument itself.
                    Arg::Value(a) => self.values[v.index()] = Some(*a),
                    Arg::Place(_) => {
                        return Err(Error::internal("a by-value parameter given a place"));
                    }
                },
                Stmt::Let(v, e) => {
                    let e = self.expr(e)?;
                    let nv = self.caller.new_value(self.callee.value_ty(*v));
                    self.values[v.index()] = Some(nv);
                    out.push(Stmt::Let(nv, e));
                }
                Stmt::Eval(e) => out.push(Stmt::Eval(self.expr(e)?)),
                Stmt::Store(p, x) => out.push(Stmt::Store(self.place(p)?, self.val(*x)?)),
                Stmt::If { cond, then, else_, results } => {
                    let cond = self.val(*cond)?;
                    let then = self.block(then)?;
                    let else_ = self.block(else_)?;
                    let mut new_results = Vec::with_capacity(results.len());
                    for &r in results {
                        let nr = self.caller.new_value(self.callee.value_ty(r));
                        self.values[r.index()] = Some(nr);
                        new_results.push(nr);
                    }
                    out.push(Stmt::If { cond, then, else_, results: new_results });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    let mut new_iter_args = Vec::with_capacity(iter_args.len());
                    for &(init, param) in iter_args {
                        let ni = self.val(init)?;
                        let np = self.caller.new_value(self.callee.value_ty(param));
                        self.values[param.index()] = Some(np);
                        new_iter_args.push((ni, np));
                    }
                    let body = self.block(body)?;
                    let continuing = self.block(continuing)?;
                    let mut new_results = Vec::with_capacity(results.len());
                    for &r in results {
                        let nr = self.caller.new_value(self.callee.value_ty(r));
                        self.values[r.index()] = Some(nr);
                        new_results.push(nr);
                    }
                    out.push(Stmt::Loop {
                        iter_args: new_iter_args,
                        body,
                        continuing,
                        results: new_results,
                    });
                }
                Stmt::Yield(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Yield(nvs));
                }
                Stmt::Break(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Break(nvs));
                }
                Stmt::Continue(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Continue(nvs));
                }
                // Single exit: the one `return` is the body's last statement.
                Stmt::Return(Some(x)) => self.result = Some(self.val(*x)?),
                Stmt::Return(None) => {}
                Stmt::Trap | Stmt::At(_) => out.push(s.clone()),
            }
        }
        Ok(out)
    }

    fn place(&self, p: &Place) -> Result<Place> {
        let mut path = Vec::new();
        let root = match &p.root {
            PlaceRoot::Local(l) => PlaceRoot::Local(self.locals[l.index()]),
            PlaceRoot::Resource(r) => PlaceRoot::Resource(*r),
            PlaceRoot::Data(d) => PlaceRoot::Data(*d),
            PlaceRoot::Ptr(v) => PlaceRoot::Ptr(self.val(*v)?),
            PlaceRoot::Param(i) => match &self.args[*i as usize] {
                Arg::Place(a) => {
                    path.extend(a.path.iter().cloned());
                    a.root.clone()
                }
                Arg::Value(_) => {
                    return Err(Error::internal("a by-reference parameter given a value"));
                }
            },
        };
        for proj in &p.path {
            path.push(match proj {
                Proj::Index(v) => Proj::Index(self.val(*v)?),
                other => other.clone(),
            });
        }
        Ok(Place { root, path })
    }

    fn expr(&self, e: &Expr) -> Result<Expr> {
        let mut e = e.clone();
        match &mut e {
            Expr::Load(p) | Expr::Run(p) | Expr::Addr(p) | Expr::ArrayLength(p) => {
                *p = self.place(p)?;
            }
            Expr::Atomic(_, p, xs) => {
                *p = self.place(p)?;
                for x in xs.iter_mut() {
                    *x = self.val(*x)?;
                }
            }
            // A call to a function that stays one.
            Expr::Call(_, args) => {
                for a in args.iter_mut() {
                    match a {
                        Arg::Value(x) => *x = self.val(*x)?,
                        Arg::Place(p) => *p = self.place(p)?,
                    }
                }
            }
            _ => {
                let mut err = None;
                e.for_each_value_mut(&mut |x| match self.val(*x) {
                    Ok(v) => *x = v,
                    Err(m) => err = Some(m),
                });
                if let Some(m) = err {
                    return Err(m);
                }
            }
        }
        Ok(e)
    }

    fn val(&self, v: ValueId) -> Result<ValueId> {
        self.values[v.index()]
            .ok_or_else(|| Error::internal(format!("v{} used before it's defined", v.0)))
    }
}

// ---- inlining on the CPU --------------------------------------------------------------------

/// The size of a body, in statements once its own callees are inlined, that the CPU inlines at
/// each of its calls; and at each of its calls in a loop, where a call costs the most (a
/// fold's step over an array of parts, called once per part). 125, not 0.5's 250: the frozen
/// herd's gzipped WASM is 4% smaller and the grazer's 16%, and neither's frame is slower in
/// Chrome or wasmtime (toolchain 0.6, §A15 of the world-class plan; the commit has the numbers).
/// A call in a loop keeps its larger limit.
const CPU_INLINE_SIZE: usize = 125;
const CPU_LOOP_INLINE_SIZE: usize = 600;

/// The most statements a CPU function grows to with what's inlined into it.
const CPU_BUDGET: usize = 4000;

/// The most statements a small function's copies may add up to, at all of its calls, for it to
/// be inlined at each: past it, it's inlined only at its calls in a loop. Functions that many
/// places call (`sin` and `cos` with their range reduction, `Vec::push`, `free`) were copied
/// into each, and the copies were 0.6 MB of the Last Green's 8.8 MB of WASM; outside a loop a
/// call costs little next to such a body, and the floor's CPU frame didn't change (2026-10-11).
/// Bodies under `CPU_SPREAD_LEAST` statements are inlined however many places call them: a call
/// and its arguments are about as big.
const CPU_SPREAD: usize = 6000;
const CPU_SPREAD_LEAST: usize = 32;

/// Inlines calls on the CPU (AC12): calls to small functions (in a loop only, when the copies at
/// all their calls would be too many statements: `CPU_SPREAD`), and the one call to a function
/// that only one place calls. A closure is a function of its own, called by an instance of the
/// function it's passed to that takes it alone; so a query that takes a closure, such as
/// `each_within`, becomes the loop a hand-written query is. The closure's body is in the loop,
/// and what it captures by reference is the caller's own locals again: an inlined callee's
/// by-reference parameter is its argument's place, so a captured scalar's address isn't taken
/// and it stays in a WASM local. (Neither wasmtime nor a browser's compiler inlines across
/// WASM functions dependably.)
///
/// Recursive functions stay calls, as do counted ones (each call counts depth, language.md
/// §8). Inlined code keeps its source locations, so a trap's location is the same; a stack
/// trace no longer shows the calls that were inlined. The functions nothing reaches any more
/// are removed.
pub fn inline_cpu(m: &mut Module) -> Result<()> {
    par_functions_mut(m, |m_ref, func| {
        fold_constant_branches(m_ref, func);
    });
    inline_by_size(m)?;
    // Inlined, a predicate whose body folded to a constant is that constant in its caller: the
    // branch on it folds now, and with it what only that branch reached (a pipeline among it).
    // A fold can make another branch's condition known through a local it settled, in the same
    // function: each function folds until nothing does. Each fold removes a branch, so it ends.
    par_functions_mut(m, |m_ref, func| {
        while fold_constant_branches(m_ref, func) {
            tidy(m_ref, func);
        }
    });
    remove_unreached(m);
    Ok(())
}

/// Cached post-inline/post-tidy result for one CPU function, keyed by its bottom-up Merkle hash
/// over `(module_env, pre_inline_fn, recursive, counted, sites, root, inlinable_callee_merkles)`.
#[derive(Clone)]
struct CachedInlinedFn {
    func: Function,
    exit: Option<Function>,
    size: usize,
    keep: bool,
    in_loops: bool,
}

fn inline_fn_cache() -> &'static RwLock<HashMap<[u8; 32], Arc<CachedInlinedFn>>> {
    static CACHE: OnceLock<RwLock<HashMap<[u8; 32], Arc<CachedInlinedFn>>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(HashMap::new()))
}

fn max_inline_cache_entries() -> usize {
    if let Ok(v) = std::env::var("WRELA_INLINE_CACHE_MAX")
        && let Ok(n) = v.parse::<usize>()
    {
        return n;
    }
    #[cfg(target_os = "linux")]
    {
        if let Ok(text) = std::fs::read_to_string("/proc/meminfo") {
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("MemTotal:")
                    && let Some(kb) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok())
                {
                    if kb / 1024 <= 16_384 {
                        return 2_048;
                    }
                    break;
                }
            }
        }
    }
    6_144
}

/// Skip caching very large post-inline functions (e.g. mega-dispatchers) so a handful of huge
/// functions cannot pin hundreds of MiB in the per-function inline cache.
const MAX_CACHED_INLINE_FN_SIZE: usize = 2_048;

/// Clears the process-local per-function CPU inline cache to reclaim RAM when idle or under
/// memory pressure.
pub fn clear_inline_cache() {
    if let Ok(mut guard) = inline_fn_cache().write() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

/// Number of entries currently held in the process-local CPU inline cache.
pub fn inline_cache_len() -> usize {
    inline_fn_cache().read().map(|g| g.len()).unwrap_or(0)
}

fn build_threads(limit: usize) -> usize {
    std::env::var("WRELA_BUILD_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()))
        .max(1)
        .min(limit.max(1))
}

/// Runs `op(&m, &mut func)` over every function in `m.functions` in parallel while preserving
/// exact function order. `m.functions` is temporarily moved out so `op` can read `m.types` and
/// `m.data` safely across threads without touching sibling functions.
fn par_functions_mut(m: &mut Module, op: impl Fn(&Module, &mut Function) + Sync) {
    let mut funcs = std::mem::take(&mut m.functions);
    let n = funcs.len();
    let threads = build_threads(n);
    if threads <= 1 || n < 16 {
        for f in &mut funcs {
            op(m, f);
        }
    } else {
        let m_ref: &Module = m;
        let chunk = n.div_ceil(threads);
        std::thread::scope(|s| {
            for slice in funcs.chunks_mut(chunk) {
                let op_ref = &op;
                s.spawn(move || {
                    for f in slice {
                        op_ref(m_ref, f);
                    }
                });
            }
        });
    }
    m.functions = funcs;
}

/// [`inline_cpu`]'s inlining, callees first in parallel topological waves with a per-function
/// bottom-up Merkle RAM cache (bit-exact with sequential postorder).
fn inline_by_size(m: &mut Module) -> Result<()> {
    let n = m.functions.len();
    if n == 0 {
        return Ok(());
    }
    let threads = build_threads(n);
    let use_cache =
        std::env::var_os("WRELA_INLINE_CACHE").as_deref() != Some(std::ffi::OsStr::new("off"));

    // 1. Collect direct callees per function (in parallel for large modules).
    let callees: Vec<Vec<FuncId>> = if threads <= 1 || n < 32 {
        m.functions.iter().map(|f| visit::calls(&f.body)).collect()
    } else {
        let funcs = &m.functions;
        let chunk = n.div_ceil(threads);
        let parts: Vec<Vec<Vec<FuncId>>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for slice in funcs.chunks(chunk) {
                hs.push(s.spawn(move || slice.iter().map(|f| visit::calls(&f.body)).collect()));
            }
            hs.into_iter().map(|h| h.join().expect("callees worker panicked")).collect()
        });
        parts.into_iter().flatten().collect()
    };

    let mut sites = vec![0u32; n];
    for g in callees.iter().flatten() {
        sites[g.index()] += 1;
    }
    let mut root = vec![false; n];
    for f in roots(m) {
        root[f] = true;
    }
    let recursive = recursive(&callees);

    // Pre-intern `bool` and any `Ptr(ret)` types needed by `single_exit_ro` so waves run read-only.
    let bool_ty = m.types.bool();
    let mut ret_ptr_tys: Vec<Option<TypeId>> = Vec::with_capacity(n);
    for f in 0..n {
        let ptr_ty = if m.functions[f].ret_ref && !recursive[f] && !m.functions[f].counted {
            m.functions[f].ret.map(|t| m.types.intern(TypeDef::Ptr(t)))
        } else {
            None
        };
        ret_ptr_tys.push(ptr_ty);
    }

    // 2. Build topological waves over non-recursive callee edges (strictly acyclic DAG).
    let mut unique_nonrec_callees: Vec<Vec<usize>> = Vec::with_capacity(n);
    for (f, cs) in callees.iter().enumerate() {
        let mut deps: Vec<usize> =
            cs.iter().map(|g| g.index()).filter(|&g| g != f && !recursive[g]).collect();
        deps.sort_unstable();
        deps.dedup();
        unique_nonrec_callees.push(deps);
    }
    fn wave_depth(f: usize, deps: &[Vec<usize>], memo: &mut [u32]) -> u32 {
        if memo[f] != u32::MAX {
            return memo[f];
        }
        let mut d = 0u32;
        for &g in &deps[f] {
            d = d.max(wave_depth(g, deps, memo) + 1);
        }
        memo[f] = d;
        d
    }
    let mut depth = vec![u32::MAX; n];
    let mut max_depth = 0u32;
    for f in 0..n {
        max_depth = max_depth.max(wave_depth(f, &unique_nonrec_callees, &mut depth));
    }
    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_depth as usize + 1];
    for (f, &d) in depth.iter().enumerate() {
        waves[d as usize].push(f);
    }

    // 3. Precompute module env hash and per-function pre-inlining hashes in parallel.
    let env_hash: [u8; 32] = if use_cache {
        let mut h = Sha256::new();
        h.update(b"wrelainl\x00\x01");
        crate::fingerprint::feed_module_env(m, &mut |b| h.update(b));
        h.finalize().into()
    } else {
        [0u8; 32]
    };
    let pre_hashes: Vec<[u8; 32]> = if !use_cache {
        Vec::new()
    } else if threads <= 1 || n < 32 {
        m.functions
            .iter()
            .map(|f| {
                let mut h = Sha256::new();
                crate::fingerprint::feed_function_standalone(f, &mut |b| h.update(b));
                h.finalize().into()
            })
            .collect()
    } else {
        let funcs = &m.functions;
        let chunk = n.div_ceil(threads);
        let parts: Vec<Vec<[u8; 32]>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for slice in funcs.chunks(chunk) {
                hs.push(s.spawn(move || {
                    slice
                        .iter()
                        .map(|f| {
                            let mut h = Sha256::new();
                            crate::fingerprint::feed_function_standalone(f, &mut |b| h.update(b));
                            h.finalize().into()
                        })
                        .collect()
                }));
            }
            hs.into_iter().map(|h| h.join().expect("pre_hash worker panicked")).collect()
        });
        parts.into_iter().flatten().collect()
    };

    let mut keep = vec![true; n];
    let mut in_loops = vec![false; n];
    let mut sizes = vec![0usize; n];
    let mut exits: Vec<Option<Function>> = vec![None; n];
    let mut merkle: Vec<[u8; 32]> = vec![[0u8; 32]; n];

    let cache = inline_fn_cache();

    // 4. Process waves bottom-up; functions within a wave are 100% independent.
    for wave in waves {
        if wave.is_empty() {
            continue;
        }
        let process_one = |f: usize| -> Result<(usize, [u8; 32], CachedInlinedFn, bool)> {
            let key = if use_cache {
                let mut h = Sha256::new();
                h.update(env_hash);
                h.update(pre_hashes[f]);
                h.update([
                    u8::from(recursive[f]),
                    u8::from(m.functions[f].counted),
                    u8::from(root[f]),
                ]);
                h.update(sites[f].to_le_bytes());
                h.update((unique_nonrec_callees[f].len() as u32).to_le_bytes());
                for &g in &unique_nonrec_callees[f] {
                    h.update((g as u32).to_le_bytes());
                    h.update([u8::from(keep[g]), u8::from(in_loops[g])]);
                    if !keep[g] || in_loops[g] {
                        h.update((sizes[g] as u64).to_le_bytes());
                        h.update(merkle[g]);
                    }
                }
                h.finalize().into()
            } else {
                [0u8; 32]
            };

            if use_cache
                && let Ok(guard) = cache.read()
                && let Some(hit) = guard.get(&key)
            {
                return Ok((f, key, (**hit).clone(), false));
            }

            let mut func = inline_into_ro(
                m,
                &m.functions[f],
                &exits,
                &keep,
                &in_loops,
                Some((CPU_BUDGET, &sizes)),
            )?;
            tidy(m, &mut func);
            let sz = size_of(&func.body);
            let once = sites[f] == 1 && !root[f];
            let mut k = true;
            let mut il = false;
            let mut ex = None;
            if !recursive[f] && !func.counted {
                let spread = sz >= CPU_SPREAD_LEAST && sz * sites[f] as usize > CPU_SPREAD;
                if (sz <= CPU_INLINE_SIZE && !spread) || once {
                    k = false;
                    ex = single_exit_ro(&m.types, bool_ty, ret_ptr_tys[f], &func).map(|(nf, _)| nf);
                } else if sz <= CPU_LOOP_INLINE_SIZE {
                    il = true;
                    ex = single_exit_ro(&m.types, bool_ty, ret_ptr_tys[f], &func).map(|(nf, _)| nf);
                }
            }
            Ok((f, key, CachedInlinedFn { func, exit: ex, size: sz, keep: k, in_loops: il }, true))
        };

        let wave_results: Vec<Result<(usize, [u8; 32], CachedInlinedFn, bool)>> =
            if threads <= 1 || wave.len() < 8 {
                wave.into_iter().map(process_one).collect()
            } else {
                let w_threads = threads.min(wave.len());
                let chunk = wave.len().div_ceil(w_threads);
                let parts: Vec<Vec<Result<(usize, [u8; 32], CachedInlinedFn, bool)>>> =
                    std::thread::scope(|s| {
                        let mut hs = Vec::new();
                        for slice in wave.chunks(chunk) {
                            let proc_ref = &process_one;
                            hs.push(s.spawn(move || slice.iter().map(|&f| proc_ref(f)).collect()));
                        }
                        hs.into_iter()
                            .map(|h| h.join().expect("inline_by_size worker panicked"))
                            .collect()
                    });
                parts.into_iter().flatten().collect()
            };

        let mut to_store: Vec<([u8; 32], CachedInlinedFn)> = Vec::new();
        for res in wave_results {
            let (f, key, entry, is_miss) = res?;
            m.functions[f] = entry.func.clone();
            exits[f] = entry.exit.clone();
            sizes[f] = entry.size;
            keep[f] = entry.keep;
            in_loops[f] = entry.in_loops;
            merkle[f] = key;
            if use_cache && is_miss && entry.size <= MAX_CACHED_INLINE_FN_SIZE {
                let mut stored = entry;
                stored.func.values.shrink_to_fit();
                stored.func.locals.shrink_to_fit();
                stored.func.body.shrink_to_fit();
                if let Some(ref mut ex) = stored.exit {
                    ex.values.shrink_to_fit();
                    ex.locals.shrink_to_fit();
                    ex.body.shrink_to_fit();
                }
                to_store.push((key, stored));
            }
        }
        let max_entries = max_inline_cache_entries();
        if !to_store.is_empty()
            && max_entries > 0
            && let Ok(mut guard) = cache.write()
        {
            if guard.len() + to_store.len() >= max_entries {
                guard.clear();
                guard.shrink_to_fit();
            }
            for (k, v) in to_store {
                if guard.len() < max_entries {
                    guard.insert(k, Arc::new(v));
                }
            }
        }
    }
    Ok(())
}

/// A CPU function's clean-up after inlining: its struct locals split, parts read through, loads
/// that read what's known reused, and what nothing uses dropped.
fn tidy(m: &Module, f: &mut Function) {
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

// ---- splitting struct locals -----------------------------------------------------------------

/// The most fields a struct local has for it to be split, and the most bytes (CPU).
const SPLIT_FIELDS: usize = 12;
const SPLIT_BYTES: u32 = 256;

/// The fewest bytes a GPU struct local has for it to be split, and the most fields.
const GPU_SPLIT_BYTES: u32 = 64;
const GPU_SPLIT_FIELDS: usize = 64;

/// Which locals [`split_locals`] splits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    /// Small structs and integer vectors, into WASM locals.
    Cpu,
    /// Large structs (from [`GPU_SPLIT_BYTES`]): a copy of uniform data with a field changed
    /// keeps only that field (GPU flattening).
    Gpu,
}

/// Splits each small local of a struct type (a tuple's too) whose address isn't taken into a
/// local per field, the fields' own structs again, so that a tuple a function builds and takes apart
/// at once, such as an inlined `mirrored`'s `(vec3, bool)` or a fold's `(f32, Tissue)`, lives in
/// WASM locals rather than in its frame. A vector of `i32`s, `u32`s or `f64`s splits into its
/// components the same way, unless a value indexes it. A store of the whole is a store of each
/// field; a load of the whole builds it again from its fields' loads (which `forward_extracts`
/// then reads through).
///
/// On the GPU ([`Split::Gpu`]) it splits large structs alone, of any size: what matters there
/// is that a copy of a uniform's struct with a field changed (`var b = self; b.mask = m`) is no
/// copy of the rest, whose fields [`forward`] then reads where they lie.
fn split_locals(m: &Module, f: &mut Function, how: Split) {
    // Nested structs split a level a round.
    for _ in 0..4 {
        // Only locals something mentions (a split one is mentioned no more).
        let mut mentions = vec![0u32; f.locals.len()];
        visit::count_local_mentions(&f.body, &mut mentions);
        let mut split = vec![false; f.locals.len()];
        for (i, l) in f.locals.iter().enumerate() {
            let size = || crate::layout::layout(&m.types, l.ty).size;
            split[i] = mentions[i] > 0
                && match how {
                    Split::Cpu => {
                        split_parts(m, l.ty)
                            .is_some_and(|ps| !ps.is_empty() && ps.len() <= SPLIT_FIELDS)
                            && size() <= SPLIT_BYTES
                    }
                    Split::Gpu => {
                        matches!(m.types.get(l.ty), TypeDef::Struct { fields, .. }
                            if !fields.is_empty() && fields.len() <= GPU_SPLIT_FIELDS)
                            && size() >= GPU_SPLIT_BYTES
                    }
                };
        }
        // On the GPU, a local read whole whose value goes anywhere but to have its fields read
        // stays whole: a split local read whole is built again from its fields at each read, and
        // a struct passed on whole (to a function that stays a call: a ray's march's distance,
        // each step) was built a field at a time inside the loop (the engine's picture, 45% slower
        // on the M4 with 630217c's split). Read whole only to read its fields, it splits, and
        // `forward_extracts` reads each where it lies.
        if how == Split::Gpu {
            let mut whole: HashMap<ValueId, LocalId> = HashMap::new();
            visit::walk(&f.body, &mut |s| {
                if let Stmt::Let(v, Expr::Load(p)) = s
                    && let Some(l) = p.whole_local()
                {
                    whole.insert(*v, l);
                }
            });
            if !whole.is_empty() {
                visit::walk(&f.body, &mut |s| {
                    if let Stmt::Let(_, Expr::Extract(..)) = s {
                        return;
                    }
                    s.for_each_value(&mut |v| {
                        if let Some(l) = whole.get(&v) {
                            split[l.index()] = false;
                        }
                    });
                });
            }
        }
        // A local whose place goes anywhere but a load or a store stays whole, as does a vector
        // indexed by a value.
        visit::walk(&f.body, &mut |s| match s {
            Stmt::Store(..) | Stmt::Let(_, Expr::Load(_)) => s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local()
                    && matches!(p.path.first(), Some(Proj::Index(_)))
                {
                    split[l.index()] = false;
                }
            }),
            s => s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local() {
                    split[l.index()] = false;
                }
            }),
        });
        if !split.iter().any(|&x| x) {
            return;
        }
        // Each split local's fields' locals.
        let mut parts: Vec<Vec<LocalId>> = vec![Vec::new(); f.locals.len()];
        for i in 0..split.len() {
            if !split[i] {
                continue;
            }
            let (name, ty) = (f.locals[i].name.clone(), f.locals[i].ty);
            let ps = split_parts(m, ty).expect("checked");
            parts[i] = ps.into_iter().map(|(n, t)| f.new_local(format!("{name}.{n}"), t)).collect();
        }
        let mut body = std::mem::take(&mut f.body);
        split_block(f, &mut body, &parts);
        f.body = body;
    }
}

/// The parts a local of type `t` splits into, named: a struct's fields (a tuple's too), or the
/// components of a vector that `scalarize` computes a component at a time. None for others.
fn split_parts(m: &Module, t: TypeId) -> Option<Vec<(String, TypeId)>> {
    match m.types.get(t) {
        TypeDef::Struct { fields, .. } => Some(fields.clone()),
        TypeDef::Vector(s, n) if *s != Scalar::F32 => {
            let ct = m.types.lookup(&TypeDef::Scalar(*s))?;
            Some(
                ["x", "y", "z", "w"][..usize::from(*n)]
                    .iter()
                    .map(|c| (c.to_string(), ct))
                    .collect(),
            )
        }
        _ => None,
    }
}

fn split_block(f: &mut Function, b: &mut Block, parts: &[Vec<LocalId>]) {
    // The split local a place is in, and the place in its field's (or component's) local.
    let inner = |p: &Place| -> Option<Place> {
        let l = p.root_local()?;
        let ls = parts.get(l.index()).filter(|ls| !ls.is_empty())?;
        let k = match p.path.first() {
            Some(Proj::Field(k)) => *k as usize,
            Some(Proj::Comp(k)) => usize::from(*k),
            _ => return None,
        };
        Some(Place { root: PlaceRoot::Local(ls[k]), path: p.path[1..].to_vec() })
    };
    let whole = |p: &Place| -> Option<&Vec<LocalId>> {
        let l = p.root_local()?;
        parts.get(l.index()).filter(|ls| !ls.is_empty() && p.path.is_empty())
    };
    visit::expand(b, &mut |s, b| match s {
        Stmt::Store(ref p, v) if whole(p).is_some() => {
            for (k, &l) in whole(p).expect("checked").iter().enumerate() {
                let x = f.let_(b, f.locals[l.index()].ty, Expr::Extract(v, k as u32));
                b.push(Stmt::Store(Place::local(l), x));
            }
        }
        Stmt::Store(ref p, v) if inner(p).is_some() => {
            b.push(Stmt::Store(inner(p).expect("checked"), v));
        }
        Stmt::Let(v, Expr::Load(ref p)) if whole(p).is_some() => {
            let xs = whole(p)
                .expect("checked")
                .iter()
                .map(|&l| f.let_(b, f.locals[l.index()].ty, Expr::Load(Place::local(l))))
                .collect();
            b.push(Stmt::Let(v, Expr::Construct(f.value_ty(v), xs)));
        }
        Stmt::Let(v, Expr::Load(ref p)) if inner(p).is_some() => {
            b.push(Stmt::Let(v, Expr::Load(inner(p).expect("checked"))));
        }
        s => b.push(s),
    });
}

/// Whether `t` is a payload-less enum (`Option<EmptyProof>`, etc.): every variant carries `None`.
fn is_unit_enum(types: &Types, t: TypeId) -> bool {
    matches!(types.get(t), TypeDef::Enum { variants, .. } if variants.iter().all(|(_, p)| p.is_none()))
}

/// Scalarizes locals of payload-less enums (such as `Option<EmptyProof>`) to `u32` tag locals
/// when their address is not taken and every whole load only reads the tag or copies to another
/// scalarized local. Eliminates stack slots on WASM and unlocks `if_convert` + `select` erasure
/// on the GPU.
fn scalarize_unit_enums(m: &Module, f: &mut Function) {
    let Some(u32_ty) = m.types.lookup(&TypeDef::Scalar(Scalar::U32)) else {
        return;
    };
    let taken = address_taken(f);
    let mut cand: Vec<bool> = f
        .locals
        .iter()
        .enumerate()
        .map(|(i, l)| !taken[i] && is_unit_enum(&m.types, l.ty))
        .collect();
    if !cand.iter().any(|&c| c) {
        return;
    }
    let mut whole_load: Vec<Option<LocalId>> = vec![None; f.values.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Load(p)) => {
            if let Some(l) = p.root_local()
                && cand[l.index()]
            {
                if p.path.is_empty() {
                    whole_load[v.index()] = Some(l);
                } else if p.path.as_slice() != [Proj::Field(0)] {
                    cand[l.index()] = false;
                }
            }
        }
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local()
                && cand[l.index()]
                && !p.path.is_empty()
            {
                cand[l.index()] = false;
            }
        }
        _ => {}
    });
    // Check every use of a whole load of a candidate local.
    let mut deps: Vec<(LocalId, LocalId)> = Vec::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(_, Expr::Extract(x, 0)) if whole_load[x.index()].is_some() => {}
        Stmt::Store(p, v) => {
            p.for_each_value(&mut |x| {
                if let Some(l) = whole_load[x.index()] {
                    cand[l.index()] = false;
                }
            });
            if let Some(src) = whole_load[v.index()] {
                if p.path.is_empty()
                    && let Some(dst) = p.root_local()
                    && cand[dst.index()]
                {
                    deps.push((src, dst));
                } else {
                    cand[src.index()] = false;
                }
            }
        }
        _ => s.for_each_value(&mut |x| {
            if let Some(l) = whole_load[x.index()] {
                cand[l.index()] = false;
            }
        }),
    });
    // Propagate disqualifications: if `dst` isn't scalarized, `src` copied into it cannot be.
    let mut changed = true;
    while changed {
        changed = false;
        for &(src, dst) in &deps {
            if cand[src.index()] && !cand[dst.index()] {
                cand[src.index()] = false;
                changed = true;
            }
        }
    }
    if !cand.iter().any(|&c| c) {
        return;
    }
    let mut variant_tag: HashMap<ValueId, u32> = HashMap::new();
    let mut zero_enum: HashSet<ValueId> = HashSet::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Variant(et, k, None)) if is_unit_enum(&m.types, *et) => {
            variant_tag.insert(*v, m.types.tag(*et, *k));
        }
        Stmt::Let(v, Expr::Zero(t)) if is_unit_enum(&m.types, *t) => {
            zero_enum.insert(*v);
        }
        _ => {}
    });
    for (i, l) in f.locals.iter_mut().enumerate() {
        if cand[i] {
            l.ty = u32_ty;
        }
    }
    let mut scalar_load = vec![false; f.values.len()];
    for (vi, wl) in whole_load.iter().enumerate() {
        if let Some(l) = *wl
            && cand[l.index()]
        {
            f.values[vi] = u32_ty;
            scalar_load[vi] = true;
        }
    }
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    #[allow(clippy::too_many_arguments)]
    fn rewrite(
        f: &mut Function,
        b: &mut Block,
        cand: &[bool],
        scalar_load: &[bool],
        variant_tag: &HashMap<ValueId, u32>,
        zero_enum: &HashSet<ValueId>,
        u32_ty: TypeId,
        rename: &mut Vec<Option<ValueId>>,
    ) {
        let old = std::mem::take(b);
        for mut s in old {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            match s {
                Stmt::Let(w, Expr::Extract(x, 0))
                    if scalar_load.get(x.index()).copied().unwrap_or(false) =>
                {
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    rename[w.index()] = Some(x);
                }
                Stmt::Let(v, Expr::Load(p)) if p.root_local().is_some_and(|l| cand[l.index()]) => {
                    let l = p.root_local().expect("local");
                    b.push(Stmt::Let(v, Expr::Load(Place::local(l))));
                }
                Stmt::Store(p, v)
                    if p.path.is_empty() && p.root_local().is_some_and(|l| cand[l.index()]) =>
                {
                    let l = p.root_local().expect("local");
                    let val = if scalar_load.get(v.index()).copied().unwrap_or(false) {
                        v
                    } else if let Some(&tag) = variant_tag.get(&v) {
                        f.let_(b, u32_ty, Expr::Const(Const::U32(tag)))
                    } else if zero_enum.contains(&v) {
                        f.let_(b, u32_ty, Expr::Const(Const::U32(0)))
                    } else {
                        f.let_(b, u32_ty, Expr::Extract(v, 0))
                    };
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    b.push(Stmt::Store(Place::local(l), val));
                }
                Stmt::If { cond, mut then, mut else_, results } => {
                    rewrite(
                        f,
                        &mut then,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    rewrite(
                        f,
                        &mut else_,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    b.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                    rewrite(
                        f,
                        &mut body,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    rewrite(
                        f,
                        &mut continuing,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    b.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                other => b.push(other),
            }
        }
    }
    let mut body = std::mem::take(&mut f.body);
    rewrite(f, &mut body, &cand, &scalar_load, &variant_tag, &zero_enum, u32_ty, &mut rename);
    f.body = body;
}

/// Simplifies comparisons against `select(cond, c1, c2)` (such as `Option<EmptyProof>` tags
/// after `scalarize_unit_enums` + `if_convert`: `select(cond, 1u, 0u) == 1u` -> `cond`),
/// double negations `!!x` -> `x`, and redundant `select(c, x, x)` -> `x`.
fn simplify_select_cmp(f: &mut Function) -> bool {
    let mut consts: HashMap<ValueId, Const> = HashMap::new();
    let mut selects: HashMap<ValueId, (ValueId, ValueId, ValueId)> = HashMap::new();
    let mut nots: HashMap<ValueId, ValueId> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(v, e) = s {
            match e {
                Expr::Const(c) => {
                    consts.insert(*v, c.clone());
                }
                Expr::Select { cond, if_true, if_false } => {
                    selects.insert(*v, (*cond, *if_true, *if_false));
                }
                Expr::Unary(UnOp::Not, x) => {
                    nots.insert(*v, *x);
                }
                _ => {}
            }
        }
    });
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut changed = false;
    fn go(
        b: &mut Block,
        consts: &HashMap<ValueId, Const>,
        selects: &HashMap<ValueId, (ValueId, ValueId, ValueId)>,
        nots: &HashMap<ValueId, ValueId>,
        rename: &mut [Option<ValueId>],
        changed: &mut bool,
    ) {
        b.retain_mut(|s| {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            match s {
                Stmt::Let(v, Expr::Select { if_true, if_false, .. }) if if_true == if_false => {
                    rename[v.index()] = Some(*if_true);
                    *changed = true;
                    return false;
                }
                Stmt::Let(v, Expr::Unary(UnOp::Not, x)) if let Some(&inner) = nots.get(x) => {
                    rename[v.index()] = Some(resolve(rename, inner));
                    *changed = true;
                    return false;
                }
                Stmt::Let(v, e @ Expr::Binary(BinOp::Eq | BinOp::Ne, _, _)) => {
                    let Expr::Binary(op, a, b_val) = *e else { unreachable!() };
                    let eq = op == BinOp::Eq;
                    // `x == true` -> `x`, `x == false` -> `!x`, and dual for `!=`.
                    if let Some((other, Const::Bool(k))) = consts
                        .get(&b_val)
                        .map(|c| (a, c))
                        .or_else(|| consts.get(&a).map(|c| (b_val, c)))
                    {
                        if eq == *k {
                            rename[v.index()] = Some(other);
                            *changed = true;
                            return false;
                        } else {
                            *e = Expr::Unary(UnOp::Not, other);
                            *changed = true;
                            return true;
                        }
                    }
                    // `select(cond, c1, c2) == k` -> `cond` / `!cond` / `const bool`.
                    let pair = selects
                        .get(&a)
                        .zip(consts.get(&b_val))
                        .or_else(|| selects.get(&b_val).zip(consts.get(&a)));
                    if let Some((&(cond, t_v, f_v), k)) = pair
                        && let (Some(ct), Some(cf)) = (consts.get(&t_v), consts.get(&f_v))
                    {
                        let t_eq = same_const(ct, k) == eq;
                        let f_eq = same_const(cf, k) == eq;
                        match (t_eq, f_eq) {
                            (true, true) => {
                                *e = Expr::Const(Const::Bool(true));
                                *changed = true;
                            }
                            (false, false) => {
                                *e = Expr::Const(Const::Bool(false));
                                *changed = true;
                            }
                            (true, false) => {
                                rename[v.index()] = Some(resolve(rename, cond));
                                *changed = true;
                                return false;
                            }
                            (false, true) => {
                                *e = Expr::Unary(UnOp::Not, resolve(rename, cond));
                                *changed = true;
                            }
                        }
                    }
                }
                _ => {}
            }
            for inner in s.blocks_mut() {
                go(inner, consts, selects, nots, rename, changed);
            }
            true
        });
    }
    let mut body = std::mem::take(&mut f.body);
    go(&mut body, &consts, &selects, &nots, &mut rename, &mut changed);
    f.body = body;
    changed
}

/// Reads a part of a value built from its parts as that part: `Extract(Construct(t, xs), i)` is
/// `xs[i]`, `Extract(Variant(et, k, _), 0)` is `Const::U32(tag)`, and `Extract(Variant(et, k,
/// Some(p)), 1 + k)` is `p`.
fn forward_extracts(m: &Module, f: &mut Function) {
    let mut built: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
    let mut variants: HashMap<ValueId, (u32, u32, Option<ValueId>)> = HashMap::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Construct(t, xs)) => {
            let whole = match m.types.get(*t) {
                TypeDef::Struct { .. } => true,
                TypeDef::Vector(_, n) | TypeDef::Matrix(n, _) => xs.len() == *n as usize,
                _ => false,
            };
            if whole {
                built.insert(*v, xs.clone());
            }
        }
        Stmt::Let(v, Expr::Variant(et, k, payload)) => {
            variants.insert(*v, (m.types.tag(*et, *k), *k, *payload));
        }
        _ => {}
    });
    if built.is_empty() && variants.is_empty() {
        return;
    }
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    fn go(
        b: &mut Block,
        built: &HashMap<ValueId, Vec<ValueId>>,
        variants: &HashMap<ValueId, (u32, u32, Option<ValueId>)>,
        rename: &mut [Option<ValueId>],
    ) {
        b.retain_mut(|s| {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            if let Stmt::Let(w, e) = s
                && let Expr::Extract(x, i) = *e
            {
                if let Some(xs) = built.get(&x) {
                    rename[w.index()] = Some(resolve(rename, xs[i as usize]));
                    return false;
                }
                if let Some(&(tag, k, payload)) = variants.get(&x) {
                    if i == 0 {
                        *e = Expr::Const(Const::U32(tag));
                        return true;
                    }
                    if i == 1 + k
                        && let Some(p) = payload
                    {
                        rename[w.index()] = Some(resolve(rename, p));
                        return false;
                    }
                }
            }
            for inner in s.blocks_mut() {
                go(inner, built, variants, rename);
            }
            true
        });
    }
    // The parts a construct holds are renamed as they're reached: each is defined before it, so
    // its renaming is known by then.
    let mut body = std::mem::take(&mut f.body);
    go(&mut body, &built, &variants, &mut rename);
    f.body = body;
}

/// A read-only struct or array loaded whole (`v = load p`), whose every use takes a part of it
/// (`v.k`, `v[i]`), is read part by part where each is used (`load p.k`, `load p[i]`): no copy of
/// the whole in each invocation's memory (language.md §18.13). The place is read-only for the
/// whole dispatch, so a read moved later reads the same; its index values are defined before
/// the whole load, so wherever its parts are used. Repeated until no such load is left, so a
/// part that is itself only taken apart is read the same way.
fn narrow_loads(m: &Module, f: &mut Function) {
    for _ in 0..16 {
        let mut whole: HashMap<ValueId, Place> = HashMap::new();
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Let(v, Expr::Load(p)) = s
                && read_only(m, p)
                && matches!(
                    m.types.get(f.value_ty(*v)),
                    TypeDef::Struct { .. } | TypeDef::Array(..)
                )
            {
                whole.insert(*v, p.clone());
            }
        });
        // Only those whose every use takes a part.
        visit::walk(&f.body, &mut |s| match s {
            Stmt::Let(_, e @ (Expr::Extract(parted, _) | Expr::ExtractDyn(parted, _))) => {
                e.for_each_value(&mut |y| {
                    if y != *parted {
                        whole.remove(&y);
                    }
                });
            }
            _ => s.for_each_value(&mut |y| {
                whole.remove(&y);
            }),
        });
        if whole.is_empty() {
            return;
        }
        let u = m.types.lookup(&TypeDef::Scalar(Scalar::U32));
        let mut body = std::mem::take(&mut f.body);
        visit::expand(&mut body, &mut |s, out| match s {
            Stmt::Let(w, Expr::Extract(x, k)) if whole.contains_key(&x) => {
                let p = &whole[&x];
                let at = match m.types.get(f.value_ty(x)) {
                    TypeDef::Struct { .. } => p.clone().with(Proj::Field(k)),
                    _ => {
                        let Some(u) = u else {
                            out.push(Stmt::Let(w, Expr::Extract(x, k)));
                            return;
                        };
                        let i = f.new_value(u);
                        out.push(Stmt::Let(i, Expr::Const(Const::U32(k))));
                        p.clone().with(Proj::Index(i))
                    }
                };
                out.push(Stmt::Let(w, Expr::Load(at)));
            }
            Stmt::Let(w, Expr::ExtractDyn(x, i)) if whole.contains_key(&x) => {
                out.push(Stmt::Let(w, Expr::Load(whole[&x].clone().with(Proj::Index(i)))));
            }
            s => out.push(s),
        });
        f.body = body;
        dce(f);
    }
}

/// The size from which an aggregate stays where it's made, used or not: a value larger than
/// the stack traps when its function is entered (language.md §2), whether or not it's read.
/// (Every stack is larger than this.)
pub const KEEP_BYTES: u32 = 1 << 20;

/// Whether `e` makes a value of `KEEP_BYTES` or more.
fn huge(m: &Module, e: &Expr, f: &Function) -> bool {
    let t = match e {
        Expr::Construct(t, _) | Expr::Zero(t) | Expr::Variant(t, ..) => *t,
        Expr::Splat(x, _) | Expr::Swizzle(x, _) | Expr::Select { if_true: x, .. } => f.value_ty(*x),
        _ => return false,
    };
    m.types.is_aggregate(t) && crate::layout::layout(&m.types, t).size >= KEEP_BYTES
}

/// Whether `e` can't trap or do anything else, and reads nothing that can change: constants,
/// values built from parts or taken apart, float arithmetic (but in a debug build, which checks
/// each float it computes for NaN, `Module::nan_message`), comparisons and bit operations, and
/// conversions that can't fail; but not a value of `KEEP_BYTES` or more. Such a value can be
/// dropped if nothing uses it, or computed later.
fn inert(m: &Module, f: &Function, e: &Expr) -> bool {
    if huge(m, e, f) {
        return false;
    }
    let is_float = |v: ValueId| m.types.element_scalar(f.value_ty(v)).is_some_and(Scalar::is_float);
    let float = |v: ValueId| m.nan_message.is_none() && is_float(v);
    match e {
        Expr::Const(_)
        | Expr::Zero(_)
        | Expr::Construct(..)
        | Expr::Variant(..)
        | Expr::Extract(..)
        | Expr::Splat(..)
        | Expr::Swizzle(..)
        | Expr::Bitcast(..)
        | Expr::Select { .. } => true,
        // Integer arithmetic is checked, and a shift by too much traps.
        Expr::Binary(op, a, _) => {
            float(*a)
                || op.is_comparison()
                || matches!(
                    op,
                    BinOp::WrappingAdd
                        | BinOp::WrappingSub
                        | BinOp::WrappingMul
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::And
                        | BinOp::Or
                )
        }
        Expr::Unary(op, a) => float(*a) || matches!(op, UnOp::Not),
        Expr::Builtin(_, xs) => xs.iter().all(|x| float(*x)),
        // A float out of an integer's range traps.
        Expr::Convert(x, _) => !is_float(*x),
        _ => false,
    }
}

/// Drops the values nothing uses that are `inert`, or loads of a local's own storage without an
/// index (which is checked). Then the stores to locals nothing reads any more.
fn drop_dead_values(m: &Module, f: &mut Function) {
    let mut uses = vec![0u32; f.values.len()];
    let mut defs = vec![None; f.values.len()];
    visit::walk(&f.body, &mut |s| {
        s.for_each_value(&mut |v| uses[v.index()] += 1);
        if let Stmt::Let(v, e) = s {
            defs[v.index()] = Some(e);
        }
    });
    // Removing a value removes its operand uses too. Follow those to the newly dead values,
    // instead of recounting and sweeping the entire body once per link in a dead chain.
    let mut work: Vec<usize> =
        (0..uses.len()).filter(|&i| uses[i] == 0 && defs[i].is_some()).collect();
    let mut used = vec![true; f.values.len()];
    while let Some(v) = work.pop() {
        let Some(e) = defs[v].take() else { continue };
        let removable = match e {
            Expr::Load(p) => m.local_storage(f, p).is_some() && !p.has_index(),
            e => inert(m, f, e),
        };
        if removable {
            used[v] = false;
            e.for_each_value(&mut |operand| {
                let count = &mut uses[operand.index()];
                *count -= 1;
                if *count == 0 {
                    work.push(operand.index());
                }
            });
        }
    }
    // A removable value has no effect, so `sweep` drops it; every store stays.
    sweep(&mut f.body, &used, &vec![true; f.locals.len()]);
    drop_dead_stores(m, f);
}

/// Moves each `inert` value that only one branch of a later `if` uses into that branch, so the
/// other doesn't compute it: a fold's `(f32, C)` that only a join reads, built at every item
/// though most are skipped (and built in memory, being an aggregate). Never into a loop, which
/// would compute it again each time round.
fn sink_values(m: &Module, f: &mut Function) {
    let mut body = std::mem::take(&mut f.body);
    sink_block(m, f, &mut body);
    f.body = body;
}

/// A branch of an `if`, as `sink_block` sees it: the values it uses, and the statements moved
/// to its start (the last first).
type Arm = (HashSet<ValueId>, Vec<Stmt>);

fn sink_block(m: &Module, f: &Function, b: &mut Block) {
    // Fast path: if this block has no `If`, nothing in `b` can sink into one.
    if !b.iter().any(|s| matches!(s, Stmt::If { .. })) {
        for s in b.iter_mut() {
            for inner in s.blocks_mut() {
                sink_block(m, f, inner);
            }
        }
        return;
    }
    // Only inert `Stmt::Let(v, e)` defined directly in `b` can ever be sunk into an `If` in `b`.
    let mut candidates: HashSet<ValueId> = HashSet::new();
    for s in b.iter() {
        if let Stmt::Let(v, e) = s
            && inert(m, f, e)
        {
            candidates.insert(*v);
        }
    }
    if candidates.is_empty() {
        for s in b.iter_mut() {
            for inner in s.blocks_mut() {
                sink_block(m, f, inner);
            }
        }
        return;
    }
    let n = b.len();
    // Each candidate value's users among the block's statements (counting what's nested in them).
    let mut users: HashMap<ValueId, Vec<usize>> = HashMap::with_capacity(candidates.len());
    for (j, s) in b.iter().enumerate() {
        visit::walk(std::slice::from_ref(s), &mut |st| {
            st.for_each_value(&mut |v| {
                if candidates.contains(&v) {
                    let list = users.entry(v).or_default();
                    if list.last() != Some(&j) {
                        list.push(j);
                    }
                }
            });
        });
    }
    // For each `if`: computed lazily only when a candidate's sole non-moved user is that `if`.
    let mut branch: Vec<Option<[Arm; 2]>> = vec![None; n];
    let mut moved = vec![false; n];
    // From the last, so a value's parts follow it into the branch it went to.
    for i in (0..n).rev() {
        let Stmt::Let(v, _) = &b[i] else { continue };
        if !candidates.contains(v) {
            continue;
        }
        let v = *v;
        let Some(us) = users.get(&v) else { continue };
        let mut later = us.iter().copied().filter(|&j| j > i && !moved[j]);
        let Some(j) = later.next() else { continue };
        if later.any(|k| k != j) {
            continue;
        }
        let Stmt::If { cond, then, else_, .. } = &b[j] else { continue };
        if *cond == v {
            continue;
        }
        let arms = branch[j].get_or_insert_with(|| {
            let mut u0 = HashSet::new();
            visit::walk(then, &mut |st| {
                st.for_each_value(&mut |x| {
                    if candidates.contains(&x) {
                        u0.insert(x);
                    }
                });
            });
            let mut u1 = HashSet::new();
            visit::walk(else_, &mut |st| {
                st.for_each_value(&mut |x| {
                    if candidates.contains(&x) {
                        u1.insert(x);
                    }
                });
            });
            [(u0, Vec::new()), (u1, Vec::new())]
        });
        let k = match (arms[0].0.contains(&v), arms[1].0.contains(&v)) {
            (true, false) => 0,
            (false, true) => 1,
            _ => continue,
        };
        let s = b[i].clone();
        s.for_each_value(&mut |x| {
            if candidates.contains(&x) {
                arms[k].0.insert(x);
                users.entry(x).or_default().push(j);
            }
        });
        arms[k].1.push(s);
        moved[i] = true;
    }
    let old = std::mem::take(b);
    for (i, mut s) in old.into_iter().enumerate() {
        if moved[i] {
            continue;
        }
        if let (Stmt::If { then, else_, .. }, Some([(_, a), (_, c)])) = (&mut s, branch[i].take()) {
            // Moved last first: their order, reversed back.
            if !a.is_empty() {
                then.splice(0..0, a.into_iter().rev());
            }
            if !c.is_empty() {
                else_.splice(0..0, c.into_iter().rev());
            }
        }
        for inner in s.blocks_mut() {
            sink_block(m, f, inner);
        }
        b.push(s);
    }
}

// ---- branches on constants (CPU) ------------------------------------------------------------

/// Replaces each `if` whose condition is a constant `bool` with the branch it takes. Code
/// behind `if debug_build()` is then not in a release build, and neither are the functions
/// only it calls (a failed `assert`'s formatted values, std's checks of declared bounds). A
/// condition read from a local that only known values were stored in is known too: `a && b`
/// and `a || b` hold their value in one, so `if test_build() && counting` is folded as well.
/// Whether anything folded.
///
/// `a && b` and `a || b` on values (both evaluated) fold where one side's value settles the
/// result, a comparison of two integer or finite float constants folds to its result
/// (`len() == N`, `FACTS.lip < 1e12`), and reads of read-only constant data fields
/// (`FACTS.may_transmit`) fold to their constant scalars. Nothing else is folded: wasm-opt folds
/// the CPU's remaining arithmetic.
fn fold_constant_branches(m: &Module, f: &mut Function) -> bool {
    let taken = address_taken(f);
    let body = std::mem::take(&mut f.body);
    let mut fold = Fold {
        m,
        values: HashMap::new(),
        ints: HashMap::new(),
        floats: HashMap::new(),
        renames: HashMap::new(),
        changed: false,
    };
    let mut new_body = fold.block(body, &mut HashMap::new(), &taken);
    if !fold.renames.is_empty() {
        let renames = &fold.renames;
        visit::walk_mut(&mut new_body, &mut |s| {
            s.for_each_value_mut(&mut |v| {
                let mut cur = *v;
                while let Some(&next) = renames.get(&cur) {
                    if next == cur {
                        break;
                    }
                    cur = next;
                }
                *v = cur;
            });
        });
    }
    f.body = new_body;
    fold.changed
}

/// An integer constant's value, widened, with its scalar.
fn int_const(c: &Const) -> Option<(Scalar, i128)> {
    Some(match *c {
        Const::I32(x) => (Scalar::I32, i128::from(x)),
        Const::U32(x) => (Scalar::U32, i128::from(x)),
        Const::I64(x) => (Scalar::I64, i128::from(x)),
        Const::U64(x) => (Scalar::U64, i128::from(x)),
        Const::Small(s, x) => (s, i128::from(x)),
        _ => return None,
    })
}

/// A finite float constant's value, widened, with its scalar.
fn float_const(c: &Const) -> Option<(Scalar, f64)> {
    match *c {
        Const::F32(x) if x.is_finite() => Some((Scalar::F32, f64::from(x))),
        Const::F64(x) if x.is_finite() => Some((Scalar::F64, x)),
        Const::F16(x) if x.is_finite() => Some((Scalar::F16, f64::from(x))),
        _ => None,
    }
}

/// Reads a scalar constant out of read-only module data at `p`, if `p` reaches one statically.
fn const_data_at(m: &Module, p: &Place, ints: &HashMap<ValueId, (Scalar, i128)>) -> Option<Const> {
    let PlaceRoot::Data(d) = p.root else { return None };
    if m.state == Some(d) || m.writable.contains(&d) {
        return None;
    }
    let data = m.data.get(d.index())?;
    let mut cur = &data.value;
    let mut ty = data.ty;
    for proj in &p.path {
        match proj {
            Proj::Field(k) => match (m.types.get(ty), cur) {
                (TypeDef::Struct { fields, .. }, ConstValue::Parts(ps)) => {
                    cur = ps.get(*k as usize)?;
                    ty = fields.get(*k as usize)?.1;
                }
                (TypeDef::Enum { .. }, ConstValue::Variant(v, payload)) => {
                    if *k == 0 {
                        return Some(Const::U32(m.types.tag(ty, *v)));
                    }
                    if *k == 1 + *v {
                        cur = payload.as_deref()?;
                        ty = m.types.field(ty, *k)?;
                    } else {
                        return None;
                    }
                }
                _ => return None,
            },
            Proj::Comp(c) => match (m.types.get(ty), cur) {
                (TypeDef::Vector(..), ConstValue::Parts(ps)) => {
                    cur = ps.get(usize::from(*c))?;
                    ty = m.types.part(ty, u32::from(*c))?;
                }
                _ => return None,
            },
            Proj::Index(iv) => {
                let &(_, idx) = ints.get(iv)?;
                let idx = usize::try_from(idx).ok()?;
                match (m.types.get(ty), cur) {
                    (TypeDef::Array(e, _), ConstValue::Parts(ps)) => {
                        cur = ps.get(idx)?;
                        ty = *e;
                    }
                    (TypeDef::Array(e, _), ConstValue::Bytes(bs)) => {
                        let &b = bs.get(idx)?;
                        if matches!(m.types.get(*e), TypeDef::Scalar(Scalar::U8)) {
                            return Some(Const::Small(Scalar::U8, i64::from(b)));
                        }
                        return None;
                    }
                    (TypeDef::Vector(..), ConstValue::Parts(ps)) => {
                        cur = ps.get(idx)?;
                        ty = m.types.part(ty, idx as u32)?;
                    }
                    _ => return None,
                }
            }
        }
    }
    match cur {
        ConstValue::Scalar(c) => Some(c.clone()),
        _ => None,
    }
}

/// What [`fold_constant_branches`] knows: the `bool` values known, the integer and finite float
/// constants, and whether it folded anything.
struct Fold<'m> {
    m: &'m Module,
    values: HashMap<ValueId, bool>,
    ints: HashMap<ValueId, (Scalar, i128)>,
    floats: HashMap<ValueId, (Scalar, f64)>,
    renames: HashMap<ValueId, ValueId>,
    changed: bool,
}

impl Fold<'_> {
    fn resolve_val(&self, mut v: ValueId) -> ValueId {
        while let Some(&next) = self.renames.get(&v) {
            if next == v {
                break;
            }
            v = next;
        }
        v
    }

    fn propagate_known(&mut self, dst: ValueId, src: ValueId) {
        let src = self.resolve_val(src);
        if let Some(&b) = self.values.get(&src) {
            self.values.insert(dst, b);
        }
        if let Some(&iv) = self.ints.get(&src) {
            self.ints.insert(dst, iv);
        }
        if let Some(&fv) = self.floats.get(&src) {
            self.floats.insert(dst, fv);
        }
    }
    fn record_const(&mut self, v: ValueId, c: &Const) {
        if let Const::Bool(b) = *c {
            self.values.insert(v, b);
        } else if let Some(k) = int_const(c) {
            self.ints.insert(v, k);
        } else if let Some(f) = float_const(c) {
            self.floats.insert(v, f);
        }
    }

    /// The value of `op` on `a` and `b`, where they settle it.
    fn binary(&self, op: BinOp, a: ValueId, b: ValueId) -> Option<bool> {
        let (x, y) = (self.values.get(&a).copied(), self.values.get(&b).copied());
        match op {
            BinOp::And if x == Some(false) || y == Some(false) => return Some(false),
            BinOp::And => return x.zip(y).map(|(x, y)| x && y),
            BinOp::Or if x == Some(true) || y == Some(true) => return Some(true),
            BinOp::Or => return x.zip(y).map(|(x, y)| x || y),
            BinOp::Eq if x.is_some() && y.is_some() => return Some(x == y),
            BinOp::Ne if x.is_some() && y.is_some() => return Some(x != y),
            _ => {}
        }
        if let (Some(&(sa, x)), Some(&(sb, y))) = (self.ints.get(&a), self.ints.get(&b))
            && sa == sb
        {
            return Some(match op {
                BinOp::Eq => x == y,
                BinOp::Ne => x != y,
                BinOp::Lt => x < y,
                BinOp::Le => x <= y,
                BinOp::Gt => x > y,
                BinOp::Ge => x >= y,
                _ => return None,
            });
        }
        if let (Some(&(sa, x)), Some(&(sb, y))) = (self.floats.get(&a), self.floats.get(&b))
            && sa == sb
        {
            return Some(match op {
                BinOp::Eq => x == y,
                BinOp::Ne => x != y,
                BinOp::Lt => x < y,
                BinOp::Le => x <= y,
                BinOp::Gt => x > y,
                BinOp::Ge => x >= y,
                _ => return None,
            });
        }
        None
    }

    /// Folds `b`. `self.values` are the `bool` values known; `locals` the `bool` each local
    /// holds where that's known (a local whose address isn't `taken`, which only its own stores
    /// write).
    fn block(&mut self, b: Block, locals: &mut HashMap<LocalId, bool>, taken: &[bool]) -> Block {
        let mut out = Vec::with_capacity(b.len());
        for mut s in b {
            if !self.renames.is_empty() {
                s.for_each_value_mut(&mut |v| {
                    let mut cur = *v;
                    while let Some(&next) = self.renames.get(&cur) {
                        if next == cur {
                            break;
                        }
                        cur = next;
                    }
                    *v = cur;
                });
            }
            match s {
                Stmt::Let(v, Expr::Const(c)) => {
                    self.record_const(v, &c);
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Let(v, Expr::Unary(UnOp::Neg, x))
                    if let Some(&(s, f)) = self.floats.get(&x) =>
                {
                    let nf = -f;
                    let c = match s {
                        Scalar::F32 => Const::F32(nf as f32),
                        Scalar::F64 => Const::F64(nf),
                        Scalar::F16 => Const::F16(nf as f32),
                        _ => unreachable!(),
                    };
                    self.floats.insert(v, (s, nf));
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Let(v, Expr::Binary(op, a, b)) if let Some(c) = self.binary(op, a, b) => {
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Unary(UnOp::Not, x)) if self.values.contains_key(&x) => {
                    let c = !self.values[&x];
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Select { cond, if_true, if_false })
                    if let Some(&c) = self.values.get(&cond) =>
                {
                    let chosen = if c { if_true } else { if_false };
                    if let Some(&bval) = self.values.get(&chosen) {
                        self.values.insert(v, bval);
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(Const::Bool(bval))));
                    } else if let Some(&(sc, iv)) = self.ints.get(&chosen) {
                        self.ints.insert(v, (sc, iv));
                        let cval = match sc {
                            Scalar::I32 => Const::I32(iv as i32),
                            Scalar::U32 => Const::U32(iv as u32),
                            Scalar::I64 => Const::I64(iv as i64),
                            Scalar::U64 => Const::U64(iv as u64),
                            s => Const::Small(s, iv as i64),
                        };
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(cval)));
                    } else if let Some(&(sc, fv)) = self.floats.get(&chosen) {
                        self.floats.insert(v, (sc, fv));
                        let cval = match sc {
                            Scalar::F32 => Const::F32(fv as f32),
                            Scalar::F64 => Const::F64(fv),
                            Scalar::F16 => Const::F16(fv as f32),
                            _ => unreachable!(),
                        };
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(cval)));
                    } else {
                        out.push(Stmt::Let(v, Expr::Select { cond, if_true, if_false }));
                    }
                }
                Stmt::Let(v, Expr::Load(p))
                    if p.path.is_empty()
                        && let Some(&c) = p.root_local().and_then(|l| locals.get(&l)) =>
                {
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Load(ref p))
                    if let Some(c) = const_data_at(self.m, p, &self.ints) =>
                {
                    self.record_const(v, &c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Store(p, v) => {
                    if let Some(l) = p.root_local() {
                        match self.values.get(&v) {
                            Some(&c) if p.path.is_empty() && !taken[l.index()] => {
                                locals.insert(l, c);
                            }
                            _ => {
                                locals.remove(&l);
                            }
                        }
                    }
                    out.push(Stmt::Store(p, v));
                }
                Stmt::If { cond, then, else_, results } => {
                    match self.values.get(&cond).copied() {
                        Some(c) => {
                            self.changed = true;
                            let taken_branch = if c { then } else { else_ };
                            let mut folded = self.block(taken_branch, locals, taken);
                            if !results.is_empty()
                                && matches!(folded.last(), Some(Stmt::Yield(ys)) if ys.len() == results.len())
                            {
                                if let Some(Stmt::Yield(ys)) = folded.pop() {
                                    for (&rv, yv) in results.iter().zip(ys.into_iter()) {
                                        let yv = self.resolve_val(yv);
                                        self.propagate_known(rv, yv);
                                        self.renames.insert(rv, yv);
                                    }
                                }
                            }
                            out.extend(folded);
                        }
                        None => {
                            // A local is known after the `if` where both branches leave it the same.
                            let mut on_else = locals.clone();
                            let then = self.block(then, locals, taken);
                            let else_ = self.block(else_, &mut on_else, taken);
                            locals.retain(|l, c| on_else.get(l) == Some(c));
                            if !results.is_empty()
                                && let (Some(Stmt::Yield(ty)), Some(Stmt::Yield(ey))) =
                                    (then.last(), else_.last())
                                && ty.len() == results.len()
                                && ey.len() == results.len()
                            {
                                for (i, &rv) in results.iter().enumerate() {
                                    let tv = self.resolve_val(ty[i]);
                                    let ev = self.resolve_val(ey[i]);
                                    if let (Some(&bt), Some(&be)) =
                                        (self.values.get(&tv), self.values.get(&ev))
                                        && bt == be
                                    {
                                        self.values.insert(rv, bt);
                                    }
                                    if let (Some(&it), Some(&ie)) =
                                        (self.ints.get(&tv), self.ints.get(&ev))
                                        && it == ie
                                    {
                                        self.ints.insert(rv, it);
                                    }
                                    if let (Some(&ft), Some(&fe)) =
                                        (self.floats.get(&tv), self.floats.get(&ev))
                                        && ft.0 == fe.0
                                        && ft.1.to_bits() == fe.1.to_bits()
                                    {
                                        self.floats.insert(rv, ft);
                                    }
                                }
                            }
                            out.push(Stmt::If { cond, then, else_, results });
                        }
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    // A local the loop stores to holds what the pass before left, in it and
                    // after it: unknown.
                    let mut stored = Vec::new();
                    for b in [&body, &continuing] {
                        visit::walk(b, &mut |s| {
                            if let Stmt::Store(p, _) = s
                                && let Some(l) = p.root_local()
                            {
                                stored.push(l);
                            }
                        });
                    }
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    let body = self.block(body, locals, taken);
                    // The continuing block is reached by each `continue` too, not only from the
                    // body's end, so what the body's end knows of them isn't known there.
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    let continuing = self.block(continuing, locals, taken);
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    out.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                s => out.push(s),
            }
            // What follows a branch that always leaves the block never runs.
            if matches!(
                out.last(),
                Some(Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap)
            ) {
                break;
            }
        }
        out
    }
}

// ---- range-based comparison folding and redundant-guard erasure -----------------------------

/// Uses flow-sensitive static range analysis (`crate::ranges::FlowEnv`) to:
/// - fold integer comparisons proven always true or always false to `Const::Bool`
///   (e.g. `(k & 7) < 8` or loop/branch-narrowed guards),
/// - erase redundant float guards (`abs(nonneg) -> x`, `saturate(x in [0,1]) -> x`,
///   `clamp(x in [lo,hi], lo, hi) -> x`, and settled `min`/`max` on bounded finite floats).
fn range_simplify(m: &Module, f: &mut Function) -> bool {
    let body = std::mem::take(&mut f.body);
    let rename = vec![None; f.values.len()];
    let mut cx = RangeSimp { m, f, rename, has_renames: false, changed: false };
    let mut env = crate::ranges::FlowEnv::new();
    let mut body = cx.block(body, &mut env);
    let rename = cx.rename;
    let has_renames = cx.has_renames;
    let changed = cx.changed;
    if has_renames {
        visit::walk_mut(&mut body, &mut |s| {
            s.for_each_value_mut(&mut |x| *x = resolve(&rename, *x));
        });
    }
    f.body = body;
    changed
}

struct RangeSimp<'a> {
    m: &'a Module,
    f: &'a Function,
    rename: Vec<Option<ValueId>>,
    has_renames: bool,
    changed: bool,
}

impl RangeSimp<'_> {
    fn block(&mut self, body: Block, env: &mut crate::ranges::FlowEnv) -> Block {
        let mut out = Vec::with_capacity(body.len());
        for mut s in body {
            if self.has_renames {
                s.for_each_value_mut(&mut |x| *x = resolve(&self.rename, *x));
            }
            match s {
                Stmt::If { cond, then, else_, results } => {
                    let then_exits = crate::ranges::always_exits(&then);
                    let else_exits = crate::ranges::always_exits(&else_);
                    let mut then_env = env.clone();
                    then_env.narrow_cond(&self.m.types, self.f, cond, true);
                    let then = self.block(then, &mut then_env);
                    let mut else_env = env.clone();
                    else_env.narrow_cond(&self.m.types, self.f, cond, false);
                    let else_ = self.block(else_, &mut else_env);
                    if then_exits && !else_exits {
                        *env = else_env;
                    } else if else_exits && !then_exits {
                        *env = then_env;
                    } else {
                        env.havoc_written(self.m, &then);
                        env.havoc_written(self.m, &else_);
                    }
                    out.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    let ind = env.detect_loop_induction(&self.m.types, self.f, &body, &continuing);
                    env.havoc_written(self.m, &body);
                    env.havoc_written(self.m, &continuing);
                    let mut loop_env = env.clone();
                    if let Some((local, range, _)) = ind {
                        loop_env.local_ints.insert(local, range);
                    }
                    let body = self.block(body, &mut loop_env);
                    let mut cont_env = env.clone();
                    let continuing = self.block(continuing, &mut cont_env);
                    out.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                Stmt::Let(v, e) => {
                    if let Some(target) = self.redundant_guard(env, &e)
                        && self.f.value_ty(v) == self.f.value_ty(target)
                    {
                        self.rename[v.index()] = Some(target);
                        self.has_renames = true;
                        self.changed = true;
                        continue;
                    }
                    let e = if let Some(b) = self.settled_cmp(env, &e) {
                        self.changed = true;
                        Expr::Const(Const::Bool(b))
                    } else {
                        e
                    };
                    env.record_let(&self.m.types, self.f, v, &e);
                    out.push(Stmt::Let(v, e));
                }
                Stmt::Store(p, v) => {
                    env.record_store(&self.m.types, self.f, &p, v);
                    out.push(Stmt::Store(p, v));
                }
                other => out.push(other),
            }
        }
        out
    }

    fn settled_cmp(&self, env: &crate::ranges::FlowEnv, e: &Expr) -> Option<bool> {
        let &Expr::Binary(op, a, b) = e else { return None };
        if !op.is_comparison() {
            return None;
        }
        let s = self.m.types.as_scalar(self.f.value_ty(a))?;
        if s.is_int() {
            let ra = env.int_of(&self.m.types, self.f, a)?;
            let rb = env.int_of(&self.m.types, self.f, b)?;
            return match op {
                BinOp::Lt if ra.hi < rb.lo => Some(true),
                BinOp::Lt if ra.lo >= rb.hi => Some(false),
                BinOp::Le if ra.hi <= rb.lo => Some(true),
                BinOp::Le if ra.lo > rb.hi => Some(false),
                BinOp::Gt if ra.lo > rb.hi => Some(true),
                BinOp::Gt if ra.hi <= rb.lo => Some(false),
                BinOp::Ge if ra.lo >= rb.hi => Some(true),
                BinOp::Ge if ra.hi < rb.lo => Some(false),
                BinOp::Eq if ra.lo == ra.hi && rb.lo == rb.hi && ra.lo == rb.lo => Some(true),
                BinOp::Eq if ra.hi < rb.lo || rb.hi < ra.lo => Some(false),
                BinOp::Ne if ra.lo == ra.hi && rb.lo == rb.hi && ra.lo == rb.lo => Some(false),
                BinOp::Ne if ra.hi < rb.lo || rb.hi < ra.lo => Some(true),
                _ => None,
            };
        }
        None
    }

    fn redundant_guard(&self, env: &crate::ranges::FlowEnv, e: &Expr) -> Option<ValueId> {
        let Expr::Builtin(b, xs) = e else { return None };
        match (b, xs.as_slice()) {
            (Builtin::Abs, [x]) if env.is_nonneg_float(*x) => Some(*x),
            (Builtin::Saturate, [x]) => {
                let (lo, hi) = env.float_of(*x)?;
                (lo >= 0.0 && hi <= 1.0).then_some(*x)
            }
            (Builtin::Clamp, [x, lo_v, hi_v]) => {
                let (xlo, xhi) = env.float_of(*x)?;
                let (llo, lhi) = env.float_of(*lo_v)?;
                let (hlo, hhi) = env.float_of(*hi_v)?;
                (lhi <= hlo && xlo >= lhi && xhi <= hlo && llo <= hhi).then_some(*x)
            }
            (Builtin::Max, [a, b]) => {
                let (alo, ahi) = env.float_of(*a)?;
                let (blo, bhi) = env.float_of(*b)?;
                if alo >= bhi {
                    Some(*a)
                } else if blo >= ahi {
                    Some(*b)
                } else {
                    None
                }
            }
            (Builtin::Min, [a, b]) => {
                let (alo, ahi) = env.float_of(*a)?;
                let (blo, bhi) = env.float_of(*b)?;
                if ahi <= blo {
                    Some(*a)
                } else if bhi <= alo {
                    Some(*b)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

// ---- loads that read what's read already (CPU) ----------------------------------------------

/// Gives a load of a place that was loaded or stored already, where nothing since could have
/// changed it, the value loaded or stored; then drops the stores to locals nothing reads. An inlined
/// closure's argument is often an element its caller just read (AC12): `f(points[i])` after
/// `points[i] - p`. The load is a bounds check and a copy, and the closure's copy of it a store.
///
/// A store to a local's own storage, where the local's address isn't taken, changes only
/// loads from that local. Any other write (through a pointer, a by-reference parameter or a
/// run; a call; a host or memory operation) may change every other load.
fn reuse_loads(m: &Module, f: &mut Function) {
    let taken = address_taken(f);
    let mut cx = Reuse { m, f, taken, rename: Vec::new(), known: Loaded::default() };
    cx.rename = vec![None; cx.f.values.len()];
    let mut body = std::mem::take(&mut cx.f.body);
    cx.block(&mut body);
    cx.f.body = body;
    drop_dead_stores(m, f);
}

/// Which locals' addresses are taken: places in them that a pointer, a run, an atomic or a
/// by-reference argument points to.
pub(crate) fn address_taken(f: &Function) -> Vec<bool> {
    let mut taken = vec![false; f.locals.len()];
    visit::walk(&f.body, &mut |s| {
        if let Some(e @ (Expr::Addr(_) | Expr::Run(_) | Expr::Atomic(..) | Expr::Call(..))) =
            s.expr()
        {
            e.for_each_place(&mut |p| {
                if let Some(l) = p.root_local() {
                    taken[l.index()] = true;
                }
            });
        }
    });
    taken
}

/// Scoped map of known loads with O(1) per-local / non-own invalidation and undo-log rollback
/// across `If` and `Loop` branches (avoids cloning the whole map at every branch).
#[derive(Default)]
struct Loaded {
    map: HashMap<Place, (ValueId, Option<LocalId>)>,
    /// Places currently in `map` rooted at a given local (keyed by `root_local()`).
    by_root: HashMap<LocalId, Vec<Place>>,
    /// Places currently in `map` whose `own` is `None`.
    non_own: Vec<Place>,
    /// Undo log: `(place, previous_entry)` for rolling back to a saved checkpoint.
    undo: Vec<(Place, Option<(ValueId, Option<LocalId>)>)>,
}

impl Loaded {
    fn get(&self, p: &Place) -> Option<(ValueId, Option<LocalId>)> {
        self.map.get(p).copied()
    }

    fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    fn insert(&mut self, p: Place, val: (ValueId, Option<LocalId>)) {
        let prev = self.map.insert(p.clone(), val);
        if prev.is_none() {
            if let Some(l) = p.root_local() {
                self.by_root.entry(l).or_default().push(p.clone());
            }
            if val.1.is_none() {
                self.non_own.push(p.clone());
            }
        } else if prev.unwrap().1 != val.1 && val.1.is_none() {
            self.non_own.push(p.clone());
        }
        self.undo.push((p, prev));
    }

    fn remove(&mut self, p: &Place) {
        if let Some(prev) = self.map.remove(p) {
            self.undo.push((p.clone(), Some(prev)));
        }
    }

    fn remove_root_local(&mut self, l: LocalId) {
        if let Some(places) = self.by_root.remove(&l) {
            for p in places {
                if let Some(prev) = self.map.remove(&p) {
                    self.undo.push((p, Some(prev)));
                }
            }
        }
    }

    fn remove_non_own(&mut self) {
        let places = std::mem::take(&mut self.non_own);
        for p in places {
            if let Some(prev) = self.map.get(&p).copied()
                && prev.1.is_none()
            {
                self.map.remove(&p);
                self.undo.push((p, Some(prev)));
            }
        }
    }

    /// Reverts all mutations back to `mark`, returning the places that were touched since `mark`
    /// along with their final value right before rollback (`None` if removed).
    fn rollback(&mut self, mark: usize) -> HashMap<Place, Option<(ValueId, Option<LocalId>)>> {
        let mut final_vals: HashMap<Place, Option<(ValueId, Option<LocalId>)>> = HashMap::new();
        for (p, _) in &self.undo[mark..] {
            final_vals.entry(p.clone()).or_insert_with(|| self.map.get(p).copied());
        }
        while self.undo.len() > mark {
            let (p, prev) = self.undo.pop().unwrap();
            match prev {
                Some(v) => {
                    let existed = self.map.insert(p.clone(), v).is_some();
                    if !existed {
                        if let Some(l) = p.root_local() {
                            self.by_root.entry(l).or_default().push(p.clone());
                        }
                        if v.1.is_none() {
                            self.non_own.push(p);
                        }
                    }
                }
                None => {
                    self.map.remove(&p);
                }
            }
        }
        final_vals
    }

    fn rollback_discard(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (p, prev) = self.undo.pop().unwrap();
            match prev {
                Some(v) => {
                    let existed = self.map.insert(p.clone(), v).is_some();
                    if !existed {
                        if let Some(l) = p.root_local() {
                            self.by_root.entry(l).or_default().push(p.clone());
                        }
                        if v.1.is_none() {
                            self.non_own.push(p);
                        }
                    }
                }
                None => {
                    self.map.remove(&p);
                }
            }
        }
    }
}

struct Reuse<'a> {
    m: &'a Module,
    f: &'a mut Function,
    /// The locals whose address is taken: their storage is memory that other writes can reach.
    taken: Vec<bool>,
    rename: Vec<Option<ValueId>>,
    known: Loaded,
}

impl Reuse<'_> {
    /// The local whose own storage `p` is in, if it is: the path doesn't go through a run or a
    /// pointer.
    fn own(&self, p: &Place) -> Option<LocalId> {
        self.m.local_storage(self.f, p).filter(|l| !self.taken[l.index()])
    }

    /// What a statement's writes make unknown (not counting the blocks in it).
    fn forget(&mut self, s: &Stmt) {
        match s {
            Stmt::Store(p, _) => match self.own(p) {
                Some(l) => self.known.remove_root_local(l),
                None => self.known.remove_non_own(),
            },
            Stmt::Let(_, e) | Stmt::Eval(e) => {
                // A memory operation that only reads writes nothing.
                let reads = matches!(
                    e,
                    Expr::Mem(
                        MemOp::HeapBase
                            | MemOp::Pages
                            | MemOp::Load(_)
                            | MemOp::Ptr
                            | MemOp::Addr
                            | MemOp::ThreadBlock,
                        _
                    )
                );
                if e.has_effect() && !reads {
                    self.known.remove_non_own();
                }
            }
            _ => {}
        }
    }

    /// What `b` and the blocks in it make unknown, wherever it ends.
    fn forget_all(&mut self, b: &Block) {
        visit::walk(b, &mut |s| self.forget(s));
    }

    fn block(&mut self, b: &mut Block) {
        let old = std::mem::take(b);
        for mut s in old {
            let rename = &self.rename;
            s.for_each_value_mut(&mut |x| *x = rename[x.index()].unwrap_or(*x));
            match s {
                Stmt::Let(v, Expr::Load(p)) => {
                    if let Some((was, _)) = self.known.get(&p) {
                        self.rename[v.index()] = Some(was);
                        continue;
                    }
                    let own = self.own(&p);
                    self.known.insert(p.clone(), (v, own));
                    b.push(Stmt::Let(v, Expr::Load(p)));
                }
                Stmt::If { cond, mut then, mut else_, results } => {
                    let mark = self.known.checkpoint();
                    self.block(&mut then);
                    let a_diff = self.known.rollback(mark);
                    self.block(&mut else_);
                    let c_diff = self.known.rollback(mark);
                    // Only keys touched in at least one arm could possibly differ from `known`
                    // after the `if`; remove any key whose value after `then` or `else_` doesn't
                    // still match its pre-`if` value.
                    let mut to_remove = Vec::new();
                    for (p, after_a) in &a_diff {
                        if let Some(before) = self.known.get(p)
                            && *after_a != Some(before)
                        {
                            to_remove.push(p.clone());
                        }
                    }
                    for (p, after_c) in &c_diff {
                        if let Some(before) = self.known.get(p)
                            && *after_c != Some(before)
                        {
                            to_remove.push(p.clone());
                        }
                    }
                    for p in to_remove {
                        self.known.remove(&p);
                    }
                    b.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                    // What's known at the top of every iteration: what the loop never changes.
                    self.forget_all(&body);
                    self.forget_all(&continuing);
                    let mark = self.known.checkpoint();
                    self.block(&mut body);
                    self.known.rollback_discard(mark);
                    self.block(&mut continuing);
                    self.known.rollback_discard(mark);
                    b.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                Stmt::Store(p, x) => {
                    // What's stored in a local's own storage is what a load of it reads next.
                    let s = Stmt::Store(p.clone(), x);
                    self.forget(&s);
                    if let Some(l) = self.own(&p) {
                        self.known.insert(p, (x, Some(l)));
                    }
                    b.push(s);
                }
                s => {
                    self.forget(&s);
                    b.push(s);
                }
            }
        }
    }
}

/// Drops the stores to locals that nothing reads (and whose place has no index, which could
/// trap). A store through a run or a pointer a local holds reads the local.
fn drop_dead_stores(m: &Module, f: &mut Function) {
    let mut read = vec![false; f.locals.len()];
    let through = |p: &Place| p.root_local().is_some() && m.local_storage(f, p).is_none();
    visit::walk(&f.body, &mut |s| {
        let mut mark = |p: &Place| {
            if let Some(l) = p.root_local() {
                read[l.index()] = true;
            }
        };
        match s {
            Stmt::Store(p, _) if through(p) => mark(p),
            Stmt::Store(..) => {}
            s => {
                if let Some(e) = s.expr() {
                    e.for_each_place(&mut mark);
                }
            }
        }
    });
    fn sweep(b: &mut Block, read: &[bool]) {
        b.retain_mut(|s| {
            for inner in s.blocks_mut() {
                sweep(inner, read);
            }
            !matches!(s, Stmt::Store(p, _)
                if p.root_local().is_some_and(|l| !read[l.index()]) && !p.has_index())
        });
    }
    sweep(&mut f.body, &read);
}

/// The functions a CPU module's code is entered at: its exports, its tasks and its thread
/// entries.
fn roots(m: &Module) -> Vec<usize> {
    let exports = m.exports.iter().map(|e| e.1);
    let entries = m.thread_entries.iter().map(|e| e.1);
    exports.chain(m.tasks.iter().copied()).chain(entries).map(|f| f.index()).collect()
}

/// An order of the functions in which each comes after those it calls, but where calls make a
/// cycle (each function in a cycle comes after the callees outside it).
/// Which functions are in a cycle of calls: Tarjan's strongly connected components.
fn recursive(callees: &[Vec<FuncId>]) -> Vec<bool> {
    struct Tarjan<'a> {
        callees: &'a [Vec<FuncId>],
        index: Vec<u32>,
        low: Vec<u32>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: u32,
        cyclic: Vec<bool>,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, f: usize) {
            (self.index[f], self.low[f]) = (self.next, self.next);
            self.next += 1;
            self.stack.push(f);
            self.on_stack[f] = true;
            let callees = self.callees;
            for g in callees[f].iter().map(|g| g.index()) {
                if self.index[g] == u32::MAX {
                    self.visit(g);
                    self.low[f] = self.low[f].min(self.low[g]);
                } else if self.on_stack[g] {
                    self.low[f] = self.low[f].min(self.index[g]);
                }
            }
            if self.low[f] == self.index[f] {
                let mut component = Vec::new();
                while let Some(g) = self.stack.pop() {
                    self.on_stack[g] = false;
                    component.push(g);
                    if g == f {
                        break;
                    }
                }
                let cyclic = component.len() > 1 || callees[f].iter().any(|g| g.index() == f);
                for g in component {
                    self.cyclic[g] = cyclic;
                }
            }
        }
    }
    let n = callees.len();
    let mut t = Tarjan {
        callees,
        index: vec![u32::MAX; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        cyclic: vec![false; n],
    };
    for f in 0..n {
        if t.index[f] == u32::MAX {
            t.visit(f);
        }
    }
    t.cyclic
}

/// Removes the CPU functions that nothing reaches from the module's roots, and renumbers the
/// rest.
fn remove_unreached(m: &mut Module) {
    let remap = retain_reached(m, roots(m));
    let renumber = |f: &mut FuncId| *f = FuncId(remap[f.index()].expect("a reached function"));
    m.exports.iter_mut().for_each(|e| renumber(&mut e.1));
    m.tasks.iter_mut().for_each(renumber);
    m.thread_entries.iter_mut().for_each(|e| renumber(&mut e.1));
}

/// Removes the functions that nothing reaches from `roots`, and renumbers the calls in the
/// rest: each function's new index, by its old one.
fn retain_reached(m: &mut Module, roots: Vec<usize>) -> Vec<Option<u32>> {
    let mut reached = vec![false; m.functions.len()];
    let mut work = roots;
    while let Some(f) = work.pop() {
        if !std::mem::replace(&mut reached[f], true) {
            visit::walk(&m.functions[f].body, &mut |s| {
                if let Some(g) = s.expr().and_then(Expr::callee) {
                    work.push(g.index());
                }
            });
        }
    }
    let remap = retain_by_index(&mut m.functions, |i| reached[i]);
    for f in &mut m.functions {
        visit::walk_mut(&mut f.body, &mut |s| {
            if let Stmt::Let(_, Expr::Call(g, _)) | Stmt::Eval(Expr::Call(g, _)) = s {
                *g = FuncId(remap[g.index()].expect("a callee is reached"));
            }
        });
    }
    remap
}

// ---- forwarding reads of uniform data -------------------------------------------------------

/// Whether a place's data can't change while an invocation runs: a uniform or a read-only
/// storage buffer.
fn read_only(m: &Module, p: &Place) -> bool {
    matches!(&p.root, PlaceRoot::Resource(r)
        if matches!(m.resources[r.index()].kind, ResourceKind::Uniform { .. } | ResourceKind::StorageRead))
}

/// Rewrites reads of values that are (parts of) read-only resources into loads of the resource
/// itself, through locals that are written once, or written whole each time with what the same
/// read-only place holds ([`forwardable_copies`]).
fn forward(m: &Module, f: &mut Function) {
    loop {
        let fwd = forwardable_copies(m, f);
        let mut src: HashMap<ValueId, Place> = HashMap::new();
        let mut local_src: HashMap<LocalId, Place> = HashMap::new();
        let mut changed = false;
        let mut body = std::mem::take(&mut f.body);
        forward_block(m, f, &mut body, &fwd, &mut src, &mut local_src, &mut changed);
        f.body = body;
        if !changed {
            break;
        }
    }
}

/// Locals written exactly once, as a whole, by a store that comes before every read of them in
/// the same block (so it dominates them), and never written through or pointed to.
fn forwardable_locals(f: &Function) -> HashSet<LocalId> {
    let (whole_stores, excluded) = local_writes(f);
    let candidate: Vec<bool> =
        (0..f.locals.len()).map(|l| whole_stores[l] == 1 && !excluded[l]).collect();
    dominated(f, &candidate)
}

/// [`forwardable_locals`], and the locals written whole more than once, each time with a value
/// read from the same read-only place, whose first store comes before every other mention of
/// them in its block: each read reads what that place holds, whichever store it follows. (A
/// call inlined into each copy of a loop [`crate::unroll`] wrote out stores its by-value
/// argument, a uniform's struct, into the same local once a copy.)
fn forwardable_copies(m: &Module, f: &Function) -> HashSet<LocalId> {
    let (whole_stores, excluded) = local_writes(f);
    let mut read: HashMap<ValueId, &Place> = HashMap::new();
    let mut stored: Vec<Vec<ValueId>> = vec![Vec::new(); f.locals.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Load(p)) if read_only(m, p) => {
            read.insert(*v, p);
        }
        Stmt::Store(p, v) if p.path.is_empty() => {
            if let Some(l) = p.root_local() {
                stored[l.index()].push(*v);
            }
        }
        _ => {}
    });
    let same_place = |vs: &[ValueId]| {
        let first = vs.first().and_then(|v| read.get(v));
        first.is_some() && vs.iter().all(|v| read.get(v) == first)
    };
    let candidate: Vec<bool> = (0..f.locals.len())
        .map(|l| {
            !excluded[l]
                && (whole_stores[l] == 1 || (whole_stores[l] > 1 && same_place(&stored[l])))
        })
        .collect();
    dominated(f, &candidate)
}

/// Of the `candidate` locals, those whose first whole store comes before every other mention of
/// them in the same block (so it dominates them).
fn dominated(f: &Function, candidate: &[bool]) -> HashSet<LocalId> {
    let n = f.locals.len();
    // Every mention of each local, the stores included.
    let mut mentions = vec![0u32; n];
    visit::count_local_mentions(&f.body, &mut mentions);
    // Dominance: in the block holding the store, every other mention comes after it. Each
    // block's statements are counted from the end, so this is one pass over the code.
    let mut ok = HashSet::new();
    /// Adds `b`'s forwardable stores to `ok`, and returns how often `b` mentions each candidate.
    fn scan(
        b: &Block,
        candidate: &[bool],
        mentions: &[u32],
        ok: &mut HashSet<LocalId>,
    ) -> HashMap<LocalId, u32> {
        // The mentions in the statements after the one at hand.
        let mut after: HashMap<LocalId, u32> = HashMap::new();
        for s in b.iter().rev() {
            if let Stmt::Store(p, _) = s
                && let Some(l) = p.whole_local()
                && candidate[l.index()]
                && after.get(&l).copied().unwrap_or(0) + 1 == mentions[l.index()]
            {
                ok.insert(l);
            }
            s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local()
                    && candidate[l.index()]
                {
                    *after.entry(l).or_default() += 1;
                }
            });
            for inner in s.blocks() {
                for (l, k) in scan(inner, candidate, mentions, ok) {
                    *after.entry(l).or_default() += k;
                }
            }
        }
        after
    }
    scan(&f.body, candidate, &mentions, &mut ok);
    ok
}

fn forward_block(
    m: &Module,
    f: &Function,
    b: &mut Block,
    fwd: &HashSet<LocalId>,
    src: &mut HashMap<ValueId, Place>,
    local_src: &mut HashMap<LocalId, Place>,
    changed: &mut bool,
) {
    for s in b.iter_mut() {
        match s {
            Stmt::Let(v, e) => {
                let from: Option<Place> = match e {
                    Expr::Load(p) if read_only(m, p) => {
                        src.insert(*v, p.clone());
                        None
                    }
                    Expr::Load(p) => p.root_local().and_then(|l| local_src.get(&l)).map(|base| {
                        let mut q = base.clone();
                        q.path.extend(p.path.iter().cloned());
                        q
                    }),
                    Expr::Extract(x, k) => src.get(x).and_then(|base| {
                        let proj = match m.types.get(f.value_ty(*x)) {
                            TypeDef::Struct { .. } | TypeDef::Enum { .. } => Proj::Field(*k),
                            TypeDef::Vector(..) => Proj::Comp(*k as u8),
                            _ => return None,
                        };
                        Some(base.with(proj))
                    }),
                    Expr::ExtractDyn(x, i) => src
                        .get(x)
                        .filter(|_| matches!(m.types.get(f.value_ty(*x)), TypeDef::Array(..)))
                        .map(|base| base.with(Proj::Index(*i))),
                    _ => None,
                };
                if let Some(q) = from {
                    *e = Expr::Load(q.clone());
                    src.insert(*v, q);
                    *changed = true;
                }
            }
            Stmt::Store(Place { root: PlaceRoot::Local(l), path }, x)
                if path.is_empty() && fwd.contains(l) && !local_src.contains_key(l) =>
            {
                if let Some(q) = src.get(x) {
                    local_src.insert(*l, q.clone());
                }
            }
            _ => {
                for inner in s.blocks_mut() {
                    forward_block(m, f, inner, fwd, src, local_src, changed);
                }
            }
        }
    }
}

// ---- dead code ------------------------------------------------------------------------------

/// Removes the pure values nothing needs and the stores to locals nothing needs. What's
/// needed starts from what must stay (calls, host operations, control flow, returns, stores
/// that aren't to a local) and goes back through the values and locals they read: a value
/// needs its operands and the locals it loads, and a local needs what's stored to it. One walk
/// collects that, a worklist follows it, and one sweep removes the rest, however long a dead
/// chain is (through locals, too).
pub(crate) fn dce(f: &mut Function) {
    #[derive(Clone, Copy)]
    enum Need {
        Value(ValueId),
        Local(LocalId),
    }
    let reads = |e: &Expr, into: &mut Vec<Need>| {
        e.for_each_value(&mut |v| into.push(Need::Value(v)));
        e.for_each_place(&mut |p| {
            if let Some(l) = p.root_local() {
                into.push(Need::Local(l));
            }
        });
    };
    // Keep the definitions themselves: an operand list allocates for each expression with
    // dependencies, even for dead expressions no root ever needs.
    let mut by_value = vec![None; f.values.len()];
    let mut by_local = vec![Vec::new(); f.locals.len()];
    let mut work = Vec::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, e) if !e.has_effect() => {
            by_value[v.index()] = Some(e);
        }
        Stmt::Store(p @ Place { root: PlaceRoot::Local(l), .. }, v) => {
            by_local[l.index()].push((p, *v));
        }
        s => {
            s.for_each_value(&mut |v| work.push(Need::Value(v)));
            if let Some(e) = s.expr() {
                reads(e, &mut work);
            }
        }
    });
    let mut used = vec![false; f.values.len()];
    let mut read = vec![false; f.locals.len()];
    while let Some(n) = work.pop() {
        match n {
            Need::Value(v) if !std::mem::replace(&mut used[v.index()], true) => {
                if let Some(e) = by_value[v.index()] {
                    reads(e, &mut work);
                }
            }
            Need::Local(l) if !std::mem::replace(&mut read[l.index()], true) => {
                for &(p, v) in &by_local[l.index()] {
                    work.push(Need::Value(v));
                    p.for_each_value(&mut |x| work.push(Need::Value(x)));
                }
            }
            _ => {}
        }
    }
    sweep(&mut f.body, &used, &read);
    compact_locals(f);
}

/// Removes the pure values not `used` and the stores to locals not `read`.
fn sweep(b: &mut Block, used: &[bool], read: &[bool]) {
    b.retain_mut(|s| {
        for inner in s.blocks_mut() {
            sweep(inner, used, read);
        }
        match s {
            Stmt::Let(v, e) => used[v.index()] || e.has_effect(),
            Stmt::Store(p, _) => p.root_local().is_none_or(|l| read[l.index()]),
            _ => true,
        }
    });
}

/// Drops locals nothing mentions any more (a GPU compiler zero-initializes every variable it's
/// given, whether or not it's used).
fn compact_locals(f: &mut Function) {
    let mut mentions = vec![0u32; f.locals.len()];
    visit::count_local_mentions(&f.body, &mut mentions);
    let remap = retain_by_index(&mut f.locals, |i| mentions[i] > 0);
    visit::walk_mut(&mut f.body, &mut |s| {
        s.for_each_place_mut(&mut |p| {
            if let PlaceRoot::Local(l) = &mut p.root {
                *l = LocalId(remap[l.index()].expect("a mentioned local is kept"));
            }
        })
    });
}

/// Removes every function but the entry points: after inlining, nothing calls the others.
/// Keeps the entry points and the outlined functions they call, and renumbers the calls.
fn keep_reachable(m: &mut Module, outlined: &[bool]) {
    debug_assert!(m.exports.is_empty(), "a GPU module exports nothing");
    debug_assert!(
        m.functions.iter().flat_map(|f| visit::calls(&f.body)).all(|g| outlined[g.index()]),
        "only outlined functions stay calls"
    );
    let roots = m.entry_points.iter().map(|e| e.function.index()).collect();
    let remap = retain_reached(m, roots);
    for e in &mut m.entry_points {
        e.function = FuncId(remap[e.function.index()].expect("an entry point is kept"));
    }
}

/// `v` renamed, through each renaming in turn: a value may be renamed to one renamed again.
fn resolve(rename: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    while let Some(Some(w)) = rename.get(v.index()) {
        v = *w;
    }
    v
}

/// Keeps the items whose index `keep` holds for, in order: each one's new index, by its old one.
fn retain_by_index<T>(items: &mut Vec<T>, keep: impl Fn(usize) -> bool) -> Vec<Option<u32>> {
    let mut remap = vec![None; items.len()];
    let mut i = 0;
    let mut next = 0;
    items.retain(|_| {
        let kept = keep(i);
        if kept {
            remap[i] = Some(next);
            next += 1;
        }
        i += 1;
        kept
    });
    // Fully dead locals or specialized arguments need no backing storage any more.
    if items.is_empty() {
        items.shrink_to_fit();
    }
    remap
}

/// Whether module `m`, every call inlined and what its constants decide folded (constants
/// computed, branches on them kept to the side taken, dead code dropped), has entry points
/// within [`INLINE_LIMIT`] statements each: what `outlined` measures, after the folding that
/// inlining makes possible.
fn folded_fits(m: &Module) -> Result<bool> {
    let mut c = m.clone();
    let none = vec![false; c.functions.len()];
    inline_all(&mut c, &none)?;
    let entries: Vec<usize> = c.entry_points.iter().map(|e| e.function.index()).collect();
    let mut biggest = 0;
    for i in entries {
        let mut f = std::mem::take(&mut c.functions[i]);
        for _ in 0..4 {
            scalarize_unit_enums(&c, &mut f);
            forward_extracts(&c, &mut f);
            let mut changed = crate::const_fold::fold_constants(&mut c, &mut f);
            if range_simplify(&c, &mut f) {
                changed = true;
            }
            if fold_constant_branches(&c, &mut f) {
                forward_stores(&c, &mut f);
                changed = true;
            }
            dce(&mut f);
            if !changed {
                break;
            }
        }
        let mut sz = 0usize;
        visit::walk(&f.body, &mut |_| sz += 1);
        biggest = biggest.max(sz);
        c.functions[i] = f;
    }
    Ok(biggest <= INLINE_LIMIT)
}

/// The statements a module flattened with `keep` holds: each entry point with what it inlines,
/// and each kept function once, with what it inlines. `order` is `callee_order`'s.
fn flattened_size(m: &Module, order: &[usize], keep: &[bool]) -> usize {
    let mut size = vec![0usize; m.functions.len()];
    for &f in order {
        let mut sz = 0;
        visit::walk(&m.functions[f].body, &mut |s| {
            sz += 1;
            if let Some(Expr::Call(g, _)) = s.expr()
                && !keep[g.index()]
            {
                sz += size[g.index()];
            }
        });
        size[f] = sz;
    }
    let entries: usize = m.entry_points.iter().map(|e| size[e.function.index()]).sum();
    let kept: usize = (0..m.functions.len()).filter(|&f| keep[f]).map(|f| size[f]).sum();
    entries + kept
}

#[cfg(test)]
mod tests {
    use super::*;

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

// ---- copies of read-only data left (E0713) ----------------------------------------------------

/// The fewest bytes of a read-only place a flattened GPU function may copy whole into each
/// invocation's own memory before a shipped build says so (E0713): sixteen `vec4`s. (The volume
/// spike's body of 964 bytes, copied, cost a pass 11 to 20 times its time.)
pub const MOST_COPIED_BYTES: u32 = 256;

/// A copy of read-only data into each invocation's own memory that flattening couldn't take
/// off ([`read_only_copies`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Copied {
    /// The function it's in, by name.
    pub function: String,
    /// Where in the source, if the code says.
    pub at: Option<wrela_diag::Span>,
    pub bytes: u32,
    /// The type copied, by name (a struct's or an array's, as the IR prints it).
    pub what: String,
    /// It's of the uniform block (else a read-only buffer).
    pub uniform: bool,
}

/// Each place a flattened GPU module still reads a whole struct or array of `least` bytes or
/// more from its uniform block or a read-only buffer as one value: a copy into each
/// invocation's memory, which GPU compilers keep in slow memory. Flattening reads such data
/// where it lies wherever the code only reads it ([`forward`], [`split_locals`]); what's left is
/// a copy the code needs, as it stands (a part of it changed at a place only the invocation
/// knows, say).
pub fn read_only_copies(m: &Module, least: u32) -> Vec<Copied> {
    let mut out = Vec::new();
    for f in &m.functions {
        let mut here = None;
        fn walk(
            m: &Module,
            f: &Function,
            b: &Block,
            least: u32,
            here: &mut Option<wrela_diag::Span>,
            out: &mut Vec<Copied>,
        ) {
            for s in b {
                match s {
                    Stmt::At(span) => *here = Some(*span),
                    Stmt::Let(v, Expr::Load(p)) if read_only(m, p) => {
                        let t = f.value_ty(*v);
                        let aggregate =
                            matches!(m.types.get(t), TypeDef::Struct { .. } | TypeDef::Array(..));
                        let bytes = crate::layout::layout(&m.types, t).size;
                        if aggregate && bytes >= least {
                            let uniform = matches!(&p.root, PlaceRoot::Resource(r)
                                if matches!(m.resources[r.index()].kind, ResourceKind::Uniform { .. }));
                            let what = match m.types.get(t) {
                                TypeDef::Struct { name, .. } => format!("`{name}`"),
                                _ => "an array".to_string(),
                            };
                            out.push(Copied {
                                function: f.name.clone(),
                                at: *here,
                                bytes,
                                what,
                                uniform,
                            });
                        }
                    }
                    _ => {
                        for inner in s.blocks() {
                            walk(m, f, inner, least, here, out);
                        }
                    }
                }
            }
        }
        walk(m, f, &f.body, least, &mut here, &mut out);
    }
    out
}

// ---- range-driven GPU auto-f16 narrowing ------------------------------------------------------

/// Returns the `Scalar::F16` counterpart of an `f32` scalar or vector type, if applicable.
fn f16_counterpart(types: &mut Types, ty: TypeId) -> Option<TypeId> {
    match *types.get(ty) {
        TypeDef::Scalar(Scalar::F32) => Some(types.scalar(Scalar::F16)),
        TypeDef::Vector(Scalar::F32, n) => Some(types.vector_of(Scalar::F16, n)),
        _ => None,
    }
}

/// Whether `x` is a finite `f32` constant that rounds cleanly into `f16` within normal range
/// without overflow or subnormal underflow (`0.0` or `|x| in [1e-3, 4096]`).
fn is_f16_safe_const(x: f32) -> bool {
    x.is_finite() && (x == 0.0 || (x.abs() >= 1.0e-3 && x.abs() <= 4096.0))
}

/// Whether `res` is a 4-channel color texture whose stored texels already have at most 16-bit
/// precision (`Rgba16Float`, `Rgba8`). Single/two-channel float textures (`R16Float`, `Rg16Float`)
/// often carry SDF distances, depths, or motion vectors and stay `f32`.
fn is_f16_texture(m: &Module, res: ResourceId) -> Option<TextureFormat> {
    match m.resources.get(res.index()).map(|r| r.kind) {
        Some(ResourceKind::Texture {
            depth: false,
            format: fmt @ (TextureFormat::Rgba16Float | TextureFormat::Rgba8),
            ..
        }) => Some(fmt),
        _ => None,
    }
}

/// Fast pre-check so callers can skip cloning `m` when it has no `f16`-eligible color textures.
pub fn can_narrow_f16(m: &Module) -> bool {
    (0..m.resources.len()).any(|i| is_f16_texture(m, ResourceId(i as u32)).is_some())
}

/// Range-driven GPU auto-`f16` narrowing pass: lowers pure linear filter / color subgraphs
/// (`Add`, `Sub`, `Mul`, `Neg`, `Min`, `Max`, `Clamp`, `Mix`, `Abs`, `Saturate`, `Swizzle`,
/// `Extract`, `Splat`, `Construct`) whose inputs originate from `<= 16-bit` color textures
/// (`Rgba16Float`, `Rgba8`) or `f16`-safe constants and whose operations are proven safe from
/// `half` overflow and catastrophic cancellation.
///
/// World positions, SDF distances, ray steps, divisions, transcendentals, unbounded HDR squares
/// (`c * c`), and unbounded constant amplifications stay `f32`. Returns the number of narrowed
/// operations across the module.
pub fn narrow_f16(m: &mut Module) -> usize {
    if !can_narrow_f16(m) {
        return 0;
    }
    let mut total_narrowed = 0usize;
    let n_funcs = m.functions.len();
    for fi in 0..n_funcs {
        let mut f = std::mem::take(&mut m.functions[fi]);
        let count = narrow_f16_fn(m, &mut f);
        total_narrowed += count;
        m.functions[fi] = f;
    }
    total_narrowed
}

fn narrow_f16_fn(m: &mut Module, f: &mut Function) -> usize {
    // Pass 1: classify `f16`-originating color texture sources, safe constants, and pure
    // narrowable ops in straight-line top-level SSA code.
    let mut ranges = crate::ranges::Ranges::new(f);
    let mut tex_sources: HashSet<ValueId> = HashSet::new();
    // Values proven bounded within `[-1.0, 1.0]` (e.g. `Rgba8` texels or unit constants/clamps).
    let mut unit_bounded: HashSet<ValueId> = HashSet::new();
    // Constant values eligible for direct `f16` materialization, mapped to `(min, max)` bounds.
    let mut const_bounds: HashMap<ValueId, (f32, f32)> = HashMap::new();
    let mut const_exprs: HashMap<ValueId, Expr> = HashMap::new();
    let mut cand: HashSet<ValueId> = HashSet::new();
    let mut arith_cands: HashSet<ValueId> = HashSet::new();
    let mut cand_deps: Vec<(ValueId, Vec<ValueId>)> = Vec::new();

    let is_f32_sv = |m: &Module, f: &Function, v: ValueId| -> bool {
        matches!(
            *m.types.get(f.value_ty(v)),
            TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)
        )
    };

    for s in &f.body {
        let Stmt::Let(v, e) = s else { continue };
        if !is_f32_sv(m, f, *v) {
            continue;
        }
        match e {
            Expr::Texture(
                TextureOp::Load | TextureOp::Sample | TextureOp::SampleLevel,
                res,
                _,
                _,
            ) => {
                if let Some(fmt) = is_f16_texture(m, *res) {
                    tex_sources.insert(*v);
                    if fmt == TextureFormat::Rgba8 {
                        unit_bounded.insert(*v);
                    }
                }
            }
            Expr::Const(Const::F32(x)) if is_f16_safe_const(*x) => {
                const_bounds.insert(*v, (*x, *x));
                const_exprs.insert(*v, e.clone());
                if x.abs() <= 1.0 {
                    unit_bounded.insert(*v);
                }
            }
            Expr::Zero(_) => {
                const_bounds.insert(*v, (0.0, 0.0));
                const_exprs.insert(*v, e.clone());
                unit_bounded.insert(*v);
            }
            Expr::Splat(a, _) if const_bounds.contains_key(a) => {
                let b = const_bounds[a];
                const_bounds.insert(*v, b);
                const_exprs.insert(*v, e.clone());
                if unit_bounded.contains(a) {
                    unit_bounded.insert(*v);
                }
            }
            Expr::Construct(_, args)
                if !args.is_empty() && args.iter().all(|a| const_bounds.contains_key(a)) =>
            {
                let mut lo = f32::INFINITY;
                let mut hi = f32::NEG_INFINITY;
                for a in args {
                    let (alo, ahi) = const_bounds[a];
                    lo = lo.min(alo);
                    hi = hi.max(ahi);
                }
                const_bounds.insert(*v, (lo, hi));
                const_exprs.insert(*v, e.clone());
                if lo >= -1.0 && hi <= 1.0 {
                    unit_bounded.insert(*v);
                }
            }
            _ => {
                let (is_pure, is_arith) = match e {
                    Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
                        (is_f32_sv(m, f, *a) && is_f32_sv(m, f, *b), true)
                    }
                    Expr::Unary(UnOp::Neg, a) => (is_f32_sv(m, f, *a), false),
                    Expr::Builtin(
                        Builtin::Min
                        | Builtin::Max
                        | Builtin::Clamp
                        | Builtin::Mix
                        | Builtin::Abs
                        | Builtin::Saturate,
                        args,
                    ) => (args.iter().all(|a| is_f32_sv(m, f, *a)), true),
                    Expr::Swizzle(a, _) | Expr::Extract(a, _) | Expr::Splat(a, _) => {
                        (is_f32_sv(m, f, *a), false)
                    }
                    Expr::Construct(_, args) => (args.iter().all(|a| is_f32_sv(m, f, *a)), false),
                    _ => (false, false),
                };
                if !is_pure {
                    continue;
                }
                let mut all_ok = true;
                let mut has_tex = false;
                let mut ops = Vec::new();
                e.for_each_value(&mut |op| {
                    ops.push(op);
                    if tex_sources.contains(&op) || cand.contains(&op) {
                        has_tex = true;
                    } else if !const_bounds.contains_key(&op) {
                        all_ok = false;
                    }
                });
                if !all_ok || !has_tex {
                    continue;
                }
                // Soundness guard:
                // 1. If `ranges` proves a static interval, require it within `[-4096, 4096]`.
                // 2. If `ranges` is `None` (unclamped `Rgba16Float` chain), only accept operations
                //    that cannot overflow `half` or suffer unbounded cancellation:
                //    - `Mul`: require either both operands unit-bounded, or one operand a
                //      non-expanding constant weight (`|k| <= 1.0`). Rejects `c * c` and `c * big`.
                //    - `Sub`: require both operands unit-bounded (`Rgba8` / clamped).
                //    - `Add`: reject adding large constants (`|k| > 4.0`).
                //    - `Mix`: require interpolant `t` in `[0, 1]`.
                let static_range = ranges.of(*v);
                if let Some((lo, hi)) = static_range {
                    if lo < -4096.0 || hi > 4096.0 {
                        continue;
                    }
                } else {
                    let is_unit = |u: ValueId| unit_bounded.contains(&u);
                    let const_abs_le = |u: ValueId, lim: f32| {
                        const_bounds.get(&u).is_some_and(|&(lo, hi)| lo >= -lim && hi <= lim)
                    };
                    let const_in_01 = |u: ValueId| {
                        const_bounds.get(&u).is_some_and(|&(lo, hi)| lo >= 0.0 && hi <= 1.0)
                    };
                    let op_safe = match e {
                        Expr::Binary(BinOp::Mul, a, b) => {
                            (is_unit(*a) && is_unit(*b))
                                || const_abs_le(*a, 1.0)
                                || const_abs_le(*b, 1.0)
                        }
                        Expr::Binary(BinOp::Sub, a, b) => is_unit(*a) && is_unit(*b),
                        Expr::Binary(BinOp::Add, a, b) => {
                            (!const_bounds.contains_key(a) || const_abs_le(*a, 4.0))
                                && (!const_bounds.contains_key(b) || const_abs_le(*b, 4.0))
                        }
                        Expr::Builtin(Builtin::Mix, args) if args.len() == 3 => {
                            const_in_01(args[2])
                                || ranges.of(args[2]).is_some_and(|(lo, hi)| lo >= 0.0 && hi <= 1.0)
                        }
                        Expr::Builtin(Builtin::Mix, _) => false,
                        _ => true,
                    };
                    if !op_safe {
                        continue;
                    }
                }
                // Propagate unit-boundedness for downstream ops.
                let result_unit = static_range.is_some_and(|(lo, hi)| lo >= -1.0 && hi <= 1.0)
                    || match e {
                        Expr::Builtin(Builtin::Saturate, _) => true,
                        Expr::Unary(UnOp::Neg, a)
                        | Expr::Swizzle(a, _)
                        | Expr::Extract(a, _)
                        | Expr::Splat(a, _) => unit_bounded.contains(a),
                        Expr::Builtin(Builtin::Min | Builtin::Max | Builtin::Abs, args) => {
                            args.iter().all(|a| unit_bounded.contains(a))
                        }
                        Expr::Builtin(Builtin::Mix, args) if args.len() == 3 => {
                            unit_bounded.contains(&args[0]) && unit_bounded.contains(&args[1])
                        }
                        Expr::Binary(BinOp::Mul, a, b) => {
                            unit_bounded.contains(a) && unit_bounded.contains(b)
                        }
                        Expr::Construct(_, args) => args.iter().all(|a| unit_bounded.contains(a)),
                        _ => false,
                    };
                if result_unit {
                    unit_bounded.insert(*v);
                }
                cand.insert(*v);
                if is_arith {
                    arith_cands.insert(*v);
                }
                cand_deps.push((*v, ops));
            }
        }
    }
    drop(ranges);

    // Require at least 3 narrowed arithmetic ops so conversion overhead is amortized cleanly.
    if arith_cands.len() < 3 {
        return 0;
    }

    // Prune non-arithmetic candidates (`Swizzle`, `Extract`, `Construct`, `Neg`, `Splat`) that
    // neither depend on nor feed any narrowed arithmetic op (avoiding pointless `f32->f16->f32`
    // round-trips).
    let mut active: HashSet<ValueId> = arith_cands.clone();
    // Forward pass: values consuming an active narrowed value stay active.
    for (v, ops) in &cand_deps {
        if ops.iter().any(|op| active.contains(op)) {
            active.insert(*v);
        }
    }
    // Backward pass: values feeding an active narrowed value stay active.
    for (v, ops) in cand_deps.iter().rev() {
        if active.contains(v) {
            for op in ops {
                if cand.contains(op) {
                    active.insert(*op);
                }
            }
        }
    }
    cand.retain(|v| active.contains(v));
    // Re-verify arithmetic count after pruning.
    if cand.iter().filter(|v| arith_cands.contains(v)).count() < 3 {
        return 0;
    }

    // Pass 2: rewrite top-level block, materializing `half` shadow values (`shadow[v]`) for each
    // narrowed candidate and converting back to `f32` only when consumed by non-narrowed code.
    let mut shadow: HashMap<ValueId, ValueId> = HashMap::new();
    let old_body = std::mem::take(&mut f.body);
    let mut new_body = Vec::with_capacity(old_body.len() + cand.len());

    // Precompute which values are referenced outside `cand` (or inside nested control flow).
    let mut external_use: HashSet<ValueId> = HashSet::new();
    fn mark_all(b: &Block, out: &mut HashSet<ValueId>) {
        for s in b {
            s.for_each_value(&mut |v| {
                out.insert(v);
            });
            for inner in s.blocks() {
                mark_all(inner, out);
            }
        }
    }
    for s in &old_body {
        match s {
            Stmt::Let(v, _) if cand.contains(v) => {}
            _ => {
                s.for_each_value(&mut |u| {
                    external_use.insert(u);
                });
                for inner in s.blocks() {
                    mark_all(inner, &mut external_use);
                }
            }
        }
    }

    // Helper to materialize a `const_sources` value directly in `f16` (zero runtime convert).
    fn materialize_f16_const(
        c: ValueId,
        m: &mut Module,
        f: &mut Function,
        const_exprs: &HashMap<ValueId, Expr>,
        shadow: &mut HashMap<ValueId, ValueId>,
        out: &mut Vec<Stmt>,
    ) -> ValueId {
        if let Some(&existing) = shadow.get(&c) {
            return existing;
        }
        let ty_h = f16_counterpart(&mut m.types, f.value_ty(c)).unwrap();
        let expr_h = match const_exprs.get(&c).cloned() {
            Some(Expr::Const(Const::F32(x))) => Expr::Const(Const::F16(x)),
            Some(Expr::Zero(_)) => Expr::Zero(ty_h),
            Some(Expr::Splat(a, n)) => {
                let ah = materialize_f16_const(a, m, f, const_exprs, shadow, out);
                Expr::Splat(ah, n)
            }
            Some(Expr::Construct(_, args)) => {
                let ah: Vec<ValueId> = args
                    .into_iter()
                    .map(|a| materialize_f16_const(a, m, f, const_exprs, shadow, out))
                    .collect();
                Expr::Construct(ty_h, ah)
            }
            _ => Expr::Convert(c, Scalar::F16),
        };
        let ch = f.new_value(ty_h);
        out.push(Stmt::Let(ch, expr_h));
        shadow.insert(c, ch);
        ch
    }

    // Track which `tex_sources` actually feed a surviving `cand` so unused converts aren't emitted.
    let mut used_tex: HashSet<ValueId> = HashSet::new();
    for (v, ops) in &cand_deps {
        if cand.contains(v) {
            for op in ops {
                if tex_sources.contains(op) {
                    used_tex.insert(*op);
                }
            }
        }
    }

    let mut narrowed_ops = 0usize;
    for stmt in old_body {
        match stmt {
            Stmt::Let(v, e) if used_tex.contains(&v) => {
                let ty_h = f16_counterpart(&mut m.types, f.value_ty(v)).unwrap();
                new_body.push(Stmt::Let(v, e));
                let vh = f.new_value(ty_h);
                new_body.push(Stmt::Let(vh, Expr::Convert(v, Scalar::F16)));
                shadow.insert(v, vh);
            }
            Stmt::Let(v, e) if cand.contains(&v) => {
                let ty_f32 = f.value_ty(v);
                let ty_h = f16_counterpart(&mut m.types, ty_f32).unwrap();
                let mut e_h = e.clone();
                if let Expr::Construct(ref mut cty, _) = e_h {
                    *cty = ty_h;
                }
                let mut missing_consts: Vec<ValueId> = Vec::new();
                e_h.for_each_value(&mut |op| {
                    if !shadow.contains_key(&op) && const_bounds.contains_key(&op) {
                        missing_consts.push(op);
                    }
                });
                for c in missing_consts {
                    materialize_f16_const(c, m, f, &const_exprs, &mut shadow, &mut new_body);
                }
                e_h.for_each_value_mut(&mut |op| {
                    let sh = *shadow.get(op).expect("all narrowed operands have f16 shadows");
                    *op = sh;
                });
                let vh = f.new_value(ty_h);
                new_body.push(Stmt::Let(vh, e_h));
                shadow.insert(v, vh);
                narrowed_ops += 1;
                if external_use.contains(&v) {
                    new_body.push(Stmt::Let(v, Expr::Convert(vh, Scalar::F32)));
                }
            }
            other => new_body.push(other),
        }
    }
    f.body = new_body;
    dce(f);
    narrowed_ops
}

#[cfg(test)]
mod narrow_f16_tests {
    use super::*;

    #[test]
    fn narrows_f16_texture_filter_chain_and_verifies() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v2f = m.types.vector_of(Scalar::F32, 2);
        let v3f = m.types.vector_of(Scalar::F32, 3);
        let v4f = m.types.vector_of(Scalar::F32, 4);
        let tex = m.add_resource(Resource {
            name: "src".into(),
            binding: 0,
            kind: ResourceKind::Texture {
                depth: false,
                dim: TexDim::D2,
                format: TextureFormat::Rgba16Float,
            },
            ty: v4f,
        });
        let smp = m.add_resource(Resource {
            name: "smp".into(),
            binding: 1,
            kind: ResourceKind::Sampler { comparison: false },
            ty: f32t,
        });
        let mut f = Function::new(
            "bloom_test",
            vec![Param { name: "uv".into(), ty: v2f, by_ref: true, mutable: false }],
            Some(v3f),
        );
        let uv = f.new_value(v2f);
        let z = f.new_value(f32t);
        let half = f.new_value(f32t);
        let half3 = f.new_value(v3f);
        let t0 = f.new_value(v4f);
        let t1 = f.new_value(v4f);
        let c0 = f.new_value(v3f);
        let c1 = f.new_value(v3f);
        let sum = f.new_value(v3f);
        let avg = f.new_value(v3f);
        let clamped = f.new_value(v3f);
        let z3 = f.new_value(v3f);
        f.body = vec![
            Stmt::Let(uv, Expr::Load(Place::root(PlaceRoot::Param(0)))),
            Stmt::Let(z, Expr::Const(Const::F32(0.0))),
            Stmt::Let(half, Expr::Const(Const::F32(0.5))),
            Stmt::Let(half3, Expr::Splat(half, 3)),
            Stmt::Let(z3, Expr::Splat(z, 3)),
            Stmt::Let(t0, Expr::Texture(TextureOp::SampleLevel, tex, Some(smp), vec![uv, z])),
            Stmt::Let(t1, Expr::Texture(TextureOp::SampleLevel, tex, Some(smp), vec![uv, z])),
            Stmt::Let(c0, Expr::Swizzle(t0, vec![0, 1, 2])),
            Stmt::Let(c1, Expr::Swizzle(t1, vec![0, 1, 2])),
            Stmt::Let(sum, Expr::Binary(BinOp::Add, c0, c1)),
            Stmt::Let(avg, Expr::Binary(BinOp::Mul, sum, half3)),
            Stmt::Let(clamped, Expr::Builtin(Builtin::Max, vec![avg, z3])),
            Stmt::Return(Some(clamped)),
        ];
        m.add_function(f);
        let n = narrow_f16(&mut m);
        assert!(n >= 5, "expected >= 5 narrowed ops, got {n}");
        crate::verify(&m).expect("narrowed module must verify");
        let has_f16 = m.functions[0]
            .values
            .iter()
            .any(|&t| matches!(m.types.get(t), TypeDef::Vector(Scalar::F16, 3)));
        assert!(has_f16, "expected vec3<f16> in narrowed function");
    }

    #[test]
    fn rejects_unbounded_hdr_square_and_r16_sub() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v2f = m.types.vector_of(Scalar::F32, 2);
        let v3f = m.types.vector_of(Scalar::F32, 3);
        let v4f = m.types.vector_of(Scalar::F32, 4);
        let hdr = m.add_resource(Resource {
            name: "hdr".into(),
            binding: 0,
            kind: ResourceKind::Texture {
                depth: false,
                dim: TexDim::D2,
                format: TextureFormat::Rgba16Float,
            },
            ty: v4f,
        });
        let smp = m.add_resource(Resource {
            name: "smp".into(),
            binding: 1,
            kind: ResourceKind::Sampler { comparison: false },
            ty: f32t,
        });
        let mut f = Function::new(
            "hdr_var",
            vec![Param { name: "uv".into(), ty: v2f, by_ref: true, mutable: false }],
            Some(v3f),
        );
        let uv = f.new_value(v2f);
        let z = f.new_value(f32t);
        let big = f.new_value(f32t);
        let big3 = f.new_value(v3f);
        let t0 = f.new_value(v4f);
        let c0 = f.new_value(v3f);
        let sq = f.new_value(v3f);
        let scaled = f.new_value(v3f);
        let diff = f.new_value(v3f);
        f.body = vec![
            Stmt::Let(uv, Expr::Load(Place::root(PlaceRoot::Param(0)))),
            Stmt::Let(z, Expr::Const(Const::F32(0.0))),
            Stmt::Let(big, Expr::Const(Const::F32(1024.0))),
            Stmt::Let(big3, Expr::Splat(big, 3)),
            Stmt::Let(t0, Expr::Texture(TextureOp::SampleLevel, hdr, Some(smp), vec![uv, z])),
            Stmt::Let(c0, Expr::Swizzle(t0, vec![0, 1, 2])),
            Stmt::Let(sq, Expr::Binary(BinOp::Mul, c0, c0)),
            Stmt::Let(scaled, Expr::Binary(BinOp::Mul, c0, big3)),
            Stmt::Let(diff, Expr::Binary(BinOp::Sub, sq, scaled)),
            Stmt::Return(Some(diff)),
        ];
        m.add_function(f);
        assert_eq!(narrow_f16(&mut m), 0, "unbounded HDR square/scale/sub must stay f32");
    }

    #[test]
    fn inline_cache_separates_nan_checked_from_unchecked_builds() {
        let make_mod = |nan_checked: bool| {
            let mut m = Module::default();
            let f32t = m.types.f32();
            if nan_checked {
                let d = m.add_data(Data {
                    name: "nan".into(),
                    ty: f32t,
                    value: ConstValue::Scalar(Const::F32(0.0)),
                });
                m.nan_message = Some((d, 4));
            }
            let mut f = Function::new(
                "main",
                vec![Param { name: "x".into(), ty: f32t, by_ref: false, mutable: false }],
                Some(f32t),
            );
            let px = f.new_value(f32t);
            let dead_div = f.new_value(f32t);
            let one = f.new_value(f32t);
            f.body = vec![
                Stmt::Let(px, Expr::Param(0)),
                Stmt::Let(dead_div, Expr::Binary(BinOp::Div, px, px)),
                Stmt::Let(one, Expr::Const(Const::F32(1.0))),
                Stmt::Return(Some(one)),
            ];
            let id = m.add_function(f);
            m.exports.push(("main".into(), id));
            m
        };
        let has_div = |m: &Module| {
            m.functions[0]
                .body
                .iter()
                .any(|s| matches!(s, Stmt::Let(_, Expr::Binary(BinOp::Div, ..))))
        };

        let mut unchecked = make_mod(false);
        inline_cpu(&mut unchecked).expect("inline unchecked");
        assert!(!has_div(&unchecked), "dead float div should be dropped without nan_message");

        let mut checked = make_mod(true);
        inline_cpu(&mut checked).expect("inline checked");
        assert!(
            has_div(&checked),
            "dead float div must be preserved with nan_message even after unchecked build cached it"
        );
    }
}
