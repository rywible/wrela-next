use super::dce::resolve;
use super::inline::size_of;
use crate::*;
use std::collections::{HashMap, HashSet};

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
pub(super) fn if_convert(m: &Module, f: &mut Function) {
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
pub(super) fn same_const(a: &Const, b: &Const) -> bool {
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
pub(super) fn collapse_rebuilds(f: &mut Function) {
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

