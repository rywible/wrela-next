use super::inline::retain_reached;
use super::locals::drop_dead_stores;
use crate::egraph::{FxHashMap, FxHashSet};
use crate::*;

pub const KEEP_BYTES: u32 = 1 << 20;

/// Whether `e` makes a value of `KEEP_BYTES` or more.
pub(super) fn huge(m: &Module, e: &Expr, f: &Function) -> bool {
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
pub(super) fn inert(m: &Module, f: &Function, e: &Expr) -> bool {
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
pub(super) fn drop_dead_values(m: &Module, f: &mut Function) {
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
    let mut dead_any = false;
    while let Some(v) = work.pop() {
        let Some(e) = defs[v].take() else { continue };
        let removable = match e {
            Expr::Load(p) => m.local_storage(f, p).is_some() && !p.has_index(),
            e => inert(m, f, e),
        };
        if removable {
            used[v] = false;
            dead_any = true;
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
    if dead_any {
        sweep(&mut f.body, &used, &vec![true; f.locals.len()]);
    }
    drop_dead_stores(m, f);
}

/// Moves each `inert` value that only one branch of a later `if` uses into that branch, so the
/// other doesn't compute it: a fold's `(f32, C)` that only a join reads, built at every item
/// though most are skipped (and built in memory, being an aggregate). Never into a loop, which
/// would compute it again each time round.
pub(super) fn sink_values(m: &Module, f: &mut Function) {
    let mut body = std::mem::take(&mut f.body);
    sink_block(m, f, &mut body);
    f.body = body;
}

/// A branch of an `if`, as `sink_block` sees it: the values it uses, and the statements moved
/// to its start (the last first).
type Arm = (FxHashSet<ValueId>, Vec<Stmt>);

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
    let mut candidates: FxHashSet<ValueId> = FxHashSet::default();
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
    let mut users: FxHashMap<ValueId, Vec<usize>> =
        FxHashMap::with_capacity_and_hasher(candidates.len(), Default::default());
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
            let mut u0 = FxHashSet::default();
            visit::walk(then, &mut |st| {
                st.for_each_value(&mut |x| {
                    if candidates.contains(&x) {
                        u0.insert(x);
                    }
                });
            });
            let mut u1 = FxHashSet::default();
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
        let s = std::mem::replace(&mut b[i], Stmt::Trap);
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
pub(super) fn compact_locals(f: &mut Function) {
    if f.locals.is_empty() {
        return;
    }
    let mut mentions = vec![0u32; f.locals.len()];
    visit::count_local_mentions(&f.body, &mut mentions);
    if mentions.iter().all(|&m| m > 0) {
        return;
    }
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
pub(super) fn keep_reachable(m: &mut Module, outlined: &[bool]) {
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
pub(super) fn resolve(rename: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    while let Some(Some(w)) = rename.get(v.index()) {
        v = *w;
    }
    v
}

/// Keeps the items whose index `keep` holds for, in order: each one's new index, by its old one.
pub(super) fn retain_by_index<T>(items: &mut Vec<T>, keep: impl Fn(usize) -> bool) -> Vec<Option<u32>> {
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

