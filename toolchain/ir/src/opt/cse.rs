use super::if_convert::same_const;
use crate::*;
use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::{Hash, Hasher};

// ---- common subexpressions -------------------------------------------------------------------

/// Gives a pure expression computed twice, where the first is visible, the first's value: the
/// same constant made again, or the same product of an interval's corners. Loads and calls
/// aren't merged, nor is anything with an effect.
pub(crate) fn cse(f: &mut Function) {
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    cse_block(&mut body, None, &mut rename, &mut HashMap::new());
    f.body = body;
}

/// GPU-aware CSE: merges pure expressions globally and coalesces/CSEs repeated reads of the same
/// immutable `StorageRead` slot within each straight-line segment (never extending live ranges
/// across `If`/`Loop` control-flow boundaries or uniform/data reads).
pub(crate) fn cse_gpu(m: &Module, f: &mut Function) {
    coalesce_ro_vec_loads(m, f);
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    cse_block(&mut body, Some(m), &mut rename, &mut HashMap::new());
    f.body = body;
}

fn is_ro_storage_load(m: &Module, e: &Expr) -> bool {
    let Expr::Load(p) = e else { return false };
    matches!(
        p.root,
        PlaceRoot::Resource(r)
            if matches!(m.resources[r.index()].kind, ResourceKind::StorageRead)
    )
}

fn coalesce_ro_vec_loads(m: &Module, f: &mut Function) {
    let mut body = std::mem::take(&mut f.body);
    coalesce_block(m, f, &mut body);
    f.body = body;
}

fn coalesce_block(m: &Module, f: &mut Function, b: &mut Block) {
    // Partition `b` into straight-line segments separated by control flow (`If`/`Loop`) so
    // coalesced `vec4` loads never extend live ranges across branches or loops.
    let mut seg_start = 0usize;
    let mut hoisted: HashMap<(usize, Place), (usize, ValueId)> = HashMap::new();
    let flush_segment = |start: usize,
                         end: usize,
                         b: &[Stmt],
                         f: &mut Function,
                         hoisted: &mut HashMap<(usize, Place), (usize, ValueId)>| {
        let mut counts: HashMap<Place, (usize, usize, u8)> = HashMap::new();
        for (idx, s) in b.iter().enumerate().take(end).skip(start) {
            if let Stmt::Let(_, Expr::Load(p)) = s
                && matches!(
                    p.root,
                    PlaceRoot::Resource(r)
                        if matches!(m.resources[r.index()].kind, ResourceKind::StorageRead)
                )
                && let Some(Proj::Comp(c)) = p.path.last()
            {
                let mut base = p.clone();
                base.path.pop();
                let entry = counts.entry(base).or_insert((idx, idx, 0));
                entry.1 = idx;
                entry.2 |= 1u8 << (*c & 3);
            }
        }
        for (base, (first_idx, last_idx, mask)) in counts {
            if mask.count_ones() >= 2
                && last_idx.saturating_sub(first_idx) <= 32
                && let Some(vty) = m.place_ty(f, &base)
                && matches!(m.types.get(vty), TypeDef::Vector(..))
            {
                let vec_val = f.new_value(vty);
                hoisted.insert((start, base), (first_idx, vec_val));
            }
        }
    };
    let mut seg_of_stmt = vec![0usize; b.len()];
    for (idx, s) in b.iter().enumerate() {
        seg_of_stmt[idx] = seg_start;
        if matches!(s, Stmt::If { .. } | Stmt::Loop { .. }) {
            flush_segment(seg_start, idx, b, f, &mut hoisted);
            seg_start = idx + 1;
        }
    }
    flush_segment(seg_start, b.len(), b, f, &mut hoisted);
    if !hoisted.is_empty() {
        let mut insert_at: HashMap<usize, Vec<(ValueId, Place)>> = HashMap::new();
        for ((_, base), &(idx, val)) in &hoisted {
            insert_at.entry(idx).or_default().push((val, base.clone()));
        }
        let old = std::mem::take(b);
        let mut out = Vec::with_capacity(old.len() + hoisted.len());
        for (idx, mut s) in old.into_iter().enumerate() {
            if let Some(items) = insert_at.remove(&idx) {
                for (vec_val, base) in items {
                    out.push(Stmt::Let(vec_val, Expr::Load(base)));
                }
            }
            if let Stmt::Let(v, Expr::Load(ref p)) = s
                && let Some(Proj::Comp(c)) = p.path.last()
            {
                let mut base = p.clone();
                base.path.pop();
                if let Some(&(_, vec_val)) = hoisted.get(&(seg_of_stmt[idx], base)) {
                    s = Stmt::Let(v, Expr::Extract(vec_val, u32::from(*c)));
                }
            }
            out.push(s);
        }
        *b = out;
    }
    for s in b.iter_mut() {
        for inner in s.blocks_mut() {
            coalesce_block(m, f, inner);
        }
    }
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
            Expr::Load(p) => p.hash(h),
            e => e.for_each_value(&mut |v| v.hash(h)),
        }
    }
}

/// `seen`: the expressions computed in `b` and in the blocks around it, which its statements can
/// use. What `b` adds goes again when it ends.
fn cse_block(
    b: &mut Block,
    m: Option<&Module>,
    rename: &mut [Option<ValueId>],
    seen: &mut HashMap<CseKey, ValueId>,
) {
    let mut added = Vec::new();
    let mut seg_loads: HashMap<CseKey, ValueId> = HashMap::new();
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
            Stmt::Let(v, ref e) if e.only_computes() => {
                match seen.entry(CseKey(e.clone())) {
                    Entry::Occupied(o) => rename[v.index()] = Some(*o.get()),
                    Entry::Vacant(slot) => {
                        added.push(CseKey(e.clone()));
                        slot.insert(v);
                        b.push(s);
                    }
                }
            }
            Stmt::Let(v, ref e) if m.is_some_and(|mm| is_ro_storage_load(mm, e)) => {
                match seg_loads.entry(CseKey(e.clone())) {
                    Entry::Occupied(o) => rename[v.index()] = Some(*o.get()),
                    Entry::Vacant(slot) => {
                        slot.insert(v);
                        b.push(s);
                    }
                }
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                seg_loads.clear();
                cse_block(&mut then, m, rename, seen);
                cse_block(&mut else_, m, rename, seen);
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
                seg_loads.clear();
                cse_block(&mut body, m, rename, seen);
                // `continuing` sees the body's top-level values, which the body's own merging
                // already renamed: what it adds isn't known here, so it starts from the outside.
                cse_block(&mut continuing, m, rename, seen);
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => b.push(other),
        }
    }
    for k in added {
        seen.remove(&k);
    }
}

