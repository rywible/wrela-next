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

