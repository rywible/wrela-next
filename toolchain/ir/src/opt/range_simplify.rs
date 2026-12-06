use super::dce::resolve;
use crate::*;

// ---- range-based comparison folding and redundant-guard erasure -----------------------------

/// Uses flow-sensitive static range analysis (`crate::ranges::FlowEnv`) to:
/// - fold integer comparisons proven always true or always false to `Const::Bool`
///   (e.g. `(k & 7) < 8` or loop/branch-narrowed guards),
/// - erase redundant float guards (`abs(nonneg) -> x`, `saturate(x in [0,1]) -> x`,
///   `clamp(x in [lo,hi], lo, hi) -> x`, and settled `min`/`max` on bounded finite floats).
pub(super) fn range_simplify(m: &Module, f: &mut Function) -> bool {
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
                    let mut then_env = env.clone();
                    then_env.narrow_cond(&self.m.types, self.f, cond, true);
                    let then = self.block(then, &mut then_env);
                    if else_.is_empty() {
                        if then_exits {
                            env.narrow_cond(&self.m.types, self.f, cond, false);
                        } else {
                            env.havoc_written(self.m, &then);
                        }
                        out.push(Stmt::If { cond, then, else_, results });
                    } else {
                        let else_exits = crate::ranges::always_exits(&else_);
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
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    let ind = if continuing.is_empty() {
                        None
                    } else {
                        env.detect_loop_induction(&self.m.types, self.f, &body, &continuing)
                    };
                    env.havoc_written(self.m, &body);
                    if !continuing.is_empty() {
                        env.havoc_written(self.m, &continuing);
                    }
                    let mut loop_env = env.clone();
                    if let Some((local, range, _)) = ind {
                        loop_env.local_ints.insert(local, range);
                    }
                    let body = self.block(body, &mut loop_env);
                    let continuing = if continuing.is_empty() {
                        continuing
                    } else {
                        let mut cont_env = env.clone();
                        self.block(continuing, &mut cont_env)
                    };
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

