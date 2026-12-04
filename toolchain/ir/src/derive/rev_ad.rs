//! Compile-Time Reverse-Mode Automatic Differentiation (`std::derive::grad_rev`, `std::derive::vjp`,
//! `docs/plans/compiler-architecture.md` Phase 4).
//!
//! Synthesizes a static reverse-mode adjoint function directly from Structured SSA IR:
//! - Forward sweep computes primal SSA values (zero heap allocation).
//! - Reverse sweep walks SSA statements in reverse topological order accumulating adjoint
//!   sensitivities `dL/dv`, returning `(f(x), ∇f(x))` in `O(1)` passes independent of input
//!   dimensionality `N`.

use crate::*;
use std::collections::HashMap;

/// Synthesizes a reverse-mode gradient function `f_grad_rev(x) -> (f32, X)` for a pure straight-line
/// scalar-returning Structured SSA function `f` whose last parameter is `x` (scalar `f32` or
/// `vec{2,3,4}<f32>`).
pub fn derive_grad_rev(m: &mut Module, src: FuncId) -> Result<FuncId> {
    let f = m.functions[src.index()].clone();
    let f32_ty = m.types.f32();
    let Some(ret_ty) = f.ret else {
        return Err(Error::internal("grad_rev: function has no return value"));
    };
    if ret_ty != f32_ty {
        return Err(Error::internal("grad_rev: requires scalar f32 return type"));
    }
    let last_param = f
        .params
        .len()
        .checked_sub(1)
        .ok_or_else(|| Error::internal("grad_rev: function has no input parameter"))?;
    let x_ty = f.params[last_param].ty;
    let out_ty = super::value_gradient_ty(&mut m.types, x_ty, None);

    let mut g = Function::new(format!("{}_grad_rev", f.name), f.params.clone(), Some(out_ty));
    let mut body: Block = Vec::new();

    // Forward primal sweep: copy primal `Let`s and record primal value mapping + activity.
    let mut primal_map: HashMap<ValueId, ValueId> = HashMap::new();
    let mut active: std::collections::HashSet<ValueId> = std::collections::HashSet::new();
    let mut trace: Vec<(ValueId, Expr)> = Vec::new();
    let mut ret_primal: Option<ValueId> = None;
    let mut param_vals: Vec<ValueId> = Vec::new();

    for s in &f.body {
        match s {
            Stmt::Let(v, e) => {
                let mut e2 = e.clone();
                let mut is_active = matches!(e, Expr::Param(i) if *i as usize == last_param);
                e2.for_each_value_mut(&mut |x| {
                    if let Some(&mapped) = primal_map.get(x) {
                        *x = mapped;
                    }
                    if active.contains(x) {
                        is_active = true;
                    }
                });
                let pv = g.let_(&mut body, f.value_ty(*v), e2.clone());
                primal_map.insert(*v, pv);
                if is_active {
                    active.insert(pv);
                }
                if matches!(e, Expr::Param(i) if *i as usize == last_param) {
                    param_vals.push(pv);
                }
                trace.push((pv, e2));
            }
            Stmt::Return(Some(v)) => {
                ret_primal = primal_map.get(v).copied();
            }
            Stmt::At(sp) => body.push(Stmt::At(*sp)),
            Stmt::Return(None) => {}
            other => {
                return Err(Error::internal(format!(
                    "grad_rev: unsupported statement in reverse tape: {other:?}"
                )));
            }
        }
    }

    let out_primal =
        ret_primal.ok_or_else(|| Error::internal("grad_rev: function did not return a value"))?;

    // Reverse sweep: accumulate adjoint `dOut/dv` for every primal SSA value.
    let mut adj: HashMap<ValueId, ValueId> = HashMap::new();
    let one = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(1.0)));
    adj.insert(out_primal, one);

    let accum = |g: &mut Function,
                 body: &mut Block,
                 adj: &mut HashMap<ValueId, ValueId>,
                 target: ValueId,
                 contrib: ValueId| {
        if let Some(&prev) = adj.get(&target) {
            let sum = g.let_(body, g.value_ty(target), Expr::Binary(BinOp::Add, prev, contrib));
            adj.insert(target, sum);
        } else {
            adj.insert(target, contrib);
        }
    };

    for (pv, e) in trace.into_iter().rev() {
        let Some(&dv) = adj.get(&pv) else { continue };
        let vty = g.value_ty(pv);
        match e {
            Expr::Unary(UnOp::Neg, a) => {
                let da = g.let_(&mut body, g.value_ty(a), Expr::Unary(UnOp::Neg, dv));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Binary(BinOp::Add, a, b) => {
                accum(&mut g, &mut body, &mut adj, a, dv);
                accum(&mut g, &mut body, &mut adj, b, dv);
            }
            Expr::Binary(BinOp::Sub, a, b) => {
                accum(&mut g, &mut body, &mut adj, a, dv);
                let neg_dv = g.let_(&mut body, vty, Expr::Unary(UnOp::Neg, dv));
                accum(&mut g, &mut body, &mut adj, b, neg_dv);
            }
            Expr::Binary(BinOp::Mul, a, b) => {
                let da = g.let_(&mut body, g.value_ty(a), Expr::Binary(BinOp::Mul, dv, b));
                let db = g.let_(&mut body, g.value_ty(b), Expr::Binary(BinOp::Mul, dv, a));
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
            }
            Expr::Binary(BinOp::Div, a, b) => {
                let da = g.let_(&mut body, g.value_ty(a), Expr::Binary(BinOp::Div, dv, b));
                let b2 = g.let_(&mut body, g.value_ty(b), Expr::Binary(BinOp::Mul, b, b));
                let num = g.let_(&mut body, g.value_ty(a), Expr::Binary(BinOp::Mul, dv, a));
                let neg_num = g.let_(&mut body, g.value_ty(a), Expr::Unary(UnOp::Neg, num));
                let db = g.let_(&mut body, g.value_ty(b), Expr::Binary(BinOp::Div, neg_num, b2));
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
            }
            Expr::Splat(a, n) => {
                // Sum all `n` lanes of `dv` back into scalar `a`.
                let mut sum = g.let_(&mut body, f32_ty, Expr::Extract(dv, 0));
                for k in 1..u32::from(n) {
                    let lane = g.let_(&mut body, f32_ty, Expr::Extract(dv, k));
                    sum = g.let_(&mut body, f32_ty, Expr::Binary(BinOp::Add, sum, lane));
                }
                accum(&mut g, &mut body, &mut adj, a, sum);
            }
            Expr::Extract(a, k) => {
                // Scatter scalar `dv` into lane `k` of vector `a`.
                let aty = g.value_ty(a);
                if let TypeDef::Vector(Scalar::F32, n) = *m.types.get(aty) {
                    let zero = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(0.0)));
                    let mut elems = vec![zero; usize::from(n)];
                    elems[k as usize] = dv;
                    let vec_da = g.let_(&mut body, aty, Expr::Construct(aty, elems));
                    accum(&mut g, &mut body, &mut adj, a, vec_da);
                }
            }
            Expr::Construct(_, xs) => {
                for (k, &x) in xs.iter().enumerate() {
                    let lane = g.let_(&mut body, g.value_ty(x), Expr::Extract(dv, k as u32));
                    accum(&mut g, &mut body, &mut adj, x, lane);
                }
            }
            Expr::Builtin(Builtin::Dot, xs) if xs.len() == 2 => {
                let (a, b) = (xs[0], xs[1]);
                let aty = g.value_ty(a);
                let n = match *m.types.get(aty) {
                    TypeDef::Vector(_, n) => n,
                    _ => 1,
                };
                let dv_s = if n > 1 { g.let_(&mut body, aty, Expr::Splat(dv, n)) } else { dv };
                let da = g.let_(&mut body, aty, Expr::Binary(BinOp::Mul, dv_s, b));
                let db = g.let_(&mut body, aty, Expr::Binary(BinOp::Mul, dv_s, a));
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
            }
            Expr::Builtin(Builtin::Length, xs) if xs.len() == 1 => {
                let a = xs[0];
                let aty = g.value_ty(a);
                let n = match *m.types.get(aty) {
                    TypeDef::Vector(_, n) => n,
                    _ => 1,
                };
                let eps = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(1e-20)));
                let safe_len = g.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Max, vec![pv, eps]));
                let ratio = g.let_(&mut body, f32_ty, Expr::Binary(BinOp::Div, dv, safe_len));
                let ratio_v =
                    if n > 1 { g.let_(&mut body, aty, Expr::Splat(ratio, n)) } else { ratio };
                let da = g.let_(&mut body, aty, Expr::Binary(BinOp::Mul, a, ratio_v));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Sqrt, xs) if xs.len() == 1 => {
                let a = xs[0];
                let aty = g.value_ty(a);
                let two = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(2.0)));
                let eps = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(1e-20)));
                let safe_p = g.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Max, vec![pv, eps]));
                let denom = g.let_(&mut body, f32_ty, Expr::Binary(BinOp::Mul, two, safe_p));
                let da = g.let_(&mut body, aty, Expr::Binary(BinOp::Div, dv, denom));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Sin, xs) if xs.len() == 1 => {
                let a = xs[0];
                let ca = g.let_(&mut body, vty, Expr::Builtin(Builtin::Cos, vec![a]));
                let da = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, ca));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Cos, xs) if xs.len() == 1 => {
                let a = xs[0];
                let sa = g.let_(&mut body, vty, Expr::Builtin(Builtin::Sin, vec![a]));
                let neg_sa = g.let_(&mut body, vty, Expr::Unary(UnOp::Neg, sa));
                let da = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, neg_sa));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Exp, xs) if xs.len() == 1 => {
                let a = xs[0];
                let da = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, pv));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Abs, xs) if xs.len() == 1 => {
                let a = xs[0];
                let sgn = g.let_(&mut body, vty, Expr::Builtin(Builtin::Sign, vec![a]));
                let da = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, sgn));
                accum(&mut g, &mut body, &mut adj, a, da);
            }
            Expr::Builtin(Builtin::Min, xs) if xs.len() == 2 => {
                let (a, b) = (xs[0], xs[1]);
                let cond_t = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => m.types.vector_of(Scalar::Bool, n),
                    _ => m.types.bool(),
                };
                let z = g.let_(&mut body, vty, Expr::Zero(vty));
                let cond = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Le, a, b));
                let da = g.let_(&mut body, vty, Expr::Select { cond, if_true: dv, if_false: z });
                let db = g.let_(&mut body, vty, Expr::Select { cond, if_true: z, if_false: dv });
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
            }
            Expr::Builtin(Builtin::Max, xs) if xs.len() == 2 => {
                let (a, b) = (xs[0], xs[1]);
                let cond_t = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => m.types.vector_of(Scalar::Bool, n),
                    _ => m.types.bool(),
                };
                let z = g.let_(&mut body, vty, Expr::Zero(vty));
                let cond = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Ge, a, b));
                let da = g.let_(&mut body, vty, Expr::Select { cond, if_true: dv, if_false: z });
                let db = g.let_(&mut body, vty, Expr::Select { cond, if_true: z, if_false: dv });
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
            }
            Expr::Builtin(Builtin::Saturate, xs) if xs.len() == 1 => {
                let x = xs[0];
                let cond_t = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => m.types.vector_of(Scalar::Bool, n),
                    _ => m.types.bool(),
                };
                let z = g.let_(&mut body, vty, Expr::Zero(vty));
                let one_s = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(1.0)));
                let one_v = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => g.let_(&mut body, vty, Expr::Splat(one_s, n)),
                    _ => one_s,
                };
                let ge0 = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Ge, x, z));
                let le1 = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Le, x, one_v));
                let in_rng = g.let_(&mut body, cond_t, Expr::Binary(BinOp::And, ge0, le1));
                let dx = g.let_(&mut body, vty, Expr::Select { cond: in_rng, if_true: dv, if_false: z });
                accum(&mut g, &mut body, &mut adj, x, dx);
            }
            Expr::Builtin(Builtin::Clamp, xs) if xs.len() == 3 => {
                let (x, lo, hi) = (xs[0], xs[1], xs[2]);
                let cond_t = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => m.types.vector_of(Scalar::Bool, n),
                    _ => m.types.bool(),
                };
                let z = g.let_(&mut body, vty, Expr::Zero(vty));
                let lt_lo = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Lt, x, lo));
                let gt_hi = g.let_(&mut body, cond_t, Expr::Binary(BinOp::Gt, x, hi));
                let out_lo = g.let_(&mut body, vty, Expr::Select { cond: lt_lo, if_true: dv, if_false: z });
                let out_hi = g.let_(&mut body, vty, Expr::Select { cond: gt_hi, if_true: dv, if_false: z });
                let not_lo = g.let_(&mut body, cond_t, Expr::Unary(UnOp::Not, lt_lo));
                let not_hi = g.let_(&mut body, cond_t, Expr::Unary(UnOp::Not, gt_hi));
                let in_rng = g.let_(&mut body, cond_t, Expr::Binary(BinOp::And, not_lo, not_hi));
                let dx = g.let_(&mut body, vty, Expr::Select { cond: in_rng, if_true: dv, if_false: z });
                accum(&mut g, &mut body, &mut adj, x, dx);
                accum(&mut g, &mut body, &mut adj, lo, out_lo);
                accum(&mut g, &mut body, &mut adj, hi, out_hi);
            }
            Expr::Builtin(Builtin::Mix, xs) if xs.len() == 3 => {
                let (a, b, t) = (xs[0], xs[1], xs[2]);
                let one_s = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(1.0)));
                let one_v = match *m.types.get(vty) {
                    TypeDef::Vector(_, n) => g.let_(&mut body, vty, Expr::Splat(one_s, n)),
                    _ => one_s,
                };
                let t_v = if g.value_ty(t) == vty {
                    t
                } else if let TypeDef::Vector(_, n) = *m.types.get(vty) {
                    g.let_(&mut body, vty, Expr::Splat(t, n))
                } else {
                    t
                };
                let one_m_t = g.let_(&mut body, vty, Expr::Binary(BinOp::Sub, one_v, t_v));
                let da = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, one_m_t));
                let db = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, t_v));
                let diff = g.let_(&mut body, vty, Expr::Binary(BinOp::Sub, b, a));
                let dt_full = g.let_(&mut body, vty, Expr::Binary(BinOp::Mul, dv, diff));
                let dt = if g.value_ty(t) == vty {
                    dt_full
                } else if let TypeDef::Vector(_, n) = *m.types.get(vty) {
                    let mut sum = g.let_(&mut body, f32_ty, Expr::Extract(dt_full, 0));
                    for k in 1..u32::from(n) {
                        let lane = g.let_(&mut body, f32_ty, Expr::Extract(dt_full, k));
                        sum = g.let_(&mut body, f32_ty, Expr::Binary(BinOp::Add, sum, lane));
                    }
                    sum
                } else {
                    dt_full
                };
                accum(&mut g, &mut body, &mut adj, a, da);
                accum(&mut g, &mut body, &mut adj, b, db);
                accum(&mut g, &mut body, &mut adj, t, dt);
            }
            Expr::Select { cond, if_true, if_false } => {
                let z = g.let_(&mut body, vty, Expr::Zero(vty));
                let dt = g.let_(&mut body, vty, Expr::Select { cond, if_true: dv, if_false: z });
                let df = g.let_(&mut body, vty, Expr::Select { cond, if_true: z, if_false: dv });
                accum(&mut g, &mut body, &mut adj, if_true, dt);
                accum(&mut g, &mut body, &mut adj, if_false, df);
            }
            Expr::Swizzle(a, cs) => {
                let aty = g.value_ty(a);
                if let TypeDef::Vector(Scalar::F32, n) = *m.types.get(aty) {
                    let zero = g.let_(&mut body, f32_ty, Expr::Const(Const::F32(0.0)));
                    let mut acc_lanes = vec![zero; usize::from(n)];
                    for (out_k, &src_k) in cs.iter().enumerate() {
                        let lane = g.let_(&mut body, f32_ty, Expr::Extract(dv, out_k as u32));
                        let idx = usize::from(src_k);
                        acc_lanes[idx] = if acc_lanes[idx] == zero {
                            lane
                        } else {
                            g.let_(&mut body, f32_ty, Expr::Binary(BinOp::Add, acc_lanes[idx], lane))
                        };
                    }
                    let da = g.let_(&mut body, aty, Expr::Construct(aty, acc_lanes));
                    accum(&mut g, &mut body, &mut adj, a, da);
                } else {
                    return Err(Error::internal("grad_rev: unsupported swizzle base type"));
                }
            }
            Expr::Builtin(Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::Trunc | Builtin::Sign | Builtin::Step, _) => {
                // Piecewise-constant almost everywhere: zero subgradient.
            }
            Expr::Param(_) | Expr::Const(_) | Expr::Zero(_) => {}
            other => {
                // Only safe to skip if no operand of `other` is active (depends on `last_param`).
                let mut has_active_op = false;
                other.for_each_value(&mut |x| {
                    if active.contains(&x) {
                        has_active_op = true;
                    }
                });
                if has_active_op {
                    return Err(Error::internal(format!(
                        "grad_rev: unsupported active expression in reverse tape: {other:?}"
                    )));
                }
            }
        }
    }

    // Sum adjoints of all `Expr::Param(last_param)` readings into `grad_x`.
    let mut grad_x: Option<ValueId> = None;
    for pv in param_vals {
        if let Some(&da) = adj.get(&pv) {
            grad_x = Some(match grad_x {
                Some(prev) => g.let_(&mut body, x_ty, Expr::Binary(BinOp::Add, prev, da)),
                None => da,
            });
        }
    }
    let grad_val = grad_x.unwrap_or_else(|| g.let_(&mut body, x_ty, Expr::Zero(x_ty)));
    let res = g.let_(&mut body, out_ty, Expr::Construct(out_ty, vec![out_primal, grad_val]));
    body.push(Stmt::Return(Some(res)));
    g.body = body;
    let gid = m.add_function(g);
    Ok(gid)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reverse_ad_synthesizes_verified_gradient_ir_for_3d_sdf() {
        // f(p) = length(p) - 1.0 + sin(p.x) * p.y
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3 = m.types.vector_of(Scalar::F32, 3);
        let mut f = Function::new("sdf", vec![Param::value("p", v3)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3, Expr::Param(0));
        let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
        let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
        let base = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, one));
        let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
        let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
        let sx = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Sin, vec![px]));
        let term = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, sx, py));
        let out = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, base, term));
        b.push(Stmt::Return(Some(out)));
        f.body = b;
        let fid = m.add_function(f);
        verify(&m).expect("source valid");

        let gid = derive_grad_rev(&mut m, fid).expect("derive grad_rev");
        verify(&m).expect("reverse-mode gradient IR must verify");

        // Ensure it computes `cos(px)` in the reverse sweep and has single pass (no 3x forward duplication).
        let g = &m.functions[gid.index()];
        let has_cos = g.body.iter().any(|s| matches!(s, Stmt::Let(_, Expr::Builtin(Builtin::Cos, _))));
        assert!(has_cos, "expected cos(px) in reverse sweep");
        assert!(g.body.len() < 45, "reverse pass should stay compact, got {} stmts", g.body.len());
    }
}
