//! Symbolic Ray-Space Partial Evaluation (`docs/plans/compiler-architecture.md` Phase 4).
//!
//! Inside any Structured SSA loop whose active 3D position satisfies `p = ro + rd * t` (where
//! `ro`, `rd` are loop-invariant and `t` is loop-varying):
//! 1. Lifts every loop-invariant linear dot product `dot(p - a, u)` (or `dot(p, u)`) into
//!    `c0 = dot(ro - a, u)` and `c1 = dot(rd, u)` hoisted before the loop, replacing the per-step
//!    3D dot product inside the loop with one scalar FMA `c0 + c1 * t`.
//! 2. Lifts every loop-invariant matrix transform `M * p` into `p0 = M * ro` and `d0 = M * rd`
//!    hoisted before the loop, replacing per-step 3x3 matrix multiplies with `p0 + d0 * t`.

use crate::*;
use std::collections::{HashMap, HashSet};

/// Statistics returned by [`lift_ray_invariants`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RayLiftStats {
    pub dots_lifted: usize,
    pub mats_lifted: usize,
}

/// Scans `f` for ray-marching loops with `p = ro + rd * t` and hoists invariant linear dot
/// products and affine matrix transforms out of the loop body.
pub fn lift_ray_invariants(m: &mut Module, f: &mut Function) -> RayLiftStats {
    if m.exact {
        return RayLiftStats::default();
    }
    let mut stats = RayLiftStats::default();
    let mut outer_defined: HashSet<ValueId> = HashSet::new();
    let mut body = std::mem::take(&mut f.body);
    rewrite_block(m, f, &mut body, &mut outer_defined, &mut stats);
    f.body = body;
    stats
}

#[derive(Clone, Copy)]
struct RayPos {
    ro: ValueId,
    rd: ValueId,
    t_scalar: ValueId,
    t_vec: ValueId,
}

fn rewrite_block(
    m: &mut Module,
    f: &mut Function,
    b: &mut Block,
    outer_defined: &mut HashSet<ValueId>,
    stats: &mut RayLiftStats,
) {
    let mut new_b = Vec::with_capacity(b.len());
    for s in b.drain(..) {
        match s {
            Stmt::Let(v, e) => {
                outer_defined.insert(v);
                new_b.push(Stmt::Let(v, e));
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                let mut t_def = outer_defined.clone();
                rewrite_block(m, f, &mut then, &mut t_def, stats);
                let mut e_def = outer_defined.clone();
                rewrite_block(m, f, &mut else_, &mut e_def, stats);
                for &r in &results {
                    outer_defined.insert(r);
                }
                new_b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                let mut hoisted: Block = Vec::new();
                lift_in_loop(m, f, &mut body, outer_defined, &mut hoisted, stats);
                // Recurse into nested loops inside `body`.
                let mut inner_def = outer_defined.clone();
                for &(_, p) in &iter_args {
                    inner_def.insert(p);
                }
                for h in &hoisted {
                    if let Stmt::Let(v, _) = h {
                        outer_defined.insert(*v);
                        inner_def.insert(*v);
                    }
                }
                rewrite_block(m, f, &mut body, &mut inner_def, stats);
                rewrite_block(m, f, &mut continuing, &mut inner_def, stats);
                for &r in &results {
                    outer_defined.insert(r);
                }
                new_b.extend(hoisted);
                new_b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => new_b.push(other),
        }
    }
    *b = new_b;
}

fn lift_in_loop(
    m: &mut Module,
    f: &mut Function,
    body: &mut Block,
    outer_defined: &HashSet<ValueId>,
    hoisted: &mut Block,
    stats: &mut RayLiftStats,
) {
    // Track definitions inside the top level of `body`.
    let mut defs: HashMap<ValueId, Expr> = HashMap::new();
    let mut ray_positions: HashMap<ValueId, RayPos> = HashMap::new();
    // Track shifted ray positions `q = p - a` where `a` is loop-invariant -> `(RayPos, a)`.
    let mut shifted_positions: HashMap<ValueId, (RayPos, ValueId)> = HashMap::new();

    for s in body.iter() {
        if let Stmt::Let(v, e) = s {
            defs.insert(*v, e.clone());
        }
    }

    // Detect `p = ro + rd * splat(t)` (or `splat(t) * rd + ro`).
    let as_scaled_rd = |val: ValueId| -> Option<(ValueId, ValueId, ValueId)> {
        if let Some(Expr::Binary(BinOp::Mul, a, b)) = defs.get(&val) {
            if outer_defined.contains(a)
                && let Some(Expr::Splat(ts, 3)) = defs.get(b)
            {
                return Some((*a, *ts, *b));
            }
            if outer_defined.contains(b)
                && let Some(Expr::Splat(ts, 3)) = defs.get(a)
            {
                return Some((*b, *ts, *a));
            }
        }
        None
    };

    for s in body.iter() {
        if let Stmt::Let(v, Expr::Binary(BinOp::Add, a, b)) = s
            && matches!(m.types.get(f.value_ty(*v)), TypeDef::Vector(Scalar::F32, 3))
        {
            if outer_defined.contains(a)
                && let Some((rd, t_scalar, t_vec)) = as_scaled_rd(*b)
            {
                ray_positions.insert(*v, RayPos { ro: *a, rd, t_scalar, t_vec });
            } else if outer_defined.contains(b)
                && let Some((rd, t_scalar, t_vec)) = as_scaled_rd(*a)
            {
                ray_positions.insert(*v, RayPos { ro: *b, rd, t_scalar, t_vec });
            }
        }
        if let Stmt::Let(v, Expr::Binary(BinOp::Sub, p, a)) = s
            && let Some(&rp) = ray_positions.get(p)
            && outer_defined.contains(a)
        {
            shifted_positions.insert(*v, (rp, *a));
        }
    }

    if ray_positions.is_empty() {
        return;
    }

    let f32t = m.types.f32();
    let v3 = m.types.vector_of(Scalar::F32, 3);
    let mut new_body = Vec::with_capacity(body.len());

    for s in body.drain(..) {
        match &s {
            // Lift `dot(p, u)` or `dot(p - a, u)` when `u` is loop-invariant!
            Stmt::Let(v, Expr::Builtin(Builtin::Dot, xs)) if xs.len() == 2 => {
                let (x, y) = (xs[0], xs[1]);
                let candidate = if let Some(&rp) = ray_positions.get(&x)
                    && outer_defined.contains(&y)
                {
                    Some((rp, None, y))
                } else if let Some(&rp) = ray_positions.get(&y)
                    && outer_defined.contains(&x)
                {
                    Some((rp, None, x))
                } else if let Some(&(rp, a)) = shifted_positions.get(&x)
                    && outer_defined.contains(&y)
                {
                    Some((rp, Some(a), y))
                } else if let Some(&(rp, a)) = shifted_positions.get(&y)
                    && outer_defined.contains(&x)
                {
                    Some((rp, Some(a), x))
                } else {
                    None
                };

                if let Some((rp, shift_a, u)) = candidate {
                    let base_ro = if let Some(a) = shift_a {
                        f.let_(hoisted, v3, Expr::Binary(BinOp::Sub, rp.ro, a))
                    } else {
                        rp.ro
                    };
                    let c0 = f.let_(hoisted, f32t, Expr::Builtin(Builtin::Dot, vec![base_ro, u]));
                    let c1 = f.let_(hoisted, f32t, Expr::Builtin(Builtin::Dot, vec![rp.rd, u]));
                    let prod = f.let_(&mut new_body, f32t, Expr::Binary(BinOp::Mul, c1, rp.t_scalar));
                    new_body.push(Stmt::Let(*v, Expr::Binary(BinOp::Add, c0, prod)));
                    stats.dots_lifted += 1;
                    continue;
                }
            }
            // Lift `M * p` (3x3 matrix * vec3) when `M` is loop-invariant!
            Stmt::Let(v, Expr::Binary(BinOp::Mul, mat, p))
                if outer_defined.contains(mat)
                    && matches!(m.types.get(f.value_ty(*mat)), TypeDef::Matrix(3, 3))
                    && ray_positions.contains_key(p) =>
            {
                let rp = ray_positions[p];
                let p0 = f.let_(hoisted, v3, Expr::Binary(BinOp::Mul, *mat, rp.ro));
                let d0 = f.let_(hoisted, v3, Expr::Binary(BinOp::Mul, *mat, rp.rd));
                let step = f.let_(&mut new_body, v3, Expr::Binary(BinOp::Mul, d0, rp.t_vec));
                new_body.push(Stmt::Let(*v, Expr::Binary(BinOp::Add, p0, step)));
                stats.mats_lifted += 1;
                continue;
            }
            _ => {}
        }
        new_body.push(s);
    }
    *body = new_body;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lifts_ray_invariant_dot_and_matrix_transform_out_of_march_loop() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3 = m.types.vector_of(Scalar::F32, 3);
        let m3 = m.types.intern(TypeDef::Matrix(3, 3));
        let u32t = m.types.u32();
        let b = m.types.bool();
        let mut f = Function::new(
            "march_plane",
            vec![
                Param::value("ro", v3),
                Param::value("rd", v3),
                Param::value("u", v3),
                Param::value("rot", m3),
            ],
            Some(f32t),
        );
        let mut body = Vec::new();
        let ro = f.let_(&mut body, v3, Expr::Param(0));
        let rd = f.let_(&mut body, v3, Expr::Param(1));
        let u = f.let_(&mut body, v3, Expr::Param(2));
        let rot = f.let_(&mut body, m3, Expr::Param(3));
        let z_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        let one_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(1)));
        let lim = f.let_(&mut body, u32t, Expr::Const(Const::U32(8)));
        let z_f = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));

        let ia_i = f.new_value(u32t);
        let ia_t = f.new_value(f32t);
        let res_t = f.new_value(f32t);
        let mut lbody = Vec::new();
        let done = f.let_(&mut lbody, b, Expr::Binary(BinOp::Ge, ia_i, lim));
        lbody.push(Stmt::if_void(done, vec![Stmt::Break(vec![ia_t])], Vec::new()));
        let tv = f.let_(&mut lbody, v3, Expr::Splat(ia_t, 3));
        let step = f.let_(&mut lbody, v3, Expr::Binary(BinOp::Mul, rd, tv));
        let p = f.let_(&mut lbody, v3, Expr::Binary(BinOp::Add, ro, step));
        let d_plane = f.let_(&mut lbody, f32t, Expr::Builtin(Builtin::Dot, vec![p, u]));
        let p_rot = f.let_(&mut lbody, v3, Expr::Binary(BinOp::Mul, rot, p));
        let p_rot_x = f.let_(&mut lbody, f32t, Expr::Extract(p_rot, 0));
        let next_t = f.let_(&mut lbody, f32t, Expr::Binary(BinOp::Add, d_plane, p_rot_x));
        let next_i = f.let_(&mut lbody, u32t, Expr::Binary(BinOp::Add, ia_i, one_u));
        lbody.push(Stmt::Yield(vec![next_i, next_t]));
        body.push(Stmt::Loop {
            iter_args: vec![(z_u, ia_i), (z_f, ia_t)],
            body: lbody,
            continuing: Vec::new(),
            results: vec![res_t],
        });
        body.push(Stmt::Return(Some(res_t)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-lift valid");

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = lift_ray_invariants(&mut m, &mut f);
        m.functions[0] = f;
        verify(&m).expect("post-lift valid");
        assert_eq!(stats.dots_lifted, 1);
        assert_eq!(stats.mats_lifted, 1);
    }
}
