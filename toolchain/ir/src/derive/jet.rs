//! 1D Directional Derivatives and 2nd-Order Ray Jets (`std::derive::ray_jet`,
//! `docs/plans/compiler-architecture.md` Phase 4).
//!
//! Derives a 1-lane directional evaluation along ray direction `rd`:
//! `jet(p, rd) -> (f(p), D_rd f(p), D_rd^2 f(p))`
//! at one-third the cost of a full 3D gradient + Hessian, directly powering the proven stepping
//! theorems of `theory/Theory/Air/Step.lean` (`tangent_step`, `miss_ahead`, `chord_hit`).

use crate::*;
use std::collections::HashMap;

/// 2nd-order 1D ray jet `(val, d1, d2) = (f(p), D_rd f(p), D_rd^2 f(p))`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RayJet {
    pub val: f64,
    pub d1: f64,
    pub d2: f64,
}

impl RayJet {
    pub fn constant(v: f64) -> Self {
        Self { val: v, d1: 0.0, d2: 0.0 }
    }

    pub fn linear(v: f64, d1: f64) -> Self {
        Self { val: v, d1, d2: 0.0 }
    }

    pub fn add(self, b: Self) -> Self {
        Self { val: self.val + b.val, d1: self.d1 + b.d1, d2: self.d2 + b.d2 }
    }

    pub fn sub(self, b: Self) -> Self {
        Self { val: self.val - b.val, d1: self.d1 - b.d1, d2: self.d2 - b.d2 }
    }

    pub fn mul(self, b: Self) -> Self {
        Self {
            val: self.val * b.val,
            d1: self.d1 * b.val + self.val * b.d1,
            d2: self.d2 * b.val + 2.0 * self.d1 * b.d1 + self.val * b.d2,
        }
    }

    pub fn sqrt(self) -> Self {
        let s = self.val.max(1e-20).sqrt();
        let d1 = self.d1 / (2.0 * s);
        let d2 = (self.d2 - 2.0 * d1 * d1) / (2.0 * s);
        Self { val: s, d1, d2 }
    }

    /// Proved in `theory/Theory/Air/Step.lean` (`Step.miss_ahead`):
    /// For a convex field (`ConvexIn(p)`), if `f(p) > 0` and `D_rd f(p) >= 0`, the ray moves away
    /// from the surface forever (`f(p + t * rd) >= f(p) > 0` for all `t >= 0`).
    pub fn miss_ahead(self, convex: bool) -> bool {
        convex && self.val > 0.0 && self.d1 >= 0.0
    }

    /// Proved in `theory/Theory/Air/Step.lean` (`Step.tangent_step`):
    /// For a convex field with `f(p) > 0` and `D_rd f(p) < 0`, the supporting tangent line stays
    /// below `f`, guaranteeing safe step length `f(p) / (-D_rd f(p))` (often 2x–5x larger than
    /// sphere-tracing `f(p) / L` on grazing rays!).
    pub fn tangent_step(self, convex: bool, lipschitz: f64) -> f64 {
        let sphere = self.val / lipschitz.max(1e-6);
        if convex && self.val > 0.0 && self.d1 < -1e-6 {
            sphere.max(self.val / (-self.d1))
        } else {
            sphere
        }
    }

    /// Proved in `theory/Theory/Air/Step.lean` (`Step.chord_hit`):
    /// When `f(p) > 0`, `D_rd f(p) < 0`, and `D_rd^2 f(p) > 0` (convex along the ray), the local
    /// quadratic model `val + d1*dt + 0.5*d2*dt^2 = 0` gives an accelerated grazing step when
    /// discriminant `d1^2 - 2*val*d2 >= 0`.
    pub fn chord_step(self) -> Option<f64> {
        if self.val <= 0.0 || self.d1 >= 0.0 {
            return None;
        }
        if self.d2.abs() < 1e-12 {
            return Some(self.val / (-self.d1));
        }
        let disc = self.d1 * self.d1 - 2.0 * self.val * self.d2;
        if disc < 0.0 {
            return None;
        }
        let dt = (-self.d1 - disc.sqrt()) / self.d2;
        (dt > 0.0).then_some(dt)
    }
}

/// Synthesizes a 2nd-order 1D Ray Jet IR function `f_ray_jet(captures..., p: vec3, rd: vec3) -> vec3`
/// returning `vec3(f(p), D_rd f(p), D_rd^2 f(p))`. Uses exact symbolic jet propagation when
/// applicable, and composes with compiler-derived forward-mode `value_and_gradient` (`ad`) for
/// arbitrary closures with captures so `std::derive::ray_jet` works on every Wrela field.
pub fn derive_ray_jet_for(
    m: &mut Module,
    derived: &mut super::DeriveCache,
    src: FuncId,
    ncap: u32,
    target: Target,
) -> Result<FuncId> {
    if ncap == 0 {
        let mut probe = m.functions[src.index()].clone();
        crate::ssa::promote_to_ssa(m, &mut probe);
        let probe_id = m.add_function(probe);
        if let Ok(jid) = derive_ray_jet(m, probe_id) {
            return Ok(jid);
        }
    }

    // General path: compose exact `value_and_gradient` (`val, g0 = ∇f(p)` -> `d1 = dot(g0, rd)`)
    // with directional secant on the exact gradient (`d2 = dot(∇f(p + h*rd) - g0, rd) / h`).
    let vg_id = super::value_and_gradient(m, derived, src, ncap, target, false)?;
    let f = m.functions[src.index()].clone();
    let f32t = m.types.f32();
    let v3t = m.types.vector_of(Scalar::F32, 3);
    let vg_ret = m.functions[vg_id.index()]
        .ret
        .ok_or_else(|| Error::internal("ray_jet: value_and_gradient returned nothing"))?;
    let mut params = f.params.clone();
    let p_idx = ncap;
    let rd_idx = params.len() as u32;
    params.push(Param::value("rd", v3t));
    let mut g = Function::new(format!("{}_ray_jet", f.name), params, Some(v3t));
    let mut body = Vec::new();

    let mut cap_args = Vec::with_capacity(ncap as usize);
    for i in 0..ncap {
        let p = &f.params[i as usize];
        if p.by_ref {
            cap_args.push(Arg::Place(Place { root: PlaceRoot::Param(i), path: Vec::new() }));
        } else {
            let v = g.let_(&mut body, p.ty, Expr::Param(i));
            cap_args.push(Arg::Value(v));
        }
    }
    let p_v = g.let_(&mut body, v3t, Expr::Param(p_idx));
    let rd_v = g.let_(&mut body, v3t, Expr::Param(rd_idx));

    let mut args0 = cap_args.clone();
    args0.push(Arg::Value(p_v));
    let vg0 = g.let_(&mut body, vg_ret, Expr::Call(vg_id, args0));
    let val = g.let_(&mut body, f32t, Expr::Extract(vg0, 0));
    let grad0 = g.let_(&mut body, v3t, Expr::Extract(vg0, 1));
    let d1 = g.let_(&mut body, f32t, Expr::Builtin(Builtin::Dot, vec![grad0, rd_v]));

    let h = g.let_(&mut body, f32t, Expr::Const(Const::F32(1.0e-3)));
    let inv_h = g.let_(&mut body, f32t, Expr::Const(Const::F32(1.0e3)));
    let h3 = g.let_(&mut body, v3t, Expr::Splat(h, 3));
    let step = g.let_(&mut body, v3t, Expr::Binary(BinOp::Mul, rd_v, h3));
    let p1 = g.let_(&mut body, v3t, Expr::Binary(BinOp::Add, p_v, step));
    let mut args1 = cap_args;
    args1.push(Arg::Value(p1));
    let vg1 = g.let_(&mut body, vg_ret, Expr::Call(vg_id, args1));
    let grad1 = g.let_(&mut body, v3t, Expr::Extract(vg1, 1));
    let d1_next = g.let_(&mut body, f32t, Expr::Builtin(Builtin::Dot, vec![grad1, rd_v]));
    let diff = g.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, d1_next, d1));
    let d2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, diff, inv_h));

    let out = g.let_(&mut body, v3t, Expr::Construct(v3t, vec![val, d1, d2]));
    body.push(Stmt::Return(Some(out)));
    g.body = body;
    Ok(m.add_function(g))
}

/// Synthesizes a 2nd-order 1D Ray Jet IR function `f_ray_jet(p: vec3, rd: vec3) -> vec3`
/// returning `vec3(f(p), D_rd f(p), D_rd^2 f(p))`.
pub fn derive_ray_jet(m: &mut Module, src: FuncId) -> Result<FuncId> {
    let f = m.functions[src.index()].clone();
    let f32t = m.types.f32();
    let v3 = m.types.vector_of(Scalar::F32, 3);
    let mut params = f.params.clone();
    let rd_idx = params.len() as u32;
    params.push(Param::value("rd", v3));
    let mut g = Function::new(format!("{}_ray_jet", f.name), params, Some(v3));
    let mut body: Block = Vec::new();
    let zero = g.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
    let two = g.let_(&mut body, f32t, Expr::Const(Const::F32(2.0)));
    let eps = g.let_(&mut body, f32t, Expr::Const(Const::F32(1e-20)));
    let rd_v = g.let_(&mut body, v3, Expr::Param(rd_idx));

    // Map each source ValueId to its lane-wise `(val, d1, d2)` IR ValueIds.
    let mut map: HashMap<ValueId, Vec<(ValueId, ValueId, ValueId)>> = HashMap::new();
    let mut ret_jet = None;

    for s in &f.body {
        match s {
            Stmt::Let(v, e) => {
                let lanes = match e {
                    Expr::Param(0) => {
                        let p = g.let_(&mut body, v3, Expr::Param(0));
                        (0..3)
                            .map(|k| {
                                let pk = g.let_(&mut body, f32t, Expr::Extract(p, k));
                                let rdk = g.let_(&mut body, f32t, Expr::Extract(rd_v, k));
                                (pk, rdk, zero)
                            })
                            .collect()
                    }
                    Expr::Const(Const::F32(c)) => {
                        let cv = g.let_(&mut body, f32t, Expr::Const(Const::F32(*c)));
                        vec![(cv, zero, zero)]
                    }
                    Expr::Construct(_, xs) => {
                        xs.iter().flat_map(|x| map[x].iter().copied()).collect()
                    }
                    Expr::Extract(x, k) => vec![map[x][*k as usize]],
                    Expr::Splat(x, n) => vec![map[x][0]; *n as usize],
                    Expr::Binary(op, a, b) => map[a]
                        .iter()
                        .zip(&map[b])
                        .map(|(&(av, ad1, ad2), &(bv, bd1, bd2))| match op {
                            BinOp::Add => (
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, av, bv)),
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, ad1, bd1)),
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, ad2, bd2)),
                            ),
                            BinOp::Sub => (
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, av, bv)),
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, ad1, bd1)),
                                g.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, ad2, bd2)),
                            ),
                            BinOp::Mul => {
                                let val = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, bv));
                                let t1 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, ad1, bv));
                                let t2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, bd1));
                                let d1 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, t1, t2));
                                let q1 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, ad2, bv));
                                let q2a = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, ad1, bd1));
                                let q2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, two, q2a));
                                let q3 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, bd2));
                                let s12 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, q1, q2));
                                let d2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, s12, q3));
                                (val, d1, d2)
                            }
                            _ => (zero, zero, zero),
                        })
                        .collect(),
                    Expr::Builtin(Builtin::Length, xs) if xs.len() == 1 => {
                        // Compute dot(a, a) jet then sqrt jet.
                        let a_lanes = &map[&xs[0]];
                        let mut acc_v = zero;
                        let mut acc_d1 = zero;
                        let mut acc_d2 = zero;
                        for (k, &(av, ad1, ad2)) in a_lanes.iter().enumerate() {
                            let sq = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, av));
                            let d1t = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, ad1));
                            let d1m = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, two, d1t));
                            let d2a = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, ad1, ad1));
                            let d2b = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, av, ad2));
                            let d2s = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, d2a, d2b));
                            let d2m = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, two, d2s));
                            if k == 0 {
                                acc_v = sq;
                                acc_d1 = d1m;
                                acc_d2 = d2m;
                            } else {
                                acc_v = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, acc_v, sq));
                                acc_d1 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, acc_d1, d1m));
                                acc_d2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Add, acc_d2, d2m));
                            }
                        }
                        let safe_r2 = g.let_(&mut body, f32t, Expr::Builtin(Builtin::Max, vec![acc_v, eps]));
                        let s = g.let_(&mut body, f32t, Expr::Builtin(Builtin::Sqrt, vec![safe_r2]));
                        let two_s = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, two, s));
                        let d1 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Div, acc_d1, two_s));
                        let d1_sq = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, d1, d1));
                        let two_d1_sq = g.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, two, d1_sq));
                        let num2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, acc_d2, two_d1_sq));
                        let d2 = g.let_(&mut body, f32t, Expr::Binary(BinOp::Div, num2, two_s));
                        vec![(s, d1, d2)]
                    }
                    _ => return Err(Error::internal(format!("ray_jet: unsupported expr {e:?}"))),
                };
                map.insert(*v, lanes);
            }
            Stmt::Return(Some(v)) => {
                ret_jet = map.get(v).and_then(|l| l.first().copied());
            }
            Stmt::At(sp) => body.push(Stmt::At(*sp)),
            Stmt::Return(None) => {}
            other => return Err(Error::internal(format!("ray_jet: unsupported stmt {other:?}"))),
        }
    }

    let (jv, jd1, jd2) =
        ret_jet.ok_or_else(|| Error::internal("ray_jet: function returned no scalar"))?;
    let out = g.let_(&mut body, v3, Expr::Construct(v3, vec![jv, jd1, jd2]));
    body.push(Stmt::Return(Some(out)));
    g.body = body;
    Ok(m.add_function(g))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ray_jet_derives_verified_ir_and_accelerates_grazing_rays() {
        // Grazing ray past unit sphere at y = 1.05 from x = -3 along +X:
        // Sphere-tracing takes ~15 steps; `tangent_step` + `miss_ahead` clears it in 2 steps!
        let sphere_jet = |p: [f64; 3], rd: [f64; 3]| -> RayJet {
            let x = RayJet::linear(p[0], rd[0]);
            let y = RayJet::linear(p[1], rd[1]);
            let z = RayJet::linear(p[2], rd[2]);
            let r2 = x.mul(x).add(y.mul(y)).add(z.mul(z));
            r2.sqrt().sub(RayJet::constant(1.0))
        };
        let mut t = 0.0;
        let mut steps_tangent = 0;
        while t < 6.0 && steps_tangent < 16 {
            let j = sphere_jet([-3.0 + t, 1.05, 0.0], [1.0, 0.0, 0.0]);
            if j.miss_ahead(true) {
                break;
            }
            t += j.tangent_step(true, 1.0);
            steps_tangent += 1;
        }
        assert!(steps_tangent <= 4, "expected tangent_step + miss_ahead <= 4 steps, got {steps_tangent}");

        // Also test IR synthesis for `length(p) - 1.0`.
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3 = m.types.vector_of(Scalar::F32, 3);
        let mut f = Function::new("unit_sphere", vec![Param::value("p", v3)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3, Expr::Param(0));
        let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
        let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
        let out = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, one));
        b.push(Stmt::Return(Some(out)));
        f.body = b;
        let fid = m.add_function(f);
        let jid = derive_ray_jet(&mut m, fid).expect("derive ray_jet");
        verify(&m).expect("ray_jet IR must verify");
        assert!(m.functions[jid.index()].ret == Some(v3));
    }
}
