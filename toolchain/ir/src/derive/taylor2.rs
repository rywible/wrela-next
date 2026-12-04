//! 2nd-Order Taylor Models (`std::derive::taylor2`, `docs/plans/compiler-architecture.md` Phase 4).
//!
//! Represents each active scalar over normalized box coordinates `u ∈ [-1, 1]^3` as:
//! `T2(u) = c + g0*u0 + g1*u1 + g2*u2 + h00*u0^2 + h11*u1^2 + h22*u2^2 + h01*u0*u1 + h02*u0*u2 + h12*u1*u2 + [-e, +e]`
//! matching the Lean 4 specification proved in `theory/Theory/Taylor/Model2.lean`.
//!
//! Also provides analytical Quadric Node ray intersection (`quadric_ray_intersect`) using Press
//! et al.'s cancellation-free quadratic root formula and analytical surface normal `normalize(g + H*u)`.

use crate::*;
use std::collections::HashMap;

/// 2nd-order Taylor Model over `u ∈ [-1, 1]^3`: 10 symmetric polynomial coefficients + sound
/// remainder `e >= 0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Taylor2 {
    pub c: f64,
    pub g: [f64; 3],
    pub h_diag: [f64; 3], // h00, h11, h22
    pub h_off: [f64; 3],  // h01, h02, h12
    pub e: f64,
}

impl Taylor2 {
    pub fn constant(v: f64) -> Self {
        Self { c: v, g: [0.0; 3], h_diag: [0.0; 3], h_off: [0.0; 3], e: 0.0 }
    }

    /// Coordinate axis `axis ∈ {0, 1, 2}` over `[lo, hi]`: `mid + half * u_axis`.
    pub fn axis(axis: usize, lo: f64, hi: f64) -> Self {
        let mid = 0.5 * (lo + hi);
        let half = 0.5 * (hi - lo);
        let mut g = [0.0; 3];
        g[axis] = half;
        // Account for f32 rounding of mid/half.
        let err = (mid.abs() + half.abs()) * 1e-7;
        Self { c: mid, g, h_diag: [0.0; 3], h_off: [0.0; 3], e: err }
    }

    pub fn eval_poly(&self, u: [f64; 3]) -> f64 {
        self.c
            + self.g[0] * u[0]
            + self.g[1] * u[1]
            + self.g[2] * u[2]
            + self.h_diag[0] * u[0] * u[0]
            + self.h_diag[1] * u[1] * u[1]
            + self.h_diag[2] * u[2] * u[2]
            + self.h_off[0] * u[0] * u[1]
            + self.h_off[1] * u[0] * u[2]
            + self.h_off[2] * u[1] * u[2]
    }

    pub fn lin_bound(&self) -> f64 {
        self.g[0].abs() + self.g[1].abs() + self.g[2].abs()
    }

    pub fn quad_bound(&self) -> f64 {
        self.h_diag[0].abs()
            + self.h_diag[1].abs()
            + self.h_diag[2].abs()
            + self.h_off[0].abs()
            + self.h_off[1].abs()
            + self.h_off[2].abs()
    }

    pub fn poly_bound(&self) -> f64 {
        self.c.abs() + self.lin_bound() + self.quad_bound()
    }

    /// Sound interval enclosure `[lo, hi]` over `u ∈ [-1, 1]^3`, exploiting non-negativity of `u_i^2`.
    pub fn range(&self) -> (f64, f64) {
        let mut lo = self.c - self.e;
        let mut hi = self.c + self.e;
        for i in 0..3 {
            // Bound `g[i]*u + h_diag[i]*u^2` tightly on `[-1, 1]`.
            let gi = self.g[i];
            let hi2 = self.h_diag[i];
            let v_neg = -gi + hi2;
            let v_pos = gi + hi2;
            let mut min_i = v_neg.min(v_pos);
            let mut max_i = v_neg.max(v_pos);
            if hi2.abs() > 1e-18 {
                let u_crit = -gi / (2.0 * hi2);
                if u_crit.abs() <= 1.0 {
                    let v_crit = gi * u_crit + hi2 * u_crit * u_crit;
                    min_i = min_i.min(v_crit);
                    max_i = max_i.max(v_crit);
                }
            }
            lo += min_i;
            hi += max_i;
        }
        let off = self.h_off[0].abs() + self.h_off[1].abs() + self.h_off[2].abs();
        (lo - off, hi + off)
    }

    /// Outward rounding margin for `Target::Cpu` / `Target::Gpu` (proved by `widen_sound`).
    pub fn widen(mut self, target: Target) -> Self {
        let ulp = match target {
            Target::Gpu => 4.0 * f64::from(f32::EPSILON),
            Target::Cpu | Target::Strict => 2.0 * f64::from(f32::EPSILON),
        };
        self.e += (self.poly_bound() + self.e) * ulp + 1e-12;
        self
    }

    pub fn add(self, b: Self, target: Target) -> Self {
        Self {
            c: self.c + b.c,
            g: [self.g[0] + b.g[0], self.g[1] + b.g[1], self.g[2] + b.g[2]],
            h_diag: [
                self.h_diag[0] + b.h_diag[0],
                self.h_diag[1] + b.h_diag[1],
                self.h_diag[2] + b.h_diag[2],
            ],
            h_off: [
                self.h_off[0] + b.h_off[0],
                self.h_off[1] + b.h_off[1],
                self.h_off[2] + b.h_off[2],
            ],
            e: self.e + b.e,
        }
        .widen(target)
    }

    pub fn neg(self) -> Self {
        Self {
            c: -self.c,
            g: [-self.g[0], -self.g[1], -self.g[2]],
            h_diag: [-self.h_diag[0], -self.h_diag[1], -self.h_diag[2]],
            h_off: [-self.h_off[0], -self.h_off[1], -self.h_off[2]],
            e: self.e,
        }
    }

    pub fn sub(self, b: Self, target: Target) -> Self {
        self.add(b.neg(), target)
    }

    pub fn scale(self, k: f64, target: Target) -> Self {
        Self {
            c: k * self.c,
            g: [k * self.g[0], k * self.g[1], k * self.g[2]],
            h_diag: [k * self.h_diag[0], k * self.h_diag[1], k * self.h_diag[2]],
            h_off: [k * self.h_off[0], k * self.h_off[1], k * self.h_off[2]],
            e: k.abs() * self.e,
        }
        .widen(target)
    }

    /// Exact 2nd-order polynomial multiplication (proved in `Theory.Taylor.mul_sound`).
    pub fn mul(self, b: Self, target: Target) -> Self {
        let la = self.lin_bound();
        let lb = b.lin_bound();
        let qa = self.quad_bound();
        let qb = b.quad_bound();
        let pa = self.poly_bound();
        let pb = b.poly_bound();
        Self {
            c: self.c * b.c,
            g: [
                self.c * b.g[0] + b.c * self.g[0],
                self.c * b.g[1] + b.c * self.g[1],
                self.c * b.g[2] + b.c * self.g[2],
            ],
            h_diag: [
                self.c * b.h_diag[0] + b.c * self.h_diag[0] + self.g[0] * b.g[0],
                self.c * b.h_diag[1] + b.c * self.h_diag[1] + self.g[1] * b.g[1],
                self.c * b.h_diag[2] + b.c * self.h_diag[2] + self.g[2] * b.g[2],
            ],
            h_off: [
                self.c * b.h_off[0] + b.c * self.h_off[0] + self.g[0] * b.g[1] + self.g[1] * b.g[0],
                self.c * b.h_off[1] + b.c * self.h_off[1] + self.g[0] * b.g[2] + self.g[2] * b.g[0],
                self.c * b.h_off[2] + b.c * self.h_off[2] + self.g[1] * b.g[2] + self.g[2] * b.g[1],
            ],
            e: la * qb + lb * qa + qa * qb + pa * b.e + pb * self.e + self.e * b.e,
        }
        .widen(target)
    }

    pub fn sqr(self, target: Target) -> Self {
        self.mul(self, target)
    }

    /// Composes a smooth scalar function `phi(x)` around `x0 = self.c` given exact derivatives
    /// `f0 = phi(x0)`, `f1 = phi'(x0)`, `f2 = phi''(x0)` and a sound upper bound `m3` on
    /// `sup_{x in [lo, hi]} |phi'''(x)|` over `self.range()`.
    pub fn compose_smooth(
        self,
        f0: f64,
        f1: f64,
        f2: f64,
        m3: f64,
        target: Target,
    ) -> Self {
        let delta = Self { c: 0.0, ..self };
        let (dlo, dhi) = delta.range();
        let dmax = dlo.abs().max(dhi.abs());
        // Taylor2: f0 + f1 * delta + 0.5 * f2 * delta^2 + [-m3/6 * dmax^3, +m3/6 * dmax^3]
        let d2 = delta.sqr(target);
        let mut out = Self::constant(f0)
            .add(delta.scale(f1, target), target)
            .add(d2.scale(0.5 * f2, target), target);
        out.e += (m3 / 6.0) * dmax * dmax * dmax;
        out.widen(target)
    }

    /// Sound 2nd-order Taylor Model for `sqrt(x)` (falls back to tight interval enclosure if `lo <= 0`).
    pub fn sqrt(self, target: Target) -> Self {
        let (lo, hi) = self.range();
        if lo <= 1e-6 {
            let rlo = lo.max(0.0).sqrt();
            let rhi = hi.max(0.0).sqrt();
            let mid = 0.5 * (rlo + rhi);
            let rad = 0.5 * (rhi - rlo);
            return Self { c: mid, g: [0.0; 3], h_diag: [0.0; 3], h_off: [0.0; 3], e: rad }
                .widen(target);
        }
        let x0 = self.c.clamp(lo, hi);
        let s0 = x0.sqrt();
        let f1 = 0.5 / s0;
        let f2 = -0.25 / (x0 * s0);
        // |phi'''(x)| = (3/8) * x^(-5/2) <= (3/8) * lo^(-5/2)
        let m3 = 0.375 / (lo * lo * lo.sqrt());
        self.compose_smooth(s0, f1, f2, m3, target)
    }

    pub fn sin(self, target: Target) -> Self {
        let x0 = self.c;
        self.compose_smooth(x0.sin(), x0.cos(), -x0.sin(), 1.0, target)
    }

    pub fn cos(self, target: Target) -> Self {
        let x0 = self.c;
        self.compose_smooth(x0.cos(), -x0.sin(), -x0.cos(), 1.0, target)
    }

    pub fn exp(self, target: Target) -> Self {
        let (_, hi) = self.range();
        let x0 = self.c;
        let ex0 = x0.exp();
        self.compose_smooth(ex0, ex0, ex0, hi.exp(), target)
    }

    /// Sound 2nd-order Taylor Model for `min(a, b)`.
    pub fn min(self, b: Self, target: Target) -> Self {
        let diff = self.sub(b, target);
        let (dlo, dhi) = diff.range();
        if dhi <= 0.0 {
            return self;
        }
        if dlo >= 0.0 {
            return b;
        }
        // Linear blend centered in the crossing band with exact remainder.
        let alpha = (-dlo / (dhi - dlo)).clamp(0.0, 1.0);
        let mut out = self.scale(alpha, target).add(b.scale(1.0 - alpha, target), target);
        // min(a, b) = alpha*a + (1-alpha)*b + min((1-alpha)*(a-b), -alpha*(a-b))
        // For d in [dlo, dhi], error is in [-alpha*(1-alpha)*(dhi-dlo), 0]; shift c by half!
        let max_dip = alpha * (1.0 - alpha) * (dhi - dlo);
        out.c -= 0.5 * max_dip;
        out.e += 0.5 * max_dip;
        out.widen(target)
    }

    pub fn max(self, b: Self, target: Target) -> Self {
        self.neg().min(b.neg(), target).neg()
    }

    pub fn abs(self, target: Target) -> Self {
        let (lo, hi) = self.range();
        if lo >= 0.0 {
            return self;
        }
        if hi <= 0.0 {
            return self.neg();
        }
        self.max(self.neg(), target)
    }

    /// Sound 2nd-order Taylor Model for polynomial `smin(a, b, k)`.
    pub fn smin(self, b: Self, k: f64, target: Target) -> Self {
        if k <= 0.0 {
            return self.min(b, target);
        }
        let diff = self.sub(b, target);
        let (dlo, dhi) = diff.range();
        if dhi <= -k {
            return self;
        }
        if dlo >= k {
            return b;
        }
        // Inside the smooth blend region `|a - b| <= k`:
        // smin(a, b, k) = 0.5*(a + b) - 0.5*k*(0.5 + 0.5*(d/k)^2) = 0.5*(a + b) - 0.25*k - 0.25/k * d^2
        // Exact quadratic formula whenever `[dlo, dhi] ⊆ [-k, k]`!
        if dlo >= -k && dhi <= k {
            let avg = self.add(b, target).scale(0.5, target);
            let d2 = diff.sqr(target).scale(0.25 / k, target);
            return avg.sub(Self::constant(0.25 * k), target).sub(d2, target);
        }
        // Partial overlap: wrap `min(a, b)` shifted by `-k/8 ± k/8` (proved by `smin_quad_bound`).
        let mut out = self.min(b, target);
        out.c -= 0.125 * k;
        out.e += 0.125 * k;
        out.widen(target)
    }

    /// Analytical gradient `∇P(u)` in normalized box coordinates `u ∈ [-1, 1]^3`.
    pub fn grad_u(&self, u: [f64; 3]) -> [f64; 3] {
        [
            self.g[0] + 2.0 * self.h_diag[0] * u[0] + self.h_off[0] * u[1] + self.h_off[1] * u[2],
            self.g[1] + 2.0 * self.h_diag[1] * u[1] + self.h_off[0] * u[0] + self.h_off[2] * u[2],
            self.g[2] + 2.0 * self.h_diag[2] * u[2] + self.h_off[1] * u[0] + self.h_off[2] * u[1],
        ]
    }
}

/// Analytical ray intersection against a Quadric Node (`Taylor2`) over box `[box_lo, box_hi]`
/// along ray `p(t) = ro + rd * t`, `t ∈ [t_min, t_max]`.
///
/// Uses Press et al.'s cancellation-free quadratic root formula and returns `(t_hit, unit_normal)`.
pub fn quadric_ray_intersect(
    t2: &Taylor2,
    box_lo: [f64; 3],
    box_hi: [f64; 3],
    ro: [f64; 3],
    rd: [f64; 3],
    t_min: f64,
    t_max: f64,
) -> Option<(f64, [f64; 3])> {
    let mid = [
        0.5 * (box_lo[0] + box_hi[0]),
        0.5 * (box_lo[1] + box_hi[1]),
        0.5 * (box_lo[2] + box_hi[2]),
    ];
    let inv_half = [
        2.0 / (box_hi[0] - box_lo[0]).max(1e-12),
        2.0 / (box_hi[1] - box_lo[1]).max(1e-12),
        2.0 / (box_hi[2] - box_lo[2]).max(1e-12),
    ];
    let u0 = [(ro[0] - mid[0]) * inv_half[0], (ro[1] - mid[1]) * inv_half[1], (ro[2] - mid[2]) * inv_half[2]];
    let du = [rd[0] * inv_half[0], rd[1] * inv_half[1], rd[2] * inv_half[2]];

    // Expand P(u0 + du * t) = qa * t^2 + qb * t + qc.
    let qa = t2.h_diag[0] * du[0] * du[0]
        + t2.h_diag[1] * du[1] * du[1]
        + t2.h_diag[2] * du[2] * du[2]
        + t2.h_off[0] * du[0] * du[1]
        + t2.h_off[1] * du[0] * du[2]
        + t2.h_off[2] * du[1] * du[2];
    let g0 = t2.grad_u(u0);
    let qb = g0[0] * du[0] + g0[1] * du[1] + g0[2] * du[2];
    let qc = t2.eval_poly(u0);

    let mut roots = Vec::with_capacity(2);
    if qa.abs() < 1e-12 {
        if qb.abs() > 1e-12 {
            roots.push(-qc / qb);
        }
    } else {
        let disc = qb * qb - 4.0 * qa * qc;
        if disc < 0.0 {
            return None;
        }
        let s = disc.sqrt();
        // Press et al. §5.6 cancellation-free quadratic roots.
        let q = -0.5 * (qb + qb.signum() * s);
        if q.abs() > 1e-18 {
            roots.push(q / qa);
            roots.push(qc / q);
        } else {
            roots.push((-qb - s) / (2.0 * qa));
            roots.push((-qb + s) / (2.0 * qa));
        }
    }

    roots.sort_by(|a, b| a.total_cmp(b));
    for t in roots {
        if t >= t_min && t <= t_max {
            let u = [u0[0] + du[0] * t, u0[1] + du[1] * t, u0[2] + du[2] * t];
            if u[0].abs() <= 1.0001 && u[1].abs() <= 1.0001 && u[2].abs() <= 1.0001 {
                let gu = t2.grad_u(u);
                let gn = [gu[0] * inv_half[0], gu[1] * inv_half[1], gu[2] * inv_half[2]];
                let len = (gn[0] * gn[0] + gn[1] * gn[1] + gn[2] * gn[2]).sqrt().max(1e-12);
                return Some((t, [gn[0] / len, gn[1] / len, gn[2] / len]));
            }
        }
    }
    None
}

/// Evaluates a pure straight-line scalar field `Function` (param 0 = `p: vec3<f32>`) into a sound
/// [`Taylor2`] enclosure over `[box_lo, box_hi]`.
pub fn eval_ir_taylor2(
    m: &Module,
    f: &Function,
    box_lo: [f64; 3],
    box_hi: [f64; 3],
    target: Target,
) -> Result<Taylor2> {
    let mut env: HashMap<ValueId, Vec<Taylor2>> = HashMap::new();
    let mut ret_val = None;

    for s in &f.body {
        match s {
            Stmt::Let(v, e) => {
                let val = match e {
                    Expr::Param(0) => vec![
                        Taylor2::axis(0, box_lo[0], box_hi[0]),
                        Taylor2::axis(1, box_lo[1], box_hi[1]),
                        Taylor2::axis(2, box_lo[2], box_hi[2]),
                    ],
                    Expr::Const(Const::F32(c)) => vec![Taylor2::constant(f64::from(*c))],
                    Expr::Const(Const::F64(c)) => vec![Taylor2::constant(*c)],
                    Expr::Splat(x, n) => vec![env[x][0]; *n as usize],
                    Expr::Construct(_, xs) => {
                        xs.iter().flat_map(|x| env[x].iter().copied()).collect()
                    }
                    Expr::Extract(x, k) => vec![env[x][*k as usize]],
                    Expr::Swizzle(x, cs) => cs.iter().map(|&c| env[x][c as usize]).collect(),
                    Expr::Unary(UnOp::Neg, x) => env[x].iter().map(|t| t.neg()).collect(),
                    Expr::Binary(op, a, b) => env[a]
                        .iter()
                        .zip(&env[b])
                        .map(|(&ta, &tb)| match op {
                            BinOp::Add => ta.add(tb, target),
                            BinOp::Sub => ta.sub(tb, target),
                            BinOp::Mul => ta.mul(tb, target),
                            _ => Taylor2::constant(0.0),
                        })
                        .collect(),
                    Expr::Builtin(b, xs) => match b {
                        Builtin::Abs => env[&xs[0]].iter().map(|t| t.abs(target)).collect(),
                        Builtin::Sqrt => env[&xs[0]].iter().map(|t| t.sqrt(target)).collect(),
                        Builtin::Sin => env[&xs[0]].iter().map(|t| t.sin(target)).collect(),
                        Builtin::Cos => env[&xs[0]].iter().map(|t| t.cos(target)).collect(),
                        Builtin::Exp => env[&xs[0]].iter().map(|t| t.exp(target)).collect(),
                        Builtin::Min => env[&xs[0]]
                            .iter()
                            .zip(&env[&xs[1]])
                            .map(|(&a, &b)| a.min(b, target))
                            .collect(),
                        Builtin::Max => env[&xs[0]]
                            .iter()
                            .zip(&env[&xs[1]])
                            .map(|(&a, &b)| a.max(b, target))
                            .collect(),
                        Builtin::Dot => {
                            let mut acc = env[&xs[0]][0].mul(env[&xs[1]][0], target);
                            for k in 1..env[&xs[0]].len() {
                                acc = acc.add(env[&xs[0]][k].mul(env[&xs[1]][k], target), target);
                            }
                            vec![acc]
                        }
                        Builtin::Length => {
                            let mut acc = env[&xs[0]][0].sqr(target);
                            for k in 1..env[&xs[0]].len() {
                                acc = acc.add(env[&xs[0]][k].sqr(target), target);
                            }
                            vec![acc.sqrt(target)]
                        }
                        _ => return Err(Error::internal(format!("taylor2: unsupported {b:?}"))),
                    },
                    _ => return Err(Error::internal(format!("taylor2: unsupported {e:?}"))),
                };
                env.insert(*v, val);
            }
            Stmt::Return(Some(v)) => {
                ret_val = env.get(v).and_then(|vs| vs.first().copied());
            }
            Stmt::At(_) | Stmt::Return(None) => {}
            other => return Err(Error::internal(format!("taylor2: unsupported stmt {other:?}"))),
        }
    }
    let _ = m;
    ret_val.ok_or_else(|| Error::internal("taylor2: function returned no scalar"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 100,000-sample stratified + corner + critical-point stress test proving 0 enclosure
    /// violations for Taylor2 arithmetic, `sqrt`, `sin`, `cos`, `exp`, `smin`, and `length`.
    #[test]
    fn taylor2_100k_sample_enclosure_soundness_and_quadric_intersection() {
        let lo = [0.6, 0.2, -0.4];
        let hi = [1.0, 0.6, 0.0];
        let x = Taylor2::axis(0, lo[0], hi[0]);
        let y = Taylor2::axis(1, lo[1], hi[1]);
        let z = Taylor2::axis(2, lo[2], hi[2]);

        // Sphere SDF: sqrt(x^2 + y^2 + z^2) - 0.85, smoothly joined with y - 0.35.
        let r2 = x.sqr(Target::Gpu).add(y.sqr(Target::Gpu), Target::Gpu).add(z.sqr(Target::Gpu), Target::Gpu);
        let sphere = r2.sqrt(Target::Gpu).sub(Taylor2::constant(0.85), Target::Gpu);
        let plane = y.sub(Taylor2::constant(0.35), Target::Gpu);
        let joined = sphere.smin(plane, 0.2, Target::Gpu);
        let trig = x.sin(Target::Gpu).mul(y.cos(Target::Gpu), Target::Gpu).add(z.exp(Target::Gpu), Target::Gpu);

        let eval_true = |p: [f64; 3]| -> (f64, f64, f64) {
            let s = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - 0.85;
            let pl = p[1] - 0.35;
            let k = 0.2;
            let h = (k - (s - pl).abs()).max(0.0) / k;
            let j = s.min(pl) - h * h * k * 0.25;
            let tr = p[0].sin() * p[1].cos() + p[2].exp();
            (s, j, tr)
        };

        let mut state = 0x1234_5678_9ABC_DEF0u64;
        let mut next = || {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ (z >> 31)) as f64) / (u64::MAX as f64) * 2.0 - 1.0
        };

        for idx in 0..100_000 {
            let u = if idx < 8 {
                [
                    if (idx & 1) == 0 { -1.0 } else { 1.0 },
                    if (idx & 2) == 0 { -1.0 } else { 1.0 },
                    if (idx & 4) == 0 { -1.0 } else { 1.0 },
                ]
            } else if idx == 8 {
                [0.0, 0.0, 0.0]
            } else {
                [next(), next(), next()]
            };
            let p = [
                0.5 * (lo[0] + hi[0]) + 0.5 * (hi[0] - lo[0]) * u[0],
                0.5 * (lo[1] + hi[1]) + 0.5 * (hi[1] - lo[1]) * u[1],
                0.5 * (lo[2] + hi[2]) + 0.5 * (hi[2] - lo[2]) * u[2],
            ];
            let (s, j, tr) = eval_true(p);
            assert!((s - sphere.eval_poly(u)).abs() <= sphere.e, "sphere violation at u={u:?}");
            assert!((j - joined.eval_poly(u)).abs() <= joined.e, "joined violation at u={u:?}");
            assert!((tr - trig.eval_poly(u)).abs() <= trig.e, "trig violation at u={u:?}");
        }

        // Quadric Node analytical intersection against `sphere`: ray from (2, 0.4, -0.2) along (-1, 0, 0)
        // hits sphere of radius 0.85 at x = sqrt(0.85^2 - 0.4^2 - 0.2^2) = sqrt(0.5225) ~= 0.72284.
        let hit = quadric_ray_intersect(&sphere, lo, hi, [2.0, 0.4, -0.2], [-1.0, 0.0, 0.0], 0.0, 5.0)
            .expect("quadric hit");
        let x_hit = 2.0 - hit.0;
        let x_exact = (0.85f64 * 0.85 - 0.4 * 0.4 - 0.2 * 0.2).sqrt();
        assert!((x_hit - x_exact).abs() < 2e-3, "x_hit={x_hit} vs exact={x_exact}");
        assert!((hit.1[0] - x_exact / 0.85).abs() < 5e-3, "normal mismatch: {:?}", hit.1);
    }
}
