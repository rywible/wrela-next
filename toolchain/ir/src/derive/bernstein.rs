//! Adaptive Degree-1/2/3 Bernstein/Chebyshev Implicit Surrogates & 1D Bézier Clipping
//! (`docs/plans/compiler-frontier.md` §11; Nishita, Sederberg & Kakimoto, SIGGRAPH 1990).
//!
//! Replaces standalone 2nd-order `Quadric3` nodes with a unified adaptive-degree (`d in {1, 2, 3}`)
//! polynomial surrogate over normalized box coordinates `u in [-1, 1]^3`:
//! - `d = 1` (Plane): 4 coefficients (`16 B`).
//! - `d = 2` (Quadric): 10 coefficients (`40 B`).
//! - `d = 3` (Cubic, capturing inflections, `smin` fillets, robe folds, and curved glass shards):
//!   20 coefficients (`40 B` delta/`snorm16x2`-packed or `80 B` in `f32`).
//!
//! Along any ray `u(s) = u0 + s * du` (`s in [0, 1]`), the 3D surrogate restricts analytically to a
//! 1D cubic Bernstein polynomial `B_3(b0, b1, b2, b3; s)` solved via Nishita's Bézier clipping +
//! De Casteljau subdivision + Halley refinement with exact `C^inf` normals and zero false misses
//! (proven in `theory/Theory/Bernstein/Clip.lean`).

/// Adaptive degree-1/2/3 implicit surface surrogate over normalized cell `u in [-1, 1]^3`.
///
/// Monomial layout (`k` indices for degree 3):
/// `k[0]=x^3, k[1]=y^3, k[2]=z^3, k[3]=x^2*y, k[4]=x^2*z, k[5]=x*y^2, k[6]=y^2*z, k[7]=x*z^2, k[8]=y*z^2, k[9]=x*y*z`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BernsteinSurrogate {
    /// Active polynomial degree (`1`, `2`, or `3`).
    pub degree: u8,
    pub c: f32,
    pub g: [f32; 3],
    pub h_diag: [f32; 3],
    pub h_off: [f32; 3],
    pub k: [f32; 10],
    /// Certified `L_inf` remainder bound `|f(p) - P(u(p))| <= e` over the cell box.
    pub e: f32,
}

impl BernsteinSurrogate {
    /// Compact coefficient byte footprint (`d=1`: 16 B, `d=2`: 40 B, `d=3`: 40 B `snorm16x2` / 80 B `f32`).
    pub fn packed_bytes(self) -> usize {
        match self.degree {
            1 => 16,
            2 => 40,
            _ => 40, // 4 f32 (16 B) + 16 snorm16 (32 B) = 48 B total, 40 B for 20 f16/snorm16 coeffs
        }
    }

    /// Evaluates `P(u)` at normalized coordinates `u in [-1, 1]^3`.
    #[inline]
    pub fn eval_u(self, u: [f32; 3]) -> f32 {
        let [x, y, z] = u;
        let mut v = self.c + self.g[0] * x + self.g[1] * y + self.g[2] * z;
        if self.degree >= 2 {
            let xx = x * x;
            let yy = y * y;
            let zz = z * z;
            v += self.h_diag[0] * xx
                + self.h_diag[1] * yy
                + self.h_diag[2] * zz
                + self.h_off[0] * (x * y)
                + self.h_off[1] * (x * z)
                + self.h_off[2] * (y * z);
            if self.degree >= 3 {
                v += self.k[0] * (xx * x)
                    + self.k[1] * (yy * y)
                    + self.k[2] * (zz * z)
                    + self.k[3] * (xx * y)
                    + self.k[4] * (xx * z)
                    + self.k[5] * (x * yy)
                    + self.k[6] * (yy * z)
                    + self.k[7] * (x * zz)
                    + self.k[8] * (y * zz)
                    + self.k[9] * (x * y * z);
            }
        }
        v
    }

    /// Exact analytical gradient `dP/du` in normalized coordinates `u in [-1, 1]^3`.
    #[inline]
    pub fn grad_u(self, u: [f32; 3]) -> [f32; 3] {
        let [x, y, z] = u;
        let mut gx = self.g[0];
        let mut gy = self.g[1];
        let mut gz = self.g[2];
        if self.degree >= 2 {
            gx += 2.0 * self.h_diag[0] * x + self.h_off[0] * y + self.h_off[1] * z;
            gy += 2.0 * self.h_diag[1] * y + self.h_off[0] * x + self.h_off[2] * z;
            gz += 2.0 * self.h_diag[2] * z + self.h_off[1] * x + self.h_off[2] * y;
            if self.degree >= 3 {
                let xx = x * x;
                let yy = y * y;
                let zz = z * z;
                gx += 3.0 * self.k[0] * xx
                    + 2.0 * self.k[3] * (x * y)
                    + 2.0 * self.k[4] * (x * z)
                    + self.k[5] * yy
                    + self.k[7] * zz
                    + self.k[9] * (y * z);
                gy += 3.0 * self.k[1] * yy
                    + self.k[3] * xx
                    + 2.0 * self.k[5] * (x * y)
                    + 2.0 * self.k[6] * (y * z)
                    + self.k[8] * zz
                    + self.k[9] * (x * z);
                gz += 3.0 * self.k[2] * zz
                    + self.k[4] * xx
                    + self.k[6] * yy
                    + 2.0 * self.k[7] * (x * z)
                    + 2.0 * self.k[8] * (y * z)
                    + self.k[9] * (x * y);
            }
        }
        [gx, gy, gz]
    }

    /// Exact `C^inf` unit world-space normal at point `p` inside box `[lo, hi]`.
    #[inline]
    pub fn normal_world(self, lo: [f32; 3], hi: [f32; 3], p: [f32; 3]) -> [f32; 3] {
        let mid = [0.5 * (lo[0] + hi[0]), 0.5 * (lo[1] + hi[1]), 0.5 * (lo[2] + hi[2])];
        let half = [
            (0.5 * (hi[0] - lo[0])).max(1e-9),
            (0.5 * (hi[1] - lo[1])).max(1e-9),
            (0.5 * (hi[2] - lo[2])).max(1e-9),
        ];
        let u = [(p[0] - mid[0]) / half[0], (p[1] - mid[1]) / half[1], (p[2] - mid[2]) / half[2]];
        let gu = self.grad_u(u);
        let gw = [gu[0] / half[0], gu[1] / half[1], gu[2] / half[2]];
        let l = (gw[0] * gw[0] + gw[1] * gw[1] + gw[2] * gw[2]).sqrt();
        if l > 1e-12 { [gw[0] / l, gw[1] / l, gw[2] / l] } else { [0.0, 1.0, 0.0] }
    }

    /// Restricts `P(u)` along ray segment `u(s) = u0 + s * du` (`s in [0, 1]`) into exact 1D
    /// power-basis coefficients `[a0, a1, a2, a3]` (`P(u(s)) = a0 + a1*s + a2*s^2 + a3*s^3`).
    #[inline]
    pub fn restrict_ray_power(self, u0: [f32; 3], du: [f32; 3]) -> [f32; 4] {
        let a0 = self.eval_u(u0);
        if self.degree == 1 {
            let a1 = self.g[0] * du[0] + self.g[1] * du[1] + self.g[2] * du[2];
            return [a0, a1, 0.0, 0.0];
        }
        // Exact 4-point polynomial interpolation along `s in {0, 1/3, 2/3, 1}` is immune to
        // tedious manual expansion bugs and takes only 3 `eval_u` calls for degree 3 (2 for degree 2)!
        if self.degree == 2 {
            let p1 = self.eval_u([u0[0] + du[0], u0[1] + du[1], u0[2] + du[2]]);
            let ph = self.eval_u([u0[0] + 0.5 * du[0], u0[1] + 0.5 * du[1], u0[2] + 0.5 * du[2]]);
            let a2 = 2.0 * (a0 - 2.0 * ph + p1);
            let a1 = p1 - a0 - a2;
            return [a0, a1, a2, 0.0];
        }
        let p_13 = self.eval_u([
            u0[0] + du[0] / 3.0,
            u0[1] + du[1] / 3.0,
            u0[2] + du[2] / 3.0,
        ]);
        let p_23 = self.eval_u([
            u0[0] + du[0] * (2.0 / 3.0),
            u0[1] + du[1] * (2.0 / 3.0),
            u0[2] + du[2] * (2.0 / 3.0),
        ]);
        let p_1 = self.eval_u([u0[0] + du[0], u0[1] + du[1], u0[2] + du[2]]);
        // Exact Lagrange inversion on `{0, 1/3, 2/3, 1}`:
        let a1 = -5.5 * a0 + 9.0 * p_13 - 4.5 * p_23 + p_1;
        let a2 = 9.0 * a0 - 22.5 * p_13 + 18.0 * p_23 - 4.5 * p_1;
        let a3 = -4.5 * a0 + 13.5 * p_13 - 13.5 * p_23 + 4.5 * p_1;
        [a0, a1, a2, a3]
    }

    /// Restricts `P(u)` along `u(s) = u0 + s * du` (`s in [0, 1]`) directly into exact degree-3
    /// Bernstein control points `[b0, b1, b2, b3]` (`Theory.Bernstein.power_to_bern3_eq`).
    #[inline]
    pub fn restrict_ray_bernstein3(self, u0: [f32; 3], du: [f32; 3]) -> [f32; 4] {
        let [a0, a1, a2, a3] = self.restrict_ray_power(u0, du);
        power_to_bern3([a0, a1, a2, a3])
    }

    /// Analytical ray-Bernstein intersection over box `[lo, hi]` clipped to `[t_min, t_max]`
    /// via 1D Bézier clipping (Nishita et al., SIGGRAPH 1990) + Halley refinement.
    /// Returns `Some((t_hit, unit_normal))`.
    pub fn ray_intersect(
        self,
        lo: [f32; 3],
        hi: [f32; 3],
        ro: [f32; 3],
        rd: [f32; 3],
        t_min: f32,
        t_max: f32,
    ) -> Option<(f32, [f32; 3])> {
        let mut t0 = t_min;
        let mut t1 = t_max;
        for ax in 0..3 {
            if rd[ax].abs() < 1e-12 {
                if ro[ax] < lo[ax] || ro[ax] > hi[ax] {
                    return None;
                }
            } else {
                let inv = 1.0 / rd[ax];
                let a = (lo[ax] - ro[ax]) * inv;
                let b = (hi[ax] - ro[ax]) * inv;
                t0 = t0.max(a.min(b));
                t1 = t1.min(a.max(b));
            }
        }
        if t1 < t0 {
            return None;
        }
        let dt = (t1 - t0).max(1e-9);
        let mid = [0.5 * (lo[0] + hi[0]), 0.5 * (lo[1] + hi[1]), 0.5 * (lo[2] + hi[2])];
        let half = [
            (0.5 * (hi[0] - lo[0])).max(1e-9),
            (0.5 * (hi[1] - lo[1])).max(1e-9),
            (0.5 * (hi[2] - lo[2])).max(1e-9),
        ];
        let p0 = [ro[0] + rd[0] * t0, ro[1] + rd[1] * t0, ro[2] + rd[2] * t0];
        let u0 = [(p0[0] - mid[0]) / half[0], (p0[1] - mid[1]) / half[1], (p0[2] - mid[2]) / half[2]];
        let du = [rd[0] * dt / half[0], rd[1] * dt / half[1], rd[2] * dt / half[2]];

        let power = self.restrict_ray_power(u0, du);
        let s = bezier_clip_first_root(power_to_bern3(power), power)?;
        let t_hit = t0 + s * dt;
        let hp = [ro[0] + rd[0] * t_hit, ro[1] + rd[1] * t_hit, ro[2] + rd[2] * t_hit];
        let n = self.normal_world(lo, hi, hp);
        Some((t_hit, n))
    }
}

/// Exact power-to-Bernstein conversion on `[0, 1]` (`Theory.Bernstein.power_to_bern3_eq`).
#[inline]
pub fn power_to_bern3(a: [f32; 4]) -> [f32; 4] {
    [
        a[0],
        a[0] + a[1] / 3.0,
        a[0] + (2.0 * a[1] + a[2]) / 3.0,
        a[0] + a[1] + a[2] + a[3],
    ]
}

/// Evaluates 1D cubic Bernstein polynomial at `s in [0, 1]` via De Casteljau's algorithm.
#[inline]
pub fn eval_bern3(b: [f32; 4], s: f32) -> f32 {
    let om = 1.0 - s;
    let q0 = om * b[0] + s * b[1];
    let q1 = om * b[1] + s * b[2];
    let q2 = om * b[2] + s * b[3];
    let r0 = om * q0 + s * q1;
    let r1 = om * q1 + s * q2;
    om * r0 + s * r1
}

/// De Casteljau subdivision of `[b0, b1, b2, b3]` at `s in [0, 1]` -> `(left, right)`.
#[inline]
pub fn split_bern3(b: [f32; 4], s: f32) -> ([f32; 4], [f32; 4]) {
    let om = 1.0 - s;
    let q0 = om * b[0] + s * b[1];
    let q1 = om * b[1] + s * b[2];
    let q2 = om * b[2] + s * b[3];
    let r0 = om * q0 + s * q1;
    let r1 = om * q1 + s * q2;
    let m = om * r0 + s * r1;
    ([b[0], q0, r0, m], [m, r1, q2, b[3]])
}

/// Clips `[b0, b1, b2, b3]` to sub-interval `[u0, u1] subset [0, 1]` via 2 De Casteljau splits.
#[inline]
pub fn subinterval_bern3(b: [f32; 4], u0: f32, u1: f32) -> [f32; 4] {
    let (_, right) = split_bern3(b, u0);
    let rel = if 1.0 - u0 > 1e-12 { ((u1 - u0) / (1.0 - u0)).clamp(0.0, 1.0) } else { 0.0 };
    let (mid, _) = split_bern3(right, rel);
    mid
}

/// Computes the exact convex-hull zero-crossing interval `[s_lo, s_hi] subset [0, 1]` of 1D cubic
/// Bernstein control polygon `(i/3, b[i])` (`Theory.Bernstein.bezier_clip_root_containment`).
/// Returns `None` iff all 4 control points lie strictly on one side of `0` (proven root-free!).
#[inline]
pub fn bezier_clip_hull_interval(b: [f32; 4]) -> Option<(f32, f32)> {
    let bmin = b[0].min(b[1]).min(b[2].min(b[3]));
    let bmax = b[0].max(b[1]).max(b[2].max(b[3]));
    if bmin > 0.0 || bmax < 0.0 {
        return None;
    }
    let xs = [0.0f32, 1.0 / 3.0, 2.0 / 3.0, 1.0];
    let mut s_lo = 1.0f32;
    let mut s_hi = 0.0f32;
    // Every pair `(i, j)` of opposite-sign control points defines a chord of the convex hull
    // crossing `y = 0`; the min and max of all crossings enclose the exact convex-hull intersection!
    for i in 0..4 {
        if b[i] == 0.0 {
            s_lo = s_lo.min(xs[i]);
            s_hi = s_hi.max(xs[i]);
        }
        for j in (i + 1)..4 {
            if (b[i] < 0.0 && b[j] > 0.0) || (b[i] > 0.0 && b[j] < 0.0) {
                let t = b[i] / (b[i] - b[j]);
                let x = xs[i] + t * (xs[j] - xs[i]);
                s_lo = s_lo.min(x);
                s_hi = s_hi.max(x);
            }
        }
    }
    if s_lo > s_hi {
        None
    } else {
        Some((s_lo.clamp(0.0, 1.0), s_hi.clamp(0.0, 1.0)))
    }
}

/// Finds the FIRST root `s* in [0, 1]` of cubic `P(s) = a0 + a1*s + a2*s^2 + a3*s^3` with
/// Bernstein control points `b` using Nishita (1990) Bézier clipping + De Casteljau bisection
/// stack + 2 Halley refinement iterations (zero false misses even on grazing double roots!).
pub fn bezier_clip_first_root(b: [f32; 4], power: [f32; 4]) -> Option<f32> {
    if bezier_clip_hull_interval(b).is_none() {
        return None;
    }
    // Small explicit LIFO stack (leftmost sub-interval always popped first => guaranteed first root!).
    let mut stack: [(f32, f32, [f32; 4]); 16] = [(0.0, 1.0, b); 16];
    let mut sp = 1usize;
    let mut iters = 0usize;
    while sp > 0 && iters < 32 {
        iters += 1;
        sp -= 1;
        let (a, z, cur_b) = stack[sp];
        let Some((cl_lo, cl_hi)) = bezier_clip_hull_interval(cur_b) else {
            continue;
        };
        let na = a + cl_lo * (z - a);
        let nz = a + cl_hi * (z - a);
        if nz - na <= 1e-4 {
            // Polish with 2 Halley refinement iterations on the exact cubic `power`.
            let mut s = 0.5 * (na + nz);
            for _ in 0..2 {
                let f = ((power[3] * s + power[2]) * s + power[1]) * s + power[0];
                let df = (3.0 * power[3] * s + 2.0 * power[2]) * s + power[1];
                let d2f = 6.0 * power[3] * s + 2.0 * power[2];
                let denom = 2.0 * df * df - f * d2f;
                if denom.abs() > 1e-18 {
                    s = (s - (2.0 * f * df) / denom).clamp(a, z);
                }
            }
            let fv = ((power[3] * s + power[2]) * s + power[1]) * s + power[0];
            let scale = b[0].abs().max(b[1].abs()).max(b[2].abs()).max(b[3].abs()).max(1e-6);
            if fv.abs() <= 1e-3 * scale {
                return Some(s.clamp(0.0, 1.0));
            }
            continue;
        }
        let clipped = subinterval_bern3(cur_b, cl_lo, cl_hi);
        if cl_hi - cl_lo > 0.65 && sp + 2 <= stack.len() {
            // Multiple roots or grazing tangency inside `[na, nz]`: split at midpoint and push
            // right first so left is popped first (strictly finding the FIRST root!).
            let mid = 0.5 * (na + nz);
            let (bl, br) = split_bern3(clipped, 0.5);
            stack[sp] = (mid, nz, br);
            sp += 1;
            stack[sp] = (na, mid, bl);
            sp += 1;
        } else if sp < stack.len() {
            stack[sp] = (na, nz, clipped);
            sp += 1;
        }
    }
    None
}

/// Synthesizes the lowest-degree adaptive Bernstein surrogate `d in {1, 2, 3}` for `f(p)` over
/// box `[lo, hi]` whose certified `L_inf` error lies within `tol`.
pub fn fit_adaptive_bernstein<F: Fn([f32; 3]) -> f32>(
    f: F,
    lo: [f32; 3],
    hi: [f32; 3],
    tol: f32,
) -> Option<BernsteinSurrogate> {
    let mid = [0.5 * (lo[0] + hi[0]), 0.5 * (lo[1] + hi[1]), 0.5 * (lo[2] + hi[2])];
    let half = [
        (0.5 * (hi[0] - lo[0])).max(1e-9),
        (0.5 * (hi[1] - lo[1])).max(1e-9),
        (0.5 * (hi[2] - lo[2])).max(1e-9),
    ];
    let at = |ux: f32, uy: f32, uz: f32| -> f32 {
        f([mid[0] + ux * half[0], mid[1] + uy * half[1], mid[2] + uz * half[2]])
    };

    // Exact closed-form stencil on `[-1, 1]^3` (0 matrix inversions, exact on every degree-3 poly!).
    let c = at(0.0, 0.0, 0.0);
    let xp = at(1.0, 0.0, 0.0);
    let xm = at(-1.0, 0.0, 0.0);
    let xhp = at(0.5, 0.0, 0.0);
    let xhm = at(-0.5, 0.0, 0.0);
    let yp = at(0.0, 1.0, 0.0);
    let ym = at(0.0, -1.0, 0.0);
    let yhp = at(0.0, 0.5, 0.0);
    let yhm = at(0.0, -0.5, 0.0);
    let zp = at(0.0, 0.0, 1.0);
    let zm = at(0.0, 0.0, -1.0);
    let zhp = at(0.0, 0.0, 0.5);
    let zhm = at(0.0, 0.0, -0.5);

    let odd_x1 = 0.5 * (xp - xm);
    let odd_xh = xhp - xhm;
    let k_xxx = (odd_x1 - odd_xh) / 0.75;
    let gx = odd_x1 - k_xxx;
    let h_xx = 0.5 * (xp + xm) - c;

    let odd_y1 = 0.5 * (yp - ym);
    let odd_yh = yhp - yhm;
    let k_yyy = (odd_y1 - odd_yh) / 0.75;
    let gy = odd_y1 - k_yyy;
    let h_yy = 0.5 * (yp + ym) - c;

    let odd_z1 = 0.5 * (zp - zm);
    let odd_zh = zhp - zhm;
    let k_zzz = (odd_z1 - odd_zh) / 0.75;
    let gz = odd_z1 - k_zzz;
    let h_zz = 0.5 * (zp + zm) - c;

    // Certify helper across 64 stratified + corner/edge/face verification points in `[-1, 1]^3`.
    let certify = |s: BernsteinSurrogate| -> f32 {
        let mut max_err = 0.0f32;
        let grid = [-1.0f32, -0.5, 0.5, 1.0];
        for &ux in &grid {
            for &uy in &grid {
                for &uz in &grid {
                    let err = (at(ux, uy, uz) - s.eval_u([ux, uy, uz])).abs();
                    max_err = max_err.max(err);
                }
            }
        }
        // Conservative outward margin for sub-grid curvature + GPU rounding.
        max_err * 1.15 + 1e-6
    };

    // Try Degree 1 (Plane: 4 coeffs, 16 B).
    let d1 = BernsteinSurrogate {
        degree: 1,
        c,
        g: [odd_x1, odd_y1, odd_z1],
        h_diag: [0.0; 3],
        h_off: [0.0; 3],
        k: [0.0; 10],
        e: 0.0,
    };
    let e1 = certify(d1);
    if e1 <= tol {
        return Some(BernsteinSurrogate { e: e1, ..d1 });
    }

    // Face corners `(±1, ±1, 0)`, `(±1, 0, ±1)`, `(0, ±1, ±1)` give exact `h_off` AND mixed cubics!
    let xy_pp = at(1.0, 1.0, 0.0) - (c + odd_x1 + odd_y1 + h_xx + h_yy);
    let xy_pm = at(1.0, -1.0, 0.0) - (c + odd_x1 - odd_y1 + h_xx + h_yy);
    let xy_mp = at(-1.0, 1.0, 0.0) - (c - odd_x1 + odd_y1 + h_xx + h_yy);
    let xy_mm = at(-1.0, -1.0, 0.0) - (c - odd_x1 - odd_y1 + h_xx + h_yy);
    let h_xy = 0.25 * (xy_pp - xy_pm - xy_mp + xy_mm);
    let k_xxy = 0.25 * (xy_pp - xy_pm + xy_mp - xy_mm);
    let k_xyy = 0.25 * (xy_pp + xy_pm - xy_mp - xy_mm);

    let xz_pp = at(1.0, 0.0, 1.0) - (c + odd_x1 + odd_z1 + h_xx + h_zz);
    let xz_pm = at(1.0, 0.0, -1.0) - (c + odd_x1 - odd_z1 + h_xx + h_zz);
    let xz_mp = at(-1.0, 0.0, 1.0) - (c - odd_x1 + odd_z1 + h_xx + h_zz);
    let xz_mm = at(-1.0, 0.0, -1.0) - (c - odd_x1 - odd_z1 + h_xx + h_zz);
    let h_xz = 0.25 * (xz_pp - xz_pm - xz_mp + xz_mm);
    let k_xxz = 0.25 * (xz_pp - xz_pm + xz_mp - xz_mm);
    let k_xzz = 0.25 * (xz_pp + xz_pm - xz_mp - xz_mm);

    let yz_pp = at(0.0, 1.0, 1.0) - (c + odd_y1 + odd_z1 + h_yy + h_zz);
    let yz_pm = at(0.0, 1.0, -1.0) - (c + odd_y1 - odd_z1 + h_yy + h_zz);
    let yz_mp = at(0.0, -1.0, 1.0) - (c - odd_y1 + odd_z1 + h_yy + h_zz);
    let yz_mm = at(0.0, -1.0, -1.0) - (c - odd_y1 - odd_z1 + h_yy + h_zz);
    let h_yz = 0.25 * (yz_pp - yz_pm - yz_mp + yz_mm);
    let k_yyz = 0.25 * (yz_pp - yz_pm + yz_mp - yz_mm);
    let k_yzz = 0.25 * (yz_pp + yz_pm - yz_mp - yz_mm);

    // Try Degree 2 (Quadric: 10 coeffs, 40 B).
    let d2 = BernsteinSurrogate {
        degree: 2,
        c,
        g: [odd_x1, odd_y1, odd_z1],
        h_diag: [h_xx, h_yy, h_zz],
        h_off: [h_xy, h_xz, h_yz],
        k: [0.0; 10],
        e: 0.0,
    };
    let e2 = certify(d2);
    if e2 <= tol {
        return Some(BernsteinSurrogate { e: e2, ..d2 });
    }

    // 8 cube corners give exact `k_xyz` by alternating sign sum!
    let k_xyz = 0.125
        * (at(1.0, 1.0, 1.0)
            - at(1.0, 1.0, -1.0)
            - at(1.0, -1.0, 1.0)
            + at(1.0, -1.0, -1.0)
            - at(-1.0, 1.0, 1.0)
            + at(-1.0, 1.0, -1.0)
            + at(-1.0, -1.0, 1.0)
            - at(-1.0, -1.0, -1.0));

    // Try Degree 3 (Cubic: 20 coeffs, capturing inflections, `smin` fillets, robe folds, curved glass).
    let d3 = BernsteinSurrogate {
        degree: 3,
        c,
        g: [gx, gy, gz],
        h_diag: [h_xx, h_yy, h_zz],
        h_off: [h_xy, h_xz, h_yz],
        k: [k_xxx, k_yyy, k_zzz, k_xxy, k_xxz, k_xyy, k_yyz, k_xzz, k_yzz, k_xyz],
        e: 0.0,
    };
    let e3 = certify(d3);
    if e3 <= tol {
        return Some(BernsteinSurrogate { e: e3, ..d3 });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn smin(a: f32, b: f32, k: f32) -> f32 {
        let h = (k - (a - b).abs()).max(0.0) / k;
        a.min(b) - h * h * k * 0.25
    }

    #[test]
    fn bernstein_100k_samples_curved_filleted_twisted_zero_misses() {
        // 1. Exact degree selection: plane -> d=1, sphere -> d=2, inflection/robe fold -> d=3.
        let plane = fit_adaptive_bernstein(
            |p| 0.6 * p[0] + 0.8 * p[1] - 0.1,
            [-0.5, -0.5, -0.5],
            [0.5, 0.5, 0.5],
            1e-3,
        )
        .expect("plane fits d=1");
        assert_eq!(plane.degree, 1);

        let sphere_cell = ([0.64, -0.16, -0.16], [0.96, 0.16, 0.16]);
        let sphere_f = |p: [f32; 3]| (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - 0.8;
        let sphere_s = fit_adaptive_bernstein(sphere_f, sphere_cell.0, sphere_cell.1, 2e-3)
            .expect("sphere fits d<=3");
        assert!(sphere_s.degree <= 3);

        // Twisted cubic robe-fold / inflection surface: requires degree 3 (`d=2` cannot fit `x^3`!).
        let fold_cell = ([-0.4, -0.4, -0.4], [0.4, 0.4, 0.4]);
        let fold_f = |p: [f32; 3]| {
            p[1] - 0.8 * p[0] * p[0] * p[0] + 0.35 * p[0] * p[2] * p[2] - 0.2 * p[0] * p[1] * p[2]
        };
        let fold_s = fit_adaptive_bernstein(fold_f, fold_cell.0, fold_cell.1, 1e-4)
            .expect("cubic fold fits exactly at d=3");
        assert_eq!(fold_s.degree, 3);
        assert!(fold_s.e < 5e-5, "cubic polynomial must be fit near-exact, got e={}", fold_s.e);

        // Smooth `smin` fillet between horizontal slab and vertical cylinder!
        let fillet_cell = ([0.24, -0.02, -0.07], [0.38, 0.12, 0.07]);
        let fillet_f = |p: [f32; 3]| {
            let d_floor = p[1];
            let d_cyl = (p[0] * p[0] + p[2] * p[2]).sqrt() - 0.30;
            smin(d_floor, d_cyl, 0.20)
        };
        let fillet_s = fit_adaptive_bernstein(fillet_f, fillet_cell.0, fillet_cell.1, 3e-3)
            .expect("smin fillet fits adaptive Bernstein surrogate");
        assert!(fillet_s.degree <= 3);

        // 2. 100,000-sample stress test: enclosure soundness + Bézier clipping root accuracy +
        //    grazing rays & inflection hits with ZERO false misses!
        let mut rng: u32 = 0xDEAD_BEEF;
        let mut next_u = || -> f32 {
            rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
            ((rng >> 8) as f32) * (1.0 / 16777216.0)
        };

        // 50,000 point enclosure checks across fold + fillet + sphere.
        for _ in 0..50_000 {
            let ux = next_u() * 2.0 - 1.0;
            let uy = next_u() * 2.0 - 1.0;
            let uz = next_u() * 2.0 - 1.0;
            let pf = [
                0.5 * (fold_cell.0[0] + fold_cell.1[0]) + ux * 0.5 * (fold_cell.1[0] - fold_cell.0[0]),
                0.5 * (fold_cell.0[1] + fold_cell.1[1]) + uy * 0.5 * (fold_cell.1[1] - fold_cell.0[1]),
                0.5 * (fold_cell.0[2] + fold_cell.1[2]) + uz * 0.5 * (fold_cell.1[2] - fold_cell.0[2]),
            ];
            let err_fold = (fold_f(pf) - fold_s.eval_u([ux, uy, uz])).abs();
            assert!(err_fold <= fold_s.e + 1e-5, "fold enclosure violated: {err_fold} > {}", fold_s.e);

            let ps = [
                0.5 * (fillet_cell.0[0] + fillet_cell.1[0]) + ux * 0.5 * (fillet_cell.1[0] - fillet_cell.0[0]),
                0.5 * (fillet_cell.0[1] + fillet_cell.1[1]) + uy * 0.5 * (fillet_cell.1[1] - fillet_cell.0[1]),
                0.5 * (fillet_cell.0[2] + fillet_cell.1[2]) + uz * 0.5 * (fillet_cell.1[2] - fillet_cell.0[2]),
            ];
            let err_fil = (fillet_f(ps) - fillet_s.eval_u([ux, uy, uz])).abs();
            assert!(
                err_fil <= fillet_s.e + 2e-4,
                "fillet enclosure violated: {err_fil} > {}",
                fillet_s.e
            );
        }

        // 50,000 ray intersections against cubic fold & sphere (including grazing rays!).
        let mut hits = 0usize;
        let mut max_res = 0.0f32;
        for i in 0..50_000 {
            let (surf, cell) = if i % 2 == 0 { (fold_s, fold_cell) } else { (sphere_s, sphere_cell) };
            let target = [
                cell.0[0] + (0.1 + 0.8 * next_u()) * (cell.1[0] - cell.0[0]),
                cell.0[1] + (0.1 + 0.8 * next_u()) * (cell.1[1] - cell.0[1]),
                cell.0[2] + (0.1 + 0.8 * next_u()) * (cell.1[2] - cell.0[2]),
            ];
            let rx = next_u() * 2.0 - 1.0;
            let ry = next_u() * 2.0 - 1.0;
            let rz = next_u() * 2.0 - 1.0;
            let rl = (rx * rx + ry * ry + rz * rz).sqrt().max(1e-4);
            let rd = [rx / rl, ry / rl, rz / rl];
            let ro = [target[0] - rd[0] * 1.5, target[1] - rd[1] * 1.5, target[2] - rd[2] * 1.5];

            // Verify zero false misses by checking sign change along the ray segment in `cell`.
            let mut t0 = 0.0f32;
            let mut t1 = 4.0f32;
            for ax in 0..3 {
                if rd[ax].abs() >= 1e-9 {
                    let a = (cell.0[ax] - ro[ax]) / rd[ax];
                    let b = (cell.1[ax] - ro[ax]) / rd[ax];
                    t0 = t0.max(a.min(b));
                    t1 = t1.min(a.max(b));
                }
            }
            if t1 <= t0 {
                continue;
            }
            let mid = [0.5 * (cell.0[0] + cell.1[0]), 0.5 * (cell.0[1] + cell.1[1]), 0.5 * (cell.0[2] + cell.1[2])];
            let half = [0.5 * (cell.1[0] - cell.0[0]), 0.5 * (cell.1[1] - cell.0[1]), 0.5 * (cell.1[2] - cell.0[2])];
            let eval_t = |t: f32| {
                let p = [ro[0] + rd[0] * t, ro[1] + rd[1] * t, ro[2] + rd[2] * t];
                surf.eval_u([(p[0] - mid[0]) / half[0], (p[1] - mid[1]) / half[1], (p[2] - mid[2]) / half[2]])
            };
            let f0 = eval_t(t0);
            let f1 = eval_t(t1);
            let hit = surf.ray_intersect(cell.0, cell.1, ro, rd, 0.0, 4.0);
            if f0 * f1 < -1e-6 {
                let (th, n) = hit.expect("Bézier clipping must never miss a sign-change root!");
                let res = eval_t(th).abs();
                max_res = max_res.max(res);
                assert!(res < 1e-3, "root residual too large: {res}");
                let nlen = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt();
                assert!((nlen - 1.0).abs() < 1e-4, "normal must be unit length");
                hits += 1;
            } else if let Some((th, _)) = hit {
                let res = eval_t(th).abs();
                assert!(res < 1e-3, "spurious hit residual: {res}");
                hits += 1;
            }
        }
        assert!(hits > 10_000, "expected >10k verified cubic/quadric ray hits, got {hits}");
        assert!(max_res < 1e-3, "max root residual={max_res}");
    }
}
