//! 2nd-order differential geometry: Reverse-over-Forward symmetric 3×3 Hessian and exact
//! Weingarten shape-operator principal curvatures (`docs/plans/compiler-frontier.md` §15).
//!
//! Given `(f, grad f, H_f)` at a surface point `p` with unit normal `n = grad f / ||grad f||`,
//! we construct an orthonormal tangent basis `(t1, t2)` and project the symmetric 3×3 Hessian
//! onto the tangent plane:
//!   `W = (1 / ||grad f||) * [t1, t2]^T * H_f * [t1, t2]` (2×2 symmetric Weingarten matrix).
//! Its exact closed-form eigenvalues `(k1, k2)` yield:
//! - Principal curvatures `k1, k2`
//! - Gaussian curvature `K = k1 * k2`
//! - Mean curvature `H = 0.5 * (k1 + k2)`
//! - Specular anti-aliasing curvature `k_max = max(|k1|, |k2|)`

/// 2nd-order hyper-dual jet `(v, dx, dy, dz, dxx, dyy, dzz, dxy, dxz, dyz)` propagating exact
/// value, 3D gradient, and all 6 unique entries of the symmetric 3×3 Hessian in one pass
/// (equivalent to forward-over-reverse 2nd-order AD on 3D scalar fields).
#[derive(Clone, Copy, Debug)]
pub struct Jet2nd3D {
    pub v: f64,
    pub g: [f64; 3],
    /// Symmetric 3×3 Hessian: `[hxx, hyy, hzz, hxy, hxz, hyz]`.
    pub h: [f64; 6],
}

impl Jet2nd3D {
    pub fn constant(v: f64) -> Self {
        Self { v, g: [0.0; 3], h: [0.0; 6] }
    }

    pub fn coord(axis: usize, val: f64) -> Self {
        let mut g = [0.0; 3];
        g[axis] = 1.0;
        Self { v: val, g, h: [0.0; 6] }
    }

    pub fn add(self, o: Self) -> Self {
        Self {
            v: self.v + o.v,
            g: [self.g[0] + o.g[0], self.g[1] + o.g[1], self.g[2] + o.g[2]],
            h: [
                self.h[0] + o.h[0],
                self.h[1] + o.h[1],
                self.h[2] + o.h[2],
                self.h[3] + o.h[3],
                self.h[4] + o.h[4],
                self.h[5] + o.h[5],
            ],
        }
    }

    pub fn sub(self, o: Self) -> Self {
        Self {
            v: self.v - o.v,
            g: [self.g[0] - o.g[0], self.g[1] - o.g[1], self.g[2] - o.g[2]],
            h: [
                self.h[0] - o.h[0],
                self.h[1] - o.h[1],
                self.h[2] - o.h[2],
                self.h[3] - o.h[3],
                self.h[4] - o.h[4],
                self.h[5] - o.h[5],
            ],
        }
    }

    pub fn scale(self, s: f64) -> Self {
        Self {
            v: self.v * s,
            g: [self.g[0] * s, self.g[1] * s, self.g[2] * s],
            h: [
                self.h[0] * s,
                self.h[1] * s,
                self.h[2] * s,
                self.h[3] * s,
                self.h[4] * s,
                self.h[5] * s,
            ],
        }
    }

    pub fn mul(self, o: Self) -> Self {
        Self {
            v: self.v * o.v,
            g: [
                self.g[0] * o.v + self.v * o.g[0],
                self.g[1] * o.v + self.v * o.g[1],
                self.g[2] * o.v + self.v * o.g[2],
            ],
            h: [
                self.h[0] * o.v + 2.0 * self.g[0] * o.g[0] + self.v * o.h[0],
                self.h[1] * o.v + 2.0 * self.g[1] * o.g[1] + self.v * o.h[1],
                self.h[2] * o.v + 2.0 * self.g[2] * o.g[2] + self.v * o.h[2],
                self.h[3] * o.v + self.g[0] * o.g[1] + self.g[1] * o.g[0] + self.v * o.h[3],
                self.h[4] * o.v + self.g[0] * o.g[2] + self.g[2] * o.g[0] + self.v * o.h[4],
                self.h[5] * o.v + self.g[1] * o.g[2] + self.g[2] * o.g[1] + self.v * o.h[5],
            ],
        }
    }

    /// Chain rule `u(f)` with derivatives `du = u'(v)` and `d2u = u''(v)`.
    pub fn chain(self, val: f64, du: f64, d2u: f64) -> Self {
        Self {
            v: val,
            g: [du * self.g[0], du * self.g[1], du * self.g[2]],
            h: [
                du * self.h[0] + d2u * self.g[0] * self.g[0],
                du * self.h[1] + d2u * self.g[1] * self.g[1],
                du * self.h[2] + d2u * self.g[2] * self.g[2],
                du * self.h[3] + d2u * self.g[0] * self.g[1],
                du * self.h[4] + d2u * self.g[0] * self.g[2],
                du * self.h[5] + d2u * self.g[1] * self.g[2],
            ],
        }
    }

    pub fn sqrt(self) -> Self {
        let s = self.v.max(1.0e-30).sqrt();
        let du = 0.5 / s;
        let d2u = -0.25 / (s * self.v.max(1.0e-30));
        self.chain(s, du, d2u)
    }

    pub fn sq(self) -> Self {
        self.chain(self.v * self.v, 2.0 * self.v, 2.0)
    }

    pub fn smin(self, o: Self, k: f64) -> Self {
        let ks = k.max(1.0e-12);
        let diff = self.sub(o);
        let d_abs = diff.v.abs();
        if d_abs >= ks {
            return if self.v <= o.v { self } else { o };
        }
        // Inside `|a - b| < k`: `smin(a, b, k) = 0.5*(a + b) - 0.25*k - (a - b)^2 / (4k)` — C^1 with
        // exact constant 2nd derivative `-1 / (2k)` in `(a - b)`!
        let avg = self.add(o).scale(0.5);
        let quad = diff.sq().scale(0.25 / ks);
        avg.sub(Self::constant(0.25 * ks)).sub(quad)
    }
}

/// Exact Weingarten differential geometry extracted from `(grad f, H_f)`.
#[derive(Clone, Copy, Debug)]
pub struct WeingartenCurvature {
    pub normal: [f64; 3],
    pub k1: f64,
    pub k2: f64,
    pub gaussian_k: f64,
    pub mean_h: f64,
    pub max_abs_k: f64,
}

fn mat3_mul_vec(h: [f64; 6], v: [f64; 3]) -> [f64; 3] {
    [
        h[0] * v[0] + h[3] * v[1] + h[4] * v[2],
        h[3] * v[0] + h[1] * v[1] + h[5] * v[2],
        h[4] * v[0] + h[5] * v[1] + h[2] * v[2],
    ]
}

fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// Projects symmetric 3×3 Hessian `h = [hxx, hyy, hzz, hxy, hxz, hyz]` onto the tangent plane of
/// `n = normalize(grad)` to compute exact Weingarten principal curvatures `(k1, k2)` (`k1 >= k2`).
pub fn weingarten_from_grad_hessian(grad: [f64; 3], h: [f64; 6]) -> WeingartenCurvature {
    let g_len = dot3(grad, grad).sqrt();
    if g_len <= 1.0e-15 {
        return WeingartenCurvature {
            normal: [0.0, 1.0, 0.0],
            k1: 0.0,
            k2: 0.0,
            gaussian_k: 0.0,
            mean_h: 0.0,
            max_abs_k: 0.0,
        };
    }
    let inv_g = 1.0 / g_len;
    let n = [grad[0] * inv_g, grad[1] * inv_g, grad[2] * inv_g];
    // Orthonormal tangent basis `(t1, t2)` via Duff/Frisvad sign-stable construction.
    let s = if n[2] >= 0.0 { 1.0 } else { -1.0 };
    let a = -1.0 / (s + n[2]);
    let b = n[0] * n[1] * a;
    let t1 = [1.0 + s * n[0] * n[0] * a, s * b, -s * n[0]];
    let t2 = [b, s + n[1] * n[1] * a, -n[1]];

    let ht1 = mat3_mul_vec(h, t1);
    let ht2 = mat3_mul_vec(h, t2);
    let w11 = dot3(t1, ht1) * inv_g;
    let w12 = dot3(t1, ht2) * inv_g;
    let w22 = dot3(t2, ht2) * inv_g;

    let tr = 0.5 * (w11 + w22);
    let half_diff = 0.5 * (w11 - w22);
    let rad = (half_diff * half_diff + w12 * w12).sqrt();
    let k1 = tr + rad;
    let k2 = tr - rad;
    WeingartenCurvature {
        normal: n,
        k1,
        k2,
        gaussian_k: k1 * k2,
        mean_h: tr,
        max_abs_k: k1.abs().max(k2.abs()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weingarten_curvatures_match_exact_sphere_cylinder_torus_and_smin_fillet() {
        // 1. Sphere of radius R = 2.5: k1 = k2 = 1/R = 0.4, K = 0.16, H = 0.4.
        let r = 2.5f64;
        let p = [1.5, 1.0, (r * r - 1.5 * 1.5 - 1.0 * 1.0).sqrt()];
        let x = Jet2nd3D::coord(0, p[0]);
        let y = Jet2nd3D::coord(1, p[1]);
        let z = Jet2nd3D::coord(2, p[2]);
        let d_sph = x.sq().add(y.sq()).add(z.sq()).sqrt().sub(Jet2nd3D::constant(r));
        let w_sph = weingarten_from_grad_hessian(d_sph.g, d_sph.h);
        assert!((w_sph.k1 - 1.0 / r).abs() < 1e-10 && (w_sph.k2 - 1.0 / r).abs() < 1e-10);
        assert!((w_sph.gaussian_k - 1.0 / (r * r)).abs() < 1e-10);

        // 2. Cylinder along Y of radius R = 1.25: k1 = 1/R = 0.8, k2 = 0.0, K = 0.0.
        let rc = 1.25f64;
        let xc = Jet2nd3D::coord(0, rc * 0.6);
        let zc = Jet2nd3D::coord(2, rc * 0.8);
        let d_cyl = xc.sq().add(zc.sq()).sqrt().sub(Jet2nd3D::constant(rc));
        let w_cyl = weingarten_from_grad_hessian(d_cyl.g, d_cyl.h);
        assert!((w_cyl.k1 - 1.0 / rc).abs() < 1e-10 && w_cyl.k2.abs() < 1e-10);

        // 3. Torus major R = 2.0, minor r = 0.5 at outer equator (2.5, 0, 0) & inner (1.5, 0, 0):
        //    Outer: k1 = 1/r = 2.0, k2 = 1/(R + r) = 0.4.
        //    Inner: k1 = 1/r = 2.0, k2 = -1/(R - r) = -2/3 (saddle point, K < 0!).
        let big_r = 2.0f64;
        let sm_r = 0.5f64;
        let eval_torus = |pt: [f64; 3]| {
            let tx = Jet2nd3D::coord(0, pt[0]);
            let ty = Jet2nd3D::coord(1, pt[1]);
            let tz = Jet2nd3D::coord(2, pt[2]);
            let q = tx.sq().add(tz.sq()).sqrt().sub(Jet2nd3D::constant(big_r));
            q.sq().add(ty.sq()).sqrt().sub(Jet2nd3D::constant(sm_r))
        };
        let d_outer = eval_torus([big_r + sm_r, 0.0, 0.0]);
        let w_outer = weingarten_from_grad_hessian(d_outer.g, d_outer.h);
        assert!((w_outer.k1 - 2.0).abs() < 1e-10 && (w_outer.k2 - 0.4).abs() < 1e-10);
        let d_inner = eval_torus([big_r - sm_r, 0.0, 0.0]);
        let w_inner = weingarten_from_grad_hessian(d_inner.g, d_inner.h);
        assert!((w_inner.k1 - 2.0).abs() < 1e-10 && (w_inner.k2 + 2.0 / 3.0).abs() < 1e-10);

        // 4. Smooth-min fillet between two planes `x = 0` and `y = 0` with blend `k = 0.4`:
        //    At diagonal symmetry point `x = y = k/4 = 0.1`, exact fillet curvature is `-1 / (k / sqrt(2))`?
        //    Let's check exact analytical formula: `f(x, y) = 0.5*(x+y) - 0.25*k - (x-y)^2/(4k)`:
        //    `grad = (0.5, 0.5, 0)` (`||grad|| = 1/sqrt(2)`), tangent `t = (1/sqrt(2), -1/sqrt(2), 0)`,
        //    `t^T H t = -1/k`, so `k_fillet = (-1/k) / (1/sqrt(2)) = -sqrt(2)/k`!
        let k_bl = 0.4f64;
        let fx = Jet2nd3D::coord(0, 0.25 * k_bl);
        let fy = Jet2nd3D::coord(1, 0.25 * k_bl);
        let d_fillet = fx.smin(fy, k_bl);
        let w_fillet = weingarten_from_grad_hessian(d_fillet.g, d_fillet.h);
        let expected_fillet = -(2.0f64.sqrt()) / k_bl;
        assert!(w_fillet.k1.abs() < 1e-10 && (w_fillet.k2 - expected_fillet).abs() < 1e-10);
    }
}
