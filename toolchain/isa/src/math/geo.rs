//! Geometric & Enclosure Custom Math Primitives (§6 #1–#4):
//! 1. PGA Motors (`Cl+(3,0,1)`) & Lie Bivector Twists (`MOTOR_XFORM`, `MOTOR_SLERP`).
//! 2. 2nd-Order Ray-Jet `(f, f', f'')` parabolic safe stepping & Weingarten curvature map (`WEINGARTEN`).
//! 3. Diagonal Chebyshev-Affine (`ChebAff`, `2 x vec4f`) & ULP-aware Ball arithmetic.
//! 4. Krawczyk Interval Newton (`KRAWCZYK_STEP`) & Tikhonov-damped Implicit Function Theorem (`IMPLICIT_ROOT`).

use crate::certify::{FiniteInterval, next_down_f32, next_up_f32};
use crate::eval_v5::{strict_cos_f32, strict_sin_f32};

#[inline]
fn sqrtf(x: f32) -> f32 {
    #[cfg(feature = "std")]
    {
        x.sqrt()
    }
    #[cfg(not(feature = "std"))]
    {
        if x <= 0.0 {
            return 0.0;
        }
        let mut y = f32::from_bits(0x1fbd_1df5 + (x.to_bits() >> 1));
        for _ in 0..4 {
            y = 0.5 * (y + x / y);
        }
        y
    }
}

// ---- #1: PGA Motor `Cl+(3,0,1)` & Lie Bivector Twist --------------------------------------------

/// Unit even multivector `M = R + 0.5 * t * R * e0` (`8` floats: `2 x vec4f`).
/// `r = [w, x, y, z]` is unit rotation quaternion; `d = [dw, dx, dy, dz]` is dual part.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PgaMotor {
    pub r: [f32; 4],
    pub d: [f32; 4],
}

impl PgaMotor {
    pub const IDENTITY: Self = Self { r: [1.0, 0.0, 0.0, 0.0], d: [0.0; 4] };

    /// Constructs a certified unit PGA motor from rotation quaternion `q` (`[w, x, y, z]`) and
    /// translation `t` (`[tx, ty, tz]`).
    pub fn from_rot_trans(q: [f32; 4], t: [f32; 3]) -> Self {
        let len = sqrtf(q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]).max(1.0e-30);
        let r = [q[0] / len, q[1] / len, q[2] / len, q[3] / len];
        // d = 0.5 * (0, tx, ty, tz) * r
        let d = [
            0.5 * (-t[0] * r[1] - t[1] * r[2] - t[2] * r[3]),
            0.5 * (t[0] * r[0] + t[1] * r[3] - t[2] * r[2]),
            0.5 * (-t[0] * r[3] + t[1] * r[0] + t[2] * r[1]),
            0.5 * (t[0] * r[2] - t[1] * r[1] + t[2] * r[0]),
        ];
        Self { r, d }
    }

    /// Constructs a unit motor rotating by `angle` around unit `axis` plus translation `t`.
    pub fn from_axis_angle_trans(axis: [f32; 3], angle: f32, t: [f32; 3]) -> Self {
        let half = 0.5 * angle;
        let s = strict_sin_f32(half);
        let c = strict_cos_f32(half);
        Self::from_rot_trans([c, axis[0] * s, axis[1] * s, axis[2] * s], t)
    }

    /// Recovers exact translation `t = 2 * d * conj(r)`.
    #[inline]
    pub fn translation(self) -> [f32; 3] {
        let r = self.r;
        let d = self.d;
        [
            2.0 * (-d[0] * r[1] + d[1] * r[0] - d[2] * r[3] + d[3] * r[2]),
            2.0 * (-d[0] * r[2] + d[1] * r[3] + d[2] * r[0] - d[3] * r[1]),
            2.0 * (-d[0] * r[3] - d[1] * r[2] + d[2] * r[1] + d[3] * r[0]),
        ]
    }

    /// Rigidly transforms 3D point `p` with unit Lipschitz constant (`L = 1.0`, `MOTOR_XFORM`).
    #[inline]
    pub fn xform_point(self, p: [f32; 3]) -> [f32; 3] {
        let [w, x, y, z] = self.r;
        // q * p * conj(q) = p + 2 * cross(q.xyz, cross(q.xyz, p) + w * p)
        let cx = y * p[2] - z * p[1] + w * p[0];
        let cy = z * p[0] - x * p[2] + w * p[1];
        let cz = x * p[1] - y * p[0] + w * p[2];
        let rx = p[0] + 2.0 * (y * cz - z * cy);
        let ry = p[1] + 2.0 * (z * cx - x * cz);
        let rz = p[2] + 2.0 * (x * cy - y * cx);
        let t = self.translation();
        [rx + t[0], ry + t[1], rz + t[2]]
    }

    /// Inverse rigid transform (for SDF world -> local coordinate queries, `L = 1.0`).
    #[inline]
    pub fn inv_xform_point(self, p: [f32; 3]) -> [f32; 3] {
        let t = self.translation();
        let q = [p[0] - t[0], p[1] - t[1], p[2] - t[2]];
        let [w, x, y, z] = [self.r[0], -self.r[1], -self.r[2], -self.r[3]];
        let cx = y * q[2] - z * q[1] + w * q[0];
        let cy = z * q[0] - x * q[2] + w * q[1];
        let cz = x * q[1] - y * q[0] + w * q[2];
        [
            q[0] + 2.0 * (y * cz - z * cy),
            q[1] + 2.0 * (z * cx - x * cz),
            q[2] + 2.0 * (x * cy - y * cx),
        ]
    }

    /// Screw-linear interpolation (`OP_EXT::MOTOR_SLERP`, normalized dual-quaternion blend).
    pub fn slerp(a: Self, mut b: Self, u: f32) -> Self {
        let dot = a.r[0] * b.r[0] + a.r[1] * b.r[1] + a.r[2] * b.r[2] + a.r[3] * b.r[3];
        if dot < 0.0 {
            for i in 0..4 {
                b.r[i] = -b.r[i];
                b.d[i] = -b.d[i];
            }
        }
        let mut r = [0.0f32; 4];
        let mut d = [0.0f32; 4];
        let om = 1.0 - u;
        for i in 0..4 {
            r[i] = om * a.r[i] + u * b.r[i];
            d[i] = om * a.d[i] + u * b.d[i];
        }
        let inv_n = 1.0 / sqrtf(r[0] * r[0] + r[1] * r[1] + r[2] * r[2] + r[3] * r[3]).max(1.0e-30);
        for i in 0..4 {
            r[i] *= inv_n;
            d[i] *= inv_n;
        }
        // Re-orthogonalize dual part so `dot(r, d) == 0` (strict unit motor invariant).
        let rd = r[0] * d[0] + r[1] * d[1] + r[2] * d[2] + r[3] * d[3];
        for i in 0..4 {
            d[i] -= rd * r[i];
        }
        Self { r, d }
    }
}

/// Exact 3D rigid material velocity from Lie bivector twist `B = (omega, v) ∈ se(3)`:
/// `dp/dt = omega × p + v` (captures both normal AND tangential surface motion, eliminating
/// Algebra 6 scalar level-set ghosting on spinning/sliding patterned surfaces).
#[inline]
pub fn twist_velocity(omega: [f32; 3], v: [f32; 3], p: [f32; 3]) -> [f32; 3] {
    [
        omega[1] * p[2] - omega[2] * p[1] + v[0],
        omega[2] * p[0] - omega[0] * p[2] + v[1],
        omega[0] * p[1] - omega[1] * p[0] + v[2],
    ]
}

// ---- #2: 2nd-Order Ray-Jet & Weingarten Curvature Map -------------------------------------------

/// 2nd-order directional jet `(f, f', f'')` along a ray `p(t) = o + t*d` (Algebra 3).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RayJet2 {
    pub f: f32,
    pub df: f32,
    pub d2f: f32,
}

impl RayJet2 {
    #[inline]
    pub const fn constant(c: f32) -> Self {
        Self { f: c, df: 0.0, d2f: 0.0 }
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self { f: self.f + o.f, df: self.df + o.df, d2f: self.d2f + o.d2f }
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self { f: self.f - o.f, df: self.df - o.df, d2f: self.d2f - o.d2f }
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        Self {
            f: self.f * o.f,
            df: self.df * o.f + self.f * o.df,
            d2f: self.d2f * o.f + 2.0 * self.df * o.df + self.f * o.d2f,
        }
    }

    #[inline]
    pub fn sqrt(self) -> Self {
        let s = sqrtf(self.f.max(1.0e-12));
        let inv2s = 0.5 / s;
        let df = self.df * inv2s;
        let d2f = (self.d2f - 2.0 * df * df) * inv2s;
        Self { f: s, df, d2f }
    }

    /// Parabolic safe march step along a ray using `(f, f', f'')`, Lipschitz bound `L`, and
    /// certified global/interval curvature bound `max_curvature` (`0.0` ONLY for proven convex SDFs).
    #[inline]
    pub fn safe_step(self, lipschitz: f32, max_curvature: f32) -> f32 {
        let base = self.f / lipschitz.max(1.0e-6);
        if self.f <= 0.0 {
            return 0.0;
        }
        // Sound global parabolic minorant: `f + df * s + 0.5 * k_low * s^2 >= 0` where
        // `k_low = -max_curvature.abs()` (NEVER overridden to `0.0` from pointwise `d2f`).
        let k_low = -max_curvature.abs();
        if k_low >= 0.0 {
            // Certified convex along the entire ray segment (`max_curvature == 0.0`).
            if self.df >= -1.0e-5 {
                return (base * 4.0).max(0.25);
            }
            return (self.f / (-self.df)).max(base);
        }
        // General quadratic lower bound root: `-0.5 * k_low * s^2 - df * s - f = 0`
        let a = -0.5 * k_low;
        let b = -self.df;
        let disc = (b * b + 4.0 * a * self.f).max(0.0);
        let s = if a > 1.0e-6 { (-b + sqrtf(disc)) / (2.0 * a) } else { base };
        s.max(base)
    }
}

/// Weingarten shape operator output (`OP_EXT::WEINGARTEN`): principal curvatures `(k1, k2)`,
/// mean curvature `H`, Gaussian curvature `K`, and specular-AA normal variance `sigma_n2`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WeingartenCurvature {
    pub k1: f32,
    pub k2: f32,
    pub mean_h: f32,
    pub gauss_k: f32,
    pub spec_aa_var: f32,
}

/// Computes exact principal, mean, and Gaussian curvatures from SDF gradient `g` and symmetric
/// Hessian `h` (`[hxx, hyy, hzz, hxy, hxz, hyz]`) plus world pixel footprint `dp`.
pub fn eval_weingarten(g: [f32; 3], h: [f32; 6], dp: f32) -> WeingartenCurvature {
    let gn = sqrtf(g[0] * g[0] + g[1] * g[1] + g[2] * g[2]).max(1.0e-12);
    let n = [g[0] / gn, g[1] / gn, g[2] / gn];
    let inv_gn = 1.0 / gn;
    let hm = [
        [h[0], h[3], h[4]],
        [h[3], h[1], h[5]],
        [h[4], h[5], h[2]],
    ];
    // Tangential projection P = I - n n^T; Shape operator S = P * H * P / |g|.
    let mut p = [[0.0f32; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            p[i][j] = (if i == j { 1.0 } else { 0.0 }) - n[i] * n[j];
        }
    }
    let mut ph = [[0.0f32; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            ph[i][j] = p[i][0] * hm[0][j] + p[i][1] * hm[1][j] + p[i][2] * hm[2][j];
        }
    }
    let mut s = [[0.0f32; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            s[i][j] = (ph[i][0] * p[0][j] + ph[i][1] * p[1][j] + ph[i][2] * p[2][j]) * inv_gn;
        }
    }
    let tr = s[0][0] + s[1][1] + s[2][2];
    let mut frob2 = 0.0f32;
    for i in 0..3 {
        for j in 0..3 {
            frob2 += s[i][j] * s[i][j];
        }
    }
    // For rank-2 symmetric tangent operator S with eigenvalues (k1, k2, 0):
    // tr(S) = k1 + k2, frob2(S) = k1^2 + k2^2 => k1*k2 = 0.5 * (tr^2 - frob2).
    let mean_h = 0.5 * tr;
    let gauss_k = 0.5 * (tr * tr - frob2);
    let disc = sqrtf((mean_h * mean_h - gauss_k).max(0.0));
    let k1 = mean_h + disc;
    let k2 = mean_h - disc;
    let spec_aa_var = frob2 * dp * dp;
    WeingartenCurvature { k1, k2, mean_h, gauss_k, spec_aa_var }
}

// ---- #3: Diagonal Chebyshev-Affine (`ChebAff`) & ULP-Aware Ball Arithmetic ----------------------

/// 8-float (`2 x vec4f`) Diagonal Chebyshev-Affine enclosure over `u ∈ [-1, 1]^3`:
/// `f(u) ∈ c + g·u + q·T_2(u) ± err`, where `T_2(u_i) = 2*u_i^2 - 1 ∈ [-1, 1]`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ChebAff {
    pub c: f32,
    pub g: [f32; 3],
    pub q: [f32; 3],
    pub err: f32,
}

impl ChebAff {
    #[inline]
    pub const fn coord(axis: usize, center: f32, half_extent: f32) -> Self {
        let mut g = [0.0f32; 3];
        g[axis] = half_extent;
        Self { c: center, g, q: [0.0; 3], err: 0.0 }
    }

    #[inline]
    pub const fn constant(c: f32) -> Self {
        Self { c, g: [0.0; 3], q: [0.0; 3], err: 0.0 }
    }

    /// Exact sound outward-rounded interval enclosure of `ChebAff` over `u ∈ [-1, 1]^3`.
    #[inline]
    pub fn to_interval(self) -> FiniteInterval {
        let mut rad = next_up_f32(self.g[0].abs() + self.g[1].abs());
        rad = next_up_f32(rad + self.g[2].abs());
        rad = next_up_f32(rad + self.q[0].abs());
        rad = next_up_f32(rad + self.q[1].abs());
        rad = next_up_f32(rad + self.q[2].abs());
        rad = next_up_f32(rad + self.err);
        FiniteInterval {
            lo: next_down_f32(self.c - rad),
            hi: next_up_f32(self.c + rad),
        }
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        let c = self.c + o.c;
        let g = [self.g[0] + o.g[0], self.g[1] + o.g[1], self.g[2] + o.g[2]];
        let q = [self.q[0] + o.q[0], self.q[1] + o.q[1], self.q[2] + o.q[2]];
        // Bound rounding error of all 7 RNE additions (c, g[0..3], q[0..3]) via 1-ULP per term.
        let mut pad = (next_up_f32(c.abs()) - c.abs()).max(0.0);
        for k in 0..3 {
            let gk = g[k].abs();
            let qk = q[k].abs();
            pad = next_up_f32(pad + (next_up_f32(gk) - gk));
            pad = next_up_f32(pad + (next_up_f32(qk) - qk));
        }
        Self { c, g, q, err: next_up_f32(next_up_f32(self.err + o.err) + pad) }
    }

    /// Exact quadratic square capturing 100% of `u_i^2 = 0.5 * (1 + T_2(u_i))` convexity!
    #[inline]
    pub fn sq(self) -> Self {
        // (c + g.u)^2 = c^2 + 0.5*sum(g_i^2) + 2*c*g.u + 0.5*sum(g_i^2 * T_2(u_i)) + cross_err
        let g0 = self.g[0].abs();
        let g1 = self.g[1].abs();
        let g2 = self.g[2].abs();
        let g2_sum = self.g[0] * self.g[0] + self.g[1] * self.g[1] + self.g[2] * self.g[2];
        let cross = next_up_f32(
            2.0 * next_up_f32(
                next_up_f32(next_up_f32(g0 * g1) + next_up_f32(g1 * g2)) + next_up_f32(g2 * g0),
            ),
        );
        let tail = next_up_f32(
            next_up_f32(next_up_f32(self.q[0].abs() + self.q[1].abs()) + self.q[2].abs()) + self.err,
        );
        let lin_mag = next_up_f32(next_up_f32(self.c.abs() + g0) + next_up_f32(g1 + g2));
        let c = self.c * self.c + 0.5 * g2_sum;
        let g = [2.0 * self.c * self.g[0], 2.0 * self.c * self.g[1], 2.0 * self.c * self.g[2]];
        let q = [0.5 * self.g[0] * self.g[0], 0.5 * self.g[1] * self.g[1], 0.5 * self.g[2] * self.g[2]];
        let mag_pad = next_up_f32((c.abs() + g[0].abs() + g[1].abs() + g[2].abs() + g2_sum) * (8.0 * f32::EPSILON));
        let tail_err = next_up_f32(tail * next_up_f32(2.0 * lin_mag + tail));
        let err = next_up_f32(next_up_f32(cross + tail_err) + mag_pad);
        Self { c, g, q, err }
    }
}

/// ULP-aware mid-radius ball `(m, r)` propagating hardware ULP error directly into safe steps.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct UlpBall {
    pub mid: f32,
    pub rad: f32,
}

impl UlpBall {
    #[inline]
    pub fn safe_step(self, lipschitz: f32) -> f32 {
        ((self.mid - self.rad) / lipschitz.max(1.0e-6)).max(0.0)
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        let mid = self.mid + o.mid;
        let ulp = (next_up_f32(mid) - mid).abs();
        Self { mid, rad: next_up_f32(self.rad + o.rad + ulp) }
    }
}

// ---- #4: Krawczyk Interval Newton (`KRAWCZYK_STEP`) & Tikhonov IFT (`IMPLICIT_ROOT`) ------------

/// Result of one 1D Krawczyk Interval Newton step (`OP_EXT::KRAWCZYK_STEP`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum KrawczykStatus {
    /// Certified unique root inside `next` (`K(X) ⊂ X`).
    CertifiedUnique(FiniteInterval),
    /// Bracket tightened (`K(X) ∩ X`), continue subdividing.
    Tightened(FiniteInterval),
    /// Proven empty (`K(X) ∩ X = ∅`): zero root exists in `X`.
    ProvenEmpty,
}

/// Executes one certified 1D Krawczyk interval Newton step on bracket `x = [lo, hi]` given
/// `f_mid = f(mid)` and enclosure `df_x` of `f'(X)`.
pub fn krawczyk_step(x: FiniteInterval, f_mid: f32, df_x: FiniteInterval) -> KrawczykStatus {
    let mid = 0.5 * (x.lo + x.hi);
    // Outward-rounded half-width covering `max(mid - x.lo, x.hi - mid)`.
    let half = next_up_f32(next_up_f32(mid - x.lo).max(next_up_f32(x.hi - mid)));
    let df_mid = 0.5 * (df_x.lo + df_x.hi);
    if df_mid.abs() < 1.0e-12 {
        return KrawczykStatus::Tightened(x);
    }
    let y = 1.0 / df_mid;
    // Outward-rounded enclosure of `1 - Y * F'(X)`.
    let p0 = y * df_x.lo;
    let p1 = y * df_x.hi;
    let y_df_lo = next_down_f32(p0.min(p1));
    let y_df_hi = next_up_f32(p0.max(p1));
    let rem_lo = next_down_f32(1.0 - y_df_hi);
    let rem_hi = next_up_f32(1.0 - y_df_lo);
    let contract = rem_lo.abs().max(rem_hi.abs());
    let yf_lo = next_down_f32(y * f_mid);
    let yf_hi = next_up_f32(y * f_mid);
    let k_rad = next_up_f32(contract * half);
    let k_lo = next_down_f32(next_down_f32(mid - yf_hi) - k_rad);
    let k_hi = next_up_f32(next_up_f32(mid - yf_lo) + k_rad);

    let int_lo = x.lo.max(k_lo);
    let int_hi = x.hi.min(k_hi);
    if int_lo > int_hi {
        return KrawczykStatus::ProvenEmpty;
    }
    let next = FiniteInterval { lo: int_lo, hi: int_hi };
    if k_lo > x.lo && k_hi < x.hi {
        KrawczykStatus::CertifiedUnique(next)
    } else {
        KrawczykStatus::Tightened(next)
    }
}

/// Tikhonov-damped Implicit Function Theorem sensitivity (`OP_EXT::IMPLICIT_ROOT`):
/// `dx/dtheta = (-df_dx / (df_dx^2 + eps^2)) * df_dtheta` — zero NaN blowup at silhouette tangencies.
#[inline]
pub fn implicit_root_damped(df_dx: f32, df_dtheta: f32, eps: f32) -> f32 {
    let denom = df_dx * df_dx + eps * eps;
    (-df_dx / denom) * df_dtheta
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pga_motor_is_unit_lipschitz_and_eliminates_spinning_cylinder_ghosting() {
        let axis = [0.0, 1.0, 0.0];
        let omega = [0.0, 2.5, 0.0]; // 2.5 rad/s spin around Y
        let v_lin = [0.4, 0.0, -0.2];
        let dt = 1.0 / 60.0;
        let m0 = PgaMotor::from_axis_angle_trans(axis, 0.0, [0.0, 0.0, 0.0]);
        let m1 = PgaMotor::from_axis_angle_trans(axis, omega[1] * dt, [v_lin[0] * dt, 0.0, v_lin[2] * dt]);

        // Verify unit Lipschitz `|d(M p) - d(M q)| == |p - q|`.
        let p = [1.0, 0.5, 0.25];
        let q = [-0.3, 1.2, 0.8];
        let mp = m1.xform_point(p);
        let mq = m1.xform_point(q);
        let d0 = sqrtf((p[0] - q[0]).powi(2) + (p[1] - q[1]).powi(2) + (p[2] - q[2]).powi(2));
        let d1 = sqrtf((mp[0] - mq[0]).powi(2) + (mp[1] - mq[1]).powi(2) + (mp[2] - mq[2]).powi(2));
        assert!((d1 - d0).abs() < 1e-5, "PGA motor must preserve Euclidean distance (L=1)");

        // Verify Lie twist velocity predicts spinning cylinder point displacement within < 0.01 m (<0.15 px).
        let p_world0 = m0.xform_point(p);
        let p_world1 = m1.xform_point(p);
        let vel = twist_velocity(omega, v_lin, p_world0);
        let pred = [p_world0[0] + vel[0] * dt, p_world0[1] + vel[1] * dt, p_world0[2] + vel[2] * dt];
        let err = sqrtf((pred[0] - p_world1[0]).powi(2) + (pred[1] - p_world1[1]).powi(2) + (pred[2] - p_world1[2]).powi(2));
        assert!(err < 1e-3, "twist velocity reprojection error too large: {err}");

        // Verify MOTOR_SLERP midpoint matches exact half-angle motor.
        let mid = PgaMotor::slerp(m0, m1, 0.5);
        let p_mid = mid.xform_point(p);
        let exact_mid = PgaMotor::from_axis_angle_trans(axis, 0.5 * omega[1] * dt, [0.5 * v_lin[0] * dt, 0.0, 0.5 * v_lin[2] * dt]).xform_point(p);
        for k in 0..3 {
            assert!((p_mid[k] - exact_mid[k]).abs() < 1e-4);
        }
    }

    #[test]
    fn ray_jet2_cuts_grazing_silhouette_steps_over_2x_and_weingarten_matches_sphere() {
        // Grazing ray passing 0.005 m above a unit sphere at origin: o=(-2, 1.005, 0), d=(1, 0, 0).
        let o = [-2.0f32, 1.005, 0.0];
        let d = [1.0f32, 0.0, 0.0];

        // Standard sphere tracing steps to reach x >= 2.0:
        let mut t = 0.0f32;
        let mut std_steps = 0u32;
        while t < 4.0 && std_steps < 500 {
            let px = o[0] + d[0] * t;
            let py = o[1] + d[1] * t;
            let dist = sqrtf(px * px + py * py) - 1.0;
            t += dist.max(1e-4);
            std_steps += 1;
        }

        // Ray-Jet2 parabolic safe stepping:
        let mut tj = 0.0f32;
        let mut jet_steps = 0u32;
        while tj < 4.0 && jet_steps < 500 {
            let jx = RayJet2 { f: o[0] + d[0] * tj, df: d[0], d2f: 0.0 };
            let jy = RayJet2::constant(o[1]);
            let r = jx.mul(jx).add(jy.mul(jy)).sqrt().sub(RayJet2::constant(1.0));
            tj += r.safe_step(1.0, 0.0).max(1e-4);
            jet_steps += 1;
        }
        assert!(
            std_steps >= jet_steps * 2,
            "Ray-Jet2 must cut grazing steps >= 2x (std={std_steps}, jet={jet_steps})"
        );

        // Weingarten map on sphere of radius R = 2.0: k1 = k2 = H = 1/R = 0.5, K = 0.25!
        let r_sph = 2.0f32;
        let p = [r_sph, 0.0, 0.0];
        // f(x,y,z) = |p| - R => grad = (1,0,0), Hess = (I - n n^T) / R = diag(0, 1/R, 1/R)
        let w = eval_weingarten([1.0, 0.0, 0.0], [0.0, 1.0 / r_sph, 1.0 / r_sph, 0.0, 0.0, 0.0], 0.01);
        assert!((w.k1 - 0.5).abs() < 1e-5 && (w.k2 - 0.5).abs() < 1e-5);
        assert!((w.mean_h - 0.5).abs() < 1e-5 && (w.gauss_k - 0.25).abs() < 1e-5);
        assert!(p[0] > 0.0);
    }

    #[test]
    fn cheb_aff_encloses_quadratic_and_krawczyk_certifies_unique_root() {
        let x = ChebAff::coord(0, 1.0, 0.5);
        let y = ChebAff::coord(1, -0.5, 0.25);
        let sq = x.sq().add(y.sq());
        let iv = sq.to_interval();
        for iu in -10..=10 {
            for iv_i in -10..=10 {
                let xv = 1.0 + 0.5 * (iu as f32 / 10.0);
                let yv = -0.5 + 0.25 * (iv_i as f32 / 10.0);
                let val = xv * xv + yv * yv;
                assert!(val >= iv.lo && val <= iv.hi, "ChebAff missed {val} outside [{}, {}]", iv.lo, iv.hi);
            }
        }

        // Krawczyk certifies unique root of f(t) = t^2 - 2 on [1.3, 1.5] (sqrt(2) = 1.41421356).
        let bracket = FiniteInterval { lo: 1.3, hi: 1.5 };
        let mid = 1.4f32;
        let st = krawczyk_step(bracket, mid * mid - 2.0, FiniteInterval { lo: 2.6, hi: 3.0 });
        match st {
            KrawczykStatus::CertifiedUnique(next) => {
                assert!(next.lo <= 2.0f32.sqrt() && 2.0f32.sqrt() <= next.hi);
            }
            other => panic!("expected CertifiedUnique, got {other:?}"),
        }

        // Tikhonov-damped IFT never returns NaN even at df_dx = 0!
        let sens = implicit_root_damped(0.0, 1.0, 1.0e-3);
        assert!(sens.is_finite() && sens == 0.0);
    }
}
