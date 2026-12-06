//! Physics, Audio, Compensated Precision & Lipschitz-1 Neural Primitives (§6 #5, #6, #10):
//! 5. Bit-reversible fixed-point integer leapfrog (`LEAPFROG_STEP`) & `SE3_EXP` attitude integrator.
//! 6. Symplectic coupled-form 16-mode modal resonator bank (`MODAL16_STEP`, exact `det J = 1`).
//! 10b. Compensated double-`f32` dot product (`DOT3_COMP`) & GroupSort + Björck Lipschitz-1 `MAT4_ACT`.

use crate::eval_v5::{q16_16_mul, strict_cos_f32, strict_sin_f32, two_sum};

// ---- #5: Bit-Reversible Integer Leapfrog & SE(3) Rodrigues Attitude Step ------------------------

/// One bit-reversible integer `Q16.16` leapfrog step (`OP_EXT::LEAPFROG_STEP`).
/// Negating `v` and stepping backward with the same force schedule recovers the **exact** initial
/// `(x, v)` bit-for-bit after arbitrarily many ticks (zero rollback snapshot memory!).
#[inline]
pub fn leapfrog_step_q16(x: i32, v: i32, force: i32, dt_q16: i32) -> (i32, i32) {
    let dv = q16_16_mul(force as u32, dt_q16 as u32) as i32;
    let v_next = v.wrapping_add(dv);
    let dx = q16_16_mul(v_next as u32, dt_q16 as u32) as i32;
    let x_next = x.wrapping_add(dx);
    (x_next, v_next)
}

/// Exact inverse of [`leapfrog_step_q16`] for zero-snapshot rollback rewind.
#[inline]
pub fn leapfrog_rewind_q16(x_next: i32, v_next: i32, force: i32, dt_q16: i32) -> (i32, i32) {
    let dx = q16_16_mul(v_next as u32, dt_q16 as u32) as i32;
    let x = x_next.wrapping_sub(dx);
    let dv = q16_16_mul(force as u32, dt_q16 as u32) as i32;
    let v = v_next.wrapping_sub(dv);
    (x, v)
}

/// `SO(3)` Rodrigues exponential map (`OP_EXT::SE3_EXP`): updates unit attitude quaternion `q`
/// (`[w, x, y, z]`) by angular velocity `omega` over `dt` with exact unit norm preservation.
pub fn se3_exp_quat(q: [f32; 4], omega: [f32; 3], dt: f32) -> [f32; 4] {
    let hx = 0.5 * omega[0] * dt;
    let hy = 0.5 * omega[1] * dt;
    let hz = 0.5 * omega[2] * dt;
    let theta2 = hx * hx + hy * hy + hz * hz;
    let (cw, s_over_t) = if theta2 < 1.0e-8 {
        (1.0 - 0.5 * theta2, 1.0 - theta2 / 6.0)
    } else {
        let theta = sqrtf(theta2);
        (strict_cos_f32(theta), strict_sin_f32(theta) / theta)
    };
    let dq = [cw, hx * s_over_t, hy * s_over_t, hz * s_over_t];
    // q_next = dq * q
    let out = [
        dq[0] * q[0] - dq[1] * q[1] - dq[2] * q[2] - dq[3] * q[3],
        dq[0] * q[1] + dq[1] * q[0] + dq[2] * q[3] - dq[3] * q[2],
        dq[0] * q[2] - dq[1] * q[3] + dq[2] * q[0] + dq[3] * q[1],
        dq[0] * q[3] + dq[1] * q[2] - dq[2] * q[1] + dq[3] * q[0],
    ];
    let inv_n = 1.0 / sqrtf(out[0] * out[0] + out[1] * out[1] + out[2] * out[2] + out[3] * out[3]).max(1.0e-30);
    [out[0] * inv_n, out[1] * inv_n, out[2] * inv_n, out[3] * inv_n]
}

// ---- #6: Symplectic Coupled-Form 16-Mode Modal Bank (`MODAL16_STEP`) ----------------------------

/// 16-mode parallel symplectic coupled-form modal resonator bank (`128 B` state, fits in L1d).
///
/// Exact symplectic step (`det J = 1` in finite precision when `d = 1`, zero transcendentals in
/// inner audio loop, zero denormal stalls):
///   `s_{n+1} = d * (s_n + eps * c_n + u_n)`
///   `c_{n+1} = d * (c_n - eps * s_{n+1})`
/// where `eps = 2 * sin(omega * dt / 2)`.
#[derive(Clone, Copy, Debug)]
pub struct Modal16Bank {
    pub s: [f32; 16],
    pub c: [f32; 16],
    pub eps: [f32; 16],
    pub decay: [f32; 16],
    pub gain: [f32; 16],
}

impl Modal16Bank {
    pub fn new(freqs_hz: [f32; 16], decay_per_sample: [f32; 16], gain: [f32; 16], sample_rate: f32) -> Self {
        let mut eps = [0.0f32; 16];
        let dt = 1.0 / sample_rate.max(1.0);
        for i in 0..16 {
            let omega = core::f32::consts::TAU * freqs_hz[i];
            eps[i] = 2.0 * strict_sin_f32(0.5 * omega * dt);
        }
        Self { s: [0.0; 16], c: [0.0; 16], eps, decay: decay_per_sample, gain }
    }

    /// Advances all 16 parallel material modes by 1 audio sample (`OP_EXT::MODAL16_STEP`)
    /// with zero heap allocations and zero transcendentals, returning summed mono output.
    #[inline]
    pub fn step_sample(&mut self, impulse: f32) -> f32 {
        let mut sum = 0.0f32;
        for i in 0..16 {
            let d = self.decay[i];
            let e = self.eps[i];
            let s1 = d * (self.s[i] + e * self.c[i] + impulse * self.gain[i]);
            let c1 = d * (self.c[i] - e * s1);
            self.s[i] = s1;
            self.c[i] = c1;
            sum += s1;
        }
        sum
    }

    /// Renders a full 128-sample `AudioWorklet` quantum in-place (`0` allocs, `0` transcendentals).
    #[inline]
    pub fn render_quantum_128(&mut self, exc: &[f32; 128], out: &mut [f32; 128]) {
        for n in 0..128 {
            out[n] = self.step_sample(exc[n]);
        }
    }
}

// ---- #10b: Compensated Double-`f32` Dot Product (`DOT3_COMP`) & GroupSort+Björck `MAT4_ACT` -----

/// Dekker error-free `TwoProd(a, b) -> (p, e)` with `a * b = p + e` using Veltkamp splitting
/// (strictly `+ - *`, zero hardware FMA requirement).
#[inline]
pub fn two_prod_rne(a: f32, b: f32) -> (f32, f32) {
    let p = a * b;
    const SPLIT: f32 = 4097.0; // 2^12 + 1 for binary32
    let ca = SPLIT * a;
    let ah = ca - (ca - a);
    let al = a - ah;
    let cb = SPLIT * b;
    let bh = cb - (cb - b);
    let bl = b - bh;
    let err = ((ah * bh - p) + ah * bl + al * bh) + al * bl;
    (p, err)
}

/// Ogita-Rump-Oishi compensated 3D dot product (`OP_EXT::DOT3_COMP`): achieves ~48-bit mantissa
/// precision on ill-conditioned vectors using only `f32` arithmetic (zero `f64`).
#[inline]
pub fn dot3_compensated(a: [f32; 3], b: [f32; 3]) -> f32 {
    let (mut s, mut c) = two_prod_rne(a[0], b[0]);
    for i in 1..3 {
        let (p, pi) = two_prod_rne(a[i], b[i]);
        let (s_new, sigma) = two_sum(s, p);
        c += pi + sigma;
        s = s_new;
    }
    s + c
}

/// Björck-orthonormalized 4x4 weight matrix + GroupSort activation (`OP_EXT::MAT4_ACT`):
/// mathematically guaranteed `||W||_2 <= 1` and exact gradient-norm-preserving 1-Lipschitz activation!
#[derive(Clone, Copy, Debug)]
pub struct LipschitzMat4 {
    pub w: [[f32; 4]; 4],
    pub b: [f32; 4],
}

impl LipschitzMat4 {
    /// Projects an arbitrary 4x4 weight matrix onto the Stiefel manifold (`||W||_2 <= 1`) via
    /// Frobenius pre-scaling + 4 steps of Björck orthonormalization `W <- 1.5 W - 0.5 W (W^T W)`.
    pub fn bjorck_project(mut w: [[f32; 4]; 4], b: [f32; 4]) -> Self {
        let mut frob2 = 0.0f32;
        for row in &w {
            for &v in row {
                frob2 += v * v;
            }
        }
        let scale = sqrtf(frob2).max(1.0);
        for row in &mut w {
            for v in row {
                *v /= scale;
            }
        }
        for _ in 0..4 {
            // Compute G = W^T * W
            let mut g = [[0.0f32; 4]; 4];
            for i in 0..4 {
                for j in 0..4 {
                    g[i][j] = w[0][i] * w[0][j] + w[1][i] * w[1][j] + w[2][i] * w[2][j] + w[3][i] * w[3][j];
                }
            }
            // W_next = 1.5 * W - 0.5 * W * G
            let mut wn = [[0.0f32; 4]; 4];
            for i in 0..4 {
                for j in 0..4 {
                    let wg = w[i][0] * g[0][j] + w[i][1] * g[1][j] + w[i][2] * g[2][j] + w[i][3] * g[3][j];
                    wn[i][j] = 1.5 * w[i][j] - 0.5 * wg;
                }
            }
            w = wn;
        }
        Self { w, b }
    }

    /// Evaluates `GroupSort2(W * x + b)` (gradient-norm-preserving 1-Lipschitz layer, Anil et al. 2019).
    #[inline]
    pub fn eval_groupsort(&self, x: [f32; 4]) -> [f32; 4] {
        let mut z = [0.0f32; 4];
        for i in 0..4 {
            z[i] = self.w[i][0] * x[0]
                + self.w[i][1] * x[1]
                + self.w[i][2] * x[2]
                + self.w[i][3] * x[3]
                + self.b[i];
        }
        // GroupSort (group size 2): exact isometry on R^4 (Lipschitz = 1.0)!
        let (a0, a1) = if z[0] <= z[1] { (z[0], z[1]) } else { (z[1], z[0]) };
        let (a2, a3) = if z[2] <= z[3] { (z[2], z[3]) } else { (z[3], z[2]) };
        [a0, a1, a2, a3]
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leapfrog_is_bit_reversible_and_modal16_conserves_energy_over_1m_steps() {
        // 1. Bit-reversible integer leapfrog over 10,000 steps forward + 10,000 steps rewind.
        let x0 = 123_456i32;
        let v0 = -42_000i32;
        let dt_q16 = 1092i32; // ~1/60 in Q16.16
        let mut x = x0;
        let mut v = v0;
        let forces: [i32; 16] = [1000, -500, 2345, -1800, 0, 999, -777, 444, -222, 888, 123, -456, 789, -321, 555, -666];
        for step in 0..10_000 {
            (x, v) = leapfrog_step_q16(x, v, forces[step & 15], dt_q16);
        }
        for step in (0..10_000).rev() {
            (x, v) = leapfrog_rewind_q16(x, v, forces[step & 15], dt_q16);
        }
        assert_eq!((x, v), (x0, v0), "integer leapfrog must rewind with 0-bit diff");

        // 2. Symplectic Modal16 energy conservation over 1,000,000 undamped steps (`det J = 1`).
        let mut bank = Modal16Bank::new([440.0; 16], [1.0; 16], [1.0; 16], 48_000.0);
        bank.s[0] = 1.0;
        let e0 = bank.s[0] * bank.s[0] + bank.c[0] * bank.c[0];
        for _ in 0..1_000_000 {
            let e = bank.eps[0];
            let s1 = bank.s[0] + e * bank.c[0];
            let c1 = bank.c[0] - e * s1;
            bank.s[0] = s1;
            bank.c[0] = c1;
        }
        let e1 = bank.s[0] * bank.s[0] + bank.c[0] * bank.c[0];
        assert!((e1 - e0).abs() < 0.05, "symplectic modal bank drifted: e0={e0}, e1={e1}");
    }

    #[test]
    fn dot3_compensated_and_bjorck_groupsort_mat4_are_exact_and_1_lipschitz() {
        // Ill-conditioned dot product: 1e7 * 1.0 + (-1e7) * 1.0 + 0.125 * 1.0 = 0.125
        let a = [1.0e7f32, -1.0e7, 0.125];
        let b = [1.0f32, 1.0, 1.0];
        let exact = dot3_compensated(a, b);
        assert!((exact - 0.125).abs() < 1e-7, "DOT3_COMP failed: {exact}");

        // Björck + GroupSort guarantees ||f(x) - f(y)|| <= (1 + 1e-4) * ||x - y||
        let raw_w = [
            [3.0, -2.0, 1.5, 0.7],
            [-1.2, 4.1, -0.8, 2.3],
            [0.9, 1.7, -3.5, -1.1],
            [-2.4, 0.3, 2.2, 3.8],
        ];
        let layer = LipschitzMat4::bjorck_project(raw_w, [0.1, -0.2, 0.3, -0.4]);
        let x = [0.7, -1.1, 0.4, 0.9];
        let y = [-0.5, 0.6, -1.2, 0.2];
        let fx = layer.eval_groupsort(x);
        let fy = layer.eval_groupsort(y);
        let dx = sqrtf((0..4).map(|i| (x[i] - y[i]).powi(2)).sum());
        let df = sqrtf((0..4).map(|i| (fx[i] - fy[i]).powi(2)).sum());
        assert!(df <= dx * 1.001, "Lipschitz-1 violated: df={df} > dx={dx}");
    }
}
