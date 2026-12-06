//! Stochastic QMC & Generalized RIS Primitives (§6 #10):
//! - `QMC_SAMPLE`: 4-round Laine-Karras Owen-scrambled Sobol + plastic-constant rank-1 lattice
//!   spatiotemporal Cranley-Patterson shift (exact `(0,m,2)`-net verified).
//! - `OP_EXT::RES_UPDATE_RIS`: Unbiased generalized RIS with pairwise MIS and shift-map Jacobian.

/// 4-round Laine-Karras hash (Burley 2020) — bijective permutation on 32-bit unsigned integers
/// preserving exact dyadic `(0,m,2)`-net stratification under bit-reversal!
#[inline]
pub const fn laine_karras_permutation(mut x: u32, seed: u32) -> u32 {
    x = x.wrapping_add(seed);
    x ^= x.wrapping_mul(0x6c50_b47c);
    x ^= x.wrapping_mul(0xb82f_1e52);
    x ^= x.wrapping_mul(0xc7af_e638);
    x ^= x.wrapping_mul(0x8d22_f6e6);
    x
}

/// Owen-scrambled 1D Sobol / Van der Corput sequence (`dim 0`, exact 32-bit dyadic permutation).
/// `vdc(index).reverse_bits() == index`, so Laine-Karras operates directly on `index` before reversing!
#[inline]
pub const fn owen_sobol_dim0(index: u32, seed: u32) -> u32 {
    laine_karras_permutation(index, seed).reverse_bits()
}

/// Exact base-2 Sobol dimension 1 (`C_1` Pascal matrix) followed by Laine-Karras Owen scrambling.
#[inline]
pub const fn owen_sobol_dim1(mut index: u32, seed: u32) -> u32 {
    let mut r = 0u32;
    let mut c = 0x8000_0000u32;
    while index != 0 {
        if (index & 1) != 0 {
            r ^= c;
        }
        c ^= c >> 1;
        index >>= 1;
    }
    laine_karras_permutation(r.reverse_bits(), seed).reverse_bits()
}

/// Evaluates `QMC_SAMPLE` returning a 2D Owen-scrambled Sobol sample in `[0, 1)^2` with optional
/// plastic-constant (`R2`, Roberts 2018) spatiotemporal Cranley-Patterson blue-noise shift.
#[inline]
pub fn qmc_sample_2d(px: u32, py: u32, frame_id: u32, dim_seed: u32) -> [f32; 2] {
    // Integer spatial hash for per-pixel Owen scrambling seed + R2 golden/plastic-constant shift
    let pixel_hash = laine_karras_permutation(px.wrapping_mul(0x9E37_79B9) ^ py.wrapping_mul(0x85EB_CA6B), dim_seed);
    let idx = laine_karras_permutation(frame_id, pixel_hash ^ 0x1234_5678);
    let u0 = owen_sobol_dim0(idx, pixel_hash);
    let u1 = owen_sobol_dim1(idx, pixel_hash ^ 0xA5A5_5A5A);
    // Spatiotemporal R2 plastic-constant Cranley-Patterson shift in 32-bit unsigned wrapping
    // integer arithmetic (a1 = 2^32/p = 3242174889, a2 = 2^32/p^2 = 2447445414,
    // a3 = 2^32/p^3 = 1847521985), preserving full mantissa stratification at large (px, py).
    let sx_u = u0
        .wrapping_add(px.wrapping_mul(3_242_174_889))
        .wrapping_add(py.wrapping_mul(2_447_445_414));
    let sy_u = u1
        .wrapping_add(px.wrapping_mul(2_447_445_414))
        .wrapping_add(py.wrapping_mul(1_847_521_985));
    [
        (sx_u as f32) * (1.0 / 4_294_967_296.0),
        (sy_u as f32) * (1.0 / 4_294_967_296.0),
    ]
}

// ---- Generalized RIS Reservoir with Pairwise MIS & Shift-Map Jacobian (`RES_UPDATE_RIS`) --------

/// Streaming reservoir for generalized ReSTIR / RIS (Lin et al., SIGGRAPH 2022).
#[derive(Clone, Copy, Debug, Default)]
pub struct RisReservoir {
    /// Selected sample value/ID (`x`).
    pub y: f32,
    /// Target PDF `p_hat(y)` in the current pixel's domain.
    pub p_hat: f32,
    /// Running RIS weight sum `w_sum`.
    pub w_sum: f32,
    /// Number of candidate samples `m`.
    pub m: u32,
    /// Final unbiased contribution weight `W = w_sum / (m * p_hat)`.
    pub weight: f32,
}

impl RisReservoir {
    /// Updates reservoir with one candidate `cand_y` having target PDF `p_hat_cand`, source PDF
    /// `source_pdf`, MIS weight `mis_w`, and shift-map Jacobian determinant `jacobian`
    /// (`|det dT/dx|`), using uniform `u ∈ [0, 1)` (`OP_EXT::RES_UPDATE_RIS`).
    #[inline]
    pub fn update_ris(
        &mut self,
        cand_y: f32,
        p_hat_cand: f32,
        source_pdf: f32,
        mis_w: f32,
        jacobian: f32,
        u: f32,
    ) -> bool {
        self.m = self.m.saturating_add(1);
        let w = if source_pdf > 1.0e-30 {
            mis_w * p_hat_cand * jacobian.abs() / source_pdf
        } else {
            0.0
        };
        self.w_sum += w;
        if self.w_sum > 0.0 && u * self.w_sum < w {
            self.y = cand_y;
            self.p_hat = p_hat_cand;
            true
        } else {
            false
        }
    }

    /// Merges a neighbor reservoir `nb` shifted into this pixel's domain via shift-map Jacobian `jac`
    /// and pairwise MIS weight `mis_w`.
    #[inline]
    pub fn merge_neighbor(
        &mut self,
        nb: &RisReservoir,
        p_hat_in_dst: f32,
        jac: f32,
        mis_w: f32,
        u: f32,
    ) -> bool {
        self.m = self.m.saturating_add(nb.m);
        let w = mis_w * p_hat_in_dst * nb.weight * jac.abs();
        self.w_sum += w;
        if self.w_sum > 0.0 && u * self.w_sum < w {
            self.y = nb.y;
            self.p_hat = p_hat_in_dst;
            true
        } else {
            false
        }
    }

    #[inline]
    pub fn finalize(&mut self) {
        self.weight = if self.p_hat > 1.0e-30 { self.w_sum / self.p_hat } else { 0.0 };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qmc_owen_sobol_satisfies_exact_integer_0_m_2_net_stratification() {
        // Exact (0, m, 2)-net check for m = 8 (N = 256 samples):
        // Every dyadic elementary interval [a/2^k, (a+1)/2^k) x [b/2^(m-k), (b+1)/2^(m-k))
        // MUST contain EXACTLY 1 sample for every k in 0..=m!
        let m = 8u32;
        let n = 1usize << m;
        let s0 = 0x1357_9BDFu32;
        let s1 = 0x2468_ACE0u32;
        let mut pts = alloc::vec::Vec::with_capacity(n);
        for i in 0..n as u32 {
            pts.push((owen_sobol_dim0(i, s0), owen_sobol_dim1(i, s1)));
        }
        for k in 0..=m {
            let nx = 1usize << k;
            let ny = 1usize << (m - k);
            let mut counts = alloc::vec![0u32; nx * ny];
            for &(x, y) in &pts {
                let ix = if k == 0 { 0 } else { (x >> (32 - k)) as usize };
                let iy = if m == k { 0 } else { (y >> (32 - (m - k))) as usize };
                counts[ix * ny + iy] += 1;
            }
            for (cell, &c) in counts.iter().enumerate() {
                assert_eq!(c, 1, "failed exact (0,{m},2)-net at k={k} cell={cell}: count={c}");
            }
        }
    }

    #[test]
    fn generalized_ris_with_shift_map_jacobian_passes_unbiasedness_z_test() {
        // Integrate f(x) = x^2 on [0, 2] (exact integral = 8/3 = 2.6666667) via generalized RIS
        // shifting candidate domain u ∈ [0, 1] -> x = 2 * u (shift-map Jacobian |dx/du| = 2.0)
        // with pairwise balance-heuristic MIS across 2 proposal distributions!
        let exact_integral = 8.0f64 / 3.0;
        let n_trials = 40_000usize;
        let mut sum = 0.0f64;
        let mut sum_sq = 0.0f64;
        let mut rng = 0xDEAD_BEEF_CAFE_BABEu64;
        let mut next_f = || -> f32 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            ((rng >> 40) as f32) * (1.0 / 16_777_216.0)
        };

        for _ in 0..n_trials {
            let mut r = RisReservoir::default();
            // Candidate 1: from shifted domain u ∈ [0, 1], T(u) = 2*u, Jacobian = 2.0, p_src(u) = 1.0
            let u1 = next_f();
            let x1 = 2.0 * u1;
            let f1 = x1 * x1;
            let p_eff1 = 0.5; // p(x) = p_src(u) / |J| = 1 / 2
            // Candidate 2: linear proposal p2(x) = x / 2 on [0, 2] via inverse CDF x = 2*sqrt(u)
            let u2 = next_f();
            let x2 = 2.0 * u2.sqrt();
            let f2 = x2 * x2;
            let p_eff2 = 0.5 * x2;

            // Balance heuristic MIS weights: m_i(x) = p_i(x) / (p_1(x) + p_2(x))
            let mis1 = p_eff1 / (p_eff1 + 0.5 * x1);
            let mis2 = p_eff2 / (0.5 + p_eff2);

            r.update_ris(x1, f1, 1.0, mis1, 2.0, next_f());
            r.update_ris(x2, f2, p_eff2.max(1e-6), mis2, 1.0, next_f());
            r.finalize();
            let est = (r.p_hat * r.weight) as f64;
            sum += est;
            sum_sq += est * est;
        }
        let mean = sum / n_trials as f64;
        let var = (sum_sq / n_trials as f64 - mean * mean).max(0.0);
        let se = (var / n_trials as f64).sqrt();
        let z = (mean - exact_integral).abs() / se.max(1e-9);
        assert!(
            z <= 4.0,
            "generalized RIS failed unbiasedness z-test: mean={mean:.5} exact={exact_integral:.5} se={se:.5} z={z:.2}"
        );
    }
}
