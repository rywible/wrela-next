//! Spectral, Radiance Probe, and Moment-Based OIT Primitives (§6 #7–#9):
//! 7. Hero-Wavelength 4-Spectral Bundle (`OP_EXT::HERO_SPEC4`): 3-coeff sigmoid-poly albedo uplift,
//!    Sellmeier IOR dispersion, thin-film interference, Planckian glow, Wyman 3-lobe CMFs.
//! 8. Compact `5 x u32` (`20 B`) YCoCg-L1 + Anisotropic Spherical Gaussian (`SG_IRRAD`).
//! 9. 4-Moment Order-Independent Transparency (`OP_EXT::MBOIT4_ACCUM`, `OP_EXT::MBOIT4_RESOLVE`).

use crate::encode::{f16_bits_from_f32, f32_from_f16_bits};
use crate::eval_v5::{strict_cos_f32, strict_exp_f32};

// ---- #7: Hero-Wavelength 4-Spectral Bundle (`HERO_SPEC4`) ---------------------------------------

/// Stratifies 4 hero wavelengths in `[380, 700] nm` from a single QMC sample `u ∈ [0, 1)`.
#[inline]
pub fn hero_wavelengths_nm(u: f32) -> [f32; 4] {
    let mut out = [0.0f32; 4];
    for i in 0..4 {
        let mut s = u + (i as f32) * 0.25;
        if s >= 1.0 {
            s -= 1.0;
        }
        out[i] = 380.0 + 320.0 * s;
    }
    out
}

/// Jakob-Hanika (2019) smooth 3-coefficient sigmoid-polynomial spectral reflectance uplift `∈ (0, 1)`.
#[inline]
pub fn sigmoid_poly_reflectance(coeffs: [f32; 3], lambda_nm: f32) -> f32 {
    let x = (lambda_nm - 540.0) * (1.0 / 160.0);
    let p = (coeffs[0] * x + coeffs[1]) * x + coeffs[2];
    0.5 + 0.5 * p / sqrtf(1.0 + p * p)
}

/// Sellmeier-like Cauchy glass IOR dispersion at wavelength `lambda_nm` (`nm`).
#[inline]
pub fn sellmeier_ior_nm(ior_base: f32, abbe: f32, lambda_nm: f32) -> f32 {
    let um = lambda_nm * 1.0e-3;
    let disp = (ior_base - 1.0) / abbe.max(10.0);
    ior_base + disp * (0.345 / (um * um) - 1.0)
}

/// Wyman (2013) analytic piecewise-Gaussian CIE 1931 XYZ color matching functions at `lambda_nm`.
#[inline]
pub fn wyman_xyz_cmf(lambda_nm: f32) -> [f32; 3] {
    let t1 = (lambda_nm - 442.0) * if lambda_nm < 442.0 { 0.0624 } else { 0.0374 };
    let t2 = (lambda_nm - 599.8) * if lambda_nm < 599.8 { 0.0264 } else { 0.0323 };
    let t3 = (lambda_nm - 501.1) * if lambda_nm < 501.1 { 0.0490 } else { 0.0382 };
    let x = 0.362 * strict_exp_f32(-0.5 * t1 * t1)
        + 1.056 * strict_exp_f32(-0.5 * t2 * t2)
        - 0.065 * strict_exp_f32(-0.5 * t3 * t3);

    let u1 = (lambda_nm - 568.8) * if lambda_nm < 568.8 { 0.0213 } else { 0.0247 };
    let u2 = (lambda_nm - 530.9) * if lambda_nm < 530.9 { 0.0613 } else { 0.0322 };
    let y = 0.821 * strict_exp_f32(-0.5 * u1 * u1) + 0.286 * strict_exp_f32(-0.5 * u2 * u2);

    let v1 = (lambda_nm - 437.0) * if lambda_nm < 437.0 { 0.0845 } else { 0.0278 };
    let v2 = (lambda_nm - 459.0) * if lambda_nm < 459.0 { 0.0385 } else { 0.0725 };
    let z = 1.217 * strict_exp_f32(-0.5 * v1 * v1) + 0.681 * strict_exp_f32(-0.5 * v2 * v2);
    [x.max(0.0), y.max(0.0), z.max(0.0)]
}

/// Evaluates a 4-wavelength hero spectral bundle (`OP_EXT::HERO_SPEC4`) combining albedo uplift,
/// thin-film Airy interference (`film_nm`, `cos_theta`), and projects to linear sRGB.
pub fn eval_hero_spec4_rgb(
    u: f32,
    albedo_coeffs: [f32; 3],
    film_nm: f32,
    ior_film: f32,
    cos_theta: f32,
) -> [f32; 3] {
    let lambdas = hero_wavelengths_nm(u);
    let mut xyz = [0.0f32; 3];
    for &lam in &lambdas {
        let refl = sigmoid_poly_reflectance(albedo_coeffs, lam);
        let opd = 2.0 * ior_film * film_nm * cos_theta.clamp(0.0, 1.0);
        let phase = core::f32::consts::TAU * opd / lam;
        let airy = if film_nm > 1.0 { 0.5 + 0.5 * strict_cos_f32(phase) } else { 1.0 };
        let val = refl * (0.75 + 0.25 * airy);
        let cmf = wyman_xyz_cmf(lam);
        xyz[0] += val * cmf[0];
        xyz[1] += val * cmf[1];
        xyz[2] += val * cmf[2];
    }
    // Average across 4 hero wavelengths & convert CIE XYZ -> linear sRGB
    let norm = 0.25 * 3.0;
    let x = xyz[0] * norm;
    let y = xyz[1] * norm;
    let z = xyz[2] * norm;
    [
        (3.2406 * x - 1.5372 * y - 0.4986 * z).max(0.0),
        (-0.9689 * x + 1.8758 * y + 0.0415 * z).max(0.0),
        (0.0557 * x - 0.2040 * y + 1.0570 * z).max(0.0),
    ]
}

// ---- #8: Compact `5 x u32` (`20 B`) YCoCg-L1 + Anisotropic Spherical Gaussian (`SG_IRRAD`) ------

/// Compact `5 x u32` (`20 B`, 5.4x smaller than 27-scalar RGB L2 SH) radiance probe:
/// - `w[0..2]`: L1 luma (`4 x f16`: `Y0, Yx, Yy, Yz`)
/// - `w[2]`: L0 chroma (`2 x f16`: `Co, Cg`)
/// - `w[3]`: dominant SG lobe direction (octahedral `2 x i16`)
/// - `w[4]`: dominant SG lobe `(sharpness f16, amplitude f16)`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SgIrradProbe {
    pub words: [u32; 5],
}

impl SgIrradProbe {
    pub fn pack(y_l1: [f32; 4], co_cg: [f32; 2], sg_axis: [f32; 3], sg_sharpness: f32, sg_amp: f32) -> Self {
        let p2 = |a: f32, b: f32| -> u32 {
            (f16_bits_from_f32(a) as u32) | ((f16_bits_from_f32(b) as u32) << 16)
        };
        let oct = oct_encode_unit(sg_axis);
        let oct_u32 = ((oct[0] as u16) as u32) | (((oct[1] as u16) as u32) << 16);
        Self {
            words: [
                p2(y_l1[0], y_l1[1]),
                p2(y_l1[2], y_l1[3]),
                p2(co_cg[0], co_cg[1]),
                oct_u32,
                p2(sg_sharpness.max(0.0), sg_amp.max(0.0)),
            ],
        }
    }

    /// Evaluates diffuse + glossy Spherical Gaussian irradiance (`SG_IRRAD`, zero negative ringing).
    pub fn eval_rgb(self, n: [f32; 3], r_dir: [f32; 3], roughness: f32) -> [f32; 3] {
        let u2 = |w: u32| -> (f32, f32) {
            (f32_from_f16_bits((w & 0xFFFF) as u16), f32_from_f16_bits((w >> 16) as u16))
        };
        let (y0, yx) = u2(self.words[0]);
        let (yy, yz) = u2(self.words[1]);
        let (co, cg) = u2(self.words[2]);
        let axis = oct_decode_unit([(self.words[3] & 0xFFFF) as i16, (self.words[3] >> 16) as i16]);
        let (sharp, amp) = u2(self.words[4]);

        // Positive L1 luma irradiance + closed-form SG glossy lobe convolution!
        let y_diff = (y0 + yx * n[0] + yy * n[1] + yz * n[2]).max(0.0);
        let alpha2 = (roughness * roughness).max(0.02);
        let brdf_sharp = 2.0 / alpha2;
        let eff_sharp = (sharp * brdf_sharp) / (sharp + brdf_sharp).max(1.0e-4);
        let ndr = (axis[0] * r_dir[0] + axis[1] * r_dir[1] + axis[2] * r_dir[2]).clamp(-1.0, 1.0);
        let sg_glossy = amp * strict_exp_f32(eff_sharp * (ndr - 1.0));

        let y_tot = y_diff + sg_glossy;
        // YCoCg -> RGB clamped strictly non-negative (zero SH ringing!)
        let tmp = y_tot - cg;
        [(tmp + co).max(0.0), (y_tot + cg).max(0.0), (tmp - co).max(0.0)]
    }
}

#[inline]
fn oct_encode_unit(v: [f32; 3]) -> [i16; 2] {
    let l1 = (v[0].abs() + v[1].abs() + v[2].abs()).max(1.0e-20);
    let mut ox = v[0] / l1;
    let mut oy = v[1] / l1;
    if v[2] < 0.0 {
        let nx = (1.0 - oy.abs()) * if ox >= 0.0 { 1.0 } else { -1.0 };
        let ny = (1.0 - ox.abs()) * if oy >= 0.0 { 1.0 } else { -1.0 };
        ox = nx;
        oy = ny;
    }
    [(ox.clamp(-1.0, 1.0) * 32767.0) as i16, (oy.clamp(-1.0, 1.0) * 32767.0) as i16]
}

#[inline]
fn oct_decode_unit(o: [i16; 2]) -> [f32; 3] {
    let ox = (o[0] as f32) * (1.0 / 32767.0);
    let oy = (o[1] as f32) * (1.0 / 32767.0);
    let oz = 1.0 - ox.abs() - oy.abs();
    let (x, y) = if oz < 0.0 {
        (
            (1.0 - oy.abs()) * if ox >= 0.0 { 1.0 } else { -1.0 },
            (1.0 - ox.abs()) * if oy >= 0.0 { 1.0 } else { -1.0 },
        )
    } else {
        (ox, oy)
    };
    let inv = 1.0 / sqrtf(x * x + y * y + oz * oz).max(1.0e-20);
    [x * inv, y * inv, oz * inv]
}

// ---- #9: 4-Moment OIT / Transmittance (`MBOIT4_ACCUM`, `MBOIT4_RESOLVE`) ------------------------

/// 4-moment optical-depth accumulator (`16 B/px` moments `b[1..=4]` + `b0`) for order-independent
/// glass and media transmittance (Münstermann et al. I3D 2018).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Mboit4Moments {
    pub b0: f32,
    pub b: [f32; 4],
}

impl Mboit4Moments {
    /// Accumulates one transmissive fragment at normalized depth `z ∈ [-1, 1]` with optical depth
    /// `absorb = -ln(transmittance)` (`OP_EXT::MBOIT4_ACCUM`). Strictly order-independent!
    #[inline]
    pub fn accum(&mut self, z: f32, absorb: f32) {
        let a = absorb.max(0.0);
        let z2 = z * z;
        self.b0 += a;
        self.b[0] += a * z;
        self.b[1] += a * z2;
        self.b[2] += a * z2 * z;
        self.b[3] += a * z2 * z2;
    }

    /// Reconstructs transmittance `T(z)` in `[0, 1]` at query depth `z ∈ [-1, 1]` via closed-form
    /// 4-moment Hamburger moment inversion (`OP_EXT::MBOIT4_RESOLVE`).
    pub fn resolve_transmittance(self, z: f32) -> f32 {
        if self.b0 <= 1.0e-6 {
            return 1.0;
        }
        // Normalize moments & apply small Hamburger bias for numerical stability.
        let bias = 3.0e-5f32;
        let inv0 = 1.0 / self.b0;
        let b1 = self.b[0] * inv0 * (1.0 - bias);
        let b2 = self.b[1] * inv0 * (1.0 - bias) + bias * 0.5;
        let b3 = self.b[2] * inv0 * (1.0 - bias);
        let b4 = self.b[3] * inv0 * (1.0 - bias) + bias * 0.5;

        // Solve 3x3 Hankel Cholesky system for quadratic polynomial roots `(z2, z3)`
        let l21 = b1;
        let d22 = (b2 - l21 * l21).max(1.0e-6);
        let l31 = b2;
        let l32 = (b3 - l31 * l21) / d22;
        let d33 = (b4 - l31 * l31 - l32 * l32 * d22).max(1.0e-6);

        // Solve L * y = [1, z, z^2]
        let y0 = 1.0;
        let y1 = z - l21 * y0;
        let y2 = z * z - l31 * y0 - l32 * y1;

        // Solve D * u = y and L^T * c = u
        let u0 = y0;
        let u1 = y1 / d22;
        let u2 = y2 / d33;
        let c2 = u2;
        let c1 = u1 - l32 * c2;
        let c0 = u0 - l21 * c1 - l31 * c2;

        // Roots of `c2 * t^2 + c1 * t + c0 = 0` (preserving `c2`'s sign!)
        let w = if c2.abs() < 1.0e-8 {
            // Degenerate linear polynomial: single mass at `r = -c0 / c1`.
            if c1.abs() < 1.0e-8 {
                if z > b1 { 1.0 } else { 0.0 }
            } else {
                let r = -c0 / c1;
                if z < r { 0.0 } else { 1.0 }
            }
        } else {
            let disc = sqrtf((c1 * c1 - 4.0 * c2 * c0).max(0.0));
            let denom = 2.0 * c2;
            let mut r0 = (-c1 - disc) / denom;
            let mut r1 = (-c1 + disc) / denom;
            if r0 > r1 {
                core::mem::swap(&mut r0, &mut r1);
            }
            // Exact closed-form 3-point Hamburger Vandermonde weight inversion
            // (Münstermann et al., I3D 2018, Alg. 1):
            // `[1, 1, 1; z, r0, r1; z^2, r0^2, r1^2] * [w_z, w_0, w_1]^T = [1, b1, b2]^T`.
            if z <= r0 {
                0.0
            } else if z >= r1 {
                1.0
            } else {
                let d0 = (r0 - z) * (r0 - r1);
                let w0 = if d0.abs() > 1.0e-8 {
                    (b2 - (z + r1) * b1 + z * r1) / d0
                } else {
                    0.5
                };
                w0.clamp(0.0, 1.0)
            }
        };
        strict_exp_f32(-(self.b0 * w)).clamp(0.0, 1.0)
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
    fn hero_spec4_sg_irrad_and_mboit4_pass_physical_checks() {
        // 1. HERO_SPEC4 returns finite non-negative RGB and disperses IOR across wavelengths.
        let rgb = eval_hero_spec4_rgb(0.37, [0.0, 0.0, 0.0], 420.0, 1.38, 0.8);
        for c in rgb {
            assert!(c.is_finite() && c >= 0.0);
        }
        assert!(sellmeier_ior_nm(1.5, 60.0, 400.0) > sellmeier_ior_nm(1.5, 60.0, 680.0));

        // 2. SG_IRRAD packs in 20 B (5 x u32) and produces strictly non-negative radiance (no SH ringing).
        let probe = SgIrradProbe::pack([1.0, 0.4, 0.2, 0.1], [0.1, -0.05], [0.0, 1.0, 0.0], 16.0, 2.0);
        assert_eq!(core::mem::size_of_val(&probe.words), 20);
        let c_up = probe.eval_rgb([0.0, 1.0, 0.0], [0.0, 1.0, 0.0], 0.25);
        let c_dn = probe.eval_rgb([0.0, -1.0, 0.0], [0.0, -1.0, 0.0], 0.25);
        assert!(c_up[0] > c_dn[0] && c_dn[0] >= 0.0 && c_dn[1] >= 0.0 && c_dn[2] >= 0.0);

        // 3. MBOIT4 is strictly order-independent and monotonic in depth z.
        let mut m_ab = Mboit4Moments::default();
        m_ab.accum(-0.5, 0.6);
        m_ab.accum(0.4, 0.8);
        let mut m_ba = Mboit4Moments::default();
        m_ba.accum(0.4, 0.8);
        m_ba.accum(-0.5, 0.6);
        assert_eq!(m_ab, m_ba);
        let t_front = m_ab.resolve_transmittance(-0.9);
        let t_mid = m_ab.resolve_transmittance(0.0);
        let t_back = m_ab.resolve_transmittance(0.9);
        assert!(t_front >= t_mid && t_mid >= t_back && t_front <= 1.0 && t_back > 0.0);
    }
}
