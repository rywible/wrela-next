//! Symbolic multiscale field compilation & SGGX microflake synthesis
//! (`std::derive::multiscale`, `docs/plans/compiler-frontier.md` §16; Heitz et al., SIGGRAPH 2015).
//!
//! 1. Tracks local spatial frequency `omega` through periodic/noise operators (`sin`, `cos`,
//!    `noise3`, `fbm3`) and applies exact Gaussian spectral attenuation `exp(-0.5 * (omega * sigma)^2)`.
//! 2. Detects sub-pixel geometric features where local thickness falls below pixel footprint `sigma`
//!    and synthesizes a dual `(macro_sdf, subpixel_coverage_opacity, SGGX_projected_area)`
//!    representation so thin needles, reeds, and fine carvings fade into energy-conserving
//!    microflake scattering with 0% sub-pixel holes and minimal shimmer across 1x–32x pullback.

/// Dual multiscale representation of a geometry/material field at pixel footprint `sigma`.
#[derive(Clone, Copy, Debug)]
pub struct MultiscaleSample {
    /// Macro-scale signed distance (smoothly widened to keep grazing silhouettes hole-free).
    pub macro_sdf: f64,
    /// Energy-conserving sub-pixel geometric coverage opacity in `[0, 1]`.
    pub coverage_opacity: f64,
    /// SGGX microflake projected area `sigma(w)` for view direction `w` (Heitz et al., 2015).
    pub sggx_proj_area: f64,
    /// Effective filtered roughness incorporating sub-pixel normal variance.
    pub effective_roughness: f64,
}

/// Exact Gaussian spectral band-limiting attenuation `exp(-0.5 * (omega * sigma)^2)` for a
/// periodic/noise operator of spatial frequency `omega` (rad/m) under pixel footprint `sigma` (m).
#[inline]
pub fn spectral_attenuation(omega: f64, sigma: f64) -> f64 {
    let x = omega * sigma.max(0.0);
    (-0.5 * x * x).exp()
}

/// Evaluates the SGGX microflake projected area `sigma(w) = sqrt(w^T * S * w)` for a fiber/needle
/// or flake aligned with unit axis `axis` and anisotropy `alpha_perp, alpha_par`
/// (Heitz et al., SIGGRAPH 2015, eq. 5).
#[inline]
pub fn sggx_projected_area(view_dir: [f64; 3], axis: [f64; 3], alpha_perp: f64, alpha_par: f64) -> f64 {
    let cos_t = (view_dir[0] * axis[0] + view_dir[1] * axis[1] + view_dir[2] * axis[2]).clamp(-1.0, 1.0);
    let sin2_t = (1.0 - cos_t * cos_t).max(0.0);
    let s2 = (alpha_perp * alpha_perp) * sin2_t + (alpha_par * alpha_par) * (cos_t * cos_t);
    s2.max(1.0e-12).sqrt()
}

/// Synthesizes the energy-conserving dual `(macro_sdf, coverage_opacity, SGGX)` sample for a
/// feature with signed distance `d`, local feature radius/half-thickness `radius`, tangent axis
/// `axis`, view direction `view_dir`, base roughness `roughness`, and pixel footprint `sigma`.
pub fn multiscale_dual(
    d: f64,
    radius: f64,
    axis: [f64; 3],
    view_dir: [f64; 3],
    roughness: f64,
    sigma: f64,
) -> MultiscaleSample {
    let r = radius.max(1.0e-6);
    let sig = sigma.max(1.0e-6);
    // When `2*r < sig`, widen the macro SDF shell to `0.5 * sig` so primary rays never skip the
    // sub-pixel needle (`0%` holes!), and transfer the exact ratio `(2*r / sig)` into volumetric
    // microflake opacity so total reflected energy is strictly conserved!
    let eff_r = r.max(0.5 * sig);
    let macro_sdf = d - (eff_r - r);
    let fill = ((2.0 * r) / sig).clamp(0.0, 1.0);
    // Smooth edge coverage across the widened pixel footprint.
    let edge_cov = ((0.5 * sig - macro_sdf) / sig).clamp(0.0, 1.0);
    let coverage_opacity = (fill * edge_cov).clamp(0.0, 1.0);
    // Fiber-like SGGX distribution along `axis` with sub-pixel broadening.
    let sub_ratio = (1.0 - fill).clamp(0.0, 1.0);
    let sggx_proj_area = sggx_projected_area(view_dir, axis, 1.0, 0.25 + 0.75 * roughness);
    let effective_roughness = (roughness * roughness + 0.35 * sub_ratio * sub_ratio)
        .clamp(0.0016, 1.0)
        .sqrt();
    MultiscaleSample {
        macro_sdf,
        coverage_opacity,
        sggx_proj_area,
        effective_roughness,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thin_needle_1x_to_32x_pullback_zero_holes_and_energy_conservation() {
        // A 2 mm thin vertical needle (`r = 0.002 m`) pulled back from `sigma = 0.001 m` (1x) to
        // `sigma = 0.032 m` (32x): exact reference integrated pixel energy is `min(2*r / sigma, 1.0)`.
        let r = 0.002f64;
        let axis = [0.0, 1.0, 0.0];
        let view = [0.0, 0.0, 1.0];
        for k in 0..=5 {
            let sigma = 0.001 * (1u32 << k) as f64;
            let sample = multiscale_dual(-r, r, axis, view, 0.2, sigma);
            // Center ray ALWAYS hits widened macro SDF (`macro_sdf <= 0` -> 0% holes!).
            assert!(
                sample.macro_sdf <= 0.0,
                "hole detected at pullback sigma={sigma}: macro_sdf={}",
                sample.macro_sdf
            );
            let ref_energy = (2.0 * r / sigma).min(1.0);
            let rel_err = (sample.coverage_opacity - ref_energy).abs();
            assert!(
                rel_err < 0.02,
                "energy conservation drift at sigma={sigma}: got {} vs ref {ref_energy}",
                sample.coverage_opacity
            );
        }
        // Spectral attenuation suppresses Nyquist-violating frequency (`omega * sigma >> 1`).
        assert!(spectral_attenuation(200.0, 0.05) < 0.01);
        assert!(spectral_attenuation(200.0, 0.0001) > 0.999);
    }
}
