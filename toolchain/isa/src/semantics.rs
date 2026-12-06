//! Unified IEEE-754 / WGSL scalar and filter-width semantics for Tape ISA v5 (`spec.rs` §5.4).
//!
//! Every target (Rust spec evaluator, Core WebGPU WGSL VM, WASM-SIMD128 VM, WASM Micro-JIT,
//! and Lean 4 oracle) shares these exact edge-case contracts.

/// Unified division denominator floor (`abs(b) < 1e-30 ? 0.0 : a / b`, finite, zero sign-flip).
/// Replaces the 4 conflicting legacy `DIV` thresholds (`0.0`, `1e-30`, `1e-20`, `1e-8`).
pub const DIV_EPS: f32 = 1.0e-30;

/// Unified Tape `DIV` rule: returns `0.0` when `|b| < 1e-30`, otherwise `a / b`.
#[inline]
pub fn tape_div(a: f32, b: f32) -> f32 {
    if b.abs() < DIV_EPS { 0.0 } else { a / b }
}

/// Deterministic `@strict` / `@deterministic` minimum matching `select(b, a, a < b)`.
#[inline]
pub fn tape_min_strict(a: f32, b: f32) -> f32 {
    if a < b { a } else { b }
}

/// Deterministic `@strict` / `@deterministic` maximum matching `select(b, a, a > b)`.
#[inline]
pub fn tape_max_strict(a: f32, b: f32) -> f32 {
    if a > b { a } else { b }
}

/// Exact first-order Algebra 7 filter-width propagation for `atan2(y, x)` (`d/dy = x/r^2`, `d/dx = -y/r^2`).
#[inline]
pub fn tape_atan2_width(y: f32, x: f32, wy: f32, wx: f32) -> f32 {
    let r2 = y * y + x * x;
    if r2 > 1.0e-12 {
        let dw = (x.abs() * wy + y.abs() * wx) / r2;
        if dw < core::f32::consts::TAU { dw } else { core::f32::consts::TAU }
    } else {
        0.0
    }
}

/// Exact first-order Algebra 7 filter-width propagation for component `lane` (`0..=2`) of `normalize(u)`:
/// `d(u_k / |u|)/du_i = (delta_{ki} - n_k * n_i) / |u|`.
#[inline]
pub fn tape_norm3_width(u: [f32; 3], uw: [f32; 3], lane: u32) -> f32 {
    let d2 = u[0] * u[0] + u[1] * u[1] + u[2] * u[2];
    if d2 <= 1.0e-12 {
        return 0.0;
    }
    let l = libm_sqrtf_fallback(d2);
    let inv = 1.0 / l;
    let nx = u[0] * inv;
    let ny = u[1] * inv;
    let nz = u[2] * inv;
    let raw = if lane == 0 {
        ((1.0 - nx * nx).abs() * uw[0] + (nx * ny).abs() * uw[1] + (nx * nz).abs() * uw[2]) * inv
    } else if lane == 1 {
        ((ny * nx).abs() * uw[0] + (1.0 - ny * ny).abs() * uw[1] + (ny * nz).abs() * uw[2]) * inv
    } else {
        ((nz * nx).abs() * uw[0] + (nz * ny).abs() * uw[1] + (1.0 - nz * nz).abs() * uw[2]) * inv
    };
    if raw < 2.0 { raw } else { 2.0 }
}

/// `#![no_std]`-compatible IEEE-754 `sqrt(x)` for `x >= 0`.
#[inline]
fn libm_sqrtf_fallback(x: f32) -> f32 {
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
        y = 0.5 * (y + x / y);
        y = 0.5 * (y + x / y);
        y = 0.5 * (y + x / y);
        y = 0.5 * (y + x / y);
        y
    }
}
