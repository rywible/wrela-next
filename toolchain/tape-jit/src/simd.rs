//! Unified 4-wide explicit WASM-SIMD128 (`core::arch::wasm32::f32x4_*` with scalar fallback on
//! non-SIMD128 targets) multi-algebra CPU Tape v4-C VM executing compact 32-bit `ZkTapePacket`s
//! across 4 spatial points in lockstep, plus sound interval (`[lo, hi]`) and forward-mode
//! tetrahedral gradient (`(val, dx, dy, dz)`) algebras.

use crate::{
    C_ABS, C_ADD, C_ADD_C, C_BOX_AX, C_CONST, C_COPY, C_COS, C_FMA, C_LEN2, C_LEN3, C_MAX, C_MIN,
    C_MUL, C_MUL_C, C_NEG, C_NOP, C_SIN, C_SMAX, C_SMIN, C_SQRT, C_SUB, C_X, C_Y, C_Z,
    ZkTapePacket, decode_fmt_i, decode_fmt_s, sqrt_f32,
};

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
use crate::{C_DIV, sin_f32};

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod wasm_simd {
    use core::arch::wasm32::{
        f32x4, f32x4_abs, f32x4_add, f32x4_convert_i32x4, f32x4_div, f32x4_extract_lane, f32x4_ge,
        f32x4_gt, f32x4_lt, f32x4_max, f32x4_min, f32x4_mul, f32x4_neg, f32x4_splat, f32x4_sqrt,
        f32x4_sub, i32x4_trunc_sat_f32x4, v128, v128_bitselect,
    };

    use crate::{
        C_ABS, C_ADD, C_ADD_C, C_BOX_AX, C_CONST, C_COPY, C_COS, C_DIV, C_FMA, C_LEN2, C_LEN3,
        C_MAX, C_MIN, C_MUL, C_MUL_C, C_NEG, C_NOP, C_SIN, C_SMAX, C_SMIN, C_SQRT, C_SUB, C_X,
        C_Y, C_Z, ZkTapePacket, decode_fmt_i, decode_fmt_s,
    };

    #[inline]
    fn smin_v128(a: v128, b: v128, k: f32) -> v128 {
        let mn = f32x4_min(a, b);
        if k <= 1.0e-8 {
            return mn;
        }
        let kv = f32x4_splat(k);
        let inv_k = f32x4_splat(1.0 / k);
        let zero = f32x4_splat(0.0);
        let h = f32x4_mul(f32x4_max(f32x4_sub(kv, f32x4_abs(f32x4_sub(a, b))), zero), inv_k);
        let corr = f32x4_mul(f32x4_splat(0.25 * k), f32x4_mul(h, h));
        f32x4_sub(mn, corr)
    }

    #[inline]
    fn sin_v128(x: v128) -> v128 {
        let two_pi = f32x4_splat(core::f32::consts::TAU);
        let inv_two_pi = f32x4_splat(1.0 / core::f32::consts::TAU);
        let pi = f32x4_splat(core::f32::consts::PI);
        let neg_pi = f32x4_splat(-core::f32::consts::PI);
        let half_pi = f32x4_splat(core::f32::consts::FRAC_PI_2);
        let neg_half_pi = f32x4_splat(-core::f32::consts::FRAC_PI_2);
        let k = f32x4_convert_i32x4(i32x4_trunc_sat_f32x4(f32x4_add(
            f32x4_mul(x, inv_two_pi),
            f32x4_splat(0.5),
        )));
        let mut r = f32x4_sub(x, f32x4_mul(k, two_pi));
        r = v128_bitselect(f32x4_sub(r, two_pi), r, f32x4_gt(r, pi));
        r = v128_bitselect(f32x4_add(r, two_pi), r, f32x4_lt(r, neg_pi));
        r = v128_bitselect(f32x4_sub(pi, r), r, f32x4_gt(r, half_pi));
        r = v128_bitselect(f32x4_sub(neg_pi, r), r, f32x4_lt(r, neg_half_pi));
        let r2 = f32x4_mul(r, r);
        let p = f32x4_add(
            f32x4_splat(0.008333334),
            f32x4_mul(r2, f32x4_splat(-0.0001984127)),
        );
        let q = f32x4_add(f32x4_splat(-0.16666667), f32x4_mul(r2, p));
        f32x4_mul(r, f32x4_add(f32x4_splat(1.0), f32x4_mul(r2, q)))
    }

    pub fn eval_packet_4_simd(
        pkt: &ZkTapePacket,
        px: [f32; 4],
        py: [f32; 4],
        pz: [f32; 4],
    ) -> [f32; 4] {
        let zero = f32x4_splat(0.0);
        let eps = f32x4_splat(wrela_isa::DIV_EPS);
        let vx = f32x4(px[0], px[1], px[2], px[3]);
        let vy = f32x4(py[0], py[1], py[2], py[3]);
        let vz = f32x4(pz[0], pz[1], pz[2], pz[3]);
        let consts = pkt.consts.as_slice();
        let mut r = [zero; 32];
        for &word in &pkt.ops {
            let op = word & 0x7F;
            if op == C_NOP {
                break;
            }
            let dst = ((word >> 7) & 31) as usize;
            let a = ((word >> 13) & 31) as usize;
            let ra = r[a];
            let val = match op {
                C_X => f32x4_sub(vx, f32x4_splat(decode_fmt_i(word, consts))),
                C_Y => f32x4_sub(vy, f32x4_splat(decode_fmt_i(word, consts))),
                C_Z => f32x4_sub(vz, f32x4_splat(decode_fmt_i(word, consts))),
                C_CONST => f32x4_splat(decode_fmt_i(word, consts)),
                C_ADD => f32x4_add(ra, r[((word >> 19) & 31) as usize]),
                C_SUB => f32x4_sub(ra, r[((word >> 19) & 31) as usize]),
                C_MUL => f32x4_mul(ra, r[((word >> 19) & 31) as usize]),
                C_DIV => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let ok = f32x4_ge(f32x4_abs(rb), eps);
                    let safe_b = v128_bitselect(rb, f32x4_splat(1.0), ok);
                    v128_bitselect(f32x4_div(ra, safe_b), zero, ok)
                }
                C_MIN => f32x4_min(ra, r[((word >> 19) & 31) as usize]),
                C_MAX => f32x4_max(ra, r[((word >> 19) & 31) as usize]),
                C_SMIN => smin_v128(ra, r[((word >> 19) & 31) as usize], decode_fmt_s(word, consts)),
                C_SMAX => f32x4_neg(smin_v128(
                    f32x4_neg(ra),
                    f32x4_neg(r[((word >> 19) & 31) as usize]),
                    decode_fmt_s(word, consts),
                )),
                C_NEG => f32x4_neg(ra),
                C_ABS => f32x4_abs(ra),
                C_SQRT => f32x4_sqrt(f32x4_max(ra, zero)),
                C_SIN => sin_v128(ra),
                C_COS => sin_v128(f32x4_add(ra, f32x4_splat(core::f32::consts::FRAC_PI_2))),
                C_COPY => ra,
                C_ADD_C => f32x4_add(ra, f32x4_splat(decode_fmt_i(word, consts))),
                C_MUL_C => f32x4_mul(ra, f32x4_splat(decode_fmt_i(word, consts))),
                C_BOX_AX => f32x4_sub(f32x4_abs(ra), f32x4_splat(decode_fmt_i(word, consts))),
                C_LEN2 => {
                    let rb = r[((word >> 19) & 31) as usize];
                    f32x4_sqrt(f32x4_add(f32x4_mul(ra, ra), f32x4_mul(rb, rb)))
                }
                C_LEN3 => {
                    let ry = r[(a + 1) & 31];
                    let rz = r[(a + 2) & 31];
                    let s2 = f32x4_add(
                        f32x4_add(f32x4_mul(ra, ra), f32x4_mul(ry, ry)),
                        f32x4_mul(rz, rz),
                    );
                    f32x4_sqrt(s2)
                }
                C_FMA => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let t = ((word >> 25) & 31) as usize;
                    f32x4_add(f32x4_mul(ra, rb), r[t])
                }
                _ => zero,
            };
            r[dst] = val;
        }
        let out = r[(pkt.out_reg & 31) as usize];
        [
            f32x4_extract_lane::<0>(out),
            f32x4_extract_lane::<1>(out),
            f32x4_extract_lane::<2>(out),
            f32x4_extract_lane::<3>(out),
        ]
    }
}

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
#[inline]
fn smin4(a: [f32; 4], b: [f32; 4], k: f32) -> [f32; 4] {
    if k <= 1.0e-8 {
        return [a[0].min(b[0]), a[1].min(b[1]), a[2].min(b[2]), a[3].min(b[3])];
    }
    let inv_k = 1.0 / k;
    let mut out = [0.0f32; 4];
    for i in 0..4 {
        let h = (k - (a[i] - b[i]).abs()).max(0.0) * inv_k;
        out[i] = a[i].min(b[i]) - 0.25 * h * h * k;
    }
    out
}

/// Evaluates a verified compact 32-bit Tape ISA v4-C packet at 4 points simultaneously
/// (`px`, `py`, `pz`), executing explicit `core::arch::wasm32::f32x4_*` SIMD128 intrinsics on
/// `wasm32 +simd128` targets and an exact bit-compatible scalar fallback elsewhere.
pub fn eval_packet_4(pkt: &ZkTapePacket, px: [f32; 4], py: [f32; 4], pz: [f32; 4]) -> [f32; 4] {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        wasm_simd::eval_packet_4_simd(pkt, px, py, pz)
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let consts = pkt.consts.as_slice();
        let mut r = [[0.0f32; 4]; 32];
        for &word in &pkt.ops {
            let op = word & 0x7F;
            if op == C_NOP {
                break;
            }
            let dst = ((word >> 7) & 31) as usize;
            let a = ((word >> 13) & 31) as usize;
            let ra = r[a];
            let val = match op {
                C_X => {
                    let imm = decode_fmt_i(word, consts);
                    [px[0] - imm, px[1] - imm, px[2] - imm, px[3] - imm]
                }
                C_Y => {
                    let imm = decode_fmt_i(word, consts);
                    [py[0] - imm, py[1] - imm, py[2] - imm, py[3] - imm]
                }
                C_Z => {
                    let imm = decode_fmt_i(word, consts);
                    [pz[0] - imm, pz[1] - imm, pz[2] - imm, pz[3] - imm]
                }
                C_CONST => [decode_fmt_i(word, consts); 4],
                C_ADD => {
                    let rb = r[((word >> 19) & 31) as usize];
                    [ra[0] + rb[0], ra[1] + rb[1], ra[2] + rb[2], ra[3] + rb[3]]
                }
                C_SUB => {
                    let rb = r[((word >> 19) & 31) as usize];
                    [ra[0] - rb[0], ra[1] - rb[1], ra[2] - rb[2], ra[3] - rb[3]]
                }
                C_MUL => {
                    let rb = r[((word >> 19) & 31) as usize];
                    [ra[0] * rb[0], ra[1] * rb[1], ra[2] * rb[2], ra[3] * rb[3]]
                }
                C_DIV => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let mut o = [0.0f32; 4];
                    for i in 0..4 {
                        o[i] = wrela_isa::tape_div(ra[i], rb[i]);
                    }
                    o
                }
                C_MIN => {
                    let rb = r[((word >> 19) & 31) as usize];
                    [ra[0].min(rb[0]), ra[1].min(rb[1]), ra[2].min(rb[2]), ra[3].min(rb[3])]
                }
                C_MAX => {
                    let rb = r[((word >> 19) & 31) as usize];
                    [ra[0].max(rb[0]), ra[1].max(rb[1]), ra[2].max(rb[2]), ra[3].max(rb[3])]
                }
                C_SMIN => smin4(ra, r[((word >> 19) & 31) as usize], decode_fmt_s(word, consts)),
                C_SMAX => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let neg = smin4(
                        [-ra[0], -ra[1], -ra[2], -ra[3]],
                        [-rb[0], -rb[1], -rb[2], -rb[3]],
                        decode_fmt_s(word, consts),
                    );
                    [-neg[0], -neg[1], -neg[2], -neg[3]]
                }
                C_NEG => [-ra[0], -ra[1], -ra[2], -ra[3]],
                C_ABS => [ra[0].abs(), ra[1].abs(), ra[2].abs(), ra[3].abs()],
                C_SQRT => [
                    sqrt_f32(ra[0].max(0.0)),
                    sqrt_f32(ra[1].max(0.0)),
                    sqrt_f32(ra[2].max(0.0)),
                    sqrt_f32(ra[3].max(0.0)),
                ],
                C_SIN => [sin_f32(ra[0]), sin_f32(ra[1]), sin_f32(ra[2]), sin_f32(ra[3])],
                C_COS => [
                    sin_f32(ra[0] + core::f32::consts::FRAC_PI_2),
                    sin_f32(ra[1] + core::f32::consts::FRAC_PI_2),
                    sin_f32(ra[2] + core::f32::consts::FRAC_PI_2),
                    sin_f32(ra[3] + core::f32::consts::FRAC_PI_2),
                ],
                C_COPY => ra,
                C_ADD_C => {
                    let imm = decode_fmt_i(word, consts);
                    [ra[0] + imm, ra[1] + imm, ra[2] + imm, ra[3] + imm]
                }
                C_MUL_C => {
                    let imm = decode_fmt_i(word, consts);
                    [ra[0] * imm, ra[1] * imm, ra[2] * imm, ra[3] * imm]
                }
                C_BOX_AX => {
                    let imm = decode_fmt_i(word, consts);
                    [
                        ra[0].abs() - imm,
                        ra[1].abs() - imm,
                        ra[2].abs() - imm,
                        ra[3].abs() - imm,
                    ]
                }
                C_LEN2 => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let mut o = [0.0f32; 4];
                    for i in 0..4 {
                        o[i] = sqrt_f32(ra[i] * ra[i] + rb[i] * rb[i]);
                    }
                    o
                }
                C_LEN3 => {
                    let ry = r[(a + 1) & 31];
                    let rz = r[(a + 2) & 31];
                    let mut o = [0.0f32; 4];
                    for i in 0..4 {
                        o[i] = sqrt_f32(ra[i] * ra[i] + ry[i] * ry[i] + rz[i] * rz[i]);
                    }
                    o
                }
                C_FMA => {
                    let rb = r[((word >> 19) & 31) as usize];
                    let t = ((word >> 25) & 31) as usize;
                    let rt = r[t];
                    [
                        ra[0] * rb[0] + rt[0],
                        ra[1] * rb[1] + rt[1],
                        ra[2] * rb[2] + rt[2],
                        ra[3] * rb[3] + rt[3],
                    ]
                }
                _ => [0.0f32; 4],
            };
            r[dst] = val;
        }
        r[(pkt.out_reg & 31) as usize]
    }
}

/// Evaluates sound interval bounds `[lo, hi]` for a compact 32-bit Tape ISA v4-C packet over an
/// axis-aligned box `[lo_xyz, hi_xyz]` (Algebra 2 on CPU).
pub fn eval_packet_interval(pkt: &ZkTapePacket, lo_xyz: [f32; 3], hi_xyz: [f32; 3]) -> [f32; 2] {
    let consts = pkt.consts.as_slice();
    let mut r = [[0.0f32; 2]; 32];
    for &word in &pkt.ops {
        let op = word & 0x7F;
        if op == C_NOP {
            break;
        }
        let dst = ((word >> 7) & 31) as usize;
        let a = ((word >> 13) & 31) as usize;
        let [al, ah] = r[a];
        let val = match op {
            C_X => {
                let imm = decode_fmt_i(word, consts);
                [lo_xyz[0] - imm, hi_xyz[0] - imm]
            }
            C_Y => {
                let imm = decode_fmt_i(word, consts);
                [lo_xyz[1] - imm, hi_xyz[1] - imm]
            }
            C_Z => {
                let imm = decode_fmt_i(word, consts);
                [lo_xyz[2] - imm, hi_xyz[2] - imm]
            }
            C_CONST => {
                let imm = decode_fmt_i(word, consts);
                [imm, imm]
            }
            C_ADD => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                [al + bl, ah + bh]
            }
            C_SUB => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                [al - bh, ah - bl]
            }
            C_MUL => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                let p0 = al * bl;
                let p1 = al * bh;
                let p2 = ah * bl;
                let p3 = ah * bh;
                [p0.min(p1).min(p2).min(p3), p0.max(p1).max(p2).max(p3)]
            }
            C_MIN => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                [al.min(bl), ah.min(bh)]
            }
            C_MAX => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                [al.max(bl), ah.max(bh)]
            }
            C_SMIN => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                let k = decode_fmt_s(word, consts).max(0.0);
                [al.min(bl) - 0.25 * k, ah.min(bh)]
            }
            C_SMAX => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                let k = decode_fmt_s(word, consts).max(0.0);
                [al.max(bl), ah.max(bh) + 0.25 * k]
            }
            C_NEG => [-ah, -al],
            C_ABS => {
                let lo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                [lo, al.abs().max(ah.abs())]
            }
            C_SQRT => [sqrt_f32(al.max(0.0)), sqrt_f32(ah.max(0.0))],
            C_SIN | C_COS => [-1.0, 1.0],
            C_COPY => [al, ah],
            C_ADD_C => {
                let imm = decode_fmt_i(word, consts);
                [al + imm, ah + imm]
            }
            C_MUL_C => {
                let imm = decode_fmt_i(word, consts);
                let p0 = al * imm;
                let p1 = ah * imm;
                [p0.min(p1), p0.max(p1)]
            }
            C_BOX_AX => {
                let imm = decode_fmt_i(word, consts);
                let lo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                [lo - imm, al.abs().max(ah.abs()) - imm]
            }
            C_LEN2 => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                let alo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                let blo = if bl <= 0.0 && bh >= 0.0 { 0.0 } else { bl.abs().min(bh.abs()) };
                let ahi = al.abs().max(ah.abs());
                let bhi = bl.abs().max(bh.abs());
                [sqrt_f32(alo * alo + blo * blo), sqrt_f32(ahi * ahi + bhi * bhi)]
            }
            C_LEN3 => {
                let [bl, bh] = r[(a + 1) & 31];
                let [cl, ch] = r[(a + 2) & 31];
                let alo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                let blo = if bl <= 0.0 && bh >= 0.0 { 0.0 } else { bl.abs().min(bh.abs()) };
                let clo = if cl <= 0.0 && ch >= 0.0 { 0.0 } else { cl.abs().min(ch.abs()) };
                let ahi = al.abs().max(ah.abs());
                let bhi = bl.abs().max(bh.abs());
                let chi = cl.abs().max(ch.abs());
                [
                    sqrt_f32(alo * alo + blo * blo + clo * clo),
                    sqrt_f32(ahi * ahi + bhi * bhi + chi * chi),
                ]
            }
            C_FMA => {
                let [bl, bh] = r[((word >> 19) & 31) as usize];
                let t = ((word >> 25) & 31) as usize;
                let [tl, th] = r[t];
                let p0 = al * bl;
                let p1 = al * bh;
                let p2 = ah * bl;
                let p3 = ah * bh;
                [p0.min(p1).min(p2).min(p3) + tl, p0.max(p1).max(p2).max(p3) + th]
            }
            _ => [-1.0e6, 1.0e6],
        };
        r[dst] = val;
    }
    r[(pkt.out_reg & 31) as usize]
}

/// Evaluates value and tetrahedral gradient `(d, nx, ny, nz)` in ONE 4-wide SIMD pass!
pub fn eval_packet_val_and_grad(pkt: &ZkTapePacket, p: [f32; 3], eps: f32) -> ([f32; 4], f32) {
    let h = eps.max(1.0e-4);
    let px = [p[0] + h, p[0] - h, p[0] - h, p[0] + h];
    let py = [p[1] - h, p[1] - h, p[1] + h, p[1] + h];
    let pz = [p[2] - h, p[2] + h, p[2] - h, p[2] + h];
    let d = eval_packet_4(pkt, px, py, pz);
    let gx = d[0] - d[1] - d[2] + d[3];
    let gy = -d[0] - d[1] + d[2] + d[3];
    let gz = -d[0] + d[1] - d[2] + d[3];
    let len = sqrt_f32(gx * gx + gy * gy + gz * gz).max(1.0e-8);
    let val = 0.25 * (d[0] + d[1] + d[2] + d[3]);
    ([val, gx / len, gy / len, gz / len], val)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExprAst, eval_packet, jit_compile_zk_packet};

    #[test]
    fn simd4_and_interval_match_scalar_packet() {
        let ast = ExprAst::SmoothUnion {
            a: alloc::boxed::Box::new(ExprAst::WaveMod {
                child: alloc::boxed::Box::new(ExprAst::Sphere {
                    center: [0.0, 0.0, 0.0],
                    radius: 0.7,
                }),
                amp: 0.04,
                freq: 2.5,
                phase: 0.3,
            }),
            b: alloc::boxed::Box::new(ExprAst::Interaction {
                a: alloc::boxed::Box::new(ExprAst::Box3 {
                    center: [0.4, 0.1, -0.2],
                    half: [0.3, 0.4, 0.25],
                }),
                b: alloc::boxed::Box::new(ExprAst::BeamY {
                    center_xz: [0.1, -0.1],
                    radius: 0.15,
                    y_min: -0.5,
                    y_max: 0.9,
                }),
                k: 0.08,
                shell: 0.02,
            }),
            k: 0.08,
        };
        let pkt = jit_compile_zk_packet(&ast, 1, None).unwrap();
        let pts = [[0.0, 0.0, 0.0], [0.7, 0.0, 0.0], [0.4, 0.5, -0.2], [-0.5, 0.6, 0.3]];
        let got = eval_packet_4(
            &pkt,
            [pts[0][0], pts[1][0], pts[2][0], pts[3][0]],
            [pts[0][1], pts[1][1], pts[2][1], pts[3][1]],
            [pts[0][2], pts[1][2], pts[2][2], pts[3][2]],
        );
        for i in 0..4 {
            let s = eval_packet(&pkt, pts[i]);
            assert!((got[i] - s).abs() < 1.0e-6, "lane {i}: {got:?} vs {s}");
        }
        let iv = eval_packet_interval(&pkt, [-0.2, -0.2, -0.2], [0.5, 0.5, 0.5]);
        let mid = eval_packet(&pkt, [0.15, 0.15, 0.15]);
        assert!(iv[0] <= mid + 1.0e-4 && mid <= iv[1] + 1.0e-4, "iv={iv:?} mid={mid}");
        let (vg, _) = eval_packet_val_and_grad(&pkt, [1.2, 0.0, 0.0], 1.0e-3);
        assert!(vg[1] > 0.7 && vg[0].is_finite(), "grad={vg:?}");
    }
}
