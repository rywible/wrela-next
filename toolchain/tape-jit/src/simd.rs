//! Unified 4-wide WASM-SIMD128 (`+simd128` auto-vectorized `[f32; 4]`) multi-algebra CPU Tape VM
//! executing certified Tape ISA v3 packets across 4 spatial points in lockstep, plus sound
//! interval (`[lo, hi]`) and forward-mode gradient (`(val, dx, dy, dz)`) algebras.

use crate::{
    OP_ABS, OP_ADD, OP_ADD_C, OP_BOX_AX, OP_CONST, OP_COS, OP_DIV, OP_FMA, OP_LEN2, OP_LEN3,
    OP_MAX, OP_MIN, OP_MUL, OP_MUL_C, OP_NEG, OP_SIN, OP_SMAX, OP_SMIN, OP_SQRT, OP_SUB, OP_X,
    OP_Y, OP_Z, ZkTapePacket, sin_f32, sqrt_f32,
};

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

/// Evaluates a verified Tape ISA v3 packet at 4 points simultaneously (`px`, `py`, `pz`),
/// lowering directly to WASM-SIMD128 `f32x4` instructions when compiled with `-C target-feature=+simd128`.
pub fn eval_packet_4(pkt: &ZkTapePacket, px: [f32; 4], py: [f32; 4], pz: [f32; 4]) -> [f32; 4] {
    let mut r = [[0.0f32; 4]; 32];
    for &(w0, w1) in &pkt.ops {
        let op = w0 & 0x7F;
        let dst = ((w0 >> 7) & 31) as usize;
        let a = ((w0 >> 16) & 31) as usize;
        let b = ((w0 >> 24) & 31) as usize;
        let imm = f32::from_bits(w1);
        let ra = r[a];
        let rb = r[b];
        let val = match op {
            OP_X => [px[0] - imm, px[1] - imm, px[2] - imm, px[3] - imm],
            OP_Y => [py[0] - imm, py[1] - imm, py[2] - imm, py[3] - imm],
            OP_Z => [pz[0] - imm, pz[1] - imm, pz[2] - imm, pz[3] - imm],
            OP_CONST => [imm; 4],
            OP_ADD => [ra[0] + rb[0], ra[1] + rb[1], ra[2] + rb[2], ra[3] + rb[3]],
            OP_SUB => [ra[0] - rb[0], ra[1] - rb[1], ra[2] - rb[2], ra[3] - rb[3]],
            OP_MUL => [ra[0] * rb[0], ra[1] * rb[1], ra[2] * rb[2], ra[3] * rb[3]],
            OP_DIV => {
                let mut o = [0.0f32; 4];
                for i in 0..4 {
                    o[i] = if rb[i].abs() > 1.0e-8 { ra[i] / rb[i] } else { 0.0 };
                }
                o
            }
            OP_MIN => [ra[0].min(rb[0]), ra[1].min(rb[1]), ra[2].min(rb[2]), ra[3].min(rb[3])],
            OP_MAX => [ra[0].max(rb[0]), ra[1].max(rb[1]), ra[2].max(rb[2]), ra[3].max(rb[3])],
            OP_SMIN => smin4(ra, rb, imm),
            OP_SMAX => {
                let neg = smin4(
                    [-ra[0], -ra[1], -ra[2], -ra[3]],
                    [-rb[0], -rb[1], -rb[2], -rb[3]],
                    imm,
                );
                [-neg[0], -neg[1], -neg[2], -neg[3]]
            }
            OP_NEG => [-ra[0], -ra[1], -ra[2], -ra[3]],
            OP_ABS => [ra[0].abs(), ra[1].abs(), ra[2].abs(), ra[3].abs()],
            OP_SQRT => [
                sqrt_f32(ra[0].max(0.0)),
                sqrt_f32(ra[1].max(0.0)),
                sqrt_f32(ra[2].max(0.0)),
                sqrt_f32(ra[3].max(0.0)),
            ],
            OP_SIN => [sin_f32(ra[0]), sin_f32(ra[1]), sin_f32(ra[2]), sin_f32(ra[3])],
            OP_COS => [
                sin_f32(ra[0] + core::f32::consts::FRAC_PI_2),
                sin_f32(ra[1] + core::f32::consts::FRAC_PI_2),
                sin_f32(ra[2] + core::f32::consts::FRAC_PI_2),
                sin_f32(ra[3] + core::f32::consts::FRAC_PI_2),
            ],
            OP_ADD_C => [ra[0] + imm, ra[1] + imm, ra[2] + imm, ra[3] + imm],
            OP_MUL_C => [ra[0] * imm, ra[1] * imm, ra[2] * imm, ra[3] * imm],
            OP_BOX_AX => [
                ra[0].abs() - imm,
                ra[1].abs() - imm,
                ra[2].abs() - imm,
                ra[3].abs() - imm,
            ],
            OP_LEN2 => {
                let mut o = [0.0f32; 4];
                for i in 0..4 {
                    o[i] = sqrt_f32(ra[i] * ra[i] + rb[i] * rb[i]);
                }
                o
            }
            OP_LEN3 => {
                let ry = r[(a + 1) & 31];
                let rz = r[(a + 2) & 31];
                let mut o = [0.0f32; 4];
                for i in 0..4 {
                    o[i] = sqrt_f32(ra[i] * ra[i] + ry[i] * ry[i] + rz[i] * rz[i]);
                }
                o
            }
            OP_FMA => {
                let c = (w1 & 31) as usize;
                let rc = r[c];
                [
                    ra[0] * rb[0] + rc[0],
                    ra[1] * rb[1] + rc[1],
                    ra[2] * rb[2] + rc[2],
                    ra[3] * rb[3] + rc[3],
                ]
            }
            _ => [0.0f32; 4],
        };
        r[dst] = val;
    }
    r[(pkt.out_reg & 31) as usize]
}

/// Evaluates sound interval bounds `[lo, hi]` for a Tape ISA v3 packet over an axis-aligned box
/// `[lo_xyz, hi_xyz]` (Algebra 2 on CPU).
pub fn eval_packet_interval(pkt: &ZkTapePacket, lo_xyz: [f32; 3], hi_xyz: [f32; 3]) -> [f32; 2] {
    let mut r = [[0.0f32; 2]; 32];
    for &(w0, w1) in &pkt.ops {
        let op = w0 & 0x7F;
        let dst = ((w0 >> 7) & 31) as usize;
        let a = ((w0 >> 16) & 31) as usize;
        let b = ((w0 >> 24) & 31) as usize;
        let imm = f32::from_bits(w1);
        let [al, ah] = r[a];
        let [bl, bh] = r[b];
        let val = match op {
            OP_X => [lo_xyz[0] - imm, hi_xyz[0] - imm],
            OP_Y => [lo_xyz[1] - imm, hi_xyz[1] - imm],
            OP_Z => [lo_xyz[2] - imm, hi_xyz[2] - imm],
            OP_CONST => [imm, imm],
            OP_ADD => [al + bl, ah + bh],
            OP_SUB => [al - bh, ah - bl],
            OP_MUL => {
                let p0 = al * bl;
                let p1 = al * bh;
                let p2 = ah * bl;
                let p3 = ah * bh;
                [p0.min(p1).min(p2).min(p3), p0.max(p1).max(p2).max(p3)]
            }
            OP_MIN => [al.min(bl), ah.min(bh)],
            OP_MAX => [al.max(bl), ah.max(bh)],
            OP_SMIN => {
                let k = imm.max(0.0);
                [al.min(bl) - 0.25 * k, ah.min(bh)]
            }
            OP_SMAX => {
                let k = imm.max(0.0);
                [al.max(bl), ah.max(bh) + 0.25 * k]
            }
            OP_NEG => [-ah, -al],
            OP_ABS => {
                let lo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                [lo, al.abs().max(ah.abs())]
            }
            OP_SQRT => [sqrt_f32(al.max(0.0)), sqrt_f32(ah.max(0.0))],
            OP_SIN | OP_COS => [-1.0, 1.0],
            OP_ADD_C => [al + imm, ah + imm],
            OP_MUL_C => {
                let p0 = al * imm;
                let p1 = ah * imm;
                [p0.min(p1), p0.max(p1)]
            }
            OP_BOX_AX => {
                let lo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                [lo - imm, al.abs().max(ah.abs()) - imm]
            }
            OP_LEN2 => {
                let alo = if al <= 0.0 && ah >= 0.0 { 0.0 } else { al.abs().min(ah.abs()) };
                let blo = if bl <= 0.0 && bh >= 0.0 { 0.0 } else { bl.abs().min(bh.abs()) };
                let ahi = al.abs().max(ah.abs());
                let bhi = bl.abs().max(bh.abs());
                [sqrt_f32(alo * alo + blo * blo), sqrt_f32(ahi * ahi + bhi * bhi)]
            }
            OP_LEN3 => {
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
            OP_FMA => {
                let c = (w1 & 31) as usize;
                let [cl, ch] = r[c];
                let p0 = al * bl;
                let p1 = al * bh;
                let p2 = ah * bl;
                let p3 = ah * bh;
                [p0.min(p1).min(p2).min(p3) + cl, p0.max(p1).max(p2).max(p3) + ch]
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
            a: alloc::boxed::Box::new(ExprAst::Sphere { center: [0.0, 0.0, 0.0], radius: 0.7 }),
            b: alloc::boxed::Box::new(ExprAst::Box3 {
                center: [0.4, 0.1, -0.2],
                half: [0.3, 0.4, 0.25],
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
        assert!(vg[1] > 0.9 && vg[0].is_finite(), "grad={vg:?}");
    }
}
