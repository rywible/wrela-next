//! Compact 32-bit Tape ISA v4-C encoding, decoding, and 0-ULP reference evaluator.
//!
//! Packs `4` 32-bit compact instructions per `vec4u` (2x smaller instruction stream than 64-bit
//! Tape ISA v3, trailing lanes padded with `C_NOP = 0`) using an arity-coded 7-bit opcode map:
//! - `0..=15`  (`000_xxxx`): Format R unary (`(code & 0x70) == 0`)
//! - `16..=31` (`001_xxxx`): Format R binary (`(code & 0x30) != 0` -> `has_b`)
//! - `32..=63` (`01x_xxxx`): Format R ternary (`(code & 0x60) == 0x20` -> `has_t`)
//! - `64..=95` (`10x_xxxx`): Format I scalar-imm (`(code & 0x60) == 0x40` -> `is_imm`)
//! - `96..=99` (`110_00xx`): Format I `pool4` (`AFFINE_P..=SIN_C`)
//! - `100..=101`: Format S (`SMIN`, `SMAX`) with 7-bit scalar `c_idx < 128`
//! - `102..=103`: Format C (`CALL_SUBTAPE`, `RET_SUBTAPE`) with `14b sub_off | 11b sub_len`

use std::collections::HashMap;

// Single-source header flags, opcodes, f12 codec, and packers from `wrela_isa`.
pub use wrela_isa::encode::{
    decode_f12, decode_f12_from_word, encode_f12, f16_bits_from_f32, f32_from_f16_bits, pack_c,
    pack_i, pack_quads, pack_r, pack_s,
};
pub use wrela_isa::spec::v3 as v3_op;
pub use wrela_isa::spec::v4c::*;
pub use wrela_isa::spec::{
    FLAG_ACC_V3, FLAG_COMPACT_32, FLAG_HAS_INT, HEADER_FLAGS_MASK, HEADER_PEAK_MASK, REG_ACC,
    REG_NOS, REG_TOS, compact_to_v3_op, v3_to_compact_op,
};

/// Result of encoding a 64-bit Tape ISA v3 program into 32-bit compact Tape v4-C.
#[derive(Clone, Debug)]
pub struct CompactEncoded<C> {
    pub words: Vec<u32>,
    pub quads: Vec<[u32; 4]>,
    pub consts: Vec<(f32, Option<C>)>,
    pub call_indices: Vec<u32>,
    pub f12_inlined: u32,
    pub pool_scalars: u32,
}

/// Attempts to encode a scheduled, register-allocated 64-bit Tape ISA v3 program `(w0, w1)` into
/// 32-bit compact Tape v4-C. Returns `None` when ineligible (falls back cleanly to 64-bit v3).
pub fn try_encode_compact_from_v3<C: Copy>(
    v3_insts: &[(u32, u32)],
    cap_patches: &[(u32, C)],
    existing_consts: &[(f32, Option<C>)],
    peak_regs: u32,
    use_acc: bool,
    has_int: bool,
) -> Option<CompactEncoded<C>> {
    if has_int {
        return None;
    }
    let reg_cap = if use_acc { 32 } else { 64 };
    if peak_regs > reg_cap {
        return None;
    }
    let max_reg_id = if use_acc { REG_NOS } else { 63 };

    let mut patch_map: HashMap<u32, C> = HashMap::with_capacity(cap_patches.len());
    for &(idx, cap) in cap_patches {
        patch_map.insert(idx, cap);
    }

    // Pass 1: validate every instruction's opcode, register bounds, and Format C/pool4 limits.
    struct Decoded<C> {
        ccode: u32,
        dst: u32,
        a: u32,
        b: u32,
        t: u32,
        w1: u32,
        cap: Option<C>,
    }
    let mut decoded = Vec::with_capacity(v3_insts.len());
    for (idx, &(w0, w1)) in v3_insts.iter().enumerate() {
        let v3c = w0 & 0x7F;
        let ccode = v3_to_compact_op(v3c)?;
        let cap = patch_map.get(&(idx as u32)).copied();

        if ccode == C_CALL_SUBTAPE {
            let sub_off = (w1 >> 16) & 0xFFFF;
            let sub_len = w1 & 0xFFFF;
            if sub_off >= (1 << 14) || sub_len >= (1 << 11) {
                return None;
            }
            decoded.push(Decoded { ccode, dst: 0, a: 0, b: 0, t: 0, w1, cap: None });
            continue;
        }
        if ccode == C_RET_SUBTAPE {
            decoded.push(Decoded { ccode, dst: 0, a: 0, b: 0, t: 0, w1: 0, cap: None });
            continue;
        }

        let dst = (w0 >> 7) & 0x1FF;
        if dst > max_reg_id {
            return None;
        }

        let is_imm_w1 = (ccode & 0x60) == 0x40
            || (ccode >= C_AFFINE_P && ccode <= C_SIN_C)
            || ccode == C_SMIN
            || ccode == C_SMAX;
        let (a, b, t) = if is_imm_w1 || ccode == C_FOLD_SYMM {
            let a = (w0 >> 16) & 0xFF;
            let b = (w0 >> 24) & 0xFF;
            (a, b, 0)
        } else {
            let a = ((w0 >> 16) & 0xFF) | (((w1 >> 24) & 1) << 8);
            let b = ((w0 >> 24) & 0xFF) | (((w1 >> 25) & 1) << 8);
            let t = w1 & 0x1FF;
            (a, b, t)
        };

        // Validate register indices per format & vector-op contiguity.
        let needs_a = ccode < 64
            || (ccode >= C_ADD_C && ccode <= C_NORM3)
            || (ccode >= C_SMOOTHSTEP_C && ccode <= C_SIN_C)
            || ccode == C_SMIN
            || ccode == C_SMAX;
        let needs_b = ((ccode & 0x30) != 0 && ccode < 64 && ccode != C_FOLD_SYMM)
            || ccode == C_SMIN
            || ccode == C_SMAX;
        let needs_t = (ccode & 0x60) == 0x20;
        if needs_a && a > max_reg_id {
            return None;
        }
        if needs_b && b > max_reg_id {
            return None;
        }
        if needs_t && t > max_reg_id {
            return None;
        }
        if ccode == C_FOLD_SYMM {
            if b >= 8 || dst + 2 >= reg_cap || a + 2 >= reg_cap {
                return None;
            }
        } else if ccode == C_DOT3 || ccode == C_BOXNOISE3 {
            if a + 2 >= reg_cap || b + 2 >= reg_cap {
                return None;
            }
        } else if ccode == C_LEN3 || ccode == C_NORM3 {
            if a + 2 >= reg_cap {
                return None;
            }
        }
        if ccode >= C_AFFINE_P && ccode <= C_SIN_C && w1 >= 4096 {
            return None;
        }

        decoded.push(Decoded { ccode, dst, a, b, t, w1, cap });
    }

    // Pass 2: build ordered `const_off` pool:
    //   (1) existing `vec4`-aligned `AFFINE_P..=SIN_C` entries
    //   (2) `SMIN`/`SMAX` scalars (`c_idx < 128`)
    //   (3) remaining Format I scalars & runtime captures (`idx < 4096`)
    let mut consts: Vec<(f32, Option<C>)> = existing_consts.to_vec();
    while consts.len() % 4 != 0 {
        consts.push((0.0, None));
    }
    let mut scalar_dedup: HashMap<u32, u32> = HashMap::new();
    let mut smin_cidx: Vec<u32> = vec![0; decoded.len()];

    for (idx, d) in decoded.iter().enumerate() {
        if d.ccode == C_SMIN || d.ccode == C_SMAX {
            let slot = if let Some(cap) = d.cap {
                let s = consts.len() as u32;
                consts.push((0.0, Some(cap)));
                s
            } else {
                let bits = d.w1;
                if let Some(&existing) = scalar_dedup.get(&bits) {
                    existing
                } else {
                    let s = consts.len() as u32;
                    consts.push((f32::from_bits(bits), None));
                    scalar_dedup.insert(bits, s);
                    s
                }
            };
            if slot >= 128 {
                return None;
            }
            smin_cidx[idx] = slot;
        }
    }

    // Pass 3: pack 32-bit compact words.
    let mut words = Vec::with_capacity(decoded.len());
    let mut call_indices = Vec::new();
    let mut f12_inlined = 0u32;
    let mut pool_scalars = 0u32;

    for (idx, d) in decoded.iter().enumerate() {
        let word = if d.ccode < 64 {
            // Format R (unary / binary / ternary)
            let a = d.a;
            let b = if (d.ccode & 0x30) != 0 { d.b } else { 0 };
            let t = if (d.ccode & 0x60) == 0x20 { d.t } else { 0 };
            pack_r(d.ccode, d.dst, a, b, t)
        } else if (d.ccode & 0x60) == 0x40 {
            // Format I scalar-imm (`C_X..=C_NORM3`)
            let a = if d.ccode >= C_ADD_C { d.a } else { 0 };
            if let Some(cap) = d.cap {
                let slot = consts.len() as u32;
                if slot >= 4096 {
                    return None;
                }
                consts.push((0.0, Some(cap)));
                pool_scalars += 1;
                pack_i(d.ccode, d.dst, a, slot, true)
            } else {
                let c = f32::from_bits(d.w1);
                if let Some(imm12) = encode_f12(c) {
                    f12_inlined += 1;
                    pack_i(d.ccode, d.dst, a, imm12, false)
                } else {
                    let bits = d.w1;
                    let slot = if let Some(&existing) = scalar_dedup.get(&bits) {
                        existing
                    } else {
                        let s = consts.len() as u32;
                        if s >= 4096 {
                            return None;
                        }
                        consts.push((c, None));
                        scalar_dedup.insert(bits, s);
                        s
                    };
                    pool_scalars += 1;
                    pack_i(d.ccode, d.dst, a, slot, true)
                }
            }
        } else if d.ccode >= C_AFFINE_P && d.ccode <= C_SIN_C {
            // Format I `pool4` (`imm = vec4_idx`, `is_pool = true`)
            let a = if d.ccode == C_AFFINE_P { 0 } else { d.a };
            pack_i(d.ccode, d.dst, a, d.w1, true)
        } else if d.ccode == C_SMIN || d.ccode == C_SMAX {
            pack_s(d.ccode, d.dst, d.a, d.b, smin_cidx[idx])
        } else if d.ccode == C_CALL_SUBTAPE {
            call_indices.push(idx as u32);
            let sub_off = (d.w1 >> 16) & 0x3FFF;
            let sub_len = d.w1 & 0x07FF;
            pack_c(C_CALL_SUBTAPE, sub_off, sub_len)
        } else {
            pack_c(C_RET_SUBTAPE, 0, 0)
        };
        words.push(word);
    }

    if consts.len() > 4096 {
        return None;
    }
    let quads = pack_quads(&words);
    Some(CompactEncoded { words, quads, consts, call_indices, f12_inlined, pool_scalars })
}

// ---- Exact scalar math helpers matching `lib/engine/march/store/tape_core.wrela` ----------------

#[inline]
fn smin_exact(a: f32, b: f32, k: f32) -> f32 {
    if k <= 0.0 {
        a.min(b)
    } else {
        let h = (k - (a - b).abs()).max(0.0) / k;
        a.min(b) - h * h * k * 0.25
    }
}

#[inline]
fn smax_exact(a: f32, b: f32, k: f32) -> f32 {
    -smin_exact(-a, -b, k)
}

#[inline]
fn hash_u32_exact(x: u32) -> u32 {
    let mut h = x ^ (x >> 16);
    h = h.wrapping_mul(0x7feb_352d);
    h ^= h >> 15;
    h = h.wrapping_mul(0x846c_a68b);
    h ^ (h >> 16)
}

#[inline]
fn lattice_exact(ix: i32, iy: i32, iz: i32) -> f32 {
    let h = hash_u32_exact(
        (ix as u32)
            .wrapping_mul(374_761_393)
            .wrapping_add((iy as u32).wrapping_mul(668_265_263))
            .wrapping_add((iz as u32).wrapping_mul(2_147_483_647)),
    );
    (h & 0x00FF_FFFF) as f32 * (1.0 / 16_777_216.0)
}

#[inline]
fn value_noise_exact(p: [f32; 3]) -> f32 {
    let ix = p[0].floor() as i32;
    let iy = p[1].floor() as i32;
    let iz = p[2].floor() as i32;
    let fx = p[0] - p[0].floor();
    let fy = p[1] - p[1].floor();
    let fz = p[2] - p[2].floor();
    let ux = fx * fx * (3.0 - 2.0 * fx);
    let uy = fy * fy * (3.0 - 2.0 * fy);
    let uz = fz * fz * (3.0 - 2.0 * fz);
    let c000 = lattice_exact(ix, iy, iz);
    let c100 = lattice_exact(ix + 1, iy, iz);
    let c010 = lattice_exact(ix, iy + 1, iz);
    let c110 = lattice_exact(ix + 1, iy + 1, iz);
    let c001 = lattice_exact(ix, iy, iz + 1);
    let c101 = lattice_exact(ix + 1, iy, iz + 1);
    let c011 = lattice_exact(ix, iy + 1, iz + 1);
    let c111 = lattice_exact(ix + 1, iy + 1, iz + 1);
    let x00 = c000 + (c100 - c000) * ux;
    let x10 = c010 + (c110 - c010) * ux;
    let x01 = c001 + (c101 - c001) * ux;
    let x11 = c011 + (c111 - c011) * ux;
    let y0 = x00 + (x10 - x00) * uy;
    let y1 = x01 + (x11 - x01) * uy;
    y0 + (y1 - y0) * uz
}

#[inline]
fn box_noise_exact(p: [f32; 3], w: [f32; 3]) -> f32 {
    let f = [
        (1.0 - w[0].abs()).clamp(0.0, 1.0),
        (1.0 - w[1].abs()).clamp(0.0, 1.0),
        (1.0 - w[2].abs()).clamp(0.0, 1.0),
    ];
    0.5 + (value_noise_exact(p) - 0.5) * f[0] * f[1] * f[2]
}

#[inline]
fn norm_comp_exact(u: [f32; 3], c: f32) -> f32 {
    let l = (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt().max(1e-20);
    let lane = if c < 0.5 { u[0] } else if c < 1.5 { u[1] } else { u[2] };
    lane / l
}

#[inline]
fn eval_common_scalar(
    ccode: u32,
    c: f32,
    p: [f32; 3],
    w: [f32; 3],
    va: f32,
    vb: f32,
    vt: f32,
) -> f32 {
    match ccode {
        C_NEG => -va,
        C_ABS => va.abs(),
        C_SQRT => va.max(0.0).sqrt(),
        C_SIN => va.sin(),
        C_COS => va.cos(),
        C_EXP => va.clamp(-80.0, 80.0).exp(),
        C_LOG => va.max(1e-20).ln(),
        C_COPY => va,
        C_FLOOR => va.floor(),
        C_FRACT => va - va.floor(),
        C_CLAMP01 => va.clamp(0.0, 1.0),
        C_FADE5 => {
            let f = va;
            f * f * f * (f * (f * 6.0 - 15.0) + 10.0)
        }
        C_HERMITE3 => {
            let u = va.clamp(0.0, 1.0);
            u * u * (3.0 - 2.0 * u)
        }
        C_ABS_SIN => va.sin().abs(),
        C_ADD => va + vb,
        C_SUB => va - vb,
        C_MUL => va * vb,
        C_DIV => wrela_isa::tape_div(va, vb),
        C_MIN => va.min(vb),
        C_MAX => va.max(vb),
        C_STEP => if vb >= va { 1.0 } else { 0.0 },
        C_MOD => {
            let d = if vb.abs() < 1e-20 { 1.0 } else { vb };
            va - d * (va / d).floor()
        }
        C_ATAN2 => va.atan2(vb),
        C_SQ_ADD => va * va + vb * vb,
        C_LEN2 => (va * va + vb * vb).sqrt(),
        C_FMA => va * vb + vt,
        C_FMS => va * vb - vt,
        C_SAT_FMA => (va * vb + vt).clamp(0.0, 1.0),
        C_MIX => va + (vb - va) * vt,
        C_SELECT => if va > 0.0 { vb } else { vt },
        C_NOISE3 => value_noise_exact([va, vb, vt]),
        C_HASH => lattice_exact(va.floor() as i32, vb.floor() as i32, vt.floor() as i32),
        C_X => p[0] - c,
        C_Y => p[1] - c,
        C_Z => p[2] - c,
        C_WX => w[0] - c,
        C_WY => w[1] - c,
        C_WZ => w[2] - c,
        C_CONST => c,
        C_ADD_C => va + c,
        C_MUL_C => va * c,
        C_POW => va.max(1e-20).powf(c),
        C_BOX_AX => va.abs() - c,
        C_SMIN => smin_exact(va, vb, c),
        C_SMAX => smax_exact(va, vb, c),
        _ => va,
    }
}

#[inline]
fn eval_pool4_scalar(ccode: u32, consts: &[f32], vidx: u32, p: [f32; 3], va: f32) -> f32 {
    let base = (vidx as usize) * 4;
    let k0 = consts.get(base).copied().unwrap_or(0.0);
    let k1 = consts.get(base + 1).copied().unwrap_or(0.0);
    let k2 = consts.get(base + 2).copied().unwrap_or(0.0);
    let k3 = consts.get(base + 3).copied().unwrap_or(0.0);
    match ccode {
        C_AFFINE_P => p[0] * k0 + p[1] * k1 + p[2] * k2 + k3,
        C_SMOOTHSTEP_C => {
            let u = (va * k0 + k1).clamp(0.0, 1.0);
            u * u * (3.0 - 2.0 * u)
        }
        C_MIX_C => k0 + k1 * va,
        _ => (va * k0 + k1).sin(),
    }
}

/// Reference 64-bit Tape ISA v3 evaluator for bit-exact 0-ULP comparison against compact Tape v4-C.
pub fn eval_v3_raw(
    insts: &[(u32, u32)],
    consts: &[f32],
    p: [f32; 3],
    w: [f32; 3],
    use_acc: bool,
    out_base: usize,
    out_count: usize,
) -> Vec<f32> {
    let mut regs = [0.0f32; 64];
    let (mut acc, mut tos, mut nos) = (0.0f32, 0.0f32, 0.0f32);
    let get = |r: u32, regs: &[f32; 64], acc: f32, tos: f32, nos: f32| -> f32 {
        if use_acc {
            match r {
                REG_ACC => acc,
                REG_TOS => tos,
                REG_NOS => nos,
                _ => regs[(r & 31) as usize],
            }
        } else {
            regs[(r & 63) as usize]
        }
    };
    for &(w0, w1) in insts {
        let Some(ccode) = v3_to_compact_op(w0 & 0x7F) else { continue };
        let dst = (w0 >> 7) & 0x3F;
        let a = (w0 >> 16) & 0x3F;
        let b = (w0 >> 24) & 0x3F;
        let t = w1 & 0x3F;
        let c = f32::from_bits(w1);
        if ccode == C_FOLD_SYMM {
            for k in 0..3u32 {
                let v = regs[((a + k) & 63) as usize];
                regs[((dst + k) & 63) as usize] = if ((b >> k) & 1) != 0 { v.abs() } else { v };
            }
            continue;
        }
        let val = if ccode == C_DOT3 || ccode == C_BOXNOISE3 {
            let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
            let v2 = [regs[(b & 63) as usize], regs[((b + 1) & 63) as usize], regs[((b + 2) & 63) as usize]];
            if ccode == C_BOXNOISE3 {
                box_noise_exact(u, v2)
            } else {
                u[0] * v2[0] + u[1] * v2[1] + u[2] * v2[2]
            }
        } else if ccode == C_LEN3 {
            let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
            (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt()
        } else if ccode == C_NORM3 {
            let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
            norm_comp_exact(u, c)
        } else if ccode >= C_AFFINE_P && ccode <= C_SIN_C {
            let va = if ccode == C_AFFINE_P { 0.0 } else { get(a, &regs, acc, tos, nos) };
            eval_pool4_scalar(ccode, consts, w1, p, va)
        } else {
            let va = get(a, &regs, acc, tos, nos);
            let vb = get(b, &regs, acc, tos, nos);
            let vt = get(t, &regs, acc, tos, nos);
            eval_common_scalar(ccode, c, p, w, va, vb, vt)
        };
        if use_acc && dst == REG_ACC {
            nos = tos;
            tos = acc;
            acc = val;
        } else {
            regs[(dst & 63) as usize] = val;
        }
    }
    (0..out_count).map(|k| regs[(out_base + k) & 63]).collect()
}

/// Reference 32-bit compact Tape v4-C evaluator executing `4` ops per `vec4u` quad with `NOP`-padded
/// trailing lanes and optional subtape call stack (`MAX_SUBTAPE_DEPTH = 2`).
pub fn eval_compact_32(
    quads: &[[u32; 4]],
    consts: &[f32],
    p: [f32; 3],
    w: [f32; 3],
    use_acc: bool,
    out_base: usize,
    out_count: usize,
) -> Vec<f32> {
    eval_compact_32_with_subtapes(quads, &[], consts, p, w, use_acc, out_base, out_count)
}

/// Evaluates compact Tape v4-C quads with an optional shared compact subtape quad table.
pub fn eval_compact_32_with_subtapes(
    quads: &[[u32; 4]],
    subtapes: &[[u32; 4]],
    consts: &[f32],
    p: [f32; 3],
    w: [f32; 3],
    use_acc: bool,
    out_base: usize,
    out_count: usize,
) -> Vec<f32> {
    let mut regs = [0.0f32; 64];
    let (mut acc, mut tos, mut nos) = (0.0f32, 0.0f32, 0.0f32);
    let get = |r: u32, regs: &[f32; 64], acc: f32, tos: f32, nos: f32| -> f32 {
        if use_acc {
            match r {
                REG_ACC => acc,
                REG_TOS => tos,
                REG_NOS => nos,
                _ => regs[(r & 31) as usize],
            }
        } else {
            regs[(r & 63) as usize]
        }
    };

    let exec_word = |word: u32,
                         regs: &mut [f32; 64],
                         acc: &mut f32,
                         tos: &mut f32,
                         nos: &mut f32| {
        let code = word & 0x7F;
        if code == C_NOP || code == C_RET_SUBTAPE {
            return;
        }
        let dst = (word >> 7) & 0x3F;
        let a = (word >> 13) & 0x3F;
        if code == C_FOLD_SYMM {
            let mask = (word >> 19) & 0x3F;
            for k in 0..3u32 {
                let v = regs[((a + k) & 63) as usize];
                regs[((dst + k) & 63) as usize] = if ((mask >> k) & 1) != 0 { v.abs() } else { v };
            }
            return;
        }
        let val = if code < 64 {
            let has_b = (code & 0x30) != 0;
            let has_t = (code & 0x60) == 0x20;
            if code == C_DOT3 || code == C_BOXNOISE3 {
                let b = (word >> 19) & 0x3F;
                let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
                let v2 = [regs[(b & 63) as usize], regs[((b + 1) & 63) as usize], regs[((b + 2) & 63) as usize]];
                if code == C_BOXNOISE3 {
                    box_noise_exact(u, v2)
                } else {
                    u[0] * v2[0] + u[1] * v2[1] + u[2] * v2[2]
                }
            } else if code == C_LEN3 {
                let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
                (u[0] * u[0] + u[1] * u[1] + u[2] * u[2]).sqrt()
            } else {
                let va = get(a, regs, *acc, *tos, *nos);
                let vb = if has_b { get((word >> 19) & 0x3F, regs, *acc, *tos, *nos) } else { 0.0 };
                let vt = if has_t { get((word >> 25) & 0x3F, regs, *acc, *tos, *nos) } else { 0.0 };
                eval_common_scalar(code, 0.0, p, w, va, vb, vt)
            }
        } else if (code & 0x60) == 0x40 {
            let c = if (word >> 31) != 0 {
                let idx = ((word >> 19) & 0x0FFF) as usize;
                consts.get(idx).copied().unwrap_or(0.0)
            } else {
                decode_f12_from_word(word)
            };
            if code == C_NORM3 {
                let u = [regs[(a & 63) as usize], regs[((a + 1) & 63) as usize], regs[((a + 2) & 63) as usize]];
                norm_comp_exact(u, c)
            } else {
                let va = if code >= C_ADD_C { get(a, regs, *acc, *tos, *nos) } else { 0.0 };
                eval_common_scalar(code, c, p, w, va, 0.0, 0.0)
            }
        } else if code <= C_SIN_C {
            let vidx = (word >> 19) & 0x0FFF;
            let va = if code == C_AFFINE_P { 0.0 } else { get(a, regs, *acc, *tos, *nos) };
            eval_pool4_scalar(code, consts, vidx, p, va)
        } else {
            // Format S (`C_SMIN` / `C_SMAX`)
            let b = (word >> 19) & 0x3F;
            let c_idx = ((word >> 25) & 0x7F) as usize;
            let c = consts.get(c_idx).copied().unwrap_or(0.0);
            let va = get(a, regs, *acc, *tos, *nos);
            let vb = get(b, regs, *acc, *tos, *nos);
            eval_common_scalar(code, c, p, w, va, vb, 0.0)
        };
        if use_acc && dst == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else {
            regs[(dst & 63) as usize] = val;
        }
    };

    for quad in quads {
        for &word in quad {
            let code = word & 0x7F;
            if code == C_CALL_SUBTAPE {
                let sub_off = ((word >> 7) & 0x3FFF) as usize;
                let sub_len = ((word >> 21) & 0x07FF) as usize;
                for si in 0..sub_len {
                    let sw = subtapes[sub_off + (si >> 2)][si & 3];
                    if (sw & 0x7F) == C_RET_SUBTAPE {
                        break;
                    }
                    exec_word(sw, &mut regs, &mut acc, &mut tos, &mut nos);
                }
            } else {
                exec_word(word, &mut regs, &mut acc, &mut tos, &mut nos);
            }
        }
    }
    (0..out_count).map(|k| regs[(out_base + k) & 63]).collect()
}
