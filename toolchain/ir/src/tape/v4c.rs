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

// Header `out_packed` layout:
// - bits  0..=15 (`0x0000_FFFF`): `out_base` / `out_reg`
// - bits 16..=25 (`0x03FF << 16`): `peak_regs` (10 bits, max 1,023 regs)
// - bits 26..=31 (`0xFC00_0000`): flags (`FLAG_COMPACT_32`, `FLAG_ACC_V3`, `FLAG_HAS_INT`)
pub const HEADER_PEAK_MASK: u32 = 0x03FF;
pub const HEADER_FLAGS_MASK: u32 = 0xFC00_0000;
pub const FLAG_COMPACT_32: u32 = 0x2000_0000;
pub const FLAG_ACC_V3: u32 = 0x4000_0000;
pub const FLAG_HAS_INT: u32 = 0x8000_0000;

pub const REG_ACC: u32 = 32;
pub const REG_TOS: u32 = 33;
pub const REG_NOS: u32 = 34;

// ---- Arity-coded 7-bit compact opcode map (`0..=127`) -------------------------------------------

// `0..=15` (`000_xxxx`): Format R unary (`(code & 0x70) == 0`)
pub const C_NOP: u32 = 0;
pub const C_NEG: u32 = 1;
pub const C_ABS: u32 = 2;
pub const C_SQRT: u32 = 3;
pub const C_SIN: u32 = 4;
pub const C_COS: u32 = 5;
pub const C_EXP: u32 = 6;
pub const C_LOG: u32 = 7;
pub const C_COPY: u32 = 8;
pub const C_FLOOR: u32 = 9;
pub const C_FRACT: u32 = 10;
pub const C_CLAMP01: u32 = 11;
pub const C_FADE5: u32 = 12;
pub const C_HERMITE3: u32 = 13;
pub const C_ABS_SIN: u32 = 14;
pub const C_LEN3: u32 = 15;

// `16..=31` (`001_xxxx`): Format R binary (`(code & 0x30) != 0`)
pub const C_ADD: u32 = 16;
pub const C_SUB: u32 = 17;
pub const C_MUL: u32 = 18;
pub const C_DIV: u32 = 19;
pub const C_MIN: u32 = 20;
pub const C_MAX: u32 = 21;
pub const C_STEP: u32 = 22;
pub const C_MOD: u32 = 23;
pub const C_ATAN2: u32 = 24;
pub const C_SQ_ADD: u32 = 25;
pub const C_LEN2: u32 = 26;
pub const C_DOT3: u32 = 27;
pub const C_BOXNOISE3: u32 = 28;
pub const C_FOLD_SYMM: u32 = 29;

// `32..=63` (`01x_xxxx`): Format R ternary (`(code & 0x60) == 0x20`, `(code & 0x30) != 0`)
pub const C_FMA: u32 = 32;
pub const C_FMS: u32 = 33;
pub const C_SAT_FMA: u32 = 34;
pub const C_MIX: u32 = 35;
pub const C_SELECT: u32 = 36;
pub const C_NOISE3: u32 = 37;
pub const C_HASH: u32 = 38;

// `64..=95` (`10x_xxxx`): Format I scalar-imm (`(code & 0x60) == 0x40`)
pub const C_X: u32 = 64;
pub const C_Y: u32 = 65;
pub const C_Z: u32 = 66;
pub const C_WX: u32 = 67;
pub const C_WY: u32 = 68;
pub const C_WZ: u32 = 69;
pub const C_CONST: u32 = 70;
pub const C_ADD_C: u32 = 71;
pub const C_MUL_C: u32 = 72;
pub const C_POW: u32 = 73;
pub const C_BOX_AX: u32 = 74;
pub const C_NORM3: u32 = 75;

// `96..=127` (`11x_xxxx`): Format I `pool4`, Format S, Format C
pub const C_AFFINE_P: u32 = 96;
pub const C_SMOOTHSTEP_C: u32 = 97;
pub const C_MIX_C: u32 = 98;
pub const C_SIN_C: u32 = 99;
pub const C_SMIN: u32 = 100;
pub const C_SMAX: u32 = 101;
pub const C_CALL_SUBTAPE: u32 = 102;
pub const C_RET_SUBTAPE: u32 = 103;

// Canonical 64-bit Tape ISA v3 opcodes matching `lib/std/stage.wrela`.
pub mod v3_op {
    pub const X: u32 = 0;
    pub const Y: u32 = 1;
    pub const Z: u32 = 2;
    pub const CONST: u32 = 3;
    pub const ADD: u32 = 4;
    pub const SUB: u32 = 5;
    pub const MUL: u32 = 6;
    pub const DIV: u32 = 7;
    pub const MIN: u32 = 8;
    pub const MAX: u32 = 9;
    pub const SMIN: u32 = 10;
    pub const NEG: u32 = 11;
    pub const ABS: u32 = 12;
    pub const SQRT: u32 = 13;
    pub const SIN: u32 = 14;
    pub const COS: u32 = 15;
    pub const EXP: u32 = 16;
    pub const COPY: u32 = 17;
    pub const FLOOR: u32 = 18;
    pub const FRACT: u32 = 19;
    pub const STEP: u32 = 20;
    pub const SELECT: u32 = 21;
    pub const MIX: u32 = 22;
    pub const CLAMP01: u32 = 23;
    pub const POW: u32 = 24;
    pub const LOG: u32 = 25;
    pub const MOD: u32 = 26;
    pub const NOISE3: u32 = 29;
    pub const HASH: u32 = 31;
    pub const DOT3: u32 = 32;
    pub const LEN3: u32 = 33;
    pub const NORM3: u32 = 34;
    pub const ATAN2: u32 = 35;
    pub const BOXNOISE3: u32 = 62;
    pub const WX: u32 = 63;
    pub const WY: u32 = 64;
    pub const WZ: u32 = 65;
    pub const FADE5: u32 = 66;
    pub const FMA: u32 = 67;
    pub const CALL_SUBTAPE: u32 = 70;
    pub const RET_SUBTAPE: u32 = 71;
    pub const FOLD_SYMM: u32 = 72;
    pub const ADD_C: u32 = 76;
    pub const MUL_C: u32 = 77;
    pub const FMS: u32 = 78;
    pub const BOX_AX: u32 = 79;
    pub const SQ_ADD: u32 = 80;
    pub const LEN2: u32 = 81;
    pub const HERMITE3: u32 = 82;
    pub const SAT_FMA: u32 = 83;
    pub const SMAX: u32 = 84;
    pub const ABS_SIN: u32 = 87;
    pub const AFFINE_P: u32 = 88;
    pub const SMOOTHSTEP_C: u32 = 89;
    pub const MIX_C: u32 = 90;
    pub const SIN_C: u32 = 91;
}

/// Maps a 64-bit Tape ISA v3 opcode to its 7-bit arity-coded compact Tape v4-C opcode.
/// Returns `None` for integer ops and 64-bit-only ops (`SKIP_IF_GT`, `SKIP_IF_SCALE_LT`,
/// `LOAD`, `LERP_LOAD`, `FBM3`, `MOD_CELL`, `MOD_POLAR`, `MAT4_ACT`, etc.).
#[inline]
pub const fn v3_to_compact_op(code: u32) -> Option<u32> {
    use v3_op::*;
    Some(match code {
        NEG => C_NEG,
        ABS => C_ABS,
        SQRT => C_SQRT,
        SIN => C_SIN,
        COS => C_COS,
        EXP => C_EXP,
        LOG => C_LOG,
        COPY => C_COPY,
        FLOOR => C_FLOOR,
        FRACT => C_FRACT,
        CLAMP01 => C_CLAMP01,
        FADE5 => C_FADE5,
        HERMITE3 => C_HERMITE3,
        ABS_SIN => C_ABS_SIN,
        LEN3 => C_LEN3,
        ADD => C_ADD,
        SUB => C_SUB,
        MUL => C_MUL,
        DIV => C_DIV,
        MIN => C_MIN,
        MAX => C_MAX,
        STEP => C_STEP,
        MOD => C_MOD,
        ATAN2 => C_ATAN2,
        SQ_ADD => C_SQ_ADD,
        LEN2 => C_LEN2,
        DOT3 => C_DOT3,
        BOXNOISE3 => C_BOXNOISE3,
        FOLD_SYMM => C_FOLD_SYMM,
        FMA => C_FMA,
        FMS => C_FMS,
        SAT_FMA => C_SAT_FMA,
        MIX => C_MIX,
        SELECT => C_SELECT,
        NOISE3 => C_NOISE3,
        HASH => C_HASH,
        X => C_X,
        Y => C_Y,
        Z => C_Z,
        WX => C_WX,
        WY => C_WY,
        WZ => C_WZ,
        CONST => C_CONST,
        ADD_C => C_ADD_C,
        MUL_C => C_MUL_C,
        POW => C_POW,
        BOX_AX => C_BOX_AX,
        NORM3 => C_NORM3,
        AFFINE_P => C_AFFINE_P,
        SMOOTHSTEP_C => C_SMOOTHSTEP_C,
        MIX_C => C_MIX_C,
        SIN_C => C_SIN_C,
        SMIN => C_SMIN,
        SMAX => C_SMAX,
        CALL_SUBTAPE => C_CALL_SUBTAPE,
        RET_SUBTAPE => C_RET_SUBTAPE,
        _ => return None,
    })
}

/// Maps a compact Tape v4-C opcode back to its canonical 64-bit Tape ISA v3 opcode (`None` for `C_NOP`).
#[inline]
pub const fn compact_to_v3_op(code: u32) -> Option<u32> {
    use v3_op::*;
    Some(match code {
        C_NEG => NEG,
        C_ABS => ABS,
        C_SQRT => SQRT,
        C_SIN => SIN,
        C_COS => COS,
        C_EXP => EXP,
        C_LOG => LOG,
        C_COPY => COPY,
        C_FLOOR => FLOOR,
        C_FRACT => FRACT,
        C_CLAMP01 => CLAMP01,
        C_FADE5 => FADE5,
        C_HERMITE3 => HERMITE3,
        C_ABS_SIN => ABS_SIN,
        C_LEN3 => LEN3,
        C_ADD => ADD,
        C_SUB => SUB,
        C_MUL => MUL,
        C_DIV => DIV,
        C_MIN => MIN,
        C_MAX => MAX,
        C_STEP => STEP,
        C_MOD => MOD,
        C_ATAN2 => ATAN2,
        C_SQ_ADD => SQ_ADD,
        C_LEN2 => LEN2,
        C_DOT3 => DOT3,
        C_BOXNOISE3 => BOXNOISE3,
        C_FOLD_SYMM => FOLD_SYMM,
        C_FMA => FMA,
        C_FMS => FMS,
        C_SAT_FMA => SAT_FMA,
        C_MIX => MIX,
        C_SELECT => SELECT,
        C_NOISE3 => NOISE3,
        C_HASH => HASH,
        C_X => X,
        C_Y => Y,
        C_Z => Z,
        C_WX => WX,
        C_WY => WY,
        C_WZ => WZ,
        C_CONST => CONST,
        C_ADD_C => ADD_C,
        C_MUL_C => MUL_C,
        C_POW => POW,
        C_BOX_AX => BOX_AX,
        C_NORM3 => NORM3,
        C_AFFINE_P => AFFINE_P,
        C_SMOOTHSTEP_C => SMOOTHSTEP_C,
        C_MIX_C => MIX_C,
        C_SIN_C => SIN_C,
        C_SMIN => SMIN,
        C_SMAX => SMAX,
        C_CALL_SUBTAPE => CALL_SUBTAPE,
        C_RET_SUBTAPE => RET_SUBTAPE,
        _ => return None,
    })
}

// ---- Exact `f12` inline float (`1s, 5e, 6m` = IEEE `f16` with 4 zero LSBs) ----------------------

/// Decodes IEEE-754 binary16 bits to `f32` (exact, matches WGSL `unpack2x16float`).
#[inline]
pub fn f32_from_f16_bits(bits: u16) -> f32 {
    let sign = u32::from(bits >> 15) << 31;
    let exp = u32::from((bits >> 10) & 0x1F);
    let frac = u32::from(bits & 0x03FF);
    let out = if exp == 0 {
        if frac == 0 {
            sign
        } else {
            let mut e = -14i32;
            let mut m = frac;
            while (m & 0x0400) == 0 {
                m <<= 1;
                e -= 1;
            }
            m &= 0x03FF;
            sign | (((e + 127) as u32) << 23) | (m << 13)
        }
    } else if exp == 31 {
        sign | 0x7F80_0000 | (frac << 13)
    } else {
        sign | ((exp + 112) << 23) | (frac << 13)
    };
    f32::from_bits(out)
}

/// Encodes `f32` to IEEE-754 binary16 bits (round-to-nearest-even).
#[inline]
pub fn f16_bits_from_f32(x: f32) -> u16 {
    let b = x.to_bits();
    let sign = ((b >> 16) & 0x8000) as u16;
    let exp = ((b >> 23) & 0xFF) as i32;
    let frac = b & 0x007F_FFFF;
    if exp == 255 {
        return if frac == 0 { sign | 0x7C00 } else { sign | 0x7E00 | ((frac >> 13) as u16) };
    }
    let e = exp - 127 + 15;
    if e >= 31 {
        return sign | 0x7C00;
    }
    if e <= 0 {
        if e < -10 {
            return sign;
        }
        let m = (frac | 0x0080_0000) >> (14 - e);
        return sign | (((m + 1) >> 1) as u16);
    }
    let half_m = frac + 0x0000_0FFF + ((frac >> 13) & 1);
    if (half_m & 0x0080_0000) != 0 {
        return sign | (((e + 1) as u16) << 10);
    }
    sign | ((e as u16) << 10) | ((half_m >> 13) as u16)
}

/// Encodes `c` as an inline 12-bit `f12` (`1s, 5e, 6m` = IEEE `f16` with 4 zero LSBs) ONLY when
/// `decode_f12(imm).to_bits() == c.to_bits()` (0-ULP bit-exact, finite).
#[inline]
pub fn encode_f12(c: f32) -> Option<u32> {
    if !c.is_finite() {
        return None;
    }
    let h = f16_bits_from_f32(c);
    if (h & 0x000F) != 0 {
        return None;
    }
    let imm = u32::from(h >> 4);
    if decode_f12(imm).to_bits() == c.to_bits() {
        Some(imm)
    } else {
        None
    }
}

/// Decodes a 12-bit `f12` immediate into `f32` (matches `unpack2x16float((imm << 4) & 0xFFF0).x`).
#[inline]
pub fn decode_f12(imm12: u32) -> f32 {
    f32_from_f16_bits(((imm12 & 0x0FFF) << 4) as u16)
}

/// Branchless word decode matching WGSL `unpack2x16float((word >> 15u) & 0xFFF0u).x`.
#[inline]
pub fn decode_f12_from_word(word: u32) -> f32 {
    f32_from_f16_bits(((word >> 15) & 0xFFF0) as u16)
}

// ---- 32-bit word packers & quad packer ----------------------------------------------------------

/// Format R: `7b code | 6b dst | 6b a | 6b b | 6b t | 1b 0`.
#[inline]
pub const fn pack_r(code: u32, dst: u32, a: u32, b: u32, t: u32) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((b & 0x3F) << 19)
        | ((t & 0x3F) << 25)
}

/// Format I: `7b code | 6b dst | 6b a | 12b imm | 1b is_pool`.
#[inline]
pub const fn pack_i(code: u32, dst: u32, a: u32, imm: u32, is_pool: bool) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((imm & 0x0FFF) << 19)
        | ((is_pool as u32) << 31)
}

/// Format S (`SMIN`/`SMAX`): `7b code | 6b dst | 6b a | 6b b | 7b c_idx`.
#[inline]
pub const fn pack_s(code: u32, dst: u32, a: u32, b: u32, c_idx: u32) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((b & 0x3F) << 19)
        | ((c_idx & 0x7F) << 25)
}

/// Format C (`CALL_SUBTAPE`/`RET_SUBTAPE`): `7b code | 14b sub_off | 11b sub_len`.
#[inline]
pub const fn pack_c(code: u32, sub_off: u32, sub_len: u32) -> u32 {
    (code & 0x7F) | ((sub_off & 0x3FFF) << 7) | ((sub_len & 0x07FF) << 21)
}

/// Packs compact 32-bit words into `vec4u` quads (`4` ops per `vec4u`, trailing lanes `C_NOP = 0`).
pub fn pack_quads(words: &[u32]) -> Vec<[u32; 4]> {
    let mut quads = Vec::with_capacity((words.len() + 3) / 4);
    let mut i = 0usize;
    while i < words.len() {
        let x = words[i];
        let y = if i + 1 < words.len() { words[i + 1] } else { C_NOP };
        let z = if i + 2 < words.len() { words[i + 2] } else { C_NOP };
        let w = if i + 3 < words.len() { words[i + 3] } else { C_NOP };
        quads.push([x, y, z, w]);
        i += 4;
    }
    quads
}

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
        C_DIV => va / if vb.abs() < 1e-20 { 1e-20 } else { vb },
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
