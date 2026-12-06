//! Single-source Tape ISA binary packers, unpackers, exact `f12` codec, and quad packer (§5.1).

use alloc::vec::Vec;

use crate::spec::{Format, v4c, v5};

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
        // True IEEE-754 round-to-nearest-even for binary16 subnormals.
        let sig = frac | 0x0080_0000;
        let shift = (14 - e) as u32; // in 14..=24
        let half = 1u32 << (shift - 1);
        let mask = (1u32 << shift) - 1;
        let rem = sig & mask;
        let mut q = sig >> shift;
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        return sign | (q as u16);
    }
    let half_m = frac + 0x0000_0FFF + ((frac >> 13) & 1);
    if (half_m & 0x0080_0000) != 0 {
        return sign | (((e + 1) as u16) << 10);
    }
    sign | ((e as u16) << 10) | ((half_m >> 13) as u16)
}

/// Returns true iff `imm12` is a canonical Tape v5 `f12` bit pattern:
/// rejects `e == 31` (NaN/Inf) and `f16` subnormals (`e == 0 && m != 0`).
#[inline]
pub const fn is_valid_f12_bits(imm12: u32) -> bool {
    let v = imm12 & 0x0FFF;
    let exp = (v >> 6) & 0x1F;
    let mant = v & 0x3F;
    exp != 31 && !(exp == 0 && mant != 0)
}

/// Encodes `c` as a 0-ULP bit-exact 12-bit `f12` immediate (`f16` with 4 zero LSBs).
/// Compatible with Tape v4-C (byte-identical for Phase 0).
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

/// Strict Tape v5 `f12` encoder: rejects `e == 31` (NaN/Inf) and `f16` subnormals (`e == 0 && m != 0`)
/// so GPU FTZ never alters decoded immediates.
#[inline]
pub fn encode_f12_v5(c: f32) -> Option<u32> {
    let imm = encode_f12(c)?;
    if is_valid_f12_bits(imm) { Some(imm) } else { None }
}

/// Decodes a 12-bit `f12` immediate into `f32` (matches `unpack2x16float((imm << 4) & 0xFFF0).x`).
#[inline]
pub fn decode_f12(imm12: u32) -> f32 {
    f32_from_f16_bits(((imm12 & 0x0FFF) << 4) as u16)
}

/// Strict Tape v5 `f12` decoder rejecting invalid `e == 31` or subnormal bit patterns.
#[inline]
pub fn decode_f12_v5(imm12: u32) -> Option<f32> {
    if is_valid_f12_bits(imm12) { Some(decode_f12(imm12)) } else { None }
}

/// Branchless word decode matching WGSL `unpack2x16float((word >> 15u) & 0xFFF0u).x`.
#[inline]
pub fn decode_f12_from_word(word: u32) -> f32 {
    f32_from_f16_bits(((word >> 15) & 0xFFF0) as u16)
}

// ---- 32-bit word packers (§5.1) -----------------------------------------------------------------

/// Format R: `7b code | 6b dst | 6b a | 6b b | 6b t | 1b 0`.
#[inline]
pub const fn pack_r(code: u32, dst: u32, a: u32, b: u32, t: u32) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((b & 0x3F) << 19)
        | ((t & 0x3F) << 25)
}

/// Format M: `7b code | 6b dst | 6b base | 6b idx | 7b imm7`.
#[inline]
pub const fn pack_m(code: u32, dst: u32, base: u32, idx: u32, imm7: u32) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((base & 0x3F) << 13)
        | ((idx & 0x3F) << 19)
        | ((imm7 & 0x7F) << 25)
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

/// Format S: `7b code | 6b dst | 6b a | 6b b | 7b imm7`.
#[inline]
pub const fn pack_s(code: u32, dst: u32, a: u32, b: u32, imm7: u32) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((b & 0x3F) << 19)
        | ((imm7 & 0x7F) << 25)
}

/// Format P: `7b code | 6b dst | 6b a | 12b pool_idx | 1b is_pose`.
#[inline]
pub const fn pack_p(code: u32, dst: u32, a: u32, pool_idx: u32, is_pose: bool) -> u32 {
    (code & 0x7F)
        | ((dst & 0x3F) << 7)
        | ((a & 0x3F) << 13)
        | ((pool_idx & 0x0FFF) << 19)
        | ((is_pose as u32) << 31)
}

/// Format C (`CALL_SUBTAPE`/`RET_SUBTAPE`): `7b code | 14b rel_off | 11b sub_len`.
#[inline]
pub const fn pack_c(code: u32, rel_off: u32, sub_len: u32) -> u32 {
    (code & 0x7F) | ((rel_off & 0x3FFF) << 7) | ((sub_len & 0x07FF) << 21)
}

/// Format E (`OP_EXT = 127`, 2 words, must start at `vec4u` lane `0` or `2`):
/// W0: `7b 127 | 12b ext_op | 6b dst | 6b a | 1b flag`
/// W1: `6b b | 6b t | 20b imm20`
#[inline]
pub const fn pack_e(
    ext_op: u16,
    dst: u32,
    a: u32,
    flag: bool,
    b: u32,
    t: u32,
    imm20: u32,
) -> [u32; 2] {
    let w0 = (v5::OP_EXT & 0x7F)
        | ((ext_op as u32 & 0x0FFF) << 7)
        | ((dst & 0x3F) << 19)
        | ((a & 0x3F) << 25)
        | ((flag as u32) << 31);
    let w1 = (b & 0x3F) | ((t & 0x3F) << 6) | ((imm20 & 0x000F_FFFF) << 12);
    [w0, w1]
}

/// Legacy 64-bit Tape v3 `word0` packer (single source of truth replacing `splice::tape_w0`).
#[inline]
pub const fn pack_v3_w0(code: u32, dst: u32, a: u32, b: u32) -> u32 {
    (code & 0x7F) | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24)
}

/// Packs compact 32-bit words into `vec4u` quads (`4` ops per `vec4u`, trailing lanes `C_NOP = 0`).
pub fn pack_quads(words: &[u32]) -> Vec<[u32; 4]> {
    let mut quads = Vec::with_capacity(words.len().div_ceil(4));
    let mut i = 0usize;
    while i < words.len() {
        let x = words[i];
        let y = if i + 1 < words.len() { words[i + 1] } else { v4c::C_NOP };
        let z = if i + 2 < words.len() { words[i + 2] } else { v4c::C_NOP };
        let w = if i + 3 < words.len() { words[i + 3] } else { v4c::C_NOP };
        quads.push([x, y, z, w]);
        i += 4;
    }
    quads
}

// ---- Canonical Tape v5 decoder ------------------------------------------------------------------

/// Decoded Tape ISA v5 instruction across all 7 collision-free formats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedV5 {
    R { code: u8, dst: u8, a: u8, b: u8, t: u8 },
    M { code: u8, dst: u8, base: u8, idx: u8, imm7: u8 },
    I { code: u8, dst: u8, a: u8, imm12: u16, is_pool: bool },
    S { code: u8, dst: u8, a: u8, b: u8, imm7: u8 },
    P { code: u8, dst: u8, a: u8, pool_idx: u16, is_pose: bool },
    C { rel_off: u16, sub_len: u16 },
    E { ext_op: u16, dst: u8, a: u8, flag: bool, b: u8, t: u8, imm20: u32 },
}

/// Decodes a Tape ISA v5 instruction from `(w0, optional_w1)`.
#[inline]
pub const fn decode_v5_word(w0: u32, w1: Option<u32>) -> Option<DecodedV5> {
    let code = (w0 & 0x7F) as u8;
    match Format::of_v5_code(code) {
        Format::R => {
            if (w0 >> 31) != 0 {
                return None;
            }
            Some(DecodedV5::R {
                code,
                dst: ((w0 >> 7) & 0x3F) as u8,
                a: ((w0 >> 13) & 0x3F) as u8,
                b: ((w0 >> 19) & 0x3F) as u8,
                t: ((w0 >> 25) & 0x3F) as u8,
            })
        }
        Format::M => Some(DecodedV5::M {
            code,
            dst: ((w0 >> 7) & 0x3F) as u8,
            base: ((w0 >> 13) & 0x3F) as u8,
            idx: ((w0 >> 19) & 0x3F) as u8,
            imm7: ((w0 >> 25) & 0x7F) as u8,
        }),
        Format::I => Some(DecodedV5::I {
            code,
            dst: ((w0 >> 7) & 0x3F) as u8,
            a: ((w0 >> 13) & 0x3F) as u8,
            imm12: ((w0 >> 19) & 0x0FFF) as u16,
            is_pool: (w0 >> 31) != 0,
        }),
        Format::S => Some(DecodedV5::S {
            code,
            dst: ((w0 >> 7) & 0x3F) as u8,
            a: ((w0 >> 13) & 0x3F) as u8,
            b: ((w0 >> 19) & 0x3F) as u8,
            imm7: ((w0 >> 25) & 0x7F) as u8,
        }),
        Format::P => Some(DecodedV5::P {
            code,
            dst: ((w0 >> 7) & 0x3F) as u8,
            a: ((w0 >> 13) & 0x3F) as u8,
            pool_idx: ((w0 >> 19) & 0x0FFF) as u16,
            is_pose: (w0 >> 31) != 0,
        }),
        Format::C => Some(DecodedV5::C {
            rel_off: ((w0 >> 7) & 0x3FFF) as u16,
            sub_len: ((w0 >> 21) & 0x07FF) as u16,
        }),
        Format::E => {
            let Some(w1) = w1 else { return None };
            Some(DecodedV5::E {
                ext_op: ((w0 >> 7) & 0x0FFF) as u16,
                dst: ((w0 >> 19) & 0x3F) as u8,
                a: ((w0 >> 25) & 0x3F) as u8,
                flag: (w0 >> 31) != 0,
                b: (w1 & 0x3F) as u8,
                t: ((w1 >> 6) & 0x3F) as u8,
                imm20: (w1 >> 12) & 0x000F_FFFF,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spec::{V5_SPECS, build_c_to_v3_table, compact_to_v3_op, v3_to_compact_op};

    #[test]
    fn exhaustive_2_to_7_v5_format_band_and_roundtrip() {
        assert_eq!(V5_SPECS.len(), 128);
        for code in 0u8..128 {
            let spec = &V5_SPECS[code as usize];
            assert_eq!(spec.v5_code, code);
            let fmt = Format::of_v5_code(code);
            assert_eq!(spec.format, fmt, "format mismatch on opcode {code} ({})", spec.name);
            match fmt {
                Format::R => {
                    let w = pack_r(code as u32, 31, 17, 29, 13);
                    assert_eq!(
                        decode_v5_word(w, None),
                        Some(DecodedV5::R { code, dst: 31, a: 17, b: 29, t: 13 })
                    );
                    assert_eq!(decode_v5_word(w | (1 << 31), None), None);
                }
                Format::M => {
                    let w = pack_m(code as u32, 12, 3, 21, 99);
                    assert_eq!(
                        decode_v5_word(w, None),
                        Some(DecodedV5::M { code, dst: 12, base: 3, idx: 21, imm7: 99 })
                    );
                }
                Format::I => {
                    for is_pool in [false, true] {
                        let w = pack_i(code as u32, 9, 22, 0x0ABC, is_pool);
                        assert_eq!(
                            decode_v5_word(w, None),
                            Some(DecodedV5::I { code, dst: 9, a: 22, imm12: 0x0ABC, is_pool })
                        );
                    }
                }
                Format::S => {
                    let w = pack_s(code as u32, 5, 11, 23, 77);
                    assert_eq!(
                        decode_v5_word(w, None),
                        Some(DecodedV5::S { code, dst: 5, a: 11, b: 23, imm7: 77 })
                    );
                }
                Format::P => {
                    for is_pose in [false, true] {
                        let w = pack_p(code as u32, 4, 8, 0x0321, is_pose);
                        assert_eq!(
                            decode_v5_word(w, None),
                            Some(DecodedV5::P { code, dst: 4, a: 8, pool_idx: 0x0321, is_pose })
                        );
                    }
                }
                Format::C => {
                    let w = pack_c(code as u32, 1234, 567);
                    assert_eq!(
                        decode_v5_word(w, None),
                        Some(DecodedV5::C { rel_off: 1234, sub_len: 567 })
                    );
                }
                Format::E => {
                    for flag in [false, true] {
                        let [w0, w1] = pack_e(19, 7, 15, flag, 27, 33, 0x000A_BCDE);
                        assert_eq!(decode_v5_word(w0, None), None);
                        assert_eq!(
                            decode_v5_word(w0, Some(w1)),
                            Some(DecodedV5::E {
                                ext_op: 19,
                                dst: 7,
                                a: 15,
                                flag,
                                b: 27,
                                t: 33,
                                imm20: 0x000A_BCDE,
                            })
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn exhaustive_f12_roundtrip_and_v5_validity() {
        for imm12 in 0u32..4096 {
            let exp = (imm12 >> 6) & 0x1F;
            let mant = imm12 & 0x3F;
            let valid = is_valid_f12_bits(imm12);
            if exp == 31 || (exp == 0 && mant != 0) {
                assert!(!valid, "f12 {imm12:#05x} must be invalid in Tape v5");
                assert!(decode_f12_v5(imm12).is_none());
            } else {
                assert!(valid, "f12 {imm12:#05x} must be valid in Tape v5");
                let f = decode_f12_v5(imm12).unwrap();
                assert!(f.is_finite());
                assert_eq!(encode_f12_v5(f), Some(imm12));
                let w = pack_i(v5::CONST, 0, 0, imm12, false);
                assert_eq!(decode_f12_from_word(w).to_bits(), f.to_bits());
            }
        }
    }

    #[test]
    fn v4c_and_v3_mapping_bijection() {
        let tbl = build_c_to_v3_table();
        for c in 1u32..128 {
            if let Some(v3c) = compact_to_v3_op(c) {
                assert_eq!(v3_to_compact_op(v3c), Some(c));
                assert_eq!(tbl[c as usize], v3c);
            }
        }
    }
}
