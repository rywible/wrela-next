//! Static Tape ISA v5 structural verifier (Phase 0 base; expanded in Phase 1 with full WCET,
//! Region Capability, Trust Lattice, and outward-rounded NaN-free interval certification).

use crate::encode::{DecodedV5, decode_v5_word, is_valid_f12_bits};
use crate::spec::{Format, v5};

/// Structural certification failure code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    /// Non-zero reserved bit or invalid format word.
    NonCanonicalWord { pc: usize },
    /// `OP_EXT` (`127`) appeared at a `vec4u` lane other than `0` or `2`, or lacked its second word.
    MisalignedExtOp { pc: usize },
    /// Format I inline `f12` carried `e == 31` (NaN/Inf) or a binary16 subnormal (`e == 0 && m != 0`).
    InvalidF12Immediate { pc: usize, imm12: u16 },
    /// Register index exceeded tier capacity (`reg + width - 1 >= reg_cap`).
    RegisterOutOfBounds { pc: usize, reg: u8, cap: u8 },
}

/// Checks canonical Tape v5 word invariants, `OP_EXT` `{0, 2}` lane alignment, valid `f12`
/// immediates, and register bounds for a packed word stream.
pub fn certify_canonical_v5_words(words: &[u32], gp_cap: u8, allow_acc: bool) -> Result<(), CertError> {
    let max_reg = if allow_acc { 34u8 } else { gp_cap.saturating_sub(1) };
    let mut pc = 0usize;
    while pc < words.len() {
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        if Format::of_v5_code(code) == Format::E {
            if (pc & 1) != 0 || pc + 1 >= words.len() {
                return Err(CertError::MisalignedExtOp { pc });
            }
            let Some(DecodedV5::E { dst, a, b, t, .. }) = decode_v5_word(w0, Some(words[pc + 1])) else {
                return Err(CertError::NonCanonicalWord { pc });
            };
            for r in [dst, a, b, t] {
                if r > max_reg {
                    return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
                }
            }
            pc += 2;
            continue;
        }
        let Some(dec) = decode_v5_word(w0, None) else {
            return Err(CertError::NonCanonicalWord { pc });
        };
        match dec {
            DecodedV5::R { dst, a, b, t, .. } => {
                for r in [dst, a, b, t] {
                    if r > max_reg {
                        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
                    }
                }
            }
            DecodedV5::I { code, dst, a, imm12, is_pool } => {
                if dst > max_reg {
                    return Err(CertError::RegisterOutOfBounds { pc, reg: dst, cap: gp_cap });
                }
                if a > max_reg {
                    return Err(CertError::RegisterOutOfBounds { pc, reg: a, cap: gp_cap });
                }
                let uses_f12 = !is_pool
                    && code != v5::ENV as u8
                    && code != v5::FOR_BOUNDED as u8
                    && code != v5::END_FOR as u8
                    && code != v5::SKIP_IF_GT as u8
                    && code != v5::SKIP_IF_SCALE_LT as u8
                    && code != v5::SKIP_IF_FALSE as u8
                    && code != v5::SEG_END as u8;
                if uses_f12 && !is_valid_f12_bits(imm12 as u32) {
                    return Err(CertError::InvalidF12Immediate { pc, imm12 });
                }
            }
            DecodedV5::M { dst, idx, .. } => {
                if dst > max_reg {
                    return Err(CertError::RegisterOutOfBounds { pc, reg: dst, cap: gp_cap });
                }
                if idx > max_reg {
                    return Err(CertError::RegisterOutOfBounds { pc, reg: idx, cap: gp_cap });
                }
            }
            DecodedV5::S { dst, a, b, .. } => {
                for r in [dst, a, b] {
                    if r > max_reg {
                        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
                    }
                }
            }
            DecodedV5::P { dst, a, .. } => {
                for r in [dst, a] {
                    if r > max_reg {
                        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
                    }
                }
            }
            DecodedV5::C { .. } | DecodedV5::E { .. } => {}
        }
        pc += 1;
    }
    Ok(())
}
