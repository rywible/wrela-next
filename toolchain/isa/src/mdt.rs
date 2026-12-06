//! Certified Ring 2 Macro Definition Table (MDT) and load-time macro expander with PC & `OP_EXT`
//! `{0, 2}` quad relocation (`docs/plans/universal-tape-isa.md` §3 & Phase 1).

use alloc::vec;
use alloc::vec::Vec;

use crate::encode::{DecodedV5, decode_v5_word, pack_c, pack_e, pack_i, pack_p, pack_r, pack_s};
use crate::spec::{Format, Ring, v5, v5_spec};

/// Maximum number of ephemeral Ring 2 PGO superinstruction slots (`96..=125`).
pub const RING2_SLOTS: usize = 30;

/// One certified Ring 2 macro definition stored in a `.wtape` v2 Macro Definition Table (MDT).
///
/// Inside `body`, sentinel register indices `60`, `61`, `62`, `63` bind to the call site's
/// `(dst, a, b, t)` registers respectively, and any scratch register must belong to `scratch_mask`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroDef {
    /// Slot index `0..30` corresponding to opcode `96 + slot`.
    pub slot: u8,
    /// Exact Ring 0+1 instruction sequence (zero Ring 2 ops permitted).
    pub body: Vec<u32>,
    /// Bitmask of caller-dead scratch GP registers (`0..60`) this macro may clobber.
    pub scratch_mask: u64,
}

/// Sentinel placeholder register IDs inside a `MacroDef::body`.
pub const MACRO_ARG_DST: u8 = 60;
pub const MACRO_ARG_A: u8 = 61;
pub const MACRO_ARG_B: u8 = 62;
pub const MACRO_ARG_T: u8 = 63;

/// Certified Ring 2 Macro Definition Table shipped in `.wtape` v2 headers and bound by a
/// `>= 128`-bit SHA-256 prefix hash in `WTZ3` packets.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MacroTable {
    pub defs: Vec<MacroDef>,
}

/// Error returned when certifying or expanding a Ring 2 MDT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MdtError {
    SlotOutOfRange { slot: u8 },
    DuplicateSlot { slot: u8 },
    NestedRing2 { slot: u8, pc: usize },
    EmptyMacro { slot: u8 },
    UndeclaredScratchWrite { slot: u8, reg: u8 },
    InvalidMacroWord { slot: u8, pc: usize },
    UndefinedSlot { pc: usize, slot: u8 },
    ExpandedLenExceeded { expanded: usize, limit: usize },
    RelocationOverflow { pc: usize },
    ForbiddenMacroOp { slot: u8, pc: usize },
    MdtHashMismatch,
}

impl MacroTable {
    pub fn new() -> Self {
        Self { defs: Vec::new() }
    }

    /// Certifies every Ring 2 macro is acyclic (zero Ring 2 nesting), non-empty, well-formed,
    /// and writes only `MACRO_ARG_DST` (`60`) or declared `scratch_mask` registers.
    pub fn certify(&self) -> Result<(), MdtError> {
        let mut seen = [false; RING2_SLOTS];
        for m in &self.defs {
            if (m.slot as usize) >= RING2_SLOTS {
                return Err(MdtError::SlotOutOfRange { slot: m.slot });
            }
            if seen[m.slot as usize] {
                return Err(MdtError::DuplicateSlot { slot: m.slot });
            }
            seen[m.slot as usize] = true;
            if m.body.is_empty() {
                return Err(MdtError::EmptyMacro { slot: m.slot });
            }
            let mut pc = 0usize;
            while pc < m.body.len() {
                let w0 = m.body[pc];
                let code = (w0 & 0x7F) as u8;
                if v5_spec(code).ring == Ring::Ring2 {
                    return Err(MdtError::NestedRing2 { slot: m.slot, pc });
                }
                let dec = if Format::of_v5_code(code) == Format::E {
                    if pc + 1 >= m.body.len() {
                        return Err(MdtError::InvalidMacroWord { slot: m.slot, pc });
                    }
                    let d = decode_v5_word(w0, Some(m.body[pc + 1]))
                        .ok_or(MdtError::InvalidMacroWord { slot: m.slot, pc })?;
                    pc += 2;
                    d
                } else {
                    let d = decode_v5_word(w0, None)
                        .ok_or(MdtError::InvalidMacroWord { slot: m.slot, pc })?;
                    pc += 1;
                    d
                };
                let dst_info: Option<(u8, u8)> = match dec {
                    DecodedV5::R { code, dst, .. } if code != v5::NOP as u8 => {
                        let w = if v5_spec(code).writes_vec3 { 3 } else { 1 };
                        Some((dst, w))
                    }
                    DecodedV5::I { code, dst, .. } => {
                        if matches!(
                            code as u32,
                            v5::FOR_BOUNDED
                                | v5::END_FOR
                                | v5::SKIP_IF_GT
                                | v5::SKIP_IF_SCALE_LT
                                | v5::SKIP_IF_FALSE
                                | v5::SEG_END
                        ) {
                            return Err(MdtError::ForbiddenMacroOp { slot: m.slot, pc });
                        }
                        Some((dst, 1))
                    }
                    DecodedV5::S { dst, .. } => Some((dst, 1)),
                    DecodedV5::P { code, dst, .. } => {
                        let w = if v5_spec(code).writes_vec3 { 3 } else { 1 };
                        Some((dst, w))
                    }
                    DecodedV5::E { ext_op, dst, .. } => {
                        let w = match ext_op {
                            crate::spec::ext::TWO_SUM
                            | crate::spec::ext::DF_ADD
                            | crate::spec::ext::DF_MUL => 2,
                            crate::spec::ext::MBOIT4_ACCUM => 5,
                            crate::spec::ext::SE3_EXP => 4,
                            crate::spec::ext::MOD_CELL
                            | crate::spec::ext::MOD_POLAR
                            | crate::spec::ext::MAT4_ACT => 3,
                            _ => 1,
                        };
                        Some((dst, w))
                    }
                    DecodedV5::M { .. } | DecodedV5::C { .. } => {
                        return Err(MdtError::ForbiddenMacroOp { slot: m.slot, pc });
                    }
                    _ => None,
                };
                if let Some((d, width)) = dst_info {
                    for k in 0..width {
                        let r = d.saturating_add(k);
                        let ok = (r == MACRO_ARG_DST && width == 1)
                            || (r < 60 && ((m.scratch_mask >> r) & 1) != 0)
                            || (d == MACRO_ARG_DST && k == 0);
                        if !ok {
                            return Err(MdtError::UndeclaredScratchWrite { slot: m.slot, reg: r });
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn get(&self, slot: u8) -> Option<&MacroDef> {
        self.defs.iter().find(|d| d.slot == slot)
    }

    /// Deterministic canonical serialization of the MDT for SHA-256 hashing and `.wtape` v2 framing.
    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut sorted: Vec<&MacroDef> = self.defs.iter().collect();
        sorted.sort_by_key(|d| d.slot);
        let mut out = Vec::new();
        out.extend_from_slice(&(sorted.len() as u16).to_le_bytes());
        for d in sorted {
            out.push(d.slot);
            out.extend_from_slice(&(d.body.len() as u16).to_le_bytes());
            out.extend_from_slice(&d.scratch_mask.to_le_bytes());
            for &w in &d.body {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        out
    }

    /// Decodes a serialized MDT back into a [`MacroTable`] and certifies it.
    pub fn decode_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 2 {
            return None;
        }
        let count = u16::from_le_bytes([bytes[0], bytes[1]]) as usize;
        let mut off = 2usize;
        let mut defs = Vec::with_capacity(count);
        for _ in 0..count {
            if off + 11 > bytes.len() {
                return None;
            }
            let slot = bytes[off];
            let body_len = u16::from_le_bytes([bytes[off + 1], bytes[off + 2]]) as usize;
            let scratch_mask = u64::from_le_bytes(bytes[off + 3..off + 11].try_into().ok()?);
            off += 11;
            if off + body_len * 4 > bytes.len() {
                return None;
            }
            let mut body = Vec::with_capacity(body_len);
            for _ in 0..body_len {
                body.push(u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?));
                off += 4;
            }
            defs.push(MacroDef { slot, body, scratch_mask });
        }
        if off != bytes.len() {
            return None;
        }
        let tbl = Self { defs };
        tbl.certify().ok()?;
        Some(tbl)
    }
}

#[inline]
fn subst_reg(r: u8, dst: u8, a: u8, b: u8, t: u8) -> u32 {
    match r {
        MACRO_ARG_DST => dst as u32,
        MACRO_ARG_A => a as u32,
        MACRO_ARG_B => b as u32,
        MACRO_ARG_T => t as u32,
        other => other as u32,
    }
}

/// Expands all Ring 2 opcodes (`96..=125`) in `words` into pure Ring 0+1 words using `mdt`,
/// maintaining exact `OP_EXT` `{0, 2}` even-PC alignment and relocating every `SKIP_IF_*` and
/// tape-relative `CALL_SUBTAPE` offset.
pub fn expand_ring2_macros(
    words: &[u32],
    mdt: &MacroTable,
    max_expanded_words: usize,
) -> Result<Vec<u32>, MdtError> {
    mdt.certify()?;
    let n = words.len();
    // Pre-scan all `CALL_SUBTAPE` entry PCs so we pad each subtape entry to a 4-word quad boundary.
    let mut subtape_heads = vec![false; n + 1];
    {
        let mut spc = 0usize;
        while spc < n {
            let w0 = words[spc];
            let code = (w0 & 0x7F) as u8;
            if Format::of_v5_code(code) == Format::E {
                spc += 2;
                continue;
            }
            if let Some(DecodedV5::C { rel_off, sub_len }) = decode_v5_word(w0, None)
                && sub_len > 0
            {
                let target = (rel_off as usize) * 4;
                if target >= n || target + sub_len as usize > n {
                    return Err(MdtError::RelocationOverflow { pc: spc });
                }
                subtape_heads[target] = true;
            }
            spc += 1;
        }
    }

    let mut old_to_new: Vec<usize> = vec![0; n + 1];
    let mut out: Vec<u32> = Vec::with_capacity(n);
    // Track skip/call patch locations `(new_pc, old_pc, DecodedV5)` for exact relocation.
    let mut relocs: Vec<(usize, usize, DecodedV5)> = Vec::new();

    let mut pc = 0usize;
    while pc < n {
        if subtape_heads[pc] {
            while (out.len() & 3) != 0 {
                out.push(v5::NOP);
            }
        }
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        let fmt = Format::of_v5_code(code);

        if fmt == Format::E {
            if (out.len() & 1) != 0 {
                out.push(v5::NOP);
            }
            old_to_new[pc] = out.len();
            if pc + 1 >= n {
                return Err(MdtError::InvalidMacroWord { slot: 0, pc });
            }
            out.push(w0);
            out.push(words[pc + 1]);
            pc += 2;
        } else if v5_spec(code).ring == Ring::Ring2 {
            old_to_new[pc] = out.len();
            let slot = code - v5::RING2_BASE as u8;
            let def = mdt.get(slot).ok_or(MdtError::UndefinedSlot { pc, slot })?;
            let Some(DecodedV5::R { dst, a, b, t, .. }) = decode_v5_word(w0, None) else {
                return Err(MdtError::InvalidMacroWord { slot, pc });
            };
            let mut mpc = 0usize;
            while mpc < def.body.len() {
                let mw0 = def.body[mpc];
                let mc = (mw0 & 0x7F) as u8;
                if Format::of_v5_code(mc) == Format::E {
                    if (out.len() & 1) != 0 {
                        out.push(v5::NOP);
                    }
                    let Some(DecodedV5::E { ext_op, dst: md, a: ma, flag, b: mb, t: mt, imm20 }) =
                        decode_v5_word(mw0, Some(def.body[mpc + 1]))
                    else {
                        return Err(MdtError::InvalidMacroWord { slot, pc });
                    };
                    let [ew0, ew1] = pack_e(
                        ext_op,
                        subst_reg(md, dst, a, b, t),
                        subst_reg(ma, dst, a, b, t),
                        flag,
                        subst_reg(mb, dst, a, b, t),
                        subst_reg(mt, dst, a, b, t),
                        imm20,
                    );
                    out.push(ew0);
                    out.push(ew1);
                    mpc += 2;
                } else {
                    let Some(dec) = decode_v5_word(mw0, None) else {
                        return Err(MdtError::InvalidMacroWord { slot, pc });
                    };
                    let rewritten = match dec {
                        DecodedV5::R { code: rc, dst: md, a: ma, b: mb, t: mt } => pack_r(
                            rc as u32,
                            subst_reg(md, dst, a, b, t),
                            subst_reg(ma, dst, a, b, t),
                            subst_reg(mb, dst, a, b, t),
                            subst_reg(mt, dst, a, b, t),
                        ),
                        DecodedV5::I { code: ic, dst: md, a: ma, imm12, is_pool } => pack_i(
                            ic as u32,
                            subst_reg(md, dst, a, b, t),
                            subst_reg(ma, dst, a, b, t),
                            imm12 as u32,
                            is_pool,
                        ),
                        DecodedV5::S { code: sc, dst: md, a: ma, b: mb, imm7 } => pack_s(
                            sc as u32,
                            subst_reg(md, dst, a, b, t),
                            subst_reg(ma, dst, a, b, t),
                            subst_reg(mb, dst, a, b, t),
                            imm7 as u32,
                        ),
                        DecodedV5::P { code: pc_op, dst: md, a: ma, pool_idx, is_pose } => pack_p(
                            pc_op as u32,
                            subst_reg(md, dst, a, b, t),
                            subst_reg(ma, dst, a, b, t),
                            pool_idx as u32,
                            is_pose,
                        ),
                        _ => return Err(MdtError::ForbiddenMacroOp { slot, pc }),
                    };
                    out.push(rewritten);
                    mpc += 1;
                }
            }
            pc += 1;
        } else {
            old_to_new[pc] = out.len();
            if let Some(dec) = decode_v5_word(w0, None) {
                let needs_reloc = matches!(
                    dec,
                    DecodedV5::I { code: c, .. }
                        if matches!(
                            c as u32,
                            v5::SKIP_IF_GT | v5::SKIP_IF_SCALE_LT | v5::SKIP_IF_FALSE
                        )
                ) || matches!(dec, DecodedV5::C { sub_len, .. } if sub_len > 0);
                if needs_reloc {
                    relocs.push((out.len(), pc, dec));
                }
            }
            out.push(w0);
            pc += 1;
        }
        if out.len() > max_expanded_words {
            return Err(MdtError::ExpandedLenExceeded {
                expanded: out.len(),
                limit: max_expanded_words,
            });
        }
    }
    old_to_new[n] = out.len();

    // Relocate forward skips and tape-relative subtape calls to post-expansion PCs.
    for (new_pc, old_pc, dec) in relocs {
        match dec {
            DecodedV5::I { code, dst, a, imm12, is_pool } => {
                let old_target = old_pc + 1 + imm12 as usize;
                if old_target > n {
                    return Err(MdtError::RelocationOverflow { pc: old_pc });
                }
                let new_target = old_to_new[old_target];
                let new_delta = new_target.saturating_sub(new_pc + 1);
                if new_delta > 0xFFF {
                    return Err(MdtError::RelocationOverflow { pc: old_pc });
                }
                out[new_pc] = pack_i(code as u32, dst as u32, a as u32, new_delta as u32, is_pool);
            }
            DecodedV5::C { rel_off, sub_len } => {
                let old_sub_start = (rel_off as usize) * 4;
                let old_sub_end = old_sub_start + sub_len as usize;
                if old_sub_end > n {
                    return Err(MdtError::RelocationOverflow { pc: old_pc });
                }
                let new_sub_start = old_to_new[old_sub_start];
                let new_sub_end = old_to_new[old_sub_end];
                let new_len = new_sub_end.saturating_sub(new_sub_start);
                if (new_sub_start & 3) != 0 || (new_sub_start / 4) > 0x3FFF || new_len > 0x7FF {
                    return Err(MdtError::RelocationOverflow { pc: old_pc });
                }
                out[new_pc] = pack_c(
                    v5::CALL_SUBTAPE,
                    (new_sub_start / 4) as u32,
                    new_len as u32,
                );
            }
            _ => {}
        }
    }

    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{encode_f12_v5, pack_i, pack_r};

    #[test]
    fn mdt_certifies_expands_and_relocates_skips() {
        // Macro slot 0: `dst = (a * b) + t` via scratch reg 15 (`MUL 15, a, b; ADD dst, 15, t`).
        let m0 = MacroDef {
            slot: 0,
            body: vec![
                pack_r(v5::MUL, 15, MACRO_ARG_A as u32, MACRO_ARG_B as u32, 0),
                pack_r(v5::ADD, MACRO_ARG_DST as u32, 15, MACRO_ARG_T as u32, 0),
            ],
            scratch_mask: 1u64 << 15,
        };
        let mut mdt = MacroTable::new();
        mdt.defs.push(m0);
        assert!(mdt.certify().is_ok());

        // Round-trip serialization.
        let bytes = mdt.encode_bytes();
        let decoded = MacroTable::decode_bytes(&bytes).expect("decode MDT");
        assert_eq!(decoded, mdt);

        // Program with SKIP_IF_FALSE over a Ring 2 macro call:
        // pc=0: SKIP_IF_FALSE(0, 1) -> skips pc=1 (macro slot 0), lands on pc=2 (ADD_C)
        let prog = vec![
            pack_i(v5::SKIP_IF_FALSE, 0, 0, 1, false),
            pack_r(v5::RING2_BASE, 3, 0, 1, 2),
            pack_i(v5::ADD_C, 3, 3, encode_f12_v5(1.0).unwrap(), false),
        ];
        let expanded = expand_ring2_macros(&prog, &mdt, 64).expect("expand");
        // Expanded has 4 words; SKIP_IF_FALSE at pc=0 must now skip 2 words to land on pc=3!
        assert_eq!(expanded.len(), 4);
        assert_eq!(
            decode_v5_word(expanded[0], None),
            Some(DecodedV5::I { code: v5::SKIP_IF_FALSE as u8, dst: 0, a: 0, imm12: 2, is_pool: false })
        );

        // Reject nested Ring 2 macro.
        let mut bad = MacroTable::new();
        bad.defs.push(MacroDef {
            slot: 1,
            body: vec![pack_r(v5::RING2_BASE, MACRO_ARG_DST as u32, 0, 0, 0)],
            scratch_mask: 0,
        });
        assert_eq!(bad.certify(), Err(MdtError::NestedRing2 { slot: 1, pc: 0 }));
    }
}
