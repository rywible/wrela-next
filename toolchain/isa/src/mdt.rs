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
/// `58, 59` are remapped scratch sentinels substituted to `peak_regs` / `peak_regs + 1 < tier_reg_cap`
/// at expansion time so Ring 2 works safely on `deck_micro12` and `deck_fast32` without aliasing.
pub const MACRO_SCRATCH_0: u8 = 58;
pub const MACRO_SCRATCH_1: u8 = 59;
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
    /// Macro writes `MACRO_ARG_DST` (`60`) before the last read of `MACRO_ARG_A/B/T` (`61..=63`),
    /// which causes unsound early clobber when a call site aliases `dst == a/b/t`.
    EarlyClobber { slot: u8, write_pc: usize, last_read_pc: usize },
    /// Macro performs a multi-register write (`width > 1`) on `MACRO_ARG_DST` where `dst + width`
    /// would exceed `peak_regs` or alias caller state.
    MultiRegDstExceedsPeak { slot: u8, dst: u8, width: u8, peak_regs: u8 },
    /// Remapped scratch sentinel (`58`/`59`) or `scratch_mask` exceeds `tier_reg_cap` or aliases live regs.
    ScratchOverflow { slot: u8, needed: u8, cap: u8 },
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
            let mut first_write_dst: Option<usize> = None;
            let mut last_read_arg: Option<usize> = None;
            while pc < m.body.len() {
                let inst_pc = pc;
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
                // Track all reads of input argument sentinels `61..=63` (`MACRO_ARG_A/B/T`)
                // for `first_write(60) >= last_read(61..=63)` early-clobber soundness.
                let mut record_read = |r: u8| {
                    if (MACRO_ARG_A..=MACRO_ARG_T).contains(&r) {
                        last_read_arg = Some(last_read_arg.map_or(inst_pc, |p| p.max(inst_pc)));
                    }
                };
                match dec {
                    DecodedV5::R { code, a, b, t, .. } if code != v5::NOP as u8 => {
                        record_read(a);
                        record_read(b);
                        record_read(t);
                    }
                    DecodedV5::I { code, a, .. } => {
                        if matches!(
                            code as u32,
                            v5::ADD_C | v5::MUL_C | v5::POW | v5::BOX_AX | v5::NORM3
                        ) {
                            record_read(a);
                        }
                    }
                    DecodedV5::S { a, b, .. } => {
                        record_read(a);
                        record_read(b);
                    }
                    DecodedV5::P { a, .. } => {
                        record_read(a);
                    }
                    DecodedV5::E { a, b, t, .. } => {
                        record_read(a);
                        record_read(b);
                        record_read(t);
                    }
                    _ => {}
                }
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
                            return Err(MdtError::ForbiddenMacroOp { slot: m.slot, pc: inst_pc });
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
                            | crate::spec::ext::MAT4_ACT
                            | crate::spec::ext::TEX2D_ARR_SAMPLE_LVL
                            | crate::spec::ext::GGX_SGGX_EVAL
                            | crate::spec::ext::CATMULL_ROM_5TAP
                            | crate::spec::ext::YCOCG_HISTORY_CLIP
                            | crate::spec::ext::HI_Z_SSR_MARCH
                            | crate::spec::ext::SNELL_REFRACT_STEP
                            | crate::spec::ext::RAY_JET2_STEP => 3,
                            _ => 1,
                        };
                        Some((dst, w))
                    }
                    DecodedV5::M { .. } | DecodedV5::C { .. } => {
                        return Err(MdtError::ForbiddenMacroOp { slot: m.slot, pc: inst_pc });
                    }
                    _ => None,
                };
                if let Some((d, width)) = dst_info {
                    if d == MACRO_ARG_DST {
                        if width > 1 {
                            // Reject multi-reg writes on `MACRO_ARG_DST` in base certification
                            // (multi-reg outputs cannot be safely bound to a 1-reg call-site `dst`).
                            return Err(MdtError::MultiRegDstExceedsPeak {
                                slot: m.slot,
                                dst: d,
                                width,
                                peak_regs: 1,
                            });
                        }
                        if first_write_dst.is_none() {
                            first_write_dst = Some(inst_pc);
                        }
                    } else {
                        for k in 0..width {
                            let r = d.saturating_add(k);
                            let is_remapped_scratch =
                                (r == MACRO_SCRATCH_0 || r == MACRO_SCRATCH_1) && width == 1;
                            let is_declared_scratch = r < MACRO_SCRATCH_0
                                && ((m.scratch_mask >> r) & 1) != 0;
                            if !is_remapped_scratch && !is_declared_scratch {
                                return Err(MdtError::UndeclaredScratchWrite {
                                    slot: m.slot,
                                    reg: r,
                                });
                            }
                        }
                    }
                }
            }
            if let (Some(w_pc), Some(r_pc)) = (first_write_dst, last_read_arg)
                && w_pc < r_pc
            {
                return Err(MdtError::EarlyClobber {
                    slot: m.slot,
                    write_pc: w_pc,
                    last_read_pc: r_pc,
                });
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
fn subst_reg(r: u8, dst: u8, a: u8, b: u8, t: u8, scratch0: u8, scratch1: u8) -> u32 {
    match r {
        MACRO_SCRATCH_0 => scratch0 as u32,
        MACRO_SCRATCH_1 => scratch1 as u32,
        MACRO_ARG_DST => dst as u32,
        MACRO_ARG_A => a as u32,
        MACRO_ARG_B => b as u32,
        MACRO_ARG_T => t as u32,
        other => other as u32,
    }
}

/// Scans `def.body` to report `(uses_scratch0, uses_scratch1)`.
fn macro_scratch_sentinels_used(def: &MacroDef) -> (bool, bool) {
    let mut s0 = false;
    let mut s1 = false;
    let mut check = |r: u8| {
        if r == MACRO_SCRATCH_0 {
            s0 = true;
        } else if r == MACRO_SCRATCH_1 {
            s1 = true;
        }
    };
    let mut pc = 0usize;
    while pc < def.body.len() {
        let w0 = def.body[pc];
        let code = (w0 & 0x7F) as u8;
        if Format::of_v5_code(code) == Format::E {
            if let Some(DecodedV5::E { dst, a, b, t, .. }) =
                decode_v5_word(w0, def.body.get(pc + 1).copied())
            {
                check(dst);
                check(a);
                check(b);
                check(t);
            }
            pc += 2;
        } else {
            if let Some(dec) = decode_v5_word(w0, None) {
                match dec {
                    DecodedV5::R { dst, a, b, t, .. } => {
                        check(dst);
                        check(a);
                        check(b);
                        check(t);
                    }
                    DecodedV5::I { dst, a, .. } => {
                        check(dst);
                        check(a);
                    }
                    DecodedV5::S { dst, a, b, .. } => {
                        check(dst);
                        check(a);
                        check(b);
                    }
                    DecodedV5::P { dst, a, .. } => {
                        check(dst);
                        check(a);
                    }
                    _ => {}
                }
            }
            pc += 1;
        }
    }
    (s0, s1)
}

/// Computes the highest general-purpose register (`< 32`, or `< 58` excluding ACC `32..=34`) used
/// by `words` across all scalar and multi-register operands (`writes_vec3`, `Vec3Unary`/`Vec3Binary`,
/// `MOTOR_XFORM`, `OP_EXT` multi-reg widths), plus 1 (`peak_regs`), so remapped scratch sentinels
/// (`58`, `59`) never alias live caller registers.
fn scan_peak_gp_regs(words: &[u32]) -> u8 {
    use crate::spec::{OpArity, ext_spec};
    let mut peak = 0u8;
    let mut bump_span = |r: u8, w: u8| {
        for off in 0..w {
            let ri = r.saturating_add(off);
            if ri < 32 {
                peak = peak.max(ri + 1);
            } else if (35..58).contains(&ri) {
                peak = peak.max(ri + 1);
            }
        }
    };
    let mut pc = 0usize;
    while pc < words.len() {
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        if Format::of_v5_code(code) == Format::E {
            if let Some(DecodedV5::E { ext_op, dst, a, b, t, .. }) =
                decode_v5_word(w0, words.get(pc + 1).copied())
            {
                let writes_v3 = ext_spec(ext_op).is_some_and(|e| e.writes_vec3);
                let (dw, aw, bw, tw) = crate::certify::ext_operand_widths(ext_op, writes_v3);
                bump_span(dst, dw);
                bump_span(a, aw);
                bump_span(b, bw);
                bump_span(t, tw);
            }
            pc += 2;
        } else {
            let spec = v5_spec(code);
            let dst_w = if spec.writes_vec3 { 3 } else { 1 };
            let (a_w, b_w) = match spec.arity {
                OpArity::Vec3Unary => (3, 1),
                OpArity::Vec3Binary => (3, 3),
                _ => {
                    if code == v5::MOTOR_XFORM as u8 || code == v5::NORM3 as u8 {
                        (3, 1)
                    } else {
                        (1, 1)
                    }
                }
            };
            if let Some(dec) = decode_v5_word(w0, None) {
                match dec {
                    DecodedV5::R { code, dst, a, b, t } if code != v5::NOP as u8 => {
                        bump_span(dst, dst_w);
                        bump_span(a, a_w);
                        bump_span(b, b_w);
                        bump_span(t, 1);
                    }
                    DecodedV5::M { dst, idx, .. } => {
                        bump_span(dst, dst_w);
                        bump_span(idx, 1);
                    }
                    DecodedV5::I { dst, a, .. } => {
                        bump_span(dst, dst_w);
                        bump_span(a, a_w);
                    }
                    DecodedV5::S { dst, a, b, .. } => {
                        bump_span(dst, dst_w);
                        bump_span(a, a_w);
                        bump_span(b, b_w);
                    }
                    DecodedV5::P { dst, a, .. } => {
                        bump_span(dst, dst_w);
                        bump_span(a, a_w);
                    }
                    _ => {}
                }
            }
            pc += 1;
        }
    }
    peak
}

/// Expands all Ring 2 opcodes (`96..=125`) in `words` into pure Ring 0+1 words using `mdt`,
/// remapping `MACRO_SCRATCH_0/1` (`58, 59`) to `peak_regs` / `peak_regs + 1 < tier_reg_cap`
/// (skipping `32..=34` ACC window if needed), verifying `scratch_mask` disjointness,
/// maintaining exact `OP_EXT` `{0, 2}` even-PC alignment, and relocating every `SKIP_IF_*` and
/// tape-relative `CALL_SUBTAPE` offset.
pub fn expand_ring2_macros_for_tier(
    words: &[u32],
    mdt: &MacroTable,
    max_expanded_words: usize,
    tier_reg_cap: u8,
) -> Result<Vec<u32>, MdtError> {
    mdt.certify()?;
    let peak_regs = scan_peak_gp_regs(words);
    // Pick two non-aliasing scratch registers >= peak_regs, skipping the `32..=34` ACC window.
    let pick_scratch = |start: u8| -> u8 {
        if (32..=34).contains(&start) { 35 } else { start }
    };
    let scratch0 = pick_scratch(peak_regs);
    let scratch1 = pick_scratch(scratch0.saturating_add(1));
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
            let (uses_s0, uses_s1) = macro_scratch_sentinels_used(def);
            if uses_s0 && scratch0 >= tier_reg_cap {
                return Err(MdtError::ScratchOverflow { slot, needed: scratch0 + 1, cap: tier_reg_cap });
            }
            if uses_s1 && scratch1 >= tier_reg_cap {
                return Err(MdtError::ScratchOverflow { slot, needed: scratch1 + 1, cap: tier_reg_cap });
            }
            // Reject fixed scratch_mask writes that exceed tier_reg_cap, touch ACC (`32..=34`)
            // or macro sentinel slots (`>= 58`), or alias caller registers `< peak_regs`.
            if def.scratch_mask != 0 {
                const RESERVED_MASK: u64 = (0b111u64 << 32) | (!0u64 << 58);
                if (def.scratch_mask & RESERVED_MASK) != 0 {
                    let bad = (def.scratch_mask & RESERVED_MASK).trailing_zeros() as u8;
                    return Err(MdtError::UndeclaredScratchWrite { slot, reg: bad });
                }
                let highest = 64 - def.scratch_mask.leading_zeros() as u8;
                if highest > tier_reg_cap {
                    return Err(MdtError::ScratchOverflow { slot, needed: highest, cap: tier_reg_cap });
                }
                let caller_mask = if peak_regs >= 64 { u64::MAX } else { (1u64 << peak_regs) - 1 };
                if (def.scratch_mask & caller_mask) != 0 {
                    let aliased = (def.scratch_mask & caller_mask).trailing_zeros() as u8;
                    return Err(MdtError::UndeclaredScratchWrite { slot, reg: aliased });
                }
            }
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
                        subst_reg(md, dst, a, b, t, scratch0, scratch1),
                        subst_reg(ma, dst, a, b, t, scratch0, scratch1),
                        flag,
                        subst_reg(mb, dst, a, b, t, scratch0, scratch1),
                        subst_reg(mt, dst, a, b, t, scratch0, scratch1),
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
                            subst_reg(md, dst, a, b, t, scratch0, scratch1),
                            subst_reg(ma, dst, a, b, t, scratch0, scratch1),
                            subst_reg(mb, dst, a, b, t, scratch0, scratch1),
                            subst_reg(mt, dst, a, b, t, scratch0, scratch1),
                        ),
                        DecodedV5::I { code: ic, dst: md, a: ma, imm12, is_pool } => pack_i(
                            ic as u32,
                            subst_reg(md, dst, a, b, t, scratch0, scratch1),
                            subst_reg(ma, dst, a, b, t, scratch0, scratch1),
                            imm12 as u32,
                            is_pool,
                        ),
                        DecodedV5::S { code: sc, dst: md, a: ma, b: mb, imm7 } => pack_s(
                            sc as u32,
                            subst_reg(md, dst, a, b, t, scratch0, scratch1),
                            subst_reg(ma, dst, a, b, t, scratch0, scratch1),
                            subst_reg(mb, dst, a, b, t, scratch0, scratch1),
                            imm7 as u32,
                        ),
                        DecodedV5::P { code: pc_op, dst: md, a: ma, pool_idx, is_pose } => pack_p(
                            pc_op as u32,
                            subst_reg(md, dst, a, b, t, scratch0, scratch1),
                            subst_reg(ma, dst, a, b, t, scratch0, scratch1),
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

/// Convenience wrapper expanding Ring 2 macros with the default `32`-register GP tier ceiling.
pub fn expand_ring2_macros(
    words: &[u32],
    mdt: &MacroTable,
    max_expanded_words: usize,
) -> Result<Vec<u32>, MdtError> {
    expand_ring2_macros_for_tier(words, mdt, max_expanded_words, 32)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{encode_f12_v5, pack_i, pack_r};

    #[test]
    fn mdt_certifies_expands_and_relocates_skips() {
        // Macro slot 0: `dst = (a * b) + t` via remapped scratch sentinel `MACRO_SCRATCH_0` (58).
        let m0 = MacroDef {
            slot: 0,
            body: vec![
                pack_r(v5::MUL, MACRO_SCRATCH_0 as u32, MACRO_ARG_A as u32, MACRO_ARG_B as u32, 0),
                pack_r(v5::ADD, MACRO_ARG_DST as u32, MACRO_SCRATCH_0 as u32, MACRO_ARG_T as u32, 0),
            ],
            scratch_mask: 0,
        };
        let mut mdt = MacroTable::new();
        mdt.defs.push(m0);
        assert!(mdt.certify().is_ok());

        // Round-trip serialization.
        let bytes = mdt.encode_bytes();
        let decoded = MacroTable::decode_bytes(&bytes).expect("decode MDT");
        assert_eq!(decoded, mdt);

        // Program with SKIP_IF_FALSE over a Ring 2 macro call (using regs 0..3 -> peak_regs = 4,
        // so MACRO_SCRATCH_0 remaps to reg 4, fitting cleanly inside `VM_MICRO_12`!).
        let prog = vec![
            pack_i(v5::SKIP_IF_FALSE, 0, 0, 1, false),
            pack_r(v5::RING2_BASE, 3, 0, 1, 2),
            pack_i(v5::ADD_C, 3, 3, encode_f12_v5(1.0).unwrap(), false),
        ];
        let expanded = expand_ring2_macros_for_tier(&prog, &mdt, 64, 12).expect("expand micro12");
        assert_eq!(expanded.len(), 4);
        assert_eq!(
            decode_v5_word(expanded[0], None),
            Some(DecodedV5::I { code: v5::SKIP_IF_FALSE as u8, dst: 0, a: 0, imm12: 2, is_pool: false })
        );
        // Verify MACRO_SCRATCH_0 was remapped to reg 4 (peak_regs).
        assert_eq!(
            decode_v5_word(expanded[1], None),
            Some(DecodedV5::R { code: v5::MUL as u8, dst: 4, a: 0, b: 1, t: 0 })
        );

        // Reject early-clobber (`dst` written at pc=0 before `t` read at pc=1).
        let mut early = MacroTable::new();
        early.defs.push(MacroDef {
            slot: 0,
            body: vec![
                pack_r(v5::MUL, MACRO_ARG_DST as u32, MACRO_ARG_A as u32, MACRO_ARG_B as u32, 0),
                pack_r(v5::ADD, MACRO_ARG_DST as u32, MACRO_ARG_DST as u32, MACRO_ARG_T as u32, 0),
            ],
            scratch_mask: 0,
        });
        assert_eq!(
            early.certify(),
            Err(MdtError::EarlyClobber { slot: 0, write_pc: 0, last_read_pc: 1 })
        );

        // Reject multi-reg write on MACRO_ARG_DST.
        let mut multi_dst = MacroTable::new();
        multi_dst.defs.push(MacroDef {
            slot: 0,
            body: vec![pack_r(v5::FOLD_SYMM, MACRO_ARG_DST as u32, MACRO_ARG_A as u32, 1, 0)],
            scratch_mask: 0,
        });
        assert_eq!(
            multi_dst.certify(),
            Err(MdtError::MultiRegDstExceedsPeak { slot: 0, dst: MACRO_ARG_DST, width: 3, peak_regs: 1 })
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
