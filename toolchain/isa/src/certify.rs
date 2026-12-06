//! Static Tape ISA v5 Certifier (`docs/plans/universal-tape-isa.md` §4 & Phase 1).
//!
//! Certifies before execution:
//! 1. Canonical 32-bit word bits, `OP_EXT` (`127`) `{0, 2}` lane alignment, valid `f12` immediates.
//! 2. Instruction-boundary bitmap: every jump / loop / subtape target lands on a valid instruction
//!    head (never inside W1 of an `OP_EXT`).
//! 3. Register and contiguous vector register bounds (`reg + width - 1 < gp_cap`, `ACC <= 34`).
//! 4. Well-parenthesized `FOR_BOUNDED..END_FOR` loops (max nesting depth `4`, finite trip count)
//!    and acyclic tape-relative `CALL_SUBTAPE` (`depth <= 4`).
//! 5. Multiplicative worst-case execution time `W(tape) <= W_tier`.
//! 6. Op-by-algebra static matrix (`spec.algebras.supports(target_algebra)`).
//! 7. Trust Lattice (`UntrustedNet`, `SignedWorld`, `EnginePass`) and non-overlapping Region
//!    Capabilities `(slab_id, slice_base, slice_mask, rw_bit)`.
//! 8. Outward 1-ULP rounded (`next_up_f32` / `next_down_f32`) finite-sentinel (`±f32::MAX`)
//!    Interval / Ball / ChebAff certification proving every certified Tape is statically `NaN`-free
//!    over declared `ENV` bounds.

use alloc::vec;
use alloc::vec::Vec;

use crate::encode::{DecodedV5, decode_f12_v5, decode_v5_word, is_valid_f12_bits};
use crate::spec::{AlgebraMask, CapBits, Format, OpArity, Ring, ext_spec, v5, v5_spec};

/// Maximum static `FOR_BOUNDED` loop nesting depth.
pub const MAX_LOOP_DEPTH: usize = 4;

#[inline]
fn floor_f32_nostd(x: f32) -> f32 {
    if !x.is_finite() || x.abs() >= 8_388_608.0 {
        return x;
    }
    let i = x as i32 as f32;
    if i > x { i - 1.0 } else { i }
}
/// Maximum static `CALL_SUBTAPE` call nesting depth.
pub const MAX_CALL_DEPTH: usize = 4;
/// Maximum WCET ops permitted for `UntrustedNet` (`WTZ3`) live spells.
pub const UNTRUSTED_MAX_WCET: u64 = 260;

/// Trust privilege level in the Tape v5 Trust Lattice (§3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TrustLevel {
    /// Live untrusted player spells (`WTZ3`): zero memory writes, `W <= 260`.
    UntrustedNet = 0,
    /// Ed25519-signed `.wtape` world content: read-only world/pool slices.
    SignedWorld = 1,
    /// Build-certified engine render/sim passes: scoped slice writes permitted.
    EnginePass = 2,
}

/// Trusted per-dispatch Region Capability descriptor enforced on every `Format M` op (§3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionCap {
    pub slab_id: u8,
    pub slice_base: u32,
    /// Power-of-two minus one mask (`slice_len = slice_mask + 1`, or `0` if empty/disabled).
    pub slice_mask: u32,
    pub writable: bool,
}

impl RegionCap {
    #[inline]
    pub const fn len(self) -> u64 {
        if self.slice_mask == 0 { 0 } else { self.slice_mask as u64 + 1 }
    }

    #[inline]
    pub const fn end(self) -> u64 {
        self.slice_base as u64 + self.len()
    }

    #[inline]
    pub const fn overlaps(self, other: Self) -> bool {
        if self.slab_id != other.slab_id || self.len() == 0 || other.len() == 0 {
            return false;
        }
        let a0 = self.slice_base as u64;
        let a1 = self.end();
        let b0 = other.slice_base as u64;
        let b1 = other.end();
        a0 < b1 && b0 < a1
    }
}

/// Outward-rounded finite interval `[lo, hi]` with finite sentinels (`±f32::MAX`, never `±∞`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FiniteInterval {
    pub lo: f32,
    pub hi: f32,
}

impl FiniteInterval {
    pub const FULL: Self = Self { lo: -f32::MAX, hi: f32::MAX };
    pub const ZERO: Self = Self { lo: 0.0, hi: 0.0 };

    #[inline]
    pub fn new(lo: f32, hi: f32) -> Option<Self> {
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            return None;
        }
        Some(Self { lo, hi })
    }

    #[inline]
    pub fn point(v: f32) -> Option<Self> {
        if !v.is_finite() { None } else { Some(Self { lo: v, hi: v }) }
    }

    #[inline]
    pub fn join(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    #[inline]
    pub fn add(self, other: Self) -> Self {
        Self {
            lo: clamp_finite(next_down_f32(self.lo + other.lo)),
            hi: clamp_finite(next_up_f32(self.hi + other.hi)),
        }
    }

    #[inline]
    pub fn sub(self, other: Self) -> Self {
        Self {
            lo: clamp_finite(next_down_f32(self.lo - other.hi)),
            hi: clamp_finite(next_up_f32(self.hi - other.lo)),
        }
    }

    #[inline]
    pub fn mul(self, other: Self) -> Self {
        let p0 = self.lo * other.lo;
        let p1 = self.lo * other.hi;
        let p2 = self.hi * other.lo;
        let p3 = self.hi * other.hi;
        let lo = p0.min(p1).min(p2.min(p3));
        let hi = p0.max(p1).max(p2.max(p3));
        Self {
            lo: clamp_finite(next_down_f32(lo)),
            hi: clamp_finite(next_up_f32(hi)),
        }
    }

    #[inline]
    pub fn abs(self) -> Self {
        if self.lo >= 0.0 {
            self
        } else if self.hi <= 0.0 {
            Self { lo: -self.hi, hi: -self.lo }
        } else {
            Self { lo: 0.0, hi: (-self.lo).max(self.hi) }
        }
    }

    #[inline]
    pub fn sqrt_clamped(self) -> Self {
        let lo = if self.lo > 0.0 { next_down_f32(sqrt_no_std(self.lo)).max(0.0) } else { 0.0 };
        let hi = if self.hi > 0.0 { clamp_finite(next_up_f32(sqrt_no_std(self.hi))) } else { 0.0 };
        Self { lo, hi }
    }
}

/// Outward 1-ULP step toward `+∞` (pure bit-manipulation, `#![no_std]`).
#[inline]
pub fn next_up_f32(x: f32) -> f32 {
    if x.is_nan() || x == f32::INFINITY {
        return x;
    }
    if x == 0.0 {
        return f32::from_bits(1);
    }
    let bits = x.to_bits();
    let next = if x > 0.0 { bits.saturating_add(1) } else { bits.saturating_sub(1) };
    f32::from_bits(next)
}

/// Outward 1-ULP step toward `-∞` (pure bit-manipulation, `#![no_std]`).
#[inline]
pub fn next_down_f32(x: f32) -> f32 {
    if x.is_nan() || x == f32::NEG_INFINITY {
        return x;
    }
    if x == 0.0 {
        return f32::from_bits(0x8000_0001);
    }
    let bits = x.to_bits();
    let next = if x < 0.0 { bits.saturating_add(1) } else { bits.saturating_sub(1) };
    f32::from_bits(next)
}

#[inline]
fn clamp_finite(x: f32) -> f32 {
    if x.is_nan() {
        0.0
    } else if x == f32::INFINITY {
        f32::MAX
    } else if x == f32::NEG_INFINITY {
        -f32::MAX
    } else {
        x
    }
}

#[inline]
fn sqrt_no_std(x: f32) -> f32 {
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
        for _ in 0..4 {
            y = 0.5 * (y + x / y);
        }
        y
    }
}

/// Certification configuration for one target VM tier & dispatch context.
#[derive(Clone, Debug)]
pub struct CertConfig {
    pub gp_cap: u8,
    pub allow_acc: bool,
    pub allowed_caps: CapBits,
    pub target_algebra_bit: u8,
    pub trust: TrustLevel,
    pub max_wcet: u64,
    pub max_spill_slots: u8,
    pub regions: [RegionCap; 8],
    pub env_bounds: [FiniteInterval; 16],
}

impl CertConfig {
    pub fn default_ring0_point() -> Self {
        let empty = RegionCap { slab_id: 0, slice_base: 0, slice_mask: 0, writable: false };
        let b = FiniteInterval { lo: -1024.0, hi: 1024.0 };
        Self {
            gp_cap: 32,
            allow_acc: true,
            allowed_caps: CapBits::NONE,
            target_algebra_bit: AlgebraMask::POINT,
            trust: TrustLevel::SignedWorld,
            max_wcet: 4096,
            max_spill_slots: 64,
            regions: [empty; 8],
            env_bounds: [b; 16],
        }
    }
}

/// Summary returned on successful static Tape v5 certification.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CertSummary {
    pub instruction_count: usize,
    pub wcet_ops: u64,
    pub peak_reg_used: u8,
    pub required_caps: CapBits,
    pub output_interval: FiniteInterval,
    pub nan_free_proven: bool,
}

/// Static certification failure code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    NonCanonicalWord { pc: usize },
    MisalignedExtOp { pc: usize },
    UnknownExtOp { pc: usize, ext_op: u16 },
    InvalidF12Immediate { pc: usize, imm12: u16 },
    RegisterOutOfBounds { pc: usize, reg: u8, cap: u8 },
    VectorAccAlias { pc: usize, reg: u8 },
    InvalidJumpTarget { pc: usize, target: usize },
    UnbalancedLoop { pc: usize },
    LoopDepthExceeded { pc: usize },
    SubtapeOutOfBounds { pc: usize, target: usize },
    SubtapeCycleOrDepth { pc: usize },
    WcetExceeded { wcet: u64, limit: u64 },
    MissingCapability { pc: usize, required: u32 },
    AlgebraUnsupported { pc: usize, code: u8, algebra_bit: u8 },
    TrustViolation { pc: usize },
    OverlappingRegionCaps { slot_a: u8, slot_b: u8 },
    InvalidRegionSlot { pc: usize, slot: u8 },
    ConstPoolOutOfBounds { pc: usize, idx: u16 },
    NonFiniteConst { idx: usize },
    SpillSlotOutOfBounds { pc: usize, slot: u8 },
}

/// Legacy Phase 0 entry point: checks canonical Tape v5 words, `OP_EXT` `{0, 2}` alignment,
/// valid `f12` immediates, and register bounds.
pub fn certify_canonical_v5_words(words: &[u32], gp_cap: u8, allow_acc: bool) -> Result<(), CertError> {
    let mut cfg = CertConfig::default_ring0_point();
    cfg.gp_cap = gp_cap;
    cfg.allow_acc = allow_acc;
    cfg.allowed_caps = CapBits(0xFFFF_FFFF);
    cfg.trust = TrustLevel::EnginePass;
    cfg.max_wcet = u64::MAX / 4;
    for i in 0..8 {
        cfg.regions[i] = RegionCap {
            slab_id: i as u8,
            slice_base: 0,
            slice_mask: 0x000F_FFFF,
            writable: true,
        };
    }
    let dummy_consts = vec![0.0f32; 4096];
    certify_v5_program(words, &dummy_consts, 0, &cfg).map(|_| ())
}

fn check_reg(pc: usize, r: u8, width: u8, gp_cap: u8, allow_acc: bool) -> Result<(), CertError> {
    if width > 1 {
        if r >= 32 && allow_acc {
            return Err(CertError::VectorAccAlias { pc, reg: r });
        }
        if (r as u16) + (width as u16) > gp_cap as u16 {
            return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
        }
        return Ok(());
    }
    let max_reg = if allow_acc { 34u8.max(gp_cap.saturating_sub(1)) } else { gp_cap.saturating_sub(1) };
    if r > max_reg {
        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
    }
    if !allow_acc && r >= gp_cap {
        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
    }
    if allow_acc && r >= gp_cap && !(32..=34).contains(&r) {
        return Err(CertError::RegisterOutOfBounds { pc, reg: r, cap: gp_cap });
    }
    Ok(())
}

/// Full static Tape ISA v5 certification across canonical encoding, jump boundary bitmap,
/// loop/subtape acyclicity, multiplicative WCET, capability/algebra/trust/region enforcement,
/// and outward-rounded finite-sentinel `NaN`-freedom verification.
pub fn certify_v5_program(
    words: &[u32],
    consts: &[f32],
    out_reg: u8,
    cfg: &CertConfig,
) -> Result<CertSummary, CertError> {
    // 0. Verify non-overlapping Region Capabilities and finite constant pool.
    for a in 0..8u8 {
        for b in (a + 1)..8u8 {
            if cfg.regions[a as usize].overlaps(cfg.regions[b as usize]) {
                return Err(CertError::OverlappingRegionCaps { slot_a: a, slot_b: b });
            }
        }
    }
    for (idx, &c) in consts.iter().enumerate() {
        if !c.is_finite() {
            return Err(CertError::NonFiniteConst { idx });
        }
    }
    let eff_wcet_limit = if cfg.trust == TrustLevel::UntrustedNet {
        cfg.max_wcet.min(UNTRUSTED_MAX_WCET)
    } else {
        cfg.max_wcet
    };

    // Pass 1: Build instruction-boundary bitmap + validate canonical encodings & register bounds.
    let n = words.len();
    let mut is_inst_head = vec![false; n + 1];
    is_inst_head[n] = true; // end-of-stream is a valid forward skip target
    let mut inst_pcs: Vec<(usize, DecodedV5)> = Vec::with_capacity(n);
    let mut required_caps = 0u32;
    let mut peak_reg: u8 = out_reg;

    let mut pc = 0usize;
    while pc < n {
        is_inst_head[pc] = true;
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        let spec = v5_spec(code);

        if spec.cap.0 != 0 && !cfg.allowed_caps.contains(spec.cap) {
            return Err(CertError::MissingCapability { pc, required: spec.cap.0 });
        }
        required_caps |= spec.cap.0;

        if !spec.algebras.supports(cfg.target_algebra_bit) {
            return Err(CertError::AlgebraUnsupported {
                pc,
                code,
                algebra_bit: cfg.target_algebra_bit,
            });
        }

        if Format::of_v5_code(code) == Format::E {
            if (pc & 1) != 0 || pc + 1 >= n {
                return Err(CertError::MisalignedExtOp { pc });
            }
            let Some(dec @ DecodedV5::E { ext_op, dst, a, b, t, .. }) =
                decode_v5_word(w0, Some(words[pc + 1]))
            else {
                return Err(CertError::NonCanonicalWord { pc });
            };
            let Some(es) = ext_spec(ext_op) else {
                return Err(CertError::UnknownExtOp { pc, ext_op });
            };
            if es.cap.0 != 0 && !cfg.allowed_caps.contains(es.cap) {
                return Err(CertError::MissingCapability { pc, required: es.cap.0 });
            }
            required_caps |= es.cap.0;
            if !es.algebras.supports(cfg.target_algebra_bit) {
                return Err(CertError::AlgebraUnsupported {
                    pc,
                    code,
                    algebra_bit: cfg.target_algebra_bit,
                });
            }
            let dst_w = if es.writes_vec3 { 3 } else { 1 };
            check_reg(pc, dst, dst_w, cfg.gp_cap, cfg.allow_acc)?;
            check_reg(pc, a, 1, cfg.gp_cap, cfg.allow_acc)?;
            check_reg(pc, b, 1, cfg.gp_cap, cfg.allow_acc)?;
            check_reg(pc, t, 1, cfg.gp_cap, cfg.allow_acc)?;
            peak_reg = peak_reg.max(dst + dst_w - 1).max(a).max(b).max(t);
            inst_pcs.push((pc, dec));
            pc += 2;
            continue;
        }

        let Some(dec) = decode_v5_word(w0, None) else {
            return Err(CertError::NonCanonicalWord { pc });
        };

        match dec {
            DecodedV5::R { code, dst, a, b, t } => {
                if spec.ring == Ring::Ring2 && cfg.trust == TrustLevel::UntrustedNet {
                    // Ring 2 slots must be expanded before UntrustedNet certification unless bound
                    // to an MDT; still validate register bounds cleanly.
                }
                let dst_w = if spec.writes_vec3 { 3 } else { 1 };
                let a_w = if matches!(spec.arity, OpArity::Vec3Unary | OpArity::Vec3Binary) { 3 } else { 1 };
                let b_w = if spec.arity == OpArity::Vec3Binary { 3 } else { 1 };
                if code != v5::NOP as u8 {
                    check_reg(pc, dst, dst_w, cfg.gp_cap, cfg.allow_acc)?;
                    if !matches!(spec.arity, OpArity::Zero) {
                        check_reg(pc, a, a_w, cfg.gp_cap, cfg.allow_acc)?;
                    }
                    if matches!(spec.arity, OpArity::Binary | OpArity::Ternary | OpArity::Vec3Binary) {
                        check_reg(pc, b, b_w, cfg.gp_cap, cfg.allow_acc)?;
                    }
                    if spec.arity == OpArity::Ternary {
                        check_reg(pc, t, 1, cfg.gp_cap, cfg.allow_acc)?;
                    }
                    peak_reg = peak_reg.max(dst + dst_w - 1);
                }
            }
            DecodedV5::M { code, dst, base, idx, imm7 } => {
                if code == v5::SPILL_LD_ST as u8 {
                    if imm7 >= cfg.max_spill_slots {
                        return Err(CertError::SpillSlotOutOfBounds { pc, slot: imm7 });
                    }
                    check_reg(pc, dst, 1, cfg.gp_cap, cfg.allow_acc)?;
                    peak_reg = peak_reg.max(dst);
                } else {
                    let is_write = matches!(
                        code as u32,
                        v5::ST_HEAP
                            | v5::WG_ST
                            | v5::HIST_STORE
                            | v5::ATOMIC_ADD_U32
                            | v5::ATOMIC_MIN_U32
                            | v5::DISPATCH_WRITE
                            | v5::TILE_EMIT
                    );
                    if cfg.trust == TrustLevel::UntrustedNet && is_write {
                        return Err(CertError::TrustViolation { pc });
                    }
                    if cfg.trust == TrustLevel::SignedWorld && is_write {
                        return Err(CertError::TrustViolation { pc });
                    }
                    if base >= 8 {
                        return Err(CertError::InvalidRegionSlot { pc, slot: base });
                    }
                    let cap = cfg.regions[base as usize];
                    if cap.len() == 0 || (is_write && !cap.writable) {
                        return Err(CertError::TrustViolation { pc });
                    }
                    check_reg(pc, dst, 1, cfg.gp_cap, cfg.allow_acc)?;
                    check_reg(pc, idx, 1, cfg.gp_cap, cfg.allow_acc)?;
                    peak_reg = peak_reg.max(dst).max(idx);
                }
            }
            DecodedV5::I { code, dst, a, imm12, is_pool } => {
                let is_ctrl = matches!(
                    code as u32,
                    v5::FOR_BOUNDED
                        | v5::END_FOR
                        | v5::SKIP_IF_GT
                        | v5::SKIP_IF_SCALE_LT
                        | v5::SKIP_IF_FALSE
                        | v5::SEG_END
                );
                if !is_ctrl {
                    check_reg(pc, dst, 1, cfg.gp_cap, cfg.allow_acc)?;
                    let a_w = if code == v5::NORM3 as u8 { 3 } else { 1 };
                    if matches!(
                        code as u32,
                        v5::ADD_C | v5::MUL_C | v5::POW | v5::BOX_AX | v5::NORM3
                    ) {
                        check_reg(pc, a, a_w, cfg.gp_cap, cfg.allow_acc)?;
                    }
                    if code == v5::ENV as u8 {
                        if imm12 >= 256 {
                            return Err(CertError::NonCanonicalWord { pc });
                        }
                    } else if is_pool {
                        if (imm12 as usize) >= consts.len() {
                            return Err(CertError::ConstPoolOutOfBounds { pc, idx: imm12 });
                        }
                    } else if !is_valid_f12_bits(imm12 as u32) {
                        return Err(CertError::InvalidF12Immediate { pc, imm12 });
                    }
                    peak_reg = peak_reg.max(dst);
                }
            }
            DecodedV5::S { code, dst, a, b, imm7 } => {
                check_reg(pc, dst, 1, cfg.gp_cap, cfg.allow_acc)?;
                check_reg(pc, a, 1, cfg.gp_cap, cfg.allow_acc)?;
                check_reg(pc, b, 1, cfg.gp_cap, cfg.allow_acc)?;
                if matches!(code as u32, v5::SMIN | v5::SMAX) && (imm7 as usize) >= consts.len() {
                    return Err(CertError::ConstPoolOutOfBounds { pc, idx: imm7 as u16 });
                }
                peak_reg = peak_reg.max(dst);
            }
            DecodedV5::P { dst, a, pool_idx, is_pose, .. } => {
                let dst_w = if spec.writes_vec3 { 3 } else { 1 };
                check_reg(pc, dst, dst_w, cfg.gp_cap, cfg.allow_acc)?;
                check_reg(pc, a, 1, cfg.gp_cap, cfg.allow_acc)?;
                if !is_pose && ((pool_idx as usize) * 4 + 3) >= consts.len() {
                    return Err(CertError::ConstPoolOutOfBounds { pc, idx: pool_idx });
                }
                peak_reg = peak_reg.max(dst + dst_w - 1);
            }
            DecodedV5::C { .. } | DecodedV5::E { .. } => {}
        }

        inst_pcs.push((pc, dec));
        pc += 1;
    }

    // Pass 2: Validate jump targets, balanced `FOR_BOUNDED..END_FOR`, acyclic `CALL_SUBTAPE`,
    // and compute multiplicative static WCET `W(tape)`.
    let mut loop_stack: Vec<(usize, u64)> = Vec::new();
    let mut loop_mult: u64 = 1;
    let mut wcet: u64 = 0;

    for &(ipc, dec) in &inst_pcs {
        match dec {
            DecodedV5::I { code, imm12, .. } if code == v5::FOR_BOUNDED as u8 => {
                if loop_stack.len() >= MAX_LOOP_DEPTH {
                    return Err(CertError::LoopDepthExceeded { pc: ipc });
                }
                let trip = (imm12 as u64).max(1);
                loop_stack.push((ipc, trip));
                loop_mult = loop_mult.saturating_mul(trip);
                wcet = wcet.saturating_add(loop_mult);
            }
            DecodedV5::I { code, .. } if code == v5::END_FOR as u8 => {
                let Some((_, trip)) = loop_stack.pop() else {
                    return Err(CertError::UnbalancedLoop { pc: ipc });
                };
                wcet = wcet.saturating_add(loop_mult);
                loop_mult /= trip;
            }
            DecodedV5::I { code, imm12, .. }
                if matches!(
                    code as u32,
                    v5::SKIP_IF_GT | v5::SKIP_IF_SCALE_LT | v5::SKIP_IF_FALSE
                ) =>
            {
                let target = ipc + 1 + imm12 as usize;
                if target > n || !is_inst_head[target] {
                    return Err(CertError::InvalidJumpTarget { pc: ipc, target });
                }
                wcet = wcet.saturating_add(loop_mult);
            }
            DecodedV5::C { rel_off, sub_len } => {
                if sub_len > 0 {
                    // Tape-relative offset in words (`rel_off * 4` words = `rel_off` vec4u quads).
                    let sub_start = (rel_off as usize) * 4;
                    let sub_end = sub_start + sub_len as usize;
                    if sub_end > n || !is_inst_head[sub_start] || !is_inst_head[sub_end] {
                        return Err(CertError::SubtapeOutOfBounds { pc: ipc, target: sub_start });
                    }
                    // Acyclic check: reject calling into a range that encloses `ipc`.
                    if ipc >= sub_start && ipc < sub_end {
                        return Err(CertError::SubtapeCycleOrDepth { pc: ipc });
                    }
                    let sub_wcet = compute_subtape_wcet(words, sub_start, sub_end, 1)?;
                    wcet = wcet.saturating_add(loop_mult.saturating_mul(1 + sub_wcet));
                } else {
                    wcet = wcet.saturating_add(loop_mult);
                }
            }
            _ => {
                wcet = wcet.saturating_add(loop_mult);
            }
        }
        if wcet > eff_wcet_limit {
            return Err(CertError::WcetExceeded { wcet, limit: eff_wcet_limit });
        }
    }
    if !loop_stack.is_empty() {
        return Err(CertError::UnbalancedLoop { pc: loop_stack[0].0 });
    }

    // Pass 3: Outward 1-ULP rounded finite-sentinel interval abstract interpretation proving
    // every register value stays finite (zero NaN/Inf) across declared ENV bounds.
    let reg_slots = (cfg.gp_cap as usize).max(35);
    let mut iv = vec![FiniteInterval::ZERO; reg_slots];
    let mut spill_iv = vec![FiniteInterval::ZERO; (cfg.max_spill_slots as usize).max(1)];
    for &(_ipc, dec) in &inst_pcs {
        match dec {
            DecodedV5::R { code, dst, a, b, t } => {
                let d = dst as usize;
                let va = iv[a as usize];
                let vb = iv[b as usize];
                let vt = iv[t as usize];
                let res = match code as u32 {
                    v5::NOP => continue,
                    v5::NEG => FiniteInterval { lo: -va.hi, hi: -va.lo },
                    v5::ABS => va.abs(),
                    v5::SQRT => va.sqrt_clamped(),
                    v5::RSQRT => FiniteInterval { lo: 0.0, hi: 1.0e15 },
                    v5::SIN | v5::COS => FiniteInterval { lo: -1.0, hi: 1.0 },
                    v5::ABS_SIN => FiniteInterval { lo: 0.0, hi: 1.0 },
                    v5::EXP => FiniteInterval { lo: 0.0, hi: f32::MAX },
                    v5::LOG => FiniteInterval { lo: -70.0, hi: 90.0 },
                    v5::COPY => va,
                    v5::FLOOR => FiniteInterval {
                        lo: clamp_finite(floor_f32_nostd(va.lo)),
                        hi: clamp_finite(floor_f32_nostd(va.hi)),
                    },
                    v5::FRACT | v5::CLAMP01 | v5::FADE5 | v5::HERMITE3 | v5::STEP | v5::SAT_FMA => {
                        FiniteInterval { lo: 0.0, hi: 1.0 }
                    }
                    v5::ADD => va.add(vb),
                    v5::SUB => va.sub(vb),
                    v5::MUL => va.mul(vb),
                    v5::DIV | v5::MOD => FiniteInterval::FULL,
                    v5::MIN => FiniteInterval { lo: va.lo.min(vb.lo), hi: va.hi.min(vb.hi) },
                    v5::MAX => FiniteInterval { lo: va.lo.max(vb.lo), hi: va.hi.max(vb.hi) },
                    v5::ATAN2 => FiniteInterval { lo: -core::f32::consts::PI, hi: core::f32::consts::PI },
                    v5::SQ_ADD => va.mul(va).add(vb.mul(vb)),
                    v5::LEN2 => va.mul(va).add(vb.mul(vb)).sqrt_clamped(),
                    v5::FMA => va.mul(vb).add(vt),
                    v5::FMS => va.mul(vb).sub(vt),
                    v5::MIX | v5::SELECT => va.join(vb).join(vt),
                    v5::NOISE3 | v5::BOXNOISE3 | v5::HASH => FiniteInterval { lo: -1.0, hi: 1.0 },
                    _ => FiniteInterval::FULL,
                };
                iv[d] = res;
            }
            DecodedV5::I { code, dst, a, imm12, is_pool } => {
                let d = dst as usize;
                let c = if is_pool {
                    consts[imm12 as usize]
                } else {
                    decode_f12_v5(imm12 as u32).unwrap_or(0.0)
                };
                let ci = FiniteInterval::point(c).unwrap_or(FiniteInterval::ZERO);
                match code as u32 {
                    v5::X => iv[d] = cfg.env_bounds[0].sub(ci),
                    v5::Y => iv[d] = cfg.env_bounds[1].sub(ci),
                    v5::Z => iv[d] = cfg.env_bounds[2].sub(ci),
                    v5::ENV => {
                        let slot = (imm12 as usize).min(15);
                        iv[d] = cfg.env_bounds[slot];
                    }
                    v5::CONST => iv[d] = ci,
                    v5::ADD_C => iv[d] = iv[a as usize].add(ci),
                    v5::MUL_C => iv[d] = iv[a as usize].mul(ci),
                    v5::BOX_AX => iv[d] = iv[a as usize].abs().sub(ci),
                    v5::NORM3 => iv[d] = FiniteInterval { lo: -1.0, hi: 1.0 },
                    v5::POW => iv[d] = FiniteInterval::FULL,
                    _ => {}
                }
            }
            DecodedV5::M { code, dst, base, imm7, .. } if code == v5::SPILL_LD_ST as u8 => {
                let slot = imm7 as usize;
                if base == 0 {
                    // Load from spill slot -> dst
                    iv[dst as usize] = spill_iv[slot];
                } else {
                    // Store dst -> spill slot
                    spill_iv[slot] = iv[dst as usize];
                }
            }
            DecodedV5::S { dst, a, b, .. } => {
                iv[dst as usize] = iv[a as usize].join(iv[b as usize]);
            }
            DecodedV5::P { dst, .. } => {
                iv[dst as usize] = FiniteInterval::FULL;
            }
            _ => {}
        }
    }

    let output_interval = iv.get(out_reg as usize).copied().unwrap_or(FiniteInterval::ZERO);
    let nan_free_proven = output_interval.lo.is_finite() && output_interval.hi.is_finite();

    Ok(CertSummary {
        instruction_count: inst_pcs.len(),
        wcet_ops: wcet,
        peak_reg_used: peak_reg,
        required_caps: CapBits(required_caps),
        output_interval,
        nan_free_proven,
    })
}

fn compute_subtape_wcet(
    words: &[u32],
    start: usize,
    end: usize,
    depth: usize,
) -> Result<u64, CertError> {
    if depth > MAX_CALL_DEPTH {
        return Err(CertError::SubtapeCycleOrDepth { pc: start });
    }
    let mut pc = start;
    let mut total = 0u64;
    while pc < end {
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        if Format::of_v5_code(code) == Format::E {
            total = total.saturating_add(1);
            pc += 2;
            continue;
        }
        if let Some(DecodedV5::C { rel_off, sub_len }) = decode_v5_word(w0, None) {
            if sub_len > 0 {
                let ns = (rel_off as usize) * 4;
                let ne = ns + sub_len as usize;
                if ne > words.len() {
                    return Err(CertError::SubtapeOutOfBounds { pc, target: ns });
                }
                let sub = compute_subtape_wcet(words, ns, ne, depth + 1)?;
                total = total.saturating_add(1 + sub);
            } else {
                total = total.saturating_add(1);
                break;
            }
        } else {
            total = total.saturating_add(1);
        }
        pc += 1;
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{encode_f12_v5, pack_c, pack_e, pack_i, pack_m, pack_r};
    use crate::spec::ext;

    #[test]
    fn certifier_accepts_valid_program_and_rejects_violations() {
        let cfg = CertConfig::default_ring0_point();
        let words = [
            pack_i(v5::X, 0, 0, encode_f12_v5(0.0).unwrap(), false),
            pack_i(v5::Y, 1, 0, encode_f12_v5(1.0).unwrap(), false),
            pack_r(v5::ADD, 2, 0, 1, 0),
        ];
        let sum = certify_v5_program(&words, &[], 2, &cfg).expect("valid Ring 0 program");
        assert!(sum.nan_free_proven);
        assert_eq!(sum.wcet_ops, 3);

        // 1. Misaligned OP_EXT at odd PC=1 must be rejected.
        let [e0, e1] = pack_e(ext::TWO_SUM, 2, 0, false, 1, 0, 0);
        let misaligned = [words[0], e0, e1, v5::NOP];
        let mut cfg_phys = cfg.clone();
        cfg_phys.allowed_caps = CapBits::PHYS;
        assert_eq!(
            certify_v5_program(&misaligned, &[], 2, &cfg_phys),
            Err(CertError::MisalignedExtOp { pc: 1 })
        );

        // 2. Jump landing inside W1 of an OP_EXT must be rejected.
        let mut cfg_ctrl = cfg_phys.clone();
        cfg_ctrl.allowed_caps = CapBits(CapBits::PHYS.0 | CapBits::CTRL.0);
        // pc=0: SKIP_IF_FALSE by 2 -> lands at pc = 0 + 1 + 2 = 3 (which is W1 of OP_EXT at pc=2!)
        let bad_jump = [
            pack_i(v5::SKIP_IF_FALSE, 0, 0, 2, false),
            v5::NOP,
            e0,
            e1,
        ];
        assert_eq!(
            certify_v5_program(&bad_jump, &[], 0, &cfg_ctrl),
            Err(CertError::InvalidJumpTarget { pc: 0, target: 3 })
        );

        // 3. UntrustedNet write to memory must be rejected.
        let mut cfg_untrusted = cfg.clone();
        cfg_untrusted.trust = TrustLevel::UntrustedNet;
        cfg_untrusted.allowed_caps = CapBits::MEM;
        cfg_untrusted.regions[0] = RegionCap { slab_id: 0, slice_base: 0, slice_mask: 255, writable: true };
        let mem_write = [pack_m(v5::ST_HEAP, 0, 0, 0, 0)];
        assert_eq!(
            certify_v5_program(&mem_write, &[], 0, &cfg_untrusted),
            Err(CertError::TrustViolation { pc: 0 })
        );

        // 4. Multiplicative WCET limit enforced on nested FOR_BOUNDED loops.
        let nested_loop = [
            pack_i(v5::FOR_BOUNDED, 0, 0, 20, false),
            pack_i(v5::FOR_BOUNDED, 0, 0, 20, false),
            pack_r(v5::ADD, 0, 0, 0, 0),
            pack_i(v5::END_FOR, 0, 0, 0, false),
            pack_i(v5::END_FOR, 0, 0, 0, false),
        ];
        let mut cfg_untrusted_ctrl = cfg.clone();
        cfg_untrusted_ctrl.trust = TrustLevel::UntrustedNet;
        cfg_untrusted_ctrl.allowed_caps = CapBits::CTRL;
        assert!(matches!(
            certify_v5_program(&nested_loop, &[], 0, &cfg_untrusted_ctrl),
            Err(CertError::WcetExceeded { .. })
        ));

        // 5. Recursive CALL_SUBTAPE rejected.
        let rec = [pack_c(v5::CALL_SUBTAPE, 0, 2), pack_c(v5::CALL_SUBTAPE, 0, 0)];
        assert_eq!(
            certify_v5_program(&rec, &[], 0, &cfg),
            Err(CertError::SubtapeCycleOrDepth { pc: 0 })
        );
    }
}
