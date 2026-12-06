//! Canonical 32-bit RISC-V-Shaped `PHASE` Transactional Control ISA
//! (`docs/plans/tape-native-architecture.md` §5.1.2–§5.1.4).
//!
//! Orthogonal companion to `FLUX` (4D spacetime math):
//! - Fixed 32-bit words (`Format E` is unaligned 2-word on CPU, certified via jump-target bitmap).
//! - Zero-overlap `code >> 3` (`0..=15`) band map (no Ring 2 MDT in `PHASE`).
//! - Unified 3-bit-per-register static type table (`<= 24 B/fn` for `n_regs <= 64`):
//!   `{0: Unused, 1: I32, 2: I64, 3: F32, 4: F64, 5: V128}`.
//! - Formally sandboxed 4-region memory (`SCRATCH`, `SIM`, `PERSIST`, `DATA`) using power-of-2
//!   sizing + `64 B` guard pads and natural-alignment bitmasking `(base + off) & (mask & !(W - 1))`.
//! - Inline `64 B` cacheline dirty bitmap, `64 B` CoW undo ring, `O(1)` `SIM_REWIND`, and
//!   zero-table `φ_norm` XOR-128 `SIM_HASH`.

use alloc::vec;
use alloc::vec::Vec;

/// Maximum registers per `PHASE` function (`6`-bit operand fields).
pub const MAX_PHASE_REGS: usize = 64;
/// Cacheline size in bytes for `SIM` CoW rollback and `φ_norm` XOR-128 hashing.
pub const SIM_LINE_BYTES: usize = 64;
/// Guard pad in bytes placed after every power-of-2 region (`SCRATCH`, `SIM`, `PERSIST`, `DATA`).
pub const REGION_GUARD_BYTES: usize = 64;

/// Static 3-bit register type tag stored in each `PHASE` function header (`<= 24 B/fn`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum PhaseType {
    Unused = 0,
    I32 = 1,
    I64 = 2,
    F32 = 3,
    F64 = 4,
    V128 = 5,
}

impl PhaseType {
    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v & 7 {
            0 => Some(Self::Unused),
            1 => Some(Self::I32),
            2 => Some(Self::I64),
            3 => Some(Self::F32),
            4 => Some(Self::F64),
            5 => Some(Self::V128),
            _ => None,
        }
    }
}

/// Packs up to `64` 3-bit `PhaseType` tags into `<= 24` bytes (`n_regs * 3` bits, rounded up).
pub fn pack_type_table(types: &[PhaseType]) -> Vec<u8> {
    let n = types.len().min(MAX_PHASE_REGS);
    let n_bytes = (n * 3).div_ceil(8);
    let mut out = vec![0u8; n_bytes];
    for (i, &ty) in types.iter().take(n).enumerate() {
        let bit = i * 3;
        let byte_idx = bit / 8;
        let bit_off = bit % 8;
        let v = (ty as u8) & 7;
        out[byte_idx] |= v << bit_off;
        if bit_off > 5 && byte_idx + 1 < out.len() {
            out[byte_idx + 1] |= v >> (8 - bit_off);
        }
    }
    out
}

/// Unpacks `n_regs` 3-bit `PhaseType` tags from packed header bytes.
pub fn unpack_type_table(bytes: &[u8], n_regs: usize) -> Option<Vec<PhaseType>> {
    if n_regs > MAX_PHASE_REGS {
        return None;
    }
    let need = (n_regs * 3).div_ceil(8);
    if bytes.len() < need {
        return None;
    }
    let mut out = Vec::with_capacity(n_regs);
    for i in 0..n_regs {
        let bit = i * 3;
        let byte_idx = bit / 8;
        let bit_off = bit % 8;
        let mut v = (bytes[byte_idx] >> bit_off) & 7;
        if bit_off > 5 && byte_idx + 1 < bytes.len() {
            v |= (bytes[byte_idx + 1] << (8 - bit_off)) & 7;
        }
        out.push(PhaseType::from_u8(v)?);
    }
    Some(out)
}

/// Memory region selector encoded in Format M (`2` bits).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum PhaseRegion {
    Scratch = 0,
    Sim = 1,
    Persist = 2,
    Data = 3,
}

impl PhaseRegion {
    #[inline]
    pub const fn from_u8(v: u8) -> Self {
        match v & 3 {
            0 => Self::Scratch,
            1 => Self::Sim,
            2 => Self::Persist,
            _ => Self::Data,
        }
    }

    #[inline]
    pub const fn is_writable(self) -> bool {
        !matches!(self, Self::Data)
    }
}

/// Ring 1 capability mask bits for `PHASE` (`phase_cap_mask`, §5.1.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct PhaseCapBits(pub u32);

impl PhaseCapBits {
    pub const NONE: Self = Self(0);
    pub const CAP_MATH: Self = Self(1 << 0);
    pub const CAP_SIM: Self = Self(1 << 1);
    pub const CAP_FLUX: Self = Self(1 << 2);
    pub const CAP_GRAPH: Self = Self(1 << 3);
    pub const CAP_SPATIAL: Self = Self(1 << 4);
    pub const CAP_IO: Self = Self(1 << 5);
    pub const ALL: Self = Self(0x3F);

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

/// Collision-free `PHASE` instruction format determined cleanly by `code >> 3` (`0..=15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PhaseFormat {
    /// `code >> 3 in 0..=7` (`0..=63`): `7b code | 6b rd | 6b ra | 6b rb | 6b rc_or_sub | 1b 0`.
    R,
    /// `code >> 3 in 8..=9` (`64..=79`): `7b code | 6b rd | 6b ra | 13b imm13`.
    I,
    /// `code in 80..=93`: `7b code | 6b rd | 6b base | 2b region | 11b uoff11`.
    M,
    /// `code in 94..=95`: `7b code | 6b rd | 6b base | 6b idx | 2b region | 2b scale | 3b 0`.
    MIdx,
    /// `code >> 3 in 12..=13` (`96..=111`): structured control (`BLOCK`/`LOOP`/`IF`/`ELSE`/`END`/`BR*`/`RETURN`).
    B,
    /// `code >> 3 == 14` (`112..=119`): calls and Ring 1 domain ops.
    C,
    /// `code >> 3 == 15` (`120..=127`): 2-word extended ops (`W0` + `W1`, unaligned allowed on CPU).
    E,
}

impl PhaseFormat {
    #[inline]
    pub const fn of_code(code: u8) -> Self {
        let c = code & 0x7F;
        match c >> 3 {
            0..=7 => Self::R,
            8..=9 => Self::I,
            10..=11 => {
                if c >= 94 {
                    Self::MIdx
                } else {
                    Self::M
                }
            }
            12..=13 => Self::B,
            14 => Self::C,
            15 => Self::E,
            _ => unreachable!(),
        }
    }
}

/// Canonical `PHASE` 7-bit primary opcodes (`0..=127`, §5.1.3).
pub mod op {
    // Band 0..=1 (`0..=15`): Format R Ring 0
    pub const NOP: u8 = 0;
    pub const TRAP: u8 = 1;
    pub const MOV: u8 = 2;
    pub const SELECT: u8 = 3;
    pub const CONVERT: u8 = 4;
    pub const MEM_COPY_R: u8 = 5;
    pub const MEM_FILL_R: u8 = 6;
    pub const I32_ADD: u8 = 7;
    pub const I32_SUB: u8 = 8;
    pub const I32_MUL: u8 = 9;
    pub const I32_DIV_S: u8 = 10;
    pub const I32_DIV_U: u8 = 11;
    pub const I32_REM_S: u8 = 12;
    pub const I32_REM_U: u8 = 13;
    pub const I32_AND: u8 = 14;
    pub const I32_OR: u8 = 15;

    // Band 2..=3 (`16..=31`): Format R Ring 0
    pub const I32_XOR: u8 = 16;
    pub const I32_SHL: u8 = 17;
    pub const I32_SHR_S: u8 = 18;
    pub const I32_SHR_U: u8 = 19;
    pub const I32_UNARY: u8 = 20;
    pub const I32_CMP: u8 = 21;
    pub const I64_ADD: u8 = 22;
    pub const I64_SUB: u8 = 23;
    pub const I64_MUL: u8 = 24;
    pub const I64_DIV_S: u8 = 25;
    pub const I64_DIV_U: u8 = 26;
    pub const I64_REM_S: u8 = 27;
    pub const I64_REM_U: u8 = 28;
    pub const I64_AND: u8 = 29;
    pub const I64_OR: u8 = 30;
    pub const I64_XOR: u8 = 31;

    // Band 4..=5 (`32..=47`): Format R Ring 0
    pub const I64_SHL: u8 = 32;
    pub const I64_SHR_S: u8 = 33;
    pub const I64_SHR_U: u8 = 34;
    pub const I64_CMP: u8 = 35;
    pub const F32_ADD: u8 = 36;
    pub const F32_SUB: u8 = 37;
    pub const F32_MUL: u8 = 38;
    pub const F32_DIV: u8 = 39;
    pub const F32_MIN: u8 = 40;
    pub const F32_MAX: u8 = 41;
    pub const F32_UNARY: u8 = 42;
    pub const F32_CMP: u8 = 43;
    pub const F64_ADD: u8 = 44;
    pub const F64_SUB: u8 = 45;
    pub const F64_MUL: u8 = 46;
    pub const F64_DIV: u8 = 47;

    // Band 6..=7 (`48..=63`): Format R Ring 0 + CAP_MATH
    pub const F64_MIN: u8 = 48;
    pub const F64_MAX: u8 = 49;
    pub const F64_UNARY: u8 = 50;
    pub const F64_CMP: u8 = 51;
    pub const V128_F32X4_ADD: u8 = 52;
    pub const V128_F32X4_SUB: u8 = 53;
    pub const V128_F32X4_MUL: u8 = 54;
    pub const V128_F32X4_DIV: u8 = 55;
    pub const V128_F32X4_MISC: u8 = 56;
    pub const V128_I32X4_BIT: u8 = 57;
    pub const V128_LANE: u8 = 58;
    pub const Q32_ALU: u8 = 59;
    pub const MOTOR_OP: u8 = 60;
    pub const VEC3_OP: u8 = 61;
    pub const STRICT_MATH: u8 = 62;
    pub const HASH_PRNG: u8 = 63;

    // Band 8..=9 (`64..=79`): Format I Ring 0
    pub const CONST_I13: u8 = 64;
    pub const CONST_POOL: u8 = 65;
    pub const I32_ADDI: u8 = 66;
    pub const I32_ANDI: u8 = 67;
    pub const I32_ORI: u8 = 68;
    pub const I32_XORI: u8 = 69;
    pub const I32_SHLI: u8 = 70;
    pub const I32_SHRI_S: u8 = 71;
    pub const I32_SHRI_U: u8 = 72;
    pub const I32_CMPI_EQ: u8 = 73;
    pub const I32_CMPI_LT_S: u8 = 74;
    pub const I32_CMPI_LT_U: u8 = 75;
    pub const SCRATCH_ALLOC: u8 = 76;
    pub const SCRATCH_RESET: u8 = 77;
    pub const FLUX_REF: u8 = 78;
    pub const REGION_SIZE: u8 = 79;

    // Band 10..=11 (`80..=95`): Format M (`80..=93`) & Format M-Idx (`94..=95`)
    pub const LD_U8: u8 = 80;
    pub const LD_I8: u8 = 81;
    pub const LD_U16: u8 = 82;
    pub const LD_I16: u8 = 83;
    pub const LD_32: u8 = 84;
    pub const LD_64: u8 = 85;
    pub const LD_VEC3: u8 = 86;
    pub const LD_128: u8 = 87;
    pub const ST_8: u8 = 88;
    pub const ST_16: u8 = 89;
    pub const ST_32: u8 = 90;
    pub const ST_64: u8 = 91;
    pub const ST_VEC3: u8 = 92;
    pub const ST_128: u8 = 93;
    pub const LD_IDX: u8 = 94;
    pub const ST_IDX: u8 = 95;

    // Band 12..=13 (`96..=111`): Format B Structured Control
    pub const BLOCK: u8 = 96;
    pub const LOOP: u8 = 97;
    pub const ELSE: u8 = 98;
    pub const END: u8 = 99;
    pub const RETURN: u8 = 100;
    pub const IF: u8 = 101;
    pub const BR: u8 = 102;
    pub const BR_IF: u8 = 103;
    pub const BR_IF_Z: u8 = 104;

    // Band 14 (`112..=119`): Format C Calls & Ring 1 Domain Ops
    pub const CALL: u8 = 112;
    pub const CALL_INDIRECT: u8 = 113;
    pub const TAIL_CALL: u8 = 114;
    pub const TAIL_CALL_INDIRECT: u8 = 115;
    pub const CAP_SIM_OP: u8 = 116;
    pub const CAP_FLUX_OP: u8 = 117;
    pub const CAP_GRAPH_SPATIAL_OP: u8 = 118;
    pub const CAP_IO_OP: u8 = 119;

    // Band 15 (`120..=127`): Format E 2-word Extended Ops
    pub const CONST_64: u8 = 120;
    pub const CONST_V128: u8 = 121;
    pub const BR_TABLE: u8 = 122;
    pub const BR_FAR: u8 = 123;
    pub const LD_WIDE: u8 = 124;
    pub const ST_WIDE: u8 = 125;
    pub const GRAPH_PASS_DESC: u8 = 126;
    pub const OP_EXT: u8 = 127;
}

/// Sub-opcodes for Format R `*_CMP`, `*_UNARY`, `CONVERT`, and Format C `CAP_*_OP`.
pub mod sub {
    // Comparison sub-ops (`rc_or_sub` in I32_CMP/I64_CMP/F32_CMP/F64_CMP)
    pub const CMP_EQ: u8 = 0;
    pub const CMP_NE: u8 = 1;
    pub const CMP_LT_S: u8 = 2;
    pub const CMP_LE_S: u8 = 3;
    pub const CMP_GT_S: u8 = 4;
    pub const CMP_GE_S: u8 = 5;
    pub const CMP_LT_U: u8 = 6;
    pub const CMP_LE_U: u8 = 7;
    pub const CMP_GT_U: u8 = 8;
    pub const CMP_GE_U: u8 = 9;

    // Float unary sub-ops (`F32_UNARY` / `F64_UNARY`)
    pub const FUN_NEG: u8 = 0;
    pub const FUN_ABS: u8 = 1;
    pub const FUN_SQRT: u8 = 2;
    pub const FUN_FLOOR: u8 = 3;
    pub const FUN_CEIL: u8 = 4;
    pub const FUN_TRUNC: u8 = 5;
    pub const FUN_NEAREST: u8 = 6;
    pub const FUN_CANON_ZERO: u8 = 7;

    // Int unary sub-ops (`I32_UNARY`)
    pub const IUN_CLZ: u8 = 0;
    pub const IUN_CTZ: u8 = 1;
    pub const IUN_POPCNT: u8 = 2;
    pub const IUN_EQZ: u8 = 3;
    pub const IUN_NOT: u8 = 4;

    // `CONVERT` sub-ops
    pub const CVT_I32_TO_F32_S: u8 = 0;
    pub const CVT_I32_TO_F32_U: u8 = 1;
    pub const CVT_F32_TO_I32_S: u8 = 2;
    pub const CVT_F32_TO_I32_U: u8 = 3;
    pub const CVT_I32_TO_I64_S: u8 = 4;
    pub const CVT_I32_TO_I64_U: u8 = 5;
    pub const CVT_I64_TO_I32: u8 = 6;
    pub const CVT_F32_TO_F64: u8 = 7;
    pub const CVT_F64_TO_F32: u8 = 8;
    pub const CVT_F32_BITS_TO_I32: u8 = 9;
    pub const CVT_I32_BITS_TO_F32: u8 = 10;

    // `CAP_SIM_OP` (`116`)
    pub const SIM_MARK: u16 = 0;
    pub const SIM_REWIND: u16 = 1;
    pub const SIM_COMMIT: u16 = 2;
    pub const SIM_HASH: u16 = 3;
    pub const SIM_DELTA_ENC: u16 = 4;
    pub const SIM_DELTA_DEC: u16 = 5;

    // `CAP_FLUX_OP` (`117`)
    pub const FLUX_COMPOSE: u16 = 0;
    pub const FLUX_SPECIALIZE: u16 = 1;
    pub const FLUX_ENCLOSE: u16 = 2;
    pub const FLUX_EVAL: u16 = 3;
    pub const FLUX_CERTIFY: u16 = 4;
    pub const FLUX_AUDIO: u16 = 5;

    // `CAP_GRAPH_SPATIAL_OP` (`118`)
    pub const GRAPH_BEGIN: u16 = 0;
    pub const GRAPH_PASS_VM: u16 = 1;
    pub const GRAPH_PASS_HOOK: u16 = 2;
    pub const GRAPH_COMMIT: u16 = 3;
    pub const SLAB_UPLOAD: u16 = 4;
    pub const SLAB_COPY_TEX3D: u16 = 5;
    pub const SPATIAL_UPDATE: u16 = 16;
    pub const SPATIAL_QUERY: u16 = 17;
    pub const SPATIAL_QUERY_MASK: u16 = 18;

    // `CAP_IO_OP` (`119`)
    pub const INPUT_POLL: u16 = 0;
    pub const NET_SEND: u16 = 1;
    pub const NET_RECV: u16 = 2;
    pub const STORE_IO: u16 = 3;
    pub const UI_COMMIT: u16 = 4;
    pub const CLOCK_NS: u16 = 5;
}

/// Returns the capability bit(s) required by a `PHASE` opcode (`0..=127`).
/// Note: `CAP_GRAPH_SPATIAL_OP` depends on its sub-op (`sym_or_sub >= 16 => CAP_SPATIAL`,
/// else `CAP_GRAPH`); use [`phase_op_cap_with_sub`] when the sub-op is available.
#[inline]
pub const fn phase_op_cap(code: u8) -> PhaseCapBits {
    match code {
        op::Q32_ALU | op::MOTOR_OP | op::VEC3_OP | op::STRICT_MATH | op::HASH_PRNG => {
            PhaseCapBits::CAP_MATH
        }
        op::CAP_SIM_OP => PhaseCapBits::CAP_SIM,
        op::CAP_FLUX_OP => PhaseCapBits::CAP_FLUX,
        op::CAP_GRAPH_SPATIAL_OP | op::GRAPH_PASS_DESC => PhaseCapBits::CAP_GRAPH,
        op::CAP_IO_OP => PhaseCapBits::CAP_IO,
        _ => PhaseCapBits::NONE,
    }
}

/// Returns the exact capability bit(s) required by a decoded `PHASE` opcode + sub-op.
#[inline]
pub const fn phase_op_cap_with_sub(code: u8, sym_or_sub: u16) -> PhaseCapBits {
    if code == op::CAP_GRAPH_SPATIAL_OP {
        if sym_or_sub >= sub::SPATIAL_UPDATE {
            PhaseCapBits::CAP_SPATIAL
        } else {
            PhaseCapBits::CAP_GRAPH
        }
    } else {
        phase_op_cap(code)
    }
}

/// Returns `(is_store, width_bytes, offset_scale_bytes)` for a Format M opcode (`80..=93`).
#[inline]
pub const fn mem_op_info(code: u8) -> Option<(bool, u32, u32)> {
    Some(match code {
        op::LD_U8 | op::LD_I8 => (false, 1, 1),
        op::LD_U16 | op::LD_I16 => (false, 2, 2),
        op::LD_32 => (false, 4, 4),
        op::LD_64 => (false, 8, 8),
        op::LD_VEC3 => (false, 12, 4),
        op::LD_128 => (false, 16, 4),
        op::ST_8 => (true, 1, 1),
        op::ST_16 => (true, 2, 2),
        op::ST_32 => (true, 4, 4),
        op::ST_64 => (true, 8, 8),
        op::ST_VEC3 => (true, 12, 4),
        op::ST_128 => (true, 16, 4),
        _ => return None,
    })
}

// ---- Bit-exact `PHASE` 32-bit word packers & decoder --------------------------------------------

/// Format R: `7b code | 6b rd | 6b ra | 6b rb | 6b rc_or_sub | 1b 0`.
#[inline]
pub const fn pack_r(code: u8, rd: u8, ra: u8, rb: u8, rc_or_sub: u8) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((ra as u32 & 0x3F) << 13)
        | ((rb as u32 & 0x3F) << 19)
        | ((rc_or_sub as u32 & 0x3F) << 25)
}

/// Format I: `7b code | 6b rd | 6b ra | 13b imm13`.
#[inline]
pub const fn pack_i(code: u8, rd: u8, ra: u8, imm13: u16) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((ra as u32 & 0x3F) << 13)
        | ((imm13 as u32 & 0x1FFF) << 19)
}

/// Sign-extends a 13-bit signed immediate to `i32`.
#[inline]
pub const fn sign_extend_13(imm13: u16) -> i32 {
    let v = (imm13 & 0x1FFF) as i32;
    if (v & 0x1000) != 0 { v | !0x1FFF } else { v }
}

/// Format M: `7b code | 6b rd | 6b base | 2b region | 11b uoff11`.
#[inline]
pub const fn pack_m(code: u8, rd: u8, base: u8, region: PhaseRegion, uoff11: u16) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((base as u32 & 0x3F) << 13)
        | ((region as u32 & 0x3) << 19)
        | ((uoff11 as u32 & 0x7FF) << 21)
}

/// Format M-Idx (`LD_IDX` / `ST_IDX`): `7b code | 6b rd | 6b base | 6b idx | 2b region | 2b scale | 3b 0`.
#[inline]
pub const fn pack_m_idx(
    code: u8,
    rd: u8,
    base: u8,
    idx: u8,
    region: PhaseRegion,
    scale: u8,
) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((base as u32 & 0x3F) << 13)
        | ((idx as u32 & 0x3F) << 19)
        | ((region as u32 & 0x3) << 25)
        | ((scale as u32 & 0x3) << 27)
}

/// Format B (`BLOCK`/`LOOP`/`ELSE`/`END`/`RETURN`): `7b code | 25b rel_end`.
#[inline]
pub const fn pack_b_block(code: u8, rel_end: u32) -> u32 {
    (code as u32 & 0x7F) | ((rel_end & 0x01FF_FFFF) << 7)
}

/// Format B (`IF`): `7b code | 6b r_cond | 19b rel_target`.
#[inline]
pub const fn pack_b_if(r_cond: u8, rel_target: u32) -> u32 {
    (op::IF as u32) | ((r_cond as u32 & 0x3F) << 7) | ((rel_target & 0x0007_FFFF) << 13)
}

/// Format B (`BR`/`BR_IF`/`BR_IF_Z`): `7b code | 6b r_cond | 6b depth | 13b signed_rel`.
#[inline]
pub const fn pack_b_br(code: u8, r_cond: u8, depth: u8, signed_rel: i16) -> u32 {
    (code as u32 & 0x7F)
        | ((r_cond as u32 & 0x3F) << 7)
        | ((depth as u32 & 0x3F) << 13)
        | ((signed_rel as u32 & 0x1FFF) << 19)
}

/// Format C (`CALL`/`TAIL_CALL`/Domain ops): `7b code | 6b rd | 6b arg_base | 13b sym_or_sub`.
#[inline]
pub const fn pack_c(code: u8, rd: u8, arg_base: u8, sym_or_sub: u16) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((arg_base as u32 & 0x3F) << 13)
        | ((sym_or_sub as u32 & 0x1FFF) << 19)
}

/// Format C (`CALL_INDIRECT`/`TAIL_CALL_INDIRECT`): `7b code | 6b rd | 6b arg_base | 6b r_fn | 7b sig`.
#[inline]
pub const fn pack_c_ind(code: u8, rd: u8, arg_base: u8, r_fn: u8, sig: u8) -> u32 {
    (code as u32 & 0x7F)
        | ((rd as u32 & 0x3F) << 7)
        | ((arg_base as u32 & 0x3F) << 13)
        | ((r_fn as u32 & 0x3F) << 19)
        | ((sig as u32 & 0x7F) << 25)
}

/// Format E (2-word extended op):
/// W0: `7b code | 12b ext_op | 6b rd | 6b ra | 1b flag`
/// W1: `6b rb | 6b rc | 20b imm20`
#[inline]
pub const fn pack_e(
    code: u8,
    ext_op: u16,
    rd: u8,
    ra: u8,
    flag: bool,
    rb: u8,
    rc: u8,
    imm20: u32,
) -> [u32; 2] {
    let w0 = (code as u32 & 0x7F)
        | ((ext_op as u32 & 0xFFF) << 7)
        | ((rd as u32 & 0x3F) << 19)
        | ((ra as u32 & 0x3F) << 25)
        | ((flag as u32) << 31);
    let w1 = (rb as u32 & 0x3F) | ((rc as u32 & 0x3F) << 6) | ((imm20 & 0x000F_FFFF) << 12);
    [w0, w1]
}

/// Decoded `PHASE` instruction across all 7 formats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedPhase {
    R { code: u8, rd: u8, ra: u8, rb: u8, rc_or_sub: u8 },
    I { code: u8, rd: u8, ra: u8, imm13: u16 },
    M { code: u8, rd: u8, base: u8, region: PhaseRegion, uoff11: u16 },
    MIdx { code: u8, rd: u8, base: u8, idx: u8, region: PhaseRegion, scale: u8 },
    BBlock { code: u8, rel_end: u32 },
    BIf { r_cond: u8, rel_target: u32 },
    BBr { code: u8, r_cond: u8, depth: u8, signed_rel: i16 },
    C { code: u8, rd: u8, arg_base: u8, sym_or_sub: u16 },
    CInd { code: u8, rd: u8, arg_base: u8, r_fn: u8, sig: u8 },
    E { code: u8, ext_op: u16, rd: u8, ra: u8, flag: bool, rb: u8, rc: u8, imm20: u32 },
}

/// Decodes a `PHASE` instruction word (`w0`, plus `w1` for Format E).
#[inline]
pub const fn decode_phase_word(w0: u32, w1: Option<u32>) -> Option<DecodedPhase> {
    let code = (w0 & 0x7F) as u8;
    match PhaseFormat::of_code(code) {
        PhaseFormat::R => {
            if (w0 >> 31) != 0 {
                return None;
            }
            Some(DecodedPhase::R {
                code,
                rd: ((w0 >> 7) & 0x3F) as u8,
                ra: ((w0 >> 13) & 0x3F) as u8,
                rb: ((w0 >> 19) & 0x3F) as u8,
                rc_or_sub: ((w0 >> 25) & 0x3F) as u8,
            })
        }
        PhaseFormat::I => Some(DecodedPhase::I {
            code,
            rd: ((w0 >> 7) & 0x3F) as u8,
            ra: ((w0 >> 13) & 0x3F) as u8,
            imm13: ((w0 >> 19) & 0x1FFF) as u16,
        }),
        PhaseFormat::M => Some(DecodedPhase::M {
            code,
            rd: ((w0 >> 7) & 0x3F) as u8,
            base: ((w0 >> 13) & 0x3F) as u8,
            region: PhaseRegion::from_u8(((w0 >> 19) & 0x3) as u8),
            uoff11: ((w0 >> 21) & 0x7FF) as u16,
        }),
        PhaseFormat::MIdx => {
            if (w0 >> 29) != 0 {
                return None;
            }
            Some(DecodedPhase::MIdx {
                code,
                rd: ((w0 >> 7) & 0x3F) as u8,
                base: ((w0 >> 13) & 0x3F) as u8,
                idx: ((w0 >> 19) & 0x3F) as u8,
                region: PhaseRegion::from_u8(((w0 >> 25) & 0x3) as u8),
                scale: ((w0 >> 27) & 0x3) as u8,
            })
        }
        PhaseFormat::B => match code {
            op::BLOCK | op::LOOP | op::ELSE | op::END | op::RETURN => Some(DecodedPhase::BBlock {
                code,
                rel_end: (w0 >> 7) & 0x01FF_FFFF,
            }),
            op::IF => Some(DecodedPhase::BIf {
                r_cond: ((w0 >> 7) & 0x3F) as u8,
                rel_target: (w0 >> 13) & 0x0007_FFFF,
            }),
            op::BR | op::BR_IF | op::BR_IF_Z => Some(DecodedPhase::BBr {
                code,
                r_cond: ((w0 >> 7) & 0x3F) as u8,
                depth: ((w0 >> 13) & 0x3F) as u8,
                signed_rel: sign_extend_13(((w0 >> 19) & 0x1FFF) as u16) as i16,
            }),
            _ => None,
        },
        PhaseFormat::C => match code {
            op::CALL_INDIRECT | op::TAIL_CALL_INDIRECT => Some(DecodedPhase::CInd {
                code,
                rd: ((w0 >> 7) & 0x3F) as u8,
                arg_base: ((w0 >> 13) & 0x3F) as u8,
                r_fn: ((w0 >> 19) & 0x3F) as u8,
                sig: ((w0 >> 25) & 0x7F) as u8,
            }),
            _ => Some(DecodedPhase::C {
                code,
                rd: ((w0 >> 7) & 0x3F) as u8,
                arg_base: ((w0 >> 13) & 0x3F) as u8,
                sym_or_sub: ((w0 >> 19) & 0x1FFF) as u16,
            }),
        },
        PhaseFormat::E => {
            let Some(w1) = w1 else { return None };
            Some(DecodedPhase::E {
                code,
                ext_op: ((w0 >> 7) & 0xFFF) as u16,
                rd: ((w0 >> 19) & 0x3F) as u8,
                ra: ((w0 >> 25) & 0x3F) as u8,
                flag: (w0 >> 31) != 0,
                rb: (w1 & 0x3F) as u8,
                rc: ((w1 >> 6) & 0x3F) as u8,
                imm20: (w1 >> 12) & 0x000F_FFFF,
            })
        }
    }
}

/// Per-function header stored in the `.wreel` `PHASE` section (§5.1.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseFnHeader {
    pub reg_types: Vec<PhaseType>,
    pub argc: u8,
    pub retc: u8,
    pub sim_bytes: u32,
    pub scratch_bytes: u32,
    pub cap_mask: PhaseCapBits,
}

impl PhaseFnHeader {
    #[inline]
    pub fn n_regs(&self) -> usize {
        self.reg_types.len()
    }
}

/// Static certification error for a `PHASE` function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseCertError {
    TooManyRegs(usize),
    InvalidArgOrRetCount,
    NonCanonicalWord { pc: usize },
    RegisterOutOfBounds { pc: usize, reg: u8 },
    TypeMismatch { pc: usize, reg: u8, expected: PhaseType, got: PhaseType },
    DataRegionWrite { pc: usize },
    MissingCapability { pc: usize, required: u32 },
    UnbalancedBlock { pc: usize },
    InvalidBranchTarget { pc: usize, target: isize },
    BranchDepthOutOfRange { pc: usize, depth: u8 },
    BranchRelMismatch { pc: usize, expected: isize, got: isize },
    MidInstructionBranch { pc: usize, target: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CtrlKind {
    Block,
    Loop,
    If { else_pc: Option<usize> },
}

/// Certifies a `PHASE` function stream against canonical encodings, register bounds, capability
/// masks, `DATA` write prohibition, instruction-boundary jump targets (never landing on Format E
/// `W1`), and exact Format B structured control-flow equivalence (`pc + rel == br depth`).
pub fn certify_phase_fn(
    header: &PhaseFnHeader,
    words: &[u32],
    allowed_caps: PhaseCapBits,
) -> Result<(), PhaseCertError> {
    let n_regs = header.n_regs();
    if n_regs > MAX_PHASE_REGS {
        return Err(PhaseCertError::TooManyRegs(n_regs));
    }
    if (header.argc as usize) > n_regs || (header.retc as usize) > n_regs {
        return Err(PhaseCertError::InvalidArgOrRetCount);
    }
    let check_r = |pc: usize, r: u8| -> Result<PhaseType, PhaseCertError> {
        if (r as usize) >= n_regs || header.reg_types[r as usize] == PhaseType::Unused {
            return Err(PhaseCertError::RegisterOutOfBounds { pc, reg: r });
        }
        Ok(header.reg_types[r as usize])
    };
    let check_ty = |pc: usize, r: u8, expected: PhaseType| -> Result<(), PhaseCertError> {
        let got = check_r(pc, r)?;
        if got != expected {
            return Err(PhaseCertError::TypeMismatch { pc, reg: r, expected, got });
        }
        Ok(())
    };

    // Pass 1: Build instruction-boundary bitmap and validate canonical words + caps + regs + types.
    let n = words.len();
    let mut is_head = vec![false; n + 1];
    is_head[n] = true;
    let mut insts: Vec<(usize, DecodedPhase)> = Vec::with_capacity(n);
    let mut pc = 0usize;
    while pc < n {
        is_head[pc] = true;
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        let is_ext = PhaseFormat::of_code(code) == PhaseFormat::E;
        let dec = if is_ext {
            if pc + 1 >= n {
                return Err(PhaseCertError::NonCanonicalWord { pc });
            }
            decode_phase_word(w0, Some(words[pc + 1]))
                .ok_or(PhaseCertError::NonCanonicalWord { pc })?
        } else {
            decode_phase_word(w0, None).ok_or(PhaseCertError::NonCanonicalWord { pc })?
        };
        let req_cap = match dec {
            DecodedPhase::C { code, sym_or_sub, .. } => phase_op_cap_with_sub(code, sym_or_sub),
            _ => phase_op_cap(code),
        };
        if req_cap.0 != 0 && !allowed_caps.contains(req_cap) {
            return Err(PhaseCertError::MissingCapability { pc, required: req_cap.0 });
        }

        match dec {
            DecodedPhase::R { code, rd, ra, rb, rc_or_sub } => match code {
                op::NOP | op::TRAP => {}
                op::MOV => {
                    let td = check_r(pc, rd)?;
                    check_ty(pc, ra, td)?;
                }
                op::SELECT => {
                    let td = check_r(pc, rd)?;
                    check_ty(pc, ra, td)?;
                    check_ty(pc, rb, td)?;
                    check_ty(pc, rc_or_sub, PhaseType::I32)?;
                }
                op::CONVERT => {
                    let (ea, ed) = match rc_or_sub {
                        sub::CVT_I32_TO_F32_S | sub::CVT_I32_TO_F32_U | sub::CVT_I32_BITS_TO_F32 => {
                            (PhaseType::I32, PhaseType::F32)
                        }
                        sub::CVT_F32_TO_I32_S | sub::CVT_F32_TO_I32_U | sub::CVT_F32_BITS_TO_I32 => {
                            (PhaseType::F32, PhaseType::I32)
                        }
                        sub::CVT_I32_TO_I64_S | sub::CVT_I32_TO_I64_U => {
                            (PhaseType::I32, PhaseType::I64)
                        }
                        sub::CVT_I64_TO_I32 => (PhaseType::I64, PhaseType::I32),
                        sub::CVT_F32_TO_F64 => (PhaseType::F32, PhaseType::F64),
                        sub::CVT_F64_TO_F32 => (PhaseType::F64, PhaseType::F32),
                        _ => return Err(PhaseCertError::NonCanonicalWord { pc }),
                    };
                    check_ty(pc, ra, ea)?;
                    check_ty(pc, rd, ed)?;
                }
                op::I32_UNARY => {
                    check_ty(pc, rd, PhaseType::I32)?;
                    check_ty(pc, ra, PhaseType::I32)?;
                }
                op::I32_ADD
                | op::I32_SUB
                | op::I32_MUL
                | op::I32_DIV_S
                | op::I32_DIV_U
                | op::I32_REM_S
                | op::I32_REM_U
                | op::I32_AND
                | op::I32_OR
                | op::I32_XOR
                | op::I32_SHL
                | op::I32_SHR_S
                | op::I32_SHR_U
                | op::I32_CMP => {
                    check_ty(pc, rd, PhaseType::I32)?;
                    check_ty(pc, ra, PhaseType::I32)?;
                    check_ty(pc, rb, PhaseType::I32)?;
                }
                op::I64_ADD
                | op::I64_SUB
                | op::I64_MUL
                | op::I64_DIV_S
                | op::I64_DIV_U
                | op::I64_REM_S
                | op::I64_REM_U
                | op::I64_AND
                | op::I64_OR
                | op::I64_XOR => {
                    check_ty(pc, rd, PhaseType::I64)?;
                    check_ty(pc, ra, PhaseType::I64)?;
                    check_ty(pc, rb, PhaseType::I64)?;
                }
                op::I64_SHL | op::I64_SHR_S | op::I64_SHR_U => {
                    check_ty(pc, rd, PhaseType::I64)?;
                    check_ty(pc, ra, PhaseType::I64)?;
                    let tb = check_r(pc, rb)?;
                    if !matches!(tb, PhaseType::I32 | PhaseType::I64) {
                        return Err(PhaseCertError::TypeMismatch {
                            pc,
                            reg: rb,
                            expected: PhaseType::I32,
                            got: tb,
                        });
                    }
                }
                op::I64_CMP => {
                    check_ty(pc, rd, PhaseType::I32)?;
                    check_ty(pc, ra, PhaseType::I64)?;
                    check_ty(pc, rb, PhaseType::I64)?;
                }
                op::F32_UNARY => {
                    check_ty(pc, rd, PhaseType::F32)?;
                    check_ty(pc, ra, PhaseType::F32)?;
                }
                op::F32_ADD
                | op::F32_SUB
                | op::F32_MUL
                | op::F32_DIV
                | op::F32_MIN
                | op::F32_MAX => {
                    check_ty(pc, rd, PhaseType::F32)?;
                    check_ty(pc, ra, PhaseType::F32)?;
                    check_ty(pc, rb, PhaseType::F32)?;
                }
                op::F32_CMP => {
                    check_ty(pc, rd, PhaseType::I32)?;
                    check_ty(pc, ra, PhaseType::F32)?;
                    check_ty(pc, rb, PhaseType::F32)?;
                }
                op::F64_UNARY => {
                    check_ty(pc, rd, PhaseType::F64)?;
                    check_ty(pc, ra, PhaseType::F64)?;
                }
                op::F64_ADD
                | op::F64_SUB
                | op::F64_MUL
                | op::F64_DIV
                | op::F64_MIN
                | op::F64_MAX => {
                    check_ty(pc, rd, PhaseType::F64)?;
                    check_ty(pc, ra, PhaseType::F64)?;
                    check_ty(pc, rb, PhaseType::F64)?;
                }
                op::F64_CMP => {
                    check_ty(pc, rd, PhaseType::I32)?;
                    check_ty(pc, ra, PhaseType::F64)?;
                    check_ty(pc, rb, PhaseType::F64)?;
                }
                op::V128_F32X4_ADD
                | op::V128_F32X4_SUB
                | op::V128_F32X4_MUL
                | op::V128_F32X4_DIV
                | op::V128_F32X4_MISC
                | op::V128_I32X4_BIT => {
                    check_ty(pc, rd, PhaseType::V128)?;
                    check_ty(pc, ra, PhaseType::V128)?;
                    check_ty(pc, rb, PhaseType::V128)?;
                }
                _ => {
                    check_r(pc, rd)?;
                    check_r(pc, ra)?;
                    check_r(pc, rb)?;
                }
            },
            DecodedPhase::I { code, rd, ra, .. } => {
                if code == op::CONST_POOL {
                    check_r(pc, rd)?;
                } else if code != op::SCRATCH_RESET {
                    check_ty(pc, rd, PhaseType::I32)?;
                }
                if matches!(
                    code,
                    op::I32_ADDI
                        | op::I32_ANDI
                        | op::I32_ORI
                        | op::I32_XORI
                        | op::I32_SHLI
                        | op::I32_SHRI_S
                        | op::I32_SHRI_U
                        | op::I32_CMPI_EQ
                        | op::I32_CMPI_LT_S
                        | op::I32_CMPI_LT_U
                        | op::SCRATCH_ALLOC
                ) {
                    check_ty(pc, ra, PhaseType::I32)?;
                }
            }
            DecodedPhase::M { code, rd, base, region, .. } => {
                let (is_store, width, _) =
                    mem_op_info(code).ok_or(PhaseCertError::NonCanonicalWord { pc })?;
                if is_store && !region.is_writable() {
                    return Err(PhaseCertError::DataRegionWrite { pc });
                }
                if is_store
                    && region == PhaseRegion::Sim
                    && !allowed_caps.contains(PhaseCapBits::CAP_SIM)
                {
                    return Err(PhaseCertError::MissingCapability {
                        pc,
                        required: PhaseCapBits::CAP_SIM.0,
                    });
                }
                let td = check_r(pc, rd)?;
                check_ty(pc, base, PhaseType::I32)?;
                let ok_ty = match width {
                    1 | 2 => td == PhaseType::I32,
                    4 => matches!(td, PhaseType::I32 | PhaseType::F32),
                    8 => matches!(td, PhaseType::I64 | PhaseType::F64),
                    12 | 16 => td == PhaseType::V128,
                    _ => false,
                };
                if !ok_ty {
                    let expected = match width {
                        1 | 2 | 4 => PhaseType::I32,
                        8 => PhaseType::I64,
                        _ => PhaseType::V128,
                    };
                    return Err(PhaseCertError::TypeMismatch { pc, reg: rd, expected, got: td });
                }
            }
            DecodedPhase::MIdx { code, rd, base, idx, region, scale } => {
                let is_store = code == op::ST_IDX;
                if is_store && !region.is_writable() {
                    return Err(PhaseCertError::DataRegionWrite { pc });
                }
                if is_store
                    && region == PhaseRegion::Sim
                    && !allowed_caps.contains(PhaseCapBits::CAP_SIM)
                {
                    return Err(PhaseCertError::MissingCapability {
                        pc,
                        required: PhaseCapBits::CAP_SIM.0,
                    });
                }
                let td = check_r(pc, rd)?;
                check_ty(pc, base, PhaseType::I32)?;
                check_ty(pc, idx, PhaseType::I32)?;
                let ok_ty = match scale & 3 {
                    0 | 1 => td == PhaseType::I32,
                    2 => matches!(td, PhaseType::I32 | PhaseType::F32),
                    _ => matches!(td, PhaseType::I64 | PhaseType::F64),
                };
                if !ok_ty {
                    return Err(PhaseCertError::TypeMismatch {
                        pc,
                        reg: rd,
                        expected: PhaseType::I32,
                        got: td,
                    });
                }
            }
            DecodedPhase::BIf { r_cond, .. } => {
                check_ty(pc, r_cond, PhaseType::I32)?;
            }
            DecodedPhase::BBr { code, r_cond, .. } => {
                if code != op::BR {
                    check_ty(pc, r_cond, PhaseType::I32)?;
                }
            }
            DecodedPhase::BBlock { .. } => {}
            DecodedPhase::C { code, rd, arg_base, sym_or_sub } => {
                if code == op::CAP_SIM_OP {
                    match sym_or_sub {
                        sub::SIM_MARK => {
                            check_ty(pc, rd, PhaseType::I32)?;
                        }
                        sub::SIM_REWIND => {
                            check_ty(pc, rd, PhaseType::I32)?;
                            check_ty(pc, arg_base, PhaseType::I32)?;
                        }
                        sub::SIM_COMMIT | sub::SIM_HASH => {
                            check_r(pc, rd)?;
                        }
                        sub::SIM_DELTA_ENC | sub::SIM_DELTA_DEC => {
                            check_ty(pc, rd, PhaseType::I32)?;
                            check_ty(pc, arg_base, PhaseType::I32)?;
                        }
                        _ => return Err(PhaseCertError::NonCanonicalWord { pc }),
                    }
                } else if n_regs > 0 && (rd as usize) >= n_regs {
                    return Err(PhaseCertError::RegisterOutOfBounds { pc, reg: rd });
                }
            }
            DecodedPhase::CInd { rd, r_fn, .. } => {
                check_ty(pc, r_fn, PhaseType::I32)?;
                if n_regs > 0 && (rd as usize) >= n_regs {
                    return Err(PhaseCertError::RegisterOutOfBounds { pc, reg: rd });
                }
            }
            DecodedPhase::E { code, ext_op, rd, ra, rb, rc, .. } => match code {
                op::CONST_64 => {
                    let td = check_r(pc, rd)?;
                    if !matches!(td, PhaseType::I64 | PhaseType::F64) {
                        return Err(PhaseCertError::TypeMismatch {
                            pc,
                            reg: rd,
                            expected: PhaseType::I64,
                            got: td,
                        });
                    }
                }
                op::CONST_V128 => {
                    check_ty(pc, rd, PhaseType::V128)?;
                }
                op::LD_WIDE => {
                    check_r(pc, rd)?;
                    check_ty(pc, ra, PhaseType::I32)?;
                }
                op::ST_WIDE => {
                    let region = PhaseRegion::from_u8((ext_op & 3) as u8);
                    if !region.is_writable() {
                        return Err(PhaseCertError::DataRegionWrite { pc });
                    }
                    if region == PhaseRegion::Sim && !allowed_caps.contains(PhaseCapBits::CAP_SIM) {
                        return Err(PhaseCertError::MissingCapability {
                            pc,
                            required: PhaseCapBits::CAP_SIM.0,
                        });
                    }
                    check_r(pc, rd)?;
                    check_ty(pc, ra, PhaseType::I32)?;
                }
                op::BR_TABLE | op::BR_FAR => {
                    check_ty(pc, ra, PhaseType::I32)?;
                }
                op::GRAPH_PASS_DESC => {
                    check_r(pc, rd)?;
                    check_r(pc, ra)?;
                }
                op::OP_EXT => {
                    check_r(pc, rd)?;
                    check_r(pc, ra)?;
                    if rb != 0 {
                        check_r(pc, rb)?;
                    }
                    if rc != 0 {
                        check_r(pc, rc)?;
                    }
                }
                _ => return Err(PhaseCertError::NonCanonicalWord { pc }),
            },
        }

        insts.push((pc, dec));
        pc += if is_ext { 2 } else { 1 };
    }

    // Pass 2: Certify Format B structured blocks and exact `pc + rel` == `br depth` targets.
    // First match every `BLOCK`/`LOOP`/`IF` with its `ELSE`/`END` PC.
    #[derive(Clone, Copy)]
    struct OpenFrame {
        kind: CtrlKind,
        start_pc: usize,
        declared_rel: u32,
    }
    let mut open: Vec<OpenFrame> = Vec::new();
    let mut block_end: Vec<usize> = vec![0; n];
    for &(ipc, dec) in &insts {
        match dec {
            DecodedPhase::BBlock { code: op::BLOCK, rel_end } => {
                open.push(OpenFrame { kind: CtrlKind::Block, start_pc: ipc, declared_rel: rel_end });
            }
            DecodedPhase::BBlock { code: op::LOOP, rel_end } => {
                open.push(OpenFrame { kind: CtrlKind::Loop, start_pc: ipc, declared_rel: rel_end });
            }
            DecodedPhase::BIf { rel_target, .. } => {
                open.push(OpenFrame {
                    kind: CtrlKind::If { else_pc: None },
                    start_pc: ipc,
                    declared_rel: rel_target,
                });
            }
            DecodedPhase::BBlock { code: op::ELSE, rel_end } => {
                let Some(top) = open.last_mut() else {
                    return Err(PhaseCertError::UnbalancedBlock { pc: ipc });
                };
                match top.kind {
                    CtrlKind::If { else_pc: None } => {
                        let expected = (ipc - top.start_pc) as u32;
                        if top.declared_rel != expected {
                            return Err(PhaseCertError::BranchRelMismatch {
                                pc: top.start_pc,
                                expected: expected as isize,
                                got: top.declared_rel as isize,
                            });
                        }
                        top.kind = CtrlKind::If { else_pc: Some(ipc) };
                        top.declared_rel = rel_end;
                    }
                    _ => return Err(PhaseCertError::UnbalancedBlock { pc: ipc }),
                }
            }
            DecodedPhase::BBlock { code: op::END, .. } => {
                let Some(top) = open.pop() else {
                    return Err(PhaseCertError::UnbalancedBlock { pc: ipc });
                };
                match top.kind {
                    CtrlKind::If { else_pc: Some(epc) } => {
                        let expected = (ipc - epc) as u32;
                        if top.declared_rel != expected {
                            return Err(PhaseCertError::BranchRelMismatch {
                                pc: epc,
                                expected: expected as isize,
                                got: top.declared_rel as isize,
                            });
                        }
                        block_end[epc] = ipc;
                    }
                    _ => {
                        let expected = (ipc - top.start_pc) as u32;
                        if top.declared_rel != expected {
                            return Err(PhaseCertError::BranchRelMismatch {
                                pc: top.start_pc,
                                expected: expected as isize,
                                got: top.declared_rel as isize,
                            });
                        }
                    }
                }
                block_end[top.start_pc] = ipc;
            }
            _ => {}
        }
    }
    if let Some(unclosed) = open.first() {
        return Err(PhaseCertError::UnbalancedBlock { pc: unclosed.start_pc });
    }

    // Pass 3: Verify every `BR`/`BR_IF`/`BR_IF_Z` depth & exact `pc + signed_rel` target!
    let mut stack: Vec<(CtrlKind, usize, usize)> = Vec::new();
    for &(ipc, dec) in &insts {
        match dec {
            DecodedPhase::BBlock { code: op::BLOCK, .. } => {
                stack.push((CtrlKind::Block, ipc, block_end[ipc]));
            }
            DecodedPhase::BBlock { code: op::LOOP, .. } => {
                stack.push((CtrlKind::Loop, ipc, block_end[ipc]));
            }
            DecodedPhase::BIf { .. } => {
                stack.push((CtrlKind::If { else_pc: None }, ipc, block_end[ipc]));
            }
            DecodedPhase::BBlock { code: op::END, .. } => {
                let _ = stack.pop();
            }
            DecodedPhase::BBr { depth, signed_rel, .. } => {
                let d = depth as usize;
                if d >= stack.len() {
                    return Err(PhaseCertError::BranchDepthOutOfRange { pc: ipc, depth });
                }
                let (kind, start_pc, end_pc) = stack[stack.len() - 1 - d];
                // WASM semantics: `br` to `LOOP` jumps to loop header (`start_pc + 1`);
                // `br` to `BLOCK`/`IF` jumps past `END` (`end_pc + 1`).
                let expected_target = match kind {
                    CtrlKind::Loop => start_pc + 1,
                    CtrlKind::Block | CtrlKind::If { .. } => end_pc + 1,
                };
                let got_target = ipc as isize + signed_rel as isize;
                if got_target < 0 || got_target as usize > n {
                    return Err(PhaseCertError::InvalidBranchTarget { pc: ipc, target: got_target });
                }
                if !is_head[got_target as usize] {
                    return Err(PhaseCertError::MidInstructionBranch {
                        pc: ipc,
                        target: got_target as usize,
                    });
                }
                if got_target as usize != expected_target {
                    return Err(PhaseCertError::BranchRelMismatch {
                        pc: ipc,
                        expected: expected_target as isize - ipc as isize,
                        got: signed_rel as isize,
                    });
                }
            }
            DecodedPhase::E { code: op::BR_FAR | op::BR_TABLE, imm20, .. } => {
                let tgt = imm20 as usize;
                if tgt > n {
                    return Err(PhaseCertError::InvalidBranchTarget { pc: ipc, target: tgt as isize });
                }
                if !is_head[tgt] {
                    return Err(PhaseCertError::MidInstructionBranch { pc: ipc, target: tgt });
                }
            }
            _ => {}
        }
    }

    Ok(())
}

// ---- Natural-alignment bitmask sandbox & `SIM` 64B CoW + `φ_norm` XOR-128 -----------------------

/// Exact natural-alignment bitmask sandbox address calculation proven in `PhaseSandbox.lean`:
/// `(base.wrapping_add(off)) & (region_mask & !(width - 1))`.
/// For `width == 12` (`VEC3`), aligns to `4` bytes (`!(4 - 1)`) and guarantees `addr + 12 <= region_size + 64`
/// (with the `64 B` guard pad). For power-of-2 widths `1, 2, 4, 8, 16`, guarantees `addr + width <= region_size`
/// AND `addr / 64 == (addr + width - 1) / 64` (never straddles a `64 B` `SIM` cacheline!).
#[inline]
pub const fn sandbox_addr(base: u32, off: u32, region_mask: u32, width: u32) -> usize {
    let align_mask = match width {
        1 => !0u32,
        2 => !1u32,
        4 | 12 => !3u32,
        8 => !7u32,
        16 => !15u32,
        _ => !3u32,
    };
    (base.wrapping_add(off) & (region_mask & align_mask)) as usize
}

/// Keyed zero-table 128-bit cacheline hash `φ(line_idx, line_bytes)` using SplitMix/wyhash mixing.
#[inline]
pub fn phi_line_128(line_idx: u32, line: &[u8; SIM_LINE_BYTES]) -> [u64; 2] {
    const K0: u64 = 0xa076_1d64_78bd_642f;
    const K1: u64 = 0xe703_7ed1_a0b4_28db;
    const K2: u64 = 0x8ebc_6af0_9c88_c6e3;
    let mut h0 = (line_idx as u64).wrapping_mul(K0) ^ K1;
    let mut h1 = ((line_idx as u64).wrapping_add(1)).wrapping_mul(K2) ^ K0;
    let mut i = 0usize;
    while i < SIM_LINE_BYTES {
        let w = u64::from_le_bytes([
            line[i],
            line[i + 1],
            line[i + 2],
            line[i + 3],
            line[i + 4],
            line[i + 5],
            line[i + 6],
            line[i + 7],
        ]);
        let m0 = (w ^ h0).wrapping_mul(K0);
        let m1 = (w.rotate_left(29) ^ h1).wrapping_mul(K1);
        h0 = (m0 ^ (m0 >> 32)).wrapping_add(K2);
        h1 = (m1 ^ (m1 >> 31)).wrapping_add(K0);
        i += 8;
    }
    h0 ^= h0 >> 33;
    h0 = h0.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h0 ^= h0 >> 33;
    h1 ^= h1 >> 33;
    h1 = h1.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h1 ^= h1 >> 33;
    [h0, h1]
}

/// Normalized zero-table cacheline contribution `φ_norm(i, L) = φ(i, L) ^ φ(i, 0)`.
/// Guarantees `φ_norm(i, 0) == [0, 0]` so cold-boot all-zero `SIM` has `H(SIM) == [0, 0]`,
/// write-order-invariance via XOR group associativity/commutativity, and `O(K)` incremental updates.
#[inline]
pub fn phi_norm_128(line_idx: u32, line: &[u8; SIM_LINE_BYTES]) -> [u64; 2] {
    let a = phi_line_128(line_idx, line);
    let z = phi_line_128(line_idx, &[0u8; SIM_LINE_BYTES]);
    [a[0] ^ z[0], a[1] ^ z[1]]
}

#[derive(Clone, Debug)]
struct UndoEntry {
    line_idx: u32,
    pre_image: [u8; SIM_LINE_BYTES],
}

#[derive(Clone, Copy, Debug)]
struct SimMark {
    undo_top: usize,
    hash_at_mark: [u64; 2],
}

/// Formally sandboxed 4-region `PHASE` memory with `64 B` CoW `SIM` rollback & `φ_norm` XOR-128 hash.
#[derive(Clone, Debug)]
pub struct PhaseMemory {
    pub scratch: Vec<u8>,
    pub scratch_mask: u32,
    pub scratch_top: u32,
    pub sim: Vec<u8>,
    pub sim_mask: u32,
    pub persist: Vec<u8>,
    pub persist_mask: u32,
    pub data: Vec<u8>,
    pub data_mask: u32,
    /// Total `64 B` cachelines tracked in `SIM`, including the `64 B` trailing guard cacheline
    /// so 4-byte-aligned `ST_VEC3` at `sim_size - 4` / `sim_size - 8` is covered by CoW & `SIM_HASH`.
    sim_total_lines: usize,
    dirty_bitmap: Vec<u64>,
    undo_ring: Vec<UndoEntry>,
    marks: Vec<SimMark>,
    hash_dirty_bitmap: Vec<u64>,
    hash_dirty_lines: Vec<UndoEntry>,
    sim_hash: [u64; 2],
}

impl PhaseMemory {
    /// Allocates power-of-2 regions each followed by a `64 B` guard pad.
    pub fn new(scratch_sz: usize, sim_sz: usize, persist_sz: usize, data: &[u8]) -> Self {
        let s_sz = scratch_sz.max(SIM_LINE_BYTES).next_power_of_two();
        let sim_p2 = sim_sz.max(SIM_LINE_BYTES).next_power_of_two();
        let p_sz = persist_sz.max(SIM_LINE_BYTES).next_power_of_two();
        let d_sz = data.len().max(SIM_LINE_BYTES).next_power_of_two();
        let mut data_buf = vec![0u8; d_sz + REGION_GUARD_BYTES];
        data_buf[..data.len()].copy_from_slice(data);
        let sim_total_lines = (sim_p2 / SIM_LINE_BYTES) + 1; // +1 for the 64 B guard cacheline
        let bitmap_words = sim_total_lines.div_ceil(64);
        Self {
            scratch: vec![0u8; s_sz + REGION_GUARD_BYTES],
            scratch_mask: (s_sz - 1) as u32,
            scratch_top: 0,
            sim: vec![0u8; sim_p2 + REGION_GUARD_BYTES],
            sim_mask: (sim_p2 - 1) as u32,
            persist: vec![0u8; p_sz + REGION_GUARD_BYTES],
            persist_mask: (p_sz - 1) as u32,
            data: data_buf,
            data_mask: (d_sz - 1) as u32,
            sim_total_lines,
            dirty_bitmap: vec![0u64; bitmap_words],
            undo_ring: Vec::new(),
            marks: Vec::new(),
            hash_dirty_bitmap: vec![0u64; bitmap_words],
            hash_dirty_lines: Vec::new(),
            sim_hash: [0u64; 2],
        }
    }

    #[inline]
    pub fn region_slice(&self, r: PhaseRegion) -> (&[u8], u32) {
        match r {
            PhaseRegion::Scratch => (&self.scratch, self.scratch_mask),
            PhaseRegion::Sim => (&self.sim, self.sim_mask),
            PhaseRegion::Persist => (&self.persist, self.persist_mask),
            PhaseRegion::Data => (&self.data, self.data_mask),
        }
    }

    /// Marks `SIM` cacheline `line_idx` dirty and saves its `64 B` pre-image on first touch
    /// for both CoW rollback (`dirty_bitmap`/`undo_ring`) and incremental `SIM_HASH`
    /// (`hash_dirty_bitmap`/`hash_dirty_lines`).
    #[inline]
    pub fn sim_touch_line(&mut self, line_idx: u32) {
        let idx = line_idx as usize;
        if idx >= self.sim_total_lines {
            return;
        }
        let w = idx >> 6;
        let bit = 1u64 << (idx & 63);
        let need_undo = (self.dirty_bitmap[w] & bit) == 0;
        let need_hash = (self.hash_dirty_bitmap[w] & bit) == 0;
        if !need_undo && !need_hash {
            return;
        }
        let off = idx * SIM_LINE_BYTES;
        let mut pre = [0u8; SIM_LINE_BYTES];
        pre.copy_from_slice(&self.sim[off..off + SIM_LINE_BYTES]);
        if need_undo {
            self.dirty_bitmap[w] |= bit;
            self.undo_ring.push(UndoEntry { line_idx, pre_image: pre });
        }
        if need_hash {
            self.hash_dirty_bitmap[w] |= bit;
            self.hash_dirty_lines.push(UndoEntry { line_idx, pre_image: pre });
        }
    }

    /// Folds all cachelines modified since the last `sim_hash()` / `sim_mark()` / `sim_rewind()`
    /// into `sim_hash`, clearing `hash_dirty_bitmap` so subsequent writes to the same cacheline
    /// are re-tracked independently of CoW rollback `dirty_bitmap`.
    pub fn sim_hash(&mut self) -> [u64; 2] {
        for entry in self.hash_dirty_lines.drain(..) {
            let idx = entry.line_idx as usize;
            self.hash_dirty_bitmap[idx >> 6] &= !(1u64 << (idx & 63));
            let off = idx * SIM_LINE_BYTES;
            let mut cur = [0u8; SIM_LINE_BYTES];
            cur.copy_from_slice(&self.sim[off..off + SIM_LINE_BYTES]);
            let old_h = phi_norm_128(entry.line_idx, &entry.pre_image);
            let new_h = phi_norm_128(entry.line_idx, &cur);
            self.sim_hash[0] ^= old_h[0] ^ new_h[0];
            self.sim_hash[1] ^= old_h[1] ^ new_h[1];
        }
        self.sim_hash
    }

    /// Recomputes `H(SIM)` from scratch across all `64 B` lines including the guard cacheline.
    pub fn sim_hash_full_recompute(&self) -> [u64; 2] {
        let mut h = [0u64; 2];
        for i in 0..self.sim_total_lines {
            let off = i * SIM_LINE_BYTES;
            let mut line = [0u8; SIM_LINE_BYTES];
            line.copy_from_slice(&self.sim[off..off + SIM_LINE_BYTES]);
            let c = phi_norm_128(i as u32, &line);
            h[0] ^= c[0];
            h[1] ^= c[1];
        }
        h
    }

    /// Pushes a rollback checkpoint (`SIM_MARK`), returning the mark ID.
    pub fn sim_mark(&mut self) -> u32 {
        let h = self.sim_hash();
        for entry in &self.undo_ring {
            let idx = entry.line_idx as usize;
            self.dirty_bitmap[idx >> 6] &= !(1u64 << (idx & 63));
        }
        let id = self.marks.len() as u32;
        self.marks.push(SimMark { undo_top: self.undo_ring.len(), hash_at_mark: h });
        id
    }

    /// Rewinds `SIM` to `mark_id` in `O(dirty)` time and restores exact `SIM_HASH` in `O(1)`.
    pub fn sim_rewind(&mut self, mark_id: u32) -> bool {
        let idx = mark_id as usize;
        if idx >= self.marks.len() {
            return false;
        }
        let mark = self.marks[idx];
        while self.undo_ring.len() > mark.undo_top {
            if let Some(e) = self.undo_ring.pop() {
                let off = (e.line_idx as usize) * SIM_LINE_BYTES;
                self.sim[off..off + SIM_LINE_BYTES].copy_from_slice(&e.pre_image);
                let li = e.line_idx as usize;
                self.dirty_bitmap[li >> 6] &= !(1u64 << (li & 63));
            }
        }
        for entry in self.hash_dirty_lines.drain(..) {
            let li = entry.line_idx as usize;
            self.hash_dirty_bitmap[li >> 6] &= !(1u64 << (li & 63));
        }
        self.marks.truncate(idx);
        self.sim_hash = mark.hash_at_mark;
        true
    }

    /// Commits all pending marks (`SIM_COMMIT`), flushing hash and clearing the undo ring.
    pub fn sim_commit(&mut self) -> [u64; 2] {
        let h = self.sim_hash();
        for entry in &self.undo_ring {
            let li = entry.line_idx as usize;
            self.dirty_bitmap[li >> 6] &= !(1u64 << (li & 63));
        }
        self.undo_ring.clear();
        self.marks.clear();
        h
    }

    /// Encodes all unique dirty cachelines since the last commit as `(line_idx, 64B)` delta bytes.
    pub fn sim_delta_encode(&self) -> Vec<u8> {
        let mut seen = vec![0u64; self.dirty_bitmap.len()];
        let mut unique_lines: Vec<u32> = Vec::with_capacity(self.undo_ring.len());
        for entry in &self.undo_ring {
            let li = entry.line_idx as usize;
            let w = li >> 6;
            let bit = 1u64 << (li & 63);
            if w < seen.len() && (seen[w] & bit) == 0 {
                seen[w] |= bit;
                unique_lines.push(entry.line_idx);
            }
        }
        let mut out = Vec::with_capacity(4 + unique_lines.len() * (4 + SIM_LINE_BYTES));
        out.extend_from_slice(&(unique_lines.len() as u32).to_le_bytes());
        for line_idx in unique_lines {
            let off = (line_idx as usize) * SIM_LINE_BYTES;
            out.extend_from_slice(&line_idx.to_le_bytes());
            out.extend_from_slice(&self.sim[off..off + SIM_LINE_BYTES]);
        }
        out
    }

    /// Applies an encoded `(line_idx, 64B)` delta directly to `SIM` with full CoW tracking and
    /// incremental `sim_hash` update in `O(K)` time without re-hashing untouched lines.
    pub fn sim_delta_decode(&mut self, delta: &[u8]) -> bool {
        if delta.len() < 4 {
            return false;
        }
        let count = u32::from_le_bytes([delta[0], delta[1], delta[2], delta[3]]) as usize;
        let stride = 4 + SIM_LINE_BYTES;
        let expected_len = match count.checked_mul(stride).and_then(|n| n.checked_add(4)) {
            Some(v) => v,
            None => return false,
        };
        if delta.len() != expected_len {
            return false;
        }
        // Validate every line index before mutating SIM so invalid deltas are atomic no-ops.
        for i in 0..count {
            let base = 4 + i * stride;
            let line_idx = u32::from_le_bytes([
                delta[base],
                delta[base + 1],
                delta[base + 2],
                delta[base + 3],
            ]);
            if (line_idx as usize) >= self.sim_total_lines {
                return false;
            }
        }
        for i in 0..count {
            let base = 4 + i * stride;
            let line_idx = u32::from_le_bytes([
                delta[base],
                delta[base + 1],
                delta[base + 2],
                delta[base + 3],
            ]);
            self.sim_touch_line(line_idx);
            let off = (line_idx as usize) * SIM_LINE_BYTES;
            self.sim[off..off + SIM_LINE_BYTES].copy_from_slice(&delta[base + 4..base + stride]);
        }
        let _ = self.sim_hash();
        true
    }

    /// Sandboxed store to a writable region with automatic `SIM` CoW tracking (including guard line).
    pub fn store_bytes(&mut self, region: PhaseRegion, base: u32, off: u32, bytes: &[u8]) {
        if !region.is_writable() || bytes.is_empty() {
            return;
        }
        let width = bytes.len() as u32;
        let mask = match region {
            PhaseRegion::Scratch => self.scratch_mask,
            PhaseRegion::Sim => self.sim_mask,
            PhaseRegion::Persist => self.persist_mask,
            PhaseRegion::Data => return,
        };
        let addr = sandbox_addr(base, off, mask, width);
        if region == PhaseRegion::Sim {
            let line0 = (addr / SIM_LINE_BYTES) as u32;
            self.sim_touch_line(line0);
            let end_line = ((addr + bytes.len() - 1) / SIM_LINE_BYTES) as u32;
            if end_line != line0 {
                self.sim_touch_line(end_line);
            }
        }
        let dst = match region {
            PhaseRegion::Scratch => &mut self.scratch,
            PhaseRegion::Sim => &mut self.sim,
            PhaseRegion::Persist => &mut self.persist,
            PhaseRegion::Data => return,
        };
        dst[addr..addr + bytes.len()].copy_from_slice(bytes);
    }

    /// Sandboxed load from any region.
    pub fn load_bytes(&self, region: PhaseRegion, base: u32, off: u32, out: &mut [u8]) {
        let (src, mask) = self.region_slice(region);
        let addr = sandbox_addr(base, off, mask, out.len() as u32);
        out.copy_from_slice(&src[addr..addr + out.len()]);
    }
}

// ---- Trap-free branchless `@exact` integer division/remainder & reference interpreter -------------

#[inline]
pub const fn trap_free_i32_div_s(a: i32, b: i32) -> i32 {
    if b == 0 {
        0
    } else if a == i32::MIN && b == -1 {
        i32::MIN
    } else {
        a / b
    }
}

#[inline]
pub const fn trap_free_i32_rem_s(a: i32, b: i32) -> i32 {
    if b == 0 || (a == i32::MIN && b == -1) { 0 } else { a % b }
}

#[inline]
pub const fn trap_free_i32_div_u(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a / b }
}

#[inline]
pub const fn trap_free_i32_rem_u(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a % b }
}

#[inline]
pub const fn trap_free_i64_div_s(a: i64, b: i64) -> i64 {
    if b == 0 {
        0
    } else if a == i64::MIN && b == -1 {
        i64::MIN
    } else {
        a / b
    }
}

#[inline]
pub const fn trap_free_i64_rem_s(a: i64, b: i64) -> i64 {
    if b == 0 || (a == i64::MIN && b == -1) { 0 } else { a % b }
}

#[inline]
pub const fn trap_free_i64_div_u(a: u64, b: u64) -> u64 {
    if b == 0 { 0 } else { a / b }
}

#[inline]
pub const fn trap_free_i64_rem_u(a: u64, b: u64) -> u64 {
    if b == 0 { 0 } else { a % b }
}

#[inline]
pub fn canon_f32(x: f32) -> f32 {
    if x == 0.0 { 0.0 } else { x }
}

/// Bit-exact `f32` sqrt without `libm` (`f64` 5-step Newton converges to `< 0.5` ULP of `f32` -> 0 ULP).
#[inline]
pub fn exact_f32_sqrt(fa: f32) -> f32 {
    if fa <= 0.0 {
        return 0.0;
    }
    #[cfg(feature = "std")]
    {
        fa.sqrt()
    }
    #[cfg(not(feature = "std"))]
    {
        let x = fa as f64;
        let mut y = f64::from_bits((x.to_bits() >> 1) + 0x1ff8_0000_0000_0000);
        for _ in 0..5 {
            y = 0.5 * (y + x / y);
        }
        y as f32
    }
}

#[inline]
fn f32_trunc_no_std(x: f32) -> f32 {
    if !x.is_finite() || x.abs() >= 8_388_608.0 {
        return x;
    }
    let t = (x as i32) as f32;
    if t == 0.0 && x.is_sign_negative() { -0.0 } else { t }
}

#[inline]
fn f32_floor_no_std(x: f32) -> f32 {
    let t = f32_trunc_no_std(x);
    if x < t { t - 1.0 } else { t }
}

#[inline]
fn f32_ceil_no_std(x: f32) -> f32 {
    let t = f32_trunc_no_std(x);
    if x > t { t + 1.0 } else { t }
}

#[inline]
fn f32_nearest_no_std(x: f32) -> f32 {
    if !x.is_finite() || x.abs() >= 8_388_608.0 {
        return x;
    }
    let f = f32_floor_no_std(x);
    let frac = x - f;
    if frac > 0.5 {
        f + 1.0
    } else if frac < 0.5 {
        f
    } else {
        // Ties to even
        let fi = f as i32;
        if (fi & 1) != 0 { f + 1.0 } else { f }
    }
}

#[inline]
fn f64_min_strict(a: f64, b: f64) -> f64 {
    if a.is_nan() {
        return b;
    }
    if b.is_nan() {
        return a;
    }
    if a == 0.0 && b == 0.0 {
        return if a.is_sign_negative() || b.is_sign_negative() { -0.0 } else { 0.0 };
    }
    if a < b { a } else { b }
}

#[inline]
fn f64_max_strict(a: f64, b: f64) -> f64 {
    if a.is_nan() {
        return b;
    }
    if b.is_nan() {
        return a;
    }
    if a == 0.0 && b == 0.0 {
        return if a.is_sign_positive() || b.is_sign_positive() { 0.0 } else { -0.0 };
    }
    if a > b { a } else { b }
}

/// Executes one decoded `PHASE` instruction in place on `regs` and `mem`, returning
/// `Ok(Some(next_pc))` to continue or `Ok(None)` on `RETURN`.
/// Shared by `eval_phase_ref` and `wrela-deck::phase_vm` so zero 1 KiB register copies occur.
pub fn step_phase_ref_inplace(
    dec: DecodedPhase,
    pc: usize,
    next_pc: usize,
    pool: &[u128],
    mem: &mut PhaseMemory,
    regs: &mut [u128; MAX_PHASE_REGS],
) -> Result<Option<usize>, &'static str> {
    match dec {
        DecodedPhase::R { code, rd, ra, rb, rc_or_sub } => {
            let a = regs[ra as usize];
            let b = regs[rb as usize];
            let c = regs[rc_or_sub as usize];
            match code {
                op::NOP => {}
                op::TRAP => return Err("phase_ref: trap"),
                op::MOV => regs[rd as usize] = a,
                op::SELECT => regs[rd as usize] = if (c as u32) != 0 { a } else { b },
                op::CONVERT => {
                    let out: u128 = match rc_or_sub {
                        sub::CVT_I32_TO_F32_S => ((a as i32) as f32).to_bits() as u128,
                        sub::CVT_I32_TO_F32_U => ((a as u32) as f32).to_bits() as u128,
                        sub::CVT_F32_TO_I32_S => (f32::from_bits(a as u32) as i32) as u32 as u128,
                        sub::CVT_F32_TO_I32_U => (f32::from_bits(a as u32) as u32) as u128,
                        sub::CVT_I32_TO_I64_S => (a as i32 as i64) as u64 as u128,
                        sub::CVT_I32_TO_I64_U => (a as u32 as u64) as u128,
                        sub::CVT_I64_TO_I32 => (a as u32) as u128,
                        sub::CVT_F32_TO_F64 => (f32::from_bits(a as u32) as f64).to_bits() as u128,
                        sub::CVT_F64_TO_F32 => (f64::from_bits(a as u64) as f32).to_bits() as u128,
                        sub::CVT_F32_BITS_TO_I32 => canon_f32(f32::from_bits(a as u32)).to_bits() as u128,
                        sub::CVT_I32_BITS_TO_F32 => (a as u32) as u128,
                        _ => a,
                    };
                    regs[rd as usize] = out;
                }
                op::I32_ADD => regs[rd as usize] = (a as u32).wrapping_add(b as u32) as u128,
                op::I32_SUB => regs[rd as usize] = (a as u32).wrapping_sub(b as u32) as u128,
                op::I32_MUL => regs[rd as usize] = (a as u32).wrapping_mul(b as u32) as u128,
                op::I32_DIV_S => regs[rd as usize] = trap_free_i32_div_s(a as i32, b as i32) as u32 as u128,
                op::I32_DIV_U => regs[rd as usize] = trap_free_i32_div_u(a as u32, b as u32) as u128,
                op::I32_REM_S => regs[rd as usize] = trap_free_i32_rem_s(a as i32, b as i32) as u32 as u128,
                op::I32_REM_U => regs[rd as usize] = trap_free_i32_rem_u(a as u32, b as u32) as u128,
                op::I32_AND => regs[rd as usize] = ((a as u32) & (b as u32)) as u128,
                op::I32_OR => regs[rd as usize] = ((a as u32) | (b as u32)) as u128,
                op::I32_XOR => regs[rd as usize] = ((a as u32) ^ (b as u32)) as u128,
                op::I32_SHL => regs[rd as usize] = (a as u32).wrapping_shl(b as u32) as u128,
                op::I32_SHR_S => regs[rd as usize] = ((a as i32).wrapping_shr(b as u32) as u32) as u128,
                op::I32_SHR_U => regs[rd as usize] = (a as u32).wrapping_shr(b as u32) as u128,
                op::I32_UNARY => {
                    let u = a as u32;
                    let r = match rc_or_sub {
                        sub::IUN_CLZ => u.leading_zeros(),
                        sub::IUN_CTZ => u.trailing_zeros(),
                        sub::IUN_POPCNT => u.count_ones(),
                        sub::IUN_EQZ => u32::from(u == 0),
                        sub::IUN_NOT => !u,
                        _ => u,
                    };
                    regs[rd as usize] = r as u128;
                }
                op::I32_CMP => {
                    let (au, bu) = (a as u32, b as u32);
                    let (ai, bi) = (au as i32, bu as i32);
                    let cond = match rc_or_sub {
                        sub::CMP_EQ => au == bu,
                        sub::CMP_NE => au != bu,
                        sub::CMP_LT_S => ai < bi,
                        sub::CMP_LE_S => ai <= bi,
                        sub::CMP_GT_S => ai > bi,
                        sub::CMP_GE_S => ai >= bi,
                        sub::CMP_LT_U => au < bu,
                        sub::CMP_LE_U => au <= bu,
                        sub::CMP_GT_U => au > bu,
                        sub::CMP_GE_U => au >= bu,
                        _ => false,
                    };
                    regs[rd as usize] = u128::from(cond);
                }
                op::I64_ADD => regs[rd as usize] = (a as u64).wrapping_add(b as u64) as u128,
                op::I64_SUB => regs[rd as usize] = (a as u64).wrapping_sub(b as u64) as u128,
                op::I64_MUL => regs[rd as usize] = (a as u64).wrapping_mul(b as u64) as u128,
                op::I64_DIV_S => regs[rd as usize] = trap_free_i64_div_s(a as i64, b as i64) as u64 as u128,
                op::I64_DIV_U => regs[rd as usize] = trap_free_i64_div_u(a as u64, b as u64) as u128,
                op::I64_REM_S => regs[rd as usize] = trap_free_i64_rem_s(a as i64, b as i64) as u64 as u128,
                op::I64_REM_U => regs[rd as usize] = trap_free_i64_rem_u(a as u64, b as u64) as u128,
                op::I64_AND => regs[rd as usize] = ((a as u64) & (b as u64)) as u128,
                op::I64_OR => regs[rd as usize] = ((a as u64) | (b as u64)) as u128,
                op::I64_XOR => regs[rd as usize] = ((a as u64) ^ (b as u64)) as u128,
                op::I64_SHL => regs[rd as usize] = (a as u64).wrapping_shl(b as u32) as u128,
                op::I64_SHR_S => regs[rd as usize] = ((a as i64).wrapping_shr(b as u32) as u64) as u128,
                op::I64_SHR_U => regs[rd as usize] = (a as u64).wrapping_shr(b as u32) as u128,
                op::I64_CMP => {
                    let (au, bu) = (a as u64, b as u64);
                    let (ai, bi) = (au as i64, bu as i64);
                    let cond = match rc_or_sub {
                        sub::CMP_EQ => au == bu,
                        sub::CMP_NE => au != bu,
                        sub::CMP_LT_S => ai < bi,
                        sub::CMP_LE_S => ai <= bi,
                        sub::CMP_GT_S => ai > bi,
                        sub::CMP_GE_S => ai >= bi,
                        sub::CMP_LT_U => au < bu,
                        sub::CMP_LE_U => au <= bu,
                        sub::CMP_GT_U => au > bu,
                        sub::CMP_GE_U => au >= bu,
                        _ => false,
                    };
                    regs[rd as usize] = u128::from(cond);
                }
                op::F32_ADD => regs[rd as usize] = (f32::from_bits(a as u32) + f32::from_bits(b as u32)).to_bits() as u128,
                op::F32_SUB => regs[rd as usize] = (f32::from_bits(a as u32) - f32::from_bits(b as u32)).to_bits() as u128,
                op::F32_MUL => regs[rd as usize] = (f32::from_bits(a as u32) * f32::from_bits(b as u32)).to_bits() as u128,
                op::F32_DIV => {
                    let fa = f32::from_bits(a as u32);
                    let fb = f32::from_bits(b as u32);
                    regs[rd as usize] = crate::semantics::tape_div(fa, fb).to_bits() as u128;
                }
                op::F32_MIN => {
                    let (fa, fb) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
                    regs[rd as usize] = crate::semantics::tape_min_strict(fa, fb).to_bits() as u128;
                }
                op::F32_MAX => {
                    let (fa, fb) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
                    regs[rd as usize] = crate::semantics::tape_max_strict(fa, fb).to_bits() as u128;
                }
                op::F32_UNARY => {
                    let fa = f32::from_bits(a as u32);
                    let r = match rc_or_sub {
                        sub::FUN_NEG => -fa,
                        sub::FUN_ABS => fa.abs(),
                        sub::FUN_SQRT => exact_f32_sqrt(fa),
                        sub::FUN_FLOOR => f32_floor_no_std(fa),
                        sub::FUN_CEIL => f32_ceil_no_std(fa),
                        sub::FUN_TRUNC => f32_trunc_no_std(fa),
                        sub::FUN_NEAREST => f32_nearest_no_std(fa),
                        sub::FUN_CANON_ZERO => canon_f32(fa),
                        _ => fa,
                    };
                    regs[rd as usize] = r.to_bits() as u128;
                }
                op::F32_CMP => {
                    let (fa, fb) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
                    let cond = match rc_or_sub {
                        sub::CMP_EQ => fa == fb,
                        sub::CMP_NE => fa != fb,
                        sub::CMP_LT_S => fa < fb,
                        sub::CMP_LE_S => fa <= fb,
                        sub::CMP_GT_S => fa > fb,
                        sub::CMP_GE_S => fa >= fb,
                        _ => false,
                    };
                    regs[rd as usize] = u128::from(cond);
                }
                op::F64_ADD => regs[rd as usize] = (f64::from_bits(a as u64) + f64::from_bits(b as u64)).to_bits() as u128,
                op::F64_SUB => regs[rd as usize] = (f64::from_bits(a as u64) - f64::from_bits(b as u64)).to_bits() as u128,
                op::F64_MUL => regs[rd as usize] = (f64::from_bits(a as u64) * f64::from_bits(b as u64)).to_bits() as u128,
                op::F64_DIV => {
                    let (fa, fb) = (f64::from_bits(a as u64), f64::from_bits(b as u64));
                    let out = if fb.abs() < 1e-300 { 0.0 } else { fa / fb };
                    regs[rd as usize] = out.to_bits() as u128;
                }
                op::F64_MIN => {
                    let (fa, fb) = (f64::from_bits(a as u64), f64::from_bits(b as u64));
                    regs[rd as usize] = f64_min_strict(fa, fb).to_bits() as u128;
                }
                op::F64_MAX => {
                    let (fa, fb) = (f64::from_bits(a as u64), f64::from_bits(b as u64));
                    regs[rd as usize] = f64_max_strict(fa, fb).to_bits() as u128;
                }
                op::F64_UNARY => {
                    let fa = f64::from_bits(a as u64);
                    let r = match rc_or_sub {
                        sub::FUN_NEG => -fa,
                        sub::FUN_ABS => fa.abs(),
                        sub::FUN_CANON_ZERO => if fa == 0.0 { 0.0 } else { fa },
                        _ => fa,
                    };
                    regs[rd as usize] = r.to_bits() as u128;
                }
                op::F64_CMP => {
                    let (fa, fb) = (f64::from_bits(a as u64), f64::from_bits(b as u64));
                    let cond = match rc_or_sub {
                        sub::CMP_EQ => fa == fb,
                        sub::CMP_NE => fa != fb,
                        sub::CMP_LT_S => fa < fb,
                        sub::CMP_LE_S => fa <= fb,
                        sub::CMP_GT_S => fa > fb,
                        sub::CMP_GE_S => fa >= fb,
                        _ => false,
                    };
                    regs[rd as usize] = u128::from(cond);
                }
                op::V128_F32X4_ADD | op::V128_F32X4_SUB | op::V128_F32X4_MUL | op::V128_F32X4_DIV => {
                    let mut out = [0u8; 16];
                    let ab = a.to_le_bytes();
                    let bb = b.to_le_bytes();
                    for lane in 0..4 {
                        let o = lane * 4;
                        let fa = f32::from_le_bytes([ab[o], ab[o + 1], ab[o + 2], ab[o + 3]]);
                        let fb = f32::from_le_bytes([bb[o], bb[o + 1], bb[o + 2], bb[o + 3]]);
                        let fr = match code {
                            op::V128_F32X4_ADD => fa + fb,
                            op::V128_F32X4_SUB => fa - fb,
                            op::V128_F32X4_MUL => fa * fb,
                            _ => crate::semantics::tape_div(fa, fb),
                        };
                        out[o..o + 4].copy_from_slice(&fr.to_le_bytes());
                    }
                    regs[rd as usize] = u128::from_le_bytes(out);
                }
                _ => {}
            }
            Ok(Some(next_pc))
        }
        DecodedPhase::I { code, rd, ra, imm13 } => {
            let simm = sign_extend_13(imm13);
            let a = regs[ra as usize] as u32;
            match code {
                op::CONST_I13 => regs[rd as usize] = (simm as u32) as u128,
                op::CONST_POOL => regs[rd as usize] = pool.get(imm13 as usize).copied().unwrap_or(0),
                op::I32_ADDI => regs[rd as usize] = a.wrapping_add(simm as u32) as u128,
                op::I32_ANDI => regs[rd as usize] = (a & (simm as u32)) as u128,
                op::I32_ORI => regs[rd as usize] = (a | (simm as u32)) as u128,
                op::I32_XORI => regs[rd as usize] = (a ^ (simm as u32)) as u128,
                op::I32_SHLI => regs[rd as usize] = a.wrapping_shl(imm13 as u32) as u128,
                op::I32_SHRI_S => regs[rd as usize] = ((a as i32).wrapping_shr(imm13 as u32) as u32) as u128,
                op::I32_SHRI_U => regs[rd as usize] = a.wrapping_shr(imm13 as u32) as u128,
                op::I32_CMPI_EQ => regs[rd as usize] = u128::from(a == (simm as u32)),
                op::I32_CMPI_LT_S => regs[rd as usize] = u128::from((a as i32) < simm),
                op::I32_CMPI_LT_U => regs[rd as usize] = u128::from(a < (imm13 as u32)),
                op::SCRATCH_ALLOC => {
                    let ptr = mem.scratch_top;
                    let sz = a.max(1).saturating_add(7) & !7;
                    mem.scratch_top = mem.scratch_top.wrapping_add(sz) & mem.scratch_mask;
                    regs[rd as usize] = ptr as u128;
                }
                op::SCRATCH_RESET => mem.scratch_top = 0,
                op::REGION_SIZE => {
                    let (_, mask) = mem.region_slice(PhaseRegion::from_u8(imm13 as u8));
                    regs[rd as usize] = (mask as u128) + 1;
                }
                _ => {}
            }
            Ok(Some(next_pc))
        }
        DecodedPhase::M { code, rd, base, region, uoff11 } => {
            let (is_store, width, scale) = mem_op_info(code).ok_or("phase_ref: bad mem op")?;
            let b = regs[base as usize] as u32;
            let off = (uoff11 as u32).wrapping_mul(scale);
            if is_store {
                let v = regs[rd as usize].to_le_bytes();
                mem.store_bytes(region, b, off, &v[..width as usize]);
            } else {
                let mut buf = [0u8; 16];
                mem.load_bytes(region, b, off, &mut buf[..width as usize]);
                let val: u128 = match code {
                    op::LD_U8 => buf[0] as u128,
                    op::LD_I8 => (buf[0] as i8 as i32) as u32 as u128,
                    op::LD_U16 => u16::from_le_bytes([buf[0], buf[1]]) as u128,
                    op::LD_I16 => (i16::from_le_bytes([buf[0], buf[1]]) as i32) as u32 as u128,
                    op::LD_32 => u32::from_le_bytes([buf[0], buf[1], buf[2], buf[3]]) as u128,
                    op::LD_64 => u64::from_le_bytes([
                        buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
                    ]) as u128,
                    op::LD_VEC3 => {
                        buf[12..16].copy_from_slice(&0u32.to_le_bytes());
                        u128::from_le_bytes(buf)
                    }
                    op::LD_128 => u128::from_le_bytes(buf),
                    _ => 0,
                };
                regs[rd as usize] = val;
            }
            Ok(Some(next_pc))
        }
        DecodedPhase::MIdx { code, rd, base, idx, region, scale } => {
            let b = regs[base as usize] as u32;
            let i = regs[idx as usize] as u32;
            let width = 1u32 << (scale & 3);
            let off = i.wrapping_shl((scale & 3) as u32);
            if code == op::ST_IDX {
                let v = regs[rd as usize].to_le_bytes();
                mem.store_bytes(region, b, off, &v[..width as usize]);
            } else {
                let mut buf = [0u8; 16];
                mem.load_bytes(region, b, off, &mut buf[..width as usize]);
                regs[rd as usize] = u128::from_le_bytes(buf);
            }
            Ok(Some(next_pc))
        }
        DecodedPhase::BBlock { code, rel_end } => match code {
            op::RETURN => Ok(None),
            op::ELSE => Ok(Some(pc + rel_end as usize + 1)),
            _ => Ok(Some(next_pc)),
        },
        DecodedPhase::BIf { r_cond, rel_target } => {
            if (regs[r_cond as usize] as u32) != 0 {
                Ok(Some(next_pc))
            } else {
                Ok(Some(pc + rel_target as usize + 1))
            }
        }
        DecodedPhase::BBr { code, r_cond, signed_rel, .. } => {
            let take = match code {
                op::BR => true,
                op::BR_IF => (regs[r_cond as usize] as u32) != 0,
                op::BR_IF_Z => (regs[r_cond as usize] as u32) == 0,
                _ => false,
            };
            if take {
                Ok(Some((pc as isize + signed_rel as isize) as usize))
            } else {
                Ok(Some(next_pc))
            }
        }
        DecodedPhase::C { code: op::CAP_SIM_OP, rd, arg_base, sym_or_sub } => {
            match sym_or_sub {
                sub::SIM_MARK => regs[rd as usize] = mem.sim_mark() as u128,
                sub::SIM_REWIND => {
                    let mark = regs[arg_base as usize] as u32;
                    regs[rd as usize] = u128::from(mem.sim_rewind(mark));
                }
                sub::SIM_COMMIT => {
                    let h = mem.sim_commit();
                    regs[rd as usize] = (h[0] as u128) | ((h[1] as u128) << 64);
                }
                sub::SIM_HASH => {
                    let h = mem.sim_hash();
                    regs[rd as usize] = (h[0] as u128) | ((h[1] as u128) << 64);
                }
                _ => {}
            }
            Ok(Some(next_pc))
        }
        _ => Ok(Some(next_pc)),
    }
}

/// Evaluates a certified `PHASE` function on `PhaseMemory` (reference oracle matching `phase_vm`,
/// `phase_jit`, and Lean `deck-oracle`). Returns register bank on completion.
pub fn eval_phase_ref(
    words: &[u32],
    pool: &[u128],
    mem: &mut PhaseMemory,
    init_regs: &[u128],
    max_steps: usize,
) -> Result<[u128; MAX_PHASE_REGS], &'static str> {
    let mut regs = [0u128; MAX_PHASE_REGS];
    for (i, &v) in init_regs.iter().take(MAX_PHASE_REGS).enumerate() {
        regs[i] = v;
    }
    let mut pc = 0usize;
    let mut steps = 0usize;
    let n = words.len();

    while pc < n {
        if steps >= max_steps {
            return Err("phase_ref: step limit exceeded");
        }
        steps += 1;
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        let is_ext = PhaseFormat::of_code(code) == PhaseFormat::E;
        let dec = if is_ext {
            decode_phase_word(w0, words.get(pc + 1).copied()).ok_or("phase_ref: invalid ext")?
        } else {
            decode_phase_word(w0, None).ok_or("phase_ref: invalid word")?
        };
        let next_pc = pc + if is_ext { 2 } else { 1 };
        match step_phase_ref_inplace(dec, pc, next_pc, pool, mem, &mut regs)? {
            Some(npc) => pc = npc,
            None => break,
        }
    }

    Ok(regs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase_format_bands_and_roundtrip_exhaustive() {
        for code in 0u8..128 {
            let fmt = PhaseFormat::of_code(code);
            match code >> 3 {
                0..=7 => {
                    assert_eq!(fmt, PhaseFormat::R);
                    let w = pack_r(code, 31, 17, 29, 13);
                    assert_eq!(
                        decode_phase_word(w, None),
                        Some(DecodedPhase::R { code, rd: 31, ra: 17, rb: 29, rc_or_sub: 13 })
                    );
                    assert_eq!(decode_phase_word(w | (1 << 31), None), None);
                }
                8..=9 => {
                    assert_eq!(fmt, PhaseFormat::I);
                    let w = pack_i(code, 9, 22, 0x1ABC);
                    assert_eq!(
                        decode_phase_word(w, None),
                        Some(DecodedPhase::I { code, rd: 9, ra: 22, imm13: 0x1ABC })
                    );
                }
                10..=11 if code < 94 => {
                    assert_eq!(fmt, PhaseFormat::M);
                    let w = pack_m(code, 5, 11, PhaseRegion::Sim, 0x3FF);
                    assert_eq!(
                        decode_phase_word(w, None),
                        Some(DecodedPhase::M {
                            code,
                            rd: 5,
                            base: 11,
                            region: PhaseRegion::Sim,
                            uoff11: 0x3FF,
                        })
                    );
                }
                10..=11 => {
                    assert_eq!(fmt, PhaseFormat::MIdx);
                    let w = pack_m_idx(code, 4, 8, 12, PhaseRegion::Persist, 2);
                    assert_eq!(
                        decode_phase_word(w, None),
                        Some(DecodedPhase::MIdx {
                            code,
                            rd: 4,
                            base: 8,
                            idx: 12,
                            region: PhaseRegion::Persist,
                            scale: 2,
                        })
                    );
                }
                12..=13 => assert_eq!(fmt, PhaseFormat::B),
                14 => assert_eq!(fmt, PhaseFormat::C),
                15 => {
                    assert_eq!(fmt, PhaseFormat::E);
                    let [w0, w1] = pack_e(code, 0x2AB, 7, 15, true, 27, 33, 0xABCDE);
                    assert_eq!(decode_phase_word(w0, None), None);
                    assert_eq!(
                        decode_phase_word(w0, Some(w1)),
                        Some(DecodedPhase::E {
                            code,
                            ext_op: 0x2AB,
                            rd: 7,
                            ra: 15,
                            flag: true,
                            rb: 27,
                            rc: 33,
                            imm20: 0xABCDE,
                        })
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn phase_type_table_packs_under_24_bytes() {
        let types: Vec<PhaseType> = (0..64)
            .map(|i| PhaseType::from_u8((i % 6) as u8).unwrap())
            .collect();
        let packed = pack_type_table(&types);
        assert_eq!(packed.len(), 24);
        assert_eq!(unpack_type_table(&packed, 64), Some(types));
    }

    #[test]
    fn phase_sim_rollback_hash_invariance_and_delta() {
        let mut mem_a = PhaseMemory::new(256, 1024, 256, &[1, 2, 3, 4]);
        let mut mem_b = PhaseMemory::new(256, 1024, 256, &[1, 2, 3, 4]);

        // Cold boot SIM hash is zero.
        assert_eq!(mem_a.sim_hash(), [0, 0]);

        let m0 = mem_a.sim_mark();
        // Write lines 2 and 5 in different orders in mem_a vs mem_b.
        mem_a.store_bytes(PhaseRegion::Sim, 0, 128, &0x1122_3344u32.to_le_bytes());
        mem_a.store_bytes(PhaseRegion::Sim, 0, 320, &0xAABB_CCDDu32.to_le_bytes());

        mem_b.store_bytes(PhaseRegion::Sim, 0, 320, &0xAABB_CCDDu32.to_le_bytes());
        mem_b.store_bytes(PhaseRegion::Sim, 0, 128, &0x1122_3344u32.to_le_bytes());

        let ha = mem_a.sim_hash();
        let hb = mem_b.sim_hash();
        assert_eq!(ha, hb, "phi_norm XOR-128 must be write-order invariant");
        assert_eq!(ha, mem_a.sim_hash_full_recompute());

        // Delta encode from mem_a and decode into a fresh memory yields identical hash & bytes.
        let delta = mem_a.sim_delta_encode();
        let mut mem_c = PhaseMemory::new(256, 1024, 256, &[1, 2, 3, 4]);
        assert!(mem_c.sim_delta_decode(&delta));
        assert_eq!(mem_c.sim_hash(), ha);
        assert_eq!(mem_c.sim, mem_a.sim);

        // Rewind mem_a to m0 restores exact zero bytes and zero hash.
        assert!(mem_a.sim_rewind(m0));
        assert_eq!(mem_a.sim_hash(), [0, 0]);
        assert!(mem_a.sim.iter().all(|&b| b == 0));
    }

    #[test]
    fn phase_certifier_and_ref_eval_structured_loop() {
        // Sum 1..=10 in r0 using a certified LOOP + BR_IF backedge, plus SIM store & rewind check.
        // r0 = sum, r1 = counter, r2 = cond, r3 = zero_base
        let header = PhaseFnHeader {
            reg_types: vec![PhaseType::I32, PhaseType::I32, PhaseType::I32, PhaseType::I32],
            argc: 0,
            retc: 1,
            sim_bytes: 256,
            scratch_bytes: 256,
            cap_mask: PhaseCapBits::CAP_SIM,
        };
        let words = vec![
            pack_i(op::CONST_I13, 0, 0, 0),            // 0: r0 = 0
            pack_i(op::CONST_I13, 1, 0, 1),            // 1: r1 = 1
            pack_b_block(op::LOOP, 5),                 // 2: LOOP (end at pc=7, rel=5)
            pack_r(op::I32_ADD, 0, 0, 1, 0),           // 3: r0 += r1
            pack_i(op::I32_ADDI, 1, 1, 1),             // 4: r1 += 1
            pack_i(op::I32_CMPI_LT_S, 2, 1, 11),       // 5: r2 = (r1 < 11)
            pack_b_br(op::BR_IF, 2, 0, -3),            // 6: if r2 jump to pc=3 (6 + (-3) = 3)
            pack_b_block(op::END, 0),                  // 7: END
            pack_m(op::ST_32, 0, 3, PhaseRegion::Sim, 0), // 8: SIM[0] = r0
            pack_b_block(op::RETURN, 0),               // 9: RETURN
        ];
        certify_phase_fn(&header, &words, PhaseCapBits::CAP_SIM).expect("certify loop");

        let mut mem = PhaseMemory::new(256, 256, 256, &[]);
        let regs = eval_phase_ref(&words, &[], &mut mem, &[], 1024).expect("eval");
        assert_eq!(regs[0] as u32, 55);
        let mut stored = [0u8; 4];
        mem.load_bytes(PhaseRegion::Sim, 0, 0, &mut stored);
        assert_eq!(u32::from_le_bytes(stored), 55);
    }

    #[test]
    fn phase_sim_hash_rewrite_after_hash_and_vec3_guard_rollback() {
        let mut mem = PhaseMemory::new(256, 256, 256, &[]);
        let m0 = mem.sim_mark();
        // Write line 1, hash, then re-write line 1 BEFORE mark (regression for P0.1 #1).
        mem.store_bytes(PhaseRegion::Sim, 0, 64, &0x1111_2222u32.to_le_bytes());
        let h1 = mem.sim_hash();
        assert_eq!(h1, mem.sim_hash_full_recompute());
        mem.store_bytes(PhaseRegion::Sim, 0, 68, &0x3333_4444u32.to_le_bytes());
        let h2 = mem.sim_hash();
        assert_ne!(h2, h1);
        assert_eq!(h2, mem.sim_hash_full_recompute());
        let m1 = mem.sim_mark();
        // End-of-SIM 12-byte VEC3 straddling into the 64 B guard cacheline (regression for P0.1 #2).
        let vec3_bytes = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        mem.store_bytes(PhaseRegion::Sim, 252, 0, &vec3_bytes);
        let h3 = mem.sim_hash();
        assert_ne!(h3, h2);
        assert_eq!(h3, mem.sim_hash_full_recompute());
        // Rewind to m1 must revert the guard-pad bytes too.
        assert!(mem.sim_rewind(m1));
        assert_eq!(mem.sim_hash(), h2);
        assert_eq!(mem.sim_hash(), mem.sim_hash_full_recompute());
        let mut readback = [0xFFu8; 12];
        mem.load_bytes(PhaseRegion::Sim, 252, 0, &mut readback);
        assert_eq!(readback, [0u8; 12]);
        // Rewind to m0 reverts everything cleanly.
        assert!(mem.sim_rewind(m0));
        assert_eq!(mem.sim_hash(), [0, 0]);
        assert!(mem.sim.iter().all(|&b| b == 0));
    }

    #[test]
    fn phase_certifier_rejects_type_mismatch_spatial_cap_and_ext_data_write() {
        let header = PhaseFnHeader {
            reg_types: vec![PhaseType::I32, PhaseType::F32, PhaseType::I32],
            argc: 0,
            retc: 1,
            sim_bytes: 256,
            scratch_bytes: 256,
            cap_mask: PhaseCapBits::CAP_SPATIAL,
        };
        // Type mismatch: I32_ADD with F32 operand r1.
        let bad_ty = vec![pack_r(op::I32_ADD, 0, 0, 1, 0), pack_b_block(op::RETURN, 0)];
        assert!(matches!(
            certify_phase_fn(&header, &bad_ty, PhaseCapBits::ALL),
            Err(PhaseCertError::TypeMismatch { .. })
        ));
        // SPATIAL_UPDATE with CAP_SPATIAL-only bundle must succeed; GRAPH_BEGIN must fail.
        let spatial_ok = vec![
            pack_c(op::CAP_GRAPH_SPATIAL_OP, 0, 0, sub::SPATIAL_UPDATE),
            pack_b_block(op::RETURN, 0),
        ];
        certify_phase_fn(&header, &spatial_ok, PhaseCapBits::CAP_SPATIAL)
            .expect("CAP_SPATIAL allows SPATIAL_UPDATE");
        let graph_fail = vec![
            pack_c(op::CAP_GRAPH_SPATIAL_OP, 0, 0, sub::GRAPH_BEGIN),
            pack_b_block(op::RETURN, 0),
        ];
        assert!(matches!(
            certify_phase_fn(&header, &graph_fail, PhaseCapBits::CAP_SPATIAL),
            Err(PhaseCertError::MissingCapability { .. })
        ));
        // ST_WIDE targeting DATA region (`ext_op & 3 == 3`) must be rejected.
        let [ew0, ew1] = pack_e(op::ST_WIDE, PhaseRegion::Data as u16, 0, 2, false, 0, 0, 0);
        assert!(matches!(
            certify_phase_fn(&header, &[ew0, ew1, pack_b_block(op::RETURN, 0)], PhaseCapBits::ALL),
            Err(PhaseCertError::DataRegionWrite { .. })
        ));
    }
}
