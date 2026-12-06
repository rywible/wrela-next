//! Single-source Tape ISA v5 instruction specification (`docs/plans/universal-tape-isa.md` §5).
//!
//! Every Rust table, packer, Wrela VM dispatch tier, `wrela-tape-jit` table, and Lean 4 formal
//! specification is derived from [`V5_SPECS`], [`EXT_SPECS`], and [`V3_LEGACY_OPS`] in this file.

/// Primary 32-bit word encoding format (§5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Format {
    /// Format R: `7b code | 6b dst | 6b a | 6b b | 6b t | 1b 0`.
    R,
    /// Format M: `7b code | 6b dst | 6b base | 6b idx | 7b imm7`.
    M,
    /// Format I: `7b code | 6b dst | 6b a | 12b imm | 1b is_pool`.
    I,
    /// Format S: `7b code | 6b dst | 6b a | 6b b | 7b imm7`.
    S,
    /// Format P: `7b code | 6b dst | 6b a | 12b pool_idx | 1b is_pose`.
    P,
    /// Format C: `7b 126 | 14b rel_off | 11b sub_len` (`sub_len == 0` is `RET_SUBTAPE`).
    C,
    /// Format E (`OP_EXT = 127`, 2 words, lane `{0, 2}` aligned).
    E,
}

impl Format {
    /// Returns the collision-free Format uniquely determined by the 7-bit Tape v5 primary opcode.
    #[inline]
    pub const fn of_v5_code(code: u8) -> Self {
        match code & 0x7F {
            0..=47 => Self::R,
            48..=63 => Self::M,
            64..=79 => Self::I,
            80..=87 => Self::S,
            88..=95 => Self::P,
            96..=125 => Self::R, // Ring 2 ephemeral superops (declared via MDT)
            126 => Self::C,
            127 => Self::E,
            _ => unreachable!(),
        }
    }

    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::R => "R",
            Self::M => "M",
            Self::I => "I",
            Self::S => "S",
            Self::P => "P",
            Self::C => "C",
            Self::E => "E",
        }
    }
}

/// Tape ISA privilege/stability ring (§3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ring {
    /// Frozen core subset (`~32` ops) with Lean 4 `BitVec 32` encoding & relational `F32` semantics.
    Ring0,
    /// Versioned capability extension gated by `cap_mask`.
    Ring1,
    /// Ephemeral PGO superinstruction slot (`96..=125`) expanded from `.wtape` MDT.
    Ring2,
}

/// 32-bit capability mask bits for Ring 1 extensions (`cap_mask`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CapBits(pub u32);

impl CapBits {
    pub const NONE: Self = Self(0);
    pub const GEO: Self = Self(1 << 0);
    pub const STOCH: Self = Self(1 << 1);
    pub const TEMPORAL: Self = Self(1 << 2);
    pub const MEM: Self = Self(1 << 3);
    pub const PHYS: Self = Self(1 << 4);
    pub const SPECTRAL: Self = Self(1 << 5);
    pub const NEURAL: Self = Self(1 << 6);
    pub const CTRL: Self = Self(1 << 7);

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

/// Per-opcode IEEE-754 / WGSL accuracy contract (§5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccuracyClass {
    /// 0-ULP bit-identical integer/bit/hash/QMC semantics across Rust, WGSL, WASM, Lean.
    ExactInt,
    /// IEEE-754 round-to-nearest-even (`+ - * sqrt` + error-free transforms).
    CorrectlyRounded,
    /// Shared RNE-only minimax polynomial lowering for `@strict`/`@deterministic` Tapes.
    StrictPoly,
    /// WGSL hardware ULP envelope for non-`@strict` visual Tapes.
    RelaxedEnv,
}

/// Bitmask of algebras in which an opcode is statically valid (§5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgebraMask(pub u8);

impl AlgebraMask {
    pub const POINT: u8 = 1 << 0;
    pub const ADJOINT: u8 = 1 << 1;
    pub const RAY_JET2: u8 = 1 << 2;
    pub const INTERVAL_BALL: u8 = 1 << 3;
    pub const CHEB_AFF: u8 = 1 << 4;
    pub const TIME_DUAL: u8 = 1 << 5;
    pub const FILTERED: u8 = 1 << 6;
    pub const SIMD: u8 = 1 << 7;

    pub const ALL: Self = Self(0xFF);
    pub const POINT_SIMD_ONLY: Self = Self(Self::POINT | Self::SIMD);
    pub const POINT_FILTERED_SIMD: Self = Self(Self::POINT | Self::FILTERED | Self::SIMD);

    #[inline]
    pub const fn supports(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }
}

/// Operand arity shape for register allocation and decode validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpArity {
    Zero,
    Unary,
    Binary,
    Ternary,
    Vec3Unary,
    Vec3Binary,
    Pool4,
    Control,
    Memory,
}

/// Declarative semantic AST tag used by generators, certifier, and Lean export.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SemAst {
    Nop,
    Neg,
    Abs,
    Sqrt,
    Rsqrt,
    Sin,
    Cos,
    Exp,
    Log,
    Copy,
    Floor,
    Fract,
    Clamp01,
    Fade5,
    Hermite3,
    Len3,
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
    Step,
    Mod,
    Atan2,
    SqAdd,
    Len2,
    Dot3,
    BoxNoise3,
    FoldSymm,
    AbsSin,
    Fma,
    Fms,
    SatFma,
    Mix,
    Select,
    Noise3,
    Hash,
    Pack2x16,
    Unpack2x16,
    Q32Add,
    Q32Mul,
    MemOp,
    Coord(u8),
    Env,
    Const,
    AddC,
    MulC,
    Pow,
    BoxAx,
    Norm3,
    CtrlOp,
    Smin,
    Smax,
    IntAlu,
    BitAlu,
    CmpMask,
    QmcSample,
    AffineP,
    SmoothstepC,
    MixC,
    SinC,
    MotorXform,
    SgIrrad,
    SggxEval,
    Ring2Slot,
    Subtape,
    ExtEscape,
    Reserved,
}

/// Complete specification of one primary 7-bit Tape ISA v5 instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstSpec {
    pub name: &'static str,
    pub v5_code: u8,
    pub v4c_code: Option<u8>,
    pub v3_code: Option<u8>,
    pub format: Format,
    pub ring: Ring,
    pub cap: CapBits,
    pub accuracy: AccuracyClass,
    pub algebras: AlgebraMask,
    pub arity: OpArity,
    pub writes_vec3: bool,
    pub static_scalars: u8,
    pub static_cost: u16,
    pub sem: SemAst,
}

/// Specification of one 12-bit `OP_EXT` (`127`) 2-word extension instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExtSpec {
    pub name: &'static str,
    pub ext_op: u16,
    pub v3_legacy_code: Option<u8>,
    pub cap: CapBits,
    pub accuracy: AccuracyClass,
    pub algebras: AlgebraMask,
    pub writes_vec3: bool,
    pub static_scalars: u8,
    pub static_cost: u16,
}

// ---- Header flags & accumulator register indices (single source of truth) -----------------------

/// Bitmask for `peak_regs` (10 bits, max 1,023) inside header `out_packed >> 16`.
pub const HEADER_PEAK_MASK: u32 = 0x03FF;
/// Bitmask for header flags inside `out_packed`.
pub const HEADER_FLAGS_MASK: u32 = 0xFC00_0000;
/// Tape stream is packed 32-bit compact (`4` words per `vec4u`).
pub const FLAG_COMPACT_32: u32 = 0x2000_0000;
/// Tape uses accumulator-stack slots `REG_ACC`/`REG_TOS`/`REG_NOS` (`32..=34`).
pub const FLAG_ACC_V3: u32 = 0x4000_0000;
/// Tape contains legacy 64-bit integer pair ops.
pub const FLAG_HAS_INT: u32 = 0x8000_0000;
/// Tape stream uses Tape ISA v5 collision-free bands (Phase 1+).
pub const FLAG_TAPE_V5: u32 = 0x1000_0000;

/// Hardware-pinned accumulator register slot indices in 6-bit compact encoding (`<= 34`).
pub const REG_ACC: u32 = 32;
pub const REG_TOS: u32 = 33;
pub const REG_NOS: u32 = 34;

// ---- Unified ENV(slot) indices (§5.3) -----------------------------------------------------------

pub mod env {
    pub const PX: u32 = 0;
    pub const PY: u32 = 1;
    pub const PZ: u32 = 2;
    pub const T_HI: u32 = 3;
    pub const T_LO: u32 = 4;
    pub const DT: u32 = 5;
    pub const WX: u32 = 6;
    pub const WY: u32 = 7;
    pub const WZ: u32 = 8;
    pub const DIR_X: u32 = 9;
    pub const DIR_Y: u32 = 10;
    pub const DIR_Z: u32 = 11;
    pub const FRAME_ID: u32 = 12;
    pub const GID_X: u32 = 13;
    pub const GID_Y: u32 = 14;
    pub const GID_Z: u32 = 15;
    pub const LID: u32 = 16;
    /// Algebra 7 temporal filter footprint width `w_t` for 4D spatiotemporal pre-filtering.
    pub const WT: u32 = 17;
    pub const POSE_BASE: u32 = 18;
    pub const MAX_SLOTS: u32 = 256;
}

// ---- Tape ISA v5 collision-free 7-bit primary opcodes (§5.2) ------------------------------------

pub mod v5 {
    // Band 0 (`0..=15`): Format R Unary
    pub const NOP: u32 = 0;
    pub const NEG: u32 = 1;
    pub const ABS: u32 = 2;
    pub const SQRT: u32 = 3;
    pub const RSQRT: u32 = 4;
    pub const SIN: u32 = 5;
    pub const COS: u32 = 6;
    pub const EXP: u32 = 7;
    pub const LOG: u32 = 8;
    pub const COPY: u32 = 9;
    pub const FLOOR: u32 = 10;
    pub const FRACT: u32 = 11;
    pub const CLAMP01: u32 = 12;
    pub const FADE5: u32 = 13;
    pub const HERMITE3: u32 = 14;
    pub const LEN3: u32 = 15;

    // Band 1 (`16..=31`): Format R Binary
    pub const ADD: u32 = 16;
    pub const SUB: u32 = 17;
    pub const MUL: u32 = 18;
    pub const DIV: u32 = 19;
    pub const MIN: u32 = 20;
    pub const MAX: u32 = 21;
    pub const STEP: u32 = 22;
    pub const MOD: u32 = 23;
    pub const ATAN2: u32 = 24;
    pub const SQ_ADD: u32 = 25;
    pub const LEN2: u32 = 26;
    pub const DOT3: u32 = 27;
    pub const BOXNOISE3: u32 = 28;
    pub const FOLD_SYMM: u32 = 29;
    pub const ABS_SIN: u32 = 30;
    pub const RESERVED_R2: u32 = 31;

    // Band 2 (`32..=47`): Format R Ternary
    pub const FMA: u32 = 32;
    pub const FMS: u32 = 33;
    pub const SAT_FMA: u32 = 34;
    pub const MIX: u32 = 35;
    pub const SELECT: u32 = 36;
    pub const NOISE3: u32 = 37;
    pub const HASH: u32 = 38;
    pub const PACK_2X16: u32 = 39;
    pub const UNPACK_2X16: u32 = 40;
    pub const Q32_ADD: u32 = 41;
    pub const Q32_MUL: u32 = 42;

    // Band 3 (`48..=63`): Format M
    pub const LD_HEAP: u32 = 48;
    pub const ST_HEAP: u32 = 49;
    pub const WG_LD: u32 = 50;
    pub const WG_ST: u32 = 51;
    pub const HIST_LOAD: u32 = 52;
    pub const HIST_STORE: u32 = 53;
    pub const TEX3D_LOAD: u32 = 54;
    pub const TEX3D_SAMPLE_LVL: u32 = 55;
    pub const TEX2D_GATHER: u32 = 56;
    pub const ATOMIC_ADD_U32: u32 = 57;
    pub const ATOMIC_MIN_U32: u32 = 58;
    pub const DISPATCH_WRITE: u32 = 59;
    pub const MASK_WARD: u32 = 60;
    pub const TILE_FETCH: u32 = 61;
    pub const TILE_EMIT: u32 = 62;
    pub const SPILL_LD_ST: u32 = 63;

    // Band 4 (`64..=79`): Format I
    pub const X: u32 = 64;
    pub const Y: u32 = 65;
    pub const Z: u32 = 66;
    pub const ENV: u32 = 67;
    pub const CONST: u32 = 68;
    pub const ADD_C: u32 = 69;
    pub const MUL_C: u32 = 70;
    pub const POW: u32 = 71;
    pub const BOX_AX: u32 = 72;
    pub const NORM3: u32 = 73;
    pub const FOR_BOUNDED: u32 = 74;
    pub const END_FOR: u32 = 75;
    pub const SKIP_IF_GT: u32 = 76;
    pub const SKIP_IF_SCALE_LT: u32 = 77;
    pub const SKIP_IF_FALSE: u32 = 78;
    pub const SEG_END: u32 = 79;

    // Band 5a (`80..=87`): Format S
    pub const SMIN: u32 = 80;
    pub const SMAX: u32 = 81;
    pub const I32_ALU: u32 = 82;
    pub const BIT_ALU: u32 = 83;
    pub const CMP_MASK: u32 = 84;
    pub const QMC_SAMPLE: u32 = 85;
    pub const RESERVED_S6: u32 = 86;
    pub const RESERVED_S7: u32 = 87;

    // Band 5b (`88..=95`): Format P
    pub const AFFINE_P: u32 = 88;
    pub const SMOOTHSTEP_C: u32 = 89;
    pub const MIX_C: u32 = 90;
    pub const SIN_C: u32 = 91;
    pub const MOTOR_XFORM: u32 = 92;
    pub const SG_IRRAD: u32 = 93;
    pub const SGGX_EVAL: u32 = 94;
    pub const RESERVED_P7: u32 = 95;

    // Band 6..7 (`96..=125`): Ring 2 Ephemeral PGO Superop Slots
    pub const RING2_BASE: u32 = 96;
    pub const RING2_LAST: u32 = 125;

    // Format C (`126`) & Format E (`127`)
    pub const CALL_SUBTAPE: u32 = 126;
    pub const OP_EXT: u32 = 127;
}

// ---- OP_EXT (127) 12-bit sub-opcodes (`0..=4095`) -----------------------------------------------

pub mod ext {
    pub const BERNSTEIN_CLIP: u16 = 0;
    pub const IMPLICIT_ROOT: u16 = 1;
    pub const WEINGARTEN: u16 = 2;
    pub const MOTOR_SLERP: u16 = 3;
    pub const HERO_SPEC4: u16 = 4;
    pub const MBOIT4_ACCUM: u16 = 5;
    pub const MBOIT4_RESOLVE: u16 = 6;
    pub const RES_UPDATE_RIS: u16 = 7;
    pub const MODAL16_STEP: u16 = 8;
    pub const LEAPFROG_STEP: u16 = 9;
    pub const SE3_EXP: u16 = 10;
    pub const TWO_SUM: u16 = 11;
    pub const DOT3_COMP: u16 = 12;
    pub const DF_ADD: u16 = 13;
    pub const DF_MUL: u16 = 14;
    pub const MAT4_ACT: u16 = 15;
    pub const MOD_CELL: u16 = 16;
    pub const MOD_POLAR: u16 = 17;
    pub const FBM3_LOD: u16 = 18;
    pub const KRAWCZYK_STEP: u16 = 19;
    // Stage 0 tier-partitioned transport OP_EXT (`deck_tile` vs `deck_wide`)
    pub const TEX2D_ARR_SAMPLE_LVL: u16 = 20;
    pub const GGX_SGGX_EVAL: u16 = 21;
    pub const CATMULL_ROM_5TAP: u16 = 22;
    pub const YCOCG_HISTORY_CLIP: u16 = 23;
    pub const HI_Z_SSR_MARCH: u16 = 24;
    pub const SNELL_REFRACT_STEP: u16 = 25;
    pub const RAY_JET2_STEP: u16 = 26;
    pub const WG_SCAN: u16 = 27;
}

/// Which fixed `DECK` WGSL compute VM tier implements an `OP_EXT` sub-opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VmTier {
    Micro12,
    Fast32,
    Tile,
    Wide,
    Admin,
}

/// Returns the minimum `DECK` WGSL VM tier that implements `ext_op` (strictly partitioned so
/// `deck_tile` never compiles `deck_wide` ray/physics arms and `deck_micro12`/`deck_fast32`
/// compile zero `OP_EXT` arms).
#[inline]
pub const fn ext_vm_tier(ext_op: u16) -> VmTier {
    match ext_op {
        ext::HERO_SPEC4
        | ext::MBOIT4_ACCUM
        | ext::MBOIT4_RESOLVE
        | ext::RES_UPDATE_RIS
        | ext::TEX2D_ARR_SAMPLE_LVL
        | ext::GGX_SGGX_EVAL
        | ext::CATMULL_ROM_5TAP
        | ext::YCOCG_HISTORY_CLIP
        | ext::HI_Z_SSR_MARCH
        | ext::WG_SCAN => VmTier::Tile,
        _ => VmTier::Wide,
    }
}

// ---- Tape ISA v4-C compact 7-bit opcodes (Phase 0 byte-identical compatibility) -----------------

pub mod v4c {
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

    pub const C_FMA: u32 = 32;
    pub const C_FMS: u32 = 33;
    pub const C_SAT_FMA: u32 = 34;
    pub const C_MIX: u32 = 35;
    pub const C_SELECT: u32 = 36;
    pub const C_NOISE3: u32 = 37;
    pub const C_HASH: u32 = 38;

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

    pub const C_AFFINE_P: u32 = 96;
    pub const C_SMOOTHSTEP_C: u32 = 97;
    pub const C_MIX_C: u32 = 98;
    pub const C_SIN_C: u32 = 99;
    pub const C_SMIN: u32 = 100;
    pub const C_SMAX: u32 = 101;
    pub const C_CALL_SUBTAPE: u32 = 102;
    pub const C_RET_SUBTAPE: u32 = 103;
}

// ---- Canonical Tape ISA v3 opcodes (single source of truth for stage.wrela & derive/tape*) ------

pub mod v3 {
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
    pub const LOAD: u32 = 27;
    pub const LERP_LOAD: u32 = 28;
    pub const NOISE3: u32 = 29;
    pub const FBM3: u32 = 30;
    pub const HASH: u32 = 31;
    pub const DOT3: u32 = 32;
    pub const LEN3: u32 = 33;
    pub const NORM3: u32 = 34;
    pub const ATAN2: u32 = 35;
    pub const IADD: u32 = 36;
    pub const ISUB: u32 = 37;
    pub const IMUL: u32 = 38;
    pub const AND: u32 = 39;
    pub const OR: u32 = 40;
    pub const XOR: u32 = 41;
    pub const SHL: u32 = 42;
    pub const USHR: u32 = 43;
    pub const ISHR: u32 = 44;
    pub const UDIV: u32 = 45;
    pub const IDIV: u32 = 46;
    pub const UREM: u32 = 47;
    pub const IREM: u32 = 48;
    pub const IMIN: u32 = 49;
    pub const IMAX: u32 = 50;
    pub const UMIN: u32 = 51;
    pub const UMAX: u32 = 52;
    pub const ULT: u32 = 53;
    pub const ILT: u32 = 54;
    pub const IEQ: u32 = 55;
    pub const I2F: u32 = 56;
    pub const U2F: u32 = 57;
    pub const F2I: u32 = 58;
    pub const F2U: u32 = 59;
    pub const PCG: u32 = 60;
    pub const IMAD: u32 = 61;
    pub const BOXNOISE3: u32 = 62;
    pub const WX: u32 = 63;
    pub const WY: u32 = 64;
    pub const WZ: u32 = 65;
    pub const FADE5: u32 = 66;
    pub const FMA: u32 = 67;
    pub const CALL_SUBTAPE: u32 = 70;
    pub const RET_SUBTAPE: u32 = 71;
    pub const FOLD_SYMM: u32 = 72;
    pub const MOD_CELL: u32 = 73;
    pub const MOD_POLAR: u32 = 74;
    pub const SKIP_IF_SCALE_LT: u32 = 75;
    pub const ADD_C: u32 = 76;
    pub const MUL_C: u32 = 77;
    pub const FMS: u32 = 78;
    pub const BOX_AX: u32 = 79;
    pub const SQ_ADD: u32 = 80;
    pub const LEN2: u32 = 81;
    pub const HERMITE3: u32 = 82;
    pub const SAT_FMA: u32 = 83;
    pub const SMAX: u32 = 84;
    pub const SKIP_IF_GT: u32 = 85;
    pub const MAT4_ACT: u32 = 86;
    pub const ABS_SIN: u32 = 87;
    pub const AFFINE_P: u32 = 88;
    pub const SMOOTHSTEP_C: u32 = 89;
    pub const MIX_C: u32 = 90;
    pub const SIN_C: u32 = 91;
}

/// Complete ordered table of all named `v3` opcodes (`stage.wrela` exports).
pub const V3_NAMED_OPS: &[(&str, u32, &str)] = &[
    ("X", v3::X, "The point's x, less `c`."),
    ("Y", v3::Y, "The point's y, less `c`."),
    ("Z", v3::Z, "The point's z, less `c`."),
    ("CONST", v3::CONST, "The constant `c`."),
    ("ADD", v3::ADD, "`a + b`."),
    ("SUB", v3::SUB, "`a - b`."),
    ("MUL", v3::MUL, "`a * b`."),
    ("DIV", v3::DIV, "`abs(b) < 1e-30 ? 0.0 : a / b`."),
    ("MIN", v3::MIN, "`min(a, b)`."),
    ("MAX", v3::MAX, "`max(a, b)`."),
    ("SMIN", v3::SMIN, "`smin(a, b, c)`: a smooth minimum `c` wide."),
    ("NEG", v3::NEG, "`-a`."),
    ("ABS", v3::ABS, "`abs(a)`."),
    ("SQRT", v3::SQRT, "`sqrt(a)`."),
    ("SIN", v3::SIN, "`sin(a)`."),
    ("COS", v3::COS, "`cos(a)`."),
    ("EXP", v3::EXP, "`exp(a)`."),
    ("COPY", v3::COPY, "`a`, copied."),
    ("FLOOR", v3::FLOOR, "`floor(a)`."),
    ("FRACT", v3::FRACT, "`fract(a)`."),
    ("STEP", v3::STEP, "`a < b ? 1 : 0`."),
    ("SELECT", v3::SELECT, "`a > 0 ? b : t`, `t` the third register."),
    ("MIX", v3::MIX, "`a + (b - a) * t`."),
    ("CLAMP01", v3::CLAMP01, "`saturate(a)`."),
    ("POW", v3::POW, "`pow(a, c)`."),
    ("LOG", v3::LOG, "`log(a)`."),
    ("MOD", v3::MOD, "`a - b * floor(a / b)`."),
    ("LOAD", v3::LOAD, "Constant table read at computed index."),
    ("LERP_LOAD", v3::LERP_LOAD, "Linearly interpolated constant table read."),
    ("NOISE3", v3::NOISE3, "`value_noise(vec3(a, b, t) * c)`."),
    ("FBM3", v3::FBM3, "Multi-octave `fbm` noise."),
    ("HASH", v3::HASH, "Lattice hash of integer cell in `[-1, 1]`."),
    ("DOT3", v3::DOT3, "`dot(r[a..a+3], r[b..b+3])`."),
    ("LEN3", v3::LEN3, "`length(r[a..a+3])`."),
    ("NORM3", v3::NORM3, "Component `c` (0, 1 or 2) of `normalize(r[a..a+3])`."),
    ("ATAN2", v3::ATAN2, "`atan2(a, b)`."),
    ("IADD", v3::IADD, "`a + b`, wrapping."),
    ("ISUB", v3::ISUB, "`a - b`, wrapping."),
    ("IMUL", v3::IMUL, "`a * b`, wrapping."),
    ("AND", v3::AND, "`a & b`."),
    ("OR", v3::OR, "`a | b`."),
    ("XOR", v3::XOR, "`a ^ b`."),
    ("SHL", v3::SHL, "`a << b`, by `b` mod 32."),
    ("USHR", v3::USHR, "`a >> b` of a `u32`, by `b` mod 32."),
    ("ISHR", v3::ISHR, "`a >> b` of an `i32`, sign kept, by `b` mod 32."),
    ("UDIV", v3::UDIV, "`a / b` of `u32`s; 0 for `b == 0`."),
    ("IDIV", v3::IDIV, "`a / b` of `i32`s; 0 for `b == 0`."),
    ("UREM", v3::UREM, "`a % b` of `u32`s; 0 for `b == 0`."),
    ("IREM", v3::IREM, "`a % b` of `i32`s; 0 for `b == 0` or `-1`."),
    ("IMIN", v3::IMIN, "`min(a, b)` of `i32`s."),
    ("IMAX", v3::IMAX, "`max(a, b)` of `i32`s."),
    ("UMIN", v3::UMIN, "`min(a, b)` of `u32`s."),
    ("UMAX", v3::UMAX, "`max(a, b)` of `u32`s."),
    ("ULT", v3::ULT, "`a < b` of `u32`s: 1 or 0."),
    ("ILT", v3::ILT, "`a < b` of `i32`s: 1 or 0."),
    ("IEQ", v3::IEQ, "`a == b`: 1 or 0."),
    ("I2F", v3::I2F, "An `i32`'s value as an `f32`."),
    ("U2F", v3::U2F, "A `u32`'s value as an `f32`."),
    ("F2I", v3::F2I, "Float register `a` as an `i32` half `c`."),
    ("F2U", v3::F2U, "Float register `a` as a `u32` half `c`."),
    ("PCG", v3::PCG, "`std::hash::pcg(a)` of an integer."),
    ("IMAD", v3::IMAD, "`a * b + t` of integers (wrapping)."),
    ("BOXNOISE3", v3::BOXNOISE3, "`value_noise_box(r[a..a+3], r[b..b+3])`."),
    ("WX", v3::WX, "Second `vec3` input x (filter width), less `c`."),
    ("WY", v3::WY, "Second `vec3` input y (filter width), less `c`."),
    ("WZ", v3::WZ, "Second `vec3` input z (filter width), less `c`."),
    ("FADE5", v3::FADE5, "Quintic fade `6t^5 - 15t^4 + 10t^3`."),
    ("FMA", v3::FMA, "Fused multiply-add `a * b + t`."),
    ("CALL_SUBTAPE", v3::CALL_SUBTAPE, "Non-recursive subtape call."),
    ("RET_SUBTAPE", v3::RET_SUBTAPE, "Return from subtape."),
    ("FOLD_SYMM", v3::FOLD_SYMM, "Axis symmetry reflection."),
    ("MOD_CELL", v3::MOD_CELL, "Bounded 3D periodic cell repetition."),
    ("MOD_POLAR", v3::MOD_POLAR, "Radial polar sector fold."),
    ("SKIP_IF_SCALE_LT", v3::SKIP_IF_SCALE_LT, "Semantic scale-slicing skip."),
    ("ADD_C", v3::ADD_C, "`a + c`."),
    ("MUL_C", v3::MUL_C, "`a * c`."),
    ("FMS", v3::FMS, "`a * b - t`."),
    ("BOX_AX", v3::BOX_AX, "`abs(a) - c`."),
    ("SQ_ADD", v3::SQ_ADD, "`a * a + b * b`."),
    ("LEN2", v3::LEN2, "`sqrt(a * a + b * b)`."),
    ("HERMITE3", v3::HERMITE3, "Cubic Hermite `u*u*(3 - 2*u)`."),
    ("SAT_FMA", v3::SAT_FMA, "`saturate(a * b + t)`."),
    ("SMAX", v3::SMAX, "Smooth maximum `-smin(-a, -b, c)`."),
    ("SKIP_IF_GT", v3::SKIP_IF_GT, "Bounding-box distance skip."),
    ("MAT4_ACT", v3::MAT4_ACT, "Lipschitz-certified 4x4 micro-neural layer."),
    ("ABS_SIN", v3::ABS_SIN, "`abs(sin(a))`."),
    ("AFFINE_P", v3::AFFINE_P, "`dot(p, k.xyz) + k.w`."),
    ("SMOOTHSTEP_C", v3::SMOOTHSTEP_C, "`smoothstep(k0, k1, a)`."),
    ("MIX_C", v3::MIX_C, "`k0 + k1 * a`."),
    ("SIN_C", v3::SIN_C, "`sin(k0 * a + k1)`."),
];

/// Complete ordered table of all named `v4c` opcodes (for code generation & drift checking).
pub const V4C_NAMED_OPS: &[(&str, u32, u32)] = &[
    ("C_NOP", v4c::C_NOP, v3::COPY),
    ("C_NEG", v4c::C_NEG, v3::NEG),
    ("C_ABS", v4c::C_ABS, v3::ABS),
    ("C_SQRT", v4c::C_SQRT, v3::SQRT),
    ("C_SIN", v4c::C_SIN, v3::SIN),
    ("C_COS", v4c::C_COS, v3::COS),
    ("C_EXP", v4c::C_EXP, v3::EXP),
    ("C_LOG", v4c::C_LOG, v3::LOG),
    ("C_COPY", v4c::C_COPY, v3::COPY),
    ("C_FLOOR", v4c::C_FLOOR, v3::FLOOR),
    ("C_FRACT", v4c::C_FRACT, v3::FRACT),
    ("C_CLAMP01", v4c::C_CLAMP01, v3::CLAMP01),
    ("C_FADE5", v4c::C_FADE5, v3::FADE5),
    ("C_HERMITE3", v4c::C_HERMITE3, v3::HERMITE3),
    ("C_ABS_SIN", v4c::C_ABS_SIN, v3::ABS_SIN),
    ("C_LEN3", v4c::C_LEN3, v3::LEN3),
    ("C_ADD", v4c::C_ADD, v3::ADD),
    ("C_SUB", v4c::C_SUB, v3::SUB),
    ("C_MUL", v4c::C_MUL, v3::MUL),
    ("C_DIV", v4c::C_DIV, v3::DIV),
    ("C_MIN", v4c::C_MIN, v3::MIN),
    ("C_MAX", v4c::C_MAX, v3::MAX),
    ("C_STEP", v4c::C_STEP, v3::STEP),
    ("C_MOD", v4c::C_MOD, v3::MOD),
    ("C_ATAN2", v4c::C_ATAN2, v3::ATAN2),
    ("C_SQ_ADD", v4c::C_SQ_ADD, v3::SQ_ADD),
    ("C_LEN2", v4c::C_LEN2, v3::LEN2),
    ("C_DOT3", v4c::C_DOT3, v3::DOT3),
    ("C_BOXNOISE3", v4c::C_BOXNOISE3, v3::BOXNOISE3),
    ("C_FOLD_SYMM", v4c::C_FOLD_SYMM, v3::FOLD_SYMM),
    ("C_FMA", v4c::C_FMA, v3::FMA),
    ("C_FMS", v4c::C_FMS, v3::FMS),
    ("C_SAT_FMA", v4c::C_SAT_FMA, v3::SAT_FMA),
    ("C_MIX", v4c::C_MIX, v3::MIX),
    ("C_SELECT", v4c::C_SELECT, v3::SELECT),
    ("C_NOISE3", v4c::C_NOISE3, v3::NOISE3),
    ("C_HASH", v4c::C_HASH, v3::HASH),
    ("C_X", v4c::C_X, v3::X),
    ("C_Y", v4c::C_Y, v3::Y),
    ("C_Z", v4c::C_Z, v3::Z),
    ("C_WX", v4c::C_WX, v3::WX),
    ("C_WY", v4c::C_WY, v3::WY),
    ("C_WZ", v4c::C_WZ, v3::WZ),
    ("C_CONST", v4c::C_CONST, v3::CONST),
    ("C_ADD_C", v4c::C_ADD_C, v3::ADD_C),
    ("C_MUL_C", v4c::C_MUL_C, v3::MUL_C),
    ("C_POW", v4c::C_POW, v3::POW),
    ("C_BOX_AX", v4c::C_BOX_AX, v3::BOX_AX),
    ("C_NORM3", v4c::C_NORM3, v3::NORM3),
    ("C_AFFINE_P", v4c::C_AFFINE_P, v3::AFFINE_P),
    ("C_SMOOTHSTEP_C", v4c::C_SMOOTHSTEP_C, v3::SMOOTHSTEP_C),
    ("C_MIX_C", v4c::C_MIX_C, v3::MIX_C),
    ("C_SIN_C", v4c::C_SIN_C, v3::SIN_C),
    ("C_SMIN", v4c::C_SMIN, v3::SMIN),
    ("C_SMAX", v4c::C_SMAX, v3::SMAX),
    ("C_CALL_SUBTAPE", v4c::C_CALL_SUBTAPE, v3::CALL_SUBTAPE),
    ("C_RET_SUBTAPE", v4c::C_RET_SUBTAPE, v3::RET_SUBTAPE),
];

/// Maps a 64-bit Tape ISA v3 opcode to its 7-bit compact Tape v4-C opcode.
#[inline]
pub const fn v3_to_compact_op(code: u32) -> Option<u32> {
    let mut i = 1usize; // skip C_NOP
    while i < V4C_NAMED_OPS.len() {
        if V4C_NAMED_OPS[i].2 == code {
            return Some(V4C_NAMED_OPS[i].1);
        }
        i += 1;
    }
    None
}

/// Maps a 7-bit compact Tape v4-C opcode back to its canonical Tape ISA v3 opcode (`None` for `C_NOP`).
#[inline]
pub const fn compact_to_v3_op(code: u32) -> Option<u32> {
    let mut i = 1usize; // skip C_NOP
    while i < V4C_NAMED_OPS.len() {
        if V4C_NAMED_OPS[i].1 == code {
            return Some(V4C_NAMED_OPS[i].2);
        }
        i += 1;
    }
    None
}

/// Builds the 128-entry `C_TO_V3` lookup table directly from [`V4C_NAMED_OPS`].
pub const fn build_c_to_v3_table() -> [u32; 128] {
    let mut t = [v3::COPY; 128];
    let mut i = 0usize;
    while i < V4C_NAMED_OPS.len() {
        t[(V4C_NAMED_OPS[i].1 & 127) as usize] = V4C_NAMED_OPS[i].2;
        i += 1;
    }
    t
}

/// Canonical Tape ISA v5 primary specification table covering every collision-free band (`0..=127`).
pub const V5_SPECS: &[InstSpec] = &[
    // ---- Band 0 (`0..=15`): Format R Unary ----
    InstSpec { name: "NOP", v5_code: 0, v4c_code: Some(0), v3_code: None, format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Nop },
    InstSpec { name: "NEG", v5_code: 1, v4c_code: Some(1), v3_code: Some(11), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Neg },
    InstSpec { name: "ABS", v5_code: 2, v4c_code: Some(2), v3_code: Some(12), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Abs },
    InstSpec { name: "SQRT", v5_code: 3, v4c_code: Some(3), v3_code: Some(13), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 4, sem: SemAst::Sqrt },
    InstSpec { name: "RSQRT", v5_code: 4, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 4, sem: SemAst::Rsqrt },
    InstSpec { name: "SIN", v5_code: 5, v4c_code: Some(4), v3_code: Some(14), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 6, sem: SemAst::Sin },
    InstSpec { name: "COS", v5_code: 6, v4c_code: Some(5), v3_code: Some(15), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 6, sem: SemAst::Cos },
    InstSpec { name: "EXP", v5_code: 7, v4c_code: Some(6), v3_code: Some(16), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 6, sem: SemAst::Exp },
    InstSpec { name: "LOG", v5_code: 8, v4c_code: Some(7), v3_code: Some(25), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 6, sem: SemAst::Log },
    InstSpec { name: "COPY", v5_code: 9, v4c_code: Some(8), v3_code: Some(17), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Copy },
    InstSpec { name: "FLOOR", v5_code: 10, v4c_code: Some(9), v3_code: Some(18), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::Floor },
    InstSpec { name: "FRACT", v5_code: 11, v4c_code: Some(10), v3_code: Some(19), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::Fract },
    InstSpec { name: "CLAMP01", v5_code: 12, v4c_code: Some(11), v3_code: Some(23), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::Clamp01 },
    InstSpec { name: "FADE5", v5_code: 13, v4c_code: Some(12), v3_code: Some(66), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 4, sem: SemAst::Fade5 },
    InstSpec { name: "HERMITE3", v5_code: 14, v4c_code: Some(13), v3_code: Some(82), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 3, sem: SemAst::Hermite3 },
    InstSpec { name: "LEN3", v5_code: 15, v4c_code: Some(15), v3_code: Some(33), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Vec3Unary, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::Len3 },

    // ---- Band 1 (`16..=31`): Format R Binary ----
    InstSpec { name: "ADD", v5_code: 16, v4c_code: Some(16), v3_code: Some(4), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Add },
    InstSpec { name: "SUB", v5_code: 17, v4c_code: Some(17), v3_code: Some(5), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Sub },
    InstSpec { name: "MUL", v5_code: 18, v4c_code: Some(18), v3_code: Some(6), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Mul },
    InstSpec { name: "DIV", v5_code: 19, v4c_code: Some(19), v3_code: Some(7), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 5, sem: SemAst::Div },
    InstSpec { name: "MIN", v5_code: 20, v4c_code: Some(20), v3_code: Some(8), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Min },
    InstSpec { name: "MAX", v5_code: 21, v4c_code: Some(21), v3_code: Some(9), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Max },
    InstSpec { name: "STEP", v5_code: 22, v4c_code: Some(22), v3_code: Some(20), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::Step },
    InstSpec { name: "MOD", v5_code: 23, v4c_code: Some(23), v3_code: Some(26), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 5, sem: SemAst::Mod },
    InstSpec { name: "ATAN2", v5_code: 24, v4c_code: Some(24), v3_code: Some(35), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 3, static_cost: 8, sem: SemAst::Atan2 },
    InstSpec { name: "SQ_ADD", v5_code: 25, v4c_code: Some(25), v3_code: Some(80), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::SqAdd },
    InstSpec { name: "LEN2", v5_code: 26, v4c_code: Some(26), v3_code: Some(81), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 5, sem: SemAst::Len2 },
    InstSpec { name: "DOT3", v5_code: 27, v4c_code: Some(27), v3_code: Some(32), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Vec3Binary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Dot3 },
    InstSpec { name: "BOXNOISE3", v5_code: 28, v4c_code: Some(28), v3_code: Some(62), format: Format::R, ring: Ring::Ring1, cap: CapBits::STOCH, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_FILTERED_SIMD, arity: OpArity::Vec3Binary, writes_vec3: false, static_scalars: 6, static_cost: 32, sem: SemAst::BoxNoise3 },
    InstSpec { name: "FOLD_SYMM", v5_code: 29, v4c_code: Some(29), v3_code: Some(72), format: Format::R, ring: Ring::Ring1, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Vec3Unary, writes_vec3: true, static_scalars: 3, static_cost: 3, sem: SemAst::FoldSymm },
    InstSpec { name: "ABS_SIN", v5_code: 30, v4c_code: Some(14), v3_code: Some(87), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 6, sem: SemAst::AbsSin },
    InstSpec { name: "RESERVED_R2", v5_code: 31, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },

    // ---- Band 2 (`32..=47`): Format R Ternary ----
    InstSpec { name: "FMA", v5_code: 32, v4c_code: Some(32), v3_code: Some(67), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Fma },
    InstSpec { name: "FMS", v5_code: 33, v4c_code: Some(33), v3_code: Some(78), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Fms },
    InstSpec { name: "SAT_FMA", v5_code: 34, v4c_code: Some(34), v3_code: Some(83), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::SatFma },
    InstSpec { name: "MIX", v5_code: 35, v4c_code: Some(35), v3_code: Some(22), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::Mix },
    InstSpec { name: "SELECT", v5_code: 36, v4c_code: Some(36), v3_code: Some(21), format: Format::R, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Select },
    InstSpec { name: "NOISE3", v5_code: 37, v4c_code: Some(37), v3_code: Some(29), format: Format::R, ring: Ring::Ring1, cap: CapBits::STOCH, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_FILTERED_SIMD, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 6, static_cost: 28, sem: SemAst::Noise3 },
    InstSpec { name: "HASH", v5_code: 38, v4c_code: Some(38), v3_code: Some(31), format: Format::R, ring: Ring::Ring1, cap: CapBits::STOCH, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::Hash },
    InstSpec { name: "PACK_2X16", v5_code: 39, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::Pack2x16 },
    InstSpec { name: "UNPACK_2X16", v5_code: 40, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::Unpack2x16 },
    InstSpec { name: "Q32_ADD", v5_code: 41, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::PHYS, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::Q32Add },
    InstSpec { name: "Q32_MUL", v5_code: 42, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::PHYS, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Q32Mul },
    InstSpec { name: "RESERVED_R3_43", v5_code: 43, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },
    InstSpec { name: "RESERVED_R3_44", v5_code: 44, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },
    InstSpec { name: "RESERVED_R3_45", v5_code: 45, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },
    InstSpec { name: "RESERVED_R3_46", v5_code: 46, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },
    InstSpec { name: "RESERVED_R3_47", v5_code: 47, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },

    // ---- Band 3 (`48..=63`): Format M (Memory / Hist / Tex / Spill) ----
    InstSpec { name: "LD_HEAP", v5_code: 48, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 12, sem: SemAst::MemOp },
    InstSpec { name: "ST_HEAP", v5_code: 49, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 12, sem: SemAst::MemOp },
    InstSpec { name: "WG_LD", v5_code: 50, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 4, sem: SemAst::MemOp },
    InstSpec { name: "WG_ST", v5_code: 51, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 4, sem: SemAst::MemOp },
    InstSpec { name: "HIST_LOAD", v5_code: 52, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::TEMPORAL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 12, sem: SemAst::MemOp },
    InstSpec { name: "HIST_STORE", v5_code: 53, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::TEMPORAL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 12, sem: SemAst::MemOp },
    InstSpec { name: "TEX3D_LOAD", v5_code: 54, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 4, static_cost: 16, sem: SemAst::MemOp },
    InstSpec { name: "TEX3D_SAMPLE_LVL", v5_code: 55, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 4, static_cost: 18, sem: SemAst::MemOp },
    InstSpec { name: "TEX2D_GATHER", v5_code: 56, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 4, static_cost: 16, sem: SemAst::MemOp },
    InstSpec { name: "ATOMIC_ADD_U32", v5_code: 57, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 20, sem: SemAst::MemOp },
    InstSpec { name: "ATOMIC_MIN_U32", v5_code: 58, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 20, sem: SemAst::MemOp },
    InstSpec { name: "DISPATCH_WRITE", v5_code: 59, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 12, sem: SemAst::MemOp },
    InstSpec { name: "MASK_WARD", v5_code: 60, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 2, static_cost: 8, sem: SemAst::MemOp },
    InstSpec { name: "TILE_FETCH", v5_code: 61, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::MemOp },
    InstSpec { name: "TILE_EMIT", v5_code: 62, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring1, cap: CapBits::MEM, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Memory, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::MemOp },
    InstSpec { name: "SPILL_LD_ST", v5_code: 63, v4c_code: None, v3_code: None, format: Format::M, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Memory, writes_vec3: false, static_scalars: 1, static_cost: 4, sem: SemAst::MemOp },

    // ---- Band 4 (`64..=79`): Format I (Imm / Coord / Ctrl) ----
    InstSpec { name: "X", v5_code: 64, v4c_code: Some(64), v3_code: Some(0), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Coord(0) },
    InstSpec { name: "Y", v5_code: 65, v4c_code: Some(65), v3_code: Some(1), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Coord(1) },
    InstSpec { name: "Z", v5_code: 66, v4c_code: Some(66), v3_code: Some(2), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Coord(2) },
    InstSpec { name: "ENV", v5_code: 67, v4c_code: None, v3_code: None, format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Env },
    InstSpec { name: "CONST", v5_code: 68, v4c_code: Some(70), v3_code: Some(3), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Zero, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::Const },
    InstSpec { name: "ADD_C", v5_code: 69, v4c_code: Some(71), v3_code: Some(76), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::AddC },
    InstSpec { name: "MUL_C", v5_code: 70, v4c_code: Some(72), v3_code: Some(77), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::MulC },
    InstSpec { name: "POW", v5_code: 71, v4c_code: Some(73), v3_code: Some(24), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 2, static_cost: 8, sem: SemAst::Pow },
    InstSpec { name: "BOX_AX", v5_code: 72, v4c_code: Some(74), v3_code: Some(79), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Unary, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::BoxAx },
    InstSpec { name: "NORM3", v5_code: 73, v4c_code: Some(75), v3_code: Some(34), format: Format::I, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Vec3Unary, writes_vec3: false, static_scalars: 3, static_cost: 8, sem: SemAst::Norm3 },
    InstSpec { name: "FOR_BOUNDED", v5_code: 74, v4c_code: None, v3_code: None, format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::CtrlOp },
    InstSpec { name: "END_FOR", v5_code: 75, v4c_code: None, v3_code: None, format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 1, static_cost: 1, sem: SemAst::CtrlOp },
    InstSpec { name: "SKIP_IF_GT", v5_code: 76, v4c_code: None, v3_code: Some(85), format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::CtrlOp },
    InstSpec { name: "SKIP_IF_SCALE_LT", v5_code: 77, v4c_code: None, v3_code: Some(75), format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::CtrlOp },
    InstSpec { name: "SKIP_IF_FALSE", v5_code: 78, v4c_code: None, v3_code: None, format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 1, static_cost: 2, sem: SemAst::CtrlOp },
    InstSpec { name: "SEG_END", v5_code: 79, v4c_code: None, v3_code: None, format: Format::I, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Control, writes_vec3: false, static_scalars: 0, static_cost: 1, sem: SemAst::CtrlOp },

    // ---- Band 5a (`80..=87`): Format S ----
    InstSpec { name: "SMIN", v5_code: 80, v4c_code: Some(100), v3_code: Some(10), format: Format::S, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::Smin },
    InstSpec { name: "SMAX", v5_code: 81, v4c_code: Some(101), v3_code: Some(84), format: Format::S, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Binary, writes_vec3: false, static_scalars: 3, static_cost: 6, sem: SemAst::Smax },
    InstSpec { name: "I32_ALU", v5_code: 82, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::PHYS, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::IntAlu },
    InstSpec { name: "BIT_ALU", v5_code: 83, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::PHYS, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::BitAlu },
    InstSpec { name: "CMP_MASK", v5_code: 84, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::CmpMask },
    InstSpec { name: "QMC_SAMPLE", v5_code: 85, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::STOCH, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Binary, writes_vec3: false, static_scalars: 4, static_cost: 12, sem: SemAst::QmcSample },
    InstSpec { name: "RESERVED_S6", v5_code: 86, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },
    InstSpec { name: "RESERVED_S7", v5_code: 87, v4c_code: None, v3_code: None, format: Format::S, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },

    // ---- Band 5b (`88..=95`): Format P ----
    InstSpec { name: "AFFINE_P", v5_code: 88, v4c_code: Some(96), v3_code: Some(88), format: Format::P, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Pool4, writes_vec3: false, static_scalars: 4, static_cost: 4, sem: SemAst::AffineP },
    InstSpec { name: "SMOOTHSTEP_C", v5_code: 89, v4c_code: Some(97), v3_code: Some(89), format: Format::P, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Pool4, writes_vec3: false, static_scalars: 3, static_cost: 5, sem: SemAst::SmoothstepC },
    InstSpec { name: "MIX_C", v5_code: 90, v4c_code: Some(98), v3_code: Some(90), format: Format::P, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Pool4, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::MixC },
    InstSpec { name: "SIN_C", v5_code: 91, v4c_code: Some(99), v3_code: Some(91), format: Format::P, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Pool4, writes_vec3: false, static_scalars: 3, static_cost: 7, sem: SemAst::SinC },
    InstSpec { name: "MOTOR_XFORM", v5_code: 92, v4c_code: None, v3_code: None, format: Format::P, ring: Ring::Ring1, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, arity: OpArity::Pool4, writes_vec3: true, static_scalars: 8, static_cost: 28, sem: SemAst::MotorXform },
    InstSpec { name: "SG_IRRAD", v5_code: 93, v4c_code: None, v3_code: None, format: Format::P, ring: Ring::Ring1, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Pool4, writes_vec3: true, static_scalars: 5, static_cost: 12, sem: SemAst::SgIrrad },
    InstSpec { name: "SGGX_EVAL", v5_code: 94, v4c_code: None, v3_code: None, format: Format::P, ring: Ring::Ring1, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_FILTERED_SIMD, arity: OpArity::Pool4, writes_vec3: false, static_scalars: 6, static_cost: 16, sem: SemAst::SggxEval },
    InstSpec { name: "RESERVED_P7", v5_code: 95, v4c_code: None, v3_code: None, format: Format::P, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, arity: OpArity::Zero, writes_vec3: false, static_scalars: 0, static_cost: 0, sem: SemAst::Reserved },

    // ---- Band 6..7 (`96..=125`): Ring 2 Ephemeral PGO Slots ----
    InstSpec { name: "RING2_0", v5_code: 96, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_1", v5_code: 97, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_2", v5_code: 98, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_3", v5_code: 99, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_4", v5_code: 100, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_5", v5_code: 101, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_6", v5_code: 102, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_7", v5_code: 103, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_8", v5_code: 104, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_9", v5_code: 105, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_10", v5_code: 106, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_11", v5_code: 107, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_12", v5_code: 108, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_13", v5_code: 109, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_14", v5_code: 110, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_15", v5_code: 111, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_16", v5_code: 112, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_17", v5_code: 113, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_18", v5_code: 114, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_19", v5_code: 115, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_20", v5_code: 116, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_21", v5_code: 117, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_22", v5_code: 118, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_23", v5_code: 119, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_24", v5_code: 120, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_25", v5_code: 121, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_26", v5_code: 122, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_27", v5_code: 123, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_28", v5_code: 124, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },
    InstSpec { name: "RING2_29", v5_code: 125, v4c_code: None, v3_code: None, format: Format::R, ring: Ring::Ring2, cap: CapBits::NONE, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, arity: OpArity::Ternary, writes_vec3: false, static_scalars: 3, static_cost: 4, sem: SemAst::Ring2Slot },

    // ---- Format C (`126`) & Format E (`127`) ----
    InstSpec { name: "CALL_SUBTAPE", v5_code: 126, v4c_code: Some(102), v3_code: Some(70), format: Format::C, ring: Ring::Ring0, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 2, static_cost: 2, sem: SemAst::Subtape },
    InstSpec { name: "OP_EXT", v5_code: 127, v4c_code: None, v3_code: None, format: Format::E, ring: Ring::Ring1, cap: CapBits::NONE, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::ALL, arity: OpArity::Control, writes_vec3: false, static_scalars: 4, static_cost: 4, sem: SemAst::ExtEscape },
];

/// Canonical `OP_EXT` (`127`) 2-word extension sub-opcode table (§5.2 & §6).
pub const EXT_SPECS: &[ExtSpec] = &[
    ExtSpec { name: "BERNSTEIN_CLIP", ext_op: ext::BERNSTEIN_CLIP, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 6, static_cost: 24 },
    ExtSpec { name: "IMPLICIT_ROOT", ext_op: ext::IMPLICIT_ROOT, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 6, static_cost: 20 },
    ExtSpec { name: "WEINGARTEN", ext_op: ext::WEINGARTEN, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 8, static_cost: 28 },
    ExtSpec { name: "MOTOR_SLERP", ext_op: ext::MOTOR_SLERP, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 8, static_cost: 32 },
    ExtSpec { name: "HERO_SPEC4", ext_op: ext::HERO_SPEC4, v3_legacy_code: None, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 24 },
    ExtSpec { name: "MBOIT4_ACCUM", ext_op: ext::MBOIT4_ACCUM, v3_legacy_code: None, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 6, static_cost: 16 },
    ExtSpec { name: "MBOIT4_RESOLVE", ext_op: ext::MBOIT4_RESOLVE, v3_legacy_code: None, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 6, static_cost: 20 },
    ExtSpec { name: "RES_UPDATE_RIS", ext_op: ext::RES_UPDATE_RIS, v3_legacy_code: None, cap: CapBits::STOCH, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 8, static_cost: 24 },
    ExtSpec { name: "MODAL16_STEP", ext_op: ext::MODAL16_STEP, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 4, static_cost: 16 },
    ExtSpec { name: "LEAPFROG_STEP", ext_op: ext::LEAPFROG_STEP, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 4, static_cost: 8 },
    ExtSpec { name: "SE3_EXP", ext_op: ext::SE3_EXP, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 40 },
    ExtSpec { name: "TWO_SUM", ext_op: ext::TWO_SUM, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 4, static_cost: 6 },
    ExtSpec { name: "DOT3_COMP", ext_op: ext::DOT3_COMP, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 6, static_cost: 18 },
    ExtSpec { name: "DF_ADD", ext_op: ext::DF_ADD, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 4, static_cost: 8 },
    ExtSpec { name: "DF_MUL", ext_op: ext::DF_MUL, v3_legacy_code: None, cap: CapBits::PHYS, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 4, static_cost: 12 },
    ExtSpec { name: "MAT4_ACT", ext_op: ext::MAT4_ACT, v3_legacy_code: Some(v3::MAT4_ACT as u8), cap: CapBits::NEURAL, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 8, static_cost: 32 },
    ExtSpec { name: "MOD_CELL", ext_op: ext::MOD_CELL, v3_legacy_code: Some(v3::MOD_CELL as u8), cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 6, static_cost: 12 },
    ExtSpec { name: "MOD_POLAR", ext_op: ext::MOD_POLAR, v3_legacy_code: Some(v3::MOD_POLAR as u8), cap: CapBits::GEO, accuracy: AccuracyClass::StrictPoly, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 6, static_cost: 18 },
    ExtSpec { name: "FBM3_LOD", ext_op: ext::FBM3_LOD, v3_legacy_code: Some(v3::FBM3 as u8), cap: CapBits::STOCH, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_FILTERED_SIMD, writes_vec3: false, static_scalars: 8, static_cost: 64 },
    ExtSpec { name: "KRAWCZYK_STEP", ext_op: ext::KRAWCZYK_STEP, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: false, static_scalars: 8, static_cost: 28 },
    ExtSpec { name: "TEX2D_ARR_SAMPLE_LVL", ext_op: ext::TEX2D_ARR_SAMPLE_LVL, v3_legacy_code: None, cap: CapBits::MEM, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 6, static_cost: 18 },
    ExtSpec { name: "GGX_SGGX_EVAL", ext_op: ext::GGX_SGGX_EVAL, v3_legacy_code: None, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 24 },
    ExtSpec { name: "CATMULL_ROM_5TAP", ext_op: ext::CATMULL_ROM_5TAP, v3_legacy_code: None, cap: CapBits::TEMPORAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 32 },
    ExtSpec { name: "YCOCG_HISTORY_CLIP", ext_op: ext::YCOCG_HISTORY_CLIP, v3_legacy_code: None, cap: CapBits::TEMPORAL, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 6, static_cost: 16 },
    ExtSpec { name: "HI_Z_SSR_MARCH", ext_op: ext::HI_Z_SSR_MARCH, v3_legacy_code: None, cap: CapBits::MEM, accuracy: AccuracyClass::RelaxedEnv, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 48 },
    ExtSpec { name: "SNELL_REFRACT_STEP", ext_op: ext::SNELL_REFRACT_STEP, v3_legacy_code: None, cap: CapBits::SPECTRAL, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: true, static_scalars: 8, static_cost: 36 },
    ExtSpec { name: "RAY_JET2_STEP", ext_op: ext::RAY_JET2_STEP, v3_legacy_code: None, cap: CapBits::GEO, accuracy: AccuracyClass::CorrectlyRounded, algebras: AlgebraMask::ALL, writes_vec3: true, static_scalars: 8, static_cost: 28 },
    ExtSpec { name: "WG_SCAN", ext_op: ext::WG_SCAN, v3_legacy_code: None, cap: CapBits::CTRL, accuracy: AccuracyClass::ExactInt, algebras: AlgebraMask::POINT_SIMD_ONLY, writes_vec3: false, static_scalars: 4, static_cost: 12 },
];

/// Looks up the [`InstSpec`] for a 7-bit primary Tape v5 opcode (`0..=127`).
#[inline]
pub const fn v5_spec(code: u8) -> &'static InstSpec {
    &V5_SPECS[(code & 0x7F) as usize]
}

/// Looks up the [`ExtSpec`] for a 12-bit `OP_EXT` sub-opcode (`0..=4095`).
#[inline]
pub const fn ext_spec(ext_op: u16) -> Option<&'static ExtSpec> {
    let mut i = 0usize;
    while i < EXT_SPECS.len() {
        if EXT_SPECS[i].ext_op == ext_op {
            return Some(&EXT_SPECS[i]);
        }
        i += 1;
    }
    None
}
