use crate::ValueId;

// Tape ISA v3 opcodes matching `lib/std/stage.wrela` and `lib/engine/march/store/tape.wrela`.
pub(super) const X: u32 = 0;
pub(super) const Y: u32 = 1;
pub(super) const Z: u32 = 2;
pub(super) const CONST: u32 = 3;
pub(super) const ADD: u32 = 4;
pub(super) const SUB: u32 = 5;
pub(super) const MUL: u32 = 6;
pub(super) const MIN: u32 = 8;
pub(super) const MAX: u32 = 9;
pub(super) const SMIN: u32 = 10;
pub(super) const ABS: u32 = 12;
pub(super) const COPY: u32 = 17;
pub(super) const FLOOR: u32 = 18;
pub(super) const STEP: u32 = 20;
pub(super) const SELECT: u32 = 21;
pub(super) const MIX: u32 = 22;
pub(super) const CLAMP01: u32 = 23;
pub(super) const POW: u32 = 24;
pub(super) const MOD: u32 = 26;
pub(super) const LOAD: u32 = 27;
pub(super) const LERP_LOAD: u32 = 28;
pub(super) const NOISE3: u32 = 29;
pub(super) const FBM3: u32 = 30;
pub(super) const HASH: u32 = 31;
pub(super) const DOT3: u32 = 32;
pub(super) const LEN3: u32 = 33;
pub(super) const NORM3: u32 = 34;
pub(super) const ATAN2: u32 = 35;
pub(super) const IADD: u32 = 36;
pub(super) const I2F: u32 = 56;
pub(super) const F2I: u32 = 58;
pub(super) const F2U: u32 = 59;
pub(super) const PCG: u32 = 60;
pub(super) const IMAD: u32 = 61;
pub(super) const BOXNOISE3: u32 = 62;
pub(super) const WX: u32 = 63;
pub(super) const WZ: u32 = 65;
pub(super) const FADE5: u32 = 66;
pub(super) const FMA: u32 = 67;
pub(super) const CALL_SUBTAPE: u32 = 70;
pub(super) const RET_SUBTAPE: u32 = 71;
pub(super) const FOLD_SYMM: u32 = 72;
pub(super) const MOD_CELL: u32 = 73;
pub(super) const MOD_POLAR: u32 = 74;
pub(super) const SKIP_IF_SCALE_LT: u32 = 75;
pub(super) const ADD_C: u32 = 76;
pub(super) const MUL_C: u32 = 77;
pub(super) const FMS: u32 = 78;
pub(super) const BOX_AX: u32 = 79;
pub(super) const SQ_ADD: u32 = 80;
pub(super) const LEN2: u32 = 81;
pub(super) const HERMITE3: u32 = 82;
pub(super) const SAT_FMA: u32 = 83;
pub(super) const SMAX: u32 = 84;
pub(super) const SKIP_IF_GT: u32 = 85;
pub(super) const DIV: u32 = 7;
pub(super) const NEG: u32 = 11;
pub(super) const SQRT: u32 = 13;
pub(super) const SIN: u32 = 14;
pub(super) const COS: u32 = 15;
pub(super) const ABS_SIN: u32 = 87;
pub(super) const AFFINE_P: u32 = 88;
pub(super) const SMOOTHSTEP_C: u32 = 89;
pub(super) const MIX_C: u32 = 90;
pub(super) const SIN_C: u32 = 91;

pub(super) const REG_ACC: u32 = 32;
pub(super) const REG_TOS: u32 = 33;
pub(super) const REG_NOS: u32 = 34;
pub(super) const HEADER_PEAK_MASK: u32 = crate::tape::v4c::HEADER_PEAK_MASK;
pub(super) const FLAG_COMPACT_32: u32 = crate::tape::v4c::FLAG_COMPACT_32;
pub(super) const FLAG_ACC_V3: u32 = 0x4000_0000;
pub(super) const FLAG_HAS_INT: u32 = 0x8000_0000;
pub(super) const MAX_FIN_OPS: u32 = 1024;
pub(super) const MAX_SYM_LOOP_ITERS: usize = 4096;


/// Immediate value in a build-time tape node: either a static `f32` or a runtime capture `ValueId`
/// computed in the wrapper function `g`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum ConstOrCap {
    Const(f32),
    Cap(ValueId),
}

impl ConstOrCap {
    pub(super) fn as_const(self) -> Option<f32> {
        match self {
            Self::Const(v) => Some(v),
            Self::Cap(_) => None,
        }
    }
    pub(super) fn const_or_zero(self) -> f32 {
        match self {
            Self::Const(v) => v,
            Self::Cap(_) => 0.0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct BuildOp {
    pub(super) code: u32,
    pub(super) a: u32,
    pub(super) b: u32,
    pub(super) t: u32,
    pub(super) c: ConstOrCap,
}


// ============================================================================
// Build-Time Tape v3 Optimizer, Scheduler, Register Allocator & Accumulator Router
// ============================================================================

pub(super) fn op_arity(code: u32) -> u32 {
    if code < ADD || (code >= WX && code <= WZ) || code == AFFINE_P {
        0
    } else if code <= SMIN
        || code == STEP
        || code == MOD
        || code == ATAN2
        || (code >= IADD && code < I2F)
        || code == SQ_ADD
        || code == LEN2
        || code == SMAX
    {
        2
    } else if code == SELECT
        || code == MIX
        || code == NOISE3
        || code == FBM3
        || code == HASH
        || code == IMAD
        || code == FMA
        || code == FMS
        || code == SAT_FMA
    {
        3
    } else if code == LOAD
        || code == LERP_LOAD
        || code == NORM3
        || code == LEN3
        || code == FADE5
        || code == FOLD_SYMM
        || code == MOD_CELL
        || code == MOD_POLAR
        || code == ADD_C
        || code == MUL_C
        || code == BOX_AX
        || code == HERMITE3
        || code == ABS_SIN
        || code == SMOOTHSTEP_C
        || code == MIX_C
        || code == SIN_C
    {
        1
    } else if code == DOT3 || code == BOXNOISE3 {
        2
    } else {
        1
    }
}

pub(super) fn is_two_vectors(code: u32) -> bool {
    code == DOT3 || code == BOXNOISE3
}

pub(super) fn is_vector_op(code: u32) -> bool {
    code == DOT3
        || code == LEN3
        || code == NORM3
        || code == BOXNOISE3
        || code == FOLD_SYMM
        || code == MOD_CELL
        || code == MOD_POLAR
}

pub(super) fn is_pair_op(code: u32) -> bool {
    (code >= IADD && code < F2I) || code == PCG || code == IMAD
}

pub(super) fn pack_inst64_v3(op: BuildOp, dst_in: u32, pa_in: u32, pb_in: u32, pt_in: u32) -> (u32, u32) {
    let code = op.code;
    let dst = dst_in & 0x1FF;
    let pa = pa_in & 0x1FF;
    let pb = pb_in & 0x1FF;
    let a_lo = pa & 0xFF;
    let a_hi = (pa >> 8) & 1;
    let b_lo = pb & 0xFF;
    let b_hi = (pb >> 8) & 1;
    let c_val = op.c.const_or_zero();
    if code <= CONST || (code >= WX && code <= WZ) || code == AFFINE_P {
        let w0 = (code & 0x7F) | (dst << 7);
        return (w0, c_val.to_bits());
    }
    if code == POW
        || code == NORM3
        || code == F2I
        || code == F2U
        || code == ADD_C
        || code == MUL_C
        || code == BOX_AX
        || code == SMOOTHSTEP_C
        || code == MIX_C
        || code == SIN_C
    {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16);
        return (w0, c_val.to_bits());
    }
    if code == FOLD_SYMM {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | ((op.b & 0xFF) << 24);
        return (w0, 0);
    }
    if code == MOD_CELL || code == MOD_POLAR {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | ((op.b & 0xFF) << 24);
        return (w0, c_val.to_bits());
    }
    if code == SKIP_IF_SCALE_LT {
        let w0 = (code & 0x7F) | ((op.a & 0xFF) << 16) | ((op.b & 0xFF) << 24);
        return (w0, c_val.to_bits());
    }
    let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | (b_lo << 24);
    if code == SMIN || code == SMAX {
        return (w0, c_val.to_bits());
    }
    if code == LOAD || code == LERP_LOAD {
        let w1 = ((c_val as u32) & 0xFFF) | ((op.t & 0xFFF) << 12) | (a_hi << 24);
        return (w0, w1);
    }
    let pt = pt_in & 0x1FF;
    if code == FBM3 {
        let vidx = c_val.to_bits() & 0x3FFF;
        let w1 = pt | (vidx << 10) | (a_hi << 24) | (b_hi << 25);
        return (w0, w1);
    }
    let half_bit: u32 = if c_val >= 0.5 { 1 } else { 0 };
    let w1 = pt | (half_bit << 9) | (a_hi << 24) | (b_hi << 25);
    (w0, w1)
}

