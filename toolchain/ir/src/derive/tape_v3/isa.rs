use crate::ValueId;

// Single-source Tape ISA opcodes and flags from `wrela_isa::spec`.
#[allow(unused_imports)]
pub(super) use wrela_isa::spec::v3::*;
pub(super) use wrela_isa::spec::{
    FLAG_ACC_V3, FLAG_COMPACT_32, FLAG_HAS_INT, HEADER_PEAK_MASK, REG_ACC, REG_NOS, REG_TOS,
};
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

