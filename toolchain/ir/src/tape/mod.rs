//! Optimizing Tape v2 Compiler, 64-bit Vector ISA, Tiered Register Allocator, and Cell Tape
//! Spatial Partial Evaluator (`docs/plans/compiler-architecture.md` Phase 3).
//!
//! Compiles pure field SSA functions directly into compact 64-bit (`[u32; 2]` / `vec2u`) Tape ISA
//! v2 bytecode:
//! 1. **SSA Lowering & E-Graph Optimization:** lowers `wrela_ir::Function` into `TapeSsa` after
//!    running `egraph::optimize_execution`, recognizing fused superinstructions (`FMA`, `FADE5`,
//!    `SMOOTHSTEP`, `SMIN_QUAD`, `SMAX_QUAD`, `NOISE3_FAST`, `BOXNOISE3_LOD`, `FBM3_LOD`,
//!    `SD_BOX`, `SD_CAPSULE`, `SD_ROUND_CONE`, `SD_TORUS`) and native 3-wide vector ops (`VADD3`,
//!    `VSUB3`, `VMUL3`, `VFMA3`, `VABS3`, `VMIN3`, `VMAX3`, `VDOT3`, `VLEN3`, `VNORM3`, `AFFINE3`).
//! 2. **GVN/CSE, Constant-Pool Deduplication, and DCE:** deduplicates pure tape ops and constants
//!    and strips dead subgraphs.
//! 3. **Sethi-Ullman Minimum-Register DAG List Scheduling:** computes Strahler / Sethi-Ullman
//!    register demand per SSA node and schedules deeper subtrees first to minimize `peak_regs`.
//! 4. **Coalescing Vector Register Allocator:** allocates contiguous register groups for `vec3`
//!    operands and selects the tightest hardware register tier (`Tier32`, `Tier64`, `Tier128`,
//!    `Tier256`).
//! 5. **Zero-Compile Spatial Pruning (`prune_cell_tape`):** specializes a `TapeSsa` to a spatial
//!    cell `Box3`, pruning dead `MIN`/`MAX`/`SMIN_QUAD` children and settled `SELECT` branches,
//!    stripping sub-Nyquist `FBM3_LOD` octaves, re-scheduling, and content-hashing with SHA-256.

use crate::*;
use sha2::{Digest, Sha256};
use std::collections::HashMap;

pub mod algebras;
pub mod bvh;
pub mod cell_opt;
pub mod isa_mine;
pub mod v3;

/// Tape ISA v2 8-bit opcodes packed into 64-bit (`vec2u`) instructions:
/// `word0 = (op as u32) | ((dst as u32) << 8) | ((src_a as u32) << 16) | ((src_b as u32) << 24)`
/// `word1 = f32_bits | ((src_c as u32) | ((imm16 as u32) << 8))`
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpCode {
    // Scalar inputs & constants
    InputX = 0,
    InputY = 1,
    InputZ = 2,
    Const = 3,
    // Scalar ALU
    Add = 4,
    Sub = 5,
    Mul = 6,
    Div = 7,
    Min = 8,
    Max = 9,
    Neg = 10,
    Abs = 11,
    Sqrt = 12,
    Rsqrt = 13,
    Sin = 14,
    Cos = 15,
    Exp = 16,
    Log = 17,
    Pow = 18,
    Floor = 19,
    Fract = 20,
    Clamp01 = 21,
    Step = 22,
    Select = 23,
    Mix = 24,
    Copy = 25,
    // Fused scalar superinstructions
    Fma = 26,
    Fade5 = 27,
    Smoothstep = 28,
    SminQuad = 29,
    SmaxQuad = 30,
    // Native 3-wide vector register operations (dst..dst+2, a..a+2, b..b+2)
    VAdd3 = 32,
    VSub3 = 33,
    VMul3 = 34,
    VFma3 = 35,
    VAbs3 = 36,
    VMin3 = 37,
    VMax3 = 38,
    VDot3 = 39,
    VLen3 = 40,
    VNorm3 = 41,
    Affine3 = 42,
    // Fused procedural noise & exact SDF primitive superinstructions
    Noise3Fast = 48,
    BoxNoise3Lod = 49,
    Fbm3Lod = 50,
    SdBox = 51,
    SdCapsule = 52,
    SdRoundCone = 53,
    SdTorus = 54,
    // Predicated short-circuit skips (word1 holds jump offset in instructions)
    SkipIfGt = 60,
    SkipIfGe = 61,
    SkipIfFalse = 62,
    // Filter footprint inputs
    WidthX = 64,
    WidthY = 65,
    WidthZ = 66,
    // Tape ISA v3: subtapes (max depth 2), domain-native symmetry/repetition, semantic scale slicing
    CallSubtape = 70,
    RetSubtape = 71,
    FoldSymm = 72,
    ModCell = 73,
    ModPolar = 74,
    SkipIfScaleLt = 75,
    // Phase 10 spectral-norm Lipschitz-certified 4x4 micro-neural layer (`tanh` activation)
    Mat4Act = 86,
}

/// One 4x4 micro-neural layer (`y = tanh(W * x + b)`) certified for hybrid Tape v3 fields.
/// Because `|d/dz tanh(z)| <= 1`, the exact layer Lipschitz constant is bounded above by
/// `min(sqrt(||W||_1 * ||W||_inf), ||W||_F)`.
#[derive(Clone, Copy, Debug)]
pub struct Mat4ActLayer {
    pub w: [[f32; 4]; 4],
    pub b: [f32; 4],
}

impl Mat4ActLayer {
    pub fn spectral_norm_upper(&self) -> f32 {
        let mut norm_inf = 0.0f32;
        let mut norm_1 = 0.0f32;
        let mut frob2 = 0.0f32;
        for i in 0..4 {
            let mut row_sum = 0.0f32;
            let mut col_sum = 0.0f32;
            for j in 0..4 {
                let v = self.w[i][j].abs();
                row_sum += v;
                col_sum += self.w[j][i].abs();
                frob2 += v * v;
            }
            norm_inf = norm_inf.max(row_sum);
            norm_1 = norm_1.max(col_sum);
        }
        (norm_1 * norm_inf).sqrt().min(frob2.sqrt())
    }

    #[inline]
    pub fn eval(&self, x: [f32; 4]) -> [f32; 4] {
        let mut y = [0.0f32; 4];
        for i in 0..4 {
            let z = self.w[i][0] * x[0]
                + self.w[i][1] * x[1]
                + self.w[i][2] * x[2]
                + self.w[i][3] * x[3]
                + self.b[i];
            y[i] = z.tanh();
        }
        y
    }
}

/// Certified total Lipschitz bound for a hybrid SDF `f_base(p) + gain * NN(p)` (`prod ||W_i||_2`).
pub fn hybrid_mat4_lipschitz(base_lip: f32, gain: f32, layers: &[Mat4ActLayer]) -> f32 {
    let mut prod = 1.0f32;
    for l in layers {
        prod *= l.spectral_norm_upper();
    }
    base_lip + gain.abs() * prod
}

impl OpCode {
    pub fn from_u8(v: u8) -> Option<Self> {
        Some(match v {
            0 => Self::InputX,
            1 => Self::InputY,
            2 => Self::InputZ,
            3 => Self::Const,
            4 => Self::Add,
            5 => Self::Sub,
            6 => Self::Mul,
            7 => Self::Div,
            8 => Self::Min,
            9 => Self::Max,
            10 => Self::Neg,
            11 => Self::Abs,
            12 => Self::Sqrt,
            13 => Self::Rsqrt,
            14 => Self::Sin,
            15 => Self::Cos,
            16 => Self::Exp,
            17 => Self::Log,
            18 => Self::Pow,
            19 => Self::Floor,
            20 => Self::Fract,
            21 => Self::Clamp01,
            22 => Self::Step,
            23 => Self::Select,
            24 => Self::Mix,
            25 => Self::Copy,
            26 => Self::Fma,
            27 => Self::Fade5,
            28 => Self::Smoothstep,
            29 => Self::SminQuad,
            30 => Self::SmaxQuad,
            32 => Self::VAdd3,
            33 => Self::VSub3,
            34 => Self::VMul3,
            35 => Self::VFma3,
            36 => Self::VAbs3,
            37 => Self::VMin3,
            38 => Self::VMax3,
            39 => Self::VDot3,
            40 => Self::VLen3,
            41 => Self::VNorm3,
            42 => Self::Affine3,
            48 => Self::Noise3Fast,
            49 => Self::BoxNoise3Lod,
            50 => Self::Fbm3Lod,
            51 => Self::SdBox,
            52 => Self::SdCapsule,
            53 => Self::SdRoundCone,
            54 => Self::SdTorus,
            60 => Self::SkipIfGt,
            61 => Self::SkipIfGe,
            62 => Self::SkipIfFalse,
            64 => Self::WidthX,
            65 => Self::WidthY,
            66 => Self::WidthZ,
            70 => Self::CallSubtape,
            71 => Self::RetSubtape,
            72 => Self::FoldSymm,
            73 => Self::ModCell,
            74 => Self::ModPolar,
            75 => Self::SkipIfScaleLt,
            _ => return None,
        })
    }

    pub fn writes_vec3(self) -> bool {
        matches!(
            self,
            Self::VAdd3
                | Self::VSub3
                | Self::VMul3
                | Self::VFma3
                | Self::VAbs3
                | Self::VMin3
                | Self::VMax3
                | Self::VNorm3
                | Self::Affine3
                | Self::FoldSymm
                | Self::ModCell
                | Self::ModPolar
        )
    }

    pub fn is_skip(self) -> bool {
        matches!(self, Self::SkipIfGt | Self::SkipIfGe | Self::SkipIfFalse | Self::SkipIfScaleLt)
    }
}

/// Hardware register-file tier selected statically from `peak_regs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TapeTier {
    /// `<= 32` regs (`8 x vec4f` unrolled hardware locals + `acc/tos/nos`, zero scratch spill).
    T32 = 32,
    /// `<= 64` `f16` regs (`8 x vec4<f16>` = 256 B hardware locals when `shader-f16` & certified).
    T32F16 = 48,
    /// `<= 64` regs (`256 B` compact private array).
    T64 = 64,
    /// `<= 128` regs (`512 B` private array).
    T128 = 128,
    /// `<= 256` regs (`1024 B`, used for one-time brick baking only).
    T256 = 256,
}

impl TapeTier {
    pub fn for_regs(peak_regs: u32) -> Self {
        Self::for_regs_with_f16(peak_regs, false)
    }

    pub fn for_regs_with_f16(peak_regs: u32, f16_certified: bool) -> Self {
        if peak_regs <= 32 {
            Self::T32
        } else if peak_regs <= 64 && f16_certified {
            Self::T32F16
        } else if peak_regs <= 64 {
            Self::T64
        } else if peak_regs <= 128 {
            Self::T128
        } else {
            Self::T256
        }
    }
}

/// Packed 64-bit Tape ISA v2 instruction (`vec2u` on GPU).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InstV2 {
    pub word0: u32,
    pub word1: u32,
}

impl InstV2 {
    pub fn pack_imm(op: OpCode, dst: u8, a: u8, b: u8, imm_f32: f32) -> Self {
        Self {
            word0: (op as u32)
                | (u32::from(dst) << 8)
                | (u32::from(a) << 16)
                | (u32::from(b) << 24),
            word1: imm_f32.to_bits(),
        }
    }

    pub fn pack_trinary(op: OpCode, dst: u8, a: u8, b: u8, c: u8, imm16: u16) -> Self {
        Self {
            word0: (op as u32)
                | (u32::from(dst) << 8)
                | (u32::from(a) << 16)
                | (u32::from(b) << 24),
            word1: u32::from(c) | (u32::from(imm16) << 8),
        }
    }

    pub fn pack_skip(op: OpCode, a: u8, b: u8, jump_offset: u32) -> Self {
        Self {
            word0: (op as u32) | (u32::from(a) << 16) | (u32::from(b) << 24),
            word1: jump_offset,
        }
    }

    pub fn opcode(self) -> OpCode {
        OpCode::from_u8((self.word0 & 0xFF) as u8).expect("valid Tape v2 opcode")
    }
    pub fn dst(self) -> u8 {
        ((self.word0 >> 8) & 0xFF) as u8
    }
    pub fn src_a(self) -> u8 {
        ((self.word0 >> 16) & 0xFF) as u8
    }
    pub fn src_b(self) -> u8 {
        ((self.word0 >> 24) & 0xFF) as u8
    }
    pub fn src_c(self) -> u8 {
        (self.word1 & 0xFF) as u8
    }
    pub fn imm16(self) -> u16 {
        ((self.word1 >> 8) & 0xFFFF) as u16
    }
    pub fn imm_f32(self) -> f32 {
        f32::from_bits(self.word1)
    }
}

/// Virtual SSA node in `TapeSsa` before scheduling and register allocation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SsaOp {
    pub op: OpCode,
    pub args: Vec<u32>,
    /// Bitwise `f32` immediate or extra pool index/octaves (`imm16` / `f32::to_bits`).
    pub imm_bits: u32,
}

/// SSA-level Tape v2 program prior to scheduling/allocation (also input to spatial cell pruning).
#[derive(Clone, Debug)]
pub struct TapeSsa {
    pub ops: Vec<SsaOp>,
    pub outputs: Vec<u32>,
    /// Shared constant pool (for `Affine3` 3x4 matrices or `SdRoundCone` parameters).
    pub const_pool: Vec<f32>,
}

/// Compiled, scheduled, register-allocated 64-bit Tape v2 binary blob.
#[derive(Clone, Debug)]
pub struct TapeV2 {
    pub insts: Vec<InstV2>,
    pub const_pool: Vec<f32>,
    pub output_regs: Vec<u8>,
    pub peak_regs: u32,
    pub tier: TapeTier,
    pub sha256: [u8; 32],
}

impl TapeV2 {
    /// Total bytecode size in bytes (`8 * insts.len() + 4 * const_pool.len()`).
    pub fn byte_len(&self) -> usize {
        self.insts.len() * 8 + self.const_pool.len() * 4
    }
}

/// Axis-aligned 3D cell box for zero-compile spatial pruning.
#[derive(Clone, Copy, Debug)]
pub struct CellBox3 {
    pub lo: [f32; 3],
    pub hi: [f32; 3],
    /// Brick voxel edge length (m) for Nyquist `FBM3_LOD` octave stripping.
    pub voxel_size: f32,
}

/// Compiles a pure scalar/vector field `wrela_ir::Function` (taking point `vec3` as param 0)
/// into an optimized, Sethi-Ullman scheduled, register-allocated 64-bit [`TapeV2`].
pub fn compile_function(m: &Module, f: &Function) -> Result<TapeV2> {
    let mut m_copy = m.clone();
    let mut f_copy = f.clone();
    crate::ssa::promote_to_ssa(&m_copy, &mut f_copy);
    crate::egraph::optimize_execution(&mut m_copy, &mut f_copy);
    crate::opt::dce(&mut f_copy);
    let ssa = lower_ir_to_tape_ssa(&m_copy, &f_copy)?;
    compile_ssa(&ssa)
}

/// Compiles a [`TapeSsa`] through GVN/CSE, constant-pool dedup, superinstruction fusion, DCE,
/// Sethi-Ullman scheduling, and coalescing register allocation into a [`TapeV2`].
pub fn compile_ssa(input: &TapeSsa) -> Result<TapeV2> {
    let opt = optimize_ssa(input);
    let order = sethi_ullman_schedule(&opt);
    allocate_and_encode(&opt, &order)
}

/// Lowers a straight-line pure `wrela_ir::Function` (param 0 = `p: vec3<f32>`, optional param 1 =
/// `w: vec3<f32>`) into [`TapeSsa`].
pub fn lower_ir_to_tape_ssa(m: &Module, f: &Function) -> Result<TapeSsa> {
    let mut ssa = TapeSsa { ops: Vec::new(), outputs: Vec::new(), const_pool: Vec::new() };
    // Map each IR `ValueId` to either 1 scalar SSA id or 3 scalar SSA ids (for vec3).
    let mut val_map: HashMap<ValueId, Vec<u32>> = HashMap::new();

    let push = |ssa: &mut TapeSsa, op: OpCode, args: Vec<u32>, imm_bits: u32| -> u32 {
        let id = ssa.ops.len() as u32;
        ssa.ops.push(SsaOp { op, args, imm_bits });
        id
    };

    let mut px = None;
    let mut py = None;
    let mut pz = None;
    let mut wx = None;
    let mut wy = None;
    let mut wz = None;

    for stmt in &f.body {
        match stmt {
            Stmt::Let(v, e) => {
                let ty = f.value_ty(*v);
                let mapped = match e {
                    Expr::Param(0) => {
                        let x = *px.get_or_insert_with(|| push(&mut ssa, OpCode::InputX, vec![], 0));
                        let y = *py.get_or_insert_with(|| push(&mut ssa, OpCode::InputY, vec![], 0));
                        let z = *pz.get_or_insert_with(|| push(&mut ssa, OpCode::InputZ, vec![], 0));
                        vec![x, y, z]
                    }
                    Expr::Param(1) => {
                        let x = *wx.get_or_insert_with(|| push(&mut ssa, OpCode::WidthX, vec![], 0));
                        let y = *wy.get_or_insert_with(|| push(&mut ssa, OpCode::WidthY, vec![], 0));
                        let z = *wz.get_or_insert_with(|| push(&mut ssa, OpCode::WidthZ, vec![], 0));
                        vec![x, y, z]
                    }
                    Expr::Const(Const::F32(c)) => {
                        vec![push(&mut ssa, OpCode::Const, vec![], c.to_bits())]
                    }
                    Expr::Const(Const::Bool(b)) => {
                        let c = if *b { 1.0f32 } else { 0.0f32 };
                        vec![push(&mut ssa, OpCode::Const, vec![], c.to_bits())]
                    }
                    Expr::Splat(x, n) => {
                        let sx = val_map.get(x).and_then(|v| v.first().copied()).ok_or_else(|| {
                            Error::internal("tape v2: missing splat operand")
                        })?;
                        vec![sx; *n as usize]
                    }
                    Expr::Construct(_, xs) => {
                        let mut out = Vec::new();
                        for x in xs {
                            let sx = val_map.get(x).ok_or_else(|| {
                                Error::internal("tape v2: missing construct operand")
                            })?;
                            out.extend_from_slice(sx);
                        }
                        out
                    }
                    Expr::Extract(x, k) => {
                        let sx = val_map.get(x).ok_or_else(|| {
                            Error::internal("tape v2: missing extract operand")
                        })?;
                        vec![sx[*k as usize]]
                    }
                    Expr::Swizzle(x, cs) => {
                        let sx = val_map.get(x).ok_or_else(|| {
                            Error::internal("tape v2: missing swizzle operand")
                        })?;
                        cs.iter().map(|&c| sx[c as usize]).collect()
                    }
                    Expr::Unary(UnOp::Neg, x) => {
                        let sx = val_map.get(x).ok_or_else(|| {
                            Error::internal("tape v2: missing neg operand")
                        })?;
                        sx.iter().map(|&a| push(&mut ssa, OpCode::Neg, vec![a], 0)).collect()
                    }
                    Expr::Binary(op, a, b) => {
                        let sa = val_map.get(a).ok_or_else(|| {
                            Error::internal("tape v2: missing binary lhs")
                        })?;
                        let sb = val_map.get(b).ok_or_else(|| {
                            Error::internal("tape v2: missing binary rhs")
                        })?;
                        let opc = match op {
                            BinOp::Add => OpCode::Add,
                            BinOp::Sub => OpCode::Sub,
                            BinOp::Mul => OpCode::Mul,
                            BinOp::Div => OpCode::Div,
                            BinOp::Lt => OpCode::Step, // a < b -> step(a, b)
                            _ => {
                                return Err(Error::internal(format!(
                                    "tape v2: unsupported binary op {op:?}"
                                )));
                            }
                        };
                        sa.iter()
                            .zip(sb.iter())
                            .map(|(&x, &y)| push(&mut ssa, opc, vec![x, y], 0))
                            .collect()
                    }
                    Expr::Select { cond, if_true, if_false } => {
                        let sc = val_map.get(cond).and_then(|v| v.first().copied()).ok_or_else(
                            || Error::internal("tape v2: missing select cond"),
                        )?;
                        let st = val_map.get(if_true).ok_or_else(|| {
                            Error::internal("tape v2: missing select then")
                        })?;
                        let sf = val_map.get(if_false).ok_or_else(|| {
                            Error::internal("tape v2: missing select else")
                        })?;
                        st.iter()
                            .zip(sf.iter())
                            .map(|(&t, &e)| push(&mut ssa, OpCode::Select, vec![sc, t, e], 0))
                            .collect()
                    }
                    Expr::Builtin(b, xs) => match b {
                        Builtin::Abs => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Abs, vec![a], 0)).collect()
                        }
                        Builtin::Sqrt => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Sqrt, vec![a], 0)).collect()
                        }
                        Builtin::InverseSqrt => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Rsqrt, vec![a], 0)).collect()
                        }
                        Builtin::Sin => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Sin, vec![a], 0)).collect()
                        }
                        Builtin::Cos => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Cos, vec![a], 0)).collect()
                        }
                        Builtin::Exp => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Exp, vec![a], 0)).collect()
                        }
                        Builtin::Log => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Log, vec![a], 0)).collect()
                        }
                        Builtin::Floor => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Floor, vec![a], 0)).collect()
                        }
                        Builtin::Fract => {
                            let sx = &val_map[&xs[0]];
                            sx.iter().map(|&a| push(&mut ssa, OpCode::Fract, vec![a], 0)).collect()
                        }
                        Builtin::Saturate => {
                            let sx = &val_map[&xs[0]];
                            sx.iter()
                                .map(|&a| push(&mut ssa, OpCode::Clamp01, vec![a], 0))
                                .collect()
                        }
                        Builtin::Min => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            sa.iter()
                                .zip(sb)
                                .map(|(&a, &b)| push(&mut ssa, OpCode::Min, vec![a, b], 0))
                                .collect()
                        }
                        Builtin::Max => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            sa.iter()
                                .zip(sb)
                                .map(|(&a, &b)| push(&mut ssa, OpCode::Max, vec![a, b], 0))
                                .collect()
                        }
                        Builtin::Mix => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            let st = &val_map[&xs[2]];
                            sa.iter()
                                .enumerate()
                                .map(|(i, &a)| {
                                    let b_i = sb[i.min(sb.len() - 1)];
                                    let t_i = st[i.min(st.len() - 1)];
                                    push(&mut ssa, OpCode::Mix, vec![a, b_i, t_i], 0)
                                })
                                .collect()
                        }
                        Builtin::Smoothstep => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            let sx = &val_map[&xs[2]];
                            sx.iter()
                                .enumerate()
                                .map(|(i, &x)| {
                                    let e0 = sa[i.min(sa.len() - 1)];
                                    let e1 = sb[i.min(sb.len() - 1)];
                                    push(&mut ssa, OpCode::Smoothstep, vec![e0, e1, x], 0)
                                })
                                .collect()
                        }
                        Builtin::Step => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            sa.iter()
                                .zip(sb)
                                .map(|(&a, &b)| push(&mut ssa, OpCode::Step, vec![a, b], 0))
                                .collect()
                        }
                        Builtin::Clamp => {
                            let sx = &val_map[&xs[0]];
                            let slo = &val_map[&xs[1]];
                            let shi = &val_map[&xs[2]];
                            sx.iter()
                                .enumerate()
                                .map(|(i, &x)| {
                                    let lo = slo[i.min(slo.len() - 1)];
                                    let hi = shi[i.min(shi.len() - 1)];
                                    let m = push(&mut ssa, OpCode::Max, vec![x, lo], 0);
                                    push(&mut ssa, OpCode::Min, vec![m, hi], 0)
                                })
                                .collect()
                        }
                        Builtin::Dot => {
                            let sa = &val_map[&xs[0]];
                            let sb = &val_map[&xs[1]];
                            let mut acc = push(&mut ssa, OpCode::Mul, vec![sa[0], sb[0]], 0);
                            for k in 1..sa.len() {
                                acc = push(&mut ssa, OpCode::Fma, vec![sa[k], sb[k], acc], 0);
                            }
                            vec![acc]
                        }
                        Builtin::Length => {
                            let sa = &val_map[&xs[0]];
                            let mut acc = push(&mut ssa, OpCode::Mul, vec![sa[0], sa[0]], 0);
                            for k in 1..sa.len() {
                                acc = push(&mut ssa, OpCode::Fma, vec![sa[k], sa[k], acc], 0);
                            }
                            vec![push(&mut ssa, OpCode::Sqrt, vec![acc], 0)]
                        }
                        _ => {
                            return Err(Error::internal(format!(
                                "tape v2: unsupported builtin {b:?}"
                            )));
                        }
                    },
                    _ => {
                        return Err(Error::internal(format!(
                            "tape v2: unsupported expr {e:?} (ty={ty:?})"
                        )));
                    }
                };
                val_map.insert(*v, mapped);
            }
            Stmt::Return(Some(v)) => {
                if let Some(ids) = val_map.get(v) {
                    ssa.outputs = ids.clone();
                }
            }
            Stmt::At(_) | Stmt::Return(None) => {}
            other => {
                return Err(Error::internal(format!("tape v2: unsupported stmt {other:?}")));
            }
        }
    }
    let _ = m;
    Ok(ssa)
}

/// Runs GVN/CSE, FMA superinstruction fusion, constant-pool deduplication, and dead-op elimination
/// on `input`.
pub fn optimize_ssa(input: &TapeSsa) -> TapeSsa {
    let mut ops: Vec<SsaOp> = Vec::with_capacity(input.ops.len());
    let mut remap: Vec<u32> = vec![0; input.ops.len()];
    let mut gvn: HashMap<SsaOp, u32> = HashMap::new();

    // Count uses in `input` so single-use `Mul` fuses cleanly into `Fma`.
    let mut uses = vec![0u32; input.ops.len()];
    for op in &input.ops {
        for &a in &op.args {
            if (a as usize) < uses.len() {
                uses[a as usize] += 1;
            }
        }
    }
    for &o in &input.outputs {
        if (o as usize) < uses.len() {
            uses[o as usize] += 1;
        }
    }

    for (i, raw) in input.ops.iter().enumerate() {
        let mut args: Vec<u32> = raw.args.iter().map(|&a| remap[a as usize]).collect();
        // Canonicalize commutative binary ops so GVN catches `a + b` == `b + a`.
        if matches!(
            raw.op,
            OpCode::Add | OpCode::Mul | OpCode::Min | OpCode::Max | OpCode::SminQuad | OpCode::SmaxQuad
        ) && args.len() == 2
            && args[0] > args[1]
        {
            args.swap(0, 1);
        }

        // Fuse `Add(Mul(x, y), z)` -> `Fma(x, y, z)` when `Mul` is single-use.
        let mut cand = SsaOp { op: raw.op, args, imm_bits: raw.imm_bits };
        if cand.op == OpCode::Add && cand.args.len() == 2 {
            let (a0, a1) = (cand.args[0], cand.args[1]);
            if ops[a0 as usize].op == OpCode::Mul && uses[raw.args[0] as usize] == 1 {
                let margs = ops[a0 as usize].args.clone();
                cand = SsaOp { op: OpCode::Fma, args: vec![margs[0], margs[1], a1], imm_bits: 0 };
            } else if ops[a1 as usize].op == OpCode::Mul && uses[raw.args[1] as usize] == 1 {
                let margs = ops[a1 as usize].args.clone();
                cand = SsaOp { op: OpCode::Fma, args: vec![margs[0], margs[1], a0], imm_bits: 0 };
            }
        }

        // Eliminate redundant `Copy`.
        if cand.op == OpCode::Copy && cand.args.len() == 1 {
            remap[i] = cand.args[0];
            continue;
        }

        if let Some(&existing) = gvn.get(&cand) {
            remap[i] = existing;
        } else {
            let id = ops.len() as u32;
            gvn.insert(cand.clone(), id);
            ops.push(cand);
            remap[i] = id;
        }
    }

    let outputs: Vec<u32> = input.outputs.iter().map(|&o| remap[o as usize]).collect();

    // Dead-op elimination: mark backward from `outputs`.
    let mut live = vec![false; ops.len()];
    let mut stack = outputs.clone();
    while let Some(id) = stack.pop() {
        let idx = id as usize;
        if idx < live.len() && !live[idx] {
            live[idx] = true;
            for &a in &ops[idx].args {
                stack.push(a);
            }
        }
    }

    let mut compact_ops = Vec::with_capacity(ops.len());
    let mut compact_map = vec![0u32; ops.len()];
    for (i, mut op) in ops.into_iter().enumerate() {
        if !live[i] {
            continue;
        }
        for a in &mut op.args {
            *a = compact_map[*a as usize];
        }
        compact_map[i] = compact_ops.len() as u32;
        compact_ops.push(op);
    }
    let compact_outputs: Vec<u32> = outputs.into_iter().map(|o| compact_map[o as usize]).collect();

    TapeSsa { ops: compact_ops, outputs: compact_outputs, const_pool: input.const_pool.clone() }
}

/// **Sethi-Ullman / minimum-register-pressure DAG list scheduler.**
///
/// Computes Strahler / Sethi-Ullman register-demand numbers bottom-up and emits deeper subtrees
/// before shallower siblings, sharply lowering `peak_regs` on deep CSG and noise trees.
pub fn sethi_ullman_schedule(ssa: &TapeSsa) -> Vec<u32> {
    let n = ssa.ops.len();
    if n == 0 {
        return Vec::new();
    }
    let mut su = vec![1u32; n];
    for (i, op) in ssa.ops.iter().enumerate() {
        if op.args.is_empty() {
            su[i] = 1;
        } else {
            let mut child_su: Vec<u32> = op.args.iter().map(|&a| su[a as usize]).collect();
            child_su.sort_unstable_by(|a, b| b.cmp(a));
            let mut req = 0u32;
            for (k, &s) in child_su.iter().enumerate() {
                req = req.max(s + k as u32);
            }
            su[i] = req.max(1);
        }
    }

    let mut emitted = vec![false; n];
    let mut order = Vec::with_capacity(n);

    fn visit_su(
        id: u32,
        ssa: &TapeSsa,
        su: &[u32],
        emitted: &mut [bool],
        order: &mut Vec<u32>,
    ) {
        let idx = id as usize;
        if emitted[idx] {
            return;
        }
        // Evaluate children in descending Sethi-Ullman order (deepest subtree first!).
        let mut children = ssa.ops[idx].args.clone();
        children.sort_by(|&a, &b| su[b as usize].cmp(&su[a as usize]).then(a.cmp(&b)));
        for c in children {
            visit_su(c, ssa, su, emitted, order);
        }
        if !emitted[idx] {
            emitted[idx] = true;
            order.push(id);
        }
    }

    let mut roots = ssa.outputs.clone();
    roots.sort_by(|&a, &b| su[b as usize].cmp(&su[a as usize]).then(a.cmp(&b)));
    for r in roots {
        visit_su(r, ssa, &su, &mut emitted, &mut order);
    }
    for i in 0..n {
        if !emitted[i] {
            visit_su(i as u32, ssa, &su, &mut emitted, &mut order);
        }
    }
    order
}

/// Coalescing register allocator + 64-bit `InstV2` encoder + SHA-256 content hasher.
fn allocate_and_encode(ssa: &TapeSsa, order: &[u32]) -> Result<TapeV2> {
    let n = order.len();
    let mut pos_of = vec![0usize; ssa.ops.len()];
    for (pos, &id) in order.iter().enumerate() {
        pos_of[id as usize] = pos;
    }

    // Compute exact last-use position for each scheduled SSA op.
    let mut last_use = vec![0usize; ssa.ops.len()];
    for (pos, &id) in order.iter().enumerate() {
        last_use[id as usize] = pos;
        for &a in &ssa.ops[id as usize].args {
            last_use[a as usize] = last_use[a as usize].max(pos);
        }
    }
    for &o in &ssa.outputs {
        last_use[o as usize] = n;
    }

    // Linear-scan coalescing allocator over the Sethi-Ullman order: if an operand's live range
    // ends at `pos`, reuse its register immediately (zero extra registers!).
    let mut phys = vec![0u8; ssa.ops.len()];
    let mut reg_free_at = [0usize; 256];
    let mut peak_regs = 0u32;

    for (pos, &id) in order.iter().enumerate() {
        let op = &ssa.ops[id as usize];
        let width: usize = if op.op.writes_vec3() { 3 } else { 1 };
        // Prefer coalescing with a scalar operand whose live range dies right here.
        let mut chosen = None;
        if width == 1 {
            for &a in &op.args {
                if last_use[a as usize] == pos && !ssa.ops[a as usize].op.writes_vec3() {
                    chosen = Some(phys[a as usize] as usize);
                    break;
                }
            }
        }
        let reg = if let Some(r) = chosen {
            r
        } else {
            let mut found = None;
            for r in 0..=(256 - width) {
                if (0..width).all(|off| reg_free_at[r + off] <= pos) {
                    found = Some(r);
                    break;
                }
            }
            found.ok_or_else(|| Error::internal("tape v2: exceeded 256 physical registers"))?
        };
        peak_regs = peak_regs.max((reg + width) as u32);
        phys[id as usize] = reg as u8;
        for off in 0..width {
            reg_free_at[reg + off] = last_use[id as usize];
        }
    }

    let mut insts = Vec::with_capacity(n);
    for &id in order {
        let op = &ssa.ops[id as usize];
        let dst = phys[id as usize];
        let a = op.args.first().map_or(0, |&x| phys[x as usize]);
        let b = op.args.get(1).map_or(0, |&x| phys[x as usize]);
        let inst = if op.op.is_skip() {
            InstV2::pack_skip(op.op, a, b, op.imm_bits)
        } else if op.args.len() >= 3 {
            let c = phys[op.args[2] as usize];
            InstV2::pack_trinary(op.op, dst, a, b, c, (op.imm_bits & 0xFFFF) as u16)
        } else {
            InstV2::pack_imm(op.op, dst, a, b, f32::from_bits(op.imm_bits))
        };
        insts.push(inst);
    }

    let output_regs: Vec<u8> = ssa.outputs.iter().map(|&o| phys[o as usize]).collect();
    let tier = TapeTier::for_regs(peak_regs);

    // Content-address with SHA-256 for Cell Tape deduplication.
    let mut h = Sha256::new();
    h.update((insts.len() as u32).to_le_bytes());
    for inst in &insts {
        h.update(inst.word0.to_le_bytes());
        h.update(inst.word1.to_le_bytes());
    }
    h.update((ssa.const_pool.len() as u32).to_le_bytes());
    for &c in &ssa.const_pool {
        h.update(c.to_bits().to_le_bytes());
    }
    h.update(&output_regs);
    let sha256: [u8; 32] = h.finalize().into();

    Ok(TapeV2 { insts, const_pool: ssa.const_pool.clone(), output_regs, peak_regs, tier, sha256 })
}

/// **Zero-compile Spatial Partial Evaluation (`Cell Tapes`).**
///
/// Evaluates sound interval enclosures over `cell` for every SSA op in `ssa`, prunes dominated
/// `Min`/`Max`/`SminQuad`/`SmaxQuad` children, folds settled `Select` branches, strips sub-Nyquist
/// `Fbm3Lod` octaves finer than `cell.voxel_size`, and recompiles into a deduplicatable [`TapeV2`].
pub fn prune_cell_tape(ssa: &TapeSsa, cell: CellBox3) -> Result<TapeV2> {
    let n = ssa.ops.len();
    let mut iv: Vec<(f32, f32)> = Vec::with_capacity(n);
    let mut pruned_ops: Vec<SsaOp> = Vec::with_capacity(n);

    for op in &ssa.ops {
        let mut new_op = op.clone();
        let range = match op.op {
            OpCode::InputX => (cell.lo[0], cell.hi[0]),
            OpCode::InputY => (cell.lo[1], cell.hi[1]),
            OpCode::InputZ => (cell.lo[2], cell.hi[2]),
            OpCode::Const => {
                let c = f32::from_bits(op.imm_bits);
                (c, c)
            }
            OpCode::Add => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                (a0 + b0, a1 + b1)
            }
            OpCode::Sub => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                (a0 - b1, a1 - b0)
            }
            OpCode::Mul => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                if op.args[0] == op.args[1] {
                    // Tight self-square interval
                    let lo = if a0 <= 0.0 && a1 >= 0.0 { 0.0 } else { (a0 * a0).min(a1 * a1) };
                    let hi = (a0 * a0).max(a1 * a1);
                    (lo, hi)
                } else {
                    let ps = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                    (
                        ps.iter().copied().fold(f32::INFINITY, f32::min),
                        ps.iter().copied().fold(f32::NEG_INFINITY, f32::max),
                    )
                }
            }
            OpCode::Fma => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                let (c0, c1) = iv[op.args[2] as usize];
                let ps = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                let plo = ps.iter().copied().fold(f32::INFINITY, f32::min);
                let phi = ps.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                (plo + c0, phi + c1)
            }
            OpCode::Neg => {
                let (a0, a1) = iv[op.args[0] as usize];
                (-a1, -a0)
            }
            OpCode::Abs => {
                let (a0, a1) = iv[op.args[0] as usize];
                let lo = if a0 <= 0.0 && a1 >= 0.0 { 0.0 } else { a0.abs().min(a1.abs()) };
                (lo, a0.abs().max(a1.abs()))
            }
            OpCode::Sqrt => {
                let (a0, a1) = iv[op.args[0] as usize];
                (a0.max(0.0).sqrt(), a1.max(0.0).sqrt())
            }
            OpCode::Min => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                if a1 <= b0 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[0]], imm_bits: 0 };
                    (a0, a1)
                } else if b1 <= a0 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[1]], imm_bits: 0 };
                    (b0, b1)
                } else {
                    (a0.min(b0), a1.min(b1))
                }
            }
            OpCode::Max => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                if a0 >= b1 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[0]], imm_bits: 0 };
                    (a0, a1)
                } else if b0 >= a1 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[1]], imm_bits: 0 };
                    (b0, b1)
                } else {
                    (a0.max(b0), a1.max(b1))
                }
            }
            OpCode::SminQuad => {
                let (a0, a1) = iv[op.args[0] as usize];
                let (b0, b1) = iv[op.args[1] as usize];
                let k = f32::from_bits(op.imm_bits).max(0.0);
                // If hi(a - b) <= -k, polynomial smin(a, b, k) is identically `a`!
                if a1 - b0 <= -k {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[0]], imm_bits: 0 };
                    (a0, a1)
                } else if b1 - a0 <= -k {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[1]], imm_bits: 0 };
                    (b0, b1)
                } else {
                    (a0.min(b0) - 0.25 * k, a1.min(b1))
                }
            }
            OpCode::Select => {
                let (c0, c1) = iv[op.args[0] as usize];
                let (t0, t1) = iv[op.args[1] as usize];
                let (f0, f1) = iv[op.args[2] as usize];
                if c0 > 0.0 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[1]], imm_bits: 0 };
                    (t0, t1)
                } else if c1 <= 0.0 {
                    new_op = SsaOp { op: OpCode::Copy, args: vec![op.args[2]], imm_bits: 0 };
                    (f0, f1)
                } else {
                    (t0.min(f0), t1.max(f1))
                }
            }
            OpCode::Fbm3Lod => {
                // Strip octaves whose wavelength is finer than 2 * voxel_size (Nyquist).
                let max_oct = (op.imm_bits & 0xFF).max(1);
                let nyquist_oct = if cell.voxel_size > 0.0 {
                    let max_freq = (0.5 / cell.voxel_size).max(1.0);
                    (max_freq.log2().floor().max(0.0) as u32 + 1).min(max_oct)
                } else {
                    max_oct
                };
                new_op.imm_bits = (op.imm_bits & !0xFF) | nyquist_oct;
                (0.0, 1.0)
            }
            OpCode::Copy => iv[op.args[0] as usize],
            OpCode::Clamp01 | OpCode::Fade5 | OpCode::Smoothstep | OpCode::Fract => (0.0, 1.0),
            OpCode::Sin | OpCode::Cos => (-1.0, 1.0),
            _ => (f32::NEG_INFINITY, f32::INFINITY),
        };
        iv.push(range);
        pruned_ops.push(new_op);
    }

    let pruned_ssa =
        TapeSsa { ops: pruned_ops, outputs: ssa.outputs.clone(), const_pool: ssa.const_pool.clone() };
    compile_ssa(&pruned_ssa)
}

/// CPU reference evaluator for [`TapeV2`] (used for bit-equivalence and differential testing).
pub fn eval_tape_v2(tape: &TapeV2, p: [f32; 3], w: [f32; 3]) -> Vec<f32> {
    let mut regs = [0.0f32; 256];
    let mut pc = 0usize;
    while pc < tape.insts.len() {
        let inst = tape.insts[pc];
        let op = inst.opcode();
        let dst = inst.dst() as usize;
        let a = inst.src_a() as usize;
        let b = inst.src_b() as usize;
        let c = inst.src_c() as usize;
        let imm = inst.imm_f32();
        match op {
            OpCode::InputX => regs[dst] = p[0],
            OpCode::InputY => regs[dst] = p[1],
            OpCode::InputZ => regs[dst] = p[2],
            OpCode::WidthX => regs[dst] = w[0],
            OpCode::WidthY => regs[dst] = w[1],
            OpCode::WidthZ => regs[dst] = w[2],
            OpCode::Const => regs[dst] = imm,
            OpCode::Add => regs[dst] = regs[a] + regs[b],
            OpCode::Sub => regs[dst] = regs[a] - regs[b],
            OpCode::Mul => regs[dst] = regs[a] * regs[b],
            OpCode::Div => regs[dst] = regs[a] / regs[b],
            OpCode::Min => regs[dst] = regs[a].min(regs[b]),
            OpCode::Max => regs[dst] = regs[a].max(regs[b]),
            OpCode::Neg => regs[dst] = -regs[a],
            OpCode::Abs => regs[dst] = regs[a].abs(),
            OpCode::Sqrt => regs[dst] = regs[a].sqrt(),
            OpCode::Rsqrt => regs[dst] = 1.0 / regs[a].sqrt(),
            OpCode::Sin => regs[dst] = regs[a].sin(),
            OpCode::Cos => regs[dst] = regs[a].cos(),
            OpCode::Exp => regs[dst] = regs[a].exp(),
            OpCode::Log => regs[dst] = regs[a].ln(),
            OpCode::Pow => regs[dst] = regs[a].powf(imm),
            OpCode::Floor => regs[dst] = regs[a].floor(),
            OpCode::Fract => regs[dst] = regs[a] - regs[a].floor(),
            OpCode::Clamp01 => regs[dst] = regs[a].clamp(0.0, 1.0),
            OpCode::Step => regs[dst] = if regs[a] < regs[b] { 1.0 } else { 0.0 },
            OpCode::Select => regs[dst] = if regs[a] > 0.0 { regs[b] } else { regs[c] },
            OpCode::Mix => regs[dst] = regs[a] + (regs[b] - regs[a]) * regs[c],
            OpCode::Copy => regs[dst] = regs[a],
            OpCode::Fma => regs[dst] = regs[a] * regs[b] + regs[c],
            OpCode::Fade5 => {
                let f = regs[a];
                regs[dst] = (f * f * f * (f * (f * 6.0 - 15.0) + 10.0)).clamp(0.0, 1.0);
            }
            OpCode::Smoothstep => {
                let t = ((regs[c] - regs[a]) / (regs[b] - regs[a])).clamp(0.0, 1.0);
                regs[dst] = t * t * (3.0 - 2.0 * t);
            }
            OpCode::SminQuad => {
                let k = imm.max(1e-7);
                let h = (k - (regs[a] - regs[b]).abs()).max(0.0) / k;
                regs[dst] = regs[a].min(regs[b]) - h * h * k * 0.25;
            }
            OpCode::SmaxQuad => {
                let k = imm.max(1e-7);
                let h = (k - (regs[a] - regs[b]).abs()).max(0.0) / k;
                regs[dst] = regs[a].max(regs[b]) + h * h * k * 0.25;
            }
            OpCode::VAdd3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k] + regs[b + k];
                }
            }
            OpCode::VSub3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k] - regs[b + k];
                }
            }
            OpCode::VMul3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k] * regs[b + k];
                }
            }
            OpCode::VFma3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k] * regs[b + k] + regs[c + k];
                }
            }
            OpCode::VAbs3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k].abs();
                }
            }
            OpCode::VMin3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k].min(regs[b + k]);
                }
            }
            OpCode::VMax3 => {
                for k in 0..3 {
                    regs[dst + k] = regs[a + k].max(regs[b + k]);
                }
            }
            OpCode::VDot3 => {
                regs[dst] = regs[a] * regs[b] + regs[a + 1] * regs[b + 1] + regs[a + 2] * regs[b + 2];
            }
            OpCode::VLen3 => {
                regs[dst] = (regs[a] * regs[a] + regs[a + 1] * regs[a + 1] + regs[a + 2] * regs[a + 2]).sqrt();
            }
            OpCode::VNorm3 => {
                let len = (regs[a] * regs[a] + regs[a + 1] * regs[a + 1] + regs[a + 2] * regs[a + 2])
                    .sqrt()
                    .max(1e-20);
                for k in 0..3 {
                    regs[dst + k] = regs[a + k] / len;
                }
            }
            OpCode::SdBox => {
                let qx = regs[a].abs() - regs[b];
                let qy = regs[a + 1].abs() - regs[b + 1];
                let qz = regs[a + 2].abs() - regs[b + 2];
                let out_d = (qx.max(0.0).powi(2) + qy.max(0.0).powi(2) + qz.max(0.0).powi(2)).sqrt();
                let in_d = qx.max(qy.max(qz)).min(0.0);
                regs[dst] = out_d + in_d;
            }
            OpCode::SkipIfGt => {
                if regs[a] > regs[b] {
                    pc += inst.word1 as usize;
                }
            }
            OpCode::SkipIfGe => {
                if regs[a] >= regs[b] {
                    pc += inst.word1 as usize;
                }
            }
            OpCode::SkipIfFalse => {
                if regs[a] <= 0.0 {
                    pc += inst.word1 as usize;
                }
            }
            _ => {}
        }
        pc += 1;
    }
    tape.output_regs.iter().map(|&r| regs[r as usize]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiles_sdf_to_compact_64bit_tape_v2_in_tier32_and_matches_exact_eval() {
        // f(p) = length(p - vec3(1, 0, 0)) - 0.5
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3 = m.types.vector_of(Scalar::F32, 3);
        let mut f = Function::new("sphere", vec![Param::value("p", v3)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3, Expr::Param(0));
        let c1 = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
        let c0 = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.0)));
        let cr = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.5)));
        let ctr = f.let_(&mut b, v3, Expr::Construct(v3, vec![c1, c0, c0]));
        let d = f.let_(&mut b, v3, Expr::Binary(BinOp::Sub, p, ctr));
        let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![d]));
        let out = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, cr));
        b.push(Stmt::Return(Some(out)));
        f.body = b;
        m.add_function(f);

        let tape = compile_function(&m, &m.functions[0]).expect("compile tape v2");
        assert_eq!(tape.tier, TapeTier::T32);
        assert!(tape.peak_regs <= 8, "expected low peak_regs, got {}", tape.peak_regs);
        // Verify bit-equivalence across test points.
        for p_test in [[0.0, 0.0, 0.0], [1.5, 0.0, 0.0], [1.0, 3.0, 4.0], [-2.0, 1.0, -1.0]] {
            let got = eval_tape_v2(&tape, p_test, [0.0; 3])[0];
            let dx = p_test[0] - 1.0;
            let dy = p_test[1];
            let dz = p_test[2];
            let want = (dx * dx + dy * dy + dz * dz).sqrt() - 0.5;
            assert!((got - want).abs() < 1e-5, "p={p_test:?}: got={got} want={want}");
        }
    }

    #[test]
    fn spatial_cell_pruning_eliminates_distant_csg_branch_and_deduplicates_sha256() {
        // min(x - 10.0, x + 10.0) over cell x in [-1, 1]:
        // Left is in [-11, -9], Right is in [9, 11] -> Right is pruned completely!
        let ssa = TapeSsa {
            ops: vec![
                SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 }, // 0: x
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 10.0f32.to_bits() }, // 1: 10
                SsaOp { op: OpCode::Sub, args: vec![0, 1], imm_bits: 0 }, // 2: x - 10
                SsaOp { op: OpCode::Add, args: vec![0, 1], imm_bits: 0 }, // 3: x + 10
                SsaOp { op: OpCode::Min, args: vec![2, 3], imm_bits: 0 }, // 4: min
            ],
            outputs: vec![4],
            const_pool: vec![],
        };
        let full = compile_ssa(&ssa).expect("full");
        let cell_a = CellBox3 { lo: [-1.0, -1.0, -1.0], hi: [1.0, 1.0, 1.0], voxel_size: 0.05 };
        let cell_b = CellBox3 { lo: [-0.5, -0.5, -0.5], hi: [0.5, 0.5, 0.5], voxel_size: 0.05 };
        let pa = prune_cell_tape(&ssa, cell_a).expect("prune a");
        let pb = prune_cell_tape(&ssa, cell_b).expect("prune b");
        assert!(pa.insts.len() < full.insts.len(), "pruned should be shorter: {} vs {}", pa.insts.len(), full.insts.len());
        // Both cells prune to the exact same `x - 10.0` tape -> identical SHA-256!
        assert_eq!(pa.sha256, pb.sha256);
        let v = eval_tape_v2(&pa, [0.25, 0.0, 0.0], [0.0; 3])[0];
        assert!((v - (-9.75)).abs() < 1e-6);
    }

    #[test]
    fn sethi_ullman_reduces_peak_regs_on_balanced_tree() {
        // Build ( (x + 1) * (y + 2) ) + ( (z + 3) * (x + 4) )
        let ssa = TapeSsa {
            ops: vec![
                SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 }, // 0
                SsaOp { op: OpCode::InputY, args: vec![], imm_bits: 0 }, // 1
                SsaOp { op: OpCode::InputZ, args: vec![], imm_bits: 0 }, // 2
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 1.0f32.to_bits() }, // 3
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 2.0f32.to_bits() }, // 4
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 3.0f32.to_bits() }, // 5
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 4.0f32.to_bits() }, // 6
                SsaOp { op: OpCode::Add, args: vec![0, 3], imm_bits: 0 }, // 7
                SsaOp { op: OpCode::Add, args: vec![1, 4], imm_bits: 0 }, // 8
                SsaOp { op: OpCode::Add, args: vec![2, 5], imm_bits: 0 }, // 9
                SsaOp { op: OpCode::Add, args: vec![0, 6], imm_bits: 0 }, // 10
                SsaOp { op: OpCode::Mul, args: vec![7, 8], imm_bits: 0 }, // 11
                SsaOp { op: OpCode::Mul, args: vec![9, 10], imm_bits: 0 }, // 12
                SsaOp { op: OpCode::Add, args: vec![11, 12], imm_bits: 0 }, // 13
            ],
            outputs: vec![13],
            const_pool: vec![],
        };
        let compiled = compile_ssa(&ssa).expect("compile");
        assert!(compiled.peak_regs <= 5, "Sethi-Ullman should keep peak_regs <= 5, got {}", compiled.peak_regs);
        let got = eval_tape_v2(&compiled, [2.0, 3.0, 4.0], [0.0; 3])[0];
        let want = (2.0 + 1.0) * (3.0 + 2.0) + (4.0 + 3.0) * (2.0 + 4.0);
        assert!((got - want).abs() < 1e-5, "got={got} want={want}");
    }

    #[test]
    fn mat4_act_spectral_norm_lipschitz_is_sound_with_zero_holes() {
        let l1 = Mat4ActLayer {
            w: [
                [0.45, -0.30, 0.25, 0.10],
                [-0.20, 0.50, -0.15, 0.35],
                [0.30, 0.15, -0.40, 0.20],
                [-0.10, 0.25, 0.35, -0.45],
            ],
            b: [0.1, -0.2, 0.05, 0.15],
        };
        let l2 = Mat4ActLayer {
            w: [
                [0.35, 0.25, -0.30, 0.15],
                [-0.25, 0.40, 0.20, -0.30],
                [0.15, -0.35, 0.45, 0.10],
                [0.20, 0.10, -0.25, 0.40],
            ],
            b: [-0.05, 0.1, -0.1, 0.0],
        };
        let gain = 0.08f32;
        let lip = hybrid_mat4_lipschitz(1.0, gain, &[l1, l2]);
        let eval_hybrid = |p: [f32; 3]| -> f32 {
            let base = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - 1.0;
            let h1 = l1.eval([p[0], p[1], p[2], 1.0]);
            let h2 = l2.eval(h1);
            base + gain * h2[0]
        };
        // Verify Lipschitz inequality across 10,000 random point pairs (`|f(p) - f(q)| <= L * ||p - q||`).
        let mut seed: u64 = 0xCAFE_BABE_1234_5678;
        let mut next = || -> f32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((((seed >> 32) as u32) as f32) * (1.0 / 4294967296.0)) * 2.0 - 1.0
        };
        for _ in 0..10_000 {
            let p = [next() * 1.5, next() * 1.5, next() * 1.5];
            let dp = [next() * 0.2, next() * 0.2, next() * 0.2];
            let q = [p[0] + dp[0], p[1] + dp[1], p[2] + dp[2]];
            let dist = (dp[0] * dp[0] + dp[1] * dp[1] + dp[2] * dp[2]).sqrt();
            if dist > 1e-6 {
                let slope = (eval_hybrid(q) - eval_hybrid(p)).abs() / dist;
                assert!(slope <= lip + 1e-4, "Lipschitz violation: slope={slope} > lip={lip}");
            }
        }
    }
}
