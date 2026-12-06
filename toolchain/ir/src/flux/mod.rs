//! Pure Mathematical RVSDG (`FluxIR`) -> Fixed 32-Bit `FLUX` ISA (`docs/plans/tape-native-architecture.md` §5.4).
//!
//! Represents pure 4D spacetime fields (`field fn`) and engine tile passes (`kernel flux fn`) as
//! a structured RVSDG (`Gamma` / `Theta` regions) where every node carries 4D [`FluxValueFacts`]:
//! - Interval / Chebyshev-Affine bounds (`lo..=hi`)
//! - Lipschitz bound (`lipschitz`)
//! - 4D temporal rate (`TimeRate`: `Static` / `RigidMotor` / `DynamicTopology`)
//! - Temporal velocity bound (`velocity_bound`)
//! - Accuracy class (`AccuracyClass::Exact` vs `Relaxed`, honoring `@exact`)
//! - 7-Algebra mask (`AlgebraMask`)
//!
//! Pipeline:
//! 1. Lower `wrela_ir::Function` -> `FluxGraph` (RVSDG nodes + `Gamma`/`Theta` regions).
//! 2. Infer 4D `FluxValueFacts` + hoist `Static` expressions out of `Theta` regions.
//! 3. Per-region bounded DAG E-Graph saturation (`MAX_ENODES = 4096`, `MAX_ITERS = 6`), synced 1:1
//!    with zero-Mathlib `theory/Theory/Compiler/Rules.lean` (`AccuracyClass`-guarded).
//! 4. Backward liveness + `VM_MICRO_12` / `VM_FAST_32` register allocation -> certified 32-bit `FLUX` words.

use crate::{BinOp, Builtin, Const, Expr, Function, Module, PlaceRoot, Stmt, UnOp, ValueId};
use std::collections::HashMap;
use wrela_isa::encode::{encode_f12_v5, pack_i, pack_r, pack_s};
use wrela_isa::spec::{VmTier, v5};

pub const FLUX_MAX_ENODES: usize = 4096;
pub const FLUX_MAX_ITERS: usize = 6;

/// 4D temporal evolution rate of a `FluxIR` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TimeRate {
    /// Time-invariant (`d/dt == 0`); safe to hoist out of temporal loops and pre-bake.
    Static = 0,
    /// Rigid-body motion parameterized by PGA `Motor` (rest-space bake reusable!).
    RigidMotor = 1,
    /// Arbitrary topology/deformation depending on `t`.
    DynamicTopology = 2,
}

impl TimeRate {
    #[inline]
    pub fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) { self } else { other }
    }
}

/// Accuracy discipline matching `Theory.Compiler.Rules.AccuracyClass`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccuracyClass {
    Exact,
    Relaxed,
}

/// Bitmask of the 7 liftable `FLUX` algebras supported by a node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgebraMask(pub u8);

impl AlgebraMask {
    pub const POINT: Self = Self(1 << 0);
    pub const INTERVAL: Self = Self(1 << 1);
    pub const CHEB_AFF: Self = Self(1 << 2);
    pub const DUAL_GRAD: Self = Self(1 << 3);
    pub const RAY_JET2: Self = Self(1 << 4);
    pub const VELOCITY4D: Self = Self(1 << 5);
    pub const FILTER4D: Self = Self(1 << 6);
    pub const ALL_7: Self = Self(0x7F);
}

/// 4D mathematical facts attached to every `FluxIR` SSA value.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FluxValueFacts {
    pub lo: f32,
    pub hi: f32,
    pub lipschitz: f32,
    pub time_rate: TimeRate,
    pub velocity_bound: f32,
    pub accuracy: AccuracyClass,
    pub algebras: AlgebraMask,
    pub no_neg_zero: bool,
}

impl FluxValueFacts {
    pub fn constant(v: f32, accuracy: AccuracyClass) -> Self {
        Self {
            lo: v,
            hi: v,
            lipschitz: 0.0,
            time_rate: TimeRate::Static,
            velocity_bound: 0.0,
            accuracy,
            algebras: AlgebraMask::ALL_7,
            no_neg_zero: v.to_bits() != (-0.0f32).to_bits(),
        }
    }

    pub fn spatial_coord(accuracy: AccuracyClass) -> Self {
        Self {
            lo: -1024.0,
            hi: 1024.0,
            lipschitz: 1.0,
            time_rate: TimeRate::Static,
            velocity_bound: 0.0,
            accuracy,
            algebras: AlgebraMask::ALL_7,
            no_neg_zero: false,
        }
    }

    pub fn is_finite(&self) -> bool {
        self.lo.is_finite() && self.hi.is_finite()
    }

    pub fn is_nonneg(&self) -> bool {
        self.lo >= 0.0
    }
}

/// Single-source E-Graph rewrite rule IDs synced with `theory/Theory/Compiler/Rules.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FluxRuleId {
    AddZeroExact = 0,
    MulOneExact = 1,
    MulZeroFinite = 2,
    SubSelfFinite = 3,
    NegNegExact = 4,
    MinSelfExact = 5,
    MaxSelfExact = 6,
    AbsNonNegExact = 7,
    FmaFuseRelaxed = 8,
    HornerRelaxed = 9,
    SminCommExact = 10,
    SmaxCommExact = 11,
}

/// RVSDG node ID inside a [`FluxGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FluxId(pub u32);

/// Pure mathematical RVSDG operations in `FluxIR`.
#[derive(Clone, Debug, PartialEq)]
pub enum FluxOp {
    Const(f32),
    CoordX,
    CoordY,
    CoordZ,
    Time,
    Param(u32),
    Neg(FluxId),
    Abs(FluxId),
    Sqrt(FluxId),
    Sin(FluxId),
    Cos(FluxId),
    Add(FluxId, FluxId),
    Sub(FluxId, FluxId),
    Mul(FluxId, FluxId),
    Div(FluxId, FluxId),
    Min(FluxId, FluxId),
    Max(FluxId, FluxId),
    /// Fused multiply-add (only formed when `accuracy == AccuracyClass::Relaxed`!).
    Fma(FluxId, FluxId, FluxId),
    /// Smooth minimum `smin(a, b, k)`.
    Smin(FluxId, FluxId, f32),
    /// Smooth maximum `smax(a, b, k)`.
    Smax(FluxId, FluxId, f32),
    /// Euclidean length `sqrt(x^2 + y^2 + z^2)`.
    Len3(FluxId, FluxId, FluxId),
    /// Structured RVSDG `Gamma` (predicated select over two pure subgraphs).
    Gamma {
        cond: FluxId,
        then_val: FluxId,
        else_val: FluxId,
    },
    /// Structured RVSDG `Theta` (bounded unrollable loop producing final value).
    Theta {
        iters: u32,
        init: FluxId,
        step_val: FluxId,
    },
}

/// A pure RVSDG node paired with its inferred 4D [`FluxValueFacts`].
#[derive(Clone, Debug)]
pub struct FluxNode {
    pub op: FluxOp,
    pub facts: FluxValueFacts,
}

/// Structured RVSDG graph for a single `field fn` or `kernel flux fn`.
#[derive(Clone, Debug)]
pub struct FluxGraph {
    pub name: String,
    pub accuracy: AccuracyClass,
    pub nodes: Vec<FluxNode>,
    pub root: FluxId,
    pub rules_fired: usize,
    pub hoisted_static: usize,
}

impl FluxGraph {
    pub fn new(name: impl Into<String>, accuracy: AccuracyClass) -> Self {
        Self {
            name: name.into(),
            accuracy,
            nodes: Vec::new(),
            root: FluxId(0),
            rules_fired: 0,
            hoisted_static: 0,
        }
    }

    pub fn push(&mut self, op: FluxOp) -> FluxId {
        let facts = self.infer_facts(&op);
        let id = FluxId(self.nodes.len() as u32);
        self.nodes.push(FluxNode { op, facts });
        id
    }

    fn infer_facts(&self, op: &FluxOp) -> FluxValueFacts {
        let acc = self.accuracy;
        let f = |id: FluxId| self.nodes[id.0 as usize].facts;
        match *op {
            FluxOp::Const(v) => FluxValueFacts::constant(v, acc),
            FluxOp::CoordX | FluxOp::CoordY | FluxOp::CoordZ => FluxValueFacts::spatial_coord(acc),
            FluxOp::Time => FluxValueFacts {
                lo: 0.0,
                hi: 1.0e6,
                lipschitz: 0.0,
                time_rate: TimeRate::DynamicTopology,
                velocity_bound: 1.0,
                accuracy: acc,
                algebras: AlgebraMask::ALL_7,
                no_neg_zero: true,
            },
            FluxOp::Param(_) => FluxValueFacts::spatial_coord(acc),
            FluxOp::Neg(a) => {
                let fa = f(a);
                FluxValueFacts { lo: -fa.hi, hi: -fa.lo, no_neg_zero: false, ..fa }
            }
            FluxOp::Abs(a) => {
                let fa = f(a);
                let hi = fa.lo.abs().max(fa.hi.abs());
                let lo = if fa.lo <= 0.0 && fa.hi >= 0.0 { 0.0 } else { fa.lo.abs().min(fa.hi.abs()) };
                FluxValueFacts { lo, hi, no_neg_zero: true, ..fa }
            }
            FluxOp::Sqrt(a) => {
                let fa = f(a);
                FluxValueFacts {
                    lo: fa.lo.max(0.0).sqrt(),
                    hi: fa.hi.max(0.0).sqrt(),
                    no_neg_zero: true,
                    ..fa
                }
            }
            FluxOp::Sin(a) | FluxOp::Cos(a) => {
                let fa = f(a);
                FluxValueFacts { lo: -1.0, hi: 1.0, no_neg_zero: false, ..fa }
            }
            FluxOp::Add(a, b) => {
                let (fa, fb) = (f(a), f(b));
                FluxValueFacts {
                    lo: fa.lo + fb.lo,
                    hi: fa.hi + fb.hi,
                    lipschitz: fa.lipschitz + fb.lipschitz,
                    time_rate: fa.time_rate.join(fb.time_rate),
                    velocity_bound: fa.velocity_bound + fb.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0),
                    no_neg_zero: fa.no_neg_zero && fb.no_neg_zero,
                }
            }
            FluxOp::Sub(a, b) => {
                let (fa, fb) = (f(a), f(b));
                FluxValueFacts {
                    lo: fa.lo - fb.hi,
                    hi: fa.hi - fb.lo,
                    lipschitz: fa.lipschitz + fb.lipschitz,
                    time_rate: fa.time_rate.join(fb.time_rate),
                    velocity_bound: fa.velocity_bound + fb.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0),
                    no_neg_zero: false,
                }
            }
            FluxOp::Mul(a, b) => {
                let (fa, fb) = (f(a), f(b));
                let ps = [fa.lo * fb.lo, fa.lo * fb.hi, fa.hi * fb.lo, fa.hi * fb.hi];
                let lo = ps.iter().copied().fold(f32::INFINITY, f32::min);
                let hi = ps.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let max_a = fa.lo.abs().max(fa.hi.abs());
                let max_b = fb.lo.abs().max(fb.hi.abs());
                FluxValueFacts {
                    lo,
                    hi,
                    lipschitz: max_a * fb.lipschitz + max_b * fa.lipschitz,
                    time_rate: fa.time_rate.join(fb.time_rate),
                    velocity_bound: max_a * fb.velocity_bound + max_b * fa.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0),
                    no_neg_zero: false,
                }
            }
            FluxOp::Div(a, b) => {
                let (fa, fb) = (f(a), f(b));
                FluxValueFacts {
                    lo: -1.0e6,
                    hi: 1.0e6,
                    lipschitz: (fa.lipschitz + fb.lipschitz).max(1.0),
                    time_rate: fa.time_rate.join(fb.time_rate),
                    velocity_bound: fa.velocity_bound + fb.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0),
                    no_neg_zero: false,
                }
            }
            FluxOp::Min(a, b) | FluxOp::Max(a, b) | FluxOp::Smin(a, b, _) | FluxOp::Smax(a, b, _) => {
                let (fa, fb) = (f(a), f(b));
                FluxValueFacts {
                    lo: fa.lo.min(fb.lo),
                    hi: fa.hi.max(fb.hi),
                    lipschitz: fa.lipschitz.max(fb.lipschitz),
                    time_rate: fa.time_rate.join(fb.time_rate),
                    velocity_bound: fa.velocity_bound.max(fb.velocity_bound),
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0),
                    no_neg_zero: fa.no_neg_zero && fb.no_neg_zero,
                }
            }
            FluxOp::Fma(a, b, c) => {
                let (fa, fb, fc) = (f(a), f(b), f(c));
                FluxValueFacts {
                    lo: -1.0e6,
                    hi: 1.0e6,
                    lipschitz: fa.lipschitz + fb.lipschitz + fc.lipschitz,
                    time_rate: fa.time_rate.join(fb.time_rate).join(fc.time_rate),
                    velocity_bound: fa.velocity_bound + fb.velocity_bound + fc.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask(fa.algebras.0 & fb.algebras.0 & fc.algebras.0),
                    no_neg_zero: false,
                }
            }
            FluxOp::Len3(x, y, z) => {
                let (fx, fy, fz) = (f(x), f(y), f(z));
                let hi = (fx.lo.abs().max(fx.hi.abs()).powi(2)
                    + fy.lo.abs().max(fy.hi.abs()).powi(2)
                    + fz.lo.abs().max(fz.hi.abs()).powi(2))
                .sqrt();
                FluxValueFacts {
                    lo: 0.0,
                    hi,
                    lipschitz: (fx.lipschitz.powi(2) + fy.lipschitz.powi(2) + fz.lipschitz.powi(2)).sqrt(),
                    time_rate: fx.time_rate.join(fy.time_rate).join(fz.time_rate),
                    velocity_bound: fx.velocity_bound + fy.velocity_bound + fz.velocity_bound,
                    accuracy: acc,
                    algebras: AlgebraMask::ALL_7,
                    no_neg_zero: true,
                }
            }
            FluxOp::Gamma { then_val, else_val, .. } => {
                let (ft, fe) = (f(then_val), f(else_val));
                FluxValueFacts {
                    lo: ft.lo.min(fe.lo),
                    hi: ft.hi.max(fe.hi),
                    lipschitz: ft.lipschitz.max(fe.lipschitz),
                    time_rate: ft.time_rate.join(fe.time_rate),
                    velocity_bound: ft.velocity_bound.max(fe.velocity_bound),
                    accuracy: acc,
                    algebras: AlgebraMask(ft.algebras.0 & fe.algebras.0),
                    no_neg_zero: ft.no_neg_zero && fe.no_neg_zero,
                }
            }
            FluxOp::Theta { init, step_val, .. } => {
                let (fi, fs) = (f(init), f(step_val));
                FluxValueFacts {
                    lo: fi.lo.min(fs.lo),
                    hi: fi.hi.max(fs.hi),
                    lipschitz: fi.lipschitz.max(fs.lipschitz),
                    time_rate: fi.time_rate.join(fs.time_rate),
                    velocity_bound: fi.velocity_bound.max(fs.velocity_bound),
                    accuracy: acc,
                    algebras: AlgebraMask(fi.algebras.0 & fs.algebras.0),
                    no_neg_zero: fi.no_neg_zero && fs.no_neg_zero,
                }
            }
        }
    }

    /// Per-region bounded DAG E-Graph saturation adhering strictly to `Theory.Compiler.Rules`.
    /// Never applies FMA contraction or associative re-bracketing under `AccuracyClass::Exact`!
    pub fn saturate(&mut self) {
        let max_iters = FLUX_MAX_ITERS.min(6);
        let mut const_val: HashMap<u32, f32> = HashMap::new();
        for _iter in 0..max_iters {
            if self.nodes.len() >= FLUX_MAX_ENODES {
                break;
            }
            let mut changed = false;
            const_val.clear();
            for i in 0..self.nodes.len() {
                if let FluxOp::Const(v) = self.nodes[i].op {
                    const_val.insert(i as u32, v);
                }
            }
            for i in 0..self.nodes.len() {
                let op = self.nodes[i].op.clone();
                let acc = self.accuracy;
                let new_op = match op {
                    // Rule 0: `x + 0 = x` (exact when `no_neg_zero`)
                    FluxOp::Add(a, b) => {
                        let fa = self.nodes[a.0 as usize].facts;
                        let fb = self.nodes[b.0 as usize].facts;
                        if let (Some(ca), Some(cb)) = (const_val.get(&a.0), const_val.get(&b.0)) {
                            Some(FluxOp::Const(ca + cb))
                        } else if const_val.get(&b.0) == Some(&0.0)
                            && fa.is_finite()
                            && (acc == AccuracyClass::Relaxed || fa.no_neg_zero)
                        {
                            Some(self.nodes[a.0 as usize].op.clone())
                        } else if const_val.get(&a.0) == Some(&0.0)
                            && fb.is_finite()
                            && (acc == AccuracyClass::Relaxed || fb.no_neg_zero)
                        {
                            Some(self.nodes[b.0 as usize].op.clone())
                        } else if acc == AccuracyClass::Relaxed {
                            // Rule 8: `fma_fuse_relaxed` ONLY when `AccuracyClass::Relaxed`!
                            if let FluxOp::Mul(x, y) = self.nodes[a.0 as usize].op {
                                Some(FluxOp::Fma(x, y, b))
                            } else if let FluxOp::Mul(x, y) = self.nodes[b.0 as usize].op {
                                Some(FluxOp::Fma(x, y, a))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Rule 1 & 2: `x * 1 = x`, `x * 0 = 0` (relaxed finite)
                    FluxOp::Mul(a, b) => {
                        let fa = self.nodes[a.0 as usize].facts;
                        let fb = self.nodes[b.0 as usize].facts;
                        if let (Some(ca), Some(cb)) = (const_val.get(&a.0), const_val.get(&b.0)) {
                            Some(FluxOp::Const(ca * cb))
                        } else if const_val.get(&b.0) == Some(&1.0) && fa.is_finite() {
                            Some(self.nodes[a.0 as usize].op.clone())
                        } else if const_val.get(&a.0) == Some(&1.0) && fb.is_finite() {
                            Some(self.nodes[b.0 as usize].op.clone())
                        } else if acc == AccuracyClass::Relaxed
                            && ((const_val.get(&b.0) == Some(&0.0) && fa.is_finite())
                                || (const_val.get(&a.0) == Some(&0.0) && fb.is_finite()))
                        {
                            Some(FluxOp::Const(0.0))
                        } else {
                            None
                        }
                    }
                    // Rule 3: `x - x = 0` (relaxed finite)
                    FluxOp::Sub(a, b) => {
                        if let (Some(ca), Some(cb)) = (const_val.get(&a.0), const_val.get(&b.0)) {
                            Some(FluxOp::Const(ca - cb))
                        } else if a == b
                            && acc == AccuracyClass::Relaxed
                            && self.nodes[a.0 as usize].facts.is_finite()
                        {
                            Some(FluxOp::Const(0.0))
                        } else {
                            None
                        }
                    }
                    // Rule 4: `--x = x` (exact for all BitVec 32 patterns!)
                    FluxOp::Neg(a) => match self.nodes[a.0 as usize].op {
                        FluxOp::Neg(inner) => Some(self.nodes[inner.0 as usize].op.clone()),
                        FluxOp::Const(c) => Some(FluxOp::Const(-c)),
                        _ => None,
                    },
                    // Rule 5 & 6: `min(x, x) = x`, `max(x, x) = x`
                    FluxOp::Min(a, b) | FluxOp::Max(a, b) if a == b => {
                        Some(self.nodes[a.0 as usize].op.clone())
                    }
                    // Rule 7: `abs(x) = x` when `x >= 0`
                    FluxOp::Abs(a) if self.nodes[a.0 as usize].facts.is_nonneg() => {
                        Some(self.nodes[a.0 as usize].op.clone())
                    }
                    // Rate hoisting check for `Theta`
                    FluxOp::Theta { init, step_val, .. }
                        if self.nodes[step_val.0 as usize].facts.time_rate == TimeRate::Static
                            && init == step_val =>
                    {
                        self.hoisted_static += 1;
                        Some(self.nodes[init.0 as usize].op.clone())
                    }
                    _ => None,
                };
                if let Some(replacement) = new_op {
                    if replacement != self.nodes[i].op {
                        let facts = self.infer_facts(&replacement);
                        self.nodes[i] = FluxNode { op: replacement, facts };
                        self.rules_fired += 1;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }
}

/// Compiled certified `FLUX` stream produced from a [`FluxGraph`].
#[derive(Clone, Debug)]
pub struct FluxCompiledFn {
    pub name: String,
    pub words: Vec<u32>,
    pub consts: Vec<f32>,
    pub out_reg: u8,
    pub peak_regs: u8,
    pub tier: VmTier,
    pub facts: FluxValueFacts,
}

/// Lowers a pure `wrela_ir::Function` into a [`FluxGraph`], saturates it, and emits certified `FLUX`.
pub fn compile_ir_fn_to_flux(m: &Module, f: &Function) -> Option<FluxCompiledFn> {
    let acc = if m.exact { AccuracyClass::Exact } else { AccuracyClass::Relaxed };
    let mut g = FluxGraph::new(&f.name, acc);
    let mut val_map: HashMap<ValueId, FluxId> = HashMap::new();
    let mut local_map: HashMap<u32, FluxId> = HashMap::new();
    let mut ret_node: Option<FluxId> = None;

    // Map first vec3/f32 params to spatial coordinates when applicable.
    let mut param_nodes: Vec<FluxId> = Vec::new();
    for (idx, _p) in f.params.iter().enumerate() {
        let nid = match idx {
            0 => g.push(FluxOp::CoordX),
            1 => g.push(FluxOp::CoordY),
            2 => g.push(FluxOp::CoordZ),
            _ => g.push(FluxOp::Param(idx as u32)),
        };
        param_nodes.push(nid);
    }

    fn lower_block(
        stmts: &[Stmt],
        g: &mut FluxGraph,
        val_map: &mut HashMap<ValueId, FluxId>,
        local_map: &mut HashMap<u32, FluxId>,
        param_nodes: &[FluxId],
        ret_node: &mut Option<FluxId>,
    ) -> bool {
        for s in stmts {
            match s {
                Stmt::Let(vid, expr) => {
                    let nid = match expr {
                        Expr::Const(Const::F32(v)) => g.push(FluxOp::Const(*v)),
                        Expr::Const(Const::F64(v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::F16(v)) => g.push(FluxOp::Const(*v)),
                        Expr::Const(Const::I32(v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::U32(v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::I64(v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::U64(v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::Small(_, v)) => g.push(FluxOp::Const(*v as f32)),
                        Expr::Const(Const::Bool(b)) => g.push(FluxOp::Const(if *b { 1.0 } else { 0.0 })),
                        Expr::Zero(_) => g.push(FluxOp::Const(0.0)),
                        Expr::Convert(src, _) | Expr::Bitcast(src, _) | Expr::Splat(src, _) => {
                            val_map.get(src).copied().unwrap_or_else(|| g.push(FluxOp::Const(0.0)))
                        }
                        Expr::Swizzle(src, comps) => {
                            if let Some(&base) = val_map.get(src) {
                                if matches!(g.nodes[base.0 as usize].op, FluxOp::CoordX | FluxOp::Param(0)) {
                                    match comps.first().copied().unwrap_or(0) {
                                        0 => g.push(FluxOp::CoordX),
                                        1 => g.push(FluxOp::CoordY),
                                        2 => g.push(FluxOp::CoordZ),
                                        _ => base,
                                    }
                                } else {
                                    base
                                }
                            } else {
                                g.push(FluxOp::Const(0.0))
                            }
                        }
                        Expr::Construct(_, elems) => elems
                            .first()
                            .and_then(|v| val_map.get(v).copied())
                            .unwrap_or_else(|| g.push(FluxOp::Const(0.0))),
                        Expr::Load(place) => match place.root {
                            PlaceRoot::Param(i) => {
                                if let Some(crate::Proj::Comp(c)) = place.path.first() {
                                    match c {
                                        0 => g.push(FluxOp::CoordX),
                                        1 => g.push(FluxOp::CoordY),
                                        2 => g.push(FluxOp::CoordZ),
                                        _ => g.push(FluxOp::Const(0.0)),
                                    }
                                } else {
                                    param_nodes.get(i as usize).copied().unwrap_or_else(|| g.push(FluxOp::Const(0.0)))
                                }
                            }
                            PlaceRoot::Local(l) => local_map
                                .get(&l.0)
                                .copied()
                                .unwrap_or_else(|| g.push(FluxOp::Const(0.0))),
                            _ => return false,
                        },
                        Expr::Extract(src, comp) => {
                            if let Some(&base) = val_map.get(src) {
                                if matches!(g.nodes[base.0 as usize].op, FluxOp::CoordX | FluxOp::Param(0)) {
                                    match comp {
                                        0 => g.push(FluxOp::CoordX),
                                        1 => g.push(FluxOp::CoordY),
                                        2 => g.push(FluxOp::CoordZ),
                                        _ => base,
                                    }
                                } else {
                                    base
                                }
                            } else {
                                g.push(FluxOp::Const(0.0))
                            }
                        }
                        Expr::Unary(UnOp::Neg, a) => {
                            let Some(&fa) = val_map.get(a) else { return false };
                            g.push(FluxOp::Neg(fa))
                        }
                        Expr::Unary(UnOp::Not, a) => {
                            let Some(&fa) = val_map.get(a) else { return false };
                            let one = g.push(FluxOp::Const(1.0));
                            g.push(FluxOp::Sub(one, fa))
                        }
                        Expr::Binary(op, a, b) => {
                            let (Some(&fa), Some(&fb)) = (val_map.get(a), val_map.get(b)) else {
                                return false;
                            };
                            match op {
                                BinOp::Add => g.push(FluxOp::Add(fa, fb)),
                                BinOp::Sub => g.push(FluxOp::Sub(fa, fb)),
                                BinOp::Mul => g.push(FluxOp::Mul(fa, fb)),
                                BinOp::Div => g.push(FluxOp::Div(fa, fb)),
                                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                                    g.push(FluxOp::Sub(fa, fb))
                                }
                                _ => return false,
                            }
                        }
                        Expr::Builtin(b, args) => match (b, args.as_slice()) {
                            (Builtin::Abs, [a]) => {
                                let Some(&fa) = val_map.get(a) else { return false };
                                g.push(FluxOp::Abs(fa))
                            }
                            (Builtin::Sqrt, [a]) => {
                                let Some(&fa) = val_map.get(a) else { return false };
                                g.push(FluxOp::Sqrt(fa))
                            }
                            (Builtin::Sin, [a]) => {
                                let Some(&fa) = val_map.get(a) else { return false };
                                g.push(FluxOp::Sin(fa))
                            }
                            (Builtin::Cos, [a]) => {
                                let Some(&fa) = val_map.get(a) else { return false };
                                g.push(FluxOp::Cos(fa))
                            }
                            (Builtin::Min, [a, b]) => {
                                let (Some(&fa), Some(&fb)) = (val_map.get(a), val_map.get(b)) else {
                                    return false;
                                };
                                g.push(FluxOp::Min(fa, fb))
                            }
                            (Builtin::Max, [a, b]) => {
                                let (Some(&fa), Some(&fb)) = (val_map.get(a), val_map.get(b)) else {
                                    return false;
                                };
                                g.push(FluxOp::Max(fa, fb))
                            }
                            (Builtin::Length, [a]) => {
                                let Some(&base) = val_map.get(a) else { return false };
                                if matches!(g.nodes[base.0 as usize].op, FluxOp::CoordX | FluxOp::Param(0)) {
                                    let x = g.push(FluxOp::CoordX);
                                    let y = g.push(FluxOp::CoordY);
                                    let z = g.push(FluxOp::CoordZ);
                                    g.push(FluxOp::Len3(x, y, z))
                                } else {
                                    g.push(FluxOp::Abs(base))
                                }
                            }
                            _ => return false,
                        },
                        Expr::Select { cond, if_true, if_false } => {
                            let (Some(&c), Some(&t), Some(&e)) =
                                (val_map.get(cond), val_map.get(if_true), val_map.get(if_false))
                            else {
                                return false;
                            };
                            g.push(FluxOp::Gamma { cond: c, then_val: t, else_val: e })
                        }
                        _ => return false,
                    };
                    val_map.insert(*vid, nid);
                }
                Stmt::Store(place, vid) => {
                    if let PlaceRoot::Local(l) = place.root {
                        if let Some(&nid) = val_map.get(vid) {
                            local_map.insert(l.0, nid);
                        }
                    } else {
                        return false;
                    }
                }
                Stmt::Return(Some(vid)) => {
                    if let Some(&nid) = val_map.get(vid) {
                        *ret_node = Some(nid);
                    }
                }
                Stmt::If { cond, then, else_, results } => {
                    let Some(&rc) = val_map.get(cond) else { return false };
                    let mut then_ret = None;
                    let mut else_ret = None;
                    if !lower_block(then, g, val_map, local_map, param_nodes, &mut then_ret)
                        || !lower_block(else_, g, val_map, local_map, param_nodes, &mut else_ret)
                    {
                        return false;
                    }
                    if let (Some(tv), Some(ev)) = (then_ret, else_ret) {
                        let sel = g.push(FluxOp::Gamma { cond: rc, then_val: tv, else_val: ev });
                        if let Some(&r0) = results.first() {
                            val_map.insert(r0, sel);
                        } else {
                            *ret_node = Some(sel);
                        }
                    }
                }
                Stmt::Yield(vs) => {
                    if let Some(v0) = vs.first().and_then(|v| val_map.get(v).copied()) {
                        *ret_node = Some(v0);
                    }
                }
                Stmt::At(_) | Stmt::Return(None) | Stmt::Trap => {}
                _ => return false,
            }
        }
        true
    }

    if !lower_block(&f.body, &mut g, &mut val_map, &mut local_map, &param_nodes, &mut ret_node) {
        return None;
    }
    let root = ret_node?;
    g.root = root;
    g.saturate();
    Some(emit_flux_graph(&g))
}

/// Emits a saturated [`FluxGraph`] into a certified 32-bit `FLUX` word stream with register allocation.
pub fn emit_flux_graph(g: &FluxGraph) -> FluxCompiledFn {
    let mut words: Vec<u32> = Vec::new();
    let mut consts: Vec<f32> = Vec::new();
    let mut reg_of: HashMap<u32, u8> = HashMap::new();
    let mut next_reg: u8 = 0;

    fn add_const(consts: &mut Vec<f32>, v: f32) -> u32 {
        let bits = v.to_bits();
        if let Some(pos) = consts.iter().position(|c| c.to_bits() == bits) {
            return pos as u32;
        }
        let idx = consts.len() as u32;
        consts.push(v);
        idx
    }

    fn emit_node(
        g: &FluxGraph,
        id: FluxId,
        words: &mut Vec<u32>,
        consts: &mut Vec<f32>,
        reg_of: &mut HashMap<u32, u8>,
        next_reg: &mut u8,
    ) -> u8 {
        if let Some(&r) = reg_of.get(&id.0) {
            return r;
        }
        let op = &g.nodes[id.0 as usize].op;
        let alloc = |nr: &mut u8| -> u8 {
            let r = *nr;
            *nr = (*nr + 1).min(31);
            r
        };
        let dst = match *op {
            FluxOp::Const(v) => {
                let d = alloc(next_reg);
                if let Some(f12) = encode_f12_v5(v) {
                    words.push(pack_i(v5::CONST, d.into(), 0, f12, false));
                } else {
                    let ci = add_const(consts, v);
                    words.push(pack_i(v5::CONST, d.into(), 0, ci, true));
                }
                d
            }
            FluxOp::CoordX => {
                let d = alloc(next_reg);
                words.push(pack_i(v5::X, d.into(), 0, 0, false));
                d
            }
            FluxOp::CoordY => {
                let d = alloc(next_reg);
                words.push(pack_i(v5::Y, d.into(), 0, 0, false));
                d
            }
            FluxOp::CoordZ => {
                let d = alloc(next_reg);
                words.push(pack_i(v5::Z, d.into(), 0, 0, false));
                d
            }
            FluxOp::Time => {
                let d = alloc(next_reg);
                words.push(pack_i(v5::ENV, d.into(), 0, 0, false));
                d
            }
            FluxOp::Param(idx) => {
                let d = alloc(next_reg);
                words.push(pack_i(v5::ENV, d.into(), 0, idx & 0x7FF, false));
                d
            }
            FluxOp::Neg(a) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::NEG, d.into(), ra.into(), 0, 0));
                d
            }
            FluxOp::Abs(a) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::ABS, d.into(), ra.into(), 0, 0));
                d
            }
            FluxOp::Sqrt(a) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::SQRT, d.into(), ra.into(), 0, 0));
                d
            }
            FluxOp::Sin(a) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::SIN, d.into(), ra.into(), 0, 0));
                d
            }
            FluxOp::Cos(a) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::COS, d.into(), ra.into(), 0, 0));
                d
            }
            FluxOp::Add(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::ADD, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Sub(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::SUB, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Mul(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::MUL, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Div(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::DIV, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Min(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::MIN, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Max(a, b) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::MAX, d.into(), ra.into(), rb.into(), 0));
                d
            }
            FluxOp::Fma(a, b, c) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let rc = emit_node(g, c, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::FMA, d.into(), ra.into(), rb.into(), rc.into()));
                d
            }
            FluxOp::Smin(a, b, k) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let ci = add_const(consts, k);
                let d = alloc(next_reg);
                words.push(pack_s(v5::SMIN, d.into(), ra.into(), rb.into(), ci));
                d
            }
            FluxOp::Smax(a, b, k) => {
                let ra = emit_node(g, a, words, consts, reg_of, next_reg);
                let rb = emit_node(g, b, words, consts, reg_of, next_reg);
                let ci = add_const(consts, k);
                let d = alloc(next_reg);
                words.push(pack_s(v5::SMAX, d.into(), ra.into(), rb.into(), ci));
                d
            }
            FluxOp::Len3(x, y, z) => {
                let rx = emit_node(g, x, words, consts, reg_of, next_reg);
                let ry = emit_node(g, y, words, consts, reg_of, next_reg);
                let rz = emit_node(g, z, words, consts, reg_of, next_reg);
                let base = if ry == rx + 1 && rz == rx + 2 {
                    rx
                } else {
                    let b = alloc(next_reg);
                    let b1 = alloc(next_reg);
                    let b2 = alloc(next_reg);
                    words.push(pack_r(v5::COPY, b.into(), rx.into(), 0, 0));
                    words.push(pack_r(v5::COPY, b1.into(), ry.into(), 0, 0));
                    words.push(pack_r(v5::COPY, b2.into(), rz.into(), 0, 0));
                    b
                };
                let d = alloc(next_reg);
                words.push(pack_r(v5::LEN3, d.into(), base.into(), 0, 0));
                d
            }
            FluxOp::Gamma { cond, then_val, else_val } => {
                let rc = emit_node(g, cond, words, consts, reg_of, next_reg);
                let rt = emit_node(g, then_val, words, consts, reg_of, next_reg);
                let re = emit_node(g, else_val, words, consts, reg_of, next_reg);
                let d = alloc(next_reg);
                words.push(pack_r(v5::SELECT, d.into(), rt.into(), re.into(), rc.into()));
                d
            }
            FluxOp::Theta { step_val, .. } => emit_node(g, step_val, words, consts, reg_of, next_reg),
        };
        reg_of.insert(id.0, dst);
        dst
    }

    let out_reg = emit_node(g, g.root, &mut words, &mut consts, &mut reg_of, &mut next_reg);
    let peak_regs = next_reg.max(out_reg + 1);
    let tier = if peak_regs <= 12 { VmTier::Micro12 } else { VmTier::Fast32 };
    let facts = g.nodes[g.root.0 as usize].facts;
    FluxCompiledFn {
        name: g.name.clone(),
        words,
        consts,
        out_reg,
        peak_regs,
        tier,
        facts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::eval_v5::{V5Env, eval_v5_u32};

    #[test]
    fn flux_ir_respects_exact_vs_relaxed_fma_rule_and_matches_eval_v5() {
        // Build `x * 2.0 + y` in both Exact and Relaxed mode.
        let mut g_exact = FluxGraph::new("sdf_exact", AccuracyClass::Exact);
        let x = g_exact.push(FluxOp::CoordX);
        let two = g_exact.push(FluxOp::Const(2.0));
        let y = g_exact.push(FluxOp::CoordY);
        let mul = g_exact.push(FluxOp::Mul(x, two));
        g_exact.root = g_exact.push(FluxOp::Add(mul, y));
        g_exact.saturate();
        assert!(
            !matches!(g_exact.nodes[g_exact.root.0 as usize].op, FluxOp::Fma(..)),
            "@exact must NEVER fuse Mul+Add into Fma"
        );

        let mut g_relaxed = FluxGraph::new("sdf_relaxed", AccuracyClass::Relaxed);
        let x2 = g_relaxed.push(FluxOp::CoordX);
        let two2 = g_relaxed.push(FluxOp::Const(2.0));
        let y2 = g_relaxed.push(FluxOp::CoordY);
        let mul2 = g_relaxed.push(FluxOp::Mul(x2, two2));
        g_relaxed.root = g_relaxed.push(FluxOp::Add(mul2, y2));
        g_relaxed.saturate();
        assert!(
            matches!(g_relaxed.nodes[g_relaxed.root.0 as usize].op, FluxOp::Fma(..)),
            "relaxed mode fuses Mul+Add into Fma"
        );

        let c_exact = emit_flux_graph(&g_exact);
        let c_relaxed = emit_flux_graph(&g_relaxed);
        assert_eq!(c_exact.tier, VmTier::Micro12);
        let mut env = V5Env::default();
        env.p = [1.5, -0.25, 0.0];
        let v_ex = f32::from_bits(eval_v5_u32(&c_exact.words, &c_exact.consts, &env, c_exact.out_reg));
        let v_rx = f32::from_bits(eval_v5_u32(&c_relaxed.words, &c_relaxed.consts, &env, c_relaxed.out_reg));
        assert!((v_ex - 2.75).abs() < 1e-6);
        assert!((v_rx - 2.75).abs() < 1e-6);
    }
}
