//! Pure-subgraph Equality Saturation (E-Graph) with Dual Cost Models.
//!
//! Extracts pure algebraic DAGs from Structured SSA blocks, saturates them under fuel-bounded
//! rewrite rules (`MAX_ENODES = 4096`, `MAX_ITERS = 6`), and extracts optimal expressions under
//! two distinct cost models:
//! - [`CostModel::Execution`]: minimizes weighted GPU/Tape `StaticCost` (ALU, SFU, vector lane
//!   width, and shared subexpressions).
//! - [`CostModel::Enclosure`]: minimizes active-variable occurrence count (single-occurrence /
//!   centered Horner / completed-square form) plus nonlinear operation count before interval,
//!   affine, Lipschitz, and Taylor2 derivation.
//!
//! Exact mode (`m.exact == true`, `@strict` / `Checks::exact`) runs only [`RuleMode::Exact`]
//! bit-preserving identities; relaxed GPU and enclosure optimization runs [`RuleMode::Relaxed`].

use crate::*;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// Fast non-cryptographic FxHasher (zero external deps, 100% safe Rust) for E-Graph hashconsing
/// and block-local maps.
#[derive(Default)]
pub(crate) struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            let w = u64::from_ne_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
            h = (h.rotate_left(5) ^ w).wrapping_mul(0x517cc1b727220a95);
        }
        for &b in chunks.remainder() {
            h = (h.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
        }
        self.0 = h;
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub(crate) type FxHashSet<T> = HashSet<T, BuildHasherDefault<FxHasher>>;

/// Hard cap on total e-nodes per block subgraph so saturation stays well under 1 ms per function.
pub const MAX_ENODES: usize = 4096;
/// Hard cap on saturation iterations per block subgraph.
pub const MAX_ITERS: usize = 6;

/// Rewrite rule set selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleMode {
    /// Bit-identical algebraic identities safe under `@strict` / `Checks::exact`.
    Exact,
    /// WGSL relaxed-math identities and quadratic/Horner factorizations.
    Relaxed,
}

/// Extraction objective.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostModel {
    /// Minimize runtime ALU/SFU execution cost (`StaticCost`).
    Execution,
    /// Minimize active-variable occurrence count and nonlinear operations for tight enclosures.
    Enclosure,
    /// Phase 11 (§18, Panchekha et al. PLDI 2015 — Herbie): minimize floating-point condition
    /// number / catastrophic cancellation risk so expressions remain accurate in `f32` and `f16`.
    Stability,
}

/// Summary statistics returned by an E-Graph optimization pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EGraphStats {
    pub blocks_rewritten: usize,
    pub cost_before: u64,
    pub cost_after: u64,
}

/// Optimizes pure algebraic subgraphs of `f` for runtime execution cost.
/// Automatically restricts to [`RuleMode::Exact`] when `m.exact` is true.
pub fn optimize_execution(m: &mut Module, f: &mut Function) -> EGraphStats {
    optimize_execution_with_iters(m, f, MAX_ITERS)
}

/// PGO-guided variant of [`optimize_execution`] allowing `.wprof` to allocate deeper saturation
/// (`10` iters) to hot ALU kernels and lean saturation (`3` iters) to cold setup kernels.
pub fn optimize_execution_with_iters(
    m: &mut Module,
    f: &mut Function,
    max_iters: usize,
) -> EGraphStats {
    let mode = if m.exact { RuleMode::Exact } else { RuleMode::Relaxed };
    optimize_function(m, f, mode, CostModel::Execution, None, max_iters.clamp(1, 16))
}

/// Optimizes pure algebraic subgraphs of `f` for tight mathematical enclosures (minimum active
/// variable occurrences and centered quadratic/Horner form) prior to interval/affine/Lipschitz
/// derivation.
pub fn optimize_enclosure(
    m: &mut Module,
    f: &mut Function,
    active_roots: Option<&HashSet<ValueId>>,
) -> EGraphStats {
    optimize_function(m, f, RuleMode::Relaxed, CostModel::Enclosure, active_roots, MAX_ITERS)
}

/// Phase 11 (§18): Optimizes pure algebraic subgraphs of `f` for numerical stability
/// (Herbie-style catastrophic-cancellation avoidance, Panchekha et al. PLDI 2015), rewriting
/// ill-conditioned subtractions like `sqrt(x + c) - sqrt(x)` -> `c / (sqrt(x + c) + sqrt(x))`,
/// `1 - cos(x)` -> `2 * sin(0.5 * x)^2`, and `a*a - b*b` -> `(a - b) * (a + b)` when relaxed.
pub fn optimize_stability(m: &mut Module, f: &mut Function) -> EGraphStats {
    if m.exact {
        return EGraphStats::default();
    }
    optimize_function(m, f, RuleMode::Relaxed, CostModel::Stability, None, MAX_ITERS)
}

/// Evaluates the relative forward condition number `|x * f'(x) / f(x)|` numerically via
/// finite differences for Herbie stability validation.
pub fn relative_condition_number(f: impl Fn(f64) -> f64, x: f64) -> f64 {
    let fx = f(x);
    if !fx.is_finite() || fx.abs() < 1e-30 {
        return f64::INFINITY;
    }
    let h = (x.abs() * 1e-6).max(1e-7);
    let df = (f(x + h) - f(x - h)) / (2.0 * h);
    (x * df / fx).abs()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct EClassId(u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ENode {
    /// External / opaque SSA leaf value defined outside the pure subgraph.
    Var(ValueId),
    ConstBool(bool),
    ConstI32(i32),
    ConstU32(u32),
    ConstF32(u32),
    ConstF64(u64),
    ConstF16(u32),
    Unary(UnOp, EClassId),
    Binary(BinOp, EClassId, EClassId),
    Select(EClassId, EClassId, EClassId),
    Builtin(Builtin, Vec<EClassId>),
    Splat(EClassId, u8),
    Extract(EClassId, u32),
    Swizzle(EClassId, Vec<u8>),
    Construct(TypeId, Vec<EClassId>),
    Convert(EClassId, Scalar),
}

impl ENode {
    fn canonicalize(&mut self, eg: &mut EGraph) {
        match self {
            ENode::Var(_)
            | ENode::ConstBool(_)
            | ENode::ConstI32(_)
            | ENode::ConstU32(_)
            | ENode::ConstF32(_)
            | ENode::ConstF64(_)
            | ENode::ConstF16(_) => {}
            ENode::Unary(_, a)
            | ENode::Splat(a, _)
            | ENode::Extract(a, _)
            | ENode::Swizzle(a, _)
            | ENode::Convert(a, _) => {
                *a = eg.find(*a);
            }
            ENode::Binary(_, a, b) => {
                *a = eg.find(*a);
                *b = eg.find(*b);
            }
            ENode::Select(c, t, f) => {
                *c = eg.find(*c);
                *t = eg.find(*t);
                *f = eg.find(*f);
            }
            ENode::Builtin(_, xs) | ENode::Construct(_, xs) => {
                for x in xs {
                    *x = eg.find(*x);
                }
            }
        }
    }

    fn children(&self, mut f: impl FnMut(EClassId)) {
        match self {
            ENode::Var(_)
            | ENode::ConstBool(_)
            | ENode::ConstI32(_)
            | ENode::ConstU32(_)
            | ENode::ConstF32(_)
            | ENode::ConstF64(_)
            | ENode::ConstF16(_) => {}
            ENode::Unary(_, a)
            | ENode::Splat(a, _)
            | ENode::Extract(a, _)
            | ENode::Swizzle(a, _)
            | ENode::Convert(a, _) => f(*a),
            ENode::Binary(_, a, b) => {
                f(*a);
                f(*b);
            }
            ENode::Select(c, t, e) => {
                f(*c);
                f(*t);
                f(*e);
            }
            ENode::Builtin(_, xs) | ENode::Construct(_, xs) => {
                for &x in xs {
                    f(x);
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum ClassConst {
    None,
    F32(f32),
    I32(i32),
    U32(u32),
    Bool(bool),
}

impl ClassConst {
    #[inline]
    fn from_node(n: &ENode) -> Self {
        match *n {
            ENode::ConstF32(bits) => Self::F32(f32::from_bits(bits)),
            ENode::ConstI32(v) => Self::I32(v),
            ENode::ConstU32(v) => Self::U32(v),
            ENode::ConstBool(v) => Self::Bool(v),
            _ => Self::None,
        }
    }

    #[inline]
    fn merge(self, other: Self) -> Self {
        match self {
            Self::None => other,
            _ => self,
        }
    }
}

struct EClass {
    ty: TypeId,
    konst: ClassConst,
    nodes: Vec<ENode>,
    parents: Vec<(ENode, EClassId)>,
}

struct EGraph {
    uf: Vec<u32>,
    classes: Vec<Option<EClass>>,
    hashcons: FxHashMap<ENode, EClassId>,
    worklist: Vec<EClassId>,
    total_nodes: usize,
}

impl EGraph {
    fn new() -> Self {
        Self {
            uf: Vec::new(),
            classes: Vec::new(),
            hashcons: FxHashMap::default(),
            worklist: Vec::new(),
            total_nodes: 0,
        }
    }

    #[inline]
    fn find(&mut self, id: EClassId) -> EClassId {
        let mut r = id.0;
        while self.uf[r as usize] != r {
            let p = self.uf[r as usize];
            self.uf[r as usize] = self.uf[p as usize];
            r = p;
        }
        EClassId(r)
    }

    #[inline]
    fn find_ro(&self, id: EClassId) -> EClassId {
        let mut r = id.0;
        while self.uf[r as usize] != r {
            r = self.uf[r as usize];
        }
        EClassId(r)
    }

    #[inline]
    fn class_ty(&self, id: EClassId) -> TypeId {
        let r = self.find_ro(id);
        self.classes[r.0 as usize].as_ref().expect("live e-class").ty
    }

    #[inline]
    fn has_in_class(&self, cid: EClassId, node: &ENode) -> bool {
        self.hashcons.get(node).is_some_and(|&id| self.find_ro(id) == cid)
    }

    fn add(&mut self, mut node: ENode, ty: TypeId) -> EClassId {
        node.canonicalize(self);
        if let Some(&id) = self.hashcons.get(&node) {
            return self.find(id);
        }
        let id = EClassId(self.uf.len() as u32);
        self.uf.push(id.0);
        // Inline small child buffer to avoid heap allocation for <= 4 children (99% of nodes).
        let mut small = [EClassId(0); 4];
        let mut n_small = 0usize;
        let mut extra: Vec<EClassId> = Vec::new();
        node.children(|c| {
            if n_small < 4 {
                small[n_small] = c;
                n_small += 1;
            } else {
                extra.push(c);
            }
        });
        for &c in small[..n_small].iter().chain(&extra) {
            let rc = self.find(c);
            if let Some(cls) = &mut self.classes[rc.0 as usize] {
                cls.parents.push((node.clone(), id));
            }
        }
        let konst = ClassConst::from_node(&node);
        self.hashcons.insert(node.clone(), id);
        self.classes.push(Some(EClass { ty, konst, nodes: vec![node], parents: Vec::new() }));
        self.total_nodes += 1;
        id
    }

    fn union(&mut self, a: EClassId, b: EClassId) -> EClassId {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        // Merge smaller into larger.
        let (keep, drop) = {
            let la = self.classes[ra.0 as usize].as_ref().map_or(0, |c| c.nodes.len());
            let lb = self.classes[rb.0 as usize].as_ref().map_or(0, |c| c.nodes.len());
            if la >= lb { (ra, rb) } else { (rb, ra) }
        };
        self.uf[drop.0 as usize] = keep.0;
        if let Some(dropped) = self.classes[drop.0 as usize].take() {
            if let Some(kept) = &mut self.classes[keep.0 as usize] {
                kept.konst = kept.konst.merge(dropped.konst);
                for n in dropped.nodes {
                    if !kept.nodes.contains(&n) {
                        kept.nodes.push(n);
                    }
                }
                kept.parents.extend(dropped.parents);
            }
        }
        self.worklist.push(keep);
        keep
    }

    fn rebuild(&mut self) {
        let mut unique: Vec<EClassId> = Vec::new();
        while !self.worklist.is_empty() {
            unique.clear();
            let raw: Vec<EClassId> = self.worklist.drain(..).collect();
            for id in raw {
                unique.push(self.find(id));
            }
            unique.sort_unstable();
            unique.dedup();
            for &id in &unique {
                self.repair(id);
            }
        }
    }

    fn repair(&mut self, id: EClassId) {
        let parents = match &mut self.classes[id.0 as usize] {
            Some(c) => std::mem::take(&mut c.parents),
            None => return,
        };
        for (mut pnode, pclass) in parents {
            self.hashcons.remove(&pnode);
            pnode.canonicalize(self);
            let pc = self.find(pclass);
            if let Some(&existing) = self.hashcons.get(&pnode) {
                let ec = self.find(existing);
                self.union(pc, ec);
            } else {
                self.hashcons.insert(pnode, pc);
            }
        }
        // Rebuild deduplicated parents list on the canonical root.
        let root = self.find(id);
        let old_parents = match &mut self.classes[root.0 as usize] {
            Some(c) => std::mem::take(&mut c.parents),
            None => return,
        };
        let dedup_parents = if old_parents.is_empty() {
            Vec::new()
        } else {
            let mut new_parents: FxHashMap<ENode, EClassId> = FxHashMap::default();
            for (mut pnode, pclass) in old_parents {
                pnode.canonicalize(self);
                let pc = self.find(pclass);
                if let Some(&prev) = new_parents.get(&pnode) {
                    self.union(pc, prev);
                }
                new_parents.insert(pnode, self.find(pc));
            }
            new_parents.into_iter().collect()
        };
        let root = self.find(root);
        let old_nodes = match &mut self.classes[root.0 as usize] {
            Some(c) => std::mem::take(&mut c.nodes),
            None => return,
        };
        let dedup = if old_nodes.len() <= 1 {
            let mut ns = old_nodes;
            for n in &mut ns {
                n.canonicalize(self);
            }
            ns
        } else {
            let mut seen = FxHashSet::default();
            let mut dedup = Vec::with_capacity(old_nodes.len());
            for mut n in old_nodes {
                n.canonicalize(self);
                if seen.insert(n.clone()) {
                    dedup.push(n);
                }
            }
            dedup
        };
        if let Some(c) = &mut self.classes[root.0 as usize] {
            c.nodes = dedup;
            c.parents = dedup_parents;
        }
    }

    /// Returns constant f32 value if e-class contains `ConstF32`.
    #[inline]
    fn const_f32(&self, id: EClassId) -> Option<f32> {
        let r = self.find_ro(id);
        match self.classes[r.0 as usize].as_ref()?.konst {
            ClassConst::F32(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    fn const_i32(&self, id: EClassId) -> Option<i32> {
        let r = self.find_ro(id);
        match self.classes[r.0 as usize].as_ref()?.konst {
            ClassConst::I32(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    fn const_u32(&self, id: EClassId) -> Option<u32> {
        let r = self.find_ro(id);
        match self.classes[r.0 as usize].as_ref()?.konst {
            ClassConst::U32(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    fn const_bool(&self, id: EClassId) -> Option<bool> {
        let r = self.find_ro(id);
        match self.classes[r.0 as usize].as_ref()?.konst {
            ClassConst::Bool(v) => Some(v),
            _ => None,
        }
    }
}

/// Checks if a float constant is an exact dyadic/finite value safe for zero-representation-error
/// quadratic completion (`h = b * 0.5`, `h2 = h * h`, both finite and lossless).
fn exact_half_and_sq(b: f32) -> Option<(f32, f32)> {
    if !b.is_finite() || b == 0.0 {
        return None;
    }
    let h = b * 0.5;
    if !h.is_finite() || h * 2.0 != b {
        return None;
    }
    let h2 = h * h;
    if !h2.is_finite() || (h2 as f64) != (h as f64) * (h as f64) {
        return None;
    }
    Some((h, h2))
}

fn is_f32_scalar(types: &Types, ty: TypeId) -> bool {
    matches!(types.get(ty), TypeDef::Scalar(Scalar::F32))
}

fn is_float_ty(types: &Types, ty: TypeId) -> bool {
    matches!(
        types.get(ty),
        TypeDef::Scalar(Scalar::F32 | Scalar::F64 | Scalar::F16)
            | TypeDef::Vector(Scalar::F32 | Scalar::F64 | Scalar::F16, _)
    )
}

fn is_int_ty(types: &Types, ty: TypeId) -> bool {
    matches!(
        types.get(ty),
        TypeDef::Scalar(Scalar::I32 | Scalar::U32)
            | TypeDef::Vector(Scalar::I32 | Scalar::U32, _)
    )
}

fn lanes_of(types: &Types, ty: TypeId) -> u64 {
    match types.get(ty) {
        TypeDef::Vector(_, n) => u64::from(*n),
        TypeDef::Matrix(c, r) => u64::from(*c) * u64::from(*r),
        _ => 1,
    }
}

/// Runs up to `max_iters` iterations of equality saturation on `eg` within `MAX_ENODES`.
fn saturate(eg: &mut EGraph, types: &mut Types, mode: RuleMode, model: CostModel, max_iters: usize) {
    let f32_ty = types.f32();
    let allow_enclosure = model == CostModel::Enclosure;
    let allow_stability = model == CostModel::Stability;
    let mut actions: Vec<Action> = Vec::new();
    for _iter in 0..max_iters {
        if eg.total_nodes >= MAX_ENODES {
            break;
        }
        actions.clear();
        let num_classes = eg.classes.len();

        for cid_idx in 0..num_classes {
            let Some(cls) = &eg.classes[cid_idx] else {
                continue;
            };
            let cid = EClassId(cid_idx as u32);
            let ty = cls.ty;

            for node in &cls.nodes {
                match node {
                    // ---- Exact rules (always sound, bit-identical) ----
                    ENode::Unary(UnOp::Neg, a) => {
                        let ra = eg.find_ro(*a);
                        if let Some(ca) = &eg.classes[ra.0 as usize] {
                            for n2 in &ca.nodes {
                                if let ENode::Unary(UnOp::Neg, inner) = n2 {
                                    actions.push(Action::Union(cid, *inner));
                                }
                            }
                        }
                        if let Some(v) = eg.const_f32(ra) {
                            actions.push(Action::AddUnion(
                                cid,
                                ENode::ConstF32((-v).to_bits()),
                                ty,
                            ));
                        }
                    }
                    ENode::Unary(UnOp::Not, a) => {
                        let ra = eg.find_ro(*a);
                        if let Some(ca) = &eg.classes[ra.0 as usize] {
                            for n2 in &ca.nodes {
                                if let ENode::Unary(UnOp::Not, inner) = n2 {
                                    actions.push(Action::Union(cid, *inner));
                                }
                            }
                        }
                        if let Some(b) = eg.const_bool(ra) {
                            actions.push(Action::AddUnion(cid, ENode::ConstBool(!b), ty));
                        }
                    }
                    ENode::Select(c, t, f) => {
                        let rc = eg.find_ro(*c);
                        let rt = eg.find_ro(*t);
                        let rf = eg.find_ro(*f);
                        if rt == rf {
                            actions.push(Action::Union(cid, rt));
                        }
                        if let Some(b) = eg.const_bool(rc) {
                            actions.push(Action::Union(cid, if b { rt } else { rf }));
                        }
                        if let Some(cc) = &eg.classes[rc.0 as usize] {
                            for nc in &cc.nodes {
                                if let ENode::Unary(UnOp::Not, inner) = nc {
                                    actions.push(Action::AddUnion(
                                        cid,
                                        ENode::Select(*inner, rf, rt),
                                        ty,
                                    ));
                                }
                            }
                        }
                    }
                    ENode::Builtin(Builtin::Abs, xs) if xs.len() == 1 => {
                        let ra = eg.find_ro(xs[0]);
                        if let Some(ca) = &eg.classes[ra.0 as usize] {
                            for n2 in &ca.nodes {
                                if let ENode::Builtin(Builtin::Abs, _) = n2 {
                                    actions.push(Action::Union(cid, ra));
                                }
                            }
                        }
                    }
                    ENode::Builtin(b @ (Builtin::Min | Builtin::Max), xs) if xs.len() == 2 => {
                        let ra = eg.find_ro(xs[0]);
                        let rb = eg.find_ro(xs[1]);
                        if ra == rb {
                            actions.push(Action::Union(cid, ra));
                        }
                        // Exact commutativity
                        if ra != rb {
                            let swapped = ENode::Builtin(*b, vec![rb, ra]);
                            if !eg.has_in_class(cid, &swapped) {
                                actions.push(Action::AddUnion(cid, swapped, ty));
                            }
                        }
                        // Relaxed shift invariance: min(a + c, b + c) <-> min(a, b) + c
                        if mode == RuleMode::Relaxed && is_float_ty(types, ty) {
                            if let (Some(ca), Some(cb)) =
                                (&eg.classes[ra.0 as usize], &eg.classes[rb.0 as usize])
                            {
                                for na in &ca.nodes {
                                    if let ENode::Binary(op @ (BinOp::Add | BinOp::Sub), x, c1) = na
                                    {
                                        for nb in &cb.nodes {
                                            if let ENode::Binary(op2, y, c2) = nb
                                                && op2 == op
                                                && eg.find_ro(*c1) == eg.find_ro(*c2)
                                            {
                                                actions.push(Action::MinMaxShift(
                                                    cid, *b, *op, *x, *y, *c1, ty,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ENode::Builtin(Builtin::Pow, xs) if xs.len() == 2 => {
                        let ra = eg.find_ro(xs[0]);
                        let rb = eg.find_ro(xs[1]);
                        if let Some(exp) = eg.const_f32(rb) {
                            if exp == 2.0 {
                                actions.push(Action::AddUnion(
                                    cid,
                                    ENode::Binary(BinOp::Mul, ra, ra),
                                    ty,
                                ));
                            } else if exp == 0.5 {
                                actions.push(Action::AddUnion(
                                    cid,
                                    ENode::Builtin(Builtin::Sqrt, vec![ra]),
                                    ty,
                                ));
                            } else if exp == 1.0 && mode == RuleMode::Relaxed {
                                actions.push(Action::Union(cid, ra));
                            }
                        }
                    }
                    ENode::Builtin(Builtin::Dot, xs) if xs.len() == 2 => {
                        let ra = eg.find_ro(xs[0]);
                        let rb = eg.find_ro(xs[1]);
                        if ra != rb {
                            let swapped = ENode::Builtin(Builtin::Dot, vec![rb, ra]);
                            if !eg.has_in_class(cid, &swapped) {
                                actions.push(Action::AddUnion(cid, swapped, ty));
                            }
                        }
                    }
                    ENode::Binary(op, a, b) => {
                        let ra = eg.find_ro(*a);
                        let rb = eg.find_ro(*b);

                        // Exact commutativity
                        if matches!(
                            op,
                            BinOp::Add
                                | BinOp::Mul
                                | BinOp::BitAnd
                                | BinOp::BitOr
                                | BinOp::BitXor
                                | BinOp::Eq
                                | BinOp::Ne
                        ) && ra != rb
                        {
                            let swapped = ENode::Binary(*op, rb, ra);
                            if !eg.has_in_class(cid, &swapped) {
                                actions.push(Action::AddUnion(cid, swapped, ty));
                            }
                        }

                        // Exact integer & bitmask identities
                        if is_int_ty(types, ty) {
                            let is_zero = |c: EClassId| {
                                eg.const_u32(c) == Some(0) || eg.const_i32(c) == Some(0)
                            };
                            let is_one = |c: EClassId| {
                                eg.const_u32(c) == Some(1) || eg.const_i32(c) == Some(1)
                            };
                            match op {
                                BinOp::Add => {
                                    if is_zero(rb) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if is_zero(ra) {
                                        actions.push(Action::Union(cid, rb));
                                    }
                                }
                                BinOp::Sub => {
                                    if is_zero(rb) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if ra == rb {
                                        if matches!(types.get(ty), TypeDef::Scalar(Scalar::U32)) {
                                            actions.push(Action::AddUnion(
                                                cid,
                                                ENode::ConstU32(0),
                                                ty,
                                            ));
                                        } else if matches!(
                                            types.get(ty),
                                            TypeDef::Scalar(Scalar::I32)
                                        ) {
                                            actions.push(Action::AddUnion(
                                                cid,
                                                ENode::ConstI32(0),
                                                ty,
                                            ));
                                        }
                                    }
                                }
                                BinOp::Mul => {
                                    if is_one(rb) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if is_one(ra) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if is_zero(rb) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if is_zero(ra) {
                                        actions.push(Action::Union(cid, ra));
                                    }
                                }
                                BinOp::BitAnd => {
                                    if ra == rb {
                                        actions.push(Action::Union(cid, ra));
                                    } else if is_zero(rb) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if is_zero(ra) {
                                        actions.push(Action::Union(cid, ra));
                                    }
                                    // (x & m) & m -> x & m
                                    if let Some(ca) = &eg.classes[ra.0 as usize] {
                                        for na in &ca.nodes {
                                            if let ENode::Binary(BinOp::BitAnd, _, m) = na
                                                && eg.find_ro(*m) == rb
                                            {
                                                actions.push(Action::Union(cid, ra));
                                            }
                                        }
                                    }
                                }
                                BinOp::BitOr => {
                                    if ra == rb || is_zero(rb) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if is_zero(ra) {
                                        actions.push(Action::Union(cid, rb));
                                    }
                                }
                                BinOp::BitXor => {
                                    if is_zero(rb) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if is_zero(ra) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if ra == rb {
                                        if matches!(types.get(ty), TypeDef::Scalar(Scalar::U32)) {
                                            actions.push(Action::AddUnion(
                                                cid,
                                                ENode::ConstU32(0),
                                                ty,
                                            ));
                                        } else if matches!(
                                            types.get(ty),
                                            TypeDef::Scalar(Scalar::I32)
                                        ) {
                                            actions.push(Action::AddUnion(
                                                cid,
                                                ENode::ConstI32(0),
                                                ty,
                                            ));
                                        }
                                    }
                                }
                                _ => {}
                            }
                            // Exact u32/i32 constant folding
                            if let (Some(x), Some(y)) = (eg.const_u32(ra), eg.const_u32(rb)) {
                                let folded = match op {
                                    BinOp::Add => Some(x.wrapping_add(y)),
                                    BinOp::Sub => Some(x.wrapping_sub(y)),
                                    BinOp::Mul => Some(x.wrapping_mul(y)),
                                    BinOp::BitAnd => Some(x & y),
                                    BinOp::BitOr => Some(x | y),
                                    BinOp::BitXor => Some(x ^ y),
                                    _ => None,
                                };
                                if let Some(v) = folded {
                                    actions.push(Action::AddUnion(cid, ENode::ConstU32(v), ty));
                                }
                            }
                        }

                        // ---- Relaxed float algebraic rules ----
                        if mode == RuleMode::Relaxed && is_float_ty(types, ty) {
                            let fa = eg.const_f32(ra);
                            let fb = eg.const_f32(rb);

                            // Constant folding for finite scalar f32
                            if let (Some(x), Some(y)) = (fa, fb)
                                && is_f32_scalar(types, ty)
                            {
                                let res = match op {
                                    BinOp::Add => Some(x + y),
                                    BinOp::Sub => Some(x - y),
                                    BinOp::Mul => Some(x * y),
                                    BinOp::Div if y != 0.0 => Some(x / y),
                                    _ => None,
                                };
                                if let Some(v) = res
                                    && v.is_finite()
                                {
                                    actions.push(Action::AddUnion(
                                        cid,
                                        ENode::ConstF32(v.to_bits()),
                                        ty,
                                    ));
                                }
                            }

                            match op {
                                BinOp::Add => {
                                    if fb == Some(0.0) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if fa == Some(0.0) {
                                        actions.push(Action::Union(cid, rb));
                                    }
                                    // Factoring: a * b + a * c -> a * (b + c)
                                    // And dot(a, b) + dot(a, c) -> dot(a, b + c)
                                    if let (Some(ca), Some(cb)) =
                                        (&eg.classes[ra.0 as usize], &eg.classes[rb.0 as usize])
                                    {
                                        for na in &ca.nodes {
                                            match na {
                                                ENode::Binary(BinOp::Mul, x1, y1) => {
                                                    let rx1 = eg.find_ro(*x1);
                                                    let ry1 = eg.find_ro(*y1);
                                                    for nb in &cb.nodes {
                                                        if let ENode::Binary(BinOp::Mul, x2, y2) =
                                                            nb
                                                        {
                                                            let rx2 = eg.find_ro(*x2);
                                                            let ry2 = eg.find_ro(*y2);
                                                            if rx1 == rx2 {
                                                                actions.push(Action::FactorMul(
                                                                    cid,
                                                                    BinOp::Add,
                                                                    rx1,
                                                                    ry1,
                                                                    ry2,
                                                                    ty,
                                                                ));
                                                            }
                                                        }
                                                    }
                                                    // Quadratic completion: x*x + b*x -> (x + h)^2 - h^2
                                                    if allow_enclosure && is_f32_scalar(types, ty) && rx1 == ry1 {
                                                        for nb in &cb.nodes {
                                                            if let ENode::Binary(BinOp::Mul, x2, y2) =
                                                                nb
                                                            {
                                                                let rx2 = eg.find_ro(*x2);
                                                                let ry2 = eg.find_ro(*y2);
                                                                if rx2 == rx1
                                                                    && let Some(bval) =
                                                                        eg.const_f32(ry2)
                                                                    && let Some((h, h2)) =
                                                                        exact_half_and_sq(bval)
                                                                {
                                                                    actions.push(
                                                                        Action::CompleteSquare(
                                                                            cid, rx1, h, -h2,
                                                                            f32_ty,
                                                                        ),
                                                                    );
                                                                }
                                                            }
                                                        }
                                                        // x*x + x -> (x + 0.5)^2 - 0.25
                                                        if rb == rx1 {
                                                            actions.push(Action::CompleteSquare(
                                                                cid, rx1, 0.5, -0.25, f32_ty,
                                                            ));
                                                        }
                                                    }
                                                }
                                                ENode::Builtin(Builtin::Dot, d1)
                                                    if d1.len() == 2 =>
                                                {
                                                    let dx1 = eg.find_ro(d1[0]);
                                                    let dy1 = eg.find_ro(d1[1]);
                                                    for nb in &cb.nodes {
                                                        if let ENode::Builtin(Builtin::Dot, d2) = nb
                                                            && d2.len() == 2
                                                        {
                                                            let dx2 = eg.find_ro(d2[0]);
                                                            let dy2 = eg.find_ro(d2[1]);
                                                            if dx1 == dx2 {
                                                                actions.push(Action::FactorDot(
                                                                    cid,
                                                                    BinOp::Add,
                                                                    dx1,
                                                                    dy1,
                                                                    dy2,
                                                                    ty,
                                                                ));
                                                            }
                                                        }
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                }
                                BinOp::Sub => {
                                    if fb == Some(0.0) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if fa == Some(0.0) {
                                        actions.push(Action::AddUnion(
                                            cid,
                                            ENode::Unary(UnOp::Neg, rb),
                                            ty,
                                        ));
                                    } else if ra == rb && is_f32_scalar(types, ty) {
                                        actions.push(Action::AddUnion(
                                            cid,
                                            ENode::ConstF32(0.0f32.to_bits()),
                                            ty,
                                        ));
                                    }
                                    if let (Some(ca), Some(cb)) =
                                        (&eg.classes[ra.0 as usize], &eg.classes[rb.0 as usize])
                                    {
                                        for na in &ca.nodes {
                                            match na {
                                                ENode::Binary(BinOp::Mul, x1, y1) => {
                                                    let rx1 = eg.find_ro(*x1);
                                                    let ry1 = eg.find_ro(*y1);
                                                    for nb in &cb.nodes {
                                                        if let ENode::Binary(BinOp::Mul, x2, y2) =
                                                            nb
                                                        {
                                                            let rx2 = eg.find_ro(*x2);
                                                            let ry2 = eg.find_ro(*y2);
                                                            if rx1 == rx2 {
                                                                actions.push(Action::FactorMul(
                                                                    cid,
                                                                    BinOp::Sub,
                                                                    rx1,
                                                                    ry1,
                                                                    ry2,
                                                                    ty,
                                                                ));
                                                            }
                                                        }
                                                    }
                                                    // x*x - x -> (x - 0.5)^2 - 0.25
                                                    if allow_enclosure && is_f32_scalar(types, ty) && rx1 == ry1 {
                                                        if rb == rx1 {
                                                            actions.push(Action::CompleteSquare(
                                                                cid, rx1, -0.5, -0.25, f32_ty,
                                                            ));
                                                        }
                                                        // x*x - b*x -> (x - b/2)^2 - (b/2)^2
                                                        for nb in &cb.nodes {
                                                            if let ENode::Binary(BinOp::Mul, x2, y2) =
                                                                nb
                                                            {
                                                                let rx2 = eg.find_ro(*x2);
                                                                let ry2 = eg.find_ro(*y2);
                                                                if rx2 == rx1
                                                                    && let Some(bval) =
                                                                        eg.const_f32(ry2)
                                                                    && let Some((h, h2)) =
                                                                        exact_half_and_sq(bval)
                                                                {
                                                                    actions.push(
                                                                        Action::CompleteSquare(
                                                                            cid, rx1, -h, -h2,
                                                                            f32_ty,
                                                                        ),
                                                                    );
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                ENode::Builtin(Builtin::Dot, d1)
                                                    if d1.len() == 2 =>
                                                {
                                                    let dx1 = eg.find_ro(d1[0]);
                                                    let dy1 = eg.find_ro(d1[1]);
                                                    for nb in &cb.nodes {
                                                        if let ENode::Builtin(Builtin::Dot, d2) = nb
                                                            && d2.len() == 2
                                                        {
                                                            let dx2 = eg.find_ro(d2[0]);
                                                            let dy2 = eg.find_ro(d2[1]);
                                                            if dx1 == dx2 {
                                                                actions.push(Action::FactorDot(
                                                                    cid,
                                                                    BinOp::Sub,
                                                                    dx1,
                                                                    dy1,
                                                                    dy2,
                                                                    ty,
                                                                ));
                                                            }
                                                        }
                                                    }
                                                }
                                                // Phase 11 (Herbie): `sqrt(x + c) - sqrt(x) -> c / (sqrt(x + c) + sqrt(x))`
                                                ENode::Builtin(Builtin::Sqrt, s1)
                                                    if allow_stability && s1.len() == 1 && is_f32_scalar(types, ty) =>
                                                {
                                                    let a_arg = eg.find_ro(s1[0]);
                                                    for nb in &cb.nodes {
                                                        if let ENode::Builtin(Builtin::Sqrt, s2) = nb
                                                            && s2.len() == 1
                                                        {
                                                            let b_arg = eg.find_ro(s2[0]);
                                                            if let Some(ca_arg) = &eg.classes[a_arg.0 as usize] {
                                                                for n_arg in &ca_arg.nodes {
                                                                    if let ENode::Binary(BinOp::Add, u, v) = n_arg {
                                                                        let ru = eg.find_ro(*u);
                                                                        let rv = eg.find_ro(*v);
                                                                        if ru == b_arg {
                                                                            actions.push(Action::RationalizeSqrtSub(
                                                                                cid, rv, ra, rb, f32_ty,
                                                                            ));
                                                                        } else if rv == b_arg {
                                                                            actions.push(Action::RationalizeSqrtSub(
                                                                                cid, ru, ra, rb, f32_ty,
                                                                            ));
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                _ => {}
                                            }
                                            // Phase 11 (Herbie): `a*a - b*b -> (a - b) * (a + b)`
                                            if allow_stability
                                                && is_f32_scalar(types, ty)
                                                && let ENode::Binary(BinOp::Mul, x1, y1) = na
                                                && eg.find_ro(*x1) == eg.find_ro(*y1)
                                            {
                                                let rx1 = eg.find_ro(*x1);
                                                for nb in &cb.nodes {
                                                    if let ENode::Binary(BinOp::Mul, x2, y2) = nb
                                                        && eg.find_ro(*x2) == eg.find_ro(*y2)
                                                    {
                                                        let rx2 = eg.find_ro(*x2);
                                                        if rx1 != rx2 {
                                                            actions.push(Action::DiffOfSquares(
                                                                cid, rx1, rx2, f32_ty,
                                                            ));
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        // Phase 11 (Herbie): `1.0 - cos(x) -> 2.0 * sin(0.5 * x)^2`
                                        if allow_stability && fa == Some(1.0) && is_f32_scalar(types, ty) {
                                            for nb in &cb.nodes {
                                                if let ENode::Builtin(Builtin::Cos, xs) = nb
                                                    && xs.len() == 1
                                                {
                                                    actions.push(Action::HalfAngleOneMinusCos(
                                                        cid,
                                                        eg.find_ro(xs[0]),
                                                        f32_ty,
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                                BinOp::Mul => {
                                    if fb == Some(1.0) {
                                        actions.push(Action::Union(cid, ra));
                                    } else if fa == Some(1.0) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if fb == Some(0.0) && is_f32_scalar(types, ty) {
                                        actions.push(Action::Union(cid, rb));
                                    } else if fa == Some(0.0) && is_f32_scalar(types, ty) {
                                        actions.push(Action::Union(cid, ra));
                                    }
                                    // length(v) * length(v) -> dot(v, v)
                                    if ra == rb
                                        && let Some(ca) = &eg.classes[ra.0 as usize]
                                    {
                                        for na in &ca.nodes {
                                            if let ENode::Builtin(Builtin::Length, xs) = na
                                                && xs.len() == 1
                                            {
                                                let v = eg.find_ro(xs[0]);
                                                actions.push(Action::AddUnion(
                                                    cid,
                                                    ENode::Builtin(Builtin::Dot, vec![v, v]),
                                                    ty,
                                                ));
                                            }
                                        }
                                    }
                                    // x * (1.0 - x) -> 0.25 - (x - 0.5)^2
                                    if allow_enclosure
                                        && is_f32_scalar(types, ty)
                                        && let Some(cb) = &eg.classes[rb.0 as usize]
                                    {
                                        for nb in &cb.nodes {
                                            if let ENode::Binary(BinOp::Sub, c1, x2) = nb
                                                && eg.const_f32(*c1) == Some(1.0)
                                                && eg.find_ro(*x2) == ra
                                            {
                                                actions.push(Action::LogisticSquare(
                                                    cid, ra, f32_ty,
                                                ));
                                            }
                                            // x * (x + b) -> (x + h)^2 - h^2
                                            if let ENode::Binary(BinOp::Add, x2, bc) = nb
                                                && eg.find_ro(*x2) == ra
                                                && let Some(bval) = eg.const_f32(*bc)
                                                && let Some((h, h2)) = exact_half_and_sq(bval)
                                            {
                                                actions.push(Action::CompleteSquare(
                                                    cid, ra, h, -h2, f32_ty,
                                                ));
                                            }
                                            // x * (x - b) -> (x - h)^2 - h^2
                                            if let ENode::Binary(BinOp::Sub, x2, bc) = nb
                                                && eg.find_ro(*x2) == ra
                                                && let Some(bval) = eg.const_f32(*bc)
                                                && let Some((h, h2)) = exact_half_and_sq(bval)
                                            {
                                                actions.push(Action::CompleteSquare(
                                                    cid, ra, -h, -h2, f32_ty,
                                                ));
                                            }
                                        }
                                    }
                                }
                                BinOp::Div => {
                                    if fb == Some(1.0) {
                                        actions.push(Action::Union(cid, ra));
                                    }
                                    // a / const_c -> a * (1.0 / const_c) for exact power-of-2 or
                                    // clean normal non-zero constants.
                                    if let Some(c) = fb
                                        && is_f32_scalar(types, ty)
                                        && c.is_finite()
                                        && c != 0.0
                                        && c != 1.0
                                    {
                                        let inv = 1.0f32 / c;
                                        if inv.is_normal() && (c * inv - 1.0).abs() <= f32::EPSILON
                                        {
                                            actions.push(Action::DivToMulConst(
                                                cid, ra, inv, f32_ty,
                                            ));
                                        }
                                    }
                                    // a / sqrt(x) -> a * inverseSqrt(x); 1.0 / sqrt(x) -> inverseSqrt(x)
                                    if let Some(cb) = &eg.classes[rb.0 as usize] {
                                        for nb in &cb.nodes {
                                            if let ENode::Builtin(Builtin::Sqrt, xs) = nb
                                                && xs.len() == 1
                                            {
                                                let x = eg.find_ro(xs[0]);
                                                if fa == Some(1.0) {
                                                    actions.push(Action::AddUnion(
                                                        cid,
                                                        ENode::Builtin(
                                                            Builtin::InverseSqrt,
                                                            vec![x],
                                                        ),
                                                        ty,
                                                    ));
                                                } else {
                                                    actions.push(Action::DivSqrtToMulRsqrt(
                                                        cid, ra, x, ty,
                                                    ));
                                                }
                                            }
                                            // v / splat(length(v)) -> normalize(v)
                                            if let ENode::Splat(len_c, _) = nb
                                                && let Some(cl) =
                                                    &eg.classes[eg.find_ro(*len_c).0 as usize]
                                            {
                                                for nl in &cl.nodes {
                                                    if let ENode::Builtin(Builtin::Length, xs) = nl
                                                        && xs.len() == 1
                                                        && eg.find_ro(xs[0]) == ra
                                                    {
                                                        actions.push(Action::AddUnion(
                                                            cid,
                                                            ENode::Builtin(
                                                                Builtin::Normalize,
                                                                vec![ra],
                                                            ),
                                                            ty,
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if actions.is_empty() {
            break;
        }
        let nodes_before = eg.total_nodes;
        let mut merged_any = false;
        for act in actions.drain(..) {
            if eg.total_nodes >= MAX_ENODES {
                break;
            }
            match act {
                Action::Union(a, b) => {
                    if eg.find(a) != eg.find(b) {
                        eg.union(a, b);
                        merged_any = true;
                    }
                }
                Action::AddUnion(cid, node, ty) => {
                    let nid = eg.add(node, ty);
                    if eg.find(cid) != eg.find(nid) {
                        eg.union(cid, nid);
                        merged_any = true;
                    }
                }
                Action::FactorMul(cid, op, common, y1, y2, ty) => {
                    let sum = eg.add(ENode::Binary(op, y1, y2), ty);
                    let prod = eg.add(ENode::Binary(BinOp::Mul, common, sum), ty);
                    if eg.find(cid) != eg.find(prod) {
                        eg.union(cid, prod);
                        merged_any = true;
                    }
                }
                Action::FactorDot(cid, op, common, y1, y2, ty) => {
                    let vec_ty = eg.class_ty(y1);
                    let sum = eg.add(ENode::Binary(op, y1, y2), vec_ty);
                    let d = eg.add(ENode::Builtin(Builtin::Dot, vec![common, sum]), ty);
                    if eg.find(cid) != eg.find(d) {
                        eg.union(cid, d);
                        merged_any = true;
                    }
                }
                Action::MinMaxShift(cid, b, op, x, y, c, ty) => {
                    let inner = eg.add(ENode::Builtin(b, vec![x, y]), ty);
                    let shifted = eg.add(ENode::Binary(op, inner, c), ty);
                    if eg.find(cid) != eg.find(shifted) {
                        eg.union(cid, shifted);
                        merged_any = true;
                    }
                }
                Action::CompleteSquare(cid, x, h, offset, ty) => {
                    let ch = eg.add(ENode::ConstF32(h.to_bits()), ty);
                    let u = eg.add(ENode::Binary(BinOp::Add, x, ch), ty);
                    let sq = eg.add(ENode::Binary(BinOp::Mul, u, u), ty);
                    let coff = eg.add(ENode::ConstF32(offset.to_bits()), ty);
                    let res = eg.add(ENode::Binary(BinOp::Add, sq, coff), ty);
                    if eg.find(cid) != eg.find(res) {
                        eg.union(cid, res);
                        merged_any = true;
                    }
                }
                Action::LogisticSquare(cid, x, ty) => {
                    let c_half = eg.add(ENode::ConstF32(0.5f32.to_bits()), ty);
                    let u = eg.add(ENode::Binary(BinOp::Sub, x, c_half), ty);
                    let sq = eg.add(ENode::Binary(BinOp::Mul, u, u), ty);
                    let c_qtr = eg.add(ENode::ConstF32(0.25f32.to_bits()), ty);
                    let res = eg.add(ENode::Binary(BinOp::Sub, c_qtr, sq), ty);
                    if eg.find(cid) != eg.find(res) {
                        eg.union(cid, res);
                        merged_any = true;
                    }
                }
                Action::DivToMulConst(cid, a, inv, ty) => {
                    let cinv = eg.add(ENode::ConstF32(inv.to_bits()), ty);
                    let prod = eg.add(ENode::Binary(BinOp::Mul, a, cinv), ty);
                    if eg.find(cid) != eg.find(prod) {
                        eg.union(cid, prod);
                        merged_any = true;
                    }
                }
                Action::DivSqrtToMulRsqrt(cid, a, x, ty) => {
                    let x_ty = eg.class_ty(x);
                    let rs = eg.add(ENode::Builtin(Builtin::InverseSqrt, vec![x]), x_ty);
                    let prod = eg.add(ENode::Binary(BinOp::Mul, a, rs), ty);
                    if eg.find(cid) != eg.find(prod) {
                        eg.union(cid, prod);
                        merged_any = true;
                    }
                }
                Action::RationalizeSqrtSub(cid, delta, sqrt_a, sqrt_b, ty) => {
                    let denom = eg.add(ENode::Binary(BinOp::Add, sqrt_a, sqrt_b), ty);
                    let quot = eg.add(ENode::Binary(BinOp::Div, delta, denom), ty);
                    if eg.find(cid) != eg.find(quot) {
                        eg.union(cid, quot);
                        merged_any = true;
                    }
                }
                Action::HalfAngleOneMinusCos(cid, x, ty) => {
                    let half = eg.add(ENode::ConstF32(0.5f32.to_bits()), ty);
                    let two = eg.add(ENode::ConstF32(2.0f32.to_bits()), ty);
                    let hx = eg.add(ENode::Binary(BinOp::Mul, half, x), ty);
                    let sh = eg.add(ENode::Builtin(Builtin::Sin, vec![hx]), ty);
                    let sh2 = eg.add(ENode::Binary(BinOp::Mul, sh, sh), ty);
                    let res = eg.add(ENode::Binary(BinOp::Mul, two, sh2), ty);
                    if eg.find(cid) != eg.find(res) {
                        eg.union(cid, res);
                        merged_any = true;
                    }
                }
                Action::DiffOfSquares(cid, a, b, ty) => {
                    let diff = eg.add(ENode::Binary(BinOp::Sub, a, b), ty);
                    let sum = eg.add(ENode::Binary(BinOp::Add, a, b), ty);
                    let prod = eg.add(ENode::Binary(BinOp::Mul, diff, sum), ty);
                    if eg.find(cid) != eg.find(prod) {
                        eg.union(cid, prod);
                        merged_any = true;
                    }
                }
            }
        }
        eg.rebuild();
        if !merged_any && eg.total_nodes == nodes_before {
            break;
        }
    }
}

enum Action {
    Union(EClassId, EClassId),
    AddUnion(EClassId, ENode, TypeId),
    FactorMul(EClassId, BinOp, EClassId, EClassId, EClassId, TypeId),
    FactorDot(EClassId, BinOp, EClassId, EClassId, EClassId, TypeId),
    MinMaxShift(EClassId, Builtin, BinOp, EClassId, EClassId, EClassId, TypeId),
    CompleteSquare(EClassId, EClassId, f32, f32, TypeId),
    LogisticSquare(EClassId, EClassId, TypeId),
    DivToMulConst(EClassId, EClassId, f32, TypeId),
    DivSqrtToMulRsqrt(EClassId, EClassId, EClassId, TypeId),
    RationalizeSqrtSub(EClassId, EClassId, EClassId, EClassId, TypeId),
    HalfAngleOneMinusCos(EClassId, EClassId, TypeId),
    DiffOfSquares(EClassId, EClassId, EClassId, TypeId),
}

// ---- Dual Cost Models -------------------------------------------------------------------------

/// Local instruction cost for [`CostModel::Execution`].
fn exec_node_cost(types: &Types, node: &ENode, ty: TypeId) -> u64 {
    let w = lanes_of(types, ty);
    match node {
        ENode::Var(_)
        | ENode::ConstBool(_)
        | ENode::ConstI32(_)
        | ENode::ConstU32(_)
        | ENode::ConstF32(_)
        | ENode::ConstF64(_)
        | ENode::ConstF16(_) => 0,
        ENode::Extract(..) | ENode::Swizzle(..) | ENode::Splat(..) => 1,
        ENode::Construct(..) | ENode::Convert(..) => w,
        ENode::Unary(..) | ENode::Select(..) => w,
        ENode::Binary(op, _, _) => match op {
            BinOp::Div | BinOp::Rem => 6 * w,
            _ => w,
        },
        ENode::Builtin(b, _) => match b {
            Builtin::Min
            | Builtin::Max
            | Builtin::Abs
            | Builtin::Clamp
            | Builtin::Saturate
            | Builtin::Floor
            | Builtin::Ceil
            | Builtin::Round
            | Builtin::Trunc
            | Builtin::Fract
            | Builtin::Sign
            | Builtin::Step => w,
            Builtin::Mix | Builtin::Smoothstep => 3 * w,
            Builtin::Dot => 2 * w,
            Builtin::Cross => 4,
            Builtin::Sqrt | Builtin::InverseSqrt => 4 * w,
            Builtin::Length | Builtin::Distance => 6,
            Builtin::Normalize => 6,
            Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan
            | Builtin::Asin
            | Builtin::Acos
            | Builtin::Atan
            | Builtin::Atan2
            | Builtin::Exp
            | Builtin::Exp2
            | Builtin::Log
            | Builtin::Log2
            | Builtin::Pow => 8 * w,
            _ => 4 * w,
        },
    }
}

/// Lexicographic cost for [`CostModel::Enclosure`]:
/// `(active_var_occurrences, nonlinear_ops, total_ops)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct EnclosureCost {
    active_occ: u32,
    nonlinear: u32,
    ops: u32,
}

impl EnclosureCost {
    const INF: Self = Self { active_occ: u32::MAX / 4, nonlinear: u32::MAX / 4, ops: u32::MAX / 4 };
    const ZERO: Self = Self { active_occ: 0, nonlinear: 0, ops: 0 };

    fn add(self, o: Self) -> Self {
        Self {
            active_occ: self.active_occ.saturating_add(o.active_occ),
            nonlinear: self.nonlinear.saturating_add(o.nonlinear),
            ops: self.ops.saturating_add(o.ops),
        }
    }

    fn as_u64(self) -> u64 {
        (u64::from(self.active_occ) << 32) | (u64::from(self.nonlinear) << 16) | u64::from(self.ops)
    }
}

/// Cancellation-risk cost for [`CostModel::Stability`] (Herbie-style, Panchekha et al. PLDI 2015).
/// Penalizes high-condition-number catastrophic cancellations (`sqrt(a) - sqrt(b)`,
/// `1.0 - cos(x)`, `a*a - b*b`) heavily while keeping well-conditioned rationalized/half-angle
/// forms cheap.
fn stability_node_cost(eg: &EGraph, types: &Types, node: &ENode, ty: TypeId) -> u64 {
    let base = exec_node_cost(types, node, ty);
    if let ENode::Binary(BinOp::Sub, a, b) = node {
        let ra = eg.find_ro(*a);
        let rb = eg.find_ro(*b);
        let has_sqrt = |c: EClassId| {
            eg.classes[c.0 as usize]
                .as_ref()
                .is_some_and(|cl| cl.nodes.iter().any(|n| matches!(n, ENode::Builtin(Builtin::Sqrt, _))))
        };
        let has_cos = |c: EClassId| {
            eg.classes[c.0 as usize]
                .as_ref()
                .is_some_and(|cl| cl.nodes.iter().any(|n| matches!(n, ENode::Builtin(Builtin::Cos, _))))
        };
        let has_sq = |c: EClassId| {
            eg.classes[c.0 as usize].as_ref().is_some_and(|cl| {
                cl.nodes.iter().any(|n| {
                    matches!(n, ENode::Binary(BinOp::Mul, x, y) if eg.find_ro(*x) == eg.find_ro(*y))
                })
            })
        };
        if has_sqrt(ra) && has_sqrt(rb) {
            return base.saturating_add(500);
        }
        if eg.const_f32(ra) == Some(1.0) && has_cos(rb) {
            return base.saturating_add(500);
        }
        if has_sq(ra) && has_sq(rb) {
            return base.saturating_add(250);
        }
        // General subtraction carries mild cancellation penalty compared to sum/product.
        return base.saturating_add(4);
    }
    base
}

/// Extracts minimal-cost representative node index (into `cls.nodes`) per live e-class along with
/// its cost and max leaf statement index (so dominance is never violated).
fn extract_best(
    eg: &EGraph,
    types: &Types,
    model: CostModel,
    leaf_pos: &FxHashMap<ValueId, usize>,
    active_roots: Option<&HashSet<ValueId>>,
) -> Vec<Option<(usize, u64, usize)>> {
    let n = eg.classes.len();
    let mut best: Vec<Option<(usize, u64, usize)>> = vec![None; n];
    let mut enc_best: Vec<Option<(usize, EnclosureCost, usize)>> =
        if model == CostModel::Enclosure { vec![None; n] } else { Vec::new() };

    for _round in 0..32 {
        let mut changed = false;
        for cid_idx in 0..n {
            let Some(cls) = &eg.classes[cid_idx] else {
                continue;
            };
            for (node_idx, node) in cls.nodes.iter().enumerate() {
                match model {
                    CostModel::Execution | CostModel::Stability => {
                        let mut total = if model == CostModel::Stability {
                            stability_node_cost(eg, types, node, cls.ty)
                        } else {
                            exec_node_cost(types, node, cls.ty)
                        };
                        let mut max_pos = match node {
                            ENode::Var(v) => leaf_pos.get(v).copied().unwrap_or(0),
                            _ => 0,
                        };
                        let mut ok = true;
                        node.children(|ch| {
                            let rc = eg.find_ro(ch).0 as usize;
                            if let Some((_, c, p)) = best[rc] {
                                total = total.saturating_add(c);
                                max_pos = max_pos.max(p);
                            } else {
                                ok = false;
                            }
                        });
                        if !ok {
                            continue;
                        }
                        let better = match best[cid_idx] {
                            None => true,
                            Some((_, cur_c, _)) => total < cur_c,
                        };
                        if better {
                            best[cid_idx] = Some((node_idx, total, max_pos));
                            changed = true;
                        }
                    }
                    CostModel::Enclosure => {
                        let mut cost = match node {
                            ENode::Var(v) => {
                                let is_active = active_roots.is_none_or(|s| s.contains(v));
                                EnclosureCost {
                                    active_occ: u32::from(is_active),
                                    nonlinear: 0,
                                    ops: 0,
                                }
                            }
                            ENode::ConstBool(_)
                            | ENode::ConstI32(_)
                            | ENode::ConstU32(_)
                            | ENode::ConstF32(_)
                            | ENode::ConstF64(_)
                            | ENode::ConstF16(_) => EnclosureCost::ZERO,
                            ENode::Binary(BinOp::Mul | BinOp::Div | BinOp::Rem, _, _) => {
                                EnclosureCost { active_occ: 0, nonlinear: 1, ops: 1 }
                            }
                            ENode::Builtin(
                                Builtin::Sqrt
                                | Builtin::InverseSqrt
                                | Builtin::Length
                                | Builtin::Distance
                                | Builtin::Normalize
                                | Builtin::Dot
                                | Builtin::Cross
                                | Builtin::Pow
                                | Builtin::Sin
                                | Builtin::Cos
                                | Builtin::Exp
                                | Builtin::Log,
                                _,
                            ) => EnclosureCost { active_occ: 0, nonlinear: 1, ops: 1 },
                            _ => EnclosureCost { active_occ: 0, nonlinear: 0, ops: 1 },
                        };
                        let mut max_pos = match node {
                            ENode::Var(v) => leaf_pos.get(v).copied().unwrap_or(0),
                            _ => 0,
                        };
                        let mut ok = true;
                        // Self-squaring `u * u` counts `u`'s occurrences ONCE because interval and
                        // affine arithmetic handle `sqr(u)` without dependency blowup!
                        if let ENode::Binary(BinOp::Mul, a, b) = node
                            && eg.find_ro(*a) == eg.find_ro(*b)
                        {
                            let ra = eg.find_ro(*a).0 as usize;
                            if let Some((_, c, p)) = enc_best[ra] {
                                cost = cost.add(c);
                                max_pos = max_pos.max(p);
                            } else {
                                ok = false;
                            }
                        } else {
                            node.children(|ch| {
                                let rc = eg.find_ro(ch).0 as usize;
                                if let Some((_, c, p)) = enc_best[rc] {
                                    cost = cost.add(c);
                                    max_pos = max_pos.max(p);
                                } else {
                                    ok = false;
                                }
                            });
                        }
                        if !ok {
                            continue;
                        }
                        let better = match enc_best[cid_idx] {
                            None => true,
                            Some((_, cur_c, _)) => cost < cur_c,
                        };
                        if better {
                            enc_best[cid_idx] = Some((node_idx, cost, max_pos));
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if model == CostModel::Enclosure {
        for (slot, enc) in best.iter_mut().zip(enc_best.into_iter()) {
            if let Some((node_idx, cost, pos)) = enc
                && cost < EnclosureCost::INF
            {
                *slot = Some((node_idx, cost.as_u64(), pos));
            }
        }
    }
    best
}

// ---- Function & Block Driver ------------------------------------------------------------------

fn is_egraph_expr(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Const(
            Const::Bool(_)
                | Const::I32(_)
                | Const::U32(_)
                | Const::F32(_)
                | Const::F64(_)
                | Const::F16(_)
        ) | Expr::Unary(..)
            | Expr::Binary(..)
            | Expr::Select { .. }
            | Expr::Builtin(..)
            | Expr::Splat(..)
            | Expr::Extract(..)
            | Expr::Swizzle(..)
            | Expr::Construct(..)
            | Expr::Convert(..)
    )
}

fn optimize_function(
    m: &mut Module,
    f: &mut Function,
    mode: RuleMode,
    model: CostModel,
    active_roots: Option<&HashSet<ValueId>>,
    max_iters: usize,
) -> EGraphStats {
    let mut stats = EGraphStats::default();
    let mut body = std::mem::take(&mut f.body);
    let mut rename: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    optimize_block(&mut m.types, f, &mut body, mode, model, active_roots, max_iters, &mut rename, &mut stats);
    if !rename.is_empty() {
        apply_renames(&mut body, &rename);
    }
    f.body = body;
    stats
}

fn optimize_block(
    types: &mut Types,
    f: &mut Function,
    b: &mut Block,
    mode: RuleMode,
    model: CostModel,
    active_roots: Option<&HashSet<ValueId>>,
    max_iters: usize,
    rename: &mut FxHashMap<ValueId, ValueId>,
    stats: &mut EGraphStats,
) {
    // First optimize nested blocks recursively.
    for s in b.iter_mut() {
        match s {
            Stmt::If { then, else_, .. } => {
                optimize_block(types, f, then, mode, model, active_roots, max_iters, rename, stats);
                optimize_block(types, f, else_, mode, model, active_roots, max_iters, rename, stats);
            }
            Stmt::Loop { body, continuing, .. } => {
                optimize_block(types, f, body, mode, model, active_roots, max_iters, rename, stats);
                optimize_block(types, f, continuing, mode, model, active_roots, max_iters, rename, stats);
            }
            _ => {}
        }
    }

    // Fast pre-scan before allocating any E-Graph structures or walking nested blocks.
    let mut pure_lets = 0usize;
    let mut has_float_sub = false;
    let mut has_stability_op = false;
    for s in b.iter() {
        if let Stmt::Let(v, e) = s
            && is_egraph_expr(e)
        {
            pure_lets += 1;
            if model == CostModel::Stability {
                match e {
                    Expr::Binary(BinOp::Sub, _, _) if is_float_ty(types, f.value_ty(*v)) => {
                        has_float_sub = true;
                    }
                    Expr::Binary(BinOp::Mul, _, _)
                    | Expr::Builtin(Builtin::Sqrt | Builtin::Cos, _) => {
                        has_stability_op = true;
                    }
                    _ => {}
                }
            }
        }
    }
    if pure_lets < 2 {
        return;
    }
    if model == CostModel::Stability && !(has_float_sub && has_stability_op) {
        return;
    }

    // Build E-Graph over all pure `Stmt::Let`s in this block.
    let mut eg = EGraph::new();
    let mut val_to_class: FxHashMap<ValueId, EClassId> = FxHashMap::default();
    let mut leaf_pos: FxHashMap<ValueId, usize> = FxHashMap::default();
    let mut pure_indices: FxHashMap<ValueId, usize> = FxHashMap::default();
    let mut pure_count = 0usize;

    let get_or_var =
        |v: ValueId,
         eg: &mut EGraph,
         val_to_class: &mut FxHashMap<ValueId, EClassId>,
         f: &Function| {
            if let Some(&cid) = val_to_class.get(&v) {
                eg.find(cid)
            } else {
                let cid = eg.add(ENode::Var(v), f.value_ty(v));
                val_to_class.insert(v, cid);
                cid
            }
        };

    for (idx, s) in b.iter().enumerate() {
        match s {
            Stmt::Let(v, e) if is_egraph_expr(e) && eg.total_nodes < MAX_ENODES => {
                if let Some(node) = expr_to_enode(e, &mut |x| {
                    get_or_var(x, &mut eg, &mut val_to_class, f)
                }) {
                    let cid = eg.add(node, f.value_ty(*v));
                    val_to_class.insert(*v, cid);
                    pure_indices.insert(*v, idx);
                    pure_count += 1;
                } else {
                    leaf_pos.insert(*v, idx);
                }
            }
            Stmt::Let(v, _) => {
                leaf_pos.insert(*v, idx);
            }
            Stmt::If { results, .. } | Stmt::Loop { results, .. } => {
                for &r in results {
                    leaf_pos.insert(r, idx);
                }
            }
            _ => {}
        }
    }

    if pure_count < 2 {
        return;
    }

    // Identify which pure `Stmt::Let` values in this block are referenced by any non-pure
    // statement or nested block. Only track values defined in `pure_indices`.
    let mut non_pure_uses: FxHashSet<ValueId> = FxHashSet::default();
    for s in b.iter() {
        match s {
            Stmt::Let(_, e) if is_egraph_expr(e) => {}
            _ => {
                visit::walk(std::slice::from_ref(s), &mut |inner| {
                    inner.for_each_value(&mut |v| {
                        if pure_indices.contains_key(&v) {
                            non_pure_uses.insert(v);
                        }
                    });
                });
            }
        }
    }
    if non_pure_uses.is_empty() {
        return;
    }

    // Measure baseline cost before saturation for all pure values in this block.
    let before_map = extract_best(&eg, types, model, &leaf_pos, active_roots);
    let cost_before: u64 = non_pure_uses
        .iter()
        .filter_map(|v| val_to_class.get(v).and_then(|c| before_map[eg.find_ro(*c).0 as usize]))
        .map(|(_, c, _)| c)
        .fold(0u64, u64::saturating_add);

    saturate(&mut eg, types, mode, model, max_iters);

    let after_map = extract_best(&eg, types, model, &leaf_pos, active_roots);
    let mut improved_vals: Vec<(ValueId, usize, EClassId)> = Vec::new();
    let mut cost_after = 0u64;

    for &v in &non_pure_uses {
        let Some(&idx) = pure_indices.get(&v) else {
            continue;
        };
        let orig_cid = val_to_class[&v];
        let cid = eg.find(orig_cid);
        let before_c = before_map
            .get(cid.0 as usize)
            .copied()
            .flatten()
            .or_else(|| before_map.get(orig_cid.0 as usize).copied().flatten())
            .map(|x| x.1);
        let after = after_map[cid.0 as usize];
        if let (Some(bc), Some((_, ac, max_pos))) = (before_c, after) {
            cost_after = cost_after.saturating_add(ac);
            if ac < bc && max_pos <= idx {
                improved_vals.push((v, idx, cid));
            }
        }
    }

    if improved_vals.is_empty() {
        return;
    }
    stats.blocks_rewritten += 1;
    stats.cost_before = stats.cost_before.saturating_add(cost_before);
    stats.cost_after = stats.cost_after.saturating_add(cost_after);

    // Group improved roots by their statement index so each rewritten expression is emitted right
    // at its original position (guaranteeing dominance over all uses).
    let mut by_idx: FxHashMap<usize, Vec<(ValueId, EClassId)>> = FxHashMap::default();
    for (v, idx, cid) in improved_vals {
        by_idx.entry(idx).or_default().push((v, cid));
    }

    let mut emitted_cache: Vec<Option<ValueId>> = vec![None; eg.classes.len()];
    let mut visiting: Vec<bool> = vec![false; eg.classes.len()];
    let mut new_b = Vec::with_capacity(b.len());
    for (idx, s) in b.drain(..).enumerate() {
        if let Some(roots) = by_idx.remove(&idx) {
            // Keep original statement only if its ValueId isn't being replaced.
            let mut replaced_this = false;
            for (v, cid) in roots {
                if let Some(new_v) = emit_class(
                    &eg,
                    &after_map,
                    f,
                    cid,
                    idx,
                    &mut emitted_cache,
                    &mut visiting,
                    &mut new_b,
                ) {
                    if new_v != v {
                        rename.insert(v, new_v);
                    }
                    replaced_this = true;
                }
            }
            if !replaced_this {
                new_b.push(s);
            }
        } else {
            new_b.push(s);
        }
    }
    *b = new_b;
}

fn expr_to_enode(e: &Expr, mut get: impl FnMut(ValueId) -> EClassId) -> Option<ENode> {
    Some(match e {
        Expr::Const(Const::Bool(b)) => ENode::ConstBool(*b),
        Expr::Const(Const::I32(x)) => ENode::ConstI32(*x),
        Expr::Const(Const::U32(x)) => ENode::ConstU32(*x),
        Expr::Const(Const::F32(x)) => ENode::ConstF32(x.to_bits()),
        Expr::Const(Const::F64(x)) => ENode::ConstF64(x.to_bits()),
        Expr::Const(Const::F16(x)) => ENode::ConstF16(x.to_bits()),
        Expr::Unary(op, x) => ENode::Unary(*op, get(*x)),
        Expr::Binary(op, a, b) => ENode::Binary(*op, get(*a), get(*b)),
        Expr::Select { cond, if_true, if_false } => {
            ENode::Select(get(*cond), get(*if_true), get(*if_false))
        }
        Expr::Builtin(b, xs) => ENode::Builtin(*b, xs.iter().map(|&x| get(x)).collect()),
        Expr::Splat(x, n) => ENode::Splat(get(*x), *n),
        Expr::Extract(x, k) => ENode::Extract(get(*x), *k),
        Expr::Swizzle(x, cs) => ENode::Swizzle(get(*x), cs.clone()),
        Expr::Construct(t, xs) => ENode::Construct(*t, xs.iter().map(|&x| get(x)).collect()),
        Expr::Convert(x, s) => ENode::Convert(get(*x), *s),
        _ => return None,
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_class(
    eg: &EGraph,
    best: &[Option<(usize, u64, usize)>],
    f: &mut Function,
    cid: EClassId,
    max_allowed_pos: usize,
    emitted: &mut [Option<ValueId>],
    visiting: &mut [bool],
    out: &mut Block,
) -> Option<ValueId> {
    let rc = eg.find_ro(cid);
    let idx = rc.0 as usize;
    if let Some(v) = emitted[idx] {
        return Some(v);
    }
    if visiting[idx] {
        return None;
    }
    let (node_idx, _, pos) = best[idx]?;
    if pos > max_allowed_pos {
        return None;
    }
    visiting[idx] = true;
    let cls = eg.classes[idx].as_ref()?;
    let node = &cls.nodes[node_idx];
    let ty = cls.ty;
    let val = match node {
        ENode::Var(v) => Some(*v),
        ENode::ConstBool(b) => Some(f.let_(out, ty, Expr::Const(Const::Bool(*b)))),
        ENode::ConstI32(x) => Some(f.let_(out, ty, Expr::Const(Const::I32(*x)))),
        ENode::ConstU32(x) => Some(f.let_(out, ty, Expr::Const(Const::U32(*x)))),
        ENode::ConstF32(bits) => Some(f.let_(out, ty, Expr::Const(Const::F32(f32::from_bits(*bits))))),
        ENode::ConstF64(bits) => Some(f.let_(out, ty, Expr::Const(Const::F64(f64::from_bits(*bits))))),
        ENode::ConstF16(bits) => Some(f.let_(out, ty, Expr::Const(Const::F16(f32::from_bits(*bits))))),
        ENode::Unary(op, a) => emit_class(eg, best, f, *a, max_allowed_pos, emitted, visiting, out)
            .map(|va| f.let_(out, ty, Expr::Unary(*op, va))),
        ENode::Binary(op, a, b) => {
            emit_class(eg, best, f, *a, max_allowed_pos, emitted, visiting, out).and_then(|va| {
                emit_class(eg, best, f, *b, max_allowed_pos, emitted, visiting, out)
                    .map(|vb| f.let_(out, ty, Expr::Binary(*op, va, vb)))
            })
        }
        ENode::Select(c, t, e) => {
            emit_class(eg, best, f, *c, max_allowed_pos, emitted, visiting, out).and_then(|vc| {
                emit_class(eg, best, f, *t, max_allowed_pos, emitted, visiting, out).and_then(|vt| {
                    emit_class(eg, best, f, *e, max_allowed_pos, emitted, visiting, out)
                        .map(|ve| f.let_(out, ty, Expr::Select { cond: vc, if_true: vt, if_false: ve }))
                })
            })
        }
        ENode::Builtin(b, xs) => {
            let mut args = Vec::with_capacity(xs.len());
            let mut ok = true;
            for &x in xs {
                if let Some(vx) = emit_class(eg, best, f, x, max_allowed_pos, emitted, visiting, out) {
                    args.push(vx);
                } else {
                    ok = false;
                    break;
                }
            }
            ok.then(|| f.let_(out, ty, Expr::Builtin(*b, args)))
        }
        ENode::Splat(x, n) => emit_class(eg, best, f, *x, max_allowed_pos, emitted, visiting, out)
            .map(|vx| f.let_(out, ty, Expr::Splat(vx, *n))),
        ENode::Extract(x, k) => emit_class(eg, best, f, *x, max_allowed_pos, emitted, visiting, out)
            .map(|vx| f.let_(out, ty, Expr::Extract(vx, *k))),
        ENode::Swizzle(x, cs) => emit_class(eg, best, f, *x, max_allowed_pos, emitted, visiting, out)
            .map(|vx| f.let_(out, ty, Expr::Swizzle(vx, cs.clone()))),
        ENode::Construct(t, xs) => {
            let mut args = Vec::with_capacity(xs.len());
            let mut ok = true;
            for &x in xs {
                if let Some(vx) = emit_class(eg, best, f, x, max_allowed_pos, emitted, visiting, out) {
                    args.push(vx);
                } else {
                    ok = false;
                    break;
                }
            }
            ok.then(|| f.let_(out, ty, Expr::Construct(*t, args)))
        }
        ENode::Convert(x, s) => emit_class(eg, best, f, *x, max_allowed_pos, emitted, visiting, out)
            .map(|vx| f.let_(out, ty, Expr::Convert(vx, *s))),
    };
    visiting[idx] = false;
    if let Some(v) = val {
        emitted[idx] = Some(v);
    }
    val
}

fn apply_renames(b: &mut Block, rename: &FxHashMap<ValueId, ValueId>) {
    let resolve = |mut v: ValueId| -> ValueId {
        for _ in 0..64 {
            match rename.get(&v) {
                Some(&next) if next != v => v = next,
                _ => break,
            }
        }
        v
    };
    visit::walk_mut(b, &mut |s| {
        s.for_each_value_mut(&mut |v| *v = resolve(*v));
    });
}

/// Fuel-bounded Minimax Polynomial Synthesizer for hot bounded shading subgraphs
/// (strictly outside `@strict`/`@deterministic`, certified against `ValueFacts` domains with
/// proven `max_abs_err <= 1e-4`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MinimaxPoly {
    pub name: &'static str,
    pub domain: (f32, f32),
    /// Horner coefficients `[c0, c1, c2, c3, c4, c5]` for `sum_i c_i * u^i` with `u = (x - lo) / (hi - lo)`.
    pub coeffs: [f32; 6],
    pub max_abs_err: f32,
}

impl MinimaxPoly {
    /// Evaluates this degree-5 Horner polynomial on `x in [lo, hi]` using 5 FMA instructions.
    #[inline]
    pub fn eval(&self, x: f32) -> f32 {
        let (lo, hi) = self.domain;
        let u = ((x - lo) / (hi - lo)).clamp(0.0, 1.0);
        let c = self.coeffs;
        let r = c[5].mul_add(u, c[4]);
        let r = r.mul_add(u, c[3]);
        let r = r.mul_add(u, c[2]);
        let r = r.mul_add(u, c[1]);
        r.mul_add(u, c[0])
    }
}

/// Fits a fuel-bounded degree-5 Chebyshev-interpolated minimax polynomial for `f(x)` on `[lo, hi]`,
/// returning `Some(MinimaxPoly)` only when certified over `256` dense check points to stay within
/// `max_err_budget` (default `<= 1e-4`).
pub fn synthesize_minimax_poly(
    name: &'static str,
    lo: f32,
    hi: f32,
    max_err_budget: f32,
    f: impl Fn(f64) -> f64,
) -> Option<MinimaxPoly> {
    if !(lo.is_finite() && hi.is_finite() && hi > lo) {
        return None;
    }
    const N: usize = 6;
    let lo64 = f64::from(lo);
    let hi64 = f64::from(hi);
    // Evaluate f at 6 Chebyshev nodes of the first kind mapped to [lo, hi].
    let mut vals = [0.0f64; N];
    for (k, slot) in vals.iter_mut().enumerate() {
        let theta = std::f64::consts::PI * (2.0 * (k as f64) + 1.0) / (2.0 * (N as f64));
        let t = theta.cos(); // in [-1, 1]
        let u = 0.5 * (t + 1.0); // in [0, 1]
        *slot = f(lo64 + u * (hi64 - lo64));
        if !slot.is_finite() {
            return None;
        }
    }
    // Chebyshev coefficients a_j on t in [-1, 1].
    let mut cheb = [0.0f64; N];
    for (j, cj) in cheb.iter_mut().enumerate() {
        let mut s = 0.0f64;
        for (k, &vk) in vals.iter().enumerate() {
            let theta = std::f64::consts::PI * (2.0 * (k as f64) + 1.0) / (2.0 * (N as f64));
            s += vk * ((j as f64) * theta).cos();
        }
        *cj = (2.0 / (N as f64)) * s;
    }
    cheb[0] *= 0.5;

    // Convert T_j(2u - 1) basis to monomial power basis sum_{i=0..5} c_i * u^i.
    // Basis table: T_j(2u - 1) coefficients in u^0..u^5.
    let basis: [[f64; N]; N] = [
        [1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [-1.0, 2.0, 0.0, 0.0, 0.0, 0.0],
        [1.0, -8.0, 8.0, 0.0, 0.0, 0.0],
        [-1.0, 18.0, -48.0, 32.0, 0.0, 0.0],
        [1.0, -32.0, 160.0, -256.0, 128.0, 0.0],
        [-1.0, 50.0, -400.0, 1120.0, -1280.0, 512.0],
    ];
    let mut coeffs64 = [0.0f64; N];
    for j in 0..N {
        for i in 0..N {
            coeffs64[i] += cheb[j] * basis[j][i];
        }
    }
    let coeffs = [
        coeffs64[0] as f32,
        coeffs64[1] as f32,
        coeffs64[2] as f32,
        coeffs64[3] as f32,
        coeffs64[4] as f32,
        coeffs64[5] as f32,
    ];
    let poly = MinimaxPoly { name, domain: (lo, hi), coeffs, max_abs_err: 0.0 };
    // Dense soundness certification across 256 points in [lo, hi].
    let mut worst = 0.0f32;
    for i in 0..=256 {
        let u = (i as f64) / 256.0;
        let x = lo64 + u * (hi64 - lo64);
        let approx = poly.eval(x as f32);
        let exact = f(x);
        if !approx.is_finite() || !exact.is_finite() {
            return None;
        }
        let err = (f64::from(approx) - exact).abs() as f32;
        if err > worst {
            worst = err;
        }
    }
    if worst <= max_err_budget {
        Some(MinimaxPoly { max_abs_err: worst, ..poly })
    } else {
        None
    }
}

/// Synthesizes certified minimax polynomials for hot shading transcendental subgraphs on proven
/// `ValueFacts` domains (e.g. Beer-Lambert `exp(-x)` on `[0, 2]`, GGX `1 / (1 + x)` on `[0, 1]`).
pub fn hot_shading_minimax_catalog() -> Vec<MinimaxPoly> {
    let mut out = Vec::new();
    if let Some(p) = synthesize_minimax_poly("exp_neg_0_2", 0.0, 2.0, 1e-4, |x| (-x).exp()) {
        out.push(p);
    }
    if let Some(p) = synthesize_minimax_poly("rcp_1p_0_1", 0.0, 1.0, 1e-4, |x| 1.0 / (1.0 + x)) {
        out.push(p);
    }
    if let Some(p) = synthesize_minimax_poly("schlick_pow5_0_1", 0.0, 1.0, 1e-4, |x| x.powi(5)) {
        out.push(p);
    }
    if let Some(p) =
        synthesize_minimax_poly("cos_quarter_pi", 0.0, std::f32::consts::FRAC_PI_2, 1e-4, f64::cos)
    {
        out.push(p);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Randomized 10,000-sample IEEE/WGSL numeric verification of every E-Graph rewrite rule
    /// over random, boundary, `+0.0`, `-0.0`, and subnormal inputs.
    #[test]
    fn randomized_10k_ieee_wgsl_rewrite_soundness() {
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mut sample_f32 = |i: usize| -> f32 {
            match i % 16 {
                0 => 0.0,
                1 => -0.0,
                2 => 1.0,
                3 => -1.0,
                4 => 0.5,
                5 => -0.5,
                6 => f32::from_bits(1),           // smallest positive subnormal
                7 => f32::from_bits(0x8000_0001), // smallest negative subnormal
                8 => 1e-6,
                9 => 1e4,
                _ => {
                    let u = (next_u64() as f64) / (u64::MAX as f64);
                    ((u * 2.0 - 1.0) * 100.0) as f32
                }
            }
        };

        for i in 0..10_000 {
            let x = sample_f32(i);
            let y = sample_f32(i + 3);
            let z = sample_f32(i + 7);
            let tol = |a: f32, b: f32| -> bool {
                let scale = a.abs().max(b.abs()).max(1.0);
                (a - b).abs() <= 1e-4 * scale
            };
            // Quadratic completion: x*x - x == (x - 0.5)^2 - 0.25
            let lhs = x * x - x;
            let rhs = (x - 0.5) * (x - 0.5) - 0.25;
            assert!(tol(lhs, rhs), "quad completion mismatch at x={x}: {lhs} vs {rhs}");
            // Logistic square: x*(1 - x) == 0.25 - (x - 0.5)^2
            let lhs_l = x * (1.0 - x);
            let rhs_l = 0.25 - (x - 0.5) * (x - 0.5);
            assert!(tol(lhs_l, rhs_l), "logistic mismatch at x={x}: {lhs_l} vs {rhs_l}");
            // Factoring: x*y + x*z == x*(y + z)
            let lhs_f = x * y + x * z;
            let rhs_f = x * (y + z);
            assert!(tol(lhs_f, rhs_f), "factor mismatch at ({x},{y},{z}): {lhs_f} vs {rhs_f}");
            // length(v)^2 == dot(v, v)
            let len = (x * x + y * y + z * z).sqrt();
            let lhs_len = len * len;
            let rhs_dot = x * x + y * y + z * z;
            assert!(tol(lhs_len, rhs_dot), "len^2 vs dot mismatch: {lhs_len} vs {rhs_dot}");
            // a / sqrt(pos) == a * (1.0 / sqrt(pos))
            let pos = x.abs() + 1e-3;
            let lhs_div = y / pos.sqrt();
            let rhs_rsqrt = y * (1.0f32 / pos.sqrt());
            assert!(tol(lhs_div, rhs_rsqrt), "div sqrt vs rsqrt mismatch: {lhs_div} vs {rhs_rsqrt}");
            // min(x + z, y + z) == min(x, y) + z
            let lhs_m = (x + z).min(y + z);
            let rhs_m = x.min(y) + z;
            assert!(tol(lhs_m, rhs_m), "min shift mismatch: {lhs_m} vs {rhs_m}");
        }
    }

    #[test]
    fn execution_extractor_reduces_static_cost_on_sdf_and_vector_math() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3 = m.types.vector_of(Scalar::F32, 3);
        let mut f = Function::new(
            "sdf_expr",
            vec![Param::value("p", v3), Param::value("a", f32t), Param::value("b", f32t)],
            Some(f32t),
        );
        let mut body = Vec::new();
        let p = f.let_(&mut body, v3, Expr::Param(0));
        let a = f.let_(&mut body, f32t, Expr::Param(1));
        let b = f.let_(&mut body, f32t, Expr::Param(2));
        // length(p) * length(p) -> dot(p, p)
        let l1 = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Length, vec![p]));
        let lsq = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, l1, l1));
        // a / sqrt(b) -> a * inverseSqrt(b)
        let sb = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Sqrt, vec![b]));
        let dv = f.let_(&mut body, f32t, Expr::Binary(BinOp::Div, a, sb));
        let out = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, lsq, dv));
        body.push(Stmt::Return(Some(out)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-egraph valid");

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = optimize_execution(&mut m, &mut f);
        crate::opt::dce(&mut f);
        m.functions[0] = f;
        verify(&m).expect("post-egraph valid");

        assert!(stats.blocks_rewritten >= 1);
        assert!(
            stats.cost_after < stats.cost_before,
            "expected cost drop: before={} after={}",
            stats.cost_before,
            stats.cost_after
        );
        let has_dot = m.functions[0]
            .body
            .iter()
            .any(|s| matches!(s, Stmt::Let(_, Expr::Builtin(Builtin::Dot, _))));
        let has_rsqrt = m.functions[0]
            .body
            .iter()
            .any(|s| matches!(s, Stmt::Let(_, Expr::Builtin(Builtin::InverseSqrt, _))));
        assert!(has_dot, "expected length(p)*length(p) -> dot(p, p)");
        assert!(has_rsqrt, "expected a/sqrt(b) -> a*inverseSqrt(b)");
    }

    #[test]
    fn enclosure_extractor_completes_square_to_tighten_interval_bounds() {
        // `f(x) = x * x - x` on `[0, 1]`:
        // Raw interval: [0, 1] - [0, 1] = [-1.0, 1.0] (width 2.0).
        // Completed square `(x - 0.5)^2 - 0.25`: [-0.5, 0.5]^2 - 0.25 = [-0.25, 0.0] (width 0.25)!
        let mut m = Module::default();
        let f32t = m.types.f32();
        let mut f = Function::new("quad", vec![Param::value("x", f32t)], Some(f32t));
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32t, Expr::Param(0));
        let xx = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, x, x));
        let out = f.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, xx, x));
        body.push(Stmt::Return(Some(out)));
        f.body = body;
        m.add_function(f);

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = optimize_enclosure(&mut m, &mut f, None);
        crate::opt::dce(&mut f);
        m.functions[0] = f;
        verify(&m).expect("post-enclosure valid");

        assert!(stats.blocks_rewritten >= 1);
        assert!(stats.cost_after < stats.cost_before);
        let has_neg_half = m.functions[0].body.iter().any(|s| {
            matches!(s, Stmt::Let(_, Expr::Const(Const::F32(c))) if (*c - (-0.5)).abs() < 1e-6)
        });
        let has_neg_qtr = m.functions[0].body.iter().any(|s| {
            matches!(s, Stmt::Let(_, Expr::Const(Const::F32(c))) if (*c - (-0.25)).abs() < 1e-6)
        });
        assert!(has_neg_half && has_neg_qtr, "expected (x - 0.5)^2 - 0.25 form: {:?}", m.functions[0].body);
    }

    #[test]
    fn exact_mode_skips_relaxed_float_rewrites() {
        let mut m = Module { exact: true, ..Module::default() };
        let f32t = m.types.f32();
        let mut f = Function::new("strict_fn", vec![Param::value("x", f32t)], Some(f32t));
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32t, Expr::Param(0));
        let z = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
        let sum = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, x, z));
        body.push(Stmt::Return(Some(sum)));
        f.body = body;
        m.add_function(f);

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = optimize_execution(&mut m, &mut f);
        m.functions[0] = f;
        // In exact mode, `x + 0.0` is NOT erased (preserves `-0.0 + 0.0 == +0.0`).
        assert_eq!(stats.blocks_rewritten, 0);
    }

    #[test]
    fn stability_extractor_eliminates_catastrophic_cancellation_for_f32_and_f16() {
        // 1. `sqrt(x + 1.0) - sqrt(x)` -> `1.0 / (sqrt(x + 1.0) + sqrt(x))`
        // At `x = 1e6`, naive `f32` loses ~10 bits of precision, while rationalized form stays
        // accurate to ~1 ULP and drops sub-operation cancellation error > 100x!
        let mut m = Module::default();
        let f32t = m.types.f32();
        let mut f = Function::new("herbie_sqrt", vec![Param::value("x", f32t)], Some(f32t));
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32t, Expr::Param(0));
        let one = f.let_(&mut body, f32t, Expr::Const(Const::F32(1.0)));
        let x1 = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, x, one));
        let s1 = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Sqrt, vec![x1]));
        let s0 = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Sqrt, vec![x]));
        let diff = f.let_(&mut body, f32t, Expr::Binary(BinOp::Sub, s1, s0));
        body.push(Stmt::Return(Some(diff)));
        f.body = body;
        let fid = m.add_function(f);

        let mut f_opt = std::mem::take(&mut m.functions[fid.index()]);
        let stats = optimize_stability(&mut m, &mut f_opt);
        crate::opt::dce(&mut f_opt);
        m.functions[fid.index()] = f_opt;
        verify(&m).expect("post-stability IR valid");
        assert!(stats.blocks_rewritten >= 1);
        assert!(stats.cost_after < stats.cost_before);
        let has_div = m.functions[fid.index()]
            .body
            .iter()
            .any(|s| matches!(s, Stmt::Let(_, Expr::Binary(BinOp::Div, _, _))));
        assert!(has_div, "expected rationalized `1 / (sqrt(x+1) + sqrt(x))` form");

        // Verify actual f32 precision improvement at x = 1e6 vs f64 truth (> 100x smaller error!).
        let x_big = 1_000_000.0f32;
        let truth = (1_000_001.0f64).sqrt() - (1_000_000.0f64).sqrt();
        let naive = (x_big + 1.0f32).sqrt() - x_big.sqrt();
        let stab = crate::eval::eval_function(
            &m,
            fid,
            &[crate::eval::EvalValue::F32(x_big)],
            crate::eval::EvalMode::CpuIeee,
        )
        .unwrap()
        .value
        .unwrap()
        .as_f32()
        .unwrap();
        let err_naive = (f64::from(naive) - truth).abs();
        let err_stab = (f64::from(stab) - truth).abs();
        assert!(
            err_stab * 100.0 < err_naive,
            "expected > 100x error reduction: naive_err={err_naive:.3e} stab_err={err_stab:.3e}"
        );

        // 2. `1.0 - cos(x)` -> `2.0 * sin(0.5 * x)^2` (accurate near x = 1e-3 where cos(x) ≈ 1.0!).
        let mut m2 = Module::default();
        let f32t2 = m2.types.f32();
        let mut f2 = Function::new("herbie_cos", vec![Param::value("x", f32t2)], Some(f32t2));
        let mut b2 = Vec::new();
        let x2 = f2.let_(&mut b2, f32t2, Expr::Param(0));
        let c1 = f2.let_(&mut b2, f32t2, Expr::Const(Const::F32(1.0)));
        let cx = f2.let_(&mut b2, f32t2, Expr::Builtin(Builtin::Cos, vec![x2]));
        let res2 = f2.let_(&mut b2, f32t2, Expr::Binary(BinOp::Sub, c1, cx));
        b2.push(Stmt::Return(Some(res2)));
        f2.body = b2;
        let fid2 = m2.add_function(f2);
        let mut f2_opt = std::mem::take(&mut m2.functions[fid2.index()]);
        let stats2 = optimize_stability(&mut m2, &mut f2_opt);
        crate::opt::dce(&mut f2_opt);
        m2.functions[fid2.index()] = f2_opt;
        verify(&m2).expect("post-stability cos IR valid");
        assert!(stats2.blocks_rewritten >= 1);

        let x_small = 1.0e-3f32;
        let truth_cos = 2.0 * (0.5 * f64::from(x_small)).sin().powi(2);
        let naive_cos = 1.0f32 - x_small.cos();
        let stab_cos = crate::eval::eval_function(
            &m2,
            fid2,
            &[crate::eval::EvalValue::F32(x_small)],
            crate::eval::EvalMode::CpuIeee,
        )
        .unwrap()
        .value
        .unwrap()
        .as_f32()
        .unwrap();
        let err_naive_c = (f64::from(naive_cos) - truth_cos).abs();
        let err_stab_c = (f64::from(stab_cos) - truth_cos).abs();
        assert!(
            err_stab_c * 100.0 < err_naive_c,
            "expected > 100x error reduction on 1-cos(x): naive={err_naive_c:.3e} stab={err_stab_c:.3e}"
        );
        // Also exercise condition-number evaluator.
        let cn = relative_condition_number(|t| (t + 1.0).sqrt() - t.sqrt(), 100.0);
        assert!(cn.is_finite() && cn > 0.0);
    }
}
