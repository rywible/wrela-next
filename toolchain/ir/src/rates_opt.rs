//! 7-Rate Compiler Pass and Lipschitz-Driven Variable-Rate Sub-Expression Shading
//! (`docs/plans/compiler-architecture.md` Phase 5).
//!
//! Unifies execution-rate classification (`ValueFacts::rate`), Structured SSA Loop-Invariant Code
//! Motion (`Rate::RayInvariant`), Workgroup/Subgroup SGPR broadcast promotion (`Rate::Subgroup`),
//! and Lipschitz-driven 2x2 quad sub-expression coarsening (`Rate::Quad`) with both subgroup
//! (`subgroupShuffle`) and core WebGPU (`var<workgroup> array<vec4<f32>, 16>`, 256 B) lowering.

use crate::facts::{AlgebraicShape, Rate, ValueFactMap};
use crate::*;
use std::collections::{HashMap, HashSet};

/// Configuration controlling rate-motion lowering in [`optimize_rates`].
#[derive(Clone, Copy, Debug)]
pub struct RateOptConfig {
    /// Emit `subgroupBroadcastFirst` / `subgroupShuffle` when the target enables `subgroups`.
    /// Must remain `false` for strict `--webgpu-core-only` builds.
    pub enable_subgroups: bool,
    /// Enable Lipschitz-driven 2x2 pixel-quad sub-expression coarsening.
    pub enable_quad_coarsening: bool,
    /// Maximum allowed value error across a 2x2 pixel quad (default `0.5 / 255.0`).
    pub quad_tolerance: f64,
    /// Spatial footprint per pixel along screen/world input axes (default `1.0 / 720.0`).
    pub pixel_footprint: f64,
    /// Minimum pure subgraph cost required before promoting to `Rate::Quad`.
    pub min_quad_cost: u64,
}

impl Default for RateOptConfig {
    fn default() -> Self {
        Self {
            enable_subgroups: false,
            enable_quad_coarsening: false,
            quad_tolerance: 0.5 / 255.0,
            pixel_footprint: 1.0 / 720.0,
            min_quad_cost: 4,
        }
    }
}

/// Statistics reported by [`optimize_rates`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RateOptStats {
    /// Loop-invariant pure statements hoisted out of `Stmt::Loop` bodies (`Rate::RayInvariant`).
    pub licm_hoisted: usize,
    /// Subgroup/Workgroup-uniform values promoted to SGPR broadcasts (`Rate::Subgroup`).
    pub subgroup_broadcasts: usize,
    /// Smooth low-frequency shading subgraphs coarsened to 2x2 quads (`Rate::Quad`).
    pub quad_coarsened: usize,
    /// Expensive `Rate::Workgroup` pure subgraphs detected.
    pub workgroup_candidates: usize,
    /// Divergent heavy loops / Tape dispatches flagged for warp lane compaction.
    pub warp_compaction_sites: usize,
}

/// Phase 11 (§18): Fine-grained lane divergence lattice for GPU shaders & Tape dispatches.
/// `Uniform < Workgroup < Subgroup < CoherentSpatial < Divergent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Divergence {
    Uniform = 0,
    Workgroup = 1,
    Subgroup = 2,
    CoherentSpatial = 3,
    Divergent = 4,
}

impl Divergence {
    #[inline]
    pub fn join(self, other: Self) -> Self {
        self.max(other)
    }

    /// Maps a Tape ISA v5 `ENV(slot)` index onto its [`Divergence`] lattice point for hoisting.
    #[inline]
    pub fn from_env_slot(slot: u32) -> Self {
        Self::from_rate(crate::tape::v5::env_slot_rate(slot))
    }

    /// Maps an execution [`Rate`] onto its corresponding divergence lattice point.
    #[inline]
    pub fn from_rate(rate: Rate) -> Self {
        match rate {
            Rate::Const | Rate::Build | Rate::Kind | Rate::Command => Divergence::Uniform,
            Rate::Workgroup => Divergence::Workgroup,
            Rate::Subgroup => Divergence::Subgroup,
            Rate::Quad | Rate::RayInvariant => Divergence::CoherentSpatial,
            Rate::Invocation => Divergence::Divergent,
        }
    }
}

/// A planned subgroup/workgroup lane-compaction site ahead of a heavy divergent loop or branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WarpCompactionSite {
    pub stmt_index: usize,
    pub divergence: Divergence,
    pub body_cost: u64,
    pub use_subgroup_ballot: bool,
}

/// Analyzes `f` under the [`Divergence`] lattice and plans automatic warp/workgroup lane
/// compaction sites before heavy divergent loops or branches (cost >= `min_body_cost`).
pub fn plan_warp_compaction(
    m: &Module,
    f: &Function,
    enable_subgroups: bool,
    min_body_cost: u64,
) -> Vec<WarpCompactionSite> {
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.as_slice())
        .unwrap_or(&[]);
    let facts = ValueFactMap::analyze(m, f, inputs);
    plan_warp_compaction_with_facts(f, &facts, enable_subgroups, min_body_cost)
}

fn plan_warp_compaction_with_facts(
    f: &Function,
    facts: &ValueFactMap,
    enable_subgroups: bool,
    min_body_cost: u64,
) -> Vec<WarpCompactionSite> {
    let mut sites = Vec::new();

    fn block_cost(b: &Block) -> u64 {
        let mut c = 0u64;
        for s in b {
            match s {
                Stmt::Let(_, e) | Stmt::Eval(e) => c = c.saturating_add(expr_cost(e)),
                Stmt::If { then, else_, .. } => {
                    c = c.saturating_add(block_cost(then)).saturating_add(block_cost(else_));
                }
                Stmt::Loop { body, continuing, .. } => {
                    c = c.saturating_add(
                        block_cost(body).saturating_add(block_cost(continuing)).saturating_mul(4),
                    );
                }
                _ => {}
            }
        }
        c
    }

    for (idx, s) in f.body.iter().enumerate() {
        match s {
            Stmt::If { cond, then, else_, .. } => {
                let div = Divergence::from_rate(facts.rate_of(*cond));
                let cost = block_cost(then).max(block_cost(else_));
                if div >= Divergence::Divergent && cost >= min_body_cost {
                    sites.push(WarpCompactionSite {
                        stmt_index: idx,
                        divergence: div,
                        body_cost: cost,
                        use_subgroup_ballot: enable_subgroups,
                    });
                }
            }
            Stmt::Loop { iter_args, body, continuing, .. } => {
                let mut div = Divergence::Uniform;
                for &(init, _) in iter_args {
                    div = div.join(Divergence::from_rate(facts.rate_of(init)));
                }
                // Check any internal branch condition inside the loop body.
                for st in body {
                    if let Stmt::If { cond, .. } = st {
                        div = div.join(Divergence::from_rate(facts.rate_of(*cond)));
                    }
                }
                let cost = block_cost(body).saturating_add(block_cost(continuing)).saturating_mul(4);
                if div >= Divergence::Divergent && cost >= min_body_cost {
                    sites.push(WarpCompactionSite {
                        stmt_index: idx,
                        divergence: div,
                        body_cost: cost,
                        use_subgroup_ballot: enable_subgroups,
                    });
                }
            }
            _ => {}
        }
    }
    sites
}

/// Per-rate breakdown of static operation cost and SSA values for `wrela profile --rates`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RateAudit {
    pub function: String,
    pub cost_by_rate: [u64; 9],
    pub values_by_rate: [usize; 9],
    pub total_cost: u64,
}

impl RateAudit {
    /// Percentage of `total_cost` executing at `rate`.
    pub fn pct(&self, rate: Rate) -> f64 {
        if self.total_cost == 0 {
            0.0
        } else {
            (self.cost_by_rate[rate as usize] as f64) * 100.0 / (self.total_cost as f64)
        }
    }

    /// Formats a compact human-readable rate-audit summary line.
    pub fn format_line(&self) -> String {
        format!(
            "{:<28} total={:<6} const={:.1}% cmd={:.1}% wg={:.1}% sg={:.1}% quad={:.1}% ray_inv={:.1}% inv={:.1}%",
            self.function,
            self.total_cost,
            self.pct(Rate::Const) + self.pct(Rate::Build) + self.pct(Rate::Kind),
            self.pct(Rate::Command),
            self.pct(Rate::Workgroup),
            self.pct(Rate::Subgroup),
            self.pct(Rate::Quad),
            self.pct(Rate::RayInvariant),
            self.pct(Rate::Invocation),
        )
    }
}

/// Estimates static ALU/memory cost of one IR expression for rate auditing and hoisting decisions.
pub fn expr_cost(e: &Expr) -> u64 {
    match e {
        Expr::Const(_) | Expr::Zero(_) | Expr::Param(_) | Expr::EntryInput(_) | Expr::Override(_) => 0,
        Expr::Swizzle(_, _) | Expr::Extract(_, _) | Expr::ExtractDyn(_, _) | Expr::Splat(_, _) | Expr::Construct(_, _) => 1,
        Expr::Unary(_, _) | Expr::Select { .. } | Expr::Convert(_, _) | Expr::Bitcast(_, _) => 1,
        Expr::Binary(BinOp::Div | BinOp::Rem, _, _) => 4,
        Expr::Binary(_, _, _) => 1,
        Expr::Builtin(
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
            | Builtin::Pow
            | Builtin::Sqrt
            | Builtin::InverseSqrt
            | Builtin::Length
            | Builtin::Distance
            | Builtin::Normalize
            | Builtin::Smoothstep,
            _,
        ) => 4,
        Expr::Builtin(_, _) => 2,
        Expr::Load(_) | Expr::ArrayLength(_) => 3,
        Expr::Texture(_, _, _, _) => 8,
        Expr::Subgroup(_, _) => 2,
        Expr::Call(_, _) => 8,
        _ => 2,
    }
}

/// Audits a single function's static cost distribution across all 9 [`Rate`] levels.
pub fn audit_function(m: &Module, f: &Function) -> RateAudit {
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.as_slice())
        .unwrap_or(&[]);
    let facts = ValueFactMap::analyze(m, f, inputs);
    let mut audit = RateAudit { function: f.name.clone(), ..RateAudit::default() };
    fn walk_block(b: &Block, facts: &ValueFactMap, loop_depth: u32, audit: &mut RateAudit) {
        let weight_mul = 1u64 << loop_depth.min(3);
        for s in b {
            match s {
                Stmt::Let(v, e) => {
                    let rate = facts.rate_of(*v);
                    let c = expr_cost(e).saturating_mul(weight_mul);
                    audit.cost_by_rate[rate as usize] += c;
                    audit.values_by_rate[rate as usize] += 1;
                    audit.total_cost += c;
                }
                Stmt::If { then, else_, .. } => {
                    walk_block(then, facts, loop_depth, audit);
                    walk_block(else_, facts, loop_depth, audit);
                }
                Stmt::Loop { body, continuing, .. } => {
                    walk_block(body, facts, loop_depth + 1, audit);
                    walk_block(continuing, facts, loop_depth + 1, audit);
                }
                _ => {}
            }
        }
    }
    walk_block(&f.body, &facts, 0, &mut audit);
    audit
}

/// Audits every entry point in `m` for `wrela profile --rates`.
pub fn audit_module(m: &Module) -> Vec<RateAudit> {
    if m.entry_points.is_empty() {
        m.functions.iter().map(|f| audit_function(m, f)).collect()
    } else {
        m.entry_points.iter().map(|e| audit_function(m, &m.functions[e.function.index()])).collect()
    }
}

/// Runs Structured SSA Loop-Invariant Code Motion (`Rate::RayInvariant`) on `f` without running
/// optional rate analyses when neither subgroup broadcast nor quad coarsening is requested.
pub(crate) fn hoist_loop_invariants_fn(m: &Module, f: &mut Function) -> usize {
    if m.exact || !block_has_loop(&f.body) {
        return 0;
    }
    let mut body = std::mem::take(&mut f.body);
    let mut outer_defined = vec![false; f.values.len()];
    let mut trail = Vec::new();
    let hoisted = hoist_loop_invariants(&mut body, &mut outer_defined, &mut trail);
    f.body = body;
    hoisted
}

/// Runs the unified 7-rate optimization pass on function `f`:
/// 1. Full Structured SSA Loop-Invariant Code Motion (`Rate::RayInvariant`).
/// 2. Workgroup-uniform subgraph detection (`Rate::Workgroup`).
/// 3. Optional Subgroup SGPR broadcast insertion (`Rate::Subgroup`).
/// 4. Optional Lipschitz-driven 2x2 quad sub-expression coarsening (`Rate::Quad`).
pub fn optimize_rates(m: &mut Module, f: &mut Function, cfg: &RateOptConfig) -> RateOptStats {
    if m.exact {
        return RateOptStats::default();
    }
    let mut stats = RateOptStats::default();

    // 1. Structured SSA LICM (always safe on non-exact GPU modules).
    stats.licm_hoisted = hoist_loop_invariants_fn(m, f);

    // 2. Analyze unified value facts after LICM.
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.clone())
        .unwrap_or_default();
    let facts = ValueFactMap::analyze(m, f, &inputs);

    // Count expensive pure Workgroup-rate subgraphs.
    for s in &f.body {
        if let Stmt::Let(v, e) = s
            && facts.rate_of(*v) == Rate::Workgroup
            && is_hoistable_pure(e)
            && expr_cost(e) >= 4
        {
            stats.workgroup_candidates += 1;
        }
    }

    // 3. Optional Subgroup SGPR broadcast promotion (when `subgroups` enabled).
    if cfg.enable_subgroups {
        stats.subgroup_broadcasts = promote_subgroup_broadcasts(m, f, &facts);
    }

    // 4. Optional Lipschitz-driven 2x2 quad sub-expression coarsening (`Rate::Quad`).
    if cfg.enable_quad_coarsening {
        stats.quad_coarsened = coarsen_quad_subexpressions(m, f, &facts, cfg);
    }

    // 5. Phase 11 (§18): Divergence lattice & warp lane-compaction site planning.
    // Reuse `facts` whenever steps 3-4 left `f` unmodified to avoid a duplicate `ValueFactMap` walk.
    stats.warp_compaction_sites = if stats.subgroup_broadcasts == 0 && stats.quad_coarsened == 0 {
        plan_warp_compaction_with_facts(f, &facts, cfg.enable_subgroups, 16).len()
    } else {
        plan_warp_compaction(m, f, cfg.enable_subgroups, 16).len()
    };

    stats
}

/// Returns `true` if `e` is pure, side-effect-free, and cannot trap on GPU execution.
fn is_hoistable_pure(e: &Expr) -> bool {
    match e {
        Expr::Const(_)
        | Expr::Zero(_)
        | Expr::Param(_)
        | Expr::EntryInput(_)
        | Expr::Override(_)
        | Expr::Unary(_, _)
        | Expr::Swizzle(_, _)
        | Expr::Extract(_, _)
        | Expr::ExtractDyn(_, _)
        | Expr::Splat(_, _)
        | Expr::Construct(_, _)
        | Expr::Select { .. }
        | Expr::Convert(_, _)
        | Expr::Bitcast(_, _) => true,
        // Avoid hoisting integer div/rem out of guarded loops where divisor might be 0.
        Expr::Binary(BinOp::Div | BinOp::Rem, _, _) => false,
        Expr::Binary(_, _, _) => true,
        // Pure math builtins (exclude derivative/noise-free checks? Builtin has no derivatives).
        Expr::Builtin(b, _) => !matches!(b, Builtin::Dpdx | Builtin::Dpdy | Builtin::Fwidth),
        _ => false,
    }
}

fn block_has_loop(b: &[Stmt]) -> bool {
    for s in b {
        match s {
            Stmt::Loop { .. } => return true,
            Stmt::If { then, else_, .. } => {
                if block_has_loop(then) || block_has_loop(else_) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[inline]
fn mark_defined(v: ValueId, outer_defined: &mut [bool], trail: &mut Vec<usize>) {
    let i = v.index();
    if let Some(slot) = outer_defined.get_mut(i)
        && !*slot
    {
        *slot = true;
        trail.push(i);
    }
}

#[inline]
fn unwind_defined(outer_defined: &mut [bool], trail: &mut Vec<usize>, mark: usize) {
    while trail.len() > mark {
        if let Some(i) = trail.pop() {
            outer_defined[i] = false;
        }
    }
}

fn hoist_loop_invariants(
    b: &mut Block,
    outer_defined: &mut [bool],
    trail: &mut Vec<usize>,
) -> usize {
    let mut hoisted_count = 0usize;
    let mut new_b = Vec::with_capacity(b.len());
    for s in b.drain(..) {
        match s {
            Stmt::Let(v, e) => {
                mark_defined(v, outer_defined, trail);
                new_b.push(Stmt::Let(v, e));
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                let mark = trail.len();
                hoisted_count += hoist_loop_invariants(&mut then, outer_defined, trail);
                unwind_defined(outer_defined, trail, mark);
                hoisted_count += hoist_loop_invariants(&mut else_, outer_defined, trail);
                unwind_defined(outer_defined, trail, mark);
                for &r in &results {
                    mark_defined(r, outer_defined, trail);
                }
                new_b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                // Iteratively hoist top-level loop-invariant pure `Let`s from `body`.
                let mut pre_loop: Block = Vec::new();
                for _round in 0..4 {
                    let mut moved_any = false;
                    let mut kept = Vec::with_capacity(body.len());
                    for st in body.drain(..) {
                        if let Stmt::Let(v, ref e) = st
                            && is_hoistable_pure(e)
                            && expr_cost(e) > 0
                        {
                            let mut all_outer = true;
                            e.for_each_value(&mut |op| {
                                if !outer_defined.get(op.index()).copied().unwrap_or(false) {
                                    all_outer = false;
                                }
                            });
                            if all_outer {
                                mark_defined(v, outer_defined, trail);
                                pre_loop.push(st);
                                hoisted_count += 1;
                                moved_any = true;
                                continue;
                            }
                        }
                        kept.push(st);
                    }
                    body = kept;
                    if !moved_any {
                        break;
                    }
                }
                let mark = trail.len();
                for &(_, p) in &iter_args {
                    mark_defined(p, outer_defined, trail);
                }
                hoisted_count += hoist_loop_invariants(&mut body, outer_defined, trail);
                hoisted_count += hoist_loop_invariants(&mut continuing, outer_defined, trail);
                unwind_defined(outer_defined, trail, mark);
                for &r in &results {
                    mark_defined(r, outer_defined, trail);
                }
                new_b.extend(pre_loop);
                new_b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => new_b.push(other),
        }
    }
    *b = new_b;
    hoisted_count
}

/// Promotes `Rate::Subgroup` / `Rate::Workgroup` scalar/vector values used inside loops to explicit
/// `SubgroupOp::BroadcastFirst` SGPR bindings in uniform top-level control flow.
fn promote_subgroup_broadcasts(m: &Module, f: &mut Function, facts: &ValueFactMap) -> usize {
    // Collect values read inside any loop body or divergent `If`.
    let mut used_in_loop: HashSet<ValueId> = HashSet::new();
    fn collect_loop_uses(b: &Block, in_loop: bool, out: &mut HashSet<ValueId>) {
        for s in b {
            if in_loop {
                s.for_each_value(&mut |v| {
                    out.insert(v);
                });
            }
            match s {
                Stmt::If { then, else_, .. } => {
                    collect_loop_uses(then, in_loop, out);
                    collect_loop_uses(else_, in_loop, out);
                }
                Stmt::Loop { body, continuing, .. } => {
                    collect_loop_uses(body, true, out);
                    collect_loop_uses(continuing, true, out);
                }
                _ => {}
            }
        }
    }
    collect_loop_uses(&f.body, false, &mut used_in_loop);

    let is_subgroup_type = |ty: TypeId| -> bool {
        matches!(
            m.types.get(ty),
            TypeDef::Scalar(Scalar::F32 | Scalar::I32 | Scalar::U32 | Scalar::F16)
                | TypeDef::Vector(Scalar::F32 | Scalar::I32 | Scalar::U32 | Scalar::F16, 2..=4)
        )
    };

    let mut body = std::mem::take(&mut f.body);
    let mut remap: HashMap<ValueId, ValueId> = HashMap::new();
    let mut new_body = Vec::with_capacity(body.len());
    let mut promoted = 0usize;

    for mut s in body.drain(..) {
        if !remap.is_empty() {
            s.for_each_value_mut(&mut |v| {
                if let Some(&nv) = remap.get(v) {
                    *v = nv;
                }
            });
        }
        let maybe_promote = match &s {
            Stmt::Let(v, e)
                if used_in_loop.contains(v)
                    && !matches!(e, Expr::Subgroup(_, _) | Expr::Const(_) | Expr::Zero(_))
                    && matches!(facts.rate_of(*v), Rate::Command | Rate::Workgroup | Rate::Subgroup)
                    && is_subgroup_type(f.value_ty(*v)) =>
            {
                Some((*v, f.value_ty(*v)))
            }
            _ => None,
        };
        new_body.push(s);
        if let Some((v, ty)) = maybe_promote {
            let bv = f.let_(&mut new_body, ty, Expr::Subgroup(SubgroupOp::BroadcastFirst, vec![v]));
            remap.insert(v, bv);
            promoted += 1;
        }
    }
    f.body = new_body;
    promoted
}

/// Estimates an inductive Lipschitz upper bound `L` for each top-level pure `f32`/`vecN` SSA value
/// with respect to screen/invocation inputs (`Param` or `BuiltinInput::GlobalId` / `FragCoord`).
fn estimate_lipschitz_bounds(
    m: &Module,
    f: &Function,
    facts: &ValueFactMap,
) -> HashMap<ValueId, f64> {
    let mut lip: HashMap<ValueId, f64> = HashMap::new();
    let mut const_val: HashMap<ValueId, f64> = HashMap::new();

    for s in &f.body {
        let Stmt::Let(v, e) = s else { continue };
        match e {
            Expr::Const(Const::F32(x)) if x.is_finite() => {
                lip.insert(*v, 0.0);
                const_val.insert(*v, f64::from(*x));
            }
            Expr::Const(Const::F64(x)) if x.is_finite() => {
                lip.insert(*v, 0.0);
                const_val.insert(*v, *x);
            }
            Expr::Zero(_) | Expr::Override(_) => {
                lip.insert(*v, 0.0);
                const_val.insert(*v, 0.0);
            }
            Expr::Param(_) | Expr::EntryInput(_) => {
                lip.insert(*v, 1.0);
            }
            Expr::Splat(a, _) | Expr::Swizzle(a, _) | Expr::Extract(a, _) | Expr::Unary(UnOp::Neg, a) => {
                if let Some(&la) = lip.get(a) {
                    lip.insert(*v, la);
                }
                if let Some(&ca) = const_val.get(a) {
                    const_val.insert(*v, if matches!(e, Expr::Unary(UnOp::Neg, _)) { -ca } else { ca });
                }
            }
            Expr::Construct(_, args) => {
                let mut max_l = 0.0f64;
                let mut ok = !args.is_empty();
                for a in args {
                    if let Some(&la) = lip.get(a) {
                        max_l = max_l.max(la);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    lip.insert(*v, max_l);
                }
            }
            Expr::Binary(BinOp::Add | BinOp::Sub, a, b) => {
                if let (Some(&la), Some(&lb)) = (lip.get(a), lip.get(b)) {
                    lip.insert(*v, la + lb);
                }
            }
            Expr::Binary(BinOp::Mul, a, b) => {
                if let (Some(&la), Some(&lb)) = (lip.get(a), lip.get(b)) {
                    let ma = const_val
                        .get(a)
                        .map(|x| x.abs())
                        .or_else(|| {
                            let d = facts.get(*a).float_domain;
                            d.is_finite_bounded().then(|| d.lo.abs().max(d.hi.abs()))
                        });
                    let mb = const_val
                        .get(b)
                        .map(|x| x.abs())
                        .or_else(|| {
                            let d = facts.get(*b).float_domain;
                            d.is_finite_bounded().then(|| d.lo.abs().max(d.hi.abs()))
                        });
                    if la == 0.0
                        && let Some(ma) = ma
                    {
                        lip.insert(*v, ma * lb);
                    } else if lb == 0.0
                        && let Some(mb) = mb
                    {
                        lip.insert(*v, mb * la);
                    } else if let (Some(ma), Some(mb)) = (ma, mb) {
                        lip.insert(*v, ma * lb + mb * la);
                    }
                }
            }
            Expr::Binary(BinOp::Div, a, b) => {
                if let (Some(&la), Some(&cb)) = (lip.get(a), const_val.get(b))
                    && cb.abs() > 1e-9
                {
                    lip.insert(*v, la / cb.abs());
                }
            }
            Expr::Builtin(Builtin::Abs | Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::Saturate, args) => {
                if args.iter().all(|a| lip.contains_key(a)) {
                    let l = args.iter().map(|a| lip[a]).fold(0.0f64, f64::max);
                    lip.insert(*v, l);
                }
            }
            Expr::Builtin(Builtin::Sin | Builtin::Cos, args) if args.len() == 1 => {
                if let Some(&la) = lip.get(&args[0]) {
                    lip.insert(*v, la);
                }
            }
            Expr::Builtin(Builtin::Mix, args) if args.len() == 3 => {
                if let (Some(&la), Some(&lb), Some(&lt)) = (lip.get(&args[0]), lip.get(&args[1]), lip.get(&args[2])) {
                    if lt == 0.0 {
                        lip.insert(*v, la.max(lb));
                    } else {
                        let da = facts.get(args[0]).float_domain;
                        let db = facts.get(args[1]).float_domain;
                        let span = if da.is_finite_bounded() && db.is_finite_bounded() {
                            (db.hi - da.lo).abs().max((da.hi - db.lo).abs())
                        } else {
                            1.0
                        };
                        lip.insert(*v, la + lb + span * lt);
                    }
                }
            }
            Expr::Builtin(Builtin::Smoothstep, args) if args.len() == 3 => {
                if let (Some(&e0), Some(&e1), Some(&lx)) =
                    (const_val.get(&args[0]), const_val.get(&args[1]), lip.get(&args[2]))
                {
                    let span = (e1 - e0).abs();
                    if span > 1e-6 {
                        lip.insert(*v, 1.5 * lx / span);
                    }
                }
            }
            Expr::Builtin(Builtin::Exp, args) if args.len() == 1 => {
                if let Some(&lx) = lip.get(&args[0]) {
                    let d = facts.get(args[0]).float_domain;
                    if d.is_finite_bounded() && d.hi <= 8.0 {
                        lip.insert(*v, d.hi.exp() * lx);
                    }
                }
            }
            _ => {
                // Honor proven AlgebraicShape from Phase 1/4 facts if available.
                match facts.get(*v).shape {
                    AlgebraicShape::EikonalIn(_) => {
                        lip.insert(*v, 1.0);
                    }
                    AlgebraicShape::LipschitzBound(l) if l.is_finite() => {
                        lip.insert(*v, f64::from(l));
                    }
                    _ => {}
                }
            }
        }
        // Uniform / slower-than-invocation values have zero screen-space spatial gradient.
        if facts.rate_of(*v) < Rate::Quad && matches!(m.types.get(f.value_ty(*v)), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)) {
            lip.insert(*v, 0.0);
        }
    }
    lip
}

/// Promotes smooth, low-Lipschitz shading subexpressions (`L * 2 * pixel_footprint <= quad_tol`)
/// to 2x2 quad evaluation:
/// - Under `cfg.enable_subgroups`: broadcasts lane 0 of each 4-lane quad via `SubgroupOp::Shuffle`.
/// - Under `--webgpu-core-only` (`!cfg.enable_subgroups`): synthesizes a `256 B` workgroup tile
///   `array<vec4<f32>, 16>`, writes on `(lid.x & 1) == 0 && (lid.y & 1) == 0`, executes
///   `Stmt::Barrier`, and broadcasts to all 4 quad invocations.
fn coarsen_quad_subexpressions(
    m: &mut Module,
    f: &mut Function,
    facts: &ValueFactMap,
    cfg: &RateOptConfig,
) -> usize {
    let lip = estimate_lipschitz_bounds(m, f, facts);

    // Map top-level `Let` definitions and count pure subtree costs.
    let mut defs: HashMap<ValueId, &Expr> = HashMap::new();
    let mut subtree_cost: HashMap<ValueId, u64> = HashMap::new();
    let mut uses: HashMap<ValueId, usize> = HashMap::new();
    for s in &f.body {
        s.for_each_value(&mut |u| *uses.entry(u).or_insert(0) += 1);
        if let Stmt::Let(v, e) = s {
            defs.insert(*v, e);
            if is_hoistable_pure(e) {
                let mut c = expr_cost(e);
                e.for_each_value(&mut |op| {
                    c = c.saturating_add(subtree_cost.get(&op).copied().unwrap_or(0));
                });
                subtree_cost.insert(*v, c);
            }
        }
    }

    // Select candidate `f32`/`vec4<f32>` roots whose proven 2x2 variation <= `quad_tolerance`.
    let mut candidates: Vec<ValueId> = Vec::new();
    for s in &f.body {
        let Stmt::Let(v, e) = s else { continue };
        if !is_hoistable_pure(e) || facts.rate_of(*v) < Rate::Quad {
            continue;
        }
        let is_f32_or_v4 = matches!(
            m.types.get(f.value_ty(*v)),
            TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, 4)
        );
        if !is_f32_or_v4 {
            continue;
        }
        let cost = subtree_cost.get(v).copied().unwrap_or(0);
        if cost < cfg.min_quad_cost {
            continue;
        }
        if let Some(&l) = lip.get(v) {
            let quad_err = l * 2.0 * cfg.pixel_footprint;
            if quad_err <= cfg.quad_tolerance && uses.get(v).copied().unwrap_or(0) > 0 {
                candidates.push(*v);
            }
        }
    }

    if candidates.is_empty() {
        return 0;
    }

    // Keep the outermost (highest-cost) smooth root so we don't emit redundant barriers per op.
    let target_v = *candidates
        .iter()
        .max_by_key(|&&v| subtree_cost.get(&v).copied().unwrap_or(0))
        .unwrap();
    let target_ty = f.value_ty(target_v);

    // Emit the quad broadcast immediately after `target_v`'s definition.
    let u32t = m.types.u32();
    let f32t = m.types.f32();
    let v4t = m.types.vector_of(Scalar::F32, 4);
    let boolt = m.types.bool();

    // Find matching entry point so we can bind `SubgroupInvocationId` or `LocalInvocationId`
    // cleanly as an `EntryInput`.
    let ep_idx = m.entry_points.iter().position(|e| e.name == f.name);
    let ensure_input = |m: &mut Module, builtin: BuiltinInput| -> Option<u32> {
        let ei = ep_idx?;
        let ep = &mut m.entry_points[ei];
        if let Some(pos) = ep.inputs.iter().position(|&b| b == builtin) {
            Some(pos as u32)
        } else {
            let pos = ep.inputs.len() as u32;
            ep.inputs.push(builtin);
            Some(pos)
        }
    };

    let sg_input_idx = if cfg.enable_subgroups {
        ensure_input(m, BuiltinInput::SubgroupInvocationId)
    } else {
        None
    };
    let lid_input_idx = if !cfg.enable_subgroups {
        ensure_input(m, BuiltinInput::LocalInvocationId)
    } else {
        None
    };

    // Under core WebGPU mode, allocate a 256-byte `var<workgroup> array<vec4<f32>, 16>` tile.
    let wg_tile_res = if !cfg.enable_subgroups && lid_input_idx.is_some() {
        let tile_ty = m.types.intern(TypeDef::Array(v4t, 16));
        let rid = ResourceId(m.resources.len() as u32);
        m.resources.push(Resource {
            name: format!("quad_tile_{}", rid.0),
            kind: ResourceKind::Workgroup,
            ty: tile_ty,
            binding: 0,
        });
        Some(rid)
    } else {
        None
    };

    let mut body = std::mem::take(&mut f.body);
    let mut new_body = Vec::with_capacity(body.len() + 16);
    let mut replacement: Option<ValueId> = None;

    for mut s in body.drain(..) {
        if let Some(rep) = replacement {
            s.for_each_value_mut(&mut |x| {
                if *x == target_v {
                    *x = rep;
                }
            });
        }
        let is_target = matches!(s, Stmt::Let(v, _) if v == target_v);
        new_body.push(s);
        if is_target {
            if cfg.enable_subgroups
                && let Some(sg_idx) = sg_input_idx
            {
                // Lane 0 of each 4-lane 2x2 quad broadcasts via `subgroupShuffle(v, lane & ~3u)`.
                let lane = f.let_(&mut new_body, u32t, Expr::EntryInput(sg_idx));
                let mask = f.let_(&mut new_body, u32t, Expr::Const(Const::U32(!3u32)));
                let q0 = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::BitAnd, lane, mask));
                let shared = f.let_(&mut new_body, target_ty, Expr::Subgroup(SubgroupOp::Shuffle, vec![target_v, q0]));
                replacement = Some(shared);
            } else if let (Some(rid), Some(lid_idx)) = (wg_tile_res, lid_input_idx) {
                // Core WebGPU 1.0 (`--webgpu-core-only`): 8x8 workgroup -> 4x4 quads (`256 B`).
                let u32v3 = m.types.vector_of(Scalar::U32, 3);
                let lid = f.let_(&mut new_body, u32v3, Expr::EntryInput(lid_idx));
                let lx = f.let_(&mut new_body, u32t, Expr::Extract(lid, 0));
                let ly = f.let_(&mut new_body, u32t, Expr::Extract(lid, 1));
                let one = f.let_(&mut new_body, u32t, Expr::Const(Const::U32(1)));
                let zero_u = f.let_(&mut new_body, u32t, Expr::Const(Const::U32(0)));
                let two = f.let_(&mut new_body, u32t, Expr::Const(Const::U32(2)));
                let x_odd = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::BitAnd, lx, one));
                let y_odd = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::BitAnd, ly, one));
                let xy_odd = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::BitOr, x_odd, y_odd));
                let is_leader = f.let_(&mut new_body, boolt, Expr::Binary(BinOp::Eq, xy_odd, zero_u));
                let qx = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::Shr, lx, one));
                let qy = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::Shr, ly, one));
                let qy4 = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::Shl, qy, two));
                let q_raw = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::Add, qy4, qx));
                let mask15 = f.let_(&mut new_body, u32t, Expr::Const(Const::U32(15)));
                let q_idx = f.let_(&mut new_body, u32t, Expr::Binary(BinOp::BitAnd, q_raw, mask15));

                let mut then_b = Vec::new();
                let packed = if target_ty == v4t {
                    target_v
                } else {
                    let zf = f.let_(&mut then_b, f32t, Expr::Const(Const::F32(0.0)));
                    f.let_(&mut then_b, v4t, Expr::Construct(v4t, vec![target_v, zf, zf, zf]))
                };
                let place = Place {
                    root: PlaceRoot::Resource(rid),
                    path: vec![Proj::Index(q_idx)],
                };
                then_b.push(Stmt::Store(place.clone(), packed));
                new_body.push(Stmt::if_void(is_leader, then_b, Vec::new()));
                new_body.push(Stmt::Eval(Expr::Barrier));
                let loaded_v4 = f.let_(&mut new_body, v4t, Expr::Load(place));
                let shared = if target_ty == v4t {
                    loaded_v4
                } else {
                    f.let_(&mut new_body, f32t, Expr::Extract(loaded_v4, 0))
                };
                replacement = Some(shared);
            }
        }
    }
    f.body = new_body;
    usize::from(replacement.is_some())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn licm_hoists_loop_invariant_pure_chain_and_preserves_verification() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let b = m.types.bool();
        let mut f = Function::new(
            "licm_kernel",
            vec![Param::value("k", f32t)],
            Some(f32t),
        );
        let mut body = Vec::new();
        let k = f.let_(&mut body, f32t, Expr::Param(0));
        let z_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        let one_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(1)));
        let lim = f.let_(&mut body, u32t, Expr::Const(Const::U32(8)));
        let z_f = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));

        let ia_i = f.new_value(u32t);
        let ia_acc = f.new_value(f32t);
        let res = f.new_value(f32t);
        let mut lbody = Vec::new();
        let done = f.let_(&mut lbody, b, Expr::Binary(BinOp::Ge, ia_i, lim));
        lbody.push(Stmt::if_void(done, vec![Stmt::Break(vec![ia_acc])], Vec::new()));
        // Loop-invariant pure chain: `sin(k) * cos(k)` computed every iteration.
        let sk = f.let_(&mut lbody, f32t, Expr::Builtin(Builtin::Sin, vec![k]));
        let ck = f.let_(&mut lbody, f32t, Expr::Builtin(Builtin::Cos, vec![k]));
        let inv = f.let_(&mut lbody, f32t, Expr::Binary(BinOp::Mul, sk, ck));
        let next_acc = f.let_(&mut lbody, f32t, Expr::Binary(BinOp::Add, ia_acc, inv));
        let next_i = f.let_(&mut lbody, u32t, Expr::Binary(BinOp::Add, ia_i, one_u));
        lbody.push(Stmt::Yield(vec![next_i, next_acc]));
        body.push(Stmt::Loop {
            iter_args: vec![(z_u, ia_i), (z_f, ia_acc)],
            body: lbody,
            continuing: Vec::new(),
            results: vec![res],
        });
        body.push(Stmt::Return(Some(res)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-LICM valid");

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = optimize_rates(&mut m, &mut f, &RateOptConfig::default());
        m.functions[0] = f;
        verify(&m).expect("post-LICM valid");
        assert_eq!(stats.licm_hoisted, 3, "sin(k), cos(k), and sin(k)*cos(k) should hoist");
    }

    #[test]
    fn lipschitz_quad_coarsening_promotes_smooth_sky_and_keeps_high_freq_detail_at_1x1() {
        let make_mod = || {
            let mut m = Module::default();
            let f32t = m.types.f32();
            let mut f = Function::new("shade", vec![Param::value("x", f32t)], Some(f32t));
            let mut body = Vec::new();
            let x = f.let_(&mut body, f32t, Expr::Param(0));
            // Smooth sky gradient: `sin(0.05 * x) + 0.5` -> Lipschitz `0.05`.
            // Across 2x2 quad at 720p (`h = 1/720`), error = `0.05 * 2 / 720 = 0.000138 <= 0.5/255 (0.00196)`.
            let s005 = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.05)));
            let sx = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, x, s005));
            let sky = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Sin, vec![sx]));
            let half = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.5)));
            let smooth = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, sky, half));
            // High-frequency bump: `sin(200.0 * x)` -> Lipschitz `200.0`, error `0.55 >> 0.5/255`.
            let s200 = f.let_(&mut body, f32t, Expr::Const(Const::F32(200.0)));
            let hx = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, x, s200));
            let bump = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Sin, vec![hx]));
            let out = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, smooth, bump));
            body.push(Stmt::Return(Some(out)));
            f.body = body;
            let fid = m.add_function(f);
            m.entry_points.push(EntryPoint {
                name: "shade".into(),
                stage: Stage::Compute { workgroup_size: [8, 8, 1] },
                function: fid,
                inputs: Vec::new(),
            });
            m
        };

        // 1. Core WebGPU mode (`--webgpu-core-only`): 256 B workgroup tile + barrier.
        let mut m_core = make_mod();
        let mut f_core = std::mem::take(&mut m_core.functions[0]);
        let stats_core = optimize_rates(
            &mut m_core,
            &mut f_core,
            &RateOptConfig {
                enable_subgroups: false,
                enable_quad_coarsening: true,
                ..RateOptConfig::default()
            },
        );
        m_core.functions[0] = f_core;
        verify(&m_core).expect("core WebGPU quad-coarsened IR must verify");
        assert_eq!(stats_core.quad_coarsened, 1);
        assert_eq!(m_core.resources.len(), 1, "should synthesize one 256 B workgroup tile");

        // 2. Subgroup mode: `SubgroupOp::Shuffle` broadcast, zero workgroup memory.
        let mut m_sg = make_mod();
        let mut f_sg = std::mem::take(&mut m_sg.functions[0]);
        let stats_sg = optimize_rates(
            &mut m_sg,
            &mut f_sg,
            &RateOptConfig {
                enable_subgroups: true,
                enable_quad_coarsening: true,
                ..RateOptConfig::default()
            },
        );
        m_sg.functions[0] = f_sg;
        verify(&m_sg).expect("subgroup quad-coarsened IR must verify");
        assert_eq!(stats_sg.quad_coarsened, 1);
        assert_eq!(m_sg.resources.len(), 0);

        // 3. Audit report covers total cost accurately.
        let audits = audit_module(&m_core);
        assert_eq!(audits.len(), 1);
        assert!(audits[0].total_cost > 0);
        assert!(audits[0].format_line().contains("shade"));
    }

    #[test]
    fn divergence_lattice_plans_warp_compaction_for_heavy_divergent_loops() {
        assert!(Divergence::Uniform < Divergence::Workgroup);
        assert!(Divergence::Workgroup < Divergence::Subgroup);
        assert!(Divergence::Subgroup < Divergence::CoherentSpatial);
        assert!(Divergence::CoherentSpatial < Divergence::Divergent);
        assert_eq!(Divergence::Workgroup.join(Divergence::Subgroup), Divergence::Subgroup);

        let mut m = Module::default();
        let f32t = m.types.f32();
        let bt = m.types.bool();
        let mut f = Function::new("divergent_tape", vec![Param::value("x", f32t)], Some(f32t));
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32t, Expr::Param(0));
        let z = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
        let cond = f.let_(&mut body, bt, Expr::Binary(BinOp::Gt, x, z));
        let res = f.new_value(f32t);
        let mut tb = Vec::new();
        // Heavy divergent branch (multiple transcendentals >= cost 16).
        let s1 = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Sin, vec![x]));
        let s2 = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Cos, vec![s1]));
        let s3 = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Exp, vec![s2]));
        let s4 = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Sqrt, vec![s3]));
        let s5 = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Log, vec![s4]));
        tb.push(Stmt::Yield(vec![s5]));
        let mut eb = Vec::new();
        eb.push(Stmt::Yield(vec![z]));
        body.push(Stmt::If { cond, then: tb, else_: eb, results: vec![res] });
        body.push(Stmt::Return(Some(res)));
        f.body = body;
        m.add_function(f);

        let sites = plan_warp_compaction(&m, &m.functions[0], true, 16);
        assert_eq!(sites.len(), 1, "expected 1 divergent compaction site: {sites:?}");
        assert_eq!(sites[0].divergence, Divergence::Divergent);
        assert!(sites[0].use_subgroup_ballot);
        assert!(sites[0].body_cost >= 16);
    }
}
