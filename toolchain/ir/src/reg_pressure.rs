//! Occupancy-Aware Register-Pressure Scheduler and Rematerializer
//! (`docs/plans/compiler-architecture.md` Phase 7).
//!
//! Queries [`wrela_sim::oracle`] occupancy knees (`32`, `48`, `64`, `96` live scalars/thread)
//! to:
//! 1. Compute exact per-statement live scalar counts across Structured SSA blocks.
//! 2. Rematerialize cheap pure ALU expressions (`Const`, `Splat`, `Swizzle`, `Neg`, `Add`/`Sub`/`Mul`
//!    of cheap operands) right before late uses whenever keeping them live across long-latency
//!    loads/textures pushes `peak_live_scalars` past an occupancy knee.
//! 3. Provide cost-guided `should_if_convert` decisions replacing blind static thresholds.

use crate::*;
use std::collections::{HashMap, HashSet};

/// Statistics returned by [`schedule_register_pressure`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegPressureStats {
    pub peak_live_before: u32,
    pub peak_live_after: u32,
    pub rematerialized: usize,
    pub occupancy_before_pct: u32,
    pub occupancy_after_pct: u32,
}

/// Scalar lane width of a type for register-pressure accounting.
pub fn scalar_lanes(types: &Types, ty: TypeId) -> u32 {
    match types.get(ty) {
        TypeDef::Scalar(Scalar::F16) => 1,
        TypeDef::Scalar(Scalar::F64 | Scalar::I64 | Scalar::U64) => 2,
        TypeDef::Scalar(_) => 1,
        TypeDef::Vector(Scalar::F16, n) => u32::from(*n).div_ceil(2),
        TypeDef::Vector(_, n) => u32::from(*n),
        TypeDef::Matrix(c, r) => u32::from(*c) * u32::from(*r),
        _ => 1,
    }
}

/// Computes peak live 32-bit scalar count across a flat SSA block.
pub fn peak_live_scalars_in_block(m: &Module, f: &Function, b: &Block) -> u32 {
    let mut def_at: HashMap<ValueId, (usize, u32)> = HashMap::new();
    let mut last_use: HashMap<ValueId, usize> = HashMap::new();
    for (idx, s) in b.iter().enumerate() {
        s.for_each_value(&mut |u| {
            last_use.insert(u, idx);
        });
        if let Stmt::Let(v, _) = s {
            def_at.insert(*v, (idx, scalar_lanes(&m.types, f.value_ty(*v))));
        }
    }
    let mut events: Vec<(usize, i32)> = Vec::with_capacity(def_at.len() * 2);
    for (v, &(start, lanes)) in &def_at {
        let end = last_use.get(v).copied().unwrap_or(start);
        if end > start {
            events.push((start, lanes as i32));
            events.push((end, -(lanes as i32)));
        }
    }
    events.sort_by_key(|&(p, d)| (p, d));
    let mut cur = 0i32;
    let mut peak = 0i32;
    for (_, d) in events {
        cur += d;
        if cur > peak {
            peak = cur;
        }
    }
    peak.max(0) as u32
}

fn is_cheap_remat_expr(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Const(_)
            | Expr::Zero(_)
            | Expr::Splat(_, _)
            | Expr::Swizzle(_, _)
            | Expr::Unary(UnOp::Neg, _)
            | Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, _, _)
    )
}

fn is_long_latency_stmt(s: &Stmt) -> bool {
    matches!(
        s,
        Stmt::Let(_, Expr::Texture(_, _, _, _) | Expr::Load(_))
            | Stmt::Eval(Expr::Barrier)
            | Stmt::Loop { .. }
    )
}

/// Runs occupancy-aware live-range analysis and rematerialization on `f` using default heuristics.
pub fn schedule_register_pressure(m: &Module, f: &mut Function) -> RegPressureStats {
    schedule_register_pressure_pgo(m, f, None)
}

/// PGO-guided variant of [`schedule_register_pressure`] driven by live `.wprof` kernel profiles:
/// uses actual profiled invocation counts and selects `32`-scalar aggressive rematerialization for
/// DRAM/latency-bound kernels vs `48`-scalar balanced budget for ALU-bound kernels.
pub fn schedule_register_pressure_pgo(
    m: &Module,
    f: &mut Function,
    prof: Option<&crate::pgo::KernelProfile>,
) -> RegPressureStats {
    if m.exact {
        return RegPressureStats::default();
    }
    let invocs = prof.map(|p| p.invocations.max(1)).unwrap_or(230_400);
    let peak_before = peak_live_scalars_in_block(m, f, &f.body);
    let est_before = wrela_sim::oracle::estimate_kernel_cost(
        wrela_abi::manifest::StaticCost { peak_live_scalars: peak_before, ..Default::default() },
        0,
        invocs,
    );
    let mut stats = RegPressureStats {
        peak_live_before: peak_before,
        peak_live_after: peak_before,
        rematerialized: 0,
        occupancy_before_pct: (est_before.min_occupancy * 100.0).round() as u32,
        occupancy_after_pct: (est_before.min_occupancy * 100.0).round() as u32,
    };

    // DRAM-bound kernels target the 32-scalar occupancy knee to hide memory latency; ALU-bound
    // hot kernels use the 48-scalar knee to avoid trading registers for extra recomputed ALU.
    let target_knee = match prof {
        Some(p) if !p.is_dram_bound() && p.is_hot_alu() => wrela_sim::oracle::OCCUPANCY_KNEES[1],
        _ => wrela_sim::oracle::OCCUPANCY_KNEES[0],
    };
    if peak_before <= target_knee {
        return stats;
    }

    // Collect top-level definitions, use positions, and long-latency statement indices.
    let mut defs: HashMap<ValueId, (usize, Expr)> = HashMap::new();
    let mut use_sites: HashMap<ValueId, Vec<usize>> = HashMap::new();
    let mut latency_indices: Vec<usize> = Vec::new();
    for (idx, s) in f.body.iter().enumerate() {
        if is_long_latency_stmt(s) {
            latency_indices.push(idx);
        }
        // Record EVERY use of every value inside `s` (including inside nested `If`/`Loop` regions)
        // at top-level statement index `idx` so sinking never moves a def past an inner region use!
        visit::walk(std::slice::from_ref(s), &mut |inner| {
            inner.for_each_value(&mut |u| {
                use_sites.entry(u).or_default().push(idx);
            });
        });
        if let Stmt::Let(v, e) = s {
            defs.insert(*v, (idx, e.clone()));
        }
    }

    if latency_indices.is_empty() {
        return stats;
    }

    // Identify single-use cheap expressions defined BEFORE a long-latency op and used AFTER it,
    // iterating in deterministic statement order so chains never drop a producer.
    let mut def_order: Vec<(usize, ValueId)> = defs.iter().map(|(&v, &(i, _))| (i, v)).collect();
    def_order.sort_unstable();
    let mut sink_plan: HashMap<ValueId, usize> = HashMap::new();
    let mut moved_set: HashSet<ValueId> = HashSet::new();
    for (def_idx, v) in def_order {
        let (_, expr) = &defs[&v];
        if !is_cheap_remat_expr(expr) {
            continue;
        }
        let Some(uses) = use_sites.get(&v) else { continue };
        if uses.len() != 1 {
            continue;
        }
        let use_idx = uses[0];
        if use_idx <= def_idx + 1 {
            continue;
        }
        // Check whether a long-latency op separates `def_idx` from `use_idx`.
        let crosses_latency = latency_indices.iter().any(|&li| li > def_idx && li < use_idx);
        if !crosses_latency {
            continue;
        }
        // Ensure moving `v` to `use_idx` doesn't lengthen any operand's live range past `use_idx`
        // and never depends on another moved value.
        let v_lanes = scalar_lanes(&m.types, f.value_ty(v));
        let mut op_lanes = 0u32;
        let mut operands_ok = true;
        expr.for_each_value(&mut |op| {
            if moved_set.contains(&op) {
                operands_ok = false;
            }
            let op_last = use_sites.get(&op).and_then(|u| u.last()).copied().unwrap_or(0);
            if op_last < use_idx {
                op_lanes = op_lanes.saturating_add(scalar_lanes(&m.types, f.value_ty(op)));
            }
        });
        if operands_ok && op_lanes < v_lanes {
            sink_plan.insert(v, use_idx);
            moved_set.insert(v);
        }
    }

    if sink_plan.is_empty() {
        return stats;
    }

    // Group sunk statements by their target `use_idx`, preserving original definition order.
    let mut insert_before: HashMap<usize, Vec<(usize, Stmt)>> = HashMap::new();
    for (&v, &use_idx) in &sink_plan {
        let (def_idx, expr) = &defs[&v];
        insert_before.entry(use_idx).or_default().push((*def_idx, Stmt::Let(v, expr.clone())));
    }
    for list in insert_before.values_mut() {
        list.sort_by_key(|(def_idx, _)| *def_idx);
    }

    let old_body = std::mem::take(&mut f.body);
    let mut new_body = Vec::with_capacity(old_body.len());
    for (idx, s) in old_body.into_iter().enumerate() {
        // Always emit statements sunk to `idx` BEFORE checking if `s` itself is sunk later,
        // so definitions sunk to a subsequently sunk consumer are never dropped!
        if let Some(sunk) = insert_before.remove(&idx) {
            new_body.extend(sunk.into_iter().map(|(_, st)| st));
        }
        if let Stmt::Let(v, _) = &s
            && sink_plan.contains_key(v)
        {
            continue;
        }
        new_body.push(s);
    }
    f.body = new_body;

    let peak_after = peak_live_scalars_in_block(m, f, &f.body);
    let est_after = wrela_sim::oracle::estimate_kernel_cost(
        wrela_abi::manifest::StaticCost { peak_live_scalars: peak_after, ..Default::default() },
        0,
        invocs,
    );
    stats.peak_live_after = peak_after;
    stats.rematerialized = sink_plan.len();
    stats.occupancy_after_pct = (est_after.min_occupancy * 100.0).round() as u32;
    stats
}

/// Cost-guided `if_convert` decision querying [`wrela_sim::oracle::estimate_kernel_cost`]:
/// returns `true` when executing both sides as selects is predicted faster than a dynamic
/// divergent branch without pushing live registers over an occupancy cliff.
pub fn should_if_convert(
    then_ops: u32,
    else_ops: u32,
    extra_live_scalars: u32,
    base_live_scalars: u32,
) -> bool {
    let branch_sc = wrela_abi::manifest::StaticCost {
        alu_f32: then_ops.max(else_ops),
        peak_live_scalars: base_live_scalars,
        non_uniform_branches: 1,
        ..Default::default()
    };
    let select_sc = wrela_abi::manifest::StaticCost {
        alu_f32: then_ops.saturating_add(else_ops).saturating_add(2),
        peak_live_scalars: base_live_scalars.saturating_add(extra_live_scalars),
        non_uniform_branches: 0,
        ..Default::default()
    };
    let b_est = wrela_sim::oracle::estimate_kernel_cost(branch_sc, 0, 230_400);
    let s_est = wrela_sim::oracle::estimate_kernel_cost(select_sc, 0, 230_400);
    !s_est.crosses_occupancy_cliff && s_est.mean_us <= b_est.mean_us * 1.05
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rematerialization_sinks_cheap_vectors_past_texture_load_and_lowers_peak_live_scalars() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v4 = m.types.vector_of(Scalar::F32, 4);
        let v2 = m.types.vector_of(Scalar::F32, 2);
        let tex = m.add_resource(Resource {
            name: "t".into(),
            binding: 0,
            kind: ResourceKind::Texture {
                depth: false,
                dim: TexDim::D2,
                format: TextureFormat::Rgba16Float,
            },
            ty: v4,
        });
        let smp = m.add_resource(Resource {
            name: "s".into(),
            binding: 1,
            kind: ResourceKind::Sampler { comparison: false },
            ty: f32t,
        });
        let mut f = Function::new("high_pressure", vec![Param::value("uv", v2)], Some(v4));
        let mut body = Vec::new();
        let uv = f.let_(&mut body, v2, Expr::Param(0));
        let z = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
        // Create 10 cheap `vec4` splats (40 live scalars > knee 32) BEFORE a texture fetch.
        let mut vecs = Vec::new();
        for i in 0..10 {
            let c = f.let_(&mut body, f32t, Expr::Const(Const::F32(i as f32 * 0.1)));
            let v = f.let_(&mut body, v4, Expr::Splat(c, 4));
            vecs.push(v);
        }
        // Long-latency texture sample while all 10 vec4s sit live!
        let mut acc = f.let_(&mut body, v4, Expr::Texture(TextureOp::SampleLevel, tex, Some(smp), vec![uv, z]));
        for v in vecs {
            acc = f.let_(&mut body, v4, Expr::Binary(BinOp::Add, acc, v));
        }
        body.push(Stmt::Return(Some(acc)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-schedule valid");

        let mut f = std::mem::take(&mut m.functions[0]);
        let stats = schedule_register_pressure(&m, &mut f);
        m.functions[0] = f;
        verify(&m).expect("post-schedule valid");
        assert!(stats.rematerialized >= 5, "expected cheap splats to sink past texture fetch: {stats:?}");
        assert!(
            stats.peak_live_after < stats.peak_live_before,
            "peak live scalars must drop: before={}, after={}",
            stats.peak_live_before,
            stats.peak_live_after
        );
        // Cost-guided if-conversion accepts small branches and rejects cliff-crossing ones.
        assert!(should_if_convert(8, 8, 4, 20));
        assert!(!should_if_convert(80, 80, 120, 120));
    }
}
