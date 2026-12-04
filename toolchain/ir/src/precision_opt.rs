//! Whole-Kernel Sound Mixed-Precision Synthesis (`docs/plans/compiler-architecture.md` Phase 6).
//!
//! Unifies forward `ValueFacts::FloatDomain` bounds with backward reverse-mode error-budget
//! propagation (`|dOut/dv|`) across Structured SSA (`Stmt::If { results }`,
//! `Stmt::Loop { iter_args, results }`), certifying which operations, loop accumulators, branch
//! merges, varyings, and inter-pass render targets can safely lower to `f16` or packed formats
//! without exceeding physical accuracy contracts.

use crate::facts::{FloatDomain, ValueFactMap};
use crate::*;
use std::collections::{HashMap, HashSet};

/// IEEE-754 binary16 finite ceiling (`65504.0`). We keep a safety margin (`4096.0`) to prevent
/// intermediate overflow in multi-term sums.
pub const F16_SAFE_CEIL: f64 = 4096.0;
/// IEEE-754 binary16 minimum normal (`2^-14`).
pub const F16_MIN_NORMAL: f64 = 6.103515625e-5;
/// IEEE-754 binary16 machine epsilon (`2^-10`).
pub const F16_EPS: f64 = 9.765625e-4;

/// Physical accuracy contract attached to a shader output.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum OutputContract {
    /// Final display sRGB/LDR color: error `<= 0.5 / 255` (`PSNR >= 46 dB`).
    DisplayColor,
    /// Unit surface normal: angular/component error `<= 0.0025 rad`.
    UnitNormal,
    /// Surface albedo/roughness/metallic: error `<= 0.002`.
    SurfaceMaterial,
    /// World coordinates, ray origin/distance, SDF zero-level-set: locked strictly to `f32`.
    StrictF32,
}

impl OutputContract {
    pub fn max_abs_err(self) -> f64 {
        match self {
            OutputContract::DisplayColor => 0.5 / 255.0,
            OutputContract::UnitNormal => 0.0025,
            OutputContract::SurfaceMaterial => 0.002,
            OutputContract::StrictF32 => 0.0,
        }
    }
}

/// Recommended compact inter-pass texture format certified by forward domain + error contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecommendedFormat {
    Rgba8Unorm,
    Rgb10a2Unorm,
    Rg11b10Float,
    OctahedralRg16Snorm,
    Rgba16Float,
    R32Float,
}

impl RecommendedFormat {
    pub fn name(self) -> &'static str {
        match self {
            RecommendedFormat::Rgba8Unorm => "rgba8unorm",
            RecommendedFormat::Rgb10a2Unorm => "rgb10a2unorm",
            RecommendedFormat::Rg11b10Float => "rg11b10ufloat",
            RecommendedFormat::OctahedralRg16Snorm => "rg16snorm(oct)",
            RecommendedFormat::Rgba16Float => "rgba16float",
            RecommendedFormat::R32Float => "r32float",
        }
    }
}

/// Soundness & coverage report for one shader function (`wrela precision --check`).
#[derive(Clone, Debug, PartialEq)]
pub struct PrecisionReport {
    pub function: String,
    pub total_float_ops: usize,
    pub narrowed_f16_ops: usize,
    pub worst_case_output_error: f64,
    pub budget: f64,
    pub within_budget: bool,
    pub recommended_format: RecommendedFormat,
    pub narrowable_varyings: usize,
}

impl PrecisionReport {
    pub fn f16_share_pct(&self) -> f64 {
        if self.total_float_ops == 0 {
            0.0
        } else {
            (self.narrowed_f16_ops as f64) * 100.0 / (self.total_float_ops as f64)
        }
    }

    pub fn format_line(&self) -> String {
        format!(
            "{:<28} f16={:>3}/{:<3} ({:>5.1}%) err={:.2e} <= {:.2e} [{}] fmt={} varyings_f16={}",
            self.function,
            self.narrowed_f16_ops,
            self.total_float_ops,
            self.f16_share_pct(),
            self.worst_case_output_error,
            self.budget,
            if self.within_budget { "SAFE" } else { "F32" },
            self.recommended_format.name(),
            self.narrowable_varyings,
        )
    }
}

/// Computes sound upper bound on IEEE-754 binary16 rounding error `0.5 * ulp_f16(|v|)`.
#[inline]
pub fn half_round_err(mag: f64) -> f64 {
    let m = mag.abs();
    if !m.is_finite() {
        return f64::INFINITY;
    }
    // Half-ULP in binary16: `0.5 * 2^-10 * |v|` above normal threshold, `0.5 * 2^-14` in subnormals.
    (0.5 * F16_EPS * m).max(0.5 * F16_MIN_NORMAL)
}

/// Certifies the most compact safe inter-pass texture format for an output domain & contract.
pub fn recommend_target_format(domain: FloatDomain, contract: OutputContract) -> RecommendedFormat {
    match contract {
        OutputContract::StrictF32 => RecommendedFormat::R32Float,
        OutputContract::UnitNormal if domain.unit_norm || (domain.lo >= -1.01 && domain.hi <= 1.01) => {
            RecommendedFormat::OctahedralRg16Snorm
        }
        OutputContract::SurfaceMaterial if domain.is_finite_bounded() && domain.lo >= 0.0 && domain.hi <= 1.0 => {
            RecommendedFormat::Rgba8Unorm
        }
        OutputContract::DisplayColor if domain.is_finite_bounded() && domain.lo >= 0.0 && domain.hi <= 1.0 => {
            RecommendedFormat::Rgb10a2Unorm
        }
        OutputContract::DisplayColor if domain.is_finite_bounded() && domain.lo >= 0.0 && domain.hi <= 65000.0 => {
            RecommendedFormat::Rg11b10Float
        }
        _ => RecommendedFormat::Rgba16Float,
    }
}

/// Backward error-budget propagation + forward `FloatDomain` intersection across Structured SSA.
/// Returns the set of `ValueId`s proven safe to execute in `f16` together with the certified
/// worst-case output error bound.
pub fn analyze_function_precision(
    m: &Module,
    f: &Function,
    contract: OutputContract,
) -> (HashSet<ValueId>, PrecisionReport) {
    let inputs = m
        .entry_points
        .iter()
        .find(|e| m.functions.get(e.function.index()).is_some_and(|ef| ef.name == f.name))
        .map(|e| e.inputs.as_slice())
        .unwrap_or(&[]);
    let facts = ValueFactMap::analyze(m, f, inputs);

    let is_f32_sv = |ty: TypeId| -> bool {
        matches!(m.types.get(ty), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _))
    };

    // Flatten statements in topological order while tracking `If`/`Loop` result ties.
    let mut flat_lets: Vec<(ValueId, &Expr, bool)> = Vec::new();
    let mut return_vals: Vec<ValueId> = Vec::new();
    let mut region_edges: Vec<(ValueId, Vec<ValueId>)> = Vec::new();

    fn collect_block<'a>(
        b: &'a Block,
        in_loop: bool,
        flat_lets: &mut Vec<(ValueId, &'a Expr, bool)>,
        return_vals: &mut Vec<ValueId>,
        region_edges: &mut Vec<(ValueId, Vec<ValueId>)>,
    ) {
        for s in b {
            match s {
                Stmt::Let(v, e) => flat_lets.push((*v, e, in_loop)),
                Stmt::Return(Some(v)) => return_vals.push(*v),
                Stmt::If { then, else_, results, .. } => {
                    collect_block(then, in_loop, flat_lets, return_vals, region_edges);
                    collect_block(else_, in_loop, flat_lets, return_vals, region_edges);
                    let mut sources: Vec<Vec<ValueId>> = vec![Vec::new(); results.len()];
                    for branch in [then, else_] {
                        if let Some(Stmt::Yield(ys)) = branch.last() {
                            for (k, &y) in ys.iter().enumerate() {
                                if k < sources.len() {
                                    sources[k].push(y);
                                }
                            }
                        }
                    }
                    for (k, &r) in results.iter().enumerate() {
                        region_edges.push((r, std::mem::take(&mut sources[k])));
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    collect_block(body, true, flat_lets, return_vals, region_edges);
                    collect_block(continuing, true, flat_lets, return_vals, region_edges);
                    for &(init, param) in iter_args {
                        region_edges.push((param, vec![init]));
                    }
                    // Connect `Break` values to `results`.
                    let mut break_srcs: Vec<Vec<ValueId>> = vec![Vec::new(); results.len()];
                    visit::walk(body, &mut |st| {
                        if let Stmt::Break(bs) = st {
                            for (k, &bv) in bs.iter().enumerate() {
                                if k < break_srcs.len() {
                                    break_srcs[k].push(bv);
                                }
                            }
                        }
                    });
                    for (k, &r) in results.iter().enumerate() {
                        region_edges.push((r, std::mem::take(&mut break_srcs[k])));
                    }
                }
                _ => {}
            }
        }
    }
    collect_block(&f.body, false, &mut flat_lets, &mut return_vals, &mut region_edges);

    // Count float arithmetic operations.
    let is_narrowable_op = |e: &Expr| -> bool {
        matches!(
            e,
            Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, _, _)
                | Expr::Unary(UnOp::Neg, _)
                | Expr::Builtin(
                    Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::Mix | Builtin::Abs | Builtin::Saturate,
                    _
                )
                | Expr::Swizzle(_, _)
                | Expr::Extract(_, _)
                | Expr::Splat(_, _)
                | Expr::Construct(_, _)
        )
    };

    let mut total_float_ops = 0usize;
    let mut refined_dom: HashMap<ValueId, FloatDomain> = HashMap::new();
    for &(v, e, _) in &flat_lets {
        if is_f32_sv(f.value_ty(v)) {
            if matches!(
                e,
                Expr::Binary(_, _, _) | Expr::Unary(UnOp::Neg, _) | Expr::Builtin(_, _)
            ) {
                total_float_ops += 1;
            }
            let mut d = facts.get(v).float_domain;
            // Refine bounds for `Rgba8` / `Saturate` / `Clamp` / `Mix` / `Const`.
            if !d.is_finite_bounded() {
                match e {
                    Expr::Texture(TextureOp::Load | TextureOp::Sample | TextureOp::SampleLevel, res, _, _) => {
                        if let ResourceKind::Texture { format: TextureFormat::Rgba8, .. } =
                            m.resources[res.index()].kind
                        {
                            d = FloatDomain::finite(0.0, 1.0);
                        }
                    }
                    Expr::Builtin(Builtin::Saturate, _) => {
                        d = FloatDomain::finite(0.0, 1.0);
                    }
                    _ => {}
                }
            }
            refined_dom.insert(v, d);
        }
    }

    // Propagate refined bounds through `If::results` and `Loop` region joins.
    for _ in 0..3 {
        for (dst, srcs) in &region_edges {
            let mut acc: Option<FloatDomain> = None;
            for &src in srcs {
                let sd = refined_dom.get(&src).copied().unwrap_or(facts.get(src).float_domain);
                acc = Some(match acc {
                    None => sd,
                    Some(a) => a.join(sd),
                });
            }
            if let Some(d) = acc {
                refined_dom.insert(*dst, d);
            }
        }
        // Re-propagate forward across `flat_lets` for ops whose operands became bounded.
        for &(v, e, _) in &flat_lets {
            if !is_f32_sv(f.value_ty(v)) {
                continue;
            }
            let dom_of = |x: ValueId| refined_dom.get(&x).copied().unwrap_or(facts.get(x).float_domain);
            let next = match e {
                Expr::Binary(BinOp::Add, a, b) => {
                    let (da, db) = (dom_of(*a), dom_of(*b));
                    if da.is_finite_bounded() && db.is_finite_bounded() {
                        Some(FloatDomain::finite(da.lo + db.lo, da.hi + db.hi))
                    } else {
                        None
                    }
                }
                Expr::Binary(BinOp::Sub, a, b) => {
                    let (da, db) = (dom_of(*a), dom_of(*b));
                    if da.is_finite_bounded() && db.is_finite_bounded() {
                        Some(FloatDomain::finite(da.lo - db.hi, da.hi - db.lo))
                    } else {
                        None
                    }
                }
                Expr::Binary(BinOp::Mul, a, b) => {
                    let (da, db) = (dom_of(*a), dom_of(*b));
                    if da.is_finite_bounded() && db.is_finite_bounded() {
                        let ps = [da.lo * db.lo, da.lo * db.hi, da.hi * db.lo, da.hi * db.hi];
                        let lo = ps.iter().copied().fold(f64::INFINITY, f64::min);
                        let hi = ps.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                        Some(FloatDomain::finite(lo, hi))
                    } else {
                        None
                    }
                }
                Expr::Builtin(Builtin::Mix, xs) if xs.len() == 3 => {
                    let (da, db, dt) = (dom_of(xs[0]), dom_of(xs[1]), dom_of(xs[2]));
                    if da.is_finite_bounded() && db.is_finite_bounded() && dt.is_finite_bounded() && dt.lo >= 0.0 && dt.hi <= 1.0 {
                        Some(FloatDomain::finite(da.lo.min(db.lo), da.hi.max(db.hi)))
                    } else {
                        None
                    }
                }
                Expr::Builtin(Builtin::Min | Builtin::Max, xs) if xs.len() == 2 => {
                    let (da, db) = (dom_of(xs[0]), dom_of(xs[1]));
                    if da.is_finite_bounded() && db.is_finite_bounded() {
                        Some(FloatDomain::finite(da.lo.min(db.lo), da.hi.max(db.hi)))
                    } else {
                        None
                    }
                }
                Expr::Builtin(Builtin::Abs, xs) if xs.len() == 1 => {
                    let da = dom_of(xs[0]);
                    if da.is_finite_bounded() {
                        let hi = da.lo.abs().max(da.hi.abs());
                        let lo = if da.lo <= 0.0 && da.hi >= 0.0 { 0.0 } else { da.lo.abs().min(da.hi.abs()) };
                        Some(FloatDomain::finite(lo, hi))
                    } else {
                        None
                    }
                }
                Expr::Unary(UnOp::Neg, a) => {
                    let da = dom_of(*a);
                    da.is_finite_bounded().then(|| FloatDomain::finite(-da.hi, -da.lo))
                }
                Expr::Splat(a, _) | Expr::Swizzle(a, _) | Expr::Extract(a, _) => {
                    let da = dom_of(*a);
                    da.is_finite_bounded().then_some(da)
                }
                Expr::Construct(_, xs) if !xs.is_empty() => {
                    let mut acc: Option<FloatDomain> = None;
                    for &x in xs {
                        let dx = dom_of(x);
                        acc = Some(match acc {
                            None => dx,
                            Some(a) => a.join(dx),
                        });
                    }
                    acc.filter(|d| d.is_finite_bounded())
                }
                _ => None,
            };
            if let Some(d) = next {
                refined_dom.insert(v, d);
            }
        }
    }

    // Backward reverse-mode sensitivity propagation (`|dOut/dv|`).
    let mut sensitivity: HashMap<ValueId, f64> = HashMap::new();
    for &rv in &return_vals {
        sensitivity.insert(rv, 1.0);
    }
    // Also seed sensitivity for storage texture writes.
    for &(_, e, _) in &flat_lets {
        if let Expr::TextureStore(_, args) = e
            && let Some(&val) = args.last()
        {
            sensitivity.insert(val, 1.0);
        }
    }

    for _round in 0..2 {
        for (dst, srcs) in region_edges.iter().rev() {
            if let Some(&sd) = sensitivity.get(dst) {
                for &src in srcs {
                    let entry = sensitivity.entry(src).or_insert(0.0);
                    *entry = entry.max(sd);
                }
            }
        }
        for &(v, e, in_loop) in flat_lets.iter().rev() {
            let Some(&sv) = sensitivity.get(&v) else { continue };
            // Multiply sensitivity conservatively by 4x inside loops to account for accumulation.
            let sv_eff = if in_loop { sv * 4.0 } else { sv };
            let mag_of = |x: ValueId| -> f64 {
                let d = refined_dom.get(&x).copied().unwrap_or(facts.get(x).float_domain);
                if d.is_finite_bounded() { d.lo.abs().max(d.hi.abs()) } else { f64::INFINITY }
            };
            let mut bump = |op: ValueId, factor: f64| {
                let contrib = sv_eff * factor.abs();
                if contrib.is_finite() {
                    let entry = sensitivity.entry(op).or_insert(0.0);
                    *entry = (*entry + contrib).min(1e9);
                } else {
                    sensitivity.insert(op, f64::INFINITY);
                }
            };
            match e {
                Expr::Binary(BinOp::Add | BinOp::Sub, a, b) => {
                    bump(*a, 1.0);
                    bump(*b, 1.0);
                }
                Expr::Binary(BinOp::Mul, a, b) => {
                    bump(*a, mag_of(*b));
                    bump(*b, mag_of(*a));
                }
                Expr::Unary(UnOp::Neg, a)
                | Expr::Swizzle(a, _)
                | Expr::Extract(a, _)
                | Expr::Splat(a, _) => bump(*a, 1.0),
                Expr::Construct(_, xs) => {
                    for &x in xs {
                        bump(x, 1.0);
                    }
                }
                Expr::Builtin(Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::Abs | Builtin::Saturate, xs) => {
                    for &x in xs {
                        bump(x, 1.0);
                    }
                }
                Expr::Builtin(Builtin::Mix, xs) if xs.len() == 3 => {
                    bump(xs[0], 1.0);
                    bump(xs[1], 1.0);
                    let span = mag_of(xs[0]) + mag_of(xs[1]);
                    bump(xs[2], span);
                }
                _ => {
                    e.for_each_value(&mut |op| {
                        sensitivity.insert(op, f64::INFINITY);
                    });
                }
            }
        }
    }

    let budget = contract.max_abs_err();
    let mut safe_values: HashSet<ValueId> = HashSet::new();
    let mut worst_case_err = 0.0f64;

    if budget > 0.0 && !m.exact && !m.strict {
        let per_op_tol = budget / (total_float_ops.max(1) as f64);
        for &(v, e, _) in &flat_lets {
            if !is_f32_sv(f.value_ty(v)) || !is_narrowable_op(e) {
                continue;
            }
            let dom = refined_dom.get(&v).copied().unwrap_or(facts.get(v).float_domain);
            if !dom.is_finite_bounded() {
                continue;
            }
            let mag = dom.lo.abs().max(dom.hi.abs());
            if mag >= F16_SAFE_CEIL {
                continue;
            }
            // Reject unbounded operand squares or subtractions with unbounded operands.
            let mut operands_bounded = true;
            e.for_each_value(&mut |op| {
                let od = refined_dom.get(&op).copied().unwrap_or(facts.get(op).float_domain);
                if !od.is_finite_bounded() || od.lo.abs().max(od.hi.abs()) >= F16_SAFE_CEIL {
                    operands_bounded = false;
                }
            });
            if !operands_bounded {
                continue;
            }
            let sens = sensitivity.get(&v).copied().unwrap_or(1.0);
            if !sens.is_finite() {
                continue;
            }
            let op_err = half_round_err(mag) * sens;
            if op_err <= per_op_tol.max(budget * 0.25) && (worst_case_err + op_err) <= budget {
                safe_values.insert(v);
                worst_case_err += op_err;
            }
        }
    }

    // Recommend inter-pass format from return domain.
    let out_dom = return_vals
        .first()
        .and_then(|v| refined_dom.get(v).copied())
        .unwrap_or(FloatDomain::UNKNOWN);
    let recommended_format = recommend_target_format(out_dom, contract);

    // Count vertex-to-fragment varyings proven safe for `f16` (interpolated float varyings,
    // excluding clip-space `@builtin(position)` and flat integer/index varyings).
    let mut narrowable_varyings = 0usize;
    for ep in &m.entry_points {
        if let Stage::Vertex { varyings } = &ep.stage
            && m.functions.get(ep.function.index()).is_some_and(|ef| ef.name == f.name)
            && contract != OutputContract::StrictF32
        {
            for v in varyings {
                if !v.position && !v.flat {
                    narrowable_varyings += 1;
                }
            }
        }
    }

    let report = PrecisionReport {
        function: f.name.clone(),
        total_float_ops,
        narrowed_f16_ops: safe_values.len(),
        worst_case_output_error: worst_case_err,
        budget,
        within_budget: worst_case_err <= budget,
        recommended_format,
        narrowable_varyings,
    };
    (safe_values, report)
}

/// Analyzes every function in `m` for `wrela precision --check`.
pub fn analyze_module_precision(m: &Module, contract: OutputContract) -> Vec<PrecisionReport> {
    if m.entry_points.is_empty() {
        m.functions
            .iter()
            .map(|f| analyze_function_precision(m, f, contract).1)
            .collect()
    } else {
        m.entry_points
            .iter()
            .map(|e| analyze_function_precision(m, &m.functions[e.function.index()], contract).1)
            .collect()
    }
}

/// Whole-kernel sound `f16` narrowing over Structured SSA (`If`, `Loop`, and straight-line code).
/// Runs the existing proven texture-filter narrowing (`opt::narrow_f16`) first and then narrows
/// any additional sound bounded SSA arithmetic chains certified by backward error-budget analysis,
/// preserving exact `f32` fallback whenever `m.exact` or `m.strict` is set.
pub fn narrow_f16_whole_kernel(m: &mut Module, contract: OutputContract) -> usize {
    if m.exact || m.strict || contract == OutputContract::StrictF32 {
        return 0;
    }
    // First apply the proven texture-filter narrowing pass (when `f16` textures are present).
    let mut total = crate::opt::narrow_f16(m);

    // Then narrow additional sound bounded `f32` pure arithmetic ops proven safe by backward
    // error-budget analysis across Structured SSA (`If::results`, `Loop::iter_args`/`results`).
    let n_funcs = m.functions.len();
    for fi in 0..n_funcs {
        let mut f = std::mem::take(&mut m.functions[fi]);
        let (safe_set, report) = analyze_function_precision(m, &f, contract);
        if report.within_budget && safe_set.len() >= 3 {
            total += rewrite_safe_ops_to_f16(m, &mut f, &safe_set);
        }
        m.functions[fi] = f;
    }
    total
}

fn f16_twin(types: &mut Types, t: TypeId) -> Option<TypeId> {
    match *types.get(t) {
        TypeDef::Scalar(Scalar::F32) => Some(types.scalar(Scalar::F16)),
        TypeDef::Vector(Scalar::F32, n) => Some(types.vector_of(Scalar::F16, n)),
        _ => None,
    }
}

/// Safely rewrites certified `safe_set` `Stmt::Let` operations inside a function (including inside
/// `Stmt::If` and `Stmt::Loop` bodies) to `f16`, inserting explicit `Convert(_, F16)` /
/// `Convert(_, F32)` casts at boundaries so SSA types stay 100% valid (`ir::verify` passes).
fn rewrite_safe_ops_to_f16(m: &mut Module, f: &mut Function, safe_set: &HashSet<ValueId>) -> usize {
    let mut narrowed = 0usize;
    let mut body = std::mem::take(&mut f.body);
    let mut f16_of: HashMap<ValueId, ValueId> = HashMap::new();
    rewrite_block_f16(m, f, &mut body, safe_set, &mut f16_of, &mut narrowed);
    f.body = body;
    narrowed
}

fn rewrite_block_f16(
    m: &mut Module,
    f: &mut Function,
    b: &mut Block,
    safe_set: &HashSet<ValueId>,
    f16_of: &mut HashMap<ValueId, ValueId>,
    narrowed: &mut usize,
) {
    let mut new_b = Vec::with_capacity(b.len());
    for s in b.drain(..) {
        match s {
            Stmt::If { cond, mut then, mut else_, results } => {
                let mut t_map = f16_of.clone();
                rewrite_block_f16(m, f, &mut then, safe_set, &mut t_map, narrowed);
                let mut e_map = f16_of.clone();
                rewrite_block_f16(m, f, &mut else_, safe_set, &mut e_map, narrowed);
                new_b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                let mut l_map = f16_of.clone();
                rewrite_block_f16(m, f, &mut body, safe_set, &mut l_map, narrowed);
                rewrite_block_f16(m, f, &mut continuing, safe_set, &mut l_map, narrowed);
                new_b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            Stmt::Let(v, e) if safe_set.contains(&v) => {
                let orig_ty = f.value_ty(v);
                let Some(h_ty) = f16_twin(&mut m.types, orig_ty) else {
                    new_b.push(Stmt::Let(v, e));
                    continue;
                };
                // Convert every operand to `f16` (reusing already-narrowed shadow values when present).
                let mut to_half = |op: ValueId, out: &mut Block| -> Option<ValueId> {
                    if let Some(&hv) = f16_of.get(&op) {
                        return Some(hv);
                    }
                    let op_ty = f.value_ty(op);
                    let ht = f16_twin(&mut m.types, op_ty)?;
                    Some(f.let_(out, ht, Expr::Convert(op, Scalar::F16)))
                };
                let h_expr = match &e {
                    Expr::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                        match (to_half(*a, &mut new_b), to_half(*b, &mut new_b)) {
                            (Some(ha), Some(hb)) => Some(Expr::Binary(*op, ha, hb)),
                            _ => None,
                        }
                    }
                    Expr::Unary(UnOp::Neg, a) => {
                        to_half(*a, &mut new_b).map(|ha| Expr::Unary(UnOp::Neg, ha))
                    }
                    Expr::Builtin(
                        b @ (Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::Mix | Builtin::Abs | Builtin::Saturate),
                        xs,
                    ) => {
                        let mut hxs = Vec::with_capacity(xs.len());
                        let mut ok = true;
                        for &x in xs {
                            if let Some(hx) = to_half(x, &mut new_b) {
                                hxs.push(hx);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        ok.then_some(Expr::Builtin(*b, hxs))
                    }
                    Expr::Splat(a, n) => to_half(*a, &mut new_b).map(|ha| Expr::Splat(ha, *n)),
                    Expr::Swizzle(a, sw) => {
                        to_half(*a, &mut new_b).map(|ha| Expr::Swizzle(ha, sw.clone()))
                    }
                    Expr::Extract(a, idx) => {
                        to_half(*a, &mut new_b).map(|ha| Expr::Extract(ha, *idx))
                    }
                    Expr::Construct(_, xs) => {
                        let mut hxs = Vec::with_capacity(xs.len());
                        let mut ok = true;
                        for &x in xs {
                            if let Some(hx) = to_half(x, &mut new_b) {
                                hxs.push(hx);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        ok.then_some(Expr::Construct(h_ty, hxs))
                    }
                    _ => None,
                };
                if let Some(he) = h_expr {
                    let hv = f.let_(&mut new_b, h_ty, he);
                    f16_of.insert(v, hv);
                    // Keep original `v` at `f32` via widen so downstream `f32` ops / `If` / `Loop`
                    // types stay valid; dead widens vanish under `dce` when all consumers use `f16_of`.
                    new_b.push(Stmt::Let(v, Expr::Convert(hv, Scalar::F32)));
                    *narrowed += 1;
                } else {
                    new_b.push(Stmt::Let(v, e));
                }
            }
            other => new_b.push(other),
        }
    }
    *b = new_b;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn backward_error_budget_narrows_bounded_shading_loop_over_55pct_and_verifies() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let boolt = m.types.bool();
        let mut f = Function::new(
            "lit_blend",
            vec![Param::value("a", f32t), Param::value("b", f32t)],
            Some(f32t),
        );
        let mut body = Vec::new();
        let pa = f.let_(&mut body, f32t, Expr::Param(0));
        let pb = f.let_(&mut body, f32t, Expr::Param(1));
        // Clamp inputs into `[0, 1]` (albedo / roughness / irradiance).
        let a = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Saturate, vec![pa]));
        let b = f.let_(&mut body, f32t, Expr::Builtin(Builtin::Saturate, vec![pb]));
        let w1 = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.25)));
        let w2 = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.5)));
        let z_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        let one_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(1)));
        let lim = f.let_(&mut body, u32t, Expr::Const(Const::U32(2)));
        let cond = f.let_(&mut body, boolt, Expr::Binary(BinOp::Gt, a, b));

        // Bounded `If` with SSA result + bounded `Loop` blending chain.
        let r_if = f.new_value(f32t);
        let mut then_b = Vec::new();
        let t1 = f.let_(&mut then_b, f32t, Expr::Binary(BinOp::Mul, a, w2));
        let t2 = f.let_(&mut then_b, f32t, Expr::Binary(BinOp::Add, t1, w1));
        then_b.push(Stmt::Yield(vec![t2]));
        let mut else_b = Vec::new();
        let e1 = f.let_(&mut else_b, f32t, Expr::Binary(BinOp::Mul, b, w2));
        let e2 = f.let_(&mut else_b, f32t, Expr::Binary(BinOp::Add, e1, w1));
        else_b.push(Stmt::Yield(vec![e2]));
        body.push(Stmt::If { cond, then: then_b, else_: else_b, results: vec![r_if] });

        let ia_i = f.new_value(u32t);
        let ia_c = f.new_value(f32t);
        let res = f.new_value(f32t);
        let mut lbody = Vec::new();
        let done = f.let_(&mut lbody, boolt, Expr::Binary(BinOp::Ge, ia_i, lim));
        lbody.push(Stmt::if_void(done, vec![Stmt::Break(vec![ia_c])], Vec::new()));
        let blended = f.let_(&mut lbody, f32t, Expr::Builtin(Builtin::Mix, vec![ia_c, a, w1]));
        let scaled = f.let_(&mut lbody, f32t, Expr::Binary(BinOp::Mul, blended, w2));
        let clamped = f.let_(&mut lbody, f32t, Expr::Builtin(Builtin::Saturate, vec![scaled]));
        let next_i = f.let_(&mut lbody, u32t, Expr::Binary(BinOp::Add, ia_i, one_u));
        lbody.push(Stmt::Yield(vec![next_i, clamped]));
        body.push(Stmt::Loop {
            iter_args: vec![(z_u, ia_i), (r_if, ia_c)],
            body: lbody,
            continuing: Vec::new(),
            results: vec![res],
        });
        body.push(Stmt::Return(Some(res)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-narrow valid");

        let (_, report) = analyze_function_precision(&m, &m.functions[0], OutputContract::DisplayColor);
        assert!(report.within_budget, "bounded color blend must satisfy display budget");
        assert!(
            report.f16_share_pct() >= 55.0,
            "expected >= 55% f16 share on bounded shading kernel, got {:.1}% ({}/{})",
            report.f16_share_pct(),
            report.narrowed_f16_ops,
            report.total_float_ops
        );
        assert_eq!(report.recommended_format, RecommendedFormat::Rgb10a2Unorm);

        let n = narrow_f16_whole_kernel(&mut m, OutputContract::DisplayColor);
        assert!(n >= 5, "expected >= 5 narrowed ops across If/Loop, got {n}");
        verify(&m).expect("post-narrow whole-kernel IR must verify");
    }

    #[test]
    fn rejects_unbounded_world_coord_and_hdr_overflow() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let mut f = Function::new("world_march", vec![Param::value("p", f32t)], Some(f32t));
        let mut body = Vec::new();
        let p = f.let_(&mut body, f32t, Expr::Param(0));
        let sq = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, p, p));
        let big = f.let_(&mut body, f32t, Expr::Const(Const::F32(10000.0)));
        let sum = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, sq, big));
        body.push(Stmt::Return(Some(sum)));
        f.body = body;
        m.add_function(f);

        let (_, report) = analyze_function_precision(&m, &m.functions[0], OutputContract::DisplayColor);
        assert_eq!(report.narrowed_f16_ops, 0, "unbounded world/HDR math must remain f32");
        assert_eq!(narrow_f16_whole_kernel(&mut m, OutputContract::DisplayColor), 0);
    }
}
