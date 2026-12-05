use super::dce::dce;
use crate::*;
use std::collections::{HashMap, HashSet};

// ---- range-driven GPU auto-f16 narrowing ------------------------------------------------------

/// Returns the `Scalar::F16` counterpart of an `f32` scalar or vector type, if applicable.
fn f16_counterpart(types: &mut Types, ty: TypeId) -> Option<TypeId> {
    match *types.get(ty) {
        TypeDef::Scalar(Scalar::F32) => Some(types.scalar(Scalar::F16)),
        TypeDef::Vector(Scalar::F32, n) => Some(types.vector_of(Scalar::F16, n)),
        _ => None,
    }
}

/// Whether `x` is a finite `f32` constant that rounds cleanly into `f16` within normal range
/// without overflow or subnormal underflow (`0.0` or `|x| in [1e-3, 4096]`).
fn is_f16_safe_const(x: f32) -> bool {
    x.is_finite() && (x == 0.0 || (x.abs() >= 1.0e-3 && x.abs() <= 4096.0))
}

/// Whether `res` is a 4-channel color texture whose stored texels already have at most 16-bit
/// precision (`Rgba16Float`, `Rgba8`). Single/two-channel float textures (`R16Float`, `Rg16Float`)
/// often carry SDF distances, depths, or motion vectors and stay `f32`.
fn is_f16_texture(m: &Module, res: ResourceId) -> Option<TextureFormat> {
    match m.resources.get(res.index()).map(|r| r.kind) {
        Some(ResourceKind::Texture {
            depth: false,
            format: fmt @ (TextureFormat::Rgba16Float | TextureFormat::Rgba8),
            ..
        }) => Some(fmt),
        _ => None,
    }
}

/// Fast pre-check so callers can skip cloning `m` when it has no `f16`-eligible color textures.
pub fn can_narrow_f16(m: &Module) -> bool {
    (0..m.resources.len()).any(|i| is_f16_texture(m, ResourceId(i as u32)).is_some())
}

/// Range-driven GPU auto-`f16` narrowing pass: lowers pure linear filter / color subgraphs
/// (`Add`, `Sub`, `Mul`, `Neg`, `Min`, `Max`, `Clamp`, `Mix`, `Abs`, `Saturate`, `Swizzle`,
/// `Extract`, `Splat`, `Construct`) whose inputs originate from `<= 16-bit` color textures
/// (`Rgba16Float`, `Rgba8`) or `f16`-safe constants and whose operations are proven safe from
/// `half` overflow and catastrophic cancellation.
///
/// World positions, SDF distances, ray steps, divisions, transcendentals, unbounded HDR squares
/// (`c * c`), and unbounded constant amplifications stay `f32`. Returns the number of narrowed
/// operations across the module.
pub fn narrow_f16(m: &mut Module) -> usize {
    if !can_narrow_f16(m) {
        return 0;
    }
    let mut total_narrowed = 0usize;
    let n_funcs = m.functions.len();
    for fi in 0..n_funcs {
        let mut f = std::mem::take(&mut m.functions[fi]);
        let count = narrow_f16_fn(m, &mut f);
        total_narrowed += count;
        m.functions[fi] = f;
    }
    total_narrowed
}

fn narrow_f16_fn(m: &mut Module, f: &mut Function) -> usize {
    // Pass 1: classify `f16`-originating color texture sources, safe constants, and pure
    // narrowable ops in straight-line top-level SSA code.
    let mut ranges = crate::ranges::Ranges::new(f);
    let mut tex_sources: HashSet<ValueId> = HashSet::new();
    // Values proven bounded within `[-1.0, 1.0]` (e.g. `Rgba8` texels or unit constants/clamps).
    let mut unit_bounded: HashSet<ValueId> = HashSet::new();
    // Constant values eligible for direct `f16` materialization, mapped to `(min, max)` bounds.
    let mut const_bounds: HashMap<ValueId, (f32, f32)> = HashMap::new();
    let mut const_exprs: HashMap<ValueId, Expr> = HashMap::new();
    let mut cand: HashSet<ValueId> = HashSet::new();
    let mut arith_cands: HashSet<ValueId> = HashSet::new();
    let mut cand_deps: Vec<(ValueId, Vec<ValueId>)> = Vec::new();

    let is_f32_sv = |m: &Module, f: &Function, v: ValueId| -> bool {
        matches!(
            *m.types.get(f.value_ty(v)),
            TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)
        )
    };

    for s in &f.body {
        let Stmt::Let(v, e) = s else { continue };
        if !is_f32_sv(m, f, *v) {
            continue;
        }
        match e {
            Expr::Texture(
                TextureOp::Load | TextureOp::Sample | TextureOp::SampleLevel,
                res,
                _,
                _,
            ) => {
                if let Some(fmt) = is_f16_texture(m, *res) {
                    tex_sources.insert(*v);
                    if fmt == TextureFormat::Rgba8 {
                        unit_bounded.insert(*v);
                    }
                }
            }
            Expr::Const(Const::F32(x)) if is_f16_safe_const(*x) => {
                const_bounds.insert(*v, (*x, *x));
                const_exprs.insert(*v, e.clone());
                if x.abs() <= 1.0 {
                    unit_bounded.insert(*v);
                }
            }
            Expr::Zero(_) => {
                const_bounds.insert(*v, (0.0, 0.0));
                const_exprs.insert(*v, e.clone());
                unit_bounded.insert(*v);
            }
            Expr::Splat(a, _) if const_bounds.contains_key(a) => {
                let b = const_bounds[a];
                const_bounds.insert(*v, b);
                const_exprs.insert(*v, e.clone());
                if unit_bounded.contains(a) {
                    unit_bounded.insert(*v);
                }
            }
            Expr::Construct(_, args)
                if !args.is_empty() && args.iter().all(|a| const_bounds.contains_key(a)) =>
            {
                let mut lo = f32::INFINITY;
                let mut hi = f32::NEG_INFINITY;
                for a in args {
                    let (alo, ahi) = const_bounds[a];
                    lo = lo.min(alo);
                    hi = hi.max(ahi);
                }
                const_bounds.insert(*v, (lo, hi));
                const_exprs.insert(*v, e.clone());
                if lo >= -1.0 && hi <= 1.0 {
                    unit_bounded.insert(*v);
                }
            }
            _ => {
                let (is_pure, is_arith) = match e {
                    Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
                        (is_f32_sv(m, f, *a) && is_f32_sv(m, f, *b), true)
                    }
                    Expr::Unary(UnOp::Neg, a) => (is_f32_sv(m, f, *a), false),
                    Expr::Builtin(
                        Builtin::Min
                        | Builtin::Max
                        | Builtin::Clamp
                        | Builtin::Mix
                        | Builtin::Abs
                        | Builtin::Saturate,
                        args,
                    ) => (args.iter().all(|a| is_f32_sv(m, f, *a)), true),
                    Expr::Swizzle(a, _) | Expr::Extract(a, _) | Expr::Splat(a, _) => {
                        (is_f32_sv(m, f, *a), false)
                    }
                    Expr::Construct(_, args) => (args.iter().all(|a| is_f32_sv(m, f, *a)), false),
                    _ => (false, false),
                };
                if !is_pure {
                    continue;
                }
                let mut all_ok = true;
                let mut has_tex = false;
                let mut ops = Vec::new();
                e.for_each_value(&mut |op| {
                    ops.push(op);
                    if tex_sources.contains(&op) || cand.contains(&op) {
                        has_tex = true;
                    } else if !const_bounds.contains_key(&op) {
                        all_ok = false;
                    }
                });
                if !all_ok || !has_tex {
                    continue;
                }
                // Soundness guard:
                // 1. If `ranges` proves a static interval, require it within `[-4096, 4096]`.
                // 2. If `ranges` is `None` (unclamped `Rgba16Float` chain), only accept operations
                //    that cannot overflow `half` or suffer unbounded cancellation:
                //    - `Mul`: require either both operands unit-bounded, or one operand a
                //      non-expanding constant weight (`|k| <= 1.0`). Rejects `c * c` and `c * big`.
                //    - `Sub`: require both operands unit-bounded (`Rgba8` / clamped).
                //    - `Add`: reject adding large constants (`|k| > 4.0`).
                //    - `Mix`: require interpolant `t` in `[0, 1]`.
                let static_range = ranges.of(*v);
                if let Some((lo, hi)) = static_range {
                    if lo < -4096.0 || hi > 4096.0 {
                        continue;
                    }
                } else {
                    let is_unit = |u: ValueId| unit_bounded.contains(&u);
                    let const_abs_le = |u: ValueId, lim: f32| {
                        const_bounds.get(&u).is_some_and(|&(lo, hi)| lo >= -lim && hi <= lim)
                    };
                    let const_in_01 = |u: ValueId| {
                        const_bounds.get(&u).is_some_and(|&(lo, hi)| lo >= 0.0 && hi <= 1.0)
                    };
                    let op_safe = match e {
                        Expr::Binary(BinOp::Mul, a, b) => {
                            (is_unit(*a) && is_unit(*b))
                                || const_abs_le(*a, 1.0)
                                || const_abs_le(*b, 1.0)
                        }
                        Expr::Binary(BinOp::Sub, a, b) => is_unit(*a) && is_unit(*b),
                        Expr::Binary(BinOp::Add, a, b) => {
                            (!const_bounds.contains_key(a) || const_abs_le(*a, 4.0))
                                && (!const_bounds.contains_key(b) || const_abs_le(*b, 4.0))
                        }
                        Expr::Builtin(Builtin::Mix, args) if args.len() == 3 => {
                            const_in_01(args[2])
                                || ranges.of(args[2]).is_some_and(|(lo, hi)| lo >= 0.0 && hi <= 1.0)
                        }
                        Expr::Builtin(Builtin::Mix, _) => false,
                        _ => true,
                    };
                    if !op_safe {
                        continue;
                    }
                }
                // Propagate unit-boundedness for downstream ops.
                let result_unit = static_range.is_some_and(|(lo, hi)| lo >= -1.0 && hi <= 1.0)
                    || match e {
                        Expr::Builtin(Builtin::Saturate, _) => true,
                        Expr::Unary(UnOp::Neg, a)
                        | Expr::Swizzle(a, _)
                        | Expr::Extract(a, _)
                        | Expr::Splat(a, _) => unit_bounded.contains(a),
                        Expr::Builtin(Builtin::Min | Builtin::Max | Builtin::Abs, args) => {
                            args.iter().all(|a| unit_bounded.contains(a))
                        }
                        Expr::Builtin(Builtin::Mix, args) if args.len() == 3 => {
                            unit_bounded.contains(&args[0]) && unit_bounded.contains(&args[1])
                        }
                        Expr::Binary(BinOp::Mul, a, b) => {
                            unit_bounded.contains(a) && unit_bounded.contains(b)
                        }
                        Expr::Construct(_, args) => args.iter().all(|a| unit_bounded.contains(a)),
                        _ => false,
                    };
                if result_unit {
                    unit_bounded.insert(*v);
                }
                cand.insert(*v);
                if is_arith {
                    arith_cands.insert(*v);
                }
                cand_deps.push((*v, ops));
            }
        }
    }
    drop(ranges);

    // Require at least 3 narrowed arithmetic ops so conversion overhead is amortized cleanly.
    if arith_cands.len() < 3 {
        return 0;
    }

    // Prune non-arithmetic candidates (`Swizzle`, `Extract`, `Construct`, `Neg`, `Splat`) that
    // neither depend on nor feed any narrowed arithmetic op (avoiding pointless `f32->f16->f32`
    // round-trips).
    let mut active: HashSet<ValueId> = arith_cands.clone();
    // Forward pass: values consuming an active narrowed value stay active.
    for (v, ops) in &cand_deps {
        if ops.iter().any(|op| active.contains(op)) {
            active.insert(*v);
        }
    }
    // Backward pass: values feeding an active narrowed value stay active.
    for (v, ops) in cand_deps.iter().rev() {
        if active.contains(v) {
            for op in ops {
                if cand.contains(op) {
                    active.insert(*op);
                }
            }
        }
    }
    cand.retain(|v| active.contains(v));
    // Re-verify arithmetic count after pruning.
    if cand.iter().filter(|v| arith_cands.contains(v)).count() < 3 {
        return 0;
    }

    // Pass 2: rewrite top-level block, materializing `half` shadow values (`shadow[v]`) for each
    // narrowed candidate and converting back to `f32` only when consumed by non-narrowed code.
    let mut shadow: HashMap<ValueId, ValueId> = HashMap::new();
    let old_body = std::mem::take(&mut f.body);
    let mut new_body = Vec::with_capacity(old_body.len() + cand.len());

    // Precompute which values are referenced outside `cand` (or inside nested control flow).
    let mut external_use: HashSet<ValueId> = HashSet::new();
    fn mark_all(b: &Block, out: &mut HashSet<ValueId>) {
        for s in b {
            s.for_each_value(&mut |v| {
                out.insert(v);
            });
            for inner in s.blocks() {
                mark_all(inner, out);
            }
        }
    }
    for s in &old_body {
        match s {
            Stmt::Let(v, _) if cand.contains(v) => {}
            _ => {
                s.for_each_value(&mut |u| {
                    external_use.insert(u);
                });
                for inner in s.blocks() {
                    mark_all(inner, &mut external_use);
                }
            }
        }
    }

    // Helper to materialize a `const_sources` value directly in `f16` (zero runtime convert).
    fn materialize_f16_const(
        c: ValueId,
        m: &mut Module,
        f: &mut Function,
        const_exprs: &HashMap<ValueId, Expr>,
        shadow: &mut HashMap<ValueId, ValueId>,
        out: &mut Vec<Stmt>,
    ) -> ValueId {
        if let Some(&existing) = shadow.get(&c) {
            return existing;
        }
        let ty_h = f16_counterpart(&mut m.types, f.value_ty(c)).unwrap();
        let expr_h = match const_exprs.get(&c).cloned() {
            Some(Expr::Const(Const::F32(x))) => Expr::Const(Const::F16(x)),
            Some(Expr::Zero(_)) => Expr::Zero(ty_h),
            Some(Expr::Splat(a, n)) => {
                let ah = materialize_f16_const(a, m, f, const_exprs, shadow, out);
                Expr::Splat(ah, n)
            }
            Some(Expr::Construct(_, args)) => {
                let ah: Vec<ValueId> = args
                    .into_iter()
                    .map(|a| materialize_f16_const(a, m, f, const_exprs, shadow, out))
                    .collect();
                Expr::Construct(ty_h, ah)
            }
            _ => Expr::Convert(c, Scalar::F16),
        };
        let ch = f.new_value(ty_h);
        out.push(Stmt::Let(ch, expr_h));
        shadow.insert(c, ch);
        ch
    }

    // Track which `tex_sources` actually feed a surviving `cand` so unused converts aren't emitted.
    let mut used_tex: HashSet<ValueId> = HashSet::new();
    for (v, ops) in &cand_deps {
        if cand.contains(v) {
            for op in ops {
                if tex_sources.contains(op) {
                    used_tex.insert(*op);
                }
            }
        }
    }

    let mut narrowed_ops = 0usize;
    for stmt in old_body {
        match stmt {
            Stmt::Let(v, e) if used_tex.contains(&v) => {
                let ty_h = f16_counterpart(&mut m.types, f.value_ty(v)).unwrap();
                new_body.push(Stmt::Let(v, e));
                let vh = f.new_value(ty_h);
                new_body.push(Stmt::Let(vh, Expr::Convert(v, Scalar::F16)));
                shadow.insert(v, vh);
            }
            Stmt::Let(v, e) if cand.contains(&v) => {
                let ty_f32 = f.value_ty(v);
                let ty_h = f16_counterpart(&mut m.types, ty_f32).unwrap();
                let mut e_h = e.clone();
                if let Expr::Construct(ref mut cty, _) = e_h {
                    *cty = ty_h;
                }
                let mut missing_consts: Vec<ValueId> = Vec::new();
                e_h.for_each_value(&mut |op| {
                    if !shadow.contains_key(&op) && const_bounds.contains_key(&op) {
                        missing_consts.push(op);
                    }
                });
                for c in missing_consts {
                    materialize_f16_const(c, m, f, &const_exprs, &mut shadow, &mut new_body);
                }
                e_h.for_each_value_mut(&mut |op| {
                    let sh = *shadow.get(op).expect("all narrowed operands have f16 shadows");
                    *op = sh;
                });
                let vh = f.new_value(ty_h);
                new_body.push(Stmt::Let(vh, e_h));
                shadow.insert(v, vh);
                narrowed_ops += 1;
                if external_use.contains(&v) {
                    new_body.push(Stmt::Let(v, Expr::Convert(vh, Scalar::F32)));
                }
            }
            other => new_body.push(other),
        }
    }
    f.body = new_body;
    dce(f);
    narrowed_ops
}

#[cfg(test)]
mod narrow_f16_tests {
    use super::*;
    use super::super::inline_cpu;

    #[test]
    fn narrows_f16_texture_filter_chain_and_verifies() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v2f = m.types.vector_of(Scalar::F32, 2);
        let v3f = m.types.vector_of(Scalar::F32, 3);
        let v4f = m.types.vector_of(Scalar::F32, 4);
        let tex = m.add_resource(Resource {
            name: "src".into(),
            binding: 0,
            kind: ResourceKind::Texture {
                depth: false,
                dim: TexDim::D2,
                format: TextureFormat::Rgba16Float,
            },
            ty: v4f,
        });
        let smp = m.add_resource(Resource {
            name: "smp".into(),
            binding: 1,
            kind: ResourceKind::Sampler { comparison: false },
            ty: f32t,
        });
        let mut f = Function::new(
            "bloom_test",
            vec![Param { name: "uv".into(), ty: v2f, by_ref: true, mutable: false }],
            Some(v3f),
        );
        let uv = f.new_value(v2f);
        let z = f.new_value(f32t);
        let half = f.new_value(f32t);
        let half3 = f.new_value(v3f);
        let t0 = f.new_value(v4f);
        let t1 = f.new_value(v4f);
        let c0 = f.new_value(v3f);
        let c1 = f.new_value(v3f);
        let sum = f.new_value(v3f);
        let avg = f.new_value(v3f);
        let clamped = f.new_value(v3f);
        let z3 = f.new_value(v3f);
        f.body = vec![
            Stmt::Let(uv, Expr::Load(Place::root(PlaceRoot::Param(0)))),
            Stmt::Let(z, Expr::Const(Const::F32(0.0))),
            Stmt::Let(half, Expr::Const(Const::F32(0.5))),
            Stmt::Let(half3, Expr::Splat(half, 3)),
            Stmt::Let(z3, Expr::Splat(z, 3)),
            Stmt::Let(t0, Expr::Texture(TextureOp::SampleLevel, tex, Some(smp), vec![uv, z])),
            Stmt::Let(t1, Expr::Texture(TextureOp::SampleLevel, tex, Some(smp), vec![uv, z])),
            Stmt::Let(c0, Expr::Swizzle(t0, vec![0, 1, 2])),
            Stmt::Let(c1, Expr::Swizzle(t1, vec![0, 1, 2])),
            Stmt::Let(sum, Expr::Binary(BinOp::Add, c0, c1)),
            Stmt::Let(avg, Expr::Binary(BinOp::Mul, sum, half3)),
            Stmt::Let(clamped, Expr::Builtin(Builtin::Max, vec![avg, z3])),
            Stmt::Return(Some(clamped)),
        ];
        m.add_function(f);
        let n = narrow_f16(&mut m);
        assert!(n >= 5, "expected >= 5 narrowed ops, got {n}");
        crate::verify(&m).expect("narrowed module must verify");
        let has_f16 = m.functions[0]
            .values
            .iter()
            .any(|&t| matches!(m.types.get(t), TypeDef::Vector(Scalar::F16, 3)));
        assert!(has_f16, "expected vec3<f16> in narrowed function");
    }

    #[test]
    fn rejects_unbounded_hdr_square_and_r16_sub() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v2f = m.types.vector_of(Scalar::F32, 2);
        let v3f = m.types.vector_of(Scalar::F32, 3);
        let v4f = m.types.vector_of(Scalar::F32, 4);
        let hdr = m.add_resource(Resource {
            name: "hdr".into(),
            binding: 0,
            kind: ResourceKind::Texture {
                depth: false,
                dim: TexDim::D2,
                format: TextureFormat::Rgba16Float,
            },
            ty: v4f,
        });
        let smp = m.add_resource(Resource {
            name: "smp".into(),
            binding: 1,
            kind: ResourceKind::Sampler { comparison: false },
            ty: f32t,
        });
        let mut f = Function::new(
            "hdr_var",
            vec![Param { name: "uv".into(), ty: v2f, by_ref: true, mutable: false }],
            Some(v3f),
        );
        let uv = f.new_value(v2f);
        let z = f.new_value(f32t);
        let big = f.new_value(f32t);
        let big3 = f.new_value(v3f);
        let t0 = f.new_value(v4f);
        let c0 = f.new_value(v3f);
        let sq = f.new_value(v3f);
        let scaled = f.new_value(v3f);
        let diff = f.new_value(v3f);
        f.body = vec![
            Stmt::Let(uv, Expr::Load(Place::root(PlaceRoot::Param(0)))),
            Stmt::Let(z, Expr::Const(Const::F32(0.0))),
            Stmt::Let(big, Expr::Const(Const::F32(1024.0))),
            Stmt::Let(big3, Expr::Splat(big, 3)),
            Stmt::Let(t0, Expr::Texture(TextureOp::SampleLevel, hdr, Some(smp), vec![uv, z])),
            Stmt::Let(c0, Expr::Swizzle(t0, vec![0, 1, 2])),
            Stmt::Let(sq, Expr::Binary(BinOp::Mul, c0, c0)),
            Stmt::Let(scaled, Expr::Binary(BinOp::Mul, c0, big3)),
            Stmt::Let(diff, Expr::Binary(BinOp::Sub, sq, scaled)),
            Stmt::Return(Some(diff)),
        ];
        m.add_function(f);
        assert_eq!(narrow_f16(&mut m), 0, "unbounded HDR square/scale/sub must stay f32");
    }

    #[test]
    fn inline_cache_separates_nan_checked_from_unchecked_builds() {
        let make_mod = |nan_checked: bool| {
            let mut m = Module::default();
            let f32t = m.types.f32();
            if nan_checked {
                let d = m.add_data(Data {
                    name: "nan".into(),
                    ty: f32t,
                    value: ConstValue::Scalar(Const::F32(0.0)),
                });
                m.nan_message = Some((d, 4));
            }
            let mut f = Function::new(
                "main",
                vec![Param { name: "x".into(), ty: f32t, by_ref: false, mutable: false }],
                Some(f32t),
            );
            let px = f.new_value(f32t);
            let dead_div = f.new_value(f32t);
            let one = f.new_value(f32t);
            f.body = vec![
                Stmt::Let(px, Expr::Param(0)),
                Stmt::Let(dead_div, Expr::Binary(BinOp::Div, px, px)),
                Stmt::Let(one, Expr::Const(Const::F32(1.0))),
                Stmt::Return(Some(one)),
            ];
            let id = m.add_function(f);
            m.exports.push(("main".into(), id));
            m
        };
        let has_div = |m: &Module| {
            m.functions[0]
                .body
                .iter()
                .any(|s| matches!(s, Stmt::Let(_, Expr::Binary(BinOp::Div, ..))))
        };

        let mut unchecked = make_mod(false);
        inline_cpu(&mut unchecked).expect("inline unchecked");
        assert!(!has_div(&unchecked), "dead float div should be dropped without nan_message");

        let mut checked = make_mod(true);
        inline_cpu(&mut checked).expect("inline checked");
        assert!(
            has_div(&checked),
            "dead float div must be preserved with nan_message even after unchecked build cached it"
        );
    }
}
