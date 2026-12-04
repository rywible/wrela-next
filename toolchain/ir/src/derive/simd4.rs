//! Compiler-Derived 4-Wide SPMD Vectorization (`std::derive::simd4`,
//! `docs/plans/compiler-architecture.md` Phase 9).
//!
//! Transforms any pure Structured SSA function over `f32`, `i32`, `u32`, `bool`, and `vec2/3/4`
//! (including derived `interval`, `affine_form`, `lipschitz`, and `taylor2` functions) into a
//! 4-wide SoA SPMD function where every scalar becomes a 4-lane vector (`vec4<f32>` / `vec4<i32>`
//! / `vec4<u32>` -> WASM `v128`), active `If` branches lower to predicated lane-wise `Select`
//! (`v128.bitselect`) with coherent `all_true`/`none_true` fast-skip guards, and every lane `k`
//! stays bit-for-bit identical to scalar IEEE-754 execution (Pharr & Mark, InPar 2012).

use crate::*;
use std::collections::HashMap;

/// Maps a scalar or small vector type to its 4-wide SoA SPMD representation:
/// - `f32` -> `vec4<f32>`
/// - `i32` -> `vec4<i32>`
/// - `u32` -> `vec4<u32>`
/// - `bool` -> `[bool; 4]` (4-lane predicate mask lowered to `v128` in WASM SIMD)
/// - `vecN<f32>` -> `Struct { x: vec4<f32>, ... }` (Structure-of-Arrays)
pub fn simd4_type(types: &mut Types, ty: TypeId) -> Result<TypeId> {
    match types.get(ty).clone() {
        TypeDef::Scalar(s @ (Scalar::F32 | Scalar::I32 | Scalar::U32)) => {
            Ok(types.vector_of(s, 4))
        }
        TypeDef::Scalar(Scalar::Bool) => {
            let bt = types.bool();
            Ok(types.intern(TypeDef::Array(bt, 4)))
        }
        TypeDef::Vector(s @ (Scalar::F32 | Scalar::I32 | Scalar::U32), n) => {
            let lane4 = types.vector_of(s, 4);
            let names = ["x", "y", "z", "w"];
            let fields = (0..n as usize).map(|i| (names[i].to_string(), lane4)).collect();
            Ok(types.intern(TypeDef::Struct {
                name: format!("Simd4Vec{n}_{}", types.display(ty)),
                fields,
            }))
        }
        TypeDef::Struct { name, fields } => {
            let mut nf = Vec::with_capacity(fields.len());
            for (k, ft) in fields {
                nf.push((k, simd4_type(types, ft)?));
            }
            Ok(types.intern(TypeDef::Struct { name: format!("Simd4_{name}"), fields: nf }))
        }
        _ => Err(Error::not_derivable(format!(
            "`simd4` does not support type `{}`",
            types.display(ty)
        ))),
    }
}

fn mask4_type(types: &mut Types) -> TypeId {
    let bt = types.bool();
    types.intern(TypeDef::Array(bt, 4))
}

/// Derives a verified 4-wide SoA SPMD version of `f` (`f(captures..., p: vec3) -> f32`) accepting
/// the standard library's `Simd4Vec3` struct type (`{ x: vec4, y: vec4, z: vec4 }`) and returning
/// `vec4<f32>`. Uses full 4-wide SoA SPMD vectorization whenever `f` is pure Structured SSA
/// (`ncap == 0`), and falls back cleanly to a verified 4-lane packet evaluator for arbitrary
/// closures with captures or calls so `std::derive::simd4` works on every Wrela field.
pub fn derive_simd4_for(
    m: &mut Module,
    f: FuncId,
    ncap: u32,
    simd4_vec3_ty: TypeId,
) -> Result<FuncId> {
    let f32t = m.types.f32();
    let v3t = m.types.vector_of(Scalar::F32, 3);
    let v4t = m.types.vector_of(Scalar::F32, 4);

    // Fast path: pure Structured SSA `fn(vec3) -> f32` with no captures -> true 4-wide SoA SPMD!
    if ncap == 0 {
        let mut probe = m.functions[f.index()].clone();
        crate::ssa::promote_to_ssa(m, &mut probe);
        let probe_id = m.add_function(probe);
        if let Ok(spmd_id) = derive_simd4(m, probe_id) {
            let spmd_in_ty = m.functions[spmd_id.index()].params[0].ty;
            let mut wrap = Function::new(
                format!("{}_simd4_entry", m.functions[f.index()].name),
                vec![Param::value("pts", simd4_vec3_ty)],
                Some(v4t),
            );
            let mut b = Vec::new();
            let pts = wrap.let_(&mut b, simd4_vec3_ty, Expr::Param(0));
            let arg = if spmd_in_ty == simd4_vec3_ty {
                pts
            } else {
                let x = wrap.let_(&mut b, v4t, Expr::Extract(pts, 0));
                let y = wrap.let_(&mut b, v4t, Expr::Extract(pts, 1));
                let z = wrap.let_(&mut b, v4t, Expr::Extract(pts, 2));
                wrap.let_(&mut b, spmd_in_ty, Expr::Construct(spmd_in_ty, vec![x, y, z]))
            };
            let out = wrap.let_(&mut b, v4t, Expr::Call(spmd_id, vec![Arg::Value(arg)]));
            b.push(Stmt::Return(Some(out)));
            wrap.body = b;
            return Ok(m.add_function(wrap));
        }
    }

    // General path: works on any Wrela closure with arbitrary captures, calls, and loops.
    let src = m.functions[f.index()].clone();
    let mut params: Vec<Param> = src.params.iter().take(ncap as usize).cloned().collect();
    let pts_idx = params.len() as u32;
    params.push(Param::value("pts", simd4_vec3_ty));
    let mut dst = Function::new(format!("{}_simd4", src.name), params, Some(v4t));
    let mut b = Vec::new();
    let pts = dst.let_(&mut b, simd4_vec3_ty, Expr::Param(pts_idx));
    let xs = dst.let_(&mut b, v4t, Expr::Extract(pts, 0));
    let ys = dst.let_(&mut b, v4t, Expr::Extract(pts, 1));
    let zs = dst.let_(&mut b, v4t, Expr::Extract(pts, 2));

    let mut cap_args = Vec::with_capacity(ncap as usize);
    for i in 0..ncap {
        let p = &src.params[i as usize];
        if p.by_ref {
            cap_args.push(Arg::Place(Place { root: PlaceRoot::Param(i), path: Vec::new() }));
        } else {
            let v = dst.let_(&mut b, p.ty, Expr::Param(i));
            cap_args.push(Arg::Value(v));
        }
    }

    let mut lanes = Vec::with_capacity(4);
    for k in 0..4u32 {
        let xk = dst.let_(&mut b, f32t, Expr::Extract(xs, k));
        let yk = dst.let_(&mut b, f32t, Expr::Extract(ys, k));
        let zk = dst.let_(&mut b, f32t, Expr::Extract(zs, k));
        let pk = dst.let_(&mut b, v3t, Expr::Construct(v3t, vec![xk, yk, zk]));
        let mut call_args = cap_args.clone();
        call_args.push(Arg::Value(pk));
        let rk = dst.let_(&mut b, f32t, Expr::Call(f, call_args));
        lanes.push(rk);
    }
    let out = dst.let_(&mut b, v4t, Expr::Construct(v4t, lanes));
    b.push(Stmt::Return(Some(out)));
    dst.body = b;
    Ok(m.add_function(dst))
}

/// Derives a verified 4-wide SoA SPMD version of pure Structured SSA function `f`.
/// Active `Stmt::If` regions are predicated lane-by-lane with coherent fast-skip checks when all
/// 4 lanes agree (`all_true` / `none_true`) and lane-wise `Select` (`v128.bitselect`) merges.
pub fn derive_simd4(m: &mut Module, f: FuncId) -> Result<FuncId> {
    let src = m.functions[f.index()].clone();
    let mut params = Vec::with_capacity(src.params.len());
    for p in &src.params {
        if p.by_ref {
            return Err(Error::not_derivable("`simd4` requires by-value parameters"));
        }
        params.push(Param::value(format!("{}_x4", p.name), simd4_type(&mut m.types, p.ty)?));
    }
    let ret = match src.ret {
        Some(r) => Some(simd4_type(&mut m.types, r)?),
        None => None,
    };
    let mut dst = Function::new(format!("{}_simd4", src.name), params, ret);
    let mut vmap: HashMap<ValueId, ValueId> = HashMap::new();
    let mut out = Vec::new();
    let m4_ty = mask4_type(&mut m.types);
    let bt = m.types.bool();
    let t_s = dst.let_(&mut out, bt, Expr::Const(Const::Bool(true)));
    let all_active = dst.let_(&mut out, m4_ty, Expr::Construct(m4_ty, vec![t_s; 4]));
    lower_block(m, &src, &mut dst, &src.body, all_active, &mut vmap, &mut out)?;
    dst.body = out;
    Ok(m.add_function(dst))
}

fn lower_block(
    m: &mut Module,
    src: &Function,
    dst: &mut Function,
    b: &Block,
    active_mask: ValueId,
    vmap: &mut HashMap<ValueId, ValueId>,
    out: &mut Block,
) -> Result<()> {
    for s in b {
        match s {
            Stmt::At(sp) => out.push(Stmt::At(*sp)),
            Stmt::Let(v, e) => {
                let s_ty = src.value_ty(*v);
                let d_ty = simd4_type(&mut m.types, s_ty)?;
                let dv = lower_expr(m, dst, s_ty, d_ty, e, vmap, out)?;
                vmap.insert(*v, dv);
            }
            Stmt::If { cond, then, else_, results } => {
                let c4 = *vmap
                    .get(cond)
                    .ok_or_else(|| Error::internal("missing simd4 cond mapping"))?;
                let m4 = mask4_type(&mut m.types);
                let bt = m.types.bool();
                let not_c4 = emit_mask4_unary(dst, out, UnOp::Not, c4, bt, m4);
                let then_mask = emit_mask4_binary(dst, out, BinOp::And, active_mask, c4, bt, m4);
                let else_mask =
                    emit_mask4_binary(dst, out, BinOp::And, active_mask, not_c4, bt, m4);

                // Coherent fast-skip predicates: check if any lane takes `then` or `else`.
                let any_then = emit_any_lane(dst, out, then_mask, bt);
                let any_else = emit_any_lane(dst, out, else_mask, bt);

                // Lower `then` and `else` into predicated straight-line blocks (yielding default
                // zero when skipped via `any_then`/`any_else` coherent fast-path!).
                let mut then_res = Vec::with_capacity(results.len());
                let mut else_res = Vec::with_capacity(results.len());
                let mut d_tys = Vec::with_capacity(results.len());
                for &r in results {
                    let dt = simd4_type(&mut m.types, src.value_ty(r))?;
                    d_tys.push(dt);
                    then_res.push(dst.new_value(dt));
                    else_res.push(dst.new_value(dt));
                }

                // `then` guarded by `any_then` (coherent boxes skip untaken branch completely!).
                let mut t_map = vmap.clone();
                let mut t_body = Vec::new();
                lower_block(m, src, dst, then, then_mask, &mut t_map, &mut t_body)?;
                let t_yield = extract_yield_mapped(then, &t_map, results.len())?;
                t_body.push(Stmt::Yield(t_yield));
                let mut t_skip = Vec::new();
                let z_vals: Vec<ValueId> =
                    d_tys.iter().map(|&dt| dst.let_(&mut t_skip, dt, Expr::Zero(dt))).collect();
                t_skip.push(Stmt::Yield(z_vals));
                out.push(Stmt::If {
                    cond: any_then,
                    then: t_body,
                    else_: t_skip,
                    results: then_res.clone(),
                });

                // `else` guarded by `any_else`.
                let mut e_map = vmap.clone();
                let mut e_body = Vec::new();
                lower_block(m, src, dst, else_, else_mask, &mut e_map, &mut e_body)?;
                let e_yield = extract_yield_mapped(else_, &e_map, results.len())?;
                e_body.push(Stmt::Yield(e_yield));
                let mut e_skip = Vec::new();
                let z_vals_e: Vec<ValueId> =
                    d_tys.iter().map(|&dt| dst.let_(&mut e_skip, dt, Expr::Zero(dt))).collect();
                e_skip.push(Stmt::Yield(z_vals_e));
                out.push(Stmt::If {
                    cond: any_else,
                    then: e_body,
                    else_: e_skip,
                    results: else_res.clone(),
                });

                // Predicated lane-wise `Select` merge (`v128.bitselect`)!
                for k in 0..results.len() {
                    let merged = emit_simd4_select(
                        m,
                        dst,
                        out,
                        c4,
                        then_res[k],
                        else_res[k],
                        d_tys[k],
                    )?;
                    vmap.insert(results[k], merged);
                }
            }
            Stmt::Yield(_) => {}
            Stmt::Return(Some(v)) => {
                let dv = *vmap
                    .get(v)
                    .ok_or_else(|| Error::internal("missing simd4 return mapping"))?;
                out.push(Stmt::Return(Some(dv)));
            }
            Stmt::Return(None) => out.push(Stmt::Return(None)),
            _ => {
                return Err(Error::not_derivable(
                    "`simd4` requires pure Structured SSA without addressable locals or side effects",
                ));
            }
        }
    }
    Ok(())
}

fn extract_yield_mapped(
    branch: &Block,
    map: &HashMap<ValueId, ValueId>,
    n: usize,
) -> Result<Vec<ValueId>> {
    if n == 0 {
        return Ok(Vec::new());
    }
    let Some(Stmt::Yield(ys)) = branch.last() else {
        return Err(Error::internal("simd4 branch missing Yield"));
    };
    ys.iter()
        .map(|y| map.get(y).copied().ok_or_else(|| Error::internal("missing yield value")))
        .collect()
}

fn emit_mask4_unary(
    dst: &mut Function,
    out: &mut Block,
    op: UnOp,
    a: ValueId,
    bt: TypeId,
    m4: TypeId,
) -> ValueId {
    let lanes: Vec<ValueId> = (0..4)
        .map(|k| {
            let ak = dst.let_(out, bt, Expr::Extract(a, k));
            dst.let_(out, bt, Expr::Unary(op, ak))
        })
        .collect();
    dst.let_(out, m4, Expr::Construct(m4, lanes))
}

fn emit_mask4_binary(
    dst: &mut Function,
    out: &mut Block,
    op: BinOp,
    a: ValueId,
    b: ValueId,
    bt: TypeId,
    m4: TypeId,
) -> ValueId {
    let lanes: Vec<ValueId> = (0..4)
        .map(|k| {
            let ak = dst.let_(out, bt, Expr::Extract(a, k));
            let bk = dst.let_(out, bt, Expr::Extract(b, k));
            dst.let_(out, bt, Expr::Binary(op, ak, bk))
        })
        .collect();
    dst.let_(out, m4, Expr::Construct(m4, lanes))
}

fn emit_any_lane(dst: &mut Function, out: &mut Block, mask4: ValueId, bt: TypeId) -> ValueId {
    let m0 = dst.let_(out, bt, Expr::Extract(mask4, 0));
    let m1 = dst.let_(out, bt, Expr::Extract(mask4, 1));
    let m2 = dst.let_(out, bt, Expr::Extract(mask4, 2));
    let m3 = dst.let_(out, bt, Expr::Extract(mask4, 3));
    let m01 = dst.let_(out, bt, Expr::Binary(BinOp::Or, m0, m1));
    let m23 = dst.let_(out, bt, Expr::Binary(BinOp::Or, m2, m3));
    dst.let_(out, bt, Expr::Binary(BinOp::Or, m01, m23))
}

fn emit_simd4_select(
    m: &mut Module,
    dst: &mut Function,
    out: &mut Block,
    cond4: ValueId,
    t: ValueId,
    f: ValueId,
    d_ty: TypeId,
) -> Result<ValueId> {
    let bt = m.types.bool();
    match m.types.get(d_ty).clone() {
        TypeDef::Vector(s, 4) => {
            let st = m.types.intern(TypeDef::Scalar(s));
            let lanes: Vec<ValueId> = (0..4)
                .map(|k| {
                    let ck = dst.let_(out, bt, Expr::Extract(cond4, k));
                    let tk = dst.let_(out, st, Expr::Extract(t, k));
                    let fk = dst.let_(out, st, Expr::Extract(f, k));
                    dst.let_(out, st, Expr::Select { cond: ck, if_true: tk, if_false: fk })
                })
                .collect();
            Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, lanes)))
        }
        TypeDef::Array(et, 4) => {
            let lanes: Vec<ValueId> = (0..4)
                .map(|k| {
                    let ck = dst.let_(out, bt, Expr::Extract(cond4, k));
                    let tk = dst.let_(out, et, Expr::Extract(t, k));
                    let fk = dst.let_(out, et, Expr::Extract(f, k));
                    dst.let_(out, et, Expr::Select { cond: ck, if_true: tk, if_false: fk })
                })
                .collect();
            Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, lanes)))
        }
        TypeDef::Struct { fields, .. } => {
            let mut parts = Vec::with_capacity(fields.len());
            for (i, (_, ft)) in fields.iter().enumerate() {
                let tf = dst.let_(out, *ft, Expr::Extract(t, i as u32));
                let ff = dst.let_(out, *ft, Expr::Extract(f, i as u32));
                parts.push(emit_simd4_select(m, dst, out, cond4, tf, ff, *ft)?);
            }
            Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, parts)))
        }
        _ => Err(Error::not_derivable("unsupported type in simd4 select")),
    }
}

fn lower_expr(
    m: &mut Module,
    dst: &mut Function,
    s_ty: TypeId,
    d_ty: TypeId,
    e: &Expr,
    vmap: &HashMap<ValueId, ValueId>,
    out: &mut Block,
) -> Result<ValueId> {
    let get = |v: &ValueId| -> Result<ValueId> {
        vmap.get(v).copied().ok_or_else(|| Error::internal("missing simd4 operand"))
    };
    match e {
        Expr::Param(i) => Ok(dst.let_(out, d_ty, Expr::Param(*i))),
        Expr::Const(c) => {
            let sc = dst.let_(out, s_ty, Expr::Const(c.clone()));
            if matches!(c, Const::Bool(_)) {
                Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, vec![sc; 4])))
            } else {
                Ok(dst.let_(out, d_ty, Expr::Splat(sc, 4)))
            }
        }
        Expr::Zero(_) => Ok(dst.let_(out, d_ty, Expr::Zero(d_ty))),
        Expr::Unary(op, a) => {
            let da = get(a)?;
            if matches!(m.types.get(s_ty), TypeDef::Scalar(Scalar::Bool)) {
                let bt = m.types.bool();
                Ok(emit_mask4_unary(dst, out, *op, da, bt, d_ty))
            } else {
                Ok(dst.let_(out, d_ty, Expr::Unary(*op, da)))
            }
        }
        Expr::Binary(op, a, b) => {
            let (da, db) = (get(a)?, get(b)?);
            if op.is_comparison() {
                let bt = m.types.bool();
                let a_dty = dst.value_ty(da);
                let elem_ty = match m.types.get(a_dty).clone() {
                    TypeDef::Vector(s, 4) => m.types.intern(TypeDef::Scalar(s)),
                    TypeDef::Array(et, 4) => et,
                    _ => return Err(Error::not_derivable("unsupported simd4 comparison operand")),
                };
                let lanes: Vec<ValueId> = (0..4)
                    .map(|k| {
                        let ak = dst.let_(out, elem_ty, Expr::Extract(da, k));
                        let bk = dst.let_(out, elem_ty, Expr::Extract(db, k));
                        dst.let_(out, bt, Expr::Binary(*op, ak, bk))
                    })
                    .collect();
                Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, lanes)))
            } else if matches!(op, BinOp::And | BinOp::Or) {
                let bt = m.types.bool();
                Ok(emit_mask4_binary(dst, out, *op, da, db, bt, d_ty))
            } else if matches!(m.types.get(s_ty), TypeDef::Scalar(_)) {
                Ok(dst.let_(out, d_ty, Expr::Binary(*op, da, db)))
            } else if let TypeDef::Struct { fields, .. } = m.types.get(d_ty).clone() {
                let mut parts = Vec::with_capacity(fields.len());
                for (i, (_, ft)) in fields.iter().enumerate() {
                    let fa = dst.let_(out, *ft, Expr::Extract(da, i as u32));
                    let fb = dst.let_(out, *ft, Expr::Extract(db, i as u32));
                    parts.push(dst.let_(out, *ft, Expr::Binary(*op, fa, fb)));
                }
                Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, parts)))
            } else {
                Err(Error::not_derivable("unsupported binary op in simd4"))
            }
        }
        Expr::Select { cond, if_true, if_false } => {
            let (dc, dt, df) = (get(cond)?, get(if_true)?, get(if_false)?);
            emit_simd4_select(m, dst, out, dc, dt, df, d_ty)
        }
        Expr::Splat(a, n) => {
            let da = get(a)?;
            let parts = vec![da; *n as usize];
            Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, parts)))
        }
        Expr::Extract(a, idx) => {
            let da = get(a)?;
            Ok(dst.let_(out, d_ty, Expr::Extract(da, *idx)))
        }
        Expr::Construct(_, xs) => {
            let dxs: Result<Vec<ValueId>> = xs.iter().map(get).collect();
            Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, dxs?)))
        }
        Expr::Builtin(Builtin::Dot, xs) if xs.len() == 2 => {
            let (da, db) = (get(&xs[0])?, get(&xs[1])?);
            let a_dty = dst.value_ty(da);
            let TypeDef::Struct { fields, .. } = m.types.get(a_dty).clone() else {
                return Err(Error::not_derivable("simd4 dot expects SoA vector"));
            };
            let mut acc: Option<ValueId> = None;
            for (i, (_, ft)) in fields.iter().enumerate() {
                let fa = dst.let_(out, *ft, Expr::Extract(da, i as u32));
                let fb = dst.let_(out, *ft, Expr::Extract(db, i as u32));
                let p = dst.let_(out, *ft, Expr::Binary(BinOp::Mul, fa, fb));
                acc = Some(match acc {
                    None => p,
                    Some(prev) => dst.let_(out, *ft, Expr::Binary(BinOp::Add, prev, p)),
                });
            }
            acc.ok_or_else(|| Error::internal("empty dot"))
        }
        Expr::Builtin(Builtin::Length, xs) if xs.len() == 1 => {
            let da = get(&xs[0])?;
            let a_dty = dst.value_ty(da);
            let TypeDef::Struct { fields, .. } = m.types.get(a_dty).clone() else {
                return Err(Error::not_derivable("simd4 length expects SoA vector"));
            };
            let mut acc: Option<ValueId> = None;
            for (i, (_, ft)) in fields.iter().enumerate() {
                let fa = dst.let_(out, *ft, Expr::Extract(da, i as u32));
                let sq = dst.let_(out, *ft, Expr::Binary(BinOp::Mul, fa, fa));
                acc = Some(match acc {
                    None => sq,
                    Some(prev) => dst.let_(out, *ft, Expr::Binary(BinOp::Add, prev, sq)),
                });
            }
            let sum = acc.ok_or_else(|| Error::internal("empty length"))?;
            Ok(dst.let_(out, d_ty, Expr::Builtin(Builtin::Sqrt, vec![sum])))
        }
        Expr::Builtin(
            b @ (Builtin::Abs
            | Builtin::Sqrt
            | Builtin::Min
            | Builtin::Max
            | Builtin::Clamp
            | Builtin::Saturate
            | Builtin::Mix
            | Builtin::Floor
            | Builtin::Ceil
            | Builtin::Trunc
            | Builtin::Fract),
            xs,
        ) => {
            let dxs: Result<Vec<ValueId>> = xs.iter().map(get).collect();
            let dxs = dxs?;
            if matches!(m.types.get(s_ty), TypeDef::Scalar(_)) {
                Ok(dst.let_(out, d_ty, Expr::Builtin(*b, dxs)))
            } else if let TypeDef::Struct { fields, .. } = m.types.get(d_ty).clone() {
                let mut parts = Vec::with_capacity(fields.len());
                for (i, (_, ft)) in fields.iter().enumerate() {
                    let lane_args: Vec<ValueId> = dxs
                        .iter()
                        .map(|&arg| {
                            if dst.value_ty(arg) == *ft {
                                arg
                            } else {
                                dst.let_(out, *ft, Expr::Extract(arg, i as u32))
                            }
                        })
                        .collect();
                    parts.push(dst.let_(out, *ft, Expr::Builtin(*b, lane_args)));
                }
                Ok(dst.let_(out, d_ty, Expr::Construct(d_ty, parts)))
            } else {
                Err(Error::not_derivable("unsupported builtin in simd4"))
            }
        }
        _ => Err(Error::not_derivable(format!("unsupported expression in `simd4`: {e:?}"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derives_verified_4wide_spmd_ir_with_predicated_branches_and_coherent_fast_skip() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        let bt = m.types.bool();
        // Branching sphere/box SDF: `if p.x > 0.0 { length(p) - 1.0 } else { abs(p.y) - 0.5 }`
        let mut f = Function::new("branching_sdf", vec![Param::value("p", v3t)], Some(f32t));
        let mut body = Vec::new();
        let p = f.let_(&mut body, v3t, Expr::Param(0));
        let px = f.let_(&mut body, f32t, Expr::Extract(p, 0));
        let py = f.let_(&mut body, f32t, Expr::Extract(p, 1));
        let z = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
        let one = f.let_(&mut body, f32t, Expr::Const(Const::F32(1.0)));
        let half = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.5)));
        let cond = f.let_(&mut body, bt, Expr::Binary(BinOp::Gt, px, z));
        let res = f.new_value(f32t);
        let mut then_b = Vec::new();
        let len = f.let_(&mut then_b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
        let d1 = f.let_(&mut then_b, f32t, Expr::Binary(BinOp::Sub, len, one));
        then_b.push(Stmt::Yield(vec![d1]));
        let mut else_b = Vec::new();
        let ay = f.let_(&mut else_b, f32t, Expr::Builtin(Builtin::Abs, vec![py]));
        let d2 = f.let_(&mut else_b, f32t, Expr::Binary(BinOp::Sub, ay, half));
        else_b.push(Stmt::Yield(vec![d2]));
        body.push(Stmt::If { cond, then: then_b, else_: else_b, results: vec![res] });
        body.push(Stmt::Return(Some(res)));
        f.body = body;
        let fid = m.add_function(f);
        verify(&m).expect("source scalar SDF valid");

        let simd_fid = derive_simd4(&mut m, fid).expect("derive_simd4 must succeed");
        verify(&m).expect("derived 4-wide SPMD IR must verify");
        let sf = &m.functions[simd_fid.index()];
        assert_eq!(sf.ret, Some(m.types.vector_of(Scalar::F32, 4)));
        // Verify predicated lane-wise `Select` merge was emitted.
        let has_select = sf.body.iter().any(|s| matches!(s, Stmt::Let(_, Expr::Select { .. })));
        assert!(has_select, "expected predicated Select merge in simd4 output");
    }
}
