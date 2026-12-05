//! Hoisting invocation-invariant work out of GPU pipelines onto the CPU command recorder (§18.13).

use super::entry::block_space_for;
use super::{PipelineOut, UniformOut};
use crate::Cx;
use wrela_diag::Diagnostic;
use wrela_ir as ir;

/// The most work a shipped build's GPU code may do, each invocation again, to compute one value
/// the same for every invocation (§18.13): E0712 past it. Work past it that the CPU can do as
/// the GPU does moves there (`ir::hoist`); E0712 names what's left.
pub const MOST_SAME_WORK: u64 = 256;

/// Moves a flattened module's same work out of its invocations (`ir::hoist`), past
/// [`MOST_SAME_WORK`], reading the uniform block `uniform`: the values it moves onto the CPU.
/// Not in a debug build, whose CPU code traps where a float operation makes a NaN that the GPU's
/// would have given as a value (language.md §11).
pub(super) fn hoist_same_for(
    hoist: bool,
    debug: bool,
    m: &mut ir::Module,
    uniform: Option<ir::ResourceId>,
) -> Vec<ir::hoist::Hoisted> {
    match uniform {
        Some(u) if hoist && !debug => ir::hoist::hoist(m, u, MOST_SAME_WORK + 1),
        _ => Vec::new(),
    }
}

pub(super) fn hoisted_block_for(
    target: wrela_abi::Target,
    m: &mut ir::Module,
    uniform_res: Option<ir::ResourceId>,
    uniform: Option<UniformOut>,
    hoisted: &[ir::hoist::Hoisted],
) -> Option<UniformOut> {
    let mut out = uniform?;
    let Some(u) = uniform_res.filter(|_| !hoisted.is_empty()) else {
        return Some(out);
    };
    let ty = m.resources[u.index()].ty;
    (out.size, out.storage) = block_space_for(target, &m.types, ty);
    m.resources[u.index()].kind = ir::ResourceKind::Uniform { storage: out.storage };
    Some(out)
}

/// Where CPU code records a command of any pipeline with hoisted values (a dispatch or a draw),
/// computes the values its same work moved onto the CPU from the uniform block's values as the
/// shader would, and appends them to the block in a single pass over the CPU module.
pub(crate) fn record_hoisted_all(
    cx: &mut Cx,
    cpu: &mut ir::Module,
    pipelines: &[PipelineOut],
) -> Vec<usize> {
    let by_pipeline: std::collections::HashMap<u32, (&ir::Types, &[ir::hoist::Hoisted])> =
        pipelines
            .iter()
            .enumerate()
            .filter(|(_, p)| !p.hoisted.is_empty())
            .map(|(i, p)| (i as u32, (&p.module.types, p.hoisted.as_slice())))
            .collect();
    if by_pipeline.is_empty() {
        return Vec::new();
    }
    let mut failed: Vec<(u32, &'static str)> = Vec::new();
    let mut touched: Vec<usize> = Vec::new();
    for i in 0..cpu.functions.len() {
        let has_hoisted = ir::visit::any(&cpu.functions[i].body, &mut |s| {
            matches!(
                s,
                ir::Stmt::Eval(ir::Expr::Host(
                    ir::HostOp::Dispatch { pipeline: p, uniform: Some(_), .. }
                    | ir::HostOp::Draw { pipeline: p, uniform: Some(_), .. },
                    _,
                )) if by_pipeline.contains_key(p)
            )
        });
        if !has_hoisted {
            continue;
        }
        touched.push(i);
        let mut f = std::mem::take(&mut cpu.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        ir::visit::expand(&mut body, &mut |s, out| {
            let ir::Stmt::Eval(ir::Expr::Host(
                ir::HostOp::Dispatch { pipeline: p, uniform: Some(t), .. }
                | ir::HostOp::Draw { pipeline: p, uniform: Some(t), .. },
                args,
            )) = &s
            else {
                out.push(s);
                return;
            };
            let pipeline = *p;
            let Some(&(gpu, hoisted)) = by_pipeline.get(&pipeline) else {
                out.push(s);
                return;
            };
            let (t, block) = (*t, *args.last().expect("a block"));
            let ir::TypeDef::Struct { name, fields } = cpu.types.get(t).clone() else {
                failed.push((pipeline, "its uniform block isn't a struct"));
                out.push(s);
                return;
            };
            if hoisted.first().is_some_and(|h| h.field as usize != fields.len()) {
                failed.push((pipeline, "its uniform block's fields aren't the shader's"));
                out.push(s);
                return;
            }
            let mut vals: Vec<ir::ValueId> = (0..fields.len() as u32)
                .map(|k| f.let_(out, fields[k as usize].1, ir::Expr::Extract(block, k)))
                .collect();
            let mut all = fields.clone();
            for h in hoisted {
                let v = match h.count {
                    None => cpu_recipe(cpu, gpu, &mut f, out, block, t, &h.recipe, None),
                    // An array over a loop's counter: each pass's value, as a vector of four.
                    Some((start, end)) => (|| {
                        let ir::TypeDef::Array(wide, _) = gpu.get(h.ty).clone() else {
                            return None;
                        };
                        let wide = cpu_type(cpu, gpu, wide)?;
                        let ir::TypeDef::Vector(s, _) = cpu.types.get(wide).clone() else {
                            return None;
                        };
                        let scalar = cpu.types.intern(ir::TypeDef::Scalar(s));
                        // The counter as the loop holds it: a `u32` or an `i32`.
                        let counter = h.recipe.params.first()?.ty;
                        let signed =
                            matches!(gpu.get(counter), ir::TypeDef::Scalar(ir::Scalar::I32));
                        let u = cpu_type(cpu, gpu, counter)?;
                        let mut elems = Vec::new();
                        for k in 0..end {
                            if k < start {
                                elems.push(f.let_(out, wide, ir::Expr::Zero(wide)));
                                continue;
                            }
                            let k =
                                if signed { ir::Const::I32(k as i32) } else { ir::Const::U32(k) };
                            let c = f.let_(out, u, ir::Expr::Const(k));
                            let x =
                                cpu_recipe(cpu, gpu, &mut f, out, block, t, &h.recipe, Some(c))?;
                            let n = match cpu.types.get(f.value_ty(x)) {
                                ir::TypeDef::Vector(_, n) => u32::from(*n),
                                _ => 1,
                            };
                            let zero = f.let_(out, scalar, ir::Expr::Zero(scalar));
                            let parts = (0..4)
                                .map(|j| match (j < n, n) {
                                    (true, 1) => x,
                                    (true, _) => f.let_(out, scalar, ir::Expr::Extract(x, j)),
                                    (false, _) => zero,
                                })
                                .collect();
                            elems.push(f.let_(out, wide, ir::Expr::Construct(wide, parts)));
                        }
                        let array = cpu.types.intern(ir::TypeDef::Array(wide, end));
                        Some(f.let_(out, array, ir::Expr::Construct(array, elems)))
                    })(),
                };
                let Some(v) = v else {
                    failed.push((pipeline, "a hoisted value's recipe doesn't read as CPU code"));
                    return;
                };
                all.push((format!("hoisted{}", all.len() - fields.len()), f.value_ty(v)));
                vals.push(v);
            }
            let t2 = cpu.types.intern(ir::TypeDef::Struct { name, fields: all });
            let made = f.let_(out, t2, ir::Expr::Construct(t2, vals));
            let mut s = s;
            if let ir::Stmt::Eval(ir::Expr::Host(
                ir::HostOp::Dispatch { uniform, .. } | ir::HostOp::Draw { uniform, .. },
                args,
            )) = &mut s
            {
                *uniform = Some(t2);
                *args.last_mut().expect("a block") = made;
            }
            out.push(s);
        });
        f.body = body;
        cpu.functions[i] = f;
    }
    failed.sort_by_key(|&(p, _)| p);
    failed.dedup_by_key(|x| x.0);
    for (pipeline, why) in failed {
        cx.err(Diagnostic::internal(format!("pipeline {pipeline}'s hoisted values: {why}")));
    }
    touched
}

/// `recipe` (a hoisted value's, in the GPU module's types `gpu`) as CPU code appended to `out`,
/// its loads of the uniform block read from `block` (of the CPU's type `t`): its value.
fn cpu_recipe(
    cpu: &mut ir::Module,
    gpu: &ir::Types,
    f: &mut ir::Function,
    out: &mut ir::Block,
    block: ir::ValueId,
    t: ir::TypeId,
    recipe: &ir::Function,
    counter: Option<ir::ValueId>,
) -> Option<ir::ValueId> {
    let mut map: std::collections::HashMap<ir::ValueId, ir::ValueId> = Default::default();
    for s in &recipe.body {
        match s {
            ir::Stmt::Let(v, e) => {
                let ty = cpu_type(cpu, gpu, recipe.value_ty(*v))?;
                let e = match e {
                    // A loop's counter, this pass's.
                    ir::Expr::Param(0) => {
                        map.insert(*v, counter?);
                        continue;
                    }
                    ir::Expr::Load(p) => {
                        let (mut at, mut at_ty) = (block, t);
                        for x in &p.path {
                            if let ir::Proj::Index(i) = x {
                                // An array's element, a vector's component or a matrix's
                                // column: IR indexes each of them.
                                let e = match cpu.types.get(at_ty).clone() {
                                    ir::TypeDef::Array(e, _) => e,
                                    ir::TypeDef::Vector(s, _) => {
                                        cpu.types.intern(ir::TypeDef::Scalar(s))
                                    }
                                    ir::TypeDef::Matrix(_, r) => {
                                        cpu.types.intern(ir::TypeDef::Vector(ir::Scalar::F32, r))
                                    }
                                    _ => return None,
                                };
                                at = f.let_(out, e, ir::Expr::ExtractDyn(at, *map.get(i)?));
                                at_ty = e;
                                continue;
                            }
                            let k = match x {
                                ir::Proj::Field(k) => *k,
                                ir::Proj::Comp(k) => u32::from(*k),
                                ir::Proj::Index(_) => unreachable!(),
                            };
                            let next = match cpu.types.get(at_ty).clone() {
                                ir::TypeDef::Struct { fields, .. } => fields.get(k as usize)?.1,
                                ir::TypeDef::Vector(s, _) => {
                                    cpu.types.intern(ir::TypeDef::Scalar(s))
                                }
                                _ => return None,
                            };
                            at = f.let_(out, next, ir::Expr::Extract(at, k));
                            at_ty = next;
                        }
                        if at_ty != ty {
                            return None;
                        }
                        map.insert(*v, at);
                        continue;
                    }
                    ir::Expr::Construct(ct, xs) => {
                        ir::Expr::Construct(cpu_type(cpu, gpu, *ct)?, xs.clone())
                    }
                    ir::Expr::Zero(zt) => ir::Expr::Zero(cpu_type(cpu, gpu, *zt)?),
                    e => e.clone(),
                };
                let mut e = e;
                let mut ok = true;
                e.for_each_value_mut(&mut |y| match map.get(y) {
                    Some(z) => *y = *z,
                    None => ok = false,
                });
                if !ok {
                    return None;
                }
                map.insert(*v, f.let_(out, ty, e));
            }
            ir::Stmt::Return(Some(v)) => return map.get(v).copied(),
            _ => return None,
        }
    }
    None
}

/// GPU type `t` (of `gpu`) as the CPU module's: numbers, vectors, matrices and structs of them.
fn cpu_type(cpu: &mut ir::Module, gpu: &ir::Types, t: ir::TypeId) -> Option<ir::TypeId> {
    let d = match gpu.get(t).clone() {
        d @ (ir::TypeDef::Scalar(_) | ir::TypeDef::Vector(..) | ir::TypeDef::Matrix(..)) => d,
        ir::TypeDef::Array(e, n) => ir::TypeDef::Array(cpu_type(cpu, gpu, e)?, n),
        ir::TypeDef::Struct { name, fields } => {
            let mut out = Vec::new();
            for (n, ft) in fields {
                out.push((n, cpu_type(cpu, gpu, ft)?));
            }
            ir::TypeDef::Struct { name, fields: out }
        }
        _ => return None,
    };
    Some(cpu.types.intern(d))
}
