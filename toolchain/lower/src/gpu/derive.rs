//! `std::derive` GPU code inspection intrinsics: `work`, `strict_work`, `reads_only_input`,
//! and `kept_deps` (§14, §18.11).

use super::GpuCx;
use super::entry::check_recursion;
use crate::body::Fl;
use crate::instance::InstanceKey;
use crate::{Cx, ModuleBuilder};
use std::sync::Arc;
use wrela_diag::{Diagnostic, Span, codes};
use wrela_ir as ir;
use wrela_sema::mir;

/// `std::derive::work(f)` (language.md §14, §18.11): the most work one call of `f` does as GPU
/// code, a constant of the build. `f` is lowered in a GPU module of its own and counted as the
/// manifest counts an entry point (`ir::work::entry_work`, before flattening), knowing nothing
/// of what it captures or is given; unbounded is `u32::MAX`. The same number wherever it's
/// asked, on the CPU or in GPU code: each callable is counted once a build ([`Cx::works`]).
pub(super) fn work_call(fl: &mut Fl, c: &mir::Call, strict: bool) -> Option<ir::ValueId> {
    let key = callable_key(fl, c, "`work` counts")?;
    // In GPU code, what it reaches may be the module's own resources (a buffer it captures):
    // it's counted beside them. A count is of code, and reading one buffer costs what reading
    // another does, so an instance's count is the same in every module: counted once.
    let n = match fl.cx.works.get(&(key.clone(), strict)) {
        Some(n) => *n,
        None => {
            let beside = fl.mb.gpu.is_some().then_some(&*fl.mb);
            let n = count_work(fl.cx, &key, c.span, beside, strict);
            fl.cx.works.insert((key, strict), n);
            n
        }
    }?;
    let u = fl.mb.m.types.u32();
    Some(fl.value(u, ir::Expr::Const(ir::Const::U32(n))))
}

/// The callable a `std::derive` intrinsic's call `c` is given, its instance: E0700 where it's
/// neither a closure nor a named function (`does`: what the intrinsic does with it).
fn callable_key(fl: &mut Fl, c: &mir::Call, does: &str) -> Option<InstanceKey> {
    let Some(crate::body::Repr::Callable(callable, _)) = fl.callable_arg(&c.args[0]) else {
        fl.cx.err(Diagnostic::new(
            codes::E0700,
            c.args[0].span(),
            format!("{does} a closure or a named function"),
        ));
        return None;
    };
    Some(callable.instance_key())
}

/// [`work_call`]'s count of the callable `key`: `None` if it can't be GPU code (the errors say
/// why, with a note that `work` asked).
fn count_work(
    cx: &mut Cx,
    key: &InstanceKey,
    span: Span,
    beside: Option<&ModuleBuilder>,
    strict: bool,
) -> Option<u32> {
    let (mut mb, id) = as_gpu_code(cx, key, span, beside, "work")?;
    let div = crate::divides_by_std(cx);
    let cache_key = cx.pipeline_cache.and_then(|c| c.work_key(&mb.m, id, strict, div));
    if let (Some(c), Some(k)) = (cx.pipeline_cache, cache_key.as_deref())
        && let Some(hit) = c.get_work(k)
    {
        return Some(hit);
    }
    if strict {
        // As a strict kernel computes it (§11.3): its built-ins as the CPU's, std's code.
        mb.m.strict = true;
        ir::strict::lower_strict(&mut mb.m);
        crate::make_strict(cx, &mut mb);
        if div {
            crate::strict_divisions(cx, &mut mb);
        }
    }
    let mut w = ir::work::entry_work(&mb.m, id).work;
    if strict {
        // A kernel reads what it's given from its buffers, part by part where it's used (the
        // optimizer's `narrow_loads`), and a read of memory costs more than a register's: a
        // capture of a struct or an array is read from a storage buffer here too, so its reads
        // are counted as a kernel's are. (Its input, the last parameter, stays a value.)
        reads_captures_from_memory(&mut mb.m, id);
        // And as a kernel's count has it, of its code flattened: a small branch made selects
        // computes both its sides (`ir::opt::if_convert`), so the code a kernel runs can do more
        // than its source's count says. The more of the two.
        mb.m.entry_points.push(ir::EntryPoint {
            name: "counted".into(),
            stage: ir::Stage::Compute { workgroup_size: [1, 1, 1] },
            function: id,
            inputs: Vec::new(),
        });
        if ir::opt::flatten_gpu(&mut mb.m).is_ok() {
            let (each, _) = ir::work::module_work(&mb.m);
            if std::env::var("WRELA_DUMP_IR").as_deref() == Ok("work") {
                let all = ir::work::work_by_function(&mb.m, mb.m.entry_points[0].function);
                eprintln!(
                    "work strict_work `{}`: bound {:?}",
                    cx.source_name(key).unwrap_or_default(),
                    each.first().map(|e| e.work)
                );
                for (f, times, w) in all.iter().take(12) {
                    eprintln!("  {w:>10} {times:>8}x {}", mb.m.functions[f.index()].name);
                }
            }
            w = match (w, each.first().map(|e| e.work)) {
                (Some(a), Some(Some(b))) => Some(a.max(b)),
                (_, Some(None)) => None,
                (a, _) => a,
            };
        }
    }
    let out = w.map_or(u32::MAX, |w| u32::try_from(w).unwrap_or(u32::MAX));
    if let (Some(c), Some(k)) = (cx.pipeline_cache, cache_key.as_deref()) {
        c.put_work(k, out);
    }
    Some(out)
}

/// Function `id`'s captures (its parameters but the last) of a struct or an array type, each
/// read from a read-only storage buffer of its own in place of the parameter: what a kernel
/// given them reads ([`count_work`]).
fn reads_captures_from_memory(m: &mut ir::Module, id: ir::FuncId) {
    let params = m.functions[id.index()].params.clone();
    let mut swaps: std::collections::HashMap<u32, ir::ResourceId> = Default::default();
    for (i, p) in params.iter().enumerate().take(params.len().saturating_sub(1)) {
        let aggregate =
            matches!(m.types.get(p.ty), ir::TypeDef::Struct { .. } | ir::TypeDef::Array(..));
        if aggregate {
            let r = m.add_resource(ir::Resource {
                name: format!("capture{i}"),
                binding: 1000 + i as u32,
                kind: ir::ResourceKind::StorageRead,
                ty: p.ty,
            });
            swaps.insert(i as u32, r);
        }
    }
    if swaps.is_empty() {
        return;
    }
    let u = m.types.u32();
    let mut f = std::mem::take(&mut m.functions[id.index()]);
    let mut body = std::mem::take(&mut f.body);
    // A capture passed by reference is read through its place: the buffer's element.
    let mut head = Vec::new();
    let first = f.let_(&mut head, u, ir::Expr::Const(ir::Const::U32(0)));
    ir::visit::walk_mut(&mut body, &mut |s| {
        s.for_each_place_mut(&mut |p| {
            if let ir::PlaceRoot::Param(i) = p.root
                && let Some(&r) = swaps.get(&i)
                && params[i as usize].by_ref
            {
                p.root = ir::PlaceRoot::Resource(r);
                p.path.insert(0, ir::Proj::Index(first));
            }
        })
    });
    head.append(&mut body);
    body = head;
    ir::visit::expand(&mut body, &mut |s, out| match s {
        ir::Stmt::Let(v, ir::Expr::Param(i)) if swaps.contains_key(&i) => {
            let zero = f.let_(out, u, ir::Expr::Const(ir::Const::U32(0)));
            let at = ir::Place {
                root: ir::PlaceRoot::Resource(swaps[&i]),
                path: vec![ir::Proj::Index(zero)],
            };
            out.push(ir::Stmt::Let(v, ir::Expr::Load(at)));
        }
        s => out.push(s),
    });
    f.body = body;
    m.functions[id.index()] = f;
}

/// The callable `key` lowered as GPU code in a module of its own, for a derivation that reads its
/// code (`what`, the intrinsic's name): `None` if it can't be GPU code (the errors say why, with a
/// note that the intrinsic asked). Asked in a GPU module (`beside`), the module starts with its
/// types and resources, so a closure over a buffer the kernel was given reads that buffer.
fn as_gpu_code(
    cx: &mut Cx,
    key: &InstanceKey,
    span: Span,
    beside: Option<&ModuleBuilder>,
    what: &str,
) -> Option<(ModuleBuilder, ir::FuncId)> {
    let name = cx.source_name(key).unwrap_or_else(|| "the function".to_string());
    let label = format!("`{name}`, as `std::derive::{what}` reads it");
    let mut mb = ModuleBuilder::gpu(GpuCx::new(label, Arc::default(), None));
    if let Some(b) = beside {
        mb.m.types = b.m.types.clone();
        mb.m.resources = b.m.resources.clone();
        mb.type_cache = b.type_cache.clone();
    }
    let before = cx.diags.len();
    let id = cx.instance(&mut mb, key.clone(), None);
    cx.drain(&mut mb);
    check_recursion(cx, &mb);
    if wrela_diag::has_errors(&cx.diags[before..]) {
        let note = Diagnostic::new(
            codes::E0700,
            span,
            format!("`{what}` reads `{name}` as GPU code, which it can't be"),
        )
        .with_note(format!("`std::derive::{what}` reads what one call does on the GPU: the function must be one GPU code could call"));
        cx.err(note);
        return None;
    }
    Some((mb, id))
}

/// `std::derive::reads_only_input(f)` (language.md §14): whether `f`'s result depends on nothing
/// but what it's given: none of the values it captures, nothing outside it (a resource, a builtin
/// input). A constant of the build, as `work` is (`ir::depends`).
pub(super) fn reads_call(fl: &mut Fl, c: &mir::Call) -> Option<ir::ValueId> {
    let key = callable_key(fl, c, "`reads_only_input` reads")?;
    let beside = if fl.mb.gpu.is_some() { Some(&*fl.mb) } else { None };
    let (mb, id) = as_gpu_code(fl.cx, &key, c.span, beside, "reads_only_input")?;
    let f = &mb.m.functions[id.index()];
    // Its parameters: what it captures, then its input (the last).
    let inputs = f.params.len().saturating_sub(1) as u32;
    let d = ir::depends::depends(&mb.m, id);
    let only = !d.outside() && (0..inputs).all(|i| !d.on_param(i));
    let b = fl.mb.m.types.bool();
    Some(fl.value(b, ir::Expr::Const(ir::Const::Bool(only))))
}

/// `std::derive::kept_deps(f, value)` (language.md §14): `value` with every scalar of it that
/// `f`'s result can't depend on, as its first argument, set to zero: its parts `f` reads into its
/// result kept, followed through fields, components and elements (`ir::field_deps`), and the rest
/// zero. Two values whose kept parts are the same give `f` the same result for the same second
/// argument. A constant shape of the build, the same on the CPU and in GPU code.
pub(super) fn kept_deps_call(fl: &mut Fl, c: &mir::Call) -> Option<ir::ValueId> {
    let key = callable_key(fl, c, "`kept_deps` reads")?;
    let value = fl.arg_value(&c.args[1])?;
    let beside = if fl.mb.gpu.is_some() { Some(&*fl.mb) } else { None };
    let (mb, id) = as_gpu_code(fl.cx, &key, c.span, beside, "kept_deps")?;
    let f = &mb.m.functions[id.index()];
    // Its parameters: what it captures, then its two inputs: the value, then the other.
    let at = f.params.len().saturating_sub(2) as u32;
    let there = f.params.get(at as usize).map(|p| p.ty);
    let d = ir::field_deps::depends_fields(&mb.m, id);
    let keep = d.paths_of(at);
    let ty = fl.f.value_ty(value);
    Some(kept_part(fl, &mb.m.types, there, value, ty, &mut Vec::new(), &keep))
}

/// `value` (of type `ty` here, `there` in the module the paths are of) with its parts under
/// `path` that no path of `keep` reaches set to zero.
fn kept_part(
    fl: &mut Fl,
    there_types: &ir::Types,
    there: Option<ir::TypeId>,
    value: ir::ValueId,
    ty: ir::TypeId,
    path: &mut Vec<u32>,
    keep: &[Vec<u32>],
) -> ir::ValueId {
    if keep.iter().any(|k| path.starts_with(k)) {
        return value;
    }
    if !keep.iter().any(|k| k.starts_with(path)) {
        return fl.value(ty, ir::Expr::Zero(ty));
    }
    let def = fl.mb.m.types.get(ty).clone();
    let there_def = there.map(|t| there_types.get(t).clone());
    // The parts, each with its type here and there, where the two modules' types agree on them.
    let parts: Option<Vec<(ir::TypeId, Option<ir::TypeId>)>> = match (&def, &there_def) {
        (ir::TypeDef::Struct { fields, .. }, Some(ir::TypeDef::Struct { fields: tf, .. }))
            if fields.len() == tf.len() =>
        {
            Some(fields.iter().zip(tf).map(|(a, b)| (a.1, Some(b.1))).collect())
        }
        (ir::TypeDef::Vector(sc, n), Some(ir::TypeDef::Vector(_, tn))) if n == tn => {
            let st = fl.mb.m.types.scalar(*sc);
            Some((0..*n).map(|_| (st, None)).collect())
        }
        _ => None,
    };
    let Some(parts) = parts else {
        return value;
    };
    let mut out = Vec::with_capacity(parts.len());
    for (k, (pt, tt)) in parts.into_iter().enumerate() {
        let x = fl.value(pt, ir::Expr::Extract(value, k as u32));
        path.push(k as u32);
        out.push(kept_part(fl, there_types, tt, x, pt, path, keep));
        path.pop();
    }
    fl.value(ty, ir::Expr::Construct(ty, out))
}
