//! GPU module construction for pipeline entry points: binding layout, stage limit checks,
//! compute/render preparation, varying layout, entry parameter binding, and standalone checking.

use super::interface::{
    EntryParams, Interface, Leaf, ParamClass, bind_at, class_of, field_class, group_field_names,
    group_fields, group_skeleton, is_resource_ty, ret_type,
};
use super::intrinsics::{check_uniformity, check_workgroup};
use super::record::{DOMAIN, ORIGIN};
use super::{GpuCx, PipelineKey, PipelineKind, UniformOut};
use crate::body::{Fl, Repr};
use crate::instance::{Bound, InstanceKey};
use crate::{Cx, ModuleBuilder};
use std::sync::Arc;
use wrela_abi::manifest::{BindingKind, BindingStage, ResourceBinding};
use wrela_diag::{Diagnostic, Span, codes};
use wrela_ir as ir;
use wrela_sema::defs::{Entry, Lang, Mode};
use wrela_sema::gpu::FragmentOutput;
use wrela_sema::thir::ConstArg;
use wrela_sema::ty::*;

/// The value of each of `iface`'s `const` parameters, in its order, from `key`'s `const`
/// arguments: what its shaders fold (§18.1).
pub(super) fn iface_consts(iface: &Interface, key: &PipelineKey) -> Vec<ir::Const> {
    let values = key.consts();
    (iface.consts.iter())
        .map(|l| {
            let c = values
                .iter()
                .find(|&&(e, i, _)| (e, i) == (l.entry, l.param))
                .map_or(ConstArg::U32(0), |&(_, _, c)| c);
            crate::assoc::ir_const(c)
        })
        .collect()
}

/// How diagnostics name the entry point `name` of a module: "the `@compute` kernel `fill`".
fn describe_entry(stage: Entry, name: &str) -> String {
    match stage {
        Entry::Compute(_) => format!("the `@compute` kernel `{name}`"),
        Entry::Vertex => format!("the vertex shader `{name}`"),
        Entry::Fragment => format!("the fragment shader `{name}`"),
    }
}

/// A GPU module for some entry points, before their functions are lowered.
struct EntryModule {
    mb: ModuleBuilder,
    /// Each entry point's instance key, with the resource bound to each parameter.
    keys: Vec<InstanceKey>,
    bindings: Vec<ResourceBinding>,
    uniform: Option<UniformOut>,
}

/// A GPU module for the entry points of `iface`, the first of them a `stage`: its buffers
/// bound (bindings from 1, in the interface's order), its uniform block (binding 0) and, for a
/// kernel, `num_workgroups`.
fn entry_module(
    cx: &mut Cx,
    iface: Arc<Interface>,
    stage: Entry,
    consts: Option<Vec<ir::Const>>,
) -> EntryModule {
    let checked = cx.checked;
    let program = &checked.program;
    let what = describe_entry(stage, &program.func(iface.entries[0].func).name);
    let mut gpu = GpuCx::new(what.clone(), iface.clone(), Some(stage));
    gpu.consts = consts;
    let mut mb = ModuleBuilder::gpu(gpu);
    // A pipeline any of whose entry points is `@strict` computes as the CPU does (§11.3).
    mb.m.strict = iface.entries.iter().any(|e| program.func(e.func).attrs.strict.is_some());
    // What each parameter is bound to: a group's fields as they're bound below.
    let mut resources: Vec<Vec<Option<Bound>>> = Vec::new();
    for entry in &iface.entries {
        let mut params = Vec::new();
        for &(t, ref class) in &entry.params {
            params.push((*class == ParamClass::Group).then(|| group_skeleton(cx, t)));
        }
        resources.push(params);
    }
    let bind = |resources: &mut Vec<Vec<Option<Bound>>>, leaf: &Leaf, r: ir::ResourceId| {
        let slot = &mut resources[leaf.entry][leaf.param];
        match slot {
            Some(group) if !leaf.path.is_empty() => bind_at(group, &leaf.path, r),
            _ => *slot = Some(Bound::One(r)),
        }
    };
    let mut bindings = Vec::new();
    for leaf in &iface.bound {
        let (e, i) = (leaf.entry, leaf.param);
        let param = &program.func(iface.entries[e].func).params[i];
        let name = leaf.field_name();
        let binding = 1 + bindings.len() as u32;
        // A render pipeline's binding is its own shader's (`Interface::bound`).
        let stage = match stage {
            Entry::Compute(_) => BindingStage::Both,
            _ if e == 0 => BindingStage::Vertex,
            _ => BindingStage::Fragment,
        };
        let Some((id, kinds)) = add_bound(cx, &mut mb, &leaf.class, &name, binding, param.span)
        else {
            continue;
        };
        for (k, (kind, format)) in kinds.into_iter().enumerate() {
            bindings.push(ResourceBinding { binding: binding + k as u32, kind, stage, format });
        }
        bind(&mut resources, leaf, id);
    }
    // A lifted build's literals: a buffer every pipeline binds, after the others (§23).
    let literals = crate::lift::len(cx);
    if literals > 0 {
        let binding = 1 + bindings.len() as u32;
        let ty = mb.m.types.f32();
        let kind = ir::ResourceKind::StorageRead;
        let id = mb.m.add_resource(ir::Resource { name: "literals".into(), binding, kind, ty });
        bindings.push(ResourceBinding {
            binding,
            kind: BindingKind::Read,
            stage: BindingStage::Both,
            format: None,
        });
        if let Some(g) = mb.gpu.as_mut() {
            g.literals = Some(id);
        }
    }
    // Workgroup memory: one array per `Shared` parameter.
    let mut workgroup_bytes = 0u32;
    for (e, entry) in iface.entries.iter().enumerate() {
        for (i, (_, class)) in entry.params.iter().enumerate() {
            let ParamClass::Workgroup { elem, len, atomic } = *class else { continue };
            let param = &program.func(entry.func).params[i];
            let Some(et) = cx.lower_ty(&mut mb, elem, param.span) else {
                cx.holds_nothing("workgroup memory", elem, param.span);
                continue;
            };
            if let Some(e) = half_payload(&mb.m.types, et) {
                let shown = mb.m.types.display(e);
                let d = Diagnostic::new(
                    codes::E0602,
                    param.span,
                    format!("workgroup memory can't hold `{shown}`: it has an `f16` in a payload"),
                )
                .with_note(
                    "memory holds an enum's payloads as 32-bit words, and an `f16` is half of one",
                )
                .with_help("make the payload an `f32`, converting with `f16(x)` where it's read");
                cx.err(d);
                continue;
            }
            let et = if atomic { atomic_of(&mut mb, et) } else { et };
            if len == 0 {
                let d =
                    Diagnostic::new(codes::E0602, param.span, "workgroup memory of no elements");
                cx.err(d);
                continue;
            }
            let ty = mb.m.types.intern(ir::TypeDef::Array(et, len));
            workgroup_bytes =
                workgroup_bytes.saturating_add(ir::layout::layout(&mb.m.types, ty).size);
            let kind = ir::ResourceKind::Workgroup;
            let res = ir::Resource { name: param.name.clone(), binding: u32::MAX, kind, ty };
            resources[e][i] = Some(Bound::One(mb.m.add_resource(res)));
        }
    }
    let max = cx.data.target.limits().device.max_workgroup_storage_size;
    if workgroup_bytes > max {
        let at = program.func(iface.entries[0].func).sig_span;
        cx.err(
            Diagnostic::new(
                codes::E0602,
                at,
                format!(
                    "{what} has {workgroup_bytes} bytes of workgroup memory; the machine's limit is {max}"
                ),
            )
            .with_help("share fewer elements, or smaller ones"),
        );
    }
    let uniform = bind_uniform(cx, &mut mb, &iface);
    check_storage_buffers(cx, &iface, uniform.as_ref());
    check_stage_limits(cx, &iface);
    if let Entry::Compute(_) = stage {
        // num_workgroups, for `Slots` indexing anywhere in the module.
        let u = mb.m.types.u32();
        let ty = mb.m.types.intern(ir::TypeDef::Struct {
            name: "NumWorkgroups".into(),
            fields: vec![("x".into(), u), ("y".into(), u), ("z".into(), u)],
        });
        let nwg = mb.m.add_resource(ir::Resource {
            name: "num_workgroups".into(),
            binding: u32::MAX,
            kind: ir::ResourceKind::Private,
            ty,
        });
        if let Some(g) = mb.gpu.as_mut() {
            g.num_workgroups = Some(nwg);
        }
    }
    let keys = iface
        .entries
        .iter()
        .zip(resources)
        .map(|(e, resources)| InstanceKey::Fn {
            func: e.func,
            substs: e.substs.clone(),
            callables: Vec::new(),
            resources,
        })
        .collect();
    EntryModule { mb, keys, bindings, uniform }
}

/// What a resource binding is in the manifest: its kind, and a colour texture's format.
type Binds = Vec<(BindingKind, Option<wrela_abi::stream::TextureFormat>)>;

/// Adds the resource what's of `class` (a parameter, or a group's field) is bound to, at
/// `binding`, named `name`: its id, and the manifest's kind (and format) of each binding it
/// takes (an `Append` takes two: its items, then its count). `None` for a class that isn't
/// bound, or a buffer of what has no runtime value (reported).
fn add_bound(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    class: &ParamClass,
    name: &str,
    binding: u32,
    span: Span,
) -> Option<(ir::ResourceId, Binds)> {
    let (kind, ty, bk, format) = match *class {
        ParamClass::Append { elem } => {
            let Some(ty) = cx.lower_ty(mb, elem, span) else {
                cx.holds_nothing("buffer", elem, span);
                return None;
            };
            let kind = ir::ResourceKind::StorageReadWrite;
            let id = mb.m.add_resource(ir::Resource { name: name.to_string(), binding, kind, ty });
            let count = mb.m.types.intern(ir::TypeDef::Atomic(ir::Scalar::U32));
            let name = format!("{name}_count");
            mb.m.add_resource(ir::Resource { name, binding: binding + 1, kind, ty: count });
            return Some((
                id,
                vec![(BindingKind::ReadWrite, None), (BindingKind::ReadWrite, None)],
            ));
        }
        ParamClass::Buffer { elem, read_write, atomic } => {
            let Some(ty) = cx.lower_ty(mb, elem, span) else {
                cx.holds_nothing("buffer", elem, span);
                return None;
            };
            let ty = if atomic {
                match mb.m.types.get(ty) {
                    &ir::TypeDef::Scalar(s @ (ir::Scalar::U32 | ir::Scalar::I32)) => {
                        mb.m.types.intern(ir::TypeDef::Atomic(s))
                    }
                    _ => {
                        cx.err(Diagnostic::new(codes::E0602, span, "atomics are `u32`s or `i32`s"));
                        return None;
                    }
                }
            } else {
                ty
            };
            if read_write {
                (ir::ResourceKind::StorageReadWrite, ty, BindingKind::ReadWrite, None)
            } else {
                (ir::ResourceKind::StorageRead, ty, BindingKind::Read, None)
            }
        }
        ParamClass::Texture { storage: true, dim, format, .. } => {
            let bk = match dim {
                ir::TexDim::D3 => BindingKind::StorageTexture3d,
                ir::TexDim::D2Array => BindingKind::StorageTextureArray,
                _ => BindingKind::StorageTexture,
            };
            let kind = ir::ResourceKind::StorageTexture { dim, format };
            (kind, mb.m.types.u32(), bk, Some(format))
        }
        ParamClass::Texture { depth, dim, format, .. } => {
            let bk = match (depth, dim) {
                (true, ir::TexDim::D2Array) => BindingKind::DepthTextureArray,
                (true, _) => BindingKind::DepthTexture,
                (false, ir::TexDim::D3) => BindingKind::Texture3d,
                (false, ir::TexDim::D2Array) => BindingKind::TextureArray,
                (false, ir::TexDim::Cube) => BindingKind::TextureCube,
                (false, ir::TexDim::D2) => BindingKind::Texture,
            };
            let kind = ir::ResourceKind::Texture { depth, dim, format };
            (kind, mb.m.types.u32(), bk, (!depth).then_some(format))
        }
        // The level read (a texture), then the level written (a storage texture): the second
        // resource's id is the first's plus one.
        ParamClass::MipStep { format } => {
            let u = mb.m.types.u32();
            let read = ir::ResourceKind::Texture { depth: false, dim: ir::TexDim::D2, format };
            let id = mb.m.add_resource(ir::Resource {
                name: name.to_string(),
                binding,
                kind: read,
                ty: u,
            });
            let write = ir::ResourceKind::StorageTexture { dim: ir::TexDim::D2, format };
            let name = format!("{name}_out");
            mb.m.add_resource(ir::Resource { name, binding: binding + 1, kind: write, ty: u });
            return Some((
                id,
                vec![
                    (BindingKind::Texture, Some(format)),
                    (BindingKind::StorageTexture, Some(format)),
                ],
            ));
        }
        ParamClass::Sampler { comparison } => {
            let bk = if comparison { BindingKind::ComparisonSampler } else { BindingKind::Sampler };
            (ir::ResourceKind::Sampler { comparison }, mb.m.types.u32(), bk, None)
        }
        _ => return None,
    };
    let id = mb.m.add_resource(ir::Resource { name: name.to_string(), binding, kind, ty });
    Some((id, vec![(bk, format)]))
}

/// The uniform block resource (binding 0), from the interface's uniforms: those with a runtime
/// value, as CPU code packs them (`uniform_block`).
fn bind_uniform(cx: &mut Cx, mb: &mut ModuleBuilder, iface: &Interface) -> Option<UniformOut> {
    let checked = cx.checked;
    let program = &checked.program;
    let mut fields = Vec::new();
    let mut map = Vec::new();
    for u in &iface.uniforms {
        let span = program.func(iface.entries[u.entry].func).params[u.param].span;
        if !wrela_sema::traits::implements_builtin(program, u.ty, Lang::GpuData) {
            cx.err(wrela_sema::gpu::not_gpu_data(program, &u.name, u.ty, span));
            return None;
        }
        match cx.lower_ty(mb, u.ty, span) {
            Some(it) => {
                map.push(Some(fields.len() as u32));
                fields.push((u.field_name(), it));
            }
            None => map.push(None),
        }
    }
    // Over a domain, its size last.
    let domain = iface.over.then(|| {
        let v3 = mb.m.types.vector_of(ir::Scalar::U32, 3);
        fields.push((DOMAIN.to_string(), v3));
        fields.len() as u32 - 1
    });
    // With an origin, it last.
    let origin = iface.origin.then(|| {
        let v3 = mb.m.types.vector_of(ir::Scalar::U32, 3);
        fields.push((ORIGIN.to_string(), v3));
        fields.len() as u32 - 1
    });
    if let Some(g) = mb.gpu.as_mut() {
        g.uniform_fields = map;
        g.domain_field = domain;
        g.origin_field = origin;
    }
    if fields.is_empty() {
        return None;
    }
    let names: Vec<String> =
        iface.entries.iter().map(|e| ir::ident(&program.func(e.func).name)).collect();
    let ty =
        mb.m.types
            .intern(ir::TypeDef::Struct { name: format!("Uniforms_{}", names.join("_")), fields });
    let (size, storage) = block_space(cx, &mb.m.types, ty);
    // Named `u`: a creature's shader reads it a thousand times or more, each written out in the
    // WGSL with its whole path.
    let id = mb.m.add_resource(ir::Resource {
        name: "u".into(),
        binding: 0,
        kind: ir::ResourceKind::Uniform { storage },
        ty,
    });
    if let Some(g) = mb.gpu.as_mut() {
        g.uniform = Some(id);
    }
    Some(UniformOut { binding: 0, size, storage })
}

/// A uniform block of type `ty`: its size, and whether it's a read-only storage binding.
/// A uniform binding has stricter WGSL layout rules (16-byte array/struct stride) and WebGPU's
/// 64 KiB uniform-binding ceiling; otherwise the same bytes are a read-only storage binding.
pub(super) fn block_space_for(_target: wrela_abi::Target, types: &ir::Types, ty: ir::TypeId) -> (u32, bool) {
    let size = ir::layout::round_up(16, ir::layout::layout(types, ty).size);
    let storage = !ir::layout::uniform_compatible(types, ty) || size > 65_536;
    (size, storage)
}

fn block_space(cx: &Cx, types: &ir::Types, ty: ir::TypeId) -> (u32, bool) {
    block_space_for(cx.data.target, types, ty)
}

/// The storage buffers a stage of a pipeline may bind on the target (`TargetLimits`).
pub(super) fn storage_buffers_per_stage_for(target: wrela_abi::Target) -> usize {
    target.limits().storage_buffers_per_stage
}

fn storage_buffers_per_stage(cx: &Cx) -> usize {
    storage_buffers_per_stage_for(cx.data.target)
}

/// E0602 when a shader of a pipeline binds more storage buffers than a stage may on WebGPU:
/// its own buffers (each shader's are its own bindings, which the other doesn't see), and the
/// uniform block when that's in storage space and a lifted build's literals, which both see.
fn check_storage_buffers(cx: &mut Cx, iface: &Interface, uniform: Option<&UniformOut>) {
    let in_storage = uniform.is_some_and(|u| u.storage);
    let shared = usize::from(in_storage) + usize::from(crate::lift::len(cx) > 0);
    let max = storage_buffers_per_stage(cx);
    for e in 0..iface.entries.len() {
        // An `Append` is two buffers.
        let buffers: Vec<&Leaf> = iface
            .bound
            .iter()
            .filter(|l| l.entry == e)
            .flat_map(|l| match l.class {
                ParamClass::Buffer { .. } => vec![l],
                ParamClass::Append { .. } => vec![l, l],
                _ => Vec::new(),
            })
            .collect();
        let n = buffers.len() + shared;
        if n <= max {
            continue;
        }
        let checked = cx.checked;
        let program = &checked.program;
        let func = program.func(iface.entries[e].func);
        // Where it goes over: the first buffer past the limit, else the uniform block's first
        // value.
        let (span, past) = match buffers.get(max) {
            Some(l) => (leaf_span(cx, iface, l), Some(l.name.clone())),
            None => {
                (iface.uniforms.first().map_or(func.sig_span, |u| leaf_span(cx, iface, u)), None)
            }
        };
        let what = stage_name(cx, iface, e);
        let mut d = Diagnostic::new(
            codes::E0602,
            span,
            format!("{what} binds {n} storage buffers, and a stage can have at most {max}"),
        )
        .with_note(
            "each `[T]`, `GpuSpan<T>` and `Slots<T>` it takes is a storage buffer, in a group too",
        );
        if let Some(name) = past {
            d = d.with_note(format!("`{name}` is the first past the limit"));
        }
        if in_storage {
            d = d.with_note(
                "the uniform values take one more: their layout doesn't meet WGSL's uniform \
                 rules, or they're over 64 KiB",
            );
        }
        cx.err(d.with_help("pass fewer buffers: put data that's read together in one buffer"));
    }
}

/// E0602 when a shader of a pipeline binds more textures, samplers or storage textures than a
/// stage may on the machine, groups' fields counted (§18): named by the first past the limit.
fn check_stage_limits(cx: &mut Cx, iface: &Interface) {
    let l = cx.data.target.limits();
    type Is = fn(&ParamClass) -> bool;
    let kinds: [(&str, usize, Is); 3] = [
        ("textures", l.sampled_textures_per_stage, |c| {
            matches!(c, ParamClass::Texture { storage: false, .. } | ParamClass::MipStep { .. })
        }),
        ("samplers", l.samplers_per_stage, |c| matches!(c, ParamClass::Sampler { .. })),
        ("storage textures (`Texels`)", l.storage_textures_per_stage, |c| {
            matches!(c, ParamClass::Texture { storage: true, .. } | ParamClass::MipStep { .. })
        }),
    ];
    for e in 0..iface.entries.len() {
        for (what, max, is) in kinds {
            let of: Vec<&Leaf> =
                iface.bound.iter().filter(|l| l.entry == e && is(&l.class)).collect();
            if of.len() <= max {
                continue;
            }
            let past = of[max];
            let stage = stage_name(cx, iface, e);
            let d = Diagnostic::new(
                codes::E0602,
                leaf_span(cx, iface, past),
                format!("{stage} binds {} {what}, and a stage can have at most {max}", of.len()),
            )
            .with_note(format!(
                "`{}` is the first past the limit, its groups' fields counted",
                past.name
            ));
            cx.err(d);
        }
    }
}

/// Where a leaf's parameter is declared.
fn leaf_span(cx: &Cx, iface: &Interface, l: &Leaf) -> Span {
    cx.checked.program.func(iface.entries[l.entry].func).params[l.param].span
}

/// Entry point `e` of a pipeline, as a diagnostic names it.
fn stage_name(cx: &Cx, iface: &Interface, e: usize) -> String {
    let func = cx.checked.program.func(iface.entries[e].func);
    match cx.entry_of(iface.entries[e].func) {
        Some(stage) => describe_entry(stage, &func.name),
        None => format!("`{}`", func.name),
    }
}

/// E0602: a kernel takes a `SubgroupInvocation` though its workgroup, `wg`, has more than one
/// row or layer. WebGPU's shader compilers number a subgroup's invocations only in a workgroup
/// of one dimension.
fn check_subgroup_invocation(cx: &mut Cx, iface: &Interface, wg: [u32; 3]) {
    if wg[1..].iter().all(|&n| n <= 1) {
        return;
    }
    let entry = &iface.entries[0];
    let func = cx.checked.program.func(entry.func);
    for (i, (_, class)) in entry.params.iter().enumerate() {
        if *class != ParamClass::Builtin(ir::BuiltinInput::SubgroupInvocationId) {
            continue;
        }
        let [x, y, z] = wg;
        let d = Diagnostic::new(
            codes::E0602,
            func.params[i].span,
            format!(
                "a `SubgroupInvocation` is for a kernel of one-dimensional workgroups, and `{}`'s \
                 are {x} by {y} by {z}",
                func.name
            ),
        )
        .with_note("WebGPU numbers a subgroup's invocations only in a workgroup of one dimension")
        .with_help(format!(
            "make the workgroup one row, `@compute({})`, and work out each invocation's place \
             from its `LocalId`",
            x.saturating_mul(y).saturating_mul(z)
        ));
        cx.err(d);
    }
}

/// Each sampler that gathers a depth texture's depths binds as one that doesn't filter: WebGPU
/// pairs a depth texture with comparison samplers and non-filtering ones only.
pub(super) fn non_filtering(m: &ir::Module, bindings: &mut [ResourceBinding]) {
    let mut gathering = Vec::new();
    for f in &m.functions {
        ir::visit::walk(&f.body, &mut |s| {
            if let ir::Stmt::Let(_, ir::Expr::Texture(ir::TextureOp::Gather(_), t, Some(s), _)) = s
                && matches!(
                    m.resources[t.index()].kind,
                    ir::ResourceKind::Texture { depth: true, .. }
                )
            {
                gathering.push(m.resources[s.index()].binding);
            }
        });
    }
    for b in bindings {
        if b.kind == BindingKind::Sampler && gathering.contains(&b.binding) {
            b.kind = BindingKind::NonFilteringSampler;
        }
    }
}

type PreparedParts =
    (ModuleBuilder, String, String, PipelineKind, Option<UniformOut>, Vec<ResourceBinding>);

pub(super) fn prepare_compute(
    cx: &mut Cx,
    iface: Arc<Interface>,
    consts: Vec<ir::Const>,
) -> Option<PreparedParts> {
    let kernel = iface.entries[0].func;
    let Some(Entry::Compute(wg)) = cx.entry_of(kernel) else { return None };
    let checked = cx.checked;
    let name = checked.program.func(kernel).name.clone();
    let EntryModule { mut mb, keys, bindings, uniform } =
        entry_module(cx, iface.clone(), Entry::Compute(wg), Some(consts));
    let entry = entry_function(&mut mb, &keys[0], &name, None, None);
    cx.drain(&mut mb);
    if mb.m.strict {
        // The built-ins a driver computes its own way, as the CPU computes them (§11.3).
        ir::strict::lower_strict(&mut mb.m);
    }
    check_recursion(cx, &mb);
    let inputs = entry_inputs(&iface.entries[0], true, iface.over);
    check_workgroup(cx, &mb, entry, &inputs);
    check_subgroup_invocation(cx, &iface, wg);
    mb.m.entry_points.push(ir::EntryPoint {
        name: ir::ident(&name),
        stage: ir::Stage::Compute { workgroup_size: wg },
        function: entry,
        inputs,
    });
    Some((mb, name.clone(), name, PipelineKind::Compute { workgroup_size: wg }, uniform, bindings))
}

pub(super) fn prepare_render(
    cx: &mut Cx,
    iface: Arc<Interface>,
    consts: Vec<ir::Const>,
    _compare: wrela_abi::stream::Compare,
) -> Option<PreparedParts> {
    let checked = cx.checked;
    let [vertex, fragment] = &iface.entries[..] else { return None };
    let vret = iface.vertex_ret?;
    let vdef = checked.program.func(vertex.func);
    let fdef = checked.program.func(fragment.func);
    let EntryModule { mut mb, keys, bindings, uniform } =
        entry_module(cx, iface.clone(), Entry::Vertex, Some(consts));
    let vret_ir = cx.lower_ty(&mut mb, vret, vdef.sig_span)?;
    let ventry = entry_function(&mut mb, &keys[0], &vdef.name, Some(vret_ir), None);
    cx.drain(&mut mb);
    if let Some(g) = mb.gpu.as_mut() {
        g.stage = Some(Entry::Fragment);
        g.what = describe_entry(Entry::Fragment, &fdef.name);
    }
    let fret_t = ret_type(cx, fragment.func, &fragment.substs);
    let Some(output) = FragmentOutput::of(&checked.program, fret_t) else {
        let what = format!("`{}` returns what no fragment shader can", fdef.name);
        cx.err(Diagnostic::internal(what));
        return None;
    };
    let fret = cx.lower_ty(&mut mb, fret_t, fdef.sig_span);
    let takes_varyings =
        fragment.params.iter().any(|&(t, _)| t == vret) && !is_clip_position(cx, vret);
    let fentry = entry_function(
        &mut mb,
        &keys[1],
        &fdef.name,
        fret,
        if takes_varyings { Some(vret_ir) } else { None },
    );
    cx.drain(&mut mb);
    if mb.m.strict {
        // The built-ins a driver computes its own way, as the CPU computes them (§11.3).
        ir::strict::lower_strict(&mut mb.m);
    }
    check_recursion(cx, &mb);
    let finputs = entry_inputs(fragment, false, false);
    check_uniformity(cx, &mb, fentry, &finputs);
    let varyings = varying_layout(cx, &mut mb, vret, vdef.sig_span)?;
    mb.m.entry_points.push(ir::EntryPoint {
        name: ir::ident(&vdef.name),
        stage: ir::Stage::Vertex { varyings: varyings.clone() },
        function: ventry,
        inputs: entry_inputs(vertex, false, false),
    });
    mb.m.entry_points.push(ir::EntryPoint {
        name: ir::ident(&fdef.name),
        stage: ir::Stage::Fragment {
            varyings: takes_varyings.then_some((vret_ir, varyings)),
            outputs: output
                .colours
                .iter()
                .map(|(c, path)| ir::FragmentColour {
                    path: path.clone(),
                    scalar: if c.uint { ir::Scalar::U32 } else { ir::Scalar::F32 },
                    components: c.components,
                })
                .collect(),
            depth: output.depth.clone(),
        },
        function: fentry,
        inputs: finputs,
    });
    let label = format!("{}_{}", ir::ident(&vdef.name), ir::ident(&fdef.name));
    let name = format!("{}+{}", vdef.name, fdef.name);
    Some((mb, name, label, PipelineKind::Render { output }, uniform, bindings))
}

fn is_clip_position(cx: &Cx, t: TyId) -> bool {
    cx.checked.program.lang_of_ty(t) == Some(Lang::ClipPosition)
}

/// The members of the struct WGSL passes from the vertex shader to the fragment shader: the
/// clip position, and each value the vertex output's other fields hold (a matrix's columns, a
/// struct's or a tuple's fields, a `Flat<T>`'s value, not interpolated). E0602 for a field that
/// can't pass: one of a generic type, which the vertex shader's own check couldn't see.
fn varying_layout(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    vret: TyId,
    span: Span,
) -> Option<Vec<ir::Varying>> {
    let position = |path| ir::Varying { path, position: true, flat: false };
    if is_clip_position(cx, vret) {
        return Some(vec![position(vec![0])]);
    }
    let checked = cx.checked;
    let p = &checked.program;
    let TyKind::Adt(a, _) = p.types.kind(vret) else { return None };
    let decls = p.adt(*a).fields();
    let mut found = false;
    let mut out = Vec::new();
    for ((k, ft), decl) in cx.field_map(mb, vret, None, span).into_iter().zip(decls) {
        let Some(k) = k else { continue };
        if is_clip_position(cx, ft) {
            if found {
                // A generic field made a `ClipPosition` (the checker counts the declared ones).
                cx.err(
                    Diagnostic::new(
                        codes::E0602,
                        decl.span,
                        format!("`{}` is a second `ClipPosition` in the vertex output", decl.name),
                    )
                    .with_help("a vertex shader returns one `ClipPosition`, and the values to pass to the fragment shader"),
                );
                return None;
            }
            found = true;
            out.push(position(vec![k, 0]));
        } else if !wrela_sema::gpu::is_varying(p, ft) {
            cx.err(wrela_sema::gpu::not_varying(p, &decl.name, ft, decl.span));
            return None;
        } else {
            varying_leaves(cx, mb, ft, vec![k], false, span, &mut out);
        }
    }
    let count = out.iter().filter(|v| !v.position).count();
    let max = cx.data.target.limits().varyings;
    if count > max {
        cx.err(
            Diagnostic::new(
                codes::E0602,
                span,
                format!(
                    "this vertex shader passes {count} values to the fragment shader, more than {max}"
                ),
            )
            .with_note(format!(
                "the machine's limit is {max} (`maxInterStageShaderVariables`): a matrix passes a value per column, and a struct one per field"
            )),
        );
        return None;
    }
    found.then_some(out)
}

/// The values a vertex output's part of type `t`, at `path`, passes on: see `varying_layout`.
fn varying_leaves(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    t: TyId,
    path: Vec<u32>,
    flat: bool,
    span: Span,
    out: &mut Vec<ir::Varying>,
) {
    let p = &cx.checked.program;
    let leaf = |path, flat| ir::Varying { path, position: false, flat };
    match p.types.kind(t) {
        // A column a location.
        TyKind::Mat(cols, _) => {
            for c in 0..u32::from(*cols) {
                out.push(leaf([path.clone(), vec![c]].concat(), flat));
            }
        }
        TyKind::Adt(..) | TyKind::Tuple(_) => {
            let flat = flat || p.lang_of_ty(t) == Some(Lang::Flat);
            for (k, ft) in cx.field_map(mb, t, None, span) {
                if let Some(k) = k {
                    varying_leaves(cx, mb, ft, [path.clone(), vec![k]].concat(), flat, span, out);
                }
            }
        }
        // An integer isn't interpolated (WGSL's rule).
        TyKind::Int(_) | TyKind::Vec(VecElem::I32 | VecElem::U32, _) => out.push(leaf(path, true)),
        _ => out.push(leaf(path, flat)),
    }
}

/// The builtins an entry point reads: its builtin parameters' inputs in order, each once (WGSL
/// takes each once; two parameters of one type both read it), then (compute) `num_workgroups`,
/// and over a domain (`over`) the invocation's id, if no parameter reads it.
fn entry_inputs(entry: &EntryParams, compute: bool, over: bool) -> Vec<ir::BuiltinInput> {
    let mut out: Vec<ir::BuiltinInput> = Vec::new();
    for (_, class) in &entry.params {
        if let ParamClass::Builtin(b) = class
            && !out.contains(b)
        {
            out.push(*b);
        }
    }
    if compute {
        out.push(ir::BuiltinInput::NumWorkgroups);
    }
    if over && !out.contains(&ir::BuiltinInput::GlobalInvocationId) {
        out.push(ir::BuiltinInput::GlobalInvocationId);
    }
    out
}

/// Declares an entry point's function (no parameters but the varyings) and queues its body.
fn entry_function(
    mb: &mut ModuleBuilder,
    key: &InstanceKey,
    name: &str,
    ret: Option<ir::TypeId>,
    varyings: Option<ir::TypeId>,
) -> ir::FuncId {
    let params = varyings.map(|t| vec![ir::Param::value("varyings", t)]).unwrap_or_default();
    let f = ir::Function::new(ir::ident(name), params, ret);
    let id = mb.m.add_function(f);
    mb.instances.insert(key.clone(), id);
    mb.source_names.insert(id, name.to_string());
    mb.queue.push_back((key.clone(), id));
    id
}

/// Binds an entry point's parameters, as the module's interface supplies them: builtins from
/// its inputs, uniforms and buffers from resources, the varyings from its parameter.
pub(crate) fn bind_entry_params(fl: &mut Fl, func: FnId, entry: Entry) {
    let Some(g) = fl.mb.gpu.as_ref() else { return };
    let Some(e) = g.entry_index(func) else { return };
    let (iface, uniform, fields) = (g.iface.clone(), g.uniform, g.uniform_fields.clone());
    let checked = fl.cx.checked;
    let params = &checked.program.func(func).params;
    let inputs = entry_inputs(&iface.entries[e], matches!(entry, Entry::Compute(_)), iface.over);
    let input = |b: ir::BuiltinInput| inputs.iter().position(|&x| x == b).unwrap_or(0) as u32;
    for (i, (t, class)) in iface.entries[e].params.iter().enumerate() {
        let local = fl.code.params[i];
        let p = &params[i];
        let at = GroupAt { iface: &iface, e, i, uniform, fields: &fields };
        fl.locals[local.index()] = match class {
            ParamClass::Builtin(b) => {
                let Some(it) = fl.cx.lower_ty(fl.mb, *t, p.span) else { continue };
                let at = ir::Expr::EntryInput(input(*b));
                // With an origin, the invocation's `GlobalId` is its place in the dispatch
                // past the origin.
                let at = match fl.mb.gpu.as_ref().map(|g| (g.uniform, g.origin_field)) {
                    Some((Some(u), Some(field))) if *b == ir::BuiltinInput::GlobalInvocationId => {
                        let v3 = fl.mb.m.types.vector_of(ir::Scalar::U32, 3);
                        let u32_ty = fl.mb.m.types.u32();
                        let raw = fl.value(it, at);
                        let place = ir::Place {
                            root: ir::PlaceRoot::Resource(u),
                            path: vec![ir::Proj::Field(field)],
                        };
                        let o = fl.load(place, v3);
                        let parts = (0..3)
                            .map(|k| {
                                let r = fl.value(u32_ty, ir::Expr::Extract(raw, k));
                                let d = fl.value(u32_ty, ir::Expr::Extract(o, k));
                                fl.value(u32_ty, ir::Expr::Binary(ir::BinOp::Add, r, d))
                            })
                            .collect();
                        ir::Expr::Construct(it, parts)
                    }
                    _ => at,
                };
                Repr::Var(fl.bind_local(&p.name, it, at))
            }
            ParamClass::Buffer { .. }
            | ParamClass::Append { .. }
            | ParamClass::Workgroup { .. }
            | ParamClass::Texture { .. }
            | ParamClass::MipStep { .. }
            | ParamClass::Sampler { .. } => {
                resource_repr(fl.key.resources().get(i).and_then(Option::as_ref))
            }
            ParamClass::Group => {
                let b = fl.key.resources().get(i).cloned().flatten();
                entry_group(fl, &at, &[], *t, b.as_ref())
            }
            ParamClass::Uniform => at.uniform_repr(&[]),
            // A `const` parameter: its pipeline's value (a zero in a check of its own).
            ParamClass::Const => {
                let Some(it) = fl.cx.lower_ty(fl.mb, *t, p.span) else { continue };
                let k = iface.consts.iter().position(|l| (l.entry, l.param) == (e, i));
                let Some(k) = k else { continue };
                let folded = fl.mb.gpu.as_ref().and_then(|g| g.consts.as_ref()?.get(k).cloned());
                let value = folded.map_or(ir::Expr::Zero(it), ir::Expr::Const);
                Repr::Var(fl.bind_local(&p.name, it, value))
            }
            ParamClass::Varyings if entry == Entry::Fragment => {
                let Some(it) = fl.cx.lower_ty(fl.mb, *t, p.span) else { continue };
                Repr::Var(fl.bind_local("varyings", it, ir::Expr::Param(0)))
            }
            // A vertex shader's parameter of its own output type: nothing supplies it.
            ParamClass::Varyings => Repr::Erased,
        };
    }
    // A compute entry fills in `num_workgroups` for `Slots` indexing.
    if let Entry::Compute(_) = entry
        && let Some(nwg) = fl.mb.gpu.as_ref().and_then(|g| g.num_workgroups)
    {
        let t = fl.mb.m.resources[nwg.index()].ty;
        let v = fl.value(t, ir::Expr::EntryInput(input(ir::BuiltinInput::NumWorkgroups)));
        fl.emit(ir::Stmt::Store(ir::Place::root(ir::PlaceRoot::Resource(nwg)), v));
    }
    // Over a domain: an invocation past it returns at once.
    if let Some(g) = fl.mb.gpu.as_ref()
        && let (Some(u), Some(field)) = (g.uniform, g.domain_field)
    {
        let types = &mut fl.mb.m.types;
        let (b, u32_ty) = (types.bool(), types.u32());
        let v3 = types.vector_of(ir::Scalar::U32, 3);
        let id = fl.value(v3, ir::Expr::EntryInput(input(ir::BuiltinInput::GlobalInvocationId)));
        let at = ir::Place { root: ir::PlaceRoot::Resource(u), path: vec![ir::Proj::Field(field)] };
        let size = fl.load(at, v3);
        let mut past = None;
        for k in 0..3 {
            let i = fl.value(u32_ty, ir::Expr::Extract(id, k));
            let n = fl.value(u32_ty, ir::Expr::Extract(size, k));
            let out = fl.value(b, ir::Expr::Binary(ir::BinOp::Ge, i, n));
            past = Some(match past {
                None => out,
                Some(p) => fl.value(b, ir::Expr::Binary(ir::BinOp::Or, p, out)),
            });
        }
        if let Some(cond) = past {
            fl.emit(ir::Stmt::If { cond, then: vec![ir::Stmt::Return(None)], else_: Vec::new(), results: Vec::new() });
        }
    }
}

/// Where an entry point's group parameter's fields are: its interface, the parameter, and the
/// uniform block with its fields (`GpuCx::uniform_fields`).
struct GroupAt<'i> {
    iface: &'i Interface,
    e: usize,
    i: usize,
    uniform: Option<ir::ResourceId>,
    fields: &'i [Option<u32>],
}

/// A group an entry point takes (§18), at `path` in its parameter: each field bound to its
/// resource, its place in the uniform block, or a group of its own, as `b` binds it.
fn entry_group(fl: &mut Fl, at: &GroupAt, path: &[u32], ty: TyId, b: Option<&Bound>) -> Repr {
    let Some(Bound::Group(bs)) = b else { return Repr::Erased };
    let mut out = Vec::new();
    for (k, ft) in group_fields(fl.cx, ty).into_iter().enumerate() {
        let mut here = path.to_vec();
        here.push(k as u32);
        let inner = bs.get(k).and_then(Option::as_ref);
        out.push(match field_class(fl.cx, ft) {
            ParamClass::Group => entry_group(fl, at, &here, ft, inner),
            ParamClass::Uniform => at.uniform_repr(&here),
            _ => resource_repr(inner),
        });
    }
    Repr::Group(out)
}

impl GroupAt<'_> {
    /// The value at `path` in the parameter, in the uniform block: its field there, or
    /// `Erased` if it has no runtime value.
    fn uniform_repr(&self, path: &[u32]) -> Repr {
        let u = self.iface.uniforms.iter().position(|u| u.is(self.e, self.i, path));
        match (self.uniform, u.and_then(|u| self.fields.get(u).copied().flatten())) {
            (Some(u), Some(f)) => Repr::Place(ir::Place {
                root: ir::PlaceRoot::Resource(u),
                path: vec![ir::Proj::Field(f)],
            }),
            _ => Repr::Erased,
        }
    }
}

/// What a parameter (or a group's field) bound to one resource, `b`, is: the resource; or
/// `Erased` if it's bound to none.
fn resource_repr(b: Option<&Bound>) -> Repr {
    match b.and_then(Bound::one) {
        Some(r) => Repr::Place(ir::Place::root(ir::PlaceRoot::Resource(r))),
        None => Repr::Erased,
    }
}

/// Recursion on the GPU: WGSL has none (§8: GPU code forbids the `recursion` effect).
pub(super) fn check_recursion(cx: &mut Cx, mb: &ModuleBuilder) {
    let n = mb.m.functions.len();
    let mut adj: Vec<Vec<(usize, Span)>> = vec![Vec::new(); n];
    for &(a, b, s) in &mb.edges {
        adj[a.index()].push((b.index(), s));
    }
    // 0 = unvisited, 1 = on the stack, 2 = done.
    let mut state = vec![0u8; n];
    fn dfs(
        v: usize,
        adj: &[Vec<(usize, Span)>],
        state: &mut [u8],
        found: &mut Option<(usize, Span)>,
    ) {
        state[v] = 1;
        for &(w, s) in &adj[v] {
            if found.is_some() {
                return;
            }
            if state[w] == 1 {
                *found = Some((w, s));
                return;
            }
            if state[w] == 0 {
                dfs(w, adj, state, found);
            }
        }
        state[v] = 2;
    }
    for v in 0..n {
        if state[v] == 0 {
            let mut found = None;
            dfs(v, &adj, &mut state, &mut found);
            if let Some((w, span)) = found {
                let name = mb.display_name(ir::FuncId(w as u32));
                let ctx = mb.gpu.as_ref().map(|g| g.what.as_str()).unwrap_or_default();
                cx.err(
                    Diagnostic::new(codes::E0600, span, format!("`{name}` calls itself, and {ctx} can't recurse"))
                        .with_note("GPU code forbids the `recursion` effect: WGSL has no call stack (language.md §8)")
                        .with_help("rewrite it as a loop"),
                );
                return;
            }
        }
    }
}

/// What a `@gpu` function's parameter of type `t` is bound to for its check: a resource of its
/// own for a buffer, texture or sampler, and for each of a group's (`check_standalone`); `None`
/// for a value. `next` is the next binding.
fn stand_in(
    cx: &mut Cx,
    mb: &mut ModuleBuilder,
    t: TyId,
    mode: Mode,
    name: &str,
    span: Span,
    next: &mut u32,
) -> Option<Bound> {
    if wrela_sema::gpu::is_gpu_group(&cx.checked.program, t) {
        let names = group_field_names(cx, t);
        let fields = group_fields(cx, t);
        let mut bs = Vec::new();
        for (ft, n) in fields.into_iter().zip(names) {
            let field = format!("{name}_{n}");
            bs.push(stand_in(cx, mb, ft, Mode::Borrow, &field, span, next));
        }
        return Some(Bound::Group(bs));
    }
    if !is_resource_ty(&cx.checked.program, t) {
        return None;
    }
    let class = class_of(cx, t, mode, None);
    if let ParamClass::Workgroup { elem, len, atomic } = class {
        let et = cx.lower_ty(mb, elem, span)?;
        let et = if atomic { atomic_of(mb, et) } else { et };
        let ty = mb.m.types.intern(ir::TypeDef::Array(et, len.max(1)));
        let kind = ir::ResourceKind::Workgroup;
        let res = ir::Resource { name: name.to_string(), binding: u32::MAX, kind, ty };
        return Some(Bound::One(mb.m.add_resource(res)));
    }
    let (id, kinds) = add_bound(cx, mb, &class, name, *next, span)?;
    *next += kinds.len() as u32;
    Some(Bound::One(id))
}

/// The atomic of a workgroup atomics' element type (`u32` or `i32`).
fn atomic_of(mb: &mut ModuleBuilder, et: ir::TypeId) -> ir::TypeId {
    let s = mb.m.types.as_scalar(et).unwrap_or(ir::Scalar::U32);
    mb.m.types.intern(ir::TypeDef::Atomic(s))
}

/// The first enum in `t` (`t` itself, or one in a field or element) with an `f16` in a payload.
/// Memory holds a payload as `u32` words (`ir::gpu_memory`), which a 16-bit float isn't.
fn half_payload(types: &ir::Types, t: ir::TypeId) -> Option<ir::TypeId> {
    fn half(types: &ir::Types, t: ir::TypeId) -> bool {
        match types.get(t) {
            ir::TypeDef::Scalar(s) | ir::TypeDef::Vector(s, _) => *s == ir::Scalar::F16,
            ir::TypeDef::Struct { fields, .. } => fields.iter().any(|(_, f)| half(types, *f)),
            ir::TypeDef::Enum { variants, .. } => {
                variants.iter().any(|(_, p)| p.is_some_and(|p| half(types, p)))
            }
            ir::TypeDef::Array(e, _) => half(types, *e),
            _ => false,
        }
    }
    match types.get(t) {
        ir::TypeDef::Enum { .. } => half(types, t).then_some(t),
        ir::TypeDef::Struct { fields, .. } => {
            fields.iter().find_map(|(_, f)| half_payload(types, *f))
        }
        ir::TypeDef::Array(e, _) => half_payload(types, *e),
        _ => None,
    }
}

/// A GPU entry point or `@gpu` function that nothing dispatches: lowered for the GPU anyway
/// (a generic `@gpu` function with `substs`, stand-ins for its generics), so its effects are
/// checked where it's defined. Only to check: the module isn't emitted, so it isn't flattened.
pub(crate) fn check_standalone(cx: &mut Cx, f: FnId, entry: Option<Entry>, substs: &[TyId]) {
    let checked = cx.checked;
    let def = checked.program.func(f);
    let mut fragment = None;
    let mut compute = None;
    let mut mb = match entry {
        Some(stage) => {
            // A fragment shader may take a vertex output, whichever vertex shader it's drawn with.
            let varyings = def
                .params
                .iter()
                .map(|p| p.ty)
                .find(|&t| wrela_sema::gpu::is_vertex_output(&checked.program, t))
                .filter(|_| stage == Entry::Fragment);
            let iface = Arc::new(Interface::of(cx, &[(f, &[])], None, varyings));
            if let Entry::Compute(wg) = stage {
                check_subgroup_invocation(cx, &iface, wg);
            }
            let EntryModule { mut mb, keys, .. } = entry_module(cx, iface.clone(), stage, None);
            let ret = match stage {
                Entry::Compute(_) => None,
                Entry::Vertex | Entry::Fragment => {
                    let rt = ret_type(cx, f, &[]);
                    cx.lower_ty(&mut mb, rt, def.sig_span)
                }
            };
            let varyings = varyings.and_then(|t| cx.lower_ty(&mut mb, t, def.sig_span));
            let id = entry_function(&mut mb, &keys[0], &def.name, ret, varyings);
            fragment = (stage == Entry::Fragment)
                .then(|| (id, entry_inputs(&iface.entries[0], false, false)));
            compute = matches!(stage, Entry::Compute(_))
                .then(|| (id, entry_inputs(&iface.entries[0], true, false)));
            mb
        }
        None => {
            // `@gpu`: an ordinary function, lowered for the GPU, its buffers, textures,
            // samplers and groups bound to resources of their own, as a shader's would be.
            let what = format!("the `@gpu` function `{}`", def.name);
            let mut mb = ModuleBuilder::gpu(GpuCx::new(what, Arc::default(), None));
            let mut next = 1;
            let generics = checked.program.fn_all_generics(f);
            let subst = Subst::from_pairs(&generics, substs);
            let mut resources = Vec::new();
            for ps in &def.params {
                let t = cx.concrete(ps.ty, &subst);
                resources.push(stand_in(cx, &mut mb, t, ps.mode, &ps.name, ps.span, &mut next));
            }
            if resources.iter().all(Option::is_none) {
                resources.clear();
            }
            let key = InstanceKey::Fn {
                func: f,
                substs: substs.to_vec(),
                callables: Vec::new(),
                resources,
            };
            cx.instance(&mut mb, key, None);
            mb
        }
    };
    cx.drain(&mut mb);
    check_recursion(cx, &mb);
    if let Some((id, inputs)) = compute {
        check_workgroup(cx, &mb, id, &inputs);
    }
    if let Some((id, inputs)) = fragment {
        check_uniformity(cx, &mb, id, &inputs);
    }
}
