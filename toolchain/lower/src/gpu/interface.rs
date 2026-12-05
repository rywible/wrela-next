//! Pipeline interfaces: entry-point parameter classification, resource/group flattening,
//! texture format mapping, and stand-in pipelines (§18, §18.12).

use super::{PipelineKey, PipelineOut};
use crate::Cx;
use crate::instance::Bound;
use std::sync::Arc;
use wrela_abi::manifest::{BindingKind, ResourceBinding};
use wrela_diag::{Diagnostic, codes};
use wrela_ir as ir;
use wrela_sema::defs::{Entry, Lang, Mode};
use wrela_sema::gpu::BuiltinInput;
use wrela_sema::mir;
use wrela_sema::ty::*;

/// How an entry point's parameter is supplied.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ParamClass {
    Builtin(ir::BuiltinInput),
    /// A `[T]` (read) or `Slots<T>` (read-write) parameter, bound to a buffer of `T`; or an
    /// `Atomics<T>` or `AtomicMap` (`atomic`), bound to a buffer of `atomic<T>`.
    Buffer {
        elem: TyId,
        read_write: bool,
        atomic: bool,
    },
    /// An `Append<T>`: bound to two buffers, the items and the count (an atomic).
    Append {
        elem: TyId,
    },
    /// A `Shared<T, N>`, or a `SharedAtomics<N>` or `SharedAtomicsI<N>` of atomic `u32`s or
    /// `i32`s (`atomic`): workgroup memory, not bound.
    Workgroup {
        elem: TyId,
        len: u32,
        atomic: bool,
    },
    /// A texture of any kind (`dim`), bound by its handle and view; or a kernel's `Texels`,
    /// `TexelsArray` or `Texels3d` (`storage`), bound by its texture's. Its texels' format (a
    /// depth texture's is `R32Float`).
    Texture {
        depth: bool,
        storage: bool,
        dim: ir::TexDim,
        format: ir::TextureFormat,
    },
    /// A kernel's `MipStep<F>`: bound to two views of one texture, the level it reads (a
    /// sampled texture), then the level it writes (a storage texture).
    MipStep {
        format: ir::TextureFormat,
    },
    /// A `Sampler` or a `ComparisonSampler`, bound by its handle.
    Sampler {
        comparison: bool,
    },
    /// The vertex shader's output, read by the fragment shader.
    Varyings,
    Uniform,
    /// A group (a borrow struct, §18): its fields are the interface's leaves.
    Group,
    /// A `const` parameter (§18.1): a pipeline-overridable constant of the module.
    Const,
}

/// How parameter `param` of `f`, of type `ty`, is supplied. `varyings` is the vertex output a
/// fragment shader may take.
fn classify(cx: &Cx, f: FnId, param: usize, ty: TyId, varyings: Option<TyId>) -> ParamClass {
    let p = &cx.checked.program;
    if p.func(f).params[param].is_const {
        return ParamClass::Const;
    }
    // A parameter of a generic type is the caller's data whatever the type is, as the checker
    // decided from the declaration: `k<T>(x: T)` given a `LocalId` for `x` takes that value, not
    // the invocation's id.
    if let TyKind::Param(_) = p.types.kind(p.func(f).params[param].ty) {
        // Unless it holds a texture's handle, which is bound as a group's fields are.
        if wrela_sema::gpu::is_gpu_group(p, ty) {
            return ParamClass::Group;
        }
        return ParamClass::Uniform;
    }
    if let Some(b) = BuiltinInput::of(p, ty) {
        return ParamClass::Builtin(match b {
            BuiltinInput::GlobalId => ir::BuiltinInput::GlobalInvocationId,
            BuiltinInput::LocalId => ir::BuiltinInput::LocalInvocationId,
            BuiltinInput::WorkgroupId => ir::BuiltinInput::WorkgroupId,
            BuiltinInput::VertexIndex => ir::BuiltinInput::VertexIndex,
            BuiltinInput::InstanceIndex => ir::BuiltinInput::InstanceIndex,
            BuiltinInput::PrimitiveIndex => ir::BuiltinInput::PrimitiveIndex,
            BuiltinInput::FragCoord => ir::BuiltinInput::Position,
            BuiltinInput::SubgroupInvocation => ir::BuiltinInput::SubgroupInvocationId,
            BuiltinInput::SubgroupSize => ir::BuiltinInput::SubgroupSize,
        });
    }
    class_of(cx, ty, p.func(f).params[param].mode, varyings)
}

/// How a parameter of type `ty` (not a builtin), taken in `mode`, is supplied.
pub(super) fn class_of(cx: &Cx, ty: TyId, mode: Mode, varyings: Option<TyId>) -> ParamClass {
    let p = &cx.checked.program;
    if let Some(class) = resource_class(cx, ty) {
        return class;
    }
    match (p.lang_of_ty(ty), p.types.kind(ty)) {
        // A kernel's texels to write (the textures it reads are `resource_class`'s).
        (Some(l @ (Lang::Texels | Lang::Texels3d | Lang::TexelsArray)), _) => {
            let dim = match l {
                Lang::Texels3d => ir::TexDim::D3,
                Lang::TexelsArray => ir::TexDim::D2Array,
                _ => ir::TexDim::D2,
            };
            let format = texture_format(cx, ty);
            ParamClass::Texture { depth: false, storage: true, dim, format }
        }
        (Some(Lang::MipStep), _) => ParamClass::MipStep { format: texture_format(cx, ty) },
        (Some(Lang::Slots | Lang::One), TyKind::Adt(_, args)) => {
            ParamClass::Buffer { elem: args[0], read_write: true, atomic: false }
        }
        (Some(Lang::Atomics), TyKind::Adt(_, args)) => {
            ParamClass::Buffer { elem: args[0], read_write: true, atomic: true }
        }
        (Some(Lang::AtomicMap), _) => {
            ParamClass::Buffer { elem: p.types.u32, read_write: true, atomic: true }
        }
        (Some(Lang::Append), TyKind::Adt(_, args)) => ParamClass::Append { elem: args[0] },
        (Some(l), TyKind::Adt(_, args)) if l.is_workgroup_memory() => {
            // `Shared<T, N>`; `SharedAtomics<N>` and `SharedAtomicsI<N>`, of `u32` and `i32`.
            let (elem, len, atomic) = match l {
                Lang::Shared => (args[0], args[1], false),
                Lang::SharedAtomicsI => (p.types.i32, args[0], true),
                _ => (p.types.u32, args[0], true),
            };
            let len = match p.types.kind(len) {
                TyKind::ConstU32(n) => *n,
                _ => 0,
            };
            ParamClass::Workgroup { elem, len, atomic }
        }
        (_, TyKind::Adt(..)) if Some(ty) == varyings => ParamClass::Varyings,
        (_, TyKind::Slice(e)) => {
            ParamClass::Buffer { elem: *e, read_write: mode == Mode::Mut, atomic: false }
        }
        _ if wrela_sema::gpu::is_gpu_group(p, ty) => ParamClass::Group,
        _ => ParamClass::Uniform,
    }
}

/// How a group's field of type `ty`, or a parameter of it, is bound when it's read-only: a
/// texture, sampler or span. `None` for the rest.
fn resource_class(cx: &Cx, ty: TyId) -> Option<ParamClass> {
    let p = &cx.checked.program;
    let colour = |dim| ParamClass::Texture {
        depth: false,
        storage: false,
        dim,
        format: texture_format(cx, ty),
    };
    let depth = |dim| ParamClass::Texture {
        depth: true,
        storage: false,
        dim,
        format: ir::TextureFormat::R32Float,
    };
    Some(match (p.lang_of_ty(ty)?, p.types.kind(ty)) {
        (Lang::Texture, _) => colour(ir::TexDim::D2),
        (Lang::TextureArray, _) => colour(ir::TexDim::D2Array),
        (Lang::Cubemap, _) => colour(ir::TexDim::Cube),
        (Lang::Texture3d | Lang::Texture3dHandle, _) => colour(ir::TexDim::D3),
        (Lang::DepthTexture, _) => depth(ir::TexDim::D2),
        (Lang::DepthTextureArray, _) => depth(ir::TexDim::D2Array),
        (Lang::Sampler | Lang::SamplerHandle, _) => ParamClass::Sampler { comparison: false },
        (Lang::ComparisonSampler, _) => ParamClass::Sampler { comparison: true },
        (Lang::GpuSpan | Lang::BufferHandle, TyKind::Adt(_, args)) => {
            ParamClass::Buffer { elem: args[0], read_write: false, atomic: false }
        }
        _ => return None,
    })
}

/// The format of a texture type's texels (`Texture<F>`, `Texels<F>`, ...): its first type
/// argument's; a depth texture's, `R32Float`.
pub(crate) fn texture_format(cx: &Cx, ty: TyId) -> ir::TextureFormat {
    let p = &cx.checked.program;
    let TyKind::Adt(_, args) = p.types.kind(ty) else { return ir::TextureFormat::R32Float };
    format_of_lang(args.first().and_then(|&f| p.lang_of_ty(f)))
        .unwrap_or(ir::TextureFormat::R32Float)
}

/// How a group's field of type `ty` is passed: bound, a group of its own, or a value in the
/// uniform block (§18).
pub(super) fn field_class(cx: &Cx, ty: TyId) -> ParamClass {
    match resource_class(cx, ty) {
        Some(class) => class,
        None if wrela_sema::gpu::is_gpu_group(&cx.checked.program, ty) => ParamClass::Group,
        None => ParamClass::Uniform,
    }
}

/// The concrete types of a group's fields.
pub(crate) fn group_fields(cx: &mut Cx, ty: TyId) -> Vec<TyId> {
    let checked = cx.checked;
    let p = &checked.program;
    let TyKind::Adt(a, args) = p.types.kind(ty) else { return Vec::new() };
    let fields = p.fields_of(*a, args, None);
    fields.into_iter().map(|t| cx.concrete(t, &Subst::default())).collect()
}

/// A group's fields' names.
pub(crate) fn group_field_names(cx: &Cx, ty: TyId) -> Vec<String> {
    let p = &cx.checked.program;
    let TyKind::Adt(a, _) = p.types.kind(ty) else { return Vec::new() };
    p.adt_fields(*a, None).iter().map(|f| f.name.clone()).collect()
}

/// What a group's fields are bound to before any is bound: a group of nothing, with a group
/// in each of its group fields.
pub(super) fn group_skeleton(cx: &mut Cx, ty: TyId) -> Bound {
    let fields = group_fields(cx, ty);
    Bound::Group(
        fields
            .into_iter()
            .map(|t| match field_class(cx, t) {
                ParamClass::Group => Some(group_skeleton(cx, t)),
                _ => None,
            })
            .collect(),
    )
}

/// Binds resource `r` at `path` in a group's binding.
pub(super) fn bind_at(b: &mut Bound, path: &[u32], r: ir::ResourceId) {
    let Bound::Group(fields) = b else { return };
    let Some((&first, rest)) = path.split_first() else { return };
    let Some(slot) = fields.get_mut(first as usize) else { return };
    match (rest.is_empty(), slot) {
        (true, slot) => *slot = Some(Bound::One(r)),
        (false, Some(inner)) => bind_at(inner, rest, r),
        (false, None) => {}
    }
}

/// One entry point of a pipeline.
#[derive(Clone, Debug)]
pub(crate) struct EntryParams {
    pub func: FnId,
    /// Concrete types for the function's generics.
    pub substs: Vec<TyId>,
    /// Each parameter's concrete type, and how it's supplied.
    pub params: Vec<(TyId, ParamClass)>,
}

/// A parameter an entry point is passed, or a field of a group it's passed (§18).
#[derive(Clone, Debug)]
pub(crate) struct Leaf {
    /// Its entry point and parameter, as indices.
    pub entry: usize,
    pub param: usize,
    /// The fields from the parameter to it, as indices: none for the parameter itself.
    pub path: Vec<u32>,
    pub ty: TyId,
    pub class: ParamClass,
    /// The parameter's name, then each field's (`lit.probes`).
    pub name: String,
}

impl Leaf {
    /// Whether it's (in) parameter `param` of entry point `entry`, at `path`.
    pub fn is(&self, entry: usize, param: usize, path: &[u32]) -> bool {
        self.entry == entry && self.param == param && self.path == path
    }

    /// Its name as a WGSL identifier: `lit.probes` is `lit_probes`.
    pub fn field_name(&self) -> String {
        ir::ident(&self.name.replace('.', "_"))
    }

    /// The place of its argument, given its parameter's argument `arg`: through the group's
    /// fields, on the CPU.
    pub(super) fn arg_place(&self, arg: &mir::Place) -> mir::Place {
        let mut p = arg.clone();
        p.proj.extend(self.path.iter().map(|&k| mir::Proj::Field(k)));
        p
    }
}

/// How a pipeline's entry points receive their parameters. CPU code that records the pipeline
/// and the pipeline's module both read it, so the buffer handles a command passes are the
/// buffers the module binds, in order, and the uniform values it packs are the module's
/// uniform block.
#[derive(Clone, Debug, Default)]
pub(crate) struct Interface {
    /// The entry points: a kernel, or a vertex shader then a fragment shader.
    pub entries: Vec<EntryParams>,
    /// What's bound to resources (buffers, textures, samplers), in binding order: parameters,
    /// and the fields of groups. Each shader's are its own (§18).
    pub bound: Vec<Leaf>,
    /// The uniform block's fields, each a uniform parameter or a group's value. Its `name` is
    /// its field's (`lit_cam`; with the entry point's first when both shaders have one).
    pub uniforms: Vec<Leaf>,
    /// The `const` parameters, each the module's override of that index.
    pub consts: Vec<Leaf>,
    /// A render pipeline's vertex output: what the fragment shader's varyings are.
    pub vertex_ret: Option<TyId>,
    /// A kernel dispatched over a domain (`over:`): its uniform block ends with the domain's
    /// size (`DOMAIN`), and invocations past it return at once.
    pub over: bool,
    /// A kernel dispatched with an origin (`origin:`): its uniform block ends with the origin
    /// (`ORIGIN`), which its `GlobalId` adds.
    pub origin: bool,
}

impl Interface {
    /// The interface of entry points, each with its generic arguments. A fragment shader among
    /// them may take `varyings`.
    pub(super) fn of(
        cx: &mut Cx,
        entries: &[(FnId, &[TyId])],
        vertex_ret: Option<TyId>,
        varyings: Option<TyId>,
    ) -> Interface {
        let mut iface = Interface { vertex_ret, ..Interface::default() };
        for (e, &(func, substs)) in entries.iter().enumerate() {
            let mut params = Vec::new();
            let varyings = varyings.filter(|_| cx.entry_of(func) == Some(Entry::Fragment));
            for (i, t) in param_types(cx, func, substs).into_iter().enumerate() {
                let class = classify(cx, func, i, t, varyings);
                let name = cx.checked.program.func(func).params[i].name.clone();
                // A generic parameter's type is known only here; a written one, sema checked.
                let ps = &cx.checked.program.func(func).params[i];
                if cx.checked.program.types.has_params(ps.ty)
                    && wrela_sema::gpu::hides_texture_handle(&cx.checked.program, t, false, 0)
                {
                    let d = wrela_sema::gpu::hidden_handle(&cx.checked.program, &name, t, ps.span);
                    cx.err(d);
                }
                let leaf = Leaf { entry: e, param: i, path: Vec::new(), ty: t, class, name };
                iface.add(cx, leaf.clone());
                params.push((t, leaf.class));
            }
            iface.entries.push(EntryParams { func, substs: substs.to_vec(), params });
        }
        // A field name both shaders have is told apart by the shader's.
        let program = &cx.checked.program;
        let names: Vec<String> = iface.uniforms.iter().map(|u| u.field_name()).collect();
        for (k, u) in iface.uniforms.iter_mut().enumerate() {
            if names.iter().filter(|n| **n == names[k]).count() > 1 {
                let shader = ir::ident(&program.func(entries[u.entry].0).name);
                u.name = format!("{shader}.{}", u.name);
            }
        }
        iface
    }

    /// Adds what `leaf` is passed as: a binding, a uniform, or (a group) each of its fields.
    fn add(&mut self, cx: &mut Cx, leaf: Leaf) {
        match leaf.class {
            ParamClass::Buffer { .. }
            | ParamClass::Append { .. }
            | ParamClass::Texture { .. }
            | ParamClass::MipStep { .. }
            | ParamClass::Sampler { .. } => self.bound.push(leaf),
            ParamClass::Uniform => self.uniforms.push(leaf),
            ParamClass::Const => self.consts.push(leaf),
            ParamClass::Group => {
                let names = group_field_names(cx, leaf.ty);
                for (k, ft) in group_fields(cx, leaf.ty).into_iter().enumerate() {
                    let mut path = leaf.path.clone();
                    path.push(k as u32);
                    let name = format!("{}.{}", leaf.name, names[k]);
                    let class = field_class(cx, ft);
                    self.add(cx, Leaf { path, ty: ft, class, name, ..leaf.clone() });
                }
            }
            ParamClass::Builtin(_) | ParamClass::Varyings | ParamClass::Workgroup { .. } => {}
        }
    }
}

/// A pipeline's interface.
pub(crate) fn interface(cx: &mut Cx, key: &PipelineKey) -> Interface {
    match key {
        PipelineKey::Compute { kernel, substs, over, origin, .. } => Interface {
            over: *over,
            origin: *origin,
            ..Interface::of(cx, &[(*kernel, substs.as_slice())], None, None)
        },
        PipelineKey::Render { vertex, fragment, .. } => {
            let vret = ret_type(cx, vertex.0, &vertex.1);
            let entries = [(vertex.0, vertex.1.as_slice()), (fragment.0, fragment.1.as_slice())];
            Interface::of(cx, &entries, Some(vret), Some(vret))
        }
    }
}

/// Whether a parameter or group field of type `t` is bound to a resource on the GPU: a run, a
/// span, a texture or sampler, or what invocations share.
pub(crate) fn is_resource_ty(p: &wrela_sema::program::Program, t: TyId) -> bool {
    matches!(p.types.kind(t), TyKind::Slice(_))
        || p.lang_of_ty(t).is_some_and(|l| {
            l.is_invocation_safe()
                || l.is_texture_or_sampler()
                || matches!(l, Lang::GpuSpan | Lang::BufferHandle)
        })
}

/// The concrete parameter types of an entry instance.
pub(super) fn param_types(cx: &mut Cx, f: FnId, substs: &[TyId]) -> Vec<TyId> {
    let checked = cx.checked;
    let subst = Subst::from_pairs(&checked.program.fn_all_generics(f), substs);
    checked.program.func(f).params.iter().map(|p| cx.concrete(p.ty, &subst)).collect()
}

pub(super) fn ret_type(cx: &mut Cx, f: FnId, substs: &[TyId]) -> TyId {
    let generics = cx.checked.program.fn_all_generics(f);
    let subst = Subst::from_pairs(&generics, substs);
    let r = cx.checked.program.func(f).ret;
    cx.concrete(r, &subst)
}

// ---- Stand-ins (§18.12) ---------------------------------------------------------------------

/// Adds each recorded pipeline's stand-in, the pipeline of its kernel's or fragment shader's
/// `@standin` with the same arguments: the same interface, so a command recorded for the one
/// runs the other. Returns each `(pipeline, its stand-in)`. A stand-in CPU code records too is
/// that pipeline; a render stand-in draws into its pipeline's targets as well.
pub(crate) fn add_standins(cx: &mut Cx) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for i in 0..cx.pipelines.len() {
        let (key, iface) = cx.pipelines[i].clone();
        let (real, substs) = match &key {
            PipelineKey::Compute { kernel, substs, .. } => (*kernel, substs.clone()),
            PipelineKey::Render { fragment, .. } => fragment.clone(),
        };
        let Some((cheap, at)) = cx.checked.program.func(real).attrs.standin else { continue };
        // The same types, each passed the same way (a generic parameter's way is its
        // declared type's, so compare the stand-in's own interface's).
        let own = |cx: &mut Cx, f: FnId| {
            let p = param_types(cx, f, &substs);
            let classes: Vec<ParamClass> = (p.iter().enumerate())
                .map(|(k, &t)| {
                    let varyings = match &key {
                        PipelineKey::Render { vertex, .. } => {
                            Some(ret_type(cx, vertex.0, &vertex.1))
                        }
                        PipelineKey::Compute { .. } => None,
                    };
                    classify(cx, f, k, t, varyings)
                })
                .collect();
            (p, classes, ret_type(cx, f, &substs))
        };
        if own(cx, real) != own(cx, cheap) {
            let program = &cx.checked.program;
            let (a, b) = (&program.func(real).name, &program.func(cheap).name);
            cx.err(
                Diagnostic::new(
                    codes::E0711,
                    at,
                    format!("`{a}` can't have this stand-in: `{b}` doesn't take and return what `{a}` does"),
                )
                .with_secondary(program.func(cheap).sig_span, "the stand-in's signature")
                .with_note("a stand-in is a cheap entry point the browser runs in this one's place, with the same arguments, until this one's pipeline is built (§18.12)")
                .with_help(format!("give `{b}` `{a}`'s parameter types and result")),
            );
            continue;
        }
        let swapped = match &key {
            PipelineKey::Compute { kernel: _, substs, over, origin, consts } => {
                PipelineKey::Compute {
                    kernel: cheap,
                    substs: substs.clone(),
                    over: *over,
                    origin: *origin,
                    consts: consts.clone(),
                }
            }
            PipelineKey::Render { vertex, fragment, state, consts } => PipelineKey::Render {
                vertex: vertex.clone(),
                fragment: (cheap, fragment.1.clone()),
                state: *state,
                consts: consts.clone(),
            },
        };
        let j = match cx.pipelines.iter().position(|(k, _)| *k == swapped) {
            Some(j) => j,
            None => {
                let mut same = (*iface).clone();
                let e = same.entries.len() - 1;
                same.entries[e].func = cheap;
                cx.pipelines.push((swapped, Arc::new(same)));
                cx.pipeline_sites.push(Vec::new());
                cx.pipeline_targets.push(Vec::new());
                cx.pipelines.len() - 1
            }
        };
        for t in cx.pipeline_targets[i].clone() {
            if !cx.pipeline_targets[j].contains(&t) {
                cx.pipeline_targets[j].push(t);
            }
        }
        out.push((i as u32, j as u32));
    }
    out
}

/// Marks pipeline `j` pipeline `i`'s stand-in. Their bindings come from one interface, but a
/// sampler either gathers a depth texture through binds as one that doesn't filter (its module's
/// own code says, `non_filtering`): so binds it in both. Bindings that still differ are E0711.
pub(crate) fn match_standin(cx: &mut Cx, pipelines: &mut [PipelineOut], i: usize, j: usize) {
    let (a, b) = (&pipelines[i].bindings, &pipelines[j].bindings);
    let joined: Option<Vec<ResourceBinding>> = (a.len() == b.len())
        .then(|| {
            a.iter()
                .zip(b)
                .map(|(x, y)| match (x.kind, y.kind) {
                    _ if x == y => Some(x.clone()),
                    (BindingKind::Sampler, BindingKind::NonFilteringSampler)
                    | (BindingKind::NonFilteringSampler, BindingKind::Sampler)
                        if (x.binding, x.stage, x.format) == (y.binding, y.stage, y.format) =>
                    {
                        Some(ResourceBinding {
                            kind: BindingKind::NonFilteringSampler,
                            ..x.clone()
                        })
                    }
                    _ => None,
                })
                .collect()
        })
        .flatten();
    match joined {
        Some(joined) if pipelines[i].uniform == pipelines[j].uniform => {
            pipelines[i].bindings = joined.clone();
            pipelines[j].bindings = joined;
            pipelines[i].standin = Some(j as u32);
            pipelines[j].stands_in = true;
        }
        _ => {
            let (real, cheap) = (&pipelines[i].name, &pipelines[j].name);
            let real_fn = match &pipelines[i].key {
                PipelineKey::Compute { kernel, .. } => *kernel,
                PipelineKey::Render { fragment, .. } => fragment.0,
            };
            let Some((_, at)) = cx.checked.program.func(real_fn).attrs.standin else { return };
            cx.err(
                Diagnostic::new(
                    codes::E0711,
                    at,
                    format!("`{cheap}` can't stand in for `{real}`: they bind their resources differently"),
                )
                .with_note("a stand-in runs the commands recorded for its pipeline, so it binds what that does, the same way (§18.12)")
                .with_help("sample each texture the stand-in reads as the entry point does (a depth texture gathered in one is gathered, or not read, in the other)"),
            );
        }
    }
}

/// The texture format a format type is (`std::gpu::Rgba8`, ...).
pub(super) fn format_of_lang(l: Option<Lang>) -> Option<ir::TextureFormat> {
    Some(match l? {
        Lang::Rgba8 => ir::TextureFormat::Rgba8,
        Lang::Rgba16Float => ir::TextureFormat::Rgba16Float,
        Lang::R16Float => ir::TextureFormat::R16Float,
        Lang::Rg16Float => ir::TextureFormat::Rg16Float,
        Lang::R32Float => ir::TextureFormat::R32Float,
        Lang::R32Uint => ir::TextureFormat::R32Uint,
        Lang::R8 => ir::TextureFormat::R8,
        Lang::Rg8 => ir::TextureFormat::Rg8,
        Lang::Rgb10a2 => ir::TextureFormat::Rgb10a2,
        Lang::Rg32Float => ir::TextureFormat::Rg32Float,
        Lang::Rgba32Float => ir::TextureFormat::Rgba32Float,
        Lang::Rg32Uint => ir::TextureFormat::Rg32Uint,
        Lang::Rg11b10Float => ir::TextureFormat::Rg11b10Float,
        Lang::Bc1 => ir::TextureFormat::Bc1,
        Lang::Bc4 => ir::TextureFormat::Bc4,
        Lang::Bc5 => ir::TextureFormat::Bc5,
        Lang::Bc7 => ir::TextureFormat::Bc7,
        Lang::Etc2Rgb8 => ir::TextureFormat::Etc2Rgb8,
        Lang::Astc4x4 => ir::TextureFormat::Astc4x4,
        _ => return None,
    })
}
