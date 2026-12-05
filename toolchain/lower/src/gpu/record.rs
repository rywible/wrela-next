//! CPU-side GPU command recording: `dispatch` and `draw` lowering, resource/uniform packing,
//! and render-pass target validation (§18).

use super::interface::{Interface, ParamClass, format_of_lang, interface, param_types, ret_type};
use super::intrinsics::host_effect;
use super::PipelineKey;
use crate::Cx;
use crate::body::Fl;
use std::sync::Arc;
use wrela_diag::{Diagnostic, Span, codes};
use wrela_ir as ir;
use wrela_sema::defs::{Entry, Lang};
use wrela_sema::gpu::FragmentOutput;
use wrela_sema::mir;
use wrela_sema::thir::ConstArg;
use wrela_sema::ty::*;

/// The bindings of a buffer-like argument for a parameter of type `pt`: a `GpuBuffer` or span
/// for `[T]`, `Slots<T>` and `Atomics<T>`; an `AppendBuffer<T>`'s items and count for an
/// `Append<T>`; an `AtomicMapBuffer`'s entries for an `AtomicMap`.
fn resource_bindings(
    fl: &mut Fl,
    pt: TyId,
    arg: &mir::Place,
    span: Span,
) -> Option<Vec<ir::ValueId>> {
    let p = &fl.cx.checked.program;
    let u32_ty = p.types.u32;
    let field = |k: u32| {
        let mut f = arg.clone();
        f.proj.push(mir::Proj::Field(k));
        f
    };
    Some(match (p.lang_of_ty(pt), p.types.kind(pt)) {
        (Some(Lang::Append), TyKind::Adt(_, args)) => {
            let elem = args[0];
            let mut b = buffer_binding(fl, &field(0), elem, span)?.to_vec();
            b.extend(buffer_binding(fl, &field(1), u32_ty, span)?);
            b
        }
        (Some(Lang::AtomicMap), _) => buffer_binding(fl, &field(0), u32_ty, span)?.to_vec(),
        (_, TyKind::Slice(e)) => buffer_binding(fl, arg, *e, span)?.to_vec(),
        (_, TyKind::Adt(_, args)) => buffer_binding(fl, arg, args[0], span)?.to_vec(),
        _ => return None,
    })
}

/// The bindings of a texture or sampler argument: its handle, and its view's level and layer
/// words (`wrela_abi::stream::View`: 0 the whole texture, else one more than the one level or
/// layer). A view (`tex.level(i)`, `arr.layer(i)`) names its texture through its borrow; a
/// cube's handle is its array's; a mip step binds two views, the level it reads then the one it
/// writes.
fn handle_binding(fl: &mut Fl, arg: &mir::Place) -> Option<Vec<ir::ValueId>> {
    let u = fl.mb.m.types.u32();
    let t = fl.place_src_ty(arg);
    let lang = fl.cx.checked.program.lang_of_ty(t);
    let v = fl.read(arg)?;
    let zero = fl.u32c(0);
    let one = fl.u32c(1);
    if let Some(
        view @ (Lang::TextureLevel
        | Lang::TextureLevelMut
        | Lang::TextureLayer
        | Lang::TextureLayerMut
        | Lang::TextureStep),
    ) = lang
    {
        // The handle of the texture the view's field 0 borrows, and its level or layer.
        let pt = fl.mb.m.types.field(fl.f.value_ty(v), 0)?;
        let ptr = fl.value(pt, ir::Expr::Extract(v, 0));
        let at = ir::Place { root: ir::PlaceRoot::Ptr(ptr), path: vec![ir::Proj::Field(0)] };
        let handle = fl.value(u, ir::Expr::Load(at));
        let word = fl.value(u, ir::Expr::Extract(v, 1));
        let plus_one =
            |fl: &mut Fl, x: ir::ValueId| fl.value(u, ir::Expr::Binary(ir::BinOp::Add, x, one));
        return Some(match view {
            Lang::TextureLevel | Lang::TextureLevelMut => vec![handle, plus_one(fl, word), zero],
            Lang::TextureLayer => vec![handle, zero, plus_one(fl, word)],
            Lang::TextureLayerMut => {
                let level = fl.value(u, ir::Expr::Extract(v, 2));
                vec![handle, plus_one(fl, level), plus_one(fl, word)]
            }
            // The level before (read: its word is `level`, one more than `level - 1`), then
            // the level (written).
            _ => vec![handle, word, zero, handle, plus_one(fl, word), zero],
        });
    }
    Some(match lang {
        Some(Lang::Cubemap) => {
            let at = fl.mb.m.types.field(fl.f.value_ty(v), 0)?;
            let array = fl.value(at, ir::Expr::Extract(v, 0));
            vec![fl.value(u, ir::Expr::Extract(array, 0)), zero, zero]
        }
        _ => vec![fl.value(u, ir::Expr::Extract(v, 0)), zero, zero],
    })
}

/// The bindings of argument `arg` for an entry point's parameter of type `pt` that `class`
/// binds to a resource: a buffer's, or a texture's or sampler's.
fn bindings_for(
    fl: &mut Fl,
    pt: TyId,
    class: &ParamClass,
    arg: &mir::Place,
    span: Span,
) -> Option<Vec<ir::ValueId>> {
    match class {
        ParamClass::Buffer { .. } | ParamClass::Append { .. } => {
            resource_bindings(fl, pt, arg, span)
        }
        _ => handle_binding(fl, arg),
    }
}

// ---- CPU side: recording ------------------------------------------------------------------------

/// A pipeline CPU code records: its index, and its interface (worked out the first time).
pub(super) fn pipeline(cx: &mut Cx, key: PipelineKey, site: Span) -> (u32, Arc<Interface>) {
    if let Some(i) = cx.pipelines.iter().position(|(k, _)| *k == key) {
        if !cx.pipeline_sites[i].contains(&site) {
            cx.pipeline_sites[i].push(site);
        }
        return (i as u32, cx.pipelines[i].1.clone());
    }
    let iface = Arc::new(interface(cx, &key));
    cx.pipelines.push((key, iface.clone()));
    cx.pipeline_sites.push(vec![site]);
    cx.pipeline_targets.push(Vec::new());
    (cx.pipelines.len() as u32 - 1, iface)
}

/// A buffer binding of a dispatch or draw (stream v3): the handle, and the offset and size in
/// bytes, of the `GpuBuffer<T>`, `GpuSpan<T>` or `GpuSpanMut<T>` at `arg`, whose elements are
/// `elem`s. A whole buffer of no elements still binds one, as it has room for one.
fn buffer_binding(
    fl: &mut Fl,
    arg: &mir::Place,
    elem: TyId,
    span: Span,
) -> Option<[ir::ValueId; 3]> {
    buffer_binding_sized(fl, arg, elem, span).map(|(b, _)| b)
}

/// [`buffer_binding`], and the bytes its elements take: its size, but 0 for a whole buffer of
/// no elements.
fn buffer_binding_sized(
    fl: &mut Fl,
    arg: &mir::Place,
    elem: TyId,
    span: Span,
) -> Option<([ir::ValueId; 3], ir::ValueId)> {
    let elem = fl.concrete(elem);
    let et = fl.cx.lower_ty(fl.mb, elem, span)?;
    let stride = ir::layout::array_stride(&fl.mb.m.types, et);
    let t = fl.place_src_ty(arg);
    let lang = fl.cx.checked.program.lang_of_ty(t);
    let u = fl.mb.m.types.u32();
    let v = fl.read(arg)?;
    let stride_v = fl.u32c(stride);
    let mul =
        |fl: &mut Fl, a: ir::ValueId| fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, a, stride_v));
    if matches!(lang, Some(Lang::GpuField | Lang::GpuSpan | Lang::GpuSpanMut)) {
        // Through its projection of its buffer: the buffer's handle.
        let pt = fl.mb.m.types.field(fl.f.value_ty(v), 0)?;
        let ptr = fl.value(pt, ir::Expr::Extract(v, 0));
        let at = ir::Place { root: ir::PlaceRoot::Ptr(ptr), path: vec![ir::Proj::Field(0)] };
        let handle = fl.value(u, ir::Expr::Load(at));
        let start = fl.value(u, ir::Expr::Extract(v, 1));
        if lang == Some(Lang::GpuField) {
            // One element (or a field of one): its byte offset, and its size.
            return Some(([handle, start, stride_v], stride_v));
        }
        // A span: its first element and its count.
        let count = fl.value(u, ir::Expr::Extract(v, 2));
        let offset = mul(fl, start);
        let size = mul(fl, count);
        return Some(([handle, offset, size], size));
    }
    let handle = fl.value(u, ir::Expr::Extract(v, 0));
    let count = fl.value(u, ir::Expr::Extract(v, 1));
    let bytes = mul(fl, count);
    let zero = fl.u32c(0);
    let b = fl.mb.m.types.bool();
    let empty = fl.value(b, ir::Expr::Binary(ir::BinOp::Eq, count, zero));
    let size = fl.value(u, ir::Expr::Select { cond: empty, if_true: stride_v, if_false: bytes });
    Some(([handle, zero, size], bytes))
}

/// The elements of the buffer at `place`: its first type argument (`u32` words, structs of
/// them, or a command's typed arguments such as `DrawArgs`), else `u32`.
fn buffer_elem(fl: &mut Fl, place: &mir::Place) -> TyId {
    let t = fl.place_src_ty(place);
    let types = &fl.cx.checked.program.types;
    match types.kind(t) {
        TyKind::Adt(_, args) if !args.is_empty() => args[0],
        _ => types.u32,
    }
}

/// An indirect dispatch's or draw's counts: their buffer's handle, and the byte offset where
/// they start.
fn indirect_binding(fl: &mut Fl, place: &mir::Place, span: Span) -> Option<[ir::ValueId; 2]> {
    let elem = buffer_elem(fl, place);
    let [handle, offset, _] = buffer_binding(fl, place, elem, span)?;
    Some([handle, offset])
}

pub(crate) fn lower_dispatch(fl: &mut Fl, d: &mir::Dispatch, span: Span) {
    recorded(fl, span, "dispatch", |fl| record_dispatch(fl, d, span));
}

/// Records a command with `record`, which is `None` when it couldn't: then, if the build has
/// no error that explains it, an internal error says so, rather than the command going missing
/// without a word.
fn recorded(fl: &mut Fl, span: Span, what: &str, record: impl FnOnce(&mut Fl) -> Option<()>) {
    if record(fl).is_none() && !wrela_diag::has_errors(&fl.cx.diags) {
        fl.cx.err(Diagnostic::internal(format!(
            "a {what} couldn't be recorded, at {}..{}",
            span.start, span.end
        )));
    }
}

/// A command's entry point, as this instance records it: the function, its generic arguments,
/// and where each parameter's argument is.
struct Recorded {
    func: FnId,
    substs: Vec<TyId>,
    /// Its `const` parameters' values, by parameter.
    consts: Vec<(usize, ConstArg)>,
    /// A bound entry point's value, and the parameter each of its fields binds; `None` for an
    /// entry point named where it's recorded, whose arguments are the command's.
    value: Option<(mir::Place, Span, Vec<usize>)>,
}

impl Recorded {
    /// The place of parameter `param`'s argument: a field of the value, or one of the
    /// command's `args`.
    fn arg<'d>(
        &self,
        param: usize,
        args: impl IntoIterator<Item = (usize, &'d mir::Place, Span)>,
    ) -> Option<(mir::Place, Span)> {
        match &self.value {
            Some((place, at, params)) => {
                let k = params.iter().position(|&p| p == param)?;
                Some((place.with(mir::Proj::Field(k as u32)), *at))
            }
            None => args.into_iter().find(|a| a.0 == param).map(|(_, p, s)| (p.clone(), s)),
        }
    }
}

/// What `s` records in this instance: a bound entry point's value is of its entry point's
/// bound type here, whose fields hold the arguments (`gpu::bound_fields`).
/// A `const` argument that doesn't fold is reported at the command, `span`.
fn recorded_shader(fl: &mut Fl, s: &mir::Shader, span: Span) -> Option<Recorded> {
    match s {
        mir::Shader::Named(f, args, consts) => {
            let substs: Vec<TyId> = args.iter().map(|&a| fl.concrete(a)).collect();
            let tys = if consts.is_empty() { Vec::new() } else { param_types(fl.cx, *f, &substs) };
            let mut values = Vec::new();
            for (i, src) in consts {
                let mut src = src.clone();
                src.for_each_ty_mut(&mut |t| *t = fl.concrete(*t));
                let param = &fl.cx.checked.program.func(*f).params[*i];
                let name = param.name.clone();
                values.push((*i, fl.cx.const_src(&src, tys[*i], &name, span)?));
            }
            Some(Recorded { func: *f, substs, consts: values, value: None })
        }
        mir::Shader::Value(place, at) => {
            let t = fl.place_src_ty(place);
            let program = &fl.cx.checked.program;
            let TyKind::Adt(a, args) = program.types.kind(t) else { return None };
            let func = program.adt(*a).entry?;
            let params =
                wrela_sema::gpu::bound_fields(program, func).iter().map(|b| b.param).collect();
            Some(Recorded {
                func,
                substs: args.clone(),
                consts: Vec::new(),
                value: Some((place.clone(), *at, params)),
            })
        }
    }
}

fn record_dispatch(fl: &mut Fl, d: &mir::Dispatch, span: Span) -> Option<()> {
    if fl.is_gpu() {
        host_effect(fl, "`dispatch`", span);
        return None;
    }
    let kernel = recorded_shader(fl, &d.kernel, span)?;
    // A kernel a generic function dispatches over a domain is known here (§18, E0603).
    if d.over
        && kernel.value.is_some()
        && wrela_sema::gpu::shares_memory(&fl.cx.checked.program, kernel.func)
    {
        fl.cx.err(wrela_sema::gpu::shared_over_domain(&fl.cx.checked.program, kernel.func, span));
        return None;
    }
    // A kernel a generic function dispatches with an origin is known here (E0603).
    if let Some(o) = &d.origin
        && kernel.value.is_some()
        && wrela_sema::gpu::writes_slots(&fl.cx.checked.program, kernel.func)
        && !wrela_sema::gpu::slots_part_is_one_row(
            &fl.cx.checked.program,
            kernel.func,
            d.over,
            d.indirect.is_none() && one_row(&d.groups),
            one_row(o),
        )
    {
        fl.cx.err(wrela_sema::gpu::slots_in_parts(&fl.cx.checked.program, kernel.func, span));
        return None;
    }
    let consts = kernel.consts.iter().map(|&(i, c)| (0, i, c)).collect();
    let key = PipelineKey::Compute {
        kernel: kernel.func,
        substs: kernel.substs.clone(),
        over: d.over,
        origin: d.origin.is_some(),
        consts,
    };
    let (pindex, iface) = pipeline(fl.cx, key, span);
    let mut groups = Vec::new();
    match &d.indirect {
        Some((place, at)) => {
            let b = indirect_binding(fl, place, *at)?;
            groups.extend(b);
            // Its most groups (`most:`), or 0: unstated (weighed at the limit). A `most:`
            // computed as 0 at run time is unstated too: the checker refuses a constant 0.
            let most = match &d.most {
                Some(m) => fl.operand(m)?,
                None => {
                    let u = fl.mb.m.types.u32();
                    fl.value(u, ir::Expr::Const(ir::Const::U32(0)))
                }
            };
            groups.push(most);
        }
        None => {
            for g in &d.groups {
                groups.push(fl.operand(g)?);
            }
        }
    }
    // Over a domain: `groups` is its size, which the groups cover, each a workgroup's.
    let domain = d.over.then(|| groups.clone());
    if let Some(size) = &domain {
        let wg = match fl.cx.entry_of(kernel.func) {
            Some(Entry::Compute(wg)) => wg,
            _ => [1, 1, 1],
        };
        let u = fl.mb.m.types.u32();
        groups = size
            .iter()
            .zip(wg)
            .map(|(&n, w)| {
                let (wv, one) = (fl.u32c(w), fl.u32c(1));
                let whole = fl.value(u, ir::Expr::Binary(ir::BinOp::Div, n, wv));
                let rest = fl.value(u, ir::Expr::Binary(ir::BinOp::Rem, n, wv));
                let extra = fl.value(u, ir::Expr::Builtin(ir::Builtin::Min, vec![rest, one]));
                fl.value(u, ir::Expr::Binary(ir::BinOp::Add, whole, extra))
            })
            .collect();
    }
    let arg = |i: usize| kernel.arg(i, d.args.iter().map(|(i, p, s)| (*i, p, *s)));
    let (mut uniform_fields, mut uniform_vals) = uniforms(fl, &iface, |_, i| arg(i))?;
    if let Some(size) = domain {
        let v3 = fl.mb.m.types.vector_of(ir::Scalar::U32, 3);
        uniform_fields.push((DOMAIN.to_string(), v3));
        uniform_vals.push(fl.value(v3, ir::Expr::Construct(v3, size)));
    }
    if let Some(o) = &d.origin {
        let v3 = fl.mb.m.types.vector_of(ir::Scalar::U32, 3);
        let mut at = Vec::new();
        for x in o {
            at.push(fl.operand(x)?);
        }
        uniform_fields.push((ORIGIN.to_string(), v3));
        uniform_vals.push(fl.value(v3, ir::Expr::Construct(v3, at)));
    }
    let mut handles = bound(fl, &iface, |_, i| arg(i))?;
    // A lifted build's literal table (only a build with literals has one).
    handles.extend(fl.literal_binding(true).into_iter().flatten());
    let bindings = handles.len() as u32 / 3;
    let mut args = groups;
    args.extend(handles);
    let uniform = uniform_block(fl, &uniform_fields, &uniform_vals, &mut args, "dispatch", span);
    let op = ir::HostOp::Dispatch {
        pipeline: pindex,
        bindings,
        uniform,
        indirect: d.indirect.is_some(),
    };
    fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, args)));
    Some(())
}

/// A uniform block's fields: each one's name and type.
type UniformFields = Vec<(String, ir::TypeId)>;

/// The uniform block's last field, of a kernel dispatched over a domain: the domain's size.
pub(super) const DOMAIN: &str = "domain";

/// The uniform block's last field, of a kernel dispatched with an origin (after the domain's):
/// where its invocations start.
pub(super) const ORIGIN: &str = "origin";

/// Whether a dispatch's `groups` or `origin` operands are one row: y and z constants, as MIR
/// makes them of a `u32` (1 for a count, 0 for an origin).
fn one_row(xs: &[mir::Operand; 3]) -> bool {
    xs[1..].iter().all(|x| matches!(&x.kind, mir::OperandKind::Const(_)))
}

/// The uniform block's fields and their values: each uniform leaf whose argument (`arg` of an
/// entry point's parameter) has a runtime value, as `bind_uniform` makes the block. `None` if
/// one can't be read.
fn uniforms(
    fl: &mut Fl,
    iface: &Interface,
    arg: impl Fn(usize, usize) -> Option<(mir::Place, Span)>,
) -> Option<(UniformFields, Vec<ir::ValueId>)> {
    let mut fields = Vec::new();
    let mut vals = Vec::new();
    for u in &iface.uniforms {
        let Some((place, at)) = arg(u.entry, u.param) else { continue };
        // A value with no runtime value isn't in the block (`bind_uniform`).
        let Some(t) = fl.cx.lower_ty(fl.mb, u.ty, at) else { continue };
        vals.push(fl.read(&u.arg_place(&place))?);
        fields.push((u.field_name(), t));
    }
    Some((fields, vals))
}

/// The bindings of the interface's resources, in its order, from each entry point's
/// parameter's argument (`arg`). `None` if one can't be read.
fn bound(
    fl: &mut Fl,
    iface: &Interface,
    arg: impl Fn(usize, usize) -> Option<(mir::Place, Span)>,
) -> Option<Vec<ir::ValueId>> {
    let mut handles = Vec::new();
    for b in &iface.bound {
        let (place, at) = arg(b.entry, b.param)?;
        handles.extend(bindings_for(fl, b.ty, &b.class, &b.arg_place(&place), at)?);
    }
    Some(handles)
}

/// Packs uniform values into the block struct (same fields, same layout as the GPU side), last
/// in `args`: the block's type, if it has fields. E0702 if the block is too large to travel in
/// its command.
fn uniform_block(
    fl: &mut Fl,
    fields: &[(String, ir::TypeId)],
    vals: &[ir::ValueId],
    args: &mut Vec<ir::ValueId>,
    what: &str,
    span: Span,
) -> Option<ir::TypeId> {
    if fields.is_empty() {
        return None;
    }
    let t = fl
        .mb
        .m
        .types
        .intern(ir::TypeDef::Struct { name: format!("Uniforms_{what}"), fields: fields.to_vec() });
    let size = ir::layout::layout(&fl.mb.m.types, t).size;
    if size > ir::MAX_UNIFORM_BYTES {
        let max = ir::MAX_UNIFORM_BYTES;
        fl.cx.err(
            Diagnostic::new(
                codes::E0702,
                span,
                format!("this {what}'s `GpuData` arguments take {size} bytes; at most {max} fit in one command"),
            )
            .with_note("a dispatch's or draw's `GpuData` arguments travel inside its command, which the CPU program's 1 MiB command buffer holds")
            .with_help("put large data in a `GpuBuffer` (`buffer` and `write`) and pass that"),
        );
    }
    args.push(fl.value(t, ir::Expr::Construct(t, vals.to_vec())));
    Some(t)
}

pub(crate) fn lower_draw(fl: &mut Fl, d: &mir::Draw, span: Span) {
    recorded(fl, span, "draw", |fl| record_draw(fl, d, span));
}

fn record_draw(fl: &mut Fl, d: &mir::Draw, span: Span) -> Option<()> {
    if fl.is_gpu() {
        host_effect(fl, "`draw`", span);
        return None;
    }
    let shaders = [recorded_shader(fl, &d.vertex, span)?, recorded_shader(fl, &d.fragment, span)?];
    let target = draw_target(fl, d, &shaders[1], span)?;
    let vs = (shaders[0].func, shaders[0].substs.clone());
    let fs = (shaders[1].func, shaders[1].substs.clone());
    let consts = (shaders.iter().enumerate())
        .flat_map(|(e, s)| s.consts.iter().map(move |&(i, c)| (e, i, c)))
        .collect();
    let key = PipelineKey::Render { vertex: vs, fragment: fs, state: d.state, consts };
    let (pindex, iface) = pipeline(fl.cx, key, span);
    let targets = &mut fl.cx.pipeline_targets[pindex as usize];
    if !targets.contains(&target) {
        targets.push(target);
    }
    let u = fl.mb.m.types.u32();
    let kind = match (&d.indirect, &d.indices, d.multi) {
        (None, None, _) => ir::DrawKind::Direct,
        (None, Some(_), _) => ir::DrawKind::Indexed,
        (Some(_), None, false) => ir::DrawKind::Indirect,
        (Some(_), Some(_), false) => ir::DrawKind::IndexedIndirect,
        (Some(_), indices, true) => ir::DrawKind::Multi { indexed: indices.is_some() },
    };
    // An indexed draw's indices: their buffer's handle, and the byte offset and size, by its
    // elements' stride (`u32`s, or structs of them).
    let mut counts = Vec::new();
    let mut index_bytes = None;
    if let Some((place, at)) = &d.indices {
        let elem = buffer_elem(fl, place);
        let (b, bytes) = buffer_binding_sized(fl, place, elem, *at)?;
        index_bytes = Some(bytes);
        counts.extend(b);
    }
    match kind {
        ir::DrawKind::Direct => {
            counts.extend([fl.operand(&d.vertices)?, fl.operand(&d.instances)?]);
        }
        ir::DrawKind::Indexed => {
            // The index count (`u32::MAX`: all the indices past the first, none if the first
            // is past them all), the instances, the first index, the base vertex and the first
            // instance. Both sides of the select are worked out, so the rest can't trap.
            let given = fl.operand(&d.vertices)?;
            let first = fl.operand(&d.more[0])?;
            let bytes = index_bytes?;
            let four = fl.u32c(4);
            let all = fl.value(u, ir::Expr::Binary(ir::BinOp::Div, bytes, four));
            let b = fl.mb.m.types.bool();
            let past = fl.value(b, ir::Expr::Binary(ir::BinOp::Ge, first, all));
            let left = fl.value(u, ir::Expr::Binary(ir::BinOp::WrappingSub, all, first));
            let zero = fl.u32c(0);
            let rest = fl.value(u, ir::Expr::Select { cond: past, if_true: zero, if_false: left });
            let max = fl.u32c(u32::MAX);
            let every = fl.value(b, ir::Expr::Binary(ir::BinOp::Eq, given, max));
            let count =
                fl.value(u, ir::Expr::Select { cond: every, if_true: rest, if_false: given });
            let instances = fl.operand(&d.instances)?;
            let base = fl.operand(&d.more[1])?;
            let first_instance = fl.operand(&d.more[2])?;
            counts.extend([count, instances, first, base, first_instance]);
        }
        ir::DrawKind::Indirect | ir::DrawKind::IndexedIndirect | ir::DrawKind::Multi { .. } => {
            let (place, at) = d.indirect.as_ref()?;
            let [handle, offset] = indirect_binding(fl, place, *at)?;
            counts.extend([handle, offset]);
            if let ir::DrawKind::Multi { .. } = kind {
                // The most draws, and no count buffer.
                let n = fl.operand(&d.vertices)?;
                counts.extend([n, fl.u32c(wrela_abi::stream::NONE), fl.u32c(0)]);
            }
        }
    }
    let arg = |e: usize, i: usize| {
        let args = d.args.iter().filter(|a| a.0 == e).map(|(_, i, p, s)| (*i, p, *s));
        shaders[e].arg(i, args)
    };
    let (fields, vals) = uniforms(fl, &iface, arg)?;
    // Buffers, textures and samplers, in the order the pipeline binds them.
    let mut handles = bound(fl, &iface, arg)?;
    handles.extend(fl.literal_binding(false).into_iter().flatten());
    let bindings = handles.len() as u32 / 3;
    let mut args = counts;
    args.extend(handles);
    let uniform = uniform_block(fl, &fields, &vals, &mut args, "draw", span);
    let op = ir::HostOp::Draw { pipeline: pindex, bindings, uniform, kind, target };
    fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, args)));
    Some(())
}

/// What a draw draws into: its pass's targets, as the pass's type says (§18): its colour
/// formats (a pass type's type arguments), whether it has depth, and whether it's the screen. A
/// draw whose fragment shader's output its pass's targets can't take is E0603: as many colours
/// as targets, an integer colour exactly where the format holds integers, a depth target for
/// one that gives its fragments their depth (`WithDepth`), and a blend only into a format that
/// blends.
fn draw_target(
    fl: &mut Fl,
    d: &mir::Draw,
    fragment: &Recorded,
    span: Span,
) -> Option<ir::RenderTarget> {
    let t = fl.place_src_ty(&d.pass.0);
    let t = fl.concrete(t);
    let p = &fl.cx.checked.program;
    let formats: Vec<ir::TextureFormat> = match p.types.kind(t) {
        TyKind::Adt(_, args) => {
            args.iter().filter_map(|&a| format_of_lang(p.lang_of_ty(a))).collect()
        }
        _ => Vec::new(),
    };
    let target = match p.lang_of_ty(t) {
        Some(Lang::ArrayPass4) => {
            let f = formats.first().copied().unwrap_or(ir::TextureFormat::Rgba16Float);
            ir::RenderTarget::of(&[f, f, f, f], false)
        }
        Some(l) if let Some(depth) = l.textures_pass() => ir::RenderTarget::of(&formats, depth),
        Some(Lang::DepthOnlyPass | Lang::DepthLayerPass) => ir::RenderTarget::of(&[], true),
        Some(Lang::ScreenPass) => ir::RenderTarget::screen(false),
        Some(Lang::ScreenDepthPass) => ir::RenderTarget::screen(true),
        _ => {
            let what = format!("a draw's pass is a `{}`, not a pass", p.display_ty(t));
            fl.cx.err(Diagnostic::internal(what));
            return None;
        }
    };
    // What the fragment shader gives, against what the pass takes.
    let ret = ret_type(fl.cx, fragment.func, &fragment.substs);
    let p = &fl.cx.checked.program;
    let output = FragmentOutput::of(p, ret)?;
    let pass = p.display_ty(t);
    let colours: Vec<ir::TextureFormat> = target.colors().collect();
    let blends = blends_of(&d.state, &output);
    let why = if output.writes_depth() && !target.depth {
        Some(format!(
            "its fragment shader gives its fragments their depth (`WithDepth`), so it draws in a pass with a depth target, and a `{pass}` has none"
        ))
    } else if d.state.blend_given && output.over {
        Some("its fragment shader returns an `Over` to blend, and the draw gives `blend:` too: give one".to_string())
    } else if !colours.is_empty() && colours.len() != output.colours.len() {
        Some(format!(
            "its fragment shader writes {} colours, and a `{pass}` has {} targets",
            output.colours.len(),
            colours.len()
        ))
    } else if d.state.blend_count > 0 && usize::from(d.state.blend_count) != output.colours.len() {
        Some(format!(
            "`blends:` gives {} blends for {} colours",
            d.state.blend_count,
            output.colours.len()
        ))
    } else {
        colours.iter().zip(&output.colours).enumerate().find_map(|(k, (f, (c, _)))| {
            if c.uint != f.is_uint() {
                Some(format!(
                    "its fragment shader writes {} to target {k}, and a `{pass}`'s is {}, which holds {}",
                    if c.uint { "integers" } else { "floats" },
                    f.name(),
                    if f.is_uint() { "integers" } else { "floats" }
                ))
            } else if blends[k] != wrela_abi::manifest::Blend::Replace && !f.blendable() {
                Some(format!(
                    "its colour {k} is blended, and a `{pass}`'s target {k} is {}, which doesn't blend",
                    f.name()
                ))
            } else {
                None
            }
        })
    };
    if let Some(why) = why {
        fl.cx.err(Diagnostic::new(
            codes::E0603,
            span,
            format!("this draw's pass can't take it: {why}"),
        ).with_help("draw it in a pass whose targets take what its fragment shader returns, or change what the shader returns to the pass's formats"));
        return None;
    }
    let bytes = wrela_abi::stream::color_attachment_bytes(&colours);
    let max_bytes = fl.cx.data.target.limits().color_attachment_bytes;
    if bytes > max_bytes {
        let names: Vec<String> = colours
            .iter()
            .map(|f| format!("{} ({} bytes)", f.name(), f.info().target_cost))
            .collect();
        fl.cx.err(
            Diagnostic::new(
                codes::E0602,
                span,
                format!(
                    "this draw's pass draws into {}: {bytes} bytes a sample, over the machine's {}",
                    names.join(", "),
                    max_bytes
                ),
            )
            .with_note("each target's cost is rounded up to its alignment before the next's is added (WebGPU's algorithm): `rgba8unorm` and `rgba16float` cost 8, `rgba32float` 16, `r32uint` and `r32float` 4")
            .with_help("draw into fewer or smaller targets, or put the larger ones first"),
        );
        return None;
    }
    Some(target)
}

/// The blend of each of a draw's colours: what the draw says (`blend:` for all, `blends:` for
/// each), else `Over` for a shader returning `Over`, else `Replace`.
pub fn blends_of(
    state: &wrela_sema::thir::RenderState,
    output: &FragmentOutput,
) -> Vec<wrela_abi::manifest::Blend> {
    use wrela_abi::manifest::Blend;
    (0..output.colours.len())
        .map(|k| {
            if state.blend_given {
                state.blends[k.min(wrela_abi::stream::MAX_COLOR_ATTACHMENTS - 1)]
            } else if output.over {
                Blend::Over
            } else {
                Blend::Replace
            }
        })
        .collect()
}
