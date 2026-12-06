//! `std::gpu` and `std::derive` intrinsics, GPU stage/effect diagnostics, workgroup/uniformity
//! checks, and `Slots` indexing.

use super::PipelineKey;
use super::derive::{kept_deps_call, reads_call, work_call};
use super::record::pipeline;
use crate::body::Fl;
use crate::instance::InstanceKey;
use crate::{Cx, ModuleBuilder};
use wrela_abi::stream::Opcode;
use wrela_diag::{Diagnostic, Span, codes};
use wrela_ir as ir;
use wrela_ir::uniformity::{Collective, NonUniform};
use wrela_sema::defs::{Entry, FnOwner, Lang};
use wrela_sema::mir;
use wrela_sema::thir::Lit;
use wrela_sema::ty::*;

/// `std::gpu`'s and `std::derive`'s intrinsics.
pub(crate) fn intrinsic(
    fl: &mut Fl,
    func: FnId,
    substs: &[TyId],
    c: &mir::Call,
    ty: Option<TyId>,
) -> Option<ir::ValueId> {
    let def = fl.cx.checked.program.func(func);
    let (lang, name) = (def.lang, &def.name);
    let span = c.span;
    match lang {
        Some(
            l @ (Lang::Gradient
            | Lang::ValueAndGradient
            | Lang::ValueGradientWith
            | Lang::IntervalOf
            | Lang::AffineOf
            | Lang::AffineForm
            | Lang::Lipschitz
            | Lang::Simd4
            | Lang::RayJet
            | Lang::Precision
            | Lang::Filtered
            | Lang::TapeOf
            | Lang::TapeWith
            | Lang::TapeSized
            | Lang::TapeWithSized
            | Lang::TapeFilteredSized
            | Lang::TapeV3Pack
            | Lang::TapeV3PackWith),
        ) => {
            return crate::derive::call(fl, l, substs, c, ty);
        }
        Some(Lang::TapeV3Subtapes) => {
            return crate::derive::call_tape_v3_subtapes(fl, c, ty);
        }
        Some(l @ (Lang::WorkOf | Lang::StrictWorkOf)) => {
            return work_call(fl, c, l == Lang::StrictWorkOf);
        }
        Some(Lang::ReadsOnlyInput) => {
            return reads_call(fl, c);
        }
        Some(Lang::KeptDeps) => {
            return kept_deps_call(fl, c);
        }
        Some(
            l @ (Lang::LiftGradient
            | Lang::LiftJacobian
            | Lang::LiftReads
            | Lang::LiftCount
            | Lang::LiftValue
            | Lang::LiftBuiltValue
            | Lang::LiftSet
            | Lang::LiftGeneration
            | Lang::LiftSource
            | Lang::LiftFiles
            | Lang::LiftFile),
        ) => {
            if fl.is_gpu() {
                fl.cx.err(Diagnostic::new(
                    codes::E0600,
                    span,
                    format!("`{name}` reads a lifted build's table on the CPU; GPU code reads literals as written"),
                ));
                return None;
            }
            if matches!(l, Lang::LiftGradient | Lang::LiftJacobian | Lang::LiftReads) {
                return crate::derive::call(fl, l, substs, c, ty);
            }
            return crate::lift::intrinsic(fl, l, c, ty);
        }
        Some(l) if l.records_gpu_work() && fl.is_gpu() => {
            host_effect(fl, &format!("`{name}`"), span);
            return None;
        }
        _ => {}
    }
    match lang {
        Some(Lang::Buffer) => {
            let Some(elem) = fl.cx.lower_ty(fl.mb, substs[0], span) else {
                // At the program's call to `buffer`, std's wrapper of this intrinsic.
                let at = user_span(fl, span);
                fl.cx.holds_nothing("GPU buffer", substs[0], at);
                return None;
            };
            let elem_size = ir::layout::array_stride(&fl.mb.m.types, elem);
            let count = fl.arg_value(&c.args[0])?;
            let u = fl.mb.m.types.u32();
            let h =
                fl.value(u, ir::Expr::Host(ir::HostOp::CreateBuffer { elem_size }, vec![count]));
            let bt = fl.ty(ty?, span)?;
            Some(fl.value(bt, ir::Expr::Construct(bt, vec![h, count])))
        }
        Some(Lang::Write) => {
            let elem = fl.cx.lower_ty(fl.mb, substs[0], span)?;
            let elem_size = ir::layout::array_stride(&fl.mb.m.types, elem);
            let h = fl.arg_value(&c.args[0])?;
            let at = fl.arg_value(&c.args[1])?;
            let run_t = fl.mb.m.types.intern(ir::TypeDef::Run(elem));
            let run = fl.run_of(c.args[2].place()?, run_t)?;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(
                ir::HostOp::WriteBuffer { elem, elem_size },
                vec![h, at, run],
            )));
            None
        }
        Some(Lang::DestroyBuffer) => {
            let h = fl.arg_value(&c.args[0])?;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::DestroyBuffer, vec![h])));
            None
        }
        Some(Lang::CopyBuffer) => {
            let args = fl.arg_values(&c.args)?;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::CopyBuffer, args)));
            None
        }
        Some(Lang::BeginScreenPass) => {
            let clear = fl.arg_value(&c.args[0])?;
            // A lifted build's literals reach the GPU before the pass: a pass holds only draws.
            fl.upload_literals();
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::BeginScreenPass, vec![clear])));
            None
        }
        Some(Lang::Present) => {
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::Present, Vec::new())));
            None
        }
        Some(l)
            if l.begin_pass_targets().is_some()
                || matches!(
                    l,
                    Lang::CreateTexture
                        | Lang::DestroyTexture
                        | Lang::CreateSampler
                        | Lang::DestroySampler
                        | Lang::EndPass
                        | Lang::CopyTextureCommand
                        | Lang::CopyTextureToBufferCommand
                        | Lang::CopyBufferToTextureCommand
                        | Lang::ScissorCommand
                        | Lang::ViewportCommand
                        | Lang::ScreenCommand
                ) =>
        {
            // (opcode, payload words, whether the first is a new handle)
            let (opcode, words, handle) = match l {
                Lang::CreateTexture => (Opcode::CreateTexture, 7, true),
                Lang::DestroyTexture => (Opcode::DestroyTexture, 1, false),
                Lang::CreateSampler => (Opcode::CreateSampler, 6, true),
                Lang::DestroySampler => (Opcode::DestroySampler, 1, false),
                // A pass: its count and join, 8 words a colour target, 4 for depth.
                l if let Some(n) = l.begin_pass_targets() => (Opcode::BeginPass, 6 + 8 * n, false),
                Lang::CopyTextureCommand => (Opcode::CopyTexture, 12, false),
                Lang::CopyTextureToBufferCommand => (Opcode::CopyTextureToBuffer, 10, false),
                Lang::CopyBufferToTextureCommand => (Opcode::CopyBufferToTexture, 10, false),
                Lang::ScissorCommand => (Opcode::SetScissor, 4, false),
                Lang::ViewportCommand => (Opcode::SetViewport, 6, false),
                Lang::ScreenCommand => (Opcode::ConfigureScreen, 2, false),
                _ => (Opcode::EndPass, 0, false),
            };
            let args = fl.arg_values(&c.args)?;
            if opcode == Opcode::BeginPass {
                fl.upload_literals();
            }
            let op = ir::HostOp::Command { opcode: opcode as u32, words, runs: 0, handle };
            if handle {
                let u = fl.mb.m.types.u32();
                return Some(fl.value(u, ir::Expr::Host(op, args)));
            }
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, args)));
            None
        }
        Some(
            l @ (Lang::NextRequest
            | Lang::RequestStatus
            | Lang::FlushCommands
            | Lang::RequestTake
            | Lang::Limit
            | Lang::KernelWork
            | Lang::InputTake
            | Lang::PayloadTake
            | Lang::Keep
            | Lang::Kept
            | Lang::ReadClock
            | Lang::PrintCommand
            | Lang::PhaseCommand),
        ) if fl.is_gpu() => {
            fl.cx.err(Diagnostic::new(
                codes::E0600,
                span,
                format!("`{name}` asks the host, and GPU code can't ({l:?})"),
            ));
            None
        }
        Some(Lang::KernelWork) if !fl.is_gpu() => {
            // The kernel a bound value names, as `dispatch` records it with `groups:` (no `over:`,
            // no origin): its pipeline's work an invocation, which the host reads from the
            // manifest (`wrela_abi::KERNEL_WORK_LIMIT`).
            let t = match &c.args[0] {
                mir::Arg::Borrow(p, _) | mir::Arg::Mut(p, _) => fl.place_src_ty(p),
                mir::Arg::Take(o) => fl.concrete(o.ty),
            };
            let program = &fl.cx.checked.program;
            let TyKind::Adt(a, args) = program.types.kind(t).clone() else {
                fl.cx.err(Diagnostic::new(
                    codes::E0600,
                    span,
                    "`kernel_work` takes a kernel bound to its arguments (`kernel.bind(...)`)"
                        .to_string(),
                ));
                return None;
            };
            let Some(func) = program.adt(a).entry else {
                fl.cx.err(Diagnostic::new(
                    codes::E0600,
                    span,
                    "`kernel_work` takes a kernel bound to its arguments (`kernel.bind(...)`)"
                        .to_string(),
                ));
                return None;
            };
            let substs: Vec<TyId> = args.iter().map(|&x| fl.concrete(x)).collect();
            let key = PipelineKey::Compute {
                kernel: func,
                substs,
                over: false,
                origin: false,
                consts: Vec::new(),
            };
            let (pindex, _) = pipeline(fl.cx, key, span);
            let u = fl.mb.m.types.u32();
            Some(
                fl.value(
                    u,
                    ir::Expr::Host(ir::HostOp::KernelWork { pipeline: pindex }, Vec::new()),
                ),
            )
        }
        Some(Lang::Limit) if !fl.is_gpu() => {
            let i = fl.arg_value(&c.args[0])?;
            let u = fl.mb.m.types.u32();
            Some(fl.value(u, ir::Expr::Host(ir::HostOp::Limit, vec![i])))
        }
        Some(Lang::NextRequest) => {
            let u = fl.mb.m.types.u32();
            Some(fl.value(u, ir::Expr::Host(ir::HostOp::NextRequest, Vec::new())))
        }
        Some(Lang::FlushCommands) => {
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::Flush, Vec::new())));
            None
        }
        Some(Lang::RequestStatus) => {
            let r = fl.arg_value(&c.args[0])?;
            let i = fl.mb.m.types.scalar(ir::Scalar::I32);
            Some(fl.value(i, ir::Expr::Host(ir::HostOp::RequestStatus, vec![r])))
        }
        Some(Lang::Keep) => {
            let run = fl.arg_value(&c.args[0])?;
            let u = fl.mb.m.types.u32();
            let at = fl.value(u, ir::Expr::Extract(run, 0));
            let len = fl.value(u, ir::Expr::Extract(run, 1));
            fl.mb.m.reload = true;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::Keep, vec![at, len])));
            None
        }
        Some(Lang::Kept) => {
            let at = fl.arg_value(&c.args[0])?;
            let cap = fl.arg_value(&c.args[1])?;
            fl.mb.m.reload = true;
            let u = fl.mb.m.types.u32();
            Some(fl.value(u, ir::Expr::Host(ir::HostOp::Kept, vec![at, cap])))
        }
        Some(Lang::ReadClock) => {
            let at = fl.arg_value(&c.args[0])?;
            fl.mb.m.clock = true;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::Clock, vec![at])));
            None
        }
        Some(l @ (Lang::PrintCommand | Lang::PhaseCommand)) => {
            let run = fl.str_arg(&c.args[0])?;
            let u = fl.mb.m.types.u32();
            let at = fl.value(u, ir::Expr::Extract(run, 0));
            let len = fl.value(u, ir::Expr::Extract(run, 1));
            fl.mb.m.trace = true;
            let op = if l == Lang::PrintCommand { ir::HostOp::Print } else { ir::HostOp::Phase };
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, vec![at, len])));
            None
        }
        Some(Lang::InputTake) => {
            let at = fl.arg_value(&c.args[0])?;
            let cap = fl.arg_value(&c.args[1])?;
            fl.mb.m.input = true;
            let u = fl.mb.m.types.u32();
            Some(fl.value(u, ir::Expr::Host(ir::HostOp::Input, vec![at, cap])))
        }
        Some(Lang::PayloadTake) => {
            let args = fl.arg_values(&c.args[..4])?;
            fl.mb.m.payload = true;
            let i = fl.mb.m.types.scalar(ir::Scalar::I32);
            Some(fl.value(i, ir::Expr::Host(ir::HostOp::Payload, args)))
        }
        Some(Lang::RequestTake) => {
            let r = fl.arg_value(&c.args[0])?;
            let at = fl.arg_value(&c.args[1])?;
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(ir::HostOp::RequestTake, vec![r, at])));
            None
        }
        Some(
            l @ (Lang::ReadBufferCommand
            | Lang::ReadSettledCommand
            | Lang::TimedCommand
            | Lang::StorageReadCommand
            | Lang::StorageWriteCommand
            | Lang::FetchCommand
            | Lang::LabelCommand
            | Lang::PostCommand
            | Lang::HostCommand
            | Lang::PrepareCommand
            | Lang::UnprepareCommand
            | Lang::HandOverCommand),
        ) => {
            // The request number and (a readback) the buffer's range, then the runs: a path or
            // URL, the bytes to store, a line to print, a label, a build's path.
            let (opcode, words) = match l {
                Lang::ReadBufferCommand => (Opcode::ReadBuffer, 4),
                Lang::ReadSettledCommand => (Opcode::ReadSettled, 4),
                Lang::TimedCommand => (Opcode::Timed, 1),
                Lang::StorageReadCommand => (Opcode::StorageRead, 1),
                Lang::StorageWriteCommand => (Opcode::StorageWrite, 1),
                Lang::LabelCommand => (Opcode::Label, 0),
                Lang::PostCommand => (Opcode::Post, 1),
                Lang::HostCommand => (Opcode::HostRequest, 1),
                Lang::PrepareCommand => (Opcode::Prepare, 1),
                Lang::UnprepareCommand => (Opcode::Unprepare, 0),
                Lang::HandOverCommand => (Opcode::HandOver, 1),
                _ => (Opcode::Fetch, 1),
            };
            let mut args = fl.arg_values(&c.args[..words as usize])?;
            for a in &c.args[words as usize..] {
                args.push(fl.str_arg(a)?);
            }
            let runs = (c.args.len() - words as usize) as u32;
            let op = ir::HostOp::Command { opcode: opcode as u32, words, runs, handle: false };
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, args)));
            None
        }
        Some(Lang::WriteTexture) => {
            // handle, level, layer, x, y, width, height, then bytes `from..from + count` of the
            // run.
            let mut args = fl.arg_values(&c.args[..7])?;
            let u8_ = fl.mb.m.types.scalar(ir::Scalar::U8);
            let run_t = fl.mb.m.types.intern(ir::TypeDef::Run(u8_));
            let run = fl.run_of(c.args[7].place()?, run_t)?;
            let from = fl.arg_value(&c.args[8])?;
            let count = fl.arg_value(&c.args[9])?;
            let u = fl.mb.m.types.u32();
            let addr = fl.value(u, ir::Expr::Extract(run, 0));
            let start = fl.value(u, ir::Expr::Binary(ir::BinOp::Add, addr, from));
            args.push(fl.value(run_t, ir::Expr::Construct(run_t, vec![start, count])));
            let op = ir::HostOp::Command {
                opcode: Opcode::WriteTexture as u32,
                words: 7,
                runs: 1,
                handle: false,
            };
            fl.emit(ir::Stmt::Eval(ir::Expr::Host(op, args)));
            None
        }
        Some(
            l @ (Lang::LocalIndex
            | Lang::WorkgroupInvocations
            | Lang::SharedGet
            | Lang::SharedSet
            | Lang::WorkgroupBarrier
            | Lang::AtomicsBarrier
            | Lang::AtomicLen
            | Lang::AtomicLoad
            | Lang::AtomicStore
            | Lang::AtomicAdd
            | Lang::AtomicSub
            | Lang::AtomicMin
            | Lang::AtomicMax
            | Lang::AtomicAnd
            | Lang::AtomicOr
            | Lang::AtomicXor
            | Lang::AtomicExchange
            | Lang::AtomicCompareExchange
            | Lang::AppendPush
            | Lang::TexelsStore
            | Lang::Texels3dStore
            | Lang::TexelsArrayStore
            | Lang::MipStepStore
            | Lang::OneGet
            | Lang::OneSet),
        ) => shared_op(fl, l, c, ty),
        Some(
            l @ (Lang::SubgroupAdd
            | Lang::SubgroupExclusiveAdd
            | Lang::SubgroupInclusiveAdd
            | Lang::SubgroupMin
            | Lang::SubgroupMax
            | Lang::SubgroupAnd
            | Lang::SubgroupOr
            | Lang::SubgroupXor
            | Lang::SubgroupAny
            | Lang::SubgroupAll
            | Lang::SubgroupBallot
            | Lang::SubgroupBroadcastFirst
            | Lang::SubgroupShuffle),
        ) => subgroup_op(fl, l, name, c, ty),
        Some(Lang::Discard) => {
            let at = user_span(fl, c.span);
            let ok = fragment_only(fl, None, at, |what| {
                Diagnostic::new(
                    codes::E0607,
                    at,
                    format!("`discard` is for fragment shaders, and this is {what}"),
                )
                .with_note("`discard` drops the fragment a fragment shader is shading; a kernel, a vertex shader and CPU code have no fragment to drop")
                .with_help("make the test in the fragment shader, passing it what it needs from the vertex shader")
            });
            if ok {
                fl.emit(ir::Stmt::Eval(ir::Expr::Discard));
            }
            None
        }
        Some(
            l @ (Lang::TextureSample
            | Lang::TextureSampleLevel
            | Lang::TextureSampleGrad
            | Lang::TextureSampleBias
            | Lang::TextureSampleCompare
            | Lang::TextureSampleCompareLevel
            | Lang::TextureGather
            | Lang::ArrayGather
            | Lang::DepthGather
            | Lang::DepthGatherCompare
            | Lang::DepthArrayGather
            | Lang::DepthArrayGatherCompare
            | Lang::TextureLoad
            | Lang::DepthLoad
            | Lang::Texture3dSampleLevel
            | Lang::Texture3dLoad
            | Lang::Texture3dHandleLoad
            | Lang::Texture3dHandleSampleLevel
            | Lang::ArraySample
            | Lang::ArraySampleLevel
            | Lang::ArraySampleGrad
            | Lang::ArrayLoad
            | Lang::CubeSample
            | Lang::CubeSampleLevel
            | Lang::DepthArrayCompare
            | Lang::DepthArrayCompareLevel
            | Lang::DepthArrayLoad
            | Lang::MipStepLoad
            | Lang::MipStepSample
            | Lang::MipStepWidth
            | Lang::MipStepHeight
            | Lang::TextureWidth
            | Lang::TextureHeight
            | Lang::TextureDepth
            | Lang::TextureLevels
            | Lang::TextureLayers),
        ) => texture_read(fl, l, substs, c, ty),
        // A field of what a `GpuField` names: its offset moved by the field's in the struct's
        // layout. CPU code only (GPU code doesn't name buffers).
        Some(Lang::GpuFieldAt) => {
            if fl.is_gpu() {
                let at = user_span(fl, c.span);
                fl.cx.err(Diagnostic::new(
                    codes::E0607,
                    at,
                    "a `GpuField` names a value in a buffer for CPU code's commands, and this is GPU code",
                ));
                return None;
            }
            let u = fl.mb.m.types.u32();
            let f = fl.arg_value(&c.args[0])?;
            let k = match fl.cx.checked.program.types.kind(substs[3]) {
                TyKind::ConstU32(k) => *k as usize,
                _ => return None,
            };
            let inner = fl.cx.lower_ty(fl.mb, substs[1], c.span)?;
            let off = ir::layout::field_offsets(&fl.mb.m.types, inner).get(k).copied()?;
            let off = fl.u32c(off);
            let base = fl.value(u, ir::Expr::Extract(f, 1));
            let moved = fl.value(u, ir::Expr::Binary(ir::BinOp::Add, base, off));
            let t = fl.ty(ty?, c.span)?;
            let ptr = fl.value(fl.mb.m.types.field(t, 0)?, ir::Expr::Extract(f, 0));
            Some(fl.value(t, ir::Expr::Construct(t, vec![ptr, moved])))
        }
        // A span's sub-range on the CPU (GPU code makes one where it's assigned: `Fl::span_sub`):
        // the same buffer from its start plus `start`, `count` elements; past its end, a panic.
        Some(Lang::SpanSub) => {
            let u = fl.mb.m.types.u32();
            let b = fl.mb.m.types.bool();
            let v = fl.read(c.args[0].place()?)?;
            let start = fl.arg_value(&c.args[1])?;
            let count = fl.arg_value(&c.args[2])?;
            let held = fl.value(u, ir::Expr::Extract(v, 2));
            let past_start = fl.value(b, ir::Expr::Binary(ir::BinOp::Gt, start, held));
            let left = fl.value(u, ir::Expr::Binary(ir::BinOp::Sub, held, start));
            let past_end = fl.value(b, ir::Expr::Binary(ir::BinOp::Gt, count, left));
            let past = fl.value(b, ir::Expr::Binary(ir::BinOp::Or, past_start, past_end));
            fl.push_block();
            fl.panic_text("sub: the range is past the end of the span");
            let then = fl.pop_block();
            fl.emit(ir::Stmt::If { cond: past, then, else_: Vec::new(), results: Vec::new() });
            let at = fl.value(u, ir::Expr::Extract(v, 1));
            let from = fl.value(u, ir::Expr::Binary(ir::BinOp::Add, at, start));
            let t = fl.ty(ty?, c.span)?;
            let buffer = fl.value(fl.mb.m.types.field(t, 0)?, ir::Expr::Extract(v, 0));
            Some(fl.value(t, ir::Expr::Construct(t, vec![buffer, from, count])))
        }
        Some(Lang::BufferHandleLoad) => {
            if !fl.is_gpu() {
                let at = user_span(fl, c.span);
                fl.cx.err(Diagnostic::new(
                    codes::E0607,
                    at,
                    "a `BufferHandle`'s elements are read in GPU code, and this is CPU code",
                ));
                return None;
            }
            let r = resource_arg(
                fl,
                c,
                0,
                "a `BufferHandle`'s elements are read through the handle the shader received",
            )?;
            let i = fl.arg_value(&c.args[1])?;
            let place =
                ir::Place { root: ir::PlaceRoot::Resource(r), path: vec![ir::Proj::Index(i)] };
            let t = fl.ty(ty?, c.span)?;
            Some(fl.value(t, ir::Expr::Load(place)))
        }
        Some(Lang::BufferHandleLen) => {
            let u = fl.mb.m.types.u32();
            if fl.is_gpu() {
                let r = resource_arg(
                    fl,
                    c,
                    0,
                    "a `BufferHandle`'s length is read through the handle the shader received",
                )?;
                return Some(
                    fl.value(u, ir::Expr::ArrayLength(ir::Place::root(ir::PlaceRoot::Resource(r)))),
                );
            }
            let v = fl.arg_value(&c.args[0])?;
            Some(fl.value(u, ir::Expr::Extract(v, 1)))
        }
        // A span's length: its count on the CPU, its binding's on the GPU (bound to its range).
        Some(Lang::SpanLen) => {
            let u = fl.mb.m.types.u32();
            let p = c.args[0].place()?;
            if fl.is_gpu() {
                // A re-based span's own count; a bound one's, its binding's.
                if let Some((_, _, n)) = fl.sub_of(p) {
                    return Some(fl.load(ir::Place::local(n), u));
                }
                let place = fl.place(p)?;
                return Some(fl.value(u, ir::Expr::ArrayLength(place)));
            }
            let v = fl.read(p)?;
            Some(fl.value(u, ir::Expr::Extract(v, 2)))
        }
        _ => {
            fl.cx.err(Diagnostic::internal(format!("the intrinsic `{name}` has no lowering")));
            None
        }
    }
}

/// GPU code recorded GPU work: the `host` effect, which every GPU context forbids (§8).
pub(super) fn host_effect(fl: &mut Fl, what: &str, span: Span) {
    let ctx = fl.mb.gpu.as_ref().map_or("GPU code", |g| g.what.as_str());
    let d = Diagnostic::new(
        codes::E0600,
        span,
        format!("{what} records GPU work, which {ctx} can't do"),
    )
    .with_note(
        "recording GPU work is the `host` effect; GPU entry points forbid it (language.md §8)",
    );
    fl.cx.err(with_call_chain(fl, d));
}

/// `d`, with a note naming the call chain from the entry point down to the current function
/// (`fill → helper → scratch`) when the current function isn't the entry point itself.
pub(crate) fn with_call_chain(fl: &Fl, d: Diagnostic) -> Diagnostic {
    let mut names = vec![fl.mb.display_name(fl.id)];
    let mut at = fl.id;
    while let Some(&(caller, _)) = fl.mb.callers.get(&at) {
        let name = fl.mb.display_name(caller);
        // An entry point's wrapper has the entry point's name.
        if names.last() != Some(&name) {
            names.push(name);
        }
        at = caller;
        if names.len() > 32 {
            break;
        }
    }
    if names.len() < 2 {
        return d;
    }
    names.reverse();
    d.with_note(called_through(&names))
}

/// `d`, with a note naming the calls from the entry point down to the function of `n`, when
/// that isn't the entry point itself.
fn with_path(mb: &ModuleBuilder, n: &NonUniform, d: Diagnostic) -> Diagnostic {
    if n.path.is_empty() {
        return d;
    }
    let names: Vec<String> = n.path.iter().chain([&n.func]).map(|&f| mb.display_name(f)).collect();
    d.with_note(called_through(&names))
}

/// The note that names a call chain, callers first.
fn called_through(names: &[String]) -> String {
    let chain: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    format!("called through {}", chain.join(" → "))
}

/// The resource GPU code passes as call `c`'s argument `i`: a parameter bound to one, passed
/// on as it was received (E0702 with `msg` otherwise).
fn resource_arg(fl: &mut Fl, c: &mir::Call, i: usize, msg: &str) -> Option<ir::ResourceId> {
    let place = c.args.get(i)?.place()?;
    let pl = fl.place(place)?;
    match (pl.root, pl.path.is_empty()) {
        (ir::PlaceRoot::Resource(r), true) => Some(r),
        _ => {
            fl.cx.err(Diagnostic::new(codes::E0702, c.args[i].span(), msg));
            None
        }
    }
}

/// The subgroup operations, by their lang items in std.
const SUBGROUP_OPS: [(Lang, ir::SubgroupOp); 13] = [
    (Lang::SubgroupAdd, ir::SubgroupOp::Add),
    (Lang::SubgroupExclusiveAdd, ir::SubgroupOp::ExclusiveAdd),
    (Lang::SubgroupInclusiveAdd, ir::SubgroupOp::InclusiveAdd),
    (Lang::SubgroupMin, ir::SubgroupOp::Min),
    (Lang::SubgroupMax, ir::SubgroupOp::Max),
    (Lang::SubgroupAnd, ir::SubgroupOp::And),
    (Lang::SubgroupOr, ir::SubgroupOp::Or),
    (Lang::SubgroupXor, ir::SubgroupOp::Xor),
    (Lang::SubgroupAny, ir::SubgroupOp::Any),
    (Lang::SubgroupAll, ir::SubgroupOp::All),
    (Lang::SubgroupBallot, ir::SubgroupOp::Ballot),
    (Lang::SubgroupBroadcastFirst, ir::SubgroupOp::BroadcastFirst),
    (Lang::SubgroupShuffle, ir::SubgroupOp::Shuffle),
];

/// A subgroup operation (`std::gpu::subgroup_add` and the rest, §18.11): kernels only, of the
/// types WGSL's take (E0607). The module then needs the device's `subgroups`.
fn subgroup_op(
    fl: &mut Fl,
    l: Lang,
    name: &str,
    c: &mir::Call,
    ty: Option<TyId>,
) -> Option<ir::ValueId> {
    use ir::Scalar as T;
    use ir::SubgroupOp as S;
    let at = user_span(fl, c.span);
    let kernel = |s| matches!(s, Entry::Compute(_));
    let ok = stage_only(fl, kernel, None, at, |what| {
        Diagnostic::new(codes::E0607, at, format!("`{name}` is for kernels, and this is {what}"))
            .with_note("a subgroup is a kernel's invocations that run in lockstep (§18.11)")
            .with_help("call it in a `@compute` function, on a device with `features().subgroups`")
    });
    if !ok {
        return None;
    }
    let &(_, op) = SUBGROUP_OPS.iter().find(|&&(k, _)| k == l)?;
    let args = fl.arg_values(&c.args)?;
    let x = *args.first()?;
    // A scalar or a vector: WGSL's take no matrix.
    let elem = match fl.mb.m.types.get(fl.f.value_ty(x)) {
        ir::TypeDef::Scalar(s) | ir::TypeDef::Vector(s, _) => Some(*s),
        _ => None,
    };
    let (takes, want): (&[T], _) = match op {
        S::Any | S::All | S::Ballot => (&[T::Bool], "a `bool`"),
        S::And | S::Or | S::Xor => (&[T::I32, T::U32], "an `i32` or a `u32` (or a vector of them)"),
        _ => (
            &[T::I32, T::U32, T::F32, T::F16],
            "an `i32`, `u32`, `f32` or `f16` (or a vector of them)",
        ),
    };
    if !elem.is_some_and(|s| takes.contains(&s)) {
        let shown = fl.mb.m.types.display(fl.f.value_ty(x));
        let d = Diagnostic::new(codes::E0607, at, format!("`{name}` takes {want}, not `{shown}`"))
            .with_note("WGSL's subgroup operations take these types (the `subgroups` extension)")
            .with_help("convert the value first: `u32(x)` for the bitwise operations, `x != 0` for a `bool`");
        fl.cx.err(with_call_chain(fl, d));
        return None;
    }
    fl.mb.m.subgroups = true;
    let t = fl.cx.lower_ty(fl.mb, ty?, c.span)?;
    Some(fl.value(t, ir::Expr::Subgroup(op, args)))
}

/// Workgroup memory, barriers, atomics and appends (`std::gpu`'s kernel `mut` parameters):
/// GPU code only (E0607).
fn shared_op(fl: &mut Fl, l: Lang, c: &mir::Call, ty: Option<TyId>) -> Option<ir::ValueId> {
    let span = c.span;
    if !fl.is_gpu() {
        let name = fl.cx.checked.program.func(match &c.callee {
            mir::Callee::Fn { func, .. } => *func,
            _ => return None,
        });
        let d = Diagnostic::new(
            codes::E0607,
            user_span(fl, span),
            format!("`{}` is for kernels, and this is CPU code", name.name),
        )
        .with_note("workgroup memory, atomics and appends are a kernel's `mut` parameters");
        fl.cx.err(with_call_chain(fl, d));
        return None;
    }
    let msg = "GPU code can pass a resource on only as the kernel received it";
    let u = fl.mb.m.types.u32();
    match l {
        Lang::LocalIndex | Lang::WorkgroupInvocations => {
            let g = fl.mb.gpu.as_ref()?;
            let [wx, wy, wz] = g.workgroup_size;
            if l == Lang::WorkgroupInvocations {
                return Some(fl.u32c(wx * wy * wz));
            }
            let lid = fl.arg_value(&c.args[0])?;
            let x = fl.value(u, ir::Expr::Extract(lid, 0));
            let y = fl.value(u, ir::Expr::Extract(lid, 1));
            let z = fl.value(u, ir::Expr::Extract(lid, 2));
            let (cx_, cxy) = (fl.u32c(wx), fl.u32c(wx * wy));
            let yx = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, y, cx_));
            let zxy = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, z, cxy));
            let s = fl.value(u, ir::Expr::Binary(ir::BinOp::Add, x, yx));
            Some(fl.value(u, ir::Expr::Binary(ir::BinOp::Add, s, zxy)))
        }
        Lang::WorkgroupBarrier | Lang::AtomicsBarrier => {
            resource_arg(fl, c, 0, msg)?;
            fl.emit(ir::Stmt::Eval(ir::Expr::Barrier));
            None
        }
        Lang::TexelsStore | Lang::Texels3dStore | Lang::TexelsArrayStore | Lang::MipStepStore => {
            let r = resource_arg(fl, c, 0, msg)?;
            // A mip step writes through its second resource, the level it writes.
            let r = if l == Lang::MipStepStore { ir::ResourceId(r.0 + 1) } else { r };
            let mut vals = fl.arg_values(&c.args[1..])?;
            // The texel, written as four of its format's scalar (the channels it lacks, 0).
            if let ir::ResourceKind::StorageTexture { format, .. } =
                fl.mb.m.resources[r.index()].kind
                && let Some(last) = vals.pop()
            {
                vals.push(widen(fl, last, ir::texel_scalar(format)));
            }
            fl.emit(ir::Stmt::Eval(ir::Expr::TextureStore(r, vals)));
            None
        }
        Lang::SharedGet | Lang::SharedSet | Lang::AtomicLoad | Lang::AtomicStore => {
            let r = resource_arg(fl, c, 0, msg)?;
            let i = fl.arg_value(&c.args[1])?;
            let place =
                ir::Place { root: ir::PlaceRoot::Resource(r), path: vec![ir::Proj::Index(i)] };
            match l {
                Lang::SharedGet => {
                    let t = fl.ty(ty?, span)?;
                    Some(fl.value(t, ir::Expr::Load(place)))
                }
                Lang::SharedSet => {
                    let v = fl.arg_value(&c.args[2])?;
                    fl.emit(ir::Stmt::Store(place, v));
                    None
                }
                Lang::AtomicLoad => {
                    let t = fl.ty(ty?, span)?;
                    Some(fl.value(t, ir::Expr::Atomic(ir::AtomicOp::Load, place, Vec::new())))
                }
                _ => {
                    let v = fl.arg_value(&c.args[2])?;
                    let e = ir::Expr::Atomic(ir::AtomicOp::Store, place, vec![v]);
                    fl.emit(ir::Stmt::Eval(e));
                    None
                }
            }
        }
        // A `One<T>`'s value: its buffer's first element (std guards who sets it).
        Lang::OneGet | Lang::OneSet => {
            let r = resource_arg(fl, c, 0, msg)?;
            let zero = fl.u32c(0);
            let place =
                ir::Place { root: ir::PlaceRoot::Resource(r), path: vec![ir::Proj::Index(zero)] };
            if l == Lang::OneGet {
                let t = fl.ty(ty?, span)?;
                return Some(fl.value(t, ir::Expr::Load(place)));
            }
            let v = fl.arg_value(&c.args[1])?;
            fl.emit(ir::Stmt::Store(place, v));
            None
        }
        Lang::AtomicLen => {
            let r = resource_arg(fl, c, 0, msg)?;
            Some(fl.value(u, ir::Expr::ArrayLength(ir::Place::root(ir::PlaceRoot::Resource(r)))))
        }
        Lang::AppendPush => {
            // count[0] += 1; if the old count is below the capacity, the item goes there.
            let r = resource_arg(fl, c, 0, msg)?;
            let count = ir::ResourceId(r.0 + 1);
            let v = fl.arg_value(&c.args[1])?;
            let zero = fl.u32c(0);
            let one = fl.u32c(1);
            let at = ir::Place {
                root: ir::PlaceRoot::Resource(count),
                path: vec![ir::Proj::Index(zero)],
            };
            let old = fl.value(u, ir::Expr::Atomic(ir::AtomicOp::Add, at, vec![one]));
            let cap =
                fl.value(u, ir::Expr::ArrayLength(ir::Place::root(ir::PlaceRoot::Resource(r))));
            let b = fl.mb.m.types.bool();
            let room = fl.value(b, ir::Expr::Binary(ir::BinOp::Lt, old, cap));
            let slot =
                ir::Place { root: ir::PlaceRoot::Resource(r), path: vec![ir::Proj::Index(old)] };
            fl.emit(ir::Stmt::If {
                cond: room,
                then: vec![ir::Stmt::Store(slot, v)],
                else_: Vec::new(),
                results: Vec::new(),
            });
            Some(old)
        }
        _ => {
            let op = match l {
                Lang::AtomicAdd => ir::AtomicOp::Add,
                Lang::AtomicSub => ir::AtomicOp::Sub,
                Lang::AtomicMin => ir::AtomicOp::Min,
                Lang::AtomicMax => ir::AtomicOp::Max,
                Lang::AtomicAnd => ir::AtomicOp::And,
                Lang::AtomicOr => ir::AtomicOp::Or,
                Lang::AtomicXor => ir::AtomicOp::Xor,
                Lang::AtomicExchange => ir::AtomicOp::Exchange,
                _ => ir::AtomicOp::CompareExchange,
            };
            let r = resource_arg(fl, c, 0, msg)?;
            let i = fl.arg_value(&c.args[1])?;
            let vals = fl.arg_values(&c.args[2..])?;
            let place =
                ir::Place { root: ir::PlaceRoot::Resource(r), path: vec![ir::Proj::Index(i)] };
            let t = fl.ty(ty?, span)?;
            Some(fl.value(t, ir::Expr::Atomic(op, place, vals)))
        }
    }
}

/// Where to report an error found at `span` in the function being lowered: there, or, when
/// that's std's code (a texture method's body), at the first call to it from outside std.
fn user_span(fl: &Fl, span: Span) -> Span {
    user_span_in(fl.cx, fl.mb, fl.id, span)
}

/// [`user_span`] for a span in function `id` of `mb`.
fn user_span_in(cx: &Cx, mb: &ModuleBuilder, id: ir::FuncId, span: Span) -> Span {
    let p = &cx.checked.program;
    let in_std = |id: ir::FuncId| {
        let key = mb.instances.iter().find(|(_, v)| **v == id).map(|(k, _)| k);
        key.and_then(InstanceKey::source_fn).is_some_and(|f| p.is_std(p.func(f).module))
    };
    let (mut at, mut span) = (id, span);
    while in_std(at) {
        let Some(&(caller, s)) = mb.callers.get(&at) else { break };
        (at, span) = (caller, s);
    }
    span
}

/// A texture read (`Texture::sample` and the rest), in GPU code. On the CPU a texture's size
/// is its fields; its texels are E0607.
fn texture_read(
    fl: &mut Fl,
    l: Lang,
    substs: &[TyId],
    c: &mir::Call,
    ty: Option<TyId>,
) -> Option<ir::ValueId> {
    use ir::TextureOp as T;
    let span = c.span;
    let u = fl.mb.m.types.u32();
    let op = match l {
        // A colour gather's component is its first generic (`texture_gather::<1, F>`).
        Lang::TextureGather | Lang::ArrayGather => {
            match fl.cx.checked.program.types.kind(substs[0]) {
                TyKind::ConstU32(k) if *k < 4 => T::Gather(*k as u8),
                _ => {
                    fl.cx.err(Diagnostic::internal("a gather's component isn't 0 to 3"));
                    return None;
                }
            }
        }
        Lang::DepthGather | Lang::DepthArrayGather => T::Gather(0),
        Lang::DepthGatherCompare | Lang::DepthArrayGatherCompare => T::GatherCompare,
        Lang::TextureSample | Lang::ArraySample | Lang::CubeSample => T::Sample,
        Lang::TextureSampleLevel
        | Lang::Texture3dSampleLevel
        | Lang::Texture3dHandleSampleLevel
        | Lang::ArraySampleLevel
        | Lang::CubeSampleLevel
        | Lang::MipStepSample => T::SampleLevel,
        Lang::TextureSampleGrad | Lang::ArraySampleGrad => T::SampleGrad,
        Lang::TextureSampleBias => T::SampleBias,
        Lang::TextureSampleCompare | Lang::DepthArrayCompare => T::SampleCompare,
        Lang::TextureSampleCompareLevel | Lang::DepthArrayCompareLevel => T::SampleCompareLevel,
        Lang::TextureLoad
        | Lang::DepthLoad
        | Lang::Texture3dLoad
        | Lang::Texture3dHandleLoad
        | Lang::ArrayLoad
        | Lang::DepthArrayLoad
        | Lang::MipStepLoad => T::Load,
        Lang::TextureWidth | Lang::MipStepWidth => T::Width,
        Lang::TextureDepth => T::Depth,
        Lang::TextureLevels => T::Levels,
        Lang::TextureLayers => T::Layers,
        _ => T::Height,
    };
    if !fl.is_gpu() {
        if op.is_query() {
            // A texture's handle, width and height come first; then a 2D texture's levels, a
            // 3D texture's depth, an array's layers and levels.
            let t = fl.place_src_ty(c.args[0].place()?);
            let lang = fl.cx.checked.program.lang_of_ty(t);
            let field = match (op, lang) {
                (T::Width, _) => 1,
                (T::Height, _) => 2,
                (T::Levels, Some(Lang::Texture))
                | (T::Depth, Some(Lang::Texture3d | Lang::Texture3dHandle)) => 3,
                (T::Layers, Some(Lang::TextureArray | Lang::DepthTextureArray)) => 3,
                (T::Levels, Some(Lang::TextureArray)) => 4,
                // A depth texture, and a 3D one, have one level.
                (T::Levels, _) => return Some(fl.u32c(1)),
                _ => {
                    let what = format!("a texture's {op:?} asked of a `{lang:?}`");
                    fl.cx.err(Diagnostic::internal(what));
                    return None;
                }
            };
            let v = fl.arg_value(&c.args[0])?;
            return Some(fl.value(u, ir::Expr::Extract(v, field)));
        }
        let d = Diagnostic::new(
            codes::E0607,
            user_span(fl, span),
            "a texture's texels are read in GPU code, and this is CPU code",
        )
        .with_help("read it in a shader, or keep the CPU's own copy of what it writes")
        .with_note("CPU code can write a texture and pass it to shaders, but not read it");
        fl.cx.err(with_call_chain(fl, d));
        return None;
    }
    let msg = "GPU code can pass a texture or sampler on only as the shader received it";
    let texture = resource_arg(fl, c, 0, msg)?;
    let sampled = op.is_sampled();
    let sampler = if sampled { Some(resource_arg(fl, c, 1, msg)?) } else { None };
    let mut vals = fl.arg_values(&c.args[1 + usize::from(sampled)..])?;
    // A mip step reads the one level its view holds: its sample and its load name level 0.
    if l == Lang::MipStepSample {
        vals.push(fl.konst(ir::Const::F32(0.0)));
    }
    if l == Lang::MipStepLoad {
        vals.push(fl.u32c(0));
    }
    let t = fl.ty(ty?, span)?;
    // A colour texel is read as four of its format's scalar: the format's texel is their first.
    let colour = match fl.mb.m.resources[texture.index()].kind {
        ir::ResourceKind::Texture { depth: false, format, .. } => Some(format),
        _ => None,
    };
    let read = match colour {
        // A gather reads one component of four texels: the result is all four.
        Some(_) if matches!(op, T::Gather(_)) => t,
        Some(f) if !op.is_query() => fl.mb.m.types.vector_of(ir::texel_scalar(f), 4),
        _ => t,
    };
    let v = fl.value(read, ir::Expr::Texture(op, texture, sampler, vals));
    let v = narrow(fl, v, t);
    if op.uses_derivatives() {
        // `sample`, `sample_bias` and `sample_compare` pick a texture's detail from neighbouring
        // pixels, as derivatives do.
        let at = user_span(fl, span);
        fragment_only(fl, Some(v), at, |ctx| {
            Diagnostic::new(
                codes::E0607,
                at,
                format!("sampling picks its detail from neighbouring pixels, so it's in fragment shaders only, and this is {ctx}"),
            )
            .with_help("use `sample_level` or `sample_grad` (or `sample_compare_level`), which any GPU code can call")
        });
    }
    Some(v)
}

/// `v`, a vector of four, as a value of type `t`: its first component, or first components, if
/// `t` has fewer (a format's texel, read as four of its scalar).
fn narrow(fl: &mut Fl, v: ir::ValueId, t: ir::TypeId) -> ir::ValueId {
    if fl.f.value_ty(v) == t {
        return v;
    }
    match *fl.mb.m.types.get(t) {
        ir::TypeDef::Scalar(_) => fl.value(t, ir::Expr::Extract(v, 0)),
        ir::TypeDef::Vector(_, n) => fl.value(t, ir::Expr::Swizzle(v, (0..n).collect())),
        _ => v,
    }
}

/// `v`, a format's texel (a scalar or a vector of `s`), as four of `s`: the components it lacks
/// 0, as a texture's write takes it.
fn widen(fl: &mut Fl, v: ir::ValueId, s: ir::Scalar) -> ir::ValueId {
    let four = fl.mb.m.types.vector_of(s, 4);
    let vt = fl.f.value_ty(v);
    if vt == four {
        return v;
    }
    let st = fl.mb.m.types.scalar(s);
    let zero = fl.value(st, ir::Expr::Const(crate::eval::zero_scalar(s)));
    let mut parts = match *fl.mb.m.types.get(vt) {
        ir::TypeDef::Vector(_, n) => {
            (0..u32::from(n)).map(|k| fl.value(st, ir::Expr::Extract(v, k))).collect()
        }
        _ => vec![v],
    };
    parts.resize(4, zero);
    fl.value(four, ir::Expr::Construct(four, parts))
}

/// E0607 for a derivative outside a fragment shader. In one, where it is (`v`), for E0608.
pub(crate) fn check_derivative(fl: &mut Fl, v: Option<ir::ValueId>, span: Span) {
    fragment_only(fl, v, span, |ctx| {
        Diagnostic::new(
            codes::E0607,
            span,
            format!("derivatives exist only in fragment shaders, and this is {ctx}"),
        )
        .with_note("`dpdx`, `dpdy` and `fwidth` compare neighbouring pixels")
        .with_help("call it in a `@fragment` function, or pass the footprint in as a value (`std::derive::filtered` takes one)")
    });
}

/// An operation for fragment shaders only (one that compares neighbouring pixels, defining `v`,
/// at `span`): in a fragment shader, `v` is noted for E0608; elsewhere, the error `err` makes
/// from what the code is. Whether the code may do it.
fn fragment_only(
    fl: &mut Fl,
    v: Option<ir::ValueId>,
    span: Span,
    err: impl FnOnce(&str) -> Diagnostic,
) -> bool {
    stage_only(fl, |s| s == Entry::Fragment, v, span, err)
}

/// An operation for the stages `allowed` holds only (defining `v`, at `span`): in a fragment
/// shader, `v` is noted for E0608; in a stage it doesn't hold, or CPU code, the error `err`
/// makes from what the code is. Whether the code may do it.
fn stage_only(
    fl: &mut Fl,
    allowed: impl Fn(Entry) -> bool,
    v: Option<ir::ValueId>,
    span: Span,
    err: impl FnOnce(&str) -> Diagnostic,
) -> bool {
    // A `@gpu` function checked on its own has no stage: its callers' decide, and each
    // pipeline that calls it checks it there.
    match fl.mb.gpu.as_ref().map(|g| g.stage) {
        Some(None) => return true,
        Some(Some(stage)) if allowed(stage) => {
            if stage == Entry::Fragment
                && let Some(v) = v
            {
                fl.mb.derivatives.insert((fl.id, v), span);
            }
            return true;
        }
        _ => {}
    }
    let d = err(fl.mb.gpu.as_ref().map_or("CPU code", |g| g.what.as_str()));
    fl.cx.err(with_call_chain(fl, d));
    false
}

/// A kernel's workgroup memory: E0610 for a barrier that its workgroup's invocations may not
/// all reach together, E0609 for a read or write of workgroup memory with no barrier since an
/// access of the other kind (§18.5).
pub(super) fn check_workgroup(
    cx: &mut Cx,
    mb: &ModuleBuilder,
    entry: ir::FuncId,
    inputs: &[ir::BuiltinInput],
) {
    let found = ir::uniformity::collectives_in_non_uniform_flow(&mb.m, entry, inputs);
    for n in found {
        let Some(at) = n.at else { continue };
        let (name, note) = match n.op {
            Collective::Barrier => (
                "barrier",
                "a barrier waits for every invocation of the workgroup, so all of them must reach it together (WGSL's uniformity rule)",
            ),
            Collective::Subgroup(op) => (
                subgroup_name(op),
                "a subgroup operation combines its subgroup's invocations, so all of them must reach it together (WGSL's uniformity rule)",
            ),
            _ => continue,
        };
        let d = Diagnostic::new(
            codes::E0610,
            user_span_in(cx, mb, n.func, at),
            format!("`{name}` is called where the workgroup's invocations may have taken different branches"),
        )
        .with_note(note);
        // Over a domain, the compiler's bounds check is the branch: invocations past the
        // domain's end return first.
        let help = if mb.gpu.as_ref().is_some_and(|g| g.iface.over) {
            "dispatch the kernel by `groups:`, not `over:`: over a domain, invocations past its end return before it; check its `GlobalId` against what it covers after the call"
        } else if matches!(n.op, Collective::Subgroup(_)) {
            "call it outside the branch, or make the branch's condition the same for the whole subgroup (from `WorkgroupId`, uniforms, or a subgroup operation's result such as `subgroup_any`)"
        } else {
            "call it outside the branch, or make the branch's condition the same for the whole workgroup (from `WorkgroupId` or uniforms)"
        };
        cx.err(with_path(mb, &n, d).with_help(help));
    }
    for h in ir::workgroup::hazards(&mb.m, entry) {
        let Some(at) = h.at else { continue };
        let name = mb.m.resources[h.resource.index()].name.clone();
        let (what, other) = if h.write {
            ("written", "another invocation may still be reading it")
        } else {
            ("read", "another invocation may still be writing it")
        };
        cx.err(
            Diagnostic::new(
                codes::E0609,
                user_span_in(cx, mb, h.func, at),
                format!("`{name}` is {what} here, and {other}: there's no barrier since"),
            )
            .with_note("between barriers, workgroup memory is written (each invocation its own chunk) or read, not both (§18.5)")
            .with_help(format!("call `barrier(mut {name})` between the writes and the reads")),
        );
    }
}

/// A subgroup operation's name in std: its lang item's (`subgroup_add`, ...).
fn subgroup_name(op: ir::SubgroupOp) -> &'static str {
    let path = SUBGROUP_OPS.iter().find(|&&(_, o)| o == op).map_or("", |(l, _)| l.path());
    path.rsplit("::").next().unwrap_or(path)
}

/// E0608: the derivatives the fragment shader `entry` reaches in non-uniform control flow,
/// which WGSL rejects (language.md §11).
pub(super) fn check_uniformity(
    cx: &mut Cx,
    mb: &ModuleBuilder,
    entry: ir::FuncId,
    inputs: &[ir::BuiltinInput],
) {
    if mb.derivatives.is_empty() {
        return;
    }
    for n in ir::uniformity::collectives_in_non_uniform_flow(&mb.m, entry, inputs) {
        let at = mb.derivatives.get(&(n.func, n.value)).copied().or(n.at);
        let Some(span) = at else { continue };
        let span = user_span_in(cx, mb, n.func, span);
        // The operations by their names in the language (a barrier as WGSL names it).
        let name = match n.op {
            Collective::Dpdx => "dpdx",
            Collective::Dpdy => "dpdy",
            Collective::Fwidth => "fwidth",
            Collective::Sample => "sample",
            Collective::SampleBias => "sample_bias",
            Collective::SampleCompare => "sample_compare",
            Collective::Barrier => "workgroupBarrier",
            Collective::Subgroup(op) => subgroup_name(op),
        };
        let d = Diagnostic::new(
            codes::E0608,
            span,
            format!(
                "`{name}` is called where neighbouring pixels may have taken different branches"
            ),
        )
        .with_note(
            "a derivative compares a pixel with its neighbours, so WGSL requires all of them to \
             reach it together (language.md §11)",
        );
        cx.err(with_path(mb, &n, d).with_help(
            "compute it before the branch or the early `return`, and use the result after it",
        ));
    }
}

/// The index of `out[id]` for a `Slots` write: the invocation's position in the whole dispatch,
/// row by row.
pub(crate) fn slot_index(fl: &mut Fl, idv: ir::ValueId) -> Option<ir::ValueId> {
    let u = fl.mb.m.types.u32();
    let x = fl.value(u, ir::Expr::Extract(idv, 0));
    let y = fl.value(u, ir::Expr::Extract(idv, 1));
    let z = fl.value(u, ir::Expr::Extract(idv, 2));
    let (nwg, wg) = match fl.mb.gpu.as_ref() {
        Some(g) => (g.num_workgroups, g.workgroup_size),
        None => return Some(x),
    };
    let Some(nwg) = nwg else { return Some(x) };
    let nt = fl.mb.m.resources[nwg.index()].ty;
    let n = fl.load(ir::Place::root(ir::PlaceRoot::Resource(nwg)), nt);
    let nx = fl.value(u, ir::Expr::Extract(n, 0));
    let ny = fl.value(u, ir::Expr::Extract(n, 1));
    let wx = fl.u32c(wg[0]);
    let wy = fl.u32c(wg[1]);
    let w = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, nx, wx));
    let h = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, ny, wy));
    let row = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, y, w));
    let wh = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, w, h));
    let plane = fl.value(u, ir::Expr::Binary(ir::BinOp::Mul, z, wh));
    let a = fl.value(u, ir::Expr::Binary(ir::BinOp::Add, x, row));
    Some(fl.value(u, ir::Expr::Binary(ir::BinOp::Add, a, plane)))
}

/// Lowers `std::gpu::Half2::{encode, decode}` and `std::gpu::Unorm8x4::{encode, decode}` directly
/// to Core WebGPU `pack2x16float` / `unpack2x16float` / `pack4x8unorm` / `unpack4x8unorm` builtins
/// on non-strict GPU modules while preserving exact software IEEE-754 rounding on CPU and `@strict`.
pub(crate) fn try_gpu_encoding_call(
    fl: &mut Fl,
    func: FnId,
    args: &[mir::Arg],
    span: Span,
) -> Option<Option<ir::ValueId>> {
    if !fl.is_gpu() || fl.mb.m.strict {
        return None;
    }
    let program = &fl.cx.checked.program;
    let def = program.func(func);
    let FnOwner::Impl(imp) = def.owner else {
        return None;
    };
    let imp_def = program.impl_(imp);
    if imp_def.trait_ref.is_some()
        || program.module(def.module).path.first().map(String::as_str) != Some("std")
    {
        return None;
    }
    let TyKind::Adt(sid, _) = *program.types.kind(imp_def.self_ty) else {
        return None;
    };
    let sname = program.adt(sid).name.as_str();
    let fname = def.name.as_str();
    let ret_src_ty = def.ret;
    match (sname, fname) {
        ("Half2", "encode") if args.len() == 1 => {
            let Some(v) = fl.arg_value(&args[0]) else { return Some(None) };
            let u = fl.mb.m.types.u32();
            let bits = fl.value(u, ir::Expr::Builtin(ir::Builtin::Pack2x16Float, vec![v]));
            let Some(rt) = fl.ty(ret_src_ty, span) else { return Some(None) };
            Some(Some(fl.value(rt, ir::Expr::Construct(rt, vec![bits]))))
        }
        ("Half2", "decode") if args.len() == 1 => {
            let Some(s) = fl.arg_value(&args[0]) else { return Some(None) };
            let u = fl.mb.m.types.u32();
            let bits = fl.value(u, ir::Expr::Extract(s, 0));
            let v2 = fl.mb.m.types.vector_of(ir::Scalar::F32, 2);
            Some(Some(fl.value(v2, ir::Expr::Builtin(ir::Builtin::Unpack2x16Float, vec![bits]))))
        }
        ("Unorm8x4", "encode") if args.len() == 1 => {
            let Some(v) = fl.arg_value(&args[0]) else { return Some(None) };
            let u = fl.mb.m.types.u32();
            let bits = fl.value(u, ir::Expr::Builtin(ir::Builtin::Pack4x8Unorm, vec![v]));
            let Some(rt) = fl.ty(ret_src_ty, span) else { return Some(None) };
            Some(Some(fl.value(rt, ir::Expr::Construct(rt, vec![bits]))))
        }
        ("Unorm8x4", "decode") if args.len() == 1 => {
            let Some(s) = fl.arg_value(&args[0]) else { return Some(None) };
            let u = fl.mb.m.types.u32();
            let bits = fl.value(u, ir::Expr::Extract(s, 0));
            let v4 = fl.mb.m.types.vector_of(ir::Scalar::F32, 4);
            Some(Some(fl.value(v4, ir::Expr::Builtin(ir::Builtin::Unpack4x8Unorm, vec![bits]))))
        }
        _ => None,
    }
}

fn is_zero_ir_val(fl: &Fl, v: ir::ValueId, depth: u32) -> bool {
    if depth > 6 {
        return false;
    }
    for blk in fl.blocks.iter().rev() {
        for s in blk.stmts.iter().rev() {
            if let ir::Stmt::Let(id, e) = s
                && *id == v
            {
                return match e {
                    ir::Expr::Zero(_) => true,
                    ir::Expr::Const(c) => match *c {
                        ir::Const::Bool(false)
                        | ir::Const::I32(0)
                        | ir::Const::U32(0)
                        | ir::Const::I64(0)
                        | ir::Const::U64(0)
                        | ir::Const::Small(_, 0) => true,
                        ir::Const::F32(f) | ir::Const::F16(f) => f == 0.0 && f.is_sign_positive(),
                        ir::Const::F64(f) => f == 0.0 && f.is_sign_positive(),
                        _ => false,
                    },
                    ir::Expr::Splat(inner, _)
                    | ir::Expr::Convert(inner, _)
                    | ir::Expr::Bitcast(inner, _) => is_zero_ir_val(fl, *inner, depth + 1),
                    ir::Expr::Construct(_, parts) => {
                        parts.iter().all(|&p| is_zero_ir_val(fl, p, depth + 1))
                    }
                    _ => false,
                };
            }
        }
    }
    false
}

/// Lowers `[x; n]` without duplicate temporary array locals:
/// - Any all-zero element (`0.0`, `vec2(0.0)`, `vec4(0.0)`, zero structs) emits `Expr::Zero(t)`.
/// - When `target_var` is `Some(dst)` for a non-zero `n > 64` repeat, fills `dst` in-place
///   instead of allocating a second `"repeat"` local and copying it.
pub(crate) fn lower_array_repeat(
    fl: &mut Fl,
    x: &mir::Operand,
    n: u32,
    ty: TyId,
    target_var: Option<ir::LocalId>,
    span: Span,
) -> Option<ir::ValueId> {
    let Some(t) = fl.ty(ty, span) else {
        let _ = fl.operand(x);
        return None;
    };
    let lit_zero = fl.lifted_index(x).is_none()
        && match &x.kind {
            mir::OperandKind::Const(Lit::Int(0) | Lit::Bool(false)) => true,
            mir::OperandKind::Const(Lit::Float(f, _)) => *f == 0.0 && f.is_sign_positive(),
            _ => false,
        };
    if lit_zero {
        let z = fl.value(t, ir::Expr::Zero(t));
        if let Some(dst) = target_var {
            fl.emit(ir::Stmt::Store(ir::Place::local(dst), z));
            return None;
        }
        return Some(z);
    }
    let v = fl.operand(x)?;
    if is_zero_ir_val(fl, v, 0) {
        let z = fl.value(t, ir::Expr::Zero(t));
        if let Some(dst) = target_var {
            fl.emit(ir::Stmt::Store(ir::Place::local(dst), z));
            return None;
        }
        return Some(z);
    }
    if n <= 64 {
        let c = fl.value(t, ir::Expr::Construct(t, vec![v; n as usize]));
        if let Some(dst) = target_var {
            fl.emit(ir::Stmt::Store(ir::Place::local(dst), c));
            return None;
        }
        return Some(c);
    }
    let l = target_var.unwrap_or_else(|| fl.new_local("repeat", t));
    let z = fl.value(t, ir::Expr::Zero(t));
    fl.emit(ir::Stmt::Store(ir::Place::local(l), z));
    let nv = fl.u32c(n);
    fl.counted_loop(nv, |fl, i| {
        fl.emit(ir::Stmt::Store(ir::Place::local(l).with(ir::Proj::Index(i)), v))
    });
    if target_var.is_some() {
        None
    } else {
        Some(fl.load(ir::Place::local(l), t))
    }
}
