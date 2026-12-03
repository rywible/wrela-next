//! A counting build's tally: each invocation adds
//! up the work it does, as the work count counts it (`crate::work`), and as it returns adds its
//! sum into its pipeline's words of the debug flag's buffer (`crate::fuel::flag`), the low
//! word and the carries out of it, so the host can read how much work each pipeline did in a
//! frame: what a pass costs in a usual frame, not the bound of its every invocation.
//!
//! Beyond work, invocations, subgroup stream, dynamic storage bytes, texture ops, and atomic ops,
//! the tally also instruments per-warp hardware-independent memory coalescing (`lines_64` for
//! 64-byte cache-line GPUs such as Apple M4 / AMD / Intel, and `lines_128` for 128-byte cache-line
//! GPUs such as NVIDIA) and texture spatial coherence (`tex_lines`) via subgroup `Min`/`Max` spans
//! across active lanes. This directly captures AoS vs SoA layout differences and 3D brick-atlas
//! cache thrashing without atomic contention inside loops.

use crate::work::ExprWork;
use crate::*;

/// The flag buffer's words a pipeline's tally takes (`wrela_abi::TALLY_WORDS`).
pub use wrela_abi::TALLY_WORDS;

/// The first of pipeline `code`'s words in the flag buffer (`code` from 1; word 0 is the flag).
pub fn tally_word(code: u32) -> u32 {
    1 + (code - 1) * TALLY_WORDS
}

/// Adds the tally to module `m`, whose flag is at `binding`, for pipeline `code` (from 1).
/// Whether any entry point is tallied (a module of vertex shaders alone isn't).
pub fn add_tally(m: &mut Module, binding: u32, code: u32) -> bool {
    let vertex: std::collections::HashSet<FuncId> = m
        .entry_points
        .iter()
        .filter(|e| matches!(e.stage, Stage::Vertex { .. }))
        .flat_map(|e| visit::reachable(m, e.function, &[]))
        .collect();
    if m.entry_points.iter().all(|e| vertex.contains(&e.function)) {
        return false;
    }
    let u32_ty = m.types.u32();
    let i32_ty = m.types.scalar(Scalar::I32);
    let f32_ty = m.types.f32();
    let bool_ty = m.types.bool();
    let sum = m.add_resource(Resource {
        name: "wrela_tally".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let simd = m.add_resource(Resource {
        name: "wrela_tally_stream".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let mem = m.add_resource(Resource {
        name: "wrela_tally_mem".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let tex = m.add_resource(Resource {
        name: "wrela_tally_tex".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let atom = m.add_resource(Resource {
        name: "wrela_tally_atom".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let l64 = m.add_resource(Resource {
        name: "wrela_tally_l64".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let l128 = m.add_resource(Resource {
        name: "wrela_tally_l128".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let tl = m.add_resource(Resource {
        name: "wrela_tally_tl".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let flag = fuel::flag(m, binding);
    let w = Words {
        sum,
        simd,
        mem,
        tex,
        atom,
        l64,
        l128,
        tl,
        flag,
        code,
        u: u32_ty,
        i: i32_ty,
        f: f32_ty,
        bt: bool_ty,
    };
    // Each statement's own work and dynamic memory/tex/atomic counts, from an unchanged copy.
    let costs: Vec<Vec<StmtCost>> = {
        let snapshot = m.clone();
        let mut ew = ExprWork::new(&snapshot);
        snapshot
            .functions
            .iter()
            .map(|f| {
                let mut out = Vec::new();
                own_costs(&snapshot, &mut ew, f, &f.body, &mut out);
                out
            })
            .collect()
    };
    for (i, cs) in costs.into_iter().enumerate() {
        if vertex.contains(&FuncId(i as u32)) {
            continue;
        }
        let mut f = std::mem::take(&mut m.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        // Cap per-function subgroup coalescing/coherence sites so heavily unrolled shaders
        // (e.g. 1,700+ static tex3d ops) stay small and compile in <1s on NVIDIA/Vulkan while
        // preserving exact unstrided measurement (stride == 1) on normal shaders.
        let total_tex_sites = cs.iter().filter(|c| c.tex_ops > 0).count();
        let total_mem_sites = cs.iter().filter(|c| c.mem_bytes > 0).count();
        let tex_stride = (total_tex_sites / 16).max(1) as u32;
        let mem_stride = (total_mem_sites / 24).max(1) as u32;
        let mut t = Tally {
            types: &m.types,
            resources: &m.resources,
            f: &mut f,
            w,
            costs: cs.into_iter(),
            tex_stride,
            mem_stride,
            tex_seen: 0,
            mem_seen: 0,
        };
        t.block(&mut body);
        f.body = body;
        m.functions[i] = f;
    }
    let entries: Vec<FuncId> = m.entry_points.iter().map(|e| e.function).collect();
    for e in entries {
        if vertex.contains(&e) {
            continue;
        }
        let f = &mut m.functions[e.index()];
        let mut body = std::mem::take(&mut f.body);
        add_on_return(f, &mut body, w);
        if !matches!(body.last(), Some(Stmt::Return(_))) {
            let mut tail = Vec::new();
            add_sum(f, &mut tail, w);
            body.append(&mut tail);
        }
        let mut start = Vec::new();
        let zero = f.let_(&mut start, u32_ty, Expr::Const(Const::U32(0)));
        for r in [sum, simd, mem, tex, atom, l64, l128, tl] {
            start.push(Stmt::Store(Place::root(PlaceRoot::Resource(r)), zero));
        }
        start.append(&mut body);
        f.body = start;
    }
    true
}

#[derive(Clone, Copy, Default)]
struct StmtCost {
    work: u64,
    mem_bytes: u64,
    tex_ops: u64,
    atomic_ops: u64,
}

impl StmtCost {
    fn add_assign(&mut self, o: StmtCost) {
        self.work = self.work.saturating_add(o.work);
        self.mem_bytes = self.mem_bytes.saturating_add(o.mem_bytes);
        self.tex_ops = self.tex_ops.saturating_add(o.tex_ops);
        self.atomic_ops = self.atomic_ops.saturating_add(o.atomic_ops);
    }

    fn is_zero(self) -> bool {
        self.work == 0 && self.mem_bytes == 0 && self.tex_ops == 0 && self.atomic_ops == 0
    }
}

/// Walks a storage `Place`'s projections to return the leaf field/element byte size (so a load of
/// `particles[i].pos` reports 16 bytes rather than the entire 64-byte `Particle` struct).
fn storage_place_bytes(types: &Types, resources: &[Resource], p: &Place) -> u64 {
    let PlaceRoot::Resource(r) = p.root else { return 0 };
    let Some(res) = resources.get(r.index()) else { return 0 };
    if !matches!(res.kind, ResourceKind::StorageRead | ResourceKind::StorageReadWrite) {
        return 0;
    }
    let mut cur = res.ty;
    for proj in &p.path {
        match (proj, types.get(cur)) {
            (Proj::Field(k), TypeDef::Struct { fields, .. }) => {
                if let Some((_, ft)) = fields.get(*k as usize) {
                    cur = *ft;
                }
            }
            (Proj::Index(_), TypeDef::Array(e, _) | TypeDef::RuntimeArray(e)) => {
                cur = *e;
            }
            (Proj::Index(_), TypeDef::Matrix(_, rows)) => {
                return u64::from(*rows) * 4;
            }
            (Proj::Index(_) | Proj::Comp(_), TypeDef::Vector(s, _)) => {
                return u64::from(s.bytes().max(1));
            }
            _ => {}
        }
    }
    u64::from(crate::layout::layout(types, cur).size.max(1))
}

/// The own work and memory/texture/atomic counts of each statement of `b` and the blocks in it,
/// in the order [`Tally::block`] walks them.
fn own_costs(m: &Module, w: &mut ExprWork<'_>, f: &Function, b: &[Stmt], out: &mut Vec<StmtCost>) {
    for s in b {
        let c = match s {
            Stmt::Let(_, e) | Stmt::Eval(e) => match e {
                Expr::Call(..) => StmtCost::default(),
                Expr::Load(p) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: storage_place_bytes(&m.types, &m.resources, p),
                    tex_ops: 0,
                    atomic_ops: 0,
                },
                Expr::Texture(op, ..) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: 0,
                    tex_ops: u64::from(!op.is_query()),
                    atomic_ops: 0,
                },
                Expr::TextureStore(..) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: 0,
                    tex_ops: 1,
                    atomic_ops: 0,
                },
                Expr::Atomic(_, p, _) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: storage_place_bytes(&m.types, &m.resources, p),
                    tex_ops: 0,
                    atomic_ops: 1,
                },
                _ => StmtCost { work: w.of(f, e).unwrap_or(0), ..StmtCost::default() },
            },
            Stmt::Store(p, _) => StmtCost {
                work: store_cost(m, p),
                mem_bytes: storage_place_bytes(&m.types, &m.resources, p),
                tex_ops: 0,
                atomic_ops: 0,
            },
            Stmt::If { .. } => StmtCost { work: work::OP, ..StmtCost::default() },
            _ => StmtCost::default(),
        };
        out.push(c);
        match s {
            Stmt::If { then, else_, .. } => {
                own_costs(m, w, f, then, out);
                own_costs(m, w, f, else_, out);
            }
            Stmt::Loop { body, continuing } => {
                own_costs(m, w, f, body, out);
                own_costs(m, w, f, continuing, out);
            }
            _ => {}
        }
    }
}

/// A store's own cost, as the work count counts it: its index, and a write of storage or
/// workgroup memory.
fn store_cost(m: &Module, p: &Place) -> u64 {
    let index = if p.has_index() { work::OP } else { 0 };
    index
        + match &p.root {
            PlaceRoot::Resource(r) => match m.resources[r.index()].kind {
                ResourceKind::StorageReadWrite => work::MEMORY,
                ResourceKind::Workgroup => work::SHARED,
                _ => 0,
            },
            PlaceRoot::Ptr(_) | PlaceRoot::Param(_) => work::MEMORY,
            _ => 0,
        }
}

/// What the tally writes to: per-invocation accumulators, flag buffer, pipeline code, and types.
#[derive(Clone, Copy)]
struct Words {
    sum: ResourceId,
    simd: ResourceId,
    mem: ResourceId,
    tex: ResourceId,
    atom: ResourceId,
    l64: ResourceId,
    l128: ResourceId,
    tl: ResourceId,
    flag: ResourceId,
    code: u32,
    u: TypeId,
    i: TypeId,
    f: TypeId,
    bt: TypeId,
}

/// Writes the runs' additions and per-warp coalescing instrumentation into one function's body.
struct Tally<'a> {
    types: &'a Types,
    resources: &'a [Resource],
    f: &'a mut Function,
    w: Words,
    costs: std::vec::IntoIter<StmtCost>,
    tex_stride: u32,
    mem_stride: u32,
    tex_seen: u32,
    mem_seen: u32,
}

impl Tally<'_> {
    /// Emits dynamic byte offset (`u32`) for a storage-buffer `Place`, returning `None` if `p` is
    /// not a non-flag storage resource.
    fn storage_byte_addr(&mut self, b: &mut Block, p: &Place) -> Option<ValueId> {
        let PlaceRoot::Resource(r) = p.root else { return None };
        if r == self.w.flag {
            return None;
        }
        let res = self.resources.get(r.index())?;
        if !matches!(res.kind, ResourceKind::StorageRead | ResourceKind::StorageReadWrite) {
            return None;
        }
        let u = self.w.u;
        let mut cur = res.ty;
        let mut const_off: u32 = 0;
        let mut dyn_addr: Option<ValueId> = None;

        for proj in &p.path {
            match (proj, self.types.get(cur)) {
                (Proj::Field(k), TypeDef::Struct { fields, .. }) => {
                    let offsets = self.types.field_offsets(cur);
                    if let Some(&off) = offsets.get(*k as usize) {
                        const_off = const_off.wrapping_add(off);
                    }
                    if let Some((_, ft)) = fields.get(*k as usize) {
                        cur = *ft;
                    }
                }
                (Proj::Index(idx), TypeDef::Array(e, _) | TypeDef::RuntimeArray(e)) => {
                    let stride = crate::layout::layout(self.types, *e).stride();
                    let idx_u = self.as_u32(b, *idx);
                    let stride_v = self.f.let_(b, u, Expr::Const(Const::U32(stride)));
                    let term = self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, idx_u, stride_v));
                    dyn_addr = Some(match dyn_addr {
                        None => term,
                        Some(prev) => {
                            self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, prev, term))
                        }
                    });
                    cur = *e;
                }
                (Proj::Index(idx), TypeDef::Matrix(_, rows)) => {
                    // std430 / WGSL matrix columns are `vec<rows, f32>`, so `rows == 3` has stride 16.
                    let stride = if *rows == 3 { 16 } else { u32::from(*rows) * 4 };
                    let idx_u = self.as_u32(b, *idx);
                    let stride_v = self.f.let_(b, u, Expr::Const(Const::U32(stride)));
                    let term = self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, idx_u, stride_v));
                    dyn_addr = Some(match dyn_addr {
                        None => term,
                        Some(prev) => {
                            self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, prev, term))
                        }
                    });
                    break;
                }
                (Proj::Index(idx), TypeDef::Vector(s, _)) => {
                    let stride = s.bytes().max(1);
                    let idx_u = self.as_u32(b, *idx);
                    let stride_v = self.f.let_(b, u, Expr::Const(Const::U32(stride)));
                    let term = self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, idx_u, stride_v));
                    dyn_addr = Some(match dyn_addr {
                        None => term,
                        Some(prev) => {
                            self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, prev, term))
                        }
                    });
                    break;
                }
                (Proj::Comp(c), TypeDef::Vector(s, _)) => {
                    const_off = const_off.wrapping_add(u32::from(*c) * s.bytes().max(1));
                    break;
                }
                _ => {}
            }
        }
        Some(match dyn_addr {
            None => self.f.let_(b, u, Expr::Const(Const::U32(const_off))),
            Some(a) if const_off == 0 => a,
            Some(a) => {
                let c = self.f.let_(b, u, Expr::Const(Const::U32(const_off)));
                self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, a, c))
            }
        })
    }

    fn as_u32(&mut self, b: &mut Block, v: ValueId) -> ValueId {
        let ty = self.f.values[v.index()];
        if ty == self.w.u {
            v
        } else {
            self.f.let_(b, self.w.u, Expr::Convert(v, Scalar::U32))
        }
    }

    /// Estimates active-subgroup 64 B and 128 B cache-line coalescing for a storage access via an
    /// alignment- and access-size-aware subgroup address span:
    /// `lines = min(active * per_lane_lines, ((hi_end >> shift) - (lo >> shift)) + 1)`.
    /// This is a fast subgroup span estimator (not an exact set-cardinality count on sparse
    /// non-contiguous gathers, where it upper-bounds up to `active * per_lane_lines`).
    fn record_storage_coalescing(&mut self, b: &mut Block, p: &Place) {
        let Some(addr) = self.storage_byte_addr(b, p) else { return };
        let idx = self.mem_seen;
        self.mem_seen = self.mem_seen.wrapping_add(1);
        if idx % self.mem_stride != 0 {
            return;
        }
        let leaf_bytes = storage_place_bytes(self.types, self.resources, p).clamp(1, u64::from(u32::MAX)) as u32;
        let Words { l64, l128, u, bt, .. } = self.w;
        let end = if leaf_bytes > 1 {
            let tail = self.f.let_(b, u, Expr::Const(Const::U32(leaf_bytes - 1)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, addr, tail))
        } else {
            addr
        };
        let lo = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Min, vec![addr]));
        let hi = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Max, vec![end]));
        let one = self.f.let_(b, u, Expr::Const(Const::U32(1)));
        let active = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Add, vec![one]));
        let before = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::ExclusiveAdd, vec![one]));
        let zero = self.f.let_(b, u, Expr::Const(Const::U32(0)));
        let first = self.f.let_(b, bt, Expr::Binary(BinOp::Eq, before, zero));

        // Branchless accumulation into private counters (zero extra CFG blocks per memory op,
        // avoiding quadratic SPIR-V -> PTX CFG-optimizer blowup on large shaders).
        // 64-byte cache lines touched: min(active * per_lane_64, (hi >> 6) - (lo >> 6) + 1)
        let s6 = self.f.let_(b, u, Expr::Const(Const::U32(6)));
        let lo64 = self.f.let_(b, u, Expr::Binary(BinOp::Shr, lo, s6));
        let hi64 = self.f.let_(b, u, Expr::Binary(BinOp::Shr, hi, s6));
        let d64 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingSub, hi64, lo64));
        let n64 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, d64, one));
        let per64 = leaf_bytes.div_ceil(64).max(1);
        let cap64 = if per64 > 1 {
            let k = self.f.let_(b, u, Expr::Const(Const::U32(per64)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, active, k))
        } else {
            active
        };
        let lt64 = self.f.let_(b, bt, Expr::Binary(BinOp::Lt, n64, cap64));
        let c64 = self.f.let_(b, u, Expr::Select { cond: lt64, if_true: n64, if_false: cap64 });
        let s64 = if self.mem_stride > 1 {
            let st = self.f.let_(b, u, Expr::Const(Const::U32(self.mem_stride)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, c64, st))
        } else {
            c64
        };
        let inc64 = self.f.let_(b, u, Expr::Select { cond: first, if_true: s64, if_false: zero });
        let at64 = Place::root(PlaceRoot::Resource(l64));
        let had64 = self.f.let_(b, u, Expr::Load(at64.clone()));
        let more64 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, had64, inc64));
        b.push(Stmt::Store(at64, more64));

        // 128-byte cache lines touched: min(active * per_lane_128, (hi >> 7) - (lo >> 7) + 1)
        let s7 = self.f.let_(b, u, Expr::Const(Const::U32(7)));
        let lo128 = self.f.let_(b, u, Expr::Binary(BinOp::Shr, lo, s7));
        let hi128 = self.f.let_(b, u, Expr::Binary(BinOp::Shr, hi, s7));
        let d128 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingSub, hi128, lo128));
        let n128 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, d128, one));
        let per128 = leaf_bytes.div_ceil(128).max(1);
        let cap128 = if per128 > 1 {
            let k = self.f.let_(b, u, Expr::Const(Const::U32(per128)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, active, k))
        } else {
            active
        };
        let lt128 = self.f.let_(b, bt, Expr::Binary(BinOp::Lt, n128, cap128));
        let c128 = self.f.let_(b, u, Expr::Select { cond: lt128, if_true: n128, if_false: cap128 });
        let s128 = if self.mem_stride > 1 {
            let st = self.f.let_(b, u, Expr::Const(Const::U32(self.mem_stride)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, c128, st))
        } else {
            c128
        };
        let inc128 = self.f.let_(b, u, Expr::Select { cond: first, if_true: s128, if_false: zero });
        let at128 = Place::root(PlaceRoot::Resource(l128));
        let had128 = self.f.let_(b, u, Expr::Load(at128.clone()));
        let more128 = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, had128, inc128));
        b.push(Stmt::Store(at128, more128));
    }

    /// Converts a coordinate scalar (`f32`, `i32`, or `u32`) into a monotonic `u32` key for
    /// wrap-free `Subgroup::Min` / `Subgroup::Max` spatial span measurement.
    fn coord_axis_key(&mut self, b: &mut Block, v: ValueId, scalar: Scalar) -> ValueId {
        let Words { u, i, f, .. } = self.w;
        match scalar {
            Scalar::U32 => v,
            Scalar::I32 => {
                let raw = self.f.let_(b, u, Expr::Bitcast(v, Scalar::U32));
                let bias = self.f.let_(b, u, Expr::Const(Const::U32(0x8000_0000)));
                self.f.let_(b, u, Expr::Binary(BinOp::BitXor, raw, bias))
            }
            Scalar::F32 | Scalar::F16 => {
                let vf = if scalar == Scalar::F32 {
                    v
                } else {
                    self.f.let_(b, f, Expr::Convert(v, Scalar::F32))
                };
                let scale = self.f.let_(b, f, Expr::Const(Const::F32(256.0)));
                let scaled = self.f.let_(b, f, Expr::Binary(BinOp::Mul, vf, scale));
                let as_i = self.f.let_(b, i, Expr::Convert(scaled, Scalar::I32));
                let raw = self.f.let_(b, u, Expr::Bitcast(as_i, Scalar::U32));
                let bias = self.f.let_(b, u, Expr::Const(Const::U32(0x8000_0000)));
                self.f.let_(b, u, Expr::Binary(BinOp::BitXor, raw, bias))
            }
            _ => self.as_u32(b, v),
        }
    }

    /// Measures active-subgroup spatial coordinate span for a 2D/3D texture op (`tex_lines`).
    fn record_texture_coherence(&mut self, b: &mut Block, args: &[ValueId], is_store: bool) {
        let Some(&arg0) = args.first() else { return };
        let idx = self.tex_seen;
        self.tex_seen = self.tex_seen.wrapping_add(1);
        if idx % self.tex_stride != 0 {
            return;
        }
        let Words { tl, u, bt, .. } = self.w;
        let ty0 = self.f.values[arg0.index()];
        let mut axes: Vec<(ValueId, Scalar)> = Vec::new();
        match self.types.get(ty0) {
            TypeDef::Vector(s, n) => {
                let comp_ty = self.types.lookup(&TypeDef::Scalar(*s));
                if let Some(cty) = comp_ty {
                    for c in 0..(*n).min(3) {
                        let cv = self.f.let_(b, cty, Expr::Extract(arg0, u32::from(c)));
                        axes.push((cv, *s));
                    }
                }
            }
            TypeDef::Scalar(s) => {
                axes.push((arg0, *s));
                if is_store && let Some(&arg1) = args.get(1) {
                    let ty1 = self.f.values[arg1.index()];
                    if let TypeDef::Scalar(s1) = self.types.get(ty1) {
                        axes.push((arg1, *s1));
                    }
                }
            }
            _ => {}
        }
        if axes.is_empty() {
            return;
        }
        let mut total_span: Option<ValueId> = None;
        for (val, sc) in axes {
            let key = self.coord_axis_key(b, val, sc);
            let lo = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Min, vec![key]));
            let hi = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Max, vec![key]));
            let d = self.f.let_(b, u, Expr::Binary(BinOp::WrappingSub, hi, lo));
            total_span = Some(match total_span {
                None => d,
                Some(prev) => self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, prev, d)),
            });
        }
        let Some(tspan) = total_span else { return };
        let one = self.f.let_(b, u, Expr::Const(Const::U32(1)));
        let active = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::Add, vec![one]));
        let before = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::ExclusiveAdd, vec![one]));
        let zero = self.f.let_(b, u, Expr::Const(Const::U32(0)));
        let first = self.f.let_(b, bt, Expr::Binary(BinOp::Eq, before, zero));

        let s2 = self.f.let_(b, u, Expr::Const(Const::U32(2)));
        let qt = self.f.let_(b, u, Expr::Binary(BinOp::Shr, tspan, s2));
        let nt = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, qt, one));
        let ltt = self.f.let_(b, bt, Expr::Binary(BinOp::Lt, nt, active));
        let ct = self.f.let_(b, u, Expr::Select { cond: ltt, if_true: nt, if_false: active });
        let st_ct = if self.tex_stride > 1 {
            let st = self.f.let_(b, u, Expr::Const(Const::U32(self.tex_stride)));
            self.f.let_(b, u, Expr::Binary(BinOp::WrappingMul, ct, st))
        } else {
            ct
        };
        let inct = self.f.let_(b, u, Expr::Select { cond: first, if_true: st_ct, if_false: zero });
        let att = Place::root(PlaceRoot::Resource(tl));
        let hadt = self.f.let_(b, u, Expr::Load(att.clone()));
        let moret = self.f.let_(b, u, Expr::Binary(BinOp::WrappingAdd, hadt, inct));
        b.push(Stmt::Store(att, moret));
    }

    /// `b` with each straight run's work added where the run ends, plus per-warp coalescing and
    /// texture spatial coherence instrumentation on memory/texture operations.
    fn block(&mut self, b: &mut Block) {
        let old = std::mem::take(b);
        let mut run = StmtCost::default();
        for mut s in old {
            let own = self.costs.next().unwrap_or_default();
            match &mut s {
                Stmt::If { then, else_, .. } => {
                    run.add_assign(own);
                    self.flush(b, &mut run);
                    self.block(then);
                    self.block(else_);
                }
                Stmt::Loop { body, continuing } => {
                    self.flush(b, &mut run);
                    self.block(body);
                    self.block(continuing);
                }
                Stmt::Break | Stmt::Continue | Stmt::Return(_) | Stmt::Trap => {
                    self.flush(b, &mut run);
                }
                // The invocation's sum and count, before it's a helper whose writes are dropped.
                Stmt::Eval(Expr::Discard) => {
                    self.flush(b, &mut run);
                    add_sum(self.f, b, self.w);
                }
                Stmt::Let(_, e) | Stmt::Eval(e) => {
                    match e {
                        Expr::Load(p) | Expr::Atomic(_, p, _) => {
                            let p_clone = p.clone();
                            self.record_storage_coalescing(b, &p_clone);
                        }
                        Expr::Texture(op, _, _, args) if !op.is_query() => {
                            let a_clone = args.clone();
                            self.record_texture_coherence(b, &a_clone, false);
                        }
                        Expr::TextureStore(_, args) => {
                            let a_clone = args.clone();
                            self.record_texture_coherence(b, &a_clone, true);
                        }
                        _ => {}
                    }
                    run.add_assign(own);
                }
                Stmt::Store(p, _) => {
                    let p_clone = p.clone();
                    self.record_storage_coalescing(b, &p_clone);
                    run.add_assign(own);
                }
                _ => run.add_assign(own),
            }
            b.push(s);
        }
        self.flush(b, &mut run);
    }

    fn add_private(&mut self, b: &mut Block, res: ResourceId, delta: u64) {
        if delta == 0 {
            return;
        }
        let u = self.w.u;
        let at = Place::root(PlaceRoot::Resource(res));
        let was = self.f.let_(b, u, Expr::Load(at.clone()));
        let add = self.f.let_(b, u, Expr::Const(Const::U32(delta.min(u64::from(u32::MAX)) as u32)));
        let now = self.f.let_(b, u, Expr::Binary(BinOp::Add, was, add));
        b.push(Stmt::Store(at, now));
    }

    /// `sum += run.work` (and `mem`, `tex`, `atom`), and `stream += run.work` in the first
    /// active lane of each subgroup.
    fn flush(&mut self, b: &mut Block, run: &mut StmtCost) {
        if run.is_zero() {
            return;
        }
        let Words { sum, simd, mem, tex, atom, u, bt, .. } = self.w;
        if run.work > 0 {
            let at = Place::root(PlaceRoot::Resource(sum));
            let was = self.f.let_(b, u, Expr::Load(at.clone()));
            let add = self
                .f
                .let_(b, u, Expr::Const(Const::U32(run.work.min(u64::from(u32::MAX)) as u32)));
            let now = self.f.let_(b, u, Expr::Binary(BinOp::Add, was, add));
            b.push(Stmt::Store(at, now));
            let one = self.f.let_(b, u, Expr::Const(Const::U32(1)));
            let before = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::ExclusiveAdd, vec![one]));
            let zero = self.f.let_(b, u, Expr::Const(Const::U32(0)));
            let first = self.f.let_(b, bt, Expr::Binary(BinOp::Eq, before, zero));
            let inc = self.f.let_(b, u, Expr::Select { cond: first, if_true: add, if_false: zero });
            let at = Place::root(PlaceRoot::Resource(simd));
            let had = self.f.let_(b, u, Expr::Load(at.clone()));
            let more = self.f.let_(b, u, Expr::Binary(BinOp::Add, had, inc));
            b.push(Stmt::Store(at, more));
        }
        self.add_private(b, mem, run.mem_bytes);
        self.add_private(b, tex, run.tex_ops);
        self.add_private(b, atom, run.atomic_ops);
        *run = StmtCost::default();
    }
}

/// Before each `return` in `b` (an entry point's), [`add_sum`].
fn add_on_return(f: &mut Function, b: &mut Block, w: Words) {
    let old = std::mem::take(b);
    for mut s in old {
        match &mut s {
            Stmt::If { then, else_, .. } => {
                add_on_return(f, then, w);
                add_on_return(f, else_, w);
            }
            Stmt::Loop { body, .. } => add_on_return(f, body, w),
            Stmt::Return(_) => add_sum(f, b, w),
            _ => {}
        }
        b.push(s);
    }
}

/// `value` into the flag's words `k` and `k + 1` of the pipeline's: atomically to the low, its
/// carry to the high. When `guard_nonzero` is true, skips the atomic add if `value == 0` (saving
/// up to 7 global atomics per invocation on unused or leader-only counters).
fn add_wide(f: &mut Function, out: &mut Block, w: Words, k: u32, value: ValueId, guard_nonzero: bool) {
    let Words { flag, code, u, bt, .. } = w;
    let emit = |f: &mut Function, blk: &mut Block| {
        let lo = f.let_(blk, u, Expr::Const(Const::U32(tally_word(code) + k)));
        let at = Place { root: PlaceRoot::Resource(flag), path: vec![Proj::Index(lo)] };
        let old = f.let_(blk, u, Expr::Atomic(AtomicOp::Add, at, vec![value]));
        let new = f.let_(blk, u, Expr::Binary(BinOp::Add, old, value));
        let wrapped = f.let_(blk, bt, Expr::Binary(BinOp::Lt, new, old));
        let mut then = Vec::new();
        let hi = f.let_(&mut then, u, Expr::Const(Const::U32(tally_word(code) + k + 1)));
        let one = f.let_(&mut then, u, Expr::Const(Const::U32(1)));
        let at_hi = Place { root: PlaceRoot::Resource(flag), path: vec![Proj::Index(hi)] };
        then.push(Stmt::Eval(Expr::Atomic(AtomicOp::Add, at_hi, vec![one])));
        blk.push(Stmt::If { cond: wrapped, then, else_: Vec::new() });
    };
    if guard_nonzero {
        let zero = f.let_(out, u, Expr::Const(Const::U32(0)));
        let nz = f.let_(out, bt, Expr::Binary(BinOp::Ne, value, zero));
        let mut body = Vec::new();
        emit(f, &mut body);
        out.push(Stmt::If { cond: nz, then: body, else_: Vec::new() });
    } else {
        emit(f, out);
    }
}

/// Adds the invocation's 9 dynamic 64-bit counters into its pipeline's 18 words in the flag buffer.
fn add_sum(f: &mut Function, out: &mut Block, w: Words) {
    let s = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.sum))));
    add_wide(f, out, w, 0, s, true);
    let one = f.let_(out, w.u, Expr::Const(Const::U32(1)));
    add_wide(f, out, w, 2, one, false);
    let g = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.simd))));
    add_wide(f, out, w, 4, g, true);
    let mb = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.mem))));
    add_wide(f, out, w, 6, mb, true);
    let tx = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.tex))));
    add_wide(f, out, w, 8, tx, true);
    let at = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.atom))));
    add_wide(f, out, w, 10, at, true);
    let c64 = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.l64))));
    add_wide(f, out, w, 12, c64, true);
    let c128 = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.l128))));
    add_wide(f, out, w, 14, c128, true);
    let tl = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.tl))));
    add_wide(f, out, w, 16, tl, true);
}
