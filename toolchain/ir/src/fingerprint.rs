//! Deterministic, bit-exact content fingerprinting of an [`ir::Module`].
//!
//! Feeds every semantically relevant part of a module — types, resources, functions (including
//! exact float bit patterns, spans and budgets), entry points, constant data, and mode flags —
//! into a byte sink so callers can hash a pre-optimization GPU module directly into SHA-256
//! without intermediate allocations.

use crate::*;

/// Feeds module-level shared environment (mode flags, NaN-check mode, mutable state/data flags,
/// type table, and constant data table) for per-function IR caching.
pub fn feed_module_env(m: &Module, feed: &mut impl FnMut(&[u8])) {
    let mut w = Sink::new(feed);
    w.tag(2);
    w.bool(m.exact);
    w.bool(m.strict);
    w.bool(m.rounded_sqrt);
    w.bool(m.subgroups);
    w.bool(m.nan_message.is_some());
    match m.state {
        Some(d) => {
            w.tag(1);
            w.u32(d.0);
        }
        None => w.tag(0),
    }
    let mut writable: Vec<u32> = m.writable.iter().map(|d| d.0).collect();
    writable.sort_unstable();
    w.len(writable.len());
    for d in writable {
        w.u32(d);
    }
    w.len(m.types.len());
    for (_, d) in m.types.iter() {
        feed_type_def(&mut w, d);
    }
    w.len(m.data.len());
    for d in &m.data {
        w.str(&d.name);
        w.u32(d.ty.0);
        feed_const_value(&mut w, &d.value);
    }
}

/// Feeds a single [`Function`] into `feed` for per-function Merkle caching.
pub fn feed_function_standalone(f: &Function, feed: &mut impl FnMut(&[u8])) {
    let mut w = Sink::new(feed);
    feed_function(&mut w, f);
}

pub fn feed_module(m: &Module, feed: &mut impl FnMut(&[u8])) {
    let mut w = Sink::new(feed);
    feed_module_into(m, &mut w);
}

fn feed_module_into<F: FnMut(&[u8])>(m: &Module, w: &mut Sink<'_, F>) {
    w.tag(1); // format version
    w.bool(m.exact);
    w.bool(m.strict);
    w.bool(m.rounded_sqrt);
    w.bool(m.subgroups);

    w.len(m.types.len());
    for (_, d) in m.types.iter() {
        feed_type_def(w, d);
    }

    w.len(m.resources.len());
    for r in &m.resources {
        w.str(&r.name);
        w.u32(r.binding);
        feed_resource_kind(w, r.kind);
        w.u32(r.ty.0);
    }

    w.len(m.overrides.len());
    for o in &m.overrides {
        w.u32(o.id);
        w.str(&o.name);
        w.u32(o.ty.0);
        feed_const(w, &o.default);
    }

    w.len(m.entry_points.len());
    for e in &m.entry_points {
        w.str(&e.name);
        feed_stage(w, &e.stage);
        w.u32(e.function.0);
        w.len(e.inputs.len());
        for &inp in &e.inputs {
            feed_builtin_input(w, inp);
        }
    }

    w.len(m.data.len());
    for d in &m.data {
        w.str(&d.name);
        w.u32(d.ty.0);
        feed_const_value(w, &d.value);
    }

    w.len(m.functions.len());
    for f in &m.functions {
        feed_function(w, f);
    }
}

/// Feeds every field of a CPU [`Module`] (exhaustively destructured so any future field added to
/// `Module` cannot be silently skipped) for bit-exact caching of `opt::inline_cpu`.
pub fn feed_cpu_module(m: &Module, feed: &mut impl FnMut(&[u8])) {
    let mut w = Sink::new(feed);
    feed_module_into(m, &mut w);
    let Module {
        types: _,
        functions: _,
        resources: _,
        overrides: _,
        entry_points: _,
        exports,
        data: _,
        depth_message,
        stack_message,
        nan_message,
        nan_where,
        nan_values,
        command_message,
        state,
        writable,
        tasks,
        thread_entries,
        exact: _,
        strict: _,
        rounded_sqrt: _,
        audio,
        tick,
        input,
        payload,
        reload,
        clock,
        trace,
        tool,
        subgroups: _,
        unfolded,
    } = m;
    w.tag(3);
    w.len(exports.len());
    for (name, f) in exports {
        w.str(name);
        w.u32(f.0);
    }
    let feed_opt_msg = |w: &mut Sink<'_, _>, msg: Option<(DataId, u32)>| match msg {
        Some((d, len)) => {
            w.tag(1);
            w.u32(d.0);
            w.u32(len);
        }
        None => w.tag(0),
    };
    feed_opt_msg(&mut w, *depth_message);
    feed_opt_msg(&mut w, *stack_message);
    feed_opt_msg(&mut w, *nan_message);
    feed_opt_msg(&mut w, *command_message);
    w.len(nan_where.len());
    for &(d, len) in nan_where {
        w.u32(d.0);
        w.u32(len);
    }
    w.len(nan_values.len());
    for &(fi, vi, (d, len)) in nan_values {
        w.u32(fi);
        w.u32(vi);
        w.u32(d.0);
        w.u32(len);
    }
    match state {
        Some(d) => {
            w.tag(1);
            w.u32(d.0);
        }
        None => w.tag(0),
    }
    w.len(writable.len());
    for d in writable {
        w.u32(d.0);
    }
    w.len(tasks.len());
    for f in tasks {
        w.u32(f.0);
    }
    w.len(thread_entries.len());
    for (name, f) in thread_entries {
        w.str(name);
        w.u32(f.0);
    }
    w.bool(*audio);
    w.bool(*tick);
    w.bool(*input);
    w.bool(*payload);
    w.bool(*reload);
    w.bool(*clock);
    w.bool(*trace);
    w.bool(*tool);
    w.len(unfolded.len());
    for u in unfolded {
        w.str(&u.function);
        match u.at {
            Some(span) => {
                w.tag(1);
                w.span(span);
            }
            None => w.tag(0),
        }
    }
}

const SINK_BUF: usize = 4096;

struct Sink<'a, F: FnMut(&[u8])> {
    feed: &'a mut F,
    buf: [u8; SINK_BUF],
    len: usize,
}

impl<'a, F: FnMut(&[u8])> Sink<'a, F> {
    fn new(feed: &'a mut F) -> Self {
        Self { feed, buf: [0u8; SINK_BUF], len: 0 }
    }

    #[inline(never)]
    fn flush(&mut self) {
        if self.len > 0 {
            (self.feed)(&self.buf[..self.len]);
            self.len = 0;
        }
    }

    #[inline]
    fn bytes(&mut self, b: &[u8]) {
        if b.len() <= SINK_BUF - self.len {
            self.buf[self.len..self.len + b.len()].copy_from_slice(b);
            self.len += b.len();
            return;
        }
        self.flush();
        if b.len() >= SINK_BUF {
            (self.feed)(b);
        } else {
            self.buf[..b.len()].copy_from_slice(b);
            self.len = b.len();
        }
    }

    #[inline]
    fn tag(&mut self, t: u8) {
        if self.len == SINK_BUF {
            self.flush();
        }
        self.buf[self.len] = t;
        self.len += 1;
    }

    #[inline]
    fn bool(&mut self, b: bool) {
        self.tag(u8::from(b));
    }

    #[inline]
    fn u32(&mut self, x: u32) {
        self.bytes(&x.to_le_bytes());
    }

    #[inline]
    fn i32(&mut self, x: i32) {
        self.bytes(&x.to_le_bytes());
    }

    #[inline]
    fn u64(&mut self, x: u64) {
        self.bytes(&x.to_le_bytes());
    }

    #[inline]
    fn i64(&mut self, x: i64) {
        self.bytes(&x.to_le_bytes());
    }

    #[inline]
    fn len(&mut self, n: usize) {
        self.u32(n as u32);
    }

    #[inline]
    fn str(&mut self, s: &str) {
        self.len(s.len());
        self.bytes(s.as_bytes());
    }

    #[inline]
    fn span(&mut self, s: wrela_diag::Span) {
        self.u32(s.file.0);
        self.u32(s.start);
        self.u32(s.end);
    }
}

impl<F: FnMut(&[u8])> Drop for Sink<'_, F> {
    fn drop(&mut self) {
        self.flush();
    }
}

fn feed_scalar<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, s: Scalar) {
    let t = match s {
        Scalar::Bool => 0,
        Scalar::I8 => 1,
        Scalar::U8 => 2,
        Scalar::I16 => 3,
        Scalar::U16 => 4,
        Scalar::I32 => 5,
        Scalar::U32 => 6,
        Scalar::I64 => 7,
        Scalar::U64 => 8,
        Scalar::F32 => 9,
        Scalar::F64 => 10,
        Scalar::F16 => 11,
    };
    w.tag(t);
}

fn feed_type_def<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, d: &TypeDef) {
    match d {
        TypeDef::Scalar(s) => {
            w.tag(0);
            feed_scalar(w, *s);
        }
        TypeDef::Vector(s, n) => {
            w.tag(1);
            feed_scalar(w, *s);
            w.tag(*n);
        }
        TypeDef::Matrix(c, r) => {
            w.tag(2);
            w.tag(*c);
            w.tag(*r);
        }
        TypeDef::Struct { name, fields } => {
            w.tag(3);
            w.str(name);
            w.len(fields.len());
            for (n, t) in fields {
                w.str(n);
                w.u32(t.0);
            }
        }
        TypeDef::Enum { name, variants, tags } => {
            w.tag(4);
            w.str(name);
            w.len(variants.len());
            for (n, p) in variants {
                w.str(n);
                match p {
                    Some(t) => {
                        w.tag(1);
                        w.u32(t.0);
                    }
                    None => w.tag(0),
                }
            }
            w.len(tags.len());
            for &tag in tags {
                w.u32(tag);
            }
        }
        TypeDef::Array(e, n) => {
            w.tag(5);
            w.u32(e.0);
            w.u32(*n);
        }
        TypeDef::RuntimeArray(e) => {
            w.tag(6);
            w.u32(e.0);
        }
        TypeDef::Run(e) => {
            w.tag(7);
            w.u32(e.0);
        }
        TypeDef::Ptr(e) => {
            w.tag(8);
            w.u32(e.0);
        }
        TypeDef::Atomic(s) => {
            w.tag(9);
            feed_scalar(w, *s);
        }
    }
}

fn feed_tex_dim<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, d: TexDim) {
    let t = match d {
        TexDim::D2 => 0,
        TexDim::D2Array => 1,
        TexDim::Cube => 2,
        TexDim::D3 => 3,
    };
    w.tag(t);
}

fn feed_resource_kind<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, k: ResourceKind) {
    match k {
        ResourceKind::Uniform { storage } => {
            w.tag(0);
            w.bool(storage);
        }
        ResourceKind::StorageRead => w.tag(1),
        ResourceKind::StorageReadWrite => w.tag(2),
        ResourceKind::Private => w.tag(3),
        ResourceKind::Workgroup => w.tag(4),
        ResourceKind::Texture { depth, dim, format } => {
            w.tag(5);
            w.bool(depth);
            feed_tex_dim(w, dim);
            w.u32(format as u32);
        }
        ResourceKind::StorageTexture { dim, format } => {
            w.tag(6);
            feed_tex_dim(w, dim);
            w.u32(format as u32);
        }
        ResourceKind::Sampler { comparison } => {
            w.tag(7);
            w.bool(comparison);
        }
    }
}

fn feed_builtin_input<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, b: BuiltinInput) {
    let t = match b {
        BuiltinInput::GlobalInvocationId => 0,
        BuiltinInput::LocalInvocationId => 1,
        BuiltinInput::WorkgroupId => 2,
        BuiltinInput::NumWorkgroups => 3,
        BuiltinInput::VertexIndex => 4,
        BuiltinInput::InstanceIndex => 5,
        BuiltinInput::PrimitiveIndex => 6,
        BuiltinInput::Position => 7,
        BuiltinInput::SubgroupInvocationId => 8,
        BuiltinInput::SubgroupSize => 9,
    };
    w.tag(t);
}

fn feed_varying<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, v: &Varying) {
    w.len(v.path.len());
    for &p in &v.path {
        w.u32(p);
    }
    w.bool(v.position);
    w.bool(v.flat);
}

fn feed_stage<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, s: &Stage) {
    match s {
        Stage::Compute { workgroup_size } => {
            w.tag(0);
            for &x in workgroup_size {
                w.u32(x);
            }
        }
        Stage::Vertex { varyings } => {
            w.tag(1);
            w.len(varyings.len());
            for v in varyings {
                feed_varying(w, v);
            }
        }
        Stage::Fragment { varyings, outputs, depth } => {
            w.tag(2);
            match varyings {
                Some((ty, vs)) => {
                    w.tag(1);
                    w.u32(ty.0);
                    w.len(vs.len());
                    for v in vs {
                        feed_varying(w, v);
                    }
                }
                None => w.tag(0),
            }
            w.len(outputs.len());
            for o in outputs {
                w.len(o.path.len());
                for &p in &o.path {
                    w.u32(p);
                }
                feed_scalar(w, o.scalar);
                w.tag(o.components);
            }
            match depth {
                Some(path) => {
                    w.tag(1);
                    w.len(path.len());
                    for &p in path {
                        w.u32(p);
                    }
                }
                None => w.tag(0),
            }
        }
    }
}

fn feed_const<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, c: &Const) {
    match c {
        Const::Bool(b) => {
            w.tag(0);
            w.bool(*b);
        }
        Const::I32(x) => {
            w.tag(1);
            w.i32(*x);
        }
        Const::U32(x) => {
            w.tag(2);
            w.u32(*x);
        }
        Const::I64(x) => {
            w.tag(3);
            w.i64(*x);
        }
        Const::U64(x) => {
            w.tag(4);
            w.u64(*x);
        }
        Const::Small(s, x) => {
            w.tag(5);
            feed_scalar(w, *s);
            w.i64(*x);
        }
        Const::F32(x) => {
            w.tag(6);
            w.u32(x.to_bits());
        }
        Const::F64(x) => {
            w.tag(7);
            w.u64(x.to_bits());
        }
        Const::F16(x) => {
            w.tag(8);
            w.u32(x.to_bits());
        }
    }
}

fn feed_const_value<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, v: &ConstValue) {
    match v {
        ConstValue::Scalar(c) => {
            w.tag(0);
            feed_const(w, c);
        }
        ConstValue::Parts(ps) => {
            w.tag(1);
            w.len(ps.len());
            for p in ps {
                feed_const_value(w, p);
            }
        }
        ConstValue::Variant(tag, payload) => {
            w.tag(2);
            w.u32(*tag);
            match payload {
                Some(p) => {
                    w.tag(1);
                    feed_const_value(w, p);
                }
                None => w.tag(0),
            }
        }
        ConstValue::Bytes(bs) => {
            w.tag(3);
            w.len(bs.len());
            w.bytes(bs);
        }
        ConstValue::Addr(d) => {
            w.tag(4);
            w.u32(d.0);
        }
    }
}

fn feed_place<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, p: &Place) {
    match p.root {
        PlaceRoot::Local(l) => {
            w.tag(0);
            w.u32(l.0);
        }
        PlaceRoot::Param(i) => {
            w.tag(1);
            w.u32(i);
        }
        PlaceRoot::Resource(r) => {
            w.tag(2);
            w.u32(r.0);
        }
        PlaceRoot::Ptr(v) => {
            w.tag(3);
            w.u32(v.0);
        }
        PlaceRoot::Data(d) => {
            w.tag(4);
            w.u32(d.0);
        }
    }
    w.len(p.path.len());
    for proj in &p.path {
        match proj {
            Proj::Field(k) => {
                w.tag(0);
                w.u32(*k);
            }
            Proj::Comp(c) => {
                w.tag(1);
                w.tag(*c);
            }
            Proj::Index(v) => {
                w.tag(2);
                w.u32(v.0);
            }
        }
    }
}

fn feed_unop<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, op: UnOp) {
    w.tag(match op {
        UnOp::Neg => 0,
        UnOp::Not => 1,
    });
}

fn feed_binop<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, op: BinOp) {
    w.tag(match op {
        BinOp::Add => 0,
        BinOp::Sub => 1,
        BinOp::Mul => 2,
        BinOp::Div => 3,
        BinOp::Rem => 4,
        BinOp::WrappingAdd => 5,
        BinOp::WrappingSub => 6,
        BinOp::WrappingMul => 7,
        BinOp::Shl => 8,
        BinOp::Shr => 9,
        BinOp::BitAnd => 10,
        BinOp::BitOr => 11,
        BinOp::BitXor => 12,
        BinOp::And => 13,
        BinOp::Or => 14,
        BinOp::Eq => 15,
        BinOp::Ne => 16,
        BinOp::Lt => 17,
        BinOp::Le => 18,
        BinOp::Gt => 19,
        BinOp::Ge => 20,
    });
}

fn feed_builtin<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, b: Builtin) {
    w.tag(match b {
        Builtin::Sqrt => 0,
        Builtin::InverseSqrt => 1,
        Builtin::Sin => 2,
        Builtin::Cos => 3,
        Builtin::Tan => 4,
        Builtin::Asin => 5,
        Builtin::Acos => 6,
        Builtin::Atan => 7,
        Builtin::Atan2 => 8,
        Builtin::Exp => 9,
        Builtin::Exp2 => 10,
        Builtin::Log => 11,
        Builtin::Log2 => 12,
        Builtin::Sinh => 13,
        Builtin::Cosh => 14,
        Builtin::Tanh => 15,
        Builtin::Pow => 16,
        Builtin::Floor => 17,
        Builtin::Ceil => 18,
        Builtin::Round => 19,
        Builtin::Trunc => 20,
        Builtin::Fract => 21,
        Builtin::Abs => 22,
        Builtin::Sign => 23,
        Builtin::Min => 24,
        Builtin::Max => 25,
        Builtin::Clamp => 26,
        Builtin::Saturate => 27,
        Builtin::Mix => 28,
        Builtin::Step => 29,
        Builtin::Smoothstep => 30,
        Builtin::Length => 31,
        Builtin::Distance => 32,
        Builtin::Dot => 33,
        Builtin::Cross => 34,
        Builtin::Normalize => 35,
        Builtin::Dpdx => 36,
        Builtin::Dpdy => 37,
        Builtin::Fwidth => 38,
        Builtin::AllEqual => 39,
        Builtin::CountOnes => 40,
        Builtin::LeadingZeros => 41,
        Builtin::TrailingZeros => 42,
        Builtin::Pack2x16Float => 43,
        Builtin::Unpack2x16Float => 44,
        Builtin::Pack4x8Unorm => 45,
        Builtin::Unpack4x8Unorm => 46,
    });
}

fn feed_texture_op<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, op: TextureOp) {
    match op {
        TextureOp::Sample => w.tag(0),
        TextureOp::SampleLevel => w.tag(1),
        TextureOp::SampleGrad => w.tag(2),
        TextureOp::SampleBias => w.tag(3),
        TextureOp::SampleCompare => w.tag(4),
        TextureOp::SampleCompareLevel => w.tag(5),
        TextureOp::Gather(c) => {
            w.tag(6);
            w.tag(c);
        }
        TextureOp::GatherCompare => w.tag(7),
        TextureOp::Load => w.tag(8),
        TextureOp::Width => w.tag(9),
        TextureOp::Height => w.tag(10),
        TextureOp::Depth => w.tag(11),
        TextureOp::Layers => w.tag(12),
        TextureOp::Levels => w.tag(13),
    }
}

fn feed_atomic_op<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, op: AtomicOp) {
    w.tag(match op {
        AtomicOp::Load => 0,
        AtomicOp::Store => 1,
        AtomicOp::Add => 2,
        AtomicOp::Sub => 3,
        AtomicOp::Min => 4,
        AtomicOp::Max => 5,
        AtomicOp::And => 6,
        AtomicOp::Or => 7,
        AtomicOp::Xor => 8,
        AtomicOp::Exchange => 9,
        AtomicOp::CompareExchange => 10,
    });
}

fn feed_subgroup_op<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, op: SubgroupOp) {
    w.tag(match op {
        SubgroupOp::Add => 0,
        SubgroupOp::ExclusiveAdd => 1,
        SubgroupOp::InclusiveAdd => 2,
        SubgroupOp::Min => 3,
        SubgroupOp::Max => 4,
        SubgroupOp::And => 5,
        SubgroupOp::Or => 6,
        SubgroupOp::Xor => 7,
        SubgroupOp::Any => 8,
        SubgroupOp::All => 9,
        SubgroupOp::Ballot => 10,
        SubgroupOp::BroadcastFirst => 11,
        SubgroupOp::Shuffle => 12,
    });
}

fn feed_expr<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, e: &Expr) {
    match e {
        Expr::Const(c) => {
            w.tag(0);
            feed_const(w, c);
        }
        Expr::Zero(t) => {
            w.tag(1);
            w.u32(t.0);
        }
        Expr::Load(p) => {
            w.tag(2);
            feed_place(w, p);
        }
        Expr::Unary(op, v) => {
            w.tag(3);
            feed_unop(w, *op);
            w.u32(v.0);
        }
        Expr::Binary(op, a, b) => {
            w.tag(4);
            feed_binop(w, *op);
            w.u32(a.0);
            w.u32(b.0);
        }
        Expr::Call(f, args) => {
            w.tag(5);
            w.u32(f.0);
            w.len(args.len());
            for a in args {
                match a {
                    Arg::Value(v) => {
                        w.tag(0);
                        w.u32(v.0);
                    }
                    Arg::Place(p) => {
                        w.tag(1);
                        feed_place(w, p);
                    }
                }
            }
        }
        Expr::Builtin(b, xs) => {
            w.tag(6);
            feed_builtin(w, *b);
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Construct(t, xs) => {
            w.tag(7);
            w.u32(t.0);
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Variant(t, k, p) => {
            w.tag(8);
            w.u32(t.0);
            w.u32(*k);
            match p {
                Some(v) => {
                    w.tag(1);
                    w.u32(v.0);
                }
                None => w.tag(0),
            }
        }
        Expr::Extract(v, k) => {
            w.tag(9);
            w.u32(v.0);
            w.u32(*k);
        }
        Expr::ExtractDyn(v, i) => {
            w.tag(10);
            w.u32(v.0);
            w.u32(i.0);
        }
        Expr::Splat(v, n) => {
            w.tag(11);
            w.u32(v.0);
            w.tag(*n);
        }
        Expr::Swizzle(v, cs) => {
            w.tag(12);
            w.u32(v.0);
            w.len(cs.len());
            w.bytes(cs);
        }
        Expr::Convert(v, s) => {
            w.tag(13);
            w.u32(v.0);
            feed_scalar(w, *s);
        }
        Expr::Bitcast(v, s) => {
            w.tag(14);
            w.u32(v.0);
            feed_scalar(w, *s);
        }
        Expr::Select { cond, if_true, if_false } => {
            w.tag(15);
            w.u32(cond.0);
            w.u32(if_true.0);
            w.u32(if_false.0);
        }
        Expr::Run(p) => {
            w.tag(16);
            feed_place(w, p);
        }
        Expr::Addr(p) => {
            w.tag(17);
            feed_place(w, p);
        }
        Expr::Host(op, xs) => {
            w.tag(18);
            w.str(&format!("{op:?}"));
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Mem(op, xs) => {
            w.tag(19);
            w.str(&format!("{op:?}"));
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::ArrayLength(p) => {
            w.tag(20);
            feed_place(w, p);
        }
        Expr::Texture(op, tex, samp, xs) => {
            w.tag(21);
            feed_texture_op(w, *op);
            w.u32(tex.0);
            match samp {
                Some(s) => {
                    w.tag(1);
                    w.u32(s.0);
                }
                None => w.tag(0),
            }
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::TextureStore(tex, xs) => {
            w.tag(22);
            w.u32(tex.0);
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Atomic(op, p, xs) => {
            w.tag(23);
            feed_atomic_op(w, *op);
            feed_place(w, p);
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Subgroup(op, xs) => {
            w.tag(24);
            feed_subgroup_op(w, *op);
            w.len(xs.len());
            for x in xs {
                w.u32(x.0);
            }
        }
        Expr::Barrier => w.tag(25),
        Expr::Discard => w.tag(26),
        Expr::Override(i) => {
            w.tag(29);
            w.u32(*i);
        }
        Expr::EntryInput(i) => {
            w.tag(27);
            w.u32(*i);
        }
        Expr::Param(i) => {
            w.tag(28);
            w.u32(*i);
        }
    }
}

fn feed_block<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, b: &[Stmt]) {
    w.len(b.len());
    for s in b {
        match s {
            Stmt::Let(v, e) => {
                w.tag(0);
                w.u32(v.0);
                feed_expr(w, e);
            }
            Stmt::Eval(e) => {
                w.tag(1);
                feed_expr(w, e);
            }
            Stmt::Store(p, v) => {
                w.tag(2);
                feed_place(w, p);
                w.u32(v.0);
            }
            Stmt::If { cond, then, else_, results } => {
                w.tag(3);
                w.u32(cond.0);
                w.len(results.len());
                for r in results {
                    w.u32(r.0);
                }
                feed_block(w, then);
                feed_block(w, else_);
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                w.tag(4);
                w.len(iter_args.len());
                for (init, param) in iter_args {
                    w.u32(init.0);
                    w.u32(param.0);
                }
                w.len(results.len());
                for r in results {
                    w.u32(r.0);
                }
                feed_block(w, body);
                feed_block(w, continuing);
            }
            Stmt::Break(vs) => {
                w.tag(5);
                w.len(vs.len());
                for v in vs {
                    w.u32(v.0);
                }
            }
            Stmt::Continue(vs) => {
                w.tag(6);
                w.len(vs.len());
                for v in vs {
                    w.u32(v.0);
                }
            }
            Stmt::Yield(vs) => {
                w.tag(10);
                w.len(vs.len());
                for v in vs {
                    w.u32(v.0);
                }
            }
            Stmt::Return(v) => {
                w.tag(7);
                match v {
                    Some(v) => {
                        w.tag(1);
                        w.u32(v.0);
                    }
                    None => w.tag(0),
                }
            }
            Stmt::Trap => w.tag(8),
            Stmt::At(span) => {
                w.tag(9);
                w.span(*span);
            }
        }
    }
}

fn feed_function<F: FnMut(&[u8])>(w: &mut Sink<'_, F>, f: &Function) {
    w.str(&f.name);
    w.len(f.params.len());
    for p in &f.params {
        w.str(&p.name);
        w.u32(p.ty.0);
        w.bool(p.by_ref);
        w.bool(p.mutable);
    }
    match f.ret {
        Some(t) => {
            w.tag(1);
            w.u32(t.0);
        }
        None => w.tag(0),
    }
    w.bool(f.ret_ref);
    w.len(f.locals.len());
    for l in &f.locals {
        w.str(&l.name);
        w.u32(l.ty.0);
    }
    w.len(f.values.len());
    for v in &f.values {
        w.u32(v.0);
    }
    feed_block(w, &f.body);
    w.bool(f.counted);
    w.bool(f.interval);
    match f.known {
        None => w.tag(0),
        Some(Known::Smin) => w.tag(1),
        Some(Known::Meet) => w.tag(2),
        Some(Known::ValueNoise) => w.tag(3),
        Some(Known::ValueNoiseBox) => w.tag(4),
        Some(Known::LatticeCoord) => w.tag(5),
        Some(Known::Pcg) => w.tag(6),
        Some(Known::Smax) => w.tag(7),
        Some(Known::WaveCos) => w.tag(8),
        Some(Known::WaveSin) => w.tag(9),
    }
    w.bool(f.relaxable);
    match f.budget {
        None => w.tag(0),
        Some(Budget { work, weight, at }) => {
            w.tag(1);
            match work {
                Some(x) => {
                    w.tag(1);
                    w.u64(x);
                }
                None => w.tag(0),
            }
            match weight {
                Some(x) => {
                    w.tag(1);
                    w.u64(x);
                }
                None => w.tag(0),
            }
            w.span(at);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    fn sample_large_module() -> Module {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let v3t = m.types.vector(3);
        let st = m.types.intern(TypeDef::Struct {
            name: "Sample".into(),
            fields: vec![("pos".into(), v3t), ("d".into(), f32t), ("id".into(), u32t)],
        });
        for fi in 0..16u32 {
            let mut f = Function::new(format!("fn_{fi}"), vec![Param::value("p", v3t)], Some(f32t));
            let loc = f.new_local("acc", f32t);
            let st_loc = f.new_local("s", st);
            let mut body = Vec::with_capacity(2048);
            let p = f.let_(&mut body, v3t, Expr::Param(0));
            let x = f.let_(&mut body, f32t, Expr::Extract(p, 0));
            let mut cur = x;
            for i in 0..1000u32 {
                let c = f.let_(&mut body, f32t, Expr::Const(Const::F32((i as f32) * 0.01)));
                let sum = f.let_(&mut body, f32t, Expr::Binary(BinOp::Add, cur, c));
                body.push(Stmt::Store(Place::local(loc), sum));
                cur = f.let_(&mut body, f32t, Expr::Load(Place::local(loc)));
            }
            let z = f.let_(&mut body, st, Expr::Zero(st));
            body.push(Stmt::Store(Place::local(st_loc), z));
            body.push(Stmt::Return(Some(cur)));
            f.body = body;
            m.add_function(f);
        }
        m
    }

    #[test]
    fn buffered_fingerprint_is_bit_exact_and_fast() {
        let m = sample_large_module();
        let mut raw = Vec::new();
        feed_cpu_module(&m, &mut |b| raw.extend_from_slice(b));
        let ref_hash: [u8; 32] = Sha256::digest(&raw).into();

        let mut got = [0u8; 32];
        for _ in 0..4 {
            let mut h = Sha256::new();
            feed_cpu_module(&m, &mut |b| h.update(b));
            got = h.finalize().into();
        }
        assert_eq!(got, ref_hash);
    }
}
