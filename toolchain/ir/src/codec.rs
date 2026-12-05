//! Compact binary codec for GPU [`Module`]s so persistent pipeline caches can restore full
//! optimized IR for IR-level multi-entry WGSL merging (`merge::merge_modules`) and `f16`
//! dual-variant emission without retaining uncompressed IR trees in RAM.

use crate::*;

const MAGIC: &[u8; 4] = b"WIR2";

pub fn encode_gpu_module(m: &Module) -> Vec<u8> {
    let mut o = Vec::with_capacity(4096);
    o.extend_from_slice(MAGIC);
    o.push(
        u8::from(m.exact)
            | (u8::from(m.strict) << 1)
            | (u8::from(m.rounded_sqrt) << 2)
            | (u8::from(m.subgroups) << 3),
    );
    // Types
    let types_len = m.types.iter().count() as u32;
    put_u32(&mut o, types_len);
    for (_, def) in m.types.iter() {
        put_type_def(&mut o, def);
    }
    // Resources
    put_u32(&mut o, m.resources.len() as u32);
    for r in &m.resources {
        put_str(&mut o, &r.name);
        put_u32(&mut o, r.binding);
        put_resource_kind(&mut o, r.kind);
        put_u32(&mut o, r.ty.0);
    }
    // Overrides
    put_u32(&mut o, m.overrides.len() as u32);
    for ov in &m.overrides {
        put_u32(&mut o, ov.id);
        put_str(&mut o, &ov.name);
        put_u32(&mut o, ov.ty.0);
        put_const(&mut o, &ov.default);
    }
    // Data
    put_u32(&mut o, m.data.len() as u32);
    for d in &m.data {
        put_str(&mut o, &d.name);
        put_u32(&mut o, d.ty.0);
        put_const_value(&mut o, &d.value);
    }
    // Functions
    put_u32(&mut o, m.functions.len() as u32);
    for f in &m.functions {
        put_function(&mut o, f);
    }
    // Entry points
    put_u32(&mut o, m.entry_points.len() as u32);
    for e in &m.entry_points {
        put_str(&mut o, &e.name);
        put_stage(&mut o, &e.stage);
        put_u32(&mut o, e.function.0);
        put_u32(&mut o, e.inputs.len() as u32);
        for &inp in &e.inputs {
            o.push(builtin_input_tag(inp));
        }
    }
    o
}

pub fn decode_gpu_module(bytes: &[u8]) -> Option<Module> {
    let rest = bytes.strip_prefix(MAGIC)?;
    let mut r = Reader { b: rest, at: 0 };
    let flags = r.u8()?;
    let mut m = Module {
        exact: (flags & 1) != 0,
        strict: (flags & 2) != 0,
        rounded_sqrt: (flags & 4) != 0,
        subgroups: (flags & 8) != 0,
        ..Module::default()
    };
    let n_types = r.u32()? as usize;
    for _ in 0..n_types {
        let def = r.type_def()?;
        m.types.intern(def);
    }
    let n_res = r.u32()? as usize;
    m.resources.reserve(n_res);
    for _ in 0..n_res {
        m.resources.push(Resource {
            name: r.str()?,
            binding: r.u32()?,
            kind: r.resource_kind()?,
            ty: TypeId(r.u32()?),
        });
    }
    let n_ov = r.u32()? as usize;
    m.overrides.reserve(n_ov);
    for _ in 0..n_ov {
        m.overrides.push(Override {
            id: r.u32()?,
            name: r.str()?,
            ty: TypeId(r.u32()?),
            default: r.const_()?,
        });
    }
    let n_data = r.u32()? as usize;
    m.data.reserve(n_data);
    for _ in 0..n_data {
        m.data.push(Data {
            name: r.str()?,
            ty: TypeId(r.u32()?),
            value: r.const_value()?,
        });
    }
    let n_fn = r.u32()? as usize;
    m.functions.reserve(n_fn);
    for _ in 0..n_fn {
        m.functions.push(r.function()?);
    }
    let n_ep = r.u32()? as usize;
    m.entry_points.reserve(n_ep);
    for _ in 0..n_ep {
        let name = r.str()?;
        let stage = r.stage()?;
        let function = FuncId(r.u32()?);
        let ni = r.u32()? as usize;
        let mut inputs = Vec::with_capacity(ni);
        for _ in 0..ni {
            inputs.push(builtin_input_from(r.u8()?)?);
        }
        m.entry_points.push(EntryPoint { name, stage, function, inputs });
    }
    (r.at == r.b.len()).then_some(m)
}

fn put_u32(o: &mut Vec<u8>, x: u32) {
    o.extend_from_slice(&x.to_le_bytes());
}

fn put_str(o: &mut Vec<u8>, s: &str) {
    put_u32(o, s.len() as u32);
    o.extend_from_slice(s.as_bytes());
}

fn scalar_tag(s: Scalar) -> u8 {
    match s {
        Scalar::Bool => 0,
        Scalar::I8 => 1,
        Scalar::U8 => 2,
        Scalar::I16 => 3,
        Scalar::U16 => 4,
        Scalar::I32 => 5,
        Scalar::U32 => 6,
        Scalar::I64 => 7,
        Scalar::U64 => 8,
        Scalar::F16 => 9,
        Scalar::F32 => 10,
        Scalar::F64 => 11,
    }
}

fn scalar_from(t: u8) -> Option<Scalar> {
    Some(match t {
        0 => Scalar::Bool,
        1 => Scalar::I8,
        2 => Scalar::U8,
        3 => Scalar::I16,
        4 => Scalar::U16,
        5 => Scalar::I32,
        6 => Scalar::U32,
        7 => Scalar::I64,
        8 => Scalar::U64,
        9 => Scalar::F16,
        10 => Scalar::F32,
        11 => Scalar::F64,
        _ => return None,
    })
}

fn put_type_def(o: &mut Vec<u8>, d: &TypeDef) {
    match d {
        TypeDef::Scalar(s) => {
            o.push(0);
            o.push(scalar_tag(*s));
        }
        TypeDef::Vector(s, n) => {
            o.push(1);
            o.push(scalar_tag(*s));
            o.push(*n);
        }
        TypeDef::Matrix(c, r) => {
            o.push(2);
            o.push(*c);
            o.push(*r);
        }
        TypeDef::Array(e, n) => {
            o.push(3);
            put_u32(o, e.0);
            put_u32(o, *n);
        }
        TypeDef::RuntimeArray(e) => {
            o.push(4);
            put_u32(o, e.0);
        }
        TypeDef::Atomic(s) => {
            o.push(5);
            o.push(scalar_tag(*s));
        }
        TypeDef::Struct { name, fields } => {
            o.push(6);
            put_str(o, name);
            put_u32(o, fields.len() as u32);
            for (fnm, ft) in fields {
                put_str(o, fnm);
                put_u32(o, ft.0);
            }
        }
        TypeDef::Enum { name, variants, tags } => {
            o.push(7);
            put_str(o, name);
            put_u32(o, variants.len() as u32);
            for (vn, pt) in variants {
                put_str(o, vn);
                match pt {
                    Some(t) => {
                        o.push(1);
                        put_u32(o, t.0);
                    }
                    None => o.push(0),
                }
            }
            put_u32(o, tags.len() as u32);
            for &tg in tags {
                put_u32(o, tg);
            }
        }
        TypeDef::Run(e) => {
            o.push(8);
            put_u32(o, e.0);
        }
        TypeDef::Ptr(e) => {
            o.push(9);
            put_u32(o, e.0);
        }
    }
}

fn tex_dim_tag(d: TexDim) -> u8 {
    match d {
        TexDim::D2 => 0,
        TexDim::D2Array => 1,
        TexDim::Cube => 2,
        TexDim::D3 => 3,
    }
}

fn tex_dim_from(t: u8) -> Option<TexDim> {
    Some(match t {
        0 => TexDim::D2,
        1 => TexDim::D2Array,
        2 => TexDim::Cube,
        3 => TexDim::D3,
        _ => return None,
    })
}

fn put_resource_kind(o: &mut Vec<u8>, k: ResourceKind) {
    match k {
        ResourceKind::Uniform { storage } => {
            o.push(0);
            o.push(u8::from(storage));
        }
        ResourceKind::StorageRead => o.push(1),
        ResourceKind::StorageReadWrite => o.push(2),
        ResourceKind::Private => o.push(3),
        ResourceKind::Workgroup => o.push(4),
        ResourceKind::Texture { depth, dim, format } => {
            o.push(5);
            o.push(u8::from(depth));
            o.push(tex_dim_tag(dim));
            put_u32(o, format as u32);
        }
        ResourceKind::StorageTexture { dim, format } => {
            o.push(6);
            o.push(tex_dim_tag(dim));
            put_u32(o, format as u32);
        }
        ResourceKind::Sampler { comparison } => {
            o.push(7);
            o.push(u8::from(comparison));
        }
    }
}

fn put_const(o: &mut Vec<u8>, c: &Const) {
    match c {
        Const::Bool(b) => {
            o.push(0);
            o.push(u8::from(*b));
        }
        Const::I32(x) => {
            o.push(1);
            o.extend_from_slice(&x.to_le_bytes());
        }
        Const::U32(x) => {
            o.push(2);
            o.extend_from_slice(&x.to_le_bytes());
        }
        Const::I64(x) => {
            o.push(3);
            o.extend_from_slice(&x.to_le_bytes());
        }
        Const::U64(x) => {
            o.push(4);
            o.extend_from_slice(&x.to_le_bytes());
        }
        Const::Small(s, x) => {
            o.push(5);
            o.push(scalar_tag(*s));
            o.extend_from_slice(&x.to_le_bytes());
        }
        Const::F16(x) => {
            o.push(6);
            o.extend_from_slice(&x.to_bits().to_le_bytes());
        }
        Const::F32(x) => {
            o.push(7);
            o.extend_from_slice(&x.to_bits().to_le_bytes());
        }
        Const::F64(x) => {
            o.push(8);
            o.extend_from_slice(&x.to_bits().to_le_bytes());
        }
    }
}

fn put_const_value(o: &mut Vec<u8>, v: &ConstValue) {
    match v {
        ConstValue::Scalar(c) => {
            o.push(0);
            put_const(o, c);
        }
        ConstValue::Parts(ps) => {
            o.push(1);
            put_u32(o, ps.len() as u32);
            for p in ps {
                put_const_value(o, p);
            }
        }
        ConstValue::Variant(k, p) => {
            o.push(2);
            put_u32(o, *k);
            match p {
                Some(x) => {
                    o.push(1);
                    put_const_value(o, x);
                }
                None => o.push(0),
            }
        }
        ConstValue::Bytes(bs) => {
            o.push(3);
            put_u32(o, bs.len() as u32);
            o.extend_from_slice(bs);
        }
        ConstValue::Addr(d) => {
            o.push(4);
            put_u32(o, d.0);
        }
    }
}

fn put_stage(o: &mut Vec<u8>, s: &Stage) {
    match s {
        Stage::Compute { workgroup_size: [x, y, z] } => {
            o.push(0);
            put_u32(o, *x);
            put_u32(o, *y);
            put_u32(o, *z);
        }
        Stage::Vertex { varyings } => {
            o.push(1);
            put_varyings(o, varyings);
        }
        Stage::Fragment { varyings, outputs, depth } => {
            o.push(2);
            match varyings {
                Some((t, vs)) => {
                    o.push(1);
                    put_u32(o, t.0);
                    put_varyings(o, vs);
                }
                None => o.push(0),
            }
            put_u32(o, outputs.len() as u32);
            for c in outputs {
                put_u32(o, c.path.len() as u32);
                for &p in &c.path {
                    put_u32(o, p);
                }
                o.push(scalar_tag(c.scalar));
                o.push(c.components);
            }
            match depth {
                Some(dp) => {
                    o.push(1);
                    put_u32(o, dp.len() as u32);
                    for &p in dp {
                        put_u32(o, p);
                    }
                }
                None => o.push(0),
            }
        }
    }
}

fn put_varyings(o: &mut Vec<u8>, vs: &[Varying]) {
    put_u32(o, vs.len() as u32);
    for v in vs {
        put_u32(o, v.path.len() as u32);
        for &p in &v.path {
            put_u32(o, p);
        }
        o.push(u8::from(v.position) | (u8::from(v.flat) << 1));
    }
}

fn builtin_input_tag(b: BuiltinInput) -> u8 {
    match b {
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
    }
}

fn builtin_input_from(t: u8) -> Option<BuiltinInput> {
    Some(match t {
        0 => BuiltinInput::GlobalInvocationId,
        1 => BuiltinInput::LocalInvocationId,
        2 => BuiltinInput::WorkgroupId,
        3 => BuiltinInput::NumWorkgroups,
        4 => BuiltinInput::VertexIndex,
        5 => BuiltinInput::InstanceIndex,
        6 => BuiltinInput::PrimitiveIndex,
        7 => BuiltinInput::Position,
        8 => BuiltinInput::SubgroupInvocationId,
        9 => BuiltinInput::SubgroupSize,
        _ => return None,
    })
}

fn put_function(o: &mut Vec<u8>, f: &Function) {
    put_str(o, &f.name);
    put_u32(o, f.params.len() as u32);
    for p in &f.params {
        put_str(o, &p.name);
        put_u32(o, p.ty.0);
        o.push(u8::from(p.by_ref) | (u8::from(p.mutable) << 1));
    }
    match f.ret {
        Some(t) => {
            o.push(1);
            put_u32(o, t.0);
        }
        None => o.push(0),
    }
    o.push(
        u8::from(f.ret_ref)
            | (u8::from(f.counted) << 1)
            | (u8::from(f.interval) << 2)
            | (u8::from(f.relaxable) << 3),
    );
    put_u32(o, f.values.len() as u32);
    for t in &f.values {
        put_u32(o, t.0);
    }
    put_u32(o, f.locals.len() as u32);
    for l in &f.locals {
        put_str(o, &l.name);
        put_u32(o, l.ty.0);
    }
    put_block(o, &f.body);
}

fn put_block(o: &mut Vec<u8>, b: &[Stmt]) {
    let count = b.iter().filter(|s| !matches!(s, Stmt::At(_))).count() as u32;
    put_u32(o, count);
    for s in b {
        match s {
            Stmt::At(_) => {}
            Stmt::Let(v, e) => {
                o.push(0);
                put_u32(o, v.0);
                put_expr(o, e);
            }
            Stmt::Eval(e) => {
                o.push(1);
                put_expr(o, e);
            }
            Stmt::Store(p, v) => {
                o.push(2);
                put_place(o, p);
                put_u32(o, v.0);
            }
            Stmt::If { cond, then, else_, results } => {
                o.push(3);
                put_u32(o, cond.0);
                put_u32(o, results.len() as u32);
                for r in results {
                    put_u32(o, r.0);
                }
                put_block(o, then);
                put_block(o, else_);
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                o.push(4);
                put_u32(o, iter_args.len() as u32);
                for (init, param) in iter_args {
                    put_u32(o, init.0);
                    put_u32(o, param.0);
                }
                put_u32(o, results.len() as u32);
                for r in results {
                    put_u32(o, r.0);
                }
                put_block(o, body);
                put_block(o, continuing);
            }
            Stmt::Break(vs) => {
                o.push(5);
                put_u32(o, vs.len() as u32);
                for v in vs {
                    put_u32(o, v.0);
                }
            }
            Stmt::Continue(vs) => {
                o.push(6);
                put_u32(o, vs.len() as u32);
                for v in vs {
                    put_u32(o, v.0);
                }
            }
            Stmt::Yield(vs) => {
                o.push(9);
                put_u32(o, vs.len() as u32);
                for v in vs {
                    put_u32(o, v.0);
                }
            }
            Stmt::Return(v) => {
                o.push(7);
                match v {
                    Some(v) => {
                        o.push(1);
                        put_u32(o, v.0);
                    }
                    None => o.push(0),
                }
            }
            Stmt::Trap => o.push(8),
        }
    }
}

fn put_place(o: &mut Vec<u8>, p: &Place) {
    match p.root {
        PlaceRoot::Local(l) => {
            o.push(0);
            put_u32(o, l.0);
        }
        PlaceRoot::Param(i) => {
            o.push(1);
            put_u32(o, i);
        }
        PlaceRoot::Resource(r) => {
            o.push(2);
            put_u32(o, r.0);
        }
        PlaceRoot::Data(d) => {
            o.push(3);
            put_u32(o, d.0);
        }
        PlaceRoot::Ptr(v) => {
            o.push(4);
            put_u32(o, v.0);
        }
    }
    put_u32(o, p.path.len() as u32);
    for proj in &p.path {
        match proj {
            Proj::Field(k) => {
                o.push(0);
                put_u32(o, *k);
            }
            Proj::Comp(c) => {
                o.push(1);
                o.push(*c);
            }
            Proj::Index(v) => {
                o.push(2);
                put_u32(o, v.0);
            }
        }
    }
}

fn put_vals(o: &mut Vec<u8>, xs: &[ValueId]) {
    put_u32(o, xs.len() as u32);
    for v in xs {
        put_u32(o, v.0);
    }
}

fn put_expr(o: &mut Vec<u8>, e: &Expr) {
    match e {
        Expr::Const(c) => {
            o.push(0);
            put_const(o, c);
        }
        Expr::Zero(t) => {
            o.push(1);
            put_u32(o, t.0);
        }
        Expr::Load(p) => {
            o.push(2);
            put_place(o, p);
        }
        Expr::Unary(op, x) => {
            o.push(3);
            o.push(match op {
                UnOp::Neg => 0,
                UnOp::Not => 1,
            });
            put_u32(o, x.0);
        }
        Expr::Binary(op, a, b) => {
            o.push(4);
            o.push(binop_tag(*op));
            put_u32(o, a.0);
            put_u32(o, b.0);
        }
        Expr::Builtin(b, xs) => {
            o.push(5);
            o.push(builtin_tag(*b));
            put_vals(o, xs);
        }
        Expr::Call(g, args) => {
            o.push(6);
            put_u32(o, g.0);
            put_u32(o, args.len() as u32);
            for a in args {
                match a {
                    Arg::Value(v) => {
                        o.push(0);
                        put_u32(o, v.0);
                    }
                    Arg::Place(p) => {
                        o.push(1);
                        put_place(o, p);
                    }
                }
            }
        }
        Expr::Construct(t, xs) => {
            o.push(7);
            put_u32(o, t.0);
            put_vals(o, xs);
        }
        Expr::Variant(t, k, p) => {
            o.push(8);
            put_u32(o, t.0);
            put_u32(o, *k);
            match p {
                Some(v) => {
                    o.push(1);
                    put_u32(o, v.0);
                }
                None => o.push(0),
            }
        }
        Expr::Extract(x, i) => {
            o.push(9);
            put_u32(o, x.0);
            put_u32(o, *i);
        }
        Expr::ExtractDyn(x, i) => {
            o.push(10);
            put_u32(o, x.0);
            put_u32(o, i.0);
        }
        Expr::Splat(x, n) => {
            o.push(11);
            put_u32(o, x.0);
            o.push(*n);
        }
        Expr::Swizzle(x, cs) => {
            o.push(12);
            put_u32(o, x.0);
            o.push(cs.len() as u8);
            o.extend_from_slice(cs);
        }
        Expr::Convert(x, s) => {
            o.push(13);
            put_u32(o, x.0);
            o.push(scalar_tag(*s));
        }
        Expr::Bitcast(x, s) => {
            o.push(14);
            put_u32(o, x.0);
            o.push(scalar_tag(*s));
        }
        Expr::Select { cond, if_true, if_false } => {
            o.push(15);
            put_u32(o, cond.0);
            put_u32(o, if_true.0);
            put_u32(o, if_false.0);
        }
        Expr::ArrayLength(p) => {
            o.push(16);
            put_place(o, p);
        }
        Expr::Texture(op, tex, smp, xs) => {
            o.push(17);
            put_tex_op(o, *op);
            put_u32(o, tex.0);
            match smp {
                Some(s) => {
                    o.push(1);
                    put_u32(o, s.0);
                }
                None => o.push(0),
            }
            put_vals(o, xs);
        }
        Expr::TextureStore(tex, xs) => {
            o.push(18);
            put_u32(o, tex.0);
            put_vals(o, xs);
        }
        Expr::Atomic(op, p, xs) => {
            o.push(19);
            o.push(atomic_tag(*op));
            put_place(o, p);
            put_vals(o, xs);
        }
        Expr::Subgroup(op, xs) => {
            o.push(20);
            o.push(subgroup_tag(*op));
            put_vals(o, xs);
        }
        Expr::Barrier => o.push(21),
        Expr::Discard => o.push(22),
        Expr::Override(i) => {
            o.push(23);
            put_u32(o, *i);
        }
        Expr::EntryInput(i) => {
            o.push(24);
            put_u32(o, *i);
        }
        Expr::Param(i) => {
            o.push(25);
            put_u32(o, *i);
        }
        // CPU-only expressions are never present in GPU modules.
        Expr::Run(_) | Expr::Addr(_) | Expr::Host(..) | Expr::Mem(..) => o.push(255),
    }
}

fn binop_tag(op: BinOp) -> u8 {
    match op {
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
    }
}

fn binop_from(t: u8) -> Option<BinOp> {
    Some(match t {
        0 => BinOp::Add,
        1 => BinOp::Sub,
        2 => BinOp::Mul,
        3 => BinOp::Div,
        4 => BinOp::Rem,
        5 => BinOp::WrappingAdd,
        6 => BinOp::WrappingSub,
        7 => BinOp::WrappingMul,
        8 => BinOp::Shl,
        9 => BinOp::Shr,
        10 => BinOp::BitAnd,
        11 => BinOp::BitOr,
        12 => BinOp::BitXor,
        13 => BinOp::And,
        14 => BinOp::Or,
        15 => BinOp::Eq,
        16 => BinOp::Ne,
        17 => BinOp::Lt,
        18 => BinOp::Le,
        19 => BinOp::Gt,
        20 => BinOp::Ge,
        _ => return None,
    })
}

fn builtin_tag(b: Builtin) -> u8 {
    match b {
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
        Builtin::AllEqual => 36,
        Builtin::CountOnes => 37,
        Builtin::LeadingZeros => 38,
        Builtin::TrailingZeros => 39,
        Builtin::Dpdx => 40,
        Builtin::Dpdy => 41,
        Builtin::Fwidth => 42,
        Builtin::Pack2x16Float => 43,
        Builtin::Unpack2x16Float => 44,
        Builtin::Pack4x8Unorm => 45,
        Builtin::Unpack4x8Unorm => 46,
    }
}

fn builtin_from(t: u8) -> Option<Builtin> {
    Some(match t {
        0 => Builtin::Sqrt,
        1 => Builtin::InverseSqrt,
        2 => Builtin::Sin,
        3 => Builtin::Cos,
        4 => Builtin::Tan,
        5 => Builtin::Asin,
        6 => Builtin::Acos,
        7 => Builtin::Atan,
        8 => Builtin::Atan2,
        9 => Builtin::Exp,
        10 => Builtin::Exp2,
        11 => Builtin::Log,
        12 => Builtin::Log2,
        13 => Builtin::Sinh,
        14 => Builtin::Cosh,
        15 => Builtin::Tanh,
        16 => Builtin::Pow,
        17 => Builtin::Floor,
        18 => Builtin::Ceil,
        19 => Builtin::Round,
        20 => Builtin::Trunc,
        21 => Builtin::Fract,
        22 => Builtin::Abs,
        23 => Builtin::Sign,
        24 => Builtin::Min,
        25 => Builtin::Max,
        26 => Builtin::Clamp,
        27 => Builtin::Saturate,
        28 => Builtin::Mix,
        29 => Builtin::Step,
        30 => Builtin::Smoothstep,
        31 => Builtin::Length,
        32 => Builtin::Distance,
        33 => Builtin::Dot,
        34 => Builtin::Cross,
        35 => Builtin::Normalize,
        36 => Builtin::AllEqual,
        37 => Builtin::CountOnes,
        38 => Builtin::LeadingZeros,
        39 => Builtin::TrailingZeros,
        40 => Builtin::Dpdx,
        41 => Builtin::Dpdy,
        42 => Builtin::Fwidth,
        43 => Builtin::Pack2x16Float,
        44 => Builtin::Unpack2x16Float,
        45 => Builtin::Pack4x8Unorm,
        46 => Builtin::Unpack4x8Unorm,
        _ => return None,
    })
}

fn put_tex_op(o: &mut Vec<u8>, op: TextureOp) {
    match op {
        TextureOp::Sample => o.push(0),
        TextureOp::SampleLevel => o.push(1),
        TextureOp::SampleGrad => o.push(2),
        TextureOp::SampleBias => o.push(3),
        TextureOp::SampleCompare => o.push(4),
        TextureOp::SampleCompareLevel => o.push(5),
        TextureOp::Load => o.push(6),
        TextureOp::Gather(c) => {
            o.push(7);
            o.push(c);
        }
        TextureOp::GatherCompare => o.push(8),
        TextureOp::Width => o.push(9),
        TextureOp::Height => o.push(10),
        TextureOp::Depth => o.push(11),
        TextureOp::Layers => o.push(12),
        TextureOp::Levels => o.push(13),
    }
}

fn atomic_tag(op: AtomicOp) -> u8 {
    match op {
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
    }
}

fn atomic_from(t: u8) -> Option<AtomicOp> {
    Some(match t {
        0 => AtomicOp::Load,
        1 => AtomicOp::Store,
        2 => AtomicOp::Add,
        3 => AtomicOp::Sub,
        4 => AtomicOp::Min,
        5 => AtomicOp::Max,
        6 => AtomicOp::And,
        7 => AtomicOp::Or,
        8 => AtomicOp::Xor,
        9 => AtomicOp::Exchange,
        10 => AtomicOp::CompareExchange,
        _ => return None,
    })
}

fn subgroup_tag(op: SubgroupOp) -> u8 {
    match op {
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
    }
}

fn subgroup_from(t: u8) -> Option<SubgroupOp> {
    Some(match t {
        0 => SubgroupOp::Add,
        1 => SubgroupOp::ExclusiveAdd,
        2 => SubgroupOp::InclusiveAdd,
        3 => SubgroupOp::Min,
        4 => SubgroupOp::Max,
        5 => SubgroupOp::And,
        6 => SubgroupOp::Or,
        7 => SubgroupOp::Xor,
        8 => SubgroupOp::Any,
        9 => SubgroupOp::All,
        10 => SubgroupOp::Ballot,
        11 => SubgroupOp::BroadcastFirst,
        12 => SubgroupOp::Shuffle,
        _ => return None,
    })
}

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.b.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn str(&mut self) -> Option<String> {
        let n = self.u32()? as usize;
        std::str::from_utf8(self.take(n)?).ok().map(String::from)
    }
    fn vals(&mut self) -> Option<Vec<ValueId>> {
        let n = self.u32()? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(ValueId(self.u32()?));
        }
        Some(out)
    }
    fn type_def(&mut self) -> Option<TypeDef> {
        Some(match self.u8()? {
            0 => TypeDef::Scalar(scalar_from(self.u8()?)?),
            1 => TypeDef::Vector(scalar_from(self.u8()?)?, self.u8()?),
            2 => TypeDef::Matrix(self.u8()?, self.u8()?),
            3 => TypeDef::Array(TypeId(self.u32()?), self.u32()?),
            4 => TypeDef::RuntimeArray(TypeId(self.u32()?)),
            5 => TypeDef::Atomic(scalar_from(self.u8()?)?),
            6 => {
                let name = self.str()?;
                let nf = self.u32()? as usize;
                let mut fields = Vec::with_capacity(nf);
                for _ in 0..nf {
                    fields.push((self.str()?, TypeId(self.u32()?)));
                }
                TypeDef::Struct { name, fields }
            }
            7 => {
                let name = self.str()?;
                let nv = self.u32()? as usize;
                let mut variants = Vec::with_capacity(nv);
                for _ in 0..nv {
                    let vn = self.str()?;
                    let pt = if self.u8()? != 0 { Some(TypeId(self.u32()?)) } else { None };
                    variants.push((vn, pt));
                }
                let nt = self.u32()? as usize;
                let mut tags = Vec::with_capacity(nt);
                for _ in 0..nt {
                    tags.push(self.u32()?);
                }
                TypeDef::Enum { name, variants, tags }
            }
            8 => TypeDef::Run(TypeId(self.u32()?)),
            9 => TypeDef::Ptr(TypeId(self.u32()?)),
            _ => return None,
        })
    }
    fn resource_kind(&mut self) -> Option<ResourceKind> {
        Some(match self.u8()? {
            0 => ResourceKind::Uniform { storage: self.u8()? != 0 },
            1 => ResourceKind::StorageRead,
            2 => ResourceKind::StorageReadWrite,
            3 => ResourceKind::Private,
            4 => ResourceKind::Workgroup,
            5 => ResourceKind::Texture {
                depth: self.u8()? != 0,
                dim: tex_dim_from(self.u8()?)?,
                format: TextureFormat::from_u32(self.u32()?)?,
            },
            6 => ResourceKind::StorageTexture {
                dim: tex_dim_from(self.u8()?)?,
                format: TextureFormat::from_u32(self.u32()?)?,
            },
            7 => ResourceKind::Sampler { comparison: self.u8()? != 0 },
            _ => return None,
        })
    }
    fn const_(&mut self) -> Option<Const> {
        Some(match self.u8()? {
            0 => Const::Bool(self.u8()? != 0),
            1 => Const::I32(self.u32()? as i32),
            2 => Const::U32(self.u32()?),
            3 => Const::I64(self.u64()? as i64),
            4 => Const::U64(self.u64()?),
            5 => Const::Small(scalar_from(self.u8()?)?, self.u64()? as i64),
            6 => Const::F16(f32::from_bits(self.u32()?)),
            7 => Const::F32(f32::from_bits(self.u32()?)),
            8 => Const::F64(f64::from_bits(self.u64()?)),
            _ => return None,
        })
    }
    fn const_value(&mut self) -> Option<ConstValue> {
        Some(match self.u8()? {
            0 => ConstValue::Scalar(self.const_()?),
            1 => {
                let n = self.u32()? as usize;
                let mut ps = Vec::with_capacity(n);
                for _ in 0..n {
                    ps.push(self.const_value()?);
                }
                ConstValue::Parts(ps)
            }
            2 => {
                let k = self.u32()?;
                let p = if self.u8()? != 0 { Some(Box::new(self.const_value()?)) } else { None };
                ConstValue::Variant(k, p)
            }
            3 => {
                let n = self.u32()? as usize;
                ConstValue::Bytes(self.take(n)?.to_vec())
            }
            4 => ConstValue::Addr(DataId(self.u32()?)),
            _ => return None,
        })
    }
    fn varyings(&mut self) -> Option<Vec<Varying>> {
        let n = self.u32()? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let np = self.u32()? as usize;
            let mut path = Vec::with_capacity(np);
            for _ in 0..np {
                path.push(self.u32()?);
            }
            let fl = self.u8()?;
            out.push(Varying { path, position: (fl & 1) != 0, flat: (fl & 2) != 0 });
        }
        Some(out)
    }
    fn stage(&mut self) -> Option<Stage> {
        Some(match self.u8()? {
            0 => Stage::Compute { workgroup_size: [self.u32()?, self.u32()?, self.u32()?] },
            1 => Stage::Vertex { varyings: self.varyings()? },
            2 => {
                let varyings = if self.u8()? != 0 {
                    Some((TypeId(self.u32()?), self.varyings()?))
                } else {
                    None
                };
                let no = self.u32()? as usize;
                let mut outputs = Vec::with_capacity(no);
                for _ in 0..no {
                    let np = self.u32()? as usize;
                    let mut path = Vec::with_capacity(np);
                    for _ in 0..np {
                        path.push(self.u32()?);
                    }
                    outputs.push(FragmentColour {
                        path,
                        scalar: scalar_from(self.u8()?)?,
                        components: self.u8()?,
                    });
                }
                let depth = if self.u8()? != 0 {
                    let np = self.u32()? as usize;
                    let mut path = Vec::with_capacity(np);
                    for _ in 0..np {
                        path.push(self.u32()?);
                    }
                    Some(path)
                } else {
                    None
                };
                Stage::Fragment { varyings, outputs, depth }
            }
            _ => return None,
        })
    }
    fn function(&mut self) -> Option<Function> {
        let name = self.str()?;
        let np = self.u32()? as usize;
        let mut params = Vec::with_capacity(np);
        for _ in 0..np {
            let pname = self.str()?;
            let ty = TypeId(self.u32()?);
            let fl = self.u8()?;
            params.push(Param { name: pname, ty, by_ref: (fl & 1) != 0, mutable: (fl & 2) != 0 });
        }
        let ret = if self.u8()? != 0 { Some(TypeId(self.u32()?)) } else { None };
        let fl = self.u8()?;
        let nv = self.u32()? as usize;
        let mut values = Vec::with_capacity(nv);
        for _ in 0..nv {
            values.push(TypeId(self.u32()?));
        }
        let nl = self.u32()? as usize;
        let mut locals = Vec::with_capacity(nl);
        for _ in 0..nl {
            locals.push(LocalDecl { name: self.str()?, ty: TypeId(self.u32()?) });
        }
        let body = self.block()?;
        Some(Function {
            name,
            params,
            ret,
            ret_ref: (fl & 1) != 0,
            values,
            locals,
            body,
            counted: (fl & 2) != 0,
            interval: (fl & 4) != 0,
            known: None,
            relaxable: (fl & 8) != 0,
            budget: None,
        })
    }
    fn block(&mut self) -> Option<Block> {
        let n = self.u32()? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(match self.u8()? {
                0 => Stmt::Let(ValueId(self.u32()?), self.expr()?),
                1 => Stmt::Eval(self.expr()?),
                2 => Stmt::Store(self.place()?, ValueId(self.u32()?)),
                3 => {
                    let cond = ValueId(self.u32()?);
                    let rn = self.u32()? as usize;
                    let mut results = Vec::with_capacity(rn);
                    for _ in 0..rn {
                        results.push(ValueId(self.u32()?));
                    }
                    Stmt::If { cond, then: self.block()?, else_: self.block()?, results }
                }
                4 => {
                    let in_n = self.u32()? as usize;
                    let mut iter_args = Vec::with_capacity(in_n);
                    for _ in 0..in_n {
                        iter_args.push((ValueId(self.u32()?), ValueId(self.u32()?)));
                    }
                    let rn = self.u32()? as usize;
                    let mut results = Vec::with_capacity(rn);
                    for _ in 0..rn {
                        results.push(ValueId(self.u32()?));
                    }
                    Stmt::Loop {
                        iter_args,
                        body: self.block()?,
                        continuing: self.block()?,
                        results,
                    }
                }
                5 => {
                    let n = self.u32()? as usize;
                    let mut vs = Vec::with_capacity(n);
                    for _ in 0..n {
                        vs.push(ValueId(self.u32()?));
                    }
                    Stmt::Break(vs)
                }
                6 => {
                    let n = self.u32()? as usize;
                    let mut vs = Vec::with_capacity(n);
                    for _ in 0..n {
                        vs.push(ValueId(self.u32()?));
                    }
                    Stmt::Continue(vs)
                }
                7 => Stmt::Return(if self.u8()? != 0 { Some(ValueId(self.u32()?)) } else { None }),
                8 => Stmt::Trap,
                9 => {
                    let n = self.u32()? as usize;
                    let mut vs = Vec::with_capacity(n);
                    for _ in 0..n {
                        vs.push(ValueId(self.u32()?));
                    }
                    Stmt::Yield(vs)
                }
                _ => return None,
            });
        }
        Some(out)
    }
    fn place(&mut self) -> Option<Place> {
        let root = match self.u8()? {
            0 => PlaceRoot::Local(LocalId(self.u32()?)),
            1 => PlaceRoot::Param(self.u32()?),
            2 => PlaceRoot::Resource(ResourceId(self.u32()?)),
            3 => PlaceRoot::Data(DataId(self.u32()?)),
            4 => PlaceRoot::Ptr(ValueId(self.u32()?)),
            _ => return None,
        };
        let n = self.u32()? as usize;
        let mut path = Vec::with_capacity(n);
        for _ in 0..n {
            path.push(match self.u8()? {
                0 => Proj::Field(self.u32()?),
                1 => Proj::Comp(self.u8()?),
                2 => Proj::Index(ValueId(self.u32()?)),
                _ => return None,
            });
        }
        Some(Place { root, path })
    }
    fn tex_op(&mut self) -> Option<TextureOp> {
        Some(match self.u8()? {
            0 => TextureOp::Sample,
            1 => TextureOp::SampleLevel,
            2 => TextureOp::SampleGrad,
            3 => TextureOp::SampleBias,
            4 => TextureOp::SampleCompare,
            5 => TextureOp::SampleCompareLevel,
            6 => TextureOp::Load,
            7 => TextureOp::Gather(self.u8()?),
            8 => TextureOp::GatherCompare,
            9 => TextureOp::Width,
            10 => TextureOp::Height,
            11 => TextureOp::Depth,
            12 => TextureOp::Layers,
            13 => TextureOp::Levels,
            _ => return None,
        })
    }
    fn expr(&mut self) -> Option<Expr> {
        Some(match self.u8()? {
            0 => Expr::Const(self.const_()?),
            1 => Expr::Zero(TypeId(self.u32()?)),
            2 => Expr::Load(self.place()?),
            3 => Expr::Unary(
                match self.u8()? {
                    0 => UnOp::Neg,
                    1 => UnOp::Not,
                    _ => return None,
                },
                ValueId(self.u32()?),
            ),
            4 => Expr::Binary(binop_from(self.u8()?)?, ValueId(self.u32()?), ValueId(self.u32()?)),
            5 => Expr::Builtin(builtin_from(self.u8()?)?, self.vals()?),
            6 => {
                let g = FuncId(self.u32()?);
                let na = self.u32()? as usize;
                let mut args = Vec::with_capacity(na);
                for _ in 0..na {
                    args.push(match self.u8()? {
                        0 => Arg::Value(ValueId(self.u32()?)),
                        1 => Arg::Place(self.place()?),
                        _ => return None,
                    });
                }
                Expr::Call(g, args)
            }
            7 => Expr::Construct(TypeId(self.u32()?), self.vals()?),
            8 => Expr::Variant(
                TypeId(self.u32()?),
                self.u32()?,
                if self.u8()? != 0 { Some(ValueId(self.u32()?)) } else { None },
            ),
            9 => Expr::Extract(ValueId(self.u32()?), self.u32()?),
            10 => Expr::ExtractDyn(ValueId(self.u32()?), ValueId(self.u32()?)),
            11 => Expr::Splat(ValueId(self.u32()?), self.u8()?),
            12 => {
                let x = ValueId(self.u32()?);
                let n = self.u8()? as usize;
                Expr::Swizzle(x, self.take(n)?.to_vec())
            }
            13 => Expr::Convert(ValueId(self.u32()?), scalar_from(self.u8()?)?),
            14 => Expr::Bitcast(ValueId(self.u32()?), scalar_from(self.u8()?)?),
            15 => Expr::Select {
                cond: ValueId(self.u32()?),
                if_true: ValueId(self.u32()?),
                if_false: ValueId(self.u32()?),
            },
            16 => Expr::ArrayLength(self.place()?),
            17 => Expr::Texture(
                self.tex_op()?,
                ResourceId(self.u32()?),
                if self.u8()? != 0 { Some(ResourceId(self.u32()?)) } else { None },
                self.vals()?,
            ),
            18 => Expr::TextureStore(ResourceId(self.u32()?), self.vals()?),
            19 => Expr::Atomic(atomic_from(self.u8()?)?, self.place()?, self.vals()?),
            20 => Expr::Subgroup(subgroup_from(self.u8()?)?, self.vals()?),
            21 => Expr::Barrier,
            22 => Expr::Discard,
            23 => Expr::Override(self.u32()?),
            24 => Expr::EntryInput(self.u32()?),
            25 => Expr::Param(self.u32()?),
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips_gpu_module_with_overrides() {
        let mut m = Module::default();
        let u = m.types.u32();
        let ov = m.add_override(Override {
            id: 3,
            name: "steps".into(),
            ty: u,
            default: Const::U32(8),
        });
        let mut f = Function::new("k", Vec::new(), None);
        let mut b = Vec::new();
        let _v = f.let_(&mut b, u, Expr::Override(ov));
        f.body = b;
        let fid = m.add_function(f);
        m.entry_points.push(EntryPoint {
            name: "k".into(),
            stage: Stage::Compute { workgroup_size: [64, 1, 1] },
            function: fid,
            inputs: vec![BuiltinInput::GlobalInvocationId],
        });
        let bytes = encode_gpu_module(&m);
        let back = decode_gpu_module(&bytes).expect("decode");
        assert_eq!(back.overrides, m.overrides);
        assert_eq!(back.functions.len(), 1);
        assert_eq!(back.entry_points.len(), 1);
    }
}
