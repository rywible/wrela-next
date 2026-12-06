//! The WGSL writer on small modules built as IR ([`crate::build`]): what its text says, and that
//! offline WGSL validators (`naga` and, when installed, `tint`) accept every emitted module.

use crate::build::{BinOp, Builder, BuiltinInput, Scalar};
use crate::{Checks, emit_shader, offline};
use wrela_abi::Target;
use wrela_abi::manifest::{
    BindingKind, BindingStage, Output, Pipeline, RenderTarget, ResourceBinding, Stage,
    UniformBlock, UniformSpace,
};
use wrela_ir as ir;

fn compute_pipeline(bindings: Vec<ResourceBinding>, uniform: Option<UniformBlock>) -> Pipeline {
    Pipeline {
        name: "k".into(),
        shader: "k.wgsl".into(),
        stage: Stage::Compute { entry: "k".into(), workgroup_size: [64, 1, 1] },
        uniform,
        bindings,
        debug_flag: None,
        requires: Vec::new(),
        conditional: false,
        strict: false,
        standin: None,
        sizes: None,
        kept: 0,
        work: Vec::new(),
        unbounded: Vec::new(),
        static_cost: None,
        overrides: Default::default(),
    }
}

fn render_pipeline(bindings: Vec<ResourceBinding>) -> Pipeline {
    Pipeline {
        name: "v+f".into(),
        shader: "vf.wgsl".into(),
        stage: Stage::Render {
            vertex_entry: "v".into(),
            fragment_entry: "f".into(),
            blends: Vec::new(),
            cull: Default::default(),
            depth_bias: Default::default(),
            depth: Default::default(),
            writes_depth: false,
            outputs: vec![Output::Float],
            targets: vec![RenderTarget::screen(true)],
        },
        uniform: None,
        bindings,
        debug_flag: None,
        requires: Vec::new(),
        conditional: false,
        strict: false,
        standin: None,
        sizes: None,
        kept: 0,
        work: Vec::new(),
        unbounded: Vec::new(),
        static_cost: None,
        overrides: Default::default(),
    }
}

fn rw(binding: u32) -> ResourceBinding {
    ResourceBinding {
        binding,
        kind: BindingKind::ReadWrite,
        stage: BindingStage::Both,
        format: None,
    }
}

fn read(binding: u32) -> ResourceBinding {
    ResourceBinding { binding, kind: BindingKind::Read, stage: BindingStage::Both, format: None }
}

/// Emits WGSL for `m` and validates it with every installed offline WGSL validator (`naga`, `tint`).
fn written(m: &ir::Module, p: &Pipeline, checks: Checks) -> (String, Vec<String>) {
    let mut pw = p.clone();
    let out = emit_shader(m, &mut pw, Target::WebGpu, checks).expect("WGSL");
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, &out.bytes).unwrap_or_else(|e| {
            panic!("{tool:?} rejects:\n{e}\n{}", String::from_utf8_lossy(&out.bytes))
        });
    }
    (String::from_utf8(out.bytes).expect("UTF-8"), out.entry_points)
}

fn kernel(name: &str) -> (ir::Module, Pipeline) {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let u3 = b.vector(Scalar::U32, 3);
    let params = b.structure("Params", &[("count", u), ("step", u)]);
    let p = b.uniform("params", 0, params);
    let out = b.storage("out", 1, u, true);
    b.compute(name, [64, 1, 1], &[BuiltinInput::GlobalInvocationId], |f| {
        let id = f.input(0, u3);
        let x = f.extract(u, id, 0);
        let count = f.load(u, Builder::whole(p).with(ir::Proj::Field(0)));
        let inside = f.binary(BinOp::Lt, x, count);
        f.if_(
            inside,
            |f| {
                let old = f.load(u, Builder::element(out, x));
                let step = f.load(u, Builder::whole(p).with(ir::Proj::Field(1)));
                let q = f.binary(BinOp::Div, old, step);
                let new = f.binary(BinOp::Add, q, step);
                f.store(Builder::element(out, x), new);
            },
            |_| {},
        );
        f.ret(None);
    });
    let pipeline = compute_pipeline(
        vec![rw(1)],
        Some(UniformBlock { binding: 0, size: 16, space: UniformSpace::Uniform }),
    );
    (b.m, pipeline)
}

#[test]
fn a_kernel_is_written_as_valid_wgsl() {
    let (m, p) = kernel("step_cells");
    let (wgsl, names) = written(&m, &p, Checks::CHECKED);
    assert!(wgsl.contains("@compute @workgroup_size(64u, 1u, 1u)\nfn step_cells_e("), "{wgsl}");
    assert_eq!(names, ["step_cells_e"]);
    assert!(wgsl.contains("_w_div_u32("), "{wgsl}");
    assert!(wgsl.contains("arrayLength(&r1_out)"), "{wgsl}");
}

#[test]
fn a_trusted_shader_has_no_checks() {
    let (m, p) = kernel("k");
    let (checked, ..) = written(&m, &p, Checks::CHECKED);
    let (trusted, ..) = written(&m, &p, Checks::UNCHECKED);
    for check in ["arrayLength(&r1_out)", "_w_div_u32("] {
        assert!(checked.contains(check), "a checked build emits `{check}`:\n{checked}");
        assert!(!trusted.contains(check), "a trusted build omits `{check}`:\n{trusted}");
    }
}

#[test]
fn struct_names_are_shortened_and_unindented() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let long = "Then_Then_Then_Placed_With_Transform_Of_A_Very_Long_Name";
    let s = b.structure(long, &[("x", f)]);
    let out = b.storage("out", 0, s, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let zero = fb.u32(0);
        let one = fb.f32(1.0);
        let v = fb.construct(s, &[one]);
        fb.store(Builder::element(out, zero), v);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.lines().all(|l| !l.starts_with([' ', '\t'])), "{wgsl}");
    assert!(wgsl.contains("Then_Then_Then_Placed_With_Trans {"), "{wgsl}");
    assert!(!wgsl.contains(long));
}

#[test]
fn vec3_struct_uses_natural_wgsl_layout() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let v3 = b.vector(Scalar::F32, 3);
    let corner = b.structure("Corner", &[("at", v3), ("w", f), ("normal", v3)]);
    let out = b.storage("out", 0, corner, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let zero = fb.u32(0);
        let c = fb.load(corner, Builder::element(out, zero));
        let at = fb.extract(v3, c, 0);
        let two = fb.f32(2.0);
        let w = fb.extract(f, c, 1);
        let s = fb.binary(BinOp::Mul, w, two);
        let splat = fb.let_(v3, ir::Expr::Splat(s, 3));
        let moved = fb.binary(BinOp::Add, at, splat);
        fb.store(Builder::element(out, zero).with(ir::Proj::Field(2)), moved);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("m0_at: vec3<f32>,"), "{wgsl}");
    assert!(wgsl.contains("m2_normal: vec3<f32>,"), "{wgsl}");
}

#[test]
fn constant_table_lives_in_private_space_for_dynamic_indexing() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let v3 = b.vector(Scalar::F32, 3);
    let cone = b.structure("Cone", &[("a", v3), ("b", v3), ("r", f), ("s", f)]);
    let pair = b.array(cone, 2);
    let num = |x: f32| ir::ConstValue::Scalar(ir::Const::F32(x));
    let vec = |x: f32| ir::ConstValue::Parts(vec![num(x), num(x + 1.0), num(x + 2.0)]);
    let one =
        |x: f32| ir::ConstValue::Parts(vec![vec(x), vec(x + 3.0), num(x + 6.0), num(x + 7.0)]);
    b.m.data.push(ir::Data {
        name: "cones".into(),
        ty: pair,
        value: ir::ConstValue::Parts(vec![one(0.0), one(8.0)]),
    });
    let out = b.storage("out", 0, v3, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let zero = fb.u32(0);
        let place = ir::Place::root(ir::PlaceRoot::Data(ir::DataId(0)))
            .with(ir::Proj::Index(zero))
            .with(ir::Proj::Field(1));
        let v = fb.load(v3, place);
        fb.store(Builder::element(out, zero), v);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("var<private> d0_cones: array<"), "{wgsl}");
}

#[test]
fn workgroup_memory_is_module_scope_workgroup_var() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let u = b.scalar(Scalar::U32);
    let row = b.array(f, 64);
    let shared = b.workgroup("row", row);
    let out = b.storage("out", 0, f, true);
    b.compute("k", [64, 1, 1], &[BuiltinInput::LocalInvocationId], |fb| {
        let u3 = fb.types().vector_of(Scalar::U32, 3);
        let id = fb.input(0, u3);
        let i = fb.extract(u, id, 0);
        let x = fb.convert(f, i, Scalar::F32);
        fb.store(Builder::whole(shared).with(ir::Proj::Index(i)), x);
        fb.barrier();
        let last = fb.u32(63);
        let j = fb.binary(BinOp::Sub, last, i);
        let y = fb.load(f, Builder::whole(shared).with(ir::Proj::Index(j)));
        fb.store(Builder::element(out, i), y);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("var<workgroup> r0_row: array<f32, 64>;"), "{wgsl}");
    assert!(wgsl.contains("workgroupBarrier();"), "{wgsl}");
}

#[test]
fn fragment_depth_writes_standard_frag_depth() {
    let mut b = Builder::new();
    b.vertex("v", &[BuiltinInput::VertexIndex], |f| {
        let zero = f.f32(0.0);
        let one = f.f32(1.0);
        let v4 = f.types().vector(4);
        let p = f.construct(v4, &[zero, zero, zero, one]);
        f.ret_clip(p);
    });
    let v4 = b.vector(Scalar::F32, 4);
    let f32t = b.scalar(Scalar::F32);
    let out = b.structure("Out", &[("colour", v4), ("depth", f32t)]);
    let func = b.function("f", &[], Some(out), |f| {
        let half = f.f32(0.5);
        let one = f.f32(1.0);
        let c = f.construct(v4, &[half, half, half, one]);
        let o = f.construct(out, &[c, half]);
        f.ret(Some(o));
    });
    b.m.entry_points.push(ir::EntryPoint {
        name: "f".into(),
        stage: ir::Stage::Fragment {
            varyings: None,
            outputs: vec![ir::FragmentColour {
                path: vec![0],
                scalar: Scalar::F32,
                components: 4,
            }],
            depth: Some(vec![1]),
        },
        function: func,
        inputs: Vec::new(),
    });
    let (wgsl, ..) = written(&b.m, &render_pipeline(Vec::new()), Checks::CHECKED);
    assert!(wgsl.contains("@builtin(frag_depth) depth: f32,"), "{wgsl}");
}

#[test]
fn derivatives_are_fine() {
    let mut b = Builder::new();
    b.vertex("v", &[], |f| {
        let zero = f.f32(0.0);
        let v4 = f.types().vector(4);
        let p = f.construct(v4, &[zero, zero, zero, zero]);
        f.ret_clip(p);
    });
    b.fragment("f", &[BuiltinInput::Position], |f| {
        let v4 = f.types().vector(4);
        let fc = f.types().intern(ir::TypeDef::Struct {
            name: "FragCoord".into(),
            fields: vec![("p".into(), v4)],
        });
        let coord = f.input(0, fc);
        let p = f.extract(v4, coord, 0);
        let dx = f.builtin(v4, ir::Builtin::Dpdx, &[p]);
        let dy = f.builtin(v4, ir::Builtin::Fwidth, &[p]);
        let s = f.binary(BinOp::Add, dx, dy);
        f.ret(Some(s));
    });
    let (wgsl, ..) = written(&b.m, &render_pipeline(Vec::new()), Checks::CHECKED);
    assert!(wgsl.contains("dpdxFine(") && wgsl.contains("fwidthFine("), "{wgsl}");
}

#[test]
fn primitive_index_emits_enable_and_builtin() {
    let mut b = Builder::new();
    b.vertex("v", &[], |f| {
        let zero = f.f32(0.0);
        let v4 = f.types().vector(4);
        let p = f.construct(v4, &[zero, zero, zero, zero]);
        f.ret_clip(p);
    });
    b.fragment("f", &[BuiltinInput::PrimitiveIndex], |f| {
        let u = f.types().scalar(Scalar::U32);
        let fl = f.types().scalar(Scalar::F32);
        let pi = f.types().intern(ir::TypeDef::Struct {
            name: "PrimitiveIndex".into(),
            fields: vec![("index".into(), u)],
        });
        let prim = f.input(0, pi);
        let id = f.extract(u, prim, 0);
        let idf = f.bitcast(fl, id, Scalar::F32);
        let v4 = f.types().vector(4);
        let out = f.construct(v4, &[idf, idf, idf, idf]);
        f.ret(Some(out));
    });
    let (wgsl, ..) = written(&b.m, &render_pipeline(Vec::new()), Checks::CHECKED);
    assert!(wgsl.starts_with("enable primitive_index;\n"), "{wgsl}");
    assert!(wgsl.contains("@builtin(primitive_index)"), "{wgsl}");
    assert!(
        b.m.requires().iter().any(|r| r == "primitive-index"),
        "Module::requires() must include primitive-index: {:?}",
        b.m.requires()
    );
}

#[test]
fn exact_mode_materializes_float_arithmetic() {
    let mut b = Builder::new();
    let fl = b.scalar(Scalar::F32);
    let buf = b.storage("buf", 0, fl, true);
    b.compute("k", [1, 1, 1], &[], |f| {
        let i0 = f.u32(0);
        let i1 = f.u32(1);
        let i2 = f.u32(2);
        let a = f.load(fl, Builder::element(buf, i0));
        let b_val = f.load(fl, Builder::element(buf, i1));
        let c = f.load(fl, Builder::element(buf, i2));
        let prod = f.binary(BinOp::Mul, a, b_val);
        let sum = f.binary(BinOp::Add, prod, c);
        f.store(Builder::element(buf, i0), sum);
    });
    let pipe = compute_pipeline(vec![rw(0)], None);
    let (exact_wgsl, ..) = written(&b.m, &pipe, Checks { exact: true, ..Checks::CHECKED });
    // Exact mode materializes the product into its own `let` statement instead of nesting `a * b + c`.
    assert!(exact_wgsl.contains("let v"), "{exact_wgsl}");
    assert!(exact_wgsl.contains(" * ") && exact_wgsl.contains(" + "), "{exact_wgsl}");
    assert!(!exact_wgsl.contains(") + "), "product should not be inlined into add: {exact_wgsl}");
}

#[test]
fn float_constants_at_the_edges_validate() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let out = b.storage("out", 0, f, true);
    let values = [
        f32::MAX,
        -f32::MAX,
        f32::MIN_POSITIVE,
        1.0e-30,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
    ];
    b.compute("k", [1, 1, 1], &[], |fb| {
        for (k, x) in values.iter().enumerate() {
            let at = fb.u32(k as u32);
            let v = fb.f32(*x);
            fb.store(Builder::element(out, at), v);
        }
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("fn _w_f32b(u: u32) -> f32 { return bitcast<f32>(u); }"), "{wgsl}");
    assert!(wgsl.contains("_w_f32b(0x7f800000u)"), "{wgsl}");
    assert!(wgsl.contains("_w_f32b(0xff800000u)"), "{wgsl}");
}

fn over_buffer(
    elem: Scalar,
    body: impl FnOnce(&mut crate::build::Body<'_>, ir::ResourceId),
) -> String {
    let mut b = Builder::new();
    let t = b.scalar(elem);
    let out = b.storage("out", 0, t, true);
    b.compute("k", [1, 1, 1], &[], |fb| body(fb, out));
    written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED).0
}

#[test]
fn a_half_to_an_integer_is_clamped_in_halves() {
    let wgsl = over_buffer(Scalar::F32, |fb, out| {
        let (f, h, i, u) = {
            let t = fb.types();
            (t.f32(), t.scalar(Scalar::F16), t.scalar(Scalar::I32), t.u32())
        };
        let (h2, i2) = {
            let t = fb.types();
            (t.vector_of(Scalar::F16, 2), t.vector_of(Scalar::I32, 2))
        };
        let zero = fb.u32(0);
        let x = fb.load(f, Builder::element(out, zero));
        let xh = fb.convert(h, x, Scalar::F16);
        let si = fb.convert(i, xh, Scalar::I32);
        let ui = fb.convert(u, xh, Scalar::U32);
        let v = fb.let_(h2, ir::Expr::Splat(xh, 2));
        let vi = fb.convert(i2, v, Scalar::I32);
        let vx = fb.extract(i, vi, 1);
        let s = fb.binary(BinOp::Add, si, vx);
        let sf = fb.convert(f, s, Scalar::F32);
        let uf = fb.convert(f, ui, Scalar::F32);
        let sum = fb.binary(BinOp::Add, sf, uf);
        fb.store(Builder::element(out, zero), sum);
    });
    assert!(wgsl.starts_with("enable f16;\n"), "{wgsl}");
    assert!(wgsl.contains("-65504.0h"), "{wgsl}");
    assert!(wgsl.contains("65504.0h"), "{wgsl}");
    assert!(!wgsl.contains("2147483520.0"), "{wgsl}");
}

#[test]
fn a_shifts_amount_is_taken_modulo_the_width() {
    let mut names = (0, 0);
    let wgsl = over_buffer(Scalar::U32, |fb, out| {
        let u = fb.types().u32();
        let (zero, one, three) = (fb.u32(0), fb.u32(1), fb.u32(3));
        let x = fb.load(u, Builder::element(out, zero));
        let n = fb.load(u, Builder::element(out, one));
        names = (x.0, n.0);
        let l = fb.binary(BinOp::Shl, x, n);
        let r = fb.binary(BinOp::Shr, l, three);
        fb.store(Builder::element(out, zero), r);
    });
    let (x, n) = names;
    assert!(wgsl.contains(&format!("(v{x} << (u32(v{n}) & 31u)) >> u32(3u)")), "{wgsl}");
}

#[test]
fn workgroup_memory_beside_a_texture_stays_workgroup_memory() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let row = b.array(f, 64);
    let shared = b.workgroup("row", row);
    let image = b.texture("image", 0, ir::TexDim::D2, ir::TextureFormat::Rgba8, false);
    let out = b.storage("out", 1, f, true);
    b.compute("k", [64, 1, 1], &[BuiltinInput::LocalInvocationId], |fb| {
        let (u, u3) = {
            let t = fb.types();
            (t.u32(), t.vector_of(Scalar::U32, 3))
        };
        let id = fb.input(0, u3);
        let i = fb.extract(u, id, 0);
        let zero = fb.u32(0);
        let texel = fb.texel(image, i, zero, zero);
        let x = fb.extract(f, texel, 0);
        fb.store(Builder::whole(shared).with(ir::Proj::Index(i)), x);
        fb.barrier();
        let y = fb.load(f, Builder::whole(shared).with(ir::Proj::Index(i)));
        fb.store(Builder::element(out, i), y);
    });
    let texture = ResourceBinding {
        binding: 0,
        kind: BindingKind::Texture,
        stage: BindingStage::Both,
        format: Some(ir::TextureFormat::Rgba8),
    };
    let p = compute_pipeline(vec![texture, rw(1)], None);
    let (wgsl, ..) = written(&b.m, &p, Checks::CHECKED);
    assert!(wgsl.contains("var<workgroup> r0_row: array<f32, 64>;"), "{wgsl}");
    assert!(wgsl.contains("@group(0) @binding(0) var r1_image: texture_2d<f32>;"), "{wgsl}");
}

#[test]
fn a_comparison_at_a_level_uses_sample_compare_level() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let shadow = b.texture("shadow", 0, ir::TexDim::D2, ir::TextureFormat::Depth32Float, true);
    let cmp = b.m.add_resource(ir::Resource {
        name: "cmp".into(),
        binding: 1,
        kind: ir::ResourceKind::Sampler { comparison: true },
        ty: f,
    });
    let out = b.storage("out", 2, f, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let v2 = fb.types().vector_of(Scalar::F32, 2);
        let half = fb.f32(0.5);
        let uv = fb.construct(v2, &[half, half]);
        let op = ir::TextureOp::SampleCompareLevel;
        let s = fb.let_(f, ir::Expr::Texture(op, shadow, Some(cmp), vec![uv, half]));
        let zero = fb.u32(0);
        fb.store(Builder::element(out, zero), s);
    });
    let binding =
        |binding, kind| ResourceBinding { binding, kind, stage: BindingStage::Both, format: None };
    let p = compute_pipeline(
        vec![
            binding(0, BindingKind::DepthTexture),
            binding(1, BindingKind::ComparisonSampler),
            rw(2),
        ],
        None,
    );
    let (wgsl, ..) = written(&b.m, &p, Checks::CHECKED);
    assert!(wgsl.contains("textureSampleCompareLevel("), "{wgsl}");
}

#[test]
fn array_length_uses_native_wgsl_builtin() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let a = b.storage("a", 1, u, false);
    let out = b.storage("out", 2, u, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let la = fb.let_(u, ir::Expr::ArrayLength(Builder::whole(a)));
        let lb = fb.let_(u, ir::Expr::ArrayLength(Builder::whole(out)));
        let s = fb.binary(BinOp::Add, la, lb);
        let zero = fb.u32(0);
        fb.store(Builder::element(out, zero), s);
    });
    let p = compute_pipeline(vec![read(1), rw(2)], None);
    let (wgsl, ..) = written(&b.m, &p, Checks::CHECKED);
    assert!(wgsl.contains("arrayLength(&r0_a)"), "{wgsl}");
    assert!(wgsl.contains("arrayLength(&r1_out)"), "{wgsl}");
}

#[test]
fn a_fragment_rebuilds_nested_varyings() {
    let mut m = ir::Module::default();
    let (v4, mat) = (m.types.vector(4), m.types.intern(ir::TypeDef::Matrix(2, 2)));
    let inner = m.types.intern(ir::TypeDef::Struct {
        name: "Inner".into(),
        fields: vec![("matrix".into(), mat), ("colour".into(), v4)],
    });
    let outer = m.types.intern(ir::TypeDef::Struct {
        name: "Outer".into(),
        fields: vec![("position".into(), v4), ("inner".into(), inner)],
    });
    let map: Vec<ir::Varying> = [vec![1, 1], vec![0], vec![1, 0, 1], vec![1, 0, 0]]
        .into_iter()
        .map(|path| ir::Varying { position: path == [0], path, flat: false })
        .collect();
    let mut vf = ir::Function::new("vertex", Vec::new(), Some(outer));
    let z = vf.new_value(outer);
    vf.body = vec![ir::Stmt::Let(z, ir::Expr::Zero(outer)), ir::Stmt::Return(Some(z))];
    let vertex = m.add_function(vf);
    m.entry_points.push(ir::EntryPoint {
        name: "vertex".into(),
        stage: ir::Stage::Vertex { varyings: map.clone() },
        function: vertex,
        inputs: Vec::new(),
    });
    let mut f = ir::Function::new("fragment", vec![ir::Param::value("input", outer)], Some(v4));
    let (input, nested, colour) = (f.new_value(outer), f.new_value(inner), f.new_value(v4));
    f.body = vec![
        ir::Stmt::Let(input, ir::Expr::Param(0)),
        ir::Stmt::Let(nested, ir::Expr::Extract(input, 1)),
        ir::Stmt::Let(colour, ir::Expr::Extract(nested, 1)),
        ir::Stmt::Return(Some(colour)),
    ];
    let function = m.add_function(f);
    m.entry_points.push(ir::EntryPoint {
        name: "fragment".into(),
        stage: ir::Stage::Fragment {
            varyings: Some((outer, map)),
            outputs: vec![ir::FragmentColour {
                path: Vec::new(),
                scalar: Scalar::F32,
                components: 4,
            }],
            depth: None,
        },
        function,
        inputs: Vec::new(),
    });
    let mut p = render_pipeline(Vec::new());
    if let Stage::Render { vertex_entry, fragment_entry, .. } = &mut p.stage {
        *vertex_entry = "vertex".into();
        *fragment_entry = "fragment".into();
    }
    let (wgsl, ..) = written(&m, &p, Checks::CHECKED);
    assert!(wgsl.contains("mat2x2<f32>(varyings.v3, varyings.v2)"), "{wgsl}");
}

#[test]
fn a_trap_at_the_end_returns_a_zero() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let out = b.storage("out", 0, f, true);
    let spin = b.function("spin", &[f], Some(f), |fb| {
        let x = fb.param(0);
        fb.loop_(|fb| fb.ret(Some(x)));
        fb.trap();
    });
    b.compute("k", [1, 1, 1], &[], |fb| {
        let one = fb.f32(1.0);
        let r = fb.call(spin, &[one]).expect("a value");
        let zero = fb.u32(0);
        fb.store(Builder::element(out, zero), r);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    let spin_text = wgsl.split("fn f0_spin(").nth(1).expect("spin");
    let spin_text = spin_text.split("\n@compute").next().expect("its end");
    let spin_text = spin_text.trim_end().strip_suffix('}').expect("closing brace");
    assert!(spin_text.trim_end().ends_with("return f32();"), "{spin_text}");
}

#[test]
fn subgroups_emits_enable_and_validates() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let out = b.storage("out", 0, u, true);
    b.compute("sg", [64, 1, 1], &[BuiltinInput::SubgroupInvocationId], |fb| {
        let id = fb.input(0, u);
        let sum = fb.let_(u, ir::Expr::Subgroup(ir::SubgroupOp::Add, vec![id]));
        fb.store(Builder::element(out, id), sum);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.starts_with("enable subgroups;\n"), "{wgsl}");
    assert!(wgsl.contains("subgroupAdd("), "{wgsl}");
}

#[test]
fn comparison_arguments_are_parenthesized_against_wgsl_template_disambiguation() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let u = b.scalar(Scalar::U32);
    let inp = b.storage("inp", 0, f, true);
    let out = b.storage("out", 1, u, true);
    b.compute("k", [1, 1, 1], &[], |fb| {
        let z = fb.u32(0);
        let o = fb.u32(1);
        let a = fb.load(f, Builder::element(inp, z));
        let c = fb.load(f, Builder::element(inp, o));
        let half = fb.f32(0.5);
        let lt = fb.binary(BinOp::Lt, a, half);
        let gt = fb.binary(BinOp::Gt, c, half);
        let fls = fb.bool(false);
        let sel = fb.select(gt, lt, fls);
        let v = fb.select(sel, o, z);
        fb.store(Builder::element(out, z), v);
    });
    let (wgsl, ..) = written(&b.m, &compute_pipeline(vec![rw(0), rw(1)], None), Checks::CHECKED);
    assert!(wgsl.contains("select("), "{wgsl}");
}

#[test]
fn multi_entry_wgsl_module_shares_helpers() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let out = b.storage("out", 0, u, true);
    let helper = b.function("bump", &[u], Some(u), |fb| {
        let x = fb.param(0);
        let one = fb.u32(1);
        let s = fb.binary(BinOp::Add, x, one);
        fb.ret(Some(s));
    });
    b.compute("first", [64, 1, 1], &[], |fb| {
        let zero = fb.u32(0);
        let r = fb.call(helper, &[zero]).expect("val");
        fb.store(Builder::element(out, zero), r);
    });
    b.compute("second", [64, 1, 1], &[], |fb| {
        let one = fb.u32(1);
        let r = fb.call(helper, &[one]).expect("val");
        fb.store(Builder::element(out, one), r);
    });
    let (wgsl, names) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert_eq!(names, ["first_e", "second_e"]);
    assert_eq!(wgsl.matches("fn f0_bump(").count(), 1, "{wgsl}");
}

#[test]
fn ir_emit_merged_deduplicates_helpers_minifies_and_validates() {
    let make = |val: u32| {
        let mut b = Builder::new();
        let u = b.scalar(Scalar::U32);
        let out = b.storage("out", 0, u, true);
        let helper = b.function("sq", &[u], Some(u), |fb| {
            let p = fb.param(0);
            let r = fb.binary(BinOp::Mul, p, p);
            fb.ret(Some(r));
        });
        b.compute("fill", [64, 1, 1], &[], |fb| {
            let zero = fb.u32(0);
            let k = fb.u32(val);
            let s = fb.call(helper, &[k]).expect("u32");
            let q = fb.binary(BinOp::Div, s, zero);
            fb.store(Builder::element(out, zero), q);
        });
        b.m
    };
    let m0 = make(7);
    let m1 = make(9);
    let (s0, _) = written(&m0, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    let (s1, _) = written(&m1, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    let (merged, renamed, _) =
        crate::wgsl::emit_merged(&[&m0, &m1], Checks::CHECKED, true).expect("IR merge");
    assert_eq!(renamed, vec![vec!["p0_fill_e"], vec!["p1_fill_e"]]);
    // Both the shared helper `sq` and `_w_div_u32` are deduplicated once at IR level.
    assert_eq!(merged.matches("fn F0(").count(), 1, "{merged}");
    assert_eq!(merged.matches("fn _w_div_u32(").count(), 1, "{merged}");
    assert!(merged.len() < s0.len() + s1.len(), "IR merge + minify should shrink WGSL");
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, merged.as_bytes()).expect("IR-merged WGSL must validate");
    }
}

#[test]
fn override_constant_validates_offline() {
    let mut b = Builder::new();
    let f = b.scalar(Scalar::F32);
    let f4 = b.vector(Scalar::F32, 4);
    let tex = b.texture("img", 0, ir::TexDim::D2, ir::TextureFormat::Rgba16Float, false);
    let out = b.storage("out", 1, f4, true);
    let ov = b.m.add_override(ir::Override {
        id: 0,
        name: "gain".into(),
        ty: f,
        default: ir::Const::F32(0.5),
    });
    b.compute("tint", [8, 8, 1], &[], |fb| {
        let z = fb.u32(0);
        let one = fb.u32(1);
        let c0 = fb.texel(tex, z, z, z);
        let c1 = fb.texel(tex, one, z, z);
        let half = fb.f32(0.5);
        let s0 = fb.binary(BinOp::Mul, c0, half);
        let s1 = fb.binary(BinOp::Mul, c1, half);
        let blended = fb.binary(BinOp::Add, s0, s1);
        let g = fb.let_(f, ir::Expr::Override(ov));
        let g4 = fb.let_(f4, ir::Expr::Splat(g, 4));
        let res = fb.binary(BinOp::Add, blended, g4);
        fb.store(Builder::element(out, z), res);
    });
    let pipe = compute_pipeline(vec![rw(1)], None);
    let (core_wgsl, _) = written(&b.m, &pipe, Checks::CHECKED);
    assert!(core_wgsl.contains("@id(0) override "), "{core_wgsl}");
    assert!(!core_wgsl.contains("enable f16;"), "{core_wgsl}");
}

#[test]
fn translator_provable_for_loop_and_pow2_mask_validate() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let arr_t = b.array(u, 16);
    let out = b.storage("out", 0, u, true);
    b.compute("sum_pow2", [1, 1, 1], &[], |fb| {
        let tbl = fb.local("tbl", arr_t);
        let acc = fb.local("acc", u);
        let idx = fb.local("i", u);
        let z = fb.u32(0);
        let n = fb.u32(16);
        let one = fb.u32(1);
        fb.store(idx.clone(), z);
        fb.store(acc.clone(), z);
        // Canonical ascending counted loop: `i = 0; loop { if !(i < 16) { break; } ... continuing { i += 1 } }`
        fb.loop_(|fb| {
            let iv = fb.load(u, idx.clone());
            let lt = fb.binary(BinOp::Lt, iv, n);
            let bool_t = fb.types().bool();
            let done = fb.let_(bool_t, ir::Expr::Unary(ir::UnOp::Not, lt));
            fb.if_(done, |fb| fb.break_(), |_| {});
            let elem = fb.load(u, tbl.with(ir::Proj::Index(iv)));
            let cur = fb.load(u, acc.clone());
            let next = fb.binary(BinOp::Add, cur, elem);
            fb.store(acc.clone(), next);
        });
        // Attach continuing increment `i = i + 1` to the loop we just pushed.
        let iv_c = fb.load(u, idx.clone());
        let inc = fb.binary(BinOp::Add, iv_c, one);
        fb.store(idx.clone(), inc);
        let res = fb.load(u, acc);
        fb.store(Builder::element(out, z), res);
    });
    // Move the trailing increment into `continuing` of the loop so it forms a canonical for-loop.
    let f = &mut b.m.functions[0];
    let stmts_tail: Vec<ir::Stmt> = f.body.drain(f.body.len() - 5..f.body.len() - 2).collect();
    if let Some(ir::Stmt::Loop { continuing, .. }) =
        f.body.iter_mut().find(|s| matches!(s, ir::Stmt::Loop { .. }))
    {
        *continuing = stmts_tail;
    }
    let (wgsl, _) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("for (; "), "expected canonical for-loop:\n{wgsl}");
    assert!(wgsl.contains("& 15u"), "expected pow2 mask & 15u:\n{wgsl}");
    assert!(!wgsl.contains("l0_tbl[min("), "redundant min clamp on pow2 array should be gone:\n{wgsl}");
}

#[test]
fn structured_ssa_if_and_loop_parallel_swap_validate_offline() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let bool_t = b.scalar(Scalar::Bool);
    let out = b.storage("out", 0, u, true);
    let mut f = ir::Function::new("ssa_fib", Vec::new(), None);
    let mut body = Vec::new();
    let z = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0)));
    let one = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(1)));
    let ten = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(10)));
    let cond = f.let_(&mut body, bool_t, ir::Expr::Const(ir::Const::Bool(true)));
    let start_b = f.new_value(u);
    body.push(ir::Stmt::If {
        cond,
        then: vec![ir::Stmt::Yield(vec![one])],
        else_: vec![ir::Stmt::Yield(vec![z])],
        results: vec![start_b],
    });
    let ia_i = f.new_value(u);
    let ia_a = f.new_value(u);
    let ia_b = f.new_value(u);
    let res_a = f.new_value(u);
    let mut lbody = Vec::new();
    let done = f.let_(&mut lbody, bool_t, ir::Expr::Binary(BinOp::Ge, ia_i, ten));
    lbody.push(ir::Stmt::If {
        cond: done,
        then: vec![ir::Stmt::Break(vec![ia_a])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let next_i = f.let_(&mut lbody, u, ir::Expr::Binary(BinOp::Add, ia_i, one));
    let next_b = f.let_(&mut lbody, u, ir::Expr::Binary(BinOp::Add, ia_a, ia_b));
    lbody.push(ir::Stmt::Yield(vec![next_i, ia_b, next_b]));
    body.push(ir::Stmt::Loop {
        iter_args: vec![(z, ia_i), (z, ia_a), (start_b, ia_b)],
        body: lbody,
        continuing: Vec::new(),
        results: vec![res_a],
    });
    body.push(ir::Stmt::Store(Builder::element(out, z), res_a));
    f.body = body;
    let fid = b.m.add_function(f);
    b.m.entry_points.push(ir::EntryPoint {
        name: "ssa_fib".into(),
        stage: ir::Stage::Compute { workgroup_size: [1, 1, 1] },
        function: fid,
        inputs: Vec::new(),
    });
    ir::verify(&b.m).expect("valid Structured SSA IR");
    let (wgsl, _) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, wgsl.as_bytes()).expect("Structured SSA WGSL must validate");
    }
}

#[test]
fn core_webgpu_pack_extract_fma_switch_and_hoisted_bounds_validate() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let fl = b.scalar(Scalar::F32);
    let bool_t = b.scalar(Scalar::Bool);
    let v2 = b.m.types.vector_of(Scalar::F32, 2);
    let v4 = b.m.types.vector_of(Scalar::F32, 4);
    let out = b.storage("out", 0, u, true);
    let mut f = ir::Function::new("core_intrinsics", Vec::new(), None);
    let mut body = Vec::new();
    let i0 = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0)));
    let i1 = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(1)));
    let w = f.let_(&mut body, u, ir::Expr::Load(Builder::element(out, i0)));
    // extractBits(w, 8u, 6u)
    let k8 = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(8)));
    let mask6 = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0x3F)));
    let sh = f.let_(&mut body, u, ir::Expr::Binary(BinOp::Shr, w, k8));
    let bits = f.let_(&mut body, u, ir::Expr::Binary(BinOp::BitAnd, sh, mask6));
    // pack2x16float / unpack2x16float / pack4x8unorm / unpack4x8unorm + fma
    let uv2 = f.let_(&mut body, v2, ir::Expr::Builtin(ir::Builtin::Unpack2x16Float, vec![w]));
    let ux = f.let_(&mut body, fl, ir::Expr::Extract(uv2, 0));
    let uy = f.let_(&mut body, fl, ir::Expr::Extract(uv2, 1));
    let mul = f.let_(&mut body, fl, ir::Expr::Binary(BinOp::Mul, ux, uy));
    let sum = f.let_(&mut body, fl, ir::Expr::Binary(BinOp::Add, mul, ux));
    let pair = f.let_(&mut body, v2, ir::Expr::Construct(v2, vec![sum, uy]));
    let pk2 = f.let_(&mut body, u, ir::Expr::Builtin(ir::Builtin::Pack2x16Float, vec![pair]));
    let uv4 = f.let_(&mut body, v4, ir::Expr::Builtin(ir::Builtin::Unpack4x8Unorm, vec![pk2]));
    let pk4 = f.let_(&mut body, u, ir::Expr::Builtin(ir::Builtin::Pack4x8Unorm, vec![uv4]));
    // 3-arm equality chain -> WGSL `switch`
    let c0 = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0)));
    let eq0 = f.let_(&mut body, bool_t, ir::Expr::Binary(BinOp::Eq, bits, c0));
    let mut e1 = Vec::new();
    let c1 = f.let_(&mut e1, u, ir::Expr::Const(ir::Const::U32(1)));
    let eq1 = f.let_(&mut e1, bool_t, ir::Expr::Binary(BinOp::Eq, bits, c1));
    let mut e2 = Vec::new();
    let c2 = f.let_(&mut e2, u, ir::Expr::Const(ir::Const::U32(2)));
    let eq2 = f.let_(&mut e2, bool_t, ir::Expr::Binary(BinOp::Eq, bits, c2));
    e2.push(ir::Stmt::If {
        cond: eq2,
        then: vec![ir::Stmt::Store(Builder::element(out, i1), pk4)],
        else_: vec![ir::Stmt::Store(Builder::element(out, i0), pk2)],
        results: Vec::new(),
    });
    e1.push(ir::Stmt::If {
        cond: eq1,
        then: vec![ir::Stmt::Store(Builder::element(out, i1), pk2)],
        else_: e2,
        results: Vec::new(),
    });
    body.push(ir::Stmt::If {
        cond: eq0,
        then: vec![ir::Stmt::Store(Builder::element(out, i0), pk4)],
        else_: e1,
        results: Vec::new(),
    });
    f.body = body;
    let fid = b.m.add_function(f);
    b.m.entry_points.push(ir::EntryPoint {
        name: "core_intrinsics".into(),
        stage: ir::Stage::Compute { workgroup_size: [1, 1, 1] },
        function: fid,
        inputs: Vec::new(),
    });
    ir::verify(&b.m).expect("valid IR");
    let (wgsl, _) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(wgsl.contains("extractBits("), "{wgsl}");
    assert!(wgsl.contains("pack2x16float(") && wgsl.contains("unpack2x16float("), "{wgsl}");
    assert!(wgsl.contains("pack4x8unorm(") && wgsl.contains("unpack4x8unorm("), "{wgsl}");
    assert!(wgsl.contains("fma("), "{wgsl}");
    assert!(wgsl.contains("switch ("), "{wgsl}");
    assert!(wgsl.contains("let _bl0: u32 = arrayLength(&"), "{wgsl}");
    let (exact_wgsl, _) =
        written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks { exact: true, ..Checks::CHECKED });
    assert!(!exact_wgsl.contains("fma("), "exact mode must not emit fma: {exact_wgsl}");
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, wgsl.as_bytes()).expect("Core WebGPU WGSL must validate");
    }
}

#[test]
fn parallel_copy_elides_acyclic_temps_and_self_copies_but_preserves_swaps() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let bool_t = b.scalar(Scalar::Bool);
    let out = b.storage("out", 0, u, true);
    let mut f = ir::Function::new("pc_test", Vec::new(), None);
    let mut body = Vec::new();
    let z = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0)));
    let one = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(1)));
    let ten = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(10)));
    let cond = f.let_(&mut body, bool_t, ir::Expr::Const(ir::Const::Bool(true)));
    let r0 = f.new_value(u);
    let r1 = f.new_value(u);
    body.push(ir::Stmt::If {
        cond,
        then: vec![ir::Stmt::Yield(vec![one, ten])],
        else_: vec![ir::Stmt::Yield(vec![ten, one])],
        results: vec![r0, r1],
    });
    // Loop 1: acyclic parallel update `(i, a, b) -> (i + 1, a, b + 1)` (self-copy on `a`, zero temps).
    let i1 = f.new_value(u);
    let a1 = f.new_value(u);
    let b1 = f.new_value(u);
    let out1 = f.new_value(u);
    let mut l1 = Vec::new();
    let d1 = f.let_(&mut l1, bool_t, ir::Expr::Binary(BinOp::Ge, i1, ten));
    l1.push(ir::Stmt::If {
        cond: d1,
        then: vec![ir::Stmt::Break(vec![b1])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let ni1 = f.let_(&mut l1, u, ir::Expr::Binary(BinOp::Add, i1, one));
    let nb1 = f.let_(&mut l1, u, ir::Expr::Binary(BinOp::Add, b1, one));
    l1.push(ir::Stmt::Yield(vec![ni1, a1, nb1]));
    body.push(ir::Stmt::Loop {
        iter_args: vec![(z, i1), (r0, a1), (r1, b1)],
        body: l1,
        continuing: Vec::new(),
        results: vec![out1],
    });
    // Loop 2: true cyclic swap `(x, y) -> (y, x)` must still snapshot into `pc_` temporaries.
    let i2 = f.new_value(u);
    let x2 = f.new_value(u);
    let y2 = f.new_value(u);
    let out2 = f.new_value(u);
    let mut l2 = Vec::new();
    let d2 = f.let_(&mut l2, bool_t, ir::Expr::Binary(BinOp::Ge, i2, ten));
    l2.push(ir::Stmt::If {
        cond: d2,
        then: vec![ir::Stmt::Break(vec![x2])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let ni2 = f.let_(&mut l2, u, ir::Expr::Binary(BinOp::Add, i2, one));
    l2.push(ir::Stmt::Yield(vec![ni2, y2, x2]));
    body.push(ir::Stmt::Loop {
        iter_args: vec![(z, i2), (out1, x2), (one, y2)],
        body: l2,
        continuing: Vec::new(),
        results: vec![out2],
    });
    body.push(ir::Stmt::Store(Builder::element(out, z), out2));
    f.body = body;
    let fid = b.m.add_function(f);
    b.m.entry_points.push(ir::EntryPoint {
        name: "pc_test".into(),
        stage: ir::Stage::Compute { workgroup_size: [1, 1, 1] },
        function: fid,
        inputs: Vec::new(),
    });
    ir::verify(&b.m).expect("valid IR");
    let (wgsl, _) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    // Only the 2-element swap `(x2, y2) -> (y2, x2)` should emit `pc_` temporaries (2 total).
    assert_eq!(wgsl.matches("let pc_").count(), 2, "expected only 2 swap temps:\n{wgsl}");
    // Self-copy `ia_4 = ia_4;` must be elided.
    assert!(!wgsl.contains("ia_4 = ia_4;"), "self-copy should be omitted:\n{wgsl}");
}

#[test]
fn canonical_for_handles_body_const_bounds_and_ssa_results_with_or_without_early_break() {
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let bool_t = b.scalar(Scalar::Bool);
    let out = b.storage("out", 0, u, true);
    let mut f = ir::Function::new("canon_for", Vec::new(), None);
    let loc_i = f.new_local("i", u);
    let mut body = Vec::new();
    let z = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(0)));
    let one = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(1)));
    let three = f.let_(&mut body, u, ir::Expr::Const(ir::Const::U32(3)));

    // 1. Local loop whose constant bound `4u` is defined inside `body[..guard_idx]`.
    body.push(ir::Stmt::Store(ir::Place::local(loc_i), z));
    let mut lb1 = Vec::new();
    let li = f.let_(&mut lb1, u, ir::Expr::Load(ir::Place::local(loc_i)));
    let four = f.let_(&mut lb1, u, ir::Expr::Const(ir::Const::U32(4)));
    let done1 = f.let_(&mut lb1, bool_t, ir::Expr::Binary(BinOp::Ge, li, four));
    lb1.push(ir::Stmt::If {
        cond: done1,
        then: vec![ir::Stmt::Break(Vec::new())],
        else_: Vec::new(),
        results: Vec::new(),
    });
    lb1.push(ir::Stmt::Store(Builder::element(out, li), li));
    let mut cont1 = Vec::new();
    let li_c = f.let_(&mut cont1, u, ir::Expr::Load(ir::Place::local(loc_i)));
    let li_n = f.let_(&mut cont1, u, ir::Expr::Binary(BinOp::Add, li_c, one));
    cont1.push(ir::Stmt::Store(ir::Place::local(loc_i), li_n));
    body.push(ir::Stmt::Loop {
        iter_args: Vec::new(),
        body: lb1,
        continuing: cont1,
        results: Vec::new(),
    });

    // 2. SSA loop with `results`, constant bound `8u` defined inside body, NO early break.
    let i2 = f.new_value(u);
    let acc2 = f.new_value(u);
    let res2 = f.new_value(u);
    let mut lb2 = Vec::new();
    let eight = f.let_(&mut lb2, u, ir::Expr::Const(ir::Const::U32(8)));
    let done2 = f.let_(&mut lb2, bool_t, ir::Expr::Binary(BinOp::Ge, i2, eight));
    lb2.push(ir::Stmt::If {
        cond: done2,
        then: vec![ir::Stmt::Break(vec![acc2])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let nacc2 = f.let_(&mut lb2, u, ir::Expr::Binary(BinOp::Add, acc2, i2));
    let ni2 = f.let_(&mut lb2, u, ir::Expr::Binary(BinOp::Add, i2, one));
    lb2.push(ir::Stmt::Yield(vec![ni2, nacc2]));
    body.push(ir::Stmt::Loop {
        iter_args: vec![(z, i2), (z, acc2)],
        body: lb2,
        continuing: Vec::new(),
        results: vec![res2],
    });

    // 3. SSA loop with `results`, constant bound `16u` defined inside body, AND an early break.
    let i3 = f.new_value(u);
    let acc3 = f.new_value(u);
    let res3 = f.new_value(u);
    let mut lb3 = Vec::new();
    let sixteen = f.let_(&mut lb3, u, ir::Expr::Const(ir::Const::U32(16)));
    let done3 = f.let_(&mut lb3, bool_t, ir::Expr::Binary(BinOp::Ge, i3, sixteen));
    lb3.push(ir::Stmt::If {
        cond: done3,
        then: vec![ir::Stmt::Break(vec![acc3])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let early = f.let_(&mut lb3, bool_t, ir::Expr::Binary(BinOp::Eq, i3, three));
    lb3.push(ir::Stmt::If {
        cond: early,
        then: vec![ir::Stmt::Break(vec![res2])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    let nacc3 = f.let_(&mut lb3, u, ir::Expr::Binary(BinOp::Add, acc3, i3));
    let ni3 = f.let_(&mut lb3, u, ir::Expr::Binary(BinOp::Add, i3, one));
    lb3.push(ir::Stmt::Yield(vec![ni3, nacc3]));
    body.push(ir::Stmt::Loop {
        iter_args: vec![(z, i3), (res2, acc3)],
        body: lb3,
        continuing: Vec::new(),
        results: vec![res3],
    });

    body.push(ir::Stmt::Store(Builder::element(out, z), res3));
    f.body = body;
    let fid = b.m.add_function(f);
    b.m.entry_points.push(ir::EntryPoint {
        name: "canon_for".into(),
        stage: ir::Stage::Compute { workgroup_size: [1, 1, 1] },
        function: fid,
        inputs: Vec::new(),
    });
    ir::verify(&b.m).expect("valid IR");
    let (wgsl, _) = written(&b.m, &compute_pipeline(vec![rw(0)], None), Checks::CHECKED);
    assert!(!wgsl.contains("loop {"), "all 3 loops should be canonical `for`:\n{wgsl}");
    assert!(wgsl.contains("for (; l0_i < 4u; l0_i += 1u)"), "{wgsl}");
    assert!(wgsl.contains("for (; ia_1 < 8u; ia_1 += 1u)"), "{wgsl}");
    assert!(wgsl.contains("for (; ia_3 < 16u; ia_3 += 1u)"), "{wgsl}");
    // Loop 2 elides `var lr_` (only loop 3 with early break needs one `var lr_`).
    assert_eq!(wgsl.matches("var lr_").count(), 1, "only early-break loop needs var lr_:\n{wgsl}");
    assert!(wgsl.contains("if ((ia_3 >= 16u)) {"), "early-break loop needs post-loop guard:\n{wgsl}");
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, wgsl.as_bytes()).expect("canonical for loops must validate");
    }
}

#[test]
fn hoisted_tex_queries_bool_select_fold_and_shift_range_elision_validate() {
    use wrela_abi::manifest::{BindingKind, BindingStage, ResourceBinding};
    use wrela_abi::stream::TextureFormat;
    let mut b = Builder::new();
    let u = b.scalar(Scalar::U32);
    let fl = b.scalar(Scalar::F32);
    let v4 = b.vector(Scalar::F32, 4);
    let bool_t = b.scalar(Scalar::Bool);
    let tex = b.texture("src", 0, ir::TexDim::D2, TextureFormat::Rgba8, false);
    let out = b.storage("out", 1, u, true);
    b.compute("opt_tex_sel", [1, 1, 1], &[], |fb| {
        let z = fb.u32(0);
        let one = fb.u32(1);
        let three = fb.u32(3);
        let seven = fb.u32(7);
        // Two textureLoad(tex, ..., 0u) calls -> one hoisted `_tdm0`, zero `textureNumLevels`.
        let t0 = fb.texel(tex, z, z, z);
        let t1 = fb.texel(tex, one, one, z);
        let x0 = fb.extract(fl, t0, 0);
        let x1 = fb.extract(fl, t1, 0);
        let c0 = fb.binary(BinOp::Lt, x0, x1);
        let c1 = fb.binary(BinOp::Gt, x0, x1);
        let tr = fb.let_(bool_t, ir::Expr::Const(ir::Const::Bool(true)));
        let fls = fb.let_(bool_t, ir::Expr::Const(ir::Const::Bool(false)));
        // Boolean select folds:
        let s_and = fb.select(c0, c1, fls); // select(false, c1, c0) -> (c0 & c1)
        let s_or = fb.select(c0, tr, c1); // select(c1, true, c0) -> (c0 | c1)
        let s_id = fb.select(s_and, tr, fls); // select(false, true, s_and) -> s_and
        let s_not = fb.select(s_or, fls, tr); // select(true, false, s_or) -> !(s_or)
        let comb = fb.select(s_id, s_not, fls);
        let bit = fb.select(comb, one, z);
        // Shift amount masked into [0, 7] via `& 7u` -> flow proves [0, 31], elides `& 31u`.
        let raw = fb.load(u, Builder::element(out, z));
        let sh = fb.binary(BinOp::BitAnd, raw, seven);
        let shifted = fb.binary(BinOp::Shl, bit, sh);
        let _ = fb.let_(v4, ir::Expr::Zero(v4));
        fb.store(Builder::element(out, three), shifted);
    });
    let pipe = compute_pipeline(
        vec![
            ResourceBinding {
                binding: 0,
                kind: BindingKind::Texture,
                stage: BindingStage::Both,
                format: Some(TextureFormat::Rgba8),
            },
            rw(1),
        ],
        None,
    );
    let (wgsl, _) = written(&b.m, &pipe, Checks::CHECKED);
    assert!(!wgsl.contains("textureNumLevels("), "const-0 lod should omit textureNumLevels:\n{wgsl}");
    assert_eq!(wgsl.matches("textureDimensions(").count(), 1, "textureDimensions should be hoisted once:\n{wgsl}");
    assert!(wgsl.contains("let _tdm0:"), "{wgsl}");
    assert!(!wgsl.contains("select(false,"), "bool select(false, ...) should fold:\n{wgsl}");
    assert!(!wgsl.contains(", true,"), "bool select(..., true, ...) should fold:\n{wgsl}");
    assert!(wgsl.contains("bool(") && wgsl.contains(" & ") && wgsl.contains(" | "), "scalar bool select must fold to branchless bool(&/|):\n{wgsl}");
    assert!(!wgsl.contains("& 31u"), "flow-proven [0, 7] shift should elide & 31u:\n{wgsl}");
    assert!(!wgsl.contains("min(u32("), "u32 index should elide redundant u32() cast:\n{wgsl}");
    for tool in [offline::Tool::Naga, offline::Tool::Tint] {
        offline::check(tool, wgsl.as_bytes()).expect("optimized WGSL must validate");
    }
}

#[test]
fn compact_wgsl_and_header_strip_are_exact() {
    let sample = concat!(
        "  enable f16;\n",
        "\n",
        "  fn f(a: u32, b: u32) -> bool {\n",
        "    let x: u32 = a + b * 2u;\n",
        "    if (x == 0u || x != 1u && x <= 4u && x >= 2u) { return true; }\n",
        "    for (; a < 8u; a += 1u) { let y = a, z = b; }\n",
        "    return false;\n",
        "  }\n",
    );
    let mut reference = String::new();
    for line in sample.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let c = t
            .replace(", ", ",")
            .replace(": ", ":")
            .replace(" = ", "=")
            .replace(" + ", "+")
            .replace(" * ", "*")
            .replace(" == ", "==")
            .replace(" != ", "!=")
            .replace(" <= ", "<=")
            .replace(" >= ", ">=")
            .replace(" && ", "&&")
            .replace(" || ", "||")
            .replace(" {", "{")
            .replace("; ", ";");
        reference.push_str(&c);
        reference.push('\n');
    }
    assert_eq!(crate::analysis::compact_wgsl(sample), reference);

    let with_sg = "enable f16;\nenable subgroups;\nfn main() {}\n";
    assert_eq!(crate::wgsl::strip_naga30_subgroups_enable(with_sg), "enable f16;\nfn main() {}\n");
    let without_sg = "enable f16;\nfn main() {}\n";
    assert!(matches!(
        crate::wgsl::strip_naga30_subgroups_enable(without_sg),
        std::borrow::Cow::Borrowed(_)
    ));
}
