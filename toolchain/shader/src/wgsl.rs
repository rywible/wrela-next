//! The WebGPU Shading Language (WGSL) back end, written directly from [`wrela_ir`].
//!
//! Emits clean, deterministic standard W3C WGSL directly from a GPU [`wrela_ir::Module`] with zero
//! external shader-codegen crate dependency:
//! - `@group(0) @binding(b)` matches [`wrela_abi::manifest::Binding::binding`] 1-to-1.
//! - `enable f16;` is emitted only when `Scalar::F16` appears in the module.
//! - `enable subgroups;` is emitted only when subgroup builtins or inputs are used.
//! - `enable primitive_index;` is emitted only when `BuiltinInput::PrimitiveIndex` is used.
//! - Supports multi-entry WGSL modules (multiple `@compute`, `@vertex`, and `@fragment` entry
//!   points sharing struct definitions, constant tables, resources, and helper functions).
//! - Aligns `Checks::bounds`, `Checks::loops`, and `Checks::int_div` with WGSL rules so browser
//!   translators (Tint/Dawn, Naga, WebKit) add minimal extra runtime guards, and under
//!   `Checks::exact` materializes float arithmetic operations into separate `let` bindings to
//!   inhibit expression-level FMA contraction.

use crate::analysis::{
    self, entry_name, is_sized, named, nesting, scalar_name, storage_format_name, vector_name,
    vector_name_opt, wgsl_helper_suffix, widened,
};
use crate::Checks;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use wrela_abi::manifest::Pipeline;
use wrela_ir as ir;

type R<T> = Result<T, String>;

/// A GPU module written as standard WGSL.
#[derive(Clone, Debug)]
pub struct Wgsl {
    pub text: String,
    /// Each entry point's name in `text`, in the module's order.
    pub entry_points: Vec<String>,
}

/// Writes module `m` as WGSL for pipeline `p` with `checks` written in.
pub fn write(m: &ir::Module, p: &Pipeline, checks: Checks) -> R<Wgsl> {
    write_with_options(m, p, checks, false)
}

/// Writes module `m` as WGSL with optional direct identifier/whitespace minification.
pub fn write_with_options(m: &ir::Module, p: &Pipeline, checks: Checks, minify: bool) -> R<Wgsl> {
    let mut w = Writer::new(m, p, checks, minify);
    w.module()?;
    let entry_points = w.entry_names.clone();
    Ok(Wgsl { text: w.finish(), entry_points })
}

/// Merges `modules` at IR level (deduplicating structs, constant tables, matching bindings, and
/// pure helper functions via [`ir::merge::merge_modules`]) and emits one standard multi-entry
/// WGSL module directly. Returns `(wgsl_text, entry_points_per_input_module, override_id_maps)`.
pub fn emit_merged(
    modules: &[&ir::Module],
    checks: Checks,
    minify: bool,
) -> R<(String, Vec<Vec<String>>, Vec<HashMap<u32, u32>>)> {
    if modules.is_empty() {
        return Ok((String::new(), Vec::new(), Vec::new()));
    }
    let merged = ir::merge::merge_modules(modules);
    let dummy = Pipeline::hand_written("merged", wrela_abi::manifest::Stage::Compute { entry: String::new(), workgroup_size: [1, 1, 1] }, Vec::new(), Vec::new());
    let mut w = Writer::new(&merged.module, &dummy, checks, minify);
    w.module()?;
    let all_emitted = w.entry_names.clone();
    let mut per_mod = Vec::with_capacity(merged.entry_points.len());
    let mut cursor = 0usize;
    for eps in &merged.entry_points {
        let end = cursor + eps.len();
        per_mod.push(all_emitted[cursor..end].to_vec());
        cursor = end;
    }
    Ok((w.finish(), per_mod, merged.override_ids))
}

/// Strips `enable subgroups;\n` when targeting naga 30 (which supports WGSL subgroup builtins
/// natively but does not yet parse the `enable subgroups;` directive). Emitted `.wgsl` files keep
/// the standard W3C directive for Chrome/Dawn, Safari, and future naga releases.
pub fn strip_naga30_subgroups_enable(wgsl: &str) -> std::borrow::Cow<'_, str> {
    if wgsl.contains("enable subgroups;\n") {
        std::borrow::Cow::Owned(wgsl.replace("enable subgroups;\n", ""))
    } else {
        std::borrow::Cow::Borrowed(wgsl)
    }
}

// ---- names ---------------------------------------------------------------------------------------

const MOST_NESTING: usize = 64;

// ---- helpers -------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Helper {
    /// Safe integer division (`div`, `signed`) for scalar or vector type `ty`.
    Div(String, bool),
    /// Safe integer remainder (`rem`, `signed`) for scalar or vector type `ty`.
    Rem(String, bool),
    /// Clamped float-to-int conversion (`from_ty`, `to_ty`, `signed`, `half`).
    F2I(String, String, bool, bool),
}

// ---- writer --------------------------------------------------------------------------------------

fn named_opt(prefix: &str, name: &str, k: usize, minify: bool) -> String {
    if minify { format!("{prefix}{k}") } else { named(prefix, name, k) }
}

struct StructInfo {
    members: Vec<String>,
    empty: bool,
}

struct Writer<'m> {
    m: &'m ir::Module,
    _p: &'m Pipeline,
    checks: Checks,
    minify: bool,
    proofs: wrela_ir::work::Proofs,
    enable_f16: bool,
    enable_subgroups: bool,
    enable_primitive_index: bool,
    type_names: HashMap<ir::TypeId, String>,
    structs: HashMap<ir::TypeId, StructInfo>,
    type_defs: String,
    globals: String,
    overrides_out: String,
    helpers: BTreeSet<Helper>,
    constants: String,
    functions: String,
    resource_names: Vec<String>,
    override_names: Vec<String>,
    function_names: Vec<String>,
    data_names: HashMap<ir::DataId, String>,
    entry_names: Vec<String>,
}

impl<'m> Writer<'m> {
    fn new(m: &'m ir::Module, p: &'m Pipeline, checks: Checks, minify: bool) -> Self {
        let proofs = analysis::proofs(m, checks);
        let resource_names = m
            .resources
            .iter()
            .enumerate()
            .map(|(k, r)| named_opt("r", &r.name, k, minify))
            .collect();
        let override_names = m
            .overrides
            .iter()
            .enumerate()
            .map(|(k, o)| named_opt("o", &o.name, k, minify))
            .collect();
        let function_names = m
            .functions
            .iter()
            .enumerate()
            .map(|(k, f)| if minify { format!("F{k}") } else { named("f", &f.name, k) })
            .collect();
        let mut enable_f16 = false;
        for (_, d) in m.types.iter() {
            if matches!(
                d,
                ir::TypeDef::Scalar(ir::Scalar::F16) | ir::TypeDef::Vector(ir::Scalar::F16, _)
            ) {
                enable_f16 = true;
                break;
            }
        }
        let mut enable_subgroups = false;
        let mut enable_primitive_index = false;
        for e in &m.entry_points {
            for b in &e.inputs {
                match b {
                    ir::BuiltinInput::SubgroupInvocationId | ir::BuiltinInput::SubgroupSize => {
                        enable_subgroups = true;
                    }
                    ir::BuiltinInput::PrimitiveIndex => {
                        enable_primitive_index = true;
                    }
                    _ => {}
                }
            }
        }
        if !enable_subgroups {
            for f in &m.functions {
                ir::visit::walk(&f.body, &mut |s| {
                    if matches!(s.expr(), Some(ir::Expr::Subgroup(..))) {
                        enable_subgroups = true;
                    }
                });
                if enable_subgroups {
                    break;
                }
            }
        }
        Self {
            m,
            _p: p,
            checks,
            minify,
            proofs,
            enable_f16,
            enable_subgroups,
            enable_primitive_index,
            type_names: HashMap::new(),
            structs: HashMap::new(),
            type_defs: String::new(),
            globals: String::new(),
            overrides_out: String::new(),
            helpers: BTreeSet::new(),
            constants: String::new(),
            functions: String::new(),
            resource_names,
            override_names,
            function_names,
            data_names: HashMap::new(),
            entry_names: Vec::new(),
        }
    }

    fn module(&mut self) -> R<()> {
        // Emit pipeline-overridable constants (`@id(k) override ...`).
        for i in 0..self.m.overrides.len() {
            let o = &self.m.overrides[i];
            let name = self.override_names[i].clone();
            let ty = self.ty(o.ty)?;
            let def = literal(&o.default)?;
            let _ = writeln!(self.overrides_out, "@id({}) override {name}: {ty} = {def};", o.id);
        }
        // Emit module-scope resource declarations (only those actually referenced by reachable code).
        let uses = analysis::resource_uses(self.m);
        let mut used_resources: BTreeSet<usize> = BTreeSet::new();
        for e in &self.m.entry_points {
            used_resources.extend(uses[e.function.index()].iter().copied());
        }
        for r in used_resources {
            self.write_resource(r)?;
        }
        // Emit helper functions (callees before callers).
        for f in analysis::helpers(self.m) {
            let func = &self.m.functions[f.index()];
            let mut fw = FunctionWriter::new(self, func, f, None)?;
            let text = fw.write()?;
            self.functions.push_str(&text);
        }
        // Emit entry points in module order.
        for e in &self.m.entry_points {
            let func = &self.m.functions[e.function.index()];
            let mut fw = FunctionWriter::new(self, func, e.function, Some(e))?;
            let text = fw.write()?;
            self.functions.push_str(&text);
        }
        Ok(())
    }

    fn write_resource(&mut self, r: usize) -> R<()> {
        let res = &self.m.resources[r];
        let name = self.resource_names[r].clone();
        let b = res.binding;
        match res.kind {
            ir::ResourceKind::Uniform { storage: false } => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(self.globals, "@group(0) @binding({b}) var<uniform> {name}: {ty};");
            }
            ir::ResourceKind::Uniform { storage: true } => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(
                    self.globals,
                    "@group(0) @binding({b}) var<storage, read> {name}: {ty};"
                );
            }
            ir::ResourceKind::StorageRead => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(
                    self.globals,
                    "@group(0) @binding({b}) var<storage, read> {name}: array<{ty}>;"
                );
            }
            ir::ResourceKind::StorageReadWrite => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(
                    self.globals,
                    "@group(0) @binding({b}) var<storage, read_write> {name}: array<{ty}>;"
                );
            }
            ir::ResourceKind::Private => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(self.globals, "var<private> {name}: {ty};");
            }
            ir::ResourceKind::Workgroup => {
                let ty = self.ty(res.ty)?;
                let _ = writeln!(self.globals, "var<workgroup> {name}: {ty};");
            }
            ir::ResourceKind::Texture { depth, dim, format } => {
                let tex_ty = if depth {
                    match dim {
                        ir::TexDim::D2 => "texture_depth_2d".to_string(),
                        ir::TexDim::D2Array => "texture_depth_2d_array".to_string(),
                        ir::TexDim::Cube => "texture_depth_cube".to_string(),
                        ir::TexDim::D3 => return Err("internal: 3D depth texture in WGSL".into()),
                    }
                } else {
                    let s = scalar_name(ir::texel_scalar(format))?;
                    match dim {
                        ir::TexDim::D2 => format!("texture_2d<{s}>"),
                        ir::TexDim::D2Array => format!("texture_2d_array<{s}>"),
                        ir::TexDim::Cube => format!("texture_cube<{s}>"),
                        ir::TexDim::D3 => format!("texture_3d<{s}>"),
                    }
                };
                let _ = writeln!(self.globals, "@group(0) @binding({b}) var {name}: {tex_ty};");
            }
            ir::ResourceKind::StorageTexture { dim, format } => {
                let fmt = storage_format_name(format)?;
                let stex_ty = match dim {
                    ir::TexDim::D2 => format!("texture_storage_2d<{fmt}, write>"),
                    ir::TexDim::D2Array => format!("texture_storage_2d_array<{fmt}, write>"),
                    ir::TexDim::D3 => format!("texture_storage_3d<{fmt}, write>"),
                    ir::TexDim::Cube => {
                        return Err("internal: cube storage texture in WGSL".into());
                    }
                };
                let _ = writeln!(self.globals, "@group(0) @binding({b}) var {name}: {stex_ty};");
            }
            ir::ResourceKind::Sampler { comparison } => {
                let smp_ty = if comparison { "sampler_comparison" } else { "sampler" };
                let _ = writeln!(self.globals, "@group(0) @binding({b}) var {name}: {smp_ty};");
            }
        }
        Ok(())
    }

    fn ty(&mut self, t: ir::TypeId) -> R<String> {
        if let Some(name) = self.type_names.get(&t) {
            return Ok(name.clone());
        }
        if let Some(u) = analysis::unit_enum(&self.m.types, t) {
            let name = match u {
                analysis::UnitEnum::Bool => "bool",
                analysis::UnitEnum::Tag => "u32",
            }
            .to_string();
            self.type_names.insert(t, name.clone());
            return Ok(name);
        }
        let name = match self.m.types.get(t) {
            ir::TypeDef::Scalar(s) => scalar_name(*s)?.to_string(),
            ir::TypeDef::Vector(s, n) => vector_name_opt(*s, *n, self.minify)?,
            ir::TypeDef::Matrix(c, r) => format!("mat{c}x{r}<f32>"),
            ir::TypeDef::Atomic(s) => format!("atomic<{}>", scalar_name(*s)?),
            ir::TypeDef::Array(e, n) => {
                let et = self.ty(*e)?;
                format!("array<{et}, {n}>")
            }
            ir::TypeDef::RuntimeArray(e) => {
                let et = self.ty(*e)?;
                format!("array<{et}>")
            }
            ir::TypeDef::Struct { name, fields } => {
                let sname = named_opt("S", name, t.0 as usize, self.minify);
                let mut members = Vec::with_capacity(fields.len());
                let mut def = format!("struct {sname} {{\n");
                let empty = fields.is_empty();
                if empty {
                    def.push_str("_pad: u32,\n");
                } else {
                    for (k, (fname, fty)) in fields.iter().enumerate() {
                        let ft = self.ty(*fty)?;
                        let mname = named_opt("m", fname, k, self.minify);
                        let _ = writeln!(def, "{mname}: {ft},");
                        members.push(mname);
                    }
                }
                def.push_str("}\n");
                self.type_defs.push_str(&def);
                self.structs.insert(t, StructInfo { members, empty });
                sname
            }
            ir::TypeDef::Enum { name, variants, .. } => {
                let sname = named_opt("E", name, t.0 as usize, self.minify);
                let mut members = Vec::new();
                let mut def = format!("struct {sname} {{\n");
                def.push_str("m0_tag: u32,\n");
                members.push("m0_tag".to_string());
                for (vk, (vname, payload)) in variants.iter().enumerate() {
                    let Some(pt) = payload else { continue };
                    let pty = self.ty(*pt)?;
                    let mname = named_opt("v", vname, vk, self.minify);
                    let _ = writeln!(def, "{mname}: {pty},");
                    members.push(mname);
                }
                def.push_str("}\n");
                self.type_defs.push_str(&def);
                self.structs.insert(t, StructInfo { members, empty: false });
                sname
            }
            ir::TypeDef::Run(_) | ir::TypeDef::Ptr(_) => {
                return Err("internal: CPU-only type in GPU code".into());
            }
        };
        self.type_names.insert(t, name.clone());
        Ok(name)
    }

    fn member_name(&mut self, t: ir::TypeId, member: usize) -> R<String> {
        let _ = self.ty(t)?;
        self.structs
            .get(&t)
            .and_then(|s| s.members.get(member))
            .cloned()
            .ok_or_else(|| format!("internal: missing member {member} of struct type {}", t.0))
    }

    fn struct_construct(&mut self, t: ir::TypeId, values: &[String]) -> R<String> {
        let name = self.ty(t)?;
        let empty = self.structs.get(&t).is_some_and(|s| s.empty);
        if empty {
            Ok(format!("{name}(0u)"))
        } else {
            Ok(format!("{name}({})", values.join(", ")))
        }
    }

    fn data(&mut self, d: ir::DataId) -> R<String> {
        if let Some(name) = self.data_names.get(&d) {
            return Ok(name.clone());
        }
        let item = &self.m.data[d.index()];
        let name = named_opt("d", &item.name, d.index(), self.minify);
        let ty = self.ty(item.ty)?;
        let val = self.const_value(item.ty, &item.value)?;
        // `var<private>` allows dynamic runtime indexing in WGSL across naga, Tint, and WebKit.
        let _ = writeln!(self.constants, "var<private> {name}: {ty} = {val};");
        self.data_names.insert(d, name.clone());
        Ok(name)
    }

    fn const_value(&mut self, t: ir::TypeId, v: &ir::ConstValue) -> R<String> {
        match v {
            ir::ConstValue::Scalar(c) => literal(c),
            ir::ConstValue::Parts(parts) => {
                let ty = self.ty(t)?;
                let mut texts = Vec::with_capacity(parts.len());
                match self.m.types.get(t) {
                    ir::TypeDef::Struct { fields, .. } => {
                        for ((_, ft), p) in fields.iter().zip(parts) {
                            texts.push(self.const_value(*ft, p)?);
                        }
                        self.struct_construct(t, &texts)
                    }
                    ir::TypeDef::Vector(s, _) => {
                        let st = self.m.types.lookup(&ir::TypeDef::Scalar(*s));
                        for p in parts {
                            let s_val = match p {
                                ir::ConstValue::Scalar(c) => literal(c)?,
                                _ => {
                                    let st = st.ok_or("internal: vector scalar type")?;
                                    self.const_value(st, p)?
                                }
                            };
                            texts.push(s_val);
                        }
                        Ok(format!("{ty}({})", texts.join(", ")))
                    }
                    ir::TypeDef::Matrix(_, r) => {
                        let col = self
                            .m
                            .types
                            .lookup(&ir::TypeDef::Vector(ir::Scalar::F32, *r))
                            .ok_or("internal: matrix column type")?;
                        for p in parts {
                            texts.push(self.const_value(col, p)?);
                        }
                        Ok(format!("{ty}({})", texts.join(", ")))
                    }
                    ir::TypeDef::Array(e, _) => {
                        for p in parts {
                            texts.push(self.const_value(*e, p)?);
                        }
                        Ok(format!("{ty}({})", texts.join(", ")))
                    }
                    _ => Err("internal: unexpected ConstValue::Parts type".into()),
                }
            }
            ir::ConstValue::Variant(k, payload) => {
                if let Some(u) = analysis::unit_enum(&self.m.types, t) {
                    let tag = self.m.types.tag(t, *k);
                    return Ok(match u {
                        analysis::UnitEnum::Bool => {
                            if tag != 0 { "true" } else { "false" }.to_string()
                        }
                        analysis::UnitEnum::Tag => format!("{tag}u"),
                    });
                }
                let ir::TypeDef::Enum { variants, .. } = self.m.types.get(t) else {
                    return Err("internal: variant constant of non-enum".into());
                };
                let mut vals = vec![format!("{}u", self.m.types.tag(t, *k))];
                for (vk, (_, pt)) in variants.iter().enumerate() {
                    let Some(pt) = pt else { continue };
                    if vk == *k as usize
                        && let Some(p) = payload
                    {
                        vals.push(self.const_value(*pt, p)?);
                    } else {
                        vals.push(format!("{}()", self.ty(*pt)?));
                    }
                }
                self.struct_construct(t, &vals)
            }
            ir::ConstValue::Bytes(_) | ir::ConstValue::Addr(_) => {
                Err("internal: CPU-only constant in GPU code".into())
            }
        }
    }

    fn helper_defs(&self) -> String {
        let mut out = String::new();
        for h in &self.helpers {
            match h {
                Helper::Div(ty, signed) => {
                    let suf = wgsl_helper_suffix(ty);
                    if *signed {
                        let _ = writeln!(
                            out,
                            "fn _w_div_{suf}(a: {ty}, b: {ty}) -> {ty} {{\nlet z = {ty}(0i);\nlet one = {ty}(1i);\nlet min_v = {ty}(-2147483647i - 1i);\nlet neg_one = {ty}(-1i);\nreturn a / select(b, one, (b == z) | ((a == min_v) & (b == neg_one)));\n}}"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "fn _w_div_{suf}(a: {ty}, b: {ty}) -> {ty} {{\nlet z = {ty}(0u);\nlet one = {ty}(1u);\nreturn a / select(b, one, b == z);\n}}"
                        );
                    }
                }
                Helper::Rem(ty, signed) => {
                    let suf = wgsl_helper_suffix(ty);
                    if *signed {
                        let _ = writeln!(
                            out,
                            "fn _w_rem_{suf}(a: {ty}, b: {ty}) -> {ty} {{\nlet z = {ty}(0i);\nlet one = {ty}(1i);\nlet min_v = {ty}(-2147483647i - 1i);\nlet neg_one = {ty}(-1i);\nlet bad = (b == z) | ((a == min_v) & (b == neg_one));\nreturn select(a % select(b, one, bad), z, bad);\n}}"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "fn _w_rem_{suf}(a: {ty}, b: {ty}) -> {ty} {{\nlet z = {ty}(0u);\nlet one = {ty}(1u);\nlet bad = b == z;\nreturn select(a % select(b, one, bad), z, bad);\n}}"
                        );
                    }
                }
                Helper::F2I(from, to, signed, half) => {
                    let suf = format!("{}_{}", wgsl_helper_suffix(from), wgsl_helper_suffix(to));
                    let (lo, hi) = match (*signed, *half) {
                        (true, false) => ("-2147483648.0f", "2147483520.0f"),
                        (false, false) => ("0.0f", "4294967040.0f"),
                        (true, true) => ("-65504.0h", "65504.0h"),
                        (false, true) => ("0.0h", "65504.0h"),
                    };
                    let _ = writeln!(
                        out,
                        "fn _w_f2i_{suf}(v: {from}) -> {to} {{\nreturn {to}(clamp(v, {from}({lo}), {from}({hi})));\n}}"
                    );
                }
            }
        }
        out
    }

    fn finish(self) -> String {
        let mut out = String::new();
        if self.enable_f16 {
            out.push_str("enable f16;\n");
        }
        if self.enable_subgroups {
            out.push_str("enable subgroups;\n");
        }
        if self.enable_primitive_index {
            out.push_str("enable primitive_index;\n");
        }
        out.push_str(&self.overrides_out);
        out.push_str(&self.type_defs);
        out.push_str(&self.globals);
        out.push_str(&self.constants);
        out.push_str(&self.helper_defs());
        if self.functions.contains("_w_f32b(") { out.push_str("fn _w_f32b(u: u32) -> f32 { return bitcast<f32>(u); }\n"); }
        if self.functions.contains("_w_f16b(") { out.push_str("fn _w_f16b(u: u32) -> f16 { return bitcast<vec2<f16>>(u).x; }\n"); }
        out.push_str(&self.functions);
        if self.minify { analysis::compact_wgsl(&out) } else { out }
    }
}

// ---- literals ------------------------------------------------------------------------------------

fn literal(c: &ir::Const) -> R<String> {
    Ok(match c {
        ir::Const::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        ir::Const::I32(x) => {
            if *x == i32::MIN {
                "(-2147483647i - 1i)".to_string()
            } else {
                format!("{x}i")
            }
        }
        ir::Const::U32(x) => format!("{x}u"),
        ir::Const::F32(x) => f32_literal(*x),
        ir::Const::F16(x) => half_literal(half::f16::from_f32(*x)),
        other => return Err(format!("internal: `{}` constant in GPU code", other.scalar().name())),
    })
}

fn f32_literal(x: f32) -> String {
    let bits = x.to_bits();
    if !x.is_finite() { return format!("_w_f32b({bits:#010x}u)"); }
    if bits == 0x8000_0000 || (bits & 0x7FFF_FFFF) != 0 && x.is_subnormal() { return format!("bitcast<f32>({bits:#010x}u)"); }
    let s = format!("{x:?}");
    if s.contains('.') || s.contains('e') || s.contains('E') { format!("{s}f") } else { format!("{s}.0f") }
}

fn half_literal(h: half::f16) -> String {
    let bits = h.to_bits();
    let x = h.to_f32();
    let is_subnormal = ((bits >> 10) & 0x1F) == 0 && (bits & 0x3FF) != 0;
    if !x.is_finite() { return format!("_w_f16b({:#010x}u)", u32::from(bits)); }
    if bits == 0x8000 || is_subnormal { return format!("bitcast<vec2<f16>>({:#010x}u).x", u32::from(bits)); }
    let s = format!("{x:?}");
    if s.contains('.') || s.contains('e') || s.contains('E') { format!("{s}h") } else { format!("{s}.0h") }
}

// ---- function writer -----------------------------------------------------------------------------

#[derive(Clone)]
struct Val {
    text: String,
    atom: bool,
}

fn atom(text: String) -> Val {
    Val { text, atom: true }
}

fn compound(text: String) -> Val {
    Val { text, atom: false }
}

fn written_at_each_use(e: &ir::Expr) -> bool {
    matches!(e, ir::Expr::Const(_) | ir::Expr::Zero(_) | ir::Expr::Extract(..))
}

/// True when `e` performs a floating-point arithmetic operation that under `Checks::exact` should
/// be materialized into its own `let` binding rather than inlined into a compound expression
/// (preventing expression-level `(a * b) + c` contraction).
fn is_exact_float_op(e: &ir::Expr, types: &ir::Types, t: ir::TypeId) -> bool {
    let is_float = matches!(
        types.get(t),
        ir::TypeDef::Scalar(ir::Scalar::F32 | ir::Scalar::F16)
            | ir::TypeDef::Vector(ir::Scalar::F32 | ir::Scalar::F16, _)
            | ir::TypeDef::Matrix(..)
    );
    is_float
        && matches!(
            e,
            ir::Expr::Binary(
                ir::BinOp::Add | ir::BinOp::Sub | ir::BinOp::Mul | ir::BinOp::Div | ir::BinOp::Rem,
                ..
            ) | ir::Expr::Builtin(..)
        )
}

struct FunctionWriter<'a, 'm> {
    w: &'a mut Writer<'m>,
    f: &'m ir::Function,
    _id: ir::FuncId,
    entry: Option<&'m ir::EntryPoint>,
    ranges: wrela_ir::ranges::Ranges<'m>,
    flow: wrela_ir::ranges::FlowEnv,
    vals: Vec<Option<Val>>,
    uses: Vec<u32>,
    locals: Vec<String>,
    params: Vec<String>,
    inputs: Vec<String>,
    varyings: Option<(&'m [ir::Varying], ir::TypeId)>,
    frag_out: Option<String>,
    vertex_out: Option<String>,
    position_arg: Option<String>,
    fresh: u32,
    consts: HashMap<ir::ValueId, ir::Const>,
    /// Active SSA yield destination variable names (`If::results` or `Loop` back-edge `iter_args`).
    yield_targets: Vec<Vec<String>>,
    /// Active SSA loop targets: `(iter_arg var names, result var names, has_continuing)`.
    loop_targets: Vec<(Vec<String>, Vec<String>, bool)>,
    defs: Vec<Option<&'m ir::Expr>>,
    hoisted_len_limits: BTreeSet<usize>,
    in_top_block: bool,
    dirty_locals: Vec<bool>,
}

impl<'a, 'm> FunctionWriter<'a, 'm> {
    fn new(
        w: &'a mut Writer<'m>,
        f: &'m ir::Function,
        id: ir::FuncId,
        entry: Option<&'m ir::EntryPoint>,
    ) -> R<Self> {
        let mut uses = vec![0u32; f.values.len()];
        ir::visit::walk(&f.body, &mut |s| {
            s.for_each_value(&mut |v| uses[v.index()] += 1);
        });
        let minify = w.minify;
        let locals = f
            .locals
            .iter()
            .enumerate()
            .map(|(k, l)| named_opt("l", &l.name, k, minify))
            .collect();
        let params = f
            .params
            .iter()
            .enumerate()
            .map(|(k, p)| named_opt("p", &p.name, k, minify))
            .collect();
        Ok(Self {
            w,
            f,
            _id: id,
            entry,
            ranges: wrela_ir::ranges::Ranges::new(f),
            flow: wrela_ir::ranges::FlowEnv::new(),
            vals: vec![None; f.values.len()],
            uses,
            locals,
            params,
            inputs: Vec::new(),
            varyings: None,
            frag_out: None,
            vertex_out: None,
            position_arg: None,
            fresh: 0,
            consts: ir::counted::constants(f),
            yield_targets: Vec::new(),
            loop_targets: Vec::new(),
            defs: analysis::value_defs(f),
            hoisted_len_limits: BTreeSet::new(),
            in_top_block: true,
            dirty_locals: vec![false; f.locals.len()],
        })
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.fresh += 1;
        format!("{stem}_{}", self.fresh)
    }

    fn write(&mut self) -> R<String> {
        let mut header = String::new();
        match self.entry {
            None => self.helper_signature(&mut header)?,
            Some(e) => self.entry_signature(e, &mut header)?,
        }
        let mut text = String::new();
        for (k, l) in self.f.locals.iter().enumerate() {
            let ty = self.w.ty(l.ty)?;
            let _ = writeln!(text, "var {}: {ty} = {ty}();", self.locals[k]);
        }
        let body = &self.f.body;
        self.block(body, &mut text)?;
        if let Some(ir::Stmt::Trap) = body.last() {
            self.return_zero(&mut text)?;
        }
        let mut out = header;
        for &r in &self.hoisted_len_limits {
            let _ = writeln!(out, "let _bl{r}: u32 = arrayLength(&{}) - 1u;", self.w.resource_names[r]);
        }
        out.push_str(&text);
        out.push_str("}\n");
        Ok(out)
    }

    fn helper_signature(&mut self, out: &mut String) -> R<()> {
        let mut args = Vec::new();
        for (k, p) in self.f.params.iter().enumerate() {
            if p.by_ref {
                return Err("internal: a place passed to a called GPU function".into());
            }
            args.push(format!("{}: {}", self.params[k], self.w.ty(p.ty)?));
        }
        let ret = match self.f.ret {
            Some(r) => format!(" -> {}", self.w.ty(r)?),
            None => String::new(),
        };
        let name = self.w.function_names[self._id.index()].clone();
        let _ = writeln!(out, "fn {name}({}){ret} {{", args.join(", "));
        Ok(())
    }

    fn entry_signature(&mut self, e: &'m ir::EntryPoint, out: &mut String) -> R<()> {
        let name = entry_name(&e.name);
        self.w.entry_names.push(name.clone());
        let mut args = Vec::new();
        let in_varyings = |b: &ir::BuiltinInput| {
            *b == ir::BuiltinInput::Position
                && matches!(e.stage, ir::Stage::Fragment { varyings: Some(_), .. })
        };
        for (i, b) in e.inputs.iter().enumerate() {
            use ir::BuiltinInput as B;
            let arg = format!("in_{i}");
            self.inputs.push(arg.clone());
            if in_varyings(b) {
                continue;
            }
            let (attr, ty) = match b {
                B::GlobalInvocationId => ("global_invocation_id", "vec3<u32>"),
                B::LocalInvocationId => ("local_invocation_id", "vec3<u32>"),
                B::WorkgroupId => ("workgroup_id", "vec3<u32>"),
                B::NumWorkgroups => ("num_workgroups", "vec3<u32>"),
                B::VertexIndex => ("vertex_index", "u32"),
                B::InstanceIndex => ("instance_index", "u32"),
                B::PrimitiveIndex => ("primitive_index", "u32"),
                B::Position => ("position", "vec4<f32>"),
                B::SubgroupInvocationId => ("subgroup_invocation_id", "u32"),
                B::SubgroupSize => ("subgroup_size", "u32"),
            };
            args.push(format!("@builtin({attr}) {arg}: {ty}"));
        }
        let mut ret = String::new();
        let stage_attr = match &e.stage {
            ir::Stage::Compute { workgroup_size: [x, y, z] } => {
                let [wx, wy, wz] = wrela_ir::pgo::Wprof::load_active()
                    .and_then(|prof| prof.preferred_workgroup(&name, [*x, *y, *z]))
                    .unwrap_or([*x, *y, *z]);
                format!("@compute @workgroup_size({wx}u, {wy}u, {wz}u)\n")
            }
            ir::Stage::Vertex { varyings } => {
                let rt = self.f.ret.ok_or("internal: a vertex shader with no output")?;
                let out_name = format!("{name}_Out");
                self.varying_struct(&out_name, varyings, rt, true)?;
                self.varyings = Some((varyings, rt));
                self.vertex_out = Some(out_name.clone());
                ret = format!(" -> {out_name}");
                "@vertex\n".to_string()
            }
            ir::Stage::Fragment { varyings, outputs, depth } => {
                if let Some((vt, map)) = varyings {
                    let in_name = format!("{name}_In");
                    let has_pos = map.iter().any(|v| v.position);
                    self.varying_struct(&in_name, map, *vt, true)?;
                    args.insert(0, format!("varyings: {in_name}"));
                    if let Some(pk) = map.iter().position(|v| v.position) {
                        self.position_arg = Some(format!("varyings.v{pk}"));
                    } else if !has_pos
                        && e.inputs.iter().any(|b| *b == ir::BuiltinInput::Position)
                    {
                        args.insert(1, "@builtin(position) frag_pos: vec4<f32>".to_string());
                        self.position_arg = Some("frag_pos".to_string());
                    }
                    self.varyings = Some((map, *vt));
                }
                if !outputs.is_empty() || depth.is_some() {
                    let out_name = format!("{name}_Out");
                    let mut def = format!("struct {out_name} {{\n");
                    for (loc, c) in outputs.iter().enumerate() {
                        let ty = vector_name(c.scalar, 4)?;
                        let _ = writeln!(def, "@location({loc}) c{loc}: {ty},");
                    }
                    if depth.is_some() {
                        def.push_str("@builtin(frag_depth) depth: f32,\n");
                    }
                    def.push_str("}\n");
                    self.w.type_defs.push_str(&def);
                    self.frag_out = Some(out_name.clone());
                    ret = format!(" -> {out_name}");
                }
                "@fragment\n".to_string()
            }
        };
        let _ = writeln!(out, "{stage_attr}fn {name}({}){ret} {{", args.join(", "));
        Ok(())
    }

    fn varying_struct(
        &mut self,
        name: &str,
        map: &[ir::Varying],
        t: ir::TypeId,
        include_position: bool,
    ) -> R<()> {
        let mut def = format!("struct {name} {{\n");
        let mut loc = 0u32;
        for (k, v) in map.iter().enumerate() {
            if v.position && !include_position {
                continue;
            }
            let pt = self.w.m.types.part_at(t, &v.path).ok_or("internal: a varying's path")?;
            let ty = self.w.ty(pt)?;
            if v.position {
                let _ = writeln!(def, "@builtin(position) v{k}: {ty},");
            } else {
                let is_int = self
                    .w
                    .m
                    .types
                    .element_scalar(pt)
                    .is_some_and(|s| s.is_int());
                let interp = if v.flat || is_int { " @interpolate(flat)" } else { "" };
                let _ = writeln!(def, "@location({loc}){interp} v{k}: {ty},");
                loc += 1;
            }
        }
        def.push_str("}\n");
        self.w.type_defs.push_str(&def);
        Ok(())
    }

    fn val(&self, v: ir::ValueId) -> R<&Val> {
        self.vals
            .get(v.index())
            .and_then(Option::as_ref)
            .ok_or_else(|| format!("internal: v{} has no WGSL expression", v.0))
    }

    fn operand(&self, v: ir::ValueId) -> R<String> {
        let val = self.val(v)?;
        Ok(if val.atom { val.text.clone() } else { format!("({})", val.text) })
    }

    fn arg(&self, v: ir::ValueId) -> R<String> {
        Ok(self.val(v)?.text.clone())
    }

    fn ty_of(&self, v: ir::ValueId) -> ir::TypeId {
        self.f.value_ty(v)
    }

    fn scalar_of(&self, v: ir::ValueId) -> Option<ir::Scalar> {
        self.w.m.types.element_scalar(self.ty_of(v))
    }

    fn numeric_like(&self, t: ir::TypeId, s: ir::Scalar) -> R<String> {
        match self.w.m.types.get(t) {
            ir::TypeDef::Vector(_, n) => vector_name_opt(s, *n, self.w.minify),
            _ => Ok(scalar_name(s)?.to_string()),
        }
    }

    fn const_int(&self, v: ir::ValueId) -> Option<i64> {
        analysis::const_int(&self.consts, v)
    }

    // ---- statements ----

    fn block(&mut self, b: &[ir::Stmt], out: &mut String) -> R<()> {
        for s in b {
            self.stmt(s, out)?;
        }
        Ok(())
    }

    fn stmt(&mut self, s: &ir::Stmt, out: &mut String) -> R<()> {
        match s {
            ir::Stmt::Let(v, e) => {
                self.flow.record_let(&self.w.m.types, self.f, *v, e);
                let t = self.f.value_ty(*v);
                let text = self.value(*v, e, out)?;
                if self.uses[v.index()] == 0 {
                    let exchanged =
                        matches!(e, ir::Expr::Atomic(ir::AtomicOp::CompareExchange, ..));
                    if e.has_effect() && !exchanged {
                        let _ = writeln!(out, "_ = {};", text.text);
                    }
                } else if analysis::pure(e)
                    && !(self.w.checks.exact && is_exact_float_op(e, &self.w.m.types, t))
                    && (self.uses[v.index()] <= 1 || written_at_each_use(e))
                    && nesting(&text.text) <= MOST_NESTING
                {
                    self.vals[v.index()] = Some(text);
                } else {
                    let name = format!("v{}", v.0);
                    let ty = self.w.ty(t)?;
                    if self.w.minify {
                        let _ = writeln!(out, "let {name}={};", text.text);
                    } else {
                        let _ = writeln!(out, "let {name}: {ty} = {};", text.text);
                    }
                    self.vals[v.index()] = Some(atom(name));
                }
            }
            ir::Stmt::Eval(e) => match e {
                ir::Expr::Call(g, args) => {
                    let call = self.call(*g, args)?;
                    if self.w.m.functions[g.index()].ret.is_some() {
                        let _ = writeln!(out, "_ = {call};");
                    } else {
                        let _ = writeln!(out, "{call};");
                    }
                }
                ir::Expr::Host(..) => return Err("GPU code can't record GPU work".into()),
                ir::Expr::Mem(..) => return Err("GPU code can't use raw memory".into()),
                ir::Expr::Barrier => out.push_str("workgroupBarrier();\n"),
                ir::Expr::Discard => out.push_str("discard;\n"),
                ir::Expr::Atomic(op, p, args) => {
                    if let Some(text) = self.atomic(*op, p, args, None, out)? {
                        let _ = writeln!(out, "_ = {text};");
                    }
                }
                ir::Expr::TextureStore(tex, args) => self.texture_store(*tex, args, out)?,
                _ => {}
            },
            ir::Stmt::Store(p, v) => {
                self.flow.record_store(&self.w.m.types, self.f, p, *v);
                if let ir::PlaceRoot::Local(l) = p.root {
                    let redundant_zero = self.in_top_block
                        && p.path.is_empty()
                        && !self.dirty_locals[l.index()]
                        && matches!(self.defs[v.index()], Some(ir::Expr::Zero(_)));
                    self.dirty_locals[l.index()] = true;
                    if redundant_zero {
                        return Ok(());
                    }
                }
                let (place, atomic, bool_tag) = self.place(p)?;
                let value = self.arg(*v)?;
                if atomic {
                    let _ = writeln!(out, "atomicStore(&{place}, {value});");
                } else if bool_tag {
                    let _ = writeln!(out, "{place} = ({value} != 0u);");
                } else {
                    let _ = writeln!(out, "{place} = {value};");
                }
            }
            ir::Stmt::If { cond, then, else_, results } => {
                self.in_top_block = false;
                if let Some(sw) = analysis::match_switch(
                    &self.w.m.types, self.f, &self.defs, &self.consts, &self.uses,
                    *cond, then, else_, results,
                ) {
                    let scrut = self.arg(sw.scrutinee)?;
                    let saved = self.flow.clone();
                    let _ = writeln!(out, "switch ({scrut}) {{");
                    for (keys, arm) in &sw.arms {
                        let _ = writeln!(out, "case {}: {{", analysis::switch_case_labels(keys, sw.scalar));
                        self.flow = saved.clone();
                        self.block(arm, out)?;
                        out.push_str("}\n");
                    }
                    out.push_str("default: {\n");
                    self.flow = saved.clone();
                    self.block(sw.default, out)?;
                    out.push_str("}\n}\n");
                    self.flow = saved;
                    self.flow.havoc_written(self.w.m, then);
                    self.flow.havoc_written(self.w.m, else_);
                    return Ok(());
                }
                let c = self.arg(*cond)?;
                let saved = self.flow.clone();
                let mut res_vars = Vec::with_capacity(results.len());
                for &r in results {
                    let rname = self.fresh("r");
                    let ty = self.w.ty(self.f.value_ty(r))?;
                    let _ = writeln!(out, "var {rname}: {ty};");
                    res_vars.push(rname);
                }
                self.yield_targets.push(res_vars.clone());
                let _ = writeln!(out, "if ({c}) {{");
                self.flow.narrow_cond(&self.w.m.types, self.f, *cond, true);
                self.block(then, out)?;
                let after_then = self.flow.clone();
                self.flow = saved.clone();
                if !else_.is_empty() {
                    out.push_str("} else {\n");
                    self.flow.narrow_cond(&self.w.m.types, self.f, *cond, false);
                    self.block(else_, out)?;
                } else {
                    self.flow.narrow_cond(&self.w.m.types, self.f, *cond, false);
                }
                let after_else = self.flow.clone();
                out.push_str("}\n");
                self.yield_targets.pop();
                for (&r, rname) in results.iter().zip(res_vars) {
                    self.vals[r.index()] = Some(atom(rname));
                }
                let then_exits = wrela_ir::ranges::always_exits(then);
                let else_exits = wrela_ir::ranges::always_exits(else_);
                if then_exits && !else_exits {
                    self.flow = after_else;
                } else if else_exits && !then_exits {
                    self.flow = after_then;
                } else {
                    self.flow = saved;
                    self.flow.havoc_written(self.w.m, then);
                    self.flow.havoc_written(self.w.m, else_);
                }
            }
            ir::Stmt::Loop { iter_args, body, continuing, results } => {
                self.in_top_block = false;
                let mut iter_vars = Vec::with_capacity(iter_args.len());
                for &(init, param) in iter_args {
                    let iname = self.fresh("ia");
                    let ty = self.w.ty(self.f.value_ty(param))?;
                    let init_txt = self.arg(init)?;
                    let _ = writeln!(out, "var {iname}: {ty} = {init_txt};");
                    self.vals[param.index()] = Some(atom(iname.clone()));
                    iter_vars.push(iname);
                }
                let mut res_vars = Vec::with_capacity(results.len());
                for &r in results {
                    let rname = self.fresh("lr");
                    let ty = self.w.ty(self.f.value_ty(r))?;
                    let _ = writeln!(out, "var {rname}: {ty};");
                    res_vars.push(rname);
                }
                let has_cont = !continuing.is_empty();
                self.loop_targets.push((iter_vars.clone(), res_vars.clone(), has_cont));
                let ind = if iter_args.is_empty() && results.is_empty() {
                    self.flow.detect_loop_induction(&self.w.m.types, self.f, body, continuing)
                } else {
                    None
                };
                let ssa_ind = self.flow.detect_ssa_loop_induction(
                    &self.w.m.types,
                    self.f,
                    iter_args,
                    body,
                    continuing,
                );
                let canonical = self.try_canonical_for(body, continuing, ind.as_ref());
                let canonical_ssa = if canonical.is_none() && !has_cont && results.is_empty() {
                    self.try_canonical_ssa_for(iter_args, body, ssa_ind.as_ref())
                } else {
                    None
                };
                self.flow.havoc_written(self.w.m, body);
                self.flow.havoc_written(self.w.m, continuing);
                let saved = self.flow.clone();
                if let Some((loc, range, _)) = &ind {
                    self.flow.set_local_int(*loc, *range);
                }
                if let Some((_, param, range, _)) = &ssa_ind {
                    self.flow.set_val_int(*param, *range);
                }
                if let Some((loc, bound_lit, step_lit, guard_idx)) = canonical {
                    let lname = self.locals[loc.index()].clone();
                    let _ = writeln!(out, "for (; {lname} < {bound_lit}; {lname} += {step_lit}) {{");
                    // Re-emit any pure `Let`s before the exit guard that the body may use,
                    // skipping the exit comparison/negation if unused below.
                    for s in &body[..guard_idx] {
                        if let ir::Stmt::Let(v, e) = s {
                            self.flow.record_let(&self.w.m.types, self.f, *v, e);
                            let t = self.f.value_ty(*v);
                            let text = self.value(*v, e, out)?;
                            if self.uses[v.index()] > 0 {
                                if analysis::pure(e)
                                    && !(self.w.checks.exact
                                        && is_exact_float_op(e, &self.w.m.types, t))
                                    && (self.uses[v.index()] <= 1 || written_at_each_use(e))
                                    && nesting(&text.text) <= MOST_NESTING
                                {
                                    self.vals[v.index()] = Some(text);
                                } else {
                                    let name = format!("v{}", v.0);
                                    let ty = self.w.ty(t)?;
                                    if self.w.minify {
                                        let _ = writeln!(out, "let {name}={};", text.text);
                                    } else {
                                        let _ = writeln!(out, "let {name}: {ty} = {};", text.text);
                                    }
                                    self.vals[v.index()] = Some(atom(name));
                                }
                            }
                        }
                    }
                    if let ir::Stmt::If { cond, .. } = &body[guard_idx] {
                        self.flow.narrow_cond(&self.w.m.types, self.f, *cond, false);
                    }
                    self.block(&body[guard_idx + 1..], out)?;
                    out.push_str("}\n");
                } else if let Some((iter_idx, bound_lit, step_lit, guard_idx)) = canonical_ssa {
                    let iname = iter_vars[iter_idx].clone();
                    let _ = writeln!(out, "for (; {iname} < {bound_lit}; {iname} += {step_lit}) {{");
                    for s in &body[..guard_idx] {
                        if let ir::Stmt::Let(v, e) = s {
                            self.flow.record_let(&self.w.m.types, self.f, *v, e);
                            let t = self.f.value_ty(*v);
                            let text = self.value(*v, e, out)?;
                            if self.uses[v.index()] > 0 {
                                if analysis::pure(e)
                                    && !(self.w.checks.exact
                                        && is_exact_float_op(e, &self.w.m.types, t))
                                    && (self.uses[v.index()] <= 1 || written_at_each_use(e))
                                    && nesting(&text.text) <= MOST_NESTING
                                {
                                    self.vals[v.index()] = Some(text);
                                } else {
                                    let name = format!("v{}", v.0);
                                    let ty = self.w.ty(t)?;
                                    if self.w.minify {
                                        let _ = writeln!(out, "let {name}={};", text.text);
                                    } else {
                                        let _ = writeln!(out, "let {name}: {ty} = {};", text.text);
                                    }
                                    self.vals[v.index()] = Some(atom(name));
                                }
                            }
                        }
                    }
                    if let ir::Stmt::If { cond, .. } = &body[guard_idx] {
                        self.flow.narrow_cond(&self.w.m.types, self.f, *cond, false);
                    }
                    // Emit body excluding the final `Yield` (and parallel-copy non-induction `iter_args`).
                    let body_end = body.len().saturating_sub(1);
                    self.block(&body[guard_idx + 1..body_end], out)?;
                    if let Some(ir::Stmt::Yield(vs)) = body.last()
                        && iter_vars.len() > 1
                    {
                        let mut rem_dsts = Vec::with_capacity(iter_vars.len() - 1);
                        let mut rem_srcs = Vec::with_capacity(iter_vars.len() - 1);
                        for (k, (dst, &src)) in iter_vars.iter().zip(vs).enumerate() {
                            if k != iter_idx {
                                rem_dsts.push(dst.clone());
                                rem_srcs.push(src);
                            }
                        }
                        self.emit_parallel_copy(&rem_dsts, &rem_srcs, out)?;
                    }
                    out.push_str("}\n");
                } else {
                    let bound = (self.w.checks.loops && !self.w.proofs.ends(body))
                        .then(|| self.fresh("lb"));
                    if let Some(b) = &bound {
                        let _ = writeln!(out, "var {b}: vec2<u32> = vec2<u32>({}u);", u32::MAX);
                    }
                    out.push_str("loop {\n");
                    if let Some(b) = &bound {
                        let _ = writeln!(
                            out,
                            "if (all({b} == vec2<u32>(0u))) {{ break; }}\n{b} = {b} - vec2<u32>(select(0u, 1u, {b}.y == 0u), 1u);"
                        );
                    }
                    if !has_cont {
                        self.yield_targets.push(iter_vars.clone());
                    }
                    self.block(body, out)?;
                    if !has_cont {
                        self.yield_targets.pop();
                    }
                    if has_cont {
                        out.push_str("continuing {\n");
                        self.yield_targets.push(iter_vars);
                        self.block(continuing, out)?;
                        self.yield_targets.pop();
                        out.push_str("}\n");
                    }
                    out.push_str("}\n");
                }
                self.loop_targets.pop();
                for (&r, rname) in results.iter().zip(res_vars) {
                    self.vals[r.index()] = Some(atom(rname));
                }
                self.flow = saved;
            }
            ir::Stmt::Yield(vs) => {
                if !vs.is_empty()
                    && let Some(dsts) = self.yield_targets.last().cloned()
                {
                    self.emit_parallel_copy(&dsts, vs, out)?;
                }
            }
            ir::Stmt::Break(vs) => {
                if !vs.is_empty()
                    && let Some((_, res_vars, _)) = self.loop_targets.last().cloned()
                {
                    self.emit_parallel_copy(&res_vars, vs, out)?;
                }
                out.push_str("break;\n");
            }
            ir::Stmt::Continue(vs) => {
                if !vs.is_empty()
                    && let Some((iter_vars, _, has_cont)) = self.loop_targets.last().cloned()
                    && !has_cont
                {
                    self.emit_parallel_copy(&iter_vars, vs, out)?;
                }
                out.push_str("continue;\n");
            }
            ir::Stmt::Return(v) => match v {
                Some(v) => self.return_value(*v, out)?,
                None => out.push_str("return;\n"),
            },
            ir::Stmt::At(_) => {}
            ir::Stmt::Trap => self.return_zero(out)?,
        }
        Ok(())
    }

    fn emit_parallel_copy(
        &mut self,
        dsts: &[String],
        srcs: &[ir::ValueId],
        out: &mut String,
    ) -> R<()> {
        let mut pending: Vec<(&str, ir::ValueId, String)> = Vec::with_capacity(dsts.len());
        for (dst, &src) in dsts.iter().zip(srcs) {
            let s = self.arg(src)?;
            if s != *dst {
                pending.push((dst.as_str(), src, s));
            }
        }
        if pending.is_empty() {
            return Ok(());
        }
        if pending.len() == 1 {
            let (dst, _, s) = &pending[0];
            let _ = writeln!(out, "{dst} = {s};");
            return Ok(());
        }
        // Emit any assignment whose destination is not referenced by another remaining RHS
        // directly. This eliminates `pc_` temporaries for `If::results`, `Loop::results`, and
        // acyclic `Loop::iter_args` while preserving exact simultaneous SSA semantics.
        loop {
            let mut progressed = false;
            let mut i = 0;
            while i < pending.len() {
                let dst = pending[i].0;
                let read_by_other = pending
                    .iter()
                    .enumerate()
                    .any(|(j, (_, _, rhs))| j != i && analysis::expr_mentions_ident(rhs, dst));
                if !read_by_other {
                    let (dst, _, s) = pending.remove(i);
                    let _ = writeln!(out, "{dst} = {s};");
                    progressed = true;
                } else {
                    i += 1;
                }
            }
            if !progressed || pending.is_empty() {
                break;
            }
        }
        if pending.is_empty() {
            return Ok(());
        }
        // Remaining entries form a true swap cycle (e.g. `(a, b) -> (b, a)`): snapshot their RHS
        // expressions into temporaries before assigning.
        let mut tmps = Vec::with_capacity(pending.len());
        for (_, src, s) in &pending {
            let tname = self.fresh("pc");
            if self.w.minify {
                let _ = writeln!(out, "let {tname}={s};");
            } else {
                let ty = self.w.ty(self.f.value_ty(*src))?;
                let _ = writeln!(out, "let {tname}: {ty} = {s};");
            }
            tmps.push(tname);
        }
        for ((dst, _, _), tmp) in pending.iter().zip(tmps) {
            let _ = writeln!(out, "{dst} = {tmp};");
        }
        Ok(())
    }

    fn call(&mut self, g: ir::FuncId, args: &[ir::Arg]) -> R<String> {
        let mut texts = Vec::with_capacity(args.len());
        for a in args {
            match a {
                ir::Arg::Value(v) => texts.push(self.arg(*v)?),
                ir::Arg::Place(_) => {
                    return Err("internal: a place passed to a called GPU function".into());
                }
            }
        }
        Ok(format!("{}({})", self.w.function_names[g.index()], texts.join(", ")))
    }

    fn return_zero(&mut self, out: &mut String) -> R<()> {
        if let Some(name) = self.frag_out.clone().or(self.vertex_out.clone()) {
            let _ = writeln!(out, "return {name}();");
        } else if let Some(r) = self.f.ret {
            let ty = self.w.ty(r)?;
            let _ = writeln!(out, "return {ty}();");
        } else {
            out.push_str("return;\n");
        }
        Ok(())
    }

    fn return_value(&mut self, v: ir::ValueId, out: &mut String) -> R<()> {
        let value = self.arg(v)?;
        if let Some(name) = self.frag_out.clone() {
            let Some(ir::EntryPoint { stage: ir::Stage::Fragment { outputs, depth, .. }, .. }) =
                self.entry
            else {
                return Err("internal: a fragment output outside a fragment shader".into());
            };
            let tmp = self.fresh("_ret");
            let ty = self.w.ty(self.ty_of(v))?;
            let _ = writeln!(out, "let {tmp}: {ty} = {value};");
            let mut parts = Vec::new();
            for c in outputs {
                let (part, _) = self.part_text(&tmp, self.ty_of(v), &c.path)?;
                parts.push(widened(&part, c)?);
            }
            if let Some(path) = depth {
                parts.push(self.part_text(&tmp, self.ty_of(v), path)?.0);
            }
            let _ = writeln!(out, "return {name}({});", parts.join(", "));
            return Ok(());
        }
        if let (Some(name), Some((map, _))) = (self.vertex_out.clone(), self.varyings) {
            let tmp = self.fresh("_ret");
            let ty = self.w.ty(self.ty_of(v))?;
            let _ = writeln!(out, "let {tmp}: {ty} = {value};");
            let mut parts = Vec::new();
            for var in map {
                parts.push(self.part_text(&tmp, self.ty_of(v), &var.path)?.0);
            }
            let _ = writeln!(out, "return {name}({});", parts.join(", "));
            return Ok(());
        }
        if self.entry.is_some()
            && matches!(self.entry.unwrap().stage, ir::Stage::Fragment { .. })
            && self.frag_out.is_none()
        {
            out.push_str("return;\n");
            return Ok(());
        }
        let _ = writeln!(out, "return {value};");
        Ok(())
    }

    fn part_text(&mut self, base: &str, t: ir::TypeId, path: &[u32]) -> R<(String, ir::TypeId)> {
        let mut text = base.to_string();
        let mut t = t;
        for &k in path {
            match self.w.m.types.get(t) {
                ir::TypeDef::Enum { .. }
                    if let Some(u) = analysis::unit_enum(&self.w.m.types, t) =>
                {
                    let next = self.w.m.types.part(t, k).ok_or("internal: a varying's path")?;
                    if u == analysis::UnitEnum::Bool {
                        text = format!("u32({text})");
                    }
                    t = next;
                }
                ir::TypeDef::Struct { .. } | ir::TypeDef::Enum { .. } => {
                    let member = self.w.m.types.gpu_member(t, k);
                    let mname = self.w.member_name(t, member as usize)?;
                    let next = self.w.m.types.part(t, k).ok_or("internal: a varying's path")?;
                    text = format!("{text}.{mname}");
                    t = next;
                }
                ir::TypeDef::Matrix(..) => {
                    text = format!("{text}[{k}]");
                    t = self.w.m.types.part(t, k).ok_or("internal: a varying's path")?;
                }
                _ => return Err("internal: a varying's path".into()),
            }
        }
        Ok((text, t))
    }

    // ---- places ----

    /// Detects canonical counted ascending loops over Structured SSA `iter_args`
    /// (`for (; ia < N; ia += 1u)`), preserving translator-provable bounded loop headers after
    /// `ssa::promote_to_ssa`.
    fn try_canonical_ssa_for(
        &self,
        iter_args: &[(ir::ValueId, ir::ValueId)],
        body: &[ir::Stmt],
        ssa_ind: Option<&(usize, ir::ValueId, wrela_ir::ranges::IntRange, Option<ir::PlaceRoot>)>,
    ) -> Option<(usize, String, &'static str, usize)> {
        let &(iter_idx, param, range, _) = ssa_ind?;
        if iter_idx >= iter_args.len() || !matches!(body.last(), Some(ir::Stmt::Yield(_))) {
            return None;
        }
        let scalar = self.w.m.types.as_scalar(self.f.value_ty(param))?;
        if !matches!(scalar, ir::Scalar::U32 | ir::Scalar::I32) {
            return None;
        }
        let mut cmp_defs: HashMap<ir::ValueId, (ir::BinOp, ir::ValueId, ir::ValueId)> =
            HashMap::new();
        let mut not_defs: HashMap<ir::ValueId, ir::ValueId> = HashMap::new();
        for (idx, s) in body.iter().enumerate() {
            match s {
                ir::Stmt::At(_) => {}
                ir::Stmt::Let(v, e) => match e {
                    ir::Expr::Binary(op, a, b) if op.is_comparison() => {
                        cmp_defs.insert(*v, (*op, *a, *b));
                    }
                    ir::Expr::Unary(ir::UnOp::Not, x) => {
                        not_defs.insert(*v, *x);
                    }
                    _ if e.only_computes() => {}
                    _ => return None,
                },
                ir::Stmt::If { cond, then, else_, results }
                    if results.is_empty()
                        && then.len() == 1
                        && matches!(then[0], ir::Stmt::Break(_))
                        && else_.is_empty() =>
                {
                    let is_lt_guard = |c: ir::ValueId, negated: bool| -> Option<i128> {
                        let &(op, a, b) = cmp_defs.get(&c)?;
                        let expected_op = if negated { ir::BinOp::Lt } else { ir::BinOp::Ge };
                        if op == expected_op && a == param {
                            let rb = self.flow.int_of(&self.w.m.types, self.f, b)?;
                            if rb.lo == rb.hi && rb.hi == range.hi {
                                return Some(rb.hi);
                            }
                        }
                        None
                    };
                    let bound = not_defs
                        .get(cond)
                        .and_then(|&inner| is_lt_guard(inner, true))
                        .or_else(|| is_lt_guard(*cond, false))?;
                    let bound_lit = match scalar {
                        ir::Scalar::U32 => format!("{}u", u32::try_from(bound).ok()?),
                        ir::Scalar::I32 => format!("{}i", i32::try_from(bound).ok()?),
                        _ => return None,
                    };
                    let step_lit = if scalar == ir::Scalar::U32 { "1u" } else { "1i" };
                    return Some((iter_idx, bound_lit, step_lit, idx));
                }
                _ => return None,
            }
        }
        None
    }

    /// Detects canonical counted ascending loops (`for (; l < N; l += 1u)`) with a constant upper
    /// bound proven by [`FlowEnv`], allowing WGSL translators (Tint/Naga) to omit infinite-loop
    /// instrumentation overhead.
    fn try_canonical_for(
        &self,
        body: &[ir::Stmt],
        continuing: &[ir::Stmt],
        ind: Option<&(ir::LocalId, wrela_ir::ranges::IntRange, Option<ir::PlaceRoot>)>,
    ) -> Option<(ir::LocalId, String, &'static str, usize)> {
        let (loc, range, _) = ind?;
        // Ensure `range.hi` is a constant upper bound matching the exit guard.
        let scalar = self.w.m.types.as_scalar(self.f.locals[loc.index()].ty)?;
        if !matches!(scalar, ir::Scalar::U32 | ir::Scalar::I32) {
            return None;
        }
        // Only rewrite when `continuing` has solely pure `let`s and the single increment store.
        let mut stores = 0usize;
        for s in continuing {
            match s {
                ir::Stmt::Let(_, e) if e.only_computes() || matches!(e, ir::Expr::Load(_)) => {}
                ir::Stmt::Store(ir::Place { root: ir::PlaceRoot::Local(l), path }, _)
                    if *l == *loc && path.is_empty() =>
                {
                    stores += 1;
                }
                ir::Stmt::At(_) => {}
                _ => return None,
            }
        }
        if stores != 1 {
            return None;
        }
        // Find the top-of-body exit guard `if cond { break; }` preceded only by pure `let`s.
        let mut guard_idx = None;
        let mut loaded_loc: HashMap<ir::ValueId, ir::LocalId> = HashMap::new();
        let mut cmp_defs: HashMap<ir::ValueId, (ir::BinOp, ir::ValueId, ir::ValueId)> =
            HashMap::new();
        let mut not_defs: HashMap<ir::ValueId, ir::ValueId> = HashMap::new();
        for (idx, s) in body.iter().enumerate() {
            match s {
                ir::Stmt::At(_) => {}
                ir::Stmt::Let(v, e) => {
                    match e {
                        ir::Expr::Load(ir::Place { root: ir::PlaceRoot::Local(l), path })
                            if path.is_empty() =>
                        {
                            loaded_loc.insert(*v, *l);
                        }
                        ir::Expr::Binary(op, a, b) if op.is_comparison() => {
                            cmp_defs.insert(*v, (*op, *a, *b));
                        }
                        ir::Expr::Unary(ir::UnOp::Not, x) => {
                            not_defs.insert(*v, *x);
                        }
                        _ if e.only_computes() => {}
                        _ => return None,
                    }
                }
                ir::Stmt::If { cond, then, else_, results }
                    if results.is_empty()
                        && then.len() == 1
                        && matches!(then[0], ir::Stmt::Break(_))
                        && else_.is_empty() =>
                {
                    // Check that `cond` is `!(loc < N)` or `loc >= N` for constant `N == range.hi`.
                    let is_lt_guard = |c: ir::ValueId, negated: bool| -> Option<i128> {
                        let &(op, a, b) = cmp_defs.get(&c)?;
                        let expected_op = if negated { ir::BinOp::Lt } else { ir::BinOp::Ge };
                        if op == expected_op && loaded_loc.get(&a) == Some(loc) {
                            let rb = self.flow.int_of(&self.w.m.types, self.f, b)?;
                            if rb.lo == rb.hi && rb.hi == range.hi {
                                return Some(rb.hi);
                            }
                        }
                        None
                    };
                    let bound = not_defs
                        .get(cond)
                        .and_then(|&inner| is_lt_guard(inner, true))
                        .or_else(|| is_lt_guard(*cond, false))?;
                    let bound_lit = match scalar {
                        ir::Scalar::U32 => format!("{}u", u32::try_from(bound).ok()?),
                        ir::Scalar::I32 => format!("{}i", i32::try_from(bound).ok()?),
                        _ => return None,
                    };
                    let step_lit = if scalar == ir::Scalar::U32 { "1u" } else { "1i" };
                    guard_idx = Some((idx, bound_lit, step_lit));
                    break;
                }
                _ => return None,
            }
        }
        let (idx, bound_lit, step_lit) = guard_idx?;
        Some((*loc, bound_lit, step_lit, idx))
    }

    fn index_text(
        &mut self,
        i: ir::ValueId,
        len: Option<u32>,
        sized_buf: Option<usize>,
    ) -> R<String> {
        let text = self.arg(i)?;
        if !self.w.checks.bounds {
            return Ok(text);
        }
        if let (Some(n), Some(k)) = (len, self.const_int(i))
            && (0..i64::from(n)).contains(&k)
        {
            return Ok(text);
        }
        if let Some(n) = len {
            let proven = self.w.proofs.in_range(self.f, i, n)
                || self.flow.in_const_bounds(&self.w.m.types, self.f, i, n);
            if proven {
                // For power-of-two arrays, emit `u32(i) & (N - 1)u` so browser WGSL translators
                // (Tint/Naga) statically prove in-bounds without inserting a `min()` clamp.
                if n.is_power_of_two() && n > 1 {
                    return Ok(format!("(u32({text}) & {}u)", n - 1));
                }
                return Ok(text);
            }
        }
        if let Some(r) = sized_buf
            && self.flow.in_storage_bounds(
                &self.w.m.types,
                self.f,
                i,
                &ir::PlaceRoot::Resource(ir::ResourceId(r as u32)),
            )
        {
            return Ok(text);
        }
        let limit = match (len, sized_buf) {
            (Some(n), _) => format!("{}u", n - 1),
            (None, Some(r)) => {
                self.hoisted_len_limits.insert(r);
                format!("_bl{r}")
            }
            (None, None) => return Err("internal: an index with no length".into()),
        };
        Ok(format!("min(u32({text}), {limit})"))
    }

    fn place(&mut self, p: &ir::Place) -> R<(String, bool, bool)> {
        let m = self.w.m;
        let (mut text, mut t, mut sized) = match &p.root {
            ir::PlaceRoot::Local(l) => {
                (self.locals[l.index()].clone(), Some(self.f.locals[l.index()].ty), None)
            }
            ir::PlaceRoot::Param(i) => {
                (self.params[*i as usize].clone(), Some(self.f.params[*i as usize].ty), None)
            }
            ir::PlaceRoot::Resource(r) => {
                let res = &m.resources[r.index()];
                let name = self.w.resource_names[r.index()].clone();
                if is_sized(res) {
                    (name, None, Some((r.index(), res.ty)))
                } else {
                    (name, Some(res.ty), None)
                }
            }
            ir::PlaceRoot::Data(d) => {
                let name = self.w.data(*d)?;
                (name, Some(m.data[d.index()].ty), None)
            }
            ir::PlaceRoot::Ptr(_) => {
                return Err(
                    "projections returned from functions aren't supported on the GPU".into()
                );
            }
        };
        let mut bool_tag = false;
        for proj in &p.path {
            match (proj, t) {
                (ir::Proj::Index(i), None) => {
                    let (r, elem) = sized.take().ok_or("internal: a place's type")?;
                    let index = self.index_text(*i, None, Some(r))?;
                    text = format!("{text}[{index}]");
                    t = Some(elem);
                }
                (ir::Proj::Field(k), Some(pt)) => {
                    if let Some(u) = analysis::unit_enum(&m.types, pt) {
                        debug_assert_eq!(*k, 0);
                        bool_tag = u == analysis::UnitEnum::Bool;
                        t = m.proj_ty(pt, proj);
                    } else {
                        let member = m.types.gpu_member(pt, *k);
                        let mname = self.w.member_name(pt, member as usize)?;
                        text = format!("{text}.{mname}");
                        t = m.proj_ty(pt, proj);
                    }
                }
                (ir::Proj::Comp(c), Some(pt)) => {
                    text = format!("{text}.{}", ["x", "y", "z", "w"][*c as usize]);
                    t = m.proj_ty(pt, proj);
                }
                (ir::Proj::Index(i), Some(pt)) => {
                    let len = m.types.index_len(pt);
                    let index = self.index_text(*i, len, None)?;
                    text = format!("{text}[{index}]");
                    t = m.proj_ty(pt, proj);
                }
                _ => return Err("internal: a place's type".into()),
            }
        }
        let atomic = t.is_some_and(|t| matches!(m.types.get(t), ir::TypeDef::Atomic(_)));
        Ok((text, atomic, bool_tag))
    }

    // ---- expressions ----

    fn value(&mut self, v: ir::ValueId, e: &ir::Expr, out: &mut String) -> R<Val> {
        let t = self.f.value_ty(v);
        let m = self.w.m;
        Ok(match e {
            ir::Expr::Const(c) => {
                let text = literal(c)?;
                if text.starts_with('-') || text.starts_with('(') {
                    compound(text)
                } else {
                    atom(text)
                }
            }
            ir::Expr::Zero(t) => match analysis::unit_enum(&m.types, *t) {
                Some(analysis::UnitEnum::Bool) => atom("false".into()),
                Some(analysis::UnitEnum::Tag) => atom("0u".into()),
                None => atom(format!("{}()", self.w.ty(*t)?)),
            },
            ir::Expr::Param(i) => {
                if let (
                    Some((map, vt)),
                    Some(ir::EntryPoint { stage: ir::Stage::Fragment { .. }, .. }),
                ) = (self.varyings, self.entry)
                {
                    let mut path = Vec::new();
                    atom(self.rebuild(map, vt, &mut path)?)
                } else {
                    atom(self.params[*i as usize].clone())
                }
            }
            ir::Expr::Override(i) => atom(
                self.w
                    .override_names
                    .get(*i as usize)
                    .cloned()
                    .ok_or("internal: a missing override")?,
            ),
            ir::Expr::EntryInput(i) => {
                let arg = match (self.entry, self.position_arg.clone()) {
                    (Some(e), Some(position))
                        if e.inputs.get(*i as usize) == Some(&ir::BuiltinInput::Position) =>
                    {
                        position
                    }
                    _ => self
                        .inputs
                        .get(*i as usize)
                        .cloned()
                        .ok_or("internal: a missing entry input")?,
                };
                match m.types.get(t) {
                    ir::TypeDef::Struct { fields, .. } if fields.len() == 3 => {
                        let vals = vec![
                            format!("{arg}.x"),
                            format!("{arg}.y"),
                            format!("{arg}.z"),
                        ];
                        atom(self.w.struct_construct(t, &vals)?)
                    }
                    ir::TypeDef::Struct { .. } => atom(self.w.struct_construct(t, &[arg])?),
                    _ => atom(arg),
                }
            }
            ir::Expr::Load(p) => {
                let (place, atomic, bool_tag) = self.place(p)?;
                if atomic {
                    atom(format!("atomicLoad(&{place})"))
                } else if bool_tag {
                    atom(format!("u32({place})"))
                } else {
                    atom(place)
                }
            }
            ir::Expr::ArrayLength(p) => match &p.root {
                ir::PlaceRoot::Resource(r) if is_sized(&m.resources[r.index()]) => {
                    atom(format!("arrayLength(&{})", self.w.resource_names[r.index()]))
                }
                _ => return Err("internal: the length of something not a sized buffer".into()),
            },
            ir::Expr::Texture(op, tex, sampler, args) => {
                self.texture(*op, *tex, *sampler, args, out)?
            }
            ir::Expr::Atomic(op, p, args) => {
                let text = self
                    .atomic(*op, p, args, Some(t), out)?
                    .ok_or("internal: an atomic's value")?;
                atom(text)
            }
            ir::Expr::Barrier => return Err("internal: a barrier's value".into()),
            ir::Expr::Subgroup(op, args) => self.subgroup(*op, args)?,
            ir::Expr::TextureStore(..) => return Err("internal: a texel write's value".into()),
            ir::Expr::Discard => return Err("internal: a discard's value".into()),
            ir::Expr::Call(g, args) => {
                if m.functions[g.index()].ret.is_none() {
                    return Err(
                        "internal: a call's value from a function that returns nothing".into()
                    );
                }
                atom(self.call(*g, args)?)
            }
            ir::Expr::Construct(ty, parts) => {
                let texts = parts.iter().map(|p| self.arg(*p)).collect::<R<Vec<_>>>()?;
                match m.types.get(*ty) {
                    ir::TypeDef::Struct { .. } => atom(self.w.struct_construct(*ty, &texts)?),
                    _ => {
                        let name = self.w.ty(*ty)?;
                        atom(format!("{name}({})", texts.join(", ")))
                    }
                }
            }
            ir::Expr::Extract(x, i) => {
                let xt = self.ty_of(*x);
                let base = self.operand(*x)?;
                match m.types.get(xt) {
                    ir::TypeDef::Enum { .. }
                        if let Some(u) = analysis::unit_enum(&m.types, xt) =>
                    {
                        debug_assert_eq!(*i, 0);
                        match u {
                            analysis::UnitEnum::Bool => atom(format!("u32({base})")),
                            analysis::UnitEnum::Tag => atom(base),
                        }
                    }
                    ir::TypeDef::Struct { .. } | ir::TypeDef::Enum { .. } => {
                        let member = m.types.gpu_member(xt, *i);
                        let mname = self.w.member_name(xt, member as usize)?;
                        atom(format!("{base}.{mname}"))
                    }
                    ir::TypeDef::Vector(..) => {
                        atom(format!("{base}.{}", ["x", "y", "z", "w"][*i as usize]))
                    }
                    ir::TypeDef::Matrix(..) | ir::TypeDef::Array(..) => {
                        atom(format!("{base}[{i}]"))
                    }
                    _ => return Err("internal: a part of a value that has none".into()),
                }
            }
            ir::Expr::Variant(et, k, payload) => {
                if let Some(u) = analysis::unit_enum(&m.types, *et) {
                    let tag = m.types.tag(*et, *k);
                    return Ok(atom(match u {
                        analysis::UnitEnum::Bool => {
                            if tag != 0 { "true" } else { "false" }.into()
                        }
                        analysis::UnitEnum::Tag => format!("{tag}u"),
                    }));
                }
                let ir::TypeDef::Enum { variants, .. } = m.types.get(*et) else {
                    return Err("internal: a variant of a type that isn't an enum".into());
                };
                let mut values = vec![format!("{}u", m.types.tag(*et, *k))];
                for (vk, (_, p)) in variants.iter().enumerate() {
                    let Some(pt) = p else { continue };
                    values.push(match payload {
                        Some(x) if vk == *k as usize => self.arg(*x)?,
                        _ => format!("{}()", self.w.ty(*pt)?),
                    });
                }
                atom(self.w.struct_construct(*et, &values)?)
            }
            ir::Expr::ExtractDyn(x, i) => {
                let xt = self.ty_of(*x);
                let index = self.index_text(*i, m.types.index_len(xt), None)?;
                // WGSL requires an array value to live in a `var` for dynamic indexing.
                if matches!(m.types.get(xt), ir::TypeDef::Array(..)) {
                    let tmp = self.fresh("_arr");
                    let ty = self.w.ty(xt)?;
                    let base = self.arg(*x)?;
                    let _ = writeln!(out, "var {tmp}: {ty} = {base};");
                    atom(format!("{tmp}[{index}]"))
                } else {
                    let base = self.operand(*x)?;
                    atom(format!("{base}[{index}]"))
                }
            }
            ir::Expr::Splat(x, n) => {
                let s = m
                    .types
                    .as_scalar(self.ty_of(*x))
                    .ok_or("internal: a splat of a non-scalar")?;
                atom(format!("{}({})", vector_name_opt(s, *n, self.w.minify)?, self.arg(*x)?))
            }
            ir::Expr::Swizzle(x, comps) => {
                let pattern: String =
                    comps.iter().map(|c| ["x", "y", "z", "w"][*c as usize]).collect();
                atom(format!("{}.{pattern}", self.operand(*x)?))
            }
            ir::Expr::Convert(x, s) => {
                let from = self.scalar_of(*x).ok_or("internal: a conversion of a non-number")?;
                let xt = self.ty_of(*x);
                let to = self.numeric_like(xt, *s)?;
                let signed = *s == ir::Scalar::I32;
                let lo_bound = if signed { -2147483648.0 } else { -0.999 };
                let hi_bound = if signed { 2147483520.0 } else { 4294967040.0 };
                let bounded = from.is_float()
                    && matches!(s, ir::Scalar::I32 | ir::Scalar::U32)
                    && (self.ranges.within(*x, lo_bound, hi_bound)
                        || self
                            .flow
                            .float_of(*x)
                            .is_some_and(|(a, b)| a >= lo_bound && b <= hi_bound));
                if from.is_float() && matches!(s, ir::Scalar::I32 | ir::Scalar::U32) && !bounded {
                    let from_name = self.numeric_like(xt, from)?;
                    let half = from == ir::Scalar::F16;
                    let suf = format!(
                        "{}_{}",
                        wgsl_helper_suffix(&from_name),
                        wgsl_helper_suffix(&to)
                    );
                    self.w.helpers.insert(Helper::F2I(from_name, to, signed, half));
                    atom(format!("_w_f2i_{suf}({})", self.arg(*x)?))
                } else {
                    atom(format!("{to}({})", self.arg(*x)?))
                }
            }
            ir::Expr::Bitcast(x, s) => {
                let to = self.numeric_like(self.ty_of(*x), *s)?;
                atom(format!("bitcast<{to}>({})", self.arg(*x)?))
            }
            ir::Expr::Select { cond, if_true, if_false } => {
                // WGSL `select(false_val, true_val, cond)` only supports scalars and vectors.
                let is_sv = matches!(
                    m.types.get(t),
                    ir::TypeDef::Scalar(_) | ir::TypeDef::Vector(..)
                ) || analysis::unit_enum(&m.types, t).is_some();
                if is_sv {
                    atom(format!(
                        "select({}, {}, {})",
                        self.arg(*if_false)?,
                        self.arg(*if_true)?,
                        self.arg(*cond)?
                    ))
                } else {
                    let tmp = self.fresh("_sel");
                    let ty = self.w.ty(t)?;
                    let c = self.arg(*cond)?;
                    let tv = self.arg(*if_true)?;
                    let fv = self.arg(*if_false)?;
                    let _ = writeln!(
                        out,
                        "var {tmp}: {ty};\nif ({c}) {{ {tmp} = {tv}; }} else {{ {tmp} = {fv}; }}"
                    );
                    atom(tmp)
                }
            }
            ir::Expr::Unary(op, x) => {
                let xt = self.ty_of(*x);
                match (op, m.types.get(xt)) {
                    (ir::UnOp::Neg, ir::TypeDef::Matrix(..)) => {
                        compound(format!("{} * -1.0f", self.operand(*x)?))
                    }
                    (ir::UnOp::Neg, _) => compound(format!("-({})", self.arg(*x)?)),
                    (ir::UnOp::Not, ir::TypeDef::Scalar(ir::Scalar::Bool))
                    | (ir::UnOp::Not, ir::TypeDef::Vector(ir::Scalar::Bool, _)) => {
                        compound(format!("!({})", self.arg(*x)?))
                    }
                    (ir::UnOp::Not, _) => compound(format!("~({})", self.arg(*x)?)),
                }
            }
            ir::Expr::Binary(op, a, b) => self.binary(*op, *a, *b, t)?,
            ir::Expr::Builtin(b, args) => self.builtin(*b, args)?,
            ir::Expr::Host(..) => return Err("GPU code can't record GPU work".into()),
            ir::Expr::Mem(..) => return Err("GPU code can't use raw memory".into()),
            ir::Expr::Run(_) | ir::Expr::Addr(_) => {
                return Err("internal: a CPU-only expression in GPU code".into());
            }
        })
    }

    fn rebuild(&mut self, map: &[ir::Varying], t: ir::TypeId, path: &mut Vec<u32>) -> R<String> {
        if let Some(k) = map.iter().position(|v| v.path == *path) {
            return Ok(format!("varyings.v{k}"));
        }
        let types = &self.w.m.types;
        let n = match types.get(t) {
            ir::TypeDef::Struct { fields, .. } => fields.len() as u32,
            ir::TypeDef::Matrix(c, _) => u32::from(*c),
            _ => return Err("internal: a varying's part that no member holds".into()),
        };
        let mut parts = Vec::with_capacity(n as usize);
        for k in 0..n {
            let pt = types.part(t, k).ok_or("internal: a varying's path")?;
            path.push(k);
            parts.push(self.rebuild(map, pt, path)?);
            path.pop();
        }
        match self.w.m.types.get(t) {
            ir::TypeDef::Matrix(..) => {
                let ty = self.w.ty(t)?;
                Ok(format!("{ty}({})", parts.join(", ")))
            }
            _ => self.w.struct_construct(t, &parts),
        }
    }

    fn binary(&mut self, op: ir::BinOp, a: ir::ValueId, b: ir::ValueId, t: ir::TypeId) -> R<Val> {
        let m = self.w.m;
        let ta = self.ty_of(a);
        let scalar = self.scalar_of(a);
        let is_bool = matches!(
            m.types.get(ta),
            ir::TypeDef::Scalar(ir::Scalar::Bool) | ir::TypeDef::Vector(ir::Scalar::Bool, _)
        );
        let is_scalar_bool = matches!(m.types.get(ta), ir::TypeDef::Scalar(ir::Scalar::Bool));
        let is_int = matches!(
            m.types.get(ta),
            ir::TypeDef::Scalar(ir::Scalar::I32 | ir::Scalar::U32)
                | ir::TypeDef::Vector(ir::Scalar::I32 | ir::Scalar::U32, _)
        );
        let signed = scalar == Some(ir::Scalar::I32) && is_int;
        let (l, r) = (self.operand(a)?, self.operand(b)?);
        use ir::BinOp as B;
        let flow_safe_div = is_int && matches!(op, B::Div | B::Rem) && {
            self.flow.int_of(&m.types, self.f, b).is_some_and(|rb| {
                let nonzero = rb.lo > 0 || rb.hi < 0;
                if !nonzero {
                    return false;
                }
                if !signed {
                    return true;
                }
                // For signed i32, also avoid i32::MIN / -1.
                let not_neg_one = rb.lo > -1 || rb.hi < -1;
                let a_not_min = self
                    .flow
                    .int_of(&m.types, self.f, a)
                    .is_some_and(|ra| ra.lo > i128::from(i32::MIN));
                not_neg_one || a_not_min
            })
        };
        if is_int
            && matches!(op, B::Div | B::Rem)
            && self.w.checks.int_div
            && !self.w.proofs.safe_divisor(self.f, b)
            && !flow_safe_div
        {
            let tn = self.w.ty(t)?;
            let suf = wgsl_helper_suffix(&tn);
            let helper =
                if op == B::Div { Helper::Div(tn, signed) } else { Helper::Rem(tn, signed) };
            self.w.helpers.insert(helper);
            let name = if op == B::Div { format!("_w_div_{suf}") } else { format!("_w_rem_{suf}") };
            return Ok(atom(format!("{name}({}, {})", self.arg(a)?, self.arg(b)?)));
        }
        if matches!(op, B::Shl | B::Shr) {
            // WGSL shift amount must be u32 (or vecN<u32> matching LHS) and < 32.
            let rhs_raw = self.arg(b)?;
            let rhs_u = match (m.types.get(ta), m.types.get(self.ty_of(b))) {
                (ir::TypeDef::Vector(_, n), ir::TypeDef::Scalar(_)) => {
                    format!("vec{n}<u32>(u32({rhs_raw}) & 31u)")
                }
                (ir::TypeDef::Vector(_, n), ir::TypeDef::Vector(..)) => {
                    format!("(vec{n}<u32>({rhs_raw}) & vec{n}<u32>(31u))")
                }
                _ => {
                    if analysis::const_int(&self.consts, b).is_some_and(|k| (0..32).contains(&k)) {
                        format!("u32({rhs_raw})")
                    } else {
                        format!("(u32({rhs_raw}) & 31u)")
                    }
                }
            };
            let sym = if op == B::Shl { "<<" } else { ">>" };
            return Ok(atom(format!("({l} {sym} {rhs_u})")));
        }
        if matches!(op, B::Add | B::Sub | B::Mul | B::Div | B::Rem)
            && let (Some(ca), Some(cb)) = (self.consts.get(&a), self.consts.get(&b))
        {
            match (ca, cb) {
                (ir::Const::F32(x), ir::Const::F32(y)) => {
                    let res = match op {
                        B::Add => x + y,
                        B::Sub => x - y,
                        B::Mul => x * y,
                        B::Div => x / y,
                        B::Rem => x % y,
                        _ => unreachable!(),
                    };
                    if !res.is_finite() {
                        return Ok(atom(f32_literal(res)));
                    }
                }
                (ir::Const::F16(x), ir::Const::F16(y)) => {
                    let res = match op {
                        B::Add => x + y,
                        B::Sub => x - y,
                        B::Mul => x * y,
                        B::Div => x / y,
                        B::Rem => x % y,
                        _ => unreachable!(),
                    };
                    if !res.is_finite() {
                        return Ok(atom(half_literal(half::f16::from_f32(res))));
                    }
                }
                _ => {}
            }
        }
        if op == B::BitAnd
            && let Some((x, k, n)) = analysis::match_extract_bits(
                &m.types, self.f, &self.defs, &self.consts, &self.uses, a, b, t,
            )
        {
            return Ok(atom(format!("extractBits({}, {k}u, {n}u)", self.arg(x)?)));
        }
        if !self.w.checks.exact
            && matches!(op, B::Add | B::Sub)
            && let Some((mv, fa, fb, fc, neg_a, neg_c)) =
                analysis::match_fma(&m.types, self.f, &self.defs, &self.uses, op, a, b, t)
            && !self.val(mv)?.atom
        {
            let sa = if neg_a { format!("-({})", self.arg(fa)?) } else { self.arg(fa)? };
            let sb = self.arg(fb)?;
            let sc = if neg_c { format!("-({})", self.arg(fc)?) } else { self.arg(fc)? };
            return Ok(atom(format!("fma({sa}, {sb}, {sc})")));
        }
        let sym = match op {
            B::Add | B::WrappingAdd => "+",
            B::Sub | B::WrappingSub => "-",
            B::Mul | B::WrappingMul => "*",
            B::Div => "/",
            B::Rem => "%",
            B::Shl | B::Shr => unreachable!("handled above"),
            B::BitAnd => "&",
            B::BitOr => "|",
            B::BitXor if is_bool => "!=",
            B::BitXor => "^",
            B::And if is_scalar_bool => "&&",
            B::And => "&",
            B::Or if is_scalar_bool => "||",
            B::Or => "|",
            B::Eq => "==",
            B::Ne => "!=",
            B::Lt => "<",
            B::Le => "<=",
            B::Gt => ">",
            B::Ge => ">=",
        };
        // WGSL disambiguates `< ... , ... >` as a template argument list unless parenthesized.
        if matches!(op, B::Lt | B::Le | B::Gt | B::Ge) {
            return Ok(atom(format!("({l} {sym} {r})")));
        }
        Ok(compound(format!("{l} {sym} {r}")))
    }

    fn builtin(&mut self, b: ir::Builtin, args: &[ir::ValueId]) -> R<Val> {
        use ir::Builtin as B;
        let texts = args.iter().map(|a| self.arg(*a)).collect::<R<Vec<_>>>()?;
        let a0 = args.first().copied().ok_or("internal: a builtin with no argument")?;
        let at = self.ty_of(a0);
        let int_kind = self.scalar_of(a0);
        let call = |name: &str| atom(format!("{name}({})", texts.join(", ")));
        Ok(match b {
            B::Dpdx => call("dpdxFine"),
            B::Dpdy => call("dpdyFine"),
            B::Fwidth => call("fwidthFine"),
            B::AllEqual => {
                atom(format!("all({} == {})", self.operand(a0)?, self.operand(args[1])?))
            }
            B::CountOnes | B::LeadingZeros | B::TrailingZeros => {
                let name = match b {
                    B::CountOnes => "countOneBits",
                    B::LeadingZeros => "countLeadingZeros",
                    _ => "countTrailingZeros",
                };
                let expr = format!("{name}({})", texts[0]);
                if int_kind == Some(ir::Scalar::U32) {
                    atom(expr)
                } else {
                    let to = self.numeric_like(at, ir::Scalar::U32)?;
                    atom(format!("bitcast<{to}>({expr})"))
                }
            }
            B::Sqrt => call("sqrt"),
            B::InverseSqrt => call("inverseSqrt"),
            B::Sin => call("sin"),
            B::Cos => call("cos"),
            B::Tan => call("tan"),
            B::Asin => call("asin"),
            B::Acos => call("acos"),
            B::Atan => call("atan"),
            B::Atan2 => call("atan2"),
            B::Exp => call("exp"),
            B::Exp2 => call("exp2"),
            B::Log => call("log"),
            B::Log2 => call("log2"),
            B::Sinh => call("sinh"),
            B::Cosh => call("cosh"),
            B::Tanh => call("tanh"),
            B::Pow => call("pow"),
            B::Floor => call("floor"),
            B::Ceil => call("ceil"),
            B::Round => call("round"),
            B::Trunc => call("trunc"),
            B::Fract => call("fract"),
            B::Abs => call("abs"),
            B::Sign => call("sign"),
            B::Min => call("min"),
            B::Max => call("max"),
            B::Clamp => call("clamp"),
            B::Saturate => call("saturate"),
            B::Mix => call("mix"),
            B::Step => call("step"),
            B::Smoothstep => call("smoothstep"),
            B::Length => call("length"),
            B::Distance => call("distance"),
            B::Dot => call("dot"),
            B::Cross => call("cross"),
            B::Normalize => call("normalize"),
            B::Pack2x16Float => call("pack2x16float"),
            B::Unpack2x16Float => call("unpack2x16float"),
            B::Pack4x8Unorm => call("pack4x8unorm"),
            B::Unpack4x8Unorm => call("unpack4x8unorm"),
        })
    }

    fn atomic(
        &mut self,
        op: ir::AtomicOp,
        p: &ir::Place,
        args: &[ir::ValueId],
        want: Option<ir::TypeId>,
        out: &mut String,
    ) -> R<Option<String>> {
        use ir::AtomicOp as A;
        let m = self.w.m;
        let (place, _, _) = self.place(p)?;
        if op == A::Load {
            return Ok(Some(format!("atomicLoad(&{place})")));
        }
        let first = self.arg(*args.first().ok_or("internal: an atomic without an operand")?)?;
        if op == A::Store {
            let _ = writeln!(out, "atomicStore(&{place}, {first});");
            return Ok(None);
        }
        if op == A::CompareExchange {
            let value = self
                .arg(*args.get(1).ok_or("internal: a compare-exchange without its new value")?)?;
            let call = format!("atomicCompareExchangeWeak(&{place}, {first}, {value})");
            let Some(t) = want else { return Ok(Some(call)) };
            let tmp = self.fresh("_ce");
            let _ = writeln!(out, "let {tmp} = {call};");
            let stored =
                if m.types.field(t, 1).and_then(|b| m.types.as_scalar(b)) == Some(ir::Scalar::U32) {
                    format!("u32({tmp}.exchanged)")
                } else {
                    format!("{tmp}.exchanged")
                };
            let ctor = self.w.struct_construct(t, &[format!("{tmp}.old_value"), stored])?;
            return Ok(Some(ctor));
        }
        let fun = match op {
            A::Add => "atomicAdd",
            A::Sub => "atomicSub",
            A::Min => "atomicMin",
            A::Max => "atomicMax",
            A::And => "atomicAnd",
            A::Or => "atomicOr",
            A::Xor => "atomicXor",
            A::Exchange => "atomicExchange",
            A::Load | A::Store | A::CompareExchange => unreachable!("handled above"),
        };
        Ok(Some(format!("{fun}(&{place}, {first})")))
    }

    fn subgroup(&mut self, op: ir::SubgroupOp, args: &[ir::ValueId]) -> R<Val> {
        use ir::SubgroupOp as S;
        let x =
            self.arg(*args.first().ok_or("internal: a subgroup operation without its operand")?)?;
        let name = match op {
            S::Add => "subgroupAdd",
            S::ExclusiveAdd => "subgroupExclusiveAdd",
            S::InclusiveAdd => "subgroupInclusiveAdd",
            S::Min => "subgroupMin",
            S::Max => "subgroupMax",
            S::And => "subgroupAnd",
            S::Or => "subgroupOr",
            S::Xor => "subgroupXor",
            S::Any => "subgroupAny",
            S::All => "subgroupAll",
            S::Ballot => "subgroupBallot",
            S::BroadcastFirst => "subgroupBroadcastFirst",
            S::Shuffle => {
                let from =
                    self.arg(*args.get(1).ok_or("internal: a shuffle without its source")?)?;
                return Ok(atom(format!("subgroupShuffle({x}, {from})")));
            }
        };
        Ok(atom(format!("{name}({x})")))
    }

    fn texture(
        &mut self,
        op: ir::TextureOp,
        tex: ir::ResourceId,
        sampler: Option<ir::ResourceId>,
        args: &[ir::ValueId],
        out: &mut String,
    ) -> R<Val> {
        use ir::TextureOp as T;
        let m = self.w.m;
        let image = self.w.resource_names[tex.index()].clone();
        let (depth, dim) = match m.resources[tex.index()].kind {
            ir::ResourceKind::Texture { depth, dim, .. } => (depth, dim),
            _ => return Err("internal: a texture read of something that isn't a texture".into()),
        };
        let arg = |fw: &Self, i: usize| -> R<String> {
            fw.arg(*args.get(i).ok_or("internal: a texture read without its arguments")?)
        };
        let layer_at = if op == T::Load { dim.texel() } else { 1 };
        let layer = if dim.arrayed() && !op.is_query() { Some(arg(self, layer_at)?) } else { None };
        let rest = layer_at + usize::from(layer.is_some());
        Ok(match op {
            T::Sample
            | T::SampleLevel
            | T::SampleGrad
            | T::SampleBias
            | T::SampleCompare
            | T::SampleCompareLevel
            | T::Gather(_)
            | T::GatherCompare => {
                let s = sampler.ok_or("internal: sampling without a sampler")?;
                let smp = self.w.resource_names[s.index()].clone();
                let mut parts = Vec::new();
                if let T::Gather(c) = op
                    && !depth
                {
                    parts.push(format!("{c}u"));
                }
                parts.push(image);
                parts.push(smp);
                parts.push(arg(self, 0)?);
                if let Some(l) = &layer {
                    parts.push(l.clone());
                }
                let fun = match op {
                    T::Sample => "textureSample",
                    T::SampleLevel => {
                        let lv = arg(self, rest)?;
                        parts.push(if depth { format!("u32({lv})") } else { lv });
                        "textureSampleLevel"
                    }
                    T::SampleGrad => {
                        parts.push(arg(self, rest)?);
                        parts.push(arg(self, rest + 1)?);
                        "textureSampleGrad"
                    }
                    T::SampleBias => {
                        parts.push(arg(self, rest)?);
                        "textureSampleBias"
                    }
                    T::SampleCompare => {
                        parts.push(arg(self, rest)?);
                        "textureSampleCompare"
                    }
                    T::SampleCompareLevel => {
                        parts.push(arg(self, rest)?);
                        "textureSampleCompareLevel"
                    }
                    T::Gather(_) => "textureGather",
                    T::GatherCompare => {
                        parts.push(arg(self, rest)?);
                        "textureGatherCompare"
                    }
                    _ => unreachable!(),
                };
                atom(format!("{fun}({})", parts.join(", ")))
            }
            T::Load => {
                let n = dim.texel();
                let coords = (0..n).map(|i| arg(self, i)).collect::<R<Vec<_>>>()?;
                let level = arg(self, rest)?;
                let uvec = format!("vec{n}<u32>({})", coords.join(", "));
                if !self.w.checks.bounds {
                    let mut parts = vec![image, uvec];
                    if let Some(l) = &layer {
                        parts.push(l.clone());
                    }
                    parts.push(level);
                    return Ok(atom(format!("textureLoad({})", parts.join(", "))));
                }
                let lod = self.fresh("_lod");
                let _ = writeln!(
                    out,
                    "let {lod}: u32 = min(u32({level}), textureNumLevels({image}) - 1u);"
                );
                let c_clamped = format!("min({uvec}, textureDimensions({image}, {lod}) - vec{n}<u32>(1u))");
                let mut parts = vec![image.clone(), c_clamped];
                if let Some(l) = &layer {
                    parts.push(format!("min(u32({l}), textureNumLayers({image}) - 1u)"));
                }
                parts.push(lod);
                atom(format!("textureLoad({})", parts.join(", ")))
            }
            T::Width => atom(format!("textureDimensions({image}).x")),
            T::Height => atom(format!("textureDimensions({image}).y")),
            T::Depth => atom(format!("textureDimensions({image}).z")),
            T::Layers => atom(format!("textureNumLayers({image})")),
            T::Levels => atom(format!("textureNumLevels({image})")),
        })
    }

    fn texture_store(
        &mut self,
        tex: ir::ResourceId,
        args: &[ir::ValueId],
        out: &mut String,
    ) -> R<()> {
        let m = self.w.m;
        let image = self.w.resource_names[tex.index()].clone();
        let Some((&value, xs)) = args.split_last() else {
            return Err("internal: a texel's write without its arguments".into());
        };
        let arrayed = matches!(
            m.resources[tex.index()].kind,
            ir::ResourceKind::StorageTexture { dim, .. } if dim.arrayed()
        );
        let (xs, layer) = match (arrayed, xs.split_last()) {
            (true, Some((&l, xs))) => (xs, Some(self.arg(l)?)),
            _ => (xs, None),
        };
        let n = xs.len();
        let coords = xs.iter().map(|x| self.arg(*x)).collect::<R<Vec<_>>>()?;
        let c_expr = format!("vec{n}<u32>({})", coords.join(", "));
        let val = self.arg(value)?;
        let mut parts = vec![image.clone(), c_expr.clone()];
        if let Some(l) = &layer {
            parts.push(l.clone());
        }
        parts.push(val);
        if self.w.checks.bounds {
            let c_var = self.fresh("_tc");
            let _ = writeln!(out, "let {c_var}: vec{n}<u32> = {c_expr};");
            let mut guarded_parts = vec![image.clone(), c_var.clone()];
            let cond = if let Some(l) = &layer {
                let l_var = self.fresh("_tl");
                let _ = writeln!(out, "let {l_var}: u32 = u32({l});");
                guarded_parts.push(l_var.clone());
                format!("all({c_var} < textureDimensions({image})) && ({l_var} < textureNumLayers({image}))")
            } else {
                format!("all({c_var} < textureDimensions({image}))")
            };
            guarded_parts.push(self.arg(value)?);
            let _ = writeln!(out, "if ({cond}) {{ textureStore({}); }}", guarded_parts.join(", "));
        } else {
            let _ = writeln!(out, "textureStore({});", parts.join(", "));
        }
        Ok(())
    }
}
