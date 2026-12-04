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

use crate::{Checks, analysis};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use wrela_abi::manifest::Pipeline;
use wrela_abi::stream::TextureFormat;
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
    let mut w = Writer::new(m, p, checks);
    w.module()?;
    let entry_points = w.entry_names.clone();
    Ok(Wgsl { text: w.finish(), entry_points })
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

/// Merges multiple single-pipeline WGSL sources (emitted by [`write`]) into one multi-entry WGSL
/// module with deduplicated `enable` directives and shared `_w_*` helpers, prefixing each
/// fragment's module-scope declarations (`struct`, `var`, `fn`, entry points) so they never
/// collide. Returns `(merged_wgsl, renamed_entry_points_per_fragment)`.
///
/// When `minify` is true, internal module-scope identifiers are compacted and redundant whitespace
/// is stripped to shrink download and parse time for browser builds.
pub fn merge_modules(
    frags: &[(&str, &[String])],
    minify: bool,
) -> R<(String, Vec<Vec<String>>)> {
    use std::collections::{BTreeMap, HashSet};

    if frags.is_empty() {
        return Ok((String::new(), Vec::new()));
    }
    if frags.len() == 1 && !minify {
        return Ok((frags[0].0.to_string(), vec![frags[0].1.to_vec()]));
    }

    let mut enables: BTreeSet<String> = BTreeSet::new();
    let mut shared_helpers: BTreeMap<String, String> = BTreeMap::new();
    let mut bodies: Vec<String> = Vec::with_capacity(frags.len());
    let mut renamed_eps: Vec<Vec<String>> = Vec::with_capacity(frags.len());

    let is_ident_char = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let first_ident_after = |s: &str| -> Option<String> {
        let s = s.trim_start();
        let end = s
            .as_bytes()
            .iter()
            .position(|&b| !is_ident_char(b))
            .unwrap_or(s.len());
        (end > 0).then(|| s[..end].to_string())
    };
    let var_ident = |line: &str| -> Option<String> {
        let idx = line.find("var")?;
        let after = &line[idx + 3..];
        let rest = if let Some(lt) = after.trim_start().strip_prefix('<') {
            let gt = lt.find('>')?;
            &lt[gt + 1..]
        } else {
            after
        };
        first_ident_after(rest)
    };

    for (slot, (src, eps)) in frags.iter().enumerate() {
        let mut decls: HashSet<String> = HashSet::new();
        for ep in *eps {
            decls.insert(ep.clone());
        }
        let mut body = String::with_capacity(src.len());
        let mut depth: i32 = 0;
        let mut in_shared_helper: Option<(String, String)> = None;

        for line in src.lines() {
            let trimmed = line.trim();
            if let Some((hname, mut hbuf)) = in_shared_helper.take() {
                hbuf.push_str(trimmed);
                hbuf.push('\n');
                for b in trimmed.bytes() {
                    match b {
                        b'{' => depth += 1,
                        b'}' => depth -= 1,
                        _ => {}
                    }
                }
                if depth <= 0 {
                    depth = 0;
                    shared_helpers.entry(hname).or_insert(hbuf);
                } else {
                    in_shared_helper = Some((hname, hbuf));
                }
                continue;
            }

            if depth == 0 {
                if trimmed.is_empty() {
                    continue;
                }
                if trimmed.starts_with("enable ") && trimmed.ends_with(';') {
                    enables.insert(trimmed.to_string());
                    continue;
                }
                if let Some(after_fn) = trimmed.strip_prefix("fn _w_")
                    && let Some(suf) = first_ident_after(after_fn)
                {
                    let hname = format!("_w_{suf}");
                    let mut hbuf = String::new();
                    hbuf.push_str(trimmed);
                    hbuf.push('\n');
                    for b in trimmed.bytes() {
                        match b {
                            b'{' => depth += 1,
                            b'}' => depth -= 1,
                            _ => {}
                        }
                    }
                    if depth <= 0 {
                        depth = 0;
                        shared_helpers.entry(hname).or_insert(hbuf);
                    } else {
                        in_shared_helper = Some((hname, hbuf));
                    }
                    continue;
                }
                if let Some(after) = trimmed.strip_prefix("struct ")
                    && let Some(id) = first_ident_after(after)
                {
                    decls.insert(id);
                } else if let Some(after) = trimmed.strip_prefix("fn ")
                    && let Some(id) = first_ident_after(after)
                {
                    decls.insert(id);
                } else if (trimmed.starts_with("@group(") || trimmed.starts_with("var<"))
                    && let Some(id) = var_ident(trimmed)
                {
                    decls.insert(id);
                }
            }

            for b in trimmed.bytes() {
                match b {
                    b'{' => depth += 1,
                    b'}' => depth -= 1,
                    _ => {}
                }
            }
            if depth < 0 {
                depth = 0;
            }
            body.push_str(trimmed);
            body.push('\n');
        }

        let mut rename: HashMap<String, String> = HashMap::with_capacity(decls.len());
        let ep_set: HashSet<&str> = eps.iter().map(String::as_str).collect();
        let mut sorted_decls: Vec<&String> = decls.iter().collect();
        sorted_decls.sort();
        let mut short_idx = 0usize;
        for name in sorted_decls {
            let new_name = if ep_set.contains(name.as_str()) || !minify {
                format!("m{slot}_{name}")
            } else {
                let s = format!("m{slot}_{short_idx}");
                short_idx += 1;
                s
            };
            rename.insert(name.clone(), new_name);
        }

        let mut new_eps = Vec::with_capacity(eps.len());
        for ep in *eps {
            new_eps.push(rename.get(ep).cloned().unwrap_or_else(|| format!("m{slot}_{ep}")));
        }
        renamed_eps.push(new_eps);

        let bytes = body.as_bytes();
        let mut rewritten = String::with_capacity(body.len());
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                i += 1;
                while i < bytes.len() && is_ident_char(bytes[i]) {
                    i += 1;
                }
                let tok = &body[start..i];
                let after_dot = start > 0 && bytes[start - 1] == b'.';
                if !after_dot && let Some(rep) = rename.get(tok) {
                    rewritten.push_str(rep);
                } else {
                    rewritten.push_str(tok);
                }
            } else {
                rewritten.push(b as char);
                i += 1;
            }
        }
        if minify {
            rewritten = minify_wgsl_body(&rewritten);
        }
        bodies.push(rewritten);
    }

    let total_len: usize = bodies.iter().map(String::len).sum::<usize>() + 256;
    let mut out = String::with_capacity(total_len);
    for en in enables {
        out.push_str(&en);
        out.push('\n');
    }
    for (_, hbody) in shared_helpers {
        if minify {
            out.push_str(&minify_wgsl_body(&hbody));
        } else {
            out.push_str(&hbody);
        }
    }
    for b in bodies {
        out.push_str(&b);
    }
    Ok((out, renamed_eps))
}

/// Safe whitespace compaction for WGSL emitted by [`Writer`]: removes blank lines and
/// whitespace around punctuation/binary operators that cannot alter WGSL tokenization.
fn minify_wgsl_body(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let compacted = t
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
        out.push_str(&compacted);
        out.push('\n');
    }
    out
}

// ---- names ---------------------------------------------------------------------------------------

fn entry_name(name: &str) -> String {
    format!("{}_e", ir::ident(name))
}

fn short_ident(name: &str) -> String {
    let mut s = ir::ident(name);
    if s.len() > 32 {
        s.truncate(32);
    }
    s
}

fn named(prefix: &str, name: &str, k: usize) -> String {
    format!("{prefix}{k}_{}", short_ident(name))
}

const MOST_NESTING: usize = 64;

fn nesting(text: &str) -> usize {
    let (mut depth, mut most) = (0usize, 0usize);
    for b in text.bytes() {
        match b {
            b'(' | b'[' | b'{' => {
                depth += 1;
                most = most.max(depth);
            }
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    most
}

fn scalar_name(s: ir::Scalar) -> R<&'static str> {
    Ok(match s {
        ir::Scalar::Bool => "bool",
        ir::Scalar::I32 => "i32",
        ir::Scalar::U32 => "u32",
        ir::Scalar::F32 => "f32",
        ir::Scalar::F16 => "f16",
        other => return Err(format!("internal: `{}` in GPU code", other.name())),
    })
}

fn vector_name(s: ir::Scalar, n: u8) -> R<String> {
    Ok(format!("vec{n}<{}>", scalar_name(s)?))
}

fn storage_format_name(f: TextureFormat) -> R<&'static str> {
    Ok(match f {
        TextureFormat::Rgba8 => "rgba8unorm",
        TextureFormat::Rgba16Float => "rgba16float",
        TextureFormat::Rgba32Float => "rgba32float",
        TextureFormat::R32Float => "r32float",
        TextureFormat::R16Float => "r16float",
        TextureFormat::R32Uint => "r32uint",
        TextureFormat::Rg32Uint => "rg32uint",
        other => return Err(format!("internal: `{other:?}` cannot be a WGSL storage texture")),
    })
}

fn is_sized(r: &ir::Resource) -> bool {
    matches!(r.kind, ir::ResourceKind::StorageRead | ir::ResourceKind::StorageReadWrite)
}

fn wgsl_helper_suffix(ty: &str) -> String {
    ty.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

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

struct StructInfo {
    members: Vec<String>,
    empty: bool,
}

struct Writer<'m> {
    m: &'m ir::Module,
    _p: &'m Pipeline,
    checks: Checks,
    proofs: wrela_ir::work::Proofs,
    enable_f16: bool,
    enable_subgroups: bool,
    enable_primitive_index: bool,
    type_names: HashMap<ir::TypeId, String>,
    structs: HashMap<ir::TypeId, StructInfo>,
    type_defs: String,
    globals: String,
    helpers: BTreeSet<Helper>,
    constants: String,
    functions: String,
    resource_names: Vec<String>,
    function_names: Vec<String>,
    data_names: HashMap<ir::DataId, String>,
    entry_names: Vec<String>,
}

impl<'m> Writer<'m> {
    fn new(m: &'m ir::Module, p: &'m Pipeline, checks: Checks) -> Self {
        let proofs = analysis::proofs(m, checks);
        let resource_names =
            m.resources.iter().enumerate().map(|(k, r)| named("r", &r.name, k)).collect();
        let function_names =
            m.functions.iter().enumerate().map(|(k, f)| named("f", &f.name, k)).collect();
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
            proofs,
            enable_f16,
            enable_subgroups,
            enable_primitive_index,
            type_names: HashMap::new(),
            structs: HashMap::new(),
            type_defs: String::new(),
            globals: String::new(),
            helpers: BTreeSet::new(),
            constants: String::new(),
            functions: String::new(),
            resource_names,
            function_names,
            data_names: HashMap::new(),
            entry_names: Vec::new(),
        }
    }

    fn module(&mut self) -> R<()> {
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
            ir::TypeDef::Vector(s, n) => vector_name(*s, *n)?,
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
                let sname = named("S", name, t.0 as usize);
                let mut members = Vec::with_capacity(fields.len());
                let mut def = format!("struct {sname} {{\n");
                let empty = fields.is_empty();
                if empty {
                    def.push_str("_pad: u32,\n");
                } else {
                    for (k, (fname, fty)) in fields.iter().enumerate() {
                        let ft = self.ty(*fty)?;
                        let mname = named("m", fname, k);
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
                let sname = named("E", name, t.0 as usize);
                let mut members = Vec::new();
                let mut def = format!("struct {sname} {{\n");
                def.push_str("m0_tag: u32,\n");
                members.push("m0_tag".to_string());
                for (vk, (vname, payload)) in variants.iter().enumerate() {
                    let Some(pt) = payload else { continue };
                    let pty = self.ty(*pt)?;
                    let mname = named("v", vname, vk);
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
        let name = named("d", &item.name, d.index());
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
        out.push_str(&self.type_defs);
        out.push_str(&self.globals);
        out.push_str(&self.constants);
        out.push_str(&self.helper_defs());
        out.push_str(&self.functions);
        out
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
    if !x.is_finite() || bits == 0x8000_0000 || (bits & 0x7FFF_FFFF) != 0 && x.is_subnormal() {
        return format!("bitcast<f32>({bits:#010x}u)");
    }
    let s = format!("{x:?}");
    if s.contains('.') || s.contains('e') || s.contains('E') {
        format!("{s}f")
    } else {
        format!("{s}.0f")
    }
}

fn half_literal(h: half::f16) -> String {
    let bits = h.to_bits();
    let x = h.to_f32();
    let exp = (bits >> 10) & 0x1F;
    let frac = bits & 0x3FF;
    let is_subnormal = exp == 0 && frac != 0;
    if !x.is_finite() || bits == 0x8000 || is_subnormal {
        return format!("bitcast<vec2<f16>>({:#010x}u).x", u32::from(bits));
    }
    let s = format!("{x:?}");
    if s.contains('.') || s.contains('e') || s.contains('E') {
        format!("{s}h")
    } else {
        format!("{s}.0h")
    }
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
        let locals = f.locals.iter().enumerate().map(|(k, l)| named("l", &l.name, k)).collect();
        let params = f.params.iter().enumerate().map(|(k, p)| named("p", &p.name, k)).collect();
        Ok(Self {
            w,
            f,
            _id: id,
            entry,
            ranges: wrela_ir::ranges::Ranges::new(f),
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
                format!("@compute @workgroup_size({x}u, {y}u, {z}u)\n")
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
            ir::TypeDef::Vector(_, n) => vector_name(s, *n),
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
                    let _ = writeln!(out, "let {name}: {ty} = {};", text.text);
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
            ir::Stmt::If { cond, then, else_ } => {
                let c = self.arg(*cond)?;
                let _ = writeln!(out, "if ({c}) {{");
                self.block(then, out)?;
                if !else_.is_empty() {
                    out.push_str("} else {\n");
                    self.block(else_, out)?;
                }
                out.push_str("}\n");
            }
            ir::Stmt::Loop { body, continuing } => {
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
                self.block(body, out)?;
                if !continuing.is_empty() {
                    out.push_str("continuing {\n");
                    self.block(continuing, out)?;
                    out.push_str("}\n");
                }
                out.push_str("}\n");
            }
            ir::Stmt::Break => out.push_str("break;\n"),
            ir::Stmt::Continue => out.push_str("continue;\n"),
            ir::Stmt::Return(v) => match v {
                Some(v) => self.return_value(*v, out)?,
                None => out.push_str("return;\n"),
            },
            ir::Stmt::At(_) => {}
            ir::Stmt::Trap => self.return_zero(out)?,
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
        if let Some(n) = len
            && self.w.proofs.in_range(self.f, i, n)
        {
            return Ok(text);
        }
        let limit = match (len, sized_buf) {
            (Some(n), _) => format!("{}u", n - 1),
            (None, Some(r)) => format!("(arrayLength(&{}) - 1u)", self.w.resource_names[r]),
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
                atom(format!("{}({})", vector_name(s, *n)?, self.arg(*x)?))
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
                let bounded = from.is_float()
                    && matches!(s, ir::Scalar::I32 | ir::Scalar::U32)
                    && self.ranges.within(
                        *x,
                        if signed { -2147483648.0 } else { -0.999 },
                        if signed { 2147483520.0 } else { 4294967040.0 },
                    );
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
        if is_int
            && matches!(op, B::Div | B::Rem)
            && self.w.checks.int_div
            && !self.w.proofs.safe_divisor(self.f, b)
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

fn widened(part: &str, c: &ir::FragmentColour) -> R<String> {
    if c.components == 4 {
        return Ok(part.to_string());
    }
    let four = vector_name(c.scalar, 4)?;
    let mut parts = Vec::new();
    if c.components == 1 {
        parts.push(part.to_string());
    } else {
        for k in 0..usize::from(c.components) {
            parts.push(format!("{part}.{}", ["x", "y", "z", "w"][k]));
        }
    }
    for k in c.components..4 {
        parts.push(
            match (c.scalar, k) {
                (ir::Scalar::U32, _) => "0u",
                (_, 3) => "1.0f",
                _ => "0.0f",
            }
            .to_string(),
        );
    }
    Ok(format!("{four}({})", parts.join(", ")))
}
