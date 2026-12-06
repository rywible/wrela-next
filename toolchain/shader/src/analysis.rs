//! What both writers work out of a GPU module before writing it: the resources each function
//! reaches, the functions that stay calls and in what order, which expressions only compute, and
//! what the compiler proves of the run-time checks.

use crate::Checks;
use std::collections::{BTreeSet, HashMap, HashSet};
use wrela_abi::stream::TextureFormat;
use wrela_ir as ir;

type R<T> = Result<T, String>;

pub(crate) fn entry_name(name: &str) -> String {
    format!("{}_e", ir::ident(name))
}

pub(crate) fn short_ident(name: &str) -> String {
    let mut s = ir::ident(name);
    if s.len() > 32 {
        s.truncate(32);
    }
    s
}

pub(crate) fn named(prefix: &str, name: &str, k: usize) -> String {
    format!("{prefix}{k}_{}", short_ident(name))
}

pub(crate) fn nesting(text: &str) -> usize {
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

pub(crate) fn scalar_name(s: ir::Scalar) -> R<&'static str> {
    Ok(match s {
        ir::Scalar::Bool => "bool",
        ir::Scalar::I32 => "i32",
        ir::Scalar::U32 => "u32",
        ir::Scalar::F32 => "f32",
        ir::Scalar::F16 => "f16",
        other => return Err(format!("internal: `{}` in GPU code", other.name())),
    })
}

pub(crate) fn vector_name(s: ir::Scalar, n: u8) -> R<String> {
    vector_name_opt(s, n, false)
}

pub(crate) fn vector_name_opt(s: ir::Scalar, n: u8, minify: bool) -> R<String> {
    if minify {
        Ok(match s {
            ir::Scalar::F32 => format!("vec{n}f"),
            ir::Scalar::F16 => format!("vec{n}h"),
            ir::Scalar::U32 => format!("vec{n}u"),
            ir::Scalar::I32 => format!("vec{n}i"),
            _ => format!("vec{n}<{}>", scalar_name(s)?),
        })
    } else {
        Ok(format!("vec{n}<{}>", scalar_name(s)?))
    }
}

pub(crate) fn storage_format_name(f: TextureFormat) -> R<&'static str> {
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

pub(crate) fn is_sized(r: &ir::Resource) -> bool {
    matches!(r.kind, ir::ResourceKind::StorageRead | ir::ResourceKind::StorageReadWrite)
}

pub(crate) fn wgsl_helper_suffix(ty: &str) -> String {
    ty.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

pub(crate) fn widened(part: &str, c: &ir::FragmentColour) -> R<String> {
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

/// The resources each function uses, directly or through its calls.
pub(crate) fn resource_uses(m: &ir::Module) -> Vec<BTreeSet<usize>> {
    let direct: Vec<BTreeSet<usize>> = m
        .functions
        .iter()
        .map(|f| {
            let mut used = BTreeSet::new();
            ir::visit::walk(&f.body, &mut |s| {
                s.for_each_place(&mut |p| {
                    if let ir::PlaceRoot::Resource(r) = p.root {
                        used.insert(r.index());
                    }
                });
                match s.expr() {
                    Some(ir::Expr::Texture(_, t, s, _)) => {
                        used.insert(t.index());
                        if let Some(s) = s {
                            used.insert(s.index());
                        }
                    }
                    Some(ir::Expr::TextureStore(t, _)) => {
                        used.insert(t.index());
                    }
                    _ => {}
                }
            });
            used
        })
        .collect();
    // (What a function reaches includes itself.)
    (0..m.functions.len())
        .map(|f| {
            let mut all = BTreeSet::new();
            for g in ir::visit::reachable(m, ir::FuncId(f as u32), &[]) {
                all.extend(direct[g.index()].iter().copied());
            }
            all
        })
        .collect()
}

/// The functions that stay calls (every one the entry points reach but the entry points
/// themselves), callees first.
pub(crate) fn helpers(m: &ir::Module) -> Vec<ir::FuncId> {
    fn visit(
        m: &ir::Module,
        f: ir::FuncId,
        entries: &HashSet<ir::FuncId>,
        done: &mut HashSet<ir::FuncId>,
        order: &mut Vec<ir::FuncId>,
    ) {
        if !done.insert(f) {
            return;
        }
        for g in ir::visit::calls(&m.functions[f.index()].body) {
            visit(m, g, entries, done, order);
        }
        if !entries.contains(&f) {
            order.push(f);
        }
    }
    let entries: HashSet<ir::FuncId> = m.entry_points.iter().map(|e| e.function).collect();
    let mut done = HashSet::new();
    let mut order = Vec::new();
    for e in &m.entry_points {
        visit(m, e.function, &entries, &mut done, &mut order);
    }
    order
}

/// Whether `e` only computes from values, and isn't a derivative (which wants the control flow
/// it's in) or an element at a dynamic index: nothing need be done for it if nothing reads it,
/// and Metal writes it where it's used.
pub(crate) fn pure(e: &ir::Expr) -> bool {
    e.only_computes()
        && !matches!(
            e,
            ir::Expr::ExtractDyn(..)
                | ir::Expr::Builtin(ir::Builtin::Dpdx | ir::Builtin::Dpdy | ir::Builtin::Fwidth, _)
        )
}

/// The integer constant `v` is, among a function's `consts` (`ir::counted::constants`).
pub(crate) fn const_int(consts: &HashMap<ir::ValueId, ir::Const>, v: ir::ValueId) -> Option<i64> {
    match consts.get(&v)? {
        ir::Const::I32(x) => Some(i64::from(*x)),
        ir::Const::U32(x) => Some(i64::from(*x)),
        _ => None,
    }
}

/// How a payload-less enum (`TypeDef::Enum` whose variants all carry `None`) is lowered to a
/// scalar in code: a two-variant `[0, 1]` enum (such as `Option<EmptyProof>`) lowers to `bool`,
/// and any other payload-less enum lowers to its `u32` tag directly (no struct wrapper).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnitEnum {
    Bool,
    Tag,
}

/// Whether `t` is a payload-less enum and which scalar form it takes.
pub(crate) fn unit_enum(types: &ir::Types, t: ir::TypeId) -> Option<UnitEnum> {
    let ir::TypeDef::Enum { variants, tags, .. } = types.get(t) else { return None };
    if !variants.iter().all(|(_, p)| p.is_none()) {
        return None;
    }
    let bool_tags = variants.len() == 2 && (tags.is_empty() || tags.as_slice() == [0, 1]);
    Some(if bool_tags { UnitEnum::Bool } else { UnitEnum::Tag })
}

/// What the compiler proves of `m`'s run-time checks (`wrela_ir::work`), where `checks` writes
/// any in: the ones it makes unneeded are left out.
pub(crate) fn proofs(m: &ir::Module, checks: Checks) -> ir::work::Proofs {
    if checks.unchecked() { ir::work::Proofs::default() } else { ir::work::proofs(m) }
}

/// Maps each `ValueId` in `f` to its defining `Stmt::Let` expression, if any.
pub(crate) fn value_defs<'m>(f: &'m ir::Function) -> Vec<Option<&'m ir::Expr>> {
    let mut defs = vec![None; f.values.len()];
    ir::visit::walk(&f.body, &mut |s| {
        if let ir::Stmt::Let(v, e) = s {
            defs[v.index()] = Some(e);
        }
    });
    defs
}

/// Matches unsigned `(x >> k) & mask` where `k in 1..32`, `mask == (1 << n) - 1`, and `k + n <= 32`
/// into Core WebGPU `extractBits(x, k, n)`.
pub(crate) fn match_extract_bits(
    types: &ir::Types,
    f: &ir::Function,
    defs: &[Option<&ir::Expr>],
    consts: &HashMap<ir::ValueId, ir::Const>,
    uses: &[u32],
    a: ir::ValueId,
    b: ir::ValueId,
    t: ir::TypeId,
) -> Option<(ir::ValueId, u32, u32)> {
    if types.as_scalar(t) != Some(ir::Scalar::U32) {
        return None;
    }
    let check = |shift_v: ir::ValueId, mask_v: ir::ValueId| -> Option<(ir::ValueId, u32, u32)> {
        if uses[shift_v.index()] != 1 {
            return None;
        }
        let mask = match consts.get(&mask_v)? {
            ir::Const::U32(m) => *m,
            _ => return None,
        };
        if mask == 0 || (mask & mask.wrapping_add(1)) != 0 {
            return None;
        }
        let n = mask.trailing_ones();
        let Some(ir::Expr::Binary(ir::BinOp::Shr, x, k_v)) = defs[shift_v.index()] else {
            return None;
        };
        if types.as_scalar(f.value_ty(*x)) != Some(ir::Scalar::U32) {
            return None;
        }
        let k = u32::try_from(const_int(consts, *k_v)?).ok()?;
        if k == 0 || n == 0 || k + n > 32 {
            return None;
        }
        Some((*x, k, n))
    };
    check(a, b).or_else(|| check(b, a))
}

/// Matches non-exact float `Add`/`Sub` with a single-use `Mul` operand into `fma(a, b, c)`
/// returning `(mul_v, a, b, c, neg_a, neg_c)`.
pub(crate) fn match_fma(
    types: &ir::Types,
    f: &ir::Function,
    defs: &[Option<&ir::Expr>],
    uses: &[u32],
    op: ir::BinOp,
    a: ir::ValueId,
    b: ir::ValueId,
    t: ir::TypeId,
) -> Option<(ir::ValueId, ir::ValueId, ir::ValueId, ir::ValueId, bool, bool)> {
    let scalar = types.element_scalar(t)?;
    if !scalar.is_float() {
        return None;
    }
    let is_mul = |v: ir::ValueId| -> Option<(ir::ValueId, ir::ValueId)> {
        if uses[v.index()] != 1 {
            return None;
        }
        let Some(ir::Expr::Binary(ir::BinOp::Mul, x, y)) = defs[v.index()] else {
            return None;
        };
        if f.value_ty(*x) == t && f.value_ty(*y) == t {
            Some((*x, *y))
        } else {
            None
        }
    };
    match op {
        ir::BinOp::Add => {
            if let Some((x, y)) = is_mul(a)
                && f.value_ty(b) == t
            {
                return Some((a, x, y, b, false, false));
            }
            if let Some((x, y)) = is_mul(b)
                && f.value_ty(a) == t
            {
                return Some((b, x, y, a, false, false));
            }
            None
        }
        ir::BinOp::Sub => {
            if let Some((x, y)) = is_mul(a)
                && f.value_ty(b) == t
            {
                return Some((a, x, y, b, false, true));
            }
            if let Some((x, y)) = is_mul(b)
                && f.value_ty(a) == t
            {
                return Some((b, x, y, a, true, false));
            }
            None
        }
        _ => None,
    }
}

/// Plan for emitting an `if / else if` equality chain as a WGSL `switch` statement.
pub(crate) struct SwitchPlan<'m> {
    pub(crate) scrutinee: ir::ValueId,
    pub(crate) scalar: ir::Scalar,
    pub(crate) arms: Vec<(Vec<i64>, &'m [ir::Stmt])>,
    pub(crate) default: &'m [ir::Stmt],
}

pub(crate) fn contains_unscoped_break(stmts: &[ir::Stmt]) -> bool {
    for s in stmts {
        match s {
            ir::Stmt::Break(..) => return true,
            ir::Stmt::If { then, else_, .. } => {
                if contains_unscoped_break(then) || contains_unscoped_break(else_) {
                    return true;
                }
            }
            ir::Stmt::Loop { .. } => {}
            _ => {}
        }
    }
    false
}

fn extract_eq_cases(
    defs: &[Option<&ir::Expr>],
    consts: &HashMap<ir::ValueId, ir::Const>,
    cond: ir::ValueId,
    out_scrut: &mut Option<ir::ValueId>,
    out_keys: &mut Vec<i64>,
    cond_uses: &mut HashMap<ir::ValueId, u32>,
) -> bool {
    *cond_uses.entry(cond).or_insert(0) += 1;
    match defs.get(cond.index()).copied().flatten() {
        Some(ir::Expr::Binary(ir::BinOp::Eq, a, b)) => {
            let pair = if let Some(k) = const_int(consts, *b) {
                *cond_uses.entry(*b).or_insert(0) += 1;
                Some((*a, k))
            } else if let Some(k) = const_int(consts, *a) {
                *cond_uses.entry(*a).or_insert(0) += 1;
                Some((*b, k))
            } else {
                None
            };
            let Some((scrut, k)) = pair else { return false };
            match *out_scrut {
                None => *out_scrut = Some(scrut),
                Some(prev) if prev != scrut => return false,
                Some(_) => {}
            }
            out_keys.push(k);
            true
        }
        Some(ir::Expr::Binary(ir::BinOp::Or, a, b)) => {
            extract_eq_cases(defs, consts, *a, out_scrut, out_keys, cond_uses)
                && extract_eq_cases(defs, consts, *b, out_scrut, out_keys, cond_uses)
        }
        _ => false,
    }
}

/// Formats the comma-separated WGSL `case` selector literals for a `SwitchPlan` arm.
pub(crate) fn switch_case_labels(keys: &[i64], scalar: ir::Scalar) -> String {
    keys.iter()
        .map(|&k| match scalar {
            ir::Scalar::U32 => format!("{}u", k as u32),
            _ => format!("{}i", k as i32),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Safe single-pass whitespace compaction for WGSL emitted in minified mode: removes blank lines
/// and whitespace around punctuation/operators that cannot alter WGSL tokenization.
pub(crate) fn compact_wgsl(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let b = t.as_bytes();
        let len = b.len();
        let mut i = 0usize;
        let mut chunk_start = 0usize;
        while i < len {
            let cur = b[i];
            if (cur == b',' || cur == b':' || cur == b';') && i + 1 < len && b[i + 1] == b' ' {
                out.push_str(&t[chunk_start..=i]);
                i += 2;
                chunk_start = i;
                continue;
            }
            if cur == b' ' && i + 1 < len {
                let next = b[i + 1];
                if next == b'{' {
                    out.push_str(&t[chunk_start..i]);
                    out.push('{');
                    i += 2;
                    chunk_start = i;
                    continue;
                }
                if i + 2 < len && b[i + 2] == b' ' && matches!(next, b'=' | b'+' | b'*') {
                    out.push_str(&t[chunk_start..i]);
                    out.push(next as char);
                    i += 3;
                    chunk_start = i;
                    continue;
                }
                if i + 3 < len && b[i + 3] == b' ' {
                    let pair = [next, b[i + 2]];
                    if matches!(
                        pair,
                        [b'=', b'=']
                            | [b'!', b'=']
                            | [b'<', b'=']
                            | [b'>', b'=']
                            | [b'&', b'&']
                            | [b'|', b'|']
                    ) {
                        out.push_str(&t[chunk_start..i]);
                        out.push(pair[0] as char);
                        out.push(pair[1] as char);
                        i += 4;
                        chunk_start = i;
                        continue;
                    }
                }
            }
            i += 1;
        }
        out.push_str(&t[chunk_start..len]);
        out.push('\n');
    }
    out
}

/// Formats an `f32` WGSL literal, returning `(text, used_f32b_helper)`.
pub(crate) fn f32_literal(x: f32) -> (String, bool) {
    let bits = x.to_bits();
    if !x.is_finite() {
        return (format!("_w_f32b({bits:#010x}u)"), true);
    }
    if bits == 0x8000_0000 || (bits & 0x7FFF_FFFF) != 0 && x.is_subnormal() {
        return (format!("bitcast<f32>({bits:#010x}u)"), false);
    }
    let s = format!("{x:?}");
    let lit = if s.contains('.') || s.contains('e') || s.contains('E') {
        format!("{s}f")
    } else {
        format!("{s}.0f")
    };
    (lit, false)
}

/// Formats an `f16` WGSL literal, returning `(text, used_f16b_helper)`.
pub(crate) fn half_literal(h: half::f16) -> (String, bool) {
    let bits = h.to_bits();
    let x = h.to_f32();
    let is_subnormal = ((bits >> 10) & 0x1F) == 0 && (bits & 0x3FF) != 0;
    if !x.is_finite() {
        return (format!("_w_f16b({:#010x}u)", u32::from(bits)), true);
    }
    if bits == 0x8000 || is_subnormal {
        return (format!("bitcast<vec2<f16>>({:#010x}u).x", u32::from(bits)), false);
    }
    let s = format!("{x:?}");
    let lit = if s.contains('.') || s.contains('e') || s.contains('E') {
        format!("{s}h")
    } else {
        format!("{s}.0h")
    };
    (lit, false)
}

/// Strips `enable subgroups;` from the leading WGSL directive header in O(1) header lines.
pub(crate) fn strip_subgroups_enable_header(wgsl: &str) -> std::borrow::Cow<'_, str> {
    let mut pos = 0usize;
    let bytes = wgsl.as_bytes();
    while pos < bytes.len() {
        let line_end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |off| pos + off + 1);
        let line = wgsl[pos..line_end].trim();
        if line.is_empty() {
            pos = line_end;
            continue;
        }
        if !line.starts_with("enable ") {
            break;
        }
        if line == "enable subgroups;" {
            let mut out = String::with_capacity(wgsl.len() - (line_end - pos));
            out.push_str(&wgsl[..pos]);
            out.push_str(&wgsl[line_end..]);
            return std::borrow::Cow::Owned(out);
        }
        pos = line_end;
    }
    std::borrow::Cow::Borrowed(wgsl)
}

/// Recognizes a `>= 3`-arm `if (s == K0) { ... } else if (s == K1) { ... } ...` chain on a scalar
/// `u32`/`i32` scrutinee with distinct case constants and no unscoped `break` statements.
pub(crate) fn match_switch<'m>(
    types: &ir::Types,
    f: &ir::Function,
    defs: &[Option<&'m ir::Expr>],
    consts: &HashMap<ir::ValueId, ir::Const>,
    uses: &[u32],
    cond: ir::ValueId,
    then: &'m [ir::Stmt],
    else_: &'m [ir::Stmt],
    results: &[ir::ValueId],
) -> Option<SwitchPlan<'m>> {
    if !results.is_empty() || contains_unscoped_break(then) {
        return None;
    }
    let mut scrut = None;
    let mut keys0 = Vec::new();
    let mut dummy_uses = HashMap::new();
    if !extract_eq_cases(defs, consts, cond, &mut scrut, &mut keys0, &mut dummy_uses) {
        return None;
    }
    let scrutinee = scrut?;
    let scalar = types.as_scalar(f.value_ty(scrutinee))?;
    if !matches!(scalar, ir::Scalar::U32 | ir::Scalar::I32) {
        return None;
    }
    let mut seen = HashSet::new();
    for &k in &keys0 {
        if !seen.insert(k) {
            return None;
        }
    }
    let mut arms: Vec<(Vec<i64>, &'m [ir::Stmt])> = vec![(keys0, then)];
    let mut tail = else_;
    loop {
        let Some((last, prefix)) = tail.split_last() else {
            break;
        };
        let ir::Stmt::If {
            cond: nc,
            then: nt,
            else_: ne,
            results: nr,
        } = last
        else {
            break;
        };
        if !nr.is_empty() || contains_unscoped_break(nt) {
            break;
        }
        let mut prefix_vals = Vec::with_capacity(prefix.len());
        let mut ok_prefix = true;
        for ps in prefix {
            match ps {
                ir::Stmt::Let(pv, pe)
                    if matches!(
                        pe,
                        ir::Expr::Const(_)
                            | ir::Expr::Binary(ir::BinOp::Eq | ir::BinOp::Or, ..)
                    ) =>
                {
                    prefix_vals.push(*pv);
                }
                _ => {
                    ok_prefix = false;
                    break;
                }
            }
        }
        if !ok_prefix {
            break;
        }
        let mut arm_keys = Vec::new();
        let mut cond_uses = HashMap::new();
        let mut arm_scrut = Some(scrutinee);
        if !extract_eq_cases(defs, consts, *nc, &mut arm_scrut, &mut arm_keys, &mut cond_uses) {
            break;
        }
        // Every prefix `let` inside `else_` must be consumed solely by this condition.
        if !prefix_vals
            .iter()
            .all(|pv| cond_uses.get(pv).copied().unwrap_or(0) == uses[pv.index()])
        {
            break;
        }
        if arm_keys.iter().any(|k| !seen.insert(*k)) {
            break;
        }
        arms.push((arm_keys, nt));
        tail = ne;
    }
    if arms.len() < 3 || contains_unscoped_break(tail) {
        return None;
    }
    Some(SwitchPlan { scrutinee, scalar, arms, default: tail })
}

/// True if `ident` appears as a whole WGSL identifier token in `expr`.
pub(crate) fn expr_mentions_ident(expr: &str, ident: &str) -> bool {
    let eb = expr.as_bytes();
    let ib = ident.as_bytes();
    let ilen = ib.len();
    if ilen == 0 || eb.len() < ilen {
        return false;
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0usize;
    while i + ilen <= eb.len() {
        if &eb[i..i + ilen] == ib {
            let before_ok = i == 0 || !is_ident(eb[i - 1]);
            let after_ok = i + ilen == eb.len() || !is_ident(eb[i + ilen]);
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Canonical counted ascending SSA loop plan (`for (; ia < N; ia += 1)`).
pub(crate) struct CanonicalSsaFor<'b> {
    pub(crate) iter_idx: usize,
    pub(crate) bound_lit: String,
    pub(crate) step_lit: &'static str,
    pub(crate) guard_idx: usize,
    pub(crate) guard_breaks: &'b [ir::ValueId],
    pub(crate) has_early_break: bool,
}

fn const_bound(
    types: &ir::Types,
    f: &ir::Function,
    consts: &HashMap<ir::ValueId, ir::Const>,
    flow: &ir::ranges::FlowEnv,
    b: ir::ValueId,
) -> Option<i128> {
    if let Some(k) = const_int(consts, b) {
        return Some(i128::from(k));
    }
    let rb = flow.int_of(types, f, b)?;
    (rb.lo == rb.hi).then_some(rb.hi)
}

/// Detects canonical counted ascending loops over Structured SSA `iter_args`
/// (`for (; ia < N; ia += 1u)`), including loops with `results` whenever the exit guard's break
/// values are already bound outside the loop (`val_in_scope`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn match_canonical_ssa_for<'b>(
    types: &ir::Types,
    f: &ir::Function,
    consts: &HashMap<ir::ValueId, ir::Const>,
    flow: &ir::ranges::FlowEnv,
    iter_args: &[(ir::ValueId, ir::ValueId)],
    body: &'b [ir::Stmt],
    results: &[ir::ValueId],
    ssa_ind: Option<&(usize, ir::ValueId, ir::ranges::IntRange, Option<ir::PlaceRoot>)>,
    val_in_scope: impl Fn(ir::ValueId) -> bool,
) -> Option<CanonicalSsaFor<'b>> {
    let &(iter_idx, param, range, _) = ssa_ind?;
    if iter_idx >= iter_args.len() || !matches!(body.last(), Some(ir::Stmt::Yield(_))) {
        return None;
    }
    let scalar = types.as_scalar(f.value_ty(param))?;
    if !matches!(scalar, ir::Scalar::U32 | ir::Scalar::I32) {
        return None;
    }
    let mut cmp_defs: HashMap<ir::ValueId, (ir::BinOp, ir::ValueId, ir::ValueId)> = HashMap::new();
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
            ir::Stmt::If { cond, then, else_, results: if_results }
                if if_results.is_empty() && else_.is_empty() =>
            {
                let mut break_vals = None;
                for ts in then {
                    match ts {
                        ir::Stmt::At(_) => {}
                        ir::Stmt::Break(vs) if break_vals.is_none() => {
                            break_vals = Some(vs.as_slice());
                        }
                        _ => return None,
                    }
                }
                let break_vals = break_vals?;
                if break_vals.len() != results.len()
                    || !break_vals.iter().all(|&bv| val_in_scope(bv))
                {
                    return None;
                }
                let is_lt_guard = |c: ir::ValueId, negated: bool| -> Option<i128> {
                    let &(op, a, b) = cmp_defs.get(&c)?;
                    let expected_op = if negated { ir::BinOp::Lt } else { ir::BinOp::Ge };
                    if op == expected_op && a == param {
                        let bound = const_bound(types, f, consts, flow, b)?;
                        if bound == range.hi {
                            return Some(bound);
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
                let body_end = body.len().saturating_sub(1);
                let has_early_break = contains_unscoped_break(&body[idx + 1..body_end]);
                return Some(CanonicalSsaFor {
                    iter_idx,
                    bound_lit,
                    step_lit,
                    guard_idx: idx,
                    guard_breaks: break_vals,
                    has_early_break,
                });
            }
            _ => return None,
        }
    }
    None
}

/// Detects canonical counted ascending loops over a local variable (`for (; l < N; l += 1u)`)
/// with a constant upper bound proven by [`ir::ranges::FlowEnv`].
pub(crate) fn match_canonical_for(
    types: &ir::Types,
    f: &ir::Function,
    consts: &HashMap<ir::ValueId, ir::Const>,
    flow: &ir::ranges::FlowEnv,
    body: &[ir::Stmt],
    continuing: &[ir::Stmt],
    ind: Option<&(ir::LocalId, ir::ranges::IntRange, Option<ir::PlaceRoot>)>,
) -> Option<(ir::LocalId, String, &'static str, usize)> {
    let (loc, range, _) = ind?;
    let scalar = types.as_scalar(f.locals[loc.index()].ty)?;
    if !matches!(scalar, ir::Scalar::U32 | ir::Scalar::I32) {
        return None;
    }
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
    let mut loaded_loc: HashMap<ir::ValueId, ir::LocalId> = HashMap::new();
    let mut cmp_defs: HashMap<ir::ValueId, (ir::BinOp, ir::ValueId, ir::ValueId)> = HashMap::new();
    let mut not_defs: HashMap<ir::ValueId, ir::ValueId> = HashMap::new();
    for (idx, s) in body.iter().enumerate() {
        match s {
            ir::Stmt::At(_) => {}
            ir::Stmt::Let(v, e) => match e {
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
                    if op == expected_op && loaded_loc.get(&a) == Some(loc) {
                        let bound = const_bound(types, f, consts, flow, b)?;
                        if bound == range.hi {
                            return Some(bound);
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
                return Some((*loc, bound_lit, step_lit, idx));
            }
            _ => return None,
        }
    }
    None
}
