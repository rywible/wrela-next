//! Signature-keyed incremental per-function RAM cache for `wrela-sema`.
//!
//! In `wrela daemon`, most edits change only one or a few function bodies without altering any
//! item signature, ADT layout, trait/impl header, import scope, or constant. Keying each
//! function's checked `mir::Body`, diagnostics, `hidden_ret`, closure signatures, and used
//! constants by `(sig_env_hash, fn_id, memory_check, span, body_text)` lets unchanged functions
//! restore in microseconds with remapped `TyId`s while remaining 100% bit-exact with a fresh check.

use crate::defs::*;
use crate::mir;
use crate::program::Program;
use crate::thir;
use crate::ty::*;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock, RwLock};
use wrela_diag::{Diagnostic, Span};

static LRU_TICK: AtomicU64 = AtomicU64::new(1);
static PROCESS_ENABLED: AtomicBool = AtomicBool::new(true);

struct CachedFnSlot {
    entry: Arc<CachedFnEntry>,
    last_used: AtomicU64,
}

fn max_cache_entries() -> usize {
    if let Ok(v) = std::env::var("WRELA_SEMA_CACHE_MAX")
        && let Ok(n) = v.parse::<usize>()
        && n >= 256
    {
        return n;
    }
    #[cfg(target_os = "linux")]
    {
        if let Ok(text) = std::fs::read_to_string("/proc/meminfo") {
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("MemTotal:")
                    && let Some(kb) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok())
                {
                    if kb / 1024 <= 16_384 {
                        return 4_096;
                    }
                    break;
                }
            }
        }
    }
    8_192
}

thread_local! {
    static USED_CONST_LOG: RefCell<Option<Vec<ConstId>>> = const { RefCell::new(None) };
}

pub(crate) fn record_const_use(c: ConstId) {
    USED_CONST_LOG.with(|cell| {
        if let Some(ref mut v) = *cell.borrow_mut() {
            v.push(c);
        }
    });
}

pub(crate) fn begin_const_use_recording() {
    USED_CONST_LOG.with(|cell| {
        *cell.borrow_mut() = Some(Vec::new());
    });
}

pub(crate) fn end_const_use_recording() -> Vec<ConstId> {
    USED_CONST_LOG.with(|cell| {
        let mut v = cell.borrow_mut().take().unwrap_or_default();
        v.sort_unstable();
        v.dedup();
        v
    })
}

/// Self-contained, `TyId`-independent snapshot of a list of types that can be re-interned into
/// any future `Program::types` (used to cache `PipelineKey`s across compiles safely).
#[derive(Clone, Debug)]
pub struct OwnedTyTable {
    table: Vec<OwnedTy>,
    roots: Vec<u32>,
}

impl OwnedTyTable {
    pub fn capture(types: &Types, tys: &[TyId]) -> Option<Self> {
        let mut table = Vec::new();
        let mut seen = FxHashMap::default();
        let mut roots = Vec::with_capacity(tys.len());
        for &t in tys {
            roots.push(capture_ty(types, t, &mut table, &mut seen)?);
        }
        Some(OwnedTyTable { table, roots })
    }

    pub fn restore(&self, types: &Types) -> Vec<TyId> {
        let mut memo = vec![None; self.table.len()];
        self.roots.iter().map(|&idx| restore_ty(types, idx, &self.table, &mut memo)).collect()
    }
}

/// Structural, `TyId`-independent snapshot of a `TyKind` so cached MIR bodies and closure
/// signatures can be re-interned cleanly into any future `Program::types`.
#[derive(Clone, Debug)]
enum OwnedTy {
    Bool,
    Int(IntTy),
    Float(FloatTy),
    Vec(VecElem, u8),
    Mat(u8, u8),
    Tuple(Vec<u32>),
    Array(u32, u32),
    ArrayN(u32, u32),
    ConstU32(u32),
    Slice(u32),
    Str,
    Adt(AdtId, Vec<u32>),
    Param(ParamId),
    Projection { self_ty: u32, trait_: TraitId, trait_args: Vec<u32>, name: String },
    Opaque(FnId, Vec<u32>),
    FnPtr(Vec<u32>, u32, FnFlags),
    Closure(ClosureRef, Vec<u32>),
    FnDef(FnId, Vec<u32>),
    Never,
}

fn capture_ty(
    types: &Types,
    ty: TyId,
    table: &mut Vec<OwnedTy>,
    seen: &mut FxHashMap<TyId, u32>,
) -> Option<u32> {
    if let Some(&idx) = seen.get(&ty) {
        return Some(idx);
    }
    let owned = match types.kind(ty) {
        TyKind::Bool => OwnedTy::Bool,
        TyKind::Int(i) => OwnedTy::Int(*i),
        TyKind::Float(f) => OwnedTy::Float(*f),
        TyKind::Vec(e, n) => OwnedTy::Vec(*e, *n),
        TyKind::Mat(c, r) => OwnedTy::Mat(*c, *r),
        TyKind::Tuple(ts) => {
            let mut out = Vec::with_capacity(ts.len());
            for &t in ts {
                out.push(capture_ty(types, t, table, seen)?);
            }
            OwnedTy::Tuple(out)
        }
        TyKind::Array(el, n) => OwnedTy::Array(capture_ty(types, *el, table, seen)?, *n),
        TyKind::ArrayN(el, len) => OwnedTy::ArrayN(
            capture_ty(types, *el, table, seen)?,
            capture_ty(types, *len, table, seen)?,
        ),
        TyKind::ConstU32(n) => OwnedTy::ConstU32(*n),
        TyKind::Slice(el) => OwnedTy::Slice(capture_ty(types, *el, table, seen)?),
        TyKind::Str => OwnedTy::Str,
        TyKind::Adt(adt, args) => {
            let mut out = Vec::with_capacity(args.len());
            for &a in args {
                out.push(capture_ty(types, a, table, seen)?);
            }
            OwnedTy::Adt(*adt, out)
        }
        TyKind::Param(p) => OwnedTy::Param(*p),
        TyKind::Projection { self_ty, trait_, trait_args, name } => {
            let st = capture_ty(types, *self_ty, table, seen)?;
            let mut args = Vec::with_capacity(trait_args.len());
            for &a in trait_args {
                args.push(capture_ty(types, a, table, seen)?);
            }
            OwnedTy::Projection { self_ty: st, trait_: *trait_, trait_args: args, name: name.clone() }
        }
        TyKind::Opaque(f, args) => {
            let mut out = Vec::with_capacity(args.len());
            for &a in args {
                out.push(capture_ty(types, a, table, seen)?);
            }
            OwnedTy::Opaque(*f, out)
        }
        TyKind::FnPtr(ps, r, flags) => {
            let mut out = Vec::with_capacity(ps.len());
            for &p in ps {
                out.push(capture_ty(types, p, table, seen)?);
            }
            let r = capture_ty(types, *r, table, seen)?;
            OwnedTy::FnPtr(out, r, *flags)
        }
        TyKind::Closure(c, substs) => {
            let mut out = Vec::with_capacity(substs.len());
            for &s in substs {
                out.push(capture_ty(types, s, table, seen)?);
            }
            OwnedTy::Closure(*c, out)
        }
        TyKind::FnDef(f, substs) => {
            let mut out = Vec::with_capacity(substs.len());
            for &s in substs {
                out.push(capture_ty(types, s, table, seen)?);
            }
            OwnedTy::FnDef(*f, out)
        }
        TyKind::Never => OwnedTy::Never,
        TyKind::Var(_) | TyKind::Error => return None,
    };
    let idx = table.len() as u32;
    table.push(owned);
    seen.insert(ty, idx);
    Some(idx)
}

fn restore_ty(types: &Types, idx: u32, table: &[OwnedTy], memo: &mut [Option<TyId>]) -> TyId {
    if let Some(t) = memo[idx as usize] {
        return t;
    }
    let kind = match &table[idx as usize] {
        OwnedTy::Bool => TyKind::Bool,
        OwnedTy::Int(i) => TyKind::Int(*i),
        OwnedTy::Float(f) => TyKind::Float(*f),
        OwnedTy::Vec(e, n) => TyKind::Vec(*e, *n),
        OwnedTy::Mat(c, r) => TyKind::Mat(*c, *r),
        OwnedTy::Tuple(ts) => {
            TyKind::Tuple(ts.iter().map(|&i| restore_ty(types, i, table, memo)).collect())
        }
        OwnedTy::Array(el, n) => TyKind::Array(restore_ty(types, *el, table, memo), *n),
        OwnedTy::ArrayN(el, len) => TyKind::ArrayN(
            restore_ty(types, *el, table, memo),
            restore_ty(types, *len, table, memo),
        ),
        OwnedTy::ConstU32(n) => TyKind::ConstU32(*n),
        OwnedTy::Slice(el) => TyKind::Slice(restore_ty(types, *el, table, memo)),
        OwnedTy::Str => TyKind::Str,
        OwnedTy::Adt(adt, args) => {
            TyKind::Adt(*adt, args.iter().map(|&i| restore_ty(types, i, table, memo)).collect())
        }
        OwnedTy::Param(p) => TyKind::Param(*p),
        OwnedTy::Projection { self_ty, trait_, trait_args, name } => TyKind::Projection {
            self_ty: restore_ty(types, *self_ty, table, memo),
            trait_: *trait_,
            trait_args: trait_args.iter().map(|&i| restore_ty(types, i, table, memo)).collect(),
            name: name.clone(),
        },
        OwnedTy::Opaque(f, args) => {
            TyKind::Opaque(*f, args.iter().map(|&i| restore_ty(types, i, table, memo)).collect())
        }
        OwnedTy::FnPtr(ps, r, flags) => TyKind::FnPtr(
            ps.iter().map(|&i| restore_ty(types, i, table, memo)).collect(),
            restore_ty(types, *r, table, memo),
            *flags,
        ),
        OwnedTy::Closure(c, substs) => {
            TyKind::Closure(*c, substs.iter().map(|&i| restore_ty(types, i, table, memo)).collect())
        }
        OwnedTy::FnDef(f, substs) => {
            TyKind::FnDef(*f, substs.iter().map(|&i| restore_ty(types, i, table, memo)).collect())
        }
        OwnedTy::Never => TyKind::Never,
    };
    let id = types.intern(kind);
    memo[idx as usize] = Some(id);
    id
}

fn remap_callee(c: &mut mir::Callee, f: &mut impl FnMut(&mut TyId)) -> bool {
    match c {
        mir::Callee::Fn { args, .. }
        | mir::Callee::JobStart { args, .. }
        | mir::Callee::JobResume { args, .. } => {
            for a in args {
                f(a);
            }
            true
        }
        mir::Callee::TraitMethod { self_ty, trait_args, method_args, .. } => {
            f(self_ty);
            for a in trait_args {
                f(a);
            }
            for a in method_args {
                f(a);
            }
            true
        }
        mir::Callee::Builtin(_) | mir::Callee::Local(_) | mir::Callee::Clone => true,
        // `Callee::Value` carries a `thir::Expr` with nested `TyId`s; MIR lowering replaces it
        // with `Callee::Local`, so bail out of caching if it ever appears here.
        mir::Callee::Value(_) => false,
    }
}

fn remap_shader(s: &mut mir::Shader, f: &mut impl FnMut(&mut TyId)) {
    if let mir::Shader::Named(_, args, consts) = s {
        for a in args {
            f(a);
        }
        for (_, src) in consts {
            src.for_each_ty_mut(f);
        }
    }
}

fn remap_operand(op: &mut mir::Operand, f: &mut impl FnMut(&mut TyId)) {
    f(&mut op.ty);
}

fn remap_rvalue(rv: &mut mir::Rvalue, f: &mut impl FnMut(&mut TyId)) -> bool {
    match rv {
        mir::Rvalue::Use(o)
        | mir::Rvalue::Unary(_, o)
        | mir::Rvalue::ArrayRepeat(o, _)
        | mir::Rvalue::Convert(o) => remap_operand(o, f),
        mir::Rvalue::Binary(_, a, b) => {
            remap_operand(a, f);
            remap_operand(b, f);
        }
        mir::Rvalue::Adt { args, fields, .. } => {
            for a in args {
                f(a);
            }
            for o in fields {
                remap_operand(o, f);
            }
        }
        mir::Rvalue::Tuple(xs) | mir::Rvalue::Array(xs) | mir::Rvalue::Construct(xs) => {
            for o in xs {
                remap_operand(o, f);
            }
        }
        mir::Rvalue::Call(c) => {
            if !remap_callee(&mut c.callee, f) {
                return false;
            }
            for a in &mut c.args {
                if let mir::Arg::Take(o) = a {
                    remap_operand(o, f);
                }
            }
        }
        mir::Rvalue::FnRef(_, args) => {
            for a in args {
                f(a);
            }
        }
        mir::Rvalue::BorrowStruct { args, fields, .. } => {
            for a in args {
                f(a);
            }
            for a in fields {
                if let mir::Arg::Take(o) = a {
                    remap_operand(o, f);
                }
            }
        }
        mir::Rvalue::Dispatch(d) => {
            remap_shader(&mut d.kernel, f);
            for o in &mut d.groups {
                remap_operand(o, f);
            }
            if let Some(orig) = &mut d.origin {
                for o in orig {
                    remap_operand(o, f);
                }
            }
            if let Some(m) = &mut d.most {
                remap_operand(m, f);
            }
        }
        mir::Rvalue::Draw(d) => {
            remap_shader(&mut d.vertex, f);
            remap_shader(&mut d.fragment, f);
            remap_operand(&mut d.vertices, f);
            remap_operand(&mut d.instances, f);
            for o in &mut d.more {
                remap_operand(o, f);
            }
        }
        mir::Rvalue::Discriminant(_)
        | mir::Rvalue::Len(_)
        | mir::Rvalue::Closure(_)
        | mir::Rvalue::Const(_)
        | mir::Rvalue::Text(_)
        | mir::Rvalue::Embed(_)
        | mir::Rvalue::ConstParam(_) => {}
    }
    true
}

fn remap_mir_body(body: &mut mir::Body, f: &mut impl FnMut(&mut TyId)) -> bool {
    for l in &mut body.locals {
        f(&mut l.ty);
    }
    for c in &mut body.closures {
        f(&mut c.ret);
    }
    if let Some(h) = &mut body.hidden_ret {
        f(h);
    }
    for (callee, _, ty, _) in &mut body.discarded {
        if !remap_callee(callee, f) {
            return false;
        }
        f(ty);
    }
    for fbody in &mut body.fns {
        for blk in &mut fbody.blocks {
            for stmt in &mut blk.stmts {
                match &mut stmt.kind {
                    mir::StatementKind::Assign(_, rv) | mir::StatementKind::Eval(rv) => {
                        if !remap_rvalue(rv, f) {
                            return false;
                        }
                    }
                    mir::StatementKind::Bind { .. }
                    | mir::StatementKind::Check(_)
                    | mir::StatementKind::Live(_)
                    | mir::StatementKind::Dead(_)
                    | mir::StatementKind::Drop(_) => {}
                }
            }
            match &mut blk.term.kind {
                mir::TerminatorKind::If { cond, .. } => remap_operand(cond, f),
                mir::TerminatorKind::Return(Some(op)) => remap_operand(op, f),
                _ => {}
            }
        }
    }
    true
}

#[derive(Clone)]
pub(crate) struct CachedFnEntry {
    tys: Vec<OwnedTy>,
    diags: Vec<Diagnostic>,
    hidden: Option<u32>,
    mir: Option<mir::Body>,
    closure_sigs: Vec<(ClosureRef, Vec<u32>, u32, Vec<Mode>)>,
    used_consts: Vec<ConstId>,
}

fn sema_fn_cache() -> &'static RwLock<FxHashMap<[u8; 32], CachedFnSlot>> {
    static CACHE: OnceLock<RwLock<FxHashMap<[u8; 32], CachedFnSlot>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(FxHashMap::default()))
}

fn evict_lru_locked(guard: &mut FxHashMap<[u8; 32], CachedFnSlot>, target: usize) {
    if guard.len() <= target {
        return;
    }
    if target == 0 {
        guard.clear();
        guard.shrink_to_fit();
        return;
    }
    let mut order: Vec<([u8; 32], u64)> =
        guard.iter().map(|(&k, s)| (k, s.last_used.load(Ordering::Relaxed))).collect();
    let drop_n = order.len() - target;
    order.select_nth_unstable_by_key(drop_n, |&(_, t)| t);
    for &(k, _) in &order[..drop_n] {
        guard.remove(&k);
    }
    guard.shrink_to_fit();
}

pub(crate) fn clear() {
    if let Ok(mut guard) = sema_fn_cache().write() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

pub(crate) fn trim_to(max_entries: usize) {
    if let Ok(mut guard) = sema_fn_cache().write() {
        evict_lru_locked(&mut guard, max_entries);
    }
}

pub(crate) fn len() -> usize {
    sema_fn_cache().read().map(|g| g.len()).unwrap_or(0)
}

pub(crate) fn set_enabled(enabled: bool) {
    PROCESS_ENABLED.store(enabled, Ordering::Relaxed);
}

pub(crate) fn enabled() -> bool {
    PROCESS_ENABLED.load(Ordering::Relaxed)
        && std::env::var_os("WRELA_SEMA_CACHE").as_deref() != Some(std::ffi::OsStr::new("off"))
}

pub(crate) fn capture_entry(
    p: &Program,
    f: FnId,
    diags: &[Diagnostic],
    hidden: Option<TyId>,
    mir_body: Option<&mir::Body>,
    used_consts: Vec<ConstId>,
) -> Option<CachedFnEntry> {
    let mut tys = Vec::new();
    let mut seen = FxHashMap::default();
    let mut ok = true;

    let hidden_idx = match hidden {
        Some(h) => Some(capture_ty(&p.types, h, &mut tys, &mut seen)?),
        None => None,
    };

    let mir_remapped = match mir_body {
        Some(body) => {
            let mut b = body.clone();
            let remapped = remap_mir_body(&mut b, &mut |t| {
                if !ok {
                    return;
                }
                match capture_ty(&p.types, *t, &mut tys, &mut seen) {
                    Some(idx) => *t = TyId(idx),
                    None => ok = false,
                }
            });
            if !ok || !remapped {
                return None;
            }
            Some(b)
        }
        None => None,
    };

    // Snapshot closure signatures owned by `f`.
    let mut closure_sigs = Vec::new();
    if let Some(body) = mir_body
        && !body.closures.is_empty()
    {
        let guard = p.closure_sigs.read().unwrap_or_else(|e| e.into_inner());
        for cid in 0..body.closures.len() {
            let cref = ClosureRef { owner: Some(f), id: ClosureId(cid as u32) };
            if let Some((ps, ret, modes)) = guard.get(&cref) {
                let mut cps = Vec::with_capacity(ps.len());
                for &pt in ps {
                    cps.push(capture_ty(&p.types, pt, &mut tys, &mut seen)?);
                }
                let cret = capture_ty(&p.types, *ret, &mut tys, &mut seen)?;
                closure_sigs.push((cref, cps, cret, modes.clone()));
            }
        }
    }

    tys.shrink_to_fit();
    let mut diags_vec = diags.to_vec();
    diags_vec.shrink_to_fit();
    closure_sigs.shrink_to_fit();
    let mut used_consts = used_consts;
    used_consts.shrink_to_fit();
    Some(CachedFnEntry {
        tys,
        diags: diags_vec,
        hidden: hidden_idx,
        mir: mir_remapped,
        closure_sigs,
        used_consts,
    })
}

pub(crate) fn restore_entry(
    p: &Program,
    entry: &CachedFnEntry,
) -> (Vec<Diagnostic>, Option<TyId>, Option<mir::Body>) {
    let mut memo: Vec<Option<TyId>> = vec![None; entry.tys.len()];
    let mut remap = |idx: u32| restore_ty(&p.types, idx, &entry.tys, &mut memo);

    let hidden = entry.hidden.map(&mut remap);
    let mir = entry.mir.as_ref().map(|b| {
        let mut out = b.clone();
        remap_mir_body(&mut out, &mut |t| {
            *t = remap(t.0);
        });
        out
    });

    if !entry.closure_sigs.is_empty() {
        let mut guard = p.closure_sigs.write().unwrap_or_else(|e| e.into_inner());
        for (cref, ps, ret, modes) in &entry.closure_sigs {
            let rps: Vec<TyId> = ps.iter().map(|&i| remap(i)).collect();
            let rret = remap(*ret);
            guard.insert(*cref, (rps, rret, modes.clone()));
        }
    }
    for &c in &entry.used_consts {
        p.note_const_use(c);
    }

    (entry.diags.clone(), hidden, mir)
}

pub(crate) fn get(key: &[u8; 32]) -> Option<Arc<CachedFnEntry>> {
    let guard = sema_fn_cache().read().ok()?;
    let slot = guard.get(key)?;
    slot.last_used.store(LRU_TICK.fetch_add(1, Ordering::Relaxed), Ordering::Relaxed);
    Some(Arc::clone(&slot.entry))
}

pub(crate) fn put_batch(items: Vec<([u8; 32], CachedFnEntry)>) {
    if items.is_empty() {
        return;
    }
    let cap = max_cache_entries();
    if let Ok(mut guard) = sema_fn_cache().write() {
        if guard.len() + items.len() > cap {
            let keep = cap.saturating_sub(items.len()).min(cap * 3 / 4);
            evict_lru_locked(&mut guard, keep);
        }
        let now = LRU_TICK.fetch_add(1, Ordering::Relaxed);
        for (k, v) in items {
            if guard.len() < cap || guard.contains_key(&k) {
                guard.insert(
                    k,
                    CachedFnSlot { entry: Arc::new(v), last_used: AtomicU64::new(now) },
                );
            }
        }
    }
}

/// Computes a per-compile digest of all non-body declarations (packages, modules, import scopes,
/// generic params, ADTs, traits, impls, aliases, trait sets, constants, `--set` overrides, units,
/// job-held types, and all function signatures/attributes — excluding regular function bodies).
pub(crate) fn sig_env_hash(
    p: &Program,
    const_tys: &HashMap<ConstId, TyId>,
    consts: &BTreeMap<ConstId, (TyId, thir::Expr)>,
    memory_check_std: bool,
    sets: &[(String, String)],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"wrelasema\x00\x02");
    h.update([u8::from(memory_check_std)]);
    h.update(p.main.map_or(u32::MAX, |m| m.0).to_le_bytes());
    h.update(p.main_file.map_or(u32::MAX, |f| f.0).to_le_bytes());
    h.update((sets.len() as u32).to_le_bytes());
    for (k, v) in sets {
        feed_str(&mut h, k);
        feed_str(&mut h, v);
    }
    h.update((p.syntax_errors.len() as u32).to_le_bytes());
    for &sp in &p.syntax_errors {
        feed_span(&mut h, sp);
    }

    h.update((p.packages.len() as u32).to_le_bytes());
    for pkg in &p.packages {
        feed_str(&mut h, &pkg.name);
        h.update([
            match pkg.kind {
                PackageKind::Std => 0,
                PackageKind::Program => 1,
                PackageKind::Dependency => 2,
            },
            u8::from(pkg.unsafe_ok),
            u8::from(pkg.lifted),
        ]);
        h.update(pkg.root.0.to_le_bytes());
        h.update((pkg.deps.len() as u32).to_le_bytes());
        for (dn, did) in &pkg.deps {
            feed_str(&mut h, dn);
            h.update(did.0.to_le_bytes());
        }
    }

    h.update((p.modules.len() as u32).to_le_bytes());
    for m in &p.modules {
        h.update(m.package.0.to_le_bytes());
        h.update((m.path.len() as u32).to_le_bytes());
        for seg in &m.path {
            feed_str(&mut h, seg);
        }
        h.update((m.children.len() as u32).to_le_bytes());
        for (cn, cid) in &m.children {
            feed_str(&mut h, cn);
            h.update(cid.0.to_le_bytes());
        }
        h.update((m.broken.len() as u32).to_le_bytes());
        for b in &m.broken {
            feed_str(&mut h, b);
        }
        h.update((m.scope.len() as u32).to_le_bytes());
        for (name, binding) in &m.scope {
            feed_str(&mut h, name);
            feed_debug(&mut h, binding);
        }
    }

    h.update((p.params.len() as u32).to_le_bytes());
    for param in &p.params {
        feed_str(&mut h, &param.name);
        h.update([u8::from(param.is_self), u8::from(param.is_const)]);
        h.update((param.bounds.len() as u32).to_le_bytes());
        for tr in &param.bounds {
            feed_trait_ref(&mut h, &p.types, tr);
        }
        match param.fn_bound {
            Some(t) => {
                h.update([1u8]);
                feed_ty(&mut h, &p.types, t);
            }
            None => h.update([0u8]),
        }
    }

    h.update((p.adts.len() as u32).to_le_bytes());
    for (ai, adt) in p.adts.iter().enumerate() {
        feed_str(&mut h, &adt.name);
        h.update(adt.module.0.to_le_bytes());
        h.update([u8::from(adt.public), u8::from(adt.borrow)]);
        h.update((adt.generics.len() as u32).to_le_bytes());
        for g in &adt.generics {
            h.update(g.0.to_le_bytes());
        }
        h.update((adt.opt_in.len() as u32).to_le_bytes());
        for (tr, _) in &adt.opt_in {
            feed_trait_ref(&mut h, &p.types, tr);
        }
        match adt.entry {
            Some(f) => {
                h.update([1u8]);
                h.update(f.0.to_le_bytes());
            }
            None => h.update([0u8]),
        }
        feed_opt_debug(&mut h, adt.lang.as_ref());
        match &adt.diagnostic {
            Some(s) => {
                h.update([1u8]);
                feed_str(&mut h, s);
            }
            None => h.update([0u8]),
        }
        match &adt.kind {
            AdtKind::Struct(fields) => {
                h.update([0u8]);
                feed_fields(&mut h, p, fields);
            }
            AdtKind::Enum(variants) => {
                h.update([1u8]);
                h.update((variants.len() as u32).to_le_bytes());
                for v in variants {
                    feed_str(&mut h, &v.name);
                    h.update([v.shape as u8]);
                    h.update(v.discriminant.to_le_bytes());
                    feed_fields(&mut h, p, &v.fields);
                }
            }
        }
        h.update((adt.fn_fields.len() as u32).to_le_bytes());
        for (fname, pid) in &adt.fn_fields {
            feed_str(&mut h, fname);
            h.update(pid.0.to_le_bytes());
        }
        if let Some(pf) = p.packed.get(&AdtId(ai as u32)) {
            h.update([1u8]);
            h.update((pf.len() as u32).to_le_bytes());
            for f in pf {
                feed_str(&mut h, &f.name);
                h.update(f.shift.to_le_bytes());
                h.update(f.width.to_le_bytes());
                h.update([u8::from(f.public)]);
            }
        } else {
            h.update([0u8]);
        }
    }

    h.update((p.traits.len() as u32).to_le_bytes());
    for tr in &p.traits {
        feed_str(&mut h, &tr.name);
        h.update(tr.module.0.to_le_bytes());
        h.update([u8::from(tr.public), u8::from(tr.package_only), u8::from(tr.fieldwise)]);
        h.update(tr.self_param.0.to_le_bytes());
        h.update((tr.generics.len() as u32).to_le_bytes());
        for g in &tr.generics {
            h.update(g.0.to_le_bytes());
        }
        h.update((tr.supertraits.len() as u32).to_le_bytes());
        for st in &tr.supertraits {
            feed_trait_ref(&mut h, &p.types, st);
        }
        h.update((tr.assoc_types.len() as u32).to_le_bytes());
        for at in &tr.assoc_types {
            feed_str(&mut h, &at.name);
            h.update((at.bounds.len() as u32).to_le_bytes());
            for b in &at.bounds {
                feed_trait_ref(&mut h, &p.types, b);
            }
        }
        h.update((tr.methods.len() as u32).to_le_bytes());
        for m in &tr.methods {
            h.update(m.0.to_le_bytes());
        }
        feed_opt_debug(&mut h, tr.lang.as_ref());
        match &tr.diagnostic {
            Some(s) => {
                h.update([1u8]);
                feed_str(&mut h, s);
            }
            None => h.update([0u8]),
        }
        h.update(tr.field_param.map_or(u32::MAX, |fp| fp.0).to_le_bytes());
    }

    h.update((p.impls.len() as u32).to_le_bytes());
    for imp in &p.impls {
        h.update(imp.module.0.to_le_bytes());
        h.update([u8::from(imp.from_opt_in)]);
        h.update((imp.generics.len() as u32).to_le_bytes());
        for g in &imp.generics {
            h.update(g.0.to_le_bytes());
        }
        match &imp.trait_ref {
            Some(tr) => {
                h.update([1u8]);
                feed_trait_ref(&mut h, &p.types, tr);
            }
            None => h.update([0u8]),
        }
        feed_ty(&mut h, &p.types, imp.self_ty);
        h.update((imp.assoc_types.len() as u32).to_le_bytes());
        for (name, &ty) in &imp.assoc_types {
            feed_str(&mut h, name);
            feed_ty(&mut h, &p.types, ty);
        }
        h.update((imp.methods.len() as u32).to_le_bytes());
        for m in &imp.methods {
            h.update(m.0.to_le_bytes());
        }
    }

    h.update((p.aliases.len() as u32).to_le_bytes());
    for a in &p.aliases {
        feed_str(&mut h, &a.name);
        h.update(a.module.0.to_le_bytes());
        h.update([u8::from(a.public)]);
        h.update((a.generics.len() as u32).to_le_bytes());
        for g in &a.generics {
            h.update(g.0.to_le_bytes());
        }
        feed_ty(&mut h, &p.types, a.ty);
        h.update(a.defined_by.map_or(u32::MAX, |f| f.0).to_le_bytes());
    }

    h.update((p.trait_sets.len() as u32).to_le_bytes());
    for ts in &p.trait_sets {
        feed_str(&mut h, &ts.name);
        h.update(ts.module.0.to_le_bytes());
        h.update([u8::from(ts.public)]);
        h.update((ts.generics.len() as u32).to_le_bytes());
        for g in &ts.generics {
            h.update(g.0.to_le_bytes());
        }
        h.update((ts.traits.len() as u32).to_le_bytes());
        for tr in &ts.traits {
            feed_trait_ref(&mut h, &p.types, tr);
        }
    }

    h.update((p.consts.len() as u32).to_le_bytes());
    for (ci, c) in p.consts.iter().enumerate() {
        let cid = ConstId(ci as u32);
        feed_str(&mut h, &c.name);
        h.update(c.module.0.to_le_bytes());
        h.update([u8::from(c.public), u8::from(c.default)]);
        match c.fuel {
            Some(fl) => {
                h.update([1u8]);
                h.update(fl.to_le_bytes());
            }
            None => h.update([0u8]),
        }
        if let Some(&ty) = const_tys.get(&cid) {
            h.update([1u8]);
            feed_ty(&mut h, &p.types, ty);
        } else {
            h.update([0u8]);
        }
        if let Some(txt) = p.text(c.span) {
            feed_str(&mut h, txt);
        }
        // Hash the post-`--set` initializer AST as well, since `set::apply` replaces `c.value`
        // while keeping `c.span` pointing at the original un-overridden source text.
        feed_debug(&mut h, &c.value);
        if let Some((cty, _)) = consts.get(&cid) {
            h.update([1u8]);
            feed_ty(&mut h, &p.types, *cty);
        } else {
            h.update([0u8]);
        }
    }

    let mut units_sorted: Vec<(&String, &ConstId)> = p.units.iter().collect();
    units_sorted.sort_by_key(|(k, _)| *k);
    h.update((units_sorted.len() as u32).to_le_bytes());
    for (name, cid) in units_sorted {
        feed_str(&mut h, name);
        h.update(cid.0.to_le_bytes());
    }

    // All function SIGNATURES and attributes (excluding regular function bodies).
    h.update((p.fns.len() as u32).to_le_bytes());
    for fdef in &p.fns {
        feed_str(&mut h, &fdef.name);
        h.update(fdef.module.0.to_le_bytes());
        match fdef.owner {
            FnOwner::Free => h.update([0u8]),
            FnOwner::Impl(i) => {
                h.update([1u8]);
                h.update(i.0.to_le_bytes());
            }
            FnOwner::Trait(t) => {
                h.update([2u8]);
                h.update(t.0.to_le_bytes());
            }
            FnOwner::Const(c) => {
                h.update([3u8]);
                h.update(c.0.to_le_bytes());
            }
        }
        h.update([
            u8::from(fdef.public),
            u8::from(fdef.package_only),
            fdef.ret_mode as u8,
            u8::from(fdef.body.is_some()),
            u8::from(fdef.attrs.intrinsic),
            u8::from(fdef.attrs.unsafe_call),
            u8::from(fdef.attrs.strict.is_some()),
            u8::from(fdef.attrs.gpu.is_some()),
            u8::from(fdef.attrs.deterministic.is_some()),
            u8::from(fdef.attrs.audio.is_some()),
            u8::from(fdef.attrs.test.is_some()),
            u8::from(fdef.attrs.testing.is_some()),
            u8::from(fdef.attrs.assoc_const),
            u8::from(fdef.attrs.job.is_some()),
            u8::from(fdef.attrs.thread_entry.is_some()),
            u8::from(fdef.attrs.test_gpu),
            u8::from(fdef.attrs.test_both),
        ]);
        h.update(fdef.attrs.standin.map_or(u32::MAX, |(g, _)| g.0).to_le_bytes());
        match fdef.attrs.fuel {
            Some((fl, _)) => {
                h.update([1u8]);
                h.update(fl.to_le_bytes());
            }
            None => h.update([0u8]),
        }
        match fdef.attrs.budget {
            Some((w, wt, _)) => {
                h.update([1u8, u8::from(w.is_some()), u8::from(wt.is_some())]);
                h.update(w.unwrap_or(0).to_le_bytes());
                h.update(wt.unwrap_or(0).to_le_bytes());
            }
            None => h.update([0u8]),
        }
        feed_opt_debug(&mut h, fdef.attrs.test_run.as_ref());
        feed_opt_debug(&mut h, fdef.attrs.test_input.as_ref().map(|(i, _)| i));
        feed_opt_debug(&mut h, fdef.attrs.test_tool.as_ref());
        feed_opt_debug(&mut h, fdef.attrs.test_golden.as_ref());
        feed_slice_debug(&mut h, &fdef.attrs.test_hold);
        feed_slice_debug(&mut h, &fdef.attrs.effects);
        h.update((fdef.generics.len() as u32).to_le_bytes());
        for g in &fdef.generics {
            h.update(g.0.to_le_bytes());
        }
        h.update((fdef.params.len() as u32).to_le_bytes());
        for param in &fdef.params {
            feed_str(&mut h, &param.name);
            h.update([param.mode as u8, u8::from(param.is_self), u8::from(param.is_const)]);
            feed_ty(&mut h, &p.types, param.ty);
            if let Some(ref d) = param.default {
                h.update([1u8]);
                if let Some(txt) = p.text(d.span) {
                    feed_str(&mut h, txt);
                }
            } else {
                h.update([0u8]);
            }
        }
        feed_ty(&mut h, &p.types, fdef.ret);
        if let Some(ref op) = fdef.opaque {
            h.update([1u8]);
            h.update((op.len() as u32).to_le_bytes());
            for tr in op {
                feed_trait_ref(&mut h, &p.types, tr);
            }
        } else {
            h.update([0u8]);
        }
        match fdef.attrs.entry {
            None => h.update([0u8]),
            Some((Entry::Compute(wg), _)) => {
                h.update([1u8]);
                for x in wg {
                    h.update(x.to_le_bytes());
                }
            }
            Some((Entry::Vertex, _)) => h.update([2u8]),
            Some((Entry::Fragment, _)) => h.update([3u8]),
        }
        feed_opt_debug(&mut h, fdef.attrs.role.map(|(r, _)| r).as_ref());
        feed_opt_debug(&mut h, fdef.lang.as_ref());
        if fdef.attrs.assoc_const
            && let Some(txt) = p.text(fdef.span)
        {
            feed_str(&mut h, txt);
        }
    }

    let mut jobs_sorted: Vec<(&FnId, &JobHeld)> = p.job_held.iter().collect();
    jobs_sorted.sort_by_key(|(f, _)| f.0);
    h.update((jobs_sorted.len() as u32).to_le_bytes());
    for (fid, held) in jobs_sorted {
        h.update(fid.0.to_le_bytes());
        h.update(held.code.to_le_bytes());
        h.update((held.locals.len() as u32).to_le_bytes());
        for (name, idx, ty) in &held.locals {
            feed_str(&mut h, name);
            h.update(idx.to_le_bytes());
            feed_ty(&mut h, &p.types, *ty);
        }
    }

    h.finalize().into()
}

/// Computes the per-function cache key for `f`, or `None` when `f` should always check fresh
/// (associated constants, derived methods, bodyless intrinsics, or synthetic spans).
pub(crate) fn fn_body_key(
    sig_env: &[u8; 32],
    p: &Program,
    f: FnId,
    memory_check: bool,
) -> Option<[u8; 32]> {
    let def = p.func(f);
    if def.attrs.assoc_const || def.derived.is_some() || def.attrs.job.is_some() {
        return None;
    }
    let body = def.body.as_ref()?;
    let full_text = p.text(def.span)?;
    let body_text = p.text(body.span)?;
    let mut h = Sha256::new();
    h.update(b"wrelasema_fn\x00\x01");
    h.update(sig_env);
    h.update(f.0.to_le_bytes());
    h.update([u8::from(memory_check)]);
    feed_span(&mut h, def.span);
    feed_span(&mut h, def.name_span);
    feed_span(&mut h, def.sig_span);
    feed_span(&mut h, body.span);
    feed_str(&mut h, full_text);
    feed_str(&mut h, body_text);
    Some(h.finalize().into())
}

fn feed_str(h: &mut Sha256, s: &str) {
    h.update((s.len() as u32).to_le_bytes());
    h.update(s.as_bytes());
}

fn feed_span(h: &mut Sha256, sp: Span) {
    h.update(sp.file.0.to_le_bytes());
    h.update(sp.start.to_le_bytes());
    h.update(sp.end.to_le_bytes());
}

fn feed_fields(h: &mut Sha256, p: &Program, fields: &[FieldDef]) {
    h.update((fields.len() as u32).to_le_bytes());
    for f in fields {
        feed_str(h, &f.name);
        h.update([u8::from(f.public), u8::from(f.package_only), f.mode as u8]);
        feed_ty(h, &p.types, f.ty);
        if let Some(ref d) = f.default {
            h.update([1u8]);
            if let Some(txt) = p.text(d.span) {
                feed_str(h, txt);
            }
        } else {
            h.update([0u8]);
        }
    }
}

fn feed_trait_ref(h: &mut Sha256, types: &Types, tr: &TraitRef) {
    h.update(tr.trait_.0.to_le_bytes());
    h.update((tr.args.len() as u32).to_le_bytes());
    for &a in &tr.args {
        feed_ty(h, types, a);
    }
}

fn feed_ty(h: &mut Sha256, types: &Types, ty: TyId) {
    match types.kind(ty) {
        TyKind::Bool => h.update([0u8]),
        TyKind::Int(i) => h.update([1u8, *i as u8]),
        TyKind::Float(f) => h.update([2u8, *f as u8]),
        TyKind::Vec(e, n) => h.update([3u8, *e as u8, *n]),
        TyKind::Mat(c, r) => h.update([4u8, *c, *r]),
        TyKind::Tuple(ts) => {
            h.update([5u8]);
            h.update((ts.len() as u32).to_le_bytes());
            for &t in ts {
                feed_ty(h, types, t);
            }
        }
        TyKind::Array(el, n) => {
            h.update([6u8]);
            h.update(n.to_le_bytes());
            feed_ty(h, types, *el);
        }
        TyKind::ArrayN(el, len) => {
            h.update([7u8]);
            feed_ty(h, types, *el);
            feed_ty(h, types, *len);
        }
        TyKind::ConstU32(n) => {
            h.update([8u8]);
            h.update(n.to_le_bytes());
        }
        TyKind::Slice(el) => {
            h.update([9u8]);
            feed_ty(h, types, *el);
        }
        TyKind::Str => h.update([10u8]),
        TyKind::Adt(adt, args) => {
            h.update([11u8]);
            h.update(adt.0.to_le_bytes());
            h.update((args.len() as u32).to_le_bytes());
            for &a in args {
                feed_ty(h, types, a);
            }
        }
        TyKind::Param(p) => {
            h.update([12u8]);
            h.update(p.0.to_le_bytes());
        }
        TyKind::Projection { self_ty, trait_, trait_args, name } => {
            h.update([13u8]);
            h.update(trait_.0.to_le_bytes());
            feed_str(h, name);
            feed_ty(h, types, *self_ty);
            h.update((trait_args.len() as u32).to_le_bytes());
            for &a in trait_args {
                feed_ty(h, types, a);
            }
        }
        TyKind::Opaque(f, args) => {
            h.update([14u8]);
            h.update(f.0.to_le_bytes());
            h.update((args.len() as u32).to_le_bytes());
            for &a in args {
                feed_ty(h, types, a);
            }
        }
        TyKind::FnPtr(ps, r, flags) => {
            h.update([15u8]);
            h.update(flags.modes.to_le_bytes());
            h.update([
                u8::from(flags.deterministic),
                u8::from(flags.parallel),
                u8::from(flags.audio),
            ]);
            h.update((ps.len() as u32).to_le_bytes());
            for &pt in ps {
                feed_ty(h, types, pt);
            }
            feed_ty(h, types, *r);
        }
        TyKind::Closure(c, substs) => {
            h.update([16u8]);
            h.update(c.owner.map_or(u32::MAX, |f| f.0).to_le_bytes());
            h.update(c.id.0.to_le_bytes());
            h.update((substs.len() as u32).to_le_bytes());
            for &s in substs {
                feed_ty(h, types, s);
            }
        }
        TyKind::FnDef(f, substs) => {
            h.update([17u8]);
            h.update(f.0.to_le_bytes());
            h.update((substs.len() as u32).to_le_bytes());
            for &s in substs {
                feed_ty(h, types, s);
            }
        }
        TyKind::Var(v) => {
            h.update([18u8]);
            h.update(v.0.to_le_bytes());
        }
        TyKind::Never => h.update([19u8]),
        TyKind::Error => h.update([20u8]),
    }
}

struct Sha256Fmt<'a> {
    h: &'a mut Sha256,
    len: u64,
}

impl std::fmt::Write for Sha256Fmt<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.h.update(s.as_bytes());
        self.len += s.len() as u64;
        Ok(())
    }
}

fn feed_debug<T: std::fmt::Debug>(h: &mut Sha256, value: &T) {
    let mut w = Sha256Fmt { h, len: 0 };
    let _ = write!(w, "{value:?}");
    let len = w.len;
    h.update(len.to_le_bytes());
}

fn feed_opt_debug<T: std::fmt::Debug>(h: &mut Sha256, value: Option<&T>) {
    match value {
        None => h.update([0u8]),
        Some(v) => {
            h.update([1u8]);
            feed_debug(h, v);
        }
    }
}

fn feed_slice_debug<T: std::fmt::Debug>(h: &mut Sha256, slice: &[T]) {
    h.update((slice.len() as u32).to_le_bytes());
    for item in slice {
        feed_debug(h, item);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_diag::FileId;

    #[test]
    fn sig_env_hash_tracks_sets_syntax_errors_and_attrs() {
        let mut p = Program::default();
        let const_tys = HashMap::new();
        let consts = BTreeMap::new();

        let h0 = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        let h_set_a =
            sig_env_hash(&p, &const_tys, &consts, true, &[("SCENE".into(), "21".into())]);
        let h_set_b =
            sig_env_hash(&p, &const_tys, &consts, true, &[("SCENE".into(), "15".into())]);
        assert_ne!(h0, h_set_a, "--set must change sig_env_hash");
        assert_ne!(h_set_a, h_set_b, "different --set values must produce distinct hashes");

        // Moving a syntax error to another span with the same count must bust.
        p.syntax_errors.push(Span::new(FileId(1), 0, 5));
        let h_err_a = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        p.syntax_errors[0] = Span::new(FileId(2), 10, 15);
        let h_err_b = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        assert_ne!(h_err_a, h_err_b, "moving a syntax error span must change sig_env_hash");
        p.syntax_errors.clear();

        // Editing trait @diagnostic must bust.
        let self_param = p.new_param(ParamDef::new("Self".into(), Span::new(FileId(0), 0, 0)));
        p.traits.push(TraitDef {
            name: "T".into(),
            module: ModuleId(0),
            generics: Vec::new(),
            self_param,
            supertraits: Vec::new(),
            assoc_types: Vec::new(),
            methods: Vec::new(),
            public: true,
            package_only: false,
            span: Span::new(FileId(0), 0, 0),
            lang: None,
            fieldwise: false,
            diagnostic: Some("msg a".into()),
            field_param: None,
        });
        let h_tr_a = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        p.traits[0].diagnostic = Some("msg b".into());
        let h_tr_b = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        assert_ne!(h_tr_a, h_tr_b, "trait @diagnostic edits must change sig_env_hash");

        // Editing @standin target or @thread_entry must bust.
        p.fns.push(FnDef {
            name: "f".into(),
            module: ModuleId(0),
            owner: FnOwner::Free,
            generics: Vec::new(),
            params: Vec::new(),
            ret: p.types.unit,
            ret_mode: RetMode::Owned,
            opaque: None,
            attrs: FnAttrs::default(),
            body: None,
            public: true,
            package_only: false,
            span: Span::new(FileId(0), 0, 0),
            name_span: Span::new(FileId(0), 0, 0),
            sig_span: Span::new(FileId(0), 0, 0),
            lang: None,
            derived: None,
        });
        let h_fn_0 = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        p.fns[0].attrs.standin = Some((FnId(1), Span::new(FileId(0), 0, 0)));
        let h_fn_s1 = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        p.fns[0].attrs.standin = Some((FnId(2), Span::new(FileId(0), 0, 0)));
        let h_fn_s2 = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        assert_ne!(h_fn_0, h_fn_s1);
        assert_ne!(h_fn_s1, h_fn_s2, "changing @standin target must change sig_env_hash");
        p.fns[0].attrs.thread_entry = Some(Span::new(FileId(0), 0, 0));
        let h_fn_te = sig_env_hash(&p, &const_tys, &consts, true, &[]);
        assert_ne!(h_fn_s2, h_fn_te, "adding @thread_entry must change sig_env_hash");
    }

    #[test]
    fn evict_lru_keeps_most_recently_used_entries() {
        let empty = || CachedFnEntry {
            tys: Vec::new(),
            diags: Vec::new(),
            hidden: None,
            mir: None,
            closure_sigs: Vec::new(),
            used_consts: Vec::new(),
        };
        let mut map = FxHashMap::default();
        for i in 0..5u8 {
            let mut k = [0u8; 32];
            k[0] = i;
            map.insert(k, CachedFnSlot { entry: Arc::new(empty()), last_used: AtomicU64::new(i as u64) });
        }
        // Touch key 0 so it becomes newest (tick 100).
        let mut k0 = [0u8; 32];
        k0[0] = 0;
        map.get(&k0).unwrap().last_used.store(100, Ordering::Relaxed);

        evict_lru_locked(&mut map, 2);
        assert_eq!(map.len(), 2);
        assert!(map.contains_key(&k0), "recently touched entry must be kept");
        let mut k4 = [0u8; 32];
        k4[0] = 4;
        assert!(map.contains_key(&k4), "second-newest entry must be kept");
    }
}
