//! Persistent content-addressed cache of passing `@test` results.
//!
//! Each plain `@test` function is pure and runs in its own isolated WASM memory. Its cache key is
//! a SHA-256 over the compiler binary digest, `std` sources, build flags (`fuel`, `no_simd`),
//! embedded files, and the transitive semantic closure reachable from the test function (all
//! reachable function source slices and attributes, reachable ADT definitions, trait impls of
//! referenced traits, and evaluated constant values in `BuildData::values`).
//!
//! Only passing tests are cached (failing tests always re-run). Entries live in
//! `$WRELA_TEST_CACHE/<version>` (default `~/.wrela/test-cache/<version>`). Set
//! `WRELA_TEST_CACHE=off` or pass `--no-cache` to `wrela test` to disable.

use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use wrela_diag::{SourceMap, Span};
use wrela_ir as ir;
use wrela_lower::{BuildData, Value};
use wrela_sema::Checked;
use wrela_sema::defs::{AdtKind, FnOwner};
use wrela_sema::mir::{self, FnUse, LocalKind, Rvalue};
use wrela_sema::ty::{AdtId, ConstId, FnId, ImplId, TraitId, TyId, TyKind};

const MAGIC: &[u8; 8] = b"wrelat\x00\x02";
const VERSION: &str = env!("CARGO_PKG_VERSION");
const KEY_BYTES: usize = 64;
const CHECKSUM_BYTES: usize = 32;
const KEEP_FOR: std::time::Duration = std::time::Duration::from_secs(7 * 24 * 3600);
const SWEPT: &str = ".swept";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Persistent cache of passing plain `@test` results for one test invocation.
pub(crate) struct DiskTestCache {
    dir: PathBuf,
    exe_hash: [u8; 32],
    std_hash: [u8; 32],
    embeds_hash: [u8; 32],
}

impl DiskTestCache {
    pub(crate) fn open(sources: &SourceMap, data: &BuildData) -> Option<DiskTestCache> {
        let dir = cache_dir()?;
        let exe_hash = crate::pipeline_cache::exe_sha256()?;
        let std_hash = crate::pipeline_cache::std_sources_sha256(sources);
        let embeds_hash = embeds_sha256(data);
        clean_if_due(&dir);
        Some(DiskTestCache { dir, exe_hash, std_hash, embeds_hash })
    }

    pub(crate) fn key(
        &self,
        checked: &Checked,
        sources: &SourceMap,
        data: &BuildData,
        test_fn: FnId,
        fuel: u64,
    ) -> String {
        let p = &checked.program;
        let mut fns: BTreeSet<FnId> = BTreeSet::new();
        let mut consts: BTreeSet<ConstId> = BTreeSet::new();
        let mut adts: BTreeSet<AdtId> = BTreeSet::new();
        let mut expanded_adts: BTreeSet<AdtId> = BTreeSet::new();
        let mut traits: BTreeSet<TraitId> = BTreeSet::new();
        let mut impls: BTreeSet<ImplId> = BTreeSet::new();
        let mut seen_tys: BTreeSet<TyId> = BTreeSet::new();
        let mut queue: VecDeque<FnId> = VecDeque::new();

        let enqueue_fn = |f: FnId, fns: &mut BTreeSet<FnId>, q: &mut VecDeque<FnId>| {
            if fns.insert(f) {
                q.push_back(f);
            }
        };
        let enqueue_trait = |tr: TraitId,
                             traits: &mut BTreeSet<TraitId>,
                             impls: &mut BTreeSet<ImplId>,
                             fns: &mut BTreeSet<FnId>,
                             q: &mut VecDeque<FnId>| {
            if traits.insert(tr)
                && let Some(tr_impls) = p.impls_of_trait.get(&tr)
            {
                for &imp in tr_impls {
                    impls.insert(imp);
                    for &m in &p.impls[imp.index()].methods {
                        if fns.insert(m) {
                            q.push_back(m);
                        }
                    }
                }
            }
        };

        enqueue_fn(test_fn, &mut fns, &mut queue);

        loop {
            while let Some(f) = queue.pop_front() {
                let def = p.func(f);
                if let FnOwner::Impl(imp) = def.owner {
                    impls.insert(imp);
                }
                for param in &def.params {
                    collect_ty(p, param.ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                }
                collect_ty(p, def.ret, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                if let Some(body) = checked.mir.get(&f) {
                    for l in &body.locals {
                        collect_ty(p, l.ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                        if let LocalKind::Const(c) = l.kind {
                            consts.insert(c);
                        }
                    }
                    for (stmt, rv) in mir::rvalues(body) {
                        mir::fn_uses(p, stmt, rv, |u, _| match u {
                            FnUse::Trait(method, ty) => {
                                collect_ty(p, ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                                enqueue_fn(method, &mut fns, &mut queue);
                                if let FnOwner::Trait(tr) = p.func(method).owner {
                                    enqueue_trait(
                                        tr,
                                        &mut traits,
                                        &mut impls,
                                        &mut fns,
                                        &mut queue,
                                    );
                                }
                            }
                            other => enqueue_fn(other.func(), &mut fns, &mut queue),
                        });
                        if let Rvalue::Adt { adt, args, .. } = rv {
                            adts.insert(*adt);
                            for &a in args {
                                collect_ty(p, a, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                            }
                        }
                    }
                }
            }
            // Expand newly discovered ADTs' inherent impls (covers Drop/Clone/derive hooks) and
            // continue until fixed point so every inherent method's params, return type, and body
            // are transitively collected.
            let new_adts: Vec<AdtId> =
                adts.iter().copied().filter(|a| expanded_adts.insert(*a)).collect();
            if new_adts.is_empty() {
                break;
            }
            for adt in new_adts {
                if let Some(inherent) = p.inherent_impls.get(&adt) {
                    for &imp in inherent {
                        impls.insert(imp);
                        for &m in &p.impls[imp.index()].methods {
                            enqueue_fn(m, &mut fns, &mut queue);
                        }
                    }
                }
            }
            if queue.is_empty() {
                break;
            }
        }

        // Hash compiler digest, std, embeds, flags, reached items, impl headers/assoc types,
        // aliases, trait sets, file imports, and evaluated constant values.
        let mut h = Sha256::new();
        h.update(MAGIC);
        h.update(self.exe_hash);
        h.update(self.std_hash);
        h.update(self.embeds_hash);
        h.update(fuel.to_le_bytes());
        h.update([
            u8::from(data.no_simd),
            u8::from(data.relaxed_simd),
            u8::from(data.debug),
            u8::from(data.testing),
            u8::from(data.lift.is_some()),
        ]);
        feed_str(&mut h, data.role.name());
        let test_def = p.func(test_fn);
        feed_str(&mut h, &test_def.name);

        h.update((fns.len() as u32).to_le_bytes());
        for f in fns {
            let def = p.func(f);
            feed_str(&mut h, &def.name);
            h.update([u8::from(def.attrs.strict.is_some())]);
            if let Some((fl, _)) = def.attrs.fuel {
                h.update([1u8]);
                h.update(fl.to_le_bytes());
            } else {
                h.update([0u8]);
            }
            feed_span_text(&mut h, sources, def.span);
        }

        h.update((adts.len() as u32).to_le_bytes());
        for adt in adts {
            let def = p.adt(adt);
            feed_str(&mut h, &def.name);
            feed_span_text(&mut h, sources, def.span);
        }

        h.update((impls.len() as u32).to_le_bytes());
        for imp in impls {
            let def = &p.impls[imp.index()];
            feed_span_text(&mut h, sources, def.span);
            h.update((def.assoc_types.len() as u32).to_le_bytes());
            for (name, &ty) in &def.assoc_types {
                feed_str(&mut h, name);
                feed_str(&mut h, &p.display_ty(ty));
            }
        }

        h.update((p.aliases.len() as u32).to_le_bytes());
        for a in &p.aliases {
            feed_str(&mut h, &a.name);
            feed_span_text(&mut h, sources, a.span);
        }
        h.update((p.trait_sets.len() as u32).to_le_bytes());
        for ts in &p.trait_sets {
            feed_str(&mut h, &ts.name);
            feed_span_text(&mut h, sources, ts.span);
        }
        // Hash every non-std file's `use` lines so import resolution changes always invalidate.
        for (fid, file) in sources.files() {
            if file.name.starts_with("<std::") {
                continue;
            }
            h.update(fid.0.to_le_bytes());
            for line in file.text.lines() {
                let t = line.trim_start();
                if t.starts_with("use ") || t.starts_with("pub use ") {
                    feed_str(&mut h, t);
                }
            }
        }

        // Hash explicitly reached constants' source text + all evaluated constant values.
        h.update((consts.len() as u32).to_le_bytes());
        for c in consts {
            let def = p.const_(c);
            feed_str(&mut h, &def.name);
            feed_span_text(&mut h, sources, def.span);
        }
        h.update((data.values.len() as u32).to_le_bytes());
        for (&c, val) in &data.values {
            let def = p.const_(c);
            feed_str(&mut h, &def.name);
            feed_value(&mut h, val);
        }
        // Also hash every literal constant in the program's packages (tiny: a few hundred items),
        // because literal constants are folded before MIR and don't appear in `data.values`.
        h.update((p.consts.len() as u32).to_le_bytes());
        for def in &p.consts {
            feed_str(&mut h, &def.name);
            feed_span_text(&mut h, sources, def.span);
        }

        let mut out = String::with_capacity(KEY_BYTES);
        for b in h.finalize() {
            let _ = write!(out, "{b:02x}");
        }
        out
    }

    pub(crate) fn get(&self, key: &str) -> Option<wrela_host::Traced> {
        let ram = ram_test_cache();
        if let Ok(guard) = ram.read()
            && let Some(hit) = guard.get(key)
        {
            return Some(hit.clone());
        }
        let path = self.dir.join(format!("{key}.wtc"));
        crate::ensure_no_symlink_path(&self.dir, &path).ok()?;
        let bytes = std::fs::read(&path).ok()?;
        let traced = decode(key, &bytes)?;
        if let Ok(mut guard) = ram.write() {
            if guard.len() >= 1024 {
                guard.clear();
            }
            guard.insert(key.to_string(), traced.clone());
        }
        Some(traced)
    }

    pub(crate) fn put(&self, key: &str, traced: &wrela_host::Traced) {
        if let Ok(mut guard) = ram_test_cache().write() {
            if guard.len() >= 1024 {
                guard.clear();
            }
            guard.insert(key.to_string(), traced.clone());
        }
        if let Some(bytes) = encode(key, traced) {
            write_atomic(&self.dir, key, &bytes);
        }
    }
}

fn ram_test_cache()
-> &'static std::sync::RwLock<std::collections::HashMap<String, wrela_host::Traced>> {
    static RAM: std::sync::OnceLock<
        std::sync::RwLock<std::collections::HashMap<String, wrela_host::Traced>>,
    > = std::sync::OnceLock::new();
    RAM.get_or_init(|| std::sync::RwLock::new(std::collections::HashMap::new()))
}

/// Computes a transitive semantic digest for all computed constants in `pending` (all reachable
/// functions, ADTs, traits, impls, aliases, trait sets, file imports, constant definitions,
/// `--set` overrides, embedded files, `std` sources, `exe` digest, and `options`). Lets
/// `wrela daemon` reuse all computed constants from RAM (< 5 ms) across GPU shader, helper,
/// comment, and scene edits that do not touch any constant's transitive closure.
pub(crate) fn const_set_digest(
    checked: &Checked,
    sources: &SourceMap,
    data: &BuildData,
    options: &str,
    set: &[(String, String)],
    pending: &[ConstId],
) -> [u8; 32] {
    let p = &checked.program;
    let mut fns: BTreeSet<FnId> = BTreeSet::new();
    let mut consts: BTreeSet<ConstId> = BTreeSet::new();
    let mut adts: BTreeSet<AdtId> = BTreeSet::new();
    let mut expanded_adts: BTreeSet<AdtId> = BTreeSet::new();
    let mut traits: BTreeSet<TraitId> = BTreeSet::new();
    let mut impls: BTreeSet<ImplId> = BTreeSet::new();
    let mut seen_tys: BTreeSet<TyId> = BTreeSet::new();
    let mut queue: VecDeque<FnId> = VecDeque::new();

    let enqueue_fn = |f: FnId, fns: &mut BTreeSet<FnId>, q: &mut VecDeque<FnId>| {
        if fns.insert(f) {
            q.push_back(f);
        }
    };
    let enqueue_trait = |tr: TraitId,
                         traits: &mut BTreeSet<TraitId>,
                         impls: &mut BTreeSet<ImplId>,
                         fns: &mut BTreeSet<FnId>,
                         q: &mut VecDeque<FnId>| {
        if traits.insert(tr)
            && let Some(tr_impls) = p.impls_of_trait.get(&tr)
        {
            for &imp in tr_impls {
                impls.insert(imp);
                for &m in &p.impls[imp.index()].methods {
                    if fns.insert(m) {
                        q.push_back(m);
                    }
                }
            }
        }
    };

    for &c in pending {
        consts.insert(c);
        enqueue_fn(p.const_(c).eval, &mut fns, &mut queue);
    }

    loop {
        while let Some(f) = queue.pop_front() {
            let def = p.func(f);
            if let FnOwner::Impl(imp) = def.owner {
                impls.insert(imp);
            }
            for param in &def.params {
                collect_ty(p, param.ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
            }
            collect_ty(p, def.ret, &mut seen_tys, &mut adts, &mut fns, &mut queue);
            if let Some(body) = checked.mir.get(&f) {
                for l in &body.locals {
                    collect_ty(p, l.ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                    if let LocalKind::Const(c) = l.kind
                        && consts.insert(c)
                    {
                        enqueue_fn(p.const_(c).eval, &mut fns, &mut queue);
                    }
                }
                for (stmt, rv) in mir::rvalues(body) {
                    mir::fn_uses(p, stmt, rv, |u, _| match u {
                        FnUse::Trait(method, ty) => {
                            collect_ty(p, ty, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                            enqueue_fn(method, &mut fns, &mut queue);
                            if let FnOwner::Trait(tr) = p.func(method).owner {
                                enqueue_trait(tr, &mut traits, &mut impls, &mut fns, &mut queue);
                            }
                        }
                        other => enqueue_fn(other.func(), &mut fns, &mut queue),
                    });
                    if let Rvalue::Const(c) = rv
                        && consts.insert(*c)
                    {
                        enqueue_fn(p.const_(*c).eval, &mut fns, &mut queue);
                    }
                    if let Rvalue::Adt { adt, args, .. } = rv {
                        adts.insert(*adt);
                        for &a in args {
                            collect_ty(p, a, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                        }
                    }
                }
            }
        }
        let new_adts: Vec<AdtId> =
            adts.iter().copied().filter(|a| expanded_adts.insert(*a)).collect();
        if new_adts.is_empty() {
            break;
        }
        for adt in new_adts {
            if let Some(inherent) = p.inherent_impls.get(&adt) {
                for &imp in inherent {
                    impls.insert(imp);
                    for &m in &p.impls[imp.index()].methods {
                        enqueue_fn(m, &mut fns, &mut queue);
                    }
                }
            }
        }
        if queue.is_empty() {
            break;
        }
    }

    let mut h = Sha256::new();
    h.update(b"wrelac_mem\x00\x04");
    if let Some(eh) = crate::pipeline_cache::exe_sha256() {
        h.update(eh);
    }
    h.update(crate::pipeline_cache::std_sources_sha256(sources));
    h.update(embeds_sha256(data));
    feed_str(&mut h, options);
    // Include `--set K=V` overrides in canonical order so `--set SCENE=...` always invalidates.
    let mut sorted_set: Vec<(&str, &str)> =
        set.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    sorted_set.sort();
    h.update((sorted_set.len() as u32).to_le_bytes());
    for (k, v) in sorted_set {
        feed_str(&mut h, k);
        feed_str(&mut h, v);
    }
    h.update((fns.len() as u32).to_le_bytes());
    for f in fns {
        let def = p.func(f);
        feed_str(&mut h, &def.name);
        h.update([u8::from(def.attrs.strict.is_some())]);
        if let Some((fl, _)) = def.attrs.fuel {
            h.update([1u8]);
            h.update(fl.to_le_bytes());
        } else {
            h.update([0u8]);
        }
        feed_span_text(&mut h, sources, def.span);
    }
    h.update((adts.len() as u32).to_le_bytes());
    for adt in adts {
        let def = p.adt(adt);
        feed_str(&mut h, &def.name);
        feed_span_text(&mut h, sources, def.span);
    }
    h.update((impls.len() as u32).to_le_bytes());
    for imp in impls {
        let def = &p.impls[imp.index()];
        feed_span_text(&mut h, sources, def.span);
        h.update((def.assoc_types.len() as u32).to_le_bytes());
        for (name, &ty) in &def.assoc_types {
            feed_str(&mut h, name);
            feed_str(&mut h, &p.display_ty(ty));
        }
    }
    h.update((p.aliases.len() as u32).to_le_bytes());
    for a in &p.aliases {
        feed_str(&mut h, &a.name);
        feed_span_text(&mut h, sources, a.span);
    }
    h.update((p.trait_sets.len() as u32).to_le_bytes());
    for ts in &p.trait_sets {
        feed_str(&mut h, &ts.name);
        feed_span_text(&mut h, sources, ts.span);
    }
    for (fid, file) in sources.files() {
        if file.name.starts_with("<std::") {
            continue;
        }
        h.update(fid.0.to_le_bytes());
        for line in file.text.lines() {
            let t = line.trim_start();
            if t.starts_with("use ") || t.starts_with("pub use ") {
                feed_str(&mut h, t);
            }
        }
    }
    h.update((p.consts.len() as u32).to_le_bytes());
    for def in &p.consts {
        feed_str(&mut h, &def.name);
        if let Some(fl) = def.fuel {
            h.update([1u8]);
            h.update(fl.to_le_bytes());
        } else {
            h.update([0u8]);
        }
        feed_span_text(&mut h, sources, def.span);
    }
    h.update((pending.len() as u32).to_le_bytes());
    for &c in pending {
        h.update(c.0.to_le_bytes());
        let def = p.const_(c);
        feed_str(&mut h, &def.name);
        feed_span_text(&mut h, sources, def.span);
    }
    h.finalize().into()
}

fn collect_ty(
    p: &wrela_sema::program::Program,
    ty: TyId,
    seen: &mut BTreeSet<TyId>,
    adts: &mut BTreeSet<AdtId>,
    fns: &mut BTreeSet<FnId>,
    queue: &mut VecDeque<FnId>,
) {
    if !seen.insert(ty) {
        return;
    }
    match p.types.kind(ty) {
        TyKind::Adt(adt, args) => {
            let adt = *adt;
            let args = args.clone();
            if adts.insert(adt) {
                let mut field_tys = Vec::new();
                match &p.adt(adt).kind {
                    AdtKind::Struct(fields) => {
                        for f in fields {
                            field_tys.push(f.ty);
                        }
                    }
                    AdtKind::Enum(variants) => {
                        for v in variants {
                            for f in &v.fields {
                                field_tys.push(f.ty);
                            }
                        }
                    }
                }
                for ft in field_tys {
                    collect_ty(p, ft, seen, adts, fns, queue);
                }
            }
            for a in args {
                collect_ty(p, a, seen, adts, fns, queue);
            }
        }
        TyKind::Tuple(ts) => {
            let ts = ts.clone();
            for t in ts {
                collect_ty(p, t, seen, adts, fns, queue);
            }
        }
        TyKind::Array(el, _) | TyKind::Slice(el) => collect_ty(p, *el, seen, adts, fns, queue),
        TyKind::ArrayN(el, len) => {
            let (el, len) = (*el, *len);
            collect_ty(p, el, seen, adts, fns, queue);
            collect_ty(p, len, seen, adts, fns, queue);
        }
        TyKind::Projection { self_ty, trait_args, .. } => {
            let self_ty = *self_ty;
            let trait_args = trait_args.clone();
            collect_ty(p, self_ty, seen, adts, fns, queue);
            for a in trait_args {
                collect_ty(p, a, seen, adts, fns, queue);
            }
        }
        TyKind::Opaque(fn_id, args) => {
            let fn_id = *fn_id;
            let args = args.clone();
            if fns.insert(fn_id) {
                queue.push_back(fn_id);
            }
            for a in args {
                collect_ty(p, a, seen, adts, fns, queue);
            }
        }
        TyKind::FnPtr(ps, r, _) => {
            let ps = ps.clone();
            let r = *r;
            for pt in ps {
                collect_ty(p, pt, seen, adts, fns, queue);
            }
            collect_ty(p, r, seen, adts, fns, queue);
        }
        TyKind::Closure(_, substs) => {
            let substs = substs.clone();
            for st in substs {
                collect_ty(p, st, seen, adts, fns, queue);
            }
        }
        _ => {}
    }
}

fn embeds_sha256(data: &BuildData) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update((data.embeds.len() as u32).to_le_bytes());
    for (path, bytes) in &data.embeds {
        feed_str(&mut h, path);
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes.as_ref());
    }
    h.finalize().into()
}

fn feed_str(h: &mut Sha256, s: &str) {
    h.update((s.len() as u32).to_le_bytes());
    h.update(s.as_bytes());
}

fn feed_span_text(h: &mut Sha256, sources: &SourceMap, span: Span) {
    let file = sources.file(span.file);
    let text = file.text.as_bytes();
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).clamp(start, text.len());
    let slice = &text[start..end];
    h.update((slice.len() as u32).to_le_bytes());
    h.update(slice);
}

fn feed_value(h: &mut Sha256, v: &Value) {
    match v {
        Value::Scalar(c) => {
            h.update([0u8]);
            match *c {
                ir::Const::Bool(b) => h.update([0u8, u8::from(b)]),
                ir::Const::I32(x) => {
                    h.update([1u8]);
                    h.update(x.to_le_bytes());
                }
                ir::Const::U32(x) => {
                    h.update([2u8]);
                    h.update(x.to_le_bytes());
                }
                ir::Const::I64(x) => {
                    h.update([3u8]);
                    h.update(x.to_le_bytes());
                }
                ir::Const::U64(x) => {
                    h.update([4u8]);
                    h.update(x.to_le_bytes());
                }
                ir::Const::F16(x) => {
                    h.update([5u8]);
                    h.update(x.to_bits().to_le_bytes());
                }
                ir::Const::F32(x) => {
                    h.update([6u8]);
                    h.update(x.to_bits().to_le_bytes());
                }
                ir::Const::F64(x) => {
                    h.update([7u8]);
                    h.update(x.to_bits().to_le_bytes());
                }
                ir::Const::Small(s, x) => {
                    h.update([8u8, s as u8]);
                    h.update(x.to_le_bytes());
                }
            }
        }
        Value::Parts(vs) => {
            h.update([1u8]);
            h.update((vs.len() as u32).to_le_bytes());
            for x in vs {
                feed_value(h, x);
            }
        }
        Value::Variant(tag, payload) => {
            h.update([2u8]);
            h.update(tag.to_le_bytes());
            match payload {
                Some(p) => {
                    h.update([1u8]);
                    feed_value(h, p);
                }
                None => h.update([0u8]),
            }
        }
        Value::Points(vs) => {
            h.update([3u8]);
            h.update((vs.len() as u32).to_le_bytes());
            for x in vs {
                feed_value(h, x);
            }
        }
        Value::Bytes(bs) => {
            h.update([4u8]);
            h.update((bs.len() as u64).to_le_bytes());
            h.update(bs);
        }
    }
}

fn cache_dir() -> Option<PathBuf> {
    let named = std::env::var_os("WRELA_TEST_CACHE").filter(|d| !d.is_empty());
    if named.as_deref() == Some(std::ffi::OsStr::new("off")) {
        return None;
    }
    let base = match named {
        Some(d) => PathBuf::from(d),
        None => {
            // Avoid polluting or reading the user's `~/.wrela/test-cache` from `cargo test`
            // unit/integration binaries unless `WRELA_TEST_CACHE` is explicitly set.
            if cfg!(test)
                || std::env::current_exe()
                    .ok()
                    .and_then(|p| p.parent().and_then(|d| d.file_name()).map(|n| n == "deps"))
                    .unwrap_or(false)
            {
                return None;
            }
            let home = std::env::var_os("HOME").filter(|d| !d.is_empty())?;
            PathBuf::from(home).join(".wrela").join("test-cache")
        }
    };
    let dir = base.join(VERSION);
    crate::ensure_no_symlink_path(&base, &dir).ok()?;
    Some(dir)
}

fn is_key(key: &str) -> bool {
    key.len() == KEY_BYTES && key.bytes().all(|b| b.is_ascii_hexdigit())
}

fn encode(key: &str, t: &wrela_host::Traced) -> Option<Vec<u8>> {
    if !is_key(key) {
        return None;
    }
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(key.as_bytes());
    out.extend_from_slice(&(t.lines.len() as u32).to_le_bytes());
    for l in &t.lines {
        out.extend_from_slice(&(l.len() as u32).to_le_bytes());
        out.extend_from_slice(l.as_bytes());
    }
    out.extend_from_slice(&(t.phases.len() as u32).to_le_bytes());
    for p in &t.phases {
        out.extend_from_slice(&(p.name.len() as u32).to_le_bytes());
        out.extend_from_slice(p.name.as_bytes());
        out.extend_from_slice(&p.seconds.to_bits().to_le_bytes());
        out.extend_from_slice(&p.times.to_le_bytes());
    }
    let checksum = Sha256::digest(&out);
    out.extend_from_slice(&checksum);
    Some(out)
}

fn decode(key: &str, bytes: &[u8]) -> Option<wrela_host::Traced> {
    if !is_key(key) {
        return None;
    }
    let checksum_at = bytes.len().checked_sub(CHECKSUM_BYTES)?;
    let (body, stored) = bytes.split_at(checksum_at);
    let actual: [u8; CHECKSUM_BYTES] = Sha256::digest(body).into();
    if actual.as_slice() != stored {
        return None;
    }
    let mut rest = body.strip_prefix(MAGIC.as_slice())?.strip_prefix(key.as_bytes())?;
    let take_u32 = |r: &mut &[u8]| -> Option<u32> {
        let (a, b) = r.split_at_checked(4)?;
        *r = b;
        Some(u32::from_le_bytes(a.try_into().ok()?))
    };
    let take_u64 = |r: &mut &[u8]| -> Option<u64> {
        let (a, b) = r.split_at_checked(8)?;
        *r = b;
        Some(u64::from_le_bytes(a.try_into().ok()?))
    };
    let take_str = |r: &mut &[u8]| -> Option<String> {
        let len = take_u32(r)? as usize;
        let (a, b) = r.split_at_checked(len)?;
        *r = b;
        std::str::from_utf8(a).ok().map(String::from)
    };
    let n_lines = take_u32(&mut rest)? as usize;
    let mut lines = Vec::with_capacity(n_lines);
    for _ in 0..n_lines {
        lines.push(take_str(&mut rest)?);
    }
    let n_phases = take_u32(&mut rest)? as usize;
    let mut phases = Vec::with_capacity(n_phases);
    for _ in 0..n_phases {
        let name = take_str(&mut rest)?;
        let seconds = f64::from_bits(take_u64(&mut rest)?);
        let times = take_u32(&mut rest)?;
        phases.push(wrela_host::Phase { name, seconds, times });
    }
    if !rest.is_empty() {
        return None;
    }
    Some(wrela_host::Traced { lines, phases })
}

fn write_atomic(dir: &Path, key: &str, bytes: &[u8]) {
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.subsec_nanos());
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!("{key}.{}-{nanos}-{seq}.tmp", std::process::id()));
    let dst = dir.join(format!("{key}.wtc"));
    if crate::ensure_no_symlink_path(dir, &tmp).is_err()
        || crate::ensure_no_symlink_path(dir, &dst).is_err()
    {
        return;
    }
    if std::fs::write(&tmp, bytes).is_err() || std::fs::rename(&tmp, &dst).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

fn clean_if_due(dir: &Path) {
    let marker = dir.join(SWEPT);
    let day = std::time::Duration::from_secs(24 * 3600);
    let tmp_keep = std::time::Duration::from_secs(3600);
    let fresh = std::fs::metadata(&marker)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age < day);
    if fresh {
        return;
    }
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for e in entries.flatten() {
        let p = e.path();
        let ext = p.extension().and_then(|s| s.to_str());
        let max_age = match ext {
            Some("wtc") => KEEP_FOR,
            Some("tmp") => tmp_keep,
            _ => continue,
        };
        if p.metadata()
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| t.elapsed().ok())
            .is_some_and(|age| age > max_age)
        {
            let _ = std::fs::remove_file(p);
        }
    }
    let _ = std::fs::write(marker, b"");
}
