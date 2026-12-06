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
use wrela_lower::{BuildData, PipelineKey, Roots, Value};
use wrela_sema::Checked;
use wrela_sema::defs::{AdtKind, Entry, FnOwner};
use wrela_sema::mir::{self, Callee, FnUse, LocalKind, Rvalue, Shader};
use wrela_sema::thir::{ConstArg, ConstSrc};
use wrela_sema::ty::{AdtId, ConstId, FnId, ImplId, TraitId, TyId, TyKind, Types};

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

    pub(crate) fn env_digest(
        &self,
        checked: &Checked,
        sources: &SourceMap,
        data: &BuildData,
    ) -> [u8; 32] {
        let p = &checked.program;
        let mut h = Sha256::new();
        h.update(MAGIC);
        h.update(self.exe_hash);
        h.update(self.std_hash);
        h.update(self.embeds_hash);
        h.update([
            u8::from(data.no_simd),
            u8::from(data.relaxed_simd),
            u8::from(data.debug),
            u8::from(data.testing),
            u8::from(data.lift.is_some()),
        ]);
        feed_str(&mut h, data.role.name());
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
            feed_span_text(&mut h, sources, def.span);
        }
        h.finalize().into()
    }

    pub(crate) fn key_indexed(
        &self,
        idx: &ProgramDigestIndex,
        env: &[u8; 32],
        checked: &Checked,
        test_fn: FnId,
        fuel: u64,
    ) -> String {
        idx.test_digest(env, checked, test_fn, fuel)
    }

    #[allow(dead_code)]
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
        touch_if_old(&path);
        let cap = if wrela_host::low_ram_machine() { 256 } else { 512 };
        if let Ok(mut guard) = ram.write() {
            if guard.len() >= cap {
                guard.clear();
                guard.shrink_to_fit();
            }
            guard.insert(key.to_string(), traced.clone());
        }
        Some(traced)
    }

    pub(crate) fn put(&self, key: &str, traced: &wrela_host::Traced) {
        let cap = if wrela_host::low_ram_machine() { 256 } else { 512 };
        if let Ok(mut guard) = ram_test_cache().write() {
            if guard.len() >= cap {
                guard.clear();
                guard.shrink_to_fit();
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

pub(crate) fn clear_ram_test_cache() {
    if let Ok(mut guard) = ram_test_cache().write() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

pub(crate) fn ram_test_cache_len() -> usize {
    ram_test_cache().read().map(|g| g.len()).unwrap_or(0)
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
                if let Some(hret) = body.hidden_ret {
                    collect_ty(p, hret, &mut seen_tys, &mut adts, &mut fns, &mut queue);
                }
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

/// Precomputed per-compile shallow digests and direct dependency adjacency lists for every
/// function, ADT, impl, and constant in `Checked`. Built once in parallel (~5-10 ms) so hashing
/// hundreds of pipelines in `pre_lower_key` does pure integer BFS + 32-byte digest mixing instead
/// of rescanning MIR and formatting types per pipeline.
pub(crate) struct ProgramDigestIndex {
    fn_hash: Vec<[u8; 32]>,
    fn_sig_hash: Vec<[u8; 32]>,
    fn_fns: Vec<Vec<FnId>>,
    fn_adts: Vec<Vec<AdtId>>,
    fn_traits: Vec<Vec<TraitId>>,
    fn_consts: Vec<Vec<ConstId>>,
    fn_impl: Vec<Option<ImplId>>,
    adt_hash: Vec<[u8; 32]>,
    adt_fns: Vec<Vec<FnId>>,
    adt_adts: Vec<Vec<AdtId>>,
    adt_traits: Vec<Vec<TraitId>>,
    adt_impls: Vec<Vec<ImplId>>,
    impl_hash: Vec<[u8; 32]>,
    const_hash: Vec<[u8; 32]>,
}

impl ProgramDigestIndex {
    pub(crate) fn build(checked: &Checked, sources: &SourceMap, data: &BuildData) -> Self {
        let p = &checked.program;
        let n_fns = p.fns.len();
        let n_adts = p.adts.len();
        let n_impls = p.impls.len();
        let n_consts = p.consts.len();

        let threads = std::env::var("WRELA_BUILD_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |k| k.get()))
            .max(1);

        let build_fn_entry = |fi: usize| {
            let f = FnId(fi as u32);
            let def = p.func(f);
            let mut hs = Sha256::new();
            feed_str(&mut hs, &def.name);
            hs.update((def.params.len() as u32).to_le_bytes());
            for param in &def.params {
                feed_str(&mut hs, &param.name);
                hs.update([param.mode as u8, u8::from(param.is_self), u8::from(param.is_const)]);
                feed_ty_full(&mut hs, &p.types, param.ty);
            }
            feed_ty_full(&mut hs, &p.types, def.ret);
            match def.attrs.entry {
                Some((Entry::Compute(wg), _)) => {
                    hs.update([1u8]);
                    for x in wg {
                        hs.update(x.to_le_bytes());
                    }
                }
                Some((Entry::Vertex, _)) => hs.update([2u8]),
                Some((Entry::Fragment, _)) => hs.update([3u8]),
                None => hs.update([0u8]),
            }
            hs.update([
                u8::from(def.attrs.strict.is_some()),
                u8::from(def.attrs.gpu.is_some()),
                u8::from(def.attrs.deterministic.is_some()),
                u8::from(def.attrs.testing.is_some()),
                u8::from(def.attrs.audio.is_some()),
                u8::from(def.attrs.thread_entry.is_some()),
                u8::from(def.attrs.job.is_some()),
                u8::from(def.attrs.assoc_const),
                u8::from(def.attrs.test.is_some()),
                u8::from(def.attrs.test_gpu),
                u8::from(def.attrs.test_both),
            ]);
            hs.update(def.attrs.standin.map_or(u32::MAX, |(g, _)| g.0).to_le_bytes());
            feed_opt_debug(&mut hs, def.attrs.role.map(|(r, _)| r).as_ref());
            feed_slice_debug(&mut hs, &def.attrs.effects);
            feed_opt_debug(&mut hs, def.attrs.test_run.as_ref());
            feed_opt_debug(&mut hs, def.attrs.test_input.as_ref().map(|(i, _)| i));
            feed_opt_debug(&mut hs, def.attrs.test_tool.as_ref());
            feed_opt_debug(&mut hs, def.attrs.test_golden.as_ref());
            feed_slice_debug(&mut hs, &def.attrs.test_hold);
            let sig_digest: [u8; 32] = hs.finalize().into();

            let mut h = Sha256::new();
            h.update(sig_digest);
            match def.attrs.entry {
                Some((_, sp)) => {
                    h.update([1u8]);
                    feed_span_loc(&mut h, sp);
                }
                None => h.update([0u8]),
            }
            match def.attrs.strict {
                Some(sp) => {
                    h.update([1u8]);
                    feed_span_loc(&mut h, sp);
                }
                None => h.update([0u8]),
            }
            match def.attrs.gpu {
                Some(sp) => {
                    h.update([1u8]);
                    feed_span_loc(&mut h, sp);
                }
                None => h.update([0u8]),
            }
            match def.attrs.fuel {
                Some((fl, sp)) => {
                    h.update([1u8]);
                    h.update(fl.to_le_bytes());
                    feed_span_loc(&mut h, sp);
                }
                None => h.update([0u8]),
            }
            match def.attrs.budget {
                Some((w, wt, sp)) => {
                    h.update([1u8]);
                    h.update(w.unwrap_or(u64::MAX).to_le_bytes());
                    h.update([u8::from(w.is_some())]);
                    h.update(wt.unwrap_or(u64::MAX).to_le_bytes());
                    h.update([u8::from(wt.is_some())]);
                    feed_span_loc(&mut h, sp);
                }
                None => h.update([0u8]),
            }
            feed_span_loc(&mut h, def.span);
            feed_span_text(&mut h, sources, def.span);
            let digest: [u8; 32] = h.finalize().into();

            let owner_impl = match def.owner {
                FnOwner::Impl(imp) => Some(imp),
                _ => None,
            };
            let mut seen_tys = BTreeSet::new();
            let mut d_adts = BTreeSet::new();
            let mut d_fns = BTreeSet::new();
            let mut d_traits = BTreeSet::new();
            let mut d_consts = BTreeSet::new();
            let mut scratch_tr = Vec::new();

            for param in &def.params {
                collect_ty_shallow(
                    p,
                    param.ty,
                    &mut seen_tys,
                    &mut d_adts,
                    &mut d_fns,
                    &mut scratch_tr,
                );
            }
            collect_ty_shallow(p, def.ret, &mut seen_tys, &mut d_adts, &mut d_fns, &mut scratch_tr);
            if let Some(body) = checked.mir.get(&f) {
                if let Some(hret) = body.hidden_ret {
                    collect_ty_shallow(
                        p,
                        hret,
                        &mut seen_tys,
                        &mut d_adts,
                        &mut d_fns,
                        &mut scratch_tr,
                    );
                }
                for l in &body.locals {
                    collect_ty_shallow(
                        p,
                        l.ty,
                        &mut seen_tys,
                        &mut d_adts,
                        &mut d_fns,
                        &mut scratch_tr,
                    );
                    if let LocalKind::Const(c) = l.kind {
                        d_consts.insert(c);
                    }
                }
                for (stmt, rv) in mir::rvalues(body) {
                    mir::fn_uses(p, stmt, rv, |u, _| match u {
                        FnUse::Trait(method, ty) => {
                            collect_ty_shallow(
                                p,
                                ty,
                                &mut seen_tys,
                                &mut d_adts,
                                &mut d_fns,
                                &mut scratch_tr,
                            );
                            d_fns.insert(method);
                            if let FnOwner::Trait(tr) = p.func(method).owner {
                                d_traits.insert(tr);
                            }
                        }
                        other => {
                            d_fns.insert(other.func());
                        }
                    });
                    match rv {
                        Rvalue::Const(c) => {
                            d_consts.insert(*c);
                        }
                        Rvalue::Adt { adt, args, .. } => {
                            d_adts.insert(*adt);
                            for &a in args {
                                collect_ty_shallow(
                                    p,
                                    a,
                                    &mut seen_tys,
                                    &mut d_adts,
                                    &mut d_fns,
                                    &mut scratch_tr,
                                );
                            }
                        }
                        Rvalue::FnRef(_, args) => {
                            for &a in args {
                                collect_ty_shallow(
                                    p,
                                    a,
                                    &mut seen_tys,
                                    &mut d_adts,
                                    &mut d_fns,
                                    &mut scratch_tr,
                                );
                            }
                        }
                        Rvalue::BorrowStruct { adt, args, .. } => {
                            d_adts.insert(*adt);
                            for &a in args {
                                collect_ty_shallow(
                                    p,
                                    a,
                                    &mut seen_tys,
                                    &mut d_adts,
                                    &mut d_fns,
                                    &mut scratch_tr,
                                );
                            }
                        }
                        Rvalue::Dispatch(d) => {
                            collect_shader_shallow(
                                p,
                                &d.kernel,
                                &mut seen_tys,
                                &mut d_adts,
                                &mut d_fns,
                                &mut d_traits,
                                &mut scratch_tr,
                            );
                        }
                        Rvalue::Draw(d) => {
                            for sh in [&d.vertex, &d.fragment] {
                                collect_shader_shallow(
                                    p,
                                    sh,
                                    &mut seen_tys,
                                    &mut d_adts,
                                    &mut d_fns,
                                    &mut d_traits,
                                    &mut scratch_tr,
                                );
                            }
                        }
                        Rvalue::Call(c) => match &c.callee {
                            Callee::Fn { args, .. }
                            | Callee::JobStart { args, .. }
                            | Callee::JobResume { args, .. } => {
                                for &a in args {
                                    collect_ty_shallow(
                                        p,
                                        a,
                                        &mut seen_tys,
                                        &mut d_adts,
                                        &mut d_fns,
                                        &mut scratch_tr,
                                    );
                                }
                            }
                            Callee::TraitMethod { trait_args, method_args, .. } => {
                                for &a in trait_args.iter().chain(method_args.iter()) {
                                    collect_ty_shallow(
                                        p,
                                        a,
                                        &mut seen_tys,
                                        &mut d_adts,
                                        &mut d_fns,
                                        &mut scratch_tr,
                                    );
                                }
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
            }
            for tr in scratch_tr {
                d_traits.insert(tr);
            }
            (
                digest,
                sig_digest,
                d_fns.into_iter().collect::<Vec<_>>(),
                d_adts.into_iter().collect::<Vec<_>>(),
                d_traits.into_iter().collect::<Vec<_>>(),
                d_consts.into_iter().collect::<Vec<_>>(),
                owner_impl,
            )
        };

        let fn_rows: Vec<_> = if threads <= 1 || n_fns < 64 {
            (0..n_fns).map(build_fn_entry).collect()
        } else {
            let chunk = n_fns.div_ceil(threads);
            let parts: Vec<Vec<_>> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for start in (0..n_fns).step_by(chunk) {
                    let end = (start + chunk).min(n_fns);
                    let fref = &build_fn_entry;
                    hs.push(s.spawn(move || (start..end).map(fref).collect()));
                }
                hs.into_iter().map(|h| h.join().expect("digest index fn worker panicked")).collect()
            });
            parts.into_iter().flatten().collect()
        };

        let mut fn_hash = Vec::with_capacity(n_fns);
        let mut fn_sig_hash = Vec::with_capacity(n_fns);
        let mut fn_fns = Vec::with_capacity(n_fns);
        let mut fn_adts = Vec::with_capacity(n_fns);
        let mut fn_traits = Vec::with_capacity(n_fns);
        let mut fn_consts = Vec::with_capacity(n_fns);
        let mut fn_impl = Vec::with_capacity(n_fns);
        for (h, sh, df, da, dt, dc, oi) in fn_rows {
            fn_hash.push(h);
            fn_sig_hash.push(sh);
            fn_fns.push(df);
            fn_adts.push(da);
            fn_traits.push(dt);
            fn_consts.push(dc);
            fn_impl.push(oi);
        }

        let mut adt_hash = Vec::with_capacity(n_adts);
        let mut adt_fns = Vec::with_capacity(n_adts);
        let mut adt_adts = Vec::with_capacity(n_adts);
        let mut adt_traits = Vec::with_capacity(n_adts);
        let mut adt_impls = Vec::with_capacity(n_adts);
        for ai in 0..n_adts {
            let adt = AdtId(ai as u32);
            let def = p.adt(adt);
            let mut h = Sha256::new();
            feed_str(&mut h, &def.name);
            feed_span_loc(&mut h, def.span);
            feed_span_text(&mut h, sources, def.span);
            adt_hash.push(h.finalize().into());

            let mut seen_tys = BTreeSet::new();
            let mut d_adts = BTreeSet::new();
            let mut d_fns = BTreeSet::new();
            let mut d_traits = Vec::new();
            let mut d_impls = Vec::new();
            match &def.kind {
                AdtKind::Struct(fields) => {
                    for f in fields {
                        collect_ty_shallow(
                            p,
                            f.ty,
                            &mut seen_tys,
                            &mut d_adts,
                            &mut d_fns,
                            &mut d_traits,
                        );
                    }
                }
                AdtKind::Enum(variants) => {
                    for v in variants {
                        for f in &v.fields {
                            collect_ty_shallow(
                                p,
                                f.ty,
                                &mut seen_tys,
                                &mut d_adts,
                                &mut d_fns,
                                &mut d_traits,
                            );
                        }
                    }
                }
            }
            if let Some(entry_fn) = def.entry {
                d_fns.insert(entry_fn);
            }
            if let Some(inherent) = p.inherent_impls.get(&adt) {
                for &imp in inherent {
                    d_impls.push(imp);
                    for &m in &p.impls[imp.index()].methods {
                        d_fns.insert(m);
                    }
                }
            }
            d_traits.sort_unstable();
            d_traits.dedup();
            adt_fns.push(d_fns.into_iter().collect());
            adt_adts.push(d_adts.into_iter().collect());
            adt_traits.push(d_traits);
            adt_impls.push(d_impls);
        }

        let mut impl_hash = Vec::with_capacity(n_impls);
        for def in &p.impls {
            let mut h = Sha256::new();
            feed_span_loc(&mut h, def.span);
            feed_span_text(&mut h, sources, def.span);
            h.update((def.assoc_types.len() as u32).to_le_bytes());
            for (name, &ty) in &def.assoc_types {
                feed_str(&mut h, name);
                feed_ty_full(&mut h, &p.types, ty);
            }
            impl_hash.push(h.finalize().into());
        }

        let mut const_hash = Vec::with_capacity(n_consts);
        for ci in 0..n_consts {
            let c = ConstId(ci as u32);
            let def = p.const_(c);
            let mut h = Sha256::new();
            feed_str(&mut h, &def.name);
            feed_span_loc(&mut h, def.span);
            feed_span_text(&mut h, sources, def.span);
            // Include the post-`--set` initializer AST since `set::apply` mutates `def.value`
            // while keeping `def.span` pointing at the original source text.
            feed_debug(&mut h, &def.value);
            if let Some(val) = data.values.get(&c) {
                h.update([1u8]);
                feed_value(&mut h, val);
            } else {
                h.update([0u8]);
            }
            const_hash.push(h.finalize().into());
        }

        ProgramDigestIndex {
            fn_hash,
            fn_sig_hash,
            fn_fns,
            fn_adts,
            fn_traits,
            fn_consts,
            fn_impl,
            adt_hash,
            adt_fns,
            adt_adts,
            adt_traits,
            adt_impls,
            impl_hash,
            const_hash,
        }
    }

    /// Computes a CPU-only semantic digest over everything reachable from CPU roots (`exports`,
    /// `also`, `tests`, `tool_tests`), hashing ONLY signatures (not bodies!) of GPU entry points
    /// (`@compute`/`@vertex`/`@fragment`). Lets shader-only edits bypass `cpu_drain`,
    /// `inline_cpu`, and `verify_cpu` completely.
    pub(crate) fn cpu_phase_digest(
        &self,
        env: &[u8; 32],
        checked: &Checked,
        roots: &Roots,
    ) -> [u8; 32] {
        let p = &checked.program;
        let mut seen_fn = vec![false; self.fn_hash.len()];
        let mut seen_gpu_sig = vec![false; self.fn_hash.len()];
        let mut seen_adt = vec![false; self.adt_hash.len()];
        let mut seen_impl = vec![false; self.impl_hash.len()];
        let mut seen_const = vec![false; self.const_hash.len()];
        let mut seen_trait = vec![false; p.traits.len()];

        let mut fn_list: Vec<usize> = Vec::with_capacity(512);
        let mut gpu_sig_list: Vec<usize> = Vec::with_capacity(128);
        let mut adt_list: Vec<usize> = Vec::with_capacity(128);
        let mut impl_list: Vec<usize> = Vec::with_capacity(128);
        let mut const_list: Vec<usize> = Vec::with_capacity(64);

        let mut fn_q: Vec<usize> = Vec::with_capacity(512);
        let mut adt_q: Vec<usize> = Vec::with_capacity(128);
        let mut trait_q: Vec<TraitId> = Vec::with_capacity(32);

        let push_fn = |f: FnId,
                       seen_fn: &mut [bool],
                       seen_gpu_sig: &mut [bool],
                       fn_list: &mut Vec<usize>,
                       gpu_sig_list: &mut Vec<usize>,
                       fn_q: &mut Vec<usize>| {
            let fi = f.index();
            if p.func(f).attrs.entry.is_some() {
                if !seen_gpu_sig[fi] {
                    seen_gpu_sig[fi] = true;
                    gpu_sig_list.push(fi);
                }
            } else if !seen_fn[fi] {
                seen_fn[fi] = true;
                fn_list.push(fi);
                fn_q.push(fi);
            }
        };

        for &f in
            roots.exports.iter().chain(&roots.also).chain(&roots.tests).chain(&roots.tool_tests)
        {
            push_fn(f, &mut seen_fn, &mut seen_gpu_sig, &mut fn_list, &mut gpu_sig_list, &mut fn_q);
        }

        while !fn_q.is_empty() || !adt_q.is_empty() || !trait_q.is_empty() {
            while let Some(fi) = fn_q.pop() {
                if let Some(imp) = self.fn_impl[fi] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
                for &f2 in &self.fn_fns[fi] {
                    push_fn(
                        f2,
                        &mut seen_fn,
                        &mut seen_gpu_sig,
                        &mut fn_list,
                        &mut gpu_sig_list,
                        &mut fn_q,
                    );
                }
                for &a in &self.fn_adts[fi] {
                    let ai = a.index();
                    if !seen_adt[ai] {
                        seen_adt[ai] = true;
                        adt_list.push(ai);
                        adt_q.push(ai);
                    }
                }
                for &tr in &self.fn_traits[fi] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &c in &self.fn_consts[fi] {
                    let ci = c.index();
                    if !seen_const[ci] {
                        seen_const[ci] = true;
                        const_list.push(ci);
                    }
                }
            }
            while let Some(ai) = adt_q.pop() {
                for &f2 in &self.adt_fns[ai] {
                    push_fn(
                        f2,
                        &mut seen_fn,
                        &mut seen_gpu_sig,
                        &mut fn_list,
                        &mut gpu_sig_list,
                        &mut fn_q,
                    );
                }
                for &a2 in &self.adt_adts[ai] {
                    let j = a2.index();
                    if !seen_adt[j] {
                        seen_adt[j] = true;
                        adt_list.push(j);
                        adt_q.push(j);
                    }
                }
                for &tr in &self.adt_traits[ai] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &imp in &self.adt_impls[ai] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
            }
            while let Some(tr) = trait_q.pop() {
                if let Some(tr_impls) = p.impls_of_trait.get(&tr) {
                    for &imp in tr_impls {
                        let ii = imp.index();
                        if !seen_impl[ii] {
                            seen_impl[ii] = true;
                            impl_list.push(ii);
                        }
                        for &m in &p.impls[ii].methods {
                            push_fn(
                                m,
                                &mut seen_fn,
                                &mut seen_gpu_sig,
                                &mut fn_list,
                                &mut gpu_sig_list,
                                &mut fn_q,
                            );
                        }
                    }
                }
            }
        }

        fn_list.sort_unstable();
        gpu_sig_list.sort_unstable();
        adt_list.sort_unstable();
        impl_list.sort_unstable();
        const_list.sort_unstable();

        let mut h = Sha256::new();
        h.update(b"wrelacpu_phase\x00\x01");
        h.update(env);
        for (tag, list) in [
            (0u8, &roots.exports),
            (1u8, &roots.also),
            (2u8, &roots.tests),
            (3u8, &roots.tool_tests),
        ] {
            h.update([tag]);
            h.update((list.len() as u32).to_le_bytes());
            for &f in list {
                h.update(f.0.to_le_bytes());
            }
        }
        h.update((fn_list.len() as u32).to_le_bytes());
        for fi in fn_list {
            h.update((fi as u32).to_le_bytes());
            h.update(self.fn_hash[fi]);
        }
        h.update((gpu_sig_list.len() as u32).to_le_bytes());
        for fi in gpu_sig_list {
            h.update((fi as u32).to_le_bytes());
            h.update(self.fn_sig_hash[fi]);
        }
        h.update((adt_list.len() as u32).to_le_bytes());
        for ai in adt_list {
            h.update(self.adt_hash[ai]);
        }
        h.update((impl_list.len() as u32).to_le_bytes());
        for ii in impl_list {
            h.update(self.impl_hash[ii]);
        }
        h.update((const_list.len() as u32).to_le_bytes());
        for ci in const_list {
            h.update(self.const_hash[ci]);
        }
        h.finalize().into()
    }

    /// Computes a fast indexed test cache key for `test_fn` (~0.04 ms per test vs ~5 ms unindexed).
    pub(crate) fn test_digest(
        &self,
        test_env: &[u8; 32],
        checked: &Checked,
        test_fn: FnId,
        fuel: u64,
    ) -> String {
        let p = &checked.program;
        let mut seen_fn = vec![false; self.fn_hash.len()];
        let mut seen_adt = vec![false; self.adt_hash.len()];
        let mut seen_impl = vec![false; self.impl_hash.len()];
        let mut seen_const = vec![false; self.const_hash.len()];
        let mut seen_trait = vec![false; p.traits.len()];

        let mut fn_list: Vec<usize> = Vec::with_capacity(64);
        let mut adt_list: Vec<usize> = Vec::with_capacity(32);
        let mut impl_list: Vec<usize> = Vec::with_capacity(32);
        let mut const_list: Vec<usize> = Vec::with_capacity(16);

        let mut fn_q: Vec<usize> = vec![test_fn.index()];
        seen_fn[test_fn.index()] = true;
        fn_list.push(test_fn.index());
        let mut adt_q: Vec<usize> = Vec::with_capacity(32);
        let mut trait_q: Vec<TraitId> = Vec::with_capacity(16);

        while !fn_q.is_empty() || !adt_q.is_empty() || !trait_q.is_empty() {
            while let Some(fi) = fn_q.pop() {
                if let Some(imp) = self.fn_impl[fi] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
                for &f2 in &self.fn_fns[fi] {
                    let j = f2.index();
                    if !seen_fn[j] {
                        seen_fn[j] = true;
                        fn_list.push(j);
                        fn_q.push(j);
                    }
                }
                for &a in &self.fn_adts[fi] {
                    let ai = a.index();
                    if !seen_adt[ai] {
                        seen_adt[ai] = true;
                        adt_list.push(ai);
                        adt_q.push(ai);
                    }
                }
                for &tr in &self.fn_traits[fi] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &c in &self.fn_consts[fi] {
                    let ci = c.index();
                    if !seen_const[ci] {
                        seen_const[ci] = true;
                        const_list.push(ci);
                    }
                }
            }
            while let Some(ai) = adt_q.pop() {
                for &f2 in &self.adt_fns[ai] {
                    let j = f2.index();
                    if !seen_fn[j] {
                        seen_fn[j] = true;
                        fn_list.push(j);
                        fn_q.push(j);
                    }
                }
                for &a2 in &self.adt_adts[ai] {
                    let j = a2.index();
                    if !seen_adt[j] {
                        seen_adt[j] = true;
                        adt_list.push(j);
                        adt_q.push(j);
                    }
                }
                for &tr in &self.adt_traits[ai] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &imp in &self.adt_impls[ai] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
            }
            while let Some(tr) = trait_q.pop() {
                if let Some(tr_impls) = p.impls_of_trait.get(&tr) {
                    for &imp in tr_impls {
                        let ii = imp.index();
                        if !seen_impl[ii] {
                            seen_impl[ii] = true;
                            impl_list.push(ii);
                        }
                        for &m in &p.impls[ii].methods {
                            let j = m.index();
                            if !seen_fn[j] {
                                seen_fn[j] = true;
                                fn_list.push(j);
                                fn_q.push(j);
                            }
                        }
                    }
                }
            }
        }

        fn_list.sort_unstable();
        adt_list.sort_unstable();
        impl_list.sort_unstable();
        const_list.sort_unstable();

        let mut h = Sha256::new();
        h.update(b"wrelat_idx\x00\x01");
        h.update(test_env);
        h.update(fuel.to_le_bytes());
        feed_str(&mut h, &p.func(test_fn).name);
        h.update((fn_list.len() as u32).to_le_bytes());
        for fi in fn_list {
            h.update(self.fn_hash[fi]);
        }
        h.update((adt_list.len() as u32).to_le_bytes());
        for ai in adt_list {
            h.update(self.adt_hash[ai]);
        }
        h.update((impl_list.len() as u32).to_le_bytes());
        for ii in impl_list {
            h.update(self.impl_hash[ii]);
        }
        h.update((const_list.len() as u32).to_le_bytes());
        for ci in const_list {
            h.update(self.const_hash[ci]);
        }
        let mut out = String::with_capacity(KEY_BYTES);
        for b in h.finalize() {
            let _ = write!(out, "{b:02x}");
        }
        out
    }

    /// Computes a transitive semantic digest for one GPU pipeline using pure integer BFS over
    /// precomputed adjacency lists and 32-byte shallow hashes (~0.04 ms per pipeline).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn pipeline_digest(
        &self,
        env: &[u8; 32],
        checked: &Checked,
        key: &PipelineKey,
        targets: &[ir::RenderTarget],
        hoist: bool,
        code: u32,
    ) -> [u8; 32] {
        let p = &checked.program;
        let mut seen_fn = vec![false; self.fn_hash.len()];
        let mut seen_adt = vec![false; self.adt_hash.len()];
        let mut seen_impl = vec![false; self.impl_hash.len()];
        let mut seen_const = vec![false; self.const_hash.len()];
        let mut seen_trait = vec![false; p.traits.len()];

        let mut fn_list: Vec<usize> = Vec::with_capacity(64);
        let mut adt_list: Vec<usize> = Vec::with_capacity(32);
        let mut impl_list: Vec<usize> = Vec::with_capacity(32);
        let mut const_list: Vec<usize> = Vec::with_capacity(16);

        let mut fn_q: Vec<usize> = Vec::with_capacity(64);
        let mut adt_q: Vec<usize> = Vec::with_capacity(32);
        let mut trait_q: Vec<TraitId> = Vec::with_capacity(16);

        let mut seen_tys = BTreeSet::new();
        let mut seed_adts = BTreeSet::new();
        let mut seed_fns = BTreeSet::new();
        let mut seed_traits = Vec::new();

        match key {
            PipelineKey::Compute { kernel, substs, .. } => {
                seed_fns.insert(*kernel);
                for &s in substs {
                    collect_ty_shallow(
                        p,
                        s,
                        &mut seen_tys,
                        &mut seed_adts,
                        &mut seed_fns,
                        &mut seed_traits,
                    );
                }
            }
            PipelineKey::Render { vertex, fragment, .. } => {
                seed_fns.insert(vertex.0);
                for &s in &vertex.1 {
                    collect_ty_shallow(
                        p,
                        s,
                        &mut seen_tys,
                        &mut seed_adts,
                        &mut seed_fns,
                        &mut seed_traits,
                    );
                }
                seed_fns.insert(fragment.0);
                for &s in &fragment.1 {
                    collect_ty_shallow(
                        p,
                        s,
                        &mut seen_tys,
                        &mut seed_adts,
                        &mut seed_fns,
                        &mut seed_traits,
                    );
                }
            }
        }

        for f in seed_fns {
            let fi = f.index();
            if !seen_fn[fi] {
                seen_fn[fi] = true;
                fn_list.push(fi);
                fn_q.push(fi);
            }
        }
        for a in seed_adts {
            let ai = a.index();
            if !seen_adt[ai] {
                seen_adt[ai] = true;
                adt_list.push(ai);
                adt_q.push(ai);
            }
        }
        for tr in seed_traits {
            let ti = tr.index();
            if ti < seen_trait.len() && !seen_trait[ti] {
                seen_trait[ti] = true;
                trait_q.push(tr);
            }
        }

        while !fn_q.is_empty() || !adt_q.is_empty() || !trait_q.is_empty() {
            while let Some(fi) = fn_q.pop() {
                if let Some(imp) = self.fn_impl[fi] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
                for &f2 in &self.fn_fns[fi] {
                    let j = f2.index();
                    if !seen_fn[j] {
                        seen_fn[j] = true;
                        fn_list.push(j);
                        fn_q.push(j);
                    }
                }
                for &a in &self.fn_adts[fi] {
                    let ai = a.index();
                    if !seen_adt[ai] {
                        seen_adt[ai] = true;
                        adt_list.push(ai);
                        adt_q.push(ai);
                    }
                }
                for &tr in &self.fn_traits[fi] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &c in &self.fn_consts[fi] {
                    let ci = c.index();
                    if !seen_const[ci] {
                        seen_const[ci] = true;
                        const_list.push(ci);
                    }
                }
            }
            while let Some(ai) = adt_q.pop() {
                for &f2 in &self.adt_fns[ai] {
                    let j = f2.index();
                    if !seen_fn[j] {
                        seen_fn[j] = true;
                        fn_list.push(j);
                        fn_q.push(j);
                    }
                }
                for &a2 in &self.adt_adts[ai] {
                    let j = a2.index();
                    if !seen_adt[j] {
                        seen_adt[j] = true;
                        adt_list.push(j);
                        adt_q.push(j);
                    }
                }
                for &tr in &self.adt_traits[ai] {
                    let ti = tr.index();
                    if ti < seen_trait.len() && !seen_trait[ti] {
                        seen_trait[ti] = true;
                        trait_q.push(tr);
                    }
                }
                for &imp in &self.adt_impls[ai] {
                    let ii = imp.index();
                    if !seen_impl[ii] {
                        seen_impl[ii] = true;
                        impl_list.push(ii);
                    }
                }
            }
            while let Some(tr) = trait_q.pop() {
                if let Some(tr_impls) = p.impls_of_trait.get(&tr) {
                    for &imp in tr_impls {
                        let ii = imp.index();
                        if !seen_impl[ii] {
                            seen_impl[ii] = true;
                            impl_list.push(ii);
                        }
                        for &m in &p.impls[ii].methods {
                            let j = m.index();
                            if !seen_fn[j] {
                                seen_fn[j] = true;
                                fn_list.push(j);
                                fn_q.push(j);
                            }
                        }
                    }
                }
            }
        }

        fn_list.sort_unstable();
        adt_list.sort_unstable();
        impl_list.sort_unstable();
        const_list.sort_unstable();

        let mut h = Sha256::new();
        h.update(b"wrelapl_key\x00\x02");
        h.update(env);
        h.update([u8::from(hoist)]);
        h.update(code.to_le_bytes());

        let feed_const_args = |h: &mut Sha256, consts: &[(usize, usize, ConstArg)]| {
            h.update((consts.len() as u32).to_le_bytes());
            for &(entry, param, val) in consts {
                h.update((entry as u32).to_le_bytes());
                h.update((param as u32).to_le_bytes());
                match val {
                    ConstArg::Bool(b) => h.update([0u8, u8::from(b)]),
                    ConstArg::U32(x) => {
                        h.update([1u8]);
                        h.update(x.to_le_bytes());
                    }
                    ConstArg::I32(x) => {
                        h.update([2u8]);
                        h.update(x.to_le_bytes());
                    }
                    ConstArg::F32(bits) => {
                        h.update([3u8]);
                        h.update(bits.to_le_bytes());
                    }
                }
            }
        };

        match key {
            PipelineKey::Compute { kernel, substs, over, origin, consts: kconsts } => {
                h.update([0u8, u8::from(*over), u8::from(*origin)]);
                feed_str(&mut h, &p.func(*kernel).name);
                h.update((substs.len() as u32).to_le_bytes());
                for &s in substs {
                    feed_ty_full(&mut h, &p.types, s);
                }
                feed_const_args(&mut h, kconsts);
            }
            PipelineKey::Render { vertex, fragment, state, consts: kconsts } => {
                h.update([1u8]);
                feed_str(&mut h, &p.func(vertex.0).name);
                h.update((vertex.1.len() as u32).to_le_bytes());
                for &s in &vertex.1 {
                    feed_ty_full(&mut h, &p.types, s);
                }
                feed_str(&mut h, &p.func(fragment.0).name);
                h.update((fragment.1.len() as u32).to_le_bytes());
                for &s in &fragment.1 {
                    feed_ty_full(&mut h, &p.types, s);
                }
                h.update([
                    state.cull as u8,
                    state.depth.compare as u8,
                    u8::from(state.depth.write),
                    state.blend_count,
                    u8::from(state.blend_given),
                ]);
                h.update(state.bias_constant.to_le_bytes());
                h.update(state.bias_slope.to_le_bytes());
                h.update(state.bias_clamp.to_le_bytes());
                for &b in &state.blends[..usize::from(state.blend_count).min(state.blends.len())] {
                    h.update([b as u8]);
                }
                feed_const_args(&mut h, kconsts);
            }
        }

        h.update((targets.len() as u32).to_le_bytes());
        for t in targets {
            h.update([u8::from(t.depth), u8::from(t.screen)]);
            for c in t.colors {
                match c {
                    Some(f) => {
                        h.update([1u8]);
                        h.update((f as u32).to_le_bytes());
                    }
                    None => h.update([0u8]),
                }
            }
        }

        h.update((fn_list.len() as u32).to_le_bytes());
        for fi in fn_list {
            h.update(self.fn_hash[fi]);
        }
        h.update((adt_list.len() as u32).to_le_bytes());
        for ai in adt_list {
            h.update(self.adt_hash[ai]);
        }
        h.update((impl_list.len() as u32).to_le_bytes());
        for ii in impl_list {
            h.update(self.impl_hash[ii]);
        }
        h.update((const_list.len() as u32).to_le_bytes());
        for ci in const_list {
            h.update(self.const_hash[ci]);
        }
        h.finalize().into()
    }
}

/// Collects direct ADT, Fn, and Trait references from `ty` without recursively expanding ADT
/// fields (since [`ProgramDigestIndex`] expands ADT -> field ADTs in the BFS).
fn collect_ty_shallow(
    p: &wrela_sema::program::Program,
    ty: TyId,
    seen: &mut BTreeSet<TyId>,
    adts: &mut BTreeSet<AdtId>,
    fns: &mut BTreeSet<FnId>,
    traits: &mut Vec<TraitId>,
) {
    if !seen.insert(ty) {
        return;
    }
    match p.types.kind(ty) {
        TyKind::Adt(adt, args) => {
            adts.insert(*adt);
            let args = args.clone();
            for a in args {
                collect_ty_shallow(p, a, seen, adts, fns, traits);
            }
        }
        TyKind::Tuple(ts) => {
            let ts = ts.clone();
            for t in ts {
                collect_ty_shallow(p, t, seen, adts, fns, traits);
            }
        }
        TyKind::Array(el, _) | TyKind::Slice(el) => {
            collect_ty_shallow(p, *el, seen, adts, fns, traits)
        }
        TyKind::ArrayN(el, len) => {
            let (el, len) = (*el, *len);
            collect_ty_shallow(p, el, seen, adts, fns, traits);
            collect_ty_shallow(p, len, seen, adts, fns, traits);
        }
        TyKind::Projection { self_ty, trait_, trait_args, .. } => {
            let (self_ty, trait_) = (*self_ty, *trait_);
            let trait_args = trait_args.clone();
            traits.push(trait_);
            collect_ty_shallow(p, self_ty, seen, adts, fns, traits);
            for a in trait_args {
                collect_ty_shallow(p, a, seen, adts, fns, traits);
            }
        }
        TyKind::Opaque(fn_id, args) | TyKind::FnDef(fn_id, args) => {
            let fn_id = *fn_id;
            let args = args.clone();
            fns.insert(fn_id);
            for a in args {
                collect_ty_shallow(p, a, seen, adts, fns, traits);
            }
        }
        TyKind::FnPtr(ps, r, _) => {
            let ps = ps.clone();
            let r = *r;
            for pt in ps {
                collect_ty_shallow(p, pt, seen, adts, fns, traits);
            }
            collect_ty_shallow(p, r, seen, adts, fns, traits);
        }
        TyKind::Closure(c, substs) => {
            if let Some(f) = c.owner {
                fns.insert(f);
            }
            let substs = substs.clone();
            for st in substs {
                collect_ty_shallow(p, st, seen, adts, fns, traits);
            }
        }
        _ => {}
    }
}

/// Computes the shared per-compile environment digest for the pre-lower GPU pipeline RAM cache.
/// Covers compiler binary, std sources, embedded files, build/shader flags, aliases, trait sets,
/// file imports, and literal constant declarations (text only, not byte offsets).
pub(crate) fn pre_lower_env_digest(
    checked: &Checked,
    sources: &SourceMap,
    data: &BuildData,
    exe_hash: [u8; 32],
    std_hash: [u8; 32],
    target: wrela_abi::Target,
    checks: wrela_shader::Checks,
) -> [u8; 32] {
    let p = &checked.program;
    let mut h = Sha256::new();
    h.update(b"wrelapl_env\x00\x01");
    h.update(exe_hash);
    h.update(std_hash);
    h.update(embeds_sha256(data));
    h.update([match target {
        wrela_abi::Target::WebGpu => 2u8,
    }]);
    h.update([
        u8::from(checks.bounds),
        u8::from(checks.loops),
        u8::from(checks.int_div),
        u8::from(checks.exact),
        u8::from(data.exact),
        u8::from(data.tally),
        u8::from(data.debug),
        u8::from(data.few),
        u8::from(data.testing),
        u8::from(data.no_simd),
        u8::from(data.relaxed_simd),
        u8::from(data.lift.is_some()),
    ]);
    feed_str(&mut h, data.role.name());
    h.update((p.aliases.len() as u32).to_le_bytes());
    for a in &p.aliases {
        feed_str(&mut h, &a.name);
        feed_span_text(&mut h, sources, a.span);
        // Hash resolved `a.ty` so `--set ALIAS=Type` overrides bust even though `a.span` still
        // points at the original un-overridden source text.
        feed_ty_full(&mut h, &p.types, a.ty);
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
        feed_str(&mut h, &file.name);
        for line in file.text.lines() {
            let t = line.trim_start();
            if t.starts_with("use ") || t.starts_with("pub use ") {
                feed_str(&mut h, t);
            }
        }
    }
    // Literal constants are folded before MIR and don't appear in `data.values`; hash their names,
    // source text (without byte offsets so unrelated edits elsewhere in a file don't bust all
    // pipelines), and post-`--set` initializer AST so `--set K=V` always busts.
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
        feed_debug(&mut h, &def.value);
    }
    h.finalize().into()
}

fn collect_shader_shallow(
    p: &wrela_sema::program::Program,
    sh: &Shader,
    seen_tys: &mut BTreeSet<TyId>,
    d_adts: &mut BTreeSet<AdtId>,
    d_fns: &mut BTreeSet<FnId>,
    d_traits: &mut BTreeSet<TraitId>,
    scratch_tr: &mut Vec<TraitId>,
) {
    if let Shader::Named(_, args, consts) = sh {
        for &a in args {
            collect_ty_shallow(p, a, seen_tys, d_adts, d_fns, scratch_tr);
        }
        for (_, src) in consts {
            match src {
                ConstSrc::Value(_) => {}
                ConstSrc::Inherent { func, args } => {
                    d_fns.insert(*func);
                    for &a in args {
                        collect_ty_shallow(p, a, seen_tys, d_adts, d_fns, scratch_tr);
                    }
                }
                ConstSrc::Trait { method, self_ty, trait_args } => {
                    d_fns.insert(*method);
                    if let FnOwner::Trait(tr) = p.func(*method).owner {
                        d_traits.insert(tr);
                    }
                    collect_ty_shallow(p, *self_ty, seen_tys, d_adts, d_fns, scratch_tr);
                    for &a in trait_args {
                        collect_ty_shallow(p, a, seen_tys, d_adts, d_fns, scratch_tr);
                    }
                }
            }
        }
    }
}

fn feed_ty_full(h: &mut Sha256, types: &Types, ty: TyId) {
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
                feed_ty_full(h, types, t);
            }
        }
        TyKind::Array(el, n) => {
            h.update([6u8]);
            h.update(n.to_le_bytes());
            feed_ty_full(h, types, *el);
        }
        TyKind::ArrayN(el, len) => {
            h.update([7u8]);
            feed_ty_full(h, types, *el);
            feed_ty_full(h, types, *len);
        }
        TyKind::ConstU32(n) => {
            h.update([8u8]);
            h.update(n.to_le_bytes());
        }
        TyKind::Slice(el) => {
            h.update([9u8]);
            feed_ty_full(h, types, *el);
        }
        TyKind::Str => h.update([10u8]),
        TyKind::Adt(adt, args) => {
            h.update([11u8]);
            h.update(adt.0.to_le_bytes());
            h.update((args.len() as u32).to_le_bytes());
            for &a in args {
                feed_ty_full(h, types, a);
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
            feed_ty_full(h, types, *self_ty);
            h.update((trait_args.len() as u32).to_le_bytes());
            for &a in trait_args {
                feed_ty_full(h, types, a);
            }
        }
        TyKind::Opaque(f, args) => {
            h.update([14u8]);
            h.update(f.0.to_le_bytes());
            h.update((args.len() as u32).to_le_bytes());
            for &a in args {
                feed_ty_full(h, types, a);
            }
        }
        TyKind::FnPtr(ps, r, flags) => {
            h.update([15u8]);
            feed_debug(h, flags);
            h.update((ps.len() as u32).to_le_bytes());
            for &pt in ps {
                feed_ty_full(h, types, pt);
            }
            feed_ty_full(h, types, *r);
        }
        TyKind::Closure(c, substs) => {
            h.update([16u8]);
            h.update(c.owner.map_or(u32::MAX, |f| f.0).to_le_bytes());
            h.update(c.id.0.to_le_bytes());
            h.update((substs.len() as u32).to_le_bytes());
            for &s in substs {
                feed_ty_full(h, types, s);
            }
        }
        TyKind::FnDef(f, substs) => {
            h.update([17u8]);
            h.update(f.0.to_le_bytes());
            h.update((substs.len() as u32).to_le_bytes());
            for &s in substs {
                feed_ty_full(h, types, s);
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

fn feed_span_loc(h: &mut Sha256, span: Span) {
    h.update(span.file.0.to_le_bytes());
    h.update(span.start.to_le_bytes());
    h.update(span.end.to_le_bytes());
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

fn collect_ty(
    p: &wrela_sema::program::Program,
    ty: TyId,
    seen: &mut BTreeSet<TyId>,
    adts: &mut BTreeSet<AdtId>,
    fns: &mut BTreeSet<FnId>,
    queue: &mut VecDeque<FnId>,
) {
    let mut ignored_traits = Vec::new();
    collect_ty_full(p, ty, seen, adts, fns, queue, &mut ignored_traits);
}

fn collect_ty_full(
    p: &wrela_sema::program::Program,
    ty: TyId,
    seen: &mut BTreeSet<TyId>,
    adts: &mut BTreeSet<AdtId>,
    fns: &mut BTreeSet<FnId>,
    queue: &mut VecDeque<FnId>,
    traits: &mut Vec<TraitId>,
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
                    collect_ty_full(p, ft, seen, adts, fns, queue, traits);
                }
            }
            for a in args {
                collect_ty_full(p, a, seen, adts, fns, queue, traits);
            }
        }
        TyKind::Tuple(ts) => {
            let ts = ts.clone();
            for t in ts {
                collect_ty_full(p, t, seen, adts, fns, queue, traits);
            }
        }
        TyKind::Array(el, _) | TyKind::Slice(el) => {
            collect_ty_full(p, *el, seen, adts, fns, queue, traits)
        }
        TyKind::ArrayN(el, len) => {
            let (el, len) = (*el, *len);
            collect_ty_full(p, el, seen, adts, fns, queue, traits);
            collect_ty_full(p, len, seen, adts, fns, queue, traits);
        }
        TyKind::Projection { self_ty, trait_, trait_args, .. } => {
            let (self_ty, trait_) = (*self_ty, *trait_);
            let trait_args = trait_args.clone();
            traits.push(trait_);
            collect_ty_full(p, self_ty, seen, adts, fns, queue, traits);
            for a in trait_args {
                collect_ty_full(p, a, seen, adts, fns, queue, traits);
            }
        }
        TyKind::Opaque(fn_id, args) | TyKind::FnDef(fn_id, args) => {
            let fn_id = *fn_id;
            let args = args.clone();
            if fns.insert(fn_id) {
                queue.push_back(fn_id);
            }
            for a in args {
                collect_ty_full(p, a, seen, adts, fns, queue, traits);
            }
        }
        TyKind::FnPtr(ps, r, _) => {
            let ps = ps.clone();
            let r = *r;
            for pt in ps {
                collect_ty_full(p, pt, seen, adts, fns, queue, traits);
            }
            collect_ty_full(p, r, seen, adts, fns, queue, traits);
        }
        TyKind::Closure(c, substs) => {
            let owner = c.owner;
            let substs = substs.clone();
            if let Some(f) = owner
                && fns.insert(f)
            {
                queue.push_back(f);
            }
            for st in substs {
                collect_ty_full(p, st, seen, adts, fns, queue, traits);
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

const DEFAULT_TEST_MAX_MB: u64 = 256;
const TEST_SWEEP_EVERY: std::time::Duration = std::time::Duration::from_secs(30 * 60);

fn touch_if_old(path: &Path) {
    let hour = std::time::Duration::from_secs(3600);
    let old = std::fs::metadata(path)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age >= hour);
    if old && let Ok(f) = std::fs::OpenOptions::new().write(true).open(path) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
}

fn clean_if_due(dir: &Path) {
    let marker = dir.join(SWEPT);
    let fresh = std::fs::metadata(&marker)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age < TEST_SWEEP_EVERY);
    if fresh {
        return;
    }
    let _ = std::fs::create_dir_all(dir);
    let _ = std::fs::write(&marker, b"");
    let dir = dir.to_path_buf();
    let _ = std::thread::Builder::new().name("wrela-test-prune".into()).spawn(move || {
        prune_test_dir(&dir);
    });
}

fn prune_test_dir(dir: &Path) {
    let now = std::time::SystemTime::now();
    let tmp_keep = std::time::Duration::from_secs(3600);
    if let Some(parent) = dir.parent()
        && let Ok(siblings) = std::fs::read_dir(parent)
    {
        let day = std::time::Duration::from_secs(24 * 3600);
        for sib in siblings.flatten() {
            let p = sib.path();
            if p == dir || !sib.file_type().is_ok_and(|t| t.is_dir()) {
                continue;
            }
            let age = sib
                .metadata()
                .and_then(|m| m.modified())
                .ok()
                .and_then(|t| now.duration_since(t).ok())
                .unwrap_or_default();
            if age > day {
                let _ = std::fs::remove_dir_all(&p);
            }
        }
    }
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let max_bytes = std::env::var("WRELA_TEST_CACHE_MAX_MB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(DEFAULT_TEST_MAX_MB)
        .saturating_mul(1024 * 1024);
    let mut live: Vec<(std::time::SystemTime, u64, PathBuf)> = Vec::new();
    let mut total_bytes = 0u64;
    for e in entries.flatten() {
        let p = e.path();
        let ext = p.extension().and_then(|s| s.to_str());
        let (max_age, is_tmp) = match ext {
            Some("wtc") => (KEEP_FOR, false),
            Some("tmp") => (tmp_keep, true),
            _ => continue,
        };
        let Ok(meta) = p.metadata() else { continue };
        let mtime = meta.modified().unwrap_or(std::time::UNIX_EPOCH);
        let age = now.duration_since(mtime).unwrap_or_default();
        if age > max_age {
            let _ = std::fs::remove_file(&p);
            continue;
        }
        if !is_tmp {
            let len = meta.len();
            total_bytes = total_bytes.saturating_add(len);
            live.push((mtime, len, p));
        }
    }
    if max_bytes > 0 && total_bytes > max_bytes {
        let target = max_bytes * 4 / 5;
        live.sort_by_key(|(mtime, _, _)| *mtime);
        for (_, len, path) in live {
            if total_bytes <= target {
                break;
            }
            if std::fs::remove_file(&path).is_ok() {
                total_bytes = total_bytes.saturating_sub(len);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pre_lower_env_digest_busts_on_set_const_and_type_alias_overrides() {
        let dir = std::env::temp_dir().join(format!("wrela-testcache-set-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("main.wrela"),
            "pub const TIER: u32 = 1\n\
             pub struct A { pub x: f32 }\n\
             pub struct B { pub x: f32, pub y: f32 }\n\
             pub type LOOK = A\n\
             pub fn frame(t: f32, w: u32, h: u32) {}\n",
        )
        .unwrap();

        let digest_with = |sets: &[(&str, &str)]| {
            let set_vec: Vec<(String, String)> =
                sets.iter().map(|&(k, v)| (k.into(), v.into())).collect();
            let (sources, mut diags, loaded) = crate::load_with(&dir, &crate::Overlay::new());
            let loaded = loaded.expect("loaded");
            let checked = wrela_sema::check_packages_set(
                loaded.units,
                &loaded.packages,
                &set_vec,
                &mut diags,
            );
            assert!(
                !wrela_diag::has_errors(&diags),
                "unexpected errors: {}",
                wrela_diag::render::render_all(&sources, &diags)
            );
            let data = BuildData::default();
            pre_lower_env_digest(
                &checked,
                &sources,
                &data,
                [0u8; 32],
                [0u8; 32],
                wrela_abi::Target::WebGpu,
                wrela_shader::Checks { bounds: true, loops: true, int_div: true, exact: false },
            )
        };

        let d_default = digest_with(&[]);
        let d_tier_2 = digest_with(&[("TIER", "2")]);
        let d_look_b = digest_with(&[("LOOK", "B")]);
        assert_ne!(d_default, d_tier_2, "--set const override must bust pre_lower_env_digest");
        assert_ne!(d_default, d_look_b, "--set type alias override must bust pre_lower_env_digest");
        assert_ne!(d_tier_2, d_look_b);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
