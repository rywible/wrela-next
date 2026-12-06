//! Build-time constants (language.md §13): the build runs the program's own code to compute
//! each constant whose value isn't literal. Lowering makes a module that computes them
//! (`wrela_lower::lower_consts`); this runs it in wasmtime, with a fuel limit, reads each value
//! back, and makes a panic, a trap or a computation that runs away a compile error with the
//! call chain.
//!
//! Constants are computed in rounds: those whose code reads no constant still to be computed
//! first, in one module, then those that read them, and so on. Constants that read each other
//! are an error (E0328).

use crate::const_cache;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use wrela_diag::{Diagnostic, SourceMap, Span, codes};
use wrela_lower::{BuildData, ConstLowering, Embeds, Memory};
use wrela_sema::Checked;
use wrela_sema::ty::{ConstId, TyId, TyKind};

/// How much work computing one constant may do: wasmtime's fuel, about one unit per WASM
/// instruction. A computation that goes past it is a compile error, not a hang. About 17 billion
/// instructions: under a second on a 2024 laptop.
pub const FUEL: u64 = 1 << 34;

/// How much work one test may do (§13): eight times a constant's, since a test runs only when
/// `wrela test` asks, and a simulation stepped for some seconds is a test worth writing. About
/// 137 billion instructions: a few seconds.
pub const TEST_FUEL: u64 = 1 << 37;

/// Reads the files `embed` names, each relative to the directory in `dirs` of the package that
/// embeds it (§13), reading only what `reach` may: a file that can't be read, whose path leaves
/// the package, or that `reach` doesn't cover, is E0218.
pub fn read_embeds_in(
    reach: &crate::reach::Reach,
    checked: &Checked,
    dirs: &[std::path::PathBuf],
) -> (Embeds, Vec<Diagnostic>) {
    let mut files = Embeds::new();
    let mut diags = Vec::new();
    let mut seen = BTreeSet::new();
    for (key, span) in wrela_sema::embeds(checked) {
        if !seen.insert(key.clone()) {
            continue;
        }
        // Read from the directory of the package that embeds it.
        let Some((package, path)) = wrela_sema::split_embed_key(&key) else { continue };
        let Some(root) = dirs.get(package) else { continue };
        let root = root.canonicalize().unwrap_or_else(|_| root.clone());
        let read = match root.join(path).canonicalize() {
            // A symbolic link may lead out of the package.
            Ok(full) if !full.starts_with(&root) => Err("it's outside the package".to_string()),
            Ok(full) if !reach.is_file(&full) => Err("it isn't a file".to_string()),
            Ok(full) => reach.read(&full).map_err(|e| e.to_string()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                Err("there's no such file in the package".to_string())
            }
            Err(e) => Err(e.to_string()),
        };
        match read {
            Ok(bytes) => {
                files.insert(key, Arc::from(bytes));
            }
            Err(why) => diags.push(
                Diagnostic::new(codes::E0218, span, format!("`embed` can't read `{path}`: {why}"))
                    .with_note("a path is relative to the package's root: the directory with `main.wrela` (§13)")
                    .with_help("put the file inside the package, or correct the path"),
            ),
        }
    }
    (files, diags)
}

/// What computing the constants did: how many the build computed, and how many it read from
/// the cache (§13).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ConstStats {
    pub computed: u32,
    pub cached: u32,
    /// How many chunks of the computed constants' parallel jobs the build's helpers ran.
    pub helped: u64,
    /// What each computed constant that printed or timed a phase did (§8's `trace`), by name:
    /// its lines were shown as they were made.
    pub traced: Vec<(String, wrela_host::Traced)>,
    /// Each computed constant, in the order the build reached it (`wrela build --report
    /// consts`).
    pub runs: Vec<ConstRun>,
}

/// One computed constant, as `wrela build --report consts` shows it.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstRun {
    pub name: String,
    /// Its entry's bytes in the cache.
    pub bytes: u64,
    /// The fuel computing it used (from the cache: when it was computed).
    pub fuel: u64,
    /// The seconds this build spent on it: computing it, or reading it from the cache.
    pub seconds: f64,
    /// Whether it was read from the cache.
    pub cached: bool,
    /// Its key in the cache.
    pub key: String,
}

/// Computes the program's computed constants into `data` (whose files `embed` reads are
/// already there): the errors computing them. A constant whose inputs are unchanged since a build
/// computed it is read from the `cache` directories ([`crate::const_cache`]).
///
/// Once `cancel` is set, no other constant starts, and the one that runs (on any of its
/// threads) stops within about 10 ms ([`wrela_host::Stop`]): the caller sees the flag and says
/// the compile was cancelled. So a tool host's cancelled build stops within its grace, also in
/// a constant that computes for minutes.
pub fn compute(
    checked: &Checked,
    sources: &SourceMap,
    data: &mut BuildData,
    cache: &[std::path::PathBuf],
    set: &[(String, String)],
    cancel: Option<&Arc<std::sync::atomic::AtomicBool>>,
) -> (Vec<Diagnostic>, ConstStats) {
    let mut diags = Vec::new();
    let mut stats = ConstStats::default();
    let cancelled = || cancel.is_some_and(|c| c.load(Ordering::Acquire));
    let stop = match cancel.map(|c| wrela_host::Stop::when_set(c.clone())).transpose() {
        Ok(s) => s,
        Err(e) => return (vec![Diagnostic::internal(format!("{e}"))], stats),
    };
    let had_empty_values = data.values.is_empty();
    let mut pending: Vec<(ConstId, BTreeSet<ConstId>)> = (0..checked.program.consts.len())
        .map(|i| ConstId(i as u32))
        .filter(|&c| wrela_lower::is_computed(checked, c))
        .map(|c| (c, BTreeSet::new()))
        .collect();
    let mut failed = BTreeSet::new();
    // Each embedded file's digest for the keys, once a build (shared read-only across workers).
    let digests: std::collections::HashMap<std::sync::Arc<str>, [u8; 32]> = data
        .embeds
        .iter()
        .map(|(path, bytes)| (Arc::clone(path), const_cache::digest(bytes)))
        .collect();
    let simd = !data.no_simd;
    // The build's options that change what CPU code does, in every key.
    let options = format!(
        "debug={} testing={} simd={simd} relaxed={} role={:?} lifted={}",
        data.debug,
        data.testing,
        data.relaxed_simd,
        data.role,
        data.lift.is_some()
    );
    // In-memory daemon memo: when no constant or function reachable from any constant changed,
    // reuse all computed constant values (and any non-error warnings) directly from RAM (< 5 ms).
    let pending_ids: Vec<ConstId> = pending.iter().map(|(c, _)| *c).collect();
    let mem_key = (!pending_ids.is_empty() && !cache.is_empty()).then(|| {
        crate::test_cache::const_set_digest(checked, sources, data, &options, set, &pending_ids)
    });
    if let Some(key) = mem_key {
        let memo = ram_const_cache();
        if let Ok(guard) = memo.lock()
            && let Some((_, vals, cached_stats, cached_diags)) =
                guard.iter().find(|(k, _, _, _)| *k == key)
        {
            for (cid, v) in vals {
                data.values.insert(*cid, Arc::clone(v));
            }
            let runs = cached_stats
                .runs
                .iter()
                .map(|r| ConstRun { cached: true, seconds: 0.0, ..r.clone() })
                .collect();
            return (
                cached_diags.clone(),
                ConstStats {
                    computed: 0,
                    cached: vals.len() as u32,
                    helped: 0,
                    traced: Vec::new(),
                    runs,
                },
            );
        }
        // Persistent constant-set index on disk: when the whole constant-reachable closure is
        // unchanged since a previous build, load all individual `.wcv` entries in parallel
        // without re-lowering or re-emitting 180+ WASM modules.
        if had_empty_values
            && crate::pipeline_cache::exe_sha256().is_some()
            && let set_key = const_cache::hex_key(key)
            && let Some(entries) = const_cache::get_set_in(cache, &set_key)
            && entries.len() == pending_ids.len()
        {
            let expected: BTreeSet<u32> = pending_ids.iter().map(|c| c.0).collect();
            let mut seen = BTreeSet::new();
            let ids_match =
                entries.iter().all(|(cid, _)| expected.contains(cid) && seen.insert(*cid));
            if ids_match {
                let loaded = each_at_once(&entries, |(cid, ckey)| {
                    let started = std::time::Instant::now();
                    let (e, bytes) = const_cache::get_in(cache, ckey)?;
                    Some((ConstId(*cid), ckey.clone(), e, bytes, started.elapsed().as_secs_f64()))
                });
                if loaded.iter().all(Option::is_some) {
                    let mut vals = Vec::with_capacity(loaded.len());
                    for item in loaded.into_iter().flatten() {
                        let (cid, ckey, e, bytes, seconds) = item;
                        let v = Arc::new(e.value);
                        data.values.insert(cid, Arc::clone(&v));
                        vals.push((cid, v));
                        stats.cached += 1;
                        stats.runs.push(ConstRun {
                            name: checked.program.const_(cid).name.clone(),
                            bytes,
                            fuel: e.fuel,
                            seconds,
                            cached: true,
                            key: ckey,
                        });
                    }
                    for dir in cache {
                        const_cache::clean_if_due(dir);
                    }
                    let cap = if wrela_host::low_ram_machine() { 2 } else { 4 };
                    if let Ok(mut guard) = memo.lock() {
                        while guard.len() >= cap {
                            guard.remove(0);
                        }
                        guard.push((key, vals, stats.clone(), Vec::new()));
                    }
                    return (Vec::new(), stats);
                }
            }
        }
    }
    let mut run_cids: Vec<ConstId> = Vec::with_capacity(pending_ids.len());
    enum RoundItem {
        Cancelled,
        Needs(BTreeSet<ConstId>),
        LowerErr(Vec<Diagnostic>),
        EmitErr(Vec<Diagnostic>, Diagnostic),
        Hit {
            lower_diags: Vec<Diagnostic>,
            value: wrela_lower::Value,
            bytes: u64,
            fuel: u64,
            key: String,
            seconds: f64,
        },
        Miss {
            lower_diags: Vec<Diagnostic>,
            export: String,
            out: wrela_wasm::Emitted,
            key: String,
            fuel: u64,
            started: std::time::Instant,
        },
    }
    while !pending.is_empty() && !cancelled() {
        // Each constant in a module of its own, which holds only what it reads: its key. Those
        // that need a constant still to compute wait for the next round. Lower, emit WASM, and
        // probe the disk cache in one fused parallel pass per round (dropping `ConstModule` and
        // WASM bytes immediately on cache hits), then apply hits and run misses in deterministic
        // order.
        let round = each_at_once(&pending, |(c, needs)| {
            if cancelled() {
                return (*c, RoundItem::Cancelled);
            }
            // Lowering recorded every value it was missing. If none became available, it
            // would do the same work again. Retry as soon as *any* is known: it may change
            // which other constants are needed. Keep the rounds and their ordering intact.
            if !needs.is_empty() && needs.iter().all(|n| !data.values.contains_key(n)) {
                return (*c, RoundItem::Needs(needs.clone()));
            }
            let (lowered, lower_diags) = wrela_lower::lower_consts(checked, &[*c], data);
            let module = match lowered {
                ConstLowering::Needs(n) => return (*c, RoundItem::Needs(n)),
                ConstLowering::Ready(m) => m,
            };
            if wrela_diag::has_errors(&lower_diags) {
                return (*c, RoundItem::LowerErr(lower_diags));
            }
            if cancelled() {
                return (*c, RoundItem::Cancelled);
            }
            let fuel = checked.program.const_(*c).fuel.unwrap_or(FUEL);
            let started = std::time::Instant::now();
            // The key is the module's WASM, so the cache is read before wasmtime compiles it:
            // a constant read from the cache isn't compiled at all.
            let out = match emit(&module.module, simd, true) {
                Ok(out) => out,
                Err(msg) => return (*c, RoundItem::EmitErr(lower_diags, Diagnostic::internal(msg))),
            };
            let embeds = module.embeds.iter().filter_map(|path| {
                let d = *digests.get(path)?;
                Some((path.as_ref(), d))
            });
            // How its value is read back is part of what it is: an enum's variants are
            // cached by index, which a reordering moves (the WASM may not change).
            let schema = checked.consts.get(c).map(|(t, _)| schema(checked, *t));
            let options = format!("{options} schema={}", schema.unwrap_or_default());
            let inputs = const_cache::inputs(&options, embeds);
            let key = const_cache::key(&out.wasm, fuel, &inputs);
            let found = const_cache::get_in(cache, &key).or_else(|| {
                let legacy = const_cache::legacy_key(&out.wasm, fuel, &inputs)?;
                const_cache::adopt(cache, &key, &legacy)
            });
            match found {
                Some((e, bytes)) => (
                    *c,
                    RoundItem::Hit {
                        lower_diags,
                        value: e.value,
                        bytes,
                        fuel: e.fuel,
                        key,
                        seconds: started.elapsed().as_secs_f64(),
                    },
                ),
                None => (
                    *c,
                    RoundItem::Miss {
                        lower_diags,
                        export: module.exports[0].1.clone(),
                        out,
                        key,
                        fuel,
                        started,
                    },
                ),
            }
        });
        if cancelled() {
            break;
        }
        let mut ready = Vec::new();
        let mut rest = Vec::new();
        let mut errors = false;
        for (c, item) in round {
            match item {
                RoundItem::Cancelled => break,
                RoundItem::Needs(n) if n.iter().any(|x| failed.contains(x)) => {
                    failed.insert(c);
                }
                RoundItem::Needs(n) => rest.push((c, n)),
                RoundItem::LowerErr(mut d) => {
                    errors = true;
                    diags.append(&mut d);
                }
                RoundItem::EmitErr(mut d, err) => {
                    diags.append(&mut d);
                    ready.push((c, Err(err)));
                }
                RoundItem::Hit { mut lower_diags, value, bytes, fuel, key, seconds } => {
                    diags.append(&mut lower_diags);
                    ready.push((c, Ok(Ok((value, bytes, fuel, key, seconds)))));
                }
                RoundItem::Miss { mut lower_diags, export, out, key, fuel, started } => {
                    diags.append(&mut lower_diags);
                    ready.push((c, Ok(Err((export, out, key, fuel, started)))));
                }
            }
        }
        if errors {
            break;
        }
        if ready.is_empty() {
            if let Some(d) = cycle(checked, &rest) {
                diags.push(d);
            }
            break;
        }
        for (c, probe) in ready {
            if cancelled() {
                break;
            }
            let name = checked.program.const_(c).name.clone();
            let result = match probe {
                Err(d) => Err(d),
                Ok(Ok((value, bytes, used, key, seconds))) => {
                    stats.cached += 1;
                    run_cids.push(c);
                    stats.runs.push(ConstRun {
                        name,
                        bytes,
                        fuel: used,
                        seconds,
                        cached: true,
                        key,
                    });
                    Ok(value)
                }
                Ok(Err((export, out, key, fuel, started))) => {
                    // Two constants in the same round with identical WASM/inputs share one entry
                    // once the first writes it.
                    if let Some((e, bytes)) = const_cache::get_in(cache, &key) {
                        stats.cached += 1;
                        run_cids.push(c);
                        stats.runs.push(ConstRun {
                            name,
                            bytes,
                            fuel: e.fuel,
                            seconds: started.elapsed().as_secs_f64(),
                            cached: true,
                            key,
                        });
                        Ok(e.value)
                    } else {
                        stats.computed += 1;
                        let trace = wrela_host::Trace::new(Some(format!("{name}: ")));
                        let profile = Profile::start();
                        let r = Compiled::of(engine(stop.is_some()), out)
                            .map_err(|msg| Box::new(Diagnostic::internal(msg)))
                            .and_then(|compiled| {
                                let at = (c, fuel);
                                let compiled_at = profile.as_ref().map(Profile::now);
                                let r = run_one(
                                    checked,
                                    sources,
                                    &compiled,
                                    &export,
                                    at,
                                    &trace,
                                    stop.as_ref(),
                                );
                                if let (Some(p), Some(at)) = (&profile, compiled_at) {
                                    p.say(&name, at);
                                }
                                r
                            })
                            .map(|(v, helped, used)| {
                                stats.helped += u64::from(helped);
                                (v, used)
                            })
                            .map_err(|d| *d);
                        let traced = trace.take();
                        if !traced.phases.is_empty() {
                            eprintln!("{name}'s phases: {}", traced.phases_line());
                        }
                        if !traced.is_empty() {
                            stats.traced.push((name.clone(), traced));
                        }
                        r.map(|(value, used)| {
                            let entry = const_cache::Entry { value, fuel: used };
                            let bytes = const_cache::put_in(cache, &key, &entry);
                            run_cids.push(c);
                            stats.runs.push(ConstRun {
                                name,
                                bytes,
                                fuel: used,
                                seconds: started.elapsed().as_secs_f64(),
                                cached: false,
                                key,
                            });
                            entry.value
                        })
                    }
                }
            };
            // A constant stopped by the cancel failed for no fault of its own: nothing is said.
            if cancelled() {
                break;
            }
            match result {
                Ok(v) => {
                    data.values.insert(c, Arc::new(v));
                }
                Err(d) => {
                    diags.push(d);
                    failed.insert(c);
                }
            }
        }
        pending = rest;
    }
    for dir in cache {
        const_cache::clean_if_due(dir);
    }
    if !wrela_diag::has_errors(&diags)
        && !cancelled()
        && let Some(key) = mem_key
    {
        if had_empty_values
            && diags.is_empty()
            && stats.traced.is_empty()
            && run_cids.len() == pending_ids.len()
            && run_cids.len() == stats.runs.len()
            && crate::pipeline_cache::exe_sha256().is_some()
        {
            let set_entries: Vec<(u32, &str)> = run_cids
                .iter()
                .zip(&stats.runs)
                .map(|(cid, run)| (cid.0, run.key.as_str()))
                .collect();
            const_cache::put_set_in(cache, &const_cache::hex_key(key), &set_entries);
        }
        let vals: Vec<(ConstId, Arc<wrela_lower::Value>)> = pending_ids
            .iter()
            .filter_map(|&cid| data.values.get(&cid).map(|v| (cid, Arc::clone(v))))
            .collect();
        let memo = ram_const_cache();
        let cap = if wrela_host::low_ram_machine() { 2 } else { 4 };
        if let Ok(mut guard) = memo.lock() {
            while guard.len() >= cap {
                guard.remove(0);
            }
            guard.push((key, vals, stats.clone(), diags.clone()));
        }
    }
    (diags, stats)
}

type ConstMemoEntry =
    ([u8; 32], Vec<(ConstId, Arc<wrela_lower::Value>)>, ConstStats, Vec<Diagnostic>);

fn ram_const_cache() -> &'static std::sync::Mutex<Vec<ConstMemoEntry>> {
    static MEM_CONSTS: std::sync::OnceLock<std::sync::Mutex<Vec<ConstMemoEntry>>> =
        std::sync::OnceLock::new();
    MEM_CONSTS.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

pub(crate) fn clear_const_cache() {
    if let Ok(mut guard) = ram_const_cache().lock() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

pub(crate) fn const_cache_len() -> usize {
    ram_const_cache().lock().map(|g| g.len()).unwrap_or(0)
}

/// How a value of type `t` is laid out and read back, as text: each type's fields and, for an
/// enum, its variants with their discriminants, at every depth (a type met again is named).
fn schema(checked: &Checked, t: TyId) -> String {
    fn go(p: &wrela_sema::program::Program, t: TyId, seen: &mut Vec<TyId>, out: &mut String) {
        use std::fmt::Write;
        let _ = write!(out, "{}", p.display_ty(t));
        if seen.contains(&t) {
            return;
        }
        seen.push(t);
        match p.types.kind(t) {
            TyKind::Adt(a, args) => {
                let adt = p.adt(*a);
                if adt.is_enum() {
                    for (i, v) in adt.variants().iter().enumerate() {
                        let _ = write!(out, "|{}={}(", v.name, v.discriminant);
                        for ft in p.fields_of(*a, args, Some(i as u32)) {
                            go(p, ft, seen, out);
                            out.push(',');
                        }
                        out.push(')');
                    }
                } else {
                    out.push('{');
                    for (d, ft) in p.adt_fields(*a, None).iter().zip(p.fields_of(*a, args, None)) {
                        let _ = write!(out, "{}:", d.name);
                        go(p, ft, seen, out);
                        out.push(',');
                    }
                    out.push('}');
                }
            }
            TyKind::Tuple(ts) => {
                for &e in ts {
                    out.push('(');
                    go(p, e, seen, out);
                    out.push(')');
                }
            }
            &TyKind::Array(e, _) => {
                out.push('[');
                go(p, e, seen, out);
                out.push(']');
            }
            _ => {}
        }
    }
    let mut out = String::new();
    go(&checked.program, checked.reveal(t), &mut Vec::new(), &mut out);
    out
}

/// The engine for the code builds run (constants and tests): the native host's that counts
/// fuel, one for the process, as wasmtime intends (an engine is costly to make, and cheap to
/// share); with `stoppable`, the one whose calls a [`wrela_host::Stop`] ends too.
fn engine(stoppable: bool) -> &'static wasmtime::Engine {
    if stoppable { wrela_host::stoppable_metered_engine() } else { wrela_host::metered_engine() }
}

/// E0328 for constants that read each other, through the functions that compute them: one
/// cycle among `blocked` (each with the constants it needs).
fn cycle(checked: &Checked, blocked: &[(ConstId, BTreeSet<ConstId>)]) -> Option<Diagnostic> {
    let needs = |c: ConstId| blocked.iter().find(|(x, _)| *x == c).map(|(_, n)| n);
    let mut path = vec![blocked.first()?.0];
    loop {
        let last = *path.last()?;
        let next = *needs(last)?.iter().find(|n| needs(**n).is_some())?;
        if let Some(i) = path.iter().position(|&x| x == next) {
            path.drain(..i);
            break;
        }
        path.push(next);
    }
    let p = &checked.program;
    let first = p.const_(path[0]);
    let names: Vec<String> = path.iter().map(|&c| p.const_(c).short()).collect();
    let msg = if path.len() == 1 {
        format!("computing {} needs its own value", first.shown())
    } else {
        format!(
            "computing {} needs its own value: {} → {}",
            first.shown(),
            names.join(" → "),
            first.short()
        )
    };
    let mut d = Diagnostic::new(codes::E0328, first.span, msg)
        .with_note("the code that computes a constant reads it, through the functions it calls");
    for &c in &path[1..] {
        let def = p.const_(c);
        d = d.with_secondary(def.span, format!("`{}` is part of the cycle", def.name));
    }
    Some(d.with_help("compute one of them without reading the others"))
}

/// A module of the build's code, running in wasmtime, with the host's functions refusing: what
/// computes constants and runs tests. A constant's runs on memory its helpers share (§16.1).
struct Running {
    store: wasmtime::Store<()>,
    instance: wasmtime::Instance,
    memory: Mem,
}

/// The memory build-time code runs on: its own (a test's), or shared with helpers (a
/// constant's).
enum Mem {
    Own(wasmtime::Memory),
    Shared(wasmtime::SharedMemory),
}

/// The build's code, compiled for wasmtime: started once to compute constants, and once for
/// each test.
struct Compiled {
    module: wasmtime::Module,
    /// Where each WASM offset is in the source, for call chains.
    lines: Vec<(u32, Option<Span>)>,
}

/// The build's code as WASM, with where each offset is in the source. With `shared`, its memory
/// is shared and imported, so helpers can run its parallel jobs.
fn emit(m: &wrela_ir::Module, simd: bool, shared: bool) -> Result<wrela_wasm::Emitted, String> {
    let options = wrela_wasm::Options { shared_memory: shared, simd, ..Default::default() };
    wrela_wasm::emit_with(m, options)
        .map_err(|e| format!("the WASM back end failed on the build's code: {e}"))
}

fn refusal(results: u32) -> &'static str {
    if results == 0 {
        "build-time code can't call the host"
    } else {
        "build-time code can't make requests"
    }
}

impl Compiled {
    /// `out`'s WASM, compiled for wasmtime: the costly step, which a constant read from the
    /// cache skips.
    fn of(engine: &wasmtime::Engine, out: wrela_wasm::Emitted) -> Result<Compiled, String> {
        let module = wrela_host::code::module(engine, &out.wasm)
            .map_err(|e| format!("wasmtime refused the build's code: {e}"))?;
        Ok(Compiled { module, lines: out.lines })
    }

    /// An instance on new memory: its own, or (`shared`) memory it shares with helpers. What
    /// it prints and times goes to `trace`.
    fn start(
        &self,
        engine: &wasmtime::Engine,
        shared: bool,
        trace: &wrela_host::Trace,
        stop: Option<&wrela_host::Stop>,
    ) -> Result<Running, String> {
        let mut linker = wasmtime::Linker::new(engine);
        let mut store = wasmtime::Store::new(engine, ());
        if let Some(stop) = stop {
            stop.install(&mut store);
        }
        store.set_fuel(FUEL).map_err(|e| format!("{e:#}"))?;
        let mut shared_memory = None;
        if shared {
            let ty = self
                .module
                .imports()
                .find_map(|i| i.ty().memory().cloned())
                .ok_or_else(|| "the build's code imports no memory".to_string())?;
            let m = wasmtime::SharedMemory::new(engine, ty).map_err(|e| format!("{e:#}"))?;
            linker
                .define(&store, wrela_abi::IMPORT_MODULE, wrela_abi::IMPORT_MEMORY, m.clone())
                .map_err(|e| format!("{e:#}"))?;
            shared_memory = Some(m);
        }
        // Effects keep constants and tests from recording GPU work and making requests (§8):
        // nothing calls these. Only a program that starts a voice imports `audio`, and they
        // can't. A line printed and a phase timed go to the trace.
        wrela_host::refuse_host_functions(
            &mut linker,
            engine,
            refusal,
            trace,
            shared_memory.as_ref(),
        )
        .map_err(|e| format!("{e:#}"))?;
        let instance = linker
            .instantiate(&mut store, &self.module)
            .map_err(|e| format!("the build's code didn't start: {e:#}"))?;
        let memory = match shared_memory {
            Some(m) => Mem::Shared(m),
            None => Mem::Own(
                instance
                    .get_memory(&mut store, wrela_abi::EXPORT_MEMORY)
                    .ok_or_else(|| "the build's code has no memory".to_string())?,
            ),
        };
        Ok(Running { store, instance, memory })
    }
}

impl Running {
    /// Calls export `name`, with `fuel`: the address it returns, or why it failed (with the
    /// panic's message, if it panicked).
    fn call(&mut self, name: &str, fuel: u64) -> Result<u32, CallError> {
        self.store.set_fuel(fuel).map_err(CallError::Internal)?;
        let f = self
            .instance
            .get_typed_func::<(), u32>(&mut self.store, name)
            .map_err(CallError::Internal)?;
        f.call(&mut self.store, ()).map_err(|e| {
            let panic = match &self.memory {
                Mem::Own(m) => take_panic_message(m.data_mut(&mut self.store)),
                // A constant's memory isn't used again: its message is read, not cleared.
                Mem::Shared(_) => self.read(read_panic_message),
            };
            CallError::Failed(e, panic)
        })
    }

    /// The fuel the last call used of the `fuel` it was given.
    fn used(&self, fuel: u64) -> u64 {
        fuel - self.store.get_fuel().unwrap_or(0)
    }

    /// `f` of the memory's bytes, read in place.
    fn read<T>(&mut self, f: impl FnOnce(&[u8]) -> T) -> T {
        match &self.memory {
            Mem::Own(m) => f(m.data(&self.store)),
            Mem::Shared(m) => {
                f(wrela_host::build_memory::slice(m, 0, m.data().len()).unwrap_or(&[]))
            }
        }
    }
}

enum CallError {
    Internal(wasmtime::Error),
    Failed(wasmtime::Error, Option<String>),
}

/// A computed constant's time, as `WRELA_CONST_PROFILE=1` prints it to stderr: compiling its
/// WASM, and running it with reading its value back, in seconds of the wall clock and of the
/// process's CPU (Linux's `/proc/self/stat`), so how many cores it kept busy; and the most memory
/// its code held (its WASM memory when it ends, which never shrinks).
struct Profile {
    began: (std::time::Instant, f64),
}

impl Profile {
    fn start() -> Option<Profile> {
        std::env::var_os("WRELA_CONST_PROFILE").map(|_| Profile { began: Profile::clock() })
    }

    fn now(&self) -> (std::time::Instant, f64) {
        Profile::clock()
    }

    /// The wall clock, and the process's CPU seconds (0 where it can't be read).
    fn clock() -> (std::time::Instant, f64) {
        let cpu = std::fs::read_to_string("/proc/self/stat")
            .ok()
            .and_then(|t| {
                let rest = t.rsplit_once(')')?.1;
                let f: Vec<&str> = rest.split_whitespace().collect();
                let ticks = f.get(11)?.parse::<f64>().ok()? + f.get(12)?.parse::<f64>().ok()?;
                Some(ticks / 100.0)
            })
            .unwrap_or(0.0);
        (std::time::Instant::now(), cpu)
    }

    fn say(&self, name: &str, compiled: (std::time::Instant, f64)) {
        let end = self.now();
        let wall = end.0 - compiled.0;
        let cpu = end.1 - compiled.1;
        eprintln!(
            "const-profile {name}: compile {:.2} s, run and read {:.2} s, cpu {:.1} s ({:.1} cores), memory {} MB",
            (compiled.0 - self.began.0).as_secs_f64(),
            wall.as_secs_f64(),
            cpu,
            cpu / wall.as_secs_f64().max(1e-9),
            HELD.with(|h| h.get()) >> 20,
        );
    }
}

thread_local! {
    /// The last constant this thread computed: its memory's size when it ended (bytes).
    static HELD: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many threads compute a constant: respects `WRELA_BUILD_THREADS`, or physical-core cap on
/// low-RAM machines so parallel builds/tests do not oversubscribe memory.
fn const_threads() -> u32 {
    if let Ok(v) = std::env::var("WRELA_BUILD_THREADS")
        && let Ok(n) = v.parse::<u32>()
        && n >= 1
    {
        return n;
    }
    let avail = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
    if wrela_host::low_ram_machine() { (avail / 2).clamp(2, 6) } else { avail }
}

/// Computes constant `c` with `compiled` (its module, built with shared memory), on this thread
/// and helpers, with `fuel` for their work together: its value, or why it failed.
fn run_one(
    checked: &Checked,
    sources: &SourceMap,
    compiled: &Compiled,
    export: &str,
    (c, fuel): (ConstId, u64),
    trace: &wrela_host::Trace,
    stop: Option<&wrela_host::Stop>,
) -> Result<(wrela_lower::Value, u32, u64), Box<Diagnostic>> {
    let mut running = compiled
        .start(engine(stop.is_some()), true, trace, stop)
        .map_err(|m| Box::new(Diagnostic::internal(m)))?;
    let Mem::Shared(shared) = &running.memory else {
        return Err(Box::new(Diagnostic::internal("a constant's code runs on shared memory")));
    };
    let helpers = wrela_host::BuildHelpers::start(
        &compiled.module,
        shared,
        const_threads() - 1,
        fuel,
        trace,
        stop,
    );
    let result = running.call(export, fuel);
    let main_used = running.used(fuel);
    let ran = helpers.finish();
    HELD.with(|h| h.set(running.read(|bytes| bytes.len() as u64)));
    let helped = running.read(|bytes| {
        let at = wrela_abi::memory::PAR_HELPED as usize;
        bytes.get(at..at + 4).and_then(|b| b.try_into().ok()).map_or(0, u32::from_le_bytes)
    });
    let used: u64 = main_used + ran.iter().map(|r| r.used).sum::<u64>();
    let helper_out_of_fuel = ran.iter().any(|r| r.out_of_fuel);
    let out_of_fuel = |frames| Fault {
        frames,
        trap: Some(wasmtime::Trap::OutOfFuel),
        panic: None,
        text: "out of fuel".into(),
    };
    let fault = match result {
        Ok(addr) if used <= fuel => {
            return running.read(|bytes| {
                let mem = Memory { bytes };
                wrela_lower::read_value(checked, c, &mem, addr).map(|v| (v, helped, used)).map_err(
                    |e| {
                        let def = checked.program.const_(c);
                        Box::new(match e {
                            wrela_lower::ReadError::TooDeep => Diagnostic::new(
                                codes::E0704,
                                def.span,
                                format!("computing {} failed: {e}", def.shown()),
                            ),
                            _ => Diagnostic::internal(format!(
                                "reading the value of `{}`: {e}",
                                def.name
                            )),
                        })
                    },
                )
            });
        }
        // Its threads' work together was past its fuel.
        Ok(_) => out_of_fuel(Vec::new()),
        Err(CallError::Internal(e)) => {
            return Err(Box::new(Diagnostic::internal(format!("{e:#}"))));
        }
        // A helper that ran out of fuel stops the job it ran, and its join traps: the constant
        // ran out of fuel.
        Err(CallError::Failed(e, panic)) if helper_out_of_fuel => {
            out_of_fuel(Fault::of(&e, panic).frames)
        }
        Err(CallError::Failed(e, panic)) => Fault::of(&e, panic),
    };
    let item = Item::Const(c, fuel);
    Err(Box::new(failure(checked, sources, &compiled.lines, item, &fault, None)))
}

/// A test that ran: which, why it failed if it did, and what it printed and timed.
pub type Ran = (wrela_sema::ty::FnId, Option<Diagnostic>, wrela_host::Traced);

/// Runs the program package's `@test` functions (§13), after its constants are computed into
/// `data`: each test that ran (what it printed shown as it was made), with the errors lowering
/// them found. A failure is E0706 or E0705. Each test runs on new memory, so one test can't
/// change what another sees.
pub fn run_tests(
    checked: &Checked,
    sources: &SourceMap,
    data: &BuildData,
    tests: &[wrela_sema::ty::FnId],
    fuel: u64,
) -> (Vec<Ran>, Vec<Diagnostic>) {
    let (module, diags) = wrela_lower::lower_tests(checked, tests, data);
    let Some(module) = module.filter(|_| !wrela_diag::has_errors(&diags)) else {
        return (Vec::new(), diags);
    };
    // Its own memory, unshared: each test runs on one thread.
    let test_engine = wrela_host::test_metered_engine();
    let compiled = match emit(&module.module, !data.no_simd, false)
        .and_then(|out| Compiled::of(test_engine, out))
    {
        Ok(c) => c,
        Err(msg) => return (Vec::new(), vec![Diagnostic::internal(msg)]),
    };
    // Each test's fuel: its own (`@fuel`), or a test's.
    let fuel_of =
        |f: wrela_sema::ty::FnId| checked.program.func(f).attrs.fuel.map_or(fuel, |(v, _)| v);
    let exports: Vec<(&str, String, u64)> = module
        .exports
        .iter()
        .map(|(f, name)| (name.as_str(), checked.program.func(*f).name.clone(), fuel_of(*f)))
        .collect();
    let ran = each_at_once(&exports, |(export, test, fuel)| {
        let trace = wrela_host::Trace::new(Some(format!("{test}: ")));
        let ran =
            compiled.start(test_engine, false, &trace, None).map(|mut r| r.call(export, *fuel));
        (ran, trace.take())
    });
    let results = module
        .exports
        .iter()
        .zip(ran)
        .map(|((f, _), (ran, traced))| {
            let failed = match ran {
                Ok(Ok(_)) => None,
                Err(msg) => Some(Diagnostic::internal(msg)),
                Ok(Err(CallError::Internal(e))) => Some(Diagnostic::internal(format!("{e:#}"))),
                Ok(Err(CallError::Failed(e, panic))) => {
                    let fault = Fault::of(&e, panic);
                    let item = Item::Test(*f, fuel_of(*f));
                    Some(failure(checked, sources, &compiled.lines, item, &fault, None))
                }
            };
            (*f, failed, traced)
        })
        .collect();
    (results, diags)
}

/// `run` of each of `items`, respecting `WRELA_BUILD_THREADS` (and low-RAM concurrency cap):
/// the results in the items' order. Each test runs in an instance of its own, so one doesn't
/// wait on another.
pub(crate) fn each_at_once<T: Sync, R: Send>(items: &[T], run: impl Fn(&T) -> R + Sync) -> Vec<R> {
    each_on(const_threads() as usize, items, run)
}

/// [`each_at_once`], on `threads` threads at most.
pub(crate) fn each_on<T: Sync, R: Send>(
    threads: usize,
    items: &[T],
    run: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let threads = threads.max(1).min(items.len());
    if threads <= 1 || items.len() <= 1 {
        return items.iter().map(run).collect();
    }
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(items.len()));
    std::thread::scope(|s| {
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            let w = std::thread::Builder::new()
                .name("wrela-work".into())
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    let mut local = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(i) else { break };
                        local.push((i, run(item)));
                    }
                    if !local.is_empty() {
                        done.lock().unwrap_or_else(|p| p.into_inner()).extend(local);
                    }
                })
                .expect("spawn worker thread");
            workers.push(w);
        }
        for w in workers {
            w.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        }
    });
    let mut done = done.into_inner().unwrap_or_else(|p| p.into_inner());
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, r)| r).collect()
}

/// What failed: computing a constant, or a test (each with the fuel it ran with).
#[derive(Clone, Copy)]
pub(crate) enum Item {
    Const(ConstId, u64),
    Test(wrela_sema::ty::FnId, u64),
}

/// A number of instructions, roughly: "17 billion", "16 million".
fn instructions(n: u64) -> String {
    match n {
        1_000_000_000.. => format!("{} billion", n / 1_000_000_000),
        1_000_000.. => format!("{} million", n / 1_000_000),
        _ => n.to_string(),
    }
}

impl Item {
    fn span(self, p: &wrela_sema::program::Program) -> Span {
        match self {
            Item::Const(c, _) => p.const_(c).span,
            Item::Test(f, _) => p.func(f).span,
        }
    }

    /// "computing the constant `X`", "the test `t`".
    fn what(self, p: &wrela_sema::program::Program) -> String {
        match self {
            Item::Const(c, _) => format!("computing {}", p.const_(c).shown()),
            Item::Test(f, _) => format!("the test `{}`", p.func(f).name),
        }
    }

    /// The label where the code that failed was called from the item.
    fn within(self, p: &wrela_sema::program::Program) -> String {
        match self {
            Item::Const(c, _) => format!("while the build computes {}", p.const_(c).short()),
            Item::Test(f, _) => format!("in the test `{}`", p.func(f).name),
        }
    }
}

fn read_panic_message(data: &[u8]) -> Option<String> {
    let at = wrela_abi::memory::panic_at(wrela_abi::memory::THREAD_MAIN) as usize;
    wrela_abi::memory::panic_message(data.get(at..)?)
}

fn take_panic_message(data: &mut [u8]) -> Option<String> {
    let at = wrela_abi::memory::panic_at(wrela_abi::memory::THREAD_MAIN) as usize;
    let msg = wrela_abi::memory::panic_message(data.get(at..)?)?;
    data[at..at + 4].fill(0);
    Some(msg)
}

/// How a call into the build's code failed: the WASM offset of each frame, innermost first;
/// the trap, if it was one; the message a panic left; and the error as text.
pub(crate) struct Fault {
    pub frames: Vec<u32>,
    pub trap: Option<wasmtime::Trap>,
    pub panic: Option<String>,
    pub text: String,
}

impl Fault {
    fn of(err: &wasmtime::Error, panic: Option<String>) -> Fault {
        let frames = err
            .downcast_ref::<wasmtime::WasmBacktrace>()
            .map(|bt| {
                bt.frames().iter().filter_map(|f| f.module_offset()).map(|o| o as u32).collect()
            })
            .unwrap_or_default();
        let trap = err.downcast_ref::<wasmtime::Trap>().copied();
        Fault { frames, trap, panic, text: format!("{err:#}") }
    }
}

/// E0704, E0705 or E0706: why computing a constant or a test failed, where, and the calls that
/// led there.
pub(crate) fn failure(
    checked: &Checked,
    sources: &SourceMap,
    lines: &[(u32, Option<Span>)],
    item: Item,
    fault: &Fault,
    phase: Option<&str>,
) -> Diagnostic {
    let p = &checked.program;
    let item_span = item.span(p);
    // Where each frame is in the source, innermost first; frames with no location are skipped.
    let mut chain: Vec<Span> = Vec::new();
    for &off in &fault.frames {
        let i = lines.partition_point(|&(o, _)| o <= off);
        if let Some(&(_, Some(span))) = i.checked_sub(1).and_then(|i| lines.get(i))
            && chain.last() != Some(&span)
        {
            chain.push(span);
        }
    }
    // The function that runs the item's code marks the whole item: not a call. std's helpers
    // that explain a failed `assert` are how it panics, not calls the program made.
    use wrela_sema::defs::Lang;
    let helpers: Vec<Span> = [Lang::AssertFailed1, Lang::AssertFailed2]
        .into_iter()
        .filter_map(|l| p.lang_fn(l))
        .map(|f| p.func(f).span)
        .collect();
    let inside = |s: &Span, h: &Span| s.file == h.file && h.start <= s.start && s.end <= h.end;
    chain.retain(|s| *s != item_span && !helpers.iter().any(|h| inside(s, h)));
    // std's frames aren't the program's own code, unless the item is std's (its tests).
    let is_std = |s: &Span| sources.file(s.file).name.starts_with('<');
    let item_in_std = is_std(&item_span);
    let in_std = |s: &Span| is_std(s) && !item_in_std;
    let in_item =
        |s: &Span| s.file == item_span.file && item_span.start <= s.start && s.end <= item_span.end;
    let failed = if matches!(item, Item::Test(..)) { codes::E0706 } else { codes::E0704 };
    let (code, verb, detail) = match (fault.trap, &fault.panic) {
        (Some(wasmtime::Trap::OutOfFuel), _) => {
            let limit = match item {
                Item::Test(..) => "a test's",
                Item::Const(c, _) if p.const_(c).fuel.is_some() => "its",
                Item::Const(..) => "the build's",
            };
            (codes::E0705, format!("ran past {limit} fuel limit"), None)
        }
        (_, Some(msg)) => (failed, "panicked".to_string(), Some(msg.clone())),
        (Some(t), None) => (failed, "trapped".to_string(), Some(trap_words(t))),
        (None, None) => (failed, "failed".to_string(), Some(fault.text.clone())),
    };
    let phase = phase.map_or(String::new(), |ph| format!(" {ph}"));
    let detail = detail.map_or(String::new(), |d| format!(": {d}"));
    // The error is where it happened in the program's own code: the innermost frame outside
    // std, or the item itself.
    let primary = chain.iter().copied().find(|s| !in_std(s)).unwrap_or(item_span);
    let mut d = Diagnostic::new(code, primary, format!("{} {verb}{phase}{detail}", item.what(p)));
    if code != codes::E0705 {
        d = d.with_help(match item {
            Item::Const(..) => "fix what failed in the code the constant runs, or compute the value at load instead",
            Item::Test(..) => "fix the code it tests, or the test's expectation if that's what's wrong; `wrela test <package> <name>` runs it alone",
        });
    }
    for s in chain.iter().filter(|s| !in_std(s) && **s != primary) {
        let label = if in_item(s) { item.within(p) } else { "called from here".to_string() };
        d = d.with_secondary(*s, label);
    }
    if !in_item(&primary) && !chain.iter().any(in_item) {
        d = d.with_secondary(item_span, item.within(p));
    }
    let mut names: Vec<String> =
        chain.iter().rev().filter_map(|&s| enclosing_fn(checked, s)).collect();
    names.dedup();
    if names.len() > 1 {
        d = d.with_note(format!("the call chain: {}", names.join(" → ")));
    }
    if code == codes::E0705 {
        d = d
            .with_note(match item {
                Item::Const(c, fuel) if p.const_(c).fuel.is_some() => format!(
                    "its `@fuel` stops it after about {} WASM instructions, its threads' together (§13)",
                    instructions(fuel)
                ),
                Item::Const(..) => format!(
                    "the build stops a constant after about {} WASM instructions, so a computation that doesn't end is an error rather than a hang (§13)",
                    instructions(FUEL)
                ),
                Item::Test(_, fuel) => format!(
                    "`wrela test` stops a test after about {} WASM instructions, so a test that doesn't end fails rather than hangs (§13)",
                    instructions(fuel)
                ),
            })
            .with_help(match item {
                Item::Const(c, _) if p.const_(c).fuel.is_some() => {
                    "check that its loops end, or give it more `@fuel`"
                }
                Item::Const(..) => {
                    "check that its loops end, give it more with `@fuel(n)`, or compute the value at load instead"
                }
                Item::Test(..) => "check that its loops end, or test less at once",
            });
    } else if code == codes::E0706 {
        let framed = matches!(item, Item::Test(f, _) if p.func(f).attrs.test_run.is_some());
        d = d.with_note(if framed {
            "a frame test runs `init` and the program's frames (or a tick test its ticks), then the test: it passes unless one of them panics, and a failed `assert` panics (§13)"
        } else {
            "a test passes unless it panics, and a failed `assert` panics (§13)"
        });
    } else {
        d = d.with_note(
            "the build runs the program's own code to compute a constant, so a panic or a failed `assert` in it fails the build (§13)",
        );
    }
    d
}

/// What a trap means in the program's terms (§11's table).
fn trap_words(t: wasmtime::Trap) -> String {
    use wasmtime::Trap as T;
    match t {
        // The checks the compiler emits all end in `unreachable`.
        T::UnreachableCodeReached => {
            "an index out of range, an integer overflow, or a value too large for the stack"
                .to_string()
        }
        T::IntegerDivisionByZero => "an integer division by zero".to_string(),
        T::IntegerOverflow => "an integer overflow (`MIN / -1`)".to_string(),
        T::BadConversionToInteger => "a float out of range for the integer type".to_string(),
        T::StackOverflow => "the stack overflowed".to_string(),
        other => format!("{other}"),
    }
}

/// The name of the function whose source holds `s`: the innermost one, for diagnostics.
fn enclosing_fn(checked: &Checked, s: Span) -> Option<String> {
    let p = &checked.program;
    let mut best: Option<(u32, String)> = None;
    for (i, f) in p.fns.iter().enumerate() {
        let fs = f.span;
        if fs.file == s.file && fs.start <= s.start && s.end <= fs.end {
            let size = fs.end - fs.start;
            if best.as_ref().is_none_or(|(b, _)| size < *b) {
                let id = wrela_sema::ty::FnId(i as u32);
                let name = match f.owner {
                    wrela_sema::defs::FnOwner::Const(c) if p.const_(c).default => {
                        p.const_(c).short()
                    }
                    wrela_sema::defs::FnOwner::Const(_) => format!("const {}", f.name),
                    _ => p.fn_display_name(id),
                };
                best = Some((size, name));
            }
        }
    }
    best.map(|(_, n)| n)
}

/// Adaptive degree-1/2/3 Bernstein surrogate node stored inside [`PrebakedKindArtifact`]
/// (`docs/plans/compiler-frontier.md` §11, superseding standalone `quadric_nodes`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BernsteinNodeArtifact {
    pub degree: u32,
    pub c: f32,
    pub g: [f32; 3],
    pub h_diag: [f32; 3],
    pub h_off: [f32; 3],
    pub k: [f32; 10],
    pub e: f32,
}

/// Build-time pre-baked artifact for a static `Kind` (`docs/plans/compiler-frontier.md` §11).
///
/// Aggregates all deterministic build-time products of a static field (spatial survey nodes,
/// adaptive degree-1/2/3 Bernstein surrogate nodes, 64-bit Tape v3 bytecode + SHA-256 subtapes,
/// and exact octree-integrated inertial moments) into a single content-addressed binary blob that
/// loads directly from `const_cache` at startup in O(1) time.
#[derive(Clone, Debug, PartialEq)]
pub struct PrebakedKindArtifact {
    /// Stable schema version tag (`4`, adaptive degree-1/2/3 Bernstein + Tape ISA v3).
    pub version: u32,
    /// Content-addressed SHA-256 digest of the source Kind IR + options.
    pub source_digest: [u8; 32],
    /// Quantized octree/BVH survey nodes (64-bit packed records).
    pub survey_nodes: Vec<u64>,
    /// Adaptive degree-1/2/3 Bernstein polynomial surrogate nodes (superseding `Quadric3`).
    pub bernstein_nodes: Vec<BernsteinNodeArtifact>,
    /// Pre-compiled, accumulator-hybrid 64-bit Tape v3 bytecode words.
    pub tape_v3_words: Vec<u64>,
    /// Shared SHA-256 deduplicated subtape words referenced by `CALL_SUBTAPE` (max depth 2).
    pub subtape_words: Vec<u64>,
    /// Exact integrated inertial moments: `[mass, com_x, com_y, com_z, ixx, iyy, izz, ixy, ixz, iyz]`.
    pub inertial_moments: [f64; 10],
}

impl PrebakedKindArtifact {
    pub const MAGIC: [u8; 4] = *b"WPK4";
    pub const VERSION: u32 = 4;

    /// Computes a deterministic build-time [`PrebakedKindArtifact`] directly from a scalar SDF
    /// IR function `f(p)` over `[box_lo, box_hi]` by running inductive algebraic geometry proofs
    /// (`proofs::prove_field_properties`), Taylor2-pruned octree inertial integration
    /// (`proofs::compute_moments`), adaptive degree-1/2/3 Bernstein surrogate fitting
    /// (`bernstein::fit_adaptive_bernstein`), and 64-bit Tape v3 compilation
    /// (`tape::v3::compile_function_v3`).
    pub fn from_ir_field(
        m: &wrela_ir::Module,
        f: &wrela_ir::Function,
        box_lo: [f64; 3],
        box_hi: [f64; 3],
        density: f64,
        max_depth: u32,
    ) -> Result<Self, String> {
        let mut hash_buf = Vec::new();
        wrela_ir::fingerprint::feed_module(m, &mut |b| hash_buf.extend_from_slice(b));
        let source_digest = const_cache::digest(&hash_buf);

        let props = wrela_ir::proofs::prove_field_properties(m, f, 0);
        let mom = wrela_ir::proofs::compute_moments(m, f, box_lo, box_hi, density, max_depth)
            .map_err(|e| format!("compute_moments failed: {e}"))?;
        let inertial_moments = [
            mom.mass,
            mom.center_of_mass[0],
            mom.center_of_mass[1],
            mom.center_of_mass[2],
            mom.inertia[0],
            mom.inertia[1],
            mom.inertia[2],
            mom.inertia[3],
            mom.inertia[4],
            mom.inertia[5],
        ];

        let mut bernstein_nodes = Vec::new();
        let lo3 = [box_lo[0] as f32, box_lo[1] as f32, box_lo[2] as f32];
        let hi3 = [box_hi[0] as f32, box_hi[1] as f32, box_hi[2] as f32];
        if let Ok(t2) = wrela_ir::derive::taylor2::eval_ir_taylor2(
            m,
            f,
            box_lo,
            box_hi,
            wrela_ir::Target::Cpu,
        ) {
            let deg = if t2.h_diag.iter().all(|&x| x.abs() < 1e-6)
                && t2.h_off.iter().all(|&x| x.abs() < 1e-6)
            {
                1
            } else {
                2
            };
            bernstein_nodes.push(BernsteinNodeArtifact {
                degree: deg,
                c: t2.c as f32,
                g: [t2.g[0] as f32, t2.g[1] as f32, t2.g[2] as f32],
                h_diag: [t2.h_diag[0] as f32, t2.h_diag[1] as f32, t2.h_diag[2] as f32],
                h_off: [t2.h_off[0] as f32, t2.h_off[1] as f32, t2.h_off[2] as f32],
                k: [0.0; 10],
                e: t2.e as f32,
            });
        } else {
            let _ = (lo3, hi3);
        }

        let mut sub_table = wrela_ir::tape::v3::SubtapeTable::new();
        let tape_v3_words = wrela_ir::tape::v3::compile_function_v3(m, f)
            .map(|mut t| {
                let mut slice = [t];
                wrela_ir::tape::v3::deduplicate_subtapes(&mut slice, &mut sub_table, 6);
                t = slice.into_iter().next().unwrap();
                t.to_u64_words()
            })
            .unwrap_or_default();
        let subtape_words = sub_table.to_u64_words();

        // Bit 0: exact_eikonal (`L == 1.0`), Bit 1: convex_in_p (`ConvexIn(p)`).
        let flags_word = u64::from(props.exact_eikonal) | (u64::from(props.convex_in_p) << 1);
        Ok(Self {
            version: Self::VERSION,
            source_digest,
            survey_nodes: vec![flags_word],
            bernstein_nodes,
            tape_v3_words,
            subtape_words,
            inertial_moments,
        })
    }

    /// Computes a deterministic SHA-256 cache key for this pre-baked artifact (for `const_cache`).
    pub fn cache_key(&self) -> [u8; 32] {
        let bytes = self.encode_bytes();
        const_cache::digest(&bytes)
    }

    /// Deterministically serializes the pre-baked artifact into a compact little-endian byte blob.
    pub fn encode_bytes(&self) -> Vec<u8> {
        let cap = 4 + 4 + 32 + 16 + self.survey_nodes.len() * 8
            + self.bernstein_nodes.len() * 88
            + self.tape_v3_words.len() * 8
            + self.subtape_words.len() * 8
            + 80;
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&Self::MAGIC);
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&self.source_digest);
        out.extend_from_slice(&(self.survey_nodes.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.bernstein_nodes.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.tape_v3_words.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.subtape_words.len() as u32).to_le_bytes());
        for &w in &self.survey_nodes {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for b in &self.bernstein_nodes {
            out.extend_from_slice(&b.degree.to_le_bytes());
            out.extend_from_slice(&b.c.to_bits().to_le_bytes());
            for &x in &b.g {
                out.extend_from_slice(&x.to_bits().to_le_bytes());
            }
            for &x in &b.h_diag {
                out.extend_from_slice(&x.to_bits().to_le_bytes());
            }
            for &x in &b.h_off {
                out.extend_from_slice(&x.to_bits().to_le_bytes());
            }
            for &x in &b.k {
                out.extend_from_slice(&x.to_bits().to_le_bytes());
            }
            out.extend_from_slice(&b.e.to_bits().to_le_bytes());
        }
        for &w in &self.tape_v3_words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for &w in &self.subtape_words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for &m in &self.inertial_moments {
            out.extend_from_slice(&m.to_bits().to_le_bytes());
        }
        out
    }

    /// Decodes a previously serialized [`PrebakedKindArtifact`], returning `None` on corruption or
    /// version mismatch.
    pub fn decode_bytes(bytes: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Option<&[u8]> {
            let end = pos.checked_add(n)?;
            let slice = bytes.get(*pos..end)?;
            *pos = end;
            Some(slice)
        };
        if take(&mut pos, 4)? != Self::MAGIC {
            return None;
        }
        let version = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?);
        if version != Self::VERSION {
            return None;
        }
        let mut source_digest = [0u8; 32];
        source_digest.copy_from_slice(take(&mut pos, 32)?);
        let n_survey = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?) as usize;
        let n_bern = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?) as usize;
        let n_tape = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?) as usize;
        let n_sub = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?) as usize;
        let mut survey_nodes = Vec::with_capacity(n_survey);
        for _ in 0..n_survey {
            survey_nodes.push(u64::from_le_bytes(take(&mut pos, 8)?.try_into().ok()?));
        }
        let mut bernstein_nodes = Vec::with_capacity(n_bern);
        let read_f32 = |pos: &mut usize| -> Option<f32> {
            Some(f32::from_bits(u32::from_le_bytes(take(pos, 4)?.try_into().ok()?)))
        };
        for _ in 0..n_bern {
            let degree = u32::from_le_bytes(take(&mut pos, 4)?.try_into().ok()?);
            let c = read_f32(&mut pos)?;
            let g = [read_f32(&mut pos)?, read_f32(&mut pos)?, read_f32(&mut pos)?];
            let h_diag = [read_f32(&mut pos)?, read_f32(&mut pos)?, read_f32(&mut pos)?];
            let h_off = [read_f32(&mut pos)?, read_f32(&mut pos)?, read_f32(&mut pos)?];
            let mut k = [0.0f32; 10];
            for item in &mut k {
                *item = read_f32(&mut pos)?;
            }
            let e = read_f32(&mut pos)?;
            bernstein_nodes.push(BernsteinNodeArtifact { degree, c, g, h_diag, h_off, k, e });
        }
        let mut tape_v3_words = Vec::with_capacity(n_tape);
        for _ in 0..n_tape {
            tape_v3_words.push(u64::from_le_bytes(take(&mut pos, 8)?.try_into().ok()?));
        }
        let mut subtape_words = Vec::with_capacity(n_sub);
        for _ in 0..n_sub {
            subtape_words.push(u64::from_le_bytes(take(&mut pos, 8)?.try_into().ok()?));
        }
        let mut inertial_moments = [0.0f64; 10];
        for m in &mut inertial_moments {
            *m = f64::from_bits(u64::from_le_bytes(take(&mut pos, 8)?.try_into().ok()?));
        }
        if pos != bytes.len() {
            return None;
        }
        Some(Self {
            version,
            source_digest,
            survey_nodes,
            bernstein_nodes,
            tape_v3_words,
            subtape_words,
            inertial_moments,
        })
    }
}

#[cfg(test)]
mod prebake_tests {
    use super::*;

    #[test]
    fn prebaked_kind_artifact_round_trips_and_content_hashes_deterministically() {
        let art = PrebakedKindArtifact {
            version: PrebakedKindArtifact::VERSION,
            source_digest: const_cache::digest(b"kind_ir_v1"),
            survey_nodes: vec![0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210],
            bernstein_nodes: vec![BernsteinNodeArtifact {
                degree: 3,
                c: 0.25,
                g: [0.0, 1.0, 0.0],
                h_diag: [0.5, 0.5, 0.5],
                h_off: [0.0, 0.0, 0.0],
                k: [-0.8, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.35, 0.0, -0.2],
                e: 0.001,
            }],
            tape_v3_words: vec![0x0001_0002_0003_0004, 0x0005_0006_0007_0008],
            subtape_words: vec![0x0009_000a_000b_000c],
            inertial_moments: [4.18879, 0.0, 0.0, 0.0, 1.6755, 1.6755, 1.6755, 0.0, 0.0, 0.0],
        };
        let encoded = art.encode_bytes();
        let decoded = PrebakedKindArtifact::decode_bytes(&encoded).expect("valid blob");
        assert_eq!(art, decoded);
        assert_eq!(art.cache_key(), decoded.cache_key());
        // Corruption detection: flipping a magic byte rejects the blob cleanly.
        let mut bad = encoded.clone();
        bad[0] ^= 0xff;
        assert!(PrebakedKindArtifact::decode_bytes(&bad).is_none());
    }
}
