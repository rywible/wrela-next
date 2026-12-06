//! wrela's semantics (language.md §§3–8, 12): modules and names, types, traits and generics,
//! type inference, the memory model (§6), and the GPU rules (§18).

pub mod borrowck;
pub mod builtins;
pub mod check;
pub mod collect;
pub mod defs;
pub mod effects;
pub mod fieldwise;
pub mod flux;
pub(crate) mod fn_cache;
pub mod gpu;
mod graph;
mod lints;
pub mod mir;
pub mod phase;
pub mod program;
pub mod resolve;
pub mod set;
pub mod thir;
pub mod traits;
pub mod ty;

/// Directories at a package's top level that hold outputs, never modules: builds, results a
/// page saves, and the tools' own.
pub const OUTPUT_DIRS: &[&str] = &["build", "results", "node_modules", "target"];

use std::collections::{BTreeMap, HashMap};
use wrela_diag::Diagnostic;

pub use collect::SourceUnit;
pub use fn_cache::OwnedTyTable;
pub use program::Program;

/// Clears the process-local incremental function check cache (used by `wrela daemon` when
/// trimming RAM on idle or memory pressure).
pub fn clear_fn_cache() {
    fn_cache::clear();
}

/// Evicts the least-recently-used entries from the incremental function check cache down to
/// `max_entries`.
pub fn trim_fn_cache(max_entries: usize) {
    fn_cache::trim_to(max_entries);
}

/// Number of entries currently stored in the process-local incremental function check cache.
pub fn fn_cache_len() -> usize {
    fn_cache::len()
}

/// Enables or disables the process-local incremental function check RAM cache for this process.
pub fn set_fn_cache_enabled(enabled: bool) {
    fn_cache::set_enabled(enabled);
}

/// The std library's sources: (module path, text). A compiler that runs from a checkout
/// ([`wrela_diag::checkout`]) reads each from the checkout's `lib/std` when it starts, so an edit
/// to std needs no build of the compiler; any other has the text it was built with
/// ([`STD_EMBEDDED`]), as a module has whose file the checkout doesn't hold.
pub static STD_SOURCES: std::sync::LazyLock<Vec<(&'static str, &'static str)>> =
    std::sync::LazyLock::new(|| {
        let dir = wrela_diag::checkout().map(|root| root.join("lib/std"));
        STD_EMBEDDED
            .iter()
            .map(|&(module, text)| {
                let read = dir
                    .as_ref()
                    .and_then(|dir| std::fs::read_to_string(dir.join(std_file(module))).ok());
                (module, read.map_or(text, |read| &*Box::leak(read.into_boxed_str())))
            })
            .collect()
    });

/// A std module's file under `lib/std`: `std::tool::files` is `tool/files.wrela`.
fn std_file(module: &str) -> String {
    format!("{}.wrela", module.strip_prefix("std::").unwrap_or(module).replace("::", "/"))
}

#[cfg(test)]
#[test]
fn every_std_module_is_read_from_its_file_in_a_checkout() {
    let root = wrela_diag::checkout().expect("the tests run from a checkout's toolchain/target");
    assert_eq!(STD_SOURCES.len(), STD_EMBEDDED.len());
    for (&(module, read), &(_, built_in)) in STD_SOURCES.iter().zip(STD_EMBEDDED) {
        let file = root.join("lib/std").join(std_file(module));
        let on_disk = std::fs::read_to_string(&file)
            .unwrap_or_else(|e| panic!("{module}: no {}: {e}", file.display()));
        assert_eq!(read, on_disk, "{module} is not its file's text");
        // Cargo builds the compiler again when a file it embeds changes, so here they agree.
        assert_eq!(built_in, on_disk, "{module}'s built-in text is stale");
    }
}

/// The std library's sources as this compiler was built with them.
const STD_EMBEDDED: &[(&str, &str)] = &[
    ("std::prelude", include_str!("../../../lib/std/prelude.wrela")),
    ("std::mem", include_str!("../../../lib/std/mem.wrela")),
    ("std::alloc", include_str!("../../../lib/std/alloc.wrela")),
    ("std::collections", include_str!("../../../lib/std/collections.wrela")),
    ("std::string", include_str!("../../../lib/std/string.wrela")),
    ("std::cmp", include_str!("../../../lib/std/cmp.wrela")),
    ("std::fmt", include_str!("../../../lib/std/fmt.wrela")),
    ("std::json", include_str!("../../../lib/std/json.wrela")),
    ("std::arena", include_str!("../../../lib/std/arena.wrela")),
    ("std::units", include_str!("../../../lib/std/units.wrela")),
    ("std::hash", include_str!("../../../lib/std/hash.wrela")),
    ("std::hash::sha256", include_str!("../../../lib/std/hash/sha256.wrela")),
    ("std::zlib", include_str!("../../../lib/std/zlib.wrela")),
    ("std::png", include_str!("../../../lib/std/png.wrela")),
    ("std::serialize", include_str!("../../../lib/std/serialize.wrela")),
    ("std::pack", include_str!("../../../lib/std/pack.wrela")),
    ("std::net", include_str!("../../../lib/std/net.wrela")),
    ("std::store", include_str!("../../../lib/std/store.wrela")),
    ("std::strict", include_str!("../../../lib/std/strict.wrela")),
    ("std::crypto", include_str!("../../../lib/std/crypto.wrela")),
    ("std::http", include_str!("../../../lib/std/http.wrela")),
    ("std::webauthn", include_str!("../../../lib/std/webauthn.wrela")),
    ("std::server", include_str!("../../../lib/std/server.wrela")),
    ("std::par", include_str!("../../../lib/std/par.wrela")),
    ("std::audio", include_str!("../../../lib/std/audio.wrela")),
    ("std::tick", include_str!("../../../lib/std/tick.wrela")),
    ("std::handoff", include_str!("../../../lib/std/handoff.wrela")),
    ("std::io", include_str!("../../../lib/std/io.wrela")),
    ("std::host", include_str!("../../../lib/std/host.wrela")),
    ("std::tool", include_str!("../../../lib/std/tool.wrela")),
    ("std::tool::blob", include_str!("../../../lib/std/tool/blob.wrela")),
    ("std::tool::browser", include_str!("../../../lib/std/tool/browser.wrela")),
    ("std::tool::drive", include_str!("../../../lib/std/tool/drive.wrela")),
    ("std::tool::files", include_str!("../../../lib/std/tool/files.wrela")),
    ("std::tool::http", include_str!("../../../lib/std/tool/http.wrela")),
    ("std::tool::image", include_str!("../../../lib/std/tool/image.wrela")),
    ("std::tool::run", include_str!("../../../lib/std/tool/run.wrela")),
    ("std::tool::serve", include_str!("../../../lib/std/tool/serve.wrela")),
    ("std::tool::testing", include_str!("../../../lib/std/tool/testing.wrela")),
    ("std::tool::time", include_str!("../../../lib/std/tool/time.wrela")),
    ("std::tool::toolchain", include_str!("../../../lib/std/tool/toolchain.wrela")),
    ("std::input", include_str!("../../../lib/std/input.wrela")),
    ("std::semantics", include_str!("../../../lib/std/semantics.wrela")),
    ("std::time", include_str!("../../../lib/std/time.wrela")),
    ("std::lift", include_str!("../../../lib/std/lift.wrela")),
    ("std::reload", include_str!("../../../lib/std/reload.wrela")),
    ("std::job", include_str!("../../../lib/std/job.wrela")),
    ("std::cache", include_str!("../../../lib/std/cache.wrela")),
    ("std::gpu", include_str!("../../../lib/std/gpu.wrela")),
    ("std::gpu::textures", include_str!("../../../lib/std/gpu/textures.wrela")),
    ("std::gpu::passes", include_str!("../../../lib/std/gpu/passes.wrela")),
    ("std::gpu::compute", include_str!("../../../lib/std/gpu/compute.wrela")),
    ("std::derive", include_str!("../../../lib/std/derive.wrela")),
    ("std::field", include_str!("../../../lib/std/field.wrela")),
    ("std::field::enclosures", include_str!("../../../lib/std/field/enclosures.wrela")),
    ("std::field::primitives", include_str!("../../../lib/std/field/primitives.wrela")),
    ("std::field::combinators", include_str!("../../../lib/std/field/combinators.wrela")),
    ("std::field::warps", include_str!("../../../lib/std/field/warps.wrela")),
    ("std::field::materials", include_str!("../../../lib/std/field/materials.wrela")),
    ("std::stage", include_str!("../../../lib/std/stage.wrela")),
    ("std::tape_isa", include_str!("../../../lib/std/tape_isa.wrela")),
    ("std::flux", include_str!("../../../lib/std/flux.wrela")),
    ("std::deck", include_str!("../../../lib/std/deck.wrela")),
    ("std::math", include_str!("../../../lib/std/math.wrela")),
    ("std::quat", include_str!("../../../lib/std/quat.wrela")),
    ("std::transform", include_str!("../../../lib/std/transform.wrela")),
    ("std::abi", include_str!("../../../lib/std/abi.wrela")),
];

#[cfg(test)]
pub(crate) fn test_units(source: &str) -> Vec<SourceUnit> {
    let unit = |file, name: &str, text: &str, package| {
        let parsed = wrela_syntax::parse(wrela_diag::FileId(file), text);
        assert!(!parsed.has_errors(), "{:#?}", parsed.diagnostics);
        SourceUnit {
            path: name.split("::").map(str::to_string).collect(),
            ast: std::sync::Arc::new(parsed.file),
            package,
            syntax_errors: Vec::new(),
            text: std::sync::Arc::from(text),
        }
    };
    let mut units: Vec<SourceUnit> = STD_SOURCES
        .iter()
        .enumerate()
        .map(|(i, &(name, text))| unit(i as u32, name, text, 0))
        .collect();
    units.push(unit(units.len() as u32, "main", source, 1));
    units
}

/// A checked program: its definitions, every function body's MIR, and every constant.
#[derive(Debug)]
pub struct Checked {
    pub program: Program,
    /// Each function body's MIR.
    pub mir: BTreeMap<ty::FnId, mir::Body>,
    pub consts: BTreeMap<ty::ConstId, (ty::TyId, thir::Expr)>,
    /// Each associated constant's value as it's written (§3.4), in its function's generics:
    /// what lowering folds where a `const` argument names it.
    pub assoc_consts: BTreeMap<ty::FnId, thir::Expr>,
    /// The type each function that returns by naming its traits (`-> Creature<Coat>`) returns.
    pub hidden: HashMap<ty::FnId, ty::TyId>,
    /// Each body's own effects, for lowering's checks.
    pub direct: effects::Direct,
}

impl Checked {
    /// `t` through the types functions return by naming their traits ([`traits::reveal`]).
    pub fn reveal(&self, t: ty::TyId) -> ty::TyId {
        traits::reveal(&self.program, &self.hidden, t)
    }
}

/// How an `embed` names its file: the package that embeds it (its index, std's 0 and the
/// program's 1) and its path in that package, as `index:path`.
pub fn embed_key(package: usize, path: &str) -> String {
    format!("{package}:{path}")
}

/// An embed key's package index and path.
pub fn split_embed_key(key: &str) -> Option<(usize, &str)> {
    let (package, path) = key.split_once(':')?;
    Some((package.parse().ok()?, path))
}

/// Every `embed` in the program (§13): its key ([`embed_key`]), and where it's written, from the
/// bodies' MIR and the constants' values. A key may appear more than once.
pub fn embeds(checked: &Checked) -> Vec<(std::sync::Arc<str>, wrela_diag::Span)> {
    let mut out = Vec::new();
    for body in checked.mir.values() {
        for b in body.fns.iter().flat_map(|f| &f.blocks) {
            for s in &b.stmts {
                if let mir::StatementKind::Assign(_, mir::Rvalue::Embed(p))
                | mir::StatementKind::Eval(mir::Rvalue::Embed(p)) = &s.kind
                {
                    out.push((p.clone(), s.span));
                }
            }
        }
    }
    // A literal constant has no MIR, and no blocks.
    fn walk(e: &thir::Expr, out: &mut Vec<(std::sync::Arc<str>, wrela_diag::Span)>) {
        if let thir::ExprKind::Embed(p) = &e.kind {
            out.push((p.clone(), e.span));
        }
        e.for_each_child(&mut |c| {
            if let thir::Child::Expr(x) = c {
                walk(x, out);
            }
        });
    }
    for (_, e) in checked.consts.values() {
        walk(e, &mut out);
    }
    out
}

/// Collects and type-checks a whole program of one package and std (each unit's `package` is
/// 0 for std, 1 for the program's).
pub fn check_program(units: Vec<SourceUnit>, diags: &mut Vec<Diagnostic>) -> Checked {
    check_packages(units, &collect::PackageInfo::std_and_program(), diags)
}

/// Collects and type-checks a whole program, made of `packages` (language.md §3). std's bodies
/// aren't memory-checked: they're the same in every program, and its own tests check them
/// ([`check_packages_and_std`]).
pub fn check_packages(
    units: Vec<SourceUnit>,
    packages: &[collect::PackageInfo],
    diags: &mut Vec<Diagnostic>,
) -> Checked {
    check(units, packages, diags, false, &[])
}

/// [`check_packages`], with the program's root-module constants that `sets` names given its
/// values (`wrela build --set NAME=VALUE`, [`set`]).
pub fn check_packages_set(
    units: Vec<SourceUnit>,
    packages: &[collect::PackageInfo],
    sets: &[(String, String)],
    diags: &mut Vec<Diagnostic>,
) -> Checked {
    check(units, packages, diags, false, sets)
}

/// [`check_packages`], memory-checking std's bodies too: for std's own tests.
pub fn check_packages_and_std(
    units: Vec<SourceUnit>,
    packages: &[collect::PackageInfo],
    diags: &mut Vec<Diagnostic>,
) -> Checked {
    check(units, packages, diags, true, &[])
}

fn check(
    mut units: Vec<SourceUnit>,
    packages: &[collect::PackageInfo],
    diags: &mut Vec<Diagnostic>,
    memory_check_std: bool,
    sets: &[(String, String)],
) -> Checked {
    diags.extend(set::apply(&mut units, packages, sets));
    let mut program = collect::collect(units, packages, diags);
    let consts = {
        let p = &program;
        diags.extend(gpu::check_entries(p));
        diags.extend(check::job::check_jobs(p));
        for t in 0..p.traits.len() {
            diags.extend(fieldwise::check_trait(p, ty::TraitId(t as u32)));
        }
        let consts = check::check_consts(p, diags);
        diags.extend(set::check_types(p, &consts.tys, sets));
        diags.extend(collect::check_test_inputs(p, &consts.tys));
        consts
    };
    // A constant's type is the result of the function the build runs to compute it.
    for (&c, &t) in &consts.tys {
        let f = program.const_(c).eval;
        program.fns[f.index()].ret = t;
    }
    // What each job holds across its `yield`s, a field each of its value's (§16.3): its traits
    // are its locals', so they're known before the code that uses them is checked. (A job's
    // body is checked again below, with its diagnostics.)
    let jobs: Vec<ty::FnId> = (0..program.fns.len() as u32)
        .map(ty::FnId)
        .filter(|&f| program.func(f).attrs.job.is_some())
        .collect();
    for f in jobs {
        if let Some(b) = check::check_fn(&program, &consts.tys, f).body {
            let (m, _) = mir::build::build(&program, &consts.values, f, &b);
            let held = defs::JobHeld::of(&program, f, &m);
            program.job_held.insert(f, held);
        }
    }
    // What the trait solver decided about a job's value before it knew the job's locals.
    if !program.job_held.is_empty() {
        program.builtin_impls.clear();
        program.fieldwise_impls.clear();
    }
    // A type's declared traits, each a job's value's among them.
    diags.extend(check::check_declared_types(&program));
    diags.extend(collect::check_job_fields(&program));
    // From here on the definitions are read-only (`Program: Sync`), so bodies check in parallel.
    let p = &program;
    let memory_check = |f: ty::FnId| {
        memory_check_std || p.package_of(p.func(f).module).kind != defs::PackageKind::Std
    };
    let check::CheckedConsts { tys: const_tys, values: consts, bodies: const_bodies } = consts;
    let mut mir = BTreeMap::new();
    for (c, body) in &const_bodies {
        let f = p.const_(*c).eval;
        let (m, d) = mir::build::build(p, &consts, f, body);
        diags.extend(d);
        if memory_check(f) {
            diags.extend(borrowck::check(p, &m));
        }
        mir.insert(f, m);
    }
    let fn_count = p.fns.len();
    let use_fn_cache = fn_cache::enabled();
    let sig_env =
        use_fn_cache.then(|| fn_cache::sig_env_hash(p, &const_tys, &consts, memory_check_std, sets));
    let threads = std::env::var("WRELA_BUILD_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |k| k.get()))
        .max(1)
        .min((fn_count / 16).max(1));

    struct FnOut {
        diags: Vec<Diagnostic>,
        hidden: Option<ty::TyId>,
        assoc_const: Option<thir::Expr>,
        mir: Option<mir::Body>,
        cache_store: Option<([u8; 32], fn_cache::CachedFnEntry)>,
    }

    let check_one = |i: usize| -> FnOut {
        let f = ty::FnId(i as u32);
        let mc = memory_check(f);
        let cache_key = sig_env.as_ref().and_then(|env| fn_cache::fn_body_key(env, p, f, mc));
        if let Some(ref key) = cache_key
            && let Some(hit) = fn_cache::get(key)
        {
            let (d, hidden_out, mir_out) = fn_cache::restore_entry(p, &hit);
            return FnOut {
                diags: d,
                hidden: hidden_out,
                assoc_const: None,
                mir: mir_out,
                cache_store: None,
            };
        }

        if cache_key.is_some() {
            fn_cache::begin_const_use_recording();
        }
        let check::FnCheck { body, diags: mut d, incomplete } = check::check_fn(p, &const_tys, f);
        let used_consts =
            if cache_key.is_some() { fn_cache::end_const_use_recording() } else { Vec::new() };
        let typed = !wrela_diag::has_blocking_errors(&d);
        let mut hidden_out = None;
        let mut assoc_out = None;
        let mut mir_out = None;
        if let Some(b) = body {
            if let Some(h) = b.hidden_ret {
                hidden_out = Some(h);
            }
            if p.func(f).attrs.assoc_const {
                assoc_out = Some(b.value.clone());
            }
            // The memory checker needs a well-typed, whole body; it would only add noise
            // otherwise. A `@fieldwise` trait's walk has no memory IR of its own: each type that
            // declares the trait has it unrolled, and that's checked (`trait.fieldwise-walk`).
            let walk = matches!(p.func(f).owner, defs::FnOwner::Trait(t) if p.trait_(t).fieldwise)
                && fieldwise::walks_fields(p, f);
            if typed && !incomplete && !walk {
                let (m, md) = mir::build::build(p, &consts, f, &b);
                d.extend(md);
                if mc {
                    d.extend(borrowck::check(p, &m));
                }
                d.extend(lints::lint_fn(p, f, &m));
                mir_out = Some(m);
            }
        }
        let cache_store = if let Some(key) = cache_key
            && !incomplete
            && !wrela_diag::has_errors(&d)
            && assoc_out.is_none()
        {
            fn_cache::capture_entry(p, f, &d, hidden_out, mir_out.as_ref(), used_consts)
                .map(|entry| (key, entry))
        } else {
            None
        };
        FnOut { diags: d, hidden: hidden_out, assoc_const: assoc_out, mir: mir_out, cache_store }
    };

    let mut fn_outs: Vec<Option<FnOut>> = (0..fn_count).map(|_| None).collect();
    if threads <= 1 || fn_count < 32 {
        for (i, slot) in fn_outs.iter_mut().enumerate() {
            *slot = Some(check_one(i));
        }
    } else {
        use std::sync::Mutex;
        use std::sync::atomic::{AtomicUsize, Ordering};
        let next = AtomicUsize::new(0);
        let out_lock = Mutex::new(&mut fn_outs);
        let chunk = 16usize;
        std::thread::scope(|s| {
            let mut workers = Vec::with_capacity(threads);
            for _ in 0..threads {
                let w = std::thread::Builder::new()
                    .name("wrela-sema".into())
                    .stack_size(64 << 20)
                    .spawn_scoped(s, || {
                        let mut local: Vec<(usize, FnOut)> = Vec::new();
                        loop {
                            let start = next.fetch_add(chunk, Ordering::Relaxed);
                            if start >= fn_count {
                                break;
                            }
                            let end = (start + chunk).min(fn_count);
                            for i in start..end {
                                local.push((i, check_one(i)));
                            }
                        }
                        let mut guard = out_lock.lock().unwrap_or_else(|e| e.into_inner());
                        for (i, res) in local {
                            guard[i] = Some(res);
                        }
                    })
                    .expect("spawn sema worker");
                workers.push(w);
            }
            for w in workers {
                w.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            }
        });
    }

    let mut hidden = Vec::new();
    let mut assoc_consts = BTreeMap::new();
    let mut to_cache = Vec::new();
    for (i, slot) in fn_outs.into_iter().enumerate() {
        let f = ty::FnId(i as u32);
        let res = slot.expect("every fn checked");
        diags.extend(res.diags);
        if let Some(h) = res.hidden {
            hidden.push((f, h));
        }
        if let Some(a) = res.assoc_const {
            assoc_consts.insert(f, a);
        }
        if let Some(m) = res.mir {
            mir.insert(f, m);
        }
        if let Some(entry) = res.cache_store {
            to_cache.push(entry);
        }
    }
    fn_cache::put_batch(to_cache);
    diags.extend(check::opaque_cycles(p, &hidden));
    let (effect_diags, direct) = effects::check(p, &mir);
    diags.extend(effect_diags);
    diags.extend(flux::check(p, &direct));
    diags.extend(phase::check(p, &mir));
    for i in 0..p.adts.len() {
        diags.extend(check::check_field_defaults(p, &const_tys, ty::AdtId(i as u32)));
    }
    if !wrela_diag::has_blocking_errors(diags) {
        diags.extend(unused_items(p, &mir));
    }
    let hidden = hidden.into_iter().collect();
    Checked { program, mir, consts, assoc_consts, hidden, direct }
}

/// W0008: a private function or constant that no other code uses (a function that only calls
/// itself counts as unused). Std's items, trait methods, tests, intrinsics, and names that
/// start with `_` aren't reported. Run only on a program with no errors, whose every body has
/// its memory IR, which says what it uses.
fn unused_items(p: &Program, mir: &BTreeMap<ty::FnId, mir::Body>) -> Vec<Diagnostic> {
    let mut fns = std::collections::HashSet::new();
    let mut consts = std::collections::HashSet::new();
    for (&owner, body) in mir {
        // Std's code can't name the program's private items.
        if p.is_std(p.func(owner).module) {
            continue;
        }
        for (s, r) in mir::rvalues(body) {
            if let mir::Rvalue::Const(c) = r {
                consts.insert(*c);
            }
            mir::fn_uses(p, s, r, |u, _| {
                if u.func() != owner {
                    fns.insert(u.func());
                }
            });
        }
    }
    // An entry point's `@standin` is used by it (§18.12).
    fns.extend(p.fns.iter().filter_map(|f| f.attrs.standin.map(|(g, _)| g)));
    let mut out = Vec::new();
    let unused = |name: &str, kind: &str, span| {
        Diagnostic::new(
            wrela_diag::codes::E0806,
            span,
            format!("the {kind} `{name}` is never used"),
        )
        .with_help(format!("remove it, or name it `_{name}` if it's kept on purpose"))
    };
    for (i, f) in p.fns.iter().enumerate() {
        let id = ty::FnId(i as u32);
        let inherent = match f.owner {
            defs::FnOwner::Free => true,
            defs::FnOwner::Impl(im) => p.impl_(im).trait_ref.is_none(),
            defs::FnOwner::Trait(_) | defs::FnOwner::Const(_) => false,
        };
        if !inherent
            || f.public
            || p.is_std(f.module)
            || f.attrs.test.is_some()
            || f.attrs.intrinsic
            || f.lang.is_some()
            || f.derived.is_some()
            || f.name.starts_with('_')
            || fns.contains(&id)
        {
            continue;
        }
        let kind = if f.attrs.entry.is_some() {
            "entry point"
        } else if f.attrs.assoc_const {
            "constant"
        } else {
            "function"
        };
        out.push(unused(&f.name, kind, f.name_span));
    }
    for (i, c) in p.consts.iter().enumerate() {
        let id = ty::ConstId(i as u32);
        if c.public
            || c.default
            || p.is_std(c.module)
            || c.name.starts_with('_')
            || consts.contains(&id)
            || p.const_used(id)
        {
            continue;
        }
        out.push(unused(&c.name, "constant", c.span));
    }
    out
}
