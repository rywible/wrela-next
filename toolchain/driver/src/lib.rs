//! The compiler's driver: loads a package, then checks it (names, types, the memory model, the
//! GPU rules, and the per-instantiation effects found while lowering) or builds it.
//!
//! Each call compiles the package from its files; nothing is cached between calls. Checking the
//! examples takes tens of milliseconds; an LSP (in the backlog, #31) would decide what
//! incremental reuse has to look like.
//!
//! The compiler recurses over syntax trees, so it runs on its own thread with a stack sized for
//! the deepest tree the parser accepts (`wrela_syntax::MAX_NESTING`, `MAX_EXPR_DEPTH`).

pub mod build;
pub use wrela_wasm::DataReport;
pub mod const_cache;
pub mod consts;
pub use consts::ConstRun;
pub mod edit;
pub mod explain;
mod frames;
pub mod lift;
pub mod manifest;
pub mod optimize;
pub mod package;
pub mod pipeline_cache;
pub use pipeline_cache::exe_sha256_hex;
pub mod primer;
pub mod query;
pub mod reach;
pub mod refactor;
pub mod schedule_opt;
pub mod script;
pub mod shipped;
pub mod suite;
mod test_cache;
pub mod workspace;
pub mod wreel_build;

/// std's modules: each one's path and source.
pub use wrela_sema::STD_SOURCES;

use std::path::{Component, Path};
use std::sync::Arc;
use wrela_diag::{Diagnostic, SourceMap, Span, codes, has_errors, sort_and_dedup};
use wrela_sema::SourceUnit;
use wrela_sema::defs::PackageKind;

/// What compiling a package produced.
#[derive(Debug)]
pub struct Output {
    /// Every source file read: std's, then the package's.
    pub sources: SourceMap,
    /// Every diagnostic, sorted. Every diagnostic is an error; the compiler emits zero warnings.
    pub diagnostics: Vec<Diagnostic>,
    /// The build's files by path relative to the output directory, in a fixed order; empty
    /// unless building found no errors.
    pub files: Vec<(String, Vec<u8>)>,
    /// Each GPU pipeline the program records, for the pipeline-count query (§18.9); empty when
    /// checking found errors before lowering.
    pub pipelines: Vec<PipelineSummary>,
    /// The program package's own files (not std's or a dependency's), and where each is: what
    /// `wrela fix` may edit.
    pub program_files: ProgramFiles,
    /// How many constants the build computed, and how many it read from the cache (§13).
    pub consts: consts::ConstStats,
    /// What the client build's constant data holds (`wrela build --report data`), when it was
    /// built.
    pub data: Option<wrela_wasm::DataReport>,
    /// How long each part of the compile took, in order (`wrela build` says them).
    pub times: Times,
    /// The client's frame's schedule (`wrela pipelines --schedule`): each pass it records, in
    /// order, with the pipelines it records (indices into `pipelines`); empty when checking found
    /// errors before lowering or the program has no frame.
    pub schedule: Vec<SchedulePass>,
}

/// A pass of the frame's schedule (`ir::schedule`): its label and the pipelines it records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchedulePass {
    pub label: String,
    /// Whether the label is under a branch the build couldn't settle.
    pub conditional: bool,
    /// Each pipeline the pass records (an index into [`Output::pipelines`]), whether every place
    /// that records it is under a branch the build couldn't settle, and whether any is in a loop.
    pub commands: Vec<(usize, bool, bool)>,
}

/// How long each part of a compile took, in the order they ran: reading and parsing the
/// sources, checking them, the constants and proofs computed at build, lowering, the CPU's
/// module and the shaders. A part that ran more than once (lowering, once a role) is summed.
#[derive(Clone, Debug, Default)]
pub struct Times(pub Vec<(&'static str, std::time::Duration)>);

impl Times {
    /// Adds `d` to part `name`.
    pub fn add(&mut self, name: &'static str, d: std::time::Duration) {
        match self.0.iter_mut().find(|(n, _)| *n == name) {
            Some((_, t)) => *t += d,
            None => self.0.push((name, d)),
        }
    }

    /// `front end 1.2 s, constants and proofs 3.4 s, ...`.
    pub fn line(&self) -> String {
        let parts: Vec<String> =
            self.0.iter().map(|(n, d)| format!("{n} {:.1} s", d.as_secs_f64())).collect();
        parts.join(", ")
    }
}

/// One pipeline: an instantiation of its entry points, and why it exists.
#[derive(Clone, Debug, PartialEq)]
pub struct PipelineSummary {
    /// `compute` or `render`.
    pub kind: &'static str,
    /// Its entry points, each with the type arguments it's instantiated with: `shade::<f32>`.
    pub entries: Vec<String>,
    /// The entry points' names alone, to group instantiations by.
    pub names: Vec<String>,
    /// Where CPU code dispatches or draws it, as `file:line:column in `function``: the code
    /// that made the command (`Type::method`, or a closure in one).
    pub sites: Vec<String>,
    /// For each site, whether it runs only under a runtime condition of its function
    /// (`wrela_sema::mir::control`): its pipeline is in the build however rarely it holds.
    /// Empty unless the compile was [`check_pipelines`].
    pub conditional: Vec<bool>,
    /// A render pipeline's colour attachments' bytes a sample, the most of its targets'
    /// (WebGPU's count, within its 32: §18); `None` for a compute pipeline.
    pub attachment_bytes: Option<u32>,
    /// Each entry point's work (§18.11), as `entries`: `None` when it has no bound. Empty when
    /// the compile didn't count it.
    pub work: Vec<Option<u64>>,
    /// For each entry point whose work has no bound, where its loop with no sure exit is, as
    /// `file:line:column` (empty when it's bounded).
    pub unbounded: Vec<String>,
    /// Its weight (§18.11): its statements with every call written out. 0 when not counted.
    pub weight: u64,
    /// Per-invocation local frame bytes (`kept_bytes`, stack/array spill pressure).
    pub kept: u32,
    /// The pipeline a host runs in its place until it's built (its entry point's `@standin`,
    /// §18.12), by its index among the pipelines.
    pub standin: Option<usize>,
    /// It's another pipeline's stand-in.
    pub stands_in: bool,
    /// For each entry point, as `entries`, the functions it calls with few numbers that vary
    /// between invocations, all else alike (§18.13): what a table over those numbers could
    /// replace, costliest first. Empty when the compile didn't count it.
    pub few: Vec<Vec<FewCall>>,
    /// Per-entry-point 7-rate static cost breakdown (`wrela profile --rates`).
    pub rate_audits: Vec<wrela_ir::rates_opt::RateAudit>,
    /// Potential internal GPU struct bitpack byte savings per record (Phase 8 `bitpack` + `layout_opt`).
    pub layout_bitpack_savings_bytes: u32,
}

/// A function an entry point calls with few numbers that vary between invocations (§18.13).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FewCall {
    pub function: String,
    /// The most numbers that vary at any of its calls.
    pub varying: u32,
    /// How many times an invocation calls it, each loop's passes counted.
    pub calls: u64,
    /// All those calls' work an invocation (`None`: unbounded).
    pub work: Option<u64>,
    /// Its first call, as `file:line:column` (empty if unknown).
    pub at: String,
}

impl PipelineSummary {
    /// Its tier (§18.9): 1 when every site of it is under a runtime condition (a host builds it
    /// once tier 0 is built), else 0. A summary without its sites' conditions is tier 0.
    pub fn tier(&self) -> u8 {
        u8::from(!self.conditional.is_empty() && self.conditional.iter().all(|&c| c))
    }
}

impl Output {
    pub fn has_errors(&self) -> bool {
        has_errors(&self.diagnostics)
    }

    /// Writes the build's files into `dir`, and makes the directories they need. A symbolic
    /// link at `dir` or on any file's path refuses the whole write before anything is written.
    pub fn write_to(&self, dir: &Path) -> std::io::Result<()> {
        self.write_to_diff(dir).map(|_| ())
    }

    /// Writes build files into `dir`, skipping files whose on-disk bytes already match, and
    /// returns the relative paths of files that were created or modified.
    pub fn write_to_diff(&self, dir: &Path) -> std::io::Result<Vec<String>> {
        ensure_no_symlinks(dir, self.files.iter().map(|(path, _)| path.as_str()))?;
        std::fs::create_dir_all(dir)?;
        let mut changed = Vec::new();
        for (path, bytes) in &self.files {
            let p = dir.join(path);
            if let Some(parent) = p.parent() {
                std::fs::create_dir_all(parent)?;
            }
            if std::fs::read(&p).ok().as_deref() == Some(bytes.as_slice()) {
                continue;
            }
            std::fs::write(p, bytes)?;
            changed.push(path.clone());
        }
        Ok(changed)
    }
}

/// Refuses a symbolic link at `root`, or in any component from `root` through `path`.
/// Generated-output callers pass the directory they own as `root`, so creating a child cannot
/// escape through an existing link. This is a preflight; concurrent replacement still needs
/// OS-specific no-follow handles to close its TOCTOU window completely.
pub fn ensure_no_symlink_path(root: &Path, path: &Path) -> std::io::Result<()> {
    let relative = path.strip_prefix(root).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{} is outside {}", path.display(), root.display()),
        )
    })?;
    let mut at = root.to_path_buf();
    reject_symlink(&at)?;
    for component in relative.components() {
        let Component::Normal(name) = component else {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("{} isn't a direct output path", path.display()),
            ));
        };
        at.push(name);
        reject_symlink(&at)?;
    }
    Ok(())
}

/// Refuses a symbolic link at `dir`, or on the path of any of `names` inside it: what a writer
/// of generated files checks before it changes anything there.
pub fn ensure_no_symlinks<'a>(
    dir: &Path,
    names: impl IntoIterator<Item = &'a str>,
) -> std::io::Result<()> {
    ensure_no_symlink_path(dir, dir)?;
    names.into_iter().try_for_each(|name| ensure_no_symlink_path(dir, &dir.join(name)))
}

fn reject_symlink(path: &Path) -> std::io::Result<()> {
    match std::fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(std::io::Error::other(format!(
            "{} is a symbolic link, so it won't be used",
            path.display()
        ))),
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
}

/// The compiler thread's stack, and the formatter's. Generous: it's reserved, not committed, and
/// the deepest trees the parser accepts need far less.
pub const STACK_SIZE: usize = 256 << 20;

/// Checks the package at `root`: every diagnostic, including those lowering finds.
pub fn check(root: &Path) -> Output {
    on_compiler_thread(|| compile(root, Mode::CHECK, wrela_lower::Roots::of, &[]))
}

/// [`check`], with whether each pipeline site runs only under a condition
/// ([`PipelineSummary::conditional`]): what `wrela pipelines` reports (§18.9).
pub fn check_pipelines(root: &Path) -> Output {
    let mode = Mode { conditions: true, ..Mode::CHECK };
    on_compiler_thread(|| compile(root, mode, wrela_lower::Roots::of, &[]))
}

/// [`check_pipelines`], with the program's constants `set` names given its values (`wrela
/// pipelines --set`).
pub fn check_pipelines_set(root: &Path, set: &[(String, String)]) -> Output {
    let mode = Mode { conditions: true, ..Mode::CHECK };
    on_compiler_thread(|| compile_set(root, mode, set))
}

/// A build of the package at `root` ([`build`]; a debug or test build as `kind` says, or with
/// relaxed SIMD) with the program's root-module constants `set` names given its values (`wrela
/// build --set NAME=VALUE`, language.md §13), which its manifest records.
pub fn build_set(
    root: &Path,
    kind: BuildKind,
    relaxed_simd: bool,
    set: &[(String, String)],
) -> Output {
    let mode = Mode { debug: kind.debug, testing: kind.testing, relaxed_simd, ..Mode::RELEASE };
    on_compiler_thread(|| compile_set(root, mode, set))
}

/// How [`build_for`] builds: a debug or test build (`kind`), with constants set, for which
/// machine, and whether its shaders are trusted.
#[derive(Clone, Debug)]
pub struct BuildFor {
    pub kind: BuildKind,
    pub set: Vec<(String, String)>,
    /// The machine its shaders are for (`wrela build --target`): Metal's shading language or
    /// SPIR-V, and that machine's limits. [`wrela_abi::Target::HERE`] unless asked.
    pub target: wrela_abi::Target,
    /// Each pipeline's shader written without the run-time checks wgpu wrote into the shaders it
    /// translated (`wrela_shader::Checks::UNCHECKED`, `wrela build --trusted-shaders`): no index
    /// clamped into range, no loop given a bound the GPU's compiler can see, no integer division
    /// guarded. A program whose GPU code then indexes out of range, loops forever or divides by
    /// zero is undefined on the GPU (it may read anything, hang or crash), where language.md
    /// §11.3 promises it a value. Off unless asked for. A build without it already leaves out
    /// the checks the work count proves unneeded (`wrela_ir::work::Proofs`): on the opening at
    /// 4K, 99% of its loops' bounds, 83% of its divisions' guards and 40% of its index clamps
    /// (3.9% of its frame on an M4, 1.1% on the Linux machine's Radeon; leaving every check out
    /// saved 2.9% and 1.3%, measured apart).
    pub trusted_shaders: bool,
    /// Exact mode (`wrela build --exact`): GPU arithmetic that no GPU compiler contracts
    /// (`wrela_shader::Checks::exact`), so a function's bits don't depend on the code around
    /// it: what two builds are compared in, to show a change leaves a picture to the bit. Not
    /// for shipping or timing (the M4's crowd 4.3% slower). Off unless asked for.
    pub exact: bool,
    /// A counting build (`wrela build --tally`): each pipeline's invocations add up the work
    /// they do and count themselves, which the host prints each frame (`tally frame N <pipeline>
    /// <work> <invocations> <stream>`, the last what its subgroups ran, each stretch once for
    /// its lanes, and each indirect draw's vertices and instances, `drawn frame N
    /// <label> <pipeline> <vertices> <instances>`): what a pass does in a usual frame, for
    /// `tools/cost`. Not for timing or shipping.
    pub tally: bool,
}

impl BuildFor {
    /// A shipped build for `target`: no constants set, its shaders checked, not exact.
    pub fn new(target: wrela_abi::Target) -> BuildFor {
        BuildFor {
            kind: BuildKind::default(),
            set: Vec::new(),
            target,
            trusted_shaders: false,
            exact: false,
            tally: false,
        }
    }
}

/// A build as `how` says ([`build_set`] for another machine, or with trusted shaders).
pub fn build_for(root: &Path, how: &BuildFor) -> Output {
    let mode = Mode {
        debug: how.kind.debug,
        testing: how.kind.testing,
        target: how.target,
        trusted_shaders: how.trusted_shaders,
        exact: how.exact,
        tally: how.tally,
        ..Mode::RELEASE
    };
    on_compiler_thread(|| compile_set(root, mode, &how.set))
}

/// [`compile`] with constants set.
fn compile_set(root: &Path, mode: Mode, set: &[(String, String)]) -> Output {
    let scope = Scope { set: set.to_vec(), ..Scope::default() };
    compile_scoped(root, mode, wrela_lower::Roots::of, &[], &Overlay::new(), &scope)
}

/// Files' texts that stand in for what's on disk, by their canonical paths: for checking a
/// change before it's written (`wrela refactor`).
pub type Overlay = std::collections::HashMap<std::path::PathBuf, String>;

/// [`check`], with `overlay`'s texts in place of those files' on disk.
pub fn check_with(root: &Path, overlay: &Overlay) -> Output {
    on_compiler_thread(|| compile_with(root, Mode::CHECK, wrela_lower::Roots::of, &[], overlay))
}

/// Builds the package at `root`: its diagnostics, and its files when there are no errors.
pub fn build(root: &Path) -> Output {
    on_compiler_thread(|| compile(root, Mode::RELEASE, wrela_lower::Roots::of, &[]))
}

/// Builds the package at `root` directly into an Ed25519-signed `.wreel` bundle (`FluxIR` + `PhaseIR`).
/// Supports both program packages (`main.wrela`) and library packages (`lib/kit`, `game/rules`).
pub fn build_wreel(root: &Path) -> Output {
    let has_main = root.join("main.wrela").is_file();
    let mode = Mode { wreel: true, every_fn: !has_main, ..Mode::RELEASE };
    let roots: fn(&wrela_sema::Checked) -> wrela_lower::Roots =
        if has_main { wrela_lower::Roots::of } else { wreel_build::roots_every_program_fn };
    on_compiler_thread(|| compile(root, mode, roots, &[]))
}

/// [`build`], with a second module beside `game.wasm` whose presentation code uses relaxed SIMD
/// (`game.relaxed.wasm`, `Manifest::wasm_relaxed`): the code deterministic code reaches is the
/// same in both.
pub fn build_relaxed(root: &Path) -> Output {
    on_compiler_thread(|| {
        compile(root, Mode { relaxed_simd: true, ..Mode::RELEASE }, wrela_lower::Roots::of, &[])
    })
}

/// [`build`] in debug mode: the build pays for checks a release build doesn't make, such as a
/// trap where a float operation creates a NaN (language.md §11).
pub fn build_debug(root: &Path) -> Output {
    on_compiler_thread(|| {
        compile(root, Mode { debug: true, ..Mode::RELEASE }, wrela_lower::Roots::of, &[])
    })
}

/// A test build of the package (§9): [`build`], or [`build_debug`] if `debug`, with the
/// program's `@testing` exports, and `std::mem::test_build()` true. What a test harness runs.
pub fn build_for_tests(root: &Path, debug: bool) -> Output {
    let mode = Mode { debug, testing: true, ..Mode::RELEASE };
    on_compiler_thread(|| compile(root, mode, wrela_lower::Roots::of, &[]))
}

/// [`build`], lowering every function of the package that can be lowered on its own, exported
/// or not ([`wrela_lower::Roots::every_fn`]): for tests of code that nothing calls.
pub fn build_every_fn(root: &Path) -> Output {
    on_compiler_thread(|| {
        compile(root, Mode { every_fn: true, ..Mode::RELEASE }, wrela_lower::Roots::every_fn, &[])
    })
}

/// [`build`], with no SIMD in the WASM (language.md §11): for the test that a build with SIMD
/// gives the same results, bit for bit.
pub fn build_without_simd(root: &Path) -> Output {
    on_compiler_thread(|| {
        compile(root, Mode { no_simd: true, ..Mode::RELEASE }, wrela_lower::Roots::of, &[])
    })
}

/// What a lifted or watched build is besides lifted: a debug build ([`build_debug`]), a test
/// build ([`build_for_tests`]), or both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BuildKind {
    pub debug: bool,
    pub testing: bool,
}

/// A lifted build (language.md §23): [`build`], with each `f32` literal of the packages named
/// `lift` (the program's own, or its dependencies', by the names their manifests give) read
/// from a table the program can change while it runs. The build's files include `lift.json`,
/// which says where each literal is and why any float literal of those packages isn't lifted.
/// `kind` makes it a debug build, a test build, or both. An error if a name isn't one of the
/// program's packages.
pub fn build_lifted(
    root: &Path,
    lift: &[String],
    kind: BuildKind,
    set: &[(String, String)],
) -> Result<Output, String> {
    // Never cancelled, [`build_in`]'s only error is its `lift:` one, which the command line
    // names `--lift`.
    let scope = Scope { set: set.to_vec(), ..Scope::default() };
    build_in(root, kind, true, lift, &scope).map_err(|e| format!("--{e}"))
}

/// What a compile reaches beyond its package, and what stops it: where it may read, where it
/// caches its constants, which dependencies it reads from elsewhere, and a flag that cancels
/// it. The `wrela` commands use [`Scope::default`]: anywhere, the package's own cache, nothing
/// overridden, never cancelled. The tool host's `toolchain` service (language.md §15.5) gives a
/// tool's: its read roots, a cache the host owns, and its request's cancellation.
#[derive(Clone, Debug, Default)]
pub struct Scope {
    pub reach: reach::Reach,
    /// The constants' cache directories ([`const_cache`]), in the order read; `None`: the
    /// package's `build/consts` and the shared one ([`const_cache::dirs_of`]).
    pub cache: Option<Vec<std::path::PathBuf>>,
    /// Dependencies read from these directories, by name, wherever a manifest declares them:
    /// a tool builds a program around another package this way.
    pub overrides: Vec<(String, std::path::PathBuf)>,
    /// Set to stop the compile: it stops at its next phase (loading, checking, constants,
    /// lowering a role, emitting) with [`CANCELLED`].
    pub cancel: Option<Arc<std::sync::atomic::AtomicBool>>,
    /// The program's root-module constants given other values, by name (`wrela build --set
    /// NAME=VALUE`, language.md §13): the manifest records them.
    pub set: Vec<(String, String)>,
}

/// What a cancelled compile gives ([`Scope::cancel`]).
pub const CANCELLED: &str = "the compile was cancelled";

impl Scope {
    /// [`CANCELLED`], if the compile is to stop.
    fn stop(&self) -> Result<(), String> {
        match &self.cancel {
            Some(c) if c.load(std::sync::atomic::Ordering::Acquire) => Err(CANCELLED.into()),
            _ => Ok(()),
        }
    }

    /// The constants' cache for the package at `root`.
    fn cache_of(&self, root: &Path) -> Vec<std::path::PathBuf> {
        self.cache.clone().unwrap_or_else(|| const_cache::dirs_of(root))
    }
}

/// A build of the package at `root` within `scope`: [`build`], or a debug or test build (`kind`),
/// with no SIMD unless `simd`, lifting the packages `lift` names ([`build_lifted`]). An error if
/// a lifted name isn't one of the program's packages, or if `scope` cancels it.
pub fn build_in(
    root: &Path,
    kind: BuildKind,
    simd: bool,
    lift: &[String],
    scope: &Scope,
) -> Result<Output, String> {
    on_compiler_thread(|| {
        scope.stop()?;
        let loaded = load_scoped(root, &Overlay::new(), scope);
        if let Some(l) = &loaded.2 {
            let names: Vec<&str> = l.packages.iter().skip(1).map(|p| p.name.as_str()).collect();
            if let Some(bad) = lift.iter().map(|n| lift_package(n)).find(|n| !names.contains(n)) {
                return Err(format!(
                    "lift: the program has no package named `{bad}` (it has {})",
                    names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
                ));
            }
        }
        let mode =
            Mode { debug: kind.debug, testing: kind.testing, no_simd: !simd, ..Mode::RELEASE };
        compile_loaded_in(root, mode, wrela_lower::Roots::of, lift, loaded, scope)
    })
}

/// [`check`] within `scope`: an error only if `scope` cancels it.
pub fn check_in(root: &Path, scope: &Scope) -> Result<Output, String> {
    on_compiler_thread(|| {
        scope.stop()?;
        let loaded = load_scoped(root, &Overlay::new(), scope);
        compile_loaded_in(root, Mode::CHECK, wrela_lower::Roots::of, &[], loaded, scope)
    })
}

/// [`test`] within `scope`: an error only if `scope` cancels it. A tool test (§13.2) isn't run
/// here, since it needs processes of its own that `wrela test` supervises: each fails, saying so.
pub fn test_in(root: &Path, filter: Option<&str>, scope: &Scope) -> Result<TestOutput, String> {
    on_compiler_thread(|| {
        let ran = run_tests_in(
            root,
            filter,
            PackageKind::Program,
            consts::TEST_FUEL,
            false,
            false,
            false,
            scope,
        );
        match ran {
            Ok(out) => Ok(out),
            Err(Stopped::Cancelled) => Err(CANCELLED.into()),
            Err(Stopped::Matched(_)) => unreachable!("only an exact filter counts its matches"),
        }
    })
}

/// Why a test run stopped before it ran its tests: an exact filter matched this many, or the
/// scope cancelled it.
#[derive(Debug)]
enum Stopped {
    Matched(usize),
    Cancelled,
}

/// The package a `--lift` entry names: `name`, or `name/file.wrela` (one file of it).
fn lift_package(entry: &str) -> &str {
    entry.split_once('/').map_or(entry, |(p, _)| p)
}

/// Whether the `--lift` entries `lift` lift the file at `path` of package `pkg` (in `dir`): the
/// package is named whole, or the file is, by its path in the package.
fn lifts_file(lift: &[String], pkg: &str, dir: &Path, path: &Path) -> bool {
    lift.iter().any(|e| match e.split_once('/') {
        None => e == pkg,
        Some((p, file)) => {
            p == pkg
                && path
                    .canonicalize()
                    .is_ok_and(|c| c.strip_prefix(dir).is_ok_and(|r| r == Path::new(file)))
        }
    })
}

/// What the program at `root` is loaded from: its packages and the workspaces it consulted.
#[derive(Clone, Debug, PartialEq)]
pub struct Inputs {
    /// The program's package first and then its dependencies: each one's name (its manifest's)
    /// and its directory.
    pub packages: Vec<(String, std::path::PathBuf)>,
    /// The manifest of each workspace read to find the packages: a change to one can change
    /// which packages are loaded.
    pub workspaces: Vec<std::path::PathBuf>,
}

/// What the program at `root` is loaded from. An error if it doesn't load.
pub fn inputs(root: &Path) -> Result<Inputs, String> {
    on_compiler_thread(|| {
        let (sources, diagnostics, loaded) = load(root);
        let Some(l) = loaded else {
            return Err(wrela_diag::render::render_all(&sources, &diagnostics));
        };
        let packages =
            l.packages.iter().zip(l.dirs).skip(1).map(|(p, d)| (p.name.clone(), d)).collect();
        Ok(Inputs { packages, workspaces: l.workspaces })
    })
}

/// Writes `bytes` to `path` atomically: through a hidden temporary file beside it, renamed over
/// it, so a reader sees the old file or the whole new one. A file that was there keeps its
/// permissions. A `path` that's a symbolic link stays one: the file it links to is replaced
/// (an error if there's none). The write goes through a handle of the replaced file's directory.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let linked;
    let path = if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
        linked = std::fs::canonicalize(path)?;
        linked.as_path()
    } else {
        path
    };
    let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{} isn't a file's path", path.display()),
        ));
    };
    let parent = if parent.as_os_str().is_empty() { Path::new(".") } else { parent };
    let dir = cap_std::fs::Dir::open_ambient_dir(parent, cap_std::ambient_authority())?;
    write_atomic_in(&dir, Path::new(name), bytes)
}

/// [`write_atomic`] of `path` in `dir`, through its handle: the temporary file is a new one
/// (created, never opened), and the rename stays within `dir`.
pub(crate) fn write_atomic_in(
    dir: &cap_std::fs::Dir,
    path: &Path,
    bytes: &[u8],
) -> std::io::Result<()> {
    // A temporary file of this write's own: several threads may write one file at once.
    static WRITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = WRITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = path.with_file_name(format!(".{name}.tmp-{}-{n}", std::process::id()));
    let was = dir.metadata(path).ok().map(|m| m.permissions());
    let result = (|| {
        let mut options = cap_std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        let mut file = dir.open_with(&tmp, &options)?;
        std::io::Write::write_all(&mut file, bytes)?;
        if let Some(perms) = was {
            file.set_permissions(perms)?;
        }
        drop(file);
        dir.rename(&tmp, dir, path)
    })();
    if result.is_err() {
        let _ = dir.remove_file(&tmp);
    }
    result
}

/// A new, empty directory of this process's own in the system's temporary directory, named
/// `<prefix>-<pid>-<n>`, removed when dropped: for a test run's or an optimizer's files.
pub(crate) struct Scratch(pub std::path::PathBuf);

impl Scratch {
    pub(crate) fn new(prefix: &str) -> Result<Scratch, String> {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| format!("can't make {}: {e}", dir.display()))?;
        Ok(Scratch(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `v` as the JSON files and answers the tools write: pretty, with a newline at the end.
pub(crate) fn pretty(v: &serde_json::Value) -> String {
    let mut s = serde_json::to_string_pretty(v).expect("JSON values serialize");
    s.push('\n');
    s
}

/// Loads and checks the package at `root`, and runs `f` on what checking found, with the
/// sources: for queries over a program. The rendered errors if it
/// doesn't load or check.
pub fn with_checked<T: Send>(
    root: &Path,
    f: impl FnOnce(&wrela_sema::Checked, &SourceMap) -> T + Send,
) -> Result<T, String> {
    with_checked_in(root, &Overlay::new(), f)
}

/// What checking a program with errors still knows, for the tools that answer what they can
/// (`wrela query`, `wrela context`): the checked program, its sources, its errors (none when it
/// checks), and, if asked for and the program has no errors, what lowering every function of
/// the package that can be lowered on its own instantiates.
pub struct Partial<'a> {
    pub checked: &'a wrela_sema::Checked,
    pub sources: &'a SourceMap,
    pub errors: Vec<&'a Diagnostic>,
    pub lowered: Option<&'a wrela_lower::Lowered>,
}

impl Partial<'_> {
    /// The errors, rendered as `wrela check` shows them; `None` if there are none.
    pub fn rendered(&self) -> Option<String> {
        let errors: Vec<Diagnostic> = self.errors.iter().map(|d| (*d).clone()).collect();
        (!errors.is_empty()).then(|| wrela_diag::render::render_all(self.sources, &errors))
    }
}

/// Loads and checks the package at `root`, and runs `f` on what checking found, errors or not.
/// A function whose body has an error has no memory IR (`Checked::mir`), so what it calls,
/// borrows and does isn't known; the rest of the program is. With `lower`, a program with no
/// errors is lowered too (`wrela query`'s instantiations): lowering's own errors (a library
/// package has no `frame`) don't stop it. The rendered errors if the package doesn't load.
pub fn with_partial<T: Send>(
    root: &Path,
    lower: bool,
    f: impl FnOnce(Partial<'_>) -> T + Send,
) -> Result<T, String> {
    with_partial_in(root, lower, &Scope::default(), f)
}

/// [`with_partial`] within `scope`: it reads only what `scope` reaches, and stops if `scope`
/// cancels it.
pub fn with_partial_in<T: Send>(
    root: &Path,
    lower: bool,
    scope: &Scope,
    f: impl FnOnce(Partial<'_>) -> T + Send,
) -> Result<T, String> {
    on_compiler_thread(|| {
        scope.stop()?;
        let (sources, mut diagnostics, loaded) = load_scoped(root, &Overlay::new(), scope);
        let Some(Loaded { units, packages, dirs, .. }) = loaded else {
            return Err(wrela_diag::render::render_all(&sources, &diagnostics));
        };
        scope.stop()?;
        let checked = wrela_sema::check_packages(units, &packages, &mut diagnostics);
        scope.stop()?;
        let mut lowered = None;
        if lower && !wrela_diag::has_blocking_errors(&diagnostics) {
            let mut data = wrela_lower::BuildData::default();
            let cache = scope.cache_of(root);
            prepare(&checked, &sources, &dirs, &mut data, &mut diagnostics, &cache, scope);
            scope.stop()?;
            if !wrela_diag::has_blocking_errors(&diagnostics) {
                let roots = wrela_lower::Roots::every_fn(&checked);
                lowered = Some(wrela_lower::lower(&checked, &roots, &data, false).0);
            }
        }
        let errors = diagnostics.iter().filter(|d| d.is_error()).collect();
        Ok(f(Partial { checked: &checked, sources: &sources, errors, lowered: lowered.as_ref() }))
    })
}

/// [`with_checked`], with `overlay`'s texts in place of those files' on disk.
pub fn with_checked_in<T: Send>(
    root: &Path,
    overlay: &Overlay,
    f: impl FnOnce(&wrela_sema::Checked, &SourceMap) -> T + Send,
) -> Result<T, String> {
    on_compiler_thread(|| {
        let (sources, mut diagnostics, loaded) = load_with(root, overlay);
        let Some(Loaded { units, packages, .. }) = loaded else {
            return Err(wrela_diag::render::render_all(&sources, &diagnostics));
        };
        let checked = wrela_sema::check_packages(units, &packages, &mut diagnostics);
        if has_errors(&diagnostics) {
            return Err(wrela_diag::render::render_all(&sources, &diagnostics));
        }
        Ok(f(&checked, &sources))
    })
}

/// The built-in functions (language.md §4): each one's name, how many arguments it takes, and
/// whether it's called as a method only (`x.len()`), for `wrela doc`.
pub fn builtins() -> Vec<(&'static str, usize, bool)> {
    wrela_sema::builtins::BuiltinFn::ALL
        .iter()
        .map(|b| (b.name(), b.arity(), wrela_sema::builtins::BuiltinFn::lookup(b.name()).is_none()))
        .collect()
}

/// The built-in functions a value of type `ty` takes as a method (`x.sqrt()`), by sema's own
/// rules: each one's name and how many arguments it takes, the others of the receiver's type.
/// `ty` is `f32`, `u32`, `vec3`, `vec3u` or `[f32]`; any other gives none.
pub fn builtin_methods(ty: &str) -> Vec<(&'static str, usize)> {
    use wrela_sema::builtins::BuiltinFn;
    use wrela_sema::ty::{TyKind, VecElem};
    let p = wrela_sema::Program::default();
    let t = match ty {
        "f32" => p.types.f32,
        "u32" => p.types.u32,
        "vec3" => p.types.vec3,
        "vec3u" => p.types.intern(TyKind::Vec(VecElem::U32, 3)),
        "[f32]" => p.types.intern(TyKind::Slice(p.types.f32)),
        _ => return Vec::new(),
    };
    BuiltinFn::ALL
        .iter()
        .filter(|b| b.is_method() && b.arity() >= 1 && b.result(&p, &vec![t; b.arity()]).is_ok())
        .map(|b| (b.name(), b.arity()))
        .collect()
}

/// Every built-in type's name (language.md §4), as sema looks them up, for `wrela doc`.
pub fn builtin_type_names() -> Vec<String> {
    wrela_sema::builtins::BuiltinTy::names().collect()
}

/// What running a package's tests found (`wrela test`, §13).
#[derive(Debug)]
pub struct TestOutput {
    pub sources: SourceMap,
    /// Errors that kept the tests from running (checking, computing constants, lowering).
    pub diagnostics: Vec<Diagnostic>,
    /// Each test of the program package that the filter chose, in the order written: its name,
    /// where it is (`file:line:column`), and why it failed, if it did.
    pub results: Vec<TestResult>,
    /// How many tests the filter left out.
    pub filtered_out: usize,
}

#[derive(Debug)]
pub struct TestResult {
    pub name: String,
    pub at: String,
    pub failure: Option<Diagnostic>,
    /// What it printed (each line shown as it was made) and the phases it timed (§8's `trace`).
    pub traced: wrela_host::Traced,
}

impl TestOutput {
    pub fn passed(&self) -> bool {
        !has_errors(&self.diagnostics) && self.results.iter().all(|r| r.failure.is_none())
    }
}

/// Runs the package's `@test` functions as the build runs constants (§13): checked as a debug
/// build, its constants computed, then each test whose name contains `filter` called, with
/// nothing of them in a build.
pub fn test(root: &Path, filter: Option<&str>) -> TestOutput {
    test_with_fuel(root, filter, consts::TEST_FUEL)
}

/// [`test`], each test stopped after `fuel` (wasmtime's, about a WASM instruction each) rather
/// than [`consts::TEST_FUEL`]: for the compiler's own tests of tests that never end.
pub fn test_with_fuel(root: &Path, filter: Option<&str>, fuel: u64) -> TestOutput {
    on_compiler_thread(|| {
        run_tests(root, filter, PackageKind::Program, fuel, false, false).unwrap()
    })
}

/// [`test`], writing each GPU frame test's golden (`golden: "frame.png"`, §13) from this
/// machine's screen before comparing with it: `wrela test --bless`.
pub fn test_blessing(root: &Path, filter: Option<&str>) -> TestOutput {
    on_compiler_thread(|| {
        run_tests(root, filter, PackageKind::Program, consts::TEST_FUEL, true, false).unwrap()
    })
}

/// [`test`] for std's own tests, with the package at `root` as the program: how std's
/// tests run (the suite's `std_tests_pass`), since only a program package's tests run.
pub fn test_std(root: &Path, filter: Option<&str>) -> TestOutput {
    on_compiler_thread(|| {
        run_tests(root, filter, PackageKind::Std, consts::TEST_FUEL, false, false).unwrap()
    })
}

/// Runs exactly one named test. Rejects zero or ambiguous matches before any tests execute.
/// `standard_library` selects std's tests with `root` as an otherwise empty program.
pub fn test_exact(root: &Path, name: &str, standard_library: bool) -> Result<TestOutput, usize> {
    let kind = if standard_library { PackageKind::Std } else { PackageKind::Program };
    on_compiler_thread(|| run_tests(root, Some(name), kind, consts::TEST_FUEL, false, true))
}

pub fn test_uncached(root: &Path, filter: Option<&str>) -> TestOutput {
    test_with_options(root, filter, false, false, false, true).unwrap()
}

/// Runs tests with full control over standard-library mode, golden blessing, exact-match
/// selection, and bypassing the disk test cache (`no_cache`).
pub fn test_with_options(
    root: &Path,
    filter: Option<&str>,
    standard_library: bool,
    bless: bool,
    exact: bool,
    no_cache: bool,
) -> Result<TestOutput, usize> {
    let kind = if standard_library { PackageKind::Std } else { PackageKind::Program };
    on_compiler_thread(|| {
        run_tests_in(
            root,
            filter,
            kind,
            consts::TEST_FUEL,
            bless,
            exact,
            no_cache,
            &Scope::default(),
        )
        .map_err(|s| match s {
            Stopped::Matched(n) => n,
            Stopped::Cancelled => unreachable!("an unscoped run isn't cancelled"),
        })
    })
}

fn run_tests(
    root: &Path,
    filter: Option<&str>,
    kind: PackageKind,
    fuel: u64,
    bless: bool,
    exact: bool,
) -> Result<TestOutput, usize> {
    run_tests_in(root, filter, kind, fuel, bless, exact, false, &Scope::default()).map_err(|s| {
        match s {
            Stopped::Matched(n) => n,
            Stopped::Cancelled => unreachable!("an unscoped run isn't cancelled"),
        }
    })
}

fn run_tests_in(
    root: &Path,
    filter: Option<&str>,
    kind: PackageKind,
    fuel: u64,
    bless: bool,
    exact: bool,
    no_cache: bool,
    scope: &Scope,
) -> Result<TestOutput, Stopped> {
    let stop = || scope.stop().map_err(|_| Stopped::Cancelled);
    stop()?;
    let (sources, mut diagnostics, loaded) = load_scoped(root, &Overlay::new(), scope);
    let Some(Loaded { units, packages, dirs, .. }) = loaded else {
        finish_diagnostics(&mut diagnostics);
        return Ok(TestOutput { sources, diagnostics, results: Vec::new(), filtered_out: 0 });
    };
    // std's own tests memory-check its bodies, which other programs leave out.
    let checked = if kind == PackageKind::Std {
        wrela_sema::check_packages_and_std(units, &packages, &mut diagnostics)
    } else {
        wrela_sema::check_packages(units, &packages, &mut diagnostics)
    };
    // A debug build's checks, as `wrela build --debug` makes them (§11).
    let mut data = wrela_lower::BuildData { debug: true, testing: true, ..Default::default() };
    let mut filtered_out = 0;
    stop()?;
    let cache = scope.cache_of(root);
    prepare(&checked, &sources, &dirs, &mut data, &mut diagnostics, &cache, scope);
    stop()?;
    let mut results = Vec::new();
    if !has_errors(&diagnostics) {
        // The package's tests, in the order written.
        let p = &checked.program;
        let mut tests: Vec<wrela_sema::ty::FnId> = (0..p.fns.len() as u32)
            .map(wrela_sema::ty::FnId)
            .filter(|&f| {
                let def = p.func(f);
                def.attrs.test.is_some() && p.package_of(def.module).kind == kind
            })
            .collect();
        tests.sort_by_key(|&f| (p.func(f).span.file, p.func(f).span.start));
        let all = tests.len();
        tests.retain(|&f| {
            filter.is_none_or(
                |w| {
                    if exact { p.func(f).name == w } else { p.func(f).name.contains(w) }
                },
            )
        });
        if exact && tests.len() != 1 {
            return Err(Stopped::Matched(tests.len()));
        }
        filtered_out = all - tests.len();
        // Tests of code run as constants are computed; frame tests run the program first, and
        // tool tests run on the tool host, each in a process of its own.
        let (tools, rest): (Vec<_>, Vec<_>) =
            tests.iter().partition(|&&f| p.func(f).attrs.test_tool.is_some());
        let (framed, plain): (Vec<_>, Vec<_>) =
            rest.iter().partition(|&&f| p.func(f).attrs.test_run.is_some());
        let mut ran = Vec::new();
        if !plain.is_empty() {
            let tcache = if bless || no_cache {
                None
            } else {
                test_cache::DiskTestCache::open(&sources, &data)
            };
            let mut misses = Vec::new();
            let mut miss_keys = std::collections::HashMap::new();
            if let Some(ref tc) = tcache {
                let idx = test_cache::ProgramDigestIndex::build(&checked, &sources, &data);
                let env = tc.env_digest(&checked, &sources, &data);
                for &f in &plain {
                    let tfuel = p.func(f).attrs.fuel.map_or(fuel, |(v, _)| v);
                    let key = tc.key_indexed(&idx, &env, &checked, f, tfuel);
                    if let Some(traced) = tc.get(&key) {
                        ran.push((f, None, traced));
                    } else {
                        misses.push(f);
                        miss_keys.insert(f, key);
                    }
                }
            } else {
                misses = plain.clone();
            }
            if !misses.is_empty() {
                let (r, d) = consts::run_tests(&checked, &sources, &data, &misses, fuel);
                if let Some(ref tc) = tcache {
                    for (f, failure, traced) in &r {
                        if failure.is_none()
                            && let Some(key) = miss_keys.get(f)
                        {
                            tc.put(key, traced);
                        }
                    }
                }
                ran.extend(r);
                diagnostics.extend(d);
            }
        }
        stop()?;
        if !framed.is_empty() && !has_errors(&diagnostics) {
            let (r, d) =
                frames::run(&checked, &sources, &data, &framed, root, fuel, bless, &scope.reach);
            ran.extend(r);
            diagnostics.extend(d);
        }
        stop()?;
        if !tools.is_empty() && !has_errors(&diagnostics) && scope.reach.is_confined() {
            for &f in &tools {
                let why = Diagnostic::new(
                    codes::E0706,
                    p.func(f).name_span,
                    format!(
                        "the tool test `{}` didn't run: a tool test runs under `wrela test`, which supervises its processes, not in a tool's toolchain service",
                        p.func(f).name
                    ),
                );
                ran.push((f, Some(why), wrela_host::Traced::default()));
            }
        } else if !tools.is_empty() && !has_errors(&diagnostics) {
            for &f in &tools {
                let why = Diagnostic::new(
                    codes::E0600,
                    p.func(f).name_span,
                    format!("`@test(tool)` `{}` is removed in Pure Wrela", p.func(f).name),
                );
                ran.push((f, Some(why), wrela_host::Traced::default()));
            }
        }
        // In the order written. Function ids retain the collection order when spans tie,
        // as the stable sort of `tests` above does.
        ran.sort_by_key(|&(f, _, _)| {
            let span = p.func(f).span;
            (span.file, span.start, f)
        });
        for (f, failure, traced) in ran {
            let def = p.func(f);
            let at = sources.file(def.name_span.file).location(def.name_span.start);
            results.push(TestResult { name: def.name.clone(), at, failure, traced });
        }
    }
    sort_and_dedup(&mut diagnostics);
    finish_diagnostics(&mut diagnostics);
    Ok(TestOutput { sources, diagnostics, results, filtered_out })
}

/// What a compile makes: diagnostics only, or a build (`emit`), of these kinds (as
/// [`wrela_lower::BuildData`] says them).
#[derive(Clone, Copy)]
struct Mode {
    emit: bool,
    debug: bool,
    /// WASM with no SIMD.
    no_simd: bool,
    /// A test build (§9), with the program's `@testing` exports.
    testing: bool,
    /// Each pipeline site's [`PipelineSummary::conditional`] worked out.
    conditions: bool,
    /// A second module, with relaxed SIMD outside deterministic code ([`build_relaxed`]).
    relaxed_simd: bool,
    /// Shaders written without their run-time checks ([`BuildFor::trusted_shaders`]).
    trusted_shaders: bool,
    /// Exact mode ([`BuildFor::exact`]).
    exact: bool,
    /// A counting build ([`BuildFor::tally`]).
    tally: bool,
    /// Every function in the package is lowered as a root ([`build_every_fn`]), so private
    /// functions/constants are compiled directly rather than treated as unused (`E0806`).
    every_fn: bool,
    /// Emit an Ed25519-signed `.wreel` bundle (`FluxIR` + `PhaseIR`) instead of legacy `game.wasm`.
    wreel: bool,
    /// The machine the shaders are for ([`BuildFor::target`]).
    target: wrela_abi::Target,
}

impl Mode {
    const CHECK: Mode = Mode {
        emit: false,
        debug: false,
        no_simd: false,
        testing: false,
        conditions: false,
        relaxed_simd: false,
        trusted_shaders: false,
        exact: false,
        tally: false,
        every_fn: false,
        wreel: false,
        target: wrela_abi::Target::HERE,
    };
    const RELEASE: Mode = Mode { emit: true, ..Mode::CHECK };
}

/// Runs `f` on a thread with the compiler's stack ([`STACK_SIZE`]), and gives back what it
/// returns; a panic in it goes on in the caller. For anything that parses or walks syntax trees.
pub fn on_compiler_thread<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let worker = std::thread::Builder::new()
            .name("wrela".into())
            .stack_size(STACK_SIZE)
            .spawn_scoped(s, f)
            .expect("can't start the compiler's thread");
        worker.join().unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

fn compile(
    root: &Path,
    mode: Mode,
    roots: fn(&wrela_sema::Checked) -> wrela_lower::Roots,
    lift: &[String],
) -> Output {
    compile_with(root, mode, roots, lift, &Overlay::new())
}

fn compile_with(
    root: &Path,
    mode: Mode,
    roots: fn(&wrela_sema::Checked) -> wrela_lower::Roots,
    lift: &[String],
    overlay: &Overlay,
) -> Output {
    compile_scoped(root, mode, roots, lift, overlay, &Scope::default())
}

/// [`compile_with`] within `scope`, which never cancels it (its sets, say).
fn compile_scoped(
    root: &Path,
    mode: Mode,
    roots: fn(&wrela_sema::Checked) -> wrela_lower::Roots,
    lift: &[String],
    overlay: &Overlay,
    scope: &Scope,
) -> Output {
    let began = std::time::Instant::now();
    let loaded = load_with(root, overlay);
    let read = began.elapsed();
    let mut out = compile_loaded_in(root, mode, roots, lift, loaded, scope)
        .expect("a compile with no cancel isn't cancelled");
    out.times.0.insert(0, ("reading", read));
    out
}

/// A compile of the program [`load_scoped`] read, within `scope`, which may cancel it between
/// its phases.
fn compile_loaded_in(
    root: &Path,
    mode: Mode,
    roots: fn(&wrela_sema::Checked) -> wrela_lower::Roots,
    lift: &[String],
    (sources, mut diagnostics, loaded): (SourceMap, Vec<Diagnostic>, Option<Loaded>),
    scope: &Scope,
) -> Result<Output, String> {
    scope.stop()?;
    let Some(Loaded { units, mut packages, dirs, files: all_files, .. }) = loaded else {
        finish_diagnostics(&mut diagnostics);
        return Ok(Output {
            sources,
            diagnostics,
            files: Vec::new(),
            pipelines: Vec::new(),
            program_files: Vec::new(),
            consts: consts::ConstStats::default(),
            data: None,
            times: Times::default(),
            schedule: Vec::new(),
        });
    };
    // The program package's own files: package 1's (std is 0).
    let program_files: ProgramFiles = all_files
        .iter()
        .filter(|(_, pkg, _)| *pkg == 1)
        .map(|(f, _, path)| (*f, path.clone()))
        .collect();
    for p in packages.iter_mut().skip(1) {
        p.lifted = lift.iter().any(|e| lift_package(e) == p.name);
    }
    // The lifted files (each of a package named whole, or one named alone), each with its path
    // from the program's package.
    let lifted_files: Vec<(wrela_diag::FileId, String)> = all_files
        .iter()
        .filter(|(_, pkg, path)| {
            *pkg > 0 && lifts_file(lift, &packages[*pkg].name, &dirs[*pkg], path)
        })
        .map(|(f, _, path)| (*f, lift::relative(path, root)))
        .collect();
    let mut times = Times::default();
    let mut began = std::time::Instant::now();
    let mut lap = || std::mem::replace(&mut began, std::time::Instant::now()).elapsed();
    let checked = wrela_sema::check_packages_set(units, &packages, &scope.set, &mut diagnostics);
    times.add("checking", lap());
    scope.stop()?;
    let mut files = Vec::new();
    let mut pipelines = Vec::new();
    let mut schedule = Vec::new();
    let mut data_report = None;
    let mut data = wrela_lower::BuildData {
        debug: mode.debug,
        no_simd: mode.no_simd,
        testing: mode.testing,
        relaxed_simd: mode.relaxed_simd,
        few: mode.conditions && !mode.emit,
        target: mode.target,
        exact: mode.exact,
        tally: mode.tally,
        ..Default::default()
    };
    let cache = scope.cache_of(root);
    let stats = prepare(&checked, &sources, &dirs, &mut data, &mut diagnostics, &cache, scope);
    times.add("constants and proofs", lap());
    scope.stop()?;
    if !lift.is_empty() && !wrela_diag::has_blocking_errors(&diagnostics) {
        data.lift = Some(lift::table(&checked, &sources, &lifted_files));
    }
    // A build that's emitted ships its shipped constants' files; one that's only checked, or run
    // as tests, keeps their bytes.
    let mut shipped_files = Vec::new();
    if mode.emit && !wrela_diag::has_blocking_errors(&diagnostics) {
        let (f, d) = shipped::take(&checked, &mut data);
        shipped_files = f;
        diagnostics.extend(d);
    }
    if !wrela_diag::has_blocking_errors(&diagnostics) {
        let roots = roots(&checked);
        // Each role the program has is a build of its own, from that role's entries (§15).
        for role in roles(&checked) {
            scope.stop()?;
            data.role = role;
            let checks = if mode.trusted_shaders {
                wrela_shader::Checks::UNCHECKED
            } else {
                wrela_shader::Checks::CHECKED
            };
            let checks = wrela_shader::Checks { exact: mode.exact, ..checks };
            let pipe_cache = (mode.emit && role == wrela_sema::defs::Role::Client && !mode.debug)
                .then(|| pipeline_cache::DiskPipelineCache::open(&sources, mode.target, checks))
                .flatten();
            // The pipeline-count query lowers as a build does, inlining and all, so it lists the
            // pipelines a build makes (a constant branch's are gone): only the back ends are
            // skipped.
            let (lowered, d) = wrela_lower::lower_with_cache(
                &checked,
                &roots,
                &data,
                mode.emit || mode.conditions,
                pipe_cache.as_ref().map(|c| c as &dyn wrela_lower::PipelineCache),
            );
            times.add("lowering", lap());
            scope.stop()?;
            let ok = !wrela_diag::has_blocking_errors(&d);
            diagnostics.extend(d);
            if role == wrela_sema::defs::Role::Client {
                // A build works out which pipelines are reached only under a condition: the
                // manifest's tiers (§18.9).
                pipelines = summarize(
                    &checked,
                    &sources,
                    &lowered,
                    mode.conditions || mode.emit,
                    mode.conditions,
                );
                if !mode.emit
                    && let Some(&(_, frame)) =
                        lowered.cpu.exports.iter().find(|(n, _)| n == wrela_abi::EXPORT_FRAME)
                {
                    schedule = wrela_ir::schedule::schedule(&lowered.cpu, frame)
                        .into_iter()
                        .map(|p| SchedulePass {
                            label: p.label,
                            conditional: p.conditional,
                            commands: p
                                .commands
                                .iter()
                                .map(|c| (c.pipeline as usize, c.conditional, c.in_loop))
                                .collect(),
                        })
                        .collect();
                }
                data_report = wrela_wasm::data_report(&lowered.cpu).ok();
            }
            if !ok || !mode.emit {
                continue;
            }
            if mode.wreel {
                let (wreel_files, _report) = wreel_build::emit_wreel_files(&lowered);
                times.add("wreel", lap());
                files.extend(wreel_files);
                continue;
            }
            if role != wrela_sema::defs::Role::Client {
                let out = build::emit_headless(&lowered, &sources, !data.no_simd, role);
                times.add("the CPU's modules", out.wasm_time);
                times.add("the rest", lap().saturating_sub(out.wasm_time));
                diagnostics.extend(out.diagnostics);
                files.extend(out.files);
                continue;
            }
            // A shipped build keeps its budgets; a test's, a debug, a lifted or a SIMD-less
            // one may go over.
            let budgets = !(mode.debug || mode.no_simd || mode.testing) && lift.is_empty();
            let tier1: Vec<bool> = pipelines.iter().map(|p| p.tier() == 1).collect();
            let relaxed = mode.relaxed_simd && !data.no_simd;
            let checks = if mode.trusted_shaders {
                wrela_shader::Checks::UNCHECKED
            } else {
                wrela_shader::Checks::CHECKED
            };
            let checks = wrela_shader::Checks { exact: mode.exact, ..checks };
            let shaders = build::Shaders { target: mode.target, checks };
            let out = build::emit(
                &lowered,
                &sources,
                !data.no_simd,
                budgets,
                &tier1,
                relaxed,
                &scope.set,
                shaders,
            );
            times.add("the CPU's modules", out.wasm_time);
            times.add("shaders", out.shader_time);
            times.add("the rest", lap().saturating_sub(out.wasm_time + out.shader_time));
            diagnostics.extend(out.diagnostics);
            files.extend(out.files);
            files.append(&mut shipped_files);
            if let Some(t) = &data.lift {
                files.push(("lift.json".into(), lift::report(&checked, &sources, t).into_bytes()));
            }
        }
        let mut client = None;
        let mut server = None;
        let mut relaxed = None;
        for (path, bytes) in &mut files {
            match path.as_str() {
                "game.wasm" => client = Some(bytes),
                build::RELAXED_WASM => relaxed = Some(bytes),
                build::SERVER_WASM => server = Some(bytes),
                _ => {}
            }
        }
        if client.is_some() || server.is_some() {
            build::pair(client, server, relaxed);
        }
    }
    if mode.every_fn {
        diagnostics.retain(|d| d.code != wrela_diag::codes::E0806);
    }
    sort_and_dedup(&mut diagnostics);
    if has_errors(&diagnostics) {
        files.clear();
    }
    finish_diagnostics(&mut diagnostics);
    Ok(Output {
        sources,
        diagnostics,
        files,
        pipelines,
        program_files,
        consts: stats,
        data: data_report,
        times,
        schedule,
    })
}

/// The roles a program has (§15.3): a server's if main.wrela exports `serve`, a tool's if it
/// exports `tool`, a client's if it exports `frame`, or if it exports neither `serve` nor
/// `tool` (so a program with none is told it needs `frame`).
fn roles(checked: &wrela_sema::Checked) -> Vec<wrela_sema::defs::Role> {
    use wrela_sema::defs::{FnOwner, Role};
    let p = &checked.program;
    let exports = |name: &str| {
        p.main.is_some_and(|main| {
            p.fns
                .iter()
                .any(|f| f.module == main && f.public && f.owner == FnOwner::Free && f.name == name)
        })
    };
    let server = exports(wrela_abi::EXPORT_SERVE);
    let tool = exports(wrela_abi::EXPORT_TOOL);
    let client = exports(wrela_abi::EXPORT_FRAME) || !(server || tool);
    [(client, Role::Client), (server, Role::Server), (tool, Role::Tool)]
        .into_iter()
        .filter_map(|(has, role)| has.then_some(role))
        .collect()
}

/// Reads the files `embed` reads, then computes the constants the build computes, into `data`,
/// before what reads them is lowered (§13): each step only if no errors came before it. With
/// `cache`, constants whose inputs are unchanged are read from it ([`const_cache`]). Setting
/// `scope`'s cancel stops the constants within about 10 ms ([`consts::compute`]); its
/// reach is where `embed` may read.
fn prepare(
    checked: &wrela_sema::Checked,
    sources: &SourceMap,
    dirs: &[std::path::PathBuf],
    data: &mut wrela_lower::BuildData,
    diagnostics: &mut Vec<Diagnostic>,
    cache: &[std::path::PathBuf],
    scope: &Scope,
) -> consts::ConstStats {
    if wrela_diag::has_blocking_errors(diagnostics) {
        return consts::ConstStats::default();
    }
    let (embeds, d) = consts::read_embeds_in(&scope.reach, checked, dirs);
    data.embeds = embeds;
    diagnostics.extend(d);
    if wrela_diag::has_blocking_errors(diagnostics) {
        return consts::ConstStats::default();
    }
    let (d, stats) =
        consts::compute(checked, sources, data, cache, &scope.set, scope.cancel.as_ref());
    diagnostics.extend(d);
    stats
}

/// Readies `diags` to leave the driver: each gets a next step if it has none
/// (`Diagnostic::with_next_step`).
fn finish_diagnostics(diags: &mut Vec<Diagnostic>) {
    if wrela_diag::has_blocking_errors(diags) {
        diags.retain(|d| !d.code.is_hygiene());
    }
    *diags = std::mem::take(diags).into_iter().map(Diagnostic::with_next_step).collect();
}

/// Each dispatch and draw of the functions that hold one of `sites`, by its statement's span,
/// and whether it runs only under a runtime condition of its function. A site is a span lowering
/// recorded: a command's statement, or inside it.
fn index_sites_by_file(sites: &[Span]) -> std::collections::HashMap<wrela_diag::FileId, Vec<Span>> {
    let mut by_file: std::collections::HashMap<wrela_diag::FileId, Vec<Span>> =
        std::collections::HashMap::new();
    for &s in sites {
        by_file.entry(s.file).or_default().push(s);
    }
    by_file
}

fn file_holds_site(
    by_file: &std::collections::HashMap<wrela_diag::FileId, Vec<Span>>,
    command: Span,
) -> bool {
    by_file
        .get(&command.file)
        .is_some_and(|list| list.iter().any(|s| command.start <= s.start && s.end <= command.end))
}

fn conditional_commands(
    checked: &wrela_sema::Checked,
    sites: &[Span],
) -> std::collections::HashMap<Span, bool> {
    if sites.is_empty() {
        return std::collections::HashMap::new();
    }
    use wrela_sema::mir::{Rvalue, StatementKind};
    let command = |k: &StatementKind| {
        matches!(
            k,
            StatementKind::Assign(_, Rvalue::Dispatch(_) | Rvalue::Draw(_))
                | StatementKind::Eval(Rvalue::Dispatch(_) | Rvalue::Draw(_))
        )
    };
    let by_file = index_sites_by_file(sites);
    let mut out = std::collections::HashMap::new();
    for body in checked.mir.values() {
        for f in &body.fns {
            // Fast scan without allocating `commands` unless this function holds a tracked site.
            let mut matched = false;
            for b in &f.blocks {
                for s in &b.stmts {
                    if command(&s.kind) && file_holds_site(&by_file, s.span) {
                        matched = true;
                        break;
                    }
                }
                if matched {
                    break;
                }
            }
            if !matched {
                continue;
            }
            let under = wrela_sema::mir::control::under_condition(f);
            for (i, b) in f.blocks.iter().enumerate() {
                for s in &b.stmts {
                    if command(&s.kind) {
                        out.insert(s.span, under[i]);
                    }
                }
            }
        }
    }
    out
}

/// The function each dispatch and draw that holds one of `sites` is in, by its statement's span
/// (`Type::method`, or a closure of one): the code that made the command, which the
/// pipeline-count query names at each site.
fn command_fns(
    checked: &wrela_sema::Checked,
    sites: &[Span],
) -> std::collections::HashMap<Span, String> {
    if sites.is_empty() {
        return std::collections::HashMap::new();
    }
    use wrela_sema::mir::{Rvalue, StatementKind};
    let command = |k: &StatementKind| {
        matches!(
            k,
            StatementKind::Assign(_, Rvalue::Dispatch(_) | Rvalue::Draw(_))
                | StatementKind::Eval(Rvalue::Dispatch(_) | Rvalue::Draw(_))
        )
    };
    let by_file = index_sites_by_file(sites);
    let mut out = std::collections::HashMap::new();
    for (&id, body) in &checked.mir {
        let mut name: Option<String> = None;
        for (i, f) in body.fns.iter().enumerate() {
            for b in &f.blocks {
                for st in b.stmts.iter().filter(|st| {
                    command(&st.kind) && file_holds_site(&by_file, st.span)
                }) {
                    let name = name.get_or_insert_with(|| checked.program.fn_display_name(id));
                    let at = if i == 0 { name.clone() } else { format!("a closure in {name}") };
                    out.insert(st.span, at);
                }
            }
        }
    }
    out
}

/// Whether the command whose statement is at `command` holds the site `site`.
fn holds_site(command: Span, site: &Span) -> bool {
    command.file == site.file && command.start <= site.start && site.end <= command.end
}

/// What the pipeline-count query reports of each pipeline (§18.9), each site's `conditional`
/// only if `conditions`.
fn summarize(
    checked: &wrela_sema::Checked,
    sources: &SourceMap,
    lowered: &wrela_lower::Lowered,
    conditions: bool,
    audit_rates: bool,
) -> Vec<PipelineSummary> {
    let p = &checked.program;
    // An instantiation: its type arguments, then its `const` parameters' values (§18.1).
    let entry = |f: wrela_sema::ty::FnId,
                 substs: &[wrela_sema::ty::TyId],
                 consts: Vec<(usize, wrela_sema::thir::ConstArg)>| {
        let name = p.fn_display_name(f);
        let mut args: Vec<String> = substs.iter().map(|&t| p.display_ty(t)).collect();
        args.extend(consts.iter().map(|(i, c)| format!("{} = {c}", p.func(f).params[*i].name)));
        if args.is_empty() {
            (name.clone(), name)
        } else {
            (format!("{name}::<{}>", args.join(", ")), name)
        }
    };
    let consts_of =
        |key: &wrela_lower::PipelineKey, e: usize| -> Vec<(usize, wrela_sema::thir::ConstArg)> {
            key.consts().iter().filter(|c| c.0 == e).map(|&(_, i, c)| (i, c)).collect()
        };
    let all_sites: Vec<Span> =
        lowered.pipelines.iter().flat_map(|p| p.sites.iter().copied()).collect();
    let commands = conditions.then(|| conditional_commands(checked, &all_sites));
    let fns = command_fns(checked, &all_sites);
    let in_fn = |s: &Span| -> Option<&String> {
        fns.get(s).or_else(|| fns.iter().find(|&(&k, _)| holds_site(k, s)).map(|(_, n)| n))
    };
    let conditional = |c: &std::collections::HashMap<Span, bool>, s: &Span| {
        c.get(s)
            .copied()
            .unwrap_or_else(|| c.iter().find(|&(&k, _)| holds_site(k, s)).is_some_and(|(_, &u)| u))
    };
    let mut out: Vec<PipelineSummary> = lowered
        .pipelines
        .iter()
        .map(|out| {
            let (kind, parts) = match &out.key {
                wrela_lower::PipelineKey::Compute { kernel, substs, .. } => {
                    ("compute", vec![entry(*kernel, substs, consts_of(&out.key, 0))])
                }
                wrela_lower::PipelineKey::Render { vertex, fragment, .. } => (
                    "render",
                    vec![
                        entry(vertex.0, &vertex.1, consts_of(&out.key, 0)),
                        entry(fragment.0, &fragment.1, consts_of(&out.key, 1)),
                    ],
                ),
            };
            let sites = (out.sites.iter())
                .map(|s| {
                    let at = sources.file(s.file).location(s.start);
                    match in_fn(s) {
                        Some(f) => format!("{at} in `{f}`"),
                        None => at,
                    }
                })
                .collect();
            PipelineSummary {
                kind,
                entries: parts.iter().map(|(e, _)| e.clone()).collect(),
                names: parts.into_iter().map(|(_, n)| n).collect(),
                sites,
                conditional: commands.as_ref().map_or_else(Vec::new, |c| {
                    out.sites.iter().map(|s| conditional(c, s)).collect()
                }),
                attachment_bytes: (kind == "render").then(|| {
                    let bytes = |t: &wrela_abi::manifest::RenderTarget| {
                        let colors: Vec<_> = t.colors().collect();
                        wrela_abi::stream::color_attachment_bytes(&colors)
                    };
                    out.targets.iter().map(bytes).max().unwrap_or(0)
                }),
                work: out.work.clone(),
                weight: out.weight,
                kept: out.kept_bytes(),
                standin: out.standin.map(|j| j as usize),
                stands_in: out.stands_in,
                unbounded: out
                    .unbounded
                    .iter()
                    .map(|s| s.map_or_else(String::new, |s| sources.file(s.file).location(s.start)))
                    .collect(),
                few: out
                    .few
                    .iter()
                    .map(|each| {
                        each.iter()
                            .map(|c| FewCall {
                                function: c.function.clone(),
                                varying: c.varying,
                                calls: c.calls,
                                work: c.work,
                                at: c.at.map_or_else(String::new, |s| {
                                    sources.file(s.file).location(s.start)
                                }),
                            })
                            .collect()
                    })
                    .collect(),
                rate_audits: if !audit_rates {
                    Vec::new()
                } else if !out.module.functions.is_empty() {
                    wrela_ir::rates_opt::audit_module(&out.module)
                } else if let Some(pre) = &out.pre_emitted
                    && !pre.ir_bytes.is_empty()
                {
                    wrela_ir::codec::decode_gpu_module(&pre.ir_bytes)
                        .map(|m| wrela_ir::rates_opt::audit_module(&m))
                        .unwrap_or_default()
                } else {
                    Vec::new()
                },
                layout_bitpack_savings_bytes: if audit_rates && !out.module.functions.is_empty() {
                    audit_module_bitpack_savings(&out.module)
                } else {
                    0
                },
            }
        })
        .collect();
    // A stand-in (§18.12) runs where the pipelines it stands in for do: their tier, as their
    // sites' conditions together.
    for i in 0..out.len() {
        if let Some(j) = out[i].standin
            && out[j].sites.is_empty()
        {
            let c = out[i].conditional.clone();
            out[j].conditional.extend(c);
        }
    }
    out
}

/// Audits internal GPU storage buffer struct types in `m` via `layout_opt` + `bitpack` to report
/// per-record byte savings achievable by range-driven automatic bitpacking.
fn audit_module_bitpack_savings(m: &wrela_ir::Module) -> u32 {
    let mut saved = 0u32;
    let empty_abi = std::collections::HashSet::new();
    for (i, r) in m.resources.iter().enumerate() {
        let rid = wrela_ir::ResourceId(i as u32);
        if !wrela_ir::layout_opt::is_internal_gpu_buffer(m, rid, &empty_abi) {
            continue;
        }
        if let wrela_ir::TypeDef::Struct { name, fields } = m.types.get(r.ty) {
            let specs: Vec<wrela_ir::bitpack::BitpackFieldSpec> = fields
                .iter()
                .map(|(fname, ft)| wrela_ir::bitpack::BitpackFieldSpec {
                    name: fname.clone(),
                    ty: *ft,
                    int_range: None,
                    unit_norm: false,
                })
                .collect();
            let plan = wrela_ir::bitpack::plan_struct_bitpack(&m.types, name, &specs);
            saved = saved.saturating_add(plan.raw_gpu_bytes.saturating_sub(plan.packed_gpu_bytes));
        }
    }
    saved
}

/// The program package's own files, and where each is.
type ProgramFiles = Vec<(wrela_diag::FileId, std::path::PathBuf)>;

/// Reads and parses std, the package and its dependencies. The units are `None` when the
/// package can't be loaded. Files with syntax errors are still checked: the parser keeps what it
/// could read, with error nodes where it couldn't, and checking stays quiet about those.
fn load(root: &Path) -> (SourceMap, Vec<Diagnostic>, Option<Loaded>) {
    load_with(root, &Overlay::new())
}

/// [`load`], with `overlay`'s texts in place of those files' on disk.
fn load_with(root: &Path, overlay: &Overlay) -> (SourceMap, Vec<Diagnostic>, Option<Loaded>) {
    load_scoped(root, overlay, &Scope::default())
}

/// [`load_with`], reading only what `scope` reaches, its dependencies overridden as it says.
fn load_scoped(
    root: &Path,
    overlay: &Overlay,
    scope: &Scope,
) -> (SourceMap, Vec<Diagnostic>, Option<Loaded>) {
    let mut l = Loader {
        reach: scope.reach.clone(),
        overrides: scope.overrides.clone(),
        overlay: overlay.clone(),
        sources: SourceMap::new(),
        diags: Vec::new(),
        units: Vec::new(),
        packages: vec![wrela_sema::collect::PackageInfo {
            name: "std".into(),
            kind: PackageKind::Std,
            deps: Vec::new(),
            unsafe_ok: true,
            lifted: false,
        }],
        dirs: Vec::new(),
        visiting: Vec::new(),
        layout_failed: false,
        files: Vec::new(),
        manifests: Vec::new(),
        workspaces: Vec::new(),
    };
    for (k, entry) in std_parsed().iter().enumerate() {
        // std's files come first in every compile, so their file ids, pre-indexed SourceFiles,
        // and parsed ASTs are the same each time: built once per process in parallel.
        let file = l.sources.add_shared(Arc::clone(&entry.source));
        assert_eq!(entry.ast.span.file, file, "std's files are added first, in order");
        assert_eq!(file.0 as usize, k, "std's files are added first, in order");
        l.diags.extend(entry.diags.iter().cloned());
        l.units.push(SourceUnit {
            path: entry.path.clone(),
            ast: Arc::clone(&entry.ast),
            package: 0,
            syntax_errors: Vec::new(),
            text: Arc::clone(&entry.text),
        });
    }
    l.package(root, None, PackageKind::Program, None);
    if l.layout_failed {
        sort_and_dedup(&mut l.diags);
        return (l.sources, l.diags, None);
    }
    // Without `main.wrela` the package is a library, with no exports: a `Main.wrela` on a file
    // system that ignores case is more likely a mistake than a module named `Main`.
    let package = || l.units.iter().filter(|u| u.package == 1);
    if !package().any(|u| u.path == ["main"])
        && let Some(u) =
            package().find(|u| u.path.len() == 1 && u.path[0].eq_ignore_ascii_case("main"))
    {
        let file = u.ast.span.file;
        l.diags.push(
            Diagnostic::new(
                codes::E0802,
                Span::new(file, 0, 0),
                format!(
                    "`{}.wrela` isn't the entry module, which is `main.wrela` in lower case: the package is a library, with no exports",
                    u.path[0]
                ),
            )
            .with_help("rename it `main.wrela`, or the module something else"),
        );
    }
    // Each package's directory, by index (std's has none).
    let mut dirs = vec![std::path::PathBuf::new(); l.packages.len()];
    for (dir, i) in &l.dirs {
        dirs[*i] = dir.clone();
    }
    let workspaces = l.workspaces.into_iter().map(|(path, _)| path).collect();
    let loaded = Loaded { units: l.units, packages: l.packages, dirs, files: l.files, workspaces };
    (l.sources, l.diags, Some(loaded))
}

/// A program's parsed files, and the packages they're in.
struct Loaded {
    units: Vec<SourceUnit>,
    packages: Vec<wrela_sema::collect::PackageInfo>,
    /// Each package's directory, by index: where its `embed`s read.
    dirs: Vec<std::path::PathBuf>,
    /// Every file of every package but std: its package (an index; the program's is 1) and its
    /// path on disk.
    files: Vec<(wrela_diag::FileId, usize, std::path::PathBuf)>,
    /// The manifest of each workspace consulted.
    workspaces: Vec<std::path::PathBuf>,
}

/// Loads a package and, through their manifests, the packages it depends on (language.md §3).
struct Loader {
    /// Where it may read.
    reach: reach::Reach,
    /// Dependencies loaded from these directories, by name, whatever their manifests say.
    overrides: Vec<(String, std::path::PathBuf)>,
    /// Texts that stand in for files on disk ([`Overlay`]).
    overlay: Overlay,
    sources: SourceMap,
    diags: Vec<Diagnostic>,
    units: Vec<SourceUnit>,
    packages: Vec<wrela_sema::collect::PackageInfo>,
    /// Each package's directory (canonical), by index: a package two others depend on is
    /// loaded once.
    dirs: Vec<(std::path::PathBuf, usize)>,
    /// The packages being loaded, outermost first, with where each was declared: a dependency
    /// on one of them is a cycle.
    visiting: Vec<(std::path::PathBuf, String, Option<Span>)>,
    /// The program's own files couldn't be found: nothing more is checked.
    layout_failed: bool,
    /// Every package's files but std's: each one's package and path.
    files: Vec<(wrela_diag::FileId, usize, std::path::PathBuf)>,
    /// Each manifest read, by its path (in a canonical directory), and what it says if it reads:
    /// a workspace's that is a package's too is read, and its errors reported, once.
    manifests: Vec<(std::path::PathBuf, Option<manifest::Manifest>)>,
    /// Each workspace consulted, by its manifest's path, and its members if it reads.
    workspaces: Vec<(std::path::PathBuf, Option<workspace::Members>)>,
}

impl Loader {
    /// Loads the package in `dir` (a dependency is named `name` by the package declaring it,
    /// at `at`), and its dependencies: its index, or `None` if it can't be.
    fn package(
        &mut self,
        dir: &Path,
        name: Option<&str>,
        kind: PackageKind,
        at: Option<Span>,
    ) -> Option<usize> {
        let canon = match self.reach.canonical(dir) {
            Ok(c) if self.reach.is_dir(&c) => c,
            found => {
                let what = name.unwrap_or("the package");
                let outside =
                    found.is_err_and(|e| e.kind() == std::io::ErrorKind::PermissionDenied);
                let msg = if outside {
                    format!(
                        "the dependency `{what}` is outside the roots the tool was granted: `{}`",
                        dir.display()
                    )
                } else {
                    format!(
                        "the dependency `{what}` isn't there: `{}` isn't a directory",
                        dir.display()
                    )
                };
                if let Some(at) = at {
                    let d = Diagnostic::new(codes::E0220, at, msg);
                    self.diags.push(d.with_help(
                        "fix its `path`, which is relative to the `wrela.toml` that declares it",
                    ));
                } else {
                    let file = self.sources.add(dir.display().to_string(), "");
                    let why = if outside {
                        "is outside the roots the tool was granted"
                    } else {
                        "isn't a directory"
                    };
                    self.diags.push(Diagnostic::new(
                        codes::E0205,
                        Span::new(file, 0, 0),
                        format!("the package `{}` {why}", dir.display()),
                    ));
                    self.layout_failed = true;
                }
                return None;
            }
        };
        if let Some(i) = self.visiting.iter().position(|v| v.0 == canon) {
            let chain: Vec<String> =
                self.visiting[i..].iter().map(|v| format!("`{}`", v.1)).collect();
            let here = name.unwrap_or("?");
            // Reported where the cycle starts: the first dependency in it, as the outermost
            // package in it declares it.
            if let Some(span) = self.visiting.get(i + 1).and_then(|v| v.2).or(at) {
                self.diags.push(
                    Diagnostic::new(
                        codes::E0221,
                        span,
                        format!("packages depend on each other: {} → `{here}`", chain.join(" → ")),
                    )
                    .with_note("a package's dependencies are built before it, so they can't lead back to it")
                    .with_help("move what both need into a package of its own"),
                );
            }
            return None;
        }
        if let Some(&(_, i)) = self.dirs.iter().find(|d| d.0 == canon) {
            return Some(i);
        }
        let program = kind == PackageKind::Program;
        // The manifest, if there is one: shown in diagnostics by its path in the package.
        let prefix = if program { String::new() } else { format!("[{}] ", name.unwrap_or("?")) };
        let manifest_path = dir.join("wrela.toml");
        let canon_manifest = canon.join("wrela.toml");
        let cached = self.manifests.iter().find(|m| m.0 == canon_manifest);
        let manifest = if let Some((_, m)) = cached {
            // Read already, as a workspace's or a member's: its errors are reported.
            m.clone().unwrap_or_default()
        } else if let Some(text) = optional_file(&self.reach, &manifest_path) {
            let display = format!("{prefix}wrela.toml");
            match text {
                Ok(text) => {
                    let f = self.sources.add(display, text);
                    let parsed = manifest::parse(f, &self.sources.file(f).text);
                    self.manifests.push((canon_manifest.clone(), parsed.as_ref().ok().cloned()));
                    match parsed {
                        Ok(m) => m,
                        Err(errors) => {
                            self.diags.extend(errors);
                            manifest::Manifest::default()
                        }
                    }
                }
                Err(why) => {
                    let f = self.sources.add(display.clone(), "");
                    self.diags.push(Diagnostic::new(
                        codes::E0205,
                        Span::new(f, 0, 0),
                        format!("can't read `{display}`: {why}"),
                    ));
                    manifest::Manifest::default()
                }
            }
        } else {
            manifest::Manifest::default()
        };
        // A workspace it declares is checked whether or not a dependency is found through it.
        if manifest.workspace.is_some() {
            self.workspace(&canon_manifest);
        }
        if let Some(w) = manifest.workspace.as_ref().filter(|_| !manifest.package) {
            self.diags.push(
                Diagnostic::new(
                    codes::E0223,
                    w.span,
                    "this `wrela.toml` is a workspace's, with no `[package]`, so its directory isn't a package",
                )
                .with_help("check or build one of its members, or add a `[package]` to make it one"),
            );
            if program {
                self.layout_failed = true;
            }
            return None;
        }
        let pkg_name = match (&manifest.name, name) {
            (Some((n, _)), _) => n.clone(),
            (None, Some(n)) => n.to_string(),
            (None, None) => "main".to_string(),
        };
        let prefix = if program { String::new() } else { format!("[{pkg_name}] ") };
        let index = self.packages.len();
        self.packages.push(wrela_sema::collect::PackageInfo {
            name: pkg_name.clone(),
            kind,
            deps: Vec::new(),
            unsafe_ok: manifest.unsafe_ok,
            lifted: false,
        });
        self.dirs.push((canon.clone(), index));
        self.visiting.push((canon.clone(), pkg_name, at));
        let files = match package::find_files_in(&self.reach, dir) {
            Ok(files) => files,
            Err(errors) => {
                for e in errors {
                    let f = self.sources.add(format!("{prefix}{}", e.path), "");
                    let code = if e.symlink { codes::E0208 } else { codes::E0205 };
                    let mut d = Diagnostic::new(code, Span::new(f, 0, 0), e.message);
                    if let Some(h) = e.help {
                        d = d.with_help(h);
                    }
                    self.diags.push(d);
                }
                if program {
                    self.layout_failed = true;
                }
                self.visiting.pop();
                return Some(index);
            }
        };
        let mut tops = std::collections::BTreeSet::new();
        for pf in &files {
            tops.insert(pf.module[0].clone());
        }
        // Read all package files in parallel (keeping exact deterministic FileId & diagnostic order).
        let read_results: Vec<Result<String, String>> = consts::each_at_once(&files, |pf| {
            let stand_in = if self.overlay.is_empty() {
                None
            } else {
                std::fs::canonicalize(&pf.path).ok().and_then(|c| self.overlay.get(&c))
            };
            match stand_in {
                Some(t) => Ok(t.clone()),
                None => self.reach.read(&pf.path).map_err(|e| e.to_string()).and_then(|b| {
                    String::from_utf8(b).map_err(|_| "the file isn't valid UTF-8 (L1)".to_string())
                }),
            }
        });
        let mut to_parse: Vec<(wrela_diag::FileId, usize)> = Vec::with_capacity(files.len());
        let mut read_errors: Vec<Diagnostic> = Vec::new();
        for (i, (pf, text)) in files.iter().zip(read_results).enumerate() {
            let display = format!("{prefix}{}", pf.display);
            match text {
                Ok(t) => {
                    let f = self.sources.add(display, t);
                    to_parse.push((f, i));
                }
                Err(why) => {
                    let f = self.sources.add(display.clone(), "");
                    read_errors.push(Diagnostic::new(
                        codes::E0205,
                        Span::new(f, 0, 0),
                        format!("can't read `{display}`: {why}"),
                    ));
                }
            }
        }
        // Parse all files in parallel, preserving exact order for diagnostics and units.
        let parsed_units = parse_units_parallel(&self.sources, &to_parse, &files, index);
        let mut parse_iter = parsed_units.into_iter();
        let mut err_iter = read_errors.into_iter();
        let mut next_parse_i = to_parse.first().map(|&(_, i)| i);
        let mut parse_cursor = 0usize;
        for i in 0..files.len() {
            if next_parse_i == Some(i) {
                if let Some((u, diags)) = parse_iter.next() {
                    self.diags.extend(diags);
                    self.files.push((u.ast.span.file, index, files[i].path.clone()));
                    self.units.push(u);
                }
                parse_cursor += 1;
                next_parse_i = to_parse.get(parse_cursor).map(|&(_, idx)| idx);
            } else if let Some(d) = err_iter.next() {
                self.diags.push(d);
            }
        }
        for dep in &manifest.deps {
            if tops.contains(&dep.name) || dep.name == "std" {
                self.diags.push(
                    Diagnostic::new(
                        codes::E0201,
                        dep.span,
                        format!("the dependency `{}` has the name of a module of this package", dep.name),
                    )
                    .with_note("a path's first name is a module of the package or a dependency, so one name can't be both (§3)")
                    .with_help("rename the dependency here, or the module"),
                );
                continue;
            }
            let overridden = self.overrides.iter().find(|(n, _)| *n == dep.name);
            let dep_dir = match (overridden, &dep.source) {
                (Some((_, d)), _) => d.clone(),
                (None, manifest::Source::Path(path)) => dir.join(path),
                (None, manifest::Source::Workspace) => {
                    match self.member(&canon, &dep.name, dep.span) {
                        Some(d) => d,
                        None => continue,
                    }
                }
            };
            if let Some(j) =
                self.package(&dep_dir, Some(&dep.name), PackageKind::Dependency, Some(dep.span))
            {
                self.packages[index].deps.push((dep.name.clone(), j));
            }
        }
        self.visiting.pop();
        Some(index)
    }

    /// The directory of the member named `name` of the workspace of the package in `dir`,
    /// which depends on it at `at`; `None` when there's none (reported, E0220).
    fn member(&mut self, dir: &Path, name: &str, at: Span) -> Option<std::path::PathBuf> {
        let Some(path) = workspace::find_in(&self.reach, dir) else {
            self.diags.push(
                Diagnostic::new(
                    codes::E0220,
                    at,
                    format!("the dependency `{name}` is a workspace's member, but no `wrela.toml` at or above this package has `[workspace]`"),
                )
                .with_help("give it a `path`, or list its directory in the `members` of a workspace above this package"),
            );
            return None;
        };
        // A workspace that doesn't read is reported already, and so is a member's manifest
        // that doesn't (whose name may be this one).
        let members = self.workspace(&path)?;
        if let Some(m) = members.list.iter().find(|m| m.name == name) {
            return Some(m.dir.clone());
        }
        if members.unread {
            return None;
        }
        let shown = self.shown(&path);
        self.diags.push(
            Diagnostic::new(codes::E0220, at, format!("the workspace `{shown}` has no member named `{name}`"))
                .with_note("a member's name is its `[package] name`, else its directory's with `-` read as `_`")
                .with_help("list the package's directory in the workspace's `members`, or fix the name"),
        );
        None
    }

    /// The members of the workspace whose manifest is at `path`, read once: `None` if it doesn't
    /// read (reported).
    fn workspace(&mut self, path: &Path) -> Option<workspace::Members> {
        if let Some((_, members)) = self.workspaces.iter().find(|w| w.0 == path) {
            return members.clone();
        }
        let members = self.manifest_at(path).and_then(|m| {
            let reach = self.reach.clone();
            let (members, errors) =
                workspace::members_in(&reach, path, m.workspace.as_ref()?, &mut |p| {
                    self.manifest_at(p)
                });
            self.diags.extend(errors);
            Some(members)
        });
        self.workspaces.push((path.to_path_buf(), members.clone()));
        members
    }

    /// The manifest at `path` (in a canonical directory), read once: `None` if it doesn't read
    /// (reported).
    fn manifest_at(&mut self, path: &Path) -> Option<manifest::Manifest> {
        if let Some((_, m)) = self.manifests.iter().find(|m| m.0 == path) {
            return m.clone();
        }
        let shown = self.shown(path);
        let parsed = match self.reach.read_to_string(path) {
            Ok(text) => {
                let f = self.sources.add(shown, text);
                manifest::parse(f, &self.sources.file(f).text)
                    .map_err(|errors| self.diags.extend(errors))
                    .ok()
            }
            Err(why) => {
                let f = self.sources.add(shown.clone(), "");
                self.diags.push(Diagnostic::new(
                    codes::E0205,
                    Span::new(f, 0, 0),
                    format!("can't read `{shown}`: {why}"),
                ));
                None
            }
        };
        self.manifests.push((path.to_path_buf(), parsed.clone()));
        parsed
    }

    /// How a diagnostic shows the file at `path`: by its path from the program's directory.
    fn shown(&self, path: &Path) -> String {
        match self.dirs.first() {
            Some((root, _)) => lift::relative(path, root),
            None => path.display().to_string(),
        }
    }
}

/// One of std's files, pre-indexed and parsed: its shared `SourceFile`, module path, AST,
/// text, and diagnostics.
struct StdParsed {
    source: Arc<wrela_diag::SourceFile>,
    path: Vec<String>,
    ast: Arc<wrela_syntax::ast::File>,
    text: Arc<str>,
    diags: Vec<Diagnostic>,
}

/// std's files, pre-indexed and parsed in parallel as the first files of a source map.
fn std_parsed() -> &'static [StdParsed] {
    static PARSED: std::sync::OnceLock<Vec<StdParsed>> = std::sync::OnceLock::new();
    PARSED.get_or_init(|| {
        let items: Vec<(usize, &str, &str)> =
            STD_SOURCES.iter().enumerate().map(|(k, &(n, t))| (k, n, t)).collect();
        consts::each_at_once(&items, |&(k, name, text)| {
            let source = Arc::new(wrela_diag::SourceFile::new(format!("<{name}>"), text));
            let parsed = wrela_syntax::parse_code(wrela_diag::FileId(k as u32), text);
            assert!(
                !parsed.diagnostics.iter().any(Diagnostic::is_error),
                "std's {name} has syntax errors"
            );
            StdParsed {
                source,
                path: name.split("::").map(String::from).collect(),
                ast: Arc::new(parsed.file),
                text: Arc::from(text),
                diags: parsed.diagnostics,
            }
        })
    })
}

type CachedParse = (Arc<wrela_syntax::ast::File>, Vec<Diagnostic>, Vec<Span>);

fn ram_parse_cache()
-> &'static std::sync::RwLock<std::collections::HashMap<(u32, [u8; 32]), CachedParse>> {
    static PARSE_CACHE: std::sync::OnceLock<
        std::sync::RwLock<std::collections::HashMap<(u32, [u8; 32]), CachedParse>>,
    > = std::sync::OnceLock::new();
    PARSE_CACHE.get_or_init(|| std::sync::RwLock::new(std::collections::HashMap::new()))
}

/// Snapshot of in-RAM compiler cache sizes (used by `wrela daemon` for diagnostics and memory
/// trimming).
#[derive(Clone, Copy, Debug, Default)]
pub struct RamCacheCounts {
    pub parse: usize,
    pub sema_fn: usize,
    pub inline_fn: usize,
    pub cpu_ir: usize,
    pub pre_lower: usize,
    pub pipeline: usize,
    pub wasm: usize,
    pub consts: usize,
    pub tests: usize,
}

pub fn ram_cache_counts() -> RamCacheCounts {
    let (cpu_ir, pre_lower, pipeline) = pipeline_cache::ram_cache_counts();
    RamCacheCounts {
        parse: ram_parse_cache().read().map(|g| g.len()).unwrap_or(0),
        sema_fn: wrela_sema::fn_cache_len(),
        inline_fn: wrela_ir::opt::inline_cache_len(),
        cpu_ir,
        pre_lower,
        pipeline,
        wasm: build::wasm_cache_len(),
        consts: consts::const_cache_len(),
        tests: test_cache::ram_test_cache_len(),
    }
}

/// Priority tier for [`trim_ram_caches_level`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrimLevel {
    /// Drops disk-backed / redundant caches (`inline_fn`, `pipeline`, `work`, `inline_cpu`,
    /// `hoist_cpu`, `tests`) and trims `sema_fn` to its 2,048 hottest LRU entries while keeping
    /// the active build's `cpu_phase`, `pre_lower`, `consts`, `wasm`, and `parse` hot for fast
    /// incremental shader edits.
    KeepHotEdit,
    /// Also drops heavy per-build IR/const/WASM caches (`cpu_phase`, `pre_lower`, `consts`,
    /// `wasm`) while keeping `parse` and top LRU `sema_fn` entries.
    DropHeavy,
    /// Drops all process-local compiler RAM caches so an idle daemon shrinks to minimal RSS.
    All,
}

/// Reclaims process-local compiler RAM caches at the requested [`TrimLevel`] while leaving
/// persistent disk caches intact.
pub fn trim_ram_caches_level(level: TrimLevel) {
    wrela_ir::opt::clear_inline_cache();
    test_cache::clear_ram_test_cache();
    match level {
        TrimLevel::KeepHotEdit => {
            pipeline_cache::clear_redundant_ram_caches();
            wrela_sema::trim_fn_cache(2_048);
        }
        TrimLevel::DropHeavy => {
            pipeline_cache::clear_ram_caches();
            build::clear_wasm_cache();
            consts::clear_const_cache();
            wrela_sema::trim_fn_cache(2_048);
        }
        TrimLevel::All => {
            pipeline_cache::clear_ram_caches();
            build::clear_wasm_cache();
            consts::clear_const_cache();
            wrela_sema::clear_fn_cache();
            if let Ok(mut guard) = ram_parse_cache().write() {
                guard.clear();
                guard.shrink_to_fit();
            }
        }
    }
}

/// Reclaims process-local compiler RAM caches while leaving persistent disk caches intact.
pub fn trim_ram_caches(aggressive: bool) {
    trim_ram_caches_level(if aggressive { TrimLevel::All } else { TrimLevel::DropHeavy });
}

/// Enables or disables the process-local sema function RAM cache for this process.
pub fn set_fn_cache_enabled(enabled: bool) {
    wrela_sema::set_fn_cache_enabled(enabled);
}

/// Parses package files in parallel using `parse_code` (skipping unused comment allocations) and
/// the process-local `(FileId, Sha256(text))` RAM parse cache for `wrela daemon`.
fn parse_units_parallel(
    sources: &SourceMap,
    to_parse: &[(wrela_diag::FileId, usize)],
    files: &[package::PackageFile],
    package: usize,
) -> Vec<(SourceUnit, Vec<Diagnostic>)> {
    use sha2::{Digest, Sha256};

    let cache = ram_parse_cache();
    let results: Vec<(SourceUnit, Vec<Diagnostic>, Option<((u32, [u8; 32]), CachedParse)>)> =
        consts::each_at_once(to_parse, |&(file, idx)| {
            let src_text = sources.file(file).text.as_str();
            let path = files[idx].module.clone();
            let digest: [u8; 32] = Sha256::digest(src_text.as_bytes()).into();
            let key = (file.0, digest);
            if let Ok(guard) = cache.read()
                && let Some((ast, cached_diags, syntax_errors)) = guard.get(&key)
            {
                return (
                    SourceUnit {
                        path,
                        ast: Arc::clone(ast),
                        package,
                        syntax_errors: syntax_errors.clone(),
                        text: src_text.into(),
                    },
                    cached_diags.clone(),
                    None,
                );
            }
            let parsed = wrela_syntax::parse_code(file, src_text);
            let syntax_errors: Vec<Span> = parsed
                .diagnostics
                .iter()
                .filter(|d| d.is_error())
                .filter_map(Diagnostic::span)
                .collect();
            let ast = Arc::new(parsed.file);
            let store = (key, (Arc::clone(&ast), parsed.diagnostics.clone(), syntax_errors.clone()));
            (
                SourceUnit { path, ast, package, syntax_errors, text: src_text.into() },
                parsed.diagnostics,
                Some(store),
            )
        });
    let cap = if wrela_host::low_ram_machine() { 256 } else { 512 };
    let mut out = Vec::with_capacity(results.len());
    let mut to_store = Vec::new();
    for (u, d, s) in results {
        out.push((u, d));
        if let Some(entry) = s {
            to_store.push(entry);
        }
    }
    if !to_store.is_empty()
        && let Ok(mut guard) = cache.write()
    {
        if guard.len() + to_store.len() >= cap {
            guard.clear();
            guard.shrink_to_fit();
        }
        for (k, v) in to_store {
            guard.insert(k, v);
        }
    }
    out
}

/// A regular file's text, an error for anything present that cannot be read as one, or `None`
/// only when no directory entry exists. Checking the entry before reading also keeps a pipe or
/// device named `wrela.toml` from blocking the compiler.
fn optional_file(reach: &reach::Reach, path: &Path) -> Option<Result<String, std::io::Error>> {
    let entry = match reach.kind(path, false) {
        Ok(Some(kind)) => kind,
        Ok(None) => return None,
        Err(e) => return Some(Err(e)),
    };
    let regular = if entry == reach::Kind::Link {
        reach.kind(path, true).and_then(|target| match target {
            Some(kind) => Ok(kind == reach::Kind::File),
            None => {
                Err(std::io::Error::new(std::io::ErrorKind::NotFound, "its link leads nowhere"))
            }
        })
    } else {
        Ok(entry == reach::Kind::File)
    };
    match regular {
        Ok(true) => Some(reach.read_to_string(path)),
        Ok(false) => Some(Err(std::io::Error::other("it isn't a regular file"))),
        Err(e) => Some(Err(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_or_file_package_root_is_e0205() {
        let d = std::env::temp_dir().join(format!("wrela-driver-missing-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let _ = std::fs::remove_file(&d);
        for is_file in [false, true] {
            if is_file {
                std::fs::write(&d, "not a directory").expect("file root");
            }
            let out = check(&d);
            assert!(out.has_errors(), "invalid root cannot pass: {:?}", out.diagnostics);
            assert_eq!(out.diagnostics[0].code, codes::E0205);
            assert!(out.diagnostics[0].message.contains("isn't a directory"));
        }
        let _ = std::fs::remove_file(&d);
    }

    #[cfg(unix)]
    #[test]
    fn an_atomic_write_through_a_link_replaces_its_file_and_keeps_its_mode() {
        use std::os::unix::fs::PermissionsExt;

        let d =
            std::env::temp_dir().join(format!("wrela-driver-atomic-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("game")).expect("package");
        std::fs::create_dir_all(d.join("shared")).expect("shared directory");
        let target = d.join("shared/x.wrela");
        std::fs::write(&target, "fn x() {}\n").expect("shared module");
        std::fs::set_permissions(&target, std::fs::Permissions::from_mode(0o600)).expect("mode");
        let link = d.join("game/x.wrela");
        std::os::unix::fs::symlink("../shared/x.wrela", &link).expect("link");

        write_atomic(&link, b"fn x() { }\n").expect("write through the link");
        assert!(std::fs::symlink_metadata(&link).expect("link").file_type().is_symlink());
        assert_eq!(std::fs::read(&target).expect("shared module"), b"fn x() { }\n");
        let mode = std::fs::metadata(&target).expect("shared module").permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[cfg(unix)]
    #[test]
    fn generated_paths_reject_symbolic_link_components() {
        use std::os::unix::fs::symlink;

        let d =
            std::env::temp_dir().join(format!("wrela-driver-output-link-{}", std::process::id()));
        let outside =
            std::env::temp_dir().join(format!("wrela-driver-output-out-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let _ = std::fs::remove_dir_all(&outside);
        std::fs::create_dir_all(&d).expect("output root");
        std::fs::create_dir_all(&outside).expect("outside");
        symlink(&outside, d.join("nested")).expect("symlink");
        assert!(ensure_no_symlink_path(&d, &d.join("nested/file")).is_err());
        assert!(ensure_no_symlink_path(&d, &d.join("ordinary/file")).is_ok());
        let _ = std::fs::remove_dir_all(d);
        let _ = std::fs::remove_dir_all(outside);
    }

    /// A symbolic link on any file's path refuses the whole write, before a file is written.
    #[cfg(unix)]
    #[test]
    fn a_write_with_a_linked_file_writes_nothing() {
        let d =
            std::env::temp_dir().join(format!("wrela-driver-write-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("output root");
        std::fs::write(d.join("victim"), "keep").expect("victim");
        std::os::unix::fs::symlink("victim", d.join("b.bin")).expect("symlink");
        let mut out = check(&d);
        out.files = vec![("a.bin".into(), vec![1]), ("b.bin".into(), vec![2])];
        let refused = out.write_to(&d).expect_err("a symbolic link");
        assert!(refused.to_string().contains("b.bin"), "{refused}");
        assert!(!d.join("a.bin").exists(), "nothing is written");
        assert_eq!(std::fs::read_to_string(d.join("victim")).expect("victim"), "keep");
        assert!(ensure_no_symlinks(&d, ["a.bin"]).is_ok());
        let _ = std::fs::remove_dir_all(d);
    }

    /// A module file that can't be read, or a file whose name can't be a module, is E0205.
    #[test]
    fn unreadable_module_files_are_e0205() {
        let d = std::env::temp_dir().join(format!("wrela-driver-read-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        std::fs::write(d.join("main.wrela"), "fn f() -> i32 {\n    1\n}\n").expect("write");
        std::fs::write(d.join("bad.wrela"), [0x66, 0x6e, 0xff, 0xfe]).expect("write");
        let out = check(&d);
        let codes: Vec<&str> = out.diagnostics.iter().map(|x| x.code.as_str()).collect();
        assert_eq!(codes, ["E0205"], "{:?}", out.diagnostics);
        assert!(out.diagnostics[0].message.contains("isn't valid UTF-8"));

        std::fs::remove_file(d.join("bad.wrela")).expect("remove");
        std::fs::write(d.join("my-module.wrela"), "").expect("write");
        let out = check(&d);
        let codes: Vec<&str> = out.diagnostics.iter().map(|x| x.code.as_str()).collect();
        assert_eq!(codes, ["E0205"], "{:?}", out.diagnostics);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A manifest that doesn't read as text is an error, not an absent, empty manifest.
    #[test]
    fn unreadable_manifest_is_e0205() {
        let d = std::env::temp_dir().join(format!("wrela-driver-manifest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        std::fs::write(
            d.join("main.wrela"),
            "pub fn frame(time: f32, width: u32, height: u32) {}\n",
        )
        .expect("write");
        std::fs::write(d.join("wrela.toml"), [0xff, 0xfe]).expect("write");

        let out = check(&d);
        let errors: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).collect();
        assert_eq!(errors.len(), 1, "{:?}", out.diagnostics);
        assert_eq!(errors[0].code.as_str(), "E0205");
        assert!(errors[0].message.contains("can't read `wrela.toml`"));

        std::fs::remove_file(d.join("wrela.toml")).expect("remove manifest");
        std::fs::create_dir(d.join("wrela.toml")).expect("manifest directory");
        let out = check(&d);
        let errors: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).collect();
        assert_eq!(errors.len(), 1, "{:?}", out.diagnostics);
        assert_eq!(errors[0].code.as_str(), "E0205");
        assert!(errors[0].message.contains("isn't a regular file"));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A manifest entry whose symbolic-link target is missing is not an absent manifest.
    #[cfg(unix)]
    #[test]
    fn dangling_manifest_link_is_e0205() {
        let d =
            std::env::temp_dir().join(format!("wrela-driver-manifest-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        std::fs::write(
            d.join("main.wrela"),
            "pub fn frame(time: f32, width: u32, height: u32) {}\n",
        )
        .expect("write");
        std::os::unix::fs::symlink("missing.toml", d.join("wrela.toml")).expect("symlink");

        let out = check(&d);
        let errors: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).collect();
        assert_eq!(errors.len(), 1, "{:?}", out.diagnostics);
        assert_eq!(errors[0].code.as_str(), "E0205");
        assert!(errors[0].message.contains("can't read `wrela.toml`"));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A computed constant that can never return reports its panic even when its type has no
    /// possible values. Its result slot still needs a harmless placeholder during evaluation.
    #[test]
    fn panicking_constant_of_empty_enum_is_e0704() {
        let d =
            std::env::temp_dir().join(format!("wrela-driver-empty-enum-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        std::fs::write(
            d.join("main.wrela"),
            concat!(
                "enum Never {}\n\n",
                "pub const IMPOSSIBLE: Never = never()\n\n",
                "fn never() -> Never {\n",
                "    panic(\"no value\")\n",
                "}\n",
            ),
        )
        .expect("write");

        let out = check(&d);
        let errors: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).collect();
        assert_eq!(errors.len(), 1, "{:?}", out.diagnostics);
        assert_eq!(errors[0].code.as_str(), "E0704");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// The codes `check` reports for a package of these files.
    fn codes_of(name: &str, files: &[(&str, &str)]) -> Vec<&'static str> {
        let d = std::env::temp_dir().join(format!("wrela-driver-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        for (file, text) in files {
            std::fs::write(d.join(file), text).expect("write");
        }
        let out = check(&d);
        let _ = std::fs::remove_dir_all(&d);
        out.diagnostics.iter().map(|x| x.code.as_str()).collect()
    }

    /// A pipe named like a module would block a read forever: it's refused (E0205).
    #[cfg(unix)]
    #[test]
    fn a_pipe_is_no_module() {
        let d = std::env::temp_dir().join(format!("wrela-driver-pipe-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("temp dir");
        std::fs::write(
            d.join("main.wrela"),
            "pub fn frame(time: f32, width: u32, height: u32) {}\n",
        )
        .expect("write");
        let made = std::process::Command::new("mkfifo").arg(d.join("pipe.wrela")).status();
        if made.is_ok_and(|s| s.success()) {
            let out = check(&d);
            let codes: Vec<&str> = out.diagnostics.iter().map(|x| x.code.as_str()).collect();
            assert_eq!(codes, ["E0205"], "{:?}", out.diagnostics);
        }
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A main.wrela with no items has no `frame` either (E0703); `Main.wrela` instead of it
    /// makes a library, which is likely a mistake (W0003).
    #[test]
    fn a_program_without_frame_is_e0703() {
        assert_eq!(codes_of("empty", &[("main.wrela", "")]), ["E0703"]);
        assert_eq!(codes_of("uses", &[("main.wrela", "use std::gpu::buffer\n")]), ["E0703"]);
        let upper = codes_of("upper", &[("Main.wrela", "pub fn f() -> i32 {\n    1\n}\n")]);
        assert_eq!(upper, ["E0802"]);
    }
}
