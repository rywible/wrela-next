//! `wrela daemon`: persistent local compiler daemon listening on a Unix domain socket
//! (`~/.wrela/daemon-<cwd-hash>.sock`). Keeps the allocator, in-memory `inline_cpu` cache,
//! and build-input fingerprints hot across edits so warm incremental builds and tests finish
//! in hundreds of milliseconds and emit exact delta file lists for `wrela-host --serve`.

use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime};

pub fn run(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!(
            "usage:\n  wrela daemon start [--socket PATH] [--idle-mins N]\n  wrela daemon status [--socket PATH]\n  wrela daemon trim [--socket PATH] [--soft]\n  wrela daemon stop [--socket PATH]\n  wrela daemon build <package-dir> [-o <dir>] [--target webgpu] [--set K=V]... [--tally] [--exact] [--debug] [--trusted-shaders] [--budget FILE] [--json]\n  wrela daemon check <package-dir> [--json]\n  wrela daemon test <package-dir> [filter] [--no-cache] [--json]"
        );
        return ExitCode::from(2);
    };
    let rest = &args[1..];
    match sub {
        "--serve-internal" => serve_internal(rest),
        "start" => cmd_start(rest),
        "status" => cmd_status(rest),
        "trim" => cmd_trim(rest),
        "stop" => cmd_stop(rest),
        "build" => cmd_rpc_build(rest),
        "check" => cmd_rpc_check(rest),
        "test" => cmd_rpc_test(rest),
        _ => crate::unknown(sub),
    }
}

fn default_socket_path() -> PathBuf {
    if let Ok(p) = std::env::var("WRELA_DAEMON_SOCK")
        && !p.is_empty()
    {
        return PathBuf::from(p);
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".into());
    PathBuf::from(home).join(".wrela").join("daemon.sock")
}

#[cfg(unix)]
fn meta_ino(meta: &std::fs::Metadata) -> u64 {
    use std::os::unix::fs::MetadataExt;
    meta.ino()
}

#[cfg(not(unix))]
fn meta_ino(_meta: &std::fs::Metadata) -> u64 {
    0
}

fn meta_mtime_ns(meta: &std::fs::Metadata) -> u128 {
    meta.modified()
        .ok()
        .and_then(|t| t.duration_since(SystemTime::UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos())
}

/// Fast `stat()` identity of the current `wrela` binary (sub-millisecond, avoiding a 42 MiB
/// SHA-256 read on every client invocation).
fn exe_stat_stamp() -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    let canon = std::fs::canonicalize(&exe).unwrap_or(exe);
    let meta = std::fs::metadata(&canon).ok()?;
    Some(format!("{}|{}|{}|{}", canon.display(), meta.len(), meta_mtime_ns(&meta), meta_ino(&meta)))
}

/// Fast `stat()` digest of the checkout's `lib/std` tree (or empty string outside a checkout).
/// Because `STD_SOURCES` and `std_parsed()` are process-lifetime caches loaded once at daemon
/// startup, clients verify this stamp against the running daemon and auto-restart it whenever
/// `lib/std` changes.
fn std_tree_stamp() -> String {
    let Some(std_dir) = wrela_diag::checkout().map(|r| r.join("lib").join("std")) else {
        return String::new();
    };
    if !std_dir.is_dir() {
        return String::new();
    }
    let mut entries: Vec<(PathBuf, u64, u128, u64)> = Vec::new();
    let mut stack = vec![std::fs::canonicalize(&std_dir).unwrap_or(std_dir)];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for ent in rd.flatten() {
            let p = ent.path();
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_dir() {
                if p.file_name().and_then(|x| x.to_str()).is_some_and(|n| !n.starts_with('.')) {
                    stack.push(p);
                }
            } else if (ft.is_file() || ft.is_symlink())
                && p.extension().and_then(|x| x.to_str()) == Some("wrela")
            {
                let meta = if ft.is_symlink() { std::fs::metadata(&p) } else { ent.metadata() };
                if let Ok(meta) = meta
                    && meta.is_file()
                {
                    entries.push((p, meta.len(), meta_mtime_ns(&meta), meta_ino(&meta)));
                }
            }
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Sha256::new();
    for (p, len, mtime, ino) in entries {
        let s = p.as_os_str().as_encoded_bytes();
        h.update((s.len() as u32).to_le_bytes());
        h.update(s);
        h.update(len.to_le_bytes());
        h.update(mtime.to_le_bytes());
        h.update(ino.to_le_bytes());
    }
    hex_encode_32(&h.finalize().into())
}

fn parse_sock_and_idle(args: &[String]) -> (PathBuf, u64) {
    let mut sock = default_socket_path();
    let mut idle_mins = 30u64;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--socket" => {
                if let Some(p) = it.next() {
                    sock = PathBuf::from(p);
                }
            }
            "--idle-mins" => {
                if let Some(n) = it.next().and_then(|s| s.parse().ok()) {
                    idle_mins = n;
                }
            }
            _ => {}
        }
    }
    (sock, idle_mins)
}

fn rpc_call(sock: &Path, req: &serde_json::Value) -> std::io::Result<serde_json::Value> {
    let mut stream = UnixStream::connect(sock)?;
    stream.set_read_timeout(Some(Duration::from_secs(300)))?;
    let mut line = req.to_string();
    line.push('\n');
    stream.write_all(line.as_bytes())?;
    stream.flush()?;
    let mut reader = BufReader::new(stream);
    let mut resp = String::new();
    reader.read_line(&mut resp)?;
    serde_json::from_str(&resp).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

fn ping_matches_exe(sock: &Path) -> bool {
    let want_stamp = exe_stat_stamp();
    let req = if want_stamp.is_some() {
        serde_json::json!({"op": "ping", "fast": true})
    } else {
        serde_json::json!({"op": "ping"})
    };
    let Ok(v) = rpc_call(sock, &req) else {
        return false;
    };
    if v.get("ok").and_then(|x| x.as_bool()) != Some(true) {
        return false;
    }
    let want_std = std_tree_stamp();
    if v.get("std_stamp").and_then(|x| x.as_str()) != Some(want_std.as_str()) {
        return false;
    }
    if let Some(want_stamp) = want_stamp
        && let Some(got_stamp) = v.get("exe_stamp").and_then(|x| x.as_str())
    {
        return want_stamp == got_stamp;
    }
    let want = wrela_driver::exe_sha256_hex();
    let got = v.get("exe_hash").and_then(|x| x.as_str()).map(String::from);
    want.is_none() || want == got
}

struct StartLock(PathBuf);

impl Drop for StartLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn acquire_start_lock(sock: &Path) -> Option<StartLock> {
    let lock = sock.with_extension("lock");
    if let Some(parent) = lock.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&lock) {
            Ok(mut f) => {
                let _ = writeln!(f, "{}", std::process::id());
                return Some(StartLock(lock));
            }
            Err(_) => {
                // Remove stale lock older than 15 s (e.g. crashed starter).
                if let Ok(m) = std::fs::metadata(&lock)
                    && m.modified()
                        .ok()
                        .and_then(|t| t.elapsed().ok())
                        .is_some_and(|age| age > Duration::from_secs(15))
                {
                    let _ = std::fs::remove_file(&lock);
                    continue;
                }
                if Instant::now() >= deadline {
                    return None;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
        }
    }
}

fn ensure_running(sock: &Path, idle_mins: u64) -> Result<(), String> {
    if ping_matches_exe(sock) {
        return Ok(());
    }
    let _guard = acquire_start_lock(sock);
    // Re-check under the startup lock in case a sibling client just spawned it.
    if ping_matches_exe(sock) {
        return Ok(());
    }
    // If a stale daemon from an older binary is still running, shut it down cleanly first.
    if rpc_call(sock, &serde_json::json!({"op": "ping", "fast": true})).is_ok() {
        let _ = rpc_call(sock, &serde_json::json!({"op": "shutdown"}));
        for _ in 0..200 {
            if !sock.exists() {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    if let Some(parent) = sock.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = std::fs::remove_file(sock);
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let log_path = sock.with_extension("log");
    let log_file =
        std::fs::File::create(&log_path).map(Stdio::from).unwrap_or_else(|_| Stdio::null());
    let log_err = std::fs::OpenOptions::new()
        .append(true)
        .open(&log_path)
        .map(Stdio::from)
        .unwrap_or_else(|_| Stdio::null());
    let mut cmd = Command::new(exe);
    cmd.args([
        "daemon",
        "--serve-internal",
        "--socket",
        &sock.to_string_lossy(),
        "--idle-mins",
        &idle_mins.to_string(),
    ])
    .stdin(Stdio::null())
    .stdout(log_file)
    .stderr(log_err);
    // Promptly return freed OS pages from mimalloc so long-lived daemons do not retain multi-GiB
    // arenas or push concurrent agent sessions into swap on low-RAM laptops.
    for (k, v) in [
        ("MIMALLOC_PURGE_DELAY", "0"),
        ("MIMALLOC_PURGE_DECOMMITS", "1"),
        ("MIMALLOC_ARENA_EAGER_COMMIT", "0"),
        ("MIMALLOC_ALLOW_LARGE_OS_PAGES", "0"),
        ("MIMALLOC_ABANDONED_PAGE_PURGE", "1"),
    ] {
        if std::env::var_os(k).is_none() {
            cmd.env(k, v);
        }
    }
    if std::env::var_os("WRELA_BUILD_THREADS").is_none() && wrela_host::low_ram_machine() {
        let cores = std::thread::available_parallelism().map_or(2, |n| n.get());
        let threads = (cores / 2).clamp(2, 6);
        cmd.env("WRELA_BUILD_THREADS", threads.to_string());
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            cmd.env("RAYON_NUM_THREADS", threads.to_string());
        }
    }
    cmd.spawn().map_err(|e| format!("failed to spawn wrela daemon: {e}"))?;

    let mut wait_ms = 2u64;
    let deadline = Instant::now() + Duration::from_millis(2500);
    while Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(wait_ms));
        if ping_matches_exe(sock) {
            return Ok(());
        }
        wait_ms = (wait_ms * 2).min(20);
    }
    Err(format!("wrela daemon did not become ready at {}", sock.display()))
}

fn cmd_start(args: &[String]) -> ExitCode {
    let (sock, idle_mins) = parse_sock_and_idle(args);
    match ensure_running(&sock, idle_mins) {
        Ok(()) => {
            println!("wrela daemon ready at {}", sock.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}

fn cmd_status(args: &[String]) -> ExitCode {
    let (sock, _) = parse_sock_and_idle(args);
    match rpc_call(&sock, &serde_json::json!({"op": "ping"})) {
        Ok(v) => {
            println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default());
            ExitCode::SUCCESS
        }
        Err(_) => {
            println!("stopped ({})", sock.display());
            ExitCode::from(1)
        }
    }
}

fn cmd_trim(args: &[String]) -> ExitCode {
    let (sock, _) = parse_sock_and_idle(args);
    let soft = args.iter().any(|a| a == "--soft");
    match rpc_call(&sock, &serde_json::json!({"op": "trim", "aggressive": !soft})) {
        Ok(v) => {
            println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default());
            ExitCode::SUCCESS
        }
        Err(_) => {
            println!("stopped ({})", sock.display());
            ExitCode::from(1)
        }
    }
}

fn cmd_stop(args: &[String]) -> ExitCode {
    let (sock, _) = parse_sock_and_idle(args);
    match rpc_call(&sock, &serde_json::json!({"op": "shutdown"})) {
        Ok(_) => {
            println!("stopped {}", sock.display());
            ExitCode::SUCCESS
        }
        Err(_) => {
            let _ = std::fs::remove_file(&sock);
            println!("already stopped ({})", sock.display());
            ExitCode::SUCCESS
        }
    }
}

fn cmd_rpc_build(args: &[String]) -> ExitCode {
    let sock = default_socket_path();
    let parsed = match crate::package_args(args, true) {
        Ok(a) => a,
        Err(code) => return code,
    };
    if let Err(e) = ensure_running(&sock, 30) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let dir = std::fs::canonicalize(&parsed.dir).unwrap_or(parsed.dir.clone());
    let out = parsed.out.unwrap_or_else(|| dir.join("build"));
    let out =
        if out.is_absolute() { out } else { std::env::current_dir().unwrap_or_default().join(out) };
    let optimize = parsed.optimize.map(|l| match l {
        wrela_driver::optimize::Level::Size => "size",
        wrela_driver::optimize::Level::Speed => "speed",
    });
    let req = serde_json::json!({
        "op": "build",
        "dir": dir.to_string_lossy(),
        "out": out.to_string_lossy(),
        "target": parsed.target.map(|t| t.name()),
        "set": parsed.set,
        "debug": parsed.debug,
        "testing": parsed.testing,
        "optimize": optimize,
        "lift": parsed.lift,
        "relaxed_simd": parsed.relaxed_simd,
        "exact": parsed.exact,
        "tally": parsed.tally,
        "trusted_shaders": parsed.trusted_shaders,
        "budget": parsed.budget.map(|p| {
            if p.is_absolute() { p } else { std::env::current_dir().unwrap_or_default().join(p) }
                .to_string_lossy()
                .into_owned()
        }),
    });
    let resp = match rpc_call(&sock, &req) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: daemon RPC failed: {e}");
            return ExitCode::from(2);
        }
    };
    if parsed.json {
        println!("{}", resp);
    } else {
        if let Some(errs) = resp.get("stderr").and_then(|s| s.as_str())
            && !errs.is_empty()
        {
            eprint!("{errs}");
        }
        if resp.get("ok").and_then(|v| v.as_bool()) == Some(true) {
            let ms = resp.get("elapsed_ms").and_then(|v| v.as_f64()).unwrap_or(0.0);
            let files = resp.get("files").and_then(|v| v.as_u64()).unwrap_or(0);
            let changed = resp.get("changed").and_then(|v| v.as_array()).map_or(0, Vec::len);
            let hit = resp.get("fast_hit").and_then(|v| v.as_bool()).unwrap_or(false);
            let tag = if hit { " [unchanged]" } else { "" };
            eprintln!(
                "daemon built {} ({files} files, {changed} changed, {ms:.1} ms{tag})",
                out.display()
            );
            if let Some(t) = resp.get("times").and_then(|v| v.as_str())
                && !t.is_empty()
            {
                eprintln!("  took: {t}");
            }
        }
    }
    if resp.get("ok").and_then(|v| v.as_bool()) == Some(true) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(resp.get("exit_code").and_then(|v| v.as_u64()).unwrap_or(1) as u8)
    }
}

fn cmd_rpc_check(args: &[String]) -> ExitCode {
    let sock = default_socket_path();
    let parsed = match crate::package_args(args, false) {
        Ok(a) => a,
        Err(code) => return code,
    };
    if let Err(e) = ensure_running(&sock, 30) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let dir = std::fs::canonicalize(&parsed.dir).unwrap_or(parsed.dir.clone());
    let resp =
        match rpc_call(&sock, &serde_json::json!({"op": "check", "dir": dir.to_string_lossy()})) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: daemon RPC failed: {e}");
                return ExitCode::from(2);
            }
        };
    if parsed.json {
        println!("{resp}");
    } else if let Some(s) = resp.get("stderr").and_then(|v| v.as_str()) {
        eprint!("{s}");
    }
    if resp.get("ok").and_then(|v| v.as_bool()) == Some(true) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn cmd_rpc_test(args: &[String]) -> ExitCode {
    let sock = default_socket_path();
    let mut dir = None;
    let mut filter = None;
    let mut no_cache = false;
    let mut json = false;
    for a in args {
        match a.as_str() {
            "--no-cache" => no_cache = true,
            "--json" => json = true,
            _ if a.starts_with('-') => return crate::unknown(a),
            _ if dir.is_none() => dir = Some(PathBuf::from(a)),
            _ if filter.is_none() => filter = Some(a.clone()),
            _ => return crate::unknown(a),
        }
    }
    let Some(dir) = dir else { return crate::usage() };
    if let Err(e) = ensure_running(&sock, 30) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let dir = std::fs::canonicalize(&dir).unwrap_or(dir);
    let resp = match rpc_call(
        &sock,
        &serde_json::json!({
            "op": "test",
            "dir": dir.to_string_lossy(),
            "filter": filter,
            "no_cache": no_cache,
        }),
    ) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: daemon RPC failed: {e}");
            return ExitCode::from(2);
        }
    };
    if json {
        println!("{resp}");
    } else {
        if let Some(out) = resp.get("stdout").and_then(|v| v.as_str()) {
            print!("{out}");
        }
        if let Some(err) = resp.get("stderr").and_then(|v| v.as_str()) {
            eprint!("{err}");
        }
    }
    if resp.get("ok").and_then(|v| v.as_bool()) == Some(true) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// Extracts quoted `path = "..."` or `path = '...'` dependency targets from a `wrela.toml` line,
/// requiring `path` to be a standalone key token (never matching e.g. `my_path`).
fn extract_toml_path_dep(line: &str) -> Option<&str> {
    let line = line.split('#').next()?.trim();
    let bytes = line.as_bytes();
    let mut idx = 0;
    while let Some(rel) = line[idx..].find("path") {
        let pos = idx + rel;
        let before_ok = pos == 0
            || matches!(bytes[pos - 1], b' ' | b'\t' | b'{' | b',');
        let after_pos = pos + 4;
        let after_ok = after_pos < bytes.len()
            && matches!(bytes[after_pos], b' ' | b'\t' | b'=');
        if before_ok && after_ok {
            let rest = line[after_pos..].trim_start();
            if let Some(after_eq) = rest.strip_prefix('=') {
                let val = after_eq.trim_start();
                for quote in ['"', '\''] {
                    if let Some(stripped) = val.strip_prefix(quote)
                        && let Some(end) = stripped.find(quote)
                    {
                        return Some(&stripped[..end]);
                    }
                }
            }
        }
        idx = after_pos;
    }
    None
}

/// Collects `pkg_dir`, its transitive `[dependencies]` path targets from `wrela.toml`, and any
/// workspace `lib/std` directory so dependency edits always bust while unrelated sibling/downstream
/// packages stay memoized.
fn package_stat_roots(pkg_dir: &Path) -> Vec<PathBuf> {
    let mut visited: Vec<PathBuf> = Vec::new();
    let mut queue: Vec<PathBuf> =
        vec![std::fs::canonicalize(pkg_dir).unwrap_or_else(|_| pkg_dir.to_path_buf())];
    // Include workspace `lib/std` if we are inside a checkout so std edits always bust.
    let mut cur = pkg_dir;
    while let Some(p) = cur.parent() {
        let std_dir = p.join("lib").join("std");
        if std_dir.is_dir() {
            queue.push(std::fs::canonicalize(&std_dir).unwrap_or(std_dir));
            break;
        }
        cur = p;
    }
    while let Some(d) = queue.pop() {
        if visited.contains(&d) {
            continue;
        }
        visited.push(d.clone());
        let toml_path = d.join("wrela.toml");
        if let Ok(text) = std::fs::read_to_string(&toml_path) {
            for line in text.lines() {
                if let Some(rel) = extract_toml_path_dep(line) {
                    let dep = d.join(rel);
                    if dep.is_dir() {
                        queue.push(std::fs::canonicalize(&dep).unwrap_or(dep));
                    }
                }
            }
        }
    }
    visited
}

type StatEntry = (PathBuf, u64, u128, u64);

fn collect_root_stat_entries(root: &Path) -> Vec<StatEntry> {
    let mut entries: Vec<StatEntry> = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for ent in rd.flatten() {
            let p = ent.path();
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_dir() {
                if let Some(n) = p.file_name().and_then(|x| x.to_str())
                    && !n.starts_with('.')
                    && n != "build"
                    && n != "target"
                    && n != "results"
                    && n != "node_modules"
                {
                    stack.push(p);
                }
            } else if ft.is_file() || ft.is_symlink() {
                if p.file_name().and_then(|x| x.to_str()).is_some_and(|n| n.starts_with('.')) {
                    continue;
                }
                let meta = if ft.is_symlink() { std::fs::metadata(&p) } else { ent.metadata() };
                if let Ok(meta) = meta
                    && meta.is_file()
                {
                    entries.push((p, meta.len(), meta_mtime_ns(&meta), meta_ino(&meta)));
                }
            }
        }
    }
    entries
}

/// Fast recursive stat fingerprint of all source and embedded/test asset files under `pkg_dir`
/// and its transitive package dependencies (excluding hidden and output directories).
fn stat_tree_digest(pkg_dir: &Path) -> [u8; 32] {
    let mut cache = HashMap::new();
    stat_tree_digest_cached(pkg_dir, &mut cache)
}

fn stat_tree_digest_cached(
    pkg_dir: &Path,
    root_cache: &mut HashMap<PathBuf, Vec<StatEntry>>,
) -> [u8; 32] {
    let roots = package_stat_roots(pkg_dir);
    let mut entries: Vec<&StatEntry> = Vec::new();
    for root in &roots {
        root_cache.entry(root.clone()).or_insert_with(|| collect_root_stat_entries(root));
    }
    for root in &roots {
        if let Some(list) = root_cache.get(root) {
            entries.extend(list.iter());
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Sha256::new();
    h.update(b"wrelatree\x00\x02");
    for (p, len, mtime, ino) in entries {
        let s = p.as_os_str().as_encoded_bytes();
        h.update((s.len() as u32).to_le_bytes());
        h.update(s);
        h.update(len.to_le_bytes());
        h.update(mtime.to_le_bytes());
        h.update(ino.to_le_bytes());
    }
    h.finalize().into()
}

struct CachedBuildRecord {
    tree_hash: [u8; 32],
    out_stamp: [u8; 32],
    files: usize,
    times: String,
    stderr: String,
}

struct CachedTestRecord {
    tree_hash: [u8; 32],
    passed: usize,
    failed: usize,
    stdout: String,
    stderr: String,
    ok: bool,
}

struct CachedCheckRecord {
    tree_hash: [u8; 32],
    errors: usize,
    stderr: String,
    ok: bool,
}

const MAX_MEMO_ENTRIES: usize = 64;

struct DaemonMemo {
    builds: HashMap<String, CachedBuildRecord>,
    tests: HashMap<String, CachedTestRecord>,
    checks: HashMap<String, CachedCheckRecord>,
}

fn hex_encode_32(b: &[u8; 32]) -> String {
    let mut out = String::with_capacity(64);
    for byte in b {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

fn hex_decode_32(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, chunk) in s.as_bytes().chunks_exact(2).enumerate() {
        let hi = (chunk[0] as char).to_digit(16)? as u8;
        let lo = (chunk[1] as char).to_digit(16)? as u8;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

fn memo_file_path(sock: &Path) -> PathBuf {
    sock.with_extension("memo.json")
}

fn load_disk_memo(
    path: &Path,
    expected_exe_stamp: Option<&str>,
    expected_std_stamp: &str,
) -> DaemonMemo {
    let mut memo =
        DaemonMemo { builds: HashMap::new(), tests: HashMap::new(), checks: HashMap::new() };
    let Some(want_stamp) = expected_exe_stamp else { return memo };
    let Ok(text) = std::fs::read_to_string(path) else { return memo };
    let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else { return memo };
    if v.get("version").and_then(|x| x.as_u64()) != Some(2)
        || v.get("exe_stamp").and_then(|x| x.as_str()) != Some(want_stamp)
        || v.get("std_stamp").and_then(|x| x.as_str()) != Some(expected_std_stamp)
    {
        return memo;
    }
    if let Some(builds) = v.get("builds").and_then(|x| x.as_object()) {
        for (k, rec) in builds.iter().take(MAX_MEMO_ENTRIES) {
            if let Some(th) = rec.get("tree_hash").and_then(|x| x.as_str()).and_then(hex_decode_32)
                && let Some(os) =
                    rec.get("out_stamp").and_then(|x| x.as_str()).and_then(hex_decode_32)
                && let Some(files) = rec.get("files").and_then(|x| x.as_u64())
                && let Some(times) = rec.get("times").and_then(|x| x.as_str())
            {
                let stderr = rec.get("stderr").and_then(|x| x.as_str()).unwrap_or("").to_string();
                memo.builds.insert(
                    k.clone(),
                    CachedBuildRecord {
                        tree_hash: th,
                        out_stamp: os,
                        files: files as usize,
                        times: times.to_string(),
                        stderr,
                    },
                );
            }
        }
    }
    if let Some(tests) = v.get("tests").and_then(|x| x.as_object()) {
        for (k, rec) in tests.iter().take(MAX_MEMO_ENTRIES) {
            if let Some(th) = rec.get("tree_hash").and_then(|x| x.as_str()).and_then(hex_decode_32)
                && let Some(passed) = rec.get("passed").and_then(|x| x.as_u64())
                && let Some(failed) = rec.get("failed").and_then(|x| x.as_u64())
                && let Some(stdout) = rec.get("stdout").and_then(|x| x.as_str())
                && let Some(stderr) = rec.get("stderr").and_then(|x| x.as_str())
                && let Some(ok) = rec.get("ok").and_then(|x| x.as_bool())
            {
                memo.tests.insert(
                    k.clone(),
                    CachedTestRecord {
                        tree_hash: th,
                        passed: passed as usize,
                        failed: failed as usize,
                        stdout: stdout.to_string(),
                        stderr: stderr.to_string(),
                        ok,
                    },
                );
            }
        }
    }
    if let Some(checks) = v.get("checks").and_then(|x| x.as_object()) {
        for (k, rec) in checks.iter().take(MAX_MEMO_ENTRIES) {
            if let Some(th) = rec.get("tree_hash").and_then(|x| x.as_str()).and_then(hex_decode_32)
                && let Some(errors) = rec.get("errors").and_then(|x| x.as_u64())
                && let Some(stderr) = rec.get("stderr").and_then(|x| x.as_str())
                && let Some(ok) = rec.get("ok").and_then(|x| x.as_bool())
            {
                memo.checks.insert(
                    k.clone(),
                    CachedCheckRecord {
                        tree_hash: th,
                        errors: errors as usize,
                        stderr: stderr.to_string(),
                        ok,
                    },
                );
            }
        }
    }
    memo
}

fn save_disk_memo(
    path: &Path,
    exe_stamp: Option<&str>,
    std_stamp: &str,
    memo: &DaemonMemo,
) {
    let Some(stamp) = exe_stamp else { return };
    let mut builds = serde_json::Map::with_capacity(memo.builds.len());
    for (k, r) in &memo.builds {
        builds.insert(
            k.clone(),
            serde_json::json!({
                "tree_hash": hex_encode_32(&r.tree_hash),
                "out_stamp": hex_encode_32(&r.out_stamp),
                "files": r.files,
                "times": r.times,
                "stderr": r.stderr,
            }),
        );
    }
    let mut tests = serde_json::Map::with_capacity(memo.tests.len());
    for (k, r) in &memo.tests {
        tests.insert(
            k.clone(),
            serde_json::json!({
                "tree_hash": hex_encode_32(&r.tree_hash),
                "passed": r.passed,
                "failed": r.failed,
                "stdout": r.stdout,
                "stderr": r.stderr,
                "ok": r.ok,
            }),
        );
    }
    let mut checks = serde_json::Map::with_capacity(memo.checks.len());
    for (k, r) in &memo.checks {
        checks.insert(
            k.clone(),
            serde_json::json!({
                "tree_hash": hex_encode_32(&r.tree_hash),
                "errors": r.errors,
                "stderr": r.stderr,
                "ok": r.ok,
            }),
        );
    }
    let payload = serde_json::json!({
        "version": 2,
        "exe_stamp": stamp,
        "std_stamp": std_stamp,
        "builds": builds,
        "tests": tests,
        "checks": checks,
    });
    let tmp = PathBuf::from(format!("{}.{}.tmp", path.display(), std::process::id()));
    if std::fs::write(&tmp, payload.to_string()).is_ok() && std::fs::rename(&tmp, path).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

const NO_RSS: u64 = u64::MAX;

struct DaemonState {
    started: Instant,
    sock: PathBuf,
    exe_stamp: Option<String>,
    std_stamp: String,
    exe_hash: OnceLock<Option<String>>,
    memo_path: PathBuf,
    soft_rss_mb: u64,
    requests: AtomicU64,
    active_jobs: AtomicUsize,
    cached_builds: AtomicUsize,
    cached_tests: AtomicUsize,
    last_activity_ms: AtomicU64,
    cached_rss_mb: AtomicU64,
    cached_mem_total_mb: AtomicU64,
    cached_mem_avail_mb: AtomicU64,
    trimmed_level: AtomicU8,
    shutdown: AtomicBool,
    memo: Mutex<DaemonMemo>,
}

impl DaemonState {
    fn refresh_mem_stats(&self) -> (u64, u64) {
        let rss = wrela_host::process_rss_mb();
        self.cached_rss_mb.store(rss.unwrap_or(NO_RSS), Ordering::Relaxed);
        let mem = wrela_host::system_memory_mb();
        self.cached_mem_total_mb.store(mem.map_or(NO_RSS, |(t, _)| t), Ordering::Relaxed);
        self.cached_mem_avail_mb.store(mem.map_or(NO_RSS, |(_, a)| a), Ordering::Relaxed);
        (rss.unwrap_or(0), mem.map_or(u64::MAX, |(_, a)| a))
    }

    fn rss_opt(&self) -> Option<u64> {
        let v = self.cached_rss_mb.load(Ordering::Relaxed);
        (v != NO_RSS).then_some(v)
    }

    fn mem_total_opt(&self) -> Option<u64> {
        let v = self.cached_mem_total_mb.load(Ordering::Relaxed);
        (v != NO_RSS).then_some(v)
    }

    fn mem_avail_opt(&self) -> Option<u64> {
        let v = self.cached_mem_avail_mb.load(Ordering::Relaxed);
        (v != NO_RSS).then_some(v)
    }

    fn wake_accept(&self) {
        let _ = UnixStream::connect(&self.sock);
    }
}

fn cache_counts_json() -> serde_json::Value {
    let c = wrela_driver::ram_cache_counts();
    serde_json::json!({
        "parse": c.parse,
        "sema_fn": c.sema_fn,
        "inline_fn": c.inline_fn,
        "cpu_ir": c.cpu_ir,
        "pre_lower": c.pre_lower,
        "pipeline": c.pipeline,
        "wasm": c.wasm,
        "consts": c.consts,
        "tests": c.tests,
    })
}

fn maybe_trim_after_job(state: &DaemonState) {
    let soft_rss_mb = state.soft_rss_mb;
    let (rss, avail) = state.refresh_mem_stats();
    if rss > soft_rss_mb || avail < 2_560 {
        // Tier 1: drop disk-backed/redundant caches and LRU-trim sema_fn while keeping the
        // active build's cpu_phase, pre_lower, consts, and wasm hot for fast shader edits.
        wrela_driver::trim_ram_caches_level(wrela_driver::TrimLevel::KeepHotEdit);
        state.trimmed_level.store(1, Ordering::Relaxed);
        let (rss_after, _) = state.refresh_mem_stats();
        if rss_after > soft_rss_mb.saturating_mul(115) / 100 || avail < 2_048 {
            wrela_driver::trim_ram_caches_level(wrela_driver::TrimLevel::DropHeavy);
            state.trimmed_level.store(2, Ordering::Relaxed);
            let (rss_after2, _) = state.refresh_mem_stats();
            if rss_after2 > soft_rss_mb.saturating_mul(135) / 100 || avail < 1_536 {
                wrela_driver::trim_ram_caches_level(wrela_driver::TrimLevel::All);
                state.trimmed_level.store(3, Ordering::Relaxed);
                let _ = state.refresh_mem_stats();
            }
        }
    }
}

fn serve_internal(args: &[String]) -> ExitCode {
    let (sock, idle_mins) = parse_sock_and_idle(args);
    if let Some(parent) = sock.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = std::fs::remove_file(&sock);
    let listener = match UnixListener::bind(&sock) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("error: bind {}: {e}", sock.display());
            return ExitCode::from(1);
        }
    };
    let my_sock_ino = std::fs::symlink_metadata(&sock).ok().map(|m| meta_ino(&m));

    let low_ram = wrela_host::low_ram_machine();
    let default_soft_rss = if low_ram { 300u64 } else { 512u64 };
    let soft_rss_mb = std::env::var("WRELA_DAEMON_MAX_MB")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&n| n >= 128)
        .unwrap_or(default_soft_rss);
    let trim_idle_ms = std::env::var("WRELA_DAEMON_TRIM_IDLE_SECS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&n| n >= 15)
        .unwrap_or(if low_ram { 90 } else { 300 })
        * 1000;

    let exe_stamp = exe_stat_stamp();
    let std_stamp = std_tree_stamp();
    let memo_path = memo_file_path(&sock);
    let initial_memo = load_disk_memo(&memo_path, exe_stamp.as_deref(), &std_stamp);
    let initial_builds = initial_memo.builds.len();
    let initial_tests = initial_memo.tests.len();

    let state = Arc::new(DaemonState {
        started: Instant::now(),
        sock: sock.clone(),
        exe_stamp,
        std_stamp,
        exe_hash: OnceLock::new(),
        memo_path,
        soft_rss_mb,
        requests: AtomicU64::new(0),
        active_jobs: AtomicUsize::new(0),
        cached_builds: AtomicUsize::new(initial_builds),
        cached_tests: AtomicUsize::new(initial_tests),
        last_activity_ms: AtomicU64::new(0),
        cached_rss_mb: AtomicU64::new(NO_RSS),
        cached_mem_total_mb: AtomicU64::new(NO_RSS),
        cached_mem_avail_mb: AtomicU64::new(NO_RSS),
        trimmed_level: AtomicU8::new(0),
        shutdown: AtomicBool::new(false),
        memo: Mutex::new(initial_memo),
    });
    let idle_limit_ms = idle_mins.max(1) * 60 * 1000;

    // Warm exe_hash and initial RSS/memory stats in the background so startup and pings never
    // block on 42 MiB SHA-256 hashing or macOS `footprint -p`.
    let bg = Arc::clone(&state);
    let _ = std::thread::Builder::new().name("wrela-watchdog".into()).spawn(move || {
        let _ = bg.exe_hash.set(wrela_driver::exe_sha256_hex());
        let _ = bg.refresh_mem_stats();
        let mut last_mem_check = Instant::now();
        while !bg.shutdown.load(Ordering::Acquire) {
            std::thread::sleep(Duration::from_secs(1));
            if bg.shutdown.load(Ordering::Acquire) {
                break;
            }
            let now_ms = bg.started.elapsed().as_millis() as u64;
            let last_ms = bg.last_activity_ms.load(Ordering::Relaxed);
            let idle_ms = now_ms.saturating_sub(last_ms);
            if bg.active_jobs.load(Ordering::Acquire) == 0 && idle_ms >= idle_limit_ms {
                bg.shutdown.store(true, Ordering::Release);
                bg.wake_accept();
                break;
            }
            if bg.active_jobs.load(Ordering::Acquire) == 0
                && last_mem_check.elapsed() >= Duration::from_secs(5)
            {
                last_mem_check = Instant::now();
                let (_, avail) = bg.refresh_mem_stats();
                let lvl = bg.trimmed_level.load(Ordering::Relaxed);
                let want_all =
                    (idle_ms >= trim_idle_ms.saturating_mul(2) || avail < 2_048) && lvl < 3;
                let want_drop_heavy = !want_all && idle_ms >= trim_idle_ms && lvl < 2;
                if (want_all || want_drop_heavy)
                    && let Ok(_guard) = bg.memo.try_lock()
                {
                    let target = if want_all {
                        wrela_driver::TrimLevel::All
                    } else {
                        wrela_driver::TrimLevel::DropHeavy
                    };
                    wrela_driver::trim_ram_caches_level(target);
                    bg.trimmed_level.store(if want_all { 3 } else { 2 }, Ordering::Relaxed);
                    let _ = bg.refresh_mem_stats();
                }
            }
        }
    });

    loop {
        if state.shutdown.load(Ordering::Acquire) {
            break;
        }
        match listener.accept() {
            Ok((stream, _)) => {
                if state.shutdown.load(Ordering::Acquire) {
                    break;
                }
                let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
                let now_ms = state.started.elapsed().as_millis() as u64;
                state.last_activity_ms.store(now_ms, Ordering::Relaxed);
                state.requests.fetch_add(1, Ordering::Relaxed);
                let st = Arc::clone(&state);
                let _ = std::thread::Builder::new().name("wrela-rpc".into()).spawn(move || {
                    handle_conn(stream, &st);
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => {
                if state.shutdown.load(Ordering::Acquire) {
                    break;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
        }
    }
    if my_sock_ino.is_none()
        || std::fs::symlink_metadata(&sock).ok().map(|m| meta_ino(&m)) == my_sock_ino
    {
        let _ = std::fs::remove_file(&sock);
    }
    ExitCode::SUCCESS
}

fn handle_conn(mut stream: UnixStream, state: &DaemonState) {
    let Ok(cloned) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(cloned);
    let mut line = String::new();
    if reader.read_line(&mut line).is_err() || line.trim().is_empty() {
        return;
    }
    let req: serde_json::Value = match serde_json::from_str(&line) {
        Ok(v) => v,
        Err(e) => {
            let _ =
                writeln!(stream, "{}", serde_json::json!({"ok": false, "error": e.to_string()}));
            return;
        }
    };
    let op = req.get("op").and_then(|v| v.as_str()).unwrap_or("");
    // Answer `ping` and `shutdown` immediately without waiting behind active worktree builds!
    match op {
        "ping" => {
            let fast = req.get("fast").and_then(|v| v.as_bool()) == Some(true);
            let resp = if fast {
                serde_json::json!({
                    "ok": true,
                    "pid": std::process::id(),
                    "exe_stamp": state.exe_stamp,
                    "std_stamp": state.std_stamp,
                })
            } else {
                serde_json::json!({
                    "ok": true,
                    "pid": std::process::id(),
                    "exe_stamp": state.exe_stamp,
                    "std_stamp": state.std_stamp,
                    "exe_hash": state.exe_hash.get().and_then(|o| o.as_deref()),
                    "uptime_s": state.started.elapsed().as_secs_f64(),
                    "requests": state.requests.load(Ordering::Relaxed),
                    "active_jobs": state.active_jobs.load(Ordering::Relaxed),
                    "cached_builds": state.cached_builds.load(Ordering::Relaxed),
                    "cached_tests": state.cached_tests.load(Ordering::Relaxed),
                    "rss_mb": state.rss_opt(),
                    "mem_avail_mb": state.mem_avail_opt(),
                    "mem_total_mb": state.mem_total_opt(),
                    "cache_counts": cache_counts_json(),
                })
            };
            let _ = writeln!(stream, "{resp}");
            let _ = stream.flush();
        }
        "trim" => {
            let aggressive = req.get("aggressive").and_then(|v| v.as_bool()).unwrap_or(true);
            let _memo = state.memo.lock().unwrap_or_else(|p| p.into_inner());
            wrela_driver::trim_ram_caches_level(if aggressive {
                wrela_driver::TrimLevel::All
            } else {
                wrela_driver::TrimLevel::DropHeavy
            });
            state.trimmed_level.store(if aggressive { 3 } else { 2 }, Ordering::Relaxed);
            drop(_memo);
            let _ = state.refresh_mem_stats();
            let resp = serde_json::json!({
                "ok": true,
                "aggressive": aggressive,
                "rss_mb": state.rss_opt(),
                "cache_counts": cache_counts_json(),
            });
            let _ = writeln!(stream, "{resp}");
            let _ = stream.flush();
        }
        "shutdown" => {
            state.shutdown.store(true, Ordering::Release);
            let _ = writeln!(stream, "{}", serde_json::json!({"ok": true}));
            let _ = stream.flush();
            drop(stream);
            state.wake_accept();
        }
        "check" | "test" | "test_many" | "build" => {
            state.active_jobs.fetch_add(1, Ordering::AcqRel);
            let mut memo = state.memo.lock().unwrap_or_else(|p| p.into_inner());
            let r = match op {
                "check" => handle_check(&req, &mut memo.checks),
                "test" => handle_test(&req, &mut memo.tests),
                "test_many" => handle_test_many(&req, &mut memo.tests),
                "build" => handle_build(&req, &mut memo.builds, state),
                _ => unreachable!(),
            };
            let any_work = match op {
                "test_many" => r
                    .get("results")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| {
                        arr.iter().any(|x| x.get("fast_hit").and_then(|b| b.as_bool()) != Some(true))
                    }),
                _ => r.get("fast_hit").and_then(|b| b.as_bool()) != Some(true),
            };
            let mutated = match op {
                "test_many" => r
                    .get("results")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| {
                        arr.iter().any(|x| {
                            x.get("ok").and_then(|b| b.as_bool()) == Some(true)
                                && x.get("fast_hit").and_then(|b| b.as_bool()) != Some(true)
                        })
                    }),
                _ => {
                    r.get("ok").and_then(|b| b.as_bool()) == Some(true)
                        && r.get("fast_hit").and_then(|b| b.as_bool()) != Some(true)
                }
            };
            state.cached_builds.store(memo.builds.len(), Ordering::Relaxed);
            state.cached_tests.store(memo.tests.len(), Ordering::Relaxed);
            // Flush the RPC reply to the client before writing the disk memo or checking RSS,
            // keeping the client off the disk-write and macOS `footprint -p` critical path.
            let _ = writeln!(stream, "{r}");
            let _ = stream.flush();
            drop(stream);
            if mutated {
                save_disk_memo(
                    &state.memo_path,
                    state.exe_stamp.as_deref(),
                    &state.std_stamp,
                    &memo,
                );
            }
            if any_work {
                state.trimmed_level.store(0, Ordering::Relaxed);
                maybe_trim_after_job(state);
            }
            drop(memo);
            let now_ms = state.started.elapsed().as_millis() as u64;
            state.last_activity_ms.store(now_ms, Ordering::Relaxed);
            state.active_jobs.fetch_sub(1, Ordering::AcqRel);
        }
        _ => {
            let resp = serde_json::json!({"ok": false, "error": format!("unknown op `{op}`")});
            let _ = writeln!(stream, "{resp}");
            let _ = stream.flush();
        }
    }
}

fn handle_check(
    req: &serde_json::Value,
    check_memo: &mut HashMap<String, CachedCheckRecord>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let tree_hash = stat_tree_digest(&dir);
    let key = dir.to_string_lossy().into_owned();
    if let Some(prev) = check_memo.get(&key)
        && prev.tree_hash == tree_hash
    {
        return serde_json::json!({
            "ok": prev.ok,
            "fast_hit": true,
            "errors": prev.errors,
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "stderr": prev.stderr,
        });
    }
    let out = wrela_driver::check(&dir);
    let errs: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
    let stderr = wrela_diag::render::render_all(&out.sources, &errs);
    let ok = errs.is_empty();
    let errors = errs.len();
    if check_memo.len() >= MAX_MEMO_ENTRIES {
        check_memo.clear();
    }
    check_memo.insert(key, CachedCheckRecord { tree_hash, errors, stderr: stderr.clone(), ok });
    serde_json::json!({
        "ok": ok,
        "fast_hit": false,
        "errors": errors,
        "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
        "stderr": stderr,
    })
}

fn handle_test(
    req: &serde_json::Value,
    test_memo: &mut HashMap<String, CachedTestRecord>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let filter = req.get("filter").and_then(|v| v.as_str());
    let no_cache = req.get("no_cache").and_then(|v| v.as_bool()).unwrap_or(false);
    let tree_hash = stat_tree_digest(&dir);
    let key = format!("{}|{:?}", dir.display(), filter);
    if !no_cache
        && let Some(prev) = test_memo.get(&key)
        && prev.tree_hash == tree_hash
    {
        return serde_json::json!({
            "ok": prev.ok,
            "fast_hit": true,
            "passed": prev.passed,
            "failed": prev.failed,
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "stdout": prev.stdout,
            "stderr": prev.stderr,
        });
    }
    let out = if no_cache {
        wrela_driver::test_uncached(&dir, filter)
    } else {
        wrela_driver::test(&dir, filter)
    };
    let mut stdout = String::new();
    let mut err_diags: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
    let mut passed = 0usize;
    let mut failed = 0usize;
    for r in &out.results {
        if r.failure.is_none() {
            passed += 1;
            let _ = writeln!(stdout, "ok {}", r.name);
        } else {
            failed += 1;
            let _ = writeln!(stdout, "FAILED {}", r.name);
            if let Some(f) = &r.failure {
                err_diags.push(f.clone());
            }
        }
    }
    let stderr = wrela_diag::render::render_all(&out.sources, &err_diags);
    let has_err = out.diagnostics.iter().any(|d| d.is_error());
    let ok = !has_err && failed == 0;
    let _ = writeln!(
        stdout,
        "{passed} passed, {failed} failed ({:.1} ms)",
        t0.elapsed().as_secs_f64() * 1e3
    );
    if ok && !no_cache {
        if test_memo.len() >= MAX_MEMO_ENTRIES {
            test_memo.clear();
        }
        test_memo.insert(
            key,
            CachedTestRecord {
                tree_hash,
                passed,
                failed,
                stdout: stdout.clone(),
                stderr: stderr.clone(),
                ok,
            },
        );
    }
    serde_json::json!({
        "ok": ok,
        "fast_hit": false,
        "passed": passed,
        "failed": failed,
        "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
        "stdout": stdout,
        "stderr": stderr,
    })
}

fn handle_test_many(
    req: &serde_json::Value,
    test_memo: &mut HashMap<String, CachedTestRecord>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let dirs: Vec<PathBuf> = req
        .get("dirs")
        .and_then(|v| v.as_array())
        .map(|arr| arr.iter().filter_map(|s| s.as_str().map(PathBuf::from)).collect())
        .unwrap_or_default();
    let filter = req.get("filter").and_then(|v| v.as_str()).map(String::from);
    let no_cache = req.get("no_cache").and_then(|v| v.as_bool()).unwrap_or(false);

    let mut cached_results: Vec<Option<serde_json::Value>> = vec![None; dirs.len()];
    let mut dirty: Vec<(usize, PathBuf, String, [u8; 32])> = Vec::new();
    let mut root_cache: HashMap<PathBuf, Vec<StatEntry>> = HashMap::new();
    for (i, dir) in dirs.iter().enumerate() {
        let tree_hash = stat_tree_digest_cached(dir, &mut root_cache);
        let key = format!("{}|{:?}", dir.display(), filter.as_deref());
        if !no_cache
            && let Some(prev) = test_memo.get(&key)
            && prev.tree_hash == tree_hash
        {
            cached_results[i] = Some(serde_json::json!({
                "dir": dir.to_string_lossy(),
                "ok": prev.ok,
                "fast_hit": true,
                "passed": prev.passed,
                "failed": prev.failed,
                "stdout": prev.stdout,
                "stderr": prev.stderr,
            }));
        } else {
            dirty.push((i, dir.clone(), key, tree_hash));
        }
    }

    // On low-RAM machines (<= 16 GiB), run dirty packages sequentially so each package uses all
    // build threads at 1x peak memory instead of spawning N packages x M threads concurrently.
    let run_sequential = dirty.len() <= 1 || wrela_host::low_ram_machine();
    let ran: Vec<(usize, String, [u8; 32], PathBuf, bool, usize, usize, String, String)> =
        if run_sequential {
            dirty
                .into_iter()
                .map(|(i, dir, key, th)| {
                    let out = if no_cache {
                        wrela_driver::test_uncached(&dir, filter.as_deref())
                    } else {
                        wrela_driver::test(&dir, filter.as_deref())
                    };
                    let mut stdout = String::new();
                    let mut err_diags: Vec<_> =
                        out.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
                    let mut passed = 0usize;
                    let mut failed = 0usize;
                    for r in &out.results {
                        if r.failure.is_none() {
                            passed += 1;
                            let _ = writeln!(stdout, "ok {}", r.name);
                        } else {
                            failed += 1;
                            let _ = writeln!(stdout, "FAILED {}", r.name);
                            if let Some(f) = &r.failure {
                                err_diags.push(f.clone());
                            }
                        }
                    }
                    let stderr = wrela_diag::render::render_all(&out.sources, &err_diags);
                    let ok = !out.diagnostics.iter().any(|d| d.is_error()) && failed == 0;
                    (i, key, th, dir, ok, passed, failed, stdout, stderr)
                })
                .collect()
        } else {
            std::thread::scope(|s| {
                let handles: Vec<_> = dirty
                    .into_iter()
                    .map(|(i, dir, key, th)| {
                        let flt = filter.clone();
                        s.spawn(move || {
                            let out = if no_cache {
                                wrela_driver::test_uncached(&dir, flt.as_deref())
                            } else {
                                wrela_driver::test(&dir, flt.as_deref())
                            };
                            let mut stdout = String::new();
                            let mut err_diags: Vec<_> =
                                out.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
                            let mut passed = 0usize;
                            let mut failed = 0usize;
                            for r in &out.results {
                                if r.failure.is_none() {
                                    passed += 1;
                                    let _ = writeln!(stdout, "ok {}", r.name);
                                } else {
                                    failed += 1;
                                    let _ = writeln!(stdout, "FAILED {}", r.name);
                                    if let Some(f) = &r.failure {
                                        err_diags.push(f.clone());
                                    }
                                }
                            }
                            let stderr = wrela_diag::render::render_all(&out.sources, &err_diags);
                            let ok = !out.diagnostics.iter().any(|d| d.is_error()) && failed == 0;
                            (i, key, th, dir, ok, passed, failed, stdout, stderr)
                        })
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().expect("test worker panicked")).collect()
            })
        };

    for (i, key, tree_hash, dir, ok, passed, failed, stdout, stderr) in ran {
        if ok && !no_cache {
            if test_memo.len() >= MAX_MEMO_ENTRIES {
                test_memo.clear();
            }
            test_memo.insert(
                key,
                CachedTestRecord {
                    tree_hash,
                    passed,
                    failed,
                    stdout: stdout.clone(),
                    stderr: stderr.clone(),
                    ok,
                },
            );
        }
        cached_results[i] = Some(serde_json::json!({
            "dir": dir.to_string_lossy(),
            "ok": ok,
            "fast_hit": false,
            "passed": passed,
            "failed": failed,
            "stdout": stdout,
            "stderr": stderr,
        }));
    }

    let results: Vec<serde_json::Value> = cached_results.into_iter().flatten().collect();
    let all_ok = results.iter().all(|r| r.get("ok").and_then(|v| v.as_bool()) == Some(true));
    let total_passed: usize = results
        .iter()
        .map(|r| r.get("passed").and_then(|v| v.as_u64()).unwrap_or(0) as usize)
        .sum();
    let total_failed: usize = results
        .iter()
        .map(|r| r.get("failed").and_then(|v| v.as_u64()).unwrap_or(0) as usize)
        .sum();
    serde_json::json!({
        "ok": all_ok,
        "passed": total_passed,
        "failed": total_failed,
        "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
        "results": results,
    })
}

/// Verifies every output listed in `.wrela-build` plus `manifest.json` exists and returns a fast
/// stat digest covering `.wrela-build` and all listed files. Detects both missing outputs and
/// another build (e.g. different `--set` or flags) overwriting the same `-o out` directory.
fn build_outputs_stamp(out: &Path) -> Option<[u8; 32]> {
    let list_path = out.join(".wrela-build");
    let list_meta = std::fs::metadata(&list_path).ok()?;
    let list = std::fs::read_to_string(&list_path).ok()?;
    let mut names: Vec<&str> =
        list.lines().map(str::trim).filter(|s| !s.is_empty()).collect();
    if names.is_empty() || !out.join("manifest.json").is_file() {
        return None;
    }
    names.sort_unstable();
    names.dedup();
    let mut h = Sha256::new();
    h.update(b"wrelaout\x00\x01");
    h.update(list_meta.len().to_le_bytes());
    h.update(meta_mtime_ns(&list_meta).to_le_bytes());
    h.update(meta_ino(&list_meta).to_le_bytes());
    for name in names {
        let p = out.join(name);
        let meta = std::fs::metadata(&p).ok()?;
        if !meta.is_file() {
            return None;
        }
        h.update((name.len() as u32).to_le_bytes());
        h.update(name.as_bytes());
        h.update(meta.len().to_le_bytes());
        h.update(meta_mtime_ns(&meta).to_le_bytes());
        h.update(meta_ino(&meta).to_le_bytes());
    }
    Some(h.finalize().into())
}

fn handle_build(
    req: &serde_json::Value,
    build_memo: &mut HashMap<String, CachedBuildRecord>,
    state: &DaemonState,
) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let out = PathBuf::from(req.get("out").and_then(|v| v.as_str()).unwrap_or(""));
    let target = req.get("target").and_then(|v| v.as_str()).and_then(wrela_abi::Target::parse);
    let debug = req.get("debug").and_then(|v| v.as_bool()).unwrap_or(false);
    let testing = req.get("testing").and_then(|v| v.as_bool()).unwrap_or(false);
    let optimize =
        req.get("optimize").and_then(|v| v.as_str()).and_then(wrela_driver::optimize::Level::parse);
    let relaxed_simd = req.get("relaxed_simd").and_then(|v| v.as_bool()).unwrap_or(false);
    let exact = req.get("exact").and_then(|v| v.as_bool()).unwrap_or(false);
    let tally = req.get("tally").and_then(|v| v.as_bool()).unwrap_or(false);
    let trusted_shaders = req.get("trusted_shaders").and_then(|v| v.as_bool()).unwrap_or(false);
    let lift: Vec<String> = req
        .get("lift")
        .and_then(|v| v.as_array())
        .map(|arr| arr.iter().filter_map(|s| s.as_str().map(String::from)).collect())
        .unwrap_or_default();
    let set: Vec<(String, String)> = req
        .get("set")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|p| {
                    let a = p.as_array()?;
                    Some((a.first()?.as_str()?.to_string(), a.get(1)?.as_str()?.to_string()))
                })
                .collect()
        })
        .unwrap_or_default();
    let budget_path = req.get("budget").and_then(|v| v.as_str()).map(PathBuf::from);

    let budget_stamp = budget_path
        .as_ref()
        .and_then(|p| {
            std::fs::metadata(p).ok().map(|m| {
                let mt = m
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(SystemTime::UNIX_EPOCH).ok())
                    .map_or(0, |d| d.as_nanos());
                format!("{}|{}|{}", p.display(), m.len(), mt)
            })
        })
        .unwrap_or_default();
    let exe_tag = state.exe_stamp.as_deref().unwrap_or("");
    let memo_key = format!(
        "{exe_tag}|{}|{}|{:?}|{debug}|{testing}|{optimize:?}|{relaxed_simd}|{exact}|{tally}|{trusted_shaders}|{lift:?}|{set:?}|{budget_stamp}",
        dir.display(),
        out.display(),
        target.map(|t| t.name()),
    );
    let tree_hash = stat_tree_digest(&dir);
    if let Some(prev) = build_memo.get(&memo_key)
        && prev.tree_hash == tree_hash
        && build_outputs_stamp(&out) == Some(prev.out_stamp)
    {
        return serde_json::json!({
            "ok": true,
            "fast_hit": true,
            "files": prev.files,
            "changed": Vec::<String>::new(),
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "times": prev.times,
            "stderr": prev.stderr,
        });
    }

    let parsed = crate::PackageArgs {
        dir: dir.clone(),
        out: Some(out.clone()),
        json: false,
        debug,
        testing,
        optimize,
        report_data: false,
        report_consts: false,
        lift,
        set,
        relaxed_simd,
        trusted_shaders,
        exact,
        tally,
        target,
        budget: budget_path.clone(),
        wreel: req.get("wreel").and_then(|v| v.as_bool()).unwrap_or(false),
    };
    let output = match crate::build::compile_package(&parsed) {
        Ok(o) => o,
        Err(why) => {
            return serde_json::json!({
                "ok": false,
                "exit_code": 2,
                "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
                "stderr": format!("error: {why}\n"),
            });
        }
    };
    let failed = wrela_diag::has_errors(&output.diagnostics);
    let mut stderr = wrela_diag::render::render_all(&output.sources, &output.diagnostics);
    match crate::build::write_build_dir(&out, &output, failed, budget_path.as_deref()) {
        Ok(changed) => {
            let times = output.times.line();
            if let Some(out_stamp) = build_outputs_stamp(&out) {
                if build_memo.len() >= MAX_MEMO_ENTRIES {
                    build_memo.clear();
                }
                build_memo.insert(
                    memo_key,
                    CachedBuildRecord {
                        tree_hash,
                        out_stamp,
                        files: output.files.len(),
                        times: times.clone(),
                        stderr: stderr.clone(),
                    },
                );
            }
            serde_json::json!({
                "ok": true,
                "fast_hit": false,
                "files": output.files.len(),
                "changed": changed,
                "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
                "times": times,
                "stderr": stderr,
            })
        }
        Err((code, msg)) => {
            stderr.push_str(&msg);
            serde_json::json!({
                "ok": false,
                "exit_code": code,
                "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
                "stderr": stderr,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extract_toml_path_dep_parses_strict_keys_only() {
        assert_eq!(extract_toml_path_dep(r#"engine = { path = "../../lib/engine" }"#), Some("../../lib/engine"));
        assert_eq!(extract_toml_path_dep(r#"kit = { path = '../kit' } # comment"#), Some("../kit"));
        assert_eq!(extract_toml_path_dep(r#"path = "./local""#), Some("./local"));
        assert_eq!(extract_toml_path_dep(r#"# path = "./commented""#), None);
        assert_eq!(extract_toml_path_dep(r#"my_path = "./not-a-dep""#), None);
    }

    #[test]
    fn stat_tree_digest_tracks_embedded_assets_and_skips_output_dirs() {
        let dir = std::env::temp_dir().join(format!("wrela-daemon-tree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("data")).unwrap();
        std::fs::create_dir_all(dir.join("build")).unwrap();
        std::fs::write(dir.join("main.wrela"), "fn main() {}\n").unwrap();
        std::fs::write(dir.join("data/asset.bin"), b"v1").unwrap();

        let h1 = stat_tree_digest(&dir);
        // Output directories must not affect the source digest.
        std::fs::write(dir.join("build/game.wasm"), b"ignored").unwrap();
        assert_eq!(h1, stat_tree_digest(&dir), "build/ must be ignored");

        // Editing an embedded non-.wrela asset must bust the digest.
        std::fs::write(dir.join("data/asset.bin"), b"v2-longer").unwrap();
        let h2 = stat_tree_digest(&dir);
        assert_ne!(h1, h2, "embedded asset edits must change stat_tree_digest");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_outputs_stamp_detects_overwrite_and_disk_memo_checks_std_stamp() {
        let dir = std::env::temp_dir().join(format!("wrela-daemon-out-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".wrela-build"), "manifest.json\ngame.wasm\n").unwrap();
        std::fs::write(dir.join("manifest.json"), "{}").unwrap();
        std::fs::write(dir.join("game.wasm"), b"scene-21").unwrap();

        let s1 = build_outputs_stamp(&dir).expect("stamp s1");
        // Overwriting game.wasm (as another --set build into the same -o dir would) must change stamp.
        std::fs::write(dir.join("game.wasm"), b"scene-15-different").unwrap();
        let s2 = build_outputs_stamp(&dir).expect("stamp s2");
        assert_ne!(s1, s2, "overwriting build output must change build_outputs_stamp");

        // Deleting an output listed in .wrela-build must return None.
        std::fs::remove_file(dir.join("game.wasm")).unwrap();
        assert!(build_outputs_stamp(&dir).is_none());

        // Disk memo roundtrip checks both exe_stamp and std_stamp.
        let memo_path = dir.join("daemon.memo.json");
        let mut memo = DaemonMemo {
            builds: HashMap::new(),
            tests: HashMap::new(),
            checks: HashMap::new(),
        };
        memo.builds.insert(
            "k1".into(),
            CachedBuildRecord {
                tree_hash: [1u8; 32],
                out_stamp: s1,
                files: 2,
                times: "1ms".into(),
                stderr: "warning: sample\n".into(),
            },
        );
        save_disk_memo(&memo_path, Some("exe-1"), "std-1", &memo);
        let loaded = load_disk_memo(&memo_path, Some("exe-1"), "std-1");
        assert_eq!(loaded.builds.len(), 1);
        assert_eq!(loaded.builds["k1"].stderr, "warning: sample\n");
        assert_eq!(loaded.builds["k1"].out_stamp, s1);

        let mismatched_std = load_disk_memo(&memo_path, Some("exe-1"), "std-2");
        assert!(
            mismatched_std.builds.is_empty(),
            "disk memo must reject entries from an older lib/std stamp"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
