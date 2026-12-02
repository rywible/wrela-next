//! `wrela daemon`: persistent local compiler daemon listening on a Unix domain socket
//! (`~/.wrela/daemon-<cwd-hash>.sock`). Keeps the allocator, in-memory `inline_cpu` cache,
//! and build-input fingerprints hot across edits so warm incremental builds and tests finish
//! in hundreds of milliseconds and emit exact delta file lists for `wrela-host --serve`.

use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant, SystemTime};

pub fn run(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!(
            "usage:\n  wrela daemon start [--socket PATH] [--idle-mins N]\n  wrela daemon status [--socket PATH]\n  wrela daemon stop [--socket PATH]\n  wrela daemon build <package-dir> [-o <dir>] [--target metal|vulkan] [--set K=V]... [--tally] [--exact] [--debug] [--trusted-shaders] [--budget FILE] [--json]\n  wrela daemon check <package-dir> [--json]\n  wrela daemon test <package-dir> [filter] [--no-cache] [--json]"
        );
        return ExitCode::from(2);
    };
    let rest = &args[1..];
    match sub {
        "--serve-internal" => serve_internal(rest),
        "start" => cmd_start(rest),
        "status" => cmd_status(rest),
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
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut h = Sha256::new();
    h.update(cwd.to_string_lossy().as_bytes());
    let hex = format!("{:x}", h.finalize());
    PathBuf::from(home).join(".wrela").join(format!("daemon-{}.sock", &hex[..10]))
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
    serde_json::from_str(&resp)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

fn ensure_running(sock: &Path, idle_mins: u64) -> Result<(), String> {
    if rpc_call(sock, &serde_json::json!({"op": "ping"})).is_ok() {
        return Ok(());
    }
    if let Some(parent) = sock.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = std::fs::remove_file(sock);
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let log_path = sock.with_extension("log");
    let log_file = std::fs::File::create(&log_path)
        .map(Stdio::from)
        .unwrap_or_else(|_| Stdio::null());
    let log_err = std::fs::OpenOptions::new()
        .append(true)
        .open(&log_path)
        .map(Stdio::from)
        .unwrap_or_else(|_| Stdio::null());
    Command::new(exe)
        .args([
            "daemon",
            "--serve-internal",
            "--socket",
            &sock.to_string_lossy(),
            "--idle-mins",
            &idle_mins.to_string(),
        ])
        .stdin(Stdio::null())
        .stdout(log_file)
        .stderr(log_err)
        .spawn()
        .map_err(|e| format!("failed to spawn wrela daemon: {e}"))?;

    for _ in 0..100 {
        std::thread::sleep(Duration::from_millis(25));
        if rpc_call(sock, &serde_json::json!({"op": "ping"})).is_ok() {
            return Ok(());
        }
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
    let out = if out.is_absolute() {
        out
    } else {
        std::env::current_dir().unwrap_or_default().join(out)
    };
    let req = serde_json::json!({
        "op": "build",
        "dir": dir.to_string_lossy(),
        "out": out.to_string_lossy(),
        "target": parsed.target.unwrap_or(wrela_abi::Target::HERE).name(),
        "set": parsed.set,
        "debug": parsed.debug,
        "testing": parsed.testing,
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
            let changed = resp
                .get("changed")
                .and_then(|v| v.as_array())
                .map_or(0, Vec::len);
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
    let resp = match rpc_call(&sock, &serde_json::json!({"op": "check", "dir": dir.to_string_lossy()})) {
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

/// Fast recursive stat fingerprint of all `.wrela` and `wrela.toml` files under the repo roots
/// referenced by a package. When identical to the previous build of the same request key AND the
/// output directory still holds `.wrela-build`, no files changed since the last build.
fn stat_tree_digest(pkg_dir: &Path) -> [u8; 32] {
    let mut roots = vec![pkg_dir.to_path_buf()];
    // Walk up to find repo root (containing `lib/` and `game/`) so dependency edits always bust.
    let mut cur = pkg_dir;
    while let Some(p) = cur.parent() {
        if p.join("lib").is_dir() && p.join("game").is_dir() {
            roots.clear();
            roots.push(p.join("lib"));
            roots.push(p.join("game"));
            break;
        }
        cur = p;
    }
    let mut entries: Vec<(PathBuf, u64, u128)> = Vec::new();
    let mut stack = roots;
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
                {
                    stack.push(p);
                }
            } else if ft.is_file() {
                let keep = p
                    .extension()
                    .and_then(|x| x.to_str())
                    .is_some_and(|ext| ext == "wrela" || ext == "toml");
                if keep && let Ok(meta) = ent.metadata() {
                    let mtime = meta
                        .modified()
                        .ok()
                        .and_then(|t| t.duration_since(SystemTime::UNIX_EPOCH).ok())
                        .map_or(0, |d| d.as_nanos());
                    entries.push((p, meta.len(), mtime));
                }
            }
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Sha256::new();
    for (p, len, mtime) in entries {
        h.update(p.to_string_lossy().as_bytes());
        h.update(len.to_le_bytes());
        h.update(mtime.to_le_bytes());
    }
    h.finalize().into()
}

struct CachedBuildRecord {
    tree_hash: [u8; 32],
    files: usize,
    times: String,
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
    let _ = listener.set_nonblocking(true);

    let started = Instant::now();
    let mut last_req = Instant::now();
    let mut requests = 0u64;
    let mut build_memo: HashMap<String, CachedBuildRecord> = HashMap::new();
    let idle_limit = Duration::from_secs(idle_mins.max(1) * 60);

    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                let _ = stream.set_nonblocking(false);
                last_req = Instant::now();
                requests += 1;
                let shutdown = handle_conn(stream, started, requests, &mut build_memo);
                if shutdown {
                    break;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if last_req.elapsed() >= idle_limit {
                    break;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(_) => {
                std::thread::sleep(Duration::from_millis(20));
            }
        }
    }
    let _ = std::fs::remove_file(&sock);
    ExitCode::SUCCESS
}

fn handle_conn(
    mut stream: UnixStream,
    started: Instant,
    requests: u64,
    build_memo: &mut HashMap<String, CachedBuildRecord>,
) -> bool {
    let mut reader = BufReader::new(stream.try_clone().unwrap_or_else(|_| {
        panic!("clone unix stream")
    }));
    let mut line = String::new();
    if reader.read_line(&mut line).is_err() || line.trim().is_empty() {
        return false;
    }
    let req: serde_json::Value = match serde_json::from_str(&line) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(stream, "{}", serde_json::json!({"ok": false, "error": e.to_string()}));
            return false;
        }
    };
    let op = req.get("op").and_then(|v| v.as_str()).unwrap_or("");
    let (resp, shutdown) = match op {
        "ping" => (
            serde_json::json!({
                "ok": true,
                "pid": std::process::id(),
                "uptime_s": started.elapsed().as_secs_f64(),
                "requests": requests,
                "cached_builds": build_memo.len(),
            }),
            false,
        ),
        "shutdown" => (serde_json::json!({"ok": true}), true),
        "check" => (handle_check(&req), false),
        "test" => (handle_test(&req), false),
        "build" => (handle_build(&req, build_memo), false),
        _ => (serde_json::json!({"ok": false, "error": format!("unknown op `{op}`")}), false),
    };
    let _ = writeln!(stream, "{resp}");
    let _ = stream.flush();
    shutdown
}

fn handle_check(req: &serde_json::Value) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let out = wrela_driver::check(&dir);
    let errs: Vec<_> = out.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
    let stderr = wrela_diag::render::render_all(&out.sources, &errs);
    serde_json::json!({
        "ok": errs.is_empty(),
        "errors": errs.len(),
        "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
        "stderr": stderr,
    })
}

fn handle_test(req: &serde_json::Value) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let filter = req.get("filter").and_then(|v| v.as_str());
    let no_cache = req.get("no_cache").and_then(|v| v.as_bool()).unwrap_or(false);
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
            stdout.push_str(&format!("ok {}\n", r.name));
        } else {
            failed += 1;
            stdout.push_str(&format!("FAILED {}\n", r.name));
            if let Some(f) = &r.failure {
                err_diags.push(f.clone());
            }
        }
    }
    let stderr = wrela_diag::render::render_all(&out.sources, &err_diags);
    let has_err = out.diagnostics.iter().any(|d| d.is_error());
    stdout.push_str(&format!(
        "{passed} passed, {failed} failed ({:.1} ms)\n",
        t0.elapsed().as_secs_f64() * 1e3
    ));
    serde_json::json!({
        "ok": !has_err && failed == 0,
        "passed": passed,
        "failed": failed,
        "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
        "stdout": stdout,
        "stderr": stderr,
    })
}

fn handle_build(
    req: &serde_json::Value,
    build_memo: &mut HashMap<String, CachedBuildRecord>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let dir = PathBuf::from(req.get("dir").and_then(|v| v.as_str()).unwrap_or(""));
    let out = PathBuf::from(req.get("out").and_then(|v| v.as_str()).unwrap_or(""));
    let target = req
        .get("target")
        .and_then(|v| v.as_str())
        .and_then(wrela_abi::Target::parse)
        .unwrap_or(wrela_abi::Target::HERE);
    let debug = req.get("debug").and_then(|v| v.as_bool()).unwrap_or(false);
    let testing = req.get("testing").and_then(|v| v.as_bool()).unwrap_or(false);
    let exact = req.get("exact").and_then(|v| v.as_bool()).unwrap_or(false);
    let tally = req.get("tally").and_then(|v| v.as_bool()).unwrap_or(false);
    let trusted_shaders = req.get("trusted_shaders").and_then(|v| v.as_bool()).unwrap_or(false);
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

    let memo_key = format!(
        "{}|{}|{}|{debug}|{testing}|{exact}|{tally}|{trusted_shaders}|{set:?}",
        dir.display(),
        out.display(),
        target.name()
    );
    let tree_hash = stat_tree_digest(&dir);
    if budget_path.is_none()
        && let Some(prev) = build_memo.get(&memo_key)
        && prev.tree_hash == tree_hash
        && out.join(".wrela-build").is_file()
        && out.join("manifest.json").is_file()
    {
        let delta = serde_json::json!({ "changed": Vec::<String>::new() });
        let _ = std::fs::write(out.join(".wrela-delta.json"), delta.to_string());
        return serde_json::json!({
            "ok": true,
            "fast_hit": true,
            "files": prev.files,
            "changed": Vec::<String>::new(),
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "times": prev.times,
            "stderr": "",
        });
    }

    let how = wrela_driver::BuildFor {
        kind: wrela_driver::BuildKind { debug, testing },
        set,
        target,
        trusted_shaders,
        exact,
        tally,
    };
    let output = wrela_driver::build_for(&dir, &how);
    let errs: Vec<_> = output.diagnostics.iter().filter(|d| d.is_error()).cloned().collect();
    let stderr = wrela_diag::render::render_all(&output.sources, &errs);
    let has_err = !errs.is_empty();
    if has_err {
        return serde_json::json!({
            "ok": false,
            "exit_code": 1,
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "stderr": stderr,
        });
    }
    if let Some(bp) = &budget_path
        && let Err(msg) = check_budget_msg(bp, &output.files)
    {
        return serde_json::json!({
            "ok": false,
            "exit_code": 1,
            "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
            "stderr": msg,
        });
    }
    let list: String = output.files.iter().map(|(f, _)| format!("{f}\n")).collect();
    let changed = match output.write_to_diff(&out) {
        Ok(c) => c,
        Err(e) => {
            return serde_json::json!({
                "ok": false,
                "exit_code": 2,
                "elapsed_ms": t0.elapsed().as_secs_f64() * 1e3,
                "stderr": format!("error: can't write {}: {e}\n", out.display()),
            });
        }
    };
    let _ = std::fs::write(out.join(".wrela-build"), list);
    let delta = serde_json::json!({ "changed": &changed });
    let _ = std::fs::write(out.join(".wrela-delta.json"), delta.to_string());
    let times = output.times.line();
    build_memo.insert(
        memo_key,
        CachedBuildRecord { tree_hash, files: output.files.len(), times: times.clone() },
    );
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

fn check_budget_msg(path: &Path, files: &[(String, Vec<u8>)]) -> Result<(), String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("error: can't read budget `{}`: {e}\n", path.display()))?;
    let budget: serde_json::Value = serde_json::from_str(&text)
        .map_err(|e| format!("error: invalid budget JSON `{}`: {e}\n", path.display()))?;
    let Some((_, manifest_bytes)) = files.iter().find(|(n, _)| n == "manifest.json") else {
        return Ok(());
    };
    let manifest_str = std::str::from_utf8(manifest_bytes).map_err(|e| e.to_string())?;
    let manifest = wrela_abi::manifest::Manifest::parse(manifest_str)
        .map_err(|e| format!("error: manifest parse failed: {e}\n"))?;
    let default_lim = budget.get("default").and_then(|v| v.as_object());
    let per_pipe = budget.get("pipelines").and_then(|v| v.as_object());
    let mut violations = Vec::new();
    for p in &manifest.pipelines {
        let pipe_lim = per_pipe.and_then(|m| m.get(&p.name)).and_then(|v| v.as_object());
        let lim = |field: &str| -> Option<u64> {
            pipe_lim
                .and_then(|m| m.get(field))
                .and_then(|v| v.as_u64())
                .or_else(|| default_lim.and_then(|m| m.get(field)).and_then(|v| v.as_u64()))
        };
        if let Some(max_kept) = lim("kept")
            && u64::from(p.kept) > max_kept
        {
            violations.push(format!("{}: kept {} B > budget {} B", p.name, p.kept, max_kept));
        }
        if let Some(max_work) = lim("work") {
            let w = p.work.iter().flatten().copied().max().unwrap_or(0);
            if w > max_work {
                violations.push(format!("{}: work {} > budget {}", p.name, w, max_work));
            }
        }
        if let Some(sc) = p.static_cost {
            for (name, actual) in [
                ("alu_f32", sc.alu_f32),
                ("alu_f16", sc.alu_f16),
                ("sfu", sc.sfu),
                ("alu_int", sc.alu_int),
                ("buf_loads", sc.buf_loads),
                ("buf_stores", sc.buf_stores),
                ("tex2d", sc.tex2d),
                ("tex3d", sc.tex3d),
                ("atomics", sc.atomics),
                ("peak_live_scalars", sc.peak_live_scalars),
                ("non_uniform_branches", sc.non_uniform_branches),
            ] {
                if let Some(max_val) = lim(name)
                    && u64::from(actual) > max_val
                {
                    violations.push(format!("{}: {name} {actual} > budget {max_val}", p.name));
                }
            }
        }
    }
    if !violations.is_empty() {
        let mut msg = format!(
            "error: {} static cost budget violation(s) against {}:\n",
            violations.len(),
            path.display()
        );
        for v in violations {
            msg.push_str(&format!("  - {v}\n"));
        }
        return Err(msg);
    }
    Ok(())
}
