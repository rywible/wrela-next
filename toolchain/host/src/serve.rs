//! `wrela-host --serve <addr>`: persistent warm GPU HTTP/JSON-RPC server.
//!
//! Keeps one GPU device, compiled pipelines, and live program VRAM buffers across requests.
//! When a build edit changes only unconditional, non-`@strict` shaders (leaving `game.wasm` and
//! pipeline interfaces unchanged), `Host::swap_shaders_in_place` compiles only the dirty
//! pipelines and renders the next settled frame with zero bake frames. When `game.wasm`, a
//! `@strict`/conditional shader, or scene selection changes, `Host::restart_in` still reuses all
//! unchanged compiled pipelines on the same device and persists program `std::storage` files via
//! `Options::storage` (`storage_dir`).
//!
//! Security and safety invariants:
//! - Requires `Authorization: Bearer <token>` on every endpoint (token generated from
//!   `/dev/urandom` or `WRELA_SERVE_TOKEN`, written `0600` to `~/.wrela/serve-token-<port>`).
//! - Requires `Content-Type: application/json` on `POST /rpc` and caps `Content-Length` at 64 MiB.
//! - Confines `build_dir`, `png_out`, and `storage_dir` within allowed roots.
//! - Enforces the 8 KiB shader `kept` guard (`tools/gpu` parity) before loading or swapping any
//!   build, a per-request wall-clock watchdog, and automatic idle shutdown.

use crate::{Host, Options, Timing, frame_spans, frame_time};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::time::{Duration, Instant};

const MAX_BODY_BYTES: usize = 64 * 1024 * 1024;
const MAX_FRAMES: u32 = 10_000;
const MAX_DIM: u32 = 8_192;
const KEPT_LIMIT: u32 = 8_192;
const DEFAULT_IDLE_SECS: u64 = 15 * 60;
const DEFAULT_REQ_TIMEOUT_SECS: u64 = 120;
const MAX_REQ_TIMEOUT_SECS: u64 = 600;
const RSS_CACHE_TTL: Duration = Duration::from_secs(5);
const EVICT_CHECK_INTERVAL: Duration = Duration::from_secs(5);

struct ServerConfig {
    token: String,
    allowed_roots: Vec<PathBuf>,
    idle_limit: Duration,
}

struct WarmSlot {
    host: Host,
    scene_key: String,
    timing: Timing,
    frame_index: u32,
    settled: bool,
    build_dir: PathBuf,
    build_stamp: [u8; 32],
    last_used: Instant,
}

struct WarmState {
    slots: Vec<WarmSlot>,
    max_slots: usize,
    slot_idle_limit: Duration,
    soft_rss_mb: u64,
    shared_pool: Option<Arc<crate::gpu::SharedGpuPool>>,
    adapter: String,
    hot_swaps: u64,
    restarts: u64,
    evictions: u64,
    requests: u64,
    started: Instant,
    /// Cached `process_rss_mb()` sample (`footprint` on macOS takes ~50 ms per spawn).
    cached_rss: Option<(Instant, Option<u64>)>,
}

impl WarmState {
    fn new() -> Self {
        let adapter = crate::adapter_report()
            .map(|r| r.lines().next().unwrap_or("unknown").to_string())
            .unwrap_or_else(|_| "unknown".into());
        let total_mb = crate::system_memory_mb().map(|(t, _)| t).unwrap_or(32_768);
        let default_slots = if total_mb <= 16_384 {
            2
        } else if total_mb <= 32_768 {
            4
        } else {
            6
        };
        let max_slots = std::env::var("WRELA_SERVE_SLOTS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n >= 1)
            .unwrap_or(default_slots)
            .min(8);
        let default_slot_idle = if total_mb <= 16_384 { 180u64 } else { 600u64 };
        let slot_idle_secs = std::env::var("WRELA_SERVE_SLOT_IDLE_SECS")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&n| n >= 15)
            .unwrap_or(default_slot_idle);
        let default_soft_rss = if total_mb <= 16_384 { 450u64 } else { 600u64 };
        let soft_rss_mb = std::env::var("WRELA_SERVE_MAX_MB")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&n| n >= 192)
            .unwrap_or(default_soft_rss);
        Self {
            slots: Vec::with_capacity(max_slots),
            max_slots,
            slot_idle_limit: Duration::from_secs(slot_idle_secs),
            soft_rss_mb,
            shared_pool: None,
            adapter,
            hot_swaps: 0,
            restarts: 0,
            evictions: 0,
            requests: 0,
            started: Instant::now(),
            cached_rss: None,
        }
    }

    fn rss_mb_cached(&mut self) -> Option<u64> {
        if let Some((at, val)) = self.cached_rss
            && at.elapsed() < RSS_CACHE_TTL
        {
            return val;
        }
        let val = crate::process_rss_mb();
        self.cached_rss = Some((Instant::now(), val));
        val
    }

    fn invalidate_rss_cache(&mut self) {
        self.cached_rss = None;
    }

    /// Reclaims idle or memory-pressured `WarmSlot`s while keeping `shared_pool` (compiled
    /// Vulkan/Metal pipelines) warm so reloading a slot compiles zero shaders.
    fn evict_idle_and_pressured(&mut self) -> usize {
        if self.slots.is_empty() {
            return 0;
        }
        let mut evicted = 0usize;
        // 1. Drop any non-MRU slots idle longer than `slot_idle_limit`.
        while self.slots.len() > 1 && self.slots[0].last_used.elapsed() >= self.slot_idle_limit {
            self.slots.remove(0);
            evicted += 1;
        }
        // 2. Under memory pressure (host RSS over budget or low system MemAvailable), drop
        //    non-MRU slots immediately. Only sample RSS when a multi-slot or pooled cache exists.
        let need_rss = self.slots.len() > 1 || self.shared_pool.is_some();
        let rss = if need_rss { self.rss_mb_cached().unwrap_or(0) } else { 0 };
        let avail = crate::system_memory_mb().map(|(_, a)| a).unwrap_or(u64::MAX);
        if self.slots.len() > 1 && (rss > self.soft_rss_mb || avail < 2_560) {
            while self.slots.len() > 1 {
                self.slots.remove(0);
                evicted += 1;
            }
        }
        // Release pooled pipeline copies whenever host RSS exceeds soft budget or the pool grows
        // past its cap; active slots retain their own compiled pipeline handles.
        let mut cleared_pool = false;
        if let Some(pool) = &self.shared_pool
            && (rss > self.soft_rss_mb || pool.cached_pipelines() > 80)
        {
            let keep = std::collections::HashSet::new();
            cleared_pool = pool.clear_unused(&keep) > 0;
        }
        // 3. Even the last slot releases its WASM memory + VRAM when completely idle for 2x
        //    `slot_idle_limit`, or when system MemAvailable is critically low (< 1.5 GiB) and
        //    idle >= 30s. Compiled pipelines remain warm in `shared_pool`.
        if self.slots.len() == 1 {
            let idle = self.slots[0].last_used.elapsed();
            if idle >= self.slot_idle_limit.saturating_mul(2)
                || (avail < 1_536 && idle >= Duration::from_secs(30))
            {
                self.slots.clear();
                crate::code::clear_mem_cache();
                evicted += 1;
            }
        }
        if evicted > 0 || cleared_pool {
            self.invalidate_rss_cache();
        }
        self.evictions += evicted as u64;
        evicted
    }

    fn trim_slots(&mut self, drop_all: bool) -> usize {
        let before = self.slots.len();
        if drop_all {
            self.slots.clear();
            self.shared_pool = None;
            crate::code::clear_mem_cache();
        } else if self.slots.len() > 1 {
            let keep = self.slots.pop();
            self.slots.clear();
            if let Some(s) = keep {
                self.slots.push(s);
            }
        }
        if let Some(pool) = &self.shared_pool {
            let keep = std::collections::HashSet::new();
            pool.clear_unused(&keep);
        }
        self.invalidate_rss_cache();
        let evicted = before.saturating_sub(self.slots.len());
        self.evictions += evicted as u64;
        evicted
    }
}

/// Fast content-stat digest of a build directory (`manifest.json`, `game.wasm`, and shader files)
/// so unchanged builds skip re-reading and hashing all shader files (< 1 ms vs ~100 ms).
fn build_dir_stamp(dir: &Path) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut entries: Vec<(String, u64, u128, u64)> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(dir) {
        for ent in rd.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if name == "manifest.json"
                || name == "game.wasm"
                || name == "game.relaxed.wasm"
                || name.ends_with(".wgsl")
                || name.ends_with(".spv")
                || name.ends_with(".metal")
            {
                if let Ok(meta) = ent.metadata() {
                    let mtime = meta
                        .modified()
                        .ok()
                        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                        .map_or(0, |d| d.as_nanos());
                    #[cfg(unix)]
                    let ino = {
                        use std::os::unix::fs::MetadataExt;
                        meta.ino()
                    };
                    #[cfg(not(unix))]
                    let ino = 0u64;
                    entries.push((name, meta.len(), mtime, ino));
                }
            }
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Sha256::new();
    for (name, len, mtime, ino) in entries {
        h.update((name.len() as u32).to_le_bytes());
        h.update(name.as_bytes());
        h.update(len.to_le_bytes());
        h.update(mtime.to_le_bytes());
        h.update(ino.to_le_bytes());
    }
    h.finalize().into()
}

/// Runs the persistent warm GPU HTTP/JSON-RPC server on `addr` (e.g. `127.0.0.1:7755`).
pub fn serve(addr: &str) -> crate::Result<()> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| crate::Error::Gpu(format!("wrela-host --serve bind {addr}: {e}")))?;
    let local_addr = listener.local_addr().ok();
    let local_port = local_addr.map(|a| a.port()).unwrap_or(0);
    let token = load_or_create_token(local_port)?;
    let allowed_roots = default_allowed_roots();
    let default_idle = if crate::low_ram_machine() { 20 * 60 } else { DEFAULT_IDLE_SECS };
    let idle_secs = std::env::var("WRELA_SERVE_IDLE_SECS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(default_idle);
    let cfg = ServerConfig { token, allowed_roots, idle_limit: Duration::from_secs(idle_secs) };
    eprintln!("wrela-host --serve listening on http://{addr} (idle exit {idle_secs}s)");

    // Dedicated blocking acceptor thread removes the 25 ms polling delay and idle CPU wakeups.
    let stop_accept = Arc::new(AtomicBool::new(false));
    let stop_flag = Arc::clone(&stop_accept);
    let (tx, rx) = mpsc::channel::<TcpStream>();
    let accept_thread = std::thread::Builder::new()
        .name("serve-accept".into())
        .spawn(move || {
            for incoming in listener.incoming() {
                if stop_flag.load(Ordering::Acquire) {
                    break;
                }
                if let Ok(stream) = incoming
                    && tx.send(stream).is_err()
                {
                    break;
                }
            }
        })
        .map_err(|e| crate::Error::Gpu(format!("spawn serve-accept: {e}")))?;

    let mut state = WarmState::new();
    let mut last_activity = Instant::now();
    let mut last_evict_check = Instant::now();
    loop {
        let idle_rem = cfg.idle_limit.saturating_sub(last_activity.elapsed());
        if idle_rem.is_zero() {
            eprintln!("wrela-host --serve idle timeout reached; exiting cleanly");
            break;
        }
        let wait = if state.slots.is_empty() {
            idle_rem
        } else {
            idle_rem.min(EVICT_CHECK_INTERVAL.saturating_sub(last_evict_check.elapsed()).max(Duration::from_millis(50)))
        };
        match rx.recv_timeout(wait) {
            Ok(mut stream) => {
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(60)));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(60)));
                last_activity = Instant::now();
                let shutdown = handle_http(&mut stream, &mut state, &cfg);
                if shutdown {
                    break;
                }
                if last_evict_check.elapsed() >= EVICT_CHECK_INTERVAL {
                    last_evict_check = Instant::now();
                    state.evict_idle_and_pressured();
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                if last_activity.elapsed() >= cfg.idle_limit {
                    eprintln!("wrela-host --serve idle timeout reached; exiting cleanly");
                    break;
                }
                if last_evict_check.elapsed() >= EVICT_CHECK_INTERVAL {
                    last_evict_check = Instant::now();
                    state.evict_idle_and_pressured();
                }
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    stop_accept.store(true, Ordering::Release);
    drop(rx);
    if let Some(a) = local_addr {
        let _ = TcpStream::connect_timeout(&a, Duration::from_millis(200));
    }
    let _ = accept_thread.join();
    Ok(())
}

fn load_or_create_token(port: u16) -> crate::Result<String> {
    let token = if let Ok(env_tok) = std::env::var("WRELA_SERVE_TOKEN")
        && !env_tok.trim().is_empty()
    {
        env_tok.trim().to_string()
    } else {
        generate_token()?
    };
    let tok_path = token_file_path(port);
    if let Some(parent) = tok_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    write_secret_file(&tok_path, &token)
        .map_err(|e| crate::Error::Gpu(format!("write token {}: {e}", tok_path.display())))?;
    eprintln!("wrela-host --serve auth token written to {}", tok_path.display());
    Ok(token)
}

fn token_file_path(port: u16) -> PathBuf {
    if let Ok(p) = std::env::var("WRELA_SERVE_TOKEN_FILE")
        && !p.is_empty()
    {
        return PathBuf::from(p);
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".into());
    PathBuf::from(home).join(".wrela").join(format!("serve-token-{port}"))
}

fn generate_token() -> crate::Result<String> {
    let mut bytes = [0u8; 32];
    #[cfg(unix)]
    {
        let mut f = std::fs::File::open("/dev/urandom")
            .map_err(|e| crate::Error::Gpu(format!("open /dev/urandom: {e}")))?;
        f.read_exact(&mut bytes)
            .map_err(|e| crate::Error::Gpu(format!("read /dev/urandom: {e}")))?;
    }
    #[cfg(not(unix))]
    {
        use sha2::{Digest, Sha256};
        let mut h = Sha256::new();
        h.update(std::process::id().to_le_bytes());
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        h.update(nanos.to_le_bytes());
        bytes.copy_from_slice(&h.finalize());
    }
    let mut out = String::with_capacity(64);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    Ok(out)
}

fn write_secret_file(path: &Path, content: &str) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        let _ = std::fs::remove_file(path);
        let mut f =
            std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)?;
        f.write_all(content.as_bytes())?;
        f.write_all(b"\n")?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        std::fs::write(path, format!("{content}\n"))
    }
}

fn default_allowed_roots() -> Vec<PathBuf> {
    if let Ok(raw) = std::env::var("WRELA_SERVE_ROOTS")
        && !raw.trim().is_empty()
    {
        return raw
            .split(':')
            .filter(|s| !s.is_empty())
            .map(|s| {
                let p = PathBuf::from(s);
                std::fs::canonicalize(&p).unwrap_or(p)
            })
            .collect();
    }
    let mut roots = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        roots.push(std::fs::canonicalize(&cwd).unwrap_or(cwd));
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.is_empty()
    {
        let w = PathBuf::from(&home).join(".wrela");
        let _ = std::fs::create_dir_all(&w);
        roots.push(std::fs::canonicalize(&w).unwrap_or(w));
        let proj = PathBuf::from(&home).join("projects");
        if proj.is_dir() {
            roots.push(std::fs::canonicalize(&proj).unwrap_or(proj));
        }
        let wt = PathBuf::from(&home).join("worktrees");
        if wt.is_dir() {
            roots.push(std::fs::canonicalize(&wt).unwrap_or(wt));
        }
    }
    let tmp = std::env::temp_dir();
    roots.push(std::fs::canonicalize(&tmp).unwrap_or(tmp));
    #[cfg(unix)]
    {
        let slash_tmp = PathBuf::from("/tmp");
        let canon = std::fs::canonicalize(&slash_tmp).unwrap_or(slash_tmp);
        if !roots.contains(&canon) {
            roots.push(canon);
        }
    }
    roots
}

fn constant_time_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn check_auth(auth_header: Option<&str>, expected_token: &str) -> bool {
    let Some(hdr) = auth_header else { return false };
    let Some(tok) = hdr.strip_prefix("Bearer ").or_else(|| hdr.strip_prefix("bearer ")) else {
        return false;
    };
    constant_time_eq(tok.trim(), expected_token)
}

/// Resolves `path` without following a `..` escape and verifies it lies inside `allowed_roots`.
fn confine_path(path: &Path, allowed_roots: &[PathBuf]) -> Result<PathBuf, String> {
    if path.as_os_str().is_empty() {
        return Err("empty path".into());
    }
    for comp in path.components() {
        if matches!(comp, Component::ParentDir) {
            return Err(format!("path `{}` must not contain `..`", path.display()));
        }
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().unwrap_or_default().join(path)
    };
    // Canonicalize the deepest existing ancestor so symlinks cannot escape allowed roots even
    // when the target file/dir does not exist yet.
    let mut existing = abs.clone();
    let mut tail: Vec<std::ffi::OsString> = Vec::new();
    while !existing.exists() {
        let Some(name) = existing.file_name() else {
            return Err(format!("path `{}` has no existing ancestor", path.display()));
        };
        tail.push(name.to_os_string());
        let Some(parent) = existing.parent() else {
            return Err(format!("path `{}` has no existing parent", path.display()));
        };
        existing = parent.to_path_buf();
    }
    let mut resolved = std::fs::canonicalize(&existing)
        .map_err(|e| format!("canonicalize `{}`: {e}", existing.display()))?;
    for part in tail.into_iter().rev() {
        resolved.push(part);
    }
    if allowed_roots.iter().any(|r| resolved.starts_with(r)) {
        Ok(resolved)
    } else {
        Err(format!("path `{}` is outside allowed server roots", path.display()))
    }
}

/// Enforces the 8 KiB shader `kept` guard (`tools/gpu` parity) before loading or swapping a build.
fn check_kept_guard(build_dir: &Path) -> Result<(), String> {
    let manifest_path = build_dir.join("manifest.json");
    let text = std::fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    let manifest = wrela_abi::manifest::Manifest::parse(&text)
        .map_err(|e| format!("parse {}: {e}", manifest_path.display()))?;
    let over: Vec<String> = manifest
        .pipelines
        .iter()
        .filter(|p| p.kept > KEPT_LIMIT)
        .map(|p| format!("{} ({} B)", p.name, p.kept))
        .collect();
    if !over.is_empty() {
        return Err(format!(
            "refused: shader kept bytes exceed {} B limit: {}",
            KEPT_LIMIT,
            over.join(", ")
        ));
    }
    Ok(())
}

fn handle_http(stream: &mut TcpStream, state: &mut WarmState, cfg: &ServerConfig) -> bool {
    let mut req_line = String::new();
    let mut content_len: usize = 0;
    let mut auth_header: Option<String> = None;
    let mut content_type: Option<String> = None;
    let mut body: Vec<u8> = Vec::new();
    let (method, path) = {
        let mut reader = BufReader::new(&mut *stream);
        if reader.read_line(&mut req_line).is_err() || req_line.trim().is_empty() {
            return false;
        }
        let mut parts = req_line.split_whitespace();
        let (Some(m), Some(p)) = (parts.next(), parts.next()) else {
            drop(reader);
            write_json(stream, 400, &serde_json::json!({"ok": false, "error": "bad request"}));
            return false;
        };
        let mut header_count = 0usize;
        let mut h = String::new();
        loop {
            h.clear();
            if reader.read_line(&mut h).is_err() || h == "\r\n" || h == "\n" || h.is_empty() {
                break;
            }
            header_count += 1;
            if header_count > 128 {
                drop(reader);
                write_json(
                    stream,
                    400,
                    &serde_json::json!({"ok": false, "error": "too many headers"}),
                );
                return false;
            }
            if let Some((k, v)) = h.split_once(':') {
                let k = k.trim();
                let v = v.trim();
                if k.eq_ignore_ascii_case("content-length") {
                    match v.parse::<usize>() {
                        Ok(n) => content_len = n,
                        Err(_) => {
                            drop(reader);
                            write_json(
                                stream,
                                400,
                                &serde_json::json!({"ok": false, "error": "invalid content-length"}),
                            );
                            return false;
                        }
                    }
                } else if k.eq_ignore_ascii_case("authorization") {
                    auth_header = Some(v.to_string());
                } else if k.eq_ignore_ascii_case("content-type") {
                    content_type = Some(v.to_string());
                }
            }
        }
        if !check_auth(auth_header.as_deref(), &cfg.token) {
            drop(reader);
            write_json(stream, 401, &serde_json::json!({"ok": false, "error": "unauthorized"}));
            return false;
        }
        if content_len > MAX_BODY_BYTES {
            drop(reader);
            write_json(
                stream,
                413,
                &serde_json::json!({"ok": false, "error": format!("body exceeds {} bytes", MAX_BODY_BYTES)}),
            );
            return false;
        }
        if content_len > 0 {
            body.resize(content_len, 0);
            if reader.read_exact(&mut body).is_err() {
                drop(reader);
                write_json(
                    stream,
                    400,
                    &serde_json::json!({"ok": false, "error": "truncated body"}),
                );
                return false;
            }
        }
        (m, p)
    };

    if method == "GET" && path == "/health" {
        let rss_mb = state.rss_mb_cached();
        let slots_info: Vec<_> = state
            .slots
            .iter()
            .map(|s| {
                serde_json::json!({
                    "scene_key": s.scene_key,
                    "frame_index": s.frame_index,
                    "settled": s.settled,
                })
            })
            .collect();
        let last = state.slots.last();
        let (mem_total_mb, mem_avail_mb) =
            crate::system_memory_mb().map_or((None, None), |(t, a)| (Some(t), Some(a)));
        write_json(
            stream,
            200,
            &serde_json::json!({
                "ok": true,
                "adapter": state.adapter,
                "loaded": !state.slots.is_empty(),
                "pooled_pipelines": state.shared_pool.as_ref().map_or(0, |p| p.cached_pipelines()),
                "scene_key": last.map(|s| s.scene_key.as_str()).unwrap_or(""),
                "frame_index": last.map(|s| s.frame_index).unwrap_or(0),
                "slots": slots_info,
                "max_slots": state.max_slots,
                "hot_swaps": state.hot_swaps,
                "restarts": state.restarts,
                "evictions": state.evictions,
                "requests": state.requests,
                "rss_mb": rss_mb,
                "mem_avail_mb": mem_avail_mb,
                "mem_total_mb": mem_total_mb,
                "uptime_s": state.started.elapsed().as_secs_f64(),
            }),
        );
        return false;
    }

    if method == "GET" && path == "/spell-tree" {
        let json = wrela_tape_jit::workbench::spell_tree_json();
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            json.len(),
            json
        );
        let _ = stream.write_all(resp.as_bytes());
        return false;
    }

    if method == "POST" && path == "/spell" {
        let req = serde_json::from_slice::<serde_json::Value>(&body).unwrap_or_default();
        let utt = req.get("utterance").and_then(|v| v.as_str()).unwrap_or("");
        let inc = req.get("incoming").and_then(|v| v.as_str()).unwrap_or("burn air strike");
        let json = wrela_tape_jit::workbench::compile_utterance_json(utt, inc);
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            json.len(),
            json
        );
        let _ = stream.write_all(resp.as_bytes());
        return false;
    }

    if method == "POST" && path == "/trim" {
        let drop_all = serde_json::from_slice::<serde_json::Value>(&body)
            .ok()
            .and_then(|v| v.get("all").and_then(|b| b.as_bool()))
            .unwrap_or(true);
        let evicted = state.trim_slots(drop_all);
        write_json(
            stream,
            200,
            &serde_json::json!({
                "ok": true,
                "evicted": evicted,
                "slots_remaining": state.slots.len(),
                "pooled_pipelines": state.shared_pool.as_ref().map_or(0, |p| p.cached_pipelines()),
                "rss_mb": crate::process_rss_mb(),
            }),
        );
        return false;
    }

    if method == "POST" && path == "/shutdown" {
        write_json(stream, 200, &serde_json::json!({"ok": true}));
        return true;
    }

    if method == "POST" && path == "/rpc" {
        let is_json = content_type
            .as_deref()
            .is_some_and(|ct| ct.to_ascii_lowercase().starts_with("application/json"));
        if !is_json {
            write_json(
                stream,
                415,
                &serde_json::json!({"ok": false, "error": "Content-Type must be application/json"}),
            );
            return false;
        }
        state.requests += 1;
        let req: serde_json::Value = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                write_json(
                    stream,
                    400,
                    &serde_json::json!({"ok": false, "error": format!("invalid json: {e}")}),
                );
                return false;
            }
        };
        let (code, resp) = handle_rpc(&req, state, cfg);
        write_json(stream, code, &resp);
        return false;
    }

    write_json(stream, 404, &serde_json::json!({"ok": false, "error": "not found"}));
    false
}

fn write_json(stream: &mut TcpStream, status: u16, value: &serde_json::Value) {
    let payload = value.to_string();
    let reason = match status {
        200 => "OK",
        400 => "Bad Request",
        401 => "Unauthorized",
        404 => "Not Found",
        413 => "Payload Too Large",
        415 => "Unsupported Media Type",
        504 => "Gateway Timeout",
        _ => "Internal Server Error",
    };
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        payload.len()
    );
    let mut buf = Vec::with_capacity(header.len() + payload.len());
    buf.extend_from_slice(header.as_bytes());
    buf.extend_from_slice(payload.as_bytes());
    let _ = stream.write_all(&buf);
    let _ = stream.flush();
}

struct WatchdogGuard {
    state: Arc<(Mutex<bool>, Condvar)>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl WatchdogGuard {
    fn start(hard_limit: Duration) -> Self {
        let state = Arc::new((Mutex::new(false), Condvar::new()));
        let shared = Arc::clone(&state);
        let thread = std::thread::Builder::new()
            .name("serve-watchdog".into())
            .spawn(move || {
                let (lock, cvar) = &*shared;
                let mut done = lock.lock().unwrap_or_else(|e| e.into_inner());
                let deadline = Instant::now() + hard_limit;
                while !*done {
                    let rem = deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        eprintln!(
                            "wrela-host --serve: GPU request exceeded hard watchdog ({:.0}s); exiting",
                            hard_limit.as_secs_f64()
                        );
                        std::process::exit(124);
                    }
                    let (guard, res) =
                        cvar.wait_timeout(done, rem).unwrap_or_else(|e| e.into_inner());
                    done = guard;
                    if res.timed_out() && !*done {
                        eprintln!(
                            "wrela-host --serve: GPU request exceeded hard watchdog ({:.0}s); exiting",
                            hard_limit.as_secs_f64()
                        );
                        std::process::exit(124);
                    }
                }
            })
            .ok();
        Self { state, thread }
    }
}

impl Drop for WatchdogGuard {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.state;
        *lock.lock().unwrap_or_else(|e| e.into_inner()) = true;
        cvar.notify_one();
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
    }
}

fn validate_rpc_params(req: &serde_json::Value) -> Result<(u32, f64, (u32, u32), u64), String> {
    let frames_raw = req.get("frames").and_then(|v| v.as_u64()).unwrap_or(1);
    if frames_raw == 0 || frames_raw > u64::from(MAX_FRAMES) {
        return Err(format!("frames must be in 1..={MAX_FRAMES}, got {frames_raw}"));
    }
    let fps = req.get("fps").and_then(|v| v.as_f64()).unwrap_or(60.0);
    if !fps.is_finite() || !(0.1..=1000.0).contains(&fps) {
        return Err(format!("fps must be finite and in 0.1..=1000.0, got {fps}"));
    }
    let (width, height) = match req.get("size") {
        None => (640u32, 360u32),
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| "size must be [width, height]".to_string())?;
            let w = arr.first().and_then(|x| x.as_u64()).ok_or("size[0] must be u32")?;
            let h = arr.get(1).and_then(|x| x.as_u64()).ok_or("size[1] must be u32")?;
            if w == 0 || h == 0 || w > u64::from(MAX_DIM) || h > u64::from(MAX_DIM) {
                return Err(format!("size must be in 1..={MAX_DIM} x 1..={MAX_DIM}, got {w}x{h}"));
            }
            (w as u32, h as u32)
        }
    };
    let timeout_s = req
        .get("timeout_s")
        .and_then(|v| v.as_u64())
        .unwrap_or(DEFAULT_REQ_TIMEOUT_SECS)
        .clamp(1, MAX_REQ_TIMEOUT_SECS);
    Ok((frames_raw as u32, fps, (width, height), timeout_s))
}

/// Acquires the machine-wide GPU lock (`WRELA_GPU_LOCK` or `~/.wrela/gpu.lock`, matching
/// `tools/gpulock.py` and `tool::drive::gpu_lock`) for the duration of a single GPU RPC request
/// so an idle warm server never blocks `tools/gpu`, `tools/gate`, or `wrela tool` GPU tests.
fn acquire_gpu_lock(what: &str, due: Instant) -> Result<Option<std::fs::File>, String> {
    if std::env::var_os("WRELA_GPU_LOCK_HELD").is_some() {
        return Ok(None);
    }
    let path = match std::env::var_os("WRELA_GPU_LOCK") {
        Some(p) if !p.is_empty() => PathBuf::from(p),
        _ => {
            let home = std::env::var_os("HOME").ok_or("gpu lock: no HOME")?;
            PathBuf::from(home).join(".wrela").join("gpu.lock")
        }
    };
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("gpu lock dir: {e}"))?;
    }
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(&path)
        .map_err(|e| format!("gpu lock `{}`: {e}", path.display()))?;
    use std::io::Seek;
    loop {
        match file.try_lock() {
            Ok(()) => break,
            Err(std::fs::TryLockError::WouldBlock) => {}
            Err(std::fs::TryLockError::Error(e)) => return Err(format!("gpu lock: {e}")),
        }
        if Instant::now() >= due {
            let mut holder = String::new();
            let _ = file.seek(std::io::SeekFrom::Start(0));
            let _ = file.read_to_string(&mut holder);
            let holder = holder.trim();
            let holder = if holder.is_empty() { "another job" } else { holder };
            return Err(format!("timed out waiting for GPU lock (held by {holder})"));
        }
        std::thread::sleep(Duration::from_millis(25));
    }
    let _ = file.set_len(0);
    let _ = writeln!(file, "pid {}: wrela-host --serve {what}", std::process::id());
    Ok(Some(file))
}

fn handle_rpc(
    req: &serde_json::Value,
    state: &mut WarmState,
    cfg: &ServerConfig,
) -> (u16, serde_json::Value) {
    let t_all = Instant::now();
    let Some(build_dir_s) = req.get("build_dir").and_then(|v| v.as_str()) else {
        return (400, serde_json::json!({"ok": false, "error": "missing build_dir"}));
    };
    let build_dir = match confine_path(Path::new(build_dir_s), &cfg.allowed_roots) {
        Ok(p) => p,
        Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
    };
    let (frames, fps, (width, height), timeout_s) = match validate_rpc_params(req) {
        Ok(v) => v,
        Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
    };

    let png_out = match req.get("png_out").and_then(|v| v.as_str()) {
        Some(s) => match confine_path(Path::new(s), &cfg.allowed_roots) {
            Ok(p) => Some(p),
            Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
        },
        None => None,
    };
    let aov_dir = match req.get("aov_dir").and_then(|v| v.as_str()) {
        Some(s) => match confine_path(Path::new(s), &cfg.allowed_roots) {
            Ok(p) => Some(p),
            Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
        },
        None => None,
    };
    let mp4_out = match req.get("mp4_out").and_then(|v| v.as_str()) {
        Some(s) => match confine_path(Path::new(s), &cfg.allowed_roots) {
            Ok(p) => Some(p),
            Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
        },
        None => None,
    };
    let clip_fps = req.get("clip_fps").and_then(|v| v.as_f64()).unwrap_or(fps).clamp(1.0, 120.0);
    let settle_if_cold = req.get("settle_if_cold").and_then(|v| v.as_bool()).unwrap_or(false);
    let settle_max = req
        .get("settle_max")
        .and_then(|v| v.as_u64())
        .unwrap_or(120)
        .clamp(1, u64::from(MAX_FRAMES)) as u32;
    let storage_dir = match req.get("storage_dir").and_then(|v| v.as_str()) {
        Some(s) => match confine_path(Path::new(s), &cfg.allowed_roots) {
            Ok(p) => Some(p),
            Err(e) => return (400, serde_json::json!({"ok": false, "error": e})),
        },
        None => None,
    };

    // Optional inline delta files (`{ "filename": "<base64>" }`) written into build_dir.
    if let Some(deltas) = req.get("delta_files").and_then(|v| v.as_object()) {
        let _ = std::fs::create_dir_all(&build_dir);
        for (name, val) in deltas {
            if !wrela_abi::manifest::plain_file_name(name) {
                return (
                    400,
                    serde_json::json!({"ok": false, "error": format!("unsafe delta file `{name}`")}),
                );
            }
            if let Some(b64) = val.as_str() {
                match b64_decode(b64) {
                    Ok(bytes) => {
                        if let Err(e) = std::fs::write(build_dir.join(name), bytes) {
                            return (
                                500,
                                serde_json::json!({"ok": false, "error": format!("write {name}: {e}")}),
                            );
                        }
                    }
                    Err(e) => {
                        return (
                            400,
                            serde_json::json!({"ok": false, "error": format!("base64 {name}: {e}")}),
                        );
                    }
                }
            }
        }
    }

    if let Err(e) = check_kept_guard(&build_dir) {
        return (400, serde_json::json!({"ok": false, "error": e}));
    }

    let scene_key =
        req.get("scene_key").and_then(|v| v.as_str()).unwrap_or(build_dir_s).to_string();
    let until = req.get("until").and_then(|v| v.as_str()).map(String::from);
    let reset = req.get("reset").and_then(|v| v.as_bool()).unwrap_or(false);
    let fixed_time = req.get("fixed_time").and_then(|v| v.as_f64()).map(|v| v as f32);
    let want_timestamps = req.get("timestamps").and_then(|v| v.as_bool()).unwrap_or(false);
    let serial = req.get("serial").and_then(|v| v.as_bool()).unwrap_or(false);
    let want_png_b64 = req.get("png_base64").and_then(|v| v.as_bool()).unwrap_or(false);
    let timing = if want_timestamps {
        if serial { Timing::Serial } else { Timing::Span }
    } else {
        Timing::Off
    };

    let opts = Options {
        timing,
        storage: storage_dir.or_else(|| Some(default_storage_dir(&scene_key))),
        quiet: true,
        defer_init: true,
        shared_pool: state.shared_pool.clone(),
        ..Options::default()
    };

    let soft_deadline = Instant::now() + Duration::from_secs(timeout_s);
    let _gpu_lock = match acquire_gpu_lock(&scene_key, soft_deadline) {
        Ok(l) => l,
        Err(e) => return (504, serde_json::json!({"ok": false, "error": e})),
    };
    let _watchdog = WatchdogGuard::start(Duration::from_secs(timeout_s + 15));

    let mut hot_swapped = false;
    let compiled_pipelines;
    let t_swap = Instant::now();
    let cur_stamp = build_dir_stamp(&build_dir);

    let existing_idx =
        state.slots.iter().position(|s| s.scene_key == scene_key && s.timing == timing);

    if let Some(idx) = existing_idx {
        let mut slot = state.slots.remove(idx);
        if !reset && slot.build_dir == build_dir && slot.build_stamp == cur_stamp {
            hot_swapped = true;
            compiled_pipelines = 0;
            state.hot_swaps += 1;
            state.slots.push(slot);
        } else if !reset {
            match slot.host.swap_shaders_in_place(&build_dir) {
                Ok(sw) if sw.hot_swapped => {
                    hot_swapped = true;
                    compiled_pipelines = sw.compiled_pipelines;
                    slot.build_dir = build_dir.clone();
                    slot.build_stamp = cur_stamp;
                    state.hot_swaps += 1;
                    state.slots.push(slot);
                }
                Ok(_) => {
                    let before = slot.host.pipelines_built();
                    if let Err(e) =
                        slot.host.restart_in(&build_dir, &opts).and_then(|()| slot.host.init())
                    {
                        return (
                            500,
                            serde_json::json!({"ok": false, "error": format!("restart failed: {e}")}),
                        );
                    }
                    compiled_pipelines = slot.host.pipelines_built().saturating_sub(before);
                    slot.frame_index = 0;
                    slot.settled = false;
                    slot.build_dir = build_dir.clone();
                    slot.build_stamp = cur_stamp;
                    state.restarts += 1;
                    state.slots.push(slot);
                }
                Err(e) => {
                    state.slots.push(slot);
                    return (
                        500,
                        serde_json::json!({"ok": false, "error": format!("shader swap failed: {e}")}),
                    );
                }
            }
        } else {
            let before = slot.host.pipelines_built();
            if let Err(e) = slot.host.restart_in(&build_dir, &opts).and_then(|()| slot.host.init())
            {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("restart failed: {e}")}),
                );
            }
            compiled_pipelines = slot.host.pipelines_built().saturating_sub(before);
            slot.frame_index = 0;
            slot.settled = false;
            slot.build_dir = build_dir.clone();
            slot.build_stamp = cur_stamp;
            state.restarts += 1;
            state.slots.push(slot);
        }
    } else if state.slots.len() >= state.max_slots {
        // Evict LRU slot (index 0) and reuse its GPU device + compiled pipeline cache via restart_in.
        let mut slot = state.slots.remove(0);
        let before = slot.host.pipelines_built();
        if let Err(e) = slot.host.restart_in(&build_dir, &opts).and_then(|()| slot.host.init()) {
            return (
                500,
                serde_json::json!({"ok": false, "error": format!("restart failed: {e}")}),
            );
        }
        compiled_pipelines = slot.host.pipelines_built().saturating_sub(before);
        slot.scene_key = scene_key.clone();
        slot.timing = timing;
        slot.frame_index = 0;
        slot.settled = false;
        slot.build_dir = build_dir.clone();
        slot.build_stamp = cur_stamp;
        state.restarts += 1;
        state.slots.push(slot);
    } else {
        match Host::load_with(&build_dir, &opts).and_then(|mut h| {
            h.init()?;
            Ok(h)
        }) {
            Ok(mut h) => {
                if state.shared_pool.is_none() {
                    state.shared_pool = Some(h.ensure_shared_pool());
                }
                compiled_pipelines = h.pipelines_built();
                state.slots.push(WarmSlot {
                    host: h,
                    scene_key: scene_key.clone(),
                    timing,
                    frame_index: 0,
                    settled: false,
                    build_dir: build_dir.clone(),
                    build_stamp: cur_stamp,
                    last_used: Instant::now(),
                });
                state.restarts += 1;
            }
            Err(e) => {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("load failed: {e}")}),
                );
            }
        }
    }
    let swap_ms = t_swap.elapsed().as_secs_f64() * 1e3;

    let slot = state.slots.last_mut().expect("active slot");
    slot.last_used = Instant::now();
    let _ = slot.host.take_logs();
    let t_run = Instant::now();
    let mut logs: Vec<String> = Vec::new();
    let mut frames_executed = 0u32;
    let mut matched_until = false;

    // Optional automatic one-time settle on cold load/restart before running the requested frames
    // or starting MP4 capture.
    if settle_if_cold && !slot.settled {
        let mut quiet_streak = 0u32;
        for _ in 0..settle_max {
            if Instant::now() >= soft_deadline {
                return (
                    504,
                    serde_json::json!({
                        "ok": false,
                        "hot_swapped": hot_swapped,
                        "swap_ms": swap_ms,
                        "frames_run": frames_executed,
                        "error": format!("settle exceeded {timeout_s}s timeout"),
                    }),
                );
            }
            let t = fixed_time.unwrap_or_else(|| frame_time(slot.frame_index, fps));
            if let Err(e) = slot.host.frame(t, width, height) {
                return (
                    500,
                    serde_json::json!({
                        "ok": false,
                        "hot_swapped": hot_swapped,
                        "swap_ms": swap_ms,
                        "error": format!("settle frame {} failed: {e}", slot.frame_index),
                    }),
                );
            }
            slot.frame_index += 1;
            frames_executed += 1;
            let step_logs = slot.host.take_logs();
            let done_line = step_logs.iter().any(|l| l.contains("settled"));
            let quiet_line = step_logs.iter().any(|l| l.contains("asked 0, taken 0"));
            if quiet_line {
                quiet_streak += 1;
            } else if step_logs.iter().any(|l| l.contains("asked ")) {
                quiet_streak = 0;
            }
            if done_line || (slot.frame_index >= 8 && quiet_streak >= 2) {
                slot.settled = true;
                break;
            }
        }
        // Clear warmup timings so returned timestamps reflect only the requested frames.
        if want_timestamps {
            let _ = slot.host.take_timings();
        }
        slot.settled = true;
    }

    // Optional live raw-RGBA streaming to ffmpeg (zero PNG disk I/O, overlapped encoding).
    let mut mp4_written: Option<String> = None;
    let mut ffmpeg_pipe: Option<(
        std::sync::mpsc::SyncSender<Vec<u8>>,
        std::thread::JoinHandle<Result<(), String>>,
        std::process::Child,
    )> = None;
    if let Some(ref mp4_path) = mp4_out {
        if let Some(parent) = mp4_path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let mut child = match std::process::Command::new("ffmpeg")
            .args([
                "-y",
                "-loglevel",
                "error",
                "-f",
                "rawvideo",
                "-pix_fmt",
                "rgba",
                "-s",
                &format!("{width}x{height}"),
                "-r",
                &format!("{clip_fps:.3}"),
                "-i",
                "pipe:0",
                "-c:v",
                "libx264",
                "-preset",
                "ultrafast",
                "-crf",
                "22",
                "-pix_fmt",
                "yuv420p",
            ])
            .arg(mp4_path)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::piped())
            .spawn()
        {
            Ok(c) => c,
            Err(e) => {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("spawn ffmpeg: {e}")}),
                );
            }
        };
        let mut stdin = child.stdin.take().expect("piped stdin");
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(4);
        let writer = std::thread::spawn(move || -> Result<(), String> {
            while let Ok(frame_bytes) = rx.recv() {
                stdin.write_all(&frame_bytes).map_err(|e| format!("ffmpeg stdin: {e}"))?;
            }
            let _ = stdin.flush();
            Ok(())
        });
        ffmpeg_pipe = Some((tx, writer, child));
    }

    let abort_ffmpeg = |pipe: Option<(
        std::sync::mpsc::SyncSender<Vec<u8>>,
        std::thread::JoinHandle<Result<(), String>>,
        std::process::Child,
    )>,
                        mp4_path: Option<&Path>| {
        if let Some((tx, writer, mut child)) = pipe {
            drop(tx);
            let _ = child.kill();
            let _ = child.wait();
            let _ = writer.join();
            if let Some(p) = mp4_path {
                let _ = std::fs::remove_file(p);
            }
        }
    };

    for _ in 0..frames {
        if Instant::now() >= soft_deadline {
            abort_ffmpeg(ffmpeg_pipe, mp4_out.as_deref());
            return (
                504,
                serde_json::json!({
                    "ok": false,
                    "hot_swapped": hot_swapped,
                    "swap_ms": swap_ms,
                    "frames_run": frames_executed,
                    "error": format!("request exceeded {timeout_s}s timeout"),
                }),
            );
        }
        let t = fixed_time.unwrap_or_else(|| frame_time(slot.frame_index, fps));
        if let Err(e) = slot.host.frame(t, width, height) {
            abort_ffmpeg(ffmpeg_pipe, mp4_out.as_deref());
            return (
                500,
                serde_json::json!({
                    "ok": false,
                    "hot_swapped": hot_swapped,
                    "swap_ms": swap_ms,
                    "error": format!("frame {} failed: {e}", slot.frame_index),
                }),
            );
        }
        slot.frame_index += 1;
        frames_executed += 1;
        if let Some((ref tx, _, _)) = ffmpeg_pipe {
            match slot.host.read_screen() {
                Ok(rgba) => {
                    if tx.send(rgba).is_err() {
                        break;
                    }
                }
                Err(e) => {
                    abort_ffmpeg(ffmpeg_pipe, mp4_out.as_deref());
                    return (
                        500,
                        serde_json::json!({"ok": false, "error": format!("read_screen: {e}")}),
                    );
                }
            }
        }
        let step_logs = slot.host.take_logs();
        let hit_until =
            until.as_deref().is_some_and(|needle| step_logs.iter().any(|l| l.contains(needle)));
        if step_logs.iter().any(|l| l.contains("settled") || l.contains("asked 0, taken 0")) {
            slot.settled = true;
        }
        logs.extend(step_logs);
        if hit_until {
            matched_until = true;
            break;
        }
    }

    let mut encode_ms = 0.0;
    if let Some((tx, writer, child)) = ffmpeg_pipe {
        let t_enc = Instant::now();
        drop(tx);
        let write_res = writer.join().unwrap_or_else(|_| Err("ffmpeg writer panicked".into()));
        let out = child.wait_with_output();
        encode_ms = t_enc.elapsed().as_secs_f64() * 1e3;
        if let Err(e) = write_res {
            return (500, serde_json::json!({"ok": false, "error": e}));
        }
        match out {
            Ok(o) if o.status.success() => {
                mp4_written = mp4_out.map(|p| p.to_string_lossy().into_owned());
            }
            Ok(o) => {
                let err = String::from_utf8_lossy(&o.stderr).trim().to_string();
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("ffmpeg failed: {err}")}),
                );
            }
            Err(e) => {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("ffmpeg wait: {e}")}),
                );
            }
        }
    }
    let run_ms = t_run.elapsed().as_secs_f64() * 1e3;

    let timings_json = if want_timestamps {
        match slot.host.take_timings() {
            Ok(ts) => {
                let spans: Vec<_> = frame_spans(&ts)
                    .into_iter()
                    .map(|(f, ms)| serde_json::json!({"frame": f, "span_ms": ms}))
                    .collect();
                let passes: Vec<_> = ts
                    .iter()
                    .map(|t| {
                        serde_json::json!({
                            "frame": t.frame,
                            "label": t.label,
                            "us": t.nanos / 1000.0,
                        })
                    })
                    .collect();
                serde_json::json!({"spans": spans, "passes": passes})
            }
            Err(_) => serde_json::Value::Null,
        }
    } else {
        serde_json::Value::Null
    };

    let mut png_b64_out: Option<String> = None;
    let mut png_written: Option<String> = None;
    if want_png_b64 || png_out.is_some() {
        match slot.host.read_screen() {
            Ok(rgba) => match encode_png_bytes(width, height, &rgba) {
                Ok(bytes) => {
                    if let Some(p) = &png_out {
                        if let Err(e) = std::fs::write(p, &bytes) {
                            return (
                                500,
                                serde_json::json!({"ok": false, "error": format!("write_png: {}: {e}", p.display())}),
                            );
                        }
                        png_written = Some(p.to_string_lossy().into_owned());
                    }
                    if want_png_b64 {
                        png_b64_out = Some(b64_encode(&bytes));
                    }
                }
                Err(e) => {
                    return (
                        500,
                        serde_json::json!({"ok": false, "error": format!("encode_png: {e}")}),
                    );
                }
            },
            Err(e) => {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("read_screen: {e}")}),
                );
            }
        }
    }

    let tallies_json: Vec<serde_json::Value> = slot
        .host
        .last_tallies()
        .into_iter()
        .map(|t| {
            serde_json::json!({
                "pipeline": t.pipeline,
                "work": t.work,
                "invocations": t.invocations,
                "stream": t.stream,
                "mem_bytes": t.mem_bytes,
                "tex_ops": t.tex_ops,
                "atomic_ops": t.atomic_ops,
                "lines_64": t.lines_64,
                "lines_128": t.lines_128,
                "tex_lines": t.tex_lines,
                "transient_render": t.transient_render,
            })
        })
        .collect();
    let mut aovs_written: Vec<String> = Vec::new();
    if let Some(ref dir) = aov_dir {
        match slot.host.export_aovs(dir) {
            Ok(list) => aovs_written = list,
            Err(e) => {
                return (
                    500,
                    serde_json::json!({"ok": false, "error": format!("export_aovs: {e}")}),
                );
            }
        }
    }

    let vram = slot.host.vram_stats();
    let vram_alias_reused = slot.host.vram_alias_reused_bytes();
    let vram_budget_mib = slot.host.vram_budget_mib();
    let wasm_linear_mib = slot.host.wasm_linear_bytes() as f64 / (1024.0 * 1024.0);
    let mib = |b: u64| (b as f64 / (1024.0 * 1024.0) * 10.0).round() / 10.0;
    let vram_by_tag = serde_json::json!({
        "atlas": mib(vram.by_tag[wrela_gpu::VramTag::Atlas as usize]),
        "substance": mib(vram.by_tag[wrela_gpu::VramTag::Substance as usize]),
        "index": mib(vram.by_tag[wrela_gpu::VramTag::Index as usize]),
        "radiance_cache": mib(vram.by_tag[wrela_gpu::VramTag::RadianceCache as usize]),
        "targets": mib(vram.by_tag[wrela_gpu::VramTag::Targets as usize]),
        "scratch": mib(vram.by_tag[wrela_gpu::VramTag::Scratch as usize]),
    });
    (
        200,
        serde_json::json!({
            "ok": true,
            "hot_swapped": hot_swapped,
            "compiled_pipelines": compiled_pipelines,
            "swap_ms": swap_ms,
            "run_ms": run_ms,
            "encode_ms": encode_ms,
            "total_ms": t_all.elapsed().as_secs_f64() * 1e3,
            "frames_run": frames_executed,
            "frame_index": slot.frame_index,
            "settled": slot.settled,
            "matched_until": matched_until,
            "logs": logs,
            "timings": timings_json,
            "tallies": tallies_json,
            "vram_live_mib": mib(vram.live_bytes),
            "vram_peak_mib": mib(vram.peak_bytes),
            "vram_budget_mib": vram_budget_mib,
            "vram_alias_reused_mib": mib(vram_alias_reused),
            "vram_by_tag": vram_by_tag,
            "wasm_linear_mib": (wasm_linear_mib * 10.0).round() / 10.0,
            "png_out": png_written,
            "png_base64": png_b64_out,
            "mp4_out": mp4_written,
            "aovs": aovs_written,
        }),
    )
}

fn default_storage_dir(scene_key: &str) -> PathBuf {
    use sha2::{Digest, Sha256};
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".into());
    let mut h = Sha256::new();
    h.update(scene_key.as_bytes());
    let hex = format!("{:x}", h.finalize());
    let dir = PathBuf::from(home).join(".wrela").join("host-storage").join(&hex[..16]);
    let _ = std::fs::create_dir_all(&dir);
    dir
}

fn encode_png_bytes(width: u32, height: u32, rgba: &[u8]) -> Result<Vec<u8>, String> {
    let est = (width as usize).saturating_mul(height as usize).min(2 * 1024 * 1024);
    let mut buf = Vec::with_capacity(est);
    let mut encoder = png::Encoder::new(&mut buf, width, height);
    encoder.set_color(png::ColorType::Rgba);
    encoder.set_depth(png::BitDepth::Eight);
    encoder.set_compression(png::Compression::Fast);
    let mut writer = encoder.write_header().map_err(|e| e.to_string())?;
    writer.write_image_data(rgba).map_err(|e| e.to_string())?;
    writer.finish().map_err(|e| e.to_string())?;
    Ok(buf)
}

fn b64_encode(data: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(data.len().div_ceil(3) * 4);
    for chunk in data.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 { TABLE[((n >> 6) & 63) as usize] as char } else { '=' });
        out.push(if chunk.len() > 2 { TABLE[(n & 63) as usize] as char } else { '=' });
    }
    out
}

fn b64_decode(s: &str) -> Result<Vec<u8>, &'static str> {
    let val = |c: u8| -> Result<u32, &'static str> {
        match c {
            b'A'..=b'Z' => Ok((c - b'A') as u32),
            b'a'..=b'z' => Ok((c - b'a' + 26) as u32),
            b'0'..=b'9' => Ok((c - b'0' + 52) as u32),
            b'+' => Ok(62),
            b'/' => Ok(63),
            _ => Err("invalid base64 byte"),
        }
    };
    let clean: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if !clean.len().is_multiple_of(4) {
        return Err("invalid base64 length");
    }
    let mut out = Vec::with_capacity(clean.len() / 4 * 3);
    for chunk in clean.chunks_exact(4) {
        let a = val(chunk[0])?;
        let b = val(chunk[1])?;
        let pad1 = chunk[2] == b'=';
        let pad2 = chunk[3] == b'=';
        let c = if pad1 { 0 } else { val(chunk[2])? };
        let d = if pad2 { 0 } else { val(chunk[3])? };
        let n = (a << 18) | (b << 12) | (c << 6) | d;
        out.push(((n >> 16) & 0xff) as u8);
        if !pad1 {
            out.push(((n >> 8) & 0xff) as u8);
        }
        if !pad2 {
            out.push((n & 0xff) as u8);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base64_roundtrip() {
        for sample in [&b""[..], b"a", b"ab", b"abc", b"wrela warm host 12345"] {
            let enc = b64_encode(sample);
            let dec = b64_decode(&enc).expect("decode");
            assert_eq!(dec, sample);
        }
    }

    #[test]
    fn auth_and_param_validation_reject_bad_inputs() {
        assert!(check_auth(Some("Bearer secret123"), "secret123"));
        assert!(!check_auth(Some("Bearer wrong"), "secret123"));
        assert!(!check_auth(None, "secret123"));

        assert!(validate_rpc_params(&serde_json::json!({"frames": 0})).is_err());
        assert!(validate_rpc_params(&serde_json::json!({"frames": 99999})).is_err());
        assert!(validate_rpc_params(&serde_json::json!({"fps": -1.0})).is_err());
        assert!(validate_rpc_params(&serde_json::json!({"size": [0, 360]})).is_err());
        assert!(validate_rpc_params(&serde_json::json!({"size": [99999, 360]})).is_err());
        assert!(
            validate_rpc_params(&serde_json::json!({"frames": 4, "fps": 60.0, "size": [640, 360]}))
                .is_ok()
        );
    }

    #[test]
    fn path_confinement_blocks_traversal_and_outside_roots() {
        let root = std::env::temp_dir().join(format!("wrela-serve-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&root);
        let canon = std::fs::canonicalize(&root).unwrap();
        let allowed = vec![canon.clone()];

        assert!(confine_path(&canon.join("ok/sub"), &allowed).is_ok());
        assert!(confine_path(&canon.join("../etc/passwd"), &allowed).is_err());
        assert!(confine_path(Path::new("/etc/passwd"), &allowed).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn kept_guard_rejects_oversized_shader() {
        let dir = std::env::temp_dir().join(format!("wrela-serve-kept-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let mut m = wrela_abi::manifest::Manifest::new("game.wasm");
        m.pipelines.push(wrela_abi::manifest::Pipeline {
            name: "huge".into(),
            shader: "p.spv".into(),
            stage: wrela_abi::manifest::Stage::Compute {
                entry: "main".into(),
                workgroup_size: [64, 1, 1],
            },
            uniform: None,
            bindings: Vec::new(),
            debug_flag: None,
            requires: Vec::new(),
            conditional: false,
            strict: false,
            standin: None,
            sizes: None,
            kept: 9000,
            work: Vec::new(),
            unbounded: Vec::new(),
            static_cost: None,
            overrides: Default::default(),
        });
        std::fs::write(dir.join("manifest.json"), m.to_json()).unwrap();
        let err = check_kept_guard(&dir).expect_err("must reject > 8192 kept");
        assert!(err.contains("9000"), "unexpected error: {err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_dir_stamp_detects_wgsl_edits_and_watchdog_drops_immediately() {
        let dir = std::env::temp_dir().join(format!("wrela-serve-stamp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("manifest.json"), "{}").unwrap();
        std::fs::write(dir.join("core_compute.wgsl"), "fn a() {}").unwrap();
        let s1 = build_dir_stamp(&dir);
        std::fs::write(dir.join("core_compute.wgsl"), "fn a() { let x = 1u; }").unwrap();
        let s2 = build_dir_stamp(&dir);
        assert_ne!(s1, s2, "build_dir_stamp must reflect .wgsl changes");
        let _ = std::fs::remove_dir_all(&dir);

        let t0 = Instant::now();
        {
            let _wd = WatchdogGuard::start(Duration::from_secs(30));
        }
        assert!(
            t0.elapsed() < Duration::from_millis(100),
            "Condvar watchdog must exit immediately on drop, took {:?}",
            t0.elapsed()
        );
    }
}
