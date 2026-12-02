//! `wrela-host --serve <addr>`: persistent warm GPU HTTP/JSON-RPC server.
//!
//! Keeps one GPU device, all compiled pipelines, and settled brick-store VRAM buffers live
//! across agent requests. When a build edit changes only shaders (leaving `game.wasm` and
//! pipeline layouts unchanged), `Host::swap_shaders_in_place` compiles only the 1–4 dirty
//! pipelines and renders the next settled frame with zero bake frames. When `game.wasm` or
//! scene selection changes, `Host::restart_in` still reuses all unchanged compiled pipelines
//! on the same device and reloads kind trees from persistent store snapshots (`storage_dir`).

use crate::{Host, Options, Timing, frame_spans, frame_time};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::time::{Duration, Instant};

struct WarmState {
    host: Option<Host>,
    scene_key: String,
    timing: Timing,
    frame_index: u32,
    hot_swaps: u64,
    restarts: u64,
    requests: u64,
    started: Instant,
}

impl WarmState {
    fn new() -> Self {
        Self {
            host: None,
            scene_key: String::new(),
            timing: Timing::Off,
            frame_index: 0,
            hot_swaps: 0,
            restarts: 0,
            requests: 0,
            started: Instant::now(),
        }
    }
}

/// Runs the persistent warm GPU HTTP/JSON-RPC server on `addr` (e.g. `127.0.0.1:7755`).
pub fn serve(addr: &str) -> crate::Result<()> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| crate::Error::Gpu(format!("wrela-host --serve bind {addr}: {e}")))?;
    eprintln!("wrela-host --serve listening on http://{addr}");
    let mut state = WarmState::new();
    for stream in listener.incoming() {
        let Ok(mut stream) = stream else { continue };
        let _ = stream.set_read_timeout(Some(Duration::from_secs(300)));
        let shutdown = handle_http(&mut stream, &mut state);
        if shutdown {
            break;
        }
    }
    Ok(())
}

fn handle_http(stream: &mut TcpStream, state: &mut WarmState) -> bool {
    let mut reader = match stream.try_clone() {
        Ok(s) => BufReader::new(s),
        Err(_) => return false,
    };
    let mut req_line = String::new();
    if reader.read_line(&mut req_line).is_err() || req_line.trim().is_empty() {
        return false;
    }
    let parts: Vec<&str> = req_line.split_whitespace().collect();
    if parts.len() < 2 {
        write_json(stream, 400, &serde_json::json!({"ok": false, "error": "bad request"}));
        return false;
    }
    let (method, path) = (parts[0], parts[1]);
    let mut content_len = 0usize;
    loop {
        let mut h = String::new();
        if reader.read_line(&mut h).is_err() || h == "\r\n" || h == "\n" || h.is_empty() {
            break;
        }
        if let Some((k, v)) = h.split_once(':')
            && k.eq_ignore_ascii_case("content-length")
        {
            content_len = v.trim().parse().unwrap_or(0);
        }
    }
    let mut body = vec![0u8; content_len];
    if content_len > 0 && reader.read_exact(&mut body).is_err() {
        write_json(stream, 400, &serde_json::json!({"ok": false, "error": "truncated body"}));
        return false;
    }

    if method == "GET" && path == "/health" {
        let adapter = crate::adapter_report()
            .map(|r| r.lines().next().unwrap_or("unknown").to_string())
            .unwrap_or_else(|_| "unknown".into());
        write_json(
            stream,
            200,
            &serde_json::json!({
                "ok": true,
                "adapter": adapter,
                "loaded": state.host.is_some(),
                "scene_key": state.scene_key,
                "frame_index": state.frame_index,
                "hot_swaps": state.hot_swaps,
                "restarts": state.restarts,
                "requests": state.requests,
                "uptime_s": state.started.elapsed().as_secs_f64(),
            }),
        );
        return false;
    }

    if method == "POST" && path == "/shutdown" {
        write_json(stream, 200, &serde_json::json!({"ok": true}));
        return true;
    }

    if method == "POST" && path == "/rpc" {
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
        let resp = handle_rpc(&req, state);
        let code = if resp.get("ok").and_then(|v| v.as_bool()) == Some(true) { 200 } else { 500 };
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
        404 => "Not Found",
        _ => "Internal Server Error",
    };
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        payload.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(payload.as_bytes());
    let _ = stream.flush();
}

fn handle_rpc(req: &serde_json::Value, state: &mut WarmState) -> serde_json::Value {
    let t_all = Instant::now();
    let Some(build_dir_s) = req.get("build_dir").and_then(|v| v.as_str()) else {
        return serde_json::json!({"ok": false, "error": "missing build_dir"});
    };
    let build_dir = PathBuf::from(build_dir_s);

    // Optional inline delta files (`{ "filename": "<base64>" }`) written atomically into build_dir.
    if let Some(deltas) = req.get("delta_files").and_then(|v| v.as_object()) {
        let _ = std::fs::create_dir_all(&build_dir);
        for (name, val) in deltas {
            if !wrela_abi::manifest::plain_file_name(name) {
                return serde_json::json!({"ok": false, "error": format!("unsafe delta file `{name}`")});
            }
            if let Some(b64) = val.as_str() {
                match b64_decode(b64) {
                    Ok(bytes) => {
                        if let Err(e) = std::fs::write(build_dir.join(name), bytes) {
                            return serde_json::json!({"ok": false, "error": format!("write {name}: {e}")});
                        }
                    }
                    Err(e) => {
                        return serde_json::json!({"ok": false, "error": format!("base64 {name}: {e}")});
                    }
                }
            }
        }
    }

    let scene_key = req
        .get("scene_key")
        .and_then(|v| v.as_str())
        .unwrap_or(build_dir_s)
        .to_string();
    let frames = req.get("frames").and_then(|v| v.as_u64()).unwrap_or(1).max(1) as u32;
    let fps = req.get("fps").and_then(|v| v.as_f64()).unwrap_or(60.0);
    let (width, height) = req
        .get("size")
        .and_then(|v| v.as_array())
        .and_then(|a| Some((a.first()?.as_u64()? as u32, a.get(1)?.as_u64()? as u32)))
        .unwrap_or((640, 360));
    let until = req.get("until").and_then(|v| v.as_str()).map(String::from);
    let reset = req.get("reset").and_then(|v| v.as_bool()).unwrap_or(false);
    let want_timestamps = req.get("timestamps").and_then(|v| v.as_bool()).unwrap_or(false);
    let serial = req.get("serial").and_then(|v| v.as_bool()).unwrap_or(false);
    let want_png_b64 = req.get("png_base64").and_then(|v| v.as_bool()).unwrap_or(false);
    let png_out = req.get("png_out").and_then(|v| v.as_str()).map(PathBuf::from);
    let storage_dir = req.get("storage_dir").and_then(|v| v.as_str()).map(PathBuf::from);
    let timing = if want_timestamps {
        if serial { Timing::Serial } else { Timing::Span }
    } else {
        Timing::Off
    };

    let opts = Options {
        timing,
        storage: storage_dir.or_else(|| Some(default_snapshot_dir(&scene_key))),
        quiet: true,
        defer_init: true,
        ..Options::default()
    };

    let mut hot_swapped = false;
    let compiled_pipelines;
    let t_swap = Instant::now();

    let can_try_hot = !reset && state.host.is_some() && state.scene_key == scene_key && state.timing == timing;
    if can_try_hot {
        let host = state.host.as_mut().expect("host checked");
        match host.swap_shaders_in_place(&build_dir) {
            Ok(sw) if sw.hot_swapped => {
                hot_swapped = true;
                compiled_pipelines = sw.compiled_pipelines;
                state.hot_swaps += 1;
            }
            Ok(_) => {
                // `game.wasm` or pipeline signatures changed: restart on same GPU device, keeping
                // unchanged compiled pipelines!
                let before = host.pipelines_built();
                if let Err(e) = host.restart_in(&build_dir, &opts).and_then(|()| host.init()) {
                    state.host = None;
                    return serde_json::json!({"ok": false, "error": format!("restart failed: {e}")});
                }
                compiled_pipelines = host.pipelines_built().saturating_sub(before);
                state.frame_index = 0;
                state.restarts += 1;
            }
            Err(e) => {
                return serde_json::json!({"ok": false, "error": format!("shader swap failed: {e}")});
            }
        }
    } else if let Some(host) = state.host.as_mut() {
        let before = host.pipelines_built();
        if let Err(e) = host.restart_in(&build_dir, &opts).and_then(|()| host.init()) {
            state.host = None;
            return serde_json::json!({"ok": false, "error": format!("restart failed: {e}")});
        }
        compiled_pipelines = host.pipelines_built().saturating_sub(before);
        state.scene_key = scene_key.clone();
        state.timing = timing;
        state.frame_index = 0;
        state.restarts += 1;
    } else {
        match Host::load_with(&build_dir, &opts).and_then(|mut h| {
            h.init()?;
            Ok(h)
        }) {
            Ok(mut h) => {
                compiled_pipelines = h.pipelines_built();
                state.host = Some(h);
                state.scene_key = scene_key.clone();
                state.timing = timing;
                state.frame_index = 0;
                state.restarts += 1;
            }
            Err(e) => {
                return serde_json::json!({"ok": false, "error": format!("load failed: {e}")});
            }
        }
    }
    let swap_ms = t_swap.elapsed().as_secs_f64() * 1e3;

    let host = state.host.as_mut().expect("host loaded");
    let _ = host.take_logs();
    let t_run = Instant::now();
    let mut logs: Vec<String> = Vec::new();
    let mut frames_executed = 0u32;
    let mut matched_until = false;

    for _ in 0..frames {
        let t = frame_time(state.frame_index, fps);
        if let Err(e) = host.frame(t, width, height) {
            return serde_json::json!({
                "ok": false,
                "hot_swapped": hot_swapped,
                "swap_ms": swap_ms,
                "error": format!("frame {} failed: {e}", state.frame_index),
            });
        }
        state.frame_index += 1;
        frames_executed += 1;
        let step_logs = host.take_logs();
        let hit_until = until
            .as_deref()
            .is_some_and(|needle| step_logs.iter().any(|l| l.contains(needle)));
        logs.extend(step_logs);
        if hit_until {
            matched_until = true;
            break;
        }
    }
    let run_ms = t_run.elapsed().as_secs_f64() * 1e3;

    let timings_json = if want_timestamps {
        match host.take_timings() {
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
        match host.read_screen() {
            Ok(rgba) => {
                if let Some(p) = &png_out {
                    if let Err(e) = crate::image::write_png(p, width, height, &rgba) {
                        return serde_json::json!({"ok": false, "error": format!("write_png: {e}")});
                    }
                    png_written = Some(p.to_string_lossy().into_owned());
                }
                if want_png_b64 {
                    match encode_png_bytes(width, height, &rgba) {
                        Ok(bytes) => png_b64_out = Some(b64_encode(&bytes)),
                        Err(e) => {
                            return serde_json::json!({"ok": false, "error": format!("encode_png: {e}")});
                        }
                    }
                }
            }
            Err(e) => {
                return serde_json::json!({"ok": false, "error": format!("read_screen: {e}")});
            }
        }
    }

    serde_json::json!({
        "ok": true,
        "hot_swapped": hot_swapped,
        "compiled_pipelines": compiled_pipelines,
        "swap_ms": swap_ms,
        "run_ms": run_ms,
        "total_ms": t_all.elapsed().as_secs_f64() * 1e3,
        "frames_run": frames_executed,
        "frame_index": state.frame_index,
        "matched_until": matched_until,
        "logs": logs,
        "timings": timings_json,
        "png_out": png_written,
        "png_base64": png_b64_out,
    })
}

fn default_snapshot_dir(scene_key: &str) -> PathBuf {
    use sha2::{Digest, Sha256};
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".into());
    let mut h = Sha256::new();
    h.update(scene_key.as_bytes());
    let hex = format!("{:x}", h.finalize());
    let dir = PathBuf::from(home).join(".wrela").join("store-snapshots").join(&hex[..16]);
    let _ = std::fs::create_dir_all(&dir);
    dir
}

fn encode_png_bytes(width: u32, height: u32, rgba: &[u8]) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    let mut encoder = png::Encoder::new(&mut buf, width, height);
    encoder.set_color(png::ColorType::Rgba);
    encoder.set_depth(png::BitDepth::Eight);
    encoder.set_compression(png::Compression::Fast);
    let mut writer = encoder.write_header().map_err(|e| e.to_string())?;
    writer.write_image_data(rgba).map_err(|e| e.to_string())?;
    drop(writer);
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
}
