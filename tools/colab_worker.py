#!/usr/bin/env python3
"""Remote Colab GPU & CPU worker daemon: serves multi-worktree source deltas, builds, tests,
simulations (`wrela-sim`), warm `wrela-host --serve` frames, and isolated GPU jobs.

Runs inside a Colab VM on 127.0.0.1:<port>, reached by the local `tools/colab broker` over a
single forwarded OpenSSH ControlMaster tunnel.
- Bounded CPU semaphore (`CPU_SEM`) lets multiple worktrees build, test, and simulate concurrently
  across the L4's 12 vCPUs & 53 GB RAM while sharing global pipeline/const/test caches.
- Single GPU lock (`GPU_LOCK`) serializes warm `--serve` frames and raw `/gpu` runs cleanly.
- Each worktree is materialized in an isolated directory (`/tmp/wrela-work/<wt_id>/`) via
  hardlinks from the content-addressed blob store (`/tmp/wrela_blobs/`) so agents in different
  worktrees sharing one L4 never collide.
"""

import base64
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

REMOTE_ROOT = "/content/wrela-next"
BLOB_DIR = "/tmp/wrela_blobs"
BUILD_DIR = "/tmp/wrela_builds"
WORK_DIR = "/tmp/wrela-work"
CACHE_ROOT = "/tmp/wrela_cache"
SERVE_ADDR = os.environ.get("WRELA_SERVE_ADDR", "127.0.0.1:7755")
SERVE_URL = os.environ.get("WRELA_HOST_SERVE_URL", f"http://{SERVE_ADDR}")
SERVE_LOG = "/tmp/wrela-serve.log"
SERVE_PROC = None
SERVE_LOCK = threading.Lock()
WT_LOCKS_GUARD = threading.Lock()
WT_LOCKS = {}

GPU_LOCK = threading.Lock()
CPU_MAX = max(2, min(6, (os.cpu_count() or 4) // 2))
CPU_SEM = threading.BoundedSemaphore(CPU_MAX)

STATS_LOCK = threading.Lock()
STATS = {
    "started_at": time.time(),
    "jobs_ok": 0,
    "jobs_err": 0,
    "active_gpu": 0,
    "queued_gpu": 0,
    "active_cpu": 0,
    "queued_cpu": 0,
}

TALLY_RE = re.compile(
    r"^tally frame (\d+) (\S+) (\d+) (\d+) (\d+)(?: (\d+) (\d+) (\d+)(?: (\d+) (\d+) (\d+))?)?$"
)


def wt_lock(wt_id):
    with WT_LOCKS_GUARD:
        lk = WT_LOCKS.get(wt_id)
        if lk is None:
            lk = threading.Lock()
            WT_LOCKS[wt_id] = lk
        return lk


def valid_id(s):
    return bool(s) and len(s) <= 64 and all(c.isalnum() or c in "-_" for c in s)


def ensure_dirs():
    os.makedirs(BLOB_DIR, exist_ok=True)
    os.makedirs(BUILD_DIR, exist_ok=True)
    os.makedirs(WORK_DIR, exist_ok=True)
    os.makedirs(os.path.join(CACHE_ROOT, "pipelines"), exist_ok=True)
    os.makedirs(os.path.join(CACHE_ROOT, "consts"), exist_ok=True)
    os.makedirs(os.path.join(CACHE_ROOT, "tests"), exist_ok=True)


def blob_path(sha):
    if len(sha) != 64 or any(c not in "0123456789abcdef" for c in sha):
        raise ValueError(f"invalid sha256: {sha!r}")
    return os.path.join(BLOB_DIR, sha)


def safe_rel(rel):
    norm = os.path.normpath(rel)
    if norm.startswith("/") or norm.startswith("..") or "/../" in norm:
        raise ValueError(f"unsafe relative path: {rel!r}")
    return norm


def bin_path(name):
    return os.path.join(REMOTE_ROOT, "toolchain/target/release", name)


def broker_toolchain_hash():
    p = os.path.join(REMOTE_ROOT, ".wrela-toolchain-hash")
    if os.path.isfile(p):
        try:
            return open(p).read().strip()
        except OSError:
            pass
    return ""


def gpu_env(validate=False):
    env = dict(os.environ)
    env["PATH"] = f"{os.path.expanduser('~')}/.cargo/bin:" + env.get("PATH", "")
    env["VK_ICD_FILENAMES"] = "/etc/vulkan/icd.d/nvidia_icd.json"
    env["LD_LIBRARY_PATH"] = "/usr/lib64-nvidia" + (
        ":" + env["LD_LIBRARY_PATH"] if env.get("LD_LIBRARY_PATH") else ""
    )
    env["WRELA_COLAB"] = "1"
    env["WRELA_PIPELINE_CACHE"] = os.path.join(CACHE_ROOT, "pipelines")
    env["WRELA_CONST_CACHE"] = os.path.join(CACHE_ROOT, "consts")
    env["WRELA_TEST_CACHE"] = os.path.join(CACHE_ROOT, "tests")
    if validate:
        env["WRELA_VULKAN_VALIDATION"] = "1"
    return env


def ensure_serve_running(validate=False):
    """Starts or restarts the supervised local `wrela-host --serve` process."""
    global SERVE_PROC
    with SERVE_LOCK:
        if SERVE_PROC is not None and SERVE_PROC.poll() is None:
            return True
        env = gpu_env(validate=validate)
        host_bin = bin_path("wrela-host")
        if os.path.isfile(host_bin):
            # GPU_LOCK serializes `/serve-proxy`, `/dev`, and `/gpu` on this worker; launching
            # wrela-host directly avoids holding `tools/gpu`'s process-lifetime flock while idle.
            cmd = [host_bin, "--serve", SERVE_ADDR]
        else:
            cmd = [os.path.join(REMOTE_ROOT, "tools/gpu"), "--serve", SERVE_ADDR]
        logf = open(SERVE_LOG, "ab")
        SERVE_PROC = subprocess.Popen(
            cmd,
            cwd=REMOTE_ROOT,
            env=env,
            stdout=logf,
            stderr=logf,
            start_new_session=True,
        )
        logf.close()
    for _ in range(100):
        try:
            with urllib.request.urlopen(f"{SERVE_URL.rstrip('/')}/health", timeout=0.5) as r:
                if r.status == 200:
                    return True
        except Exception:
            time.sleep(0.05)
    return False


def restart_serve_process():
    global SERVE_PROC
    with SERVE_LOCK:
        if SERVE_PROC is not None:
            try:
                os.killpg(SERVE_PROC.pid, signal.SIGKILL)
            except Exception:
                pass
            try:
                SERVE_PROC.wait(timeout=2)
            except Exception:
                pass
            SERVE_PROC = None


def run_isolated(cmd, cwd, env, timeout):
    t0 = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        start_new_session=True,
    )
    try:
        out, _ = proc.communicate(timeout=timeout)
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = proc.communicate()
        out = (out or "") + f"\nworker: killed job after {timeout:g}s timeout\n"
        rc = 124
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    return rc, out or "", elapsed_ms


def run_cpu_job(cmd, cwd, timeout=300.0):
    t_q0 = time.monotonic()
    with STATS_LOCK:
        STATS["queued_cpu"] += 1
    with CPU_SEM:
        q_ms = (time.monotonic() - t_q0) * 1000.0
        with STATS_LOCK:
            STATS["queued_cpu"] -= 1
            STATS["active_cpu"] += 1
        try:
            rc, out, dt_ms = run_isolated(cmd, cwd, gpu_env(), timeout=timeout)
        finally:
            with STATS_LOCK:
                STATS["active_cpu"] -= 1
                if rc == 0:
                    STATS["jobs_ok"] += 1
                else:
                    STATS["jobs_err"] += 1
    return rc, out, dt_ms, q_ms


def materialize_worktree(wt_id, files):
    """Materializes an isolated worktree at `/tmp/wrela-work/<wt_id>/` via hardlinks.

    Reuses unchanged hardlinks in place so `wrela daemon` mtime/inode caches stay hot across edits,
    removes deleted files, and symlinks read-only `toolchain/` and `docs/` from the shared checkout.
    """
    if not valid_id(wt_id):
        raise ValueError(f"invalid wt_id {wt_id!r}")
    wt_dir = os.path.join(WORK_DIR, wt_id)
    with wt_lock(wt_id):
        os.makedirs(wt_dir, exist_ok=True)
        manifest_file = os.path.join(wt_dir, ".wrela-wt-files.json")
        prev_files = {}
        if os.path.isfile(manifest_file):
            try:
                prev_files = json.load(open(manifest_file))
            except Exception:
                prev_files = {}

        # Remove files deleted since last sync.
        for old_rel in set(prev_files.keys()) - set(files.keys()):
            old_p = os.path.join(wt_dir, safe_rel(old_rel))
            if os.path.isfile(old_p) or os.path.islink(old_p):
                try:
                    os.remove(old_p)
                except OSError:
                    pass

        updated = 0
        for rel, h in files.items():
            rpath = safe_rel(rel)
            if rpath.startswith("toolchain/") or rpath == "toolchain":
                continue
            dst = os.path.join(wt_dir, rpath)
            if prev_files.get(rel) == h and os.path.isfile(dst):
                continue
            src = blob_path(h)
            if not os.path.isfile(src):
                raise FileNotFoundError(f"missing blob {h} for {rel}")
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            tmp = f"{dst}.tmp.{os.getpid()}.{threading.get_ident()}"
            if os.path.exists(tmp):
                os.remove(tmp)
            os.link(src, tmp)
            # Preserve executable bit for scripts under tools/.
            if rpath.startswith("tools/") and "." not in os.path.basename(rpath):
                try:
                    os.chmod(tmp, 0o755)
                except OSError:
                    pass
            os.replace(tmp, dst)
            updated += 1

        # Symlink shared read-only `toolchain` and `docs` into the isolated worktree.
        for link_name in ("toolchain", "docs"):
            lp = os.path.join(wt_dir, link_name)
            target = os.path.join(REMOTE_ROOT, link_name)
            if os.path.isdir(target) and not os.path.exists(lp):
                try:
                    os.symlink(target, lp)
                except OSError:
                    pass

        with open(manifest_file, "w") as mf:
            json.dump(files, mf)
    return wt_dir, updated


def parse_tally_chunk(text):
    by_frame = {}
    for raw in text.splitlines():
        m = TALLY_RE.match(raw.strip())
        if not m:
            continue
        fr = int(m.group(1))
        by_frame.setdefault(fr, []).append(
            {
                "pipeline": m.group(2),
                "work": int(m.group(3)),
                "invocations": int(m.group(4)),
                "stream": int(m.group(5)),
                "mem_bytes": int(m.group(6) or 0),
                "tex_ops": int(m.group(7) or 0),
                "atomic_ops": int(m.group(8) or 0),
                "lines_64": int(m.group(9) or 0),
                "lines_128": int(m.group(10) or 0),
                "tex_lines": int(m.group(11) or 0),
                "transient_render": False,
            }
        )
    if not by_frame:
        return []
    return by_frame[max(by_frame.keys())]


def run_sim_for_build(wt_dir, build_dir, tally_chunk="", want_json=False):
    sim_bin = bin_path("wrela-sim")
    if not os.path.isfile(sim_bin):
        return None
    manifest_path = os.path.join(build_dir, "manifest.json")
    machines_dir = os.path.join(wt_dir, "tools/machines")
    if not os.path.isdir(machines_dir):
        machines_dir = os.path.join(REMOTE_ROOT, "tools/machines")
    cal_path = os.path.join(machines_dir, "calibration/global_cal.json")

    tallies = parse_tally_chunk(tally_chunk) if tally_chunk else []
    if not tallies and os.path.isfile(manifest_path):
        # Level 1+3 static proxy fallback when `--tally` was not enabled.
        m = json.load(open(manifest_path))
        pixels = 1280 * 720
        for p in m.get("pipelines", []):
            if p.get("conditional"):
                continue
            sc = p.get("static_cost") or {}
            work_est = max(
                int(sc.get("alu_f32", 0))
                + int(sc.get("alu_int", 0))
                + 4 * int(sc.get("sfu", 0))
                + 8 * (int(sc.get("buf_loads", 0)) + int(sc.get("buf_stores", 0)))
                + 16 * (int(sc.get("tex2d", 0)) + int(sc.get("tex3d", 0))),
                16,
            )
            invoc = pixels // 4
            tallies.append(
                {
                    "pipeline": p["name"],
                    "work": work_est * invoc,
                    "invocations": invoc,
                    "stream": (work_est * invoc) // 32,
                    "mem_bytes": (int(sc.get("buf_loads", 0)) + int(sc.get("buf_stores", 0))) * 16 * invoc,
                    "tex_ops": (int(sc.get("tex2d", 0)) + int(sc.get("tex3d", 0))) * invoc,
                    "atomic_ops": int(sc.get("atomics", 0)) * invoc,
                    "transient_render": False,
                }
            )
    tf = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
    json.dump(tallies, tf)
    tf.close()
    try:
        cmd = [sim_bin, "predict", "--manifest", manifest_path, "--tallies", tf.name, "--machines", machines_dir]
        if os.path.isfile(cal_path):
            cmd += ["--cal", cal_path]
        if want_json:
            cmd.append("--json")
        rc, out, dt_ms = run_isolated(cmd, wt_dir, gpu_env(), timeout=30.0)
        return {"returncode": rc, "output": out, "elapsed_ms": round(dt_ms, 2)}
    finally:
        try:
            os.remove(tf.name)
        except OSError:
            pass


def nvidia_info():
    try:
        r = subprocess.run(
            [
                "nvidia-smi",
                "--query-gpu=name,driver_version,memory.used,memory.total,utilization.gpu",
                "--format=csv,noheader",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        )
        return r.stdout.strip() if r.returncode == 0 else "unknown"
    except Exception:
        return "unknown"


class WorkerHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        return

    def _read_json(self):
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length) if length > 0 else b"{}"
        return json.loads(raw.decode("utf-8"))

    def _send_json(self, code, obj):
        body = json.dumps(obj).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path == "/health":
            blobs = len(os.listdir(BLOB_DIR)) if os.path.isdir(BLOB_DIR) else 0
            worktrees = len(os.listdir(WORK_DIR)) if os.path.isdir(WORK_DIR) else 0
            with STATS_LOCK:
                st = dict(STATS)
            self._send_json(
                200,
                {
                    "ok": True,
                    "gpu": nvidia_info(),
                    "blobs": blobs,
                    "worktrees": worktrees,
                    "cpu_slots": CPU_MAX,
                    "uptime_s": round(time.time() - st["started_at"], 1),
                    "jobs_ok": st["jobs_ok"],
                    "jobs_err": st["jobs_err"],
                    "active_gpu": st["active_gpu"],
                    "queued_gpu": st["queued_gpu"],
                    "active_cpu": st["active_cpu"],
                    "queued_cpu": st["queued_cpu"],
                    "toolchain_hash": broker_toolchain_hash(),
                    "host_built": os.access(bin_path("wrela-host"), os.X_OK),
                    "wrela_built": os.access(bin_path("wrela"), os.X_OK),
                    "sim_built": os.access(bin_path("wrela-sim"), os.X_OK),
                    "serve_url": SERVE_URL or None,
                },
            )
            return
        self._send_json(404, {"error": f"unknown path {self.path}"})

    def do_POST(self):
        try:
            req = self._read_json()
        except Exception as e:
            self._send_json(400, {"error": f"invalid json: {e}"})
            return

        if self.path == "/has-blobs":
            hashes = req.get("hashes", [])
            missing = []
            for h in hashes:
                try:
                    if not os.path.isfile(blob_path(h)):
                        missing.append(h)
                except ValueError as e:
                    self._send_json(400, {"error": str(e)})
                    return
            self._send_json(200, {"missing": missing})
            return

        if self.path == "/put-blobs":
            blobs = req.get("blobs", {})
            stored = 0
            for h, b64 in blobs.items():
                try:
                    dst = blob_path(h)
                    data = base64.b64decode(b64)
                    actual = hashlib.sha256(data).hexdigest()
                    if actual != h:
                        self._send_json(400, {"error": f"hash mismatch for {h}"})
                        return
                    tmp = f"{dst}.{os.getpid()}.{threading.get_ident()}.tmp"
                    with open(tmp, "wb") as f:
                        f.write(data)
                    os.replace(tmp, dst)
                    stored += 1
                except Exception as e:
                    self._send_json(400, {"error": str(e)})
                    return
            self._send_json(200, {"stored": stored})
            return

        if self.path == "/sync-worktree":
            wt_id = req.get("wt_id", "")
            files = req.get("files", {})
            try:
                wt_dir, updated = materialize_worktree(wt_id, files)
            except Exception as e:
                self._send_json(400, {"error": str(e)})
                return
            self._send_json(200, {"ok": True, "wt_dir": wt_dir, "files": len(files), "updated": updated})
            return

        if self.path == "/materialize":
            tag = req.get("tag", "")
            files = req.get("files", {})
            if not valid_id(tag):
                self._send_json(400, {"error": f"invalid tag {tag!r}"})
                return
            dst_dir = os.path.join(BUILD_DIR, tag)
            tmp_dir = f"{dst_dir}.tmp.{os.getpid()}.{threading.get_ident()}"
            os.makedirs(tmp_dir, exist_ok=True)
            try:
                for rel, h in files.items():
                    rpath = safe_rel(rel)
                    src = blob_path(h)
                    if not os.path.isfile(src):
                        raise FileNotFoundError(f"missing blob {h} for {rel}")
                    out = os.path.join(tmp_dir, rpath)
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    os.link(src, out)
                if os.path.isdir(dst_dir):
                    shutil.rmtree(dst_dir, ignore_errors=True)
                os.replace(tmp_dir, dst_dir)
            except Exception as e:
                shutil.rmtree(tmp_dir, ignore_errors=True)
                self._send_json(400, {"error": str(e)})
                return
            self._send_json(200, {"build_dir": dst_dir, "files": len(files)})
            return

        if self.path == "/dev":
            # All-in-one single-RTT remote Tier 1 inner loop for an isolated worktree:
            # optional cached test -> wrela daemon build -> warm wrela-host --serve -> optional wrela-sim.
            wt_id = req.get("wt_id", "")
            if not valid_id(wt_id):
                self._send_json(400, {"ok": False, "error": f"invalid wt_id {wt_id!r}"})
                return
            wt_dir = os.path.join(WORK_DIR, wt_id)
            if not os.path.isdir(wt_dir):
                self._send_json(400, {"ok": False, "error": f"worktree {wt_id!r} not synced"})
                return

            wrela = bin_path("wrela")
            pkg = req.get("pkg", "game/scenes")
            scene = int(req.get("scene", 21))
            view = int(req.get("view", 0))
            size = req.get("size", [640, 360])
            frames = int(req.get("frames", 1))
            settle = bool(req.get("settle", False))
            timestamps = bool(req.get("timestamps", False))
            serial = bool(req.get("serial", False))
            tally = bool(req.get("tally", False))
            sim = bool(req.get("sim", False))
            reset = bool(req.get("reset", False))
            run_test = bool(req.get("test", False))
            want_png = bool(req.get("png_base64", False))
            budget = req.get("budget")
            timeout = float(req.get("timeout", 240.0))

            scene_key = f"{wt_id}_s{scene}_v{view}_{'tally' if tally else 'std'}"
            build_dir = os.path.join(wt_dir, ".dev-builds", scene_key)
            os.makedirs(build_dir, exist_ok=True)

            t_all0 = time.monotonic()
            test_ms = 0.0
            if run_test:
                rc_t, out_t, test_ms, _ = run_cpu_job(
                    [wrela, "daemon", "test", "lib/engine"], wt_dir, timeout=180.0
                )
                if rc_t != 0:
                    self._send_json(200, {"ok": False, "stage": "test", "error": out_t, "test_ms": round(test_ms, 1)})
                    return

            bcmd = [
                wrela,
                "daemon",
                "build",
                pkg,
                "-o",
                build_dir,
                "--target",
                "vulkan",
                "--set",
                f"SCENE={scene}",
                "--set",
                f"VIEW={view}",
                "--json",
            ]
            if tally:
                bcmd.append("--tally")
            if budget:
                bcmd += ["--budget", budget]
            rc_b, out_b, build_ms, cpu_q_ms = run_cpu_job(bcmd, wt_dir, timeout=timeout)
            if rc_b != 0:
                self._send_json(200, {"ok": False, "stage": "build", "error": out_b, "build_ms": round(build_ms, 1)})
                return
            changed = []
            try:
                # Extract last JSON object in case warnings preceded it.
                jstart = out_b.rfind("{")
                if jstart >= 0:
                    changed = json.loads(out_b[jstart:]).get("changed", [])
            except Exception:
                pass

            # Warm GPU execution under GPU_LOCK.
            rpc_req = {
                "build_dir": build_dir,
                "scene_key": scene_key,
                "frames": 120 if settle else frames,
                "size": size,
                "fps": 60.0,
                "until": "settled" if settle else None,
                "timestamps": timestamps,
                "serial": serial,
                "reset": reset,
                "png_out": None,
                "png_base64": want_png,
            }
            t_q0 = time.monotonic()
            tally_chunk = ""
            with STATS_LOCK:
                STATS["queued_gpu"] += 1
            try:
                with GPU_LOCK:
                    gpu_q_ms = (time.monotonic() - t_q0) * 1000.0
                    with STATS_LOCK:
                        STATS["queued_gpu"] -= 1
                        STATS["active_gpu"] += 1
                    try:
                        if not ensure_serve_running(validate=False):
                            raise RuntimeError("wrela-host --serve failed to start")
                        log_off = os.path.getsize(SERVE_LOG) if os.path.isfile(SERVE_LOG) else 0
                        body = json.dumps(rpc_req).encode("utf-8")
                        u = urllib.request.Request(
                            f"{SERVE_URL.rstrip('/')}/rpc",
                            data=body,
                            headers={"Content-Type": "application/json"},
                        )
                        with urllib.request.urlopen(u, timeout=timeout) as r:
                            gresp = json.loads(r.read().decode("utf-8"))
                        if tally and os.path.isfile(SERVE_LOG):
                            with open(SERVE_LOG, "rb") as lf:
                                lf.seek(log_off)
                                tally_chunk = lf.read().decode("utf-8", errors="replace")
                        with STATS_LOCK:
                            if gresp.get("ok"):
                                STATS["jobs_ok"] += 1
                            else:
                                STATS["jobs_err"] += 1
                    except Exception as e:
                        restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(502, {"ok": False, "stage": "gpu", "error": str(e)})
                        return
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1
            except Exception as e:
                self._send_json(500, {"ok": False, "error": str(e)})
                return

            sim_res = None
            if gresp.get("ok") and (sim or tally):
                sim_res = run_sim_for_build(wt_dir, build_dir, tally_chunk=tally_chunk)

            gresp["wt_id"] = wt_id
            gresp["scene_key"] = scene_key
            gresp["build_ms"] = round(build_ms, 1)
            gresp["test_ms"] = round(test_ms, 1)
            gresp["cpu_queue_ms"] = round(cpu_q_ms, 1)
            gresp["gpu_queue_ms"] = round(gpu_q_ms, 1)
            gresp["changed"] = changed
            gresp["remote_total_ms"] = round((time.monotonic() - t_all0) * 1000.0, 1)
            if sim_res is not None:
                gresp["sim"] = sim_res
            self._send_json(200, gresp)
            return

        if self.path == "/test":
            wt_id = req.get("wt_id", "")
            pkgs = req.get("pkgs") or ["lib/engine", "lib/kit", "game/world"]
            run_layers = bool(req.get("layers", True))
            timeout = float(req.get("timeout", 300.0))
            if not valid_id(wt_id):
                self._send_json(400, {"error": f"invalid wt_id {wt_id!r}"})
                return
            wt_dir = os.path.join(WORK_DIR, wt_id)
            if not os.path.isdir(wt_dir):
                self._send_json(400, {"error": f"worktree {wt_id!r} not synced"})
                return
            wrela = bin_path("wrela")
            parts = []
            if run_layers:
                parts.append("python3 tools/layers")
            for p in pkgs:
                parts.append(f"{wrela} test {p}")
            script = "set -euo pipefail; " + " && ".join(parts)
            rc, out, dt_ms, q_ms = run_cpu_job(["bash", "-c", script], wt_dir, timeout=timeout)
            self._send_json(
                200,
                {
                    "returncode": rc,
                    "stdout": out,
                    "elapsed_ms": round(dt_ms, 1),
                    "queue_ms": round(q_ms, 1),
                    "wt_id": wt_id,
                },
            )
            return

        if self.path == "/cost":
            wt_id = req.get("wt_id", "")
            args = list(req.get("args", []))
            timeout = float(req.get("timeout", 120.0))
            cwd = os.path.join(WORK_DIR, wt_id) if (wt_id and valid_id(wt_id) and os.path.isdir(os.path.join(WORK_DIR, wt_id))) else REMOTE_ROOT
            cmd = [os.path.join(cwd, "tools/cost")] + args
            rc, out, dt_ms, q_ms = run_cpu_job(cmd, cwd, timeout=timeout)
            self._send_json(
                200,
                {"returncode": rc, "stdout": out, "elapsed_ms": round(dt_ms, 1), "queue_ms": round(q_ms, 1)},
            )
            return

        if self.path == "/cpu-run":
            wt_id = req.get("wt_id", "")
            cmd = list(req.get("cmd", []))
            timeout = float(req.get("timeout", 600.0))
            if not cmd:
                self._send_json(400, {"error": "cmd required"})
                return
            cwd = os.path.join(WORK_DIR, wt_id) if (wt_id and valid_id(wt_id) and os.path.isdir(os.path.join(WORK_DIR, wt_id))) else REMOTE_ROOT
            rc, out, dt_ms, q_ms = run_cpu_job(cmd, cwd, timeout=timeout)
            self._send_json(
                200,
                {"returncode": rc, "stdout": out, "elapsed_ms": round(dt_ms, 1), "queue_ms": round(q_ms, 1)},
            )
            return

        if self.path == "/gpu":
            tag = req.get("tag")
            build_dir = req.get("build_dir") or (os.path.join(BUILD_DIR, tag) if tag else None)
            if not build_dir or not os.path.isdir(build_dir):
                self._send_json(400, {"error": f"missing build_dir {build_dir!r}"})
                return
            args = list(req.get("args", []))
            validate = bool(req.get("validate", False))
            check_shaders = bool(req.get("shaders", False))
            timeout = float(req.get("timeout", 300.0))
            want_png = bool(req.get("want_png", False))
            png_path = None
            if want_png:
                png_path = os.path.join(
                    BUILD_DIR, f"shot_{os.getpid()}_{threading.get_ident()}_{time.monotonic_ns()}.png"
                )
                args = args + ["--png", png_path]

            env = gpu_env(validate=validate)
            stdout_parts = []
            t_q0 = time.monotonic()

            if check_shaders:
                rc_s, out_s, dt_s, _ = run_cpu_job(
                    [os.path.join(REMOTE_ROOT, "tools/shaders"), build_dir],
                    REMOTE_ROOT,
                    timeout=120.0,
                )
                stdout_parts.append(out_s)
                if rc_s != 0:
                    self._send_json(
                        200,
                        {
                            "returncode": rc_s,
                            "stdout": "".join(stdout_parts),
                            "elapsed_ms": round(dt_s, 1),
                            "queue_ms": 0.0,
                        },
                    )
                    return

            with STATS_LOCK:
                STATS["queued_gpu"] += 1
            try:
                with GPU_LOCK:
                    queue_ms = (time.monotonic() - t_q0) * 1000.0
                    with STATS_LOCK:
                        STATS["queued_gpu"] -= 1
                        STATS["active_gpu"] += 1
                    try:
                        cmd = [
                            os.path.join(REMOTE_ROOT, "tools/gpu"),
                            "--timeout",
                            str(int(timeout)),
                            build_dir,
                        ] + args
                        rc, out, dt_ms = run_isolated(cmd, REMOTE_ROOT, env, timeout=timeout + 30.0)
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1
                            if rc == 0:
                                STATS["jobs_ok"] += 1
                            else:
                                STATS["jobs_err"] += 1
            except Exception as e:
                with STATS_LOCK:
                    STATS["jobs_err"] += 1
                self._send_json(500, {"error": str(e)})
                return

            stdout_parts.append(out)
            resp = {
                "returncode": rc,
                "stdout": "".join(stdout_parts),
                "elapsed_ms": round(dt_ms, 1),
                "queue_ms": round(queue_ms, 1),
            }
            if png_path and os.path.isfile(png_path):
                with open(png_path, "rb") as f:
                    resp["png_b64"] = base64.b64encode(f.read()).decode("ascii")
                try:
                    os.remove(png_path)
                except OSError:
                    pass
            self._send_json(200, resp)
            return

        if self.path == "/serve-proxy":
            tag = req.get("tag")
            if tag and "build_dir" not in req:
                req["build_dir"] = os.path.join(BUILD_DIR, tag)
            timeout = float(req.get("timeout", 120.0))
            t_q0 = time.monotonic()
            with STATS_LOCK:
                STATS["queued_gpu"] += 1
            try:
                with GPU_LOCK:
                    queue_ms = (time.monotonic() - t_q0) * 1000.0
                    with STATS_LOCK:
                        STATS["queued_gpu"] -= 1
                        STATS["active_gpu"] += 1
                    try:
                        if not ensure_serve_running(validate=bool(req.get("validate", False))):
                            raise RuntimeError("wrela-host --serve failed to start")
                        body = json.dumps(req).encode("utf-8")
                        u = urllib.request.Request(
                            f"{SERVE_URL.rstrip('/')}/rpc",
                            data=body,
                            headers={"Content-Type": "application/json"},
                        )
                        with urllib.request.urlopen(u, timeout=timeout) as r:
                            resp_obj = json.loads(r.read().decode("utf-8"))
                        resp_obj["queue_ms"] = round(queue_ms, 1)
                        with STATS_LOCK:
                            if resp_obj.get("ok"):
                                STATS["jobs_ok"] += 1
                            else:
                                STATS["jobs_err"] += 1
                        self._send_json(200, resp_obj)
                    except Exception as e:
                        restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(502, {"ok": False, "error": str(e), "queue_ms": round(queue_ms, 1)})
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1
            except Exception as e:
                self._send_json(500, {"ok": False, "error": str(e)})
            return

        if self.path == "/cmd":
            cmd = req.get("cmd", [])
            cwd = req.get("cwd") or REMOTE_ROOT
            timeout = float(req.get("timeout", 600.0))
            if not cmd:
                self._send_json(400, {"error": "cmd required"})
                return
            rc, out, dt_ms, q_ms = run_cpu_job(cmd, cwd, timeout=timeout)
            self._send_json(
                200, {"returncode": rc, "stdout": out, "elapsed_ms": round(dt_ms, 1), "queue_ms": round(q_ms, 1)}
            )
            return

        self._send_json(404, {"error": f"unknown path {self.path}"})


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 7741
    ensure_dirs()
    srv = ThreadingHTTPServer(("127.0.0.1", port), WorkerHandler)
    print(f"wrela-colab-worker listening on 127.0.0.1:{port} (cpu_slots={CPU_MAX})", flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        restart_serve_process()


if __name__ == "__main__":
    main()
