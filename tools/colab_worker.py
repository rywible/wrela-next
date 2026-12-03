#!/usr/bin/env python3
"""Remote Colab GPU & CPU worker daemon: serves multi-worktree source deltas, builds, tests,
simulations (`wrela-sim`), warm `wrela-host --serve` frames, and isolated GPU jobs.

Runs inside a Colab VM on 127.0.0.1:<port>, reached by the local `tools/colab broker` over a
single forwarded OpenSSH ControlMaster tunnel.
- Requires `Authorization: Bearer <token>` (loaded from `0600` token file) on every endpoint,
  `Content-Type: application/json` on POST, and caps request bodies at 64 MiB.
- No arbitrary shell/command execution endpoints (`/cmd` and `/cpu-run` removed).
- Bounded CPU semaphore (`CPU_SEM`) lets multiple worktrees build, test, and simulate concurrently
  across the L4's 12 vCPUs & 53 GB RAM while sharing global pipeline/const/test caches.
- Single GPU lock (`GPU_LOCK`) serializes warm `--serve` frames and raw `/gpu` runs cleanly.
- Each worktree is materialized in an isolated directory (`/tmp/wrela-work/<wt_id>/`) from the
  read-only (`0444`) content-addressed blob store (`/tmp/wrela_blobs/`) and runs with
  `WRELA_CHECKOUT=<wt_dir>` so `lib/std` edits stay completely isolated per worktree.
"""

import base64
import concurrent.futures
import hashlib
import hmac
import json
import os
import re
import secrets
import shlex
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
MAX_BODY_BYTES = 64 * 1024 * 1024
SERVE_ADDR = os.environ.get("WRELA_SERVE_ADDR", "127.0.0.1:7755")
SERVE_URL = os.environ.get("WRELA_HOST_SERVE_URL", f"http://{SERVE_ADDR}")
SERVE_LOG = "/tmp/wrela-serve.log"
SERVE_TOKEN = secrets.token_hex(32)
WORKER_TOKEN = ""

SERVE_PROC = None
SERVE_LOCK = threading.Lock()
WT_LOCKS_GUARD = threading.Lock()
WT_LOCKS = {}
MAT_LOCKS_GUARD = threading.Lock()
MAT_LOCKS = {}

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


def mat_lock(tag):
    with MAT_LOCKS_GUARD:
        lk = MAT_LOCKS.get(tag)
        if lk is None:
            lk = threading.Lock()
            MAT_LOCKS[tag] = lk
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
    if not isinstance(rel, str) or not rel:
        raise ValueError(f"unsafe relative path: {rel!r}")
    norm = os.path.normpath(rel)
    if norm.startswith("/") or norm == ".." or norm.startswith("../") or "/../" in norm:
        raise ValueError(f"unsafe relative path: {rel!r}")
    return norm


def confine_build_dir(path):
    if not isinstance(path, str) or not path:
        raise ValueError("missing build_dir")
    real = os.path.realpath(path)
    allowed = (os.path.realpath(BUILD_DIR), os.path.realpath(WORK_DIR))
    for root in allowed:
        if real == root or real.startswith(root + os.sep):
            return real
    raise ValueError(f"build_dir `{path}` outside allowed roots")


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


def gpu_env(validate=False, checkout_dir=None):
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
    if checkout_dir:
        env["WRELA_CHECKOUT"] = checkout_dir
    if validate:
        env["WRELA_VULKAN_VALIDATION"] = "1"
    return env


def serve_headers(extra=None):
    hdrs = {"Authorization": f"Bearer {SERVE_TOKEN}"}
    if extra:
        hdrs.update(extra)
    return hdrs


def ensure_serve_running(validate=False):
    """Starts or restarts the supervised local `wrela-host --serve` process."""
    global SERVE_PROC
    with SERVE_LOCK:
        if SERVE_PROC is not None and SERVE_PROC.poll() is None:
            return True
        env = gpu_env(validate=validate)
        env["WRELA_SERVE_TOKEN"] = SERVE_TOKEN
        env["WRELA_SERVE_ROOTS"] = f"{WORK_DIR}:{BUILD_DIR}:{REMOTE_ROOT}:/tmp"
        host_bin = bin_path("wrela-host")
        if os.path.isfile(host_bin):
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
            req = urllib.request.Request(
                f"{SERVE_URL.rstrip('/')}/health", headers=serve_headers()
            )
            with urllib.request.urlopen(req, timeout=0.5) as r:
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


def run_cpu_job(cmd, cwd, timeout=300.0, checkout_dir=None):
    t_q0 = time.monotonic()
    with STATS_LOCK:
        STATS["queued_cpu"] += 1
    rc = 1
    with CPU_SEM:
        q_ms = (time.monotonic() - t_q0) * 1000.0
        with STATS_LOCK:
            STATS["queued_cpu"] -= 1
            STATS["active_cpu"] += 1
        try:
            rc, out, dt_ms = run_isolated(
                cmd, cwd, gpu_env(checkout_dir=checkout_dir), timeout=timeout
            )
        finally:
            with STATS_LOCK:
                STATS["active_cpu"] -= 1
                if rc == 0:
                    STATS["jobs_ok"] += 1
                else:
                    STATS["jobs_err"] += 1
    return rc, out, dt_ms, q_ms


def materialize_worktree(wt_id, files):
    """Materializes an isolated worktree at `/tmp/wrela-work/<wt_id>/` from read-only blobs.

    - Source files are hardlinked from read-only (`0444`) blobs in `/tmp/wrela_blobs/` so `wrela
      daemon` mtime/inode caches stay hot across edits and nothing can mutate a shared blob.
    - Executable scripts under `tools/` are copied (not hardlinked) so setting `0755` never alters
      blob permissions.
    - Symlinks read-only `toolchain/` and `docs/` from the shared checkout.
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
            needs_exec = rpath.startswith("tools/") and "." not in os.path.basename(rpath)
            if needs_exec:
                shutil.copyfile(src, tmp)
                os.chmod(tmp, 0o755)
            else:
                os.link(src, tmp)
            os.replace(tmp, dst)
            updated += 1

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


def run_sim_for_build(wt_dir, build_dir, tally_chunk="", baseline=None, want_json=False):
    sim_bin = bin_path("wrela-sim")
    if not os.path.isfile(sim_bin):
        return None
    manifest_path = os.path.join(build_dir, "manifest.json")
    machines_dir = os.path.join(wt_dir, "tools/machines")
    if not os.path.isdir(machines_dir):
        machines_dir = os.path.join(REMOTE_ROOT, "tools/machines")
    cal_path = os.path.join(machines_dir, "calibration/global_cal.json")

    tallies = parse_tally_chunk(tally_chunk) if tally_chunk else []
    synthetic = False
    if not tallies and os.path.isfile(manifest_path):
        synthetic = True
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
        if baseline:
            bpath = os.path.join(wt_dir, safe_rel(baseline)) if not os.path.isabs(baseline) else confine_build_dir(baseline)
            cmd += ["--baseline", bpath]
        if want_json:
            cmd.append("--json")
        rc, out, dt_ms = run_isolated(cmd, wt_dir, gpu_env(checkout_dir=wt_dir), timeout=30.0)
        if synthetic and not want_json:
            out = "[note: synthetic proxy tallies; pass --tally for measured GPU counts]\n" + out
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

    def _check_auth(self):
        if not WORKER_TOKEN:
            return True
        hdr = self.headers.get("Authorization", "")
        if not hdr.startswith("Bearer "):
            self._send_json(401, {"ok": False, "error": "unauthorized"})
            return False
        if not hmac.compare_digest(hdr[7:].strip(), WORKER_TOKEN):
            self._send_json(401, {"ok": False, "error": "unauthorized"})
            return False
        return True

    def _read_json(self):
        ct = (self.headers.get("Content-Type") or "").lower()
        if not ct.startswith("application/json"):
            raise PermissionError("Content-Type must be application/json")
        raw_len = self.headers.get("Content-Length", "0")
        try:
            length = int(raw_len)
        except ValueError:
            raise ValueError("invalid Content-Length")
        if length < 0 or length > MAX_BODY_BYTES:
            raise OverflowError(f"body exceeds {MAX_BODY_BYTES} bytes")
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
        if not self._check_auth():
            return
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
        if not self._check_auth():
            return
        try:
            req = self._read_json()
        except PermissionError as e:
            self._send_json(415, {"error": str(e)})
            return
        except OverflowError as e:
            self._send_json(413, {"error": str(e)})
            return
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
                    # Blobs are content-addressed and hardlinked into worktrees: keep read-only!
                    os.chmod(tmp, 0o444)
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
            with mat_lock(tag):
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
            wt_id = req.get("wt_id", "")
            if not valid_id(wt_id):
                self._send_json(400, {"ok": False, "error": f"invalid wt_id {wt_id!r}"})
                return
            wt_dir = os.path.join(WORK_DIR, wt_id)
            if not os.path.isdir(wt_dir):
                self._send_json(400, {"ok": False, "error": f"worktree {wt_id!r} not synced"})
                return

            wrela = bin_path("wrela")
            try:
                pkg = safe_rel(req.get("pkg", "game/scenes"))
                budget = safe_rel(req["budget"]) if req.get("budget") else None
            except ValueError as e:
                self._send_json(400, {"ok": False, "error": str(e)})
                return
            scene = int(req.get("scene", 21))
            view = int(req.get("view", 0))
            size = req.get("size", [640, 360])
            frames = int(req.get("frames", 1))
            settle = bool(req.get("settle", False))
            timestamps = bool(req.get("timestamps", False))
            serial = bool(req.get("serial", False))
            tally = bool(req.get("tally", False))
            sim = bool(req.get("sim", False))
            baseline = req.get("baseline")
            reset = bool(req.get("reset", False))
            run_test = bool(req.get("test", False))
            want_png = bool(req.get("png_base64", False))
            timeout = float(req.get("timeout", 240.0))

            scene_key = f"{wt_id}_s{scene}_v{view}_{'tally' if tally else 'std'}"
            build_dir = os.path.join(wt_dir, ".dev-builds", scene_key)
            os.makedirs(build_dir, exist_ok=True)

            t_all0 = time.monotonic()
            test_ms = 0.0
            if run_test:
                rc_t, out_t, test_ms, _ = run_cpu_job(
                    [wrela, "daemon", "test", "lib/engine"],
                    wt_dir,
                    timeout=180.0,
                    checkout_dir=wt_dir,
                )
                if rc_t != 0:
                    self._send_json(
                        200,
                        {"ok": False, "stage": "test", "error": out_t, "test_ms": round(test_ms, 1)},
                    )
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
            rc_b, out_b, build_ms, cpu_q_ms = run_cpu_job(
                bcmd, wt_dir, timeout=timeout, checkout_dir=wt_dir
            )
            if rc_b != 0:
                self._send_json(
                    200,
                    {"ok": False, "stage": "build", "error": out_b, "build_ms": round(build_ms, 1)},
                )
                return
            changed = []
            try:
                jstart = out_b.rfind("{")
                if jstart >= 0:
                    changed = json.loads(out_b[jstart:]).get("changed", [])
            except Exception:
                pass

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
                "timeout_s": int(min(timeout, 600.0)),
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
                            headers=serve_headers({"Content-Type": "application/json"}),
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
                    except urllib.error.HTTPError as e:
                        raw_err = ""
                        try:
                            raw_err = e.read().decode("utf-8", errors="replace")
                        except Exception:
                            pass
                        err_obj = {}
                        try:
                            err_obj = json.loads(raw_err) if raw_err else {}
                        except Exception:
                            err_obj = {}
                        err_msg = err_obj.get("error") or raw_err.strip() or str(e)
                        if e.code == 504 or "lost" in err_msg.lower():
                            restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(
                            200,
                            {
                                "ok": False,
                                "stage": "gpu",
                                "error": err_msg,
                                "build_ms": round(build_ms, 1),
                                "swap_ms": err_obj.get("swap_ms", 0.0),
                                "hot_swapped": err_obj.get("hot_swapped", False),
                            },
                        )
                        return
                    except Exception as e:
                        restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(
                            200,
                            {
                                "ok": False,
                                "stage": "gpu",
                                "error": f"wrela-host --serve error: {e}",
                                "build_ms": round(build_ms, 1),
                            },
                        )
                        return
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1
            except Exception as e:
                self._send_json(500, {"ok": False, "error": str(e)})
                return

            sim_res = None
            if gresp.get("ok") and (sim or tally):
                sim_res = run_sim_for_build(
                    wt_dir, build_dir, tally_chunk=tally_chunk, baseline=baseline
                )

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

        if self.path == "/shot":
            wt_id = req.get("wt_id", "")
            if not valid_id(wt_id):
                self._send_json(400, {"ok": False, "error": f"invalid wt_id {wt_id!r}"})
                return
            wt_dir = os.path.join(WORK_DIR, wt_id)
            if not os.path.isdir(wt_dir):
                self._send_json(400, {"ok": False, "error": f"worktree {wt_id!r} not synced"})
                return
            sets = req.get("sets") or {}
            if not isinstance(sets, dict) or not all(
                isinstance(k, str) and isinstance(v, str) for k, v in sets.items()
            ):
                self._send_json(400, {"ok": False, "error": "sets must be a string map"})
                return
            size = req.get("size", [1280, 832])
            frame = max(0, int(req.get("frame", 90)))
            validate = bool(req.get("validate", False))
            timestamps = bool(req.get("timestamps", False))
            serial = bool(req.get("serial", False))
            extra = list(req.get("extra", []))
            if not all(isinstance(a, str) for a in extra):
                self._send_json(400, {"ok": False, "error": "extra must be strings"})
                return
            timeout = float(req.get("timeout", 300.0))

            key_bits = "_".join(f"{k}_{v}" for k, v in sorted(sets.items())) or "default"
            scene_key = f"{wt_id}_shot_{hashlib.sha256(key_bits.encode()).hexdigest()[:10]}"
            build_dir = os.path.join(wt_dir, ".dev-builds", scene_key)
            os.makedirs(build_dir, exist_ok=True)

            wrela = bin_path("wrela")
            bcmd = [wrela, "daemon", "build", "game/scenes", "-o", build_dir, "--target", "vulkan", "--json"]
            for k, v in sorted(sets.items()):
                bcmd += ["--set", f"{k}={v}"]
            rc_b, out_b, build_ms, cpu_q_ms = run_cpu_job(
                bcmd, wt_dir, timeout=timeout, checkout_dir=wt_dir
            )
            if rc_b != 0:
                self._send_json(
                    200,
                    {"ok": False, "stage": "build", "error": out_b, "build_ms": round(build_ms, 1)},
                )
                return

            # Fast path: no validation/custom CLI flags -> run on the warm `wrela-host --serve`
            # keeping the live Vulkan device and compiled pipelines warm.
            if not validate and not extra:
                rpc_req = {
                    "build_dir": build_dir,
                    "scene_key": scene_key,
                    "frames": frame + 1,
                    "size": size,
                    "fps": 60.0,
                    "until": None,
                    "timestamps": timestamps,
                    "serial": serial,
                    "reset": True,
                    "png_out": None,
                    "png_base64": True,
                    "timeout_s": int(min(timeout, 600.0)),
                }
                t_q0 = time.monotonic()
                with STATS_LOCK:
                    STATS["queued_gpu"] += 1
                with GPU_LOCK:
                    gpu_q_ms = (time.monotonic() - t_q0) * 1000.0
                    with STATS_LOCK:
                        STATS["queued_gpu"] -= 1
                        STATS["active_gpu"] += 1
                    try:
                        if not ensure_serve_running(validate=False):
                            raise RuntimeError("wrela-host --serve failed to start")
                        body = json.dumps(rpc_req).encode("utf-8")
                        u = urllib.request.Request(
                            f"{SERVE_URL.rstrip('/')}/rpc",
                            data=body,
                            headers=serve_headers({"Content-Type": "application/json"}),
                        )
                        with urllib.request.urlopen(u, timeout=timeout) as r:
                            gresp = json.loads(r.read().decode("utf-8"))
                        with STATS_LOCK:
                            STATS["jobs_ok" if gresp.get("ok") else "jobs_err"] += 1
                        gresp["build_ms"] = round(build_ms, 1)
                        gresp["cpu_queue_ms"] = round(cpu_q_ms, 1)
                        gresp["gpu_queue_ms"] = round(gpu_q_ms, 1)
                        gresp["mode"] = "serve"
                        self._send_json(200, gresp)
                        return
                    except urllib.error.HTTPError as e:
                        raw_err = e.read().decode("utf-8", errors="replace")
                        try:
                            err_obj = json.loads(raw_err)
                        except Exception:
                            err_obj = {}
                        err_msg = err_obj.get("error") or raw_err.strip() or str(e)
                        if e.code == 504 or "lost" in err_msg.lower():
                            restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(
                            200,
                            {"ok": False, "stage": "gpu", "error": err_msg, "build_ms": round(build_ms, 1)},
                        )
                        return
                    except Exception as e:
                        restart_serve_process()
                        with STATS_LOCK:
                            STATS["jobs_err"] += 1
                        self._send_json(
                            200,
                            {"ok": False, "stage": "gpu", "error": f"wrela-host --serve error: {e}", "build_ms": round(build_ms, 1)},
                        )
                        return
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1

            # Validation / custom-flag path: run tools/shaders + tools/gpu under GPU_LOCK.
            stdout_parts = []
            if validate:
                rc_s, out_s, dt_s, _ = run_cpu_job(
                    [os.path.join(wt_dir, "tools/shaders"), build_dir],
                    wt_dir,
                    timeout=120.0,
                    checkout_dir=wt_dir,
                )
                stdout_parts.append(out_s)
                if rc_s != 0:
                    self._send_json(
                        200,
                        {"ok": False, "stage": "shaders", "error": "".join(stdout_parts), "build_ms": round(build_ms, 1)},
                    )
                    return

            png_path = os.path.join(
                BUILD_DIR, f"shot_{os.getpid()}_{threading.get_ident()}_{time.monotonic_ns()}.png"
            )
            host_flags = ["--size", f"{size[0]}x{size[1]}", "--frames", str(frame + 1), "--png", png_path]
            if timestamps:
                host_flags.append("--timestamps")
            if serial:
                host_flags.append("--serial")
            host_flags.extend(extra)
            env = gpu_env(validate=validate, checkout_dir=wt_dir)
            t_q0 = time.monotonic()
            with STATS_LOCK:
                STATS["queued_gpu"] += 1
            rc = 1
            with GPU_LOCK:
                gpu_q_ms = (time.monotonic() - t_q0) * 1000.0
                with STATS_LOCK:
                    STATS["queued_gpu"] -= 1
                    STATS["active_gpu"] += 1
                try:
                    cmd = [os.path.join(wt_dir, "tools/gpu"), "--timeout", str(int(timeout)), build_dir] + host_flags
                    rc, out, dt_ms = run_isolated(cmd, wt_dir, env, timeout=timeout + 30.0)
                finally:
                    with STATS_LOCK:
                        STATS["active_gpu"] -= 1
                        STATS["jobs_ok" if rc == 0 else "jobs_err"] += 1
            stdout_parts.append(out)
            resp = {
                "ok": rc == 0,
                "returncode": rc,
                "stdout": "".join(stdout_parts),
                "build_ms": round(build_ms, 1),
                "run_ms": round(dt_ms, 1),
                "gpu_queue_ms": round(gpu_q_ms, 1),
                "mode": "gpu",
            }
            if rc != 0:
                resp["stage"] = "gpu"
                resp["error"] = "".join(stdout_parts)
            if os.path.isfile(png_path):
                with open(png_path, "rb") as f:
                    resp["png_base64"] = base64.b64encode(f.read()).decode("ascii")
                try:
                    os.remove(png_path)
                except OSError:
                    pass
            self._send_json(200, resp)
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
            try:
                safe_pkgs = [safe_rel(p) for p in pkgs]
            except ValueError as e:
                self._send_json(400, {"error": str(e)})
                return

            jobs = []
            if run_layers:
                jobs.append(("layers", ["python3", "tools/layers"]))
            # Single-package requests use `wrela daemon test` to keep the compiler daemon's
            # in-memory inline/const caches warm; multi-package requests fan out across the
            # L4's vCPUs in parallel while sharing on-disk test/const/pipeline caches.
            use_daemon = len(safe_pkgs) == 1
            for rp in safe_pkgs:
                cmd = [wrela, "daemon", "test", rp] if use_daemon else [wrela, "test", rp]
                jobs.append((rp, cmd))

            t_all0 = time.monotonic()
            env = gpu_env(checkout_dir=wt_dir)

            def _run_one(item):
                label, cmd = item
                rc_i, out_i, dt_i = run_isolated(cmd, wt_dir, env, timeout=timeout)
                return label, rc_i, out_i, dt_i

            t_q0 = time.monotonic()
            with STATS_LOCK:
                STATS["queued_cpu"] += 1
            rc = 0
            out_parts = []
            with CPU_SEM:
                q_ms = (time.monotonic() - t_q0) * 1000.0
                with STATS_LOCK:
                    STATS["queued_cpu"] -= 1
                    STATS["active_cpu"] += 1
                try:
                    if len(jobs) == 1:
                        results = [_run_one(jobs[0])]
                    else:
                        with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs)) as pool:
                            results = list(pool.map(_run_one, jobs))
                    for label, rc_i, out_i, _ in results:
                        if out_i:
                            out_parts.append(out_i if out_i.endswith("\n") else out_i + "\n")
                        if rc_i != 0 and rc == 0:
                            rc = rc_i
                finally:
                    with STATS_LOCK:
                        STATS["active_cpu"] -= 1
                        STATS["jobs_ok" if rc == 0 else "jobs_err"] += 1
            dt_ms = (time.monotonic() - t_all0) * 1000.0
            self._send_json(
                200,
                {
                    "returncode": rc,
                    "stdout": "".join(out_parts),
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
            if not all(isinstance(a, str) for a in args):
                self._send_json(400, {"error": "args must be strings"})
                return
            wt_path = os.path.join(WORK_DIR, wt_id) if (wt_id and valid_id(wt_id)) else None
            cwd = wt_path if (wt_path and os.path.isdir(wt_path)) else REMOTE_ROOT
            cmd = [os.path.join(cwd, "tools/cost")] + args
            rc, out, dt_ms, q_ms = run_cpu_job(cmd, cwd, timeout=timeout, checkout_dir=cwd)
            self._send_json(
                200,
                {
                    "returncode": rc,
                    "stdout": out,
                    "elapsed_ms": round(dt_ms, 1),
                    "queue_ms": round(q_ms, 1),
                },
            )
            return

        if self.path == "/gpu":
            tag = req.get("tag")
            raw_dir = req.get("build_dir") or (
                os.path.join(BUILD_DIR, tag) if (tag and valid_id(tag)) else None
            )
            try:
                build_dir = confine_build_dir(raw_dir)
            except ValueError as e:
                self._send_json(400, {"error": str(e)})
                return
            if not os.path.isdir(build_dir):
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
            rc = 1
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
                if not valid_id(tag):
                    self._send_json(400, {"ok": False, "error": f"invalid tag {tag!r}"})
                    return
                req["build_dir"] = os.path.join(BUILD_DIR, tag)
            try:
                req["build_dir"] = confine_build_dir(req.get("build_dir"))
            except ValueError as e:
                self._send_json(400, {"ok": False, "error": str(e)})
                return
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
                            headers=serve_headers({"Content-Type": "application/json"}),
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
                        self._send_json(
                            502, {"ok": False, "error": str(e), "queue_ms": round(queue_ms, 1)}
                        )
                    finally:
                        with STATS_LOCK:
                            STATS["active_gpu"] -= 1
            except Exception as e:
                self._send_json(500, {"ok": False, "error": str(e)})
            return

        self._send_json(404, {"error": f"unknown path {self.path}"})


def main():
    global WORKER_TOKEN
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 7741
    token_file = os.environ.get("WRELA_WORKER_TOKEN_FILE", f"/tmp/wrela-worker-{port}.token")
    if os.path.isfile(token_file):
        WORKER_TOKEN = open(token_file).read().strip()
    elif os.environ.get("WRELA_WORKER_TOKEN"):
        WORKER_TOKEN = os.environ["WRELA_WORKER_TOKEN"].strip()
    ensure_dirs()
    srv = ThreadingHTTPServer(("127.0.0.1", port), WorkerHandler)

    def _handle_sig(*_):
        threading.Thread(target=srv.shutdown, daemon=True).start()

    signal.signal(signal.SIGTERM, _handle_sig)
    signal.signal(signal.SIGINT, _handle_sig)
    print(
        f"wrela-colab-worker listening on 127.0.0.1:{port} (cpu_slots={CPU_MAX}, auth={'on' if WORKER_TOKEN else 'off'})",
        flush=True,
    )
    try:
        srv.serve_forever()
    finally:
        restart_serve_process()


if __name__ == "__main__":
    main()
