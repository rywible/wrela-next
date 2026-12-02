#!/usr/bin/env python3
"""Remote Colab GPU worker daemon: serves content-addressed delta builds and isolated GPU jobs.

Runs inside a Colab VM on 127.0.0.1:<port>, reached by the local `tools/colab broker` over a
single forwarded OpenSSH tunnel. Serializes GPU jobs in-process while isolating each `tools/gpu`
execution in its own process group so one bad shader or timeout cannot crash the worker or affect
other agents in a swarm.
"""

import base64
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

REMOTE_ROOT = "/content/wrela-next"
BLOB_DIR = "/tmp/wrela_blobs"
BUILD_DIR = "/tmp/wrela_builds"
SERVE_ADDR = os.environ.get("WRELA_SERVE_ADDR", "127.0.0.1:7755")
SERVE_URL = os.environ.get("WRELA_HOST_SERVE_URL", f"http://{SERVE_ADDR}")
SERVE_PROC = None
SERVE_LOCK = threading.Lock()


def ensure_serve_running(validate=False):
    """Starts or restarts the supervised local `wrela-host --serve` process."""
    global SERVE_PROC
    with SERVE_LOCK:
        if SERVE_PROC is not None and SERVE_PROC.poll() is None:
            return True
        env = gpu_env(validate=validate)
        host_bin = os.path.join(REMOTE_ROOT, "toolchain/target/release/wrela-host")
        if os.path.isfile(host_bin):
            # GPU_LOCK serializes `/serve-proxy` vs `/gpu` on this worker; launching wrela-host
            # directly avoids holding `tools/gpu`'s process-lifetime flock while idle.
            cmd = [host_bin, "--serve", SERVE_ADDR]
        else:
            cmd = [
                os.path.join(REMOTE_ROOT, "tools/gpu"),
                "--serve",
                SERVE_ADDR,
            ]
        SERVE_PROC = subprocess.Popen(
            cmd,
            cwd=REMOTE_ROOT,
            env=env,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
    for _ in range(80):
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

GPU_LOCK = threading.Lock()
STATS_LOCK = threading.Lock()
STATS = {
    "started_at": time.time(),
    "jobs_ok": 0,
    "jobs_err": 0,
    "active_gpu": 0,
    "queued_gpu": 0,
}


def ensure_dirs():
    os.makedirs(BLOB_DIR, exist_ok=True)
    os.makedirs(BUILD_DIR, exist_ok=True)


def blob_path(sha):
    if len(sha) != 64 or any(c not in "0123456789abcdef" for c in sha):
        raise ValueError(f"invalid sha256: {sha!r}")
    return os.path.join(BLOB_DIR, sha)


def safe_rel(rel):
    norm = os.path.normpath(rel)
    if norm.startswith("/") or norm.startswith("..") or "/../" in norm:
        raise ValueError(f"unsafe relative path: {rel!r}")
    return norm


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


def gpu_env(validate=False):
    env = dict(os.environ)
    env["PATH"] = f"{os.path.expanduser('~')}/.cargo/bin:" + env.get("PATH", "")
    env["VK_ICD_FILENAMES"] = "/etc/vulkan/icd.d/nvidia_icd.json"
    env["LD_LIBRARY_PATH"] = "/usr/lib64-nvidia" + (
        ":" + env["LD_LIBRARY_PATH"] if env.get("LD_LIBRARY_PATH") else ""
    )
    env["WRELA_COLAB"] = "1"
    if validate:
        env["WRELA_VULKAN_VALIDATION"] = "1"
    return env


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
            with STATS_LOCK:
                st = dict(STATS)
            self._send_json(
                200,
                {
                    "ok": True,
                    "gpu": nvidia_info(),
                    "blobs": blobs,
                    "uptime_s": round(time.time() - st["started_at"], 1),
                    "jobs_ok": st["jobs_ok"],
                    "jobs_err": st["jobs_err"],
                    "active_gpu": st["active_gpu"],
                    "queued_gpu": st["queued_gpu"],
                    "host_built": os.access(
                        os.path.join(REMOTE_ROOT, "toolchain/target/release/wrela-host"), os.X_OK
                    ),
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

        if self.path == "/materialize":
            tag = req.get("tag", "")
            files = req.get("files", {})
            if not tag or not all(c.isalnum() or c in "-_" for c in tag):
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

            # Optional offline SPIR-V validation runs on CPU before taking the GPU lock.
            if check_shaders:
                rc_s, out_s, dt_s = run_isolated(
                    [os.path.join(REMOTE_ROOT, "tools/shaders"), build_dir],
                    REMOTE_ROOT,
                    env,
                    timeout=120.0,
                )
                stdout_parts.append(out_s)
                if rc_s != 0:
                    with STATS_LOCK:
                        STATS["jobs_err"] += 1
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
            # Forward directly to supervised warm `wrela-host --serve` under GPU_LOCK.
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
                        # Isolate fault: kill & respawn warm server so other swarm agents stay healthy.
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
            rc, out, dt_ms = run_isolated(cmd, cwd, gpu_env(), timeout=timeout)
            self._send_json(
                200, {"returncode": rc, "stdout": out, "elapsed_ms": round(dt_ms, 1)}
            )
            return

        self._send_json(404, {"error": f"unknown path {self.path}"})


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 7741
    ensure_dirs()
    srv = ThreadingHTTPServer(("127.0.0.1", port), WorkerHandler)
    print(f"wrela-colab-worker listening on 127.0.0.1:{port}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
