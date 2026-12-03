"""Shared scene-build, build/GPU prefetching, and timing-output helpers for tools/."""

import concurrent.futures
import glob
import os
import re
import subprocess
import time

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)

_SPAN_RE = re.compile(r"^frame\s+(\d+)\s+span ([\d.]+) ms", re.M)
_PASS_RE = re.compile(r"^frame\s+(\d+)\s+(\S+)\s+([\d.]+) us", re.M)
_FRAME_NUM_RE = re.compile(r"-(\d+)\.png$")


def build_scene(out_dir, settings):
    """Build `game/scenes` into `out_dir` with compile-time `settings`.
    Uses the warm `wrela daemon build` when available for shared RAM caches.
    Returns `(ok, note, elapsed_s, full_output)`."""
    wrela_bin = os.path.join(ROOT, "toolchain", "target", "release", "wrela")
    if os.path.isfile(wrela_bin) and not os.environ.get("WRELA_NO_DAEMON"):
        cmd = [wrela_bin, "daemon", "build", os.path.join(ROOT, "game", "scenes"), "-o", out_dir]
    else:
        cmd = [os.path.join(TOOLS, "wrela"), "build", os.path.join(ROOT, "game", "scenes"), "-o", out_dir]
    for k, v in settings.items():
        cmd += ["--set", f"{k}={v}"]
    t0 = time.time()
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = time.time() - t0
    lines = p.stdout.splitlines()
    errs = [l for l in lines if l.startswith("error")]
    ok = p.returncode == 0 and not errs
    note = errs[0] if errs else (lines[-1] if lines else "")
    return ok, note, dt, p.stdout


def prefetch_builds(items):
    """Yield `(item, out_dir, ok, note, dt, output)` for each `(item, out_dir, settings)` in
    `items`, overlapping the next scene's CPU build with the caller's GPU run on a single worker
    thread (respecting one GPU job and one Rust build at a time). If the caller breaks/returns
    early (e.g. on build failure), no further builds are submitted."""
    items = list(items)
    if not items:
        return
    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        cur_item, cur_out, cur_settings = items[0]
        fut = pool.submit(build_scene, cur_out, cur_settings)
        for i in range(len(items)):
            ok, note, dt, out = fut.result()
            if not ok:
                yield cur_item, cur_out, ok, note, dt, out
                if i + 1 < len(items):
                    nxt_item, nxt_out, nxt_settings = items[i + 1]
                    cur_item, cur_out = nxt_item, nxt_out
                    fut = pool.submit(build_scene, nxt_out, nxt_settings)
                continue
            if i + 1 < len(items):
                nxt_item, nxt_out, nxt_settings = items[i + 1]
                fut = pool.submit(build_scene, nxt_out, nxt_settings)
                yield cur_item, cur_out, ok, note, dt, out
                cur_item, cur_out = nxt_item, nxt_out
            else:
                yield cur_item, cur_out, ok, note, dt, out


def parse_spans(text):
    """Return `{frame_index: span_ms}` from `wrela-host --timestamps` output."""
    return {int(a): float(b) for a, b in _SPAN_RE.findall(text)}


def parse_passes_per_frame(text, f0=None, f1=None):
    """Return `{label: [frame_sum_ms, ...]}` summing repeated dispatches of the same label within
    each frame before aggregating across frames `[f0, f1]`."""
    per_frame = {}
    for f, lbl, us in _PASS_RE.findall(text):
        fi = int(f)
        if f0 is not None and fi < f0:
            continue
        if f1 is not None and fi > f1:
            continue
        frame_map = per_frame.setdefault(fi, {})
        frame_map[lbl] = frame_map.get(lbl, 0.0) + float(us) / 1000.0
    by_label = {}
    for fi in sorted(per_frame):
        for lbl, ms in per_frame[fi].items():
            by_label.setdefault(lbl, []).append(ms)
    return by_label


def sorted_frame_pngs(directory, prefix="f"):
    """Return PNG paths matching `<prefix>-<N>.png` sorted numerically by frame number `N`."""
    paths = glob.glob(os.path.join(directory, f"{prefix}-*.png"))

    def key(path):
        m = _FRAME_NUM_RE.search(os.path.basename(path))
        return (int(m.group(1)), path) if m else (10**12, path)

    return sorted(paths, key=key)
