"""Packs the states of a set's clips (`.movement/sim/refs/SOURCE/CLIP.ref`, which
tools/movement/export writes) into one file for a training run: their qpos only (the tracker
works out each segment's place with the simulator's own kinematics), compressed.

    python3 tools/movement/pack_refs.py SET [SET ...] [--most N] -o .movement/sim/refs.bin

(a SET is a name of tools/movement/split, or the path of a list of clips ending in .txt)

The file: "WRFS", a u32 length, a JSON head (the clips' names, each one's first frame and length,
the qpos size, the rate, and each clip's set: a training run starts its worlds on training clips
alone, and evaluates the others apart), then zlib's compression of every frame's qpos (float32), clip after
clip.
"""
import argparse
import json
import os
import struct
import zlib

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


def longest_clean_span(data, rate, max_root_speed, max_joint_speed, max_start_accel=10.0):
    """Longest contiguous frame slice with no unphysical root teleport or joint jump, with leading
    IK startup transients (impossible initial root acceleration > `max_start_accel` m/s^2) trimmed."""
    n = data.shape[0]
    if n < 2:
        return 0, n
    bad = np.zeros(n - 1, dtype=bool)
    if max_root_speed > 0:
        v_root = np.linalg.norm(data[1:, :3] - data[:-1, :3], axis=-1) * rate
        bad |= v_root > max_root_speed
    if max_joint_speed > 0 and data.shape[1] > 7:
        v_jnt = np.abs(data[1:, 7:] - data[:-1, 7:]).max(axis=-1) * rate
        bad |= v_jnt > max_joint_speed
    if bad.any():
        cuts = [-1] + list(np.nonzero(bad)[0]) + [n - 1]
        best_a, best_b = 0, 0
        for c0, c1 in zip(cuts[:-1], cuts[1:]):
            a, b = int(c0 + 1), int(c1 + 1)
            if b - a > best_b - best_a:
                best_a, best_b = a, b
    else:
        best_a, best_b = 0, n
    if max_start_accel > 0 and best_b - best_a > 35:
        seg = data[best_a:best_b]
        v = np.diff(seg[:, :3], axis=0) * rate
        acc = np.linalg.norm(np.diff(v, axis=0) * rate, axis=-1)
        k = 0
        cap = min(10, seg.shape[0] - 35)
        while k < cap:
            if acc[k] > max_start_accel or np.linalg.norm(v[k] - v[k + 2]) > 0.35:
                k += 1
            else:
                break
        best_a += k
    return best_a, best_b


def spline_second(y):
    """The second differences (per frame squared) at each frame of a natural cubic spline through
    the rows of `y` (frames by columns), frames one apart: the tridiagonal system (1, 4, 1) of its
    inner frames, by Thomas's elimination, its ends' 0."""
    n = y.shape[0]
    m = np.zeros_like(y)
    if n < 3:
        return m
    d = 6.0 * (y[2:] - 2.0 * y[1:-1] + y[:-2])
    k = n - 2
    c = np.zeros(k)
    e = d.copy()
    c[0] = 1.0 / 4.0
    e[0] = d[0] / 4.0
    for i in range(1, k):
        w = 4.0 - c[i - 1]
        c[i] = 1.0 / w
        e[i] = (d[i] - e[i - 1]) / w
    for i in range(k - 2, -1, -1):
        e[i] = e[i] - c[i] * e[i + 1]
    m[1:-1] = e
    return m


def resampled(q, rate, to):
    """A clip's qpos at `to` frames a second from `rate`: each number on a natural cubic spline
    through its frames (the root's turn's four, their sign kept from frame to frame, normalised
    after). Linearly, until 2026-11-28, each number's speed stepped at each frame of `rate` and its
    acceleration was twice the clip's there and 0 between (at 60 from 30 a second): a run's turn
    asked for 1.6 times its weight in grip of the floor, and the tracker was rewarded on speeds
    that stepped 30 times a second."""
    n = q.shape[0]
    q = q.astype(np.float64).copy()
    for f in range(1, n):
        if np.dot(q[f, 3:7], q[f - 1, 3:7]) < 0:
            q[f, 3:7] *= -1.0
    t = np.arange(0.0, (n - 1) / rate + 1e-9, 1.0 / to) * rate
    i = np.minimum(np.floor(t).astype(int), n - 2)
    u = (t - i)[:, None]
    m = spline_second(q)
    a, b = q[i], q[i + 1]
    ma, mb = m[i], m[i + 1]
    out = a * (1 - u) + b * u + ((1 - u) ** 3 - (1 - u)) * ma / 6.0 + (u ** 3 - u) * mb / 6.0
    out[:, 3:7] /= np.linalg.norm(out[:, 3:7], axis=-1, keepdims=True)
    return out.astype(np.float32)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("sets", nargs="+")
    p.add_argument("--most", type=int, default=0, help="at most this many clips of each set")
    p.add_argument("-o", required=True)
    p.add_argument("--sim", default=".movement/sim", help="the export's folder (its refs/)")
    p.add_argument("--max-root-speed", type=float, default=5.0,
                   help="cut clips at frames where root speed exceeds this (m/s); 0 disables")
    p.add_argument("--max-joint-speed", type=float, default=25.0,
                   help="cut clips at frames where any joint speed exceeds this (rad/s); 0 disables")
    p.add_argument("--max-start-accel", type=float, default=10.0,
                   help="trim leading IK startup transients where root accel exceeds this (m/s^2); 0 disables")
    p.add_argument("--rate", type=float, default=0.0,
                   help="resample each clip to this many frames a second (0: as exported); the tracker acts once a "
                        "frame, so 60 halves the delay of its loop")
    p.add_argument("--from-filtered", default="",
                   help="extract followed physics-filtered clips from a WFLT filtered.bin into WRFS instead of raw .ref files")
    p.add_argument("--min-frames", type=int, default=60,
                   help="drop clean spans shorter than this many frames")
    a = p.parse_args()
    if a.from_filtered:
        b = open(a.from_filtered, "rb").read()
        assert b[:4] == b"WFLT", f"{a.from_filtered}: expected WFLT"
        hn = struct.unpack_from("<I", b, 4)[0]
        fh = json.loads(b[8:8 + hn])
        raw = np.frombuffer(zlib.decompress(b[8 + hn:]), dtype="<f4").reshape(-1, fh["nq"])
        f_rate = float(fh["rate"])
        want = {}
        for s in a.sets:
            stem = os.path.basename(s)[:-4] if s.endswith(".txt") else s
            st = "training" if ("train" in stem and "test" not in stem) else ("test" if "test" in stem else stem)
            path = s if s.endswith(".txt") else os.path.join(ROOT, "tools/movement/split", f"{s}.txt")
            lines = [l.strip() for l in open(path) if l.strip() and not l.startswith("#")]
            if a.most:
                lines = lines[:a.most]
            for name in lines:
                want[name] = st
        names, starts, lengths, chunks, which = [], [], [], [], []
        total, pos, kept, skipped_unfollowed = 0, 0, 0, 0
        for c in fh["clips"]:
            nf = int(c["frames"])
            seg = raw[pos:pos + nf]
            pos += nf
            nm = c["name"]
            if nm not in want:
                continue
            if not c.get("followed", False):
                skipped_unfollowed += 1
                continue
            if nf < a.min_frames:
                continue
            data = seg
            if a.rate and abs(a.rate - f_rate) > 1e-3:
                data = resampled(data, f_rate, a.rate)
            names.append(nm)
            which.append(want[nm])
            starts.append(total)
            lengths.append(int(data.shape[0]))
            total += int(data.shape[0])
            chunks.append(np.ascontiguousarray(data, dtype="<f4"))
            kept += 1
        out_rate = a.rate or f_rate
        body = zlib.compress(np.concatenate(chunks).astype("<f4").tobytes(), 6)
        head = json.dumps({"names": names, "starts": starts, "lengths": lengths, "nq": int(fh["nq"]),
                           "rate": out_rate, "sets": which}).encode()
        with open(a.o, "wb") as f:
            f.write(b"WRFS" + struct.pack("<I", len(head)) + head + body)
        print(f"pack (--from-filtered): {kept} followed clips ({skipped_unfollowed} unfollowed skipped), "
              f"{total} frames ({total / out_rate / 3600:.2f} h) at {out_rate} Hz, {os.path.getsize(a.o) / 1e6:.1f} MB")
        return
    names, starts, lengths, chunks, which = [], [], [], [], []
    nq, rate, total, missing, trimmed, dropped = None, None, 0, 0, 0, 0
    for s in a.sets:
        # A set is named by its file (`training`, `test`, `calibration`): the tracker holds out
        # the clips of `test` alone, and a list named otherwise (`karate-test.txt`, 2026-11-29: k1
        # trained on karate's 166 test clips) would be trained on.
        if (os.path.basename(s)[:-4] if s.endswith(".txt") else s) not in ("training", "test", "calibration"):
            raise SystemExit(f"pack: {s}: a set's file is training.txt, test.txt or calibration.txt")
        path = s if s.endswith(".txt") else os.path.join(ROOT, "tools/movement/split", f"{s}.txt")
        lines = [l.strip() for l in open(path) if l.strip() and not l.startswith("#")]
        if a.most:
            lines = lines[:a.most]
        for name in lines:
            path = os.path.join(ROOT, a.sim, "refs", f"{name}.ref")
            if not os.path.exists(path):
                missing += 1
                continue
            b = open(path, "rb").read()
            _, q, segs, n = struct.unpack_from("<4I", b, 4)
            r = struct.unpack_from("<f", b, 20)[0]
            row = q + 7 * segs
            data = np.frombuffer(b, dtype="<f4", offset=24, count=n * row).reshape(n, row)[:, :q]
            # Clips at any rate where each is resampled to `--rate`; at one rate otherwise.
            assert nq in (None, q) and (a.rate or rate in (None, r)), f"{name}: {r} frames a second, others {rate}"
            nq, rate = q, (a.rate or r)
            i0, i1 = longest_clean_span(data, r, a.max_root_speed, a.max_joint_speed, a.max_start_accel)
            # The shortest span in frames at the rate packed.
            if (i1 - i0) * (a.rate or r) / r < a.min_frames:
                dropped += 1
                continue
            if i0 > 0 or i1 < n:
                trimmed += 1
                data = data[i0:i1]
                n = data.shape[0]
            if a.rate and a.rate != r:
                data = resampled(data, r, a.rate)
                n = data.shape[0]
            names.append(name)
            which.append(os.path.basename(s)[:-4] if s.endswith(".txt") else s)
            starts.append(total)
            lengths.append(n)
            total += n
            chunks.append(np.ascontiguousarray(data))
    body = zlib.compress(np.concatenate(chunks).astype("<f4").tobytes(), 6)
    head = json.dumps({"names": names, "starts": starts, "lengths": lengths, "nq": nq,
                       "rate": a.rate or rate, "sets": which}).encode()
    with open(a.o, "wb") as f:
        f.write(b"WRFS" + struct.pack("<I", len(head)) + head + body)
    print(f"pack: {len(names)} clips ({missing} not exported, {trimmed} trimmed at spikes, {dropped} dropped), "
          f"{total} frames ({total / rate / 3600:.2f} h), {os.path.getsize(a.o) / 1e6:.1f} MB")


if __name__ == "__main__":
    main()
