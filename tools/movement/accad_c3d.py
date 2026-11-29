"""ACCAD's takes at the rate they were captured (docs/plans/bodies-and-movement.md, ACCAD): its BVH
files are its own solve of its markers kept at 30 frames a second and trimmed (a run's flight is
3 of their frames, and in them the centre of mass falls at 8.5 m/s2 on the median where its markers'
falls at 9.8 to 11.1); its C3D files are the markers at 120 Hz over the whole take. For each take
this writes the BVH skeleton's own channels at 120 Hz, solved from the markers, as a BVH file the
capture reads as it reads ACCAD's (`tools/movement/capture`, source `accad`):

1. the take's C3D file is matched to its BVH clip (the performer, the clip's code and its name);
2. the two are put in one time and one space: the BVH's frame k is the markers' frame 4k + d, and
   its hips' path the pelvis markers' turned about the vertical and moved (the d and the turn
   that put them nearest);
3. each marker's place on its bone (the bone of `BONE`) is its place in the bone's frame in the
   BVH's frames, the median over them: the BVH was solved from these markers;
4. each frame of the markers where most of them are seen is the BVH skeleton's channels that put
   its markers nearest them (Levenberg and Marquardt, from the BVH's channels interpolated where
   it has them and the frame before elsewhere, each channel held lightly to that start), and the
   frames written at 120 a second.

    python3 tools/movement/accad_c3d.py [--workers N] [--only NAME]

reads `.movement/capture/accad/c3d/*/` and `.movement/capture/accad/bvh/`, writes
`.movement/capture/accad/bvh120/` and prints each take's fit (the markers' mean distance, mm) and
the frames it kept.
"""
import argparse
import difflib
import multiprocessing as mp
import os
import re
import struct
import sys

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
ACCAD = os.path.join(ROOT, ".movement", "capture", "accad")

# Each marker's bone in ACCAD's skeleton (its marker set: a full body of 41).
BONE = {
    "LFHD": "Head", "RFHD": "Head", "LBHD": "Head", "RBHD": "Head",
    "C7": "Spine1", "T10": "Spine", "CLAV": "Spine1", "STRN": "Spine1", "RBAC": "Spine1",
    "LFWT": "Hips", "RFWT": "Hips", "LBWT": "Hips", "RBWT": "Hips",
}
for s, side in (("L", "Left"), ("R", "Right")):
    BONE.update({
        f"{s}SHO": f"{side}Shoulder", f"{s}UPA": f"{side}Arm", f"{s}ELB": f"{side}Arm",
        f"{s}FRM": f"{side}ForeArm", f"{s}WRA": f"{side}ForeArm", f"{s}WRB": f"{side}ForeArm",
        f"{s}FIN": f"{side}Hand", f"{s}THI": f"{side}UpLeg", f"{s}KNE": f"{side}UpLeg",
        f"{s}SHN": f"{side}Leg", f"{s}ANK": f"{side}Leg", f"{s}HEE": f"{side}Foot",
        f"{s}TOE": f"{side}Foot", f"{s}MT5": f"{side}Foot",
    })
PELVIS = ("LFWT", "RFWT", "LBWT", "RBWT")
STILL = 0.02  # each channel held to its start (per degree, against a marker's mm)


# ---- C3D --------------------------------------------------------------------------------------

def c3d(path):
    """A C3D file's marker labels, points (frames x markers x 3, mm; NaN where unseen) and rate."""
    b = open(path, "rb").read()
    pblock = b[0]
    proc = b[(pblock - 1) * 512 + 3]

    def f32(x):
        if proc == 85:  # DEC: the halves swapped, four times too large
            return struct.unpack("<f", bytes([x[2], x[3], x[0], x[1]]))[0] / 4.0 if any(x) else 0.0
        return struct.unpack("<f", x)[0]
    n_pts, n_analog = struct.unpack("<HH", b[2:6])
    first, last = struct.unpack("<HH", b[6:10])
    scale = f32(b[12:16])
    data_block, = struct.unpack("<H", b[16:18])
    rate = f32(b[20:24])
    at = (pblock - 1) * 512 + 4
    groups, params = {}, {}
    while True:
        nlen = struct.unpack("b", b[at:at + 1])[0]
        gid = struct.unpack("b", b[at + 1:at + 2])[0]
        if nlen == 0:
            break
        name = b[at + 2:at + 2 + abs(nlen)].decode("ascii", "replace").upper()
        p = at + 2 + abs(nlen)
        nxt, = struct.unpack("<h", b[p:p + 2])
        if gid < 0:
            groups[-gid] = name
        else:
            q = p + 2
            t = struct.unpack("b", b[q:q + 1])[0]
            nd = b[q + 1]
            params[(gid, name)] = (t, list(b[q + 2:q + 2 + nd]), q + 2 + nd)
        if nxt == 0:
            break
        at = p + nxt
    labels = []
    for (gid, name), (t, dims, q) in params.items():
        if groups.get(gid) == "POINT" and name == "LABELS" and t == -1:
            w, n = dims[0], (dims[1] if len(dims) > 1 else 1)
            labels = [b[q + i * w:q + (i + 1) * w].decode("ascii", "replace").strip() for i in range(n)]
    labels = [l.split(":")[-1] for l in labels[:n_pts]]
    n = last - first + 1
    start = (data_block - 1) * 512
    pts = np.full((n, n_pts, 3), np.nan)
    if scale < 0:
        step = 16 * n_pts + 4 * n_analog
        for f in range(n):
            o = start + f * step
            for k in range(n_pts):
                v = [f32(b[o + 16 * k + 4 * c:o + 16 * k + 4 * c + 4]) for c in range(4)]
                if v[3] >= 0:
                    pts[f, k] = v[:3]
    else:
        step = 8 * n_pts + 2 * n_analog
        for f in range(n):
            o = start + f * step
            v = np.frombuffer(b[o:o + 8 * n_pts], dtype="<i2").reshape(n_pts, 4).astype(float)
            seen = v[:, 3] != -1
            pts[f, seen] = v[seen, :3] * scale
    return labels, pts, rate


# ---- BVH --------------------------------------------------------------------------------------

def bvh(path):
    """A BVH file's header text, its joints (name, parent, offset, channels) and its frames."""
    text = open(path).read()
    head, motion = text.split("MOTION", 1)
    toks = head.split()
    joints, stack, i = [], [], 0
    while i < len(toks):
        t = toks[i]
        if t in ("ROOT", "JOINT"):
            joints.append({"name": toks[i + 1], "parent": stack[-1] if stack else -1, "ch": [], "end": False})
            i += 2
        elif t == "End":
            joints.append({"name": joints[stack[-1]]["name"] + "_end", "parent": stack[-1], "ch": [], "end": True})
            i += 2
        elif t == "{":
            stack.append(len(joints) - 1)
            i += 1
        elif t == "}":
            stack.pop()
            i += 1
        elif t == "OFFSET":
            joints[stack[-1]]["off"] = np.array(list(map(float, toks[i + 1:i + 4])))
            i += 4
        elif t == "CHANNELS":
            n = int(toks[i + 1])
            joints[stack[-1]]["ch"] = toks[i + 2:i + 2 + n]
            i += 2 + n
        else:
            i += 1
    lines = motion.strip().split("\n")
    ft = float(lines[1].split()[-1])
    frames = np.array([list(map(float, l.split())) for l in lines[2:] if l.strip()])
    return head, joints, frames, ft


def axis(c, deg):
    """Rotations (... x 3 x 3) about axis `c` by `deg` (...)."""
    a = np.radians(deg)
    co, si = np.cos(a), np.sin(a)
    z, o = np.zeros_like(a), np.ones_like(a)
    if c == "X":
        m = [[o, z, z], [z, co, -si], [z, si, co]]
    elif c == "Y":
        m = [[co, z, si], [z, o, z], [-si, z, co]]
    else:
        m = [[co, -si, z], [si, co, z], [z, z, o]]
    return np.stack([np.stack(r, -1) for r in m], -2)


def fk(joints, frames):
    """Each joint's turn and place (... x joints x 3 x 3, ... x joints x 3) for channel rows
    `frames` (... x channels)."""
    sh = frames.shape[:-1]
    R = np.zeros(sh + (len(joints), 3, 3))
    P = np.zeros(sh + (len(joints), 3))
    col = 0
    for j, jt in enumerate(joints):
        r = np.broadcast_to(np.eye(3), sh + (3, 3)).copy()
        t = np.broadcast_to(jt["off"], sh + (3,)).copy()
        for c in jt["ch"]:
            v = frames[..., col]
            col += 1
            if c.endswith("position"):
                t[..., "XYZ".index(c[0])] = v
            else:
                r = r @ axis(c[0], v)
        if jt["parent"] < 0:
            R[..., j, :, :], P[..., j, :] = r, t
        else:
            p = jt["parent"]
            R[..., j, :, :] = R[..., p, :, :] @ r
            P[..., j, :] = P[..., p, :] + (R[..., p, :, :] @ jt["off"][:, None])[..., 0]
    return R, P


# ---- matching ---------------------------------------------------------------------------------

def plain(s):
    return re.sub(r"[^a-z0-9]", "", s.lower())


def takes():
    """(the C3D file, the BVH file) of each take with both: for each BVH clip, its performer's take
    whose name is nearest its own (a match of 0.75 or more, its code agreeing counted 0.2 more):
    the two releases number some clips apart (Male 2's "G2 - Sidekick leading left" is his BVH's
    `G1_SidekickLeadingLeft`)."""
    c3ds = {}
    cdir = os.path.join(ACCAD, "c3d")
    for d in sorted(os.listdir(cdir)):
        who = "Male2" if d.startswith(("Male2", "MartialArts")) else d[:7] if d.startswith("Female1") else d[:5]
        for f in sorted(os.listdir(os.path.join(cdir, d))):
            m = re.match(r"^(?:Run |General |Walk |Gesture |Gestures )?([A-Z])(\d+)\s*-\s*(.*)\.c3d$", f, re.I)
            if m:
                c3ds.setdefault(who, []).append(((m.group(1).upper(), int(m.group(2))), plain(m.group(3)),
                                                 os.path.join(cdir, d, f)))
    out = []
    for f in sorted(os.listdir(os.path.join(ACCAD, "bvh"))):
        m = re.match(r"(Female1|Male1|Male2)_([A-Z])(\d+)_(.*)\.bvh$", f)
        if not m:
            continue
        code, want = (m.group(2), int(m.group(3))), plain(m.group(4))
        best = None
        for c_code, c_name, path in c3ds.get(m.group(1), []):
            r = difflib.SequenceMatcher(None, want, c_name).ratio() + (0.2 if c_code == code else 0.0)
            if best is None or r > best[0]:
                best = (r, path)
        if best and best[0] >= 0.75:
            out.append((best[1], os.path.join(ACCAD, "bvh", f)))
    return out


# ---- one take ---------------------------------------------------------------------------------

def aligned(hips, pel, step):
    """The markers' frame of the BVH's first (d), the BVH's space from the markers' (a 3 x 3
    matrix A and offset t: bvh = A m + t, units included), and the hips' distance (BVH units)."""
    best = None
    n = len(hips)
    # The axes: the markers' z is up; the BVH's y. The heading and offset are fitted.
    swap = np.array([[1.0, 0, 0], [0, 0, 1.0], [0, -1.0, 0]]) / 10.0  # mm, z up -> cm, y up
    # The BVH's frame 0 at the markers' frame d: any d where half the BVH's frames fall in the take
    # (a BVH of a whole take can run a frame past its markers).
    for d in range(-step * (n // 2), len(pel) - step * (n // 2)):
        f = d + step * np.arange(n)
        inside = (f >= 0) & (f < len(pel))
        m = np.full((n, 3), np.nan)
        m[inside] = pel[f[inside]]
        ok = np.isfinite(m).all(1)
        if ok.sum() < max(10, n // 3):
            continue
        a, b = (swap @ m[ok].T).T, hips[ok]
        # Turn about y and move: Procrustes in the ground's plane.
        ca, cb = a.mean(0), b.mean(0)
        x, y = a - ca, b - cb
        h = x[:, [0, 2]].T @ y[:, [0, 2]]
        u, _, vt = np.linalg.svd(h)
        r2 = (u @ vt).T
        if np.linalg.det(r2) < 0:
            continue
        R = np.eye(3)
        R[np.ix_([0, 2], [0, 2])] = r2
        err = np.linalg.norm((R @ x.T).T - y, axis=1).mean()
        if best is None or err < best[0]:
            best = (err, d, R @ swap, cb - R @ ca)
    return best


def solve(job):
    c3d_path, bvh_path, out_dir = job
    name = os.path.basename(bvh_path)
    try:
        labels, pts, rate = c3d(c3d_path)
        head, joints, frames, ft = bvh(bvh_path)
    except Exception as e:  # noqa: BLE001
        return f"{name}: unreadable ({e})"
    step = int(round(1.0 / (ft * rate)))
    if step < 1 or abs(step * ft * rate - 1.0) > 0.01:
        step = max(1, int(round(1.0 / (ft * rate))))
    L = {l: i for i, l in enumerate(labels)}
    idx = {j["name"]: k for k, j in enumerate(joints)}
    pel = np.nanmean(pts[:, [L[p] for p in PELVIS if p in L]], axis=1)
    R, P = fk(joints, frames)
    hips = P[:, idx["Hips"]]
    al = aligned(hips, pel, int(round(rate * ft)))
    if al is None:
        return f"{name}: no alignment"
    err, d, A, t = al
    if err > 5.0:
        return f"{name}: aligned {err:.1f} cm off, skipped"
    k = int(round(rate * ft))
    world = np.einsum("ij,fmj->fmi", A, pts) + t  # the markers in the BVH's space
    # Each marker's place on its bone: the median over the BVH's frames.
    used, bones, offs = [], [], []
    for lab, bone in BONE.items():
        if lab not in L or bone not in idx:
            continue
        fr = d + k * np.arange(len(frames))
        inside = (fr >= 0) & (fr < len(world))
        m = np.full((len(frames), 3), np.nan)
        m[inside] = world[fr[inside], L[lab]]
        ok = np.isfinite(m).all(1)
        if ok.sum() < 5:
            continue
        b = idx[bone]
        loc = np.einsum("fji,fj->fi", R[ok, b], m[ok] - P[ok, b])
        used.append(L[lab])
        bones.append(b)
        offs.append(np.median(loc, axis=0))
    used, bones, offs = np.array(used), np.array(bones), np.array(offs)

    def markers(ch):
        r, p = fk(joints, ch)
        return p[..., bones, :] + np.einsum("...mij,mj->...mi", r[..., bones, :, :], offs)
    # Each frame of the markers with most of them seen.
    seen = np.isfinite(world[:, used, 0]).mean(1)
    good = np.flatnonzero(seen >= 0.8)
    if len(good) < 2 * rate * 0.5:
        return f"{name}: too few frames seen"
    # The longest run of good frames (gaps of a frame or two filled).
    runs, s0 = [], good[0]
    for a_, b_ in zip(good[:-1], good[1:]):
        if b_ - a_ > 3:
            runs.append((s0, a_))
            s0 = b_
    runs.append((s0, good[-1]))
    lo, hi = max(runs, key=lambda r: r[1] - r[0])
    nch = frames.shape[1]
    tb = (np.arange(lo, hi + 1) - d) / k  # each frame's time in the BVH's frames
    out = np.zeros((hi - lo + 1, nch))
    prev = None
    fit_err = []
    for i, f in enumerate(range(lo, hi + 1)):
        target = world[f, used]
        ok = np.isfinite(target).all(1)
        if 0 <= tb[i] <= len(frames) - 1:
            a0 = int(np.floor(tb[i]))
            a1 = min(a0 + 1, len(frames) - 1)
            w = tb[i] - a0
            start = frames[a0] * (1 - w) + frames[a1] * w
            # Angles across +-180: from the frame before where it has one.
            if prev is not None:
                start = np.where(np.abs(start - prev) > 90, prev, start)
        else:
            start = prev.copy() if prev is not None else frames[0 if tb[i] < 0 else -1].copy()
        x = start.copy()
        mu = 1e-2
        for _ in range(12):
            res = (markers(x)[ok] - target[ok]).ravel()
            res = np.concatenate([res, STILL * (x - start)])
            cost = res @ res
            eps = 1e-3
            X = x + np.eye(nch) * eps
            Jm = (markers(X)[:, ok] - markers(x)[ok][None]).reshape(nch, -1) / eps
            J = np.concatenate([Jm, STILL * np.eye(nch)], 1)
            H = J @ J.T
            g = J @ res
            improved = False
            for _ in range(6):
                dx = -np.linalg.solve(H + mu * np.diag(np.diag(H) + 1e-6), g)
                xn = x + dx
                rn = np.concatenate([(markers(xn)[ok] - target[ok]).ravel(), STILL * (xn - start)])
                if rn @ rn < cost:
                    x, mu, improved = xn, max(mu / 3, 1e-6), True
                    break
                mu *= 10
            if not improved or np.abs(dx).max() < 1e-3:
                break
        out[i] = x
        prev = x
        fit_err.append(np.linalg.norm(markers(x)[ok] - target[ok], axis=1).mean() * 10.0)
    lines = [head.rstrip() + "\n", "MOTION\n", f"Frames:\t{len(out)}\n", f"Frame Time:\t{1.0 / rate:.7f}\n"]
    lines += [" ".join(f"{v:.5f}" for v in row) + "\n" for row in out]
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, name), "w") as fh:
        fh.writelines(lines)
    return (f"{name}: from {os.path.basename(c3d_path)}, aligned {err:.2f} cm, {len(used)} markers, "
            f"{len(out)} frames at {rate:.0f} Hz ({len(out) / rate:.2f} s, the BVH {len(frames) * ft:.2f} s), "
            f"markers {np.median(fit_err):.1f} mm from the fit (median)")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--only", default="")
    a = p.parse_args()
    jobs = [(c, b, os.path.join(ACCAD, "bvh120")) for c, b in takes() if not a.only or a.only in b]
    print(f"accad: {len(jobs)} takes with markers and a BVH clip", flush=True)
    with mp.Pool(a.workers) as pool:
        for line in pool.imap_unordered(solve, jobs):
            print(f"accad: {line}", flush=True)


if __name__ == "__main__":
    main()
