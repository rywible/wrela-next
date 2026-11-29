"""The Kyokushin karate set (docs/plans/movement-sources.md: 37 athletes, their punches and kicks,
CC0) as BVH files the capture reads (`tools/movement/capture`, source `karate`). Its C3D files
hold, at 200 Hz, besides the markers, Vicon Plug-in Gait's solve: each segment's frame as four
points (its origin, at its distal joint's centre, and a point one segment's length along each of
its axes: anterior, left, proximal) for the pelvis, the thighs, shanks, feet and toes, the thorax,
the head, the clavicles, the upper arms, forearms and hands. For each session of an athlete:

1. its rest is the frame of its trials most nearly a T-pose (the upper arms and forearms level,
   the thighs and shanks upright), each segment's frame there taken as the bone's rest;
2. each frame's bone turns are each segment's frame against its rest (the world turned about the
   vertical alone, to face +z with +x on the left, y up, so the floor stays level), each bone's
   turn in its parent's; the thorax's against the pelvis shared by two bones of the spine and the
   head's against the thorax by the neck and the head;
3. the joints' centres: the pelvis's origin (between the hips' centres), each hip a thigh's length
   up its thigh's proximal axis from its knee, the knees, ankles, toes, shoulders, elbows and
   wrists the segments' origins; the offsets of the BVH's bones those of the rest frame;
4. each trial is written at 100 frames a second (each 2nd of the capture's), with ACCAD's names for
   its bones, so the capture's map of ACCAD holds for it.

    python3 tools/movement/karate_c3d.py [--workers N] [--only TEXT]

reads `.movement/capture/karate/c3d/ATHLETE/SESSION/*.c3d`, writes
`.movement/capture/karate/bvh/ATHLETE-SESSION-EXERCISE-TRIAL.bvh`.
"""
import argparse
import glob
import multiprocessing as mp
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from accad_c3d import c3d  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
KARATE = os.path.join(ROOT, ".movement", "capture", "karate")
SEGMENTS = ["PEL", "TRX", "HED", "LCL", "LHU", "LRA", "LHN", "RCL", "RHU", "RRA", "RHN",
            "LFE", "LTI", "LFO", "LTO", "RFE", "RTI", "RFO", "RTO"]
STEP = 2  # each 2nd frame of 200 Hz


def frames_of(labels, pts):
    """Each segment's frame (frames x 3 x 3: its anterior, left and proximal axes as columns) and
    origin (frames x 3, mm), in the capture's space."""
    L = {}
    for i, l in enumerate(labels):
        L.setdefault(l, i)
    R, O = {}, {}
    for s in SEGMENTS:
        o = pts[:, L[s + "O"]]
        cols = []
        for k in "ALP":
            v = pts[:, L[s + k]] - o
            cols.append(v / np.linalg.norm(v, axis=1, keepdims=True))
        m = np.stack(cols, -1)
        # A frame missing one of the points: no turn (the frames with every point are those kept).
        bad = ~np.isfinite(m).all((1, 2))
        m[bad] = np.eye(3)
        u, _, vt = np.linalg.svd(m)  # the nearest rotation (the axes are orthogonal to 1e-3)
        R[s] = u @ vt
        O[s] = o
        R[s + "len"] = np.linalg.norm(pts[:, L[s + "P"]] - o, axis=1)
    # The thorax's axes as the pelvis's are (anterior, left, up): Plug-in Gait's point its left to
    # the right and its proximal down, the turn of the thorax in the pelvis near half a turn, whose
    # half (`turns`, the spine's two bones) flips from frame to frame (the spine's joint 222 mm from
    # itself between a T-pose and a strike).
    R["TRX"] = R["TRX"] @ np.diag([1.0, -1.0, -1.0])
    # A limb's long axis from its joints' centres (the proximal's less the distal's), its other
    # axes Plug-in Gait's made square to it: its upper arm's axes turn away from its shoulder and
    # elbow when the arm is raised (a T-pose put the hands 1,490 mm from the feet by the centres
    # and 1,115 by the axes).
    for seg, prox in (("LHU", "LCL"), ("RHU", "RCL"), ("LRA", "LHU"), ("RRA", "RHU"), ("LHN", "LRA"),
                      ("RHN", "RRA"), ("LTI", "LFE"), ("RTI", "RFE")):
        p = O[prox] - O[seg] if seg[1:] != "HN" else O[prox] - O[seg]
        p = p / np.linalg.norm(p, axis=1, keepdims=True)
        a = R[seg][:, :, 0]
        a = a - (a * p).sum(1, keepdims=True) * p
        a = a / np.linalg.norm(a, axis=1, keepdims=True)
        l = np.cross(p, a)
        R[seg] = np.stack([a, l, p], -1)
    return R, O


def tpose_score(R):
    """How far a frame is from a T-pose (radians, summed): the upper arms and forearms off level,
    the thighs and shanks off upright (each from its proximal axis)."""
    s = 0.0
    for k in ("LHU", "RHU", "LRA", "RRA"):
        s = s + np.abs(np.arcsin(np.clip(R[k][:, 2, 2], -1, 1)))
    for k in ("LFE", "RFE", "LTI", "RTI"):
        s = s + np.arccos(np.clip(R[k][:, 2, 2], -1, 1))
    return s


def euler_zxy(M):
    """The angles (degrees) z, x, y of rotations M (... x 3 x 3) as Rz(a) Rx(b) Ry(c)."""
    b = np.arcsin(np.clip(M[..., 2, 1], -1.0, 1.0))
    a = np.arctan2(-M[..., 0, 1], M[..., 1, 1])
    c = np.arctan2(-M[..., 2, 0], M[..., 2, 2])
    return np.degrees(np.stack([a, b, c], -1))


def half(M):
    """The rotations halfway from none to M (... x 3 x 3), by their axis and angle."""
    from numpy.linalg import norm
    ang = np.arccos(np.clip((np.trace(M, axis1=-2, axis2=-1) - 1.0) / 2.0, -1.0, 1.0))
    ax = np.stack([M[..., 2, 1] - M[..., 1, 2], M[..., 0, 2] - M[..., 2, 0], M[..., 1, 0] - M[..., 0, 1]], -1)
    n = norm(ax, axis=-1, keepdims=True)
    ax = np.where(n > 1e-9, ax / np.maximum(n, 1e-9), np.array([1.0, 0.0, 0.0]))
    t = ang[..., None, None] / 2.0
    x, y, z = ax[..., 0, None, None], ax[..., 1, None, None], ax[..., 2, None, None]
    c, s, C = np.cos(t), np.sin(t), 1 - np.cos(t)
    return np.concatenate([
        np.concatenate([c + x * x * C, x * y * C - z * s, x * z * C + y * s], -1),
        np.concatenate([y * x * C + z * s, c + y * y * C, y * z * C - x * s], -1),
        np.concatenate([z * x * C - y * s, z * y * C + x * s, c + z * z * C], -1)], -2)


# The BVH's bones: name, parent, the segment whose turn it carries (or a share of one), and its joint.
BONES = [
    ("Hips", None), ("ToSpine", "Hips"), ("Spine", "ToSpine"), ("Spine1", "Spine"), ("Neck", "Spine1"),
    ("Head", "Neck"),
    ("LeftShoulder", "Spine1"), ("LeftArm", "LeftShoulder"), ("LeftForeArm", "LeftArm"), ("LeftHand", "LeftForeArm"),
    ("RightShoulder", "Spine1"), ("RightArm", "RightShoulder"), ("RightForeArm", "RightArm"),
    ("RightHand", "RightForeArm"),
    ("LeftUpLeg", "Hips"), ("LeftLeg", "LeftUpLeg"), ("LeftFoot", "LeftLeg"), ("LeftToeBase", "LeftFoot"),
    ("RightUpLeg", "Hips"), ("RightLeg", "RightUpLeg"), ("RightFoot", "RightLeg"), ("RightToeBase", "RightFoot"),
]


def joints(R, O):
    """Each bone's joint (frames x 3, mm) and each bone's end where it has no child."""
    J = {}
    J["Hips"] = O["PEL"]
    top = O["TRX"]
    J["ToSpine"] = O["PEL"] + 0.15 * (top - O["PEL"])
    J["Spine"] = O["PEL"] + 0.5 * (top - O["PEL"])
    J["Spine1"] = O["PEL"] + 0.8 * (top - O["PEL"])
    J["Neck"] = top
    J["Head"] = top + 0.3 * (O["HED"] - top)
    for side, s in (("Left", "L"), ("Right", "R")):
        J[f"{side}Shoulder"] = top + 0.25 * (O[s + "CL"] - top)
        J[f"{side}Arm"] = O[s + "CL"]
        J[f"{side}ForeArm"] = O[s + "HU"]
        J[f"{side}Hand"] = O[s + "RA"]
        J[f"{side}UpLeg"] = O[s + "FE"] + R[s + "FE"][:, :, 2] * R[s + "FElen"][:, None]
        J[f"{side}Leg"] = O[s + "FE"]
        J[f"{side}Foot"] = O[s + "TI"]
        J[f"{side}ToeBase"] = O[s + "FO"]
    ends = {"Head": O["HED"], "LeftHand": O["LHN"], "RightHand": O["RHN"], "LeftToeBase": O["LTO"],
            "RightToeBase": O["RTO"]}
    return J, ends


def turns(R):
    """Each bone's segment frame (frames x 3 x 3), the spine's turn of the thorax in the pelvis
    shared by its lower two bones; the neck carried by the thorax, the head by its own."""
    rel = np.einsum("fji,fjk->fik", R["PEL"], R["TRX"])  # the thorax in the pelvis
    h = half(rel)
    T = {"Hips": R["PEL"]}
    T["ToSpine"] = R["PEL"] @ h
    T["Spine"] = R["TRX"]
    T["Spine1"] = R["TRX"]
    T["Neck"] = R["TRX"]
    T["Head"] = R["HED"]
    for side, s in (("Left", "L"), ("Right", "R")):
        T[f"{side}Shoulder"] = R[s + "CL"]
        T[f"{side}Arm"] = R[s + "HU"]
        T[f"{side}ForeArm"] = R[s + "RA"]
        T[f"{side}Hand"] = R[s + "HN"]
        T[f"{side}UpLeg"] = R[s + "FE"]
        T[f"{side}Leg"] = R[s + "TI"]
        T[f"{side}Foot"] = R[s + "FO"]
        T[f"{side}ToeBase"] = R[s + "TO"]
    return T


def session(job):
    files, out_dir = job
    loaded = []
    for f in files:
        try:
            labels, pts, rate = c3d(f)
            R, O = frames_of(labels, pts)
            ok = np.isfinite(pts[:, :, 0]).all(1)
            loaded.append((f, R, O, rate, ok))
        except Exception as e:  # noqa: BLE001
            print(f"karate: {os.path.basename(f)}: unreadable ({e})", flush=True)
    if not loaded:
        return []
    # The session's rest: its frame nearest a T-pose.
    best = None
    for i, (f, R, O, rate, ok) in enumerate(loaded):
        sc = np.where(ok, tpose_score(R), np.inf)
        j = int(np.argmin(sc))
        if best is None or sc[j] < best[0]:
            best = (sc[j], i, j)
    score, bi, bj = best
    _, R0, O0, _, _ = loaded[bi]
    rest_R = {k: v[bj] for k, v in R0.items() if not k.endswith("len")}
    rest_R.update({k: v[bj:bj + 1] for k, v in R0.items() if k.endswith("len")})
    # The world turned about the vertical alone: the rest's pelvis anterior to +z, its left +x.
    a = rest_R["PEL"][:, 0]
    yaw = np.arctan2(a[0], -a[1])  # heading in the capture's ground plane (x, y), z up
    c, s = np.cos(yaw), np.sin(yaw)
    turn = np.array([[c, s, 0.0], [-s, c, 0.0], [0.0, 0.0, 1.0]])  # the anterior to -y
    swap = np.array([[1.0, 0, 0], [0, 0, 1.0], [0, -1.0, 0]])  # (x left, y back, z up) to (left, up, forward)
    M = swap @ turn
    Rr = {k: v[bj:bj + 1] for k, v in R0.items()}
    Or = {k: v[bj:bj + 1] for k, v in O0.items()}
    Jr, Er = joints(Rr, Or)
    Tr = {k: v[0] for k, v in turns(Rr).items()}
    # Each bone's offset: its joint's place in its parent's frame (the parent bone's segment), the
    # median over the session's frames, set in the rest; and each end's in its own bone's. The rest
    # frame's own offsets put the bones 15 to 20 mm from their trials' lengths.
    allJ, allE, allT = {}, {}, {}
    for f, R, O, rate, ok in loaded:
        Rk = {k: v[ok] for k, v in R.items()}
        Ok = {k: v[ok] for k, v in O.items()}
        Jk, Ek = joints(Rk, Ok)
        Tk = turns(Rk)
        for k in Jk:
            allJ.setdefault(k, []).append(Jk[k])
        for k in Ek:
            allE.setdefault(k, []).append(Ek[k])
        for k in Tk:
            allT.setdefault(k, []).append(Tk[k])
    allJ = {k: np.concatenate(v) for k, v in allJ.items()}
    allE = {k: np.concatenate(v) for k, v in allE.items()}
    allT = {k: np.concatenate(v) for k, v in allT.items()}
    offs = {}
    for name, parent in BONES:
        if parent is None:
            offs[name] = np.zeros(3)
        else:
            local = np.einsum("fji,fj->fi", allT[parent], allJ[name] - allJ[parent])
            offs[name] = M @ Tr[parent] @ np.median(local, axis=0) / 10.0
    end_offs = {}
    for k in Er:
        local = np.einsum("fji,fj->fi", allT[k], allE[k] - allJ[k])
        end_offs[k] = M @ Tr[k] @ np.median(local, axis=0) / 10.0
    lines_head = ["HIERARCHY\n"]
    children = {}
    for name, parent in BONES:
        children.setdefault(parent, []).append(name)

    def write(name, depth):
        ind = "  " * depth
        kw = "ROOT" if depth == 0 else "JOINT"
        lines_head.append(f"{ind}{kw} {name}\n{ind}{{\n")
        o = offs[name]
        lines_head.append(f"{ind}  OFFSET {o[0]:.4f} {o[1]:.4f} {o[2]:.4f}\n")
        ch = "Xposition Yposition Zposition Zrotation Xrotation Yrotation" if depth == 0 else \
            "Zrotation Xrotation Yrotation"
        lines_head.append(f"{ind}  CHANNELS {6 if depth == 0 else 3} {ch}\n")
        for k in children.get(name, []):
            write(k, depth + 1)
        if name in end_offs:
            e = end_offs[name]
            lines_head.append(f"{ind}  End Site\n{ind}  {{\n{ind}    OFFSET {e[0]:.4f} {e[1]:.4f} {e[2]:.4f}\n{ind}  }}\n")
        lines_head.append(f"{ind}}}\n")
    write("Hips", 0)
    order = []

    def walk(name):
        order.append(name)
        for k in children.get(name, []):
            walk(k)
    walk("Hips")
    out = []
    for f, R, O, rate, ok in loaded:
        sel = np.arange(0, len(ok), STEP)
        sel = sel[ok[sel]]
        if len(sel) < 30:
            continue
        Rs = {k: v[sel] for k, v in R.items()}
        Os = {k: v[sel] for k, v in O.items()}
        J, _ = joints(Rs, Os)
        T = turns(Rs)
        G = {}
        for name in order:
            # The bone's turn from its rest, in the BVH's space: M T(f) T(rest)^-1 M^-1.
            G[name] = M @ T[name] @ Tr[name].T @ M.T
        rows = [(M @ J["Hips"].T).T / 10.0]
        for name, parent in [(n, dict(BONES)[n]) for n in order]:
            loc = G[name] if parent is None else np.einsum("fji,fjk->fik", G[parent], G[name])
            rows.append(euler_zxy(loc))
        data = np.concatenate(rows, 1)
        stem = os.path.basename(f)[:-4]
        path = os.path.join(out_dir, f"{stem}.bvh")
        with open(path, "w") as fh:
            fh.writelines(lines_head)
            fh.write(f"MOTION\nFrames:\t{len(data)}\nFrame Time:\t{STEP / rate:.7f}\n")
            for r in data:
                fh.write(" ".join(f"{v:.4f}" for v in r) + "\n")
        out.append(f"{stem}: {len(data)} frames at {rate / STEP:.0f} a second, its session's rest "
                   f"{np.degrees(score):.0f} degrees from a T-pose")
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--only", default="")
    a = p.parse_args()
    out_dir = os.path.join(KARATE, "bvh")
    os.makedirs(out_dir, exist_ok=True)
    jobs = []
    for d in sorted(glob.glob(os.path.join(KARATE, "c3d", "*", "*"))):
        files = sorted(glob.glob(os.path.join(d, "*.c3d")))
        if files and (not a.only or a.only in d):
            jobs.append((files, out_dir))
    print(f"karate: {len(jobs)} sessions", flush=True)
    with mp.Pool(a.workers) as pool:
        for lines in pool.imap_unordered(session, jobs):
            for line in lines:
                print(f"karate: {line}", flush=True)


if __name__ == "__main__":
    main()
