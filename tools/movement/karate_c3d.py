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
from skeleton_bvh import half, write  # noqa: E402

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
    trials = []
    for f, R, O, rate, ok in loaded:
        J, E = joints(R, O)
        trials.append({"stem": os.path.basename(f)[:-4], "T": turns(R), "J": J, "E": E, "rate": rate, "ok": ok})
    lines = write(trials, (bi, bj), out_dir, STEP)
    return [f"{line}, its session's rest {np.degrees(score):.0f} degrees from a T-pose" for line in lines]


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
