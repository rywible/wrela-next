"""Captures of anatomical markers as BVH files the capture reads (`tools/movement/capture`), by the
bones of `skeleton_bvh.py`: each segment's frame and joint's centre built from its landmarks as the
ISB recommends them (Wu et al. 2002, 2005), the hips' centres by the pelvis's (Harrington et al.
2007). A source here is the Multi-Activity Optical-Inertial set (`multiact`: 22 people walking,
running, boxing, dancing, at badminton, golf and yoga; CC BY 4.0), its markers' names ISB's own,
and the push-recovery set (`pushes`: 21 people pushed at the shoulder from five directions, CC BY
4.0), its names `NAMES`'.

    python3 tools/movement/landmarks_bvh.py multiact|pushes [--workers N] [--only TEXT]

reads `.movement/capture/multiact/x/SUBJECT/ACTIVITY/{Tpose,Trial}/marker.csv` (z up, mm), writes
`.movement/capture/multiact/bvh/SUBJECT-ACTIVITY.bvh`, each at rest in its T-pose's recording.

Where a set has no landmark for it: the head turns with the thorax and each hand with its forearm;
a knee with one epicondyle (multiact's left) has its centre the width of the other knee from it.
"""
import argparse
import csv
import glob
import multiprocessing as mp
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from skeleton_bvh import frame, half, write  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


def unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def square(primary, secondary):
    """`secondary` made square to `primary` (both frames x 3), unit."""
    return unit(secondary - (secondary * primary).sum(-1, keepdims=True) * primary)


def read_csv(path):
    rows = list(csv.reader(open(path)))
    head = rows[0]
    data = np.array([[float(x) if x not in ("", "nan", "NaN") else np.nan for x in r] for r in rows[1:] if r])
    rate = 1.0 / np.median(np.diff(data[:, 0]))
    m = {}
    for i, h in enumerate(head):
        if h.endswith("_X"):
            m[h[:-2]] = data[:, i:i + 3]
    return m, rate


# Each source's names for the landmarks (ISB's names, multiact's own): the push-recovery set's
# (Qualisys, a marker set of Plug-in Gait's names: the waist's for the iliac spines, the knees' and
# ankles' outer and inner, the 5th and 1st metatarsals' heads, the clavicle's notch, the elbow's two
# epicondyles, the wrist's two styloids; and the head's four and each hand's one, which multiact has
# not).
NAMES = {
    "multiact": {},
    "pushes": {
        "RIAS": "RFWT", "LIAS": "LFWT", "RIPS": "RBWT", "LIPS": "LBWT",
        "RFLE": "RKNE", "RFME": "RKNI", "LFLE": "LKNE", "LFME": "LKNI",
        "RFAL": "RANE", "RTAM": "RANI", "LFAL": "LANE", "LTAM": "LANI",
        "RFCC": "RHEE", "RFM2": "RTARI", "RFM5": "RTAR", "LFCC": "LHEE", "LFM2": "LTARI", "LFM5": "LTAR",
        "SJN": "CLAV", "CV7": "C7", "SXS": "STRN", "LAC": "LSHO", "RAC": "RSHO",
        "RHLE": "RHUM", "RHME": "RRAD", "LHLE": "LHUM", "LHME": "LRAD",
        "RRSP": "RWRA", "RUSP": "RWRB", "LRSP": "LWRA", "LUSP": "LWRB",
    },
}


def bones(m, names=None):
    """Each bone's frame (anterior, left, proximal), joint and end, of the landmarks `m` (each
    frames x 3, z up, mm), by a source's `names` for them (ISB's where it has none): the head's
    and the hands' from their own markers where a source has them (LFHD, RFHD, LBHD, RBHD; LCAR,
    RCAR), else turning with the thorax and the forearms."""
    if names:
        m = dict(m)
        for role, name in names.items():
            if name in m:
                m[role] = m[name]
    g = lambda k: m[k]  # noqa: E731
    mid = lambda a, b: (g(a) + g(b)) / 2.0  # noqa: E731
    T, J, E = {}, {}, {}
    # The pelvis: its right from the anterior spines, its anterior from the posterior's middle.
    right = unit(g("RIAS") - g("LIAS"))
    asis, psis = mid("LIAS", "RIAS"), mid("LIPS", "RIPS")
    up = unit(np.cross(right, asis - psis))
    fwd = unit(np.cross(up, right))
    T["Hips"] = frame(fwd, -right, up)
    pw = np.linalg.norm(g("RIAS") - g("LIAS"), axis=-1)[:, None]
    pd = np.linalg.norm(asis - psis, axis=-1)[:, None]
    hjc = {}
    for side, sg in (("L", -1.0), ("R", 1.0)):
        # Harrington et al. 2007 (mm, the pelvis's frame: anterior, superior, right).
        hjc[side] = asis + fwd * (-0.24 * pd - 9.9) + up * (-0.30 * pw - 10.9) + right * (sg * (0.33 * pw + 7.3))
    J["Hips"] = (hjc["L"] + hjc["R"]) / 2.0
    # The knees: the epicondyles' middle; with one, the other knee's width from it, laterally.
    width = None
    if "RFLE" in m and "RFME" in m:
        width = np.nanmedian(np.linalg.norm(g("RFLE") - g("RFME"), axis=-1))
    elif "LFLE" in m and "LFME" in m:
        width = np.nanmedian(np.linalg.norm(g("LFLE") - g("LFME"), axis=-1))
    kjc, lat = {}, {}
    for side, sg in (("L", -1.0), ("R", 1.0)):
        if f"{side}FLE" in m and f"{side}FME" in m:
            kjc[side] = mid(f"{side}FLE", f"{side}FME")
            lat[side] = unit(g(f"{side}FLE") - g(f"{side}FME"))
        else:
            med = g(f"{side}FME")
            axis = unit(hjc[side] - med)
            out = square(axis, right * sg)
            kjc[side] = med + out * (width / 2.0)
            lat[side] = out
    for side, name in (("L", "Left"), ("R", "Right")):
        sg = -1.0 if side == "L" else 1.0
        ajc = mid(f"{side}TAM", f"{side}FAL")
        # The thigh: from the knee to the hip, its right from its epicondyles.
        p = unit(hjc[side] - kjc[side])
        r = square(p, lat[side] * sg)
        T[f"{name}UpLeg"] = frame(np.cross(p, r), -r, p)
        J[f"{name}UpLeg"] = hjc[side]
        # The shank: from the ankle to the knee, its right from its malleoli.
        p = unit(kjc[side] - ajc)
        r = square(p, (g(f"{side}FAL") - g(f"{side}TAM")) * sg)
        T[f"{name}Leg"] = frame(np.cross(p, r), -r, p)
        J[f"{name}Leg"] = kjc[side]
        # The foot: from the heel to the metatarsals' heads, its right from the 2nd to the 5th.
        toe = mid(f"{side}FM2", f"{side}FM5")
        a = unit(toe - g(f"{side}FCC"))
        r = square(a, (g(f"{side}FM5") - g(f"{side}FM2")) * sg)
        T[f"{name}Foot"] = frame(a, -r, np.cross(r, a))
        T[f"{name}ToeBase"] = T[f"{name}Foot"]
        J[f"{name}Foot"] = ajc
        J[f"{name}ToeBase"] = toe
        E[f"{name}ToeBase"] = toe + a * 40.0
    # The thorax: up from the xiphoid to the jugular notch's and C7's middle, anterior from C7 to
    # the notch.
    top = mid("SJN", "CV7")
    # Without the xiphoid (two of multiact's people): up from the pelvis's middle.
    low = g("SXS") if "SXS" in m else (asis + psis) / 2.0
    p = unit(top - low)
    a = square(p, g("SJN") - g("CV7"))
    T["Spine1"] = frame(a, np.cross(p, a), p)
    T["Spine"] = T["Spine1"]
    T["Neck"] = T["Spine1"]
    T["Head"] = T["Spine1"]
    if all(k in m for k in ("LFHD", "RFHD", "LBHD", "RBHD")):
        front, back = mid("LFHD", "RFHD"), mid("LBHD", "RBHD")
        ha = unit(front - back)
        hl = square(ha, mid("LFHD", "LBHD") - mid("RFHD", "RBHD"))
        T["Head"] = frame(ha, hl, np.cross(ha, hl))
    rel = np.einsum("fji,fjk->fik", T["Hips"], T["Spine1"])
    T["ToSpine"] = T["Hips"] @ half(rel)
    J["ToSpine"] = J["Hips"] + 0.15 * (top - J["Hips"])
    J["Spine"] = J["Hips"] + 0.5 * (top - J["Hips"])
    J["Spine1"] = J["Hips"] + 0.8 * (top - J["Hips"])
    J["Neck"] = top
    J["Head"] = top + p * 60.0
    E["Head"] = top + p * 250.0
    if all(k in m for k in ("LFHD", "RFHD", "LBHD", "RBHD")):
        E["Head"] = (mid("LFHD", "RFHD") + mid("LBHD", "RBHD")) / 2.0
    for side, name in (("L", "Left"), ("R", "Right")):
        sg = -1.0 if side == "L" else 1.0
        ac = g(f"{side}AC")
        sjc = ac - p * 50.0  # the shoulder's centre a little under the acromion
        r = square(p, (ac - g("SJN")) * sg)
        T[f"{name}Shoulder"] = frame(np.cross(p, r), -r, p)
        J[f"{name}Shoulder"] = top + 0.25 * (ac - top)
        ejc = mid(f"{side}HLE", f"{side}HME")
        wjc = mid(f"{side}RSP", f"{side}USP")
        q = unit(sjc - ejc)
        r = square(q, (g(f"{side}HLE") - g(f"{side}HME")) * sg)
        T[f"{name}Arm"] = frame(np.cross(q, r), -r, q)
        J[f"{name}Arm"] = sjc
        q = unit(ejc - wjc)
        r = square(q, (g(f"{side}RSP") - g(f"{side}USP")) * sg)
        T[f"{name}ForeArm"] = frame(np.cross(q, r), -r, q)
        T[f"{name}Hand"] = T[f"{name}ForeArm"]
        J[f"{name}ForeArm"] = ejc
        J[f"{name}Hand"] = wjc
        E[f"{name}Hand"] = wjc - q * 80.0
        if f"{side}CAR" in m:
            car = g(f"{side}CAR")
            hq = unit(wjc - car)
            hr = square(hq, (g(f"{side}RSP") - g(f"{side}USP")) * sg)
            T[f"{name}Hand"] = frame(np.cross(hq, hr), -hr, hq)
            E[f"{name}Hand"] = car - hq * 40.0
    ok = np.ones(len(J["Hips"]), dtype=bool)
    for v in list(T.values()) + list(J.values()) + list(E.values()):
        ok &= np.isfinite(v.reshape(len(v), -1)).all(1)
    return T, J, E, ok


def activity(job):
    d, out_dir, src = job
    subject, act = d.split(os.sep)[-2:]
    try:
        trials = []
        for kind in ("Tpose", "Trial"):
            path = os.path.join(d, kind, "marker.csv")
            if kind == "Tpose" and not os.path.exists(path):
                continue
            m, rate = read_csv(path)
            T, J, E, ok = bones(m)
            trials.append({"stem": None if kind == "Tpose" else f"{subject}-{act}", "T": T, "J": J, "E": E,
                           "rate": rate, "ok": ok})
    except (FileNotFoundError, KeyError, ValueError) as e:
        return [f"{subject}-{act}: unreadable ({e})"]
    # The rest: the T-pose recording's frame nearest its middle with every bone; where it has none
    # (a marker unseen through it), the trial's first frame with every bone (each starts standing).
    okr = np.flatnonzero(trials[0]["ok"]) if trials[0]["stem"] is None else np.array([], dtype=int)
    if len(okr):
        rest = (0, int(okr[np.argmin(np.abs(okr - len(trials[0]["ok"]) // 2))]))
    else:
        trials = [t for t in trials if t["stem"] is not None]
        okt = np.flatnonzero(trials[0]["ok"])
        if len(okt) == 0:
            return [f"{subject}-{act}: no frame with every bone"]
        rest = (0, int(okt[0]))
    return write(trials, rest, out_dir, 1)


def pushes_subject(job):
    """One person of the push-recovery set (`S13`: its blocks `S13_NI` and `S13_SI`, a C3D file a
    push): each push's trial at 100 frames a second (each 2nd of 200), all at rest in its first
    trial's first frame with every bone (each trial starts standing still, feet side by side)."""
    from accad_c3d import c3d
    files, out_dir = job
    trials = []
    for f in files:
        try:
            labels, pts, rate = c3d(f)
        except Exception as e:  # noqa: BLE001
            print(f"pushes: {os.path.basename(f)}: unreadable ({e})", flush=True)
            continue
        m = {}
        for i, l in enumerate(labels):
            m.setdefault(l, pts[:, i])
        try:
            T, J, E, ok = bones(m, NAMES["pushes"])
        except KeyError as e:
            print(f"pushes: {os.path.basename(f)}: no landmark {e}", flush=True)
            continue
        block, push = f.split(os.sep)[-3], f.split(os.sep)[-2]
        trials.append({"stem": f"{block}-{push}", "T": T, "J": J, "E": E, "rate": rate, "ok": ok})
    if not trials:
        return []
    okt = np.flatnonzero(trials[0]["ok"])
    if len(okt) == 0:
        return [f"{trials[0]['stem']}: no frame with every bone"]
    return write(trials, (0, int(okt[0])), out_dir, 2)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("source", choices=["multiact", "pushes"])
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--only", default="")
    a = p.parse_args()
    base = os.path.join(ROOT, ".movement", "capture", a.source)
    out_dir = os.path.join(base, "bvh")
    if a.source == "pushes":
        by = {}
        for f in sorted(glob.glob(os.path.join(base, "x", "*", "S*_*", "*", "*.c3d"))):
            subject = f.split(os.sep)[-3].split("_")[0]
            if not a.only or a.only in f:
                by.setdefault(subject, []).append(f)
        jobs, fn = [(v, out_dir) for k, v in sorted(by.items())], pushes_subject
        print(f"{a.source}: {len(jobs)} people", flush=True)
    else:
        jobs = [(d, out_dir, a.source) for d in sorted(glob.glob(os.path.join(base, "x", "*", "*")))
                if os.path.isdir(os.path.join(d, "Trial")) and (not a.only or a.only in d)]
        fn = activity
        print(f"{a.source}: {len(jobs)} activities", flush=True)
    with mp.Pool(a.workers) as pool:
        for lines in pool.imap_unordered(fn, jobs):
            for line in lines:
                print(f"{a.source}: {line}", flush=True)


if __name__ == "__main__":
    main()
