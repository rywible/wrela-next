"""The check of the clips a tracker is given (docs/plans/bodies-and-movement.md, phase 2's and
phase 4's gate before any training): each packed clip looked at as a body in the simulator's
world, before a GPU is asked to follow it. A clip the capture's fit got wrong is found here in
seconds, not as a fall after hours.

    python3 tools/movement/refs_check.py MODEL REFS [--poses .movement/poses] [--list]

For each clip of REFS (tools/movement/pack_refs.py), with the model's kinematics:

- `in the floor`: its lowest point more than 10 mm under the floor in its first frame, or more
  than 30 mm under it in any of each second frame;
- `unbalanced`: still outside its support for longer than a body so placed stays still (`held`,
  the export's rule for a clip held up by what the simulator has not: a clip the export let
  through and this finds is one its parts in the simulator's model (capsules and spheres) hold
  up less than the body's own do). Until 2026-11-28: its centre of mass more than 50 mm outside
  the hull of the parts' ends' centres in three tenths of the frames its root was slow, which
  called a hop's flight and a stance on the feet's edges unbalanced;
- `far from its capture`: its record's mapped joints that are aimed at places (the pelvis, the
  elbows, the hands, the feet and the toes: its `aimed_mm`) more than 60 mm from them on average
  (`--poses`: the import's records; the export leaves such a clip out).

It prints the share of clips with each fault, by source, and with `--list` each faulty clip, and
ends 1 if more than 5% of the clips of any source have a fault.
"""
import json
import multiprocessing as mp
import os
import sys

import mujoco
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import falls  # noqa: E402

STEP = 2
AIMED = ("Hips", "Hand", "Wrist", "ForeArm", "Elbow", "Foot", "Ankle", "ToeBase", "Toe")


def outside(pts, p):
    """How far `p` is outside the convex hull of `pts` (0 inside)."""
    pts = sorted(set(map(tuple, np.round(pts, 5))))
    if not pts:
        return 1.0e9
    if len(pts) < 3:
        a, b = np.array(pts[0]), np.array(pts[-1])
        ab = b - a
        t = np.clip(np.dot(p - a, ab) / max(np.dot(ab, ab), 1e-12), 0, 1)
        return float(np.linalg.norm(p - (a + ab * t)))

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for q in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], q) <= 0:
            lower.pop()
        lower.append(q)
    for q in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], q) <= 0:
            upper.pop()
        upper.append(q)
    h = [np.array(x) for x in lower[:-1] + upper[:-1]]
    inside, near = True, 1.0e9
    for i in range(len(h)):
        a, b = h[i], h[(i + 1) % len(h)]
        if cross(a, b, p) < 0:
            inside = False
        ab = b - a
        t = np.clip(np.dot(p - a, ab) / max(np.dot(ab, ab), 1e-12), 0, 1)
        near = min(near, float(np.linalg.norm(p - (a + ab * t))))
    return 0.0 if inside else near


def support(m, d):
    """The body's lowest point, and how far its centre of mass is outside what holds it up: the
    hull of the patches its colliding parts' ends within 30 mm of the floor press on it (each a
    disc of the end's radius, as `tools/movement/bodies`' `held`), or -1 where nothing touches."""
    low = falls.lowest(m, d)
    pts = []
    for g in range(m.ngeom):
        if m.geom_contype[g] == 0 or m.geom_type[g] not in (2, 3):
            continue
        c, r = d.geom_xpos[g], m.geom_size[g][0]
        ends = [c]
        if m.geom_type[g] == 3:
            ax = d.geom_xmat[g].reshape(3, 3)[:, 2]
            ends = [c - ax * m.geom_size[g][1], c + ax * m.geom_size[g][1]]
        for e in ends:
            if e[1] - r < 0.03:
                for t in np.arange(8) * (np.pi / 4):
                    pts.append([e[0] + r * np.cos(t), e[2] + r * np.sin(t)])
    if not pts:
        return low, -1.0
    com = d.subtree_com[1]
    return low, outside(np.array(pts), np.array([com[0], com[2]]))


def held(com, segs, out, rate):
    """The longest still stretch of a clip outside its support over the time a body so placed
    stays still (`tools/movement/bodies`' `held`: still is its centre of mass under 0.25 m/s along
    the ground, each segment under 1 m/s, something touching the floor; outside, more than 30 mm
    past it; a body at rest that far past its support at height h passes 0.25 m/s after
    tau asinh(0.25 tau / 0.03), tau = sqrt(h / g)), from frames `rate` a second."""
    worst, run, height = 0.0, 0, 0.0
    for f in range(1, len(com) - 1):
        v = np.linalg.norm((com[f + 1, [0, 2]] - com[f - 1, [0, 2]]) * 0.5 * rate)
        fastest = np.linalg.norm((segs[f + 1] - segs[f - 1]) * 0.5 * rate, axis=1).max()
        if not (out[f] > 0.03 and v < 0.25 and fastest < 1.0):
            run, height = 0, 0.0
            continue
        run += 1
        height += com[f, 1]
        tau = np.sqrt(max(height / run, 0.05) / 9.81)
        worst = max(worst, run / rate / (tau * np.arcsinh(0.25 * tau / 0.03)))
    return worst


REFS = None


def looked(job):
    """Of each clip of `job` (the model, the poses' root, the clips' names): its lowest point in
    its first frame and at its deepest, how long it is held still outside its support (`held`),
    and its record's `aimed_mm`."""
    model, poses, names = job
    h, q = REFS
    m = mujoco.MjModel.from_xml_path(model)
    d = mujoco.MjData(m)
    where = {n: (s, l) for n, s, l in zip(h["names"], h["starts"], h["lengths"])}
    out_rows = []
    for name in names:
        s, n = where[name]
        deepest = first_low = 0.0
        com, segs, out = [], [], []
        for f in range(0, n, STEP):
            d.qpos[:] = q[s + f]
            mujoco.mj_kinematics(m, d)
            mujoco.mj_comPos(m, d)
            low, o = support(m, d)
            if f == 0:
                first_low = low
            deepest = min(deepest, low)
            com.append(d.subtree_com[1].copy())
            segs.append(d.xpos[1:].copy())
            out.append(o)
        ratio = held(np.array(com), np.array(segs), out, h["rate"] / STEP)
        aimed = -1.0
        rec = os.path.join(poses, "human", f"{name}.json")
        if os.path.exists(rec):
            r = json.load(open(rec))
            by = r.get("joint_mm_by_bone")
            if "aimed_mm" in r:
                aimed = float(r["aimed_mm"])
            elif by:
                v = [x for k, x in by.items() if k.endswith(AIMED)]
                aimed = float(np.mean(v)) if v else -1.0
        out_rows.append((name, first_low, deepest, ratio, aimed))
    return out_rows


def main():
    global REFS
    model, refs = sys.argv[1], sys.argv[2]
    poses = sys.argv[sys.argv.index("--poses") + 1] if "--poses" in sys.argv else ".movement/poses"
    h, raw = falls.packed(refs, b"WRFS")
    REFS = (h, np.frombuffer(raw, "<f4").reshape(-1, h["nq"]))
    # Each of 8 helpers a share of the clips (forked: the frames shared, not copied): one alone
    # took 76 min over the whole import's 5.3 million frames.
    k = 8
    names = h["names"]
    with mp.get_context("fork").Pool(k) as pool:
        parts = pool.map(looked, [(model, poses, names[i::k]) for i in range(k)])
    seen = {r[0]: r for part in parts for r in part}
    faults, total, rows = {}, {}, []
    for name in names:
        _, first_low, deepest, ratio, aimed = seen[name]
        src = name.split("/")[0]
        total[src] = total.get(src, 0) + 1
        mine = []
        if first_low < -0.01 or deepest < -0.03:
            mine.append("in the floor")
        if ratio > 1.0:
            mine.append("unbalanced")
        if aimed > 60.0:
            mine.append("far from its capture")
        for f in mine:
            faults.setdefault(src, {})
            faults[src][f] = faults[src].get(f, 0) + 1
        if mine:
            faults.setdefault(src, {})
            faults[src]["any"] = faults[src].get("any", 0) + 1
            rows.append(f"refs: {name}: {', '.join(mine)} (first frame's lowest {1000 * first_low:.0f} mm, deepest "
                        f"{1000 * deepest:.0f} mm, still outside its support {ratio:.1f} times as long as a body can be, aimed joints {aimed:.0f} mm)")
    bad = False
    for src in sorted(total):
        f = faults.get(src, {})
        share = f.get("any", 0) / total[src]
        bad = bad or share > 0.05
        print(f"refs: {src}: {f.get('any', 0)} of {total[src]} clips with a fault ({100 * share:.1f}%): "
              + ", ".join(f"{k} {v}" for k, v in sorted(f.items()) if k != "any"))
    if "--list" in sys.argv:
        for r in rows:
            print(r)
    print("refs: " + ("more than 5% of a source's clips have a fault" if bad else "ok"))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
