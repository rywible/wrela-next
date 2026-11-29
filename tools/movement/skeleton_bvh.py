"""A capture's bones as a BVH file the capture reads with ACCAD's map of bones (`tools/movement/
capture`): what a source's converter gives (each bone's frame, its joint's centre and its end where it
has no child, at each frame of each trial, in a space with z up, mm) written with a rest that is a
pose of its own (a T-pose), each bone's offset the median of its joint's place in its parent's frame.

Used by `karate_c3d.py` (Plug-in Gait's segments) and `landmarks_bvh.py` (segments built from
anatomical markers). Each bone's frame is a 3 x 3 rotation whose columns are its anterior, left and
proximal axes.
"""
import os

import numpy as np

# The BVH's bones: name and parent (ACCAD's names, so the capture's map of ACCAD holds).
BONES = [
    ("Hips", None), ("ToSpine", "Hips"), ("Spine", "ToSpine"), ("Spine1", "Spine"), ("Neck", "Spine1"),
    ("Head", "Neck"),
    ("LeftShoulder", "Spine1"), ("LeftArm", "LeftShoulder"), ("LeftForeArm", "LeftArm"), ("LeftHand", "LeftForeArm"),
    ("RightShoulder", "Spine1"), ("RightArm", "RightShoulder"), ("RightForeArm", "RightArm"),
    ("RightHand", "RightForeArm"),
    ("LeftUpLeg", "Hips"), ("LeftLeg", "LeftUpLeg"), ("LeftFoot", "LeftLeg"), ("LeftToeBase", "LeftFoot"),
    ("RightUpLeg", "Hips"), ("RightLeg", "RightUpLeg"), ("RightFoot", "RightLeg"), ("RightToeBase", "RightFoot"),
]
PARENT = dict(BONES)
ENDS = ("Head", "LeftHand", "RightHand", "LeftToeBase", "RightToeBase")


def euler_zxy(M):
    """The angles (degrees) z, x, y of rotations M (... x 3 x 3) as Rz(a) Rx(b) Ry(c)."""
    b = np.arcsin(np.clip(M[..., 2, 1], -1.0, 1.0))
    a = np.arctan2(-M[..., 0, 1], M[..., 1, 1])
    c = np.arctan2(-M[..., 2, 0], M[..., 2, 2])
    return np.degrees(np.stack([a, b, c], -1))


def half(M):
    """The rotations halfway from none to M (... x 3 x 3), by their axis and angle."""
    ang = np.arccos(np.clip((np.trace(M, axis1=-2, axis2=-1) - 1.0) / 2.0, -1.0, 1.0))
    ax = np.stack([M[..., 2, 1] - M[..., 1, 2], M[..., 0, 2] - M[..., 2, 0], M[..., 1, 0] - M[..., 0, 1]], -1)
    n = np.linalg.norm(ax, axis=-1, keepdims=True)
    ax = np.where(n > 1e-9, ax / np.maximum(n, 1e-9), np.array([1.0, 0.0, 0.0]))
    t = ang[..., None, None] / 2.0
    x, y, z = ax[..., 0, None, None], ax[..., 1, None, None], ax[..., 2, None, None]
    c, s, C = np.cos(t), np.sin(t), 1 - np.cos(t)
    return np.concatenate([
        np.concatenate([c + x * x * C, x * y * C - z * s, x * z * C + y * s], -1),
        np.concatenate([y * x * C + z * s, c + y * y * C, y * z * C - x * s], -1),
        np.concatenate([z * x * C - y * s, z * y * C + x * s, c + z * z * C], -1)], -2)


def frame(anterior, left, proximal):
    """The nearest rotation (frames x 3 x 3) to the axes given (each frames x 3)."""
    m = np.stack([anterior, left, proximal], -1)
    bad = ~np.isfinite(m).all((1, 2))
    m = np.where(bad[:, None, None], np.eye(3), m)
    u, _, vt = np.linalg.svd(m)
    return u @ vt


def write(trials, rest, out_dir, step=1):
    """Each trial of `trials` (dicts: `stem`, `T` and `J` each bone's frame and joint, `E` each end,
    `rate`, `ok` its frames with every bone) as `out_dir/STEM.bvh` at each `step`th frame, at rest
    in `rest` (a trial's index and a frame's): the world turned about the vertical alone to face +z
    with +x on the left, y up, so the floor stays level. Returns a line a trial."""
    ti, fi = rest
    T0 = {k: v[fi] for k, v in trials[ti]["T"].items()}
    J0 = {k: v[fi] for k, v in trials[ti]["J"].items()}
    a = T0["Hips"][:, 0]
    yaw = np.arctan2(a[0], -a[1])
    c, s = np.cos(yaw), np.sin(yaw)
    turn = np.array([[c, s, 0.0], [-s, c, 0.0], [0.0, 0.0, 1.0]])  # the rest's anterior to -y
    swap = np.array([[1.0, 0, 0], [0, 0, 1.0], [0, -1.0, 0]])  # (x left, y back, z up) to (left, up, forward)
    M = swap @ turn
    # Each bone's offset: its joint's place in its parent's frame, the median over every trial's
    # frames, set in the rest; each end's in its own bone's.
    offs, end_offs = {}, {}
    for name, parent in BONES:
        if parent is None:
            offs[name] = np.zeros(3)
            continue
        local = np.concatenate([np.einsum("fji,fj->fi", t["T"][parent][t["ok"]],
                                          t["J"][name][t["ok"]] - t["J"][parent][t["ok"]]) for t in trials])
        offs[name] = M @ T0[parent] @ np.median(local, axis=0) / 10.0
    for k in ENDS:
        local = np.concatenate([np.einsum("fji,fj->fi", t["T"][k][t["ok"]], t["E"][k][t["ok"]] - t["J"][k][t["ok"]])
                                for t in trials])
        end_offs[k] = M @ T0[k] @ np.median(local, axis=0) / 10.0
    children = {}
    for name, parent in BONES:
        children.setdefault(parent, []).append(name)
    head = ["HIERARCHY\n"]
    order = []

    def bone(name, depth):
        order.append(name)
        ind = "  " * depth
        head.append(f"{ind}{'ROOT' if depth == 0 else 'JOINT'} {name}\n{ind}{{\n")
        o = offs[name]
        head.append(f"{ind}  OFFSET {o[0]:.4f} {o[1]:.4f} {o[2]:.4f}\n")
        ch = "Xposition Yposition Zposition Zrotation Xrotation Yrotation" if depth == 0 else "Zrotation Xrotation Yrotation"
        head.append(f"{ind}  CHANNELS {6 if depth == 0 else 3} {ch}\n")
        for k in children.get(name, []):
            bone(k, depth + 1)
        if name in end_offs:
            e = end_offs[name]
            head.append(f"{ind}  End Site\n{ind}  {{\n{ind}    OFFSET {e[0]:.4f} {e[1]:.4f} {e[2]:.4f}\n{ind}  }}\n")
        head.append(f"{ind}}}\n")
    bone("Hips", 0)
    out = []
    os.makedirs(out_dir, exist_ok=True)
    for t in trials:
        if t["stem"] is None:  # a trial for the offsets and the rest alone (a T-pose's recording)
            continue
        sel = np.arange(0, len(t["ok"]), step)
        sel = sel[t["ok"][sel]]
        if len(sel) < 30:
            out.append(f"{t['stem']}: {len(sel)} frames with every bone, left out")
            continue
        # Each bone's turn from its rest in the BVH's space, M T(f) T(rest)^-1 M^-1, in its parent's.
        G = {k: M @ t["T"][k][sel] @ T0[k].T @ M.T for k in order}
        rows = [(M @ t["J"]["Hips"][sel].T).T / 10.0]
        for name in order:
            p = PARENT[name]
            rows.append(euler_zxy(G[name] if p is None else np.einsum("fji,fjk->fik", G[p], G[name])))
        data = np.concatenate(rows, 1)
        with open(os.path.join(out_dir, f"{t['stem']}.bvh"), "w") as fh:
            fh.writelines(head)
            fh.write(f"MOTION\nFrames:\t{len(data)}\nFrame Time:\t{step / t['rate']:.7f}\n")
            for r in data:
                fh.write(" ".join(f"{v:.4f}" for v in r) + "\n")
        out.append(f"{t['stem']}: {len(data)} frames at {t['rate'] / step:.0f} a second")
    return out
