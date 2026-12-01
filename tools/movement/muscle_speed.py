"""L4 simulator speed benchmark: Hill-type muscles vs torque servos (docs/plans/bodies-and-movement.md,
section 10c step 2 & 3).

Converts the exported MuJoCo XML (`--model human.xml` or `hound.xml`) in memory into two actuator
configurations on the exact same skeleton:
1. `torque`: the declared `<position>` torque servos (baseline).
2. `muscle`: agonist + antagonist MuJoCo Hill-type `<muscle>` actuators (2 per DOF, 1st-order
   neural activation dynamics, Hill force-length-velocity curves, `forcerange` / `force` matched
   to the joint's cross-section strength).

Measures steady-state bodies/sec at 4,096 worlds on GPU (or `--worlds N` on CPU) and reports the
speed ratio (`torque_fps / muscle_fps`) to decide section 10c step 3 (within 3x -> muscles; slower
-> cross-section torques).
"""

import argparse
import json
import os
import sys
import tempfile
import time
import xml.etree.ElementTree as ET

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runlib  # noqa: E402
import track  # noqa: E402


def make_muscle_xml(src_path, dst_path):
    """Rewrites `<actuator>` of `src_path` from `<position>` servos to agonist+antagonist Hill-type
    `<muscle>` actuators (`gear = +lever` and `-lever`, `force = strength / lever`) so every DOF is
    driven by a realistic opposing muscle pair."""
    tree = ET.parse(src_path)
    root = tree.getroot()
    act = root.find("actuator")
    if act is None:
        raise ValueError(f"no <actuator> in {src_path}")
    positions = list(act.findall("position"))
    act.clear()
    lever = 0.045  # typical moment arm (m)
    for pos in positions:
        jnt = pos.attrib["joint"]
        fr = [float(x) for x in pos.attrib.get("forcerange", "-50 50").split()]
        st = max(abs(fr[0]), abs(fr[1]), 1.0)
        f_max = st / lever
        for tag, sign in (("ag", 1.0), ("ant", -1.0)):
            ET.SubElement(act, "muscle", {
                "name": f"{jnt}_{tag}",
                "joint": jnt,
                "gear": f"{sign * lever:.5f}",
                "force": f"{f_max:.2f}",
                "timeconst": "0.01 0.04",
                "range": "0.75 1.05",
                "lmin": "0.5",
                "lmax": "1.6",
                "vmax": "1.5",
                "fpmax": "1.3",
                "fvmax": "1.2",
            })
    tree.write(dst_path)
    return len(positions), len(positions) * 2


def bench_model(xml_path, worlds, frames, substeps, dev):
    torch, mujoco, wp, mjw = track.torch, track.mujoco, track.wp, track.mjw
    mjm = mujoco.MjModel.from_xml_path(xml_path)
    mjd = mujoco.MjData(mjm)
    mujoco.mj_forward(mjm, mjd)
    nconmax = max(64, 2 * mjm.ngeom)
    njmax = 4 * nconmax + mjm.njnt
    m = mjw.put_model(mjm)
    d = mjw.put_data(mjm, mjd, nworld=worlds, nconmax=nconmax, njmax=njmax, njmax_nnz=njmax * mjm.nv)
    ctrl = wp.to_torch(d.ctrl)
    nu = mjm.nu
    # Warm up (compiles Warp kernels + CUDA graph).
    for _ in range(5):
        ctrl.uniform_(0.0, 0.3)
        for _ in range(substeps):
            mjw.step(m, d)
    if dev == "cuda":
        torch.cuda.synchronize()
    t0 = time.perf_counter()
    for _ in range(frames):
        ctrl.uniform_(0.0, 0.3)
        for _ in range(substeps):
            mjw.step(m, d)
    if dev == "cuda":
        torch.cuda.synchronize()
    dt = time.perf_counter() - t0
    fps = (worlds * frames) / max(dt, 1e-9)
    return {"nu": nu, "worlds": worlds, "frames": frames, "substeps": substeps,
            "seconds": dt, "bodies_per_sec": fps}


def main():
    run = runlib.Run()
    track.load_packages()
    torch, wp = track.torch, track.wp
    p = argparse.ArgumentParser()
    p.add_argument("--model", default="human.xml")
    p.add_argument("--worlds", type=int, default=4096)
    p.add_argument("--frames", type=int, default=120)
    p.add_argument("--substeps", type=int, default=8)
    a = p.parse_args(run.args)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    wp.init()
    with tempfile.NamedTemporaryFile(suffix="_muscles.xml", delete=False) as tf:
        muscle_xml = tf.name
    try:
        n_pos, n_mus = make_muscle_xml(a.model, muscle_xml)
        print(f"muscle_speed: {a.model} ({n_pos} servos -> {n_mus} Hill muscles), "
              f"{a.worlds} worlds x {a.frames} frames ({a.substeps} substeps) on {dev}", flush=True)
        with wp.ScopedDevice("cuda:0" if dev == "cuda" else "cpu"):
            r_tq = bench_model(a.model, a.worlds, a.frames, a.substeps, dev)
            print(f"  torque: {r_tq['bodies_per_sec']:.0f} bodies/s ({r_tq['seconds']:.2f} s, nu={r_tq['nu']})",
                  flush=True)
            r_mu = bench_model(muscle_xml, a.worlds, a.frames, a.substeps, dev)
            print(f"  muscle: {r_mu['bodies_per_sec']:.0f} bodies/s ({r_mu['seconds']:.2f} s, nu={r_mu['nu']})",
                  flush=True)
        slowdown = r_tq["bodies_per_sec"] / max(r_mu["bodies_per_sec"], 1e-6)
        decision = "muscles" if slowdown <= 3.0 else "torques"
        print(f"muscle_speed: slowdown={slowdown:.2f}x -> decision={decision} (threshold 3.0x)", flush=True)
        run.finish({"torque": r_tq, "muscle": r_mu, "slowdown": slowdown, "decision": decision})
    finally:
        if os.path.exists(muscle_xml):
            os.remove(muscle_xml)


if __name__ == "__main__":
    main()
