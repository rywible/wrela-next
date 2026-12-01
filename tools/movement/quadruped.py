"""Capture-free energy-per-metre locomotion & non-flat terrain training (docs/plans/bodies-and-movement.md,
phase 6 steps 3–8).

General across ANY body declared with `engine::body` and exported to MuJoCo XML (anatomical hound,
rat/bird validation body, or human on slopes/steps/rough ground). Zero per-body terms in the
objective:
- Velocity & heading tracking across a full speed range parameterized by Froude number
  `Fr = v² / (g * h_leg)` up to `--max-froude` (default 2.2: spans walk Fr < 0.5, trot 0.5–1.5,
  gallop >= 1.5; Alexander & Jayes 1983).
- Energy per metre (Cost of Transport): mechanical work `|tau * qdot|` + isometric maintenance
  `c_iso * |tau|`, encouraging natural low-energy gaits and spontaneous gait transitions.
- Muscle activation lag (30 ms), action-rate smoothness, and anatomical range limits.
- Optional non-flat terrain (`--terrain flat|slopes|steps|rough`): tilted gravity slopes + MuJoCo
  procedural heightfield (`<hfield>`).

Evaluates across a Froude speed sweep at the end, reporting duty factor, mechanical COT, speed
tracking error, and fall rate per speed, and writes `played.bin` (`WFLT`) for `tools/movement/judge`,
`tools/movement/film`, and `tools/movement/solve.py`.
"""

import argparse
import io
import json
import math
import os
import struct
import sys
import tempfile
import time
import xml.etree.ElementTree as ET
import zlib

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runlib  # noqa: E402
import track  # noqa: E402

torch = mujoco = wp = mjw = None
_SPINAL_REFLEX_KERNEL = None


def _get_spinal_reflex_kernel():
    """240 Hz per-substep spinal muscle-spindle stretch reflex (Feldman 1986 λ-model)
    compiled once as a Warp kernel so it captures directly inside the CUDA graph."""
    global _SPINAL_REFLEX_KERNEL
    if _SPINAL_REFLEX_KERNEL is None:
        @wp.kernel
        def _spinal_reflex(
            q_des: wp.array2d(dtype=float),
            qpos: wp.array2d(dtype=float),
            qvel: wp.array2d(dtype=float),
            mus_jnt: wp.array(dtype=int),
            jnt_qadr: wp.array(dtype=int),
            jnt_vadr: wp.array(dtype=int),
            mus_sgn: wp.array(dtype=float),
            ctrl: wp.array2d(dtype=float),
            kp: float,
            kd: float,
        ):
            w, m = wp.tid()
            err = q_des[w, mus_jnt[m]] - qpos[w, jnt_qadr[m]]
            vel = qvel[w, jnt_vadr[m]]
            u = -mus_sgn[m] * (kp * err - kd * vel)
            ctrl[w, m] = wp.clamp(u, 0.0, 1.0)
        _SPINAL_REFLEX_KERNEL = _spinal_reflex
    return _SPINAL_REFLEX_KERNEL


def build_terrain_xml(src_path, terrain, seed=42, muscles=False):
    """Returns `(xml_path, cleanup_paths, hfield_info)` with procedural terrain
    (`flat`, `slopes`, `steps`, `rough`) and optional Hill-type agonist-antagonist `<muscle>`
    actuators (section 10c: 0.962x L4 speed vs torque servos)."""
    cleanup = []
    hfield_info = None
    if terrain in ("flat", "slopes") and not muscles:
        return src_path, None, None
    tree = ET.parse(src_path)
    root = tree.getroot()
    if terrain not in ("flat", "slopes"):
        # Build a 64x64 procedural heightfield (24 m x 24 m) in a temporary XML copy.
        rng = np.random.default_rng(seed)
        n = 64
        span = 12.0
        xs = np.linspace(-span, span, n)
        zs = np.linspace(-span, span, n)
        X, Z = np.meshgrid(xs, zs)
        if terrain == "steps":
            # Gentle stairs along +z (10 cm rise, 0.50 m tread, flat start pad around origin).
            dist = np.maximum(np.abs(Z) - 1.5, 0.0)
            H = np.floor(dist / 0.50) * 0.10
            H = np.minimum(H, 0.80)
        else:
            # Smooth multi-frequency undulating rough ground (max amplitude ~0.16 m, flat start pad).
            r2 = np.clip((X * X + Z * Z - 1.0) / 4.0, 0.0, 1.0)
            H = r2 * (
                0.08 * np.sin(0.65 * X + 0.3) * np.cos(0.55 * Z - 0.2)
                + 0.045 * np.sin(1.4 * X - 1.1 * Z)
                + 0.02 * rng.normal(size=(n, n))
            )
            H = 0.5 * H + 0.125 * (np.roll(H, 1, 0) + np.roll(H, -1, 0) + np.roll(H, 1, 1) + np.roll(H, -1, 1))
            H = np.maximum(H - H.min(), 0.0)
        h_max = max(float(H.max()), 1e-3)
        H_norm = (H / h_max).astype(np.float32)
        asset = root.find("asset")
        if asset is None:
            asset = ET.SubElement(root, "asset")
        hf_file = tempfile.NamedTemporaryFile(suffix=".bin", delete=False)
        hf_file.write(struct.pack("<ii", n, n))
        hf_file.write(H_norm.tobytes())
        hf_file.close()
        cleanup.append(hf_file.name)
        ET.SubElement(asset, "hfield", {
            "name": "terrain_hf",
            "file": hf_file.name,
            "size": f"{span:.1f} {span:.1f} {h_max:.4f} 0.1",
        })
        wb = root.find("worldbody")
        for g in list(wb.findall("geom")):
            if g.attrib.get("name") == "floor":
                g.attrib["type"] = "hfield"
                g.attrib["hfield"] = "terrain_hf"
                g.attrib.pop("size", None)
                g.attrib["pos"] = "0 0 0"
                # MuJoCo hfield elevation is along local +z; rotate -90 deg about x so elevation is +y!
                g.attrib["quat"] = "0.7071068 -0.7071068 0 0"
                g.attrib.pop("zaxis", None)
        hfield_info = (H.astype(np.float32), span)
    if muscles:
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
                    "timeconst": "0.015 0.05",
                    "range": "0.75 1.05",
                    "lmin": "0.5",
                    "lmax": "1.6",
                    "vmax": "1.5",
                    "fpmax": "1.3",
                    "fvmax": "1.2",
                })
    xml_file = tempfile.NamedTemporaryFile(suffix=f"_{terrain}{'_m' if muscles else ''}.xml", delete=False)
    xml_file.close()
    tree.write(xml_file.name)
    cleanup.append(xml_file.name)
    return xml_file.name, tuple(cleanup), hfield_info


class BodySim:
    """Capture-free batched MuJoCo Warp simulator for any exported body declaration."""

    def __init__(self, xml_path, worlds, dev, substeps, gen, rate=30.0, activation_ms=30.0, hfield=None):
        self.mjm = mujoco.MjModel.from_xml_path(xml_path)
        self.hf_grid = torch.tensor(hfield[0], device=dev, dtype=torch.float32) if hfield is not None else None
        self.hf_span = float(hfield[1]) if hfield is not None else 12.0
        mjd = mujoco.MjData(self.mjm)
        mujoco.mj_forward(self.mjm, mjd)
        self.rest_qpos = torch.tensor(mjd.qpos, device=dev, dtype=torch.float32)
        self.root_h = float(mjd.qpos[1])
        self.total_mass = float(self.mjm.body_mass[1:].sum())
        nconmax = max(64, 2 * self.mjm.ngeom)
        njmax = 4 * nconmax + self.mjm.njnt
        self.m = mjw.put_model(self.mjm)
        self.d = mjw.put_data(self.mjm, mjd, nworld=worlds, nconmax=nconmax, njmax=njmax,
                              njmax_nnz=njmax * self.mjm.nv)
        self.n, self.dev, self.gen = worlds, dev, gen
        self.rate = rate
        self.substeps = substeps or max(1, int(round(1.0 / (rate * self.mjm.opt.timestep))))
        self.activation_ms = activation_ms
        self.qpos = wp.to_torch(self.d.qpos)
        self.qvel = wp.to_torch(self.d.qvel)
        self.ctrl = wp.to_torch(self.d.ctrl)
        self.xpos = wp.to_torch(self.d.xpos)
        self.xquat = wp.to_torch(self.d.xquat)
        self.geom_xpos = wp.to_torch(self.d.geom_xpos)
        self.warm = wp.to_torch(self.d.qacc_warmstart)
        self.nq, self.nv, self.nu = self.mjm.nq, self.mjm.nv, self.mjm.nu
        self.muscles = self.mjm.na > 0
        self.act_state = wp.to_torch(self.d.act) if self.muscles else None
        self.act_force = wp.to_torch(self.d.actuator_force) if self.muscles else None
        self.act_gear = torch.tensor(self.mjm.actuator_gear[:, 0], device=dev, dtype=torch.float32)
        self.active = torch.tensor(
            [b for b in range(1, self.mjm.nbody) if self.mjm.body_jntnum[b] > 0],
            device=dev, dtype=torch.long,
        )
        # Joint limits & strengths for DOFs (`nq - 7`) and actuators (`nu`).
        dof_ids = np.arange(1, self.mjm.njnt)
        self.dof_lo = torch.tensor(self.mjm.jnt_range[dof_ids, 0], device=dev, dtype=torch.float32)
        self.dof_hi = torch.tensor(self.mjm.jnt_range[dof_ids, 1], device=dev, dtype=torch.float32)
        self.dof_half = 0.5 * (self.dof_hi - self.dof_lo)
        jnt_ids = self.mjm.actuator_trnid[:, 0]
        self.jnt_lo = torch.tensor(self.mjm.jnt_range[jnt_ids, 0], device=dev, dtype=torch.float32)
        self.jnt_hi = torch.tensor(self.mjm.jnt_range[jnt_ids, 1], device=dev, dtype=torch.float32)
        self.mid = 0.5 * (self.jnt_lo + self.jnt_hi)
        self.half = 0.5 * (self.jnt_hi - self.jnt_lo)
        # Center torque actions around rest_qpos (0) so a zero-initialized policy stands upright on all
        # limbs at step 0 instead of collapsing to asymmetric joint-range midpoints!
        self.rest_jnt = self.rest_qpos[7:].clone()
        self.act_scale = torch.maximum((self.dof_hi - self.rest_jnt).abs(), (self.rest_jnt - self.dof_lo).abs()).clamp(min=1e-3)
        self.kp = torch.tensor(self.mjm.actuator_gainprm[:, 0], device=dev, dtype=torch.float32)
        self.kv = torch.tensor(-self.mjm.actuator_biasprm[:, 2], device=dev, dtype=torch.float32)
        self.fmax = torch.tensor(self.mjm.actuator_forcerange[:, 1], device=dev, dtype=torch.float32)
        # Identify terminal foot/paw bodies (lowest articulated bodies within 18% of root height).
        ys = np.array([mjd.xpos[b, 1] for b in range(1, self.mjm.nbody)])
        foot_h = max(0.015, 0.18 * self.root_h)
        self.feet = torch.tensor(
            [b for b in range(1, self.mjm.nbody) if mjd.xpos[b, 1] < foot_h and self.mjm.body_jntnum[b] > 0],
            device=dev, dtype=torch.long,
        )
        if self.feet.numel() == 0:
            low_idx = np.argsort(ys)[:4] + 1
            self.feet = torch.tensor(low_idx, device=dev, dtype=torch.long)
        # Identify trunk/head/proximal-limb bodies whose rest height > 50% of root height so
        # pitching onto the chest, head, or elbows terminates immediately as a fall (body-agnostic!).
        trunk_idx = [b for b in range(1, self.mjm.nbody) if float(mjd.xpos[b, 1]) > 0.50 * self.root_h]
        self.trunk_bodies = torch.tensor(trunk_idx or [1], device=dev, dtype=torch.long)
        self.trunk_rest_y = torch.tensor([float(mjd.xpos[b, 1]) for b in (trunk_idx or [1])], device=dev, dtype=torch.float32)
        # Effective leg length for Froude number: root height above lowest contact.
        self.leg_len = max(self.root_h, 0.05)
        self.n_act = self.nq - 7
        self.applied = torch.zeros(worlds, self.nu if self.muscles else self.n_act, device=dev)
        self.last_act = torch.zeros(worlds, self.n_act, device=dev)
        self.feet_air = torch.zeros(worlds, self.feet.numel(), device=dev)
        self.feet_contact = torch.ones(worlds, self.feet.numel(), dtype=torch.bool, device=dev)
        child, parent, frame, lo, hi = [], [], [], [], []
        for i in range(self.mjm.nnumeric):
            name = self.mjm.numeric(i).name
            if name.startswith("ball_s"):
                b = self.mjm.body(f"s{name[6:]}").id
                data = self.mjm.numeric(i).data
                child.append(b)
                parent.append(int(self.mjm.body_parentid[b]))
                frame.append(self.mjm.body_quat[b].tolist())
                lo.append(data[:3].tolist())
                hi.append(data[3:6].tolist())
        self.ball_child = torch.tensor(child, device=dev, dtype=torch.long)
        self.ball_parent = torch.tensor(parent, device=dev, dtype=torch.long)
        self.ball_frame = torch.tensor(frame, device=dev, dtype=torch.float32).reshape(-1, 4)
        self.ball_lo = torch.tensor(lo, device=dev, dtype=torch.float32).reshape(-1, 3)
        self.ball_hi = torch.tensor(hi, device=dev, dtype=torch.float32).reshape(-1, 3)
        self.balls = len(child) > 0
        self.jnt_qadr = torch.tensor(self.mjm.jnt_qposadr[jnt_ids], device=dev, dtype=torch.long)
        self.jnt_vadr = torch.tensor(self.mjm.jnt_dofadr[jnt_ids], device=dev, dtype=torch.long)
        self.mus_jnt_idx = (self.jnt_qadr - 7).clamp(min=0, max=max(self.n_act - 1, 0))
        self.mus_sgn = torch.sign(self.act_gear)
        if self.muscles:
            self.q_des_buf = torch.zeros(worlds, self.n_act, device=dev, dtype=torch.float32)
            self.wp_q_des = wp.from_torch(self.q_des_buf, dtype=wp.float32)
            self.wp_mus_jnt = wp.from_torch(self.mus_jnt_idx.to(torch.int32).contiguous(), dtype=wp.int32)
            self.wp_jnt_qadr = wp.from_torch(self.jnt_qadr.to(torch.int32).contiguous(), dtype=wp.int32)
            self.wp_jnt_vadr = wp.from_torch(self.jnt_vadr.to(torch.int32).contiguous(), dtype=wp.int32)
            self.wp_mus_sgn = wp.from_torch(self.mus_sgn.to(torch.float32).contiguous(), dtype=wp.float32)
            self.reflex_kernel = _get_spinal_reflex_kernel()
        self.graph = None

    def terrain_height(self, wx, wz):
        """Bilinear terrain elevation at world (wx, wz). Matches MuJoCo's -90 deg X-rotated hfield."""
        if self.hf_grid is None:
            return torch.zeros_like(wx)
        n = self.hf_grid.shape[0]
        # col = x_h = wx, row = y_h = -wz
        u = ((wx + self.hf_span) / (2.0 * self.hf_span)).clamp(0.0, 1.0) * (n - 1)
        v = ((-wz + self.hf_span) / (2.0 * self.hf_span)).clamp(0.0, 1.0) * (n - 1)
        c0 = u.floor().long().clamp(0, n - 2)
        r0 = v.floor().long().clamp(0, n - 2)
        fu = (u - c0.float()).clamp(0.0, 1.0)
        fv = (v - r0.float()).clamp(0.0, 1.0)
        g = self.hf_grid
        h00 = g[r0, c0]
        h01 = g[r0, c0 + 1]
        h10 = g[r0 + 1, c0]
        h11 = g[r0 + 1, c0 + 1]
        return (1 - fv) * ((1 - fu) * h00 + fu * h01) + fv * ((1 - fu) * h10 + fu * h11)

    def set_gravity(self, g):
        self.m.opt.gravity = wp.from_torch(g.contiguous().float(), dtype=wp.vec3)

    def reset(self, which, noise=0.05):
        idx = which.nonzero().flatten()
        k = idx.numel()
        if k == 0:
            return
        q = self.rest_qpos[None].expand(k, -1).clone()
        if noise > 0.0:
            q[:, 7:] = (q[:, 7:] + noise * (2.0 * torch.rand(k, self.nq - 7, device=self.dev, generator=self.gen) - 1.0) * self.dof_half).clamp(self.dof_lo, self.dof_hi)
            # Random initial heading yaw.
            yaw = torch.rand(k, device=self.dev, generator=self.gen) * 2.0 * math.pi
            dq = torch.stack([torch.cos(0.5 * yaw), torch.zeros_like(yaw), torch.sin(0.5 * yaw), torch.zeros_like(yaw)], -1)
            q[:, 3:7] = track.quat_mul(dq, q[:, 3:7])
        if self.hf_grid is not None:
            q[:, 1] = q[:, 1] + self.terrain_height(q[:, 0], q[:, 2])
        self.qpos[idx] = q
        self.qvel[idx] = 0.0
        self.warm[idx] = 0.0
        if self.muscles:
            self.act_state[idx] = 0.0
            self.applied[idx] = 0.0
            self.last_act[idx] = ((q[:, 7:] - self.rest_jnt) / self.act_scale).clamp(-1, 1)
        else:
            self.applied[idx] = ((q[:, 7:] - self.rest_jnt) / self.act_scale).clamp(-1, 1)
            self.last_act[idx] = self.applied[idx]
        self.feet_air[idx] = 0.0
        self.feet_contact[idx] = True
        mjw.kinematics(self.m, self.d)

    def step(self, act):
        a_c = act.clamp(-1, 1)
        if self.muscles:
            # Physiological continuous (240 Hz per-substep) spinal muscle-spindle stretch reflex
            # (Feldman 1986 λ-model): eliminates 30 Hz zero-order-hold agonist-antagonist chatter
            # (727 W -> 1.8 W standing on hound, 0.0 W on rat) while driving full Hill <muscle>
            # actuators with 15 ms / 50 ms activation dynamics and Hill force-velocity damping.
            q_des = (self.rest_jnt + a_c * self.act_scale).clamp(self.dof_lo, self.dof_hi)
            self.q_des_buf.copy_(q_des)
            reflex_inputs = [
                self.wp_q_des, self.d.qpos, self.d.qvel,
                self.wp_mus_jnt, self.wp_jnt_qadr, self.wp_jnt_vadr,
                self.wp_mus_sgn, self.d.ctrl, 2.0, 0.05,
            ]
            if self.dev == "cuda":
                if self.graph is None:
                    with wp.ScopedCapture() as cap:
                        for _ in range(self.substeps):
                            wp.launch(self.reflex_kernel, dim=(self.n, self.nu), inputs=reflex_inputs)
                            mjw.step(self.m, self.d)
                    self.graph = cap.graph
                wp.capture_launch(self.graph)
            else:
                for _ in range(self.substeps):
                    wp.launch(self.reflex_kernel, dim=(self.n, self.nu), inputs=reflex_inputs)
                    mjw.step(self.m, self.d)
            self.applied.copy_(self.act_state)
            v_mus = self.act_gear * self.qvel[:, self.jnt_vadr]
            f_mus = self.act_force.abs()
            # Mechanical shortening/lengthening work (W) + isometric maintenance heat scaled by lever arm (N*m).
            power = (f_mus * v_mus.abs()).sum(-1) + 0.05 * (f_mus * self.act_gear.abs()).sum(-1)
            return power
        if self.activation_ms > 0.0:
            k = 1.0 - math.exp(-1000.0 / (self.rate * self.activation_ms))
            self.applied = self.applied + k * (a_c - self.applied)
        else:
            self.applied = a_c
        target = (self.rest_jnt + self.applied * self.act_scale).clamp(self.dof_lo, self.dof_hi)
        self.ctrl.copy_(target)
        if self.dev == "cuda":
            if self.graph is None:
                with wp.ScopedCapture() as cap:
                    for _ in range(self.substeps):
                        mjw.step(self.m, self.d)
                self.graph = cap.graph
            wp.capture_launch(self.graph)
        else:
            for _ in range(self.substeps):
                mjw.step(self.m, self.d)
        # Approximate actuator torque/force for energy-per-metre (COT) calculation.
        q_cur = self.qpos[:, self.jnt_qadr]
        qd_cur = self.qvel[:, self.jnt_vadr]
        tau = (self.kp * (target - q_cur) - self.kv * qd_cur).clamp(-self.fmax, self.fmax)
        # Instantaneous power (W): mechanical |tau * qdot| + isometric maintenance heat.
        power = (tau * qd_cur).abs().sum(-1) + 0.05 * tau.abs().sum(-1)
        return power


def observe(sim, wish_vel, wish_yaw_vec):
    """Body-agnostic proprioception + local terrain height scan + velocity/heading goal in heading frame."""
    T = track
    hq = T.quat_conj(T.heading(sim.xquat[:, 1]))
    hq_fwd = T.heading(sim.xquat[:, 1])
    ex = torch.tensor([1.0, 0.0, 0.0], device=sim.dev).expand(sim.n, 3)
    ey = torch.tensor([0.0, 1.0, 0.0], device=sim.dev).expand(sim.n, 3)
    local = T.quat_mul(hq, sim.xquat[:, 1])
    w3 = torch.zeros(sim.n, 3, device=sim.dev)
    w3[:, 0], w3[:, 2] = wish_vel[:, 0], wish_vel[:, 1]
    wish_local = T.quat_rotate(hq, w3)[:, [0, 2]]
    face_local = T.quat_rotate(hq, wish_yaw_vec)[:, [0, 2]]
    h0 = sim.terrain_height(sim.qpos[:, 0], sim.qpos[:, 2])
    feet_h = sim.terrain_height(sim.xpos[:, sim.feet, 0], sim.xpos[:, sim.feet, 2])
    feet_y = sim.xpos[:, sim.feet, 1] - feet_h
    # 5-point local terrain scan around root in heading frame (scales with leg length).
    s = max(sim.leg_len, 0.15)
    probes = torch.tensor([
        [0.0, 0.0, 0.7 * s], [0.0, 0.0, 1.4 * s], [0.0, 0.0, -0.7 * s],
        [0.5 * s, 0.0, 0.0], [-0.5 * s, 0.0, 0.0],
    ], device=sim.dev)
    p_world = T.quat_rotate(hq_fwd[:, None].expand(-1, 5, -1), probes[None].expand(sim.n, -1, -1))
    scan = sim.terrain_height(sim.qpos[:, 0:1] + p_world[..., 0], sim.qpos[:, 2:3] + p_world[..., 2]) - h0[:, None]
    return torch.cat([
        sim.qpos[:, 1:2] - h0[:, None],
        T.quat_rotate(local, ex),
        T.quat_rotate(local, ey),
        T.quat_rotate(hq, sim.qvel[:, :3]),
        T.quat_rotate(hq, sim.qvel[:, 3:6]),
        sim.qpos[:, 7:],
        sim.qvel[:, 6:] * 0.1,
        feet_y,
        scan,
        sim.applied,
        wish_local,
        face_local,
    ], -1)


def _pair_corr(a, b):
    a = a - a.mean(0, keepdim=True)
    b = b - b.mean(0, keepdim=True)
    denom = (a.norm(dim=0) * b.norm(dim=0)).clamp(min=1e-6)
    return float(((a * b).sum(0) / denom).mean())


def eval_gait_sweep(sim, agent, norm, froude_list, frames=180, kept=8):
    """Evaluates the policy across a Froude speed sweep: measures speed tracking error,
    duty factor, aerial phase, left-right/diagonal contact correlations, gait class,
    dimensionless COT `E / (M * g * d)`, and fall rate, and writes `WFLT` trajectories."""
    g = 9.81
    results = []
    chunks, listed = [], []
    # Identify left/right and fore/hind feet from rest positions for gait phase analysis.
    fx = sim.xpos[0, sim.feet, 0].cpu().numpy() if sim.feet.numel() >= 4 else None
    fz = sim.xpos[0, sim.feet, 2].cpu().numpy() if sim.feet.numel() >= 4 else None
    for fi, fr in enumerate(froude_list):
        speed = math.sqrt(max(fr, 0.0) * g * sim.leg_len)
        sim.reset(torch.ones(sim.n, dtype=torch.bool, device=sim.dev), noise=0.0)
        sim.qpos[:, 3:7] = sim.rest_qpos[3:7]
        mjw.kinematics(sim.m, sim.d)
        wish_vel = torch.zeros(sim.n, 2, device=sim.dev)
        wish_vel[:, 1] = speed
        wish_face = torch.zeros(sim.n, 3, device=sim.dev)
        wish_face[:, 2] = 1.0
        alive = torch.ones(sim.n, dtype=torch.bool, device=sim.dev)
        fell_at = torch.full((sim.n,), frames, dtype=torch.long, device=sim.dev)
        k_rec = min(kept, sim.n)
        rec = [sim.qpos[:k_rec].float().cpu().clone()]
        energy = torch.zeros(sim.n, device=sim.dev)
        dist = torch.zeros(sim.n, device=sim.dev)
        duty_sum = torch.zeros(sim.n, device=sim.dev)
        aerial_sum = torch.zeros(sim.n, device=sim.dev)
        contacts_hist = []
        speed_errs = []
        z_prev = sim.qpos[:, 2].clone()
        contact_h = max(0.015, 0.09 * sim.leg_len)
        for t in range(frames):
            with torch.no_grad():
                act = agent.pi(norm(observe(sim, wish_vel, wish_face)))
            power = sim.step(act)
            dz = (sim.qpos[:, 2] - z_prev).clamp(min=0.0)
            z_prev = sim.qpos[:, 2].clone()
            h0 = sim.terrain_height(sim.qpos[:, 0], sim.qpos[:, 2])
            if t >= 30:  # steady state after 1 s acceleration
                energy += power * (1.0 / sim.rate) * alive.float()
                dist += dz * alive.float()
                fh = sim.terrain_height(sim.xpos[:, sim.feet, 0], sim.xpos[:, sim.feet, 2])
                c_ft = ((sim.xpos[:, sim.feet, 1] - fh) < contact_h).float()
                duty_sum += c_ft.mean(-1) * alive.float()
                aerial_sum += (c_ft.sum(-1) == 0).float() * alive.float()
                contacts_hist.append(c_ft[:min(64, sim.n)].cpu())
                if alive.any():
                    speed_errs.append((sim.qvel[alive, 2] - speed).abs().cpu())
            th_eval = sim.terrain_height(sim.xpos[:, sim.trunk_bodies, 0], sim.xpos[:, sim.trunk_bodies, 2])
            trunk_low = ((sim.xpos[:, sim.trunk_bodies, 1] - th_eval) < 0.55 * sim.trunk_rest_y[None]).any(-1)
            fell = alive & (track.exploded(sim) | ((sim.qpos[:, 1] - h0) < 0.65 * sim.root_h) | trunk_low)
            fell_at = torch.where(fell, torch.full_like(fell_at, t), fell_at)
            alive &= ~fell
            rec.append(sim.qpos[:k_rec].float().cpu().clone())
        ss_frames = max(frames - 30, 1)
        cot = float((energy[alive] / (sim.total_mass * g * dist[alive].clamp(min=0.1))).median()) if alive.any() else 99.0
        duty = float((duty_sum[alive] / ss_frames).mean()) if alive.any() else 0.0
        aerial = float((aerial_sum[alive] / ss_frames).mean()) if alive.any() else 0.0
        s_err = float(torch.cat(speed_errs).median()) if speed_errs else speed
        lr_corr, diag_corr = 0.0, 0.0
        if contacts_hist and sim.feet.numel() == 4:
            ch = torch.stack(contacts_hist, 0)  # (T, B, 4)
            # Order feet into FL, FR, HL, HR by rest z (fore > hind) and x (left > right or vice versa).
            order = sorted(range(4), key=lambda idx: (-fz[idx], -fx[idx]))
            fl, fr_i, hl, hr = order[0], order[1], order[2], order[3]
            lr_corr = 0.5 * (_pair_corr(ch[:, :, fl], ch[:, :, fr_i]) + _pair_corr(ch[:, :, hl], ch[:, :, hr]))
            diag_corr = 0.5 * (_pair_corr(ch[:, :, fl], ch[:, :, hr]) + _pair_corr(ch[:, :, fr_i], ch[:, :, hl]))
        gait = "stand" if speed < 0.05 else ("walk" if duty >= 0.50 else ("gallop" if (duty < 0.40 and (aerial > 0.05 or lr_corr > 0.15)) else "trot"))
        row = {
            "froude": fr, "target_speed": round(speed, 3),
            "median_speed_err": round(s_err, 3), "duty_factor": round(duty, 3),
            "aerial": round(aerial, 3), "lr_corr": round(lr_corr, 3), "diag_corr": round(diag_corr, 3),
            "gait": gait, "cot": round(cot, 3), "fell": round(float((~alive).float().mean()), 4),
        }
        results.append(row)
        # Keep 2 trajectories per speed for judge/film/solver.
        for j in range(min(2, k_rec)):
            n_f = int(fell_at[j]) + 1
            chunks.append(torch.stack([f[j] for f in rec[:n_f]]).numpy().astype("<f4"))
            listed.append({"name": f"gait/fr{int(round(fr * 100)):03d}_{j}", "set": "test",
                           "followed": bool(alive[j]), "frames": n_f, "length": frames + 1, "mean_segment_mm": 0.0})
    body = zlib.compress(np.concatenate(chunks).tobytes(), 6)
    h = json.dumps({"clips": listed, "nq": sim.nq, "rate": sim.rate}).encode()
    return results, b"WFLT" + struct.pack("<I", len(h)) + h + body


def main():
    global torch, mujoco, wp, mjw
    run = runlib.Run()
    track.load_packages()
    torch, mujoco, wp, mjw = track.torch, track.mujoco, track.wp, track.mjw
    p = argparse.ArgumentParser()
    p.add_argument("--model", default="hound.xml")
    p.add_argument("--terrain", default="flat", choices=["flat", "slopes", "steps", "rough"])
    p.add_argument("--worlds", type=int, default=4096)
    p.add_argument("--steps", type=int, default=1500)
    p.add_argument("--horizon", type=int, default=32)
    p.add_argument("--substeps", type=int, default=0)
    p.add_argument("--hidden", default="512,256")
    p.add_argument("--lr", type=float, default=3e-4)
    p.add_argument("--target-kl", type=float, default=0.02)
    p.add_argument("--max-froude", type=float, default=2.6)
    p.add_argument("--cot-weight", type=float, default=0.06, help="energy-per-metre multiplicative cost weight")
    p.add_argument("--rate-weight", type=float, default=0.25)
    p.add_argument("--range-weight", type=float, default=5.0)
    p.add_argument("--episode", type=int, default=300)
    p.add_argument("--activation-ms", type=float, default=30.0)
    p.add_argument("--eval-every", type=int, default=300)
    p.add_argument("--eval-frames", type=int, default=180)
    p.add_argument("--init", default="", help="optional warm-start quadruped.pt checkpoint")
    p.add_argument("--muscles", action="store_true", help="drive body with Hill-type agonist-antagonist muscles (section 10c)")
    a = p.parse_args(run.args)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    wp.init()
    torch.manual_seed(run.seed)
    gen = torch.Generator(device=dev).manual_seed(run.seed)
    xml_path, cleanup, hfield = build_terrain_xml(a.model, a.terrain, seed=run.seed, muscles=a.muscles)
    try:
        with wp.ScopedDevice("cuda:0" if dev == "cuda" else "cpu"):
            t0 = time.time()
            sim = BodySim(xml_path, a.worlds, dev, a.substeps, gen, activation_ms=a.activation_ms, hfield=hfield)
            if a.terrain == "slopes":
                # Random slope pitch/roll up to ±10 degrees per world via tilted gravity.
                ang = (torch.rand(a.worlds, 2, device=dev, generator=gen) * 2.0 - 1.0) * (10.0 * math.pi / 180.0)
                g_vec = torch.stack([
                    9.81 * torch.sin(ang[:, 0]),
                    -9.81 * torch.cos(ang[:, 0]) * torch.cos(ang[:, 1]),
                    9.81 * torch.sin(ang[:, 1]),
                ], -1)
                sim.set_gravity(g_vec)
            sim.reset(torch.ones(a.worlds, dtype=torch.bool, device=dev))
            N, H = a.worlds, a.horizon
            max_speed = math.sqrt(a.max_froude * 9.81 * sim.leg_len)
            print(f"quadruped: {a.model} ({sim.total_mass:.2f} kg, leg={sim.leg_len:.3f} m, "
                  f"max_speed={max_speed:.2f} m/s, feet={sim.feet.tolist()}), terrain={a.terrain}, "
                  f"{N} worlds set up in {time.time() - t0:.0f} s", flush=True)

            v_char = math.sqrt(9.81 * sim.leg_len)
            # Local-frame vectors that point world +Y (up) and +Z (forward) in rest_qpos (body-agnostic!).
            inv_rest = track.quat_conj(sim.rest_qpos[3:7][None])
            local_up = track.quat_rotate(inv_rest, torch.tensor([[0.0, 1.0, 0.0]], device=dev)).expand(N, 3)
            local_fwd = track.quat_rotate(inv_rest, torch.tensor([[0.0, 0.0, 1.0]], device=dev)).expand(N, 3)

            def sample_goals(idx):
                k = idx.numel()
                # Sample heading within ±55 deg of the body's current forward heading so forward
                # locomotion has immediate gradient from step 0 while still learning full turns.
                cf = track.quat_rotate(sim.xquat[idx, 1], local_fwd[:k])
                base_yaw = torch.atan2(cf[:, 0], cf[:, 2])
                yaw = base_yaw + (torch.rand(k, device=dev, generator=gen) * 2.0 - 1.0) * (55.0 * math.pi / 180.0)
                # 10% standing idle, 90% moving across [0.25 * v_char, max_speed] (Fr 0.06..max_froude).
                min_spd = 0.25 * v_char
                spd = torch.where(
                    torch.rand(k, device=dev, generator=gen) < 0.10,
                    torch.zeros(k, device=dev),
                    min_spd + torch.rand(k, device=dev, generator=gen) * max(max_speed - min_spd, 0.1),
                )
                vel = torch.stack([spd * torch.sin(yaw), spd * torch.cos(yaw)], -1)
                face = torch.stack([torch.sin(yaw), torch.zeros(k, device=dev), torch.cos(yaw)], -1)
                return vel, face

            wish_vel, wish_face = sample_goals(torch.arange(N, device=dev))
            wish_left = torch.randint(60, 150, (N,), device=dev, generator=gen)
            n_obs = observe(sim, wish_vel, wish_face).shape[1]
            n_act = sim.n_act
            hidden = [int(x) for x in a.hidden.split(",")]
            agent = track.make_agent(n_obs, n_act, hidden).to(dev)
            with torch.no_grad():
                agent.log_std.fill_(-1.2 if sim.muscles else -1.5)
            opt = torch.optim.Adam(agent.parameters(), lr=a.lr)
            norm = track.Normal(n_obs, dev)
            vnorm = track.ValNorm(dev)
            age = torch.zeros(N, dtype=torch.long, device=dev)
            step, samples = 0, 0
            state = run.resume()
            if state is not None:
                agent.load_state_dict(state["agent"])
                opt.load_state_dict(state["opt"])
                norm.load(state["norm"], dev)
                vnorm.load(state["vnorm"], dev)
                step, samples = state["step"], state["samples"]
                gen.set_state(state["gen"].cpu())
                torch.set_rng_state(state["torch_rng"])
            elif a.init:
                ck = torch.load(a.init, map_location=dev, weights_only=False)
                if ck.get("n_obs") == n_obs and ck.get("n_act") == n_act:
                    agent.load_state_dict(ck["agent"])
                    norm.load(ck["norm"], dev)
                    print(f"quadruped: warm-started from {a.init}", flush=True)

            obs_b = torch.zeros(H, N, n_obs, device=dev)
            act_b = torch.zeros(H, N, n_act, device=dev)
            lp_b = torch.zeros(H, N, device=dev)
            rew_b = torch.zeros(H, N, device=dev)
            done_b = torch.zeros(H, N, device=dev)
            val_b = torch.zeros(H + 1, N, device=dev)
            tv_b = torch.zeros(H, N, device=dev)
            rate_t, rate_s = time.time(), samples
            contact_h = max(0.015, 0.09 * sim.leg_len)
            t_swing_opt = 0.25 * math.sqrt(max(sim.leg_len, 0.04) / 0.50)
            while step < a.steps:
                ep_r, ep_f, ep_p = 0.0, 0.0, 0.0
                with torch.no_grad():
                    for h in range(H):
                        o_raw = observe(sim, wish_vel, wish_face)
                        norm.update(o_raw)
                        o = norm(o_raw)
                        dist = agent.dist(o)
                        act = dist.sample()
                        obs_b[h], act_b[h] = o, act
                        lp_b[h] = dist.log_prob(act).sum(-1)
                        val_b[h] = vnorm.denorm(agent.v(o).squeeze(-1))
                        act_c = act.clamp(-1.0, 1.0)
                        power = sim.step(act_c)
                        # Universal body-agnostic objective (phase 6 step 3):
                        # 1. Zero-standstill-trap velocity tracking: linear progress gradient right
                        #    from v = 0 combined with relative speed accuracy. Standstill gives 0.0!
                        v_xz = sim.qvel[:, [0, 2]]
                        wish_spd = wish_vel.norm(dim=-1)
                        moving = wish_spd > 0.05
                        wish_dir = wish_vel / wish_spd.clamp(min=1e-4)[:, None]
                        v_along = (v_xz * wish_dir).sum(-1)
                        r_prog = (v_along / wish_spd.clamp(min=0.25 * v_char)).clamp(min=0.0, max=1.0)
                        v_scale = wish_spd.clamp(min=0.45 * v_char)
                        v_err_rel = ((v_xz - wish_vel) ** 2).sum(-1) / (v_scale * v_scale)
                        # Constant-slope forward progress scaled by v_char so high Froude targets
                        # (trot/gallop) keep a strong acceleration gradient right from v = 0.
                        r_fwd = (v_along.clamp(min=0.0) / max(max_speed, 0.25 * v_char)).clamp(max=1.0)
                        r_move = 0.30 * r_prog + 0.30 * r_fwd + 0.40 * r_prog * torch.exp(-2.0 * v_err_rel)
                        r_stand = 0.5 * torch.exp(-4.0 * (v_xz ** 2).sum(-1) / (v_char * v_char))
                        r_vel = torch.where(moving, r_move, r_stand)
                        # Touchdown air-time reward (ONLY paid on landing a stride while moving forward;
                        # holding a paw statically in the air earns 0.000!).
                        h0 = sim.terrain_height(sim.qpos[:, 0], sim.qpos[:, 2])
                        fh = sim.terrain_height(sim.xpos[:, sim.feet, 0], sim.xpos[:, sim.feet, 2])
                        in_contact = (sim.xpos[:, sim.feet, 1] - fh) < contact_h
                        first_contact = in_contact & ~sim.feet_contact
                        air_bonus = (first_contact.float() * (sim.feet_air / t_swing_opt).clamp(0.0, 1.0)).mean(-1)
                        r_air = torch.where(moving, 0.06 * r_prog * air_bonus, torch.zeros_like(air_bonus))
                        sim.feet_air = torch.where(in_contact, torch.zeros_like(sim.feet_air), sim.feet_air + 1.0 / sim.rate)
                        sim.feet_contact = in_contact
                        # 2. Heading alignment & upright posture & root height above local ground.
                        cur_up = track.quat_rotate(sim.xquat[:, 1], local_up)
                        cur_fwd = track.quat_rotate(sim.xquat[:, 1], local_fwd)
                        fwd_xz = cur_fwd[:, [0, 2]]
                        fwd_xz = fwd_xz / fwd_xz.norm(dim=-1, keepdim=True).clamp(min=1e-5)
                        face_dot = (fwd_xz * wish_face[:, [0, 2]]).sum(-1).clamp(-1.0, 1.0)
                        r_face = torch.exp(-2.0 * (1.0 - face_dot))
                        r_up = torch.exp(-4.0 * (1.0 - cur_up[:, 1].clamp(-1.0, 1.0)))
                        h_trunk = sim.terrain_height(sim.xpos[:, sim.trunk_bodies, 0], sim.xpos[:, sim.trunk_bodies, 2])
                        trunk_y = sim.xpos[:, sim.trunk_bodies, 1] - h_trunk
                        h_err = (((trunk_y - sim.trunk_rest_y[None]) / max(sim.root_h, 0.1)) ** 2).mean(-1)
                        r_post = 0.4 * torch.exp(-4.0 * h_err) + 0.3 * r_up + 0.3 * r_face
                        # 3. Energy per metre / metabolic power normalized by body weight * v_char.
                        p_norm = power / max(sim.total_mass * 9.81 * v_char, 1.0)
                        # 4. Posture-gated velocity + stride touchdown + multiplicative metabolic efficiency.
                        da = act_c - sim.last_act
                        r_smooth = a.rate_weight * (da * da).mean(-1)
                        r_tot = (r_vel + r_air) * r_post * torch.exp(-a.cot_weight * p_norm - r_smooth)
                        if a.range_weight > 0.0 and sim.balls:
                            r_tot = r_tot * torch.exp(-a.range_weight * track.range_excess(sim))
                        sim.last_act = act_c
                        bad = track.exploded(sim)
                        trunk_low = (trunk_y < 0.55 * sim.trunk_rest_y[None]).any(-1)
                        fell = bad | ((sim.qpos[:, 1] - h0) < 0.65 * sim.root_h) | trunk_low | (cur_up[:, 1] < 0.70) | ~torch.isfinite(r_tot)
                        r_tot = torch.where(fell, torch.zeros_like(r_tot), r_tot)
                        age += 1
                        ended = age >= a.episode
                        again = fell | ended
                        tv_b[h] = 0.0
                        if ended.any():
                            tv_b[h] = torch.where(ended & ~fell, vnorm.denorm(agent.v(norm(observe(sim, wish_vel, wish_face))).squeeze(-1)), 0.0)
                        rew_b[h], done_b[h] = r_tot, again.float()
                        ep_r += float(r_tot.mean())
                        ep_f += float(fell.float().mean())
                        ep_p += float(p_norm.mean())
                        sim.reset(again)
                        age[again] = 0
                        wish_left -= 1
                        chg = (wish_left <= 0) | again
                        chg_idx = chg.nonzero().flatten()
                        if chg_idx.numel():
                            nv, nf = sample_goals(chg_idx)
                            wish_vel[chg_idx], wish_face[chg_idx] = nv, nf
                            wish_left[chg_idx] = torch.randint(60, 150, (chg_idx.numel(),), device=dev, generator=gen)
                    val_b[H] = vnorm.denorm(agent.v(norm(observe(sim, wish_vel, wish_face))).squeeze(-1))
                    adv = torch.zeros(H, N, device=dev)
                    last = torch.zeros(N, device=dev)
                    for h in reversed(range(H)):
                        nt = 1.0 - done_b[h]
                        nxt = val_b[h + 1] * nt + tv_b[h]
                        delta = rew_b[h] + 0.99 * nxt - val_b[h]
                        last = delta + 0.99 * 0.95 * nt * last
                        adv[h] = last
                    ret = adv + val_b[:H]
                ba = adv.reshape(-1)
                ba = (ba - ba.mean()) / (ba.std() + 1e-8)
                kl, clipped, vloss, epochs = track.ppo(
                    agent, opt, obs_b.reshape(H * N, -1), act_b.reshape(H * N, -1),
                    lp_b.reshape(-1), ba, ret.reshape(-1), gen, a.target_kl,
                    bounds=0.01, vnorm=vnorm,
                )
                step += 1
                samples += H * N
                sps = (samples - rate_s) / max(time.time() - rate_t, 1e-6)
                run.progress(step, a.steps, f"rew {ep_r / H:.3f} falls {ep_f / H:.4f} pnorm {ep_p / H:.3f} at {sps:.0f}/s")
                if step % 20 == 0:
                    print(f"update {step}: rew {ep_r / H:.3f} falls {ep_f / H:.4f} pnorm {ep_p / H:.3f} "
                          f"samples {samples} ({sps:.0f}/s) kl {kl[0]:.4f} std {float(agent.log_std.mean()):.2f}",
                          flush=True)
                if a.eval_every and step % a.eval_every == 0:
                    sweep, _ = eval_gait_sweep(sim, agent, norm, [0.15, 0.5, 1.0, 1.8], frames=120, kept=4)
                    print(f"sweep at {step}: {json.dumps(sweep)}", flush=True)
                if run.due() or step == a.steps:
                    run.checkpoint(step, {
                        "agent": {k: v.cpu() for k, v in agent.state_dict().items()},
                        "opt": opt.state_dict(), "norm": norm.state(), "vnorm": vnorm.state(),
                        "step": step, "samples": samples, "gen": gen.get_state().cpu(),
                        "torch_rng": torch.get_rng_state(), "n_obs": n_obs, "n_act": n_act, "hidden": hidden,
                    })
                if run.should_stop():
                    run.abandon()
                    return

            sweep, wflt = eval_gait_sweep(sim, agent, norm, [0.1, 0.25, 0.5, 0.8, 1.2, 1.8, 2.4], frames=a.eval_frames, kept=8)
            print(f"final gait sweep: {json.dumps(sweep)}", flush=True)
            run.output("played.bin", wflt)
            buf = io.BytesIO()
            torch.save({"agent": {k: v.cpu() for k, v in agent.state_dict().items()}, "norm": norm.state(),
                        "n_obs": n_obs, "n_act": n_act, "hidden": hidden, "seed": run.seed,
                        "args": vars(a), "samples": samples}, buf)
            run.output("quadruped.pt", buf.getvalue())
            run.finish({"step": step, "samples": samples, "gait_sweep": sweep, "seconds": time.time() - t0})
    finally:
        if cleanup:
            for path in cleanup:
                if os.path.exists(path):
                    os.remove(path)


if __name__ == "__main__":
    main()
