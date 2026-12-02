"""Evaluate and film any AMP `style.pt` policy locally on CPU MuJoCo.

Runs the exact observation, muscle activation lag (`activation_ms`), action range
mapping (`apply_amp_action`), and task physics from `tools/movement/amp.py` and
`tools/movement/tasks.py` on standard CPU `mujoco.MjData`, writing a standard
`WFLT` file (`played.bin`) ready for `tools/movement/export -- human unfilter`,
`tools/movement/judge`, and `tools/movement/film`.

Modes:
  goal      Official task goal test (random initial clips & goals).
  showcase  Choreographed athletic walk/run/sprint/banked-cut/strafe clips (`walk` task).
"""

import argparse
import json
import math
import os
import struct
import sys
import zlib

import mujoco
import numpy as np
import torch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import amp
import tasks
import track

track.torch = torch
amp.torch = torch


class LocalCpuSim:
    """Drop-in CPU MuJoCo mirror of `track.Sim` for evaluating AMP policies locally."""

    def __init__(self, xml_path, head, refs, n_worlds, substeps=0, activation_ms=30.0, read_last=True,
                 terrain="flat"):
        self.mjm = mujoco.MjModel.from_xml_path(xml_path)
        self.datas = [mujoco.MjData(self.mjm) for _ in range(n_worlds)]
        self.n = n_worlds
        self.dev = torch.device("cpu")
        self.rate = float(head["rate"])
        self.dt = 1.0 / self.rate
        self.substeps = substeps or max(1, int(round(1.0 / (self.rate * self.mjm.opt.timestep))))
        self.nq, self.nv, self.nb = self.mjm.nq, self.mjm.nv, self.mjm.nbody
        self.active = torch.tensor(
            [b for b in range(1, self.mjm.nbody) if self.mjm.body_jntnum[b] > 0],
            dtype=torch.long,
        )
        jids = self.mjm.actuator_trnid[:, 0]
        self.jnt_lo = torch.tensor(self.mjm.jnt_range[jids, 0], dtype=torch.float32)
        self.jnt_hi = torch.tensor(self.mjm.jnt_range[jids, 1], dtype=torch.float32)
        self.lo = torch.tensor(self.mjm.actuator_ctrlrange[:, 0], dtype=torch.float32)
        self.hi = torch.tensor(self.mjm.actuator_ctrlrange[:, 1], dtype=torch.float32)

        self.ref_q = torch.tensor(refs, dtype=torch.float32)
        self.starts = torch.tensor(head["starts"], dtype=torch.long)
        self.lengths = torch.tensor(head["lengths"], dtype=torch.long)
        self.names = list(head["names"])

        self.activation_ms = float(activation_ms)
        self.read_last = bool(read_last)
        self.terrain_kind = terrain
        self.hf_grid = None
        self.hf_span = 12.0
        self.slope_up_xz = None

        self.qpos = torch.zeros(n_worlds, self.nq, dtype=torch.float32)
        self.qvel = torch.zeros(n_worlds, self.nv, dtype=torch.float32)
        self.xpos = torch.zeros(n_worlds, self.nb, 3, dtype=torch.float32)
        self.xquat = torch.zeros(n_worlds, self.nb, 4, dtype=torch.float32)
        self.xipos = torch.zeros(n_worlds, self.nb, 3, dtype=torch.float32)
        self.xfrc = torch.zeros(n_worlds, self.nb, 6, dtype=torch.float32)
        self.geom_xpos = torch.zeros(n_worlds, self.mjm.ngeom, 3, dtype=torch.float32)
        self._geom_zaxis = torch.zeros(n_worlds, self.mjm.ngeom, 3, dtype=torch.float32)
        self.last_act = torch.zeros(n_worlds, self.mjm.nu, dtype=torch.float32)
        self.applied = torch.zeros(n_worlds, self.mjm.nu, dtype=torch.float32)

    def geom_zaxis(self, caps):
        return self._geom_zaxis[:, caps]

    def _sync_from_mj(self):
        for i, d in enumerate(self.datas):
            self.qpos[i] = torch.from_numpy(d.qpos.astype(np.float32))
            self.qvel[i] = torch.from_numpy(d.qvel.astype(np.float32))
            self.xpos[i] = torch.from_numpy(d.xpos.astype(np.float32))
            self.xquat[i] = torch.from_numpy(d.xquat.astype(np.float32))
            self.xipos[i] = torch.from_numpy(d.xipos.astype(np.float32))
            self.geom_xpos[i] = torch.from_numpy(d.geom_xpos.astype(np.float32))
            self._geom_zaxis[i] = torch.from_numpy(d.geom_xmat.reshape(-1, 3, 3)[:, :, 2].astype(np.float32))

    def set_states(self, q0, q1=None):
        """Initialize worlds at qpos `q0` (N, nq), with optional velocity from `q1`."""
        for i, d in enumerate(self.datas):
            mujoco.mj_resetData(self.mjm, d)
            d.qpos[:] = q0[i].numpy()
            if q1 is not None:
                d.qvel[:] = track.vel_between_np(self.mjm, q0[i].numpy(), q1[i].numpy(), self.dt) if hasattr(track, "vel_between_np") else 0.0
                if not hasattr(track, "vel_between_np"):
                    mujoco.mj_differentiatePos(self.mjm, d.qvel, self.dt, q0[i].numpy(), q1[i].numpy())
            else:
                d.qvel[:] = 0.0
            mujoco.mj_forward(self.mjm, d)
            # Clear ground penetration on reset (matches track.Sim.reset).
            min_y = 0.0
            for g in range(self.mjm.ngeom):
                if self.mjm.geom_contype[g] != 0 and self.mjm.geom_type[g] in (2, 3):
                    r = self.mjm.geom_size[g, 0]
                    h = self.mjm.geom_size[g, 1]
                    z_y = abs(float(d.geom_xmat[g, 5]))  # row 1, col 2 = y component of z-axis
                    low = float(d.geom_xpos[g, 1]) - float(h) * z_y - float(r)
                    if low < min_y:
                        min_y = low
            if min_y < 0.0:
                d.qpos[1] -= min_y
                mujoco.mj_forward(self.mjm, d)
        self.last_act.zero_()
        self.applied.zero_()
        self.xfrc.zero_()
        self._sync_from_mj()

    def step(self, ctrl):
        ctrl_np = ctrl.detach().cpu().numpy()
        xfrc_np = self.xfrc.detach().cpu().numpy()
        for i, d in enumerate(self.datas):
            d.ctrl[:] = ctrl_np[i]
            d.xfrc_applied[:] = xfrc_np[i]
            for _ in range(self.substeps):
                mujoco.mj_step(self.mjm, d)
            d.xfrc_applied[:] = 0.0
        self.xfrc.zero_()
        self._sync_from_mj()


def find_standing_pose(head, refs):
    """Find a calm upright standing frame (near-zero speed) from the reference clips."""
    best_i, best_spd = 0, 1e9
    starts, lengths = head["starts"], head["lengths"]
    for c, (s, n) in enumerate(zip(starts, lengths)):
        if n < 10:
            continue
        q = refs[s : s + n]
        # Prefer Neutral or Standing clips if available.
        name = head["names"][c].lower()
        bonus = 0.0 if ("neutral" in name or "stand" in name) else 0.5
        dx = q[1:, 0] - q[:-1, 0]
        dz = q[1:, 2] - q[:-1, 2]
        spd = np.sqrt(dx * dx + dz * dz) * head["rate"]
        j = int(np.argmin(spd))
        if float(spd[j]) + bonus < best_spd and float(q[j, 1]) > 0.75:
            best_spd = float(spd[j]) + bonus
            best_i = s + j
    return torch.tensor(refs[best_i], dtype=torch.float32), head["names"][0]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--style", required=True, help="path to style.pt")
    p.add_argument("--model", default=".movement/sim-new5/human.xml")
    p.add_argument("--refs", default=".movement/sim-new5/refs_human_athletic_loco.bin")
    p.add_argument("--spells", default=None)
    p.add_argument("--out", required=True, help="output WFLT played.bin path")
    p.add_argument("--mode", choices=["goal", "showcase"], default="goal")
    p.add_argument("--worlds", type=int, default=8)
    p.add_argument("--frames", type=int, default=300)
    p.add_argument("--seed", type=int, default=12345)
    args = p.parse_args()

    ck = torch.load(args.style, map_location="cpu", weights_only=False)
    ck_args = ck.get("args", {})
    task_name = ck_args.get("task", "walk")
    fastest = float(ck_args.get("fastest", 2.0))
    activation_ms = float(ck_args.get("activation_ms", 30.0))
    read_last = bool(ck_args.get("read_last", True))
    terrain = ck_args.get("terrain", "flat")
    hidden = ck.get("hidden")
    if hidden is None:
        h_str = ck_args.get("hidden", "1024,512")
        hidden = [int(x) for x in h_str.split(",")] if isinstance(h_str, str) else list(h_str)
    n_obs = ck.get("n_obs") or int(ck["agent"]["pi.0.weight"].shape[1])
    n_act = ck.get("n_act") or int(ck["agent"]["log_std"].shape[0])

    head, refs = track.load_refs(args.refs)
    n_worlds = 4 if args.mode == "showcase" else args.worlds
    sim = LocalCpuSim(args.model, head, refs, n_worlds, activation_ms=activation_ms,
                      read_last=read_last, terrain=terrain)

    agent = track.make_agent(n_obs, n_act, hidden)
    agent.load_state_dict(ck["agent"])
    agent.eval()
    norm = track.Normal(n_obs, sim.dev)
    norm.load(ck["norm"], sim.dev)

    gen = torch.Generator(device=sim.dev).manual_seed(args.seed)
    spells = tasks.load_spells(args.spells)
    task = tasks.make(task_name, sim, gen, fastest, spells=spells)

    if args.mode == "showcase":
        assert task_name == "walk", "--mode showcase is for walk policies"
        stand_q, _ = find_standing_pose(head, refs)
        # Align root to origin facing +Z (heading yaw = 0).
        q0 = stand_q.clone()
        q0[0] = 0.0
        q0[2] = 0.0
        hq = track.heading(q0[3:7].unsqueeze(0))
        q0[3:7] = track.quat_mul(track.quat_conj(hq), q0[3:7].unsqueeze(0)).squeeze(0)
        sim.set_states(q0.unsqueeze(0).expand(4, -1))
        names = ["amp_walk_pace", "amp_sprint_3ms", "amp_banked_cut", "amp_strafe_pivot"]
    else:
        # Random starting frames from training clips.
        n_clips = len(head["starts"])
        q0s, q1s = [], []
        for i in range(n_worlds):
            c = int(torch.randint(0, n_clips, (1,), generator=gen))
            s, ln = int(head["starts"][c]), int(head["lengths"][c])
            f = int(torch.randint(0, max(1, ln - 2), (1,), generator=gen))
            q0s.append(torch.tensor(refs[s + f], dtype=torch.float32))
            q1s.append(torch.tensor(refs[s + min(f + 1, ln - 1)], dtype=torch.float32))
        sim.set_states(torch.stack(q0s), torch.stack(q1s))
        names = [f"skill/{task_name}_{j}" for j in range(n_worlds)]

    mid = 0.5 * (sim.jnt_lo + sim.jnt_hi)
    half = 0.5 * (sim.jnt_hi - sim.jnt_lo)
    root_h = float(np.median(refs[:, 1]))
    fall_height = 0.45 * root_h

    task.measures()
    alive = torch.ones(n_worlds, dtype=torch.bool)
    fell_at = torch.full((n_worlds,), args.frames, dtype=torch.long)
    hist_q = sim.qpos[:, None].expand(-1, amp.WINDOW, -1).clone()
    record = [sim.qpos.clone()]
    never = torch.zeros(n_worlds, dtype=torch.bool)

    for t in range(args.frames):
        if args.mode == "showcase":
            sec = t / sim.rate
            # World 0: stand -> walk 1.3 m/s -> jog 2.1 m/s -> brake to stand
            if sec < 1.2:
                w0 = (0.0, 0.0)
            elif sec < 4.5:
                w0 = (0.0, 1.3)
            elif sec < 7.5:
                w0 = (0.0, 2.1)
            else:
                w0 = (0.0, 0.0)
            # World 1: stand -> sprint 2.9 m/s -> brake to stop
            if sec < 0.8:
                w1 = (0.0, 0.0)
            elif sec < 6.5:
                w1 = (0.0, 2.9)
            else:
                w1 = (0.0, 0.0)
            # World 2: 2.2 m/s straight -> sharp 90 deg left cut -> sharp 90 deg right cut -> stop
            if sec < 2.5:
                w2 = (0.0, 2.2)
            elif sec < 5.5:
                w2 = (2.2, 0.0)
            elif sec < 8.2:
                w2 = (0.0, 2.2)
            else:
                w2 = (0.0, 0.0)
            # World 3: 1.3 m/s forward -> 1.5 m/s left cut -> 1.5 m/s reversal -> stand
            if sec < 2.2:
                w3 = (0.0, 1.3)
            elif sec < 5.0:
                w3 = (1.5, 0.0)
            elif sec < 7.8:
                w3 = (0.0, -1.5)
            else:
                w3 = (0.0, 0.0)
            task.wish[0] = torch.tensor(w0)
            task.wish[1] = torch.tensor(w1)
            task.wish[2] = torch.tensor(w2)
            task.wish[3] = torch.tensor(w3)
            task.left.fill_(999)

        with torch.no_grad():
            obs = amp.observe(sim, task)
            act = agent.pi(norm(obs))
        task.apply_forces()
        sim.step(amp.apply_amp_action(sim, act, mid, half))
        sim.last_act = act.clamp(-1, 1)
        hist_q = torch.cat([hist_q[:, 1:], sim.qpos[:, None]], 1)
        task.reward(hist_q, sim.rate)
        fell = alive & (sim.qpos[:, 1] < fall_height)
        fell_at = torch.where(fell, torch.full_like(fell_at, t), fell_at)
        alive &= ~fell
        task.counted = alive.clone()
        if args.mode != "showcase":
            task.after(never)
        record.append(sim.qpos.clone())

    measures = task.measures()
    measures["fell"] = float((~alive).float().mean())
    print(f"local eval ({args.mode}, {task_name}): {json.dumps(measures)}", flush=True)

    # Print realized speed stats for showcase.
    if args.mode == "showcase":
        for j, nm in enumerate(names):
            qs = torch.stack([r[j] for r in record]).numpy()
            dx = np.diff(qs[:, 0]) * sim.rate
            dz = np.diff(qs[:, 2]) * sim.rate
            spd = np.sqrt(dx * dx + dz * dz)
            print(f"  {nm:18s}: alive={bool(alive[j])} peak_spd={spd.max():.2f} m/s mean_spd={spd.mean():.2f} m/s "
                  f"final_y={qs[-1, 1]:.3f} m", flush=True)

    chunks, listed = [], []
    for j in range(n_worlds):
        n = int(fell_at[j]) + 1
        chunks.append(torch.stack([r[j] for r in record[:n]]).numpy().astype("<f4"))
        listed.append({
            "name": names[j],
            "set": "test",
            "followed": bool(alive[j]),
            "frames": n,
            "length": args.frames + 1,
            "mean_segment_mm": 0.0,
        })
    body = zlib.compress(np.concatenate(chunks).tobytes(), 6)
    h = json.dumps({"clips": listed, "nq": head["nq"], "rate": head["rate"]}).encode()
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "wb") as f:
        f.write(b"WFLT" + struct.pack("<I", len(h)) + h + body)
    print(f"wrote {args.out} ({len(listed)} clips, {os.path.getsize(args.out) / 1e6:.2f} MB)", flush=True)


if __name__ == "__main__":
    main()
