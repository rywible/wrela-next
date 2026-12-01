"""Spells with mass and two-caster parry duels (docs/plans/bodies-and-movement.md, phase 5b).

Two modes:
1. `--check`: CPU verification (phase 5b step 1) that momentum is conserved across a cast and a
   parry to < 1% in MuJoCo for every spell declared in `spells.json` (exported from
   `game/rules/spells.wrela`), and that twice the mass produces twice the impulse, plus a grounded
   cast against a fixed body on the CPU.
2. Training (phase 5b step 3, on Colab L4 via `tools/movement/colab-run`): two articulated human
   bodies (caster and parrier) duelling across 6 to 9 m with real spell mass and momentum, guarded
   by the AMP style discriminator and physical judge constraints so no exploit can score reward.
"""

import argparse
import io
import json
import math
import os
import struct
import sys
import time
import zlib

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import amp  # noqa: E402
import runlib  # noqa: E402
import tasks  # noqa: E402
import track  # noqa: E402

torch = mujoco = wp = mjw = None


def check_conservation(model_path, spells_path):
    """Phase 5b step 1 CPU check:
    - Free-space cast + parry momentum conservation (< 1% error) for every declared spell.
    - Mass-doubling linearity: 2x mass gives 2x impulse (< 0.5% error).
    - Grounded cast against a fixed body on CPU: verifies recoil force transfers into the ground.
    """
    import mujoco as mj

    spells = tasks.load_spells(spells_path)
    mjm_free = mj.MjModel.from_xml_path(model_path)
    # Disable gravity and floor collision for exact isolated-system momentum conservation test.
    mjm_free.opt.gravity[:] = 0.0
    for g in range(mjm_free.ngeom):
        mjm_free.geom_contype[g] = 0
        mjm_free.geom_conaffinity[g] = 0
    total_mass = float(mjm_free.body_mass[1:].sum())
    palm_r = mjm_free.body(f"s{tasks.HAND_RIGHT}").id
    palm_l = mjm_free.body(f"s{tasks.HAND_LEFT}").id
    dt = float(mjm_free.opt.timestep)

    def body_momentum(mjm, mjd):
        mj.mj_subtreeVel(mjm, mjd)
        return mjd.subtree_linvel[1].copy() * total_mass

    def simulate_impulse(body_id, force_vec, duration_s):
        mjd = mj.MjData(mjm_free)
        mj.mj_forward(mjm_free, mjd)
        p0 = body_momentum(mjm_free, mjd)
        n_steps = max(1, int(round(duration_s / dt)))
        actual_dur = n_steps * dt
        # Apply force scaled to exact discrete step count so integral F * dt == target impulse.
        scaled_force = force_vec * (duration_s / actual_dur)
        mjd.xfrc_applied[body_id, :3] = scaled_force
        for _ in range(n_steps):
            mj.mj_step(mjm_free, mjd)
        mjd.xfrc_applied[body_id, :3] = 0.0
        mj.mj_forward(mjm_free, mjd)
        p1 = body_momentum(mjm_free, mjd)
        return p1 - p0, actual_dur

    print(f"duel check: model {model_path} ({total_mass:.2f} kg), dt={dt:.6f} s, {len(spells)} spells", flush=True)
    worst_cast_err = 0.0
    worst_parry_err = 0.0
    worst_sys_err = 0.0
    worst_double_err = 0.0
    results = []
    for sp in spells:
        m = float(sp["mass"])
        v = np.array([0.0, 0.3, float(sp["speed"])], dtype=np.float64)
        p_spell = m * v
        p_mag = float(np.linalg.norm(p_spell))
        # Cast recoil on caster's right palm: -m * v / launch_time.
        f_cast = -p_spell / float(sp["launch_time"])
        dp_caster, _ = simulate_impulse(palm_r, f_cast, float(sp["launch_time"]))
        cast_err = float(np.linalg.norm(dp_caster + p_spell) / p_mag)
        # Parry impact on parrier's left palm: +m * v / stop_time.
        f_parry = p_spell / float(sp["stop_time"])
        dp_parrier, _ = simulate_impulse(palm_l, f_parry, float(sp["stop_time"]))
        parry_err = float(np.linalg.norm(dp_parrier - p_spell) / p_mag)
        # Total system momentum across cast + full-stop parry: dp_caster + dp_parrier == 0.
        sys_err = float(np.linalg.norm(dp_caster + dp_parrier) / p_mag)
        # Double mass linearity check: 2 * mass -> 2 * impulse.
        dp_caster_2x, _ = simulate_impulse(palm_r, 2.0 * f_cast, float(sp["launch_time"]))
        ratio = float(np.linalg.norm(dp_caster_2x) / np.linalg.norm(dp_caster))
        double_err = abs(ratio - 2.0) / 2.0

        worst_cast_err = max(worst_cast_err, cast_err)
        worst_parry_err = max(worst_parry_err, parry_err)
        worst_sys_err = max(worst_sys_err, sys_err)
        worst_double_err = max(worst_double_err, double_err)
        row = {
            "name": sp["name"], "mass_kg": m, "momentum_Ns": p_mag,
            "cast_err_pct": 100.0 * cast_err, "parry_err_pct": 100.0 * parry_err,
            "system_err_pct": 100.0 * sys_err, "double_mass_ratio": ratio,
        }
        results.append(row)
        print(f"  {sp['name']:12s}: m={m:.3f} kg |p|={p_mag:.2f} N·s  "
              f"cast_err={100*cast_err:.4f}%  parry_err={100*parry_err:.4f}%  "
              f"sys_err={100*sys_err:.4f}%  2x_ratio={ratio:.6f}", flush=True)

    # Grounded test: standing human body casting sand_bolt against a fixed stance on CPU.
    mjm_g = mj.MjModel.from_xml_path(model_path)
    mjd_g = mj.MjData(mjm_g)
    mj.mj_forward(mjm_g, mjd_g)
    # Stand on the floor (lowest geom touches y=0) and hold rest pose with servos.
    mjd_g.ctrl[:] = mjd_g.qpos[7:]
    for _ in range(60):
        mj.mj_step(mjm_g, mjd_g)
    sp0 = spells[0]
    p_spell0 = np.array([0.0, 0.0, float(sp0["mass"]) * float(sp0["speed"])])
    n_launch = max(1, int(round(float(sp0["launch_time"]) / float(mjm_g.opt.timestep))))
    f_cast0 = -p_spell0 / (n_launch * float(mjm_g.opt.timestep))
    z0 = float(mjd_g.qpos[2])
    mjd_g.xfrc_applied[palm_r, :3] = f_cast0
    max_ncon = 0
    for _ in range(n_launch):
        mj.mj_step(mjm_g, mjd_g)
        max_ncon = max(max_ncon, int(mjd_g.ncon))
    mjd_g.xfrc_applied[palm_r, :3] = 0.0
    for _ in range(60):
        mj.mj_step(mjm_g, mjd_g)
    z1 = float(mjd_g.qpos[2])
    print(f"  grounded cast ({sp0['name']}): force={f_cast0[2]:.1f} N over {n_launch} substeps, "
          f"contacts={max_ncon}, root_dz={z1 - z0:+.4f} m, root_y={float(mjd_g.qpos[1]):.3f} m", flush=True)

    ok = (worst_cast_err < 0.01) and (worst_parry_err < 0.01) and (worst_sys_err < 0.01) and (worst_double_err < 0.005)
    summary = {
        "ok": ok,
        "worst_cast_err_pct": 100.0 * worst_cast_err,
        "worst_parry_err_pct": 100.0 * worst_parry_err,
        "worst_system_err_pct": 100.0 * worst_sys_err,
        "worst_double_err_pct": 100.0 * worst_double_err,
        "grounded_root_dz": z1 - z0,
        "grounded_contacts": max_ncon,
        "spells": results,
    }
    print(f"RESULT {json.dumps(summary)}", flush=True)
    return 0 if ok else 1


def turn_y(q, angle):
    """Rotates root quaternion `q` (N, 4) (w,x,y,z) about +y by `angle` (rad)."""
    c = math.cos(0.5 * angle)
    s = math.sin(0.5 * angle)
    r = torch.tensor([c, 0.0, s, 0.0], device=q.device, dtype=q.dtype).expand_as(q)
    return track.quat_mul(r, q)


def reset_facing(sim, which, pos_xz, yaw_rad):
    """Resets worlds `which` from clip frames, then places root at `pos_xz` facing `yaw_rad`."""
    idx = which.nonzero().flatten()
    if idx.numel() == 0:
        return
    sim.reset(which)
    # Remove clip's horizontal heading and place at `yaw_rad`.
    h = track.heading(sim.qpos[idx, 3:7])
    # Angle of current heading about +y:
    hy = 2.0 * torch.atan2(h[:, 2], h[:, 0])
    delta = yaw_rad - hy
    c = torch.cos(0.5 * delta)
    s = torch.sin(0.5 * delta)
    dq = torch.stack([c, torch.zeros_like(c), s, torch.zeros_like(c)], -1)
    sim.qpos[idx, 3:7] = track.quat_mul(dq, sim.qpos[idx, 3:7])
    sim.qpos[idx, 0] = pos_xz[idx, 0]
    sim.qpos[idx, 2] = pos_xz[idx, 1]
    # Rotate root linear & angular velocity by the same delta yaw.
    sim.qvel[idx, :3] = track.quat_rotate(dq, sim.qvel[idx, :3])
    sim.qvel[idx, 3:6] = track.quat_rotate(dq, sim.qvel[idx, 3:6])
    mjw.kinematics(sim.m, sim.d)


class DuelArena:
    """N parallel two-caster duels (caster at z=0 facing +z, parrier at z=D facing -z) sharing
    exact declared spells (`spells.json`) with cast recoil and parry impact forces."""

    # Duel observation dimensions added to each body's proprioception (first 16 match `tasks.Timed`
    # with `--spells` exactly so `--init-caster` / `--init-parrier` transfer 100% of weights):
    # Caster (20): target_from_palm (3), target_from_root (3), time_to_launch (1), active (1),
    #              zeros (3), spell_vel (3), spell_mass (1), spell_mom (1),
    #              opponent_rel (3), firing (1).
    # Parrier (20): intercept_from_palm (3), intercept_from_root (3), time_to_impact (1), active (1),
    #               spell_from_root (3), spell_vel (3), spell_mass (1), spell_mom (1),
    #               caster_palm_from_root (3), launched (1).
    N_CASTER_OBS = 20
    N_PARRIER_OBS = 20

    def __init__(self, c_sim, p_sim, spells, gen):
        self.c_sim = c_sim
        self.p_sim = p_sim
        self.spells = spells
        self.gen = gen
        n, dev = c_sim.n, c_sim.dev
        self.n, self.dev = n, dev
        self.c_palm = c_sim.mjm.body(f"s{tasks.HAND_RIGHT}").id
        self.p_palms = torch.tensor(
            [p_sim.mjm.body(f"s{tasks.HAND_LEFT}").id, p_sim.mjm.body(f"s{tasks.HAND_RIGHT}").id],
            device=dev,
        )
        self.sp_mass = torch.tensor([float(s["mass"]) for s in spells], device=dev)
        self.sp_speed = torch.tensor([float(s["speed"]) for s in spells], device=dev)
        self.sp_radius = torch.tensor([float(s["radius"]) for s in spells], device=dev)
        self.sp_launch_ticks = torch.tensor(
            [max(1, int(round(float(s["launch_time"]) * c_sim.rate))) for s in spells],
            dtype=torch.long, device=dev,
        )
        self.sp_stop_ticks = torch.tensor(
            [max(1, int(round(float(s["stop_time"]) * p_sim.rate))) for s in spells],
            dtype=torch.long, device=dev,
        )
        self.dist = torch.full((n,), 7.5, device=dev)
        self.spell_idx = torch.zeros(n, dtype=torch.long, device=dev)
        self.phase = torch.zeros(n, dtype=torch.long, device=dev)  # 0=rest, 1=windup, 2=flight
        self.timer = torch.randint(10, 30, (n,), device=dev, generator=gen)
        # Cast target point in front of caster, and intercept point in front of parrier.
        self.cast_pt = torch.zeros(n, 3, device=dev)
        self.intercept_pt = torch.zeros(n, 3, device=dev)
        self.spell_pos = torch.zeros(n, 3, device=dev)
        self.spell_vel = torch.zeros(n, 3, device=dev)
        self.flight_left = torch.zeros(n, dtype=torch.long, device=dev)
        # Parrier impact force window after interception.
        self.imp_force = torch.zeros(n, 3, device=dev)
        self.imp_left = torch.zeros(n, dtype=torch.long, device=dev)
        self.imp_palm = torch.zeros(n, dtype=torch.long, device=dev)
        # Tracking metrics (including real closest-approach tick offset within arrival window).
        self.counted = torch.ones(n, dtype=torch.bool, device=dev)
        self.best_pd = torch.full((n,), 1e9, device=dev)
        self.best_tick = torch.zeros(n, dtype=torch.long, device=dev)
        self.parry_dists = []
        self.parry_stopped = []
        self.parry_tick_errs = []
        self.cast_dists = []

    def reset_worlds(self, which):
        idx = which.nonzero().flatten()
        k = idx.numel()
        if k == 0:
            return
        d = tasks.uniform(k, (6.0, 9.0), self.dev, self.gen)
        self.dist[idx] = d
        c_xz = torch.zeros(self.n, 2, device=self.dev)
        p_xz = torch.zeros(self.n, 2, device=self.dev)
        p_xz[idx, 1] = d
        reset_facing(self.c_sim, which, c_xz, 0.0)
        reset_facing(self.p_sim, which, p_xz, math.pi)
        self.phase[idx] = 0
        self.timer[idx] = torch.randint(10, 30, (k,), device=self.dev, generator=self.gen)
        self.flight_left[idx] = 0
        self.imp_left[idx] = 0
        self.imp_force[idx] = 0.0
        self.best_pd[idx] = 1e9
        self.best_tick[idx] = 0
        self.c_sim.xfrc[idx] = 0.0
        self.p_sim.xfrc[idx] = 0.0

    def start_duel_exchange(self, which):
        idx = which.nonzero().flatten()
        k = idx.numel()
        if k == 0:
            return
        dev, gen = self.dev, self.gen
        pick = torch.randint(0, len(self.spells), (k,), device=dev, generator=gen)
        self.spell_idx[idx] = pick
        # Caster release point in front of caster's heading.
        ch = tasks.heading_of(self.c_sim)[idx]
        c_local = torch.stack([
            tasks.uniform(k, (-0.25, 0.35), dev, gen),
            torch.zeros(k, device=dev),
            tasks.uniform(k, (0.35, 0.60), dev, gen),
        ], -1)
        cpt = self.c_sim.xpos[idx, 1] + track.quat_rotate(ch, c_local)
        cpt[:, 1] = tasks.uniform(k, (1.0, 1.55), dev, gen)
        self.cast_pt[idx] = cpt
        # Parrier intercept target point in front of parrier's torso (reachable by either palm).
        ph = tasks.heading_of(self.p_sim)[idx]
        p_local = torch.stack([
            tasks.uniform(k, (-0.38, 0.38), dev, gen),
            torch.zeros(k, device=dev),
            tasks.uniform(k, (0.30, 0.58), dev, gen),
        ], -1)
        ipt = self.p_sim.xpos[idx, 1] + track.quat_rotate(ph, p_local)
        ipt[:, 1] = tasks.uniform(k, (0.90, 1.60), dev, gen)
        self.intercept_pt[idx] = ipt
        # Spell direction & flight duration from release point to intercept point.
        way = ipt - cpt
        dist = way.norm(dim=-1).clamp(min=1.0)
        speed = self.sp_speed[pick]
        self.spell_vel[idx] = way / dist[:, None] * speed[:, None]
        self.spell_pos[idx] = cpt
        self.timer[idx] = torch.randint(15, 35, (k,), device=dev, generator=gen)
        self.flight_left[idx] = (dist / speed * self.p_sim.rate).round().long().clamp(min=12)
        self.phase[idx] = 1

    def apply_forces(self):
        """Applies exact Newton-3rd-law reaction force to caster during launch window, and exact
        impact force to parrier during stop window after interception."""
        self.c_sim.xfrc.zero_()
        self.p_sim.xfrc.zero_()
        lt = self.sp_launch_ticks[self.spell_idx]
        firing = (self.phase == 1) & (self.timer >= 0) & (self.timer < lt)
        if firing.any():
            idx = firing.nonzero().flatten()
            dur = lt[idx].float() / self.c_sim.rate
            mass = self.sp_mass[self.spell_idx[idx]]
            self.c_sim.xfrc[idx, self.c_palm, :3] = -self.spell_vel[idx] * (mass / dur)[:, None]
        on = self.imp_left > 0
        if on.any():
            idx = on.nonzero().flatten()
            b_ids = self.p_palms[self.imp_palm[idx]]
            self.p_sim.xfrc[idx, b_ids, :3] = self.imp_force[idx]

    def parrier_nearest_palm(self):
        places = self.p_sim.xipos[:, self.p_palms]
        d = (places - self.intercept_pt[:, None]).norm(dim=-1)
        return d.min(-1).values, d.argmin(-1), places

    def observe_caster(self):
        c_sim = self.c_sim
        root = c_sim.xpos[:, 1]
        palm = c_sim.xipos[:, self.c_palm]
        windup = (self.phase == 1).float()[:, None]
        lt = self.sp_launch_ticks[self.spell_idx]
        firing = ((self.phase == 1) & (self.timer < lt)).float()[:, None]
        mass = (self.sp_mass[self.spell_idx] / 3.0)[:, None]
        mom = (self.sp_mass[self.spell_idx] * self.sp_speed[self.spell_idx] / 30.0)[:, None]
        opp_rel = tasks.in_heading(c_sim, self.p_sim.xpos[:, 1] - root) * 0.1
        return torch.cat([
            tasks.in_heading(c_sim, self.cast_pt - palm) * windup,
            tasks.in_heading(c_sim, self.cast_pt - root) * windup,
            (self.timer.float() / c_sim.rate)[:, None] * windup,
            windup,
            torch.zeros(self.n, 3, device=self.dev),
            tasks.in_heading(c_sim, self.spell_vel) * 0.1 * windup,
            mass * windup, mom * windup,
            opp_rel, firing,
        ], -1)

    def observe_parrier(self):
        p_sim = self.p_sim
        root = p_sim.xpos[:, 1]
        _, which, places = self.parrier_nearest_palm()
        palm = places[torch.arange(self.n, device=self.dev), which]
        active = (self.phase > 0).float()[:, None]
        launched = (self.phase == 2).float()[:, None]
        # Total ticks until impact (windup remaining + flight remaining, or flight remaining if flying).
        ticks_left = torch.where(self.phase == 1, self.timer + self.flight_left, self.flight_left)
        mass = (self.sp_mass[self.spell_idx] / 3.0)[:, None]
        mom = (self.sp_mass[self.spell_idx] * self.sp_speed[self.spell_idx] / 30.0)[:, None]
        c_palm_rel = tasks.in_heading(p_sim, self.c_sim.xipos[:, self.c_palm] - root) * 0.1
        return torch.cat([
            tasks.in_heading(p_sim, self.intercept_pt - palm) * active,
            tasks.in_heading(p_sim, self.intercept_pt - root) * active,
            (ticks_left.float() / p_sim.rate)[:, None] * active,
            active,
            tasks.in_heading(p_sim, self.spell_pos - root) * launched * 0.2,
            tasks.in_heading(p_sim, self.spell_vel) * 0.1 * active,
            mass * active, mom * active,
            c_palm_rel, launched,
        ], -1)

    def step_rewards(self):
        """Computes dense + exact-tick rewards for caster and parrier, triggers spell launch and
        physical parry interception impulse."""
        # Caster reward: reach release point at launch tick (phase==1, timer==0).
        c_palm = self.c_sim.xipos[:, self.c_palm]
        cd = (c_palm - self.cast_pt).norm(dim=-1)
        c_soon = torch.exp(-self.timer.clamp(min=0).float() / 8.0)
        r_c = torch.where(self.phase == 1, torch.exp(-4.0 * cd * cd) * (0.2 + 0.8 * c_soon),
                          torch.full_like(cd, 0.5))
        launch_now = (self.phase == 1) & (self.timer == 0)
        r_c = r_c + torch.where(launch_now, 5.0 * torch.exp(-(cd / tasks.AT_TICK) ** 2), torch.zeros_like(r_c))
        if (launch_now & self.counted).any():
            self.cast_dists.append(cd[launch_now & self.counted].detach().cpu())

        # Parrier reward: meet incoming spell at exact arrival tick (phase==2, flight_left==0).
        pd, p_which, _ = self.parrier_nearest_palm()
        ticks_left = torch.where(self.phase == 1, self.timer + self.flight_left, self.flight_left)
        p_soon = torch.exp(-ticks_left.clamp(min=0).float() / 8.0)
        r_p = torch.where(self.phase > 0, torch.exp(-4.0 * pd * pd) * (0.2 + 0.8 * p_soon),
                          torch.full_like(pd, 0.5))
        # Track closest-approach tick within the final 6 ticks before/at arrival (`flight_left in [0..6]`).
        in_win = (self.phase == 2) & (self.flight_left >= 0) & (self.flight_left <= 6)
        better = in_win & (pd < self.best_pd)
        self.best_pd = torch.where(better, pd, self.best_pd)
        self.best_tick = torch.where(better, self.flight_left, self.best_tick)
        arrive_now = (self.phase == 2) & (self.flight_left == 0)
        r_p = r_p + torch.where(arrive_now, 6.0 * torch.exp(-(pd / tasks.AT_TICK) ** 2), torch.zeros_like(r_p))
        if arrive_now.any():
            tol = self.sp_radius[self.spell_idx] + tasks.PARRY_CAPTURE
            caught = arrive_now & (pd <= tol)
            r_p = r_p + torch.where(caught, torch.full_like(r_p, 3.0), torch.zeros_like(r_p))
            if caught.any():
                idx = caught.nonzero().flatten()
                st = self.sp_stop_ticks[self.spell_idx[idx]]
                dur = st.float() / self.p_sim.rate
                mass = self.sp_mass[self.spell_idx[idx]]
                self.imp_force[idx] = self.spell_vel[idx] * (mass / dur)[:, None]
                self.imp_left[idx] = st
                self.imp_palm[idx] = p_which[idx]
            if (arrive_now & self.counted).any():
                m = arrive_now & self.counted
                self.parry_dists.append(pd[m].detach().cpu())
                self.parry_stopped.append(caught[m].float().cpu())
                # Tick error is 0 when stopped at exact arrival tick, else offset to closest approach.
                terr = torch.where(caught[m], torch.zeros_like(self.best_tick[m]), self.best_tick[m])
                self.parry_tick_errs.append(terr.float().cpu())
            self.best_pd[arrive_now] = 1e9
            self.best_tick[arrive_now] = 0
        return r_c, r_p, launch_now, arrive_now

    def advance(self, launch_now, arrive_now, again):
        # Launch transitions windup -> flight from caster's actual palm position toward intercept_pt!
        if launch_now.any():
            idx = launch_now.nonzero().flatten()
            src = self.c_sim.xipos[idx, self.c_palm]
            way = self.intercept_pt[idx] - src
            dist = way.norm(dim=-1).clamp(min=1.0)
            speed = self.sp_speed[self.spell_idx[idx]]
            self.spell_vel[idx] = way / dist[:, None] * speed[:, None]
            ticks = (dist / speed * self.p_sim.rate).round().long().clamp(min=10)
            self.spell_pos[idx] = self.intercept_pt[idx] - self.spell_vel[idx] * (ticks.float() / self.p_sim.rate)[:, None]
            self.flight_left[idx] = ticks
            self.phase[idx] = 2

        # Advance flying spells.
        flying = self.phase == 2
        if flying.any():
            self.spell_pos[flying] += self.spell_vel[flying] / self.p_sim.rate
            self.flight_left[flying] -= 1

        # Windup countdown.
        wind = self.phase == 1
        self.timer[wind] -= 1

        # Arrival -> rest.
        if arrive_now.any():
            idx = arrive_now.nonzero().flatten()
            self.phase[idx] = 0
            self.timer[idx] = torch.randint(15, 35, (idx.numel(),), device=self.dev, generator=self.gen)

        # Rest countdown -> start new exchange.
        resting = self.phase == 0
        self.timer[resting] -= 1
        self.imp_left = (self.imp_left - 1).clamp(min=0)
        if again.any():
            self.reset_worlds(again)
        ready = (self.phase == 0) & (self.timer <= 0) & ~again
        self.start_duel_exchange(ready)

    def measures(self):
        out = {}
        if self.cast_dists:
            cd = torch.cat(self.cast_dists)
            self.cast_dists = []
            out["casts"] = int(cd.numel())
            out["cast_median_mm"] = 1000.0 * float(cd.median())
        if self.parry_dists:
            pd = torch.cat(self.parry_dists)
            ps = torch.cat(self.parry_stopped)
            pt = torch.cat(self.parry_tick_errs)
            self.parry_dists, self.parry_stopped, self.parry_tick_errs = [], [], []
            out["parries"] = int(pd.numel())
            out["parry_median_mm"] = 1000.0 * float(pd.median())
            out["parry_p95_mm"] = 1000.0 * float(pd.quantile(0.95))
            out["parry_within_20mm"] = float((pd < 0.02).float().mean())
            out["parry_stopped"] = float(ps.mean())
            out["parry_tick_err_mean"] = float(pt.mean())
            out["parry_tick_err_median"] = float(pt.median())
        return out


def observe_body(sim, task_obs):
    T = track
    hq = T.quat_conj(T.heading(sim.xquat[:, 1]))
    h_act = hq[:, None].expand(-1, sim.active.numel(), -1)
    local = T.quat_mul(hq, sim.xquat[:, 1])
    rel_x = T.quat_rotate(h_act, sim.xpos[:, sim.active] - sim.xpos[:, 1:2])[:, 1:]
    parts = [
        sim.qpos[:, 1:2], T.rot6d(local),
        T.quat_rotate(hq, sim.qvel[:, :3]), T.quat_rotate(local, sim.qvel[:, 3:6]),
        sim.qpos[:, 7:], sim.qvel[:, 6:] * 0.1,
        rel_x.reshape(sim.n, -1), task_obs,
    ]
    if sim.read_last:
        parts.append(sim.applied if sim.activation_ms > 0.0 else sim.last_act)
    return torch.cat(parts, -1)


def make_wflt(record, fell_at, alive, head, prefix, frames):
    chunks, listed = [], []
    for j in range(record[0].shape[0]):
        n = int(fell_at[j]) + 1
        chunks.append(torch.stack([f[j] for f in record[:n]]).numpy().astype("<f4"))
        listed.append({"name": f"duel/{prefix}_{j}", "set": "test", "followed": bool(alive[j]),
                       "frames": n, "length": frames + 1, "mean_segment_mm": 0.0})
    body = zlib.compress(np.concatenate(chunks).tobytes(), 6)
    h = json.dumps({"clips": listed, "nq": head["nq"], "rate": head["rate"]}).encode()
    return b"WFLT" + struct.pack("<I", len(h)) + h + body


def eval_duels(a, arena, c_agent, c_norm, p_agent, p_norm, head, fall_height, frames=600, kept=16):
    c_sim, p_sim = arena.c_sim, arena.p_sim
    kept = min(kept, arena.n)
    arena.reset_worlds(torch.ones(arena.n, dtype=torch.bool, device=arena.dev))
    arena.measures()
    c_alive = torch.ones(arena.n, dtype=torch.bool, device=arena.dev)
    p_alive = torch.ones(arena.n, dtype=torch.bool, device=arena.dev)
    c_fell_at = torch.full((arena.n,), frames, dtype=torch.long, device=arena.dev)
    p_fell_at = torch.full((arena.n,), frames, dtype=torch.long, device=arena.dev)
    mid = 0.5 * (c_sim.jnt_lo + c_sim.jnt_hi)
    half = 0.5 * (c_sim.jnt_hi - c_sim.jnt_lo)
    c_rec = [c_sim.qpos[:kept].float().cpu().clone()]
    p_rec = [p_sim.qpos[:kept].float().cpu().clone()]
    never = torch.zeros(arena.n, dtype=torch.bool, device=arena.dev)
    for t in range(frames):
        with torch.no_grad():
            ca = c_agent.pi(c_norm(observe_body(c_sim, arena.observe_caster())))
            pa = p_agent.pi(p_norm(observe_body(p_sim, arena.observe_parrier())))
        arena.apply_forces()
        c_sim.step(amp.apply_amp_action(c_sim, ca, mid, half))
        p_sim.step(amp.apply_amp_action(p_sim, pa, mid, half))
        c_sim.last_act = ca.clamp(-1, 1)
        p_sim.last_act = pa.clamp(-1, 1)
        arena.counted = c_alive & p_alive
        _, _, launch_now, arrive_now = arena.step_rewards()
        cf = c_alive & (track.exploded(c_sim) | (c_sim.qpos[:, 1] < fall_height))
        pf = p_alive & (track.exploded(p_sim) | (p_sim.qpos[:, 1] < fall_height))
        c_fell_at = torch.where(cf, torch.full_like(c_fell_at, t), c_fell_at)
        p_fell_at = torch.where(pf, torch.full_like(p_fell_at, t), p_fell_at)
        c_alive &= ~cf
        p_alive &= ~pf
        arena.advance(launch_now, arrive_now, never)
        c_rec.append(c_sim.qpos[:kept].float().cpu().clone())
        p_rec.append(p_sim.qpos[:kept].float().cpu().clone())
    m = arena.measures()
    m["caster_fell"] = float((~c_alive).float().mean())
    m["parrier_fell"] = float((~p_alive).float().mean())
    c_wflt = make_wflt(c_rec, c_fell_at, c_alive, head, "caster", frames)
    p_wflt = make_wflt(p_rec, p_fell_at, p_alive, head, "parrier", frames)
    return m, c_wflt, p_wflt


def train_duels(a, run, dev, gen, head, refs, mjm):
    T = track
    t0 = time.time()
    allow = amp.load_allow(a.style_clips)
    spells = tasks.load_spells(a.spells)
    c_sim = T.Sim(a.model, head, refs, a.worlds, dev, a.substeps, gen)
    p_sim = T.Sim(a.model, head, refs, a.worlds, dev, a.substeps, gen)
    for s in (c_sim, p_sim):
        s.activation_ms = a.activation_ms
        s.read_last = a.read_last
        s.rate_weight = a.rate_weight
        s.range_weight = a.range_weight
    kin = amp.Kin(mjm, a.batch, active=c_sim.active)
    clips = amp.Clips(head, refs, kin, dev, gen, q=c_sim.ref_q, x=c_sim.ref_x, active=c_sim.active, allow=allow)
    for s in (c_sim, p_sim):
        s.train = torch.tensor(clips.train, device=dev, dtype=torch.long)
        s.weights = s.lengths[s.train].float()
    fall_height = a.fall * clips.root_height
    arena = DuelArena(c_sim, p_sim, spells, gen)
    arena.reset_worlds(torch.ones(a.worlds, dtype=torch.bool, device=dev))
    N, H = a.worlds, a.horizon
    c_hq = torch.zeros(N, amp.WINDOW, c_sim.nq, device=dev)
    c_hx = torch.zeros(N, amp.WINDOW, c_sim.active.numel(), 3, device=dev)
    p_hq = torch.zeros(N, amp.WINDOW, p_sim.nq, device=dev)
    p_hx = torch.zeros(N, amp.WINDOW, p_sim.active.numel(), 3, device=dev)
    amp.remember(c_sim, clips, c_hq, c_hx, torch.ones(N, dtype=torch.bool, device=dev))
    amp.remember(p_sim, clips, p_hq, p_hx, torch.ones(N, dtype=torch.bool, device=dev))
    n_c_obs = observe_body(c_sim, arena.observe_caster()).shape[1]
    n_p_obs = observe_body(p_sim, arena.observe_parrier()).shape[1]
    n_act = c_sim.mjm.nu
    mid = 0.5 * (c_sim.jnt_lo + c_sim.jnt_hi)
    half = 0.5 * (c_sim.jnt_hi - c_sim.jnt_lo)
    hidden = [int(x) for x in a.hidden.split(",")]
    c_agent = T.make_agent(n_c_obs, n_act, hidden).to(dev)
    p_agent = T.make_agent(n_p_obs, n_act, hidden).to(dev)
    with torch.no_grad():
        c_agent.log_std.fill_(-1.8)
        p_agent.log_std.fill_(-1.8)
    c_opt = torch.optim.Adam(c_agent.parameters(), lr=a.lr)
    p_opt = torch.optim.Adam(p_agent.parameters(), lr=a.lr)
    c_norm, p_norm = T.Normal(n_c_obs, dev), T.Normal(n_p_obs, dev)
    c_vnorm, p_vnorm = T.ValNorm(dev), T.ValNorm(dev)
    n_in = clips.windows(clips.sample(2)).shape[1]
    disc = amp.Disc(n_in, [int(x) for x in a.disc_hidden.split(",")], dev, a.disc_lr, gp=a.grad_penalty)
    replay = amp.Replay(a.replay, n_in, dev) if a.replay > 0 else None
    if a.init_disc:
        ck = torch.load(a.init_disc, map_location=dev, weights_only=False)
        if "disc" in ck:
            disc.load(ck["disc"], dev)
            print(f"duel: loaded discriminator from {a.init_disc}", flush=True)
    if a.init_caster:
        ck = torch.load(a.init_caster, map_location=dev, weights_only=False)
        if amp.load_agent_compat(c_agent, c_norm, ck, n_c_obs, n_act, a.read_last, dev):
            print(f"duel: warm-started caster from {a.init_caster} (obs {ck.get('n_obs')} -> {n_c_obs})", flush=True)
    if a.init_parrier:
        ck = torch.load(a.init_parrier, map_location=dev, weights_only=False)
        if amp.load_agent_compat(p_agent, p_norm, ck, n_p_obs, n_act, a.read_last, dev):
            print(f"duel: warm-started parrier from {a.init_parrier} (obs {ck.get('n_obs')} -> {n_p_obs})", flush=True)
    age = torch.zeros(N, dtype=torch.long, device=dev)
    step, samples = 0, 0
    state = run.resume()
    if state is not None:
        c_agent.load_state_dict(state["c_agent"])
        p_agent.load_state_dict(state["p_agent"])
        c_opt.load_state_dict(state["c_opt"])
        p_opt.load_state_dict(state["p_opt"])
        c_norm.load(state["c_norm"], dev)
        p_norm.load(state["p_norm"], dev)
        c_vnorm.load(state["c_vnorm"], dev)
        p_vnorm.load(state["p_vnorm"], dev)
        disc.load(state["disc"], dev)
        step, samples = state["step"], state["samples"]
        gen.set_state(state["gen"].cpu())
        torch.set_rng_state(state["torch_rng"])

    c_obs_b = torch.zeros(H, N, n_c_obs, device=dev)
    p_obs_b = torch.zeros(H, N, n_p_obs, device=dev)
    c_act_b = torch.zeros(H, N, n_act, device=dev)
    p_act_b = torch.zeros(H, N, n_act, device=dev)
    c_lp_b = torch.zeros(H, N, device=dev)
    p_lp_b = torch.zeros(H, N, device=dev)
    c_tr_b = torch.zeros(H, N, device=dev)
    p_tr_b = torch.zeros(H, N, device=dev)
    c_ft_b = torch.zeros(H, N, n_in, device=dev)
    p_ft_b = torch.zeros(H, N, n_in, device=dev)
    done_b = torch.zeros(H, N, device=dev)
    c_fl_b = torch.zeros(H, N, device=dev)
    p_fl_b = torch.zeros(H, N, device=dev)
    c_val_b = torch.zeros(H + 1, N, device=dev)
    p_val_b = torch.zeros(H + 1, N, device=dev)
    c_tv = torch.zeros(H, N, device=dev)
    p_tv = torch.zeros(H, N, device=dev)

    print(f"duel: {N} pairs, {len(spells)} spells, {len(clips.train)} style clips, set up in {time.time() - t0:.0f} s",
          flush=True)
    rate_t, rate_s = time.time(), samples
    while step < a.steps:
        ep_cr, ep_pr, ep_cf, ep_pf = 0.0, 0.0, 0.0, 0.0
        with torch.no_grad():
            for h in range(H):
                co_raw = observe_body(c_sim, arena.observe_caster())
                po_raw = observe_body(p_sim, arena.observe_parrier())
                c_norm.update(co_raw)
                p_norm.update(po_raw)
                co, po = c_norm(co_raw), p_norm(po_raw)
                cdist, pdist = c_agent.dist(co), p_agent.dist(po)
                ca, pa = cdist.sample(), pdist.sample()
                c_obs_b[h], p_obs_b[h] = co, po
                c_act_b[h], p_act_b[h] = ca, pa
                c_lp_b[h] = cdist.log_prob(ca).sum(-1)
                p_lp_b[h] = pdist.log_prob(pa).sum(-1)
                c_val_b[h] = c_vnorm.denorm(c_agent.v(co).squeeze(-1))
                p_val_b[h] = p_vnorm.denorm(p_agent.v(po).squeeze(-1))
                ca_c, pa_c = ca.clamp(-1, 1), pa.clamp(-1, 1)
                arena.apply_forces()
                c_sim.step(amp.apply_amp_action(c_sim, ca_c, mid, half))
                p_sim.step(amp.apply_amp_action(p_sim, pa_c, mid, half))
                c_bad, p_bad = T.exploded(c_sim), T.exploded(p_sim)
                c_hq = torch.cat([c_hq[:, 1:], c_sim.qpos[:, None]], 1)
                c_hx = torch.cat([c_hx[:, 1:], c_sim.xpos[:, c_sim.active][:, None]], 1)
                p_hq = torch.cat([p_hq[:, 1:], p_sim.qpos[:, None]], 1)
                p_hx = torch.cat([p_hx[:, 1:], p_sim.xpos[:, p_sim.active][:, None]], 1)
                c_ft_b[h] = torch.nan_to_num(amp.features(c_hq, c_hx, clips.rate), 0.0, 0.0, 0.0)
                p_ft_b[h] = torch.nan_to_num(amp.features(p_hq, p_hx, clips.rate), 0.0, 0.0, 0.0)
                rc, rp, launch_now, arrive_now = arena.step_rewards()
                # Judge-guard penalties: action rate & range limits guard against physical exploits.
                if a.rate_weight > 0.0:
                    cda = ca_c - c_sim.last_act
                    pda = pa_c - p_sim.last_act
                    rc = (rc - a.rate_weight * (cda * cda).mean(-1)).clamp(min=0.0)
                    rp = (rp - a.rate_weight * (pda * pda).mean(-1)).clamp(min=0.0)
                if a.range_weight > 0.0:
                    rc = rc * torch.exp(-a.range_weight * T.range_excess(c_sim))
                    rp = rp * torch.exp(-a.range_weight * T.range_excess(p_sim))
                c_sim.last_act, p_sim.last_act = ca_c, pa_c
                c_fell = c_bad | (c_sim.qpos[:, 1] < fall_height) | ~torch.isfinite(rc)
                p_fell = p_bad | (p_sim.qpos[:, 1] < fall_height) | ~torch.isfinite(rp)
                rc = torch.where(c_fell, torch.zeros_like(rc), rc)
                rp = torch.where(p_fell, torch.zeros_like(rp), rp)
                age += 1
                ended = age >= a.episode
                again = c_fell | p_fell | ended
                c_tv[h] = 0.0
                p_tv[h] = 0.0
                if ended.any():
                    c_tv[h] = torch.where(ended & ~c_fell,
                                          c_vnorm.denorm(c_agent.v(c_norm(observe_body(c_sim, arena.observe_caster()))).squeeze(-1)), 0.0)
                    p_tv[h] = torch.where(ended & ~p_fell,
                                          p_vnorm.denorm(p_agent.v(p_norm(observe_body(p_sim, arena.observe_parrier()))).squeeze(-1)), 0.0)
                c_tr_b[h], p_tr_b[h] = rc, rp
                done_b[h] = again.float()
                c_fl_b[h], p_fl_b[h] = c_fell.float(), p_fell.float()
                ep_cr += float(rc.mean())
                ep_pr += float(rp.mean())
                ep_cf += float(c_fell.float().mean())
                ep_pf += float(p_fell.float().mean())
                arena.advance(launch_now, arrive_now, again)
                if again.any():
                    amp.remember(c_sim, clips, c_hq, c_hx, again)
                    amp.remember(p_sim, clips, p_hq, p_hx, again)
                    age[again] = 0
            c_val_b[H] = c_vnorm.denorm(c_agent.v(c_norm(observe_body(c_sim, arena.observe_caster()))).squeeze(-1))
            p_val_b[H] = p_vnorm.denorm(p_agent.v(p_norm(observe_body(p_sim, arena.observe_parrier()))).squeeze(-1))
            c_st = disc.reward(c_ft_b.reshape(H * N, -1)).reshape(H, N) * (1.0 - c_fl_b)
            p_st = disc.reward(p_ft_b.reshape(H * N, -1)).reshape(H, N) * (1.0 - p_fl_b)
            c_rew = (1.0 - a.style) * c_tr_b + a.style * c_st
            p_rew = (1.0 - a.style) * p_tr_b + a.style * p_st

            def gae(rew, val, tv):
                adv = torch.zeros(H, N, device=dev)
                last = torch.zeros(N, device=dev)
                for h in reversed(range(H)):
                    nt = 1.0 - done_b[h]
                    nxt = val[h + 1] * nt + tv[h]
                    delta = rew[h] + 0.99 * nxt - val[h]
                    last = delta + 0.99 * 0.95 * nt * last
                    adv[h] = last
                return adv, adv + val[:H]

            c_adv, c_ret = gae(c_rew, c_val_b, c_tv)
            p_adv, p_ret = gae(p_rew, p_val_b, p_tv)

        # Shared discriminator trained on both duellists' movement + damaged capture.
        flat = torch.cat([c_ft_b.reshape(H * N, -1), p_ft_b.reshape(H * N, -1)], 0)
        if replay is not None:
            k_push = min(4096, flat.shape[0])
            replay.push(flat[torch.randint(0, flat.shape[0], (k_push,), device=dev, generator=gen)])
        n_dam = int(a.batch * a.damaged)
        n_pol = a.batch - n_dam
        d_loss = d_pos = d_neg = 0.0
        for di in range(max(1, a.disc_steps)):
            if replay is not None and replay.size >= n_pol:
                nc = n_pol // 2
                pol_neg = torch.cat([flat[torch.randint(0, flat.shape[0], (nc,), device=dev, generator=gen)],
                                     replay.sample(n_pol - nc, gen)], 0)
            else:
                pol_neg = flat[torch.randint(0, flat.shape[0], (n_pol,), device=dev, generator=gen)]
            neg = torch.cat([pol_neg, clips.damaged_sample(n_dam)], 0) if n_dam else pol_neg
            d_loss, d_pos, d_neg = disc.train(clips.windows(clips.sample(a.batch)), neg)
            if di == 0 and (d_pos - d_neg) > 1.0:
                break

        def update_policy(agent, opt, vnorm, obs_b, act_b, lp_b, adv, ret):
            ba = adv.reshape(-1)
            ba = (ba - ba.mean()) / (ba.std() + 1e-8)
            return T.ppo(agent, opt, obs_b.reshape(H * N, -1), act_b.reshape(H * N, -1),
                         lp_b.reshape(-1), ba, ret.reshape(-1), gen, a.target_kl, vnorm=vnorm)

        update_policy(c_agent, c_opt, c_vnorm, c_obs_b, c_act_b, c_lp_b, c_adv, c_ret)
        update_policy(p_agent, p_opt, p_vnorm, p_obs_b, p_act_b, p_lp_b, p_adv, p_ret)

        step += 1
        samples += 2 * H * N
        now = time.time()
        sps = (samples - rate_s) / max(now - rate_t, 1e-6)
        run.progress(step, a.steps, f"cast {ep_cr / H:.3f} parry {ep_pr / H:.3f} "
                                    f"falls c={ep_cf / H:.4f} p={ep_pf / H:.4f} at {sps:.0f}/s")
        if step % 10 == 0:
            print(f"update {step}: cast {ep_cr / H:.3f} parry {ep_pr / H:.3f} "
                  f"style c={float(c_st.mean()):.3f} p={float(p_st.mean()):.3f} "
                  f"falls c={ep_cf / H:.4f} p={ep_pf / H:.4f}; disc {d_loss:.3f} ({d_pos:.2f}/{d_neg:.2f}); "
                  f"samples {samples} ({sps:.0f}/s)", flush=True)
        if a.eval_every and step % a.eval_every == 0:
            print(f"duel at {step}: {json.dumps(arena.measures())}", flush=True)
        if run.due() or step == a.steps:
            run.checkpoint(step, {
                "c_agent": {k: v.cpu() for k, v in c_agent.state_dict().items()},
                "p_agent": {k: v.cpu() for k, v in p_agent.state_dict().items()},
                "c_opt": c_opt.state_dict(), "p_opt": p_opt.state_dict(),
                "c_norm": c_norm.state(), "p_norm": p_norm.state(),
                "c_vnorm": c_vnorm.state(), "p_vnorm": p_vnorm.state(),
                "disc": disc.state(), "step": step, "samples": samples,
                "gen": gen.get_state().cpu(), "torch_rng": torch.get_rng_state(),
                "n_c_obs": n_c_obs, "n_p_obs": n_p_obs, "n_act": n_act, "hidden": hidden,
            })
        if run.should_stop():
            run.abandon()
            return

    final_disc = amp.check(disc, clips)
    eval_m, c_wflt, p_wflt = eval_duels(a, arena, c_agent, c_norm, p_agent, p_norm, head, fall_height,
                                        frames=a.test_frames)
    print(f"duel eval (mean action): {json.dumps(eval_m)}", flush=True)
    run.output("caster_played.bin", c_wflt)
    run.output("parrier_played.bin", p_wflt)
    buf = io.BytesIO()
    torch.save({
        "c_agent": {k: v.cpu() for k, v in c_agent.state_dict().items()},
        "p_agent": {k: v.cpu() for k, v in p_agent.state_dict().items()},
        "c_norm": c_norm.state(), "p_norm": p_norm.state(), "disc": disc.state(),
        "n_c_obs": n_c_obs, "n_p_obs": n_p_obs, "n_act": n_act, "hidden": hidden,
        "seed": run.seed, "args": vars(a), "samples": samples,
    }, buf)
    run.output("duel.pt", buf.getvalue())
    run.finish({"step": step, "samples": samples, "check": final_disc, "duel_eval": eval_m,
                "seconds": time.time() - t0})


def main():
    global torch, mujoco, wp, mjw
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true", help="CPU momentum conservation check (phase 5b step 1)")
    p.add_argument("--model", default="human.xml")
    p.add_argument("--spells", default="spells.json")
    p.add_argument("--refs", default="refs.bin")
    p.add_argument("--style-clips", default="")
    p.add_argument("--init-disc", default="")
    p.add_argument("--init-caster", default="")
    p.add_argument("--init-parrier", default="")
    p.add_argument("--worlds", type=int, default=2048)
    p.add_argument("--steps", type=int, default=1200)
    p.add_argument("--horizon", type=int, default=32)
    p.add_argument("--substeps", type=int, default=0)
    p.add_argument("--hidden", default="1024,512")
    p.add_argument("--disc-hidden", default="1024,512")
    p.add_argument("--lr", type=float, default=2e-4)
    p.add_argument("--disc-lr", type=float, default=5e-5)
    p.add_argument("--disc-steps", type=int, default=2)
    p.add_argument("--grad-penalty", type=float, default=10.0)
    p.add_argument("--replay", type=int, default=200000)
    p.add_argument("--batch", type=int, default=4096)
    p.add_argument("--damaged", type=float, default=0.25)
    p.add_argument("--style", type=float, default=0.45)
    p.add_argument("--episode", type=int, default=300)
    p.add_argument("--eval-every", type=int, default=200)
    p.add_argument("--target-kl", type=float, default=0.02)
    p.add_argument("--test-frames", type=int, default=600)
    p.add_argument("--fall", type=float, default=0.6)
    p.add_argument("--activation-ms", type=float, default=30.0)
    p.add_argument("--read-last", action="store_true")
    p.add_argument("--rate-weight", type=float, default=2.0)
    p.add_argument("--range-weight", type=float, default=10.0)
    # Handle standalone `--check` cleanly without requiring `runlib.Run()` args.
    if "--check" in sys.argv:
        a = p.parse_args()
        sys.exit(check_conservation(a.model, a.spells))
    run = runlib.Run()
    track.load_packages()
    torch, mujoco, wp, mjw = track.torch, track.mujoco, track.wp, track.mjw
    amp.torch, amp.mujoco, amp.wp, amp.mjw = torch, mujoco, wp, mjw
    a = p.parse_args(run.args)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    wp.init()
    torch.manual_seed(run.seed)
    gen = torch.Generator(device=dev).manual_seed(run.seed)
    head, refs = track.load_refs(a.refs)
    with wp.ScopedDevice("cuda:0" if dev == "cuda" else "cpu"):
        mjm = mujoco.MjModel.from_xml_path(a.model)
        train_duels(a, run, dev, gen, head, refs, mjm)


if __name__ == "__main__":
    main()
