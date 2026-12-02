"""The tasks of the net that moves under the prior of style (docs/plans/bodies-and-movement.md,
phase 5 steps 14 and 15): each gives the net what it must know of its goal, the reward for it each
frame and its measures. `tools/movement/amp.py --task NAME` trains a net on one.

- `walk`: the solver's wish, a speed and a direction on the ground, changed at random every two
  to five seconds (step 14).
- `cast`: the right palm at a point at a tick, the timed goal of `engine::body::motion::reaching`
  as a skill with no capture: a point within the arm's reach in front of the body, 0.4 to 1.5 s
  ahead; then a rest, and the next.
- `parry`: a spell thrown at the body (a point that flies straight, 8 to 15 m/s, from 6 to 10 m
  away), met by either palm at the place and the tick it reaches the body's front.
- `dodge`: a spell thrown at the body's trunk or head, avoided: no part of the body within its
  radius as it passes, the body held near where it was.

A palm is its hand's centre of mass. Every place and velocity the net reads is in the frame of the
root's heading (y up, z ahead, x to the left), as the tracker's are. A goal's tick is a frame of
the simulator (30 a second): each task measures, at its goal's tick, the palm's distance from its
point (`cast`, `parry`) or whether the body was hit (`dodge`).
"""

import json
import math

import torch

import track

T = track

# The goals' ranges, in the heading frame (m) and in frames.
REACH_SIDE = (-0.45, 0.45)
REACH_AHEAD = (0.25, 0.65)
REACH_HEIGHT = (0.8, 1.7)
CAST_TICKS = (12, 45)
REST_TICKS = (10, 40)
SPELL_SPEED = (8.0, 15.0)
SPELL_FROM = (6.0, 10.0)
SPELL_RADIUS = 0.12
# The reward of a timed goal: dense toward the point (sharper as the tick nears), and at the tick
# a bonus by the distance in units of this (m).
AT_TICK = 0.04
# Capture radius for physical parry interception (m): spell radius + palm capture allowance.
PARRY_CAPTURE = 0.14


def load_spells(path):
    """Loads spell declarations exported from game/rules/spells.wrela (`spells.json`)."""
    if not path:
        return None
    with open(path) as f:
        data = json.load(f)
    if not data:
        raise ValueError(f"empty spells file {path}")
    return data


def uniform(n, lo_hi, device, gen):
    lo, hi = lo_hi
    return lo + (hi - lo) * torch.rand(n, device=device, generator=gen)


def heading_of(sim):
    return T.heading(sim.xquat[:, 1])


def in_heading(sim, v):
    """World vectors `v` (N, 3) in the root's heading frame."""
    return T.quat_rotate(T.quat_conj(heading_of(sim)), v)


class Walk:
    """The solver's wish: a velocity on the ground."""

    name = "walk"
    n_obs = 2

    def __init__(self, sim, gen, fastest=2.0):
        self.sim, self.gen, self.fastest = sim, gen, fastest
        n, dev = sim.n, sim.dev
        self.wish = self.new(n)
        self.left = torch.randint(60, 150, (n,), device=dev, generator=gen)
        self.since = torch.zeros(n, dtype=torch.long, device=dev)
        self.errors = []
        self.counted = torch.ones(n, dtype=torch.bool, device=dev)

    def new(self, n):
        a = torch.rand(n, device=self.sim.dev, generator=self.gen) * 2.0 * math.pi
        s = torch.rand(n, device=self.sim.dev, generator=self.gen) * self.fastest
        return torch.stack([s * torch.cos(a), s * torch.sin(a)], -1)

    def observe(self):
        w = torch.zeros(self.sim.n, 3, device=self.sim.dev)
        w[:, 0], w[:, 2] = self.wish[:, 0], self.wish[:, 1]
        return in_heading(self.sim, w)[:, [0, 2]]

    def reward(self, hist_q, rate):
        v = (hist_q[:, -1, [0, 2]] - hist_q[:, -2, [0, 2]]) * rate
        e = ((v - self.wish) ** 2).sum(-1)
        # The error a second after the wish changed, on.
        settled = (self.since >= 30) & self.counted
        if settled.any():
            self.errors.append(e[settled].sqrt().detach().cpu())
        return torch.exp(-2.5 * e)

    def after(self, again):
        self.left -= 1
        self.since += 1
        change = (self.left <= 0) | again
        self.since[change] = 0
        k = int(change.sum())
        if k:
            self.wish[change] = self.new(k)
            self.left[change] = torch.randint(60, 150, (k,), device=self.sim.dev, generator=self.gen)

    def apply_forces(self):
        pass

    def measures(self):
        if not self.errors:
            return {}
        e = torch.cat(self.errors)
        self.errors = []
        return {"frames": int(e.numel()), "median_speed_error": float(e.median()),
                "p95_speed_error": float(e.quantile(0.95))}


class Timed:
    """A palm at a point at a tick (`cast`: the right palm, a still point; `parry`: either palm,
    the point a thrown spell's place where it reaches the body's front). When `spells` (loaded from
    `spells.json`, exported from `game/rules/spells.wrela`) is given, casting imparts exact reaction
    impulse `-m * v` over `launch_time` on the casting palm, and parrying imparts exact impact
    impulse `+m * v` over `stop_time` on the parrying palm (phase 5b step 1 & 2)."""

    def __init__(self, sim, gen, palms, thrown, spells=None):
        self.sim, self.gen, self.thrown = sim, gen, thrown
        self.palms = torch.tensor([sim.mjm.body(f"s{s}").id for s in palms], device=sim.dev)
        self.spells = spells
        self.n_obs = 16 if spells else 14
        n, dev = sim.n, sim.dev
        if spells:
            self.sp_mass = torch.tensor([float(s["mass"]) for s in spells], device=dev)
            self.sp_speed = torch.tensor([float(s["speed"]) for s in spells], device=dev)
            self.sp_radius = torch.tensor([float(s["radius"]) for s in spells], device=dev)
            self.sp_launch_ticks = torch.tensor(
                [max(1, int(round(float(s["launch_time"]) * sim.rate))) for s in spells],
                dtype=torch.long, device=dev,
            )
            self.sp_stop_ticks = torch.tensor(
                [max(1, int(round(float(s["stop_time"]) * sim.rate))) for s in spells],
                dtype=torch.long, device=dev,
            )
            self.spell_idx = torch.zeros(n, dtype=torch.long, device=dev)
            # Active impulse delivery state: force (N) on `imp_body` for `imp_left` remaining ticks.
            self.imp_force = torch.zeros(n, 3, device=dev)
            self.imp_left = torch.zeros(n, dtype=torch.long, device=dev)
            self.imp_palm = torch.zeros(n, dtype=torch.long, device=dev)
            self.cast_dir = torch.zeros(n, 3, device=dev)
        self.point = torch.zeros(n, 3, device=dev)
        self.spell = torch.zeros(n, 3, device=dev)
        self.velocity = torch.zeros(n, 3, device=dev)
        self.left = torch.zeros(n, dtype=torch.long, device=dev)
        self.rest = torch.randint(*REST_TICKS, (n,), device=dev, generator=gen)
        self.active = torch.zeros(n, dtype=torch.bool, device=dev)
        self.errors = []
        self.stopped = []
        self.counted = torch.ones(n, dtype=torch.bool, device=dev)

    def palm_places(self):
        return self.sim.xipos[:, self.palms]

    def start(self, which):
        """New goals for the worlds `which`: a point in reach of the body as it stands now."""
        idx = which.nonzero().flatten()
        k = idx.numel()
        if k == 0:
            return
        sim, dev, gen = self.sim, self.sim.dev, self.gen
        local = torch.stack([uniform(k, REACH_SIDE, dev, gen), torch.zeros(k, device=dev),
                             uniform(k, REACH_AHEAD, dev, gen)], -1)
        h = heading_of(sim)[idx]
        p = sim.xpos[idx, 1] + T.quat_rotate(h, local)
        p[:, 1] = uniform(k, REACH_HEIGHT, dev, gen)
        self.point[idx] = p
        if self.spells:
            pick = torch.randint(0, len(self.spells), (k,), device=dev, generator=gen)
            self.spell_idx[idx] = pick
        if self.thrown:
            # From ahead of the body (within 60 degrees of its heading), at a speed: the tick is
            # when it reaches the point.
            turn = uniform(k, (-math.pi / 3, math.pi / 3), dev, gen)
            far = uniform(k, SPELL_FROM, dev, gen)
            up = uniform(k, (-0.5, 1.0), dev, gen)
            d = torch.stack([torch.sin(turn) * far, up, torch.cos(turn) * far], -1)
            src = p + T.quat_rotate(h, d)
            speed = self.sp_speed[self.spell_idx[idx]] if self.spells else uniform(k, SPELL_SPEED, dev, gen)
            way = p - src
            dist = way.norm(dim=-1)
            self.velocity[idx] = way / dist[:, None] * speed[:, None]
            ticks = (dist / speed * sim.rate).round().long().clamp(min=CAST_TICKS[0])
            # The spell starts where it must be to reach the point at its tick.
            self.spell[idx] = p - self.velocity[idx] * (ticks.float() / sim.rate)[:, None]
            self.left[idx] = ticks
        else:
            self.left[idx] = torch.randint(*CAST_TICKS, (k,), device=dev, generator=gen)
            if self.spells:
                # Cast forward in the body's heading direction (slightly pitched up/down).
                turn = uniform(k, (-0.25, 0.25), dev, gen)
                pitch = uniform(k, (-0.1, 0.2), dev, gen)
                cp = torch.cos(pitch)
                local_dir = torch.stack([torch.sin(turn) * cp, torch.sin(pitch), torch.cos(turn) * cp], -1)
                self.cast_dir[idx] = T.quat_rotate(h, local_dir)
                self.velocity[idx] = self.cast_dir[idx] * self.sp_speed[self.spell_idx[idx]][:, None]
        self.active[idx] = True

    def nearest(self):
        """Each world's distance from its point of its nearest palm."""
        d = (self.palm_places() - self.point[:, None]).norm(dim=-1)
        return d.min(-1).values, d.argmin(-1)

    def apply_forces(self):
        """Applies physical spell launch recoil (`cast`) or interception impact (`parry`) to the
        palm body in `sim.xfrc` so momentum is conserved identically across the launch/stop window."""
        if not self.spells:
            return
        sim = self.sim
        sim.xfrc.zero_()
        # Cast recoil: during the final `launch_ticks` leading up to release (`0 <= left < launch_ticks`),
        # push the casting palm backward by `-m * v / (launch_ticks / rate)`.
        if not self.thrown:
            lt = self.sp_launch_ticks[self.spell_idx]
            firing = self.active & (self.left >= 0) & (self.left < lt)
            if firing.any():
                idx = firing.nonzero().flatten()
                dur = lt[idx].float() / sim.rate
                mass = self.sp_mass[self.spell_idx[idx]]
                force = -self.velocity[idx] * (mass / dur)[:, None]
                sim.xfrc[idx, self.palms[0], :3] = force
        else:
            # Parry impact: active over `stop_ticks` after a parry interception.
            on = self.imp_left > 0
            if on.any():
                idx = on.nonzero().flatten()
                body_ids = self.palms[self.imp_palm[idx]]
                sim.xfrc[idx, body_ids, :3] = self.imp_force[idx]

    def observe(self):
        sim = self.sim
        root = sim.xpos[:, 1]
        _, which = self.nearest()
        palm = self.palm_places()[torch.arange(sim.n, device=sim.dev), which]
        act = self.active.float()[:, None]
        parts = [in_heading(sim, self.point - palm) * act, in_heading(sim, self.point - root) * act,
                 (self.left.float() / sim.rate)[:, None] * act, act]
        if self.thrown:
            parts += [in_heading(sim, self.spell - root) * act, in_heading(sim, self.velocity) * 0.1 * act]
        else:
            vel_obs = in_heading(sim, self.velocity) * 0.1 * act if self.spells else torch.zeros(sim.n, 3, device=sim.dev)
            parts += [torch.zeros(sim.n, 3, device=sim.dev), vel_obs]
        if self.spells:
            mass = self.sp_mass[self.spell_idx][:, None]
            mom = (self.sp_mass[self.spell_idx] * self.sp_speed[self.spell_idx])[:, None]
            parts += [(mass / 3.0) * act, (mom / 30.0) * act]
        return torch.cat(parts, -1)

    def reward(self, hist_q, rate):
        d, which = self.nearest()
        soon = torch.exp(-self.left.clamp(min=0).float() / 8.0)
        r = torch.where(self.active, torch.exp(-4.0 * d * d) * (0.2 + 0.8 * soon),
                        torch.full_like(d, 0.5))
        now = self.active & (self.left == 0)
        r = r + torch.where(now, 5.0 * torch.exp(-(d / AT_TICK) ** 2), torch.zeros_like(r))
        if self.spells and self.thrown and now.any():
            # Trigger physical parry impact force on palms that caught the spell at the tick.
            caught = now & (d <= (self.sp_radius[self.spell_idx] + PARRY_CAPTURE))
            if caught.any():
                idx = caught.nonzero().flatten()
                st = self.sp_stop_ticks[self.spell_idx[idx]]
                dur = st.float() / self.sim.rate
                mass = self.sp_mass[self.spell_idx[idx]]
                self.imp_force[idx] = self.velocity[idx] * (mass / dur)[:, None]
                self.imp_left[idx] = st
                self.imp_palm[idx] = which[idx]
            if (now & self.counted).any():
                self.stopped.append(caught[now & self.counted].float().cpu())
        if (now & self.counted).any():
            self.errors.append(d[now & self.counted].detach().cpu())
        return r

    def after(self, again):
        sim = self.sim
        self.spell += self.velocity / sim.rate
        if self.spells:
            self.imp_left = (self.imp_left - 1).clamp(min=0)
            self.imp_left[again] = 0
            self.imp_force[again] = 0.0
        due = self.active & (self.left <= 0)
        self.active &= ~due
        self.left -= self.active.long()
        self.rest[due] = torch.randint(*REST_TICKS, (int(due.sum()),), device=sim.dev, generator=self.gen)
        self.rest -= (~self.active).long()
        # A world started again rests first, as one at the end of a goal does.
        self.active &= ~again
        self.rest[again] = torch.randint(*REST_TICKS, (int(again.sum()),), device=sim.dev, generator=self.gen)
        self.start(~self.active & (self.rest <= 0))

    def measures(self):
        if not self.errors:
            return {}
        e = torch.cat(self.errors)
        self.errors = []
        out = {"goals": int(e.numel()), "median_mm": 1000.0 * float(e.median()),
               "p95_mm": 1000.0 * float(e.quantile(0.95)), "within_20mm": float((e < 0.02).float().mean())}
        if self.stopped:
            s = torch.cat(self.stopped)
            self.stopped = []
            out["stopped"] = float(s.mean())
        return out


class Dodge:
    """A spell thrown at the trunk or the head, avoided."""

    name = "dodge"
    n_obs = 10

    def __init__(self, sim, gen, aims):
        self.sim, self.gen = sim, gen
        self.aims = torch.tensor([sim.mjm.body(f"s{s}").id for s in aims], device=sim.dev)
        m = sim.mjm
        # The body's capsules (a centre, an axis along the geom's z, a half length and a radius).
        caps = [g for g in range(m.ngeom) if m.geom_type[g] == 3 and m.geom_bodyid[g] > 0]
        self.caps = torch.tensor(caps, device=sim.dev)
        self.cap_size = torch.tensor(m.geom_size[caps, :2], device=sim.dev, dtype=torch.float32)
        n, dev = sim.n, sim.dev
        self.spell = torch.zeros(n, 3, device=dev)
        self.velocity = torch.zeros(n, 3, device=dev)
        self.home = torch.zeros(n, 3, device=dev)
        self.left = torch.zeros(n, dtype=torch.long, device=dev)
        self.rest = torch.randint(*REST_TICKS, (n,), device=dev, generator=gen)
        self.active = torch.zeros(n, dtype=torch.bool, device=dev)
        self.hit = torch.zeros(n, dtype=torch.bool, device=dev)
        self.outcomes = []
        self.counted = torch.ones(n, dtype=torch.bool, device=dev)

    def clearance(self):
        """Each world's least distance between the spell's surface and a capsule's."""
        sim = self.sim
        c = sim.geom_xpos[:, self.caps]
        axis = sim.geom_zaxis(self.caps)
        half, radius = self.cap_size[:, 1], self.cap_size[:, 0]
        rel = self.spell[:, None] - c
        t = (rel * axis).sum(-1).clamp(-half, half)
        d = (rel - axis * t[..., None]).norm(dim=-1) - radius
        return d.min(-1).values - SPELL_RADIUS

    def start(self, which):
        idx = which.nonzero().flatten()
        k = idx.numel()
        if k == 0:
            return
        sim, dev, gen = self.sim, self.sim.dev, self.gen
        pick = torch.randint(0, self.aims.numel(), (k,), device=dev, generator=gen)
        target = sim.xipos[idx, self.aims[pick]]
        h = heading_of(sim)[idx]
        turn = uniform(k, (-math.pi / 3, math.pi / 3), dev, gen)
        far = uniform(k, SPELL_FROM, dev, gen)
        up = uniform(k, (-0.5, 1.0), dev, gen)
        src = target + T.quat_rotate(h, torch.stack([torch.sin(turn) * far, up, torch.cos(turn) * far], -1))
        speed = uniform(k, SPELL_SPEED, dev, gen)
        way = target - src
        dist = way.norm(dim=-1)
        self.velocity[idx] = way / dist[:, None] * speed[:, None]
        ticks = (dist / speed * sim.rate).round().long().clamp(min=CAST_TICKS[0])
        self.spell[idx] = target - self.velocity[idx] * (ticks.float() / sim.rate)[:, None]
        self.left[idx] = ticks
        self.home[idx] = sim.xpos[idx, 1]
        self.hit[idx] = False
        self.active[idx] = True

    def observe(self):
        sim = self.sim
        root = sim.xpos[:, 1]
        act = self.active.float()[:, None]
        away = in_heading(sim, root - self.home)[:, [0, 2]]
        return torch.cat([in_heading(sim, self.spell - root) * act, in_heading(sim, self.velocity) * 0.1 * act,
                          (self.left.float() / sim.rate)[:, None] * act, act, away], -1)

    def line_clearance(self):
        """Perpendicular distance from EVERY body capsule (`self.caps`) to the incoming spell's
        flight line (gives dense gradient to pull trunk, head, AND limbs out of the line of fire)."""
        sim = self.sim
        c = sim.geom_xpos[:, self.caps]
        radius = self.cap_size[:, 0]
        v = self.velocity
        v_hat = v / v.norm(dim=-1, keepdim=True).clamp(min=1e-6)
        rel = c - self.spell[:, None]
        proj = (rel * v_hat[:, None]).sum(-1, keepdim=True)
        perp = (rel - proj * v_hat[:, None]).norm(dim=-1) - radius[None, :]
        return perp.min(-1).values - SPELL_RADIUS

    def reward(self, hist_q, rate):
        sim = self.sim
        clear = self.clearance()
        lclear = self.line_clearance()
        self.hit |= self.active & (clear < 0.0)
        away = (sim.xpos[:, 1] - self.home)[:, [0, 2]].norm(dim=-1)
        near = torch.exp(-0.5 * away * away)
        # Dense reward for getting trunk/head out of the spell's flight line (+0.75) while staying
        # near home (+0.25); big +6 bonus on clean dodge and -5 penalty on getting hit.
        evade = (lclear.clamp(-0.2, 0.35) + 0.2) / 0.55
        r = torch.where(self.active, 0.25 * near + 0.75 * evade, 0.5 * near + 0.5)
        r = torch.where(self.active & self.hit, torch.full_like(r, -5.0), r)
        # It has passed (three ticks after the one it was thrown to reach), or it hit.
        passed = self.active & ~self.hit & (self.left < -int(0.1 * sim.rate))
        r = r + torch.where(passed, torch.full_like(r, 6.0), torch.zeros_like(r))
        ends = passed | (self.active & self.hit)
        if (ends & self.counted).any():
            self.outcomes.append((~self.hit[ends & self.counted]).float().cpu())
        self._ends = ends
        return r

    def after(self, again):
        sim = self.sim
        self.spell += self.velocity / sim.rate
        done = self._ends
        self.active &= ~done
        self.left -= self.active.long()
        self.rest[done] = torch.randint(*REST_TICKS, (int(done.sum()),), device=sim.dev, generator=self.gen)
        self.rest -= (~self.active).long()
        self.active &= ~again
        self.rest[again] = torch.randint(*REST_TICKS, (int(again.sum()),), device=sim.dev, generator=self.gen)
        self.start(~self.active & (self.rest <= 0))

    def apply_forces(self):
        pass

    def measures(self):
        if not self.outcomes:
            return {}
        o = torch.cat(self.outcomes)
        self.outcomes = []
        return {"spells": int(o.numel()), "avoided": float(o.mean())}


# The human's segments (game/world/human.wrela): the right hand, the left, and the trunk and head.
HAND_LEFT, HAND_RIGHT = 19, 24
TRUNK_AND_HEAD = (0, 2, 3, 4, 6)


def make(name, sim, gen, fastest=2.0, spells=None):
    if name == "walk":
        return Walk(sim, gen, fastest)
    if name == "cast":
        t = Timed(sim, gen, [HAND_RIGHT], thrown=False, spells=spells)
        t.name = "cast"
        return t
    if name == "parry":
        t = Timed(sim, gen, [HAND_LEFT, HAND_RIGHT], thrown=True, spells=spells)
        t.name = "parry"
        return t
    if name == "dodge":
        return Dodge(sim, gen, TRUNK_AND_HEAD)
    raise ValueError(f"no task {name}")
