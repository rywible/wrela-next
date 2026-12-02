"""The prior of style (docs/plans/bodies-and-movement.md, phase 5 step 14): a discriminator that
says how much a short stretch of movement looks like the capture, and a net that moves the body in
the simulator under it with no clip to follow. Run on Colab by the run tool:

    tools/movement/colab-run start NAME --gpu L4 --hours H --script tools/movement/amp.py \
        --file tools/movement/track.py --file .movement/sim-human/human.xml \
        --file .movement/sim-human/refs.bin -- --model human.xml [--steps S] ...

or here, for a smoke test (MuJoCo Warp runs on the CPU too, slowly):

    .movement/venv/bin/python tools/movement/amp.py --out /tmp/x --seed 1 --worlds 4 --steps 2 \
        --model .movement/sim-human/human.xml --refs .movement/sim-human/refs_smoke.bin

and with `--offline`, the discriminator alone against damaged capture (no simulation: the check
of its features), on the CPU here.

The method is published work's (docs/citations.md): X. B. Peng et al., "AMP: Adversarial Motion
Priors for Stylized Physics-Based Character Control" (2021): a least-squares discriminator of
pairs of frames with a penalty on its gradient at the capture, its score as a reward beside the
task's; PPO (J. Schulman et al., 2017). The net is rewarded for its task (`--task`, tools/movement/tasks.py:
the solver's wish of a speed and a direction, a cast, a parry or a dodge) and for the
discriminator's score; each world starts at a random frame of a random training clip. At the end a
goal test plays the task with the net's mean action and writes its first worlds' movement as a
filtered capture (`played.bin`) for the judge.

The discriminator sees one frame's state and its rates to the next, all from the qpos and the
simulator's kinematics in the same way for the capture, its damaged copies and the net's
movement: the root's height and tilt, the joints' numbers, each segment's place from the root,
all in the root's heading frame, their rates, and the root's speed and turn. Its negatives are the
net's movement and damaged copies of training clips (the judge's damages of phase 3: a faster
time, a slide of the root, noise on the joints, a root too high, a body that does not move).

The check (the plan's): each test clip's mean score above each of its damaged copies' (the
judge's 15 damages) in not less than 95% of pairs. It ends with one line: `RESULT {...}`.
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
import runlib  # noqa: E402
import tasks  # noqa: E402
import track  # noqa: E402

torch = mujoco = wp = mjw = None

# The judge's damages (tools/movement/judge, KINDS and AMOUNTS): times as fast, m/s of slide,
# rad of noise, m higher, and the body that does not move.
DAMAGES = [("faster", 1.25), ("faster", 1.5), ("faster", 2.0),
           ("slid", 0.2), ("slid", 0.5), ("slid", 1.0),
           ("noisy", 0.02), ("noisy", 0.05), ("noisy", 0.1),
           ("raised", 0.02), ("raised", 0.05), ("raised", 0.1),
           ("still", 1.0)]


class Kin:
    """The simulator's kinematics on a data of its own: each active segment's place for any qpos."""

    def __init__(self, mjm, batch, active=None):
        mjd = mujoco.MjData(mjm)
        mujoco.mj_forward(mjm, mjd)
        self.m = mjw.put_model(mjm)
        self.d = mjw.put_data(mjm, mjd, nworld=batch, nconmax=64, njmax=256, njmax_nnz=256 * mjm.nv)
        self.n = batch
        self.active = active
        self.qpos = wp.to_torch(self.d.qpos)
        self.xpos = wp.to_torch(self.d.xpos)

    def places(self, q):
        out = []
        for i in range(0, q.shape[0], self.n):
            k = min(self.n, q.shape[0] - i)
            self.qpos[:k] = q[i:i + k]
            mjw.kinematics(self.m, self.d)
            if self.active is not None:
                out.append(self.xpos[:k, self.active].clone())
            else:
                out.append(self.xpos[:k, 1:].clone())
        return torch.cat(out)


def quat_nlerp(a, b, u):
    b = torch.where((a * b).sum(-1, keepdim=True) < 0, -b, b)
    q = a * (1 - u) + b * u
    return q / q.norm(dim=-1, keepdim=True)


def rotvec(q):
    """The rotation vector of turn `q` (w, x, y, z), the shorter way round."""
    q = torch.where(q[..., :1] < 0, -q, q)
    s = q[..., 1:].norm(dim=-1, keepdim=True)
    a = 2.0 * torch.atan2(s, q[..., :1])
    return q[..., 1:] * torch.where(s > 1e-8, a / s.clamp(min=1e-8), torch.full_like(s, 2.0))


# The stretch the discriminator reads: this many frames (a third of a second at 30 a second), so
# that it sees the sway of a body that stands, which one pair of frames does not show.
WINDOW = 10
# The fastest time of a damaged training window (times as fast).
FASTEST = 2.5


def features(qs, xs, rate):
    """The discriminator's input for a stretch of frames `qs` (B, K, qpos) and `xs` (B, K, each
    active segment's place, root at index 0): the first frame's state in its root's heading frame,
    then for each frame after it the rates of that state from the frame before, and the root's
    speed and turn, all in the first frame's heading frame."""
    T = track
    B, K = qs.shape[0], qs.shape[1]
    hq = T.quat_conj(T.heading(qs[:, 0, 3:7]))
    hk = hq[:, None].expand(-1, K, -1)
    r = qs[:, :, 3:7]
    local = T.quat_mul(hk, r)
    ex = torch.tensor([1.0, 0.0, 0.0], device=qs.device).expand(B, K, 3)
    ey = torch.tensor([0.0, 1.0, 0.0], device=qs.device).expand(B, K, 3)
    rel = xs[:, :, 1:] - xs[:, :, :1]
    rel = T.quat_rotate(hk[:, :, None].expand(-1, -1, rel.shape[2], -1), rel).reshape(B, K, -1)
    st = torch.cat([qs[:, :, 1:2], T.quat_rotate(local, ex), T.quat_rotate(local, ey), qs[:, :, 7:], rel], -1)
    hk1 = hk[:, 1:]
    lin = T.quat_rotate(hk1, (qs[:, 1:, :3] - qs[:, :-1, :3]) * rate)
    ang = T.quat_rotate(hk1, rotvec(T.quat_mul(r[:, 1:], T.quat_conj(r[:, :-1]))) * rate)
    rates = torch.cat([(st[:, 1:] - st[:, :-1]) * rate * 0.1, lin, ang], -1)
    return torch.cat([st[:, 0], rates.reshape(B, -1)], -1)


def between(q, g, u):
    """The qpos a share `u` of the way from frame g to g + 1 (u in [0, 1))."""
    a, b = q[g], q[g + 1]
    out = a + (b - a) * u[..., None]
    out[..., 3:7] = quat_nlerp(a[..., 3:7], b[..., 3:7], u[..., None])
    return out


class Clips:
    """The clips' frames and the stretches of frames the discriminator reads, as they are and
    damaged."""

    def __init__(self, head, refs, kin, device, gen, q=None, x=None, active=None, allow=None,
                 balance_speed=False):
        self.q = torch.tensor(refs, device=device) if q is None else q
        self.starts = torch.tensor(head["starts"], device=device, dtype=torch.long)
        self.lengths = torch.tensor(head["lengths"], device=device, dtype=torch.long)
        self.rate = float(head["rate"])
        self.kin = kin
        self.dev = device
        self.gen = gen
        self.active = active
        self.x = kin.places(self.q) if x is None else x
        sets = head.get("sets") or ["training"] * len(head["names"])
        self.names = head["names"]
        def allowed(name):
            return not allow or any(name.startswith(p) for p in allow)
        self.train = [i for i, s in enumerate(sets) if s == "training" and allowed(self.names[i])]
        if not self.train:
            self.train = [i for i, s in enumerate(sets) if s == "training"] or list(range(len(sets)))
        self.test = [i for i, s in enumerate(sets) if s == "test"]
        self.k = torch.arange(WINDOW, device=device)
        # Each training frame that starts a stretch, at the fastest damaged time too.
        need = math.ceil(FASTEST * (WINDOW - 1)) + 2
        frames = [torch.arange(int(self.starts[c]), int(self.starts[c] + self.lengths[c]) - need, device=device)
                  for c in self.train if int(self.lengths[c]) > need]
        self.train_frames = torch.cat(frames)
        # Optional speed-regime stratification so short athletic run/sprint clips get equal
        # discriminator representation alongside long walking/standing clips.
        self.buckets = None
        if balance_speed and self.train_frames.numel() > 0:
            dx = (self.q[self.train_frames + 1, 0] - self.q[self.train_frames, 0]) * self.rate
            dz = (self.q[self.train_frames + 1, 2] - self.q[self.train_frames, 2]) * self.rate
            spd = torch.sqrt(dx * dx + dz * dz)
            edges = [(0.0, 0.35), (0.35, 1.55), (1.55, 2.40), (2.40, 1e9)]
            b = []
            for lo, hi in edges:
                m = (spd >= lo) & (spd < hi)
                if int(m.sum()) >= 32:
                    b.append(self.train_frames[m])
            if len(b) >= 2:
                self.buckets = b
                counts = [int(x.numel()) for x in b]
                print(f"amp: speed-balanced discriminator buckets: {counts}", flush=True)
        # The root's usual height: what a fall is measured against.
        self.root_height = float(self.q[self.train_frames, 1].median())

    def windows(self, g):
        i = g[:, None] + self.k
        return features(self.q[i], self.x[i], self.rate)

    def sample(self, n):
        if self.buckets is not None:
            nb = len(self.buckets)
            per = n // nb
            parts = []
            for bi, bk in enumerate(self.buckets):
                cnt = per + (1 if bi < (n % nb) else 0)
                if cnt > 0:
                    idx = torch.randint(0, bk.shape[0], (cnt,), device=self.dev, generator=self.gen)
                    parts.append(bk[idx])
            return torch.cat(parts, 0)
        i = torch.randint(0, self.train_frames.shape[0], (n,), device=self.dev, generator=self.gen)
        return self.train_frames[i]

    def places(self, qs):
        B, K = qs.shape[0], qs.shape[1]
        return self.kin.places(qs.reshape(B * K, -1)).reshape(B, K, -1, 3)

    def damaged(self, g, kind, amount, seed=None):
        """Stretches from frames `g` damaged as the judge damages a clip."""
        i = g[:, None] + self.k
        qs, xs = self.q[i].clone(), self.x[i].clone()
        t = self.k.float() / self.rate
        if kind == "faster":
            # Frame k of the faster clip is frame `amount` k of the clip.
            at = amount * self.k.float()
            j = g[:, None] + at.floor().long()
            qs = between(self.q, j, (at - at.floor()).expand_as(j))
            xs = self.places(qs)
        elif kind == "slid":
            qs[:, :, 0] += amount * t
            xs[:, :, :, 0] += amount * t[None, :, None]
        elif kind == "noisy":
            gen = torch.Generator(device=self.dev).manual_seed(seed or 0)
            qs[:, :, 7:] += amount * torch.randn(qs[:, :, 7:].shape, device=self.dev, generator=gen)
            xs = self.places(qs)
        elif kind == "raised":
            qs[:, :, 1] += amount
            xs[:, :, :, 1] += amount
        elif kind == "still":
            qs = qs[:, :1].expand_as(qs).clone()
            xs = xs[:, :1].expand_as(xs).clone()
        return features(qs, xs, self.rate)

    def damaged_sample(self, n):
        """`n` damaged stretches of random training frames, of a damage at random and an amount at
        random between none and twice the judge's largest."""
        g = self.sample(n)
        kinds = ["faster", "slid", "noisy", "raised", "still"]
        k = int(torch.randint(0, 5, (1,), generator=self.gen, device=self.dev))
        top = {"faster": FASTEST, "slid": 2.0, "noisy": 0.2, "raised": 0.2, "still": 1.0}[kinds[k]]
        u = float(torch.rand(1, generator=self.gen, device=self.dev))
        amount = 1.0 + u * (top - 1.0) if kinds[k] == "faster" else u * top
        seed = int(torch.randint(0, 1 << 30, (1,), generator=self.gen, device=self.dev))
        return self.damaged(g, kinds[k], amount, seed=seed)


class Replay:
    """Ring buffer of past policy feature windows so the AMP discriminator does not overfit to
    the current rollout and collapse the style reward (Peng et al. 2021)."""

    def __init__(self, cap, dim, device):
        self.cap = cap
        self.buf = torch.zeros(cap, dim, device=device, dtype=torch.float16)
        self.size = 0
        self.pos = 0

    def push(self, x):
        n = x.shape[0]
        if n >= self.cap:
            self.buf.copy_(x[-self.cap:].to(torch.float16))
            self.size = self.cap
            self.pos = 0
            return
        end = self.pos + n
        if end <= self.cap:
            self.buf[self.pos:end] = x.to(torch.float16)
        else:
            k = self.cap - self.pos
            self.buf[self.pos:] = x[:k].to(torch.float16)
            self.buf[:n - k] = x[k:].to(torch.float16)
        self.pos = end % self.cap
        self.size = min(self.cap, self.size + n)

    def sample(self, n, gen):
        i = torch.randint(0, self.size, (n,), device=self.buf.device, generator=gen)
        return self.buf[i].float()


class Disc(object):
    """The discriminator: least squares (capture 1, the rest -1), its gradient at the capture held
    small plus weight decay and logit regularisation (Peng et al. 2021), on normalised inputs."""

    def __init__(self, n_in, hidden, device, lr, gp=10.0, logit_reg=0.05):
        self.net = track.mlp(n_in, 1, hidden).to(device)
        self.norm = track.Normal(n_in, device)
        self.gp = gp
        self.logit_reg = logit_reg
        # Last linear layer (logit weights) gets dedicated L2 regularisation; hidden weights get
        # modest weight decay so the discriminator cannot saturate on high-dim windows.
        last = [m for m in self.net.modules() if isinstance(m, torch.nn.Linear)][-1]
        self.logit_layer = last
        self.opt = torch.optim.AdamW(self.net.parameters(), lr=lr, weight_decay=1e-4)

    def score(self, f):
        with torch.no_grad():
            return self.net(self.norm(f)).squeeze(-1)

    def reward(self, f):
        d = self.score(f)
        return (1.0 - 0.25 * (d - 1.0) ** 2).clamp(min=0.0)

    def train(self, pos, neg, gp=None):
        gp = self.gp if gp is None else gp
        self.norm.update(pos)
        p = self.norm(pos).requires_grad_(True)
        n = self.norm(neg)
        dp, dn = self.net(p).squeeze(-1), self.net(n).squeeze(-1)
        loss = ((dp - 1.0) ** 2).mean() + ((dn + 1.0) ** 2).mean()
        g = torch.autograd.grad(dp.sum(), p, create_graph=True)[0]
        loss = loss + gp * (g * g).sum(-1).mean()
        if self.logit_reg > 0.0:
            loss = loss + self.logit_reg * (self.logit_layer.weight ** 2).sum()
        self.opt.zero_grad()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(self.net.parameters(), 1.0)
        self.opt.step()
        return float(loss.detach()), float(dp.mean().detach()), float(dn.mean().detach())

    def state(self):
        return {"net": {k: v.cpu() for k, v in self.net.state_dict().items()}, "norm": self.norm.state(),
                "opt": self.opt.state_dict()}

    def load(self, s, device):
        self.net.load_state_dict(s["net"])
        self.norm.load(s["norm"], device)
        if "opt" in s:
            self.opt.load_state_dict(s["opt"])


def check(disc, clips):
    """The plan's check: each test clip's mean score against each of its 13 damaged copies (the
    judge's damages; its still body at one amount): the share of pairs where the clip scores
    higher, and per damage."""
    wins, total, per = 0, 0, {}
    for c in clips.test:
        s, n = int(clips.starts[c]), int(clips.lengths[c])
        need = 2 * (WINDOW - 1) + 2
        if n <= need:
            continue
        g = torch.arange(s, s + n - need, device=clips.dev)
        mine = float(disc.score(clips.windows(g)).mean())
        for i, (kind, amount) in enumerate(DAMAGES):
            other = float(disc.score(clips.damaged(g, kind, amount, seed=1000 * c + i)).mean())
            key = f"{kind} {amount}"
            w, t = per.get(key, (0, 0))
            per[key] = (w + int(mine > other), t + 1)
            wins += int(mine > other)
            total += 1
    return {"share": wins / max(total, 1), "pairs": total,
            "per": {k: w / t for k, (w, t) in per.items()}}


# ---- the net that moves under the prior ---------------------------------------------------------


def terrain_height(hf_grid, hf_span, wx, wz):
    """Bilinear terrain elevation at world (wx, wz). Returns 0 tensor when `hf_grid` is None."""
    if hf_grid is None:
        return torch.zeros_like(wx)
    n = hf_grid.shape[0]
    u = ((wx + hf_span) / (2.0 * hf_span)).clamp(0.0, 1.0) * (n - 1)
    v = ((-wz + hf_span) / (2.0 * hf_span)).clamp(0.0, 1.0) * (n - 1)
    c0 = u.floor().long().clamp(0, n - 2)
    r0 = v.floor().long().clamp(0, n - 2)
    fu = (u - c0.float()).clamp(0.0, 1.0)
    fv = (v - r0.float()).clamp(0.0, 1.0)
    h00 = hf_grid[r0, c0]
    h01 = hf_grid[r0, c0 + 1]
    h10 = hf_grid[r0 + 1, c0]
    h11 = hf_grid[r0 + 1, c0 + 1]
    return (1 - fv) * ((1 - fu) * h00 + fu * h01) + fv * ((1 - fu) * h10 + fu * h11)


def observe(sim, task):
    """The body's state in its heading's frame (active bodies only, continuous 6D root orientation)
    and what the task gives of its goal (`tasks`), in the same frame."""
    T = track
    root_q = sim.xquat[:, 1]
    root_x = sim.xpos[:, 1]
    hq_fwd = T.heading(root_q)
    hq = T.quat_conj(hq_fwd)
    local = T.quat_mul(hq, root_q)
    n = sim.n
    act_x = sim.xpos[:, sim.active]
    rel = act_x[:, 1:] - root_x[:, None]
    hf_grid = getattr(sim, "hf_grid", None)
    hf_span = getattr(sim, "hf_span", 12.0)
    h0 = terrain_height(hf_grid, hf_span, root_x[:, 0], root_x[:, 2])
    parts = [
        root_x[:, 1:2] - h0[:, None], T.rot6d(local), T.quat_rotate(hq, sim.qvel[:, :3]), T.quat_rotate(local, sim.qvel[:, 3:6]),
        sim.qpos[:, 7:], 0.1 * sim.qvel[:, 6:],
        T.quat_rotate(hq[:, None].expand(-1, rel.shape[1], -1), rel).reshape(n, -1),
        task.observe(),
    ]
    if hf_grid is not None or getattr(sim, "terrain_kind", "flat") != "flat":
        # 5-point local terrain scan around root in heading frame (m) for slopes/steps/rough ground.
        probes = torch.tensor([
            [0.0, 0.0, 0.45], [0.0, 0.0, 0.90], [0.0, 0.0, -0.45],
            [0.35, 0.0, 0.0], [-0.35, 0.0, 0.0],
        ], device=sim.dev)
        p_world = T.quat_rotate(hq_fwd[:, None].expand(-1, 5, -1), probes[None].expand(n, -1, -1))
        if hf_grid is not None:
            scan = terrain_height(hf_grid, hf_span, root_x[:, 0:1] + p_world[..., 0], root_x[:, 2:3] + p_world[..., 2]) - h0[:, None]
        elif getattr(sim, "slope_up_xz", None) is not None:
            # Elevation along -g_hat for tilted-gravity slope worlds.
            up_xz = sim.slope_up_xz
            scan = p_world[..., 0] * up_xz[:, 0:1] + p_world[..., 2] * up_xz[:, 1:2]
        else:
            scan = torch.zeros(n, 5, device=sim.dev)
        parts.append(scan)
    if sim.read_last:
        parts.append(sim.applied if sim.activation_ms > 0.0 else sim.last_act)
    return torch.cat(parts, -1)


def terrain_reset(sim, which):
    """Resets worlds `which` and lifts root onto local terrain heightfield when non-flat."""
    sim.reset(which)
    hf_grid = getattr(sim, "hf_grid", None)
    if hf_grid is not None:
        idx = which.nonzero().flatten()
        if idx.numel() > 0:
            h0 = terrain_height(hf_grid, sim.hf_span, sim.qpos[idx, 0], sim.qpos[idx, 2])
            sim.qpos[idx, 1] = sim.qpos[idx, 1] + h0
            mjw.kinematics(sim.m, sim.d)


def load_agent_compat(agent, norm, ck, n_obs, n_act, has_read_last, dev):
    """Loads policy/critic + obs normalizer from `ck`, zero-expanding inserted columns when `n_obs`
    grows (e.g. adding `--spells` +2 or `--terrain` +5 before the trailing `read_last` slice)."""
    old_obs = ck.get("n_obs", 0)
    if ck.get("n_act") != n_act or old_obs <= 0 or old_obs > n_obs:
        return False
    if old_obs == n_obs:
        agent.load_state_dict(ck["agent"])
        norm.load(ck["norm"], dev)
        return True
    extra = n_obs - old_obs
    tail = n_act if (has_read_last and old_obs > n_act) else 0
    prefix = old_obs - tail
    sd = {k: v.clone() for k, v in ck["agent"].items()}
    for key in ("pi.0.weight", "v.0.weight"):
        if key in sd and sd[key].shape[1] == old_obs:
            w_old = sd[key]
            w_new = torch.zeros(w_old.shape[0], n_obs, dtype=w_old.dtype)
            w_new[:, :prefix] = w_old[:, :prefix]
            if tail > 0:
                w_new[:, prefix + extra:] = w_old[:, prefix:]
            sd[key] = w_new
    agent.load_state_dict(sd)
    ns = ck["norm"]
    mean_new = torch.zeros(n_obs, device=dev)
    var_new = torch.ones(n_obs, device=dev)
    old_m = ns["mean"].to(dev)
    old_v = ns["var"].to(dev)
    mean_new[:prefix] = old_m[:prefix]
    var_new[:prefix] = old_v[:prefix]
    if tail > 0:
        mean_new[prefix + extra:] = old_m[prefix:]
        var_new[prefix + extra:] = old_v[prefix:]
    norm.mean.copy_(mean_new)
    norm.var.copy_(var_new)
    norm.count = ns["count"]
    return True


def apply_amp_action(sim, act, mid, half):
    """Maps [-1, 1] action through optional muscle activation lag into anatomical joint range."""
    a_c = act.clamp(-1, 1)
    if sim.activation_ms > 0.0:
        k = 1.0 - math.exp(-1000.0 / (sim.rate * sim.activation_ms))
        sim.applied = sim.applied + k * (a_c - sim.applied)
    else:
        sim.applied = a_c
    return (mid + sim.applied * half).clamp(sim.jnt_lo, sim.jnt_hi)


def remember(sim, clips, hist_q, hist_x, which):
    """The last frames of the worlds `which`, just started at a frame of a clip: that clip's frames
    before it (its first, before its start), so the discriminator's stretch is whole at once."""
    idx = which.nonzero().flatten()
    if idx.numel() == 0:
        return
    start = sim.starts[sim.clip[idx]]
    g = start + sim.frame[idx]
    back = torch.arange(WINDOW - 1, -1, -1, device=sim.dev)
    i = torch.maximum(g[:, None] - back, start[:, None])
    hist_q[idx] = clips.q[i]
    hist_x[idx] = clips.x[i]
    hf_grid = getattr(sim, "hf_grid", None)
    if hf_grid is not None:
        h0 = terrain_height(hf_grid, sim.hf_span, sim.qpos[idx, 0], sim.qpos[idx, 2])
        hist_q[idx, :, 1] = hist_q[idx, :, 1] + h0[:, None]
        hist_x[idx, :, :, 1] = hist_x[idx, :, :, 1] + h0[:, None, None]


def load_allow(path):
    if not path:
        return None
    with open(path) as f:
        return [l.strip() for l in f if l.strip() and not l.strip().startswith("#")]


def offline(a, run, dev, gen, head, refs, mjm):
    """The discriminator alone against damaged training clips: the check of its input."""
    active = torch.tensor([b for b in range(1, mjm.nbody) if mjm.body_jntnum[b] > 0], device=dev, dtype=torch.long)
    kin = Kin(mjm, a.batch, active=active)
    clips = Clips(head, refs, kin, dev, gen, active=active, allow=load_allow(a.style_clips))
    n_in = clips.windows(clips.sample(2)).shape[1]
    disc = Disc(n_in, [int(x) for x in a.disc_hidden.split(",")], dev, a.disc_lr, gp=a.grad_penalty)
    print(f"offline: {len(clips.train)} training clips, {len(clips.test)} test, input {n_in}", flush=True)
    t0 = time.time()
    for step in range(1, a.steps + 1):
        loss, dp, dn = disc.train(clips.windows(clips.sample(a.batch)), clips.damaged_sample(a.batch))
        if step % 50 == 0:
            print(f"update {step}: loss {loss:.4f} capture {dp:.3f} damaged {dn:.3f} ({time.time() - t0:.0f} s)",
                  flush=True)
    result = check(disc, clips)
    print(f"check: {json.dumps(result)}", flush=True)
    buf = io.BytesIO()
    torch.save(disc.state(), buf)
    run.output("style.pt", buf.getvalue())
    run.finish({"check": result, "seconds": time.time() - t0})


def main():
    global torch, mujoco, wp, mjw
    run = runlib.Run()
    track.load_packages()
    torch, mujoco, wp, mjw = track.torch, track.mujoco, track.wp, track.mjw
    p = argparse.ArgumentParser()
    p.add_argument("--model", default="human.xml")
    p.add_argument("--refs", default="refs.bin")
    p.add_argument("--style-clips", default="", help="optional file of clip prefixes defining the style prior")
    p.add_argument("--worlds", type=int, default=4096)
    p.add_argument("--steps", type=int, default=1000, help="updates of the net")
    p.add_argument("--horizon", type=int, default=32)
    p.add_argument("--substeps", type=int, default=0, help="the simulator's steps to a frame (0: from the model)")
    p.add_argument("--hidden", default="1024,512")
    p.add_argument("--disc-hidden", default="1024,512")
    p.add_argument("--lr", type=float, default=2e-4)
    p.add_argument("--disc-lr", type=float, default=5e-5)
    p.add_argument("--disc-steps", type=int, default=2, help="max discriminator updates per PPO step")
    p.add_argument("--grad-penalty", type=float, default=10.0, help="discriminator gradient penalty weight")
    p.add_argument("--replay", type=int, default=200000, help="AMP replay buffer size (feature windows)")
    p.add_argument("--batch", type=int, default=4096, help="pairs of each kind in a step of the discriminator")
    p.add_argument("--damaged", type=float, default=0.25, help="the share of the negatives from damaged capture")
    p.add_argument("--style", type=float, default=0.5, help="the style's share of the reward")
    p.add_argument("--fastest", type=float, default=2.0, help="the fastest wish (m/s)")
    p.add_argument("--episode", type=int, default=300, help="the most frames of a world before it starts again")
    p.add_argument("--eval-every", type=int, default=200)
    p.add_argument("--target-kl", type=float, default=0.02)
    p.add_argument("--task", default="walk", choices=["walk", "cast", "parry", "dodge"],
                   help="what the net is rewarded for beside the style (tools/movement/tasks.py)")
    p.add_argument("--test-frames", type=int, default=600, help="the goal test's frames (20 s)")
    p.add_argument("--fall", type=float, default=0.6, help="a fall: the root under this share of its usual height")
    p.add_argument("--activation-ms", type=float, default=30.0, help="muscle activation lag (ms; 0 disables)")
    p.add_argument("--read-last", action="store_true", help="include applied/last action in observations")
    p.add_argument("--rate-weight", type=float, default=2.0, help="action-rate smoothness reward penalty")
    p.add_argument("--range-weight", type=float, default=10.0, help="ball-joint anatomical cone penalty")
    p.add_argument("--spells", default="", help="spells.json exported from game/rules/spells.wrela (phase 5b)")
    p.add_argument("--init", default="", help="warm-start policy/discriminator from an earlier style.pt or ckpt")
    p.add_argument("--fresh-disc", action="store_true", help="when using --init, keep discriminator fresh on the new refs")
    p.add_argument("--fresh-policy", action="store_true", help="when using --init, load discriminator only and train policy fresh")
    p.add_argument("--reset-std", type=float, default=0.0, help="if non-zero with --init, reset policy log_std to this value")
    p.add_argument("--balance-speed", action="store_true", help="stratify reference sampling across stand/walk/run/sprint speed regimes")
    p.add_argument("--terrain", default="flat", choices=["flat", "slopes", "steps", "rough"],
                   help="terrain geometry for phase 6 non-flat humanoid locomotion")
    p.add_argument("--offline", action="store_true", help="the discriminator alone against damaged capture")
    a = p.parse_args(run.args)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    wp.init()
    torch.manual_seed(run.seed)
    gen = torch.Generator(device=dev).manual_seed(run.seed)
    head, refs = track.load_refs(a.refs)
    xml_path, cleanup, hfield = a.model, None, None
    if a.terrain != "flat":
        import quadruped
        xml_path, cleanup, hfield = quadruped.build_terrain_xml(a.model, a.terrain, seed=run.seed)
    try:
        with wp.ScopedDevice("cuda:0" if dev == "cuda" else "cpu"):
            mjm = mujoco.MjModel.from_xml_path(a.model)
            if a.offline:
                return offline(a, run, dev, gen, head, refs, mjm)
            train(a, run, dev, gen, head, refs, mjm, sim_xml=xml_path, hfield=hfield)
    finally:
        if cleanup:
            for path in cleanup:
                if os.path.exists(path):
                    os.remove(path)


def goal_test(a, sim, agent, norm, clips, head, fall_height, frames=600, kept=16):
    """The task's goal test: every world from a training clip's frame, the net's mean action, for
    `frames` frames, a world that falls not started again; the task's measures over all its
    goals, the share of worlds that fell, and the first `kept` worlds' movement as a filtered
    capture (`WFLT`, as track.py writes it: `tools/movement/export -- human unfilter` makes poses
    of it for the judge and the laws of movement)."""
    gen = torch.Generator(device=sim.dev).manual_seed(12345)
    sim.gen = gen
    kept = min(kept, sim.n)
    sim.start_share = 0.0
    terrain_reset(sim, torch.ones(sim.n, dtype=torch.bool, device=sim.dev))
    mjw.kinematics(sim.m, sim.d)
    spells = tasks.load_spells(a.spells)
    task = tasks.make(a.task, sim, gen, a.fastest, spells=spells)
    task.measures()
    alive = torch.ones(sim.n, dtype=torch.bool, device=sim.dev)
    fell_at = torch.full((sim.n,), frames, dtype=torch.long, device=sim.dev)
    hist_q = sim.qpos[:, None].expand(-1, WINDOW, -1).clone()
    mid = 0.5 * (sim.jnt_lo + sim.jnt_hi)
    half = 0.5 * (sim.jnt_hi - sim.jnt_lo)
    record = [sim.qpos[:kept].float().cpu().clone()]
    never = torch.zeros(sim.n, dtype=torch.bool, device=sim.dev)
    for t in range(frames):
        with torch.no_grad():
            act = agent.pi(norm(observe(sim, task)))
        task.apply_forces()
        sim.step(apply_amp_action(sim, act, mid, half))
        sim.last_act = act.clamp(-1, 1)
        hist_q = torch.cat([hist_q[:, 1:], sim.qpos[:, None]], 1)
        task.reward(hist_q, clips.rate)
        h0 = terrain_height(getattr(sim, "hf_grid", None), getattr(sim, "hf_span", 12.0), sim.qpos[:, 0], sim.qpos[:, 2])
        fell = alive & (track.exploded(sim) | ((sim.qpos[:, 1] - h0) < fall_height))
        fell_at = torch.where(fell, torch.full_like(fell_at, t), fell_at)
        alive &= ~fell
        task.counted = alive.clone()
        task.after(never)
        record.append(sim.qpos[:kept].float().cpu().clone())
    measures = task.measures()
    measures["fell"] = float((~alive).float().mean())
    chunks, listed = [], []
    for j in range(kept):
        n = int(fell_at[j]) + 1
        chunks.append(torch.stack([f[j] for f in record[:n]]).numpy().astype("<f4"))
        listed.append({"name": f"skill/{a.task}_{j}", "set": "test", "followed": bool(alive[j]),
                       "frames": n, "length": frames + 1, "mean_segment_mm": 0.0})
    body = zlib.compress(np.concatenate(chunks).tobytes(), 6)
    h = json.dumps({"clips": listed, "nq": head["nq"], "rate": head["rate"]}).encode()
    return measures, b"WFLT" + struct.pack("<I", len(h)) + h + body


def train(a, run, dev, gen, head, refs, mjm, sim_xml=None, hfield=None):
    T = track
    t0 = time.time()
    allow = load_allow(a.style_clips)
    sim = T.Sim(sim_xml or a.model, head, refs, a.worlds, dev, a.substeps, gen)
    sim.terrain_kind = a.terrain
    sim.hf_grid = torch.tensor(hfield[0], device=dev, dtype=torch.float32) if hfield is not None else None
    sim.hf_span = float(hfield[1]) if hfield is not None else 12.0
    sim.slope_up_xz = None
    if a.terrain == "slopes":
        ang = (torch.rand(a.worlds, 2, device=dev, generator=gen) * 2.0 - 1.0) * (10.0 * math.pi / 180.0)
        g_vec = torch.stack([
            9.81 * torch.sin(ang[:, 0]),
            -9.81 * torch.cos(ang[:, 0]) * torch.cos(ang[:, 1]),
            9.81 * torch.sin(ang[:, 1]),
        ], -1)
        sim.m.opt.gravity = wp.from_torch(g_vec.contiguous().float(), dtype=wp.vec3)
        sim.slope_up_xz = -g_vec[:, [0, 2]] / 9.81
    sim.activation_ms = a.activation_ms
    sim.read_last = a.read_last
    sim.rate_weight = a.rate_weight
    sim.range_weight = a.range_weight
    kin = Kin(mjm, a.batch, active=sim.active)
    clips = Clips(head, refs, kin, dev, gen, q=sim.ref_q, x=sim.ref_x, active=sim.active, allow=allow,
                  balance_speed=a.balance_speed)
    # Start episodes from the style prior's clips so worlds begin in the same motion distribution.
    sim.train = torch.tensor(clips.train, device=dev, dtype=torch.long)
    sim.weights = sim.lengths[sim.train].float().sqrt() if a.balance_speed else sim.lengths[sim.train].float()
    fall_height = a.fall * clips.root_height
    print(f"sim: {a.worlds} worlds, {len(clips.train)} style clips ({len(head['names'])} total), "
          f"root height {clips.root_height:.3f} m, set up in {time.time() - t0:.0f} s", flush=True)
    terrain_reset(sim, torch.ones(a.worlds, dtype=torch.bool, device=dev))
    N, H = a.worlds, a.horizon
    hist_q = torch.zeros(N, WINDOW, sim.nq, device=dev)
    hist_x = torch.zeros(N, WINDOW, sim.active.numel(), 3, device=dev)
    remember(sim, clips, hist_q, hist_x, torch.ones(N, dtype=torch.bool, device=dev))
    spells = tasks.load_spells(a.spells)
    task = tasks.make(a.task, sim, gen, a.fastest, spells=spells)
    age = torch.zeros(N, dtype=torch.long, device=dev)
    n_obs = observe(sim, task).shape[1]
    n_act = sim.mjm.nu
    mid = 0.5 * (sim.jnt_lo + sim.jnt_hi)
    half = 0.5 * (sim.jnt_hi - sim.jnt_lo)
    hidden = [int(x) for x in a.hidden.split(",")]
    agent = T.make_agent(n_obs, n_act, hidden).to(dev)
    with torch.no_grad():
        agent.log_std.fill_(-1.8)
    opt = torch.optim.Adam(agent.parameters(), lr=a.lr)
    norm = T.Normal(n_obs, dev)
    vnorm = T.ValNorm(dev)
    n_in = clips.windows(clips.sample(2)).shape[1]
    disc = Disc(n_in, [int(x) for x in a.disc_hidden.split(",")], dev, a.disc_lr, gp=a.grad_penalty)
    replay = Replay(a.replay, n_in, dev) if a.replay > 0 else None
    step, samples = 0, 0
    state = run.resume()
    if state is not None:
        agent.load_state_dict(state["agent"])
        opt.load_state_dict(state["opt"])
        norm.load(state["norm"], dev)
        if "vnorm" in state:
            vnorm.load(state["vnorm"], dev)
        disc.load(state["disc"], dev)
        step, samples = state["step"], state["samples"]
        gen.set_state(state["gen"].cpu())
        torch.set_rng_state(state["torch_rng"])
    elif a.init:
        ck = torch.load(a.init, map_location=dev, weights_only=False)
        if "disc" in ck and not a.fresh_disc:
            disc.load(ck["disc"], dev)
        if not a.fresh_policy and load_agent_compat(agent, norm, ck, n_obs, n_act, a.read_last, dev):
            if a.reset_std != 0.0:
                with torch.no_grad():
                    agent.log_std.fill_(a.reset_std)
            tag = "policy only (fresh disc)" if a.fresh_disc else "policy + disc"
            print(f"amp: initialized {tag} from {a.init} (obs {ck.get('n_obs')} -> {n_obs}, log_std={float(agent.log_std.mean()):.2f})", flush=True)
        else:
            print(f"amp: initialized disc only from {a.init} (obs {ck.get('n_obs')} -> {n_obs})", flush=True)
    obs_buf = torch.zeros(H, N, n_obs, device=dev)
    act_buf = torch.zeros(H, N, n_act, device=dev)
    logp_buf = torch.zeros(H, N, device=dev)
    task_buf = torch.zeros(H, N, device=dev)
    feat_buf = torch.zeros(H, N, n_in, device=dev)
    done_buf = torch.zeros(H, N, device=dev)
    fell_buf = torch.zeros(H, N, device=dev)
    val_buf = torch.zeros(H + 1, N, device=dev)
    trunc_val = torch.zeros(H, N, device=dev)
    last_check = None
    rate_t, rate_s = time.time(), samples
    while step < a.steps:
        ep_task, ep_fall, blown = 0.0, 0.0, 0
        with torch.no_grad():
            for h in range(H):
                o_raw = observe(sim, task)
                norm.update(o_raw)
                o = norm(o_raw)
                dist = agent.dist(o)
                act = dist.sample()
                obs_buf[h], act_buf[h] = o, act
                logp_buf[h] = dist.log_prob(act).sum(-1)
                val_buf[h] = vnorm.denorm(agent.v(o).squeeze(-1))
                act_c = act.clamp(-1, 1)
                task.apply_forces()
                sim.step(apply_amp_action(sim, act_c, mid, half))
                bad = T.exploded(sim)
                blown += int(bad.sum())
                hist_q = torch.cat([hist_q[:, 1:], sim.qpos[:, None]], 1)
                hist_x = torch.cat([hist_x[:, 1:], sim.xpos[:, sim.active][:, None]], 1)
                if sim.hf_grid is not None:
                    h_hist = terrain_height(sim.hf_grid, sim.hf_span, hist_q[:, :, 0], hist_q[:, :, 2])
                    hq_rel = hist_q.clone()
                    hq_rel[:, :, 1] = hq_rel[:, :, 1] - h_hist
                    hx_rel = hist_x.clone()
                    hx_rel[:, :, :, 1] = hx_rel[:, :, :, 1] - h_hist[:, :, None]
                    feat_buf[h] = torch.nan_to_num(features(hq_rel, hx_rel, clips.rate), 0.0, 0.0, 0.0)
                else:
                    feat_buf[h] = torch.nan_to_num(features(hist_q, hist_x, clips.rate), 0.0, 0.0, 0.0)
                r_task = task.reward(hist_q, clips.rate)
                if sim.rate_weight > 0.0:
                    da = act_c - sim.last_act
                    r_task = (r_task - sim.rate_weight * (da * da).mean(-1)).clamp(min=0.0)
                if sim.range_weight > 0.0:
                    r_task = r_task * torch.exp(-sim.range_weight * T.range_excess(sim))
                sim.last_act = act_c
                h0_now = terrain_height(sim.hf_grid, sim.hf_span, sim.qpos[:, 0], sim.qpos[:, 2])
                fell = bad | ((sim.qpos[:, 1] - h0_now) < fall_height) | ~torch.isfinite(r_task)
                r_task = torch.where(fell, torch.zeros_like(r_task), r_task)
                age += 1
                ended = age >= a.episode
                trunc_val[h] = 0.0
                if ended.any():
                    trunc_val[h] = torch.where(ended & ~fell, vnorm.denorm(agent.v(norm(observe(sim, task))).squeeze(-1)), 0.0)
                task_buf[h] = r_task
                done_buf[h] = (fell | ended).float()
                fell_buf[h] = fell.float()
                ep_task += float(r_task.mean())
                ep_fall += float(fell.float().mean())
                again = fell | ended
                terrain_reset(sim, again)
                remember(sim, clips, hist_q, hist_x, again)
                age[again] = 0
                task.after(again)
            val_buf[H] = vnorm.denorm(agent.v(norm(observe(sim, task))).squeeze(-1))
            style = disc.reward(feat_buf.reshape(H * N, -1)).reshape(H, N)
            # A fall earns nothing.
            style = style * (1.0 - fell_buf)
            rew = (1.0 - a.style) * task_buf + a.style * style
            adv = torch.zeros(H, N, device=dev)
            last = torch.zeros(N, device=dev)
            for h in reversed(range(H)):
                nonterm = 1.0 - done_buf[h]
                nxt = val_buf[h + 1] * nonterm + trunc_val[h]
                delta = rew[h] + 0.99 * nxt - val_buf[h]
                last = delta + 0.99 * 0.95 * nonterm * last
                adv[h] = last
            ret = adv + val_buf[:H]
        # The discriminator: capture against the net's pairs (50% current + 50% replay buffer so
        # the discriminator stays calibrated and cannot saturate on the current rollout) and
        # damaged capture.
        flat = feat_buf.reshape(H * N, -1)
        if replay is not None:
            k_push = min(4096, H * N)
            idx_push = torch.randint(0, H * N, (k_push,), device=dev, generator=gen)
            replay.push(flat[idx_push])
        n_damaged = int(a.batch * a.damaged)
        n_pol = a.batch - n_damaged
        d_loss = d_pos = d_neg = 0.0
        steps_d = max(1, a.disc_steps)
        for di in range(steps_d):
            if replay is not None and replay.size >= n_pol:
                n_cur = n_pol // 2
                n_rep = n_pol - n_cur
                j = torch.randint(0, H * N, (n_cur,), device=dev, generator=gen)
                pol_neg = torch.cat([flat[j], replay.sample(n_rep, gen)], 0)
            else:
                j = torch.randint(0, H * N, (n_pol,), device=dev, generator=gen)
                pol_neg = flat[j]
            neg = torch.cat([pol_neg, clips.damaged_sample(n_damaged)], 0) if n_damaged else pol_neg
            d_loss, d_pos, d_neg = disc.train(clips.windows(clips.sample(a.batch)), neg)
            # Throttle extra discriminator updates if it is already well separated from policy.
            if di == 0 and (d_pos - d_neg) > 1.0:
                break
        b_obs, b_act = obs_buf.reshape(H * N, -1), act_buf.reshape(H * N, -1)
        b_logp, b_adv, b_ret = logp_buf.reshape(-1), adv.reshape(-1), ret.reshape(-1)
        b_adv = (b_adv - b_adv.mean()) / (b_adv.std() + 1e-8)
        kl, clipped, vloss, epochs = T.ppo(agent, opt, b_obs, b_act, b_logp, b_adv, b_ret, gen, a.target_kl, vnorm=vnorm)
        skipped = kl[1]
        step += 1
        samples += H * N
        now = time.time()
        sps = (samples - rate_s) / max(now - rate_t, 1e-6)
        run.progress(step, a.steps, f"task {ep_task / H:.3f} style {float(style.mean()):.3f} "
                                    f"falls {ep_fall / H:.4f} at {sps:.0f}/s")
        if step % 10 == 0:
            print(f"update {step}: task {ep_task / H:.3f} style {float(style.mean()):.3f} "
                  f"falls/step {ep_fall / H:.4f}; discriminator loss {d_loss:.3f} capture {d_pos:.3f} "
                  f"other {d_neg:.3f}; samples {samples} ({sps:.0f} a second); blown up {blown}, "
                  f"skipped {skipped}; kl {kl[0]:.4f} clipped {clipped:.3f} value loss {vloss:.3f} "
                  f"epochs {epochs} log std {float(agent.log_std.mean()):.3f} "
                  f"lr {opt.param_groups[0]['lr']:.2e}", flush=True)
        if a.eval_every and step % a.eval_every == 0:
            last_check = check(disc, clips)
            print(f"check at {step}: {json.dumps(last_check)}", flush=True)
            print(f"the task at {step} ({a.task}, sampled actions): {json.dumps(task.measures())}", flush=True)
        if run.due() or step == a.steps:
            run.checkpoint(step, {
                "agent": {k: v.cpu() for k, v in agent.state_dict().items()},
                "opt": opt.state_dict(), "norm": norm.state(), "vnorm": vnorm.state(), "disc": disc.state(), "step": step,
                "samples": samples, "gen": gen.get_state().cpu(), "torch_rng": torch.get_rng_state(),
                "n_obs": n_obs, "n_act": n_act, "hidden": hidden, "args": vars(a),
            })
        if run.should_stop():
            run.abandon()
            return
    final = check(disc, clips)
    print(f"check at the end: {json.dumps(final)}", flush=True)
    test, data = goal_test(a, sim, agent, norm, clips, head, fall_height, frames=a.test_frames)
    print(f"the goal test ({a.task}, the mean action): {json.dumps(test)}", flush=True)
    run.output("played.bin", data)
    buf = io.BytesIO()
    torch.save({"agent": {k: v.cpu() for k, v in agent.state_dict().items()}, "norm": norm.state(),
                "disc": disc.state(), "n_obs": n_obs, "n_act": n_act, "n_in": n_in, "hidden": hidden,
                "seed": run.seed, "args": vars(a), "samples": samples}, buf)
    run.output("style.pt", buf.getvalue())
    run.finish({"step": step, "samples": samples, "check": final, "goal_test": test,
                "seconds": time.time() - t0})


if __name__ == "__main__":
    main()
