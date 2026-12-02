"""The solver's training run (see solve.py's head). A job of tools/movement/runlib.py.

Writes `solver.wnet` (the decoder, as `engine::learned::net` reads it, its inputs' normalisation
and its outputs' scale folded in) and `solver.json` (its inputs' layout and the run's numbers).
"""
import argparse
import io
import json
import math
import os
import sys
import time

import numpy as np
import torch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import motion  # noqa: E402
import runlib  # noqa: E402
import wnet  # noqa: E402

CLIP = 8.0


def mlp(n_in, n_out, hidden):
    layers, last = [], n_in
    for h in hidden:
        layers += [torch.nn.Linear(last, h), torch.nn.ELU()]
        last = h
    layers.append(torch.nn.Linear(last, n_out))
    return torch.nn.Sequential(*layers)


class Data:
    """The clips of a set on the device, and where a window of `w` frames can start."""

    def __init__(self, head, x, which, w, ahead, device, stride=1, balance_sources=False,
                 balance_speed=False, body=None, rate=30.0):
        self.x = torch.tensor(np.array(x), device=device)
        starts, lengths = head["starts"], head["lengths"]
        names = head.get("names") or [""] * len(starts)
        firsts, ends, clips, by_src = [], [], [], {}
        # Each window has room for the largest stride: a frame that far before it, and its frames.
        for i, s in enumerate(head["sets"]):
            if s != which or lengths[i] < stride * (w + 1) + 3:
                continue
            f = np.arange(starts[i] + stride, starts[i] + lengths[i] - stride * (w + 1) - 1)
            e = np.full(f.shape, starts[i] + lengths[i] - 1)
            firsts.append(f)
            ends.append(e)
            clips.append(i)
            src = names[i].split("/")[0] if "/" in names[i] else ""
            by_src.setdefault(src, ([], []))
            by_src[src][0].append(f)
            by_src[src][1].append(e)
        self.first = torch.tensor(np.concatenate(firsts), device=device)
        self.end = torch.tensor(np.concatenate(ends), device=device)
        self.clips = clips
        self.ahead = ahead
        self.sources = None
        self.regimes = None
        self.regime_shares = None
        if balance_speed and body is not None:
            # Partition every training window into 5 kinematic regimes so idle, walk, sharp turns/
            # strafing, running, and full sprinting each get dedicated gradient signal every batch.
            with torch.no_grad():
                g_at = torch.minimum(self.first + ahead, self.end)
                secs = ((g_at - self.first).float() / rate).clamp(min=1.0 / rate)
                g_all = body.goal(self.x[self.first], self.x[g_at], secs)
                spd = g_all[:, :2].norm(dim=-1)
                lat = g_all[:, 0].abs()
                trn = torch.atan2(g_all[:, 2], g_all[:, 3]).abs()
                masks = [
                    spd < 0.25,                                           # 0: idle / stand / settle
                    (spd >= 0.25) & (spd < 1.55) & (lat <= 0.35) & (trn <= 0.50),  # 1: natural walk
                    (spd >= 0.25) & ((lat > 0.35) | (trn > 0.50)),        # 2: turns, cuts, strafing
                    (spd >= 1.55) & (spd < 2.50),                         # 3: athletic run
                    spd >= 2.50,                                          # 4: sprint / explosive burst
                ]
                want_shares = [0.14, 0.24, 0.22, 0.24, 0.16]
                regimes, shares, counts = [], [], []
                for m, sh in zip(masks, want_shares):
                    idx = torch.nonzero(m, as_tuple=False).squeeze(-1)
                    counts.append(int(idx.numel()))
                    if idx.numel() >= 64:
                        regimes.append((self.first[idx], self.end[idx]))
                        shares.append(sh)
                if len(regimes) >= 2:
                    s_sum = sum(shares)
                    self.regimes = regimes
                    self.regime_shares = [sh / s_sum for sh in shares]
                    print(f"solve: speed/turn regimes (idle/walk/turn+side/run/sprint) = {counts}", flush=True)
        if self.regimes is None and balance_sources and len(by_src) > 1:
            self.sources = [
                (torch.tensor(np.concatenate(fs), device=device),
                 torch.tensor(np.concatenate(es), device=device))
                for _, (fs, es) in sorted(by_src.items())
            ]

    def sample(self, n, gen):
        if self.regimes is not None:
            fs, es = [], []
            rem = n
            for idx, ((rf, re), sh) in enumerate(zip(self.regimes, self.regime_shares)):
                k = rem if idx == len(self.regimes) - 1 else max(1, int(round(n * sh)))
                k = min(k, rem)
                rem -= k
                i = torch.randint(0, rf.shape[0], (k,), device=rf.device, generator=gen)
                fs.append(rf[i])
                es.append(re[i])
            return torch.cat(fs), torch.cat(es)
        if self.sources is None:
            i = torch.randint(0, self.first.shape[0], (n,), device=self.first.device, generator=gen)
            return self.first[i], self.end[i]
        m = len(self.sources)
        fs, es = [], []
        for idx, (sf, se) in enumerate(self.sources):
            k = n // m + (1 if idx < (n % m) else 0)
            i = torch.randint(0, sf.shape[0], (k,), device=sf.device, generator=gen)
            fs.append(sf[i])
            es.append(se[i])
        return torch.cat(fs), torch.cat(es)


class Norm:
    def __init__(self, x):
        self.mean = x.mean(0)
        self.std = x.std(0).clamp(min=1e-3)

    def __call__(self, x):
        return ((x - self.mean) / self.std).clamp(-CLIP, CLIP)

    def state(self):
        return {"mean": self.mean.cpu(), "std": self.std.cpu()}


def goals(body, data, cur, row, end, rate):
    g_at = torch.minimum(row + data.ahead, end)
    seconds = ((g_at - row).float() / rate).clamp(min=1.0 / rate)
    return body.goal(cur, data.x[g_at], seconds)


def main(load_packed):
    run = runlib.Run()
    p = argparse.ArgumentParser()
    p.add_argument("--poses", default="poses.bin")
    p.add_argument("--body", default="creature.body.json")
    p.add_argument("--steps", type=int, default=20000)
    p.add_argument("--batch", type=int, default=512)
    p.add_argument("--window", type=int, default=16)
    p.add_argument("--hidden", default="128,128,128")
    p.add_argument("--encoder", default="256,256")
    p.add_argument("--z", type=int, default=32)
    p.add_argument("--lr", type=float, default=3e-4)
    p.add_argument("--beta", type=float, default=0.3)
    p.add_argument("--physics", type=float, default=0.0,
                   help="the weight of the parts' depth and slide on the ground (each over its target)")
    p.add_argument("--prior", type=float, default=0.3,
                   help="the share of windows whose code is drawn from the prior, not the encoder")
    p.add_argument("--goal", type=float, default=0.0,
                   help="the weight of the window's mean velocity against its goal's (per (m/s)^2)")
    p.add_argument("--ground", type=float, default=0.0,
                   help="the weight of each foot's height over the floor against the capture's (per m^2)")
    p.add_argument("--hide", type=float, default=0.3, help="the chance that each goal is hidden")
    p.add_argument("--strides", default="1,2,4",
                   help="the periods (frames) a window's steps may take, each update one, 1 half the time: "
                        "a body far from the eye is solved each few frames (phase 5 step 10)")
    p.add_argument("--slide-target", type=float, default=1000.0,
                   help="the judge's slide target (mm/s) used to scale the ground-slide physics loss")
    p.add_argument("--smooth", type=float, default=0.0,
                   help="weight of step-to-step joint acceleration smoothness penalty")
    p.add_argument("--jerk", type=float, default=0.0,
                   help="weight of 2nd-order step jerk penalty (suppresses >6 Hz tremor without damping athletic acceleration)")
    p.add_argument("--fk-weight", type=float, default=0.0,
                   help="weight of 3D root-relative forward-kinematics keypoint loss (per m^2)")
    p.add_argument("--balance-sources", action="store_true",
                   help="sample each capture source equally rather than by raw frame count")
    p.add_argument("--balance-speed", action="store_true",
                   help="stratify batches across idle, walk, turn/strafe, run, and sprint regimes")
    p.add_argument("--cosine-lr", action="store_true",
                   help="cosine-decay learning rate to 0.1*lr over the final 30% of training")
    p.add_argument("--eval-every", type=int, default=2000)
    p.add_argument("--threads", type=int, default=0)
    a = p.parse_args(run.args)
    if a.threads:
        torch.set_num_threads(a.threads)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    torch.manual_seed(run.seed)
    gen = torch.Generator(device=dev).manual_seed(run.seed)
    t0 = time.time()
    head, x = load_packed(a.poses)
    rate = head["rate"]
    body = motion.Body(a.body, dev)
    strides = [int(k) for k in a.strides.split(",")]
    train = Data(head, x, "training", a.window, int(rate), dev, max(strides),
                 balance_sources=a.balance_sources, balance_speed=a.balance_speed, body=body, rate=rate)
    test = Data(head, x, "test", a.window, int(rate), dev, max(strides))
    D = head["d"]
    ns, nt, ng = motion.STATE_ROOT + 2 * D, motion.STEP_ROOT + D, motion.GOAL
    # The normalisation, from 100,000 training frames as the capture has them.
    with torch.no_grad():
        r, e = train.sample(100000, gen)
        s0 = body.state(train.x[r - 1], train.x[r], rate)
        t0_ = body.step(train.x[r], train.x[r + 1])
        g0 = goals(body, train, train.x[r], r, e, rate)
    n_state, n_step, n_goal = Norm(s0), Norm(t0_), Norm(g0)
    n_goal.mean = torch.zeros_like(n_goal.mean)  # a hidden goal is 0, before and after
    n_goal.std = g0.abs().mean(0).clamp(min=1e-3) * 1.5
    hidden = [int(h) for h in a.hidden.split(",")]
    enc = mlp(ns + nt + ng, 2 * a.z, [int(h) for h in a.encoder.split(",")]).to(dev)
    # The decoder reads the state, the goal, its two flags, the period's log2 and the code.
    dec = mlp(ns + ng + 3 + a.z, nt, hidden).to(dev)
    opt = torch.optim.Adam(list(enc.parameters()) + list(dec.parameters()), lr=a.lr)
    print(f"solve: {len(train.clips)} training clips, {len(test.clips)} test clips, "
          f"{train.first.shape[0]} windows; state {ns}, step {nt}, goal {ng}, z {a.z}; "
          f"decoder {hidden} ({sum(q.numel() for q in dec.parameters())} weights); set up in "
          f"{time.time() - t0:.0f} s", flush=True)
    step = 0
    state = run.resume()
    if state is not None:
        enc.load_state_dict(state["enc"])
        dec.load_state_dict(state["dec"])
        opt.load_state_dict(state["opt"])
        step = state["step"]
        gen.set_state(state["gen"].to(gen.device) if dev == "cuda" else state["gen"].cpu())
        torch.set_rng_state(state["torch_rng"].cpu())
        for nm, nn_ in [("n_state", n_state), ("n_step", n_step), ("n_goal", n_goal)]:
            nn_.mean, nn_.std = state[nm]["mean"].to(dev), state[nm]["std"].to(dev)

    def decode(s, g, mask, z, k=1):
        gm = n_goal(g) * mask.repeat_interleave(2, -1)
        period = torch.full_like(mask[:, :1], math.log2(k))
        return dec(torch.cat([n_state(s), gm, mask, period, z], -1))

    def smooth_codes(B, w, g):
        """Codes for `w` ticks as the engine draws them (`engine::body::motion::code`): standard
        normal draws every `CODE_TICKS` ticks, each tick's between its two knots, from a random
        phase."""
        T = 8
        knots = torch.randn(B, (w + T - 1) // T + 2, a.z, device=dev, generator=g)
        phase = torch.randint(0, T, (B,), device=dev, generator=g)
        out = []
        for t in range(w):
            tt = phase + t
            i = tt // T
            u = ((tt % T).float() / T)[:, None]
            ka = knots[torch.arange(B, device=dev), i]
            kb = knots[torch.arange(B, device=dev), i + 1]
            out.append(((1 - u) * ka + u * kb) / torch.sqrt((1 - u) ** 2 + u ** 2))
        return out

    def rollout(data, starts, ends, w, fed_back, train_mode, k=1):
        """A window of `w` steps of `k` frames each from each start: the losses. The net gives a
        step of one frame that `k` frames take `k` times over (`Body.stretched`), from the state
        of poses `k` frames apart."""
        B = starts.shape[0]
        prev, cur = data.x[starts - k], data.x[starts]
        mask = (torch.rand(B, 2, device=dev, generator=gen) > a.hide).float()
        prior_rows = (torch.rand(B, 1, device=dev, generator=gen) < a.prior)
        # The codes at the frames the steps start at, as the engine draws them (a tick a frame).
        code_prior = smooth_codes(B, w * k, gen)[::k]
        rec, kl, smooth, jerk = 0.0, 0.0, 0.0, 0.0
        prev_out, prev2_out = None, None
        cur_list, nxt_g_list, true_idx_list = [], [], []
        # The window's mean velocity and yaw rate along the ground (its steps, in each frame's
        # heading frame) and its goals' mean, for the velocity + heading goal loss.
        v_sum = torch.zeros(B, 2, device=dev)
        g_sum = torch.zeros(B, 2, device=dev)
        dh_sum = torch.zeros(B, 1, device=dev)
        gh_sum = torch.zeros(B, 1, device=dev)
        need_geom = train_mode and (a.physics > 0 or a.ground > 0 or a.fk_weight > 0)
        for t in range(w):
            row = starts + k * t
            true_idx = row + k
            true_next = data.x[true_idx]
            s = body.state(prev, cur, rate / k)
            tgt = body.unstretched(cur, body.step(cur, true_next), k)
            g = goals(body, data, cur, row, ends, rate)
            if train_mode:
                h = enc(torch.cat([n_state(s), n_step(tgt), n_goal(g)], -1))
                mu, logvar = h[:, :a.z], h[:, a.z:].clamp(-8, 4)
                z = mu + torch.randn(mu.shape, device=dev, generator=gen) * torch.exp(0.5 * logvar)
                kl = kl + (0.5 * (mu * mu + logvar.exp() - 1.0 - logvar).sum(-1)).mean()
                # A share of the windows take their code from the prior, as the game draws it:
                # then only the goal says where to go, so the decoder learns to follow it.
                z = torch.where(prior_rows, code_prior[t], z)
            else:
                z = torch.randn(B, a.z, device=dev, generator=gen)
            out = decode(s, g, mask, z, k)
            if a.smooth > 0.0 and prev_out is not None:
                smooth = smooth + ((out - prev_out) ** 2).mean()
            if a.jerk > 0.0 and prev2_out is not None:
                jerk = jerk + ((out - 2.0 * prev_out + prev2_out) ** 2).mean()
            prev2_out = prev_out
            prev_out = out
            # A Gaussian likelihood of the step (spread 1 in its normalised numbers): summed over
            # the numbers, so the code's KL weighs against the whole step.
            rec = rec + 0.5 * ((out - n_step(tgt)) ** 2).sum(-1).mean()
            pred = n_step.mean + n_step.std * out
            v_sum = v_sum + pred[:, 0:2] * rate
            dh_sum = dh_sum + pred[:, 3:4] * rate
            if k > 1:
                pred = body.stretched(cur, pred, k)
            g_sum = g_sum + g[:, 0:2]
            gh_sum = gh_sum + torch.atan2(g[:, 2:3], g[:, 3:4])
            if need_geom:
                nxt_g = body.after(cur, pred)
                cur_list.append(cur)
                nxt_g_list.append(nxt_g)
                true_idx_list.append(true_idx)
                nxt = nxt_g.detach()
            else:
                nxt = body.after(cur, pred.detach())
            use = (torch.rand(B, 1, device=dev, generator=gen) < fed_back).float()
            prev, cur = cur, use * nxt + (1.0 - use) * true_next
            # The root's turn mixed so: renormalise.
            cur = torch.cat([cur[:, :3], cur[:, 3:7] / cur[:, 3:7].norm(dim=-1, keepdim=True),
                             cur[:, 7:]], -1)
        phys, ground, fk = 0.0, 0.0, 0.0
        if need_geom:
            if a.physics > 0 or a.ground > 0:
                all_nxt = torch.stack(nxt_g_list, 0).reshape(w * B, -1)
                ends1 = feet_ends(all_nxt)
                h_true_all = data.foot_h[torch.stack(true_idx_list, 0)]
                if a.physics > 0:
                    with torch.no_grad():
                        all_cur = torch.stack(cur_list, 0).reshape(w * B, -1)
                        ends0 = feet_ends(all_cur)
                    phys = physics_of(ends0, ends1, k, h_true=h_true_all.reshape(w * B, 2))
                if a.ground > 0:
                    h_pred = foot_heights(ends1).reshape(w, B, 2)
                    # Pure C^1-smooth quadratic height anchor (zero |dh| kink at 0 -> zero oscillation).
                    if fed_back < 0.05:
                        dh = h_pred - h_true_all
                        ground = (dh ** 2).sum(-1).mean()
                    else:
                        dh0 = h_pred[0] - h_true_all[0]
                        dh1 = h_pred[1:].min(-1).values - h_true_all[1:].min(-1).values
                        ground = ((dh0 ** 2).sum(-1).mean() + (w - 1) * (dh1 ** 2).mean()) / w
            if a.fk_weight > 0:
                # Supervise root-relative heading-frame 3D keypoints on t=0 (covers every frame
                # uniformly in a single batched FK pass — 16x faster than running FK per step).
                post = (~prior_rows).float()
                p_true = data.kp[true_idx_list[0]]
                p_pred = rel_keypoints(nxt_g_list[0])
                fk = (post * ((p_pred - p_true) ** 2).sum(-1).mean(-1, keepdim=True)).mean()
        # Hold velocity-shown windows to velocity goal and heading-shown windows to heading turn rate.
        shown_v = mask[:, 0:1]
        shown_h = mask[:, 1:2]
        goal_err = ((shown_v * (v_sum / w - g_sum / w) ** 2).sum(-1).mean()
                    + 0.35 * (shown_h * (dh_sum / w - gh_sum / w) ** 2).mean())
        return rec / w, kl / w, phys, goal_err, ground, smooth / max(w - 1, 1), jerk / max(w - 2, 1), fk

    # The parts the physics measures: those that stand on the floor at rest (the soles), whose
    # kinematics alone are worked out, as the judge's slide and depth are the feet's in walking.
    feet = body.low_parts()

    # Body-agnostic major anatomical landmarks (spine, head, limbs — excludes tiny distal phalanges).
    key_segs = [i for i in range(1, len(body.joints)) if float(body.at_t[i].norm()) >= 0.098]
    if len(key_segs) < 2:
        key_segs = list(range(1, len(body.joints)))

    def rel_keypoints(pose):
        """Root-relative heading-frame 3D positions of `key_segs` [B, K, 3]."""
        fr = body.places_of(pose, key_segs)
        pts = torch.stack([fr[s][0] for s in key_segs], -2)
        rel = pts - pose[:, None, :3]
        inv_h = motion.yaw(-body.heading(pose[:, 3:7]))[:, None, :]
        return motion.qrot(inv_h.expand(rel.shape[0], rel.shape[1], 4), rel)

    def feet_ends(pose):
        a_, b_, ra_, rb_ = body.ends_of(pose, feet)
        return a_, b_

    # Each foot's parts (the soles left of the body's middle at rest, and right of it).
    rest_pose = torch.zeros(7 + body.freedom, device=dev)
    rest_pose[3:7] = body.rest
    ra0, rb0 = body.part_ends(rest_pose)
    side_left = torch.tensor([bool(ra0[i, 0] > 0) for i in feet], device=dev)

    def foot_heights(ends):
        """Each foot's lowest point above the floor [B, 2] (left, right)."""
        a_, b_ = ends
        idx = torch.tensor(feet, device=dev)
        low = torch.minimum(a_[..., 1] - body.part_ra[idx], b_[..., 1] - body.part_rb[idx])
        big = torch.full_like(low, 1e3)
        left = torch.where(side_left, low, big).min(-1).values
        right = torch.where(~side_left, low, big).min(-1).values
        return torch.stack([left, right], -1)

    def physics(cur, nxt):
        return physics_of(feet_ends(cur), feet_ends(nxt))

    # Precompute ground-truth foot heights and root-relative keypoints once for the whole dataset
    # so training never recomputes static reference kinematics inside the gradient loop.
    with torch.no_grad():
        N_all = train.x.shape[0]
        if a.ground > 0 or a.physics > 0:
            fh_chunks = [foot_heights(feet_ends(train.x[i:i + 8192])) for i in range(0, N_all, 8192)]
            train.foot_h = torch.cat(fh_chunks, 0)
        if a.fk_weight > 0:
            kp_chunks = [rel_keypoints(train.x[i:i + 8192]) for i in range(0, N_all, 8192)]
            train.kp = torch.cat(kp_chunks, 0)

    def physics_of(ends0, ends1, k=1, h_true=None):
        """What the judge would see wrong in the step from one frame's parts (`ends0`, each
        part's two ends) to the next's, on flat ground at y = 0, each over its target: each part's
        depth under the ground (mm over 2), and the horizontal speed of the stance foot (mm/s over
        `slide_target`). When `h_true` is provided, stance is gated by whether the real capture has
        a foot on the ground (`h_true.min < 0.025`) applied to the predicted lowest foot REGARDLESS
        of predicted height — mathematically preventing the float-to-dodge-slide exploit."""
        a0, b0 = ends0
        a1, b1 = ends1
        idx = torch.tensor(feet, device=dev)
        ra, rb = body.part_ra[idx], body.part_rb[idx]
        low0 = torch.stack([a0[..., 1] - ra, b0[..., 1] - rb], -1)
        low1 = torch.stack([a1[..., 1] - ra, b1[..., 1] - rb], -1)
        # Symmetric smooth quadratic contact band: zero gradient in [0, 10 mm], matching quadratic
        # restoring force below 0 mm (penetration) and above 10 mm during stance (anti-float).
        pen = (torch.relu(-low1) / 0.015).pow(2).sum(-1).mean(-1)
        d = torch.stack([(a1 - a0)[..., [0, 2]].norm(dim=-1), (b1 - b0)[..., [0, 2]].norm(dim=-1)], -1)
        if h_true is not None:
            # Ground-truth stance indicator: active whenever capture has >=1 foot within 2.5 cm.
            stance = (h_true.min(-1).values < 0.025).float()  # [N]
            h_pred_all = foot_heights(ends1)  # [N, 2]
            # Symmetric anti-float restoring force matching `pen` scale (zero bias to float!).
            flt = stance * (torch.relu(h_pred_all.min(-1).values - 0.010) / 0.015).pow(2)
            # Pick the predicted lowest foot (left or right) detached so floating cannot turn off slide!
            h_pred = h_pred_all.detach()
            is_left = (h_pred[:, 0] <= h_pred[:, 1])[:, None]  # [N, 1]
            part_mask = torch.where(is_left, side_left[None, :], ~side_left[None, :]).float()[..., None]  # [N, F, 1]
            near = (stance[:, None, None] * part_mask).expand_as(d)
        else:
            flt = 0.0
            near = ((low0 < 0.02) & (low1 < 0.02)).float()
        slide = (near * d).sum((-1, -2)) / near.sum((-1, -2)).clamp(min=1.0) * rate / k * 1000.0 / a.slide_target
        return (pen + flt + slide).mean()

    def evaluate(data, n=512, seconds=4.0, k=1):
        """Rollouts from test windows with z drawn, all goals shown, for `seconds`: the mean error
        of the root's speed along the ground from its goal (m/s), the mean of the joints' error
        from the capture's after 1 s (rad), and the share whose root fell below half its height."""
        w = int(seconds * rate) // k
        g2 = torch.Generator(device=dev).manual_seed(12345)
        i = torch.randint(0, data.first.shape[0], (n,), device=dev, generator=g2)
        starts, ends = data.first[i], data.end[i]
        ok = (ends - starts) > k * w + 2
        starts, ends = starts[ok], ends[ok]
        B = starts.shape[0]
        prev, cur = data.x[starts - k], data.x[starts]
        h0 = cur[:, 1].clone()
        mask = torch.ones(B, 2, device=dev)
        codes = smooth_codes(B, w * k, g2)[::k]
        verr, fell, qerr = 0.0, torch.zeros(B, dtype=torch.bool, device=dev), 0.0
        phys_e = 0.0
        with torch.no_grad():
            for t in range(w):
                row = starts + k * t
                s = body.state(prev, cur, rate / k)
                g = goals(body, data, cur, row, ends, rate)
                z = codes[t]
                pred = n_step.mean + n_step.std * decode(s, g, mask, z, k)
                nxt = body.after(cur, body.stretched(cur, pred, k) if k > 1 else pred)
                phys_e += physics_of(feet_ends(cur), feet_ends(nxt), k).item()
                v = motion.qrot(motion.yaw(-body.heading(cur[:, 3:7])), nxt[:, :3] - cur[:, :3]) * rate / k
                verr += (torch.stack([v[:, 0], v[:, 2]], -1) - g[:, :2]).norm(dim=-1).mean().item()
                fell |= nxt[:, 1] < 0.5 * h0
                prev, cur = cur, nxt
                if t == int(rate) // k - 1:
                    qerr = (cur[:, 7:] - data.x[row + k, 7:]).abs().mean().item()
        return {"speed_error": verr / w, "joint_error_1s": qerr, "fell": fell.float().mean().item(),
                "physics": phys_e / w, "rollouts": B}

    last_eval = None
    while step < a.steps:
        # Scheduled sampling: none fed back for the first 15%, ramp to 1.0 by 55%, then 45% full closed-loop.
        fed = min(max((step / a.steps - 0.15) / 0.40, 0.0), 1.0)
        starts, ends = train.sample(a.batch, gen)
        # Each update one stride: 1 half the time, the others the rest alike.
        u = float(torch.rand(1, device=dev, generator=gen))
        k = strides[0] if (u < 0.5 or len(strides) == 1) else strides[1 + int((u - 0.5) * 2 * (len(strides) - 1))]
        decay_at = int(0.70 * a.steps)
        if a.cosine_lr and step >= decay_at:
            prog = (step - decay_at) / max(a.steps - decay_at, 1)
            lr_now = a.lr * (0.1 + 0.45 * (1.0 + math.cos(math.pi * prog)))
            for pg in opt.param_groups:
                pg["lr"] = lr_now
        beta_now = a.beta * min(1.0, (step + 1) / max(0.10 * a.steps, 1.0))
        rec, kl, phys, goal_err, ground, smooth, jerk, fk = rollout(train, starts, ends, a.window, fed, True, k)
        loss = (rec + beta_now * kl + a.physics * phys + a.goal * goal_err
                + a.ground * ground + a.smooth * smooth + a.jerk * jerk + a.fk_weight * fk)
        opt.zero_grad()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(list(enc.parameters()) + list(dec.parameters()), 1.0)
        opt.step()
        step += 1
        ph = float(phys.detach()) if not isinstance(phys, float) else phys
        fkv = float(fk.detach()) if not isinstance(fk, float) else fk
        run.progress(step, a.steps, f"rec {rec.item():.4f} kl {kl.item():.2f} phys {ph:.3f} goal {goal_err.item():.3f} fk {fkv:.4f} fed {fed:.2f}")
        if step % 100 == 0:
            print(f"update {step}: rec {rec.item():.4f} kl {kl.item():.2f} physics {ph:.3f} goal {goal_err.item():.3f} fk {fkv:.4f} fed back {fed:.2f} "
                  f"({time.time() - t0:.0f} s)", flush=True)
        if a.eval_every and step % a.eval_every == 0:
            last_eval = {"test": evaluate(test), "training": evaluate(train)}
            for k in strides[1:]:
                last_eval[f"test_period_{k}"] = evaluate(test, k=k)
            print(f"evaluate at {step}: {json.dumps(last_eval)}", flush=True)
        if run.due() or step == a.steps:
            run.checkpoint(step, {"enc": enc.state_dict(), "dec": dec.state_dict(),
                                  "opt": opt.state_dict(), "step": step, "gen": gen.get_state().cpu(),
                                  "torch_rng": torch.get_rng_state(), "n_state": n_state.state(),
                                  "n_step": n_step.state(), "n_goal": n_goal.state()})
        if run.should_stop():
            run.abandon()
            return
    final = {"test": evaluate(test), "training": evaluate(train)}
    for k in strides[1:]:
        final[f"test_period_{k}"] = evaluate(test, k=k)
    print(f"evaluate at the end: {json.dumps(final)}", flush=True)
    # The decoder as the engine reads it: the inputs' normalisation (state, goal, the goals'
    # flags, z) and the outputs' scale folded into the last layer (on CPU for numpy encoding).
    lin = [m.cpu() for m in dec if isinstance(m, torch.nn.Linear)]
    last = torch.nn.Linear(lin[-1].in_features, lin[-1].out_features)
    n_sp_std, n_sp_mean = n_step.std.cpu(), n_step.mean.cpu()
    with torch.no_grad():
        last.weight.copy_(lin[-1].weight * n_sp_std[:, None])
        last.bias.copy_(lin[-1].bias * n_sp_std + n_sp_mean)
    lin = lin[:-1] + [last]
    mean = torch.cat([n_state.mean.cpu(), n_goal.mean.cpu(), torch.zeros(3 + a.z)])
    scale = torch.cat([1.0 / n_state.std.cpu(), 1.0 / n_goal.std.cpu(), torch.ones(3 + a.z)])
    acts = ["elu"] * (len(lin) - 1) + ["none"]
    run.output("solver.wnet", wnet.encode(lin, acts, mean, scale, CLIP))
    record = {"inputs": {"state": ns, "goal": ng, "goal_flags": 2, "period_log2": 1, "z": a.z}, "outputs": nt,
              "hidden": hidden, "seed": run.seed, "args": vars(a), "steps": step,
              "evaluation": final, "poses": a.poses, "rate": rate,
              "note": "a hidden goal's numbers are 0 and its flag 0 (flag 0: the speed, 1: the heading)"}
    run.output("solver.json", json.dumps(record, indent=1).encode())
    run.finish({"step": step, "evaluation": final, "seconds": time.time() - t0})
