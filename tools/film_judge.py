#!/usr/bin/env python3
"""Deterministic Two-Tier Film-Quality Visual Judge (`tools/w film-judge`).

Tier 1 (AOV Physics, Multi-Scale Geometry & Defect Gate — pure NumPy/PIL, <40 ms/frame):
  - 4-band Laplacian pyramid (64/16/4/1 px) craft energy on world_normal, depth, and luma
  - True depth-band tonal hierarchy (foreground <6m, mid 6-25m, background >25m), clip/black/key-fill
  - Physical dielectric albedo [0.02, 0.85], local albedo/roughness variance, <5cm contact AO
  - 2x2 checkerboard shadow stair-step and 3x3 median firefly/spike detectors

Tier 2 (Local Learned Realism Manifold + Patch Toyness Heatmap — M4 MPS/CPU, zero API calls):
  - DINOv2 (facebook/dinov2-base) 14x14 spatial patch Real-vs-Toy cosine margin + red-tinted
    Patch Toyness Heatmap PNG + exact pixel bounding boxes of the 3 worst toy regions
  - SigLIP (google/siglip-base-patch16-224) perceptual realism margin + plain brief alignment

Self-calibration (`--calibrate`):
  - Verifies 4/4 held-out real CC0 photos PASS and 4/4 known toy renders FAIL deterministically.
"""

import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
BANK_DIR = os.path.join(ROOT, ".judge-bank")
CAL_MANIFEST = os.path.join(ROOT, "tools", "judge-cal", "manifest.json")
VENV_PYTHON = os.path.expanduser("~/.wrela/judge-venv/bin/python")


def ensure_vision_venv():
    """Re-exec under ~/.wrela/judge-venv if torch/transformers are not in current interpreter."""
    try:
        import torch  # noqa: F401
        import transformers  # noqa: F401
        return
    except ImportError:
        if os.path.isfile(VENV_PYTHON) and os.path.realpath(sys.executable) != os.path.realpath(VENV_PYTHON):
            os.execv(VENV_PYTHON, [VENV_PYTHON] + sys.argv)


import numpy as np
from PIL import Image, ImageDraw


def _box_blur(img, radius):
    """Fast separable box blur using preallocated leading-zero cumulative sums (pure NumPy, deterministic)."""
    if radius <= 0:
        return img.copy()
    h, w = img.shape[:2]
    k = 2 * radius + 1
    inv_k = 1.0 / float(k)
    if img.ndim == 2:
        cs = np.empty((h, w + 2 * radius + 1), dtype=np.float64)
        cs[:, 0] = 0.0
        cs[:, 1 : 1 + radius] = img[:, :1]
        cs[:, 1 + radius : 1 + radius + w] = img
        cs[:, 1 + radius + w :] = img[:, -1:]
        np.cumsum(cs[:, 1:], axis=1, out=cs[:, 1:])
        horiz = (cs[:, k : k + w] - cs[:, :w]) * inv_k

        cs2 = np.empty((h + 2 * radius + 1, w), dtype=np.float64)
        cs2[0, :] = 0.0
        cs2[1 : 1 + radius, :] = horiz[:1, :]
        cs2[1 + radius : 1 + radius + h, :] = horiz
        cs2[1 + radius + h :, :] = horiz[-1:, :]
        np.cumsum(cs2[1:, :], axis=0, out=cs2[1:, :])
        out = (cs2[k : k + h, :] - cs2[:h, :]) * inv_k
    else:
        c = img.shape[2]
        cs = np.empty((h, w + 2 * radius + 1, c), dtype=np.float64)
        cs[:, 0, :] = 0.0
        cs[:, 1 : 1 + radius, :] = img[:, :1, :]
        cs[:, 1 + radius : 1 + radius + w, :] = img
        cs[:, 1 + radius + w :, :] = img[:, -1:, :]
        np.cumsum(cs[:, 1:, :], axis=1, out=cs[:, 1:, :])
        horiz = (cs[:, k : k + w, :] - cs[:, :w, :]) * inv_k

        cs2 = np.empty((h + 2 * radius + 1, w, c), dtype=np.float64)
        cs2[0, :, :] = 0.0
        cs2[1 : 1 + radius, :, :] = horiz[:1, :, :]
        cs2[1 + radius : 1 + radius + h, :, :] = horiz
        cs2[1 + radius + h :, :, :] = horiz[-1:, :, :]
        np.cumsum(cs2[1:, :, :], axis=0, out=cs2[1:, :, :])
        out = (cs2[k : k + h, :, :] - cs2[:h, :, :]) * inv_k
    return out.astype(np.float32)


def _laplacian_4band(arr, mask=None):
    """Computes RMS energy in 4 spatial frequency bands: 1px, 4px, 16px, 64px."""
    b1 = _box_blur(arr, 1)
    b4 = _box_blur(arr, 4)
    b16 = _box_blur(arr, 16)
    b64 = _box_blur(arr, 64)
    bands = (
        ("1px", arr - b1),
        ("4px", b1 - b4),
        ("16px", b4 - b16),
        ("64px", b16 - b64),
    )
    use_mask = mask is not None and bool(mask.any())
    is_vec = arr.ndim == 3
    energies = {}
    for name, diff in bands:
        sub = diff[mask] if use_mask else diff
        if is_vec:
            # Avoid per-pixel sqrt (linalg.norm) followed immediately by squaring.
            mean_sq = float(np.mean(np.sum(sub * sub, axis=-1)))
        else:
            mean_sq = float(np.mean(sub * sub))
        energies[name] = math.sqrt(mean_sq)
    return energies


def _median_3x3(gray):
    """Exact 3x3 spatial median via 9 shifted views (pure NumPy)."""
    p = np.pad(gray, 1, mode="edge")
    stack = np.stack(
        [
            p[0:-2, 0:-2], p[0:-2, 1:-1], p[0:-2, 2:],
            p[1:-1, 0:-2], p[1:-1, 1:-1], p[1:-1, 2:],
            p[2:,   0:-2], p[2:,   1:-1], p[2:,   2:],
        ],
        axis=0,
    )
    return np.median(stack, axis=0)


def _resize_mask_to(arr, target_h, target_w):
    if arr.shape[0] == target_h and arr.shape[1] == target_w:
        return arr
    im = Image.fromarray(arr.astype(np.float32))
    return np.asarray(im.resize((target_w, target_h), Image.Resampling.BILINEAR), dtype=np.float32)


def run_tier1(image_path, aov_dir=None, is_night=False, pil_img=None, aovs_out=None):
    """Tier 1: AOV Physics, Multi-Scale Geometry, and Defect Gate."""
    if pil_img is None:
        pil_img = Image.open(image_path).convert("RGB")
    rgb = np.asarray(pil_img, dtype=np.float32)
    h, w, _ = rgb.shape
    luma = 0.2126 * rgb[:, :, 0] + 0.7152 * rgb[:, :, 1] + 0.0722 * rgb[:, :, 2]

    faults = []
    metrics = {}

    # Load optional float32 AOVs
    aovs = {}
    if aov_dir and os.path.isdir(aov_dir):
        for name in ("depth", "world_normal", "albedo", "roughness", "emissive", "direct", "indirect"):
            p = os.path.join(aov_dir, f"{name}.npy")
            if os.path.isfile(p):
                aovs[name] = np.load(p)
    if aovs_out is not None:
        aovs_out.update(aovs)

    # 1. Tonal hierarchy, clip, black, key-to-fill ratio (single percentile pass)
    p05, p20, p50, p90, p95 = (float(x) for x in np.percentile(luma, (5, 20, 50, 90, 95)))
    clip_pct = float((luma > 251.0).mean() * 100.0)
    black_pct = float((luma < 4.0).mean() * 100.0)
    key_fill = p90 / max(p20, 4.0)
    dyn_range = p95 - p05
    metrics["tonal"] = {
        "p05": round(p05, 1),
        "p20": round(p20, 1),
        "p50": round(p50, 1),
        "p90": round(p90, 1),
        "p95": round(p95, 1),
        "dyn_range": round(dyn_range, 1),
        "clip_pct": round(clip_pct, 2),
        "black_pct": round(black_pct, 2),
        "key_fill_ratio": round(key_fill, 2),
    }
    if not is_night and clip_pct > 2.5:
        faults.append(f"tonal_clip: {clip_pct:.2f}% pixels clipped (>2.5%)")
    black_limit = 12.0 if is_night else 4.0
    if black_pct > black_limit:
        faults.append(f"tonal_crush: {black_pct:.2f}% pure black (>{black_limit:.1f}%)")
    min_p50 = 20.0 if is_night else 30.0
    if p50 < min_p50:
        faults.append(f"tonal_underexposed: median luma p50={p50:.1f} (<{min_p50:.0f})")
    if dyn_range < 60.0:
        faults.append(f"tonal_flat: dynamic range {dyn_range:.1f} (<60)")
    if key_fill < 1.55:
        faults.append(f"tonal_low_key_fill: p90/p20={key_fill:.2f} (<1.55)")

    # True depth-band tonal hierarchy when depth AOV is available (resize once, reuse for sky speckle)
    fg_mask = None
    depth_full = None
    if "depth" in aovs:
        depth_full = _resize_mask_to(aovs["depth"], h, w)
        if aovs_out is not None:
            aovs_out["_depth_full"] = depth_full
        valid = (depth_full > 0.05) & (depth_full < 500.0) & np.isfinite(depth_full)
        fg = valid & (depth_full < 6.0)
        mid = valid & (depth_full >= 6.0) & (depth_full < 25.0)
        bg = (~valid) | (depth_full >= 25.0)
        fg_mask = fg if fg.sum() > 200 else valid
        fg_l = float(luma[fg].mean()) if fg.any() else p50
        mid_l = float(luma[mid].mean()) if mid.any() else fg_l
        bg_l = float(luma[bg].mean()) if bg.any() else mid_l
        fg_bg_sep = abs(fg_l - bg_l) if bg.any() else abs(fg_l - mid_l)
        metrics["depth_bands"] = {
            "fg_pct": round(float(fg.mean() * 100.0), 1),
            "mid_pct": round(float(mid.mean() * 100.0), 1),
            "bg_pct": round(float(bg.mean() * 100.0), 1),
            "fg_luma": round(fg_l, 1),
            "mid_luma": round(mid_l, 1),
            "bg_luma": round(bg_l, 1),
            "fg_bg_sep": round(fg_bg_sep, 1),
        }
        # White-on-white blowout check: high median + high bright washout
        bright_wash_pct = float((luma > 235.0).mean() * 100.0)
        metrics["depth_bands"]["bright_wash_pct"] = round(bright_wash_pct, 2)
        if bright_wash_pct > 22.0 and p50 > 175.0:
            faults.append(f"white_blowout: {bright_wash_pct:.1f}% pixels >235 luma, p50={p50:.0f}")

    # 2. Multi-octave Laplacian frequency energy (kills smooth primitive toys!)
    luma_bands = _laplacian_4band(luma * (1.0 / 255.0), fg_mask)
    mid_craft = luma_bands["16px"] + luma_bands["4px"]
    craft_ratio = mid_craft / max(luma_bands["64px"], 0.02)
    metrics["freq_luma"] = {k: round(v, 4) for k, v in luma_bands.items()}
    metrics["freq_luma"]["craft_ratio"] = round(craft_ratio, 3)

    if "world_normal" in aovs:
        wn = aovs["world_normal"]
        d_raw = aovs.get("depth")
        nmask = (d_raw > 0.05) & (d_raw < 15.0) if d_raw is not None else None
        if nmask is not None and nmask.sum() < 100:
            nmask = (d_raw > 0.05) & (d_raw < 500.0)
        nbands = _laplacian_4band(wn, nmask)
        n_mid = nbands["16px"] + nbands["4px"]
        n_ratio = n_mid / max(nbands["64px"], 0.04)
        metrics["freq_normal"] = {k: round(v, 4) for k, v in nbands.items()}
        metrics["freq_normal"]["craft_ratio"] = round(n_ratio, 3)
        if n_mid < 0.14:
            faults.append(f"smooth_primitive_geometry: normal mid-freq (16px+4px)={n_mid:.3f} (<0.14)")

    # 3. Physical material & contact-grounding invariants (when AOVs present)
    if "albedo" in aovs and "roughness" in aovs:
        alb = aovs["albedo"]
        rgh = aovs["roughness"]
        emi = aovs.get("emissive")
        ah, aw = rgh.shape[:2]
        d_raw = aovs.get("depth")
        vmask = (d_raw > 0.05) & (d_raw < 500.0) if d_raw is not None else np.ones((ah, aw), dtype=bool)
        non_emi = vmask.copy()
        if emi is not None:
            non_emi &= np.max(emi, axis=-1) < 0.05
        if non_emi.sum() > 50:
            alb_max = np.max(alb, axis=-1)
            alb_ne = alb_max[non_emi]
            over_85 = float((alb_ne > 0.85).mean() * 100.0)
            under_02 = float((alb_ne < 0.02).mean() * 100.0)
            # Local 5x5 albedo + roughness variation (catches flat plastic; single percentile pass)
            alb_luma = 0.2126 * alb[:, :, 0] + 0.7152 * alb[:, :, 1] + 0.0722 * alb[:, :, 2]
            alb_var = np.abs(alb_luma - _box_blur(alb_luma, 2))
            rgh_var = np.abs(rgh - _box_blur(rgh, 2))
            mat_var = alb_var[non_emi] + rgh_var[non_emi]
            med_mat_var, p75_mat_var = (float(x) for x in np.percentile(mat_var, (50, 75)))
            metrics["materials"] = {
                "albedo_over_085_pct": round(over_85, 2),
                "albedo_under_002_pct": round(under_02, 2),
                "med_local_var": round(med_mat_var, 4),
                "p75_local_var": round(p75_mat_var, 4),
            }
            if over_85 > 4.0:
                faults.append(f"nonphysical_albedo_high: {over_85:.1f}% non-emissive pixels >0.85")
            if p75_mat_var < 0.008:
                faults.append(f"flat_plastic_materials: p75 local albedo+roughness var={p75_mat_var:.4f} (<0.008)")

    # 4. Rendering defect detectors (coherent 2x2 shadow stair-stepping + isolated 1px firefly spikes)
    if "direct" in aovs and "world_normal" in aovs and "depth" in aovs:
        dir_l = 0.2126 * aovs["direct"][:, :, 0] + 0.7152 * aovs["direct"][:, :, 1] + 0.0722 * aovs["direct"][:, :, 2]
        wn = aovs["world_normal"]
        dp = aovs["depth"]
        dh, dw = dp.shape[:2]
        dir_r = _resize_mask_to(dir_l, dh, dw)
        dir_n = dir_r / max(float(np.percentile(dir_r, 95)), 1e-4) * 255.0
        dn = np.linalg.norm(wn[:-1, 1:] - wn[:-1, :-1], axis=-1) + np.linalg.norm(wn[1:, :-1] - wn[:-1, :-1], axis=-1)
        dd = np.abs(dp[:-1, 1:] - dp[:-1, :-1]) + np.abs(dp[1:, :-1] - dp[:-1, :-1])
        smooth_surf = (dn[:-1, :-1] < 0.06) & (dd[:-1, :-1] < 0.08) & (dp[:-2, :-2] > 0.05) & (dp[:-2, :-2] < 500.0)
        c2 = dir_n[:-1, :-1] - dir_n[:-1, 1:] - dir_n[1:, :-1] + dir_n[1:, 1:]
        c2_tl = c2[:-1, :-1]
        coh = (
            smooth_surf
            & (np.abs(c2_tl) > 18.0)
            & (c2_tl * c2[:-1, 1:] < -220.0)
            & (c2_tl * c2[1:, :-1] < -220.0)
        )
        chk_bad_pct = float(coh.mean() * 100.0)
        chk_limit = 0.35
    else:
        c2 = luma[:-1, :-1] - luma[:-1, 1:] - luma[1:, :-1] + luma[1:, 1:]
        c2_tl = c2[:-1, :-1]
        coh = (
            (np.abs(c2_tl) > 24.0)
            & (c2_tl * c2[:-1, 1:] < -450.0)
            & (c2_tl * c2[1:, :-1] < -450.0)
        )
        chk_bad_pct = float(coh.mean() * 100.0)
        chk_limit = 5.0
    # Isolated 1-pixel Monte Carlo firefly detector: pixel far brighter than ALL 8 immediate neighbors
    p = np.pad(luma, 1, mode="edge")
    max_nbr = np.maximum.reduce(
        [
            p[0:-2, 0:-2], p[0:-2, 1:-1], p[0:-2, 2:],
            p[1:-1, 0:-2],                p[1:-1, 2:],
            p[2:,   0:-2], p[2:,   1:-1], p[2:,   2:],
        ]
    )
    spike_pct = float(((luma - max_nbr) > 45.0).mean() * 100.0)
    # Sky/medium 1px speckle & vertical-streak artifact detector (catches broken volumetric/swarm dithering)
    sky_speckle_pct = 0.0
    if depth_full is not None:
        sky_m = (depth_full <= 0.05) | (depth_full >= 400.0) | (~np.isfinite(depth_full))
        # Erode sky mask by 2px so silhouette borders are excluded
        sky_inner = (
            sky_m[2:-2, 2:-2]
            & sky_m[1:-3, 2:-2]
            & sky_m[3:-1, 2:-2]
            & sky_m[2:-2, 1:-3]
            & sky_m[2:-2, 3:-1]
        )
        if sky_inner.sum() > 200:
            dh_v = np.abs(luma[2:-2, 2:-2] - 0.5 * (luma[2:-2, 1:-3] + luma[2:-2, 3:-1]))
            sky_speckle_pct = float((dh_v[sky_inner] > 10.0).mean() * 100.0)
    metrics["defects"] = {
        "checkerboard_pct": round(chk_bad_pct, 4),
        "spike_pct": round(spike_pct, 4),
        "sky_speckle_pct": round(sky_speckle_pct, 4),
    }
    if chk_bad_pct > chk_limit:
        faults.append(f"shadow_checkerboard: {chk_bad_pct:.3f}% pixels show coherent 2x2 stair-step (>{chk_limit:.2f}%)")
    if spike_pct > 0.15:
        faults.append(f"firefly_spikes: {spike_pct:.3f}% isolated 1px >45/255 fireflies (>0.15%)")
    if sky_speckle_pct > 1.5:
        faults.append(f"volumetric_speckle: {sky_speckle_pct:.2f}% sky pixels show 1px speckle/streak noise (>1.5%)")

    return {
        "pass": len(faults) == 0,
        "faults": faults,
        "metrics": metrics,
    }


REAL_PROMPTS = [
    "a real photograph captured on cinema film with natural weathering, realistic light, and fine surface craft",
    "a detailed naturalistic photograph of real stone, wood, fabric, and daylight",
]
TOY_PROMPTS = [
    "a crude 3D computer graphic toy render with smooth plastic primitives and flat shading",
    "an amateur video game screenshot with clay mannequin figures and blown-out white lighting",
]


def _load_hf_local_first(loader_cls, model_id):
    """Loads cached local HF weights with zero network round-trips, falling back online only on miss."""
    try:
        return loader_cls.from_pretrained(model_id, local_files_only=True)
    except OSError:
        return loader_cls.from_pretrained(model_id)


def _tensor_from_feat(out, torch_mod):
    return out if isinstance(out, torch_mod.Tensor) else out.pooler_output


class Tier2Models:
    """Lazy-loaded local M4 MPS / CPU DINOv2 + SigLIP realism manifold evaluator."""

    def __init__(self):
        os.environ.setdefault("HF_HUB_DISABLE_PROGRESS_BARS", "1")
        os.environ.setdefault("TRANSFORMERS_VERBOSITY", "error")
        import torch
        from transformers import AutoImageProcessor, AutoModel, AutoProcessor, logging as hf_logging
        hf_logging.set_verbosity_error()

        self.torch = torch
        torch.manual_seed(0)
        if torch.backends.mps.is_available():
            self.device = torch.device("mps")
        else:
            self.device = torch.device("cpu")

        self.dino_id = "facebook/dinov2-base"
        self.siglip_id = "google/siglip-base-patch16-224"
        self.dino_proc = _load_hf_local_first(AutoImageProcessor, self.dino_id)
        self.dino = _load_hf_local_first(AutoModel, self.dino_id).to(self.device).eval()
        self.siglip_proc = _load_hf_local_first(AutoProcessor, self.siglip_id)
        self.siglip = _load_hf_local_first(AutoModel, self.siglip_id).to(self.device).eval()
        self._bank = None
        self._base_txt_emb = None
        self._brief_txt_cache = {}

    def _get_base_text_embeds(self):
        """Caches L2-normalized SigLIP text embeddings for the 4 fixed realism/toy prompts."""
        if self._base_txt_emb is None:
            ti = self.siglip_proc(
                text=REAL_PROMPTS + TOY_PROMPTS, padding="max_length", truncation=True, return_tensors="pt"
            ).to(self.device)
            with self.torch.inference_mode():
                te = _tensor_from_feat(self.siglip.get_text_features(**ti), self.torch).float()
                self._base_txt_emb = te / te.norm(dim=-1, keepdim=True).clamp(min=1e-8)
        return self._base_txt_emb

    def _get_brief_text_embed(self, brief):
        emb = self._brief_txt_cache.get(brief)
        if emb is None:
            ti = self.siglip_proc(
                text=[brief], padding="max_length", truncation=True, return_tensors="pt"
            ).to(self.device)
            with self.torch.inference_mode():
                te = _tensor_from_feat(self.siglip.get_text_features(**ti), self.torch).float()
                emb = te / te.norm(dim=-1, keepdim=True).clamp(min=1e-8)
            self._brief_txt_cache[brief] = emb
        return emb

    def dino_features_batch(self, pil_imgs):
        """Batched DINOv2 forward pass returning list of (cls_vec [D], patch_grid [Hp, Wp, D])."""
        inputs = self.dino_proc(images=pil_imgs, return_tensors="pt").to(self.device)
        with self.torch.inference_mode():
            out = self.dino(**inputs).last_hidden_state.float().cpu().numpy()  # [B, 1 + N, D]
        res = []
        for row in out:
            cls = row[0]
            cls = cls / max(float(np.linalg.norm(cls)), 1e-8)
            patches = row[1:]
            patches = patches / np.maximum(np.linalg.norm(patches, axis=-1, keepdims=True), 1e-8)
            side = int(round(math.sqrt(patches.shape[0])))
            res.append((cls, patches.reshape(side, side, -1)))
        return res

    def dino_features(self, pil_img):
        """Returns (cls_vec [D], patch_grid [Hp, Wp, D]) L2-normalized float32 numpy arrays."""
        return self.dino_features_batch([pil_img])[0]

    def siglip_scores_batch(self, pil_imgs, brief=None):
        """Batched SigLIP vision-only scoring against cached fixed text embeddings (+ optional brief)."""
        base_txt = self._get_base_text_embeds()
        txt_emb = self.torch.cat([base_txt, self._get_brief_text_embed(brief)], dim=0) if brief else base_txt
        ii = self.siglip_proc(images=pil_imgs, return_tensors="pt").to(self.device)
        with self.torch.inference_mode():
            ie = _tensor_from_feat(self.siglip.get_image_features(**ii), self.torch).float()
            ie = ie / ie.norm(dim=-1, keepdim=True).clamp(min=1e-8)
            sims = (ie @ txt_emb.T).cpu().numpy()  # [B, T]
        n_real = len(REAL_PROMPTS)
        n_toy = len(TOY_PROMPTS)
        out = []
        for row in sims:
            real_s = float(np.mean(row[:n_real]))
            toy_s = float(np.mean(row[n_real : n_real + n_toy]))
            brief_s = float(row[-1]) if brief else None
            out.append((real_s - toy_s, brief_s))
        return out

    def siglip_scores(self, pil_img, brief=None):
        """Returns (realism_margin, brief_cosine_or_None) using local SigLIP."""
        return self.siglip_scores_batch([pil_img], brief=brief)[0]

    def load_or_build_bank(self):
        """Builds & caches DINOv2 patch/CLS anchor bank from held-out .judge-bank/real/*_[1-5].jpg
        and synthetic toy anchors so calibration held-out *_0.jpg photos have zero leakage."""
        if self._bank is not None:
            return self._bank
        cache_path = os.path.join(BANK_DIR, "dino_bank_v1.npz")
        real_dir = os.path.join(BANK_DIR, "real")
        real_files = sorted(
            os.path.join(real_dir, f)
            for f in os.listdir(real_dir)
            if f.endswith((".jpg", ".png")) and not f.endswith("_0.jpg")
        ) if os.path.isdir(real_dir) else []
        toy_files = []
        cal_dir = os.path.join(BANK_DIR, "cal")
        if os.path.isdir(cal_dir):
            for name in sorted(os.listdir(cal_dir)):
                if name.startswith("toy_"):
                    bp = os.path.join(cal_dir, name, "beauty.png")
                    if os.path.isfile(bp):
                        toy_files.append((name, bp))

        sig = hashlib.sha256(
            "|".join(real_files + [p for _, p in toy_files]).encode()
        ).hexdigest()[:16]
        if os.path.isfile(cache_path):
            try:
                data = np.load(cache_path, allow_pickle=True)
                if str(data["sig"]) == sig:
                    self._bank = {
                        "real_cls": data["real_cls"],
                        "real_patches": data["real_patches"],
                        "toy_cls": data["toy_cls"],
                        "toy_patches": data["toy_patches"],
                        "toy_names": list(data["toy_names"]),
                    }
                    return self._bank
            except Exception:
                pass

        real_cls, real_patches = [], []
        if real_files:
            real_imgs = [Image.open(rf).convert("RGB") for rf in real_files]
            for c, p in self.dino_features_batch(real_imgs):
                real_cls.append(c)
                # Sample 16 stride-4 patches per real photo to keep cosine search instant
                real_patches.append(p[::4, ::4, :].reshape(-1, p.shape[-1]))

        toy_cls, toy_patches, toy_names = [], [], []
        toy_imgs = [Image.open(tf).convert("RGB") for _, tf in toy_files]
        # Also add 2 pure synthetic plastic-primitive toy anchors (guarantees leave-one-out works
        # cleanly even on toy calibration renders!).
        for seed in (0, 1):
            arr = np.zeros((256, 256, 3), dtype=np.uint8)
            arr[:, :] = (230, 235, 240) if seed == 0 else (180, 185, 190)
            yy, xx = np.mgrid[0:256, 0:256]
            r = np.hypot(xx - 128, yy - 128)
            mask = r < 70
            shade = np.clip((1.0 - r / 75.0) * 200 + 40, 0, 255).astype(np.uint8)
            arr[mask, 0] = shade[mask]
            arr[mask, 1] = (shade[mask] * 0.7).astype(np.uint8)
            arr[mask, 2] = (shade[mask] * 0.4).astype(np.uint8)
            toy_imgs.append(Image.fromarray(arr))
        all_toy_names = [tname for tname, _ in toy_files] + ["synth_toy_0", "synth_toy_1"]
        for tname, (c, p) in zip(all_toy_names, self.dino_features_batch(toy_imgs)):
            toy_cls.append(c)
            toy_patches.append(p[::4, ::4, :].reshape(-1, p.shape[-1]))
            toy_names.append(tname)

        real_cls_a = np.stack(real_cls, axis=0)
        real_patches_a = np.concatenate(real_patches, axis=0)
        toy_cls_a = np.stack(toy_cls, axis=0)
        toy_patches_a = np.stack(toy_patches, axis=0)  # [N_toys, K, D]
        os.makedirs(BANK_DIR, exist_ok=True)
        np.savez(
            cache_path,
            sig=sig,
            real_cls=real_cls_a,
            real_patches=real_patches_a,
            toy_cls=toy_cls_a,
            toy_patches=toy_patches_a,
            toy_names=np.array(toy_names),
        )
        self._bank = {
            "real_cls": real_cls_a,
            "real_patches": real_patches_a,
            "toy_cls": toy_cls_a,
            "toy_patches": toy_patches_a,
            "toy_names": toy_names,
        }
        return self._bank

    def _score_from_features(self, im, cls, patches, siglip_realism, brief_sim, brief=None, heatmap_out=None, exclude_toy_id=None):
        """Scores precomputed DINOv2 + SigLIP features against the anchor bank."""
        w, h = im.size
        bank = self.load_or_build_bank()
        hp, wp, dim = patches.shape
        flat = patches.reshape(-1, dim)

        # Leave-one-out exclusion when calibrating on a toy render so zero self-leakage occurs
        keep_toy = [i for i, n in enumerate(bank["toy_names"]) if n != exclude_toy_id]
        toy_cls = bank["toy_cls"][keep_toy]
        toy_patches = bank["toy_patches"][keep_toy].reshape(-1, dim)

        # Top-3 cosine similarity to Real-Photo Bank vs Toy Bank per 14x14 spatial patch
        # (O(K) np.partition gives exact same top-3 mean as full O(K log K) np.sort).
        real_sim_mat = flat @ bank["real_patches"].T
        toy_sim_mat = flat @ toy_patches.T
        real_top3 = np.mean(np.partition(real_sim_mat, -3, axis=1)[:, -3:], axis=1)
        toy_top3 = np.mean(np.partition(toy_sim_mat, -3, axis=1)[:, -3:], axis=1)
        patch_margin = (real_top3 - toy_top3).reshape(hp, wp)

        cls_real_sims = cls @ bank["real_cls"].T
        cls_toy_sims = cls @ toy_cls.T
        cls_real = float(np.mean(np.partition(cls_real_sims, -3)[-3:]))
        cls_toy = float(np.mean(np.partition(cls_toy_sims, -2)[-2:]))
        cls_margin = cls_real - cls_toy
        mean_patch_margin = float(patch_margin.mean())
        p10_patch_margin = float(np.percentile(patch_margin, 10))

        # Find 3 worst toy regions (3x3 patch windows with lowest Real-vs-Toy margin)
        toyness = -patch_margin
        worst_boxes = []
        used = np.zeros((hp, wp), dtype=bool)
        for _ in range(3):
            best_score = -1e9
            best_pos = None
            for py in range(max(1, hp - 2)):
                for px in range(max(1, wp - 2)):
                    if used[py : py + 3, px : px + 3].mean() > 0.35:
                        continue
                    sc = float(toyness[py : py + 3, px : px + 3].mean())
                    if sc > best_score:
                        best_score = sc
                        best_pos = (px, py)
            if best_pos is None:
                break
            px, py = best_pos
            used[py : py + 3, px : px + 3] = True
            bx = int(px * w / wp)
            by = int(py * h / hp)
            bw = int(min(w - bx, 3 * w / wp))
            bh = int(min(h - by, 3 * h / hp))
            worst_boxes.append({"x": bx, "y": by, "w": bw, "h": bh, "toyness": round(best_score, 4)})

        # Strict film-quality realism gates calibrated directly to the real CC0 photo floor
        faults = []
        if mean_patch_margin < 0.085:
            faults.append(f"dino_patch_toy_margin: {mean_patch_margin:+.4f} (< +0.085)")
        if p10_patch_margin < 0.005:
            faults.append(f"dino_patch_worst_decile: {p10_patch_margin:+.4f} (< +0.005)")
        if cls_margin < -0.025:
            faults.append(f"dino_cls_toy_margin: {cls_margin:+.4f} (< -0.025)")
        if siglip_realism < 0.016:
            faults.append(f"siglip_realism_low: {siglip_realism:+.4f} (< +0.016)")
        if brief and brief_sim is not None and brief_sim < 0.08:
            faults.append(f"siglip_brief_mismatch: {brief_sim:.4f} (< 0.08)")

        # Emit red-tinted Patch Toyness Heatmap PNG on failure or explicit request
        heatmap_written = None
        if heatmap_out and (faults or heatmap_out):
            arr = np.asarray(im, dtype=np.float32)
            norm_toy = np.clip((toyness + 0.03) / 0.14, 0.0, 1.0)
            up = np.asarray(
                Image.fromarray((norm_toy * 255.0).astype(np.uint8)).resize((w, h), Image.Resampling.BILINEAR),
                dtype=np.float32,
            ) * (1.0 / 255.0)
            overlay = arr.copy()
            overlay[:, :, 0] = np.clip(arr[:, :, 0] * (1.0 - 0.55 * up) + (255.0 * 0.55) * up, 0, 255)
            overlay[:, :, 1] = np.clip(arr[:, :, 1] * (1.0 - 0.50 * up), 0, 255)
            overlay[:, :, 2] = np.clip(arr[:, :, 2] * (1.0 - 0.50 * up), 0, 255)
            out_im = Image.fromarray(overlay.astype(np.uint8))
            draw = ImageDraw.Draw(out_im)
            for idx, box in enumerate(worst_boxes):
                x0, y0 = box["x"], box["y"]
                x1, y1 = x0 + box["w"], y0 + box["h"]
                draw.rectangle([x0, y0, x1, y1], outline=(255, 60, 40), width=2)
                draw.text((x0 + 4, y0 + 2), f"#{idx + 1} toy={box['toyness']:+.2f}", fill=(255, 240, 80))
            os.makedirs(os.path.dirname(os.path.abspath(heatmap_out)), exist_ok=True)
            out_im.save(heatmap_out)
            heatmap_written = heatmap_out

        return {
            "pass": len(faults) == 0,
            "faults": faults,
            "metrics": {
                "dino_patch_margin": round(mean_patch_margin, 4),
                "dino_patch_p10": round(p10_patch_margin, 4),
                "dino_cls_margin": round(cls_margin, 4),
                "siglip_realism": round(siglip_realism, 4),
                "siglip_brief": round(brief_sim, 4) if brief_sim is not None else None,
            },
            "worst_boxes": worst_boxes,
            "heatmap": heatmap_written,
        }

    def evaluate(self, image_path, brief=None, heatmap_out=None, exclude_toy_id=None, pil_img=None):
        """Runs DINOv2 patch Real-vs-Toy margin + Patch Toyness Heatmap + SigLIP realism & brief."""
        im = pil_img if pil_img is not None else Image.open(image_path).convert("RGB")
        self.load_or_build_bank()
        cls, patches = self.dino_features(im)
        siglip_realism, brief_sim = self.siglip_scores(im, brief=brief)
        return self._score_from_features(
            im, cls, patches, siglip_realism, brief_sim,
            brief=brief, heatmap_out=heatmap_out, exclude_toy_id=exclude_toy_id,
        )

    def evaluate_batch(self, items, brief=None):
        """Batched Tier 2 evaluation over list of `(pil_img, heatmap_out, exclude_toy_id)`."""
        if not items:
            return []
        self.load_or_build_bank()
        imgs = [it[0] for it in items]
        dino_feats = self.dino_features_batch(imgs)
        siglip_res = self.siglip_scores_batch(imgs, brief=brief)
        out = []
        for (im, hm_out, excl), (cls, patches), (sig_r, sig_b) in zip(items, dino_feats, siglip_res):
            out.append(
                self._score_from_features(
                    im, cls, patches, sig_r, sig_b,
                    brief=brief, heatmap_out=hm_out, exclude_toy_id=excl,
                )
            )
        return out


def build_stress_views(image_path, aov_dir, out_dir, pil_img=None, depth_full=None):
    """Generates deterministic 0.5m hero close-up crop and depth-only silhouette cutout."""
    os.makedirs(out_dir, exist_ok=True)
    im = pil_img if pil_img is not None else Image.open(image_path).convert("RGB")
    w, h = im.size
    closeup_path = os.path.join(out_dir, "closeup_05m.png")
    silhouette_path = os.path.join(out_dir, "silhouette.png")
    depth_path = os.path.join(aov_dir, "depth.npy") if aov_dir else None

    if depth_full is None and depth_path and os.path.isfile(depth_path):
        depth_full = _resize_mask_to(np.load(depth_path), h, w)

    if depth_full is not None:
        fg = (depth_full > 0.05) & (depth_full < 8.0) & np.isfinite(depth_full)
        if not fg.any():
            fg = (depth_full > 0.05) & (depth_full < 30.0) & np.isfinite(depth_full)
        # Depth-only silhouette cutout: foreground black (0) on pure white (255)
        sil = np.full((h, w, 3), 255, dtype=np.uint8)
        sil[fg] = 0
        Image.fromarray(sil).save(silhouette_path)
        ys, xs = np.where(fg)
        if len(xs) > 100:
            cx, cy = int(np.median(xs)), int(np.median(ys))
        else:
            cx, cy = w // 2, h // 2
    else:
        cx, cy = w // 2, h // 2
        sil = np.full((h, w, 3), 255, dtype=np.uint8)
        Image.fromarray(sil).save(silhouette_path)

    cw, ch = max(128, w // 3), max(96, h // 3)
    x0 = max(0, min(w - cw, cx - cw // 2))
    y0 = max(0, min(h - ch, cy - ch // 2))
    closeup_im = im.crop((x0, y0, x0 + cw, y0 + ch)).resize((w, h), Image.Resampling.BICUBIC)
    closeup_im.save(closeup_path)
    return closeup_path, silhouette_path, closeup_im


def run_calibrate(models):
    """Runs the 12-image Calibration Suite: must PASS 4/4 real CC0 photos and FAIL 4/4 known toys."""
    if not os.path.isfile(CAL_MANIFEST):
        print(f"FAIL film-judge --calibrate: missing {CAL_MANIFEST}", file=sys.stderr)
        return 1
    cal = json.load(open(CAL_MANIFEST))
    entries = cal.get("entries", [])
    t0 = time.monotonic()
    real_pass = real_tot = 0
    craft_pass = craft_tot = 0
    toy_fail = toy_tot = 0
    rows = []

    # Decode images and run NumPy Tier 1 concurrently across threads (PIL/NumPy release the GIL),
    # then batch all images through Tier 2 DINOv2 + SigLIP.
    def _prep_entry(e):
        img = os.path.join(BANK_DIR, e["image"])
        adir = os.path.join(BANK_DIR, e["aov_dir"]) if e.get("aov_dir") else None
        is_night = e.get("mood") == "candle_storm"
        pil_im = Image.open(img).convert("RGB")
        t1 = run_tier1(img, aov_dir=adir, is_night=is_night, pil_img=pil_im)
        excl = e["id"] if e["group"] == "known_toy" else None
        return t1, (pil_im, None, excl)

    workers = min(4, max(1, len(entries)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        prepped = list(pool.map(_prep_entry, entries))
    t1_results = [p[0] for p in prepped]
    batch_items = [p[1] for p in prepped]

    t2_results = models.evaluate_batch(batch_items)
    for e, t1, t2 in zip(entries, t1_results, t2_results):
        passed = t1["pass"] and t2["pass"]
        grp = e["group"]
        if grp == "real_photo":
            real_tot += 1
            real_pass += int(passed)
        elif grp == "high_craft":
            craft_tot += 1
            craft_pass += int(passed)
        elif grp == "known_toy":
            toy_tot += 1
            toy_fail += int(not passed)
        rows.append((e["id"], grp, e["expect"], "PASS" if passed else "FAIL", t1, t2))

    dt = (time.monotonic() - t0)
    ok = (real_tot >= 4 and real_pass == real_tot) and (toy_tot >= 4 and toy_fail == toy_tot)
    tag = "PASS" if ok else "FAIL"
    per_frame = dt / max(len(entries), 1)
    print(
        f"{tag} film-judge --calibrate ({len(entries)} images, {dt:.2f}s total, {per_frame:.2f}s/frame) | "
        f"real={real_pass}/{real_tot} PASS, high_craft={craft_pass}/{craft_tot} PASS, known_toys={toy_fail}/{toy_tot} FAIL"
    )
    for cid, grp, exp, got, t1, t2 in rows:
        m2 = t2["metrics"]
        fault_str = "; ".join((t1["faults"] + t2["faults"])[:2])
        print(
            f"  {got:4s} (want {exp:4s}) {cid:18s} [{grp:10s}] "
            f"dino_p={m2['dino_patch_margin']:+.3f} dino_c={m2['dino_cls_margin']:+.3f} "
            f"siglip={m2['siglip_realism']:+.3f} {fault_str}"
        )
    return 0 if ok else 1


def main():
    ensure_vision_venv()
    ap = argparse.ArgumentParser(prog="film_judge.py")
    ap.add_argument("--calibrate", action="store_true")
    ap.add_argument("--image", default=None)
    ap.add_argument("--aov-dir", default=None)
    ap.add_argument("--brief", default=None)
    ap.add_argument("--heatmap", default=None)
    ap.add_argument("--stress-dir", default=None)
    ap.add_argument("--night", action="store_true")
    ap.add_argument("--exclude-toy", default=None)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    models = Tier2Models()
    if args.calibrate:
        return run_calibrate(models)

    if not args.image or not os.path.isfile(args.image):
        print("FAIL film-judge: --image required", file=sys.stderr)
        return 1

    t0 = time.monotonic()
    pil_im = Image.open(args.image).convert("RGB")
    aovs_cache = {}
    t1 = run_tier1(args.image, aov_dir=args.aov_dir, is_night=args.night, pil_img=pil_im, aovs_out=aovs_cache)
    stress = {}
    stress_faults = []
    if args.stress_dir:
        cu_p, sil_p, cu_im = build_stress_views(
            args.image, args.aov_dir, args.stress_dir,
            pil_img=pil_im, depth_full=aovs_cache.get("_depth_full"),
        )
        t2, t2_cu = models.evaluate_batch(
            [(pil_im, args.heatmap, args.exclude_toy), (cu_im, None, args.exclude_toy)],
            brief=args.brief,
        )
        cu_dp = t2_cu["metrics"]["dino_patch_margin"]
        cu_sig = t2_cu["metrics"]["siglip_realism"]
        if cu_dp < 0.04:
            stress_faults.append(f"closeup_05m_toy_margin: {cu_dp:+.4f} (< +0.040)")
        if cu_sig < 0.008:
            stress_faults.append(f"closeup_05m_siglip_low: {cu_sig:+.4f} (< +0.008)")
        stress = {
            "closeup_path": cu_p,
            "silhouette_path": sil_p,
            "closeup_dino_patch_margin": cu_dp,
            "closeup_siglip_realism": cu_sig,
            "faults": stress_faults,
        }
    else:
        t2 = models.evaluate(
            args.image, brief=args.brief, heatmap_out=args.heatmap,
            exclude_toy_id=args.exclude_toy, pil_img=pil_im,
        )
    dt = (time.monotonic() - t0) * 1000.0
    passed = t1["pass"] and t2["pass"] and len(stress_faults) == 0
    out = {
        "ok": passed,
        "ms": round(dt, 1),
        "tier1": t1,
        "tier2": t2,
        "stress": stress,
    }
    if args.json:
        print(json.dumps(out, indent=2))
        return 0 if passed else 1
    tag = "PASS" if passed else "FAIL"
    m2 = t2["metrics"]
    print(
        f"{tag} film-judge ({os.path.basename(args.image)}, {dt:.0f} ms) | "
        f"T1[{'ok' if t1['pass'] else 'FAIL'}] T2[{'ok' if t2['pass'] else 'FAIL'}] "
        f"dino_patch={m2['dino_patch_margin']:+.3f} (p10={m2['dino_patch_p10']:+.3f}) "
        f"dino_cls={m2['dino_cls_margin']:+.3f} siglip={m2['siglip_realism']:+.3f}"
    )
    for f in t1["faults"]:
        print(f"  T1 FAULT: {f}")
    for f in t2["faults"]:
        print(f"  T2 FAULT: {f}")
    for f in stress_faults:
        print(f"  STRESS FAULT: {f}")
    if not passed and t2["worst_boxes"]:
        print("  WORST TOY REGIONS:")
        for i, b in enumerate(t2["worst_boxes"]):
            print(f"    #{i+1}: box=({b['x']},{b['y']},{b['w']}x{b['h']}) toyness={b['toyness']:+.3f}")
    if t2.get("heatmap"):
        print(f"  heatmap -> {t2['heatmap']}")
    if stress:
        print(f"  stress views -> {stress['closeup_path']} , {stress['silhouette_path']}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
