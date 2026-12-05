// Instant URL-shareable deterministic duel replay codec (`#replay=...` / `?replay=...`)
// and spectator read overlay (branch probabilities, cast/parry breakdown, slow-motion scrub,
// free-orbit camera toggle, progressive freeze-frame refinement, and one-click offline play).

import { escapeHtml } from "./escape.js";

const DEFAULT_REPLAY = {
  v: 1,
  seasonSeed: "s01-9f4c2a18",
  scene: 16,
  duration: 4.5,
  t: 1.2,
  speed: 0.25,
  paused: false,
  orbit: false,
  refine: false,
  casterA: { name: "Kaelen (Attacker)", cast: ["burn", "air", "strike"], fluxKw: 48.2 },
  casterB: { name: "Sera (Defender)", parry: ["through", "sand"], contactS: 1.18 },
  branches: [
    { label: "through · sand (glass parry)", prob: 0.64 },
    { label: "turn · bolt (deflect)", prob: 0.23 },
    { label: "raise · stone (absorb)", prob: 0.13 },
  ],
  inputs: [
    [0.0, 0, 1],
    [0.42, 0, 2],
    [0.95, 1, 0],
    [1.18, 1, 1],
  ],
};

const SAFE_SEED_RE = /^[A-Za-z0-9_.-]{1,64}$/;

function sanitizeSeed(raw) {
  const s = String(raw ?? "");
  return SAFE_SEED_RE.test(s) ? s : DEFAULT_REPLAY.seasonSeed;
}

function toBase64Url(bytes) {
  let bin = "";
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

function fromBase64Url(str) {
  const norm = str.replace(/-/g, "+").replace(/_/g, "/");
  const pad = norm.length % 4 === 0 ? "" : "=".repeat(4 - (norm.length % 4));
  const bin = atob(norm + pad);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function encodeReplayPayload(state) {
  const compact = {
    v: 1,
    s: sanitizeSeed(state.seasonSeed),
    sc: Number.isFinite(Number(state.scene)) ? Number(state.scene) : 16,
    t: Number((Number.isFinite(Number(state.t)) ? Number(state.t) : 1.2).toFixed(3)),
    sp: Number((Number.isFinite(Number(state.speed)) ? Number(state.speed) : 0.25).toFixed(2)),
    in: Array.isArray(state.inputs) ? state.inputs : DEFAULT_REPLAY.inputs,
  };
  return toBase64Url(new TextEncoder().encode(JSON.stringify(compact)));
}

export function encodeReplayUrl(state) {
  const payload = encodeReplayPayload(state);
  const base = `${location.origin}${location.pathname}`;
  return `${base}#replay=${payload}`;
}

export function parseReplayUrl(href) {
  try {
    const u = new URL(href);
    let raw = u.searchParams.get("replay");
    if (!raw && u.hash.includes("replay=")) {
      const m = u.hash.match(/replay=([A-Za-z0-9_-]+)/);
      if (m) raw = m[1];
    }
    if (!raw) return null;
    const json = JSON.parse(new TextDecoder().decode(fromBase64Url(raw)));
    const t = Number(json.t);
    const sp = Number(json.sp);
    const sc = Number(json.sc);
    return {
      ...structuredClone(DEFAULT_REPLAY),
      seasonSeed: sanitizeSeed(json.s),
      scene: Number.isFinite(sc) ? Math.max(0, Math.min(999, Math.floor(sc))) : 16,
      t: Number.isFinite(t) ? Math.max(0, Math.min(DEFAULT_REPLAY.duration, t)) : 1.2,
      speed: Number.isFinite(sp) ? Math.max(0.05, Math.min(4.0, sp)) : 0.25,
      inputs: Array.isArray(json.in)
        ? json.in.slice(0, 1024).filter((x) => Array.isArray(x))
        : DEFAULT_REPLAY.inputs,
    };
  } catch {
    return null;
  }
}

export function mountReplay(rootEl, { initialReplay, onPlayOffline, onShare }) {
  const state = initialReplay ? structuredClone(initialReplay) : structuredClone(DEFAULT_REPLAY);
  state.seasonSeed = sanitizeSeed(state.seasonSeed);
  let lastWall = performance.now();

  function render() {
    rootEl.innerHTML = `
      <div class="spectator-row">
        <div class="card">
          <h3>Cast vs Parry Breakdown</h3>
          <div class="status-note"><strong>${escapeHtml(state.casterA.name)}:</strong> ${escapeHtml(state.casterA.cast.join(" · "))} (${escapeHtml(state.casterA.fluxKw)} kW)</div>
          <div class="status-note"><strong>${escapeHtml(state.casterB.name)}:</strong> ${escapeHtml(state.casterB.parry.join(" · "))} @ ${escapeHtml(state.casterB.contactS)}s</div>
          <div class="status-note">Seed <code>${escapeHtml(state.seasonSeed)}</code> · ${state.inputs.length} input frames</div>
        </div>
        <div class="card">
          <h3>Opponent Tongue-Tree Read</h3>
          ${state.branches
            .map((b) => {
              const prob = Math.max(0, Math.min(1, Number(b.prob) || 0));
              return `
              <div>
                <div class="status-note">${escapeHtml(b.label)} — <strong>${Math.round(prob * 100)}%</strong></div>
                <div class="prob-bar"><div class="prob-fill" style="transform:scaleX(${prob})"></div></div>
              </div>`;
            })
            .join("")}
        </div>
        <div class="card">
          <h3>Instant Arena Controls</h3>
          <div class="tabs">
            <button class="btn ${state.orbit ? "btn-primary" : ""}" id="rep-orbit">Orbit Camera</button>
            <button class="btn ${state.refine ? "btn-primary" : ""}" id="rep-refine">Freeze Refine</button>
            <button class="btn" id="rep-share">Copy Replay URL</button>
            <button class="btn btn-primary" id="rep-offline">Play Offline</button>
          </div>
          <div class="status-note" id="rep-status">Deterministic URL replay (${encodeReplayPayload(state).length} B payload)</div>
        </div>
      </div>
      <div class="scrub-row">
        <button class="btn ${state.paused ? "btn-primary" : ""}" id="rep-play">${state.paused ? "Play" : "Pause"}</button>
        <label class="status-note">Speed
          <select id="rep-speed">
            ${[0.1, 0.25, 0.5, 1.0]
              .map((s) => `<option value="${s}" ${Math.abs(state.speed - s) < 0.01 ? "selected" : ""}>${s}x</option>`)
              .join("")}
          </select>
        </label>
        <input type="range" id="rep-scrub" min="0" max="${state.duration}" step="0.01" value="${state.t.toFixed(2)}" aria-label="Replay timeline scrub" />
        <span class="status-note" id="rep-time">${state.t.toFixed(2)}s / ${state.duration.toFixed(2)}s</span>
      </div>
    `;

    rootEl.querySelector("#rep-play")?.addEventListener("click", () => {
      state.paused = !state.paused;
      lastWall = performance.now();
      render();
    });
    rootEl.querySelector("#rep-speed")?.addEventListener("change", (e) => {
      state.speed = Number(e.target.value) || 0.25;
    });
    rootEl.querySelector("#rep-scrub")?.addEventListener("input", (e) => {
      state.t = Number(e.target.value) || 0;
      const tEl = rootEl.querySelector("#rep-time");
      if (tEl) tEl.textContent = `${state.t.toFixed(2)}s / ${state.duration.toFixed(2)}s`;
    });
    rootEl.querySelector("#rep-orbit")?.addEventListener("click", () => {
      state.orbit = !state.orbit;
      render();
    });
    rootEl.querySelector("#rep-refine")?.addEventListener("click", () => {
      state.refine = !state.refine;
      if (state.refine) state.paused = true;
      render();
    });
    rootEl.querySelector("#rep-share")?.addEventListener("click", async () => {
      const url = onShare ? await onShare(state) : encodeReplayUrl(state);
      history.replaceState(null, "", url);
      navigator.clipboard?.writeText?.(url).catch(() => {});
      const st = rootEl.querySelector("#rep-status");
      if (st) st.textContent = `Copied replay link (${encodeReplayPayload(state).length} B)`;
    });
    rootEl.querySelector("#rep-offline")?.addEventListener("click", () => {
      state.paused = false;
      state.refine = false;
      onPlayOffline?.();
    });
  }

  function advanceTime(fallbackTime) {
    const now = performance.now();
    const dt = Math.min(0.1, (now - lastWall) * 0.001);
    lastWall = now;
    if (!state.paused) {
      state.t = (state.t + dt * state.speed) % state.duration;
      const scrub = rootEl.querySelector("#rep-scrub");
      const tEl = rootEl.querySelector("#rep-time");
      if (scrub) scrub.value = state.t.toFixed(2);
      if (tEl) tEl.textContent = `${state.t.toFixed(2)}s / ${state.duration.toFixed(2)}s`;
    }
    return Number.isFinite(state.t) ? state.t : fallbackTime;
  }

  render();
  return { state, advanceTime, render };
}
