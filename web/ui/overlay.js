// Top-level HTML/CSS/SVG overlay coordinator connecting the WebGPU browser host,
// controller-first focus router, live WASM-driven 8-way radial SVG word wheel,
// grimoire workbench, slow-motion contact replay controls, and account/trade/guild shell.

import { ControllerFocusRouter } from "./focus.js";
import { createWordWheel } from "./wheel.js";
import { mountGrimoire } from "./grimoire.js";
import { mountReplay } from "./replay.js";
import { mountShell } from "./shell.js";

const PANELS = ["wheel", "grimoire", "replay", "shell"];

export function mountOverlay({ host, replay, onReplayShare }) {
  let activePanel = replay ? "replay" : "wheel";
  let replayActive = Boolean(replay);
  let lastSnapshot = null;
  const pendingCommands = [];

  const wheelHost = document.getElementById("wheel-host");
  const grimoireEl = document.getElementById("panel-grimoire");
  const replayEl = document.getElementById("panel-replay");
  const shellEl = document.getElementById("panel-shell");
  const sentenceEl = document.getElementById("sentence-text");
  const metricsEl = document.getElementById("hud-metrics");

  // Compact visual status strip above the wheel (visual Flux/Coherence/Guard bars + clickable mode/AI/lang pills).
  const wheelPanel = document.getElementById("panel-wheel");
  const gaugesBar = document.createElement("div");
  gaugesBar.id = "arena-live-gauges";
  gaugesBar.className = "hud-pill";
  gaugesBar.style.marginBottom = "10px";
  gaugesBar.style.fontSize = "0.73rem";
  gaugesBar.style.gap = "10px";
  gaugesBar.style.display = "flex";
  gaugesBar.style.alignItems = "center";
  gaugesBar.style.flexWrap = "wrap";
  gaugesBar.style.pointerEvents = "auto";

  function mkMeter(label, color) {
    const wrap = document.createElement("span");
    wrap.style.display = "inline-flex";
    wrap.style.alignItems = "center";
    wrap.style.gap = "5px";
    const lbl = document.createElement("span");
    lbl.textContent = label;
    lbl.style.opacity = "0.72";
    lbl.style.fontSize = "0.66rem";
    const track = document.createElement("span");
    track.style.width = "46px";
    track.style.height = "6px";
    track.style.borderRadius = "3px";
    track.style.background = "rgba(255,255,255,0.12)";
    track.style.overflow = "hidden";
    track.style.display = "inline-block";
    const fill = document.createElement("span");
    fill.style.display = "block";
    fill.style.height = "100%";
    fill.style.width = "100%";
    fill.style.background = color;
    fill.style.transformOrigin = "left center";
    fill.style.transform = "scaleX(1)";
    track.appendChild(fill);
    wrap.append(lbl, track);
    return { wrap, fill };
  }

  function mkChip(text, onClick) {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = text;
    b.style.background = "rgba(240,185,91,0.14)";
    b.style.border = "1px solid rgba(240,185,91,0.42)";
    b.style.color = "#f6edd8";
    b.style.borderRadius = "999px";
    b.style.padding = "2px 8px";
    b.style.fontSize = "0.68rem";
    b.style.cursor = "pointer";
    b.addEventListener("click", onClick);
    return b;
  }

  const modeChip = mkChip("DUEL", () => {
    const isNon = lastSnapshot?.mode === "noncombat";
    queueWasmCommand(isNon ? "MODE:0" : "MODE:1");
  });
  const aiChip = mkChip("Calm Partner", () => {
    const next = ((lastSnapshot?.aiProfile ?? 0) + 1) % 3;
    queueWasmCommand(`AI:${next}`);
  });
  const langChip = mkChip("FLUENT", () => queueWasmCommand("FLUENT"));

  const mFlux = mkMeter("FLUX", "linear-gradient(90deg,#e09f3e,#ffd972)");
  const mCoh = mkMeter("COH", "linear-gradient(90deg,#3fb8cc,#8cf0ff)");
  const mGuard = mkMeter("YOU", "linear-gradient(90deg,#48c78e,#8ff5c6)");
  const mRival = mkMeter("RIVAL", "linear-gradient(90deg,#d9534f,#ff9a76)");
  const badgeExtra = document.createElement("span");
  badgeExtra.style.color = "#ffd972";
  badgeExtra.style.fontWeight = "700";
  badgeExtra.style.fontSize = "0.70rem";

  gaugesBar.append(modeChip, aiChip, langChip, mFlux.wrap, mCoh.wrap, mGuard.wrap, mRival.wrap, badgeExtra);
  if (wheelPanel && wheelHost) {
    wheelPanel.insertBefore(gaugesBar, wheelHost);
  }

  // Diegetic Non-Combat Mode center crosshair reticle + aimed courtyard fuel label.
  const reticle = document.createElement("div");
  reticle.id = "noncombat-reticle";
  reticle.style.position = "fixed";
  reticle.style.left = "50%";
  reticle.style.top = "50%";
  reticle.style.transform = "translate(-50%,-50%)";
  reticle.style.pointerEvents = "none";
  reticle.style.opacity = "0";
  reticle.style.transition = "opacity 160ms ease";
  reticle.style.display = "flex";
  reticle.style.flexDirection = "column";
  reticle.style.alignItems = "center";
  reticle.style.gap = "8px";
  const retDot = document.createElement("div");
  retDot.style.width = "10px";
  retDot.style.height = "10px";
  retDot.style.borderRadius = "50%";
  retDot.style.border = "1.5px solid rgba(240,185,91,0.88)";
  retDot.style.boxShadow = "0 0 8px rgba(240,185,91,0.55)";
  const retLbl = document.createElement("div");
  retLbl.style.fontSize = "0.68rem";
  retLbl.style.letterSpacing = "0.08em";
  retLbl.style.color = "#f6edd8";
  retLbl.style.background = "rgba(10,13,20,0.72)";
  retLbl.style.border = "1px solid rgba(240,185,91,0.35)";
  retLbl.style.borderRadius = "999px";
  retLbl.style.padding = "2px 9px";
  retLbl.textContent = "BASALT DAIS · OPEN COURTYARD";
  reticle.append(retDot, retLbl);
  document.body.appendChild(reticle);

  function queueWasmCommand(cmd) {
    pendingCommands.push(cmd);
  }

  const wheel = createWordWheel(wheelHost, {
    onSpeak(words) {
      if (sentenceEl) sentenceEl.textContent = words.join(" · ");
    },
    onWasmPick(slot) {
      queueWasmCommand(`PICK:${slot}`);
    },
  });

  const grimoire = mountGrimoire(grimoireEl, {
    wheel,
    onCommand: queueWasmCommand,
    onSparMode: () => {
      queueWasmCommand("MODE:0");
      setPanel("wheel");
    },
  });

  const replayCtrl = mountReplay(replayEl, {
    initialReplay: replay,
    onShare: onReplayShare,
    onPlayOffline: () => {
      replayActive = false;
      if (location.hash.includes("replay=")) {
        history.replaceState(null, "", `${location.pathname}${location.search}`);
      }
      setPanel("wheel");
    },
  });
  const shell = mountShell(shellEl);

  const focus = new ControllerFocusRouter({
    onPanelCycle(dir) {
      const idx = (PANELS.indexOf(activePanel) + dir + PANELS.length) % PANELS.length;
      setPanel(PANELS[idx]);
    },
    onBackToWheel() {
      if (activePanel === "wheel") wheel.cancelBranch();
      else setPanel("wheel");
    },
  });

  function setPanel(name) {
    activePanel = PANELS.includes(name) ? name : "wheel";
    if (activePanel === "replay") replayActive = true;
    for (const p of PANELS) {
      const el = document.getElementById(`panel-${p}`);
      if (el) el.hidden = p !== activePanel;
      const btn = document.querySelector(`.hud-btn[data-panel="${p}"]`);
      if (btn) btn.setAttribute("aria-pressed", String(p === activePanel));
    }
    focus.setScope(document.getElementById(`panel-${activePanel}`));
  }

  document.querySelectorAll(".hud-btn[data-panel]").forEach((btn) => {
    btn.addEventListener("click", () => setPanel(btn.dataset.panel));
  });

  window.addEventListener("keydown", (e) => {
    if (e.target && (e.target.tagName === "INPUT" || e.target.tagName === "TEXTAREA" || e.target.tagName === "SELECT")) return;
    const k = e.key.toLowerCase();
    if (k === "l") setPanel("wheel");
    else if (k === "g") setPanel(activePanel === "grimoire" ? "wheel" : "grimoire");
    else if (k === "v") setPanel(activePanel === "replay" ? "wheel" : "replay");
    else if (k === "t") setPanel(activePanel === "shell" ? "wheel" : "shell");
  });

  function applyLiveSnapshot(snap) {
    lastSnapshot = snap;
    if (sentenceEl && typeof snap.sentence === "string") {
      const catTag = snap.cat ? ` [${snap.cat}]` : "";
      sentenceEl.textContent = `${snap.sentence}${catTag}`;
    }
    wheel.applyWasmSnapshot(snap);
    if (gaugesBar) {
      const noncombat = snap.mode === "noncombat";
      modeChip.textContent = noncombat ? "SPELLCRAFT" : "DUEL";
      aiChip.textContent = snap.ai || "Calm Partner";
      aiChip.style.opacity = noncombat ? "0.45" : "1";
      langChip.textContent = snap.fluent === false ? "MYSTERY" : "FLUENT";
      const clamp01 = (v) => Math.max(0, Math.min(1, Number(v ?? 100) / 100));
      mFlux.fill.style.transform = `scaleX(${clamp01(snap.flux).toFixed(3)})`;
      mCoh.fill.style.transform = `scaleX(${clamp01(snap.coherence).toFixed(3)})`;
      mGuard.fill.style.transform = `scaleX(${clamp01(snap.guard).toFixed(3)})`;
      mRival.fill.style.transform = `scaleX(${clamp01(snap.rivalGuard).toFixed(3)})`;

      const extras = [];
      if (snap.counterMs > 0) extras.push(`COUNTER ${(snap.counterMs / 1000).toFixed(1)}s`);
      if (snap.rallyDepth > 0) extras.push(`RALLY x${snap.rallyDepth}`);
      if (snap.banked > 0) extras.push(`BANK +${snap.banked}`);
      if (snap.cue && snap.cue !== "Clean physical resonance.") extras.push(snap.cue);
      badgeExtra.textContent = extras.join(" · ");

      reticle.style.opacity = noncombat && activePanel === "wheel" ? "1" : "0";
      if (typeof snap.aimLabel === "string") {
        retLbl.textContent = snap.aimLabel;
      }
    }
    grimoire.onWasmSnapshot?.(snap);
  }

  setPanel(activePanel);

  return {
    setPanel,
    getActivePanel: () => activePanel,
    getLastSnapshot: () => lastSnapshot,
    onGamepadButton(_pad, button, pressed) {
      if (activePanel === "wheel" && button === 0 && pressed) {
        wheel.commitSelected();
        return;
      }
      focus.onGamepadButton(button, pressed);
    },
    onGamepadAxis(_pad, axis, value) {
      if (activePanel === "wheel" && (axis === 2 || axis === 3)) {
        wheel.onStick(axis, value);
        return;
      }
      focus.onGamepadAxis(axis, value);
    },
    getFrameTime(defaultTime) {
      if (replayActive) {
        return replayCtrl.advanceTime(defaultTime);
      }
      return defaultTime;
    },
    isReplayActive: () => replayActive,
    onFrameTick({ fps, vramLiveMib, vramBudgetMib, wasmMib, epoch }) {
      if (!metricsEl) return;
      metricsEl.textContent = `${fps.toFixed(0)} fps · VRAM ${vramLiveMib.toFixed(0)}/${vramBudgetMib} MiB · WASM ${wasmMib.toFixed(0)} MiB${epoch ? ` · E${epoch}` : ""}`;
    },
    handleHostService(service, body) {
      if (service === "app/arena/sync") {
        try {
          const snap = JSON.parse(new TextDecoder().decode(body));
          applyLiveSnapshot(snap);
        } catch {}
        if (pendingCommands.length > 0) {
          const next = pendingCommands.shift();
          return typeof next === "string" ? next : JSON.stringify(next);
        }
        return "";
      }
      if (service === "ui/panel") {
        setPanel(new TextDecoder().decode(body));
        return "ok";
      }
      if (service === "ui/telegraph") {
        try {
          const msg = JSON.parse(new TextDecoder().decode(body));
          wheel.updateParryTelegraph(msg.incoming, msg.answer, Boolean(msg.urgent));
        } catch {}
        return "ok";
      }
      if (service === "replay/state") {
        return JSON.stringify(replayCtrl.state);
      }
      return shell.handleService(service, body);
    },
  };
}
