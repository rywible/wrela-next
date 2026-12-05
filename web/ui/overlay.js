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

  // Create compact live status & flux/coherence/guard bar strip above the wheel (zero layout churn).
  const wheelPanel = document.getElementById("panel-wheel");
  const gaugesBar = document.createElement("div");
  gaugesBar.id = "arena-live-gauges";
  gaugesBar.className = "hud-pill";
  gaugesBar.style.marginBottom = "10px";
  gaugesBar.style.fontSize = "0.76rem";
  gaugesBar.style.gap = "12px";
  gaugesBar.textContent = "DUEL · FLUX 100 · COH 100 · GUARD 100 vs 100";
  if (wheelPanel && wheelHost) {
    wheelPanel.insertBefore(gaugesBar, wheelHost);
  }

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
      const modeTag = snap.mode === "noncombat" ? "NON-COMBAT" : `DUEL (${snap.ai || "Rival"})`;
      const langTag = snap.fluent === false ? "MYSTERY" : "FLUENT";
      const rallyTag = snap.rallyDepth ? ` · RALLY x${snap.rallyDepth}` : "";
      const bankTag = snap.banked > 0 ? ` · BANK +${snap.banked}` : "";
      const cueTag = snap.cue && snap.cue !== "Clean physical resonance." ? ` · ${snap.cue}` : "";
      gaugesBar.textContent =
        `${modeTag} [${langTag}] · FLUX ${snap.flux ?? 100} · COH ${snap.coherence ?? 100}` +
        ` · GUARD ${snap.guard ?? 100} vs ${snap.rivalGuard ?? 100}${rallyTag}${bankTag}${cueTag}`;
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
