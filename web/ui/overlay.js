// Top-level HTML/CSS/SVG overlay coordinator connecting the WebGPU browser host,
// controller-first focus router, 8-way radial SVG word wheel, grimoire workbench,
// instant deterministic duel replay controls, and account/trade/guild shell.

import { ControllerFocusRouter } from "./focus.js";
import { createWordWheel } from "./wheel.js";
import { mountGrimoire } from "./grimoire.js";
import { mountReplay } from "./replay.js";
import { mountShell } from "./shell.js";

const PANELS = ["wheel", "grimoire", "replay", "shell"];

export function mountOverlay({ host, replay, onReplayShare }) {
  let activePanel = replay ? "replay" : "wheel";
  let replayActive = Boolean(replay);

  const wheelHost = document.getElementById("wheel-host");
  const grimoireEl = document.getElementById("panel-grimoire");
  const replayEl = document.getElementById("panel-replay");
  const shellEl = document.getElementById("panel-shell");
  const sentenceEl = document.getElementById("sentence-text");
  const metricsEl = document.getElementById("hud-metrics");

  const wheel = createWordWheel(wheelHost, {
    onSpeak(words) {
      if (sentenceEl) sentenceEl.textContent = words.join(" · ");
      const isGlassParry = words[0] === "through" && words[1] === "sand";
      wheel.updateParryTelegraph(
        isGlassParry ? "PARRY LANDED: molten glass branch formed" : "burn · air · strike",
        isGlassParry ? "SHATTERING GLASS — COOLING" : 'PARRY WINDOW: ANSWER "through · sand"',
        !isGlassParry,
      );
    },
  });

  const grimoire = mountGrimoire(grimoireEl, { wheel });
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
    if (e.target && (e.target.tagName === "INPUT" || e.target.tagName === "TEXTAREA")) return;
    const k = e.key.toLowerCase();
    if (k === "l") setPanel("wheel");
    else if (k === "g") setPanel("grimoire");
    else if (k === "r") setPanel("replay");
    else if (k === "t") setPanel("shell");
  });

  setPanel(activePanel);

  return {
    setPanel,
    getActivePanel: () => activePanel,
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
