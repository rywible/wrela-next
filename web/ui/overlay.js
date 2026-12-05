// Top-level HTML/CSS/SVG overlay coordinator connecting the WebGPU host, controller focus
// router, 8-way radial SVG word wheel, lazy-loaded modal workbenches (dynamic import()),
// dirty-only HUD slot updates (<= 0.05 ms/frame), and `engine.wasm` Spell Workbench.

import { ControllerFocusRouter } from "./focus.js";
import { createWordWheel } from "./wheel.js";
import { compileSpell, getSpellTree, inspectBootWtape } from "./engine-bridge.js";

const PANELS = ["wheel", "grimoire", "replay", "shell"];

export function mountOverlay({ host, replay, onReplayShare }) {
  let activePanel = replay ? "replay" : "wheel";
  let replayActive = Boolean(replay);
  let currentIncoming = "burn air strike";
  let canonicalTree = null;

  const wheelHost = document.getElementById("wheel-host");
  const grimoireEl = document.getElementById("panel-grimoire");
  const replayEl = document.getElementById("panel-replay");
  const shellEl = document.getElementById("panel-shell");
  const sentenceEl = document.getElementById("sentence-text");
  const metricsEl = document.getElementById("hud-metrics");

  let grimoireCtrl = null;
  let replayCtrl = null;
  let shellCtrl = null;
  let lastSentence = "";
  let lastMetricsText = "";

  const wheel = createWordWheel(wheelHost, {
    async onSpeak(words) {
      const joined = words.join(" · ");
      if (sentenceEl && joined !== lastSentence) {
        lastSentence = joined;
        sentenceEl.textContent = joined;
      }
      try {
        const res = await compileSpell(words.join(" "), currentIncoming);
        wheel.updateParryTelegraph(
          res.incoming,
          `${res.answer} (${res.opLen} ops · ${res.wireBytes} B · L=${res.lipschitz})`,
          res.urgent,
        );
        window.__wrelaLastSpell = res;
      } catch {
        // Leave last valid engine state intact if WASM is still loading.
      }
    },
  });

  // Hydrate canonical CCG tongue tree and inspect streamed `boot.wtape` directly from `engine.wasm`.
  getSpellTree()
    .then((tree) => {
      canonicalTree = tree;
      wheel.setTree(tree);
      window.__wrelaSpellTree = tree;
    })
    .catch(() => {});
  inspectBootWtape()
    .then((info) => {
      window.__wrelaBootWtape = info;
    })
    .catch(() => {});

  async function ensurePanelMounted(name) {
    if (name === "grimoire" && !grimoireCtrl && grimoireEl) {
      const { mountGrimoire } = await import("./grimoire.js");
      const baseTree = canonicalTree || (await getSpellTree().catch(() => wheel.getTree()));
      grimoireCtrl = mountGrimoire(grimoireEl, { wheel, baseTree, compileSpell });
    } else if (name === "replay" && !replayCtrl && replayEl) {
      const { mountReplay } = await import("./replay.js");
      replayCtrl = mountReplay(replayEl, {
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
    } else if (name === "shell" && !shellCtrl && shellEl) {
      const { mountShell } = await import("./shell.js");
      shellCtrl = mountShell(shellEl);
    }
  }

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
      const inactive = p !== activePanel;
      if (el) {
        el.hidden = inactive;
        el.inert = inactive;
      }
      const btn = document.querySelector(`.hud-btn[data-panel="${p}"]`);
      if (btn) btn.setAttribute("aria-pressed", String(!inactive));
    }
    ensurePanelMounted(activePanel).then(() => {
      focus.setScope(document.getElementById(`panel-${activePanel}`));
    });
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
    compileSpell: (utt, inc = currentIncoming) => compileSpell(utt, inc),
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
      if (replayActive && replayCtrl) {
        return replayCtrl.advanceTime(defaultTime);
      }
      return defaultTime;
    },
    isReplayActive: () => replayActive,
    onFrameTick({ fps, vramLiveMib, vramBudgetMib, wasmMib, epoch }) {
      if (!metricsEl) return;
      const next = `${Math.round(fps)} fps · VRAM ${Math.round(vramLiveMib)}/${vramBudgetMib} MiB · WASM ${Math.round(wasmMib)} MiB${epoch ? ` · E${epoch}` : ""}`;
      if (next !== lastMetricsText) {
        lastMetricsText = next;
        metricsEl.textContent = next;
      }
    },
    handleHostService(service, body) {
      if (service === "ui/panel") {
        setPanel(new TextDecoder().decode(body));
        return "ok";
      }
      if (service === "ui/telegraph") {
        try {
          const msg = JSON.parse(new TextDecoder().decode(body));
          if (msg.incoming) currentIncoming = msg.incoming;
          wheel.updateParryTelegraph(msg.incoming, msg.answer, Boolean(msg.urgent));
        } catch {}
        return "ok";
      }
      if (service === "auth/status") {
        return shellCtrl ? shellCtrl.handleService(service, body) : "unauthenticated";
      }
      if (service === "verify/status") {
        return shellCtrl ? shellCtrl.handleService(service, body) : "unverified";
      }
      if (service === "spell/compile") {
        const utt = new TextDecoder().decode(body);
        return compileSpell(utt, currentIncoming).then((r) => JSON.stringify(r));
      }
      if (service === "replay/state") {
        return ensurePanelMounted("replay").then(() => JSON.stringify(replayCtrl?.state || {}));
      }
      if (shellCtrl) return shellCtrl.handleService(service, body);
      return ensurePanelMounted("shell").then(() => (shellCtrl ? shellCtrl.handleService(service, body) : "ok"));
    },
  };
}
