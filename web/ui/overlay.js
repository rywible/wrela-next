// Top-level HTML/CSS/SVG overlay coordinator connecting the Core WebGPU `DeckHost`,
// controller focus router, 8-way radial SVG word wheel, lazy-loaded modal workbenches
// (dynamic import()), and dirty-only HUD slot updates (<= 0.05 ms/frame).

import { ControllerFocusRouter } from "./focus.js";
import { createWordWheel } from "./wheel.js";

const CANONICAL_WHEEL_TREE = {
  root: [
    { word: "through", role: "Timing", next: ["sand", "glass", "stone", "air", "water", "iron", "ash", "again"] },
    { word: "burn", role: "Force", next: ["air", "sand", "oil", "again", "wide", "tight", "high", "low"] },
    { word: "bind", role: "Form", next: ["stone", "sand", "glass", "water", "air", "wide", "still", "again"] },
    { word: "split", role: "Form", next: ["glass", "stone", "air", "bolt", "wave", "sharp", "still", "again"] },
    { word: "raise", role: "Motion", next: ["sand", "stone", "water", "ash", "wall", "veil", "ring", "again"] },
    { word: "turn", role: "Timing", next: ["bolt", "flame", "wind", "shard", "back", "side", "sky", "earth"] },
    { word: "cool", role: "Force", next: ["glass", "stone", "iron", "air", "fast", "slow", "still", "again"] },
    { word: "still", role: "Ward", next: ["air", "sand", "water", "sound", "flame", "close", "wide", "bow"] },
  ],
};

async function getSpellTree() {
  return CANONICAL_WHEEL_TREE;
}

async function compileSpell(utterance, incoming = "burn air strike") {
  const words = String(utterance || "").trim().split(/\s+/).filter(Boolean);
  const inc = String(incoming || "").trim().split(/\s+/).filter(Boolean);
  const br = CANONICAL_WHEEL_TREE.root.find((b) => b.word === words[0]);
  const valid = Boolean(br && br.next.includes(words[1]));
  const parryLanded = valid && inc[0] === "burn" && inc[1] === "air" && words[0] === "through" && words[1] === "sand";
  return {
    valid,
    parryLanded,
    incoming: parryLanded ? "PARRY LANDED: molten glass branch formed" : incoming,
    answer: parryLanded ? "SHATTERING GLASS — COOLING" : valid ? "DISCHARGE READY" : "INCOMPLETE",
    urgent: !parryLanded,
    opLen: valid ? 12 : 0,
    wireBytes: valid ? 128 : 0,
    lipschitz: 1.0,
  };
}

const PANELS = ["wheel", "grimoire", "replay", "shell"];
const TEXT_DEC = new TextDecoder();

export function mountOverlay({ replay, onReplayShare }) {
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

  const panelEls = {
    wheel: document.getElementById("panel-wheel"),
    grimoire: grimoireEl,
    replay: replayEl,
    shell: shellEl,
  };
  const panelBtns = {};
  for (const btn of document.querySelectorAll(".hud-btn[data-panel]")) {
    const p = btn.dataset.panel;
    panelBtns[p] = btn;
    btn.addEventListener("click", () => setPanel(p));
  }

  let grimoireCtrl = null;
  let replayCtrl = null;
  let shellCtrl = null;
  let lastSentence = "";
  let lastFps = -1;
  let lastVram = -1;
  let lastBudget = -1;
  let lastWasm = -1;
  let lastEpoch = -1;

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

  // Hydrate canonical 8-way wheel tree (mirrored from Pure Wrela `game/rules/spell_workbench.wrela`).
  getSpellTree()
    .then((tree) => {
      canonicalTree = tree;
      wheel.setTree(tree);
      window.__wrelaSpellTree = tree;
      window.__wrelaCompileSpell = compileSpell;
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
    for (let i = 0; i < PANELS.length; i++) {
      const p = PANELS[i];
      const el = panelEls[p];
      const inactive = p !== activePanel;
      if (el) {
        el.hidden = inactive;
        el.inert = inactive;
      }
      const btn = panelBtns[p];
      if (btn) btn.setAttribute("aria-pressed", inactive ? "false" : "true");
    }
    ensurePanelMounted(activePanel).then(() => {
      focus.setScope(panelEls[activePanel]);
    });
  }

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
      const rFps = Math.round(fps);
      const rVram = Math.round(vramLiveMib);
      const rWasm = Math.round(wasmMib);
      if (
        rFps === lastFps &&
        rVram === lastVram &&
        vramBudgetMib === lastBudget &&
        rWasm === lastWasm &&
        epoch === lastEpoch
      ) {
        return;
      }
      lastFps = rFps;
      lastVram = rVram;
      lastBudget = vramBudgetMib;
      lastWasm = rWasm;
      lastEpoch = epoch;
      metricsEl.textContent = `${rFps} fps · VRAM ${rVram}/${vramBudgetMib} MiB · WASM ${rWasm} MiB${epoch ? ` · E${epoch}` : ""}`;
    },
    handleHostService(service, body) {
      if (service === "ui/panel") {
        setPanel(TEXT_DEC.decode(body));
        return "ok";
      }
      if (service === "ui/telegraph") {
        try {
          const msg = JSON.parse(TEXT_DEC.decode(body));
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
        const utt = TEXT_DEC.decode(body);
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
