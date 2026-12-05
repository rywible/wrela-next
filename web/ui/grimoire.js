// Interactive Grimoire Workbench (`web/ui/grimoire.js`):
// Connects directly to live WASM `game/spell/` & `game/arena_proto/` state via `onCommand`:
//   - Sentence Composer: legal CCG continuations + `[Blank: Fuel]`/`[Blank: Matter]` + live Cat/Flux/Coh gauges + Test Cast
//   - Root x Affix Forge: combine any of the 24 starter roots with up to 2 universal affixes (`un-`, `-en`, `-ir`, `-al`, `-os`)
//     and read real physical `FailureCue` diagnostics from WASM
//   - Page Save & Build Bind: save custom spells to Pages V–VIII, bind to Q/E/R/RMB, JSON preset export/import,
//     Fluent / Seeded Mystery Mode (`M`), AI rival profile selector, and "Spar With This Build (Tab)".

import { DEFAULT_TONGUE_TREE } from "./wheel.js";
import { escapeHtml } from "./escape.js";

const STARTER_ROOTS = [
  { id: 0, name: "lightning", cat: "Spell / Form" },
  { id: 1, name: "fire", cat: "Spell / Form" },
  { id: 2, name: "wind", cat: "Spell / Form" },
  { id: 3, name: "force", cat: "Spell / Form" },
  { id: 4, name: "sand", cat: "Matter" },
  { id: 5, name: "water", cat: "Matter" },
  { id: 6, name: "glass", cat: "Matter" },
  { id: 7, name: "ice", cat: "Matter" },
  { id: 8, name: "stone", cat: "Matter" },
  { id: 9, name: "bolt", cat: "Form" },
  { id: 10, name: "fan", cat: "Form" },
  { id: 11, name: "wall", cat: "Form" },
  { id: 12, name: "ring", cat: "Form" },
  { id: 13, name: "stream", cat: "Form" },
  { id: 14, name: "through", cat: "(Spell\\Spell)/Matter" },
  { id: 15, name: "into", cat: "(Spell\\Spell)/Fuel" },
  { id: 16, name: "against", cat: "(Spell\\Spell)/Matter" },
  { id: 17, name: "back", cat: "(Spell\\Spell)/Cadence" },
  { id: 18, name: "from", cat: "Source/Fuel" },
  { id: 19, name: "hold", cat: "Spell\\Spell" },
  { id: 20, name: "wide", cat: "Form/Form" },
  { id: 21, name: "split", cat: "Spell\\Spell" },
  { id: 22, name: "that", cat: "Fuel" },
  { id: 23, name: "below", cat: "Fuel" },
  { id: 24, name: "brazier", cat: "Fuel" },
  { id: 25, name: "floor", cat: "Fuel" },
  { id: 26, name: "behind", cat: "Spell\\Spell" },
  { id: 250, name: "[Blank: Fuel]", cat: "Blank Fuel" },
  { id: 251, name: "[Blank: Matter]", cat: "Blank Matter" },
];

const FORMS = [
  { id: 9, name: "bolt" },
  { id: 10, name: "fan" },
  { id: 11, name: "wall" },
  { id: 12, name: "ring" },
  { id: 13, name: "stream" },
];

const AFFIXES = [
  { bit: 1, label: "un- (Invert)" },
  { bit: 2, label: "-en (Sustain)" },
  { bit: 4, label: "-ir (Channel)" },
  { bit: 8, label: "-al (Release)" },
  { bit: 16, label: "-os (Echo)" },
];

const DEFAULT_PAGES = [
  { title: "Page I — The Fulgurite Snare", cat: "Spell / Fuel", sentence: "[Blank: Fuel] · from · split · ring · hold · behind", flux: 52, coh: 64, ms: 1950, blank: 1 },
  { title: "Page II — The Quench Trap", cat: "Spell \\ Spell", sentence: "into · floor · split · through · water · un-fire", flux: 34, coh: 58, ms: 1600, blank: 0 },
  { title: "Page III — The Slump Ambush", cat: "Spell", sentence: "sand · wall · hold · lightning · through · wall · wall-al", flux: 78, coh: 82, ms: 1950, blank: 0 },
  { title: "Page IV — The Borrowed Sun", cat: "Spell", sentence: "from · brazier · fire-en · narrow · hold · bolt-os", flux: 62, coh: 80, ms: 1950, blank: 0 },
  { title: "Page V — Custom Slot", cat: "Spell", sentence: "un-fire · stream", flux: 42, coh: 48, ms: 1360, blank: 0 },
  { title: "Page VI — Custom Slot", cat: "Spell / Fuel", sentence: "[Blank: Fuel] · from · ring · hold", flux: 46, coh: 56, ms: 1710, blank: 1 },
  { title: "Page VII — Custom Slot", cat: "Spell", sentence: "fire · bolt", flux: 44, coh: 36, ms: 1360, blank: 0 },
  { title: "Page VIII — Custom Slot", cat: "Spell", sentence: "lightning · bolt", flux: 52, coh: 36, ms: 1360, blank: 0 },
];

function rootName(id) {
  return STARTER_ROOTS.find((r) => r.id === id)?.name || `#${id}`;
}

function formatTokenLabel(tok) {
  if (tok.root === 20 && tok.affixes === 1) return "narrow";
  if (tok.root === 250) return "[Blank: Fuel]";
  if (tok.root === 251) return "[Blank: Matter]";
  let s = (tok.affixes & 1) ? "un-" : "";
  s += rootName(tok.root);
  if (tok.affixes & 2) s += "-en";
  if (tok.affixes & 4) s += "-ir";
  if (tok.affixes & 8) s += "-al";
  if (tok.affixes & 16) s += "-os";
  return s;
}

export function isValidTongueTree(tree) {
  if (!tree || typeof tree !== "object" || !Array.isArray(tree.root) || tree.root.length !== 8) return false;
  return tree.root.every(
    (b) => b && typeof b === "object" && typeof b.word === "string" && Array.isArray(b.next) && b.next.length === 8,
  );
}

export function mountGrimoire(rootEl, { wheel, onCommand, onSparMode }) {
  const storageKey = "wrela-grimoire-proto-v2";
  const state = {
    activePage: 0,
    saveSlot: 4,
    pages: structuredClone(DEFAULT_PAGES),
    tree: structuredClone(DEFAULT_TONGUE_TREE),
    composerTrigger: 0, // 0=Strike, 1=Answer
    composerTokens: [
      { root: 1, affixes: 1 }, // un-fire
      { root: 13, affixes: 0 }, // stream
    ],
    forgeRoot: 1, // fire
    forgeAffixMask: 1, // un-
    forgeForm: 13, // stream
    forgeTargetMatter: 2, // puddle water
    aiProfile: 1,
    fluent: true,
    lastCue: "Assemble a sentence or Root × Affix pair and click Test Cast in Arena.",
  };

  try {
    const saved = JSON.parse(localStorage.getItem(storageKey) || "null");
    if (saved && isValidTongueTree(saved.tree)) state.tree = saved.tree;
  } catch {}

  function encodeTokenList(tokens) {
    return tokens.map((t) => `${t.root},${t.affixes}`).join(";");
  }

  function render() {
    const page = state.pages[state.activePage] || DEFAULT_PAGES[0];
    const compText = state.composerTokens.map(formatTokenLabel).join(" · ") || "(empty)";
    const forgeWord = formatTokenLabel({ root: state.forgeRoot, affixes: state.forgeAffixMask });

    rootEl.innerHTML = `
      <div class="panel-header">
        <h2>Grimoire &amp; Spellcraft Workbench</h2>
        <div class="tabs">
          <button class="btn" id="wb-fluent">Language: ${state.fluent ? "Fluent [M]" : "Seeded Mystery [M]"}</button>
          <button class="btn" id="wb-emitter">Practice Emitter [F]</button>
          <button class="btn" id="wb-pillar">Conjure Sand Pillar</button>
          <button class="btn btn-primary" id="wb-spar">Spar With This Build [Tab]</button>
        </div>
      </div>

      <div class="workbench-grid">
        <div class="card">
          <h3>8-Page Grimoire (I–IV Premade · V–VIII Custom)</h3>
          <div class="list-col" id="grim-pages">
            ${state.pages
              .map(
                (p, i) =>
                  `<button class="btn ${i === state.activePage ? "btn-primary" : ""}" data-page="${i}">` +
                  `${escapeHtml(p.title)} <span style="opacity:.7">[${escapeHtml(p.cat)}]</span></button>`,
              )
              .join("")}
          </div>
          <div class="status-note"><strong>Sentence:</strong> ${escapeHtml(page.sentence)}</div>
          <div class="status-note">Flux ${page.flux ?? 50} W · Coherence ${page.coh ?? 50} J · Telegraph ${page.ms ?? 1600} ms</div>
          <div class="tabs" style="margin-top:6px">
            <button class="btn" data-bind="0">Bind Q</button>
            <button class="btn" data-bind="1">Bind E</button>
            <button class="btn" data-bind="2">Bind R</button>
            <button class="btn" data-bind="3">Bind RMB</button>
          </div>
          <label class="status-note" style="margin-top:8px">Rival AI Profile
            <select id="wb-ai">
              <option value="0" ${state.aiProfile === 0 ? "selected" : ""}>Calm Partner (Steady Serves)</option>
              <option value="1" ${state.aiProfile === 1 ? "selected" : ""}>Rhythm Sparrer (Volleys + Fuel)</option>
              <option value="2" ${state.aiProfile === 2 ? "selected" : ""}>Trickster Duelist (Hold Feints + Pages)</option>
            </select>
          </label>
        </div>

        <div class="card">
          <h3>Live Sentence Composer</h3>
          <div class="tabs">
            <button class="btn ${state.composerTrigger === 0 ? "btn-primary" : ""}" id="comp-strike">Strike (Spell)</button>
            <button class="btn ${state.composerTrigger === 1 ? "btn-primary" : ""}" id="comp-answer">Answer (Spell \\ Spell)</button>
            <button class="btn" id="comp-blank-fuel">+ [Blank: Fuel]</button>
            <button class="btn" id="comp-clear">Clear</button>
          </div>
          <div class="status-note" style="margin:8px 0;font-size:.95rem;color:#f0b95b">${escapeHtml(compText)}</div>
          <div class="tabs" style="flex-wrap:wrap;gap:4px">
            ${STARTER_ROOTS.slice(0, 27)
              .map((r) => `<button class="btn" style="padding:4px 7px;font-size:.72rem" data-add-root="${r.id}">${escapeHtml(r.name)}</button>`)
              .join("")}
          </div>
          <div class="tabs" style="margin-top:8px">
            <button class="btn btn-primary" id="comp-cast">Test Cast in Arena</button>
            <select id="comp-save-slot">
              <option value="4" ${state.saveSlot === 4 ? "selected" : ""}>Page V</option>
              <option value="5" ${state.saveSlot === 5 ? "selected" : ""}>Page VI</option>
              <option value="6" ${state.saveSlot === 6 ? "selected" : ""}>Page VII</option>
              <option value="7" ${state.saveSlot === 7 ? "selected" : ""}>Page VIII</option>
            </select>
            <button class="btn" id="comp-save">Save Page</button>
          </div>
        </div>

        <div class="card">
          <h3>Root × Affix Forge (Up to 2 Affixes)</h3>
          <label class="status-note">Root
            <select id="forge-root">
              ${STARTER_ROOTS.slice(0, 24)
                .map((r) => `<option value="${r.id}" ${r.id === state.forgeRoot ? "selected" : ""}>${escapeHtml(r.name)} (${escapeHtml(r.cat)})</option>`)
                .join("")}
            </select>
          </label>
          <div class="tabs" style="flex-wrap:wrap;gap:4px;margin:6px 0">
            ${AFFIXES.map(
              (a) =>
                `<button class="btn ${(state.forgeAffixMask & a.bit) ? "btn-primary" : ""}" data-affix="${a.bit}">${escapeHtml(a.label)}</button>`,
            ).join("")}
          </div>
          <label class="status-note">Form
            <select id="forge-form">
              ${FORMS.map((f) => `<option value="${f.id}" ${f.id === state.forgeForm ? "selected" : ""}>${escapeHtml(f.name)}</option>`).join("")}
            </select>
          </label>
          <label class="status-note">Target Medium
            <select id="forge-target">
              <option value="0" ${state.forgeTargetMatter === 0 ? "selected" : ""}>Open Air / Target</option>
              <option value="1" ${state.forgeTargetMatter === 1 ? "selected" : ""}>Sand Pillar</option>
              <option value="2" ${state.forgeTargetMatter === 2 ? "selected" : ""}>Courtyard Puddle (Water)</option>
            </select>
          </label>
          <button class="btn btn-primary" id="forge-cast">Forge &amp; Cast: ${escapeHtml(forgeWord)} · ${escapeHtml(rootName(state.forgeForm))}</button>
          <div class="status-note" id="forge-cue" style="margin-top:8px;color:#67d8e8">${escapeHtml(state.lastCue)}</div>
          <div class="tabs" style="margin-top:8px">
            <button class="btn" id="grim-export">Export JSON</button>
            <button class="btn" id="grim-import">Import JSON</button>
          </div>
          <textarea id="preset-box" rows="3" placeholder="Tongue-tree / build JSON preset…"></textarea>
        </div>
      </div>
    `;

    rootEl.querySelectorAll("[data-page]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.activePage = Number(btn.dataset.page);
        render();
      });
    });
    rootEl.querySelectorAll("[data-bind]").forEach((btn) => {
      btn.addEventListener("click", () => {
        onCommand?.(`BIND:${Number(btn.dataset.bind)}:${state.activePage}`);
      });
    });
    rootEl.querySelector("#wb-ai")?.addEventListener("change", (e) => {
      state.aiProfile = Number(e.target.value);
      onCommand?.(`AI:${state.aiProfile}`);
    });
    rootEl.querySelector("#wb-fluent")?.addEventListener("click", () => {
      state.fluent = !state.fluent;
      onCommand?.("FLUENT");
      render();
    });
    rootEl.querySelector("#wb-emitter")?.addEventListener("click", () => onCommand?.("EMITTER"));
    rootEl.querySelector("#wb-pillar")?.addEventListener("click", () => onCommand?.("PILLAR"));
    rootEl.querySelector("#wb-spar")?.addEventListener("click", () => {
      onCommand?.("MODE:0");
      onSparMode?.();
    });

    // Sentence Composer
    rootEl.querySelector("#comp-strike")?.addEventListener("click", () => { state.composerTrigger = 0; render(); });
    rootEl.querySelector("#comp-answer")?.addEventListener("click", () => { state.composerTrigger = 1; render(); });
    rootEl.querySelector("#comp-blank-fuel")?.addEventListener("click", () => {
      if (state.composerTokens.length < 8) state.composerTokens.push({ root: 250, affixes: 0 });
      render();
    });
    rootEl.querySelector("#comp-clear")?.addEventListener("click", () => { state.composerTokens = []; render(); });
    rootEl.querySelectorAll("[data-add-root]").forEach((btn) => {
      btn.addEventListener("click", () => {
        if (state.composerTokens.length < 8) {
          state.composerTokens.push({ root: Number(btn.dataset.addRoot), affixes: 0 });
          render();
        }
      });
    });
    rootEl.querySelector("#comp-save-slot")?.addEventListener("change", (e) => { state.saveSlot = Number(e.target.value); });
    rootEl.querySelector("#comp-cast")?.addEventListener("click", () => {
      if (state.composerTokens.length === 0) return;
      onCommand?.(`CAST:${state.composerTrigger}:${state.composerTokens.length}:${encodeTokenList(state.composerTokens)}`);
    });
    rootEl.querySelector("#comp-save")?.addEventListener("click", () => {
      if (state.composerTokens.length === 0) return;
      onCommand?.(`SAVE:${state.saveSlot}:${state.composerTrigger}:${state.composerTokens.length}:${encodeTokenList(state.composerTokens)}`);
    });

    // Root x Affix Forge
    rootEl.querySelector("#forge-root")?.addEventListener("change", (e) => { state.forgeRoot = Number(e.target.value); render(); });
    rootEl.querySelector("#forge-form")?.addEventListener("change", (e) => { state.forgeForm = Number(e.target.value); render(); });
    rootEl.querySelector("#forge-target")?.addEventListener("change", (e) => { state.forgeTargetMatter = Number(e.target.value); });
    rootEl.querySelectorAll("[data-affix]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const bit = Number(btn.dataset.affix);
        const next = state.forgeAffixMask ^ bit;
        // Enforce max 2 active affixes per word (`docs/spell-language.md` §3).
        let cnt = 0;
        for (let b = 0; b < 5; b++) if ((next >> b) & 1) cnt++;
        if (cnt <= 2) {
          state.forgeAffixMask = next;
          render();
        }
      });
    });
    rootEl.querySelector("#forge-cast")?.addEventListener("click", () => {
      onCommand?.(`FORGE:${state.forgeRoot}:${state.forgeAffixMask}:${state.forgeForm}:1:${state.forgeTargetMatter}`);
    });

    // Preset JSON export/import
    rootEl.querySelector("#grim-export")?.addEventListener("click", () => {
      const box = rootEl.querySelector("#preset-box");
      const json = JSON.stringify({ tree: state.tree, pages: state.pages }, null, 2);
      if (box) box.value = json;
      navigator.clipboard?.writeText?.(json).catch(() => {});
    });
    rootEl.querySelector("#grim-import")?.addEventListener("click", () => {
      const box = rootEl.querySelector("#preset-box");
      if (!box || !box.value.trim()) return;
      try {
        const parsed = JSON.parse(box.value);
        if (isValidTongueTree(parsed.tree || parsed)) {
          state.tree = structuredClone(parsed.tree || parsed);
          wheel.setTree(state.tree);
          localStorage.setItem(storageKey, JSON.stringify({ tree: state.tree }));
          state.lastCue = "Imported valid tongue-tree build preset.";
          render();
        }
      } catch {
        state.lastCue = "Invalid preset JSON.";
        render();
      }
    });
  }

  render();
  return {
    render,
    onWasmSnapshot(snap) {
      if (!snap) return;
      let dirty = false;
      if (typeof snap.fluent === "boolean" && snap.fluent !== state.fluent) {
        state.fluent = snap.fluent;
        dirty = true;
      }
      if (typeof snap.aiProfile === "number" && snap.aiProfile !== state.aiProfile) {
        state.aiProfile = snap.aiProfile;
        dirty = true;
      }
      if (Array.isArray(snap.pages) && snap.pages.length === 8) {
        state.pages = snap.pages;
      }
      if (typeof snap.cue === "string" && snap.cue !== state.lastCue) {
        state.lastCue = snap.cue;
        const el = rootEl.querySelector("#forge-cue");
        if (el) el.textContent = state.lastCue;
      }
      if (dirty && !rootEl.hidden) render();
    },
  };
}
