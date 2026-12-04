// 8-page Grimoire manager, branching 8-way tongue-tree editor with preset import/export,
// organic root+ending guessing desk (at rest), and private margin notes.

import { DEFAULT_TONGUE_TREE } from "./wheel.js";

const ROOTS = ["burn", "bind", "split", "raise", "turn", "cool", "still", "through"];
const ENDINGS = ["-ing", "-ed", "-un", "-wide", "-tight", "-again", "-ward", "-glass"];

const DEFAULT_PAGES = Array.from({ length: 8 }, (_, i) => ({
  title:
    i === 0 ? "Page I — Sand & Lightning"
    : i === 1 ? "Page II — Stone & Weight"
    : i === 2 ? "Page III — Air & Silence"
    : i === 3 ? "Page IV — Glass Resonance"
    : `Page ${i + 1} — Blank Leaf`,
  sentence:
    i === 0 ? "through · sand (parry against burn · air · strike)"
    : i === 1 ? "bind · stone · wide"
    : i === 2 ? "still · air · close"
    : i === 3 ? "cool · glass · fast"
    : "",
  notes:
    i === 0
      ? "At contact, the lightning fuses 1.03 mm of sand into a glowing branch of glass that hangs, cools, and shatters."
      : "",
}));

export function mountGrimoire(rootEl, { wheel }) {
  const storageKey = "wrela-grimoire-v1";
  let state;
  try {
    state = JSON.parse(localStorage.getItem(storageKey) || "null");
  } catch {
    state = null;
  }
  if (!state) {
    state = {
      activePage: 0,
      pages: structuredClone(DEFAULT_PAGES),
      tree: wheel.getTree() || structuredClone(DEFAULT_TONGUE_TREE),
      selectedBranch: 0,
      guessRoot: ROOTS[0],
      guessEnding: ENDINGS[0],
      guessResult: "Assemble a root and ending at rest to test its physical meaning.",
    };
  }

  function save() {
    try {
      localStorage.setItem(storageKey, JSON.stringify(state));
    } catch {
      // Ignore quota errors in private mode.
    }
    wheel.setTree(state.tree);
  }

  function render() {
    const page = state.pages[state.activePage];
    const branch = state.tree.root[state.selectedBranch];
    rootEl.innerHTML = `
      <div class="panel-header">
        <h2>Grimoire &amp; Tongue-Tree Workbench</h2>
        <div class="tabs">
          <button class="btn" id="grim-export">Export Preset JSON</button>
          <button class="btn" id="grim-import">Import Preset JSON</button>
          <button class="btn" id="grim-reset">Reset Default</button>
        </div>
      </div>
      <div class="workbench-grid">
        <div class="card">
          <h3>8-Page Grimoire</h3>
          <div class="list-col" id="grim-pages">
            ${state.pages
              .map(
                (p, i) =>
                  `<button class="btn ${i === state.activePage ? "btn-primary" : ""}" data-page="${i}">${p.title}</button>`,
              )
              .join("")}
          </div>
          <label class="status-note">Page Sentence
            <input type="text" id="grim-sentence" value="${page.sentence.replace(/"/g, "&quot;")}" />
          </label>
          <label class="status-note">Private Margin Notes
            <textarea id="grim-notes" rows="5">${page.notes}</textarea>
          </label>
        </div>

        <div class="card">
          <h3>Branching 8-Way Tongue Tree</h3>
          <div class="tabs" id="tree-roots">
            ${state.tree.root
              .map(
                (r, i) =>
                  `<button class="btn ${i === state.selectedBranch ? "btn-primary" : ""}" data-branch="${i}">${i + 1}. ${r.word} (${r.role})</button>`,
              )
              .join("")}
          </div>
          <label class="status-note">Root Word
            <input type="text" id="branch-word" value="${branch.word}" />
          </label>
          <div class="status-note">Follow-on Ring (8 compass branches from "${branch.word}"):</div>
          <div class="list-col">
            ${branch.next
              .map(
                (w, j) =>
                  `<input type="text" data-next="${j}" value="${w}" aria-label="Branch ${j + 1}" />`,
              )
              .join("")}
          </div>
        </div>

        <div class="card">
          <h3>Organic Guessing Desk (At Rest)</h3>
          <div class="status-note">Combine a known root with an ending without a prior unlock.</div>
          <label class="status-note">Root
            <select id="guess-root">
              ${ROOTS.map((r) => `<option value="${r}" ${r === state.guessRoot ? "selected" : ""}>${r}</option>`).join("")}
            </select>
          </label>
          <label class="status-note">Ending
            <select id="guess-ending">
              ${ENDINGS.map((e) => `<option value="${e}" ${e === state.guessEnding ? "selected" : ""}>${e}</option>`).join("")}
            </select>
          </label>
          <button class="btn btn-primary" id="guess-test">Test Spoken Guess</button>
          <div class="status-note" id="guess-out">${state.guessResult}</div>
          <textarea id="preset-box" rows="5" placeholder="Paste tongue-tree JSON preset here…"></textarea>
        </div>
      </div>
    `;

    rootEl.querySelectorAll("[data-page]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.activePage = Number(btn.dataset.page);
        render();
      });
    });
    rootEl.querySelectorAll("[data-branch]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.selectedBranch = Number(btn.dataset.branch);
        render();
      });
    });
    rootEl.querySelector("#grim-sentence")?.addEventListener("input", (e) => {
      state.pages[state.activePage].sentence = e.target.value;
      save();
    });
    rootEl.querySelector("#grim-notes")?.addEventListener("input", (e) => {
      state.pages[state.activePage].notes = e.target.value;
      save();
    });
    rootEl.querySelector("#branch-word")?.addEventListener("input", (e) => {
      state.tree.root[state.selectedBranch].word = e.target.value.trim() || "·";
      save();
    });
    rootEl.querySelectorAll("[data-next]").forEach((inp) => {
      inp.addEventListener("input", (e) => {
        const j = Number(inp.dataset.next);
        state.tree.root[state.selectedBranch].next[j] = e.target.value.trim() || "·";
        save();
      });
    });
    rootEl.querySelector("#guess-root")?.addEventListener("change", (e) => {
      state.guessRoot = e.target.value;
    });
    rootEl.querySelector("#guess-ending")?.addEventListener("change", (e) => {
      state.guessEnding = e.target.value;
    });
    rootEl.querySelector("#guess-test")?.addEventListener("click", () => {
      const form = `${state.guessRoot}${state.guessEnding.replace("-", "")}`;
      const resonates = (state.guessRoot === "burn" && state.guessEnding === "-again")
        || (state.guessRoot === "through" && state.guessEnding === "-glass")
        || (state.guessRoot === "cool" && state.guessEnding === "-glass");
      state.guessResult = resonates
        ? `Resonant form "${form}": coherent field response — recorded in your margin notes.`
        : `Partial form "${form}": sand warmed without fusing; timing modifier missing at contact.`;
      const out = rootEl.querySelector("#guess-out");
      if (out) out.textContent = state.guessResult;
      save();
    });
    rootEl.querySelector("#grim-export")?.addEventListener("click", () => {
      const box = rootEl.querySelector("#preset-box");
      const json = JSON.stringify(state.tree, null, 2);
      if (box) box.value = json;
      navigator.clipboard?.writeText?.(json).catch(() => {});
    });
    rootEl.querySelector("#grim-import")?.addEventListener("click", () => {
      const box = rootEl.querySelector("#preset-box");
      if (!box || !box.value.trim()) return;
      try {
        const parsed = JSON.parse(box.value);
        if (Array.isArray(parsed?.root) && parsed.root.length === 8) {
          state.tree = parsed;
          save();
          render();
        }
      } catch {
        // Keep current tree on malformed JSON.
      }
    });
    rootEl.querySelector("#grim-reset")?.addEventListener("click", () => {
      state.tree = structuredClone(DEFAULT_TONGUE_TREE);
      save();
      render();
    });
  }

  render();
  return { render };
}
