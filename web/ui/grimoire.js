// 8-page Grimoire manager, branching 8-way tongue-tree editor with preset import/export,
// organic root+ending guessing desk (at rest), and private margin notes.

import { DEFAULT_TONGUE_TREE } from "./wheel.js";
import { escapeHtml } from "./escape.js";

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

export function isValidTongueTree(tree) {
  if (!tree || typeof tree !== "object" || !Array.isArray(tree.root) || tree.root.length !== 8) {
    return false;
  }
  return tree.root.every(
    (b) =>
      b &&
      typeof b === "object" &&
      typeof b.word === "string" &&
      typeof b.role === "string" &&
      Array.isArray(b.next) &&
      b.next.length === 8 &&
      b.next.every((w) => typeof w === "string"),
  );
}

function normalizeState(raw, fallbackTree) {
  const defaultTree = isValidTongueTree(fallbackTree)
    ? structuredClone(fallbackTree)
    : structuredClone(DEFAULT_TONGUE_TREE);
  const pages = Array.from({ length: 8 }, (_, i) => {
    const p = Array.isArray(raw?.pages) ? raw.pages[i] : null;
    const def = DEFAULT_PAGES[i];
    return {
      title: typeof p?.title === "string" && p.title.length > 0 ? p.title : def.title,
      sentence: typeof p?.sentence === "string" ? p.sentence : def.sentence,
      notes: typeof p?.notes === "string" ? p.notes : def.notes,
    };
  });
  const activePage = Number.isInteger(raw?.activePage) && raw.activePage >= 0 && raw.activePage < 8
    ? raw.activePage
    : 0;
  const selectedBranch =
    Number.isInteger(raw?.selectedBranch) && raw.selectedBranch >= 0 && raw.selectedBranch < 8
      ? raw.selectedBranch
      : 0;
  const tree = isValidTongueTree(raw?.tree) ? structuredClone(raw.tree) : defaultTree;
  const guessRoot = ROOTS.includes(raw?.guessRoot) ? raw.guessRoot : ROOTS[0];
  const guessEnding = ENDINGS.includes(raw?.guessEnding) ? raw.guessEnding : ENDINGS[0];
  const guessResult =
    typeof raw?.guessResult === "string" && raw.guessResult.length > 0
      ? raw.guessResult
      : "Assemble a root and ending at rest to test its physical meaning.";
  return { activePage, pages, tree, selectedBranch, guessRoot, guessEnding, guessResult };
}

export function mountGrimoire(rootEl, { wheel }) {
  const storageKey = "wrela-grimoire-v1";
  let parsed = null;
  try {
    parsed = JSON.parse(localStorage.getItem(storageKey) || "null");
  } catch {
    parsed = null;
  }
  const state = normalizeState(parsed, wheel.getTree());
  wheel.setTree(state.tree);

  function save() {
    if (!isValidTongueTree(state.tree)) return;
    try {
      localStorage.setItem(storageKey, JSON.stringify(state));
    } catch {
      // Ignore quota errors in private mode.
    }
    wheel.setTree(state.tree);
  }

  function render() {
    const page = state.pages[state.activePage] || DEFAULT_PAGES[0];
    const branch = state.tree.root[state.selectedBranch] || DEFAULT_TONGUE_TREE.root[0];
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
                  `<button class="btn ${i === state.activePage ? "btn-primary" : ""}" data-page="${i}">${escapeHtml(p.title)}</button>`,
              )
              .join("")}
          </div>
          <label class="status-note">Page Sentence
            <input type="text" id="grim-sentence" value="${escapeHtml(page.sentence)}" />
          </label>
          <label class="status-note">Private Margin Notes
            <textarea id="grim-notes" rows="5">${escapeHtml(page.notes)}</textarea>
          </label>
        </div>

        <div class="card">
          <h3>Branching 8-Way Tongue Tree</h3>
          <div class="tabs" id="tree-roots">
            ${state.tree.root
              .map(
                (r, i) =>
                  `<button class="btn ${i === state.selectedBranch ? "btn-primary" : ""}" data-branch="${i}">${i + 1}. ${escapeHtml(r.word)} (${escapeHtml(r.role)})</button>`,
              )
              .join("")}
          </div>
          <label class="status-note">Root Word
            <input type="text" id="branch-word" value="${escapeHtml(branch.word)}" />
          </label>
          <div class="status-note">Follow-on Ring (8 compass branches from "${escapeHtml(branch.word)}"):</div>
          <div class="list-col">
            ${branch.next
              .map(
                (w, j) =>
                  `<input type="text" data-next="${j}" value="${escapeHtml(w)}" aria-label="Branch ${j + 1}" />`,
              )
              .join("")}
          </div>
        </div>

        <div class="card">
          <h3>Organic Guessing Desk (At Rest)</h3>
          <div class="status-note">Combine a known root with an ending without a prior unlock.</div>
          <label class="status-note">Root
            <select id="guess-root">
              ${ROOTS.map((r) => `<option value="${escapeHtml(r)}" ${r === state.guessRoot ? "selected" : ""}>${escapeHtml(r)}</option>`).join("")}
            </select>
          </label>
          <label class="status-note">Ending
            <select id="guess-ending">
              ${ENDINGS.map((e) => `<option value="${escapeHtml(e)}" ${e === state.guessEnding ? "selected" : ""}>${escapeHtml(e)}</option>`).join("")}
            </select>
          </label>
          <button class="btn btn-primary" id="guess-test">Test Spoken Guess</button>
          <div class="status-note" id="guess-out">${escapeHtml(state.guessResult)}</div>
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
        const candidate = JSON.parse(box.value);
        if (isValidTongueTree(candidate)) {
          state.tree = structuredClone(candidate);
          state.guessResult = "Imported valid 8-way tongue-tree preset.";
          save();
          render();
        } else {
          state.guessResult = "Invalid preset schema: expected 8 root branches each with word, role, and 8 next strings.";
          const out = rootEl.querySelector("#guess-out");
          if (out) out.textContent = state.guessResult;
        }
      } catch {
        state.guessResult = "Invalid preset JSON: kept current tongue tree.";
        const out = rootEl.querySelector("#guess-out");
        if (out) out.textContent = state.guessResult;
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
