// 8-way radial SVG word wheel & parry telegraph indicator.
// Hydrated strictly from `engine.wasm` (`wrela_spell_tree_json`); zero hardcoded JS tongue rules.
// Animates strictly with GPU-composited `transform` and `opacity` (< 0.05 ms/frame in duels).

const SVG_NS = "http://www.w3.org/2000/svg";

function emptyTree() {
  return {
    root: Array.from({ length: 8 }, () => ({ word: "·", role: "", next: Array(8).fill("·") })),
  };
}

function wedgePath(cx, cy, rIn, rOut, a0, a1) {
  const x0 = cx + rOut * Math.cos(a0), y0 = cy + rOut * Math.sin(a0);
  const x1 = cx + rOut * Math.cos(a1), y1 = cy + rOut * Math.sin(a1);
  const x2 = cx + rIn * Math.cos(a1), y2 = cy + rIn * Math.sin(a1);
  const x3 = cx + rIn * Math.cos(a0), y3 = cy + rIn * Math.sin(a0);
  return `M ${x0.toFixed(1)} ${y0.toFixed(1)} A ${rOut} ${rOut} 0 0 1 ${x1.toFixed(1)} ${y1.toFixed(1)} L ${x2.toFixed(1)} ${y2.toFixed(1)} A ${rIn} ${rIn} 0 0 0 ${x3.toFixed(1)} ${y3.toFixed(1)} Z`;
}

export function createWordWheel(container, { onSpeak, initialTree }) {
  const svg = document.createElementNS(SVG_NS, "svg");
  svg.setAttribute("viewBox", "0 0 248 248");
  svg.classList.add("wheel-svg");

  const wedges = [];
  let tree = initialTree ? structuredClone(initialTree) : emptyTree();
  let branchIdx = -1;
  let selected = 0;
  let sentence = [];
  let stickX = 0;
  let stickY = 0;

  const cx = 124, cy = 124, rIn = 42, rOut = 114;
  for (let i = 0; i < 8; i++) {
    const a0 = -Math.PI / 2 - Math.PI / 8 + (i * Math.PI) / 4;
    const a1 = a0 + Math.PI / 4;
    const am = 0.5 * (a0 + a1);
    const g = document.createElementNS(SVG_NS, "g");
    g.classList.add("wheel-wedge");
    g.setAttribute("role", "button");
    g.setAttribute("tabindex", "0");

    const path = document.createElementNS(SVG_NS, "path");
    path.setAttribute("d", wedgePath(cx, cy, rIn, rOut, a0 + 0.03, a1 - 0.03));
    const label = document.createElementNS(SVG_NS, "text");
    label.setAttribute("x", (cx + 80 * Math.cos(am)).toFixed(1));
    label.setAttribute("y", (cy + 80 * Math.sin(am)).toFixed(1));

    g.append(path, label);
    g.addEventListener("pointerenter", () => setSelected(i));
    g.addEventListener("click", () => commitIndex(i));
    svg.appendChild(g);
    wedges.push({ g, label });
  }

  const core = document.createElementNS(SVG_NS, "circle");
  core.setAttribute("cx", String(cx));
  core.setAttribute("cy", String(cy));
  core.setAttribute("r", "34");
  core.setAttribute("fill", "rgba(9,12,18,0.96)");
  core.setAttribute("stroke", "rgba(255,208,115,0.65)");
  core.setAttribute("stroke-width", "1.5");
  const coreText = document.createElementNS(SVG_NS, "text");
  coreText.setAttribute("x", String(cx));
  coreText.setAttribute("y", String(cy));
  coreText.setAttribute("fill", "#ffd073");
  coreText.setAttribute("font-size", "10");
  coreText.setAttribute("font-weight", "700");
  coreText.setAttribute("text-anchor", "middle");
  coreText.setAttribute("dominant-baseline", "middle");
  coreText.textContent = "ROOT";
  svg.append(core, coreText);
  container.appendChild(svg);

  const bannerEl = document.getElementById("parry-telegraph");
  const incEl = document.getElementById("parry-incoming");
  const winEl = document.getElementById("parry-window");
  const wedgeTexts = new Array(8).fill("");
  let lastCoreLabel = "ROOT";
  let lastIncoming = "";
  let lastAnswer = "";
  let lastUrgent = null;

  wedges[0].g.classList.add("active");

  function wordAt(i) {
    if (branchIdx < 0) return tree.root[i]?.word || "·";
    return tree.root[branchIdx]?.next?.[i] || "·";
  }

  function renderLabels() {
    for (let i = 0; i < 8; i++) {
      const text = wordAt(i);
      if (wedgeTexts[i] !== text) {
        wedgeTexts[i] = text;
        wedges[i].label.textContent = text;
      }
    }
    const coreLabel = branchIdx < 0 ? "ROOT" : (tree.root[branchIdx]?.word || "ROOT").toUpperCase();
    if (lastCoreLabel !== coreLabel) {
      lastCoreLabel = coreLabel;
      coreText.textContent = coreLabel;
    }
  }

  function setSelected(idx) {
    const next = ((idx % 8) + 8) % 8;
    if (next === selected) return;
    wedges[selected].g.classList.remove("active");
    selected = next;
    wedges[selected].g.classList.add("active");
  }

  function commitIndex(idx) {
    setSelected(idx);
    const w = wordAt(selected);
    if (!w || w === "·") return;
    sentence.push(w);
    if (branchIdx < 0) {
      branchIdx = selected;
    } else {
      onSpeak?.([...sentence]);
      sentence = [];
      branchIdx = -1;
    }
    renderLabels();
  }

  function updateParryTelegraph(incoming, answer, urgent) {
    if (incEl && incoming && incoming !== lastIncoming) {
      lastIncoming = incoming;
      incEl.textContent = incoming;
    }
    if (winEl && answer && answer !== lastAnswer) {
      lastAnswer = answer;
      winEl.textContent = answer;
    }
    const u = Boolean(urgent);
    if (bannerEl && u !== lastUrgent) {
      lastUrgent = u;
      bannerEl.classList.toggle("calm", !u);
    }
  }

  renderLabels();

  return {
    setTree(nextTree) {
      tree = structuredClone(nextTree);
      branchIdx = -1;
      renderLabels();
    },
    getTree() {
      return structuredClone(tree);
    },
    onStick(axis, value) {
      if (axis === 2) stickX = value;
      if (axis === 3) stickY = value;
      const mag = Math.hypot(stickX, stickY);
      if (mag > 0.45) {
        let ang = Math.atan2(stickY, stickX) + Math.PI / 2;
        if (ang < 0) ang += Math.PI * 2;
        setSelected(Math.round((ang / (Math.PI * 2)) * 8) % 8);
      }
    },
    commitSelected() {
      commitIndex(selected);
    },
    cancelBranch() {
      branchIdx = -1;
      sentence = [];
      renderLabels();
    },
    updateParryTelegraph,
  };
}
