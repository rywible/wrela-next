// 8-way radial SVG word wheel & parry telegraph indicator.
// Animates strictly with GPU-composited `transform` and `opacity` (< 0.1 ms/frame in duels).

const SVG_NS = "http://www.w3.org/2000/svg";

export const DEFAULT_TONGUE_TREE = {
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

function wedgePath(cx, cy, rIn, rOut, a0, a1) {
  const x0 = cx + rOut * Math.cos(a0), y0 = cy + rOut * Math.sin(a0);
  const x1 = cx + rOut * Math.cos(a1), y1 = cy + rOut * Math.sin(a1);
  const x2 = cx + rIn * Math.cos(a1), y2 = cy + rIn * Math.sin(a1);
  const x3 = cx + rIn * Math.cos(a0), y3 = cy + rIn * Math.sin(a0);
  return `M ${x0.toFixed(1)} ${y0.toFixed(1)} A ${rOut} ${rOut} 0 0 1 ${x1.toFixed(1)} ${y1.toFixed(1)} L ${x2.toFixed(1)} ${y2.toFixed(1)} A ${rIn} ${rIn} 0 0 0 ${x3.toFixed(1)} ${y3.toFixed(1)} Z`;
}

export function createWordWheel(container, { onSpeak }) {
  const svg = document.createElementNS(SVG_NS, "svg");
  svg.setAttribute("viewBox", "0 0 248 248");
  svg.classList.add("wheel-svg");

  const wedges = [];
  let tree = structuredClone(DEFAULT_TONGUE_TREE);
  let branchIdx = -1; // -1 = root ring, 0..7 = second-ring children of root[branchIdx]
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

  // Center seal showing current depth.
  const core = document.createElementNS(SVG_NS, "circle");
  core.setAttribute("cx", String(cx));
  core.setAttribute("cy", String(cy));
  core.setAttribute("r", "34");
  core.setAttribute("fill", "rgba(10,13,20,0.9)");
  core.setAttribute("stroke", "rgba(240,185,91,0.55)");
  core.setAttribute("stroke-width", "1.5");
  const coreText = document.createElementNS(SVG_NS, "text");
  coreText.setAttribute("x", String(cx));
  coreText.setAttribute("y", String(cy));
  coreText.setAttribute("fill", "#f0b95b");
  coreText.setAttribute("font-size", "10");
  coreText.setAttribute("font-weight", "700");
  coreText.setAttribute("text-anchor", "middle");
  coreText.setAttribute("dominant-baseline", "middle");
  coreText.textContent = "ROOT";
  svg.append(core, coreText);

  container.appendChild(svg);

  function currentWords() {
    if (branchIdx < 0) return tree.root.map((r) => r.word);
    return tree.root[branchIdx]?.next || [];
  }

  function renderLabels() {
    const words = currentWords();
    for (let i = 0; i < 8; i++) {
      wedges[i].label.textContent = words[i] || "·";
      wedges[i].g.classList.toggle("active", i === selected);
    }
    coreText.textContent = branchIdx < 0 ? "ROOT" : tree.root[branchIdx].word.toUpperCase();
  }

  function setSelected(idx) {
    selected = ((idx % 8) + 8) % 8;
    for (let i = 0; i < 8; i++) {
      wedges[i].g.classList.toggle("active", i === selected);
    }
  }

  function commitIndex(idx) {
    setSelected(idx);
    const words = currentWords();
    const w = words[selected];
    if (!w) return;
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
    const banner = document.getElementById("parry-telegraph");
    const incEl = document.getElementById("parry-incoming");
    const winEl = document.getElementById("parry-window");
    if (incEl && incoming) incEl.textContent = incoming;
    if (winEl && answer) winEl.textContent = answer;
    if (banner) banner.classList.toggle("calm", !urgent);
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
        const oct = Math.round((ang / (Math.PI * 2)) * 8) % 8;
        setSelected(oct);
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
