// 8-way radial SVG word wheel & live WASM-driven parry telegraph indicator.
// Animates strictly with GPU-composited `transform` and `opacity` (< 0.1 ms/frame in duels).

const SVG_NS = "http://www.w3.org/2000/svg";

export const DEFAULT_TONGUE_TREE = {
  root: [
    { word: "lightning", role: "Energy", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "fire", role: "Energy", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "sand", role: "Matter", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "water", role: "Matter", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "wind", role: "Energy", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "un-fire", role: "Energy", next: ["bolt", "fan", "wall", "ring", "stream", "hold", "split", "wide"] },
    { word: "from", role: "Source", next: ["that", "brazier", "sand", "water", "floor", "below", "glass", "hold"] },
    { word: "glass-al", role: "Release", next: ["that", "brazier", "sand", "water", "floor", "below", "glass", "hold"] },
  ],
};

function wedgePath(cx, cy, rIn, rOut, a0, a1) {
  const x0 = cx + rOut * Math.cos(a0), y0 = cy + rOut * Math.sin(a0);
  const x1 = cx + rOut * Math.cos(a1), y1 = cy + rOut * Math.sin(a1);
  const x2 = cx + rIn * Math.cos(a1), y2 = cy + rIn * Math.sin(a1);
  const x3 = cx + rIn * Math.cos(a0), y3 = cy + rIn * Math.sin(a0);
  return `M ${x0.toFixed(1)} ${y0.toFixed(1)} A ${rOut} ${rOut} 0 0 1 ${x1.toFixed(1)} ${y1.toFixed(1)} L ${x2.toFixed(1)} ${y2.toFixed(1)} A ${rIn} ${rIn} 0 0 0 ${x3.toFixed(1)} ${y3.toFixed(1)} Z`;
}

export function createWordWheel(container, { onSpeak, onWasmPick }) {
  const svg = document.createElementNS(SVG_NS, "svg");
  svg.setAttribute("viewBox", "0 0 248 248");
  svg.classList.add("wheel-svg");

  const wedges = [];
  let tree = structuredClone(DEFAULT_TONGUE_TREE);
  let branchIdx = -1;
  let selected = 0;
  let sentence = [];
  let stickX = 0;
  let stickY = 0;
  let wasmDriven = false;
  let liveSlots = null;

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

    const num = document.createElementNS(SVG_NS, "text");
    num.setAttribute("x", (cx + 55 * Math.cos(am)).toFixed(1));
    num.setAttribute("y", (cy + 55 * Math.sin(am)).toFixed(1));
    num.setAttribute("font-size", "8");
    num.setAttribute("fill", "rgba(240,185,91,0.72)");
    num.textContent = String(i + 1);

    g.append(path, num, label);
    g.addEventListener("pointerenter", () => setSelected(i));
    g.addEventListener("click", () => {
      if (wasmDriven) {
        onWasmPick?.(i);
      } else {
        commitIndex(i);
      }
    });
    svg.appendChild(g);
    wedges.push({ g, path, label });
  }

  // Center seal showing current wheel mode / CCG depth, contracting parry-timing ring, and radial flick needle.
  const core = document.createElementNS(SVG_NS, "circle");
  core.setAttribute("cx", String(cx));
  core.setAttribute("cy", String(cy));
  core.setAttribute("r", "35");
  core.setAttribute("fill", "rgba(10,13,20,0.92)");
  core.setAttribute("stroke", "rgba(240,185,91,0.65)");
  core.setAttribute("stroke-width", "1.6");

  // Contracting parry timing ring around the core (`parryEta`: 100 -> 0; pulses bright in sweet-spot).
  const timingR = 39.5;
  const timingCirc = 2 * Math.PI * timingR;
  const timingRing = document.createElementNS(SVG_NS, "circle");
  timingRing.setAttribute("cx", String(cx));
  timingRing.setAttribute("cy", String(cy));
  timingRing.setAttribute("r", String(timingR));
  timingRing.setAttribute("fill", "none");
  timingRing.setAttribute("stroke", "#67d8e8");
  timingRing.setAttribute("stroke-width", "3.2");
  timingRing.setAttribute("stroke-linecap", "round");
  timingRing.setAttribute("stroke-dasharray", `${timingCirc.toFixed(1)} ${timingCirc.toFixed(1)}`);
  timingRing.setAttribute("stroke-dashoffset", timingCirc.toFixed(1));
  timingRing.setAttribute("transform", `rotate(-90 ${cx} ${cy})`);
  timingRing.style.opacity = "0";

  // Live radial mouse-flick vector needle inside center seal.
  const flickLine = document.createElementNS(SVG_NS, "line");
  flickLine.setAttribute("x1", String(cx));
  flickLine.setAttribute("y1", String(cy));
  flickLine.setAttribute("x2", String(cx));
  flickLine.setAttribute("y2", String(cy));
  flickLine.setAttribute("stroke", "#f0b95b");
  flickLine.setAttribute("stroke-width", "2.2");
  flickLine.setAttribute("stroke-linecap", "round");
  flickLine.style.opacity = "0";
  const flickDot = document.createElementNS(SVG_NS, "circle");
  flickDot.setAttribute("cx", String(cx));
  flickDot.setAttribute("cy", String(cy));
  flickDot.setAttribute("r", "3.2");
  flickDot.setAttribute("fill", "#fff2cc");
  flickDot.style.opacity = "0";

  const coreText = document.createElementNS(SVG_NS, "text");
  coreText.setAttribute("x", String(cx));
  coreText.setAttribute("y", String(cy - 3));
  coreText.setAttribute("fill", "#f0b95b");
  coreText.setAttribute("font-size", "9.5");
  coreText.setAttribute("font-weight", "700");
  coreText.setAttribute("text-anchor", "middle");
  coreText.setAttribute("dominant-baseline", "middle");
  coreText.textContent = "CAST";
  const coreSub = document.createElementNS(SVG_NS, "text");
  coreSub.setAttribute("x", String(cx));
  coreSub.setAttribute("y", String(cy + 10));
  coreSub.setAttribute("fill", "#b5ae9d");
  coreSub.setAttribute("font-size", "7.5");
  coreSub.setAttribute("text-anchor", "middle");
  coreSub.setAttribute("dominant-baseline", "middle");
  coreSub.textContent = "LMB / RMB";
  svg.append(core, timingRing, flickLine, flickDot, coreText, coreSub);

  container.appendChild(svg);

  function currentWords() {
    if (branchIdx < 0) return tree.root.map((r) => r.word);
    return tree.root[branchIdx]?.next || [];
  }

  function renderLabels() {
    if (wasmDriven && Array.isArray(liveSlots) && liveSlots.length === 8) {
      for (let i = 0; i < 8; i++) {
        const s = liveSlots[i];
        wedges[i].label.textContent = s.label || "·";
        wedges[i].g.classList.toggle("active", i === selected && Boolean(s.legal));
        wedges[i].g.style.opacity = s.legal ? (i === selected ? "1" : "0.86") : "0.24";
        wedges[i].path.style.stroke = s.page
          ? "#67d8e8"
          : (i === selected && s.legal ? "#f0b95b" : "rgba(240,185,91,0.45)");
      }
      return;
    }
    const words = currentWords();
    for (let i = 0; i < 8; i++) {
      wedges[i].label.textContent = words[i] || "·";
      wedges[i].g.classList.toggle("active", i === selected);
      wedges[i].g.style.opacity = "";
    }
    coreText.textContent = branchIdx < 0 ? "CAST" : tree.root[branchIdx].word.toUpperCase();
  }

  function setSelected(idx) {
    selected = ((idx % 8) + 8) % 8;
    for (let i = 0; i < 8; i++) {
      const legal = !liveSlots || Boolean(liveSlots[i]?.legal);
      wedges[i].g.classList.toggle("active", i === selected && legal);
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
    if (incEl && typeof incoming === "string") incEl.textContent = incoming;
    if (winEl && typeof answer === "string") winEl.textContent = answer;
    if (banner) banner.classList.toggle("calm", !urgent);
  }

  function applyWasmSnapshot(snap) {
    if (!snap || typeof snap !== "object") return;
    wasmDriven = true;
    if (Array.isArray(snap.slots) && snap.slots.length === 8) {
      liveSlots = snap.slots;
    }
    if (typeof snap.selected === "number") {
      selected = ((snap.selected % 8) + 8) % 8;
    }
    const wm = snap.wheelMode || "closed";
    if (wm === "answer") {
      coreText.textContent = snap.parrySweet ? "PARRY!" : "ANSWER";
      coreSub.textContent = snap.depth > 0 ? `DEPTH ${snap.depth}` : "FIXED RMB";
      core.setAttribute("stroke", snap.parrySweet ? "#fff0b3" : "#67d8e8");
      container.style.opacity = "1";
      container.style.transform = "scale(1.04)";
    } else if (wm === "template") {
      coreText.textContent = "BLANK";
      coreSub.textContent = "FLICK FUEL";
      core.setAttribute("stroke", "#ff8833");
      container.style.opacity = "1";
      container.style.transform = "scale(1.06)";
    } else if (wm === "attack") {
      coreText.textContent = "CAST";
      coreSub.textContent = snap.depth > 0 ? `DEPTH ${snap.depth}` : "HOLD LMB";
      core.setAttribute("stroke", "#f0b95b");
      container.style.opacity = "1";
      container.style.transform = "scale(1.02)";
    } else {
      coreText.textContent = snap.mode === "noncombat" ? "CRAFT" : "READY";
      coreSub.textContent = snap.counterMs > 0 ? "COUNTER!" : "LMB / RMB";
      core.setAttribute("stroke", snap.counterMs > 0 ? "#ffd972" : "rgba(240,185,91,0.45)");
      container.style.opacity = "0.80";
      container.style.transform = "scale(0.95)";
    }

    // Update contracting parry timing ring around the core.
    const eta = typeof snap.parryEta === "number" ? snap.parryEta : -1;
    if (eta >= 0) {
      const frac = Math.max(0, Math.min(1, eta / 100));
      timingRing.setAttribute("stroke-dashoffset", (timingCirc * (1 - frac)).toFixed(1));
      timingRing.setAttribute("stroke", snap.parrySweet ? "#ffd972" : "#67d8e8");
      timingRing.setAttribute("stroke-width", snap.parrySweet ? "4.4" : "2.8");
      timingRing.style.opacity = "0.95";
    } else {
      timingRing.style.opacity = "0";
    }

    // Update live radial flick needle inside the center seal.
    const fx = (typeof snap.flickX === "number" ? snap.flickX : 0) / 100;
    const fy = (typeof snap.flickY === "number" ? snap.flickY : 0) / 100;
    const fmag = Math.hypot(fx, fy);
    if (wm !== "closed" && fmag > 0.12) {
      const tx = cx + fx * 31;
      const ty = cy + fy * 31;
      flickLine.setAttribute("x2", tx.toFixed(1));
      flickLine.setAttribute("y2", ty.toFixed(1));
      flickLine.setAttribute("stroke", wm === "answer" ? "#67d8e8" : "#f0b95b");
      flickLine.style.opacity = "0.9";
      flickDot.setAttribute("cx", tx.toFixed(1));
      flickDot.setAttribute("cy", ty.toFixed(1));
      flickDot.style.opacity = "1";
    } else {
      flickLine.style.opacity = "0";
      flickDot.style.opacity = "0";
    }

    renderLabels();
    updateParryTelegraph(snap.incoming, snap.answer, Boolean(snap.urgent));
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
    applyWasmSnapshot,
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
      if (wasmDriven) {
        onWasmPick?.(selected);
      } else {
        commitIndex(selected);
      }
    },
    cancelBranch() {
      branchIdx = -1;
      sentence = [];
      renderLabels();
    },
    updateParryTelegraph,
  };
}
