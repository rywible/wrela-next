// Unified controller-first focus router (W3C Gamepad API standard mapping + keyboard arrows).
// Drives every HTML/CSS/SVG panel without requiring a mouse:
// - D-pad / left stick navigates focusable controls in the active panel
// - South (A / Cross) activates focused control
// - East (B / Circle) returns to the combat wheel
// - LB / RB cycle top-level panels (Wheel -> Grimoire -> Replay -> Records)

export class ControllerFocusRouter {
  constructor({ onPanelCycle, onBackToWheel }) {
    this.onPanelCycle = onPanelCycle;
    this.onBackToWheel = onBackToWheel;
    this.activeScope = document.getElementById("ui-root");
    this.currentFocused = null;
    this.index = 0;
    this.lastStickMove = 0;
    this.installKeyboard();
  }

  setScope(el) {
    this.activeScope = el || document.getElementById("ui-root");
    this.index = 0;
    this.applyFocus(false);
  }

  privateFocusables() {
    if (!this.activeScope || this.activeScope.hidden) return [];
    const nodes = this.activeScope.querySelectorAll("button, input, select, textarea, [tabindex='0']");
    const out = [];
    for (let i = 0; i < nodes.length; i++) {
      const el = nodes[i];
      if (!el.disabled && !el.hidden && el.offsetParent !== null) out.push(el);
    }
    return out;
  }

  move(delta) {
    const list = this.privateFocusables();
    if (list.length === 0) return;
    this.index = (this.index + delta + list.length) % list.length;
    this.applyFocus(true, list);
  }

  activate() {
    const list = this.privateFocusables();
    const cur = list[this.index];
    if (!cur) return;
    cur.click();
  }

  applyFocus(focusDom, precomputedList = null) {
    const list = precomputedList || this.privateFocusables();
    const cur = list[this.index] || null;
    if (this.currentFocused && this.currentFocused !== cur) {
      this.currentFocused.classList.remove("focused");
    }
    this.currentFocused = cur;
    if (!cur) return;
    cur.classList.add("focused");
    if (focusDom) cur.focus({ preventScroll: false });
  }

  onGamepadButton(button, pressed) {
    if (!pressed) return;
    switch (button) {
      case 0: // south (A / Cross)
        this.activate();
        break;
      case 1: // east (B / Circle)
        this.onBackToWheel?.();
        break;
      case 4: // leftshoulder (LB)
        this.onPanelCycle?.(-1);
        break;
      case 5: // rightshoulder (RB)
        this.onPanelCycle?.(1);
        break;
      case 12: // up
      case 14: // left
        this.move(-1);
        break;
      case 13: // down
      case 15: // right
        this.move(1);
        break;
    }
  }

  onGamepadAxis(axis, value) {
    if (axis !== 0 && axis !== 1) return;
    const now = performance.now();
    if (Math.abs(value) < 0.65 || now - this.lastStickMove < 180) return;
    this.lastStickMove = now;
    this.move(value > 0 ? 1 : -1);
  }

  installKeyboard() {
    window.addEventListener("keydown", (e) => {
      if (e.target && (e.target.tagName === "INPUT" || e.target.tagName === "TEXTAREA")) return;
      if (e.key === "ArrowDown" || e.key === "ArrowRight") {
        e.preventDefault();
        this.move(1);
      } else if (e.key === "ArrowUp" || e.key === "ArrowLeft") {
        e.preventDefault();
        this.move(-1);
      } else if (e.key === "Escape") {
        this.onBackToWheel?.();
      }
    });
  }
}
