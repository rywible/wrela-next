// Lock-free SharedArrayBuffer AudioWorkletProcessor reading 48 kHz stereo quanta rendered by
// Wrela's `__audio` export (`std::audio`), with zero-allocation pre-allocated 64-mode symplectic
// `MODAL16_STEP` coupled-form resonators (Chamberlin 1985 / Zavalishin; 0 heap allocs, 0 trig in
// `process()`).

const MODAL_MODES = 64;

class WrelaAudioProcessor extends AudioWorkletProcessor {
  constructor(options) {
    super();
    const sab = options?.processorOptions?.sab || null;
    this.ctrl = sab ? new Int32Array(sab, 0, 4) : null;
    this.ring = sab ? new Float32Array(sab, 16) : null;
    const rawCap = this.ring ? this.ring.length >> 1 : 0;
    // Clamp capacity to largest power-of-2 <= rawCap so bitwise `& mask` never skips slots.
    this.cap = rawCap > 0 ? 1 << (31 - Math.clz32(rawCap)) : 0;
    this.mask = this.cap > 0 ? this.cap - 1 : 0;
    this.readIdx = this.ctrl ? Atomics.load(this.ctrl, 1) & this.mask : 0;
    // Pre-allocated zero-GC 64-mode (`4 x Modal16Bank`) symplectic resonator arrays + optional WASM MODAL16.
    this.mS = new Float32Array(MODAL_MODES);
    this.mC = new Float32Array(MODAL_MODES);
    this.mW = new Float32Array(MODAL_MODES);
    this.mD = new Float32Array(MODAL_MODES);
    this.mG = new Float32Array(MODAL_MODES);
    this.mD.fill(1.0);
    this.modalActive = 0;
    this.modalWasmStep = null;
    this.modalWasmF32 = null;
    this.port.onmessage = (ev) => {
      const msg = ev.data;
      if (msg && msg.type === "modal16_wasm" && msg.bytes) {
        try {
          const mod = new WebAssembly.Module(msg.bytes);
          const inst = new WebAssembly.Instance(mod, {});
          if (inst.exports.memory && typeof inst.exports.step_quantum === "function") {
            this.modalWasmF32 = new Float32Array(inst.exports.memory.buffer);
            this.modalWasmStep = inst.exports.step_quantum;
          }
        } catch {
          // Fall back cleanly to JS symplectic bank if AudioWorklet WASM compilation is unavailable.
        }
      } else if (msg && msg.type === "modal_strike") {
        const idx = msg.idx | 0;
        if (idx >= 0 && idx < MODAL_MODES) {
          this.mW[idx] = msg.w;
          this.mD[idx] = msg.d;
          this.mG[idx] = msg.gain;
          this.mC[idx] += msg.amp;
          if (idx < 16 && this.modalWasmF32) {
            // Layout in compile_modal16_audio_wasm: s=0..16, c=16..32, w=32..48, d=48..64, g=64..80, out=128..
            this.modalWasmF32[16 + idx] += msg.amp;
            this.modalWasmF32[32 + idx] = msg.w;
            this.modalWasmF32[48 + idx] = msg.d;
            this.modalWasmF32[64 + idx] = msg.gain;
          }
          if (idx + 1 > this.modalActive) this.modalActive = idx + 1;
        }
      }
    };
  }

  _mixModalSymplectic(left, right, n) {
    const active = this.modalActive;
    if (active === 0) return;
    if (this.modalWasmStep && this.modalWasmF32 && active <= 16 && n <= 128) {
      this.modalWasmStep(n);
      const out = this.modalWasmF32;
      for (let i = 0; i < n; i++) {
        const v = out[128 + i];
        left[i] += v;
        if (right) right[i] += v;
      }
      return;
    }
    const s = this.mS;
    const c = this.mC;
    const w = this.mW;
    const d = this.mD;
    const g = this.mG;
    let stateEnergy = 0.0;
    for (let i = 0; i < n; i++) {
      let acc = 0.0;
      for (let m = 0; m < active; m++) {
        const wm = w[m];
        const dm = d[m];
        const sn = (s[m] + wm * c[m]) * dm;
        const cn = (c[m] - wm * sn) * dm;
        s[m] = sn;
        c[m] = cn;
        acc += sn * g[m];
      }
      left[i] += acc;
      if (right) right[i] += acc;
    }
    for (let m = 0; m < active; m++) {
      stateEnergy += s[m] * s[m] + c[m] * c[m];
    }
    if (stateEnergy < 1e-12) {
      s.fill(0, 0, active);
      c.fill(0, 0, active);
      this.modalActive = 0;
    }
  }

  process(_inputs, outputs) {
    const out = outputs[0];
    if (!out || out.length === 0) return true;
    const left = out[0];
    const right = out.length > 1 ? out[1] : null;
    const ctrl = this.ctrl;
    const ring = this.ring;
    const cap = this.cap;
    const n = left.length;
    if (!ctrl || !ring || cap === 0) {
      left.fill(0);
      if (right) right.fill(0);
      this._mixModalSymplectic(left, right, n);
      return true;
    }
    const writeIdx = Atomics.load(ctrl, 0);
    let readIdx = this.readIdx;
    const mask = this.mask;
    if (((writeIdx - readIdx) & mask) < n) {
      left.fill(0);
      if (right) right.fill(0);
      this._mixModalSymplectic(left, right, n);
      return true;
    }
    if (readIdx + n <= cap) {
      let pos = readIdx << 1;
      if (right) {
        for (let i = 0; i < n; i++, pos += 2) {
          left[i] = ring[pos];
          right[i] = ring[pos + 1];
        }
      } else {
        for (let i = 0; i < n; i++, pos += 2) {
          left[i] = ring[pos];
        }
      }
    } else if (right) {
      for (let i = 0; i < n; i++) {
        const pos = ((readIdx + i) & mask) << 1;
        left[i] = ring[pos];
        right[i] = ring[pos + 1];
      }
    } else {
      for (let i = 0; i < n; i++) {
        left[i] = ring[((readIdx + i) & mask) << 1];
      }
    }
    readIdx = (readIdx + n) & mask;
    this.readIdx = readIdx;
    Atomics.store(ctrl, 1, readIdx);
    this._mixModalSymplectic(left, right, n);
    return true;
  }
}

registerProcessor("wrela-audio", WrelaAudioProcessor);
