// Lock-free SharedArrayBuffer AudioWorkletProcessor reading 48 kHz stereo quanta rendered by
// Wrela's `__audio` export (`std::audio`).

class WrelaAudioProcessor extends AudioWorkletProcessor {
  constructor(options) {
    super();
    const sab = options?.processorOptions?.sab || null;
    this.ctrl = sab ? new Int32Array(sab, 0, 4) : null;
    this.ring = sab ? new Float32Array(sab, 16) : null;
    this.cap = this.ring ? this.ring.length >> 1 : 0;
  }

  process(_inputs, outputs) {
    const out = outputs[0];
    if (!out || out.length === 0) return true;
    const left = out[0];
    const right = out[1] || left;
    if (!this.ctrl || !this.ring || this.cap === 0) {
      left.fill(0);
      if (right !== left) right.fill(0);
      return true;
    }
    const writeIdx = Atomics.load(this.ctrl, 0);
    let readIdx = Atomics.load(this.ctrl, 1);
    const mask = this.cap - 1;
    const avail = (writeIdx - readIdx) & mask;
    const n = left.length;
    if (avail < n) {
      left.fill(0);
      if (right !== left) right.fill(0);
      return true;
    }
    for (let i = 0; i < n; i++) {
      const pos = ((readIdx + i) & mask) * 2;
      left[i] = this.ring[pos];
      right[i] = this.ring[pos + 1];
    }
    readIdx = (readIdx + n) & mask;
    Atomics.store(this.ctrl, 1, readIdx);
    return true;
  }
}

registerProcessor("wrela-audio", WrelaAudioProcessor);
