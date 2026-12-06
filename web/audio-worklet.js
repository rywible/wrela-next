// Lock-free SharedArrayBuffer AudioWorkletProcessor reading 48 kHz stereo quanta rendered by
// Wrela's `__audio` export (`std::audio`).

class WrelaAudioProcessor extends AudioWorkletProcessor {
  constructor(options) {
    super();
    const sab = options?.processorOptions?.sab || null;
    this.ctrl = sab ? new Int32Array(sab, 0, 4) : null;
    this.ring = sab ? new Float32Array(sab, 16) : null;
    this.cap = this.ring ? this.ring.length >> 1 : 0;
    this.mask = this.cap > 0 ? this.cap - 1 : 0;
    this.readIdx = this.ctrl ? Atomics.load(this.ctrl, 1) & this.mask : 0;
  }

  process(_inputs, outputs) {
    const out = outputs[0];
    if (!out || out.length === 0) return true;
    const left = out[0];
    const right = out.length > 1 ? out[1] : null;
    const ctrl = this.ctrl;
    const ring = this.ring;
    const cap = this.cap;
    if (!ctrl || !ring || cap === 0) {
      left.fill(0);
      if (right) right.fill(0);
      return true;
    }
    const writeIdx = Atomics.load(ctrl, 0);
    let readIdx = this.readIdx;
    const mask = this.mask;
    const n = left.length;
    if (((writeIdx - readIdx) & mask) < n) {
      left.fill(0);
      if (right) right.fill(0);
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
    return true;
  }
}

registerProcessor("wrela-audio", WrelaAudioProcessor);
