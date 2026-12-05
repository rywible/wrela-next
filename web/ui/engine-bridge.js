// Thin bridge to SIMD128 `engine.wasm` (`wrela-tape-jit`: CCG spell grammar, Tier-0 Tape v3
// JIT compiler, and dictionary-Zstd `boot.wtape` verifier). Zero hardcoded JS spell rules.

const enc = new TextEncoder();
const dec = new TextDecoder();

let enginePromise = null;

async function loadEngine() {
  if (!enginePromise) {
    enginePromise = (async () => {
      const resp = await fetch("/engine.wasm");
      if (!resp.ok) throw new Error(`failed to fetch /engine.wasm: HTTP ${resp.status}`);
      const bytes = await resp.arrayBuffer();
      const { instance } = await WebAssembly.instantiate(bytes, {});
      const ex = instance.exports;
      const readOut = (len) => {
        const ptr = ex.wrela_out_ptr();
        return dec.decode(new Uint8Array(ex.memory.buffer, ptr, len));
      };
      const writeStr = (s) => {
        const b = enc.encode(s);
        const ptr = ex.wrela_alloc(b.length);
        new Uint8Array(ex.memory.buffer, ptr, b.length).set(b);
        return [ptr, b.length];
      };
      return {
        getSpellTree() {
          const len = ex.wrela_spell_tree_json();
          return JSON.parse(readOut(len));
        },
        compileSpell(utterance, incoming = "burn air strike") {
          const [up, ul] = writeStr(String(utterance || ""));
          const [ip, il] = writeStr(String(incoming || "burn air strike"));
          const len = ex.wrela_spell_compile_json(up, ul, ip, il);
          return JSON.parse(readOut(len));
        },
        inspectWtape(buf) {
          const u8 = new Uint8Array(buf);
          const ptr = ex.wrela_alloc(u8.length);
          new Uint8Array(ex.memory.buffer, ptr, u8.length).set(u8);
          const len = ex.wrela_wtape_inspect_json(ptr, u8.length);
          return JSON.parse(readOut(len));
        },
      };
    })();
  }
  return enginePromise;
}

export async function getSpellTree() {
  return (await loadEngine()).getSpellTree();
}

export async function compileSpell(utterance, incoming = "burn air strike") {
  const t0 = performance.now();
  const res = (await loadEngine()).compileSpell(utterance, incoming);
  res.compileMs = Math.round((performance.now() - t0) * 1000) / 1000;
  return res;
}

export async function inspectBootWtape(url = "/build/boot.wtape") {
  const r = await fetch(url);
  if (!r.ok) return { ok: false, error: `HTTP ${r.status}` };
  const buf = await r.arrayBuffer();
  const eng = await loadEngine();
  return { ...eng.inspectWtape(buf), bytes: buf.byteLength };
}
