// Thin bridge to SIMD128 `engine.wasm` (`wrela-tape-jit`: CCG spell grammar, Tier-0 Tape v3
// JIT compiler, and dictionary-Zstd `boot.wtape` verifier). Zero hardcoded JS spell rules.

const enc = new TextEncoder();
const dec = new TextDecoder();

let enginePromise = null;
let cachedSpellTree = null;

async function loadEngine() {
  if (!enginePromise) {
    enginePromise = (async () => {
      const resp = await fetch("/engine.wasm");
      if (!resp.ok) throw new Error(`failed to fetch /engine.wasm: HTTP ${resp.status}`);
      const ct = resp.headers.get("content-type") || "";
      const { instance } =
        typeof WebAssembly.instantiateStreaming === "function" && ct.includes("application/wasm")
          ? await WebAssembly.instantiateStreaming(resp, {})
          : await WebAssembly.instantiate(await resp.arrayBuffer(), {});
      const ex = instance.exports;
      let cachedBuf = ex.memory.buffer;
      let u8 = new Uint8Array(cachedBuf);
      const memU8 = () => {
        if (cachedBuf !== ex.memory.buffer) {
          cachedBuf = ex.memory.buffer;
          u8 = new Uint8Array(cachedBuf);
        }
        return u8;
      };
      const readOut = (len) => {
        const ptr = ex.wrela_out_ptr();
        return dec.decode(memU8().subarray(ptr, ptr + len));
      };
      const writeStr = (s) => {
        const b = enc.encode(s);
        const ptr = ex.wrela_alloc(b.length);
        memU8().set(b, ptr);
        return [ptr, b.length];
      };
      return {
        getSpellTree() {
          if (!cachedSpellTree) {
            const len = ex.wrela_spell_tree_json();
            cachedSpellTree = JSON.parse(readOut(len));
          }
          return structuredClone(cachedSpellTree);
        },
        compileSpell(utterance, incoming = "burn air strike") {
          const [up, ul] = writeStr(String(utterance || ""));
          const [ip, il] = writeStr(String(incoming || "burn air strike"));
          const len = ex.wrela_spell_compile_json(up, ul, ip, il);
          return JSON.parse(readOut(len));
        },
        inspectWtape(buf) {
          const src = new Uint8Array(buf);
          const ptr = ex.wrela_alloc(src.length);
          memU8().set(src, ptr);
          const len = ex.wrela_wtape_inspect_json(ptr, src.length);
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
  const [buf, eng] = await Promise.all([
    fetch(url).then((r) => (r.ok ? r.arrayBuffer() : Promise.reject(new Error(`HTTP ${r.status}`)))),
    loadEngine(),
  ]).catch((err) => [null, err]);
  if (!buf) return { ok: false, error: eng?.message || String(eng) };
  return { ...eng.inspectWtape(buf), bytes: buf.byteLength };
}
