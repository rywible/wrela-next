// Thin hand-rolled browser WebGPU + WASM host for wrela-next (zero JS frameworks).
//
// Decodes WRCS v14 command batches directly into `navigator.gpu`, runs shared-memory WASM
// threads (`std::par`), OPFS/IndexedDB storage (`std::store`), WebTransport/WebSocket
// networking (`std::net`), AudioWorklet sound (`std::audio`), Gamepad/Keyboard/PointerLock
// input (`std::input`), HDR / Display P3 presentation (`ConfigureScreen`), explicit
// post-submit `.destroy()` with a live VRAM ledger and bounded 8 MiB upload ring,
// automatic `device.lost` recovery, and `?calibrate=1` per-pass browser calibration.

import { mountOverlay } from "./ui/overlay.js";

// ---- WRCS v14 & ABI constants (matches toolchain/abi/src/{lib,stream,memory,input}.rs) ----------

const WRCS_MAGIC = 0x53435257; // "WRCS" little-endian
const WRCS_VERSION = 14;
const MANIFEST_VERSION = 16;

const NONE_HANDLE = 0xffff_ffff;
const SCREEN_HANDLE = 0xffff_fffe;

const TEX_WRITABLE = 1 << 16;
const TEX_TRANSIENT = 1 << 17;

const PASS_JOIN = 1;
const PASS_DEPTH_DONT_CARE = 2;
const PASS_COLOR_DONT_CARE_SHIFT = 8;

const REQUEST_PENDING = -1;
const REQUEST_FAILED = -2;
const REQUEST_MISSING = -3;

const PAR_WAKE = 256;
const PAR_SHUTDOWN = 260;
const PAR_HELPERS = 272;
const PAR_NO_WAIT_MASK = 276;
const TICK_ORIGIN = 512 + 16;
const TICK_RECORDS = 0x12_C000;
const MAX_TICK_RECORDS = 256;
const AUDIO_OUT = 0x13_0000;
const AUDIO_QUANTUM = 128;

const KERNEL_WORK_LIMIT = 1 << 20;
const STEP_WORK = 20_000_000;
const STEP_WIDTH = 4096;
const LANE_WORK = Math.floor((STEP_WORK * 1000) / STEP_WIDTH);
const DRAWN_MOST = 4096;
const DRAWN_WORDS = 5;

const UPLOAD_START = 256 * 1024;
const UPLOAD_RING_CAP = 8 * 1024 * 1024;
const UNIFORM_RING_START = 64 * 1024;

const FEATURES: readonly string[] = [
  "shader-f16",
  "subgroups",
  "texture-compression-bc",
  "texture-compression-etc2",
  "texture-compression-astc",
  "float32-filterable",
  "float32-blendable",
  "rg11b10ufloat-renderable",
  "bgra8unorm-storage",
  "timestamp-query",
  "chromium-experimental-multi-draw-indirect",
  "indirect-first-instance",
  "texture-formats-tier1",
  "primitive-index",
];

const TEXTURE_FORMATS: readonly GPUTextureFormat[] = [
  "rgba8unorm",       // 0
  "rgba16float",      // 1
  "depth32float",     // 2
  "r16float",         // 3
  "rg16float",        // 4
  "r32float",         // 5
  "r32uint",          // 6
  "r8unorm",          // 7
  "rg8unorm",         // 8
  "rgb10a2unorm",     // 9
  "rg32float",        // 10
  "rgba32float",      // 11
  "rg32uint",         // 12
  "rg11b10ufloat",    // 13
  "bc1-rgba-unorm",   // 14
  "bc4-r-unorm",      // 15
  "bc5-rg-unorm",     // 16
  "bc7-rgba-unorm",   // 17
  "etc2-rgb8unorm",   // 18
  "astc-4x4-unorm",   // 19
];

const FORMAT_INDEX_MAP = new Map<GPUTextureFormat, number>();
for (let i = 0; i < TEXTURE_FORMATS.length; i++) FORMAT_INDEX_MAP.set(TEXTURE_FORMATS[i], i);
FORMAT_INDEX_MAP.set("bgra8unorm", TEXTURE_FORMATS.length);

const TEXT_DEC = new TextDecoder();
const TEXT_ENC = new TextEncoder();
const EMPTY_U8 = new Uint8Array(0);
const STR_SCRATCH = new Uint8Array(512);
const _f32Scratch = new Float32Array(1);
const _u32Scratch = new Uint32Array(_f32Scratch.buffer);

function f32Bits(v: number): number {
  _f32Scratch[0] = v;
  return _u32Scratch[0];
}

function clamp32(v: number): number {
  return Math.min(0xffff_ffff, Math.max(0, Math.floor(v))) >>> 0;
}

const BIND_BUF = 0;
const BIND_SAMP = 1;
const BIND_TEX = 2;

const DIM_2D = 0;
const DIM_3D = 1;
const DIM_2D_ARRAY = 2;
const DIM_CUBE = 3;
const VIEW_DIMS: readonly GPUTextureViewDimension[] = ["2d", "3d", "2d-array", "cube"];

const PASS_OP_DRAW = 1;
const PASS_OP_DRAW_INDIRECT = 2;
const PASS_OP_DRAW_INDEXED = 3;
const PASS_OP_DRAW_INDEXED_INDIRECT = 4;
const PASS_OP_MULTI_DRAW_INDIRECT = 5;
const PASS_OP_MULTI_DRAW_INDEXED_INDIRECT = 6;
const PASS_OP_SCISSOR = 7;
const PASS_OP_VIEWPORT = 8;

const MAX_PASS_COLORS = 8;

function decodeWasmStr(u8: Uint8Array, ptr: number, len: number): string {
  if (len === 0) return "";
  if (len <= 128) {
    let ascii = true;
    for (let i = 0; i < len; i++) {
      if (u8[ptr + i] >= 0x80) {
        ascii = false;
        break;
      }
    }
    if (ascii) {
      let s = "";
      for (let i = 0; i < len; i++) s += String.fromCharCode(u8[ptr + i]);
      return s;
    }
  }
  if (len <= STR_SCRATCH.length) {
    STR_SCRATCH.set(u8.subarray(ptr, ptr + len), 0);
    return TEXT_DEC.decode(STR_SCRATCH.subarray(0, len));
  }
  const copy = new Uint8Array(len);
  copy.set(u8.subarray(ptr, ptr + len), 0);
  return TEXT_DEC.decode(copy);
}

function growArr<T extends Uint8Array | Int32Array | Uint32Array | Float32Array>(arr: T, need: number): T {
  let cap = arr.length * 2;
  while (cap < need) cap *= 2;
  const next = new (arr.constructor as any)(cap) as T;
  next.set(arr);
  return next;
}

function encodeTargetKeyFromFormats(colors: GPUTextureFormat[], hasDepth: boolean): number {
  const n = colors.length;
  if (n > 4) return -1;
  let key = (hasDepth ? 1 : 0) | (n << 1);
  for (let i = 0; i < n; i++) {
    const fi = FORMAT_INDEX_MAP.get(colors[i]);
    if (fi === undefined) return -1;
    key |= fi << (4 + i * 5);
  }
  return key;
}

// [blockDim, bytesPerBlock] matching wrela_abi::stream::TextureFormat::info().
const FORMAT_BLOCK: readonly [number, number][] = [
  [1, 4],   // 0 rgba8unorm
  [1, 8],   // 1 rgba16float
  [1, 4],   // 2 depth32float
  [1, 2],   // 3 r16float
  [1, 4],   // 4 rg16float
  [1, 4],   // 5 r32float
  [1, 4],   // 6 r32uint
  [1, 1],   // 7 r8unorm
  [1, 2],   // 8 rg8unorm
  [1, 4],   // 9 rgb10a2unorm
  [1, 8],   // 10 rg32float
  [1, 16],  // 11 rgba32float
  [1, 8],   // 12 rg32uint
  [1, 4],   // 13 rg11b10ufloat
  [4, 8],   // 14 bc1-rgba-unorm
  [4, 8],   // 15 bc4-r-unorm
  [4, 16],  // 16 bc5-rg-unorm
  [4, 16],  // 17 bc7-rgba-unorm
  [4, 8],   // 18 etc2-rgb8unorm
  [4, 16],  // 19 astc-4x4-unorm
];

const COMPARE_FUNCS: readonly (GPUCompareFunction | undefined)[] = [
  undefined,
  "less",
  "less-equal",
  "greater",
  "greater-equal",
  "equal",
  "not-equal",
  "always",
  "never",
];

const KEYS: readonly string[] = [
  "Unknown", "KeyA", "KeyB", "KeyC", "KeyD", "KeyE", "KeyF", "KeyG", "KeyH", "KeyI",
  "KeyJ", "KeyK", "KeyL", "KeyM", "KeyN", "KeyO", "KeyP", "KeyQ", "KeyR", "KeyS",
  "KeyT", "KeyU", "KeyV", "KeyW", "KeyX", "KeyY", "KeyZ", "Digit0", "Digit1", "Digit2",
  "Digit3", "Digit4", "Digit5", "Digit6", "Digit7", "Digit8", "Digit9", "Enter",
  "Escape", "Backspace", "Tab", "Space", "ArrowLeft", "ArrowRight", "ArrowUp",
  "ArrowDown", "Home", "End", "PageUp", "PageDown", "Insert", "Delete", "ShiftLeft",
  "ShiftRight", "ControlLeft", "ControlRight", "AltLeft", "AltRight", "MetaLeft",
  "MetaRight", "CapsLock", "Minus", "Equal", "BracketLeft", "BracketRight",
  "Backslash", "Semicolon", "Quote", "Backquote", "Comma", "Period", "Slash",
  "F1", "F2", "F3", "F4", "F5", "F6", "F7", "F8", "F9", "F10", "F11", "F12",
  "NumpadEnter", "NumpadAdd", "NumpadSubtract", "NumpadMultiply", "NumpadDivide",
  "NumpadDecimal",
];
const KEY_MAP = new Map<string, number>();
for (let i = 0; i < KEYS.length; i++) KEY_MAP.set(KEYS[i], i);

// ---- Types --------------------------------------------------------------------------------------

interface ManifestUniform {
  binding: number;
  size: number;
  space: "uniform" | "storage";
}

interface ManifestBinding {
  binding: number;
  kind: string;
  format?: GPUTextureFormat;
  stage?: "vertex" | "fragment";
}

interface ManifestTarget {
  colors: GPUTextureFormat[];
  depth: boolean;
  screen?: boolean;
}

interface ManifestPipeline {
  name: string;
  shader: string;
  kind: "compute" | "render";
  entry?: string;
  vertex_entry?: string;
  fragment_entry?: string;
  workgroup_size?: [number, number, number];
  overrides?: Record<string, number>;
  uniform?: ManifestUniform;
  bindings: ManifestBinding[];
  debug_flag?: number;
  requires?: string[];
  conditional?: boolean;
  blends?: string[];
  cull?: GPUCullMode;
  depth?: { compare?: GPUCompareFunction; write?: boolean };
  depth_bias?: { constant?: number; slope_scale?: number; clamp?: number };
  outputs?: string[];
  targets?: ManifestTarget[];
  work?: Array<number | null>;
}

interface Manifest {
  manifest_version: number;
  stream_version: number;
  target: string;
  wasm: string;
  pipelines: ManifestPipeline[];
  tally_words?: number;
  wasm_abi?: {
    memory?: { initial: number; maximum?: number; shared?: boolean };
  };
}

interface TrackedTex {
  raw: GPUTexture;
  width: number;
  height: number;
  depth: number;
  levels: number;
  format: GPUTextureFormat;
  fmtIdx: number;
  kind: number;
  writable: boolean;
  transient: boolean;
  bytes: number;
  tag: number;
  defaultView: GPUTextureView | null;
  views: Map<number, GPUTextureView>;
}

interface TrackedBuf {
  raw: GPUBuffer;
  size: number;
  bytes: number;
  tag: number;
}

interface RequestSlot {
  status: number;
  data: Uint8Array | null;
}

interface CompiledBinding {
  binding: number;
  kind: number;
  dimIdx: number;
  storage: boolean;
}

interface PipeBindCache {
  gen: number;
  stride: number;
  count: number;
  cap: number;
  cursor: number;
  words: Uint32Array;
  groups: GPUBindGroup[];
  compiled: CompiledBinding[];
  hasUniform: boolean;
  uniformBinding: number;
  uniformSize: number;
  debugFlagBinding: number;
}

// ---- Storage: OPFS with IndexedDB fallback ------------------------------------------------------

class WrelaStorage {
  private rootPromise: Promise<FileSystemDirectoryHandle | null> | null = null;
  private idbPromise: Promise<IDBDatabase | null> | null = null;

  private async getOpfs(): Promise<FileSystemDirectoryHandle | null> {
    if (!this.rootPromise) {
      this.rootPromise = (async () => {
        try {
          if (navigator.storage && typeof navigator.storage.getDirectory === "function") {
            return await navigator.storage.getDirectory();
          }
        } catch {
          // Fall back to IndexedDB when OPFS is unavailable (e.g. private browsing).
        }
        return null;
      })();
    }
    return this.rootPromise;
  }

  private async getIdb(): Promise<IDBDatabase | null> {
    if (!this.idbPromise) {
      this.idbPromise = new Promise((resolve) => {
        try {
          const req = indexedDB.open("wrela-store-v1", 1);
          req.onupgradeneeded = () => {
            if (!req.result.objectStoreNames.contains("files")) {
              req.result.createObjectStore("files");
            }
          };
          req.onsuccess = () => resolve(req.result);
          req.onerror = () => resolve(null);
        } catch {
          resolve(null);
        }
      });
    }
    return this.idbPromise;
  }

  async read(path: string): Promise<Uint8Array | null> {
    const clean = path.replace(/^\/+/, "");
    const opfs = await this.getOpfs();
    if (opfs) {
      try {
        const parts = clean.split("/").filter(Boolean);
        let dir = opfs;
        for (let i = 0; i < parts.length - 1; i++) {
          dir = await dir.getDirectoryHandle(parts[i]);
        }
        const fh = await dir.getFileHandle(parts[parts.length - 1]);
        const file = await fh.getFile();
        return new Uint8Array(await file.arrayBuffer());
      } catch {
        return null;
      }
    }
    const db = await this.getIdb();
    if (!db) return null;
    return new Promise((resolve) => {
      const tx = db.transaction("files", "readonly");
      const req = tx.objectStore("files").get(clean);
      req.onsuccess = () => resolve(req.result ? new Uint8Array(req.result) : null);
      req.onerror = () => resolve(null);
    });
  }

  async write(path: string, bytes: Uint8Array): Promise<boolean> {
    const clean = path.replace(/^\/+/, "");
    const opfs = await this.getOpfs();
    if (opfs) {
      try {
        const parts = clean.split("/").filter(Boolean);
        let dir = opfs;
        for (let i = 0; i < parts.length - 1; i++) {
          dir = await dir.getDirectoryHandle(parts[i], { create: true });
        }
        const fh = await dir.getFileHandle(parts[parts.length - 1], { create: true });
        const w = await fh.createWritable();
        await w.write(bytes);
        await w.close();
        return true;
      } catch {
        // Fall through to IDB fallback.
      }
    }
    const db = await this.getIdb();
    if (!db) return false;
    return new Promise((resolve) => {
      const tx = db.transaction("files", "readwrite");
      tx.objectStore("files").put(bytes.slice(), clean);
      tx.oncomplete = () => resolve(true);
      tx.onerror = () => resolve(false);
    });
  }
}

// ---- Network: Reliable WebTransport bidirectional stream with WebSocket fallback ----------------

class WrelaNet {
  private nextConn = 1;
  private conns = new Map<number, { kind: "wt" | "ws"; send: (data: Uint8Array) => boolean; close: () => void }>();
  private onMessage: (conn: number, bytes: Uint8Array) => void;
  private onState: (conn: number, open: boolean) => void;

  constructor(
    onMessage: (conn: number, bytes: Uint8Array) => void,
    onState: (conn: number, open: boolean) => void,
  ) {
    this.onMessage = onMessage;
    this.onState = onState;
  }

  async connect(url: string): Promise<number> {
    const id = this.nextConn++;
    const hasWt = typeof (globalThis as any).WebTransport === "function" && url.startsWith("https://");
    if (hasWt) {
      try {
        const wt = new (globalThis as any).WebTransport(url);
        await wt.ready;
        // Use a reliable ordered bidirectional stream with 4-byte LE length framing so large
        // messages are never truncated or dropped like ~1.2 KB unreliable datagrams.
        const stream = await wt.createBidirectionalStream();
        const writer = stream.writable.getWriter();
        const reader = stream.readable.getReader();
        let closed = false;
        this.conns.set(id, {
          kind: "wt",
          send: (d) => {
            if (closed) return false;
            const framed = new Uint8Array(4 + d.byteLength);
            new DataView(framed.buffer).setUint32(0, d.byteLength, true);
            framed.set(d, 4);
            writer.write(framed).catch(() => { closed = true; });
            return true;
          },
          close: () => {
            closed = true;
            try { writer.close().catch(() => {}); } catch {}
            try { wt.close(); } catch {}
          },
        });
        this.onState(id, true);
        (async () => {
          let buf = new Uint8Array(0);
          try {
            while (true) {
              const { value, done } = await reader.read();
              if (done) break;
              if (value && value.byteLength > 0) {
                const chunk = new Uint8Array(value);
                const merged = new Uint8Array(buf.byteLength + chunk.byteLength);
                merged.set(buf, 0);
                merged.set(chunk, buf.byteLength);
                buf = merged;
                while (buf.byteLength >= 4) {
                  const len = new DataView(buf.buffer, buf.byteOffset, 4).getUint32(0, true);
                  if (buf.byteLength < 4 + len) break;
                  const msg = buf.slice(4, 4 + len);
                  buf = buf.subarray(4 + len);
                  this.onMessage(id, msg);
                }
              }
            }
          } finally {
            closed = true;
            this.conns.delete(id);
            this.onState(id, false);
          }
        })();
        return id;
      } catch {
        // Fall back automatically to WebSocket.
      }
    }
    const wsUrl = url.replace(/^https:/, "wss:").replace(/^http:/, "ws:");
    const ws = new WebSocket(wsUrl);
    ws.binaryType = "arraybuffer";
    const pending: Uint8Array[] = [];
    ws.onopen = () => {
      while (pending.length > 0 && ws.readyState === WebSocket.OPEN) {
        ws.send(pending.shift()!);
      }
      this.onState(id, true);
    };
    ws.onmessage = (ev) => {
      if (ev.data instanceof ArrayBuffer) {
        this.onMessage(id, new Uint8Array(ev.data));
      }
    };
    ws.onclose = () => {
      pending.length = 0;
      this.conns.delete(id);
      this.onState(id, false);
    };
    this.conns.set(id, {
      kind: "ws",
      send: (d) => {
        if (ws.readyState === WebSocket.OPEN) {
          ws.send(d);
          return true;
        }
        if (ws.readyState === WebSocket.CONNECTING) {
          pending.push(d.slice());
          return true;
        }
        return false;
      },
      close: () => {
        pending.length = 0;
        ws.close();
      },
    });
    return id;
  }

  send(conn: number, bytes: Uint8Array): boolean {
    const c = this.conns.get(conn);
    if (!c) return false;
    return c.send(bytes);
  }

  close(conn: number): void {
    const c = this.conns.get(conn);
    if (c) {
      c.close();
      this.conns.delete(conn);
    }
  }
}

// ---- Blend & format helpers ---------------------------------------------------------------------

function blendState(name: string | undefined): GPUBlendState | undefined {
  switch (name) {
    case undefined:
    case "replace":
      return undefined;
    case "over":
      return {
        color: { srcFactor: "src-alpha", dstFactor: "one-minus-src-alpha", operation: "add" },
        alpha: { srcFactor: "one", dstFactor: "one-minus-src-alpha", operation: "add" },
      };
    case "premultiplied":
      return {
        color: { srcFactor: "one", dstFactor: "one-minus-src-alpha", operation: "add" },
        alpha: { srcFactor: "one", dstFactor: "one-minus-src-alpha", operation: "add" },
      };
    case "add":
      return {
        color: { srcFactor: "one", dstFactor: "one", operation: "add" },
        alpha: { srcFactor: "one", dstFactor: "one", operation: "add" },
      };
    case "multiply":
      return {
        color: { srcFactor: "dst", dstFactor: "zero", operation: "add" },
        alpha: { srcFactor: "dst-alpha", dstFactor: "zero", operation: "add" },
      };
    case "min":
      return {
        color: { srcFactor: "one", dstFactor: "one", operation: "min" },
        alpha: { srcFactor: "one", dstFactor: "one", operation: "min" },
      };
    case "max":
      return {
        color: { srcFactor: "one", dstFactor: "one", operation: "max" },
        alpha: { srcFactor: "one", dstFactor: "one", operation: "max" },
      };
    default:
      return undefined;
  }
}

function formatSampleType(fmt: GPUTextureFormat | undefined): GPUTextureSampleType {
  if (!fmt) return "float";
  if (fmt.endsWith("uint")) return "uint";
  if (fmt === "r32float" || fmt === "rg32float" || fmt === "rgba32float") return "unfilterable-float";
  return "float";
}

function alignTo(x: number, align: number): number {
  return Math.ceil(x / align) * align;
}

// ---- Main Browser Host --------------------------------------------------------------------------

export class WrelaBrowserHost {
  canvas: HTMLCanvasElement;
  ctx!: GPUCanvasContext;
  adapter!: GPUAdapter;
  device!: GPUDevice;
  manifest!: Manifest;
  buildBase: string;

  memory!: WebAssembly.Memory;
  instance!: WebAssembly.Instance;
  exports!: Record<string, any>;
  private cachedBuf: ArrayBufferLike | null = null;
  private u8!: Uint8Array;
  private u32!: Uint32Array;
  private f32!: Float32Array;
  private f64!: Float64Array;
  private dv!: DataView;

  private shaderSources = new Map<string, string>();
  private shaderModules = new Map<string, GPUShaderModule>();
  private bglCache = new Map<string, { bgl: GPUBindGroupLayout; pl: GPUPipelineLayout }>();
  private computePipelines: Array<GPUComputePipeline | null> = [];
  private renderPipelines: Array<Map<number | string, GPURenderPipeline>> = [];
  private renderPipeLastKey = new Int32Array(0);
  private renderPipeLastObj: Array<GPURenderPipeline | null> = [];
  private pipelineLayouts: Array<{ bgl: GPUBindGroupLayout; pl: GPUPipelineLayout } | null> = [];
  private pipeBindCaches: Array<PipeBindCache | null> = [];
  private bindGroupGen = 0;

  private buffers = new Map<number, TrackedBuf>();
  private textures = new Map<number, TrackedTex>();
  private samplers = new Map<number, GPUSampler>();
  // Saved resource descriptors so `device.lost` recovery recreates every live handle zeroed.
  private bufferDescs = new Map<number, { size: number }>();
  private textureDescs = new Map<number, {
    width: number;
    height: number;
    fmtWord: number;
    kind: number;
    depth: number;
    levels: number;
  }>();
  private samplerDescs = new Map<number, {
    filter: GPUFilterMode;
    addr: GPUAddressMode;
    cmp: GPUCompareFunction | undefined;
    mip: GPUMipmapFilterMode;
    aniso: number;
  }>();
  private pendingDestroyBuffers: GPUBuffer[] = [];
  private pendingDestroyTextures: GPUTexture[] = [];

  // Uniform & upload rings (bounded 8 MiB upload ceiling).
  private uniformBuf!: GPUBuffer;
  private uniformCap = UNIFORM_RING_START;
  private uniformData = new Uint8Array(UNIFORM_RING_START);
  private uniformU32 = new Uint32Array(this.uniformData.buffer);
  private uniformOff = 0;

  private uploadBuf!: GPUBuffer;
  private uploadCap = UPLOAD_START;
  private uploadData = new Uint8Array(UPLOAD_START);
  private uploadOff = 0;

  private debugFlagBuf!: GPUBuffer;
  private debugFlagBytes = 0;
  private encoder: GPUCommandEncoder | null = null;
  private currentLabel = "";
  private recovering = false;
  private pendingScreenConfig: { hdr: boolean; p3: boolean } | null = null;

  // Reusable zero-allocation WRCS command-pass & dispatch scratch state.
  private dynOff1 = new Uint32Array(1);
  private submitArr: [GPUCommandBuffer] = [null as any];
  private computePassDesc: GPUComputePassDescriptor = { label: "" };
  private computePassDescTimed: GPUComputePassDescriptor = { label: "", timestampWrites: undefined };
  private scratchBindWords = new Uint32Array(96);

  private passActive = false;
  private passLabel = "";
  private passColorCount = 0;
  private passColorMeta = new Uint32Array(MAX_PASS_COLORS * 4); // [handle, level, layer, load | (discard << 1)]
  private passColorClear = new Float32Array(MAX_PASS_COLORS * 4);
  private passColorAttPool: GPURenderPassColorAttachment[] = Array.from({ length: MAX_PASS_COLORS }, () => ({
    view: null as any,
    loadOp: "clear",
    storeOp: "store",
    clearValue: { r: 0, g: 0, b: 0, a: 1 },
  }));
  private passColorAtts: GPURenderPassColorAttachment[] = [];
  private passHasDepth = false;
  private passDepthHandle = 0;
  private passDepthLayer = 0;
  private passDepthLoad = 0;
  private passDepthDiscard = false;
  private passDepthClear = 1;
  private passDepthAtt: GPURenderPassDepthStencilAttachment = {
    view: null as any,
    depthLoadOp: "clear",
    depthStoreOp: "store",
    depthClearValue: 1,
  };
  private passDesc: GPURenderPassDescriptor = { label: "", colorAttachments: [] };
  private passTargetKey = -1;
  private passTargetValid = false;
  private passTargetFormats: GPUTextureFormat[] = [];

  private passOpKinds = new Uint8Array(256);
  private passOpCount = 0;
  private passInts = new Int32Array(2048);
  private passIntLen = 0;
  private passFloats = new Float32Array(256);
  private passFloatLen = 0;
  private passObjs: Array<any> = [];
  private passObjLen = 0;
  private passBindWords = new Uint32Array(4096);
  private passBindLen = 0;

  // GPU timestamp query infrastructure (for `?calibrate=1` and WRCS opcode 30 `Timed`).
  private tsQuerySet: GPUQuerySet | null = null;
  private tsResolveBuf: GPUBuffer | null = null;
  private tsReadBuf: GPUBuffer | null = null;
  private tsReadInFlight = false;
  private tsPassLabels: string[] = [];
  private tsCursor = 0;
  private pendingTimed: Array<{ req: number; label: string }> = [];
  private preparedBuilds = new Set<string>();

  // VRAM accounting (6 tags: Atlas, Substance, Index, RadianceCache, Targets, Scratch).
  vramLive = 0;
  vramPeak = 0;
  vramByTag = [0, 0, 0, 0, 0, 0];
  vramBudgetMib = 512;

  // Device capabilities, HDR/P3 screen state, epoch.
  private featureMask = 0;
  private staticLimits = new Uint32Array(18);
  private screenFormat: GPUTextureFormat = "rgba8unorm";
  private screenFmtIdx = 0;
  private screenBits = 0;
  private headroom = 1000;
  private deviceEpoch = 0;
  private supportsTransient = false;
  private uniformAlign = 256;

  // Cached canvas metrics (updated via ResizeObserver / resize to avoid per-frame layout reads).
  private canvasLeft = 0;
  private canvasTop = 0;
  private canvasCssW = 1;
  private canvasCssH = 1;
  private canvasRectDirty = true;

  // Requests, storage, net, input, audio, workers.
  private requests = new Map<number, RequestSlot>();
  private storage = new WrelaStorage();
  private net: WrelaNet;
  private inputRing = new Uint32Array(256 * 6);
  private inputHead = 0;
  private inputCount = 0;
  private payloads = new Map<string, Uint8Array>();
  private nextPayloadSerial = 1;
  private prevPadButtons: number[][] = [];
  private prevPadAxes: number[][] = [];
  private workers: Worker[] = [];
  private compiledModule: WebAssembly.Module | null = null;
  private audioInstance: WebAssembly.Instance | null = null;
  private tickInstance: WebAssembly.Instance | null = null;
  private frameFn: ((t: number, w: number, h: number) => void) | null = null;
  private audioFn: ((tid: number, task: number, ctx: number) => void) | null = null;
  private tickFn: ((tid: number, task: number, ctx: number, count: number) => void) | null = null;
  private tickTask = 0;
  private tickCtxPtr = 0;
  private tickHz = 0;
  private tickCount = 0;
  private tickNextMs = 0;
  private audioCtx: AudioContext | null = null;
  private audioSab: SharedArrayBuffer | null = null;
  private audioCtrl: Int32Array | null = null;
  private audioRing: Float32Array | null = null;
  private audioCap = 0;
  private audioMask = 0;
  private audioWriteIdx = 0;
  private audioWorkletReady = false;
  private audioTask = 0;
  private audioCtxPtr = 0;

  // Diagnostics & calibration.
  validationErrors: string[] = [];
  logs: string[] = [];
  coldCompileMs = 0;
  frameCount = 0;
  lastFrameMs = 0;
  lastRafMs = 16.67;
  private prevRafTs = 0;
  private startPerf = performance.now();
  private running = false;
  private replayState: any = null;
  private overlay: any = null;
  private calibrateMode = false;
  private calFrameTimes: number[] = [];
  private calGpuFrameTimes: number[] = [];
  private calPassUs = new Map<string, number>();
  private calWorkDoneInFlight = false;
  private frameTickMetrics = {
    fps: 60,
    frameMs: 0,
    vramLiveMib: 0,
    vramPeakMib: 0,
    vramBudgetMib: 512,
    wasmMib: 0,
    epoch: 0,
  };

  constructor(canvas: HTMLCanvasElement, buildBase = "/build/") {
    this.canvas = canvas;
    this.buildBase = buildBase.endsWith("/") ? buildBase : `${buildBase}/`;
    this.net = new WrelaNet(
      (conn, bytes) => this.pushNetMessage(conn, bytes),
      (conn, open) => this.pushInputEvent(14, 0, conn, open ? 1 : 0, 0, 0),
    );
  }

  private refreshViews(): void {
    if (this.cachedBuf !== this.memory.buffer) {
      this.cachedBuf = this.memory.buffer;
      this.u8 = new Uint8Array(this.cachedBuf);
      this.u32 = new Uint32Array(this.cachedBuf);
      this.f32 = new Float32Array(this.cachedBuf);
      this.f64 = new Float64Array(this.cachedBuf);
      this.dv = new DataView(this.cachedBuf);
    }
  }

  private trackAlloc(tag: number, bytes: number): void {
    this.vramLive += bytes;
    this.vramByTag[tag] += bytes;
    if (this.vramLive > this.vramPeak) this.vramPeak = this.vramLive;
  }

  private trackFree(tag: number, bytes: number): void {
    this.vramLive = Math.max(0, this.vramLive - bytes);
    this.vramByTag[tag] = Math.max(0, this.vramByTag[tag] - bytes);
  }

  private loadBarEl: HTMLElement | null = null;
  private loadTextEl: HTMLElement | null = null;

  private setLoadProgress(pct: number, label: string): void {
    const bar = (this.loadBarEl ||= document.getElementById("load-bar"));
    const txt = (this.loadTextEl ||= document.getElementById("load-text"));
    if (bar) bar.style.transform = `scaleX(${Math.max(0, Math.min(1, pct))})`;
    if (txt) txt.textContent = label;
  }

  async boot(): Promise<void> {
    const params = new URLSearchParams(location.search);
    this.calibrateMode = params.get("calibrate") === "1";

    // Start manifest + WGSL + streaming WASM pipeline immediately in parallel with WebGPU
    // adapter/device opening and Startup Device Calibration.
    const assetsPromise = (async () => {
      const manifestResp = await fetch(`${this.buildBase}manifest.json`);
      if (!manifestResp.ok) {
        throw new Error(`failed to fetch manifest.json: HTTP ${manifestResp.status}`);
      }
      const manifest: Manifest = await manifestResp.json();
      if (manifest.manifest_version !== MANIFEST_VERSION || manifest.stream_version !== WRCS_VERSION) {
        throw new Error(
          `ABI mismatch: manifest=${manifest.manifest_version}/${manifest.stream_version} expected=${MANIFEST_VERSION}/${WRCS_VERSION}`,
        );
      }
      const uniqueShaders = [...new Set(manifest.pipelines.map((p) => p.shader))];
      const wasmPromise = (async (): Promise<WebAssembly.Module> => {
        const wasmUrl = `${this.buildBase}${manifest.wasm}`;
        const r = await fetch(wasmUrl);
        if (!r.ok) throw new Error(`failed to fetch ${manifest.wasm}: HTTP ${r.status}`);
        const ct = r.headers.get("content-type") || "";
        if (typeof WebAssembly.compileStreaming === "function" && ct.includes("application/wasm")) {
          return WebAssembly.compileStreaming(r);
        }
        return WebAssembly.compile(await r.arrayBuffer());
      })();
      const shaderTexts = await Promise.all(
        uniqueShaders.map(async (name) => {
          const r = await fetch(`${this.buildBase}${name}`);
          if (!r.ok) throw new Error(`failed to fetch ${name}: HTTP ${r.status}`);
          return [name, await r.text()] as const;
        }),
      );
      return { manifest, shaderTexts, wasmPromise };
    })();
    assetsPromise.catch(() => {});

    // Lazy-load replay codec only when URL contains a replay payload (#replay=... or ?replay=...).
    if (location.href.includes("replay=")) {
      const { parseReplayUrl } = await import("./ui/replay.js");
      this.replayState = parseReplayUrl(location.href);
    } else {
      this.replayState = null;
    }

    // Mount controller-first HTML/CSS/SVG UI overlay immediately so HUD & loading bar are responsive.
    this.overlay = mountOverlay({
      host: this,
      replay: this.replayState,
      onReplayShare: async (state: any) => {
        const { encodeReplayUrl } = await import("./ui/replay.js");
        return encodeReplayUrl(state);
      },
      onInputEvent: (kind: number, mods: number, a: number, b: number, c: number, d: number) =>
        this.pushInputEvent(kind, mods, a, b, c, d),
    });

    this.setLoadProgress(0.15, "Opening WebGPU & loading shaders…");
    const [, assets] = await Promise.all([this.openDevice(), assetsPromise]);
    this.manifest = assets.manifest;
    this.ensureDebugFlagBuf();
    for (const [name, src] of assets.shaderTexts) this.shaderSources.set(name, src);

    this.setLoadProgress(0.55, `Compiling ${assets.shaderTexts.length} WGSL modules & pipelines…`);
    const tCompile0 = performance.now();
    const [, compiledWasm] = await Promise.all([this.compileAllPipelines(), assets.wasmPromise]);
    this.coldCompileMs = performance.now() - tCompile0;

    this.setLoadProgress(0.85, "Instantiating WASM engine…");
    await this.instantiateWasm(compiledWasm);

    this.installInputListeners();
    this.setLoadProgress(1.0, "Ready");
    const loader = document.getElementById("loader");
    if (loader) loader.classList.add("hidden");

    (window as any).__wrelaHost = this;
    this.startLoop();
  }

  private async openDevice(): Promise<void> {
    if (!navigator.gpu) {
      throw new Error("WebGPU (navigator.gpu) is unavailable in this browser");
    }
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" });
    if (!adapter) {
      throw new Error("navigator.gpu.requestAdapter() returned null");
    }
    this.adapter = adapter;

    const params = new URLSearchParams(location.search);
    const coreOnly = params.get("core") === "1";

    const wantedFeatures: GPUFeatureName[] = [];
    if (!coreOnly) {
      for (const f of FEATURES) {
        if (adapter.features.has(f as GPUFeatureName)) {
          wantedFeatures.push(f as GPUFeatureName);
        }
      }
    }

    const reqLimits: Record<string, number> = {};
    if (!coreOnly) {
      reqLimits.maxBufferSize = Math.min(adapter.limits.maxBufferSize, 1024 * 1024 * 1024);
      reqLimits.maxStorageBufferBindingSize = Math.min(
        adapter.limits.maxStorageBufferBindingSize,
        256 * 1024 * 1024,
      );
      reqLimits.maxStorageBuffersPerShaderStage = Math.min(
        adapter.limits.maxStorageBuffersPerShaderStage,
        8,
      );
    }

    this.device = await adapter.requestDevice({
      requiredFeatures: wantedFeatures,
      requiredLimits: reqLimits,
    });

    this.device.addEventListener("uncapturederror", (ev: any) => {
      const msg = ev?.error?.message || String(ev?.error || "unknown WebGPU error");
      this.validationErrors.push(msg);
      console.error("[wrela-webgpu]", msg);
    });

    this.device.lost.then((info) => {
      console.warn(`[wrela-webgpu] device.lost (${info.reason}): ${info.message}`);
      if (info.reason !== "destroyed" || (this as any)._testingLoss) {
        this.recoverDevice().catch((e) => console.error("[wrela-webgpu] recovery failed:", e));
      }
    });

    // Feature bitmask matching wrela_abi::FEATURES.
    let mask = 0;
    for (let i = 0; i < FEATURES.length; i++) {
      if (this.device.features.has(FEATURES[i] as GPUFeatureName)) {
        mask |= 1 << i;
      }
    }
    this.featureMask = mask;
    this.uniformAlign = Math.max(
      this.device.limits.minUniformBufferOffsetAlignment || 256,
      this.device.limits.minStorageBufferOffsetAlignment || 256,
    );
    const l = this.device.limits;
    const hasSubgroups = (mask & (1 << 1)) !== 0;
    const sl = this.staticLimits;
    sl[0] = clamp32(l.maxTextureDimension2D);
    sl[1] = clamp32(Math.min(l.maxBufferSize, l.maxStorageBufferBindingSize));
    sl[2] = clamp32(l.maxStorageBuffersPerShaderStage);
    sl[3] = clamp32(l.maxUniformBufferBindingSize);
    sl[4] = clamp32(l.maxComputeWorkgroupStorageSize);
    sl[5] = clamp32(l.maxComputeInvocationsPerWorkgroup);
    sl[6] = clamp32(l.maxComputeWorkgroupSizeX);
    sl[7] = clamp32(l.maxComputeWorkgroupSizeY);
    sl[8] = clamp32(l.maxComputeWorkgroupSizeZ);
    sl[9] = clamp32(l.maxComputeWorkgroupsPerDimension);
    sl[10] = mask >>> 0;
    sl[11] = hasSubgroups ? ((this.adapter.info as any)?.subgroupMinSize || 32) : 0;
    sl[12] = hasSubgroups ? ((this.adapter.info as any)?.subgroupMaxSize || 32) : 0;
    sl[13] = STEP_WORK;
    sl[17] = LANE_WORK;

    // Deterministic Startup Device Calibration (`t = 0 ms` capability tier + 1-shot <= 50 ms
    // `onSubmittedWorkDone` workgroup/scale micro-probe cached per adapter signature; zero
    // `timestamp-query` required, works identically on Chrome, Safari, and Firefox).
    const cal = await this.runStartupCalibration(adapter, params);
    this.vramBudgetMib = cal.vramBudgetMib;
    (window as any).__wrelaCal = cal;

    this.supportsTransient = typeof (GPUTextureUsage as any).TRANSIENT_ATTACHMENT === "number";

    const ctx = this.canvas.getContext("webgpu");
    if (!ctx) throw new Error("canvas.getContext('webgpu') returned null");
    this.ctx = ctx;
    this.configureCanvas(false, false);

    // Rings & debug flag buffer.
    this.uniformBuf = this.device.createBuffer({
      label: "uniform ring",
      size: this.uniformCap,
      usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
    });
    this.uploadBuf = this.device.createBuffer({
      label: "upload ring",
      size: this.uploadCap,
      usage: GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
    });
    this.trackAlloc(5, this.uniformCap + this.uploadCap);
    this.debugFlagBytes = 0;
    this.ensureDebugFlagBuf();

    // Timestamp query pool when `timestamp-query` is supported.
    this.tsQuerySet = null;
    this.tsResolveBuf = null;
    this.tsReadBuf = null;
    this.tsReadInFlight = false;
    this.tsPassLabels = [];
    this.tsCursor = 0;
    if (this.device.features.has("timestamp-query")) {
      const cap = 256;
      this.tsQuerySet = this.device.createQuerySet({ type: "timestamp", count: cap });
      this.tsResolveBuf = this.device.createBuffer({
        label: "ts resolve",
        size: cap * 8,
        usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC,
      });
      this.tsReadBuf = this.device.createBuffer({
        label: "ts read",
        size: cap * 8,
        usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
      });
    }
  }

  private async runStartupCalibration(
    adapter: GPUAdapter,
    params: URLSearchParams,
  ): Promise<{
    tier: "low_ram" | "balanced" | "desktop";
    vramBudgetMib: number;
    wasmBudgetMib: number;
    workgroupShape: "8x8" | "16x4";
    initialScale: number;
    probeMs: number;
    cached: boolean;
    signature: string;
  }> {
    const devMem = typeof (navigator as any).deviceMemory === "number" ? (navigator as any).deviceMemory : 8;
    const dpr = Math.min(3, Math.max(1, window.devicePixelRatio || 1));
    const hasF16 = this.device.features.has("shader-f16");
    const hasSubgroups = this.device.features.has("subgroups");
    const maxBuf = this.device.limits.maxBufferSize || 256 * 1024 * 1024;
    const info: any = (adapter as any).info || {};
    const signature = [
      info.vendor || "gpu",
      info.architecture || "arch",
      info.device || "dev",
      Math.round(maxBuf / (1024 * 1024)),
      hasF16 ? "f16" : "f32",
      hasSubgroups ? "sg" : "nosg",
      devMem,
      dpr.toFixed(1),
    ].join("|");

    let tier: "low_ram" | "balanced" | "desktop" = "desktop";
    let vramBudgetMib = 180;
    let wasmBudgetMib = 24;
    if (maxBuf <= 256 * 1024 * 1024 || devMem <= 4) {
      tier = "low_ram";
      vramBudgetMib = 65;
      wasmBudgetMib = 16;
    } else if (devMem <= 8 || !hasF16) {
      tier = "balanced";
      vramBudgetMib = 110;
      wasmBudgetMib = 20;
    }
    const envVram = Number(params.get("vram"));
    if (Number.isFinite(envVram) && envVram >= 48) {
      vramBudgetMib = Math.floor(envVram);
    }

    const cacheKey = `wrela_device_cal_v1:${signature}`;
    if (params.get("recalibrate") !== "1") {
      try {
        const raw = localStorage.getItem(cacheKey);
        if (raw) {
          const saved = JSON.parse(raw);
          if (saved && (saved.workgroupShape === "8x8" || saved.workgroupShape === "16x4")) {
            return {
              tier,
              vramBudgetMib,
              wasmBudgetMib,
              workgroupShape: saved.workgroupShape,
              initialScale: Number(saved.initialScale) || 1.0,
              probeMs: 0,
              cached: true,
              signature,
            };
          }
        }
      } catch {
        // Ignore storage errors in private browsing.
      }
    }

    // 1-shot <= 50 ms micro-probe using queue.onSubmittedWorkDone() (no timestamp-query needed).
    const t0 = performance.now();
    let workgroupShape: "8x8" | "16x4" = "8x8";
    let initialScale = tier === "low_ram" ? 0.75 : tier === "balanced" ? 0.85 : 1.0;
    try {
      // Compile both 8x8 and 16x4 probe entry points from a single WGSL module & shared layout
      // in parallel to cut startup calibration compile overhead roughly in half.
      const probeBuf = this.device.createBuffer({
        size: 64 * 64 * 4,
        usage: GPUBufferUsage.STORAGE,
      });
      const bgl = this.device.createBindGroupLayout({
        entries: [{ binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } }],
      });
      const pl = this.device.createPipelineLayout({ bindGroupLayouts: [bgl] });
      const bg = this.device.createBindGroup({
        layout: bgl,
        entries: [{ binding: 0, resource: { buffer: probeBuf } }],
      });
      const mod = this.device.createShaderModule({
        code: `@group(0) @binding(0) var<storage, read_write> out: array<f32>;
fn probe_work(id: vec3<u32>) {
  if (id.x >= 64u || id.y >= 64u) { return; }
  var x = f32(id.x) * 0.015625; var y = f32(id.y) * 0.015625;
  for (var i = 0u; i < 24u; i = i + 1u) { x = sin(x + y) * 0.5 + x; y = cos(y - x) * 0.5 + y; }
  out[id.y * 64u + id.x] = x + y;
}
@compute @workgroup_size(8, 8, 1) fn p8(@builtin(global_invocation_id) id: vec3<u32>) { probe_work(id); }
@compute @workgroup_size(16, 4, 1) fn p16(@builtin(global_invocation_id) id: vec3<u32>) { probe_work(id); }`,
      });
      const [pipe8, pipe16] = await Promise.all([
        this.device.createComputePipelineAsync({ layout: pl, compute: { module: mod, entryPoint: "p8" } }),
        this.device.createComputePipelineAsync({ layout: pl, compute: { module: mod, entryPoint: "p16" } }),
      ]);
      const dispatchProbe = async (pipe: GPUComputePipeline, gx: number, gy: number): Promise<number> => {
        const tp0 = performance.now();
        const enc = this.device.createCommandEncoder();
        const pass = enc.beginComputePass();
        pass.setPipeline(pipe);
        pass.setBindGroup(0, bg);
        pass.dispatchWorkgroups(gx, gy, 1);
        pass.end();
        this.device.queue.submit([enc.finish()]);
        await this.device.queue.onSubmittedWorkDone();
        return performance.now() - tp0;
      };
      const ms8x8 = await dispatchProbe(pipe8, 8, 8);
      const ms16x4 = performance.now() - t0 < 35 ? await dispatchProbe(pipe16, 4, 16) : ms8x8 + 1.0;
      probeBuf.destroy();
      workgroupShape = ms16x4 < ms8x8 ? "16x4" : "8x8";
      const bestMs = Math.min(ms8x8, ms16x4);
      if (bestMs > 12.0) initialScale = 0.75;
      else if (bestMs > 5.0) initialScale = 0.85;
      else initialScale = dpr > 1.5 && tier !== "desktop" ? 0.85 : 1.0;
    } catch {
      // Fall back cleanly to static capability defaults on software/restricted devices.
    }
    const probeMs = Math.round((performance.now() - t0) * 10) / 10;
    try {
      localStorage.setItem(cacheKey, JSON.stringify({ workgroupShape, initialScale }));
    } catch {
      // Ignore quota errors.
    }
    return {
      tier,
      vramBudgetMib,
      wasmBudgetMib,
      workgroupShape,
      initialScale,
      probeMs,
      cached: false,
      signature,
    };
  }

  private ensureDebugFlagBuf(): void {
    const tally = Math.max(1, this.manifest?.tally_words || 1);
    const words = tally > 1 ? tally + DRAWN_MOST * DRAWN_WORDS : tally;
    const needBytes = words * 4;
    if (this.debugFlagBytes === needBytes && this.debugFlagBuf) return;
    if (this.debugFlagBytes > 0 && this.debugFlagBuf) {
      this.trackFree(5, this.debugFlagBytes);
      this.pendingDestroyBuffers.push(this.debugFlagBuf);
      this.bindGroupGen++;
    }
    this.debugFlagBuf = this.device.createBuffer({
      label: "debug flag",
      size: needBytes,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
    });
    this.debugFlagBytes = needBytes;
    this.trackAlloc(5, needBytes);
  }

  private configureCanvas(wantHdr: boolean, wantP3: boolean): void {
    let format: GPUTextureFormat = "rgba8unorm";
    let colorSpace: PredefinedColorSpace = "srgb";
    let toneMapping: any = { mode: "standard" };
    let hdrOn = false;
    let p3On = false;

    if (wantHdr && window.matchMedia?.("(dynamic-range: high)").matches) {
      format = "rgba16float";
      toneMapping = { mode: "extended" };
      hdrOn = true;
      this.headroom = 2000;
    } else {
      this.headroom = 1000;
    }
    if (wantP3 && window.matchMedia?.("(color-gamut: p3)").matches) {
      colorSpace = "display-p3";
      p3On = true;
    }
    try {
      this.ctx.configure({
        device: this.device,
        format,
        colorSpace,
        toneMapping,
        alphaMode: "premultiplied",
        usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
      } as GPUCanvasConfiguration);
      this.screenFormat = format;
      this.screenFmtIdx = FORMAT_INDEX_MAP.get(format) ?? -1;
      this.screenBits = (hdrOn ? 1 : 0) | (p3On ? 2 : 0);
    } catch {
      this.ctx.configure({
        device: this.device,
        format: "rgba8unorm",
        alphaMode: "premultiplied",
        usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
      });
      this.screenFormat = "rgba8unorm";
      this.screenFmtIdx = 0;
      this.screenBits = 0;
      this.headroom = 1000;
    }
  }

  private createBufferHandle(handle: number, size: number): void {
    const alloc = Math.max(4, alignTo(size, 4));
    const raw = this.device.createBuffer({
      label: `buf ${handle}`,
      size: alloc,
      usage:
        GPUBufferUsage.STORAGE |
        GPUBufferUsage.INDEX |
        GPUBufferUsage.INDIRECT |
        GPUBufferUsage.COPY_SRC |
        GPUBufferUsage.COPY_DST,
    });
    const tag = alloc >= 1 << 20 ? 2 : 5;
    this.buffers.set(handle, { raw, size, bytes: alloc, tag });
    this.bufferDescs.set(handle, { size });
    this.trackAlloc(tag, alloc);
  }

  private createTextureHandle(
    handle: number,
    width: number,
    height: number,
    fmtWord: number,
    kind: number,
    depth: number,
    levels: number,
  ): void {
    const writable = (fmtWord & TEX_WRITABLE) !== 0;
    const transient = (fmtWord & TEX_TRANSIENT) !== 0;
    const fmtIdx = fmtWord & 0xffff;
    const format = TEXTURE_FORMATS[fmtIdx] || "rgba8unorm";
    const isDepth = format === "depth32float";
    const isCompressed = format.startsWith("bc") || format.startsWith("etc") || format.startsWith("astc");
    const dim: GPUTextureDimension = kind === 1 ? "3d" : "2d";

    let usage: number;
    if (transient) {
      usage = GPUTextureUsage.RENDER_ATTACHMENT | (this.supportsTransient ? (GPUTextureUsage as any).TRANSIENT_ATTACHMENT : 0);
    } else {
      usage = GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_SRC | (isDepth ? 0 : GPUTextureUsage.COPY_DST);
      const canRender =
        dim === "2d" &&
        !isCompressed &&
        (format !== "rg11b10ufloat" || this.device.features.has("rg11b10ufloat-renderable"));
      if (canRender) {
        usage |= GPUTextureUsage.RENDER_ATTACHMENT;
      }
      if (writable && !isDepth) usage |= GPUTextureUsage.STORAGE_BINDING;
    }
    const raw = this.device.createTexture({
      label: `tex ${handle}`,
      size: { width, height, depthOrArrayLayers: depth },
      mipLevelCount: levels,
      dimension: dim,
      format,
      usage,
    });
    const [block, bpb] = FORMAT_BLOCK[fmtIdx] || [1, 4];
    const bytes = transient ? 0 : Math.ceil(width / block) * Math.ceil(height / block) * depth * bpb;
    const tag = kind === 1 ? (format === "r16float" ? 0 : format === "rgba8unorm" ? 1 : 3) : 4;
    this.textures.set(handle, { raw, width, height, depth, levels, format, fmtIdx, kind, writable, transient, bytes, tag, defaultView: null, views: new Map() });
    this.textureDescs.set(handle, { width, height, fmtWord, kind, depth, levels });
    this.trackAlloc(tag, bytes);
  }

  private createSamplerHandle(
    handle: number,
    filter: GPUFilterMode,
    addr: GPUAddressMode,
    cmp: GPUCompareFunction | undefined,
    mip: GPUMipmapFilterMode,
    aniso: number,
  ): void {
    this.samplers.set(
      handle,
      this.device.createSampler({
        magFilter: filter,
        minFilter: filter,
        mipmapFilter: mip,
        addressModeU: addr,
        addressModeV: addr,
        addressModeW: addr,
        compare: cmp,
        maxAnisotropy: filter === "linear" && mip === "linear" ? aniso : 1,
      }),
    );
    this.samplerDescs.set(handle, { filter, addr, cmp, mip, aniso });
  }

  private async recoverDevice(): Promise<void> {
    if (this.recovering) return;
    this.recovering = true;
    try {
      // Discard any stale in-flight encoding / deferred destroys from the lost device.
      this.encoder = null;
      this.resetPassState();
      this.pendingDestroyBuffers.length = 0;
      this.pendingDestroyTextures.length = 0;
      this.uniformOff = 0;
      this.uploadOff = 0;
      this.bindGroupGen += 1;
      this.deviceEpoch += 1;
      this.buffers.clear();
      this.textures.clear();
      this.samplers.clear();
      this.shaderModules.clear();
      this.bglCache.clear();
      this.vramLive = 0;
      this.vramByTag.fill(0);
      await this.openDevice();
      await this.compileAllPipelines();

      // Recreate every live handle zeroed at its exact handle ID (ABI device-loss contract).
      for (const [h, d] of this.bufferDescs) {
        this.createBufferHandle(h, d.size);
      }
      for (const [h, d] of this.textureDescs) {
        this.createTextureHandle(h, d.width, d.height, d.fmtWord, d.kind, d.depth, d.levels);
      }
      for (const [h, d] of this.samplerDescs) {
        this.createSamplerHandle(h, d.filter, d.addr, d.cmp, d.mip, d.aniso);
      }
    } finally {
      this.recovering = false;
    }
  }

  async triggerSyntheticDeviceLoss(): Promise<number> {
    (this as any)._testingLoss = true;
    const before = this.deviceEpoch;
    this.device.destroy();
    const deadline = performance.now() + 3000;
    while ((this.deviceEpoch === before || this.recovering) && performance.now() < deadline) {
      await new Promise((r) => setTimeout(r, 20));
    }
    (this as any)._testingLoss = false;
    return this.deviceEpoch;
  }

  private getOrCreateModule(shaderName: string): GPUShaderModule {
    let mod = this.shaderModules.get(shaderName);
    if (!mod) {
      const code = this.shaderSources.get(shaderName) || "";
      mod = this.device.createShaderModule({ label: shaderName, code });
      this.shaderModules.set(shaderName, mod);
    }
    return mod;
  }

  private getOrCreateLayout(p: ManifestPipeline): { bgl: GPUBindGroupLayout; pl: GPUPipelineLayout } {
    const entries: GPUBindGroupLayoutEntry[] = [];
    const vis =
      p.kind === "compute"
        ? GPUShaderStage.COMPUTE
        : GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT;

    if (p.uniform) {
      entries.push({
        binding: p.uniform.binding,
        visibility: vis,
        buffer: {
          type: p.uniform.space === "storage" ? "read-only-storage" : "uniform",
          hasDynamicOffset: true,
        },
      });
    }
    for (const b of p.bindings) {
      const bVis =
        p.kind === "compute"
          ? GPUShaderStage.COMPUTE
          : b.stage === "vertex"
            ? GPUShaderStage.VERTEX
            : b.stage === "fragment"
              ? GPUShaderStage.FRAGMENT
              : GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT;
      switch (b.kind) {
        case "read":
          entries.push({ binding: b.binding, visibility: bVis, buffer: { type: "read-only-storage" } });
          break;
        case "read_write":
          entries.push({
            binding: b.binding,
            visibility: p.kind === "compute" ? GPUShaderStage.COMPUTE : GPUShaderStage.FRAGMENT,
            buffer: { type: "storage" },
          });
          break;
        case "texture":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: formatSampleType(b.format), viewDimension: "2d" } });
          break;
        case "texture_3d":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: formatSampleType(b.format), viewDimension: "3d" } });
          break;
        case "texture_2d_array":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: formatSampleType(b.format), viewDimension: "2d-array" } });
          break;
        case "texture_cube":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: formatSampleType(b.format), viewDimension: "cube" } });
          break;
        case "depth_texture":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: "depth", viewDimension: "2d" } });
          break;
        case "depth_texture_2d_array":
          entries.push({ binding: b.binding, visibility: bVis, texture: { sampleType: "depth", viewDimension: "2d-array" } });
          break;
        case "sampler":
          entries.push({ binding: b.binding, visibility: bVis, sampler: { type: "filtering" } });
          break;
        case "comparison_sampler":
          entries.push({ binding: b.binding, visibility: bVis, sampler: { type: "comparison" } });
          break;
        case "non_filtering_sampler":
          entries.push({ binding: b.binding, visibility: bVis, sampler: { type: "non-filtering" } });
          break;
        case "storage_texture":
          entries.push({ binding: b.binding, visibility: bVis, storageTexture: { access: "write-only", format: b.format!, viewDimension: "2d" } });
          break;
        case "storage_texture_3d":
          entries.push({ binding: b.binding, visibility: bVis, storageTexture: { access: "write-only", format: b.format!, viewDimension: "3d" } });
          break;
        case "storage_texture_2d_array":
          entries.push({ binding: b.binding, visibility: bVis, storageTexture: { access: "write-only", format: b.format!, viewDimension: "2d-array" } });
          break;
      }
    }
    if (p.debug_flag !== undefined) {
      entries.push({
        binding: p.debug_flag,
        visibility: p.kind === "compute" ? GPUShaderStage.COMPUTE : GPUShaderStage.FRAGMENT,
        buffer: { type: "storage" },
      });
    }
    const key = JSON.stringify(entries);
    let cached = this.bglCache.get(key);
    if (!cached) {
      const bgl = this.device.createBindGroupLayout({ entries });
      const pl = this.device.createPipelineLayout({ bindGroupLayouts: [bgl] });
      cached = { bgl, pl };
      this.bglCache.set(key, cached);
    }
    return cached;
  }

  private pipelineSupported(p: ManifestPipeline): boolean {
    if (!p.requires || p.requires.length === 0) return true;
    return p.requires.every((r) => this.device.features.has(r as GPUFeatureName));
  }

  private async compileAllPipelines(): Promise<void> {
    const n = this.manifest.pipelines.length;
    this.computePipelines = new Array(n).fill(null);
    this.renderPipelines = Array.from({ length: n }, () => new Map());
    this.renderPipeLastKey = new Int32Array(n).fill(-2);
    this.renderPipeLastObj = new Array(n).fill(null);
    this.pipelineLayouts = new Array(n).fill(null);
    this.pipeBindCaches = new Array(n).fill(null);

    // Parse & validate all unique WGSL modules (<= 6 modules) up front so any WGSL/Tint issue
    // surfaces immediately on boot, while individual pipelines compile lazily on first use
    // (or eagerly for tier-0 when `?eager=1` is requested).
    for (const shaderName of this.shaderSources.keys()) {
      this.getOrCreateModule(shaderName);
    }
    const eager = new URLSearchParams(location.search).get("eager") === "1";
    const tasks: Array<Promise<void>> = [];
    for (let i = 0; i < n; i++) {
      const p = this.manifest.pipelines[i];
      if (!this.pipelineSupported(p)) continue;
      this.pipelineLayouts[i] = this.getOrCreateLayout(p);
      const compiled: CompiledBinding[] = p.bindings.map((mb) => {
        let kind = BIND_TEX;
        let dimIdx = DIM_2D;
        let storage = false;
        if (mb.kind === "read" || mb.kind === "read_write") {
          kind = BIND_BUF;
        } else if (mb.kind.includes("sampler")) {
          kind = BIND_SAMP;
        } else {
          dimIdx = mb.kind.includes("3d")
            ? DIM_3D
            : mb.kind.includes("array")
              ? DIM_2D_ARRAY
              : mb.kind.includes("cube")
                ? DIM_CUBE
                : DIM_2D;
          storage = mb.kind.startsWith("storage_");
        }
        return { binding: mb.binding, kind, dimIdx, storage };
      });
      const stride = compiled.length * 3;
      const initCap = 4;
      this.pipeBindCaches[i] = {
        gen: -1,
        stride,
        count: 0,
        cap: initCap,
        cursor: 0,
        words: new Uint32Array(initCap * Math.max(1, stride)),
        groups: new Array(initCap),
        compiled,
        hasUniform: Boolean(p.uniform),
        uniformBinding: p.uniform ? p.uniform.binding : 0,
        uniformSize: p.uniform ? p.uniform.size : 0,
        debugFlagBinding: p.debug_flag !== undefined ? p.debug_flag : -1,
      };
      if (eager && !p.conditional) {
        const mod = this.getOrCreateModule(p.shader);
        const layout = this.pipelineLayouts[i]!;
        if (p.kind === "compute") {
          tasks.push(
            this.device
              .createComputePipelineAsync({
                label: p.name,
                layout: layout.pl,
                compute: {
                  module: mod,
                  entryPoint: p.entry!,
                  ...(p.overrides ? { constants: p.overrides } : {}),
                },
              })
              .then((cp) => {
                this.computePipelines[i] = cp;
              }),
          );
        } else {
          for (const t of p.targets || []) {
            const colors = t.screen ? [this.screenFormat] : t.colors;
            const numKey = encodeTargetKeyFromFormats(colors, t.depth);
            const tKey = `${colors.join(",")}|${t.depth ? 1 : 0}`;
            const mapKey = numKey >= 0 ? numKey : tKey;
            tasks.push(
              this.device.createRenderPipelineAsync(this.makeRenderPipelineDesc(p, mod, layout.pl, colors, t.depth, tKey)).then((rp) => {
                this.renderPipelines[i].set(mapKey, rp);
              }),
            );
          }
        }
      }
    }
    if (tasks.length > 0) await Promise.all(tasks);
  }

  private makeRenderPipelineDesc(
    p: ManifestPipeline,
    mod: GPUShaderModule,
    pl: GPUPipelineLayout,
    colors: GPUTextureFormat[],
    hasDepth: boolean,
    tKey: string,
  ): GPURenderPipelineDescriptor {
    const colorTargets: GPUColorTargetState[] = colors.map((fmt, idx) => ({
      format: fmt,
      blend: blendState(p.blends?.[idx]),
    }));
    const ov = p.overrides ? { constants: p.overrides } : {};
    const desc: GPURenderPipelineDescriptor = {
      label: `${p.name}:${tKey}`,
      layout: pl,
      vertex: { module: mod, entryPoint: p.vertex_entry!, ...ov },
      fragment: { module: mod, entryPoint: p.fragment_entry!, targets: colorTargets, ...ov },
      primitive: { topology: "triangle-list", cullMode: p.cull || "none" },
    };
    if (hasDepth) {
      desc.depthStencil = {
        format: "depth32float",
        depthCompare: p.depth?.compare || "less",
        depthWriteEnabled: p.depth?.write ?? true,
        depthBias: p.depth_bias?.constant || 0,
        depthBiasSlopeScale: p.depth_bias?.slope_scale || 0,
        depthBiasClamp: p.depth_bias?.clamp || 0,
      };
    }
    return desc;
  }

  private ensureComputePipeline(pipeIdx: number): GPUComputePipeline | null {
    let cp = this.computePipelines[pipeIdx];
    if (cp) return cp;
    const p = this.manifest.pipelines[pipeIdx];
    const layout = this.pipelineLayouts[pipeIdx];
    if (!p || !layout || p.kind !== "compute") return null;
    cp = this.device.createComputePipeline({
      label: p.name,
      layout: layout.pl,
      compute: {
        module: this.getOrCreateModule(p.shader),
        entryPoint: p.entry!,
        ...(p.overrides ? { constants: p.overrides } : {}),
      },
    });
    this.computePipelines[pipeIdx] = cp;
    return cp;
  }

  private async instantiateWasm(compiled: WebAssembly.Module): Promise<void> {
    const memSpec = this.manifest.wasm_abi?.memory || { initial: 256, maximum: 16384, shared: true };
    const wantShared = Boolean(memSpec.shared);
    const canShare = Boolean(typeof SharedArrayBuffer !== "undefined" && self.crossOriginIsolated);
    if (wantShared && !canShare) {
      throw new Error(
        "Cross-Origin Isolation (COOP: same-origin, COEP: require-corp) is required for shared WebAssembly memory",
      );
    }
    this.memory = new WebAssembly.Memory({
      initial: memSpec.initial,
      maximum: memSpec.maximum ?? 16384,
      shared: wantShared,
    });
    this.refreshViews();

    // Mark window-thread IDs (0 = MAIN, 1 = TICK, 2 = AUDIO) in PAR_NO_WAIT_MASK so they never
    // invoke `memory.atomic.wait` on the browser main thread (W3C HTML spec forbids blocking waits
    // on window threads while Web Workers still use `memory.atomic.wait` normally).
    if (wantShared) {
      Atomics.store(new Int32Array(this.memory.buffer), PAR_NO_WAIT_MASK >> 2, 0b111);
    } else {
      this.dv.setUint32(PAR_NO_WAIT_MASK, 0b111, true);
    }

    const baseImports = (allowGpu: boolean): WebAssembly.Imports => ({
      wrela: {
        memory: this.memory,
        submit: allowGpu
          ? (ptr: number, len: number) => this.handleSubmit(ptr >>> 0, len >>> 0)
          : () => {},
        request_status: allowGpu
          ? (id: number) => this.handleRequestStatus(id >>> 0)
          : () => REQUEST_FAILED,
        request_take: allowGpu
          ? (id: number, ptr: number) => this.handleRequestTake(id >>> 0, ptr >>> 0)
          : () => {},
        limit: (idx: number) => this.handleLimit(idx >>> 0),
        audio: allowGpu
          ? (task: number, ctx: number) => this.handleStartAudio(task >>> 0, ctx >>> 0)
          : () => {},
        input: allowGpu
          ? (ptr: number, cap: number) => this.handleDrainInput(ptr >>> 0, cap >>> 0)
          : () => 0,
        payload: (lo: number, hi: number, ptr: number, cap: number) =>
          this.handlePayload(lo >>> 0, hi >>> 0, ptr >>> 0, cap >>> 0),
        tick: allowGpu
          ? (task: number, ctx: number, hz: number) =>
              this.handleStartTick(task >>> 0, ctx >>> 0, hz >>> 0)
          : () => {},
        keep: (_ptr: number, _len: number) => {},
        kept: (_ptr: number, _cap: number) => 0,
        clock: (ptr: number) => {
          this.refreshViews();
          this.dv.setFloat64(ptr >>> 0, (performance.now() - this.startPerf) * 0.001, true);
        },
        print: (ptr: number, len: number) => {
          this.refreshViews();
          const line = decodeWasmStr(this.u8, ptr >>> 0, len >>> 0);
          this.logs.push(line);
          if (this.logs.length > 512) this.logs.shift();
          console.log(`[wrela] ${line}`);
        },
        phase: (_ptr: number, _len: number) => {},
      },
    });

    this.compiledModule = compiled;
    this.instance = await WebAssembly.instantiate(compiled, baseImports(true));
    this.exports = this.instance.exports as Record<string, any>;
    this.frameFn = typeof this.exports.frame === "function" ? this.exports.frame : null;

    // Dedicated WASM instances for THREAD_AUDIO (2) and THREAD_TICK (1) sharing linear memory so
    // their shadow stacks & globals never collide with THREAD_MAIN (0); instantiate in parallel.
    const wantAudio = typeof this.exports.__audio === "function";
    const wantTick = typeof this.exports.__tick === "function";
    if (wantAudio || wantTick) {
      const [audioInst, tickInst] = await Promise.all([
        wantAudio ? WebAssembly.instantiate(compiled, baseImports(false)) : null,
        wantTick ? WebAssembly.instantiate(compiled, baseImports(false)) : null,
      ]);
      if (audioInst) {
        this.audioInstance = audioInst;
        const fn = (audioInst.exports as Record<string, any>).__audio;
        this.audioFn = typeof fn === "function" ? fn : null;
      }
      if (tickInst) {
        this.tickInstance = tickInst;
        const fn = (tickInst.exports as Record<string, any>).__tick;
        this.tickFn = typeof fn === "function" ? fn : null;
      }
    }

    // Spawn Web Worker pool for `std::par` when shared memory + `__worker` export exist.
    if (wantShared && typeof this.exports.__worker === "function") {
      const nWorkers = Math.max(0, Math.min((navigator.hardwareConcurrency || 4) - 1, 8));
      this.refreshViews();
      Atomics.store(new Int32Array(this.memory.buffer), PAR_HELPERS >> 2, nWorkers);
      const limitsSnapshot: number[] = [];
      for (let i = 0; i <= 18; i++) limitsSnapshot.push(this.handleLimit(i));
      const kernelWorks = this.manifest.pipelines.map((p) => {
        const w = p.work?.[0];
        return typeof w === "number" && Number.isFinite(w) ? Math.min(0xffff_ffff, Math.floor(w)) : 0xffff_ffff;
      });
      const startEpochMs = performance.timeOrigin + this.startPerf;
      for (let i = 0; i < nWorkers; i++) {
        const w = new Worker("/worker.js", { type: "module" });
        w.postMessage({
          module: compiled,
          memory: this.memory,
          threadId: 3 + i,
          startEpochMs,
          limits: limitsSnapshot,
          kernelWorks,
        });
        this.workers.push(w);
      }
    }

    if (typeof this.exports.init === "function") {
      this.exports.init();
    }
  }

  private handleLimit(idx: number): number {
    if (idx >= KERNEL_WORK_LIMIT) {
      const pIdx = idx - KERNEL_WORK_LIMIT;
      const w = this.manifest?.pipelines?.[pIdx]?.work?.[0];
      return typeof w === "number" && Number.isFinite(w) ? clamp32(w) : 0xffff_ffff;
    }
    if (idx <= 13 || idx === 17) return this.staticLimits[idx];
    if (idx === 14) return this.screenBits >>> 0;
    if (idx === 15) return this.headroom >>> 0;
    if (idx === 16) return this.deviceEpoch >>> 0;
    if (idx === 18) return this.vramBudgetMib >>> 0;
    return 0;
  }

  private handleRequestStatus(id: number): number {
    const slot = this.requests.get(id);
    if (!slot) return REQUEST_FAILED;
    return slot.status;
  }

  private handleRequestTake(id: number, ptr: number): void {
    const slot = this.requests.get(id);
    if (slot && slot.data) {
      this.refreshViews();
      this.u8.set(slot.data, ptr);
    }
    this.requests.delete(id);
  }

  private setRequest(id: number, status: number, data: Uint8Array | null = null): void {
    this.requests.set(id, { status, data });
  }

  // ---- AudioWorklet (`std::audio`) --------------------------------------------------------------

  private handleStartAudio(task: number, ctxPtr: number): void {
    this.audioTask = task;
    this.audioCtxPtr = ctxPtr;
    if (this.audioWorkletReady || typeof AudioContext === "undefined") return;
    const bootAudio = async () => {
      try {
        this.audioCtx = new AudioContext({ sampleRate: 48000 });
        await this.audioCtx.audioWorklet.addModule("/audio-worklet.js");
        const ringFrames = 4096;
        const canSab = typeof SharedArrayBuffer !== "undefined" && self.crossOriginIsolated;
        this.audioSab = canSab ? new SharedArrayBuffer(16 + ringFrames * 2 * 4) : null;
        if (this.audioSab) {
          this.audioCtrl = new Int32Array(this.audioSab, 0, 4);
          this.audioRing = new Float32Array(this.audioSab, 16);
          this.audioCap = ringFrames;
          this.audioMask = ringFrames - 1;
          this.audioWriteIdx = 0;
        }
        const node = new AudioWorkletNode(this.audioCtx, "wrela-audio", {
          outputChannelCount: [2],
          processorOptions: { sab: this.audioSab, ringFrames },
        });
        node.connect(this.audioCtx.destination);
        this.audioWorkletReady = true;
      } catch (e) {
        console.warn("[wrela-audio] AudioWorklet init deferred:", e);
      }
    };
    window.addEventListener("pointerdown", () => { if (!this.audioWorkletReady) bootAudio(); else this.audioCtx?.resume(); }, { once: true });
    window.addEventListener("keydown", () => { if (!this.audioWorkletReady) bootAudio(); else this.audioCtx?.resume(); }, { once: true });
  }

  private handleStartTick(task: number, ctxPtr: number, hz: number): void {
    this.tickTask = task;
    this.tickCtxPtr = ctxPtr;
    this.tickHz = Math.max(1, Math.min(240, hz || 60));
    this.tickCount = 0;
    const nowMs = performance.now();
    this.tickNextMs = nowMs;
    this.refreshViews();
    this.dv.setFloat64(TICK_ORIGIN, (nowMs - this.startPerf) * 0.001, true);
  }

  private pumpTicks(nowMs: number): void {
    const tickFn = this.tickFn;
    if (this.tickHz <= 0 || !tickFn) return;
    const stepMs = 1000 / this.tickHz;
    // Clamp catch-up if tab was backgrounded, moving TICK_ORIGIN forward cleanly.
    if (nowMs - this.tickNextMs > stepMs * 8) {
      this.tickNextMs = nowMs;
      this.refreshViews();
      this.dv.setFloat64(TICK_ORIGIN, (nowMs - this.startPerf) * 0.001 - this.tickCount / this.tickHz, true);
    }
    let ran = 0;
    while (this.tickNextMs <= nowMs && ran < 4) {
      this.refreshViews();
      const n = this.drainInputRing(TICK_RECORDS + 4, MAX_TICK_RECORDS);
      this.dv.setUint32(TICK_RECORDS, n, true);
      tickFn(1, this.tickTask, this.tickCtxPtr, this.tickCount >>> 0);
      this.tickCount++;
      this.tickNextMs += stepMs;
      ran++;
    }
  }

  private pumpAudio(): void {
    const audioFn = this.audioFn;
    const ctrl = this.audioCtrl;
    const ring = this.audioRing;
    if (!this.audioWorkletReady || !ctrl || !ring || !audioFn) return;
    const cap = this.audioCap;
    const mask = this.audioMask;
    const limit = cap - AUDIO_QUANTUM * 2;
    let writeIdx = this.audioWriteIdx;
    const readIdx = Atomics.load(ctrl, 1);
    while (((writeIdx - readIdx) & mask) < limit) {
      audioFn(2, this.audioTask, this.audioCtxPtr);
      this.refreshViews();
      const f32 = this.f32;
      const left = AUDIO_OUT >> 2;
      const right = left + AUDIO_QUANTUM;
      if (writeIdx + AUDIO_QUANTUM <= cap) {
        let pos = writeIdx << 1;
        for (let i = 0; i < AUDIO_QUANTUM; i++, pos += 2) {
          ring[pos] = f32[left + i];
          ring[pos + 1] = f32[right + i];
        }
      } else {
        for (let i = 0; i < AUDIO_QUANTUM; i++) {
          const pos = ((writeIdx + i) & mask) << 1;
          ring[pos] = f32[left + i];
          ring[pos + 1] = f32[right + i];
        }
      }
      writeIdx = (writeIdx + AUDIO_QUANTUM) & mask;
      this.audioWriteIdx = writeIdx;
      Atomics.store(ctrl, 0, writeIdx);
    }
  }

  // ---- Input: Gamepad API (primary), Keyboard, Pointer / Pointer Lock ---------------------------

  pushInputEvent(kind: number, mods: number, a: number, b: number, c: number, d: number): void {
    if (this.inputCount >= 256) return;
    const slot = (this.inputHead + this.inputCount) & 255;
    const base = slot * 6;
    const ring = this.inputRing;
    ring[base] = kind >>> 0;
    ring[base + 1] = mods >>> 0;
    ring[base + 2] = a >>> 0;
    ring[base + 3] = b >>> 0;
    ring[base + 4] = c >>> 0;
    ring[base + 5] = d >>> 0;
    this.inputCount++;
  }

  private pushNetMessage(conn: number, bytes: Uint8Array): void {
    const serial = this.nextPayloadSerial++;
    const lo = serial >>> 0;
    const hi = Math.floor(serial / 0x1_0000_0000) >>> 0;
    this.payloads.set(`${hi}:${lo}`, bytes);
    this.pushInputEvent(13, 0, conn, lo, hi, bytes.length);
  }

  private drainInputRing(ptr: number, cap: number): number {
    const n = this.inputCount < cap ? this.inputCount : cap;
    if (n === 0) return 0;
    const ring = this.inputRing;
    const u32 = this.u32;
    let head = this.inputHead;
    let dst = ptr >>> 2;
    for (let i = 0; i < n; i++) {
      const src = head * 6;
      u32[dst] = ring[src];
      u32[dst + 1] = ring[src + 1];
      u32[dst + 2] = ring[src + 2];
      u32[dst + 3] = ring[src + 3];
      u32[dst + 4] = ring[src + 4];
      u32[dst + 5] = ring[src + 5];
      head = (head + 1) & 255;
      dst += 6;
    }
    this.inputHead = head;
    this.inputCount -= n;
    return n;
  }

  private handleDrainInput(ptr: number, cap: number): number {
    this.refreshViews();
    return this.drainInputRing(ptr, cap);
  }

  private handlePayload(lo: number, hi: number, ptr: number, cap: number): number {
    const key = `${hi}:${lo}`;
    const data = this.payloads.get(key);
    if (!data) return -1;
    this.refreshViews();
    const n = Math.min(data.length, cap);
    this.u8.set(data.subarray(0, n), ptr);
    this.payloads.delete(key);
    return n;
  }

  private syncCanvasMetrics(): void {
    const rect = this.canvas.getBoundingClientRect();
    this.canvasLeft = rect.left;
    this.canvasTop = rect.top;
    this.canvasCssW = Math.max(1, rect.width || this.canvas.clientWidth || 1);
    this.canvasCssH = Math.max(1, rect.height || this.canvas.clientHeight || 1);
    this.canvasRectDirty = false;
  }

  private installInputListeners(): void {
    this.syncCanvasMetrics();
    const markDirty = () => { this.canvasRectDirty = true; };
    if (typeof ResizeObserver !== "undefined") {
      new ResizeObserver(() => this.syncCanvasMetrics()).observe(this.canvas);
    }
    window.addEventListener("resize", markDirty, { passive: true });

    const mods = (e: KeyboardEvent | MouseEvent): number =>
      (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0);
    const pushPointer = (kind: number, e: MouseEvent, c: number, d: number): void => {
      if (this.canvasRectDirty) this.syncCanvasMetrics();
      const x = (e.clientX - this.canvasLeft) * (this.canvas.width / this.canvasCssW);
      const y = (e.clientY - this.canvasTop) * (this.canvas.height / this.canvasCssH);
      this.pushInputEvent(kind, mods(e), f32Bits(x), f32Bits(y), c, d);
    };

    this.canvas.addEventListener("pointermove", (e) => pushPointer(1, e, 0, 0));
    this.canvas.addEventListener("pointerdown", (e) => pushPointer(2, e, e.button, 0));
    this.canvas.addEventListener("pointerup", (e) => pushPointer(3, e, e.button, 0));
    this.canvas.addEventListener("wheel", (e) => pushPointer(4, e, f32Bits(e.deltaX), f32Bits(e.deltaY)), { passive: true });
    window.addEventListener("keydown", (e) => {
      const code = KEY_MAP.get(e.code) || 0;
      this.pushInputEvent(5, mods(e), code, e.repeat ? 1 : 0, 0, 0);
      if (e.key.length === 1 && !e.ctrlKey && !e.metaKey && !e.altKey) {
        this.pushInputEvent(7, mods(e), e.key.codePointAt(0) || 0, 0, 0, 0);
      }
    });
    window.addEventListener("keyup", (e) => {
      const code = KEY_MAP.get(e.code) || 0;
      this.pushInputEvent(6, mods(e), code, 0, 0, 0);
    });
  }

  private pollGamepads(): void {
    if (!navigator.getGamepads) return;
    const pads = navigator.getGamepads();
    if (!pads) return;
    const pLen = pads.length < 4 ? pads.length : 4;
    for (let p = 0; p < pLen; p++) {
      const pad = pads[p];
      if (!pad) continue;
      const prevB = (this.prevPadButtons[p] ||= []);
      const prevA = (this.prevPadAxes[p] ||= []);
      const bLen = pad.buttons.length < 17 ? pad.buttons.length : 17;
      for (let b = 0; b < bLen; b++) {
        const btn = pad.buttons[b];
        const val = btn.value;
        const pressed = btn.pressed ? 1 : 0;
        const packed = Math.round(val * 1000) * 2 + pressed;
        if (prevB[b] !== packed) {
          prevB[b] = packed;
          this.pushInputEvent(8, 0, p, b, f32Bits(val), pressed);
          this.overlay?.onGamepadButton?.(p, b, pressed === 1, val);
        }
      }
      const aLen = pad.axes.length < 4 ? pad.axes.length : 4;
      for (let a = 0; a < aLen; a++) {
        const val = pad.axes[a];
        if (Math.abs((prevA[a] || 0) - val) > 0.002) {
          prevA[a] = val;
          this.pushInputEvent(9, 0, p, a, f32Bits(val), 0);
          this.overlay?.onGamepadAxis?.(p, a, val);
        }
      }
    }
  }

  // ---- WRCS v14 Command Stream Decoder ----------------------------------------------------------

  private takeEncoder(): GPUCommandEncoder {
    if (!this.encoder) this.encoder = this.device.createCommandEncoder({ label: "frame" });
    return this.encoder;
  }

  private allocTimestampPair(label: string): { querySet: GPUQuerySet; beginningOfPassWriteIndex: number; endOfPassWriteIndex: number } | undefined {
    if (!this.tsQuerySet || this.tsReadInFlight) return undefined;
    if (!this.calibrateMode && this.pendingTimed.length === 0) return undefined;
    if (this.tsCursor + 2 > 256) return undefined;
    const beg = this.tsCursor;
    this.tsCursor += 2;
    this.tsPassLabels.push(label);
    return {
      querySet: this.tsQuerySet,
      beginningOfPassWriteIndex: beg,
      endOfPassWriteIndex: beg + 1,
    };
  }

  private flush(): void {
    if (!this.encoder) return;
    if (this.uniformOff > 0) {
      this.device.queue.writeBuffer(this.uniformBuf, 0, this.uniformData, 0, this.uniformOff);
      this.uniformOff = 0;
    }
    if (this.uploadOff > 0) {
      this.device.queue.writeBuffer(this.uploadBuf, 0, this.uploadData, 0, this.uploadOff);
      this.uploadOff = 0;
    }

    const resolveTimestamps =
      this.tsQuerySet !== null &&
      this.tsResolveBuf !== null &&
      this.tsReadBuf !== null &&
      !this.tsReadInFlight &&
      this.tsCursor > 0;
    const tsCount = this.tsCursor;
    const tsLabels = resolveTimestamps ? this.tsPassLabels.slice() : null;
    if (resolveTimestamps) {
      this.encoder.resolveQuerySet(this.tsQuerySet!, 0, tsCount, this.tsResolveBuf!, 0);
      this.encoder.copyBufferToBuffer(this.tsResolveBuf!, 0, this.tsReadBuf!, 0, tsCount * 8);
      this.tsReadInFlight = true;
      this.tsCursor = 0;
      this.tsPassLabels.length = 0;
    }

    const cb = this.encoder.finish();
    this.encoder = null;
    this.submitArr[0] = cb;
    this.device.queue.submit(this.submitArr);
    this.submitArr[0] = null as any;

    if (resolveTimestamps && tsLabels && this.tsReadBuf) {
      const readBuf = this.tsReadBuf;
      readBuf.mapAsync(GPUMapMode.READ, 0, tsCount * 8).then(
        () => {
          try {
            const view = new BigUint64Array(readBuf.getMappedRange(0, tsCount * 8));
            const byLabel = new Map<string, number>();
            let totalUs = 0;
            for (let i = 0; i < tsLabels.length; i++) {
              const t0 = view[i * 2];
              const t1 = view[i * 2 + 1];
              const dtUs = t1 >= t0 ? Number(t1 - t0) * 0.001 : 0;
              totalUs += dtUs;
              const lbl = tsLabels[i];
              byLabel.set(lbl, (byLabel.get(lbl) || 0) + dtUs);
              this.calPassUs.set(lbl, dtUs);
            }
            if (totalUs > 0 && this.calibrateMode) {
              this.calGpuFrameTimes.push(totalUs * 0.001);
              if (this.calGpuFrameTimes.length > 64) this.calGpuFrameTimes.shift();
            }
            // Answer any pending WRCS opcode 30 (`Timed`) requests whose label ran.
            if (this.pendingTimed.length > 0) {
              const keep: Array<{ req: number; label: string }> = [];
              for (const item of this.pendingTimed) {
                const us = byLabel.get(item.label);
                if (us !== undefined) {
                  const out = new Uint8Array(4);
                  new DataView(out.buffer).setFloat32(0, us, true);
                  this.setRequest(item.req, 4, out);
                } else {
                  keep.push(item);
                }
              }
              this.pendingTimed = keep;
            }
          } finally {
            readBuf.unmap();
            this.tsReadInFlight = false;
          }
        },
        () => {
          this.tsReadInFlight = false;
        },
      );
    }

    // Safe explicit `.destroy()` immediately after `queue.submit` — zero GC wait!
    for (let i = 0; i < this.pendingDestroyBuffers.length; i++) {
      this.pendingDestroyBuffers[i].destroy();
    }
    this.pendingDestroyBuffers.length = 0;
    for (let i = 0; i < this.pendingDestroyTextures.length; i++) {
      this.pendingDestroyTextures[i].destroy();
    }
    this.pendingDestroyTextures.length = 0;
  }

  private shrinkUploadRing(): void {
    if (this.uploadOff === 0 && this.uploadCap > UPLOAD_RING_CAP) {
      this.trackFree(5, this.uploadCap);
      this.pendingDestroyBuffers.push(this.uploadBuf);
      this.uploadCap = UPLOAD_RING_CAP;
      this.uploadData = new Uint8Array(this.uploadCap);
      this.uploadBuf = this.device.createBuffer({
        label: "upload ring",
        size: this.uploadCap,
        usage: GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
      });
      this.trackAlloc(5, this.uploadCap);
    }
  }

  private beginComputeDispatch(pipe: number, cp: GPUComputePipeline, res: { bg: GPUBindGroup; dynOff: number }): GPUComputePassEncoder {
    const lbl = this.currentLabel || this.manifest.pipelines[pipe].name;
    const ts = this.allocTimestampPair(lbl);
    let pass: GPUComputePassEncoder;
    if (ts) {
      this.computePassDescTimed.label = lbl;
      this.computePassDescTimed.timestampWrites = ts;
      pass = this.takeEncoder().beginComputePass(this.computePassDescTimed);
    } else {
      this.computePassDesc.label = lbl;
      pass = this.takeEncoder().beginComputePass(this.computePassDesc);
    }
    pass.setPipeline(cp);
    if (res.dynOff >= 0) {
      this.dynOff1[0] = res.dynOff;
      pass.setBindGroup(0, res.bg, this.dynOff1, 0, 1);
    } else {
      pass.setBindGroup(0, res.bg);
    }
    return pass;
  }

  private stageUniform(uPtr: number, uLen: number): number {
    const alignMask = this.uniformAlign - 1;
    let off = (this.uniformOff + alignMask) & ~alignMask;
    let need = off + uLen;
    if (need > this.uniformCap) {
      const midPass = this.passActive;
      if (!midPass) {
        this.flush();
        off = 0;
        need = uLen;
      }
      const nextCap = Math.max(this.uniformCap * 2, alignTo(need, 4096));
      this.trackFree(5, this.uniformCap);
      this.pendingDestroyBuffers.push(this.uniformBuf);
      const nextData = new Uint8Array(nextCap);
      if (midPass) nextData.set(this.uniformData.subarray(0, this.uniformOff), 0);
      this.uniformCap = nextCap;
      this.uniformData = nextData;
      this.uniformU32 = new Uint32Array(nextData.buffer);
      this.uniformBuf = this.device.createBuffer({
        label: "uniform ring",
        size: nextCap,
        usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
      });
      this.bindGroupGen += 1;
      this.trackAlloc(5, nextCap);
    }
    this.copyUniformBytes(uPtr, off, uLen);
    this.uniformOff = (need + alignMask) & ~alignMask;
    return off;
  }

  private copyUniformBytes(srcPtr: number, dstOff: number, len: number): void {
    if (len === 0) return;
    if (((srcPtr | dstOff | len) & 3) === 0) {
      const s = this.u32;
      const d = this.uniformU32;
      const sBase = srcPtr >>> 2;
      const dBase = dstOff >>> 2;
      const words = len >>> 2;
      for (let i = 0; i < words; i++) d[dBase + i] = s[sBase + i];
    } else {
      const s = this.u8;
      const d = this.uniformData;
      for (let i = 0; i < len; i++) d[dstOff + i] = s[srcPtr + i];
    }
  }

  private getTextureView(tex: TrackedTex, levelWord: number, layerWord: number, dimIdx: number, storage: boolean): GPUTextureView {
    if (levelWord === 0 && layerWord === 0 && dimIdx === DIM_2D && !storage) {
      let v = tex.defaultView;
      if (!v) {
        v = tex.raw.createView({
          dimension: "2d",
          baseMipLevel: 0,
          mipLevelCount: tex.levels,
          baseArrayLayer: 0,
          arrayLayerCount: tex.depth,
        });
        tex.defaultView = v;
      }
      return v;
    }
    const key = layerWord * 512 + levelWord * 8 + dimIdx * 2 + (storage ? 1 : 0);
    let view = tex.views.get(key);
    if (!view) {
      const dim = VIEW_DIMS[dimIdx];
      const baseMipLevel = levelWord > 0 ? levelWord - 1 : 0;
      const mipLevelCount = levelWord > 0 || storage ? 1 : tex.levels;
      const baseArrayLayer = layerWord > 0 ? layerWord - 1 : 0;
      const arrayLayerCount = dimIdx === DIM_3D ? 1 : layerWord > 0 ? 1 : tex.depth;
      view = tex.raw.createView({
        dimension: dim,
        baseMipLevel,
        mipLevelCount,
        baseArrayLayer,
        arrayLayerCount,
      });
      tex.views.set(key, view);
    }
    return view;
  }

  private makeBindGroupFast(pipeIdx: number, bindWords: Uint32Array, bindOff: number): GPUBindGroup | null {
    const cache = this.pipeBindCaches[pipeIdx];
    const layout = this.pipelineLayouts[pipeIdx];
    if (!cache || !layout) return null;

    if (cache.gen !== this.bindGroupGen) {
      cache.gen = this.bindGroupGen;
      cache.count = 0;
      cache.cursor = 0;
    }

    const stride = cache.stride;
    const count = cache.count;
    if (stride === 0) {
      if (count === 1) return cache.groups[0];
    } else {
      const cw = cache.words;
      for (let slot = 0; slot < count; slot++) {
        const base = slot * stride;
        let match = true;
        for (let k = 0; k < stride; k++) {
          if (cw[base + k] !== bindWords[bindOff + k]) {
            match = false;
            break;
          }
        }
        if (match) return cache.groups[slot];
      }
    }

    const entries: GPUBindGroupEntry[] = [];
    if (cache.hasUniform) {
      entries.push({
        binding: cache.uniformBinding,
        resource: { buffer: this.uniformBuf, offset: 0, size: cache.uniformSize },
      });
    }
    const compiled = cache.compiled;
    for (let i = 0; i < compiled.length; i++) {
      const cb = compiled[i];
      const wIdx = bindOff + i * 3;
      const handle = bindWords[wIdx];
      const w1 = bindWords[wIdx + 1];
      const w2 = bindWords[wIdx + 2];
      if (cb.kind === BIND_BUF) {
        const buf = this.buffers.get(handle);
        if (!buf) return null;
        // WRCS ABI: size == 0 binds the rest of the buffer from `offset` (omit `size` in WebGPU).
        entries.push({
          binding: cb.binding,
          resource: w2 === 0 ? { buffer: buf.raw, offset: w1 } : { buffer: buf.raw, offset: w1, size: w2 },
        });
      } else if (cb.kind === BIND_SAMP) {
        const samp = this.samplers.get(handle);
        if (!samp) return null;
        entries.push({ binding: cb.binding, resource: samp });
      } else {
        const tex = this.textures.get(handle);
        if (!tex) return null;
        entries.push({
          binding: cb.binding,
          resource: this.getTextureView(tex, w1, w2, cb.dimIdx, cb.storage),
        });
      }
    }
    if (cache.debugFlagBinding >= 0) {
      entries.push({ binding: cache.debugFlagBinding, resource: { buffer: this.debugFlagBuf } });
    }
    const bg = this.device.createBindGroup({ layout: layout.bgl, entries });

    let slot: number;
    if (cache.count < cache.cap) {
      slot = cache.count++;
    } else if (cache.cap < 64) {
      const nextCap = cache.cap * 2;
      const nextWords = new Uint32Array(nextCap * Math.max(1, stride));
      nextWords.set(cache.words);
      cache.words = nextWords;
      cache.groups.length = nextCap;
      cache.cap = nextCap;
      slot = cache.count++;
    } else {
      slot = cache.cursor;
      cache.cursor = (cache.cursor + 1) & 63;
    }
    if (stride > 0) {
      const dstBase = slot * stride;
      for (let k = 0; k < stride; k++) cache.words[dstBase + k] = bindWords[bindOff + k];
    }
    cache.groups[slot] = bg;
    return bg;
  }

  private resetPassState(): void {
    this.passActive = false;
    this.passOpCount = 0;
    this.passIntLen = 0;
    this.passFloatLen = 0;
    this.passBindLen = 0;
    for (let i = 0; i < this.passObjLen; i++) this.passObjs[i] = null;
    this.passObjLen = 0;
  }

  private ensurePassCapacity(needInts: number, needFloats: number, needBindWords: number): void {
    if (this.passOpCount >= this.passOpKinds.length) this.passOpKinds = growArr(this.passOpKinds, this.passOpCount + 1);
    if (this.passIntLen + needInts > this.passInts.length) this.passInts = growArr(this.passInts, this.passIntLen + needInts);
    if (this.passFloatLen + needFloats > this.passFloats.length) this.passFloats = growArr(this.passFloats, this.passFloatLen + needFloats);
    if (this.passBindLen + needBindWords > this.passBindWords.length) this.passBindWords = growArr(this.passBindWords, this.passBindLen + needBindWords);
  }

  private flushActivePass(): void {
    if (!this.passActive) return;
    this.passActive = false;
    const enc = this.takeEncoder();

    const colorCount = this.passColorCount;
    const atts = this.passColorAtts;
    const meta = this.passColorMeta;
    atts.length = colorCount;
    for (let i = 0; i < colorCount; i++) {
      const mi = i * 4;
      const handle = meta[mi];
      let view: GPUTextureView;
      if (handle === SCREEN_HANDLE) {
        view = this.ctx.getCurrentTexture().createView();
      } else {
        const tex = this.textures.get(handle);
        if (!tex) {
          this.resetPassState();
          return;
        }
        view = this.getTextureView(tex, meta[mi + 1] + 1, meta[mi + 2] + 1, DIM_2D, false);
      }
      const flags = meta[mi + 3];
      const att = this.passColorAttPool[i];
      att.view = view;
      att.loadOp = (flags & 1) !== 0 ? "load" : "clear";
      att.storeOp = (flags & 2) !== 0 ? "discard" : "store";
      const clr = att.clearValue as GPUColorDict;
      clr.r = this.passColorClear[mi];
      clr.g = this.passColorClear[mi + 1];
      clr.b = this.passColorClear[mi + 2];
      clr.a = this.passColorClear[mi + 3];
      atts[i] = att;
    }

    const label = this.passLabel || "pass";
    const desc = this.passDesc;
    desc.label = label;
    desc.colorAttachments = atts;
    desc.timestampWrites = this.allocTimestampPair(label);
    if (this.passHasDepth) {
      const dTex = this.textures.get(this.passDepthHandle);
      if (!dTex) {
        this.resetPassState();
        return;
      }
      const da = this.passDepthAtt;
      da.view = this.getTextureView(dTex, 1, this.passDepthLayer + 1, DIM_2D, false);
      da.depthLoadOp = this.passDepthLoad === 1 ? "load" : "clear";
      da.depthStoreOp = this.passDepthDiscard ? "discard" : "store";
      da.depthClearValue = this.passDepthClear;
      desc.depthStencilAttachment = da;
    } else {
      desc.depthStencilAttachment = undefined;
    }

    const rp: any = enc.beginRenderPass(desc);
    const ops = this.passOpKinds, ints = this.passInts, floats = this.passFloats, objs = this.passObjs, bWords = this.passBindWords, dynArr = this.dynOff1;
    const opCount = this.passOpCount;
    let ii = 0, fi = 0, oi = 0;
    let lastRp: GPURenderPipeline | null = null, lastBg: GPUBindGroup | null = null, lastDyn = -2;
    let lastIdxBuf: GPUBuffer | null = null, lastIdxOff = -1, lastIdxSize = -1;

    for (let k = 0; k < opCount; k++) {
      const kind = ops[k];
      if (kind === PASS_OP_SCISSOR) {
        rp.setScissorRect(ints[ii] >>> 0, ints[ii + 1] >>> 0, ints[ii + 2] >>> 0, ints[ii + 3] >>> 0);
        ii += 4;
        continue;
      }
      if (kind === PASS_OP_VIEWPORT) {
        rp.setViewport(floats[fi], floats[fi + 1], floats[fi + 2], floats[fi + 3], floats[fi + 4], floats[fi + 5]);
        fi += 6;
        continue;
      }

      const pipe = ints[ii] >>> 0, dynOff = ints[ii + 1], bindStart = ints[ii + 2] >>> 0;
      ii += 3;
      const rpObj: GPURenderPipeline = objs[oi++];
      const bg = this.makeBindGroupFast(pipe, bWords, bindStart);
      if (bg) {
        if (rpObj !== lastRp) { rp.setPipeline(rpObj); lastRp = rpObj; }
        if (bg !== lastBg || dynOff !== lastDyn) {
          if (dynOff >= 0) { dynArr[0] = dynOff; rp.setBindGroup(0, bg, dynArr, 0, 1); }
          else rp.setBindGroup(0, bg);
          lastBg = bg; lastDyn = dynOff;
        }
      }
      if (kind === PASS_OP_DRAW_INDEXED || kind === PASS_OP_DRAW_INDEXED_INDIRECT || kind === PASS_OP_MULTI_DRAW_INDEXED_INDIRECT) {
        const idxOff = ints[ii] >>> 0, idxSize = ints[ii + 1] >>> 0;
        ii += 2;
        const idxRaw: GPUBuffer = objs[oi++];
        if (bg && (idxRaw !== lastIdxBuf || idxOff !== lastIdxOff || idxSize !== lastIdxSize)) {
          rp.setIndexBuffer(idxRaw, "uint32", idxOff, idxSize);
          lastIdxBuf = idxRaw; lastIdxOff = idxOff; lastIdxSize = idxSize;
        }
      }
      if (kind === PASS_OP_DRAW) {
        if (bg) rp.draw(ints[ii] >>> 0, ints[ii + 1] >>> 0, 0, 0);
        ii += 2;
      } else if (kind === PASS_OP_DRAW_INDIRECT) {
        const argRaw: GPUBuffer = objs[oi++];
        if (bg) rp.drawIndirect(argRaw, ints[ii] >>> 0);
        ii += 1;
      } else if (kind === PASS_OP_DRAW_INDEXED) {
        if (bg) rp.drawIndexed(ints[ii] >>> 0, ints[ii + 1] >>> 0, ints[ii + 2] >>> 0, ints[ii + 3], ints[ii + 4] >>> 0);
        ii += 5;
      } else if (kind === PASS_OP_DRAW_INDEXED_INDIRECT) {
        const argRaw: GPUBuffer = objs[oi++];
        if (bg) rp.drawIndexedIndirect(argRaw, ints[ii] >>> 0);
        ii += 1;
      } else {
        const argOff = ints[ii] >>> 0, count = ints[ii + 1] >>> 0, countOff = ints[ii + 2] >>> 0;
        ii += 3;
        const argRaw: GPUBuffer = objs[oi++], countRaw: GPUBuffer | null = objs[oi++];
        if (bg) {
          if (kind === PASS_OP_MULTI_DRAW_INDIRECT) {
            if (countRaw && typeof rp.multiDrawIndirect === "function") rp.multiDrawIndirect(argRaw, argOff, count, countRaw, countOff);
            else for (let i = 0; i < count; i++) rp.drawIndirect(argRaw, argOff + i * 16);
          } else {
            if (countRaw && typeof rp.multiDrawIndexedIndirect === "function") rp.multiDrawIndexedIndirect(argRaw, argOff, count, countRaw, countOff);
            else for (let i = 0; i < count; i++) rp.drawIndexedIndirect(argRaw, argOff + i * 20);
          }
        }
      }
    }
    rp.end();
    for (let i = 0; i < colorCount; i++) this.passColorAttPool[i].view = null as any;
    this.passDepthAtt.view = null as any;
    this.resetPassState();
  }

  private handleSubmit(ptr: number, len: number): void {
    this.refreshViews();
    if (len < 12) return;
    const dv = this.dv;
    const magic = dv.getUint32(ptr, true);
    const version = dv.getUint32(ptr + 4, true);
    const bodyLen = dv.getUint32(ptr + 8, true);
    if (magic !== WRCS_MAGIC || version !== WRCS_VERSION) {
      throw new Error(`invalid WRCS header: magic=0x${magic.toString(16)} ver=${version}`);
    }

    let pos = ptr + 12;
    const end = pos + bodyLen;
    while (pos < end) {
      const op = dv.getUint32(pos, true);
      const payLen = dv.getUint32(pos + 4, true);
      const p = pos + 8;
      pos = p + payLen;
      this.execOp(op, p, payLen);
    }
  }

  private stageDispatchBindGroup(pipe: number, base: number): { bg: GPUBindGroup; dynOff: number } | null {
    // Kept allocation-free via `dispatchBgResult` scratch object.
    const dv = this.dv;
    const bCount = dv.getUint32(base, true);
    const words = bCount * 3;
    const bPtr = base + 4;
    const uAt = bPtr + words * 4;
    const uLen = dv.getUint32(uAt, true);
    const uPtr = uAt + 4;
    const cache = this.pipeBindCaches[pipe];
    if (!cache) return null;
    // Stage uniforms BEFORE bind-group lookup so uniform-ring growth bumps `bindGroupGen`.
    const dynOff = cache.hasUniform ? this.stageUniform(uPtr, uLen) : -1;
    let bg: GPUBindGroup | null;
    if ((bPtr & 3) === 0) {
      bg = this.makeBindGroupFast(pipe, this.u32, bPtr >>> 2);
    } else {
      if (words > this.scratchBindWords.length) {
        this.scratchBindWords = new Uint32Array(Math.max(words, this.scratchBindWords.length * 2));
      }
      for (let i = 0; i < words; i++) this.scratchBindWords[i] = dv.getUint32(bPtr + i * 4, true);
      bg = this.makeBindGroupFast(pipe, this.scratchBindWords, 0);
    }
    if (!bg) return null;
    this._dispatchRes.bg = bg;
    this._dispatchRes.dynOff = dynOff;
    return this._dispatchRes;
  }
  private _dispatchRes: { bg: GPUBindGroup; dynOff: number } = { bg: null as any, dynOff: -1 };

  private stageDrawBindings(pipe: number, base: number, needInts: number): number {
    const dv = this.dv;
    const bCount = dv.getUint32(base, true);
    const words = bCount * 3;
    const bPtr = base + 4;
    this.ensurePassCapacity(needInts, 0, words);
    const bindStart = this.passBindLen;
    if ((bPtr & 3) === 0) {
      const s = this.u32;
      const sBase = bPtr >>> 2;
      const d = this.passBindWords;
      for (let i = 0; i < words; i++) d[bindStart + i] = s[sBase + i];
    } else {
      const d = this.passBindWords;
      for (let i = 0; i < words; i++) d[bindStart + i] = dv.getUint32(bPtr + i * 4, true);
    }
    this.passBindLen = bindStart + words;
    const uAt = bPtr + words * 4;
    const uLen = dv.getUint32(uAt, true);
    const cache = this.pipeBindCaches[pipe];
    const dynOff = cache && cache.hasUniform ? this.stageUniform(uAt + 4, uLen) : -1;
    this.passInts[this.passIntLen] = pipe;
    this.passInts[this.passIntLen + 1] = dynOff;
    this.passInts[this.passIntLen + 2] = bindStart;
    return this.passIntLen + 3;
  }

  private execOp(op: number, p: number, _payLen: number): void {
    const dv = this.dv;
    switch (op) {
      case 1: { // CreateBuffer
        const handle = dv.getUint32(p, true);
        const size = dv.getUint32(p + 4, true);
        this.createBufferHandle(handle, size);
        break;
      }
      case 2: { // WriteBuffer
        const handle = dv.getUint32(p, true);
        const offset = dv.getUint32(p + 4, true);
        const length = dv.getUint32(p + 8, true);
        const buf = this.buffers.get(handle);
        if (!buf || length === 0) break;
        const data = this.u8.subarray(p + 12, p + 12 + length);
        if (length > UPLOAD_RING_CAP) {
          this.flush();
          this.device.queue.writeBuffer(buf.raw, offset, data);
        } else {
          if (this.uploadOff + length > this.uploadCap) {
            this.flush();
            if (length > this.uploadCap) {
              const nextCap = Math.min(UPLOAD_RING_CAP, Math.max(this.uploadCap * 2, alignTo(length, 4096)));
              this.trackFree(5, this.uploadCap);
              this.pendingDestroyBuffers.push(this.uploadBuf);
              this.uploadCap = nextCap;
              this.uploadData = new Uint8Array(nextCap);
              this.uploadBuf = this.device.createBuffer({
                label: "upload ring",
                size: nextCap,
                usage: GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
              });
              this.trackAlloc(5, nextCap);
            }
          }
          const at = this.uploadOff;
          this.uploadData.set(data, at);
          this.uploadOff = alignTo(at + length, 4);
          this.takeEncoder().copyBufferToBuffer(this.uploadBuf, at, buf.raw, offset, length);
        }
        break;
      }
      case 3: { // Dispatch
        const pipe = dv.getUint32(p, true);
        const gx = dv.getUint32(p + 4, true);
        const gy = dv.getUint32(p + 8, true);
        const gz = dv.getUint32(p + 12, true);
        const cp = this.ensureComputePipeline(pipe);
        if (!cp || gx === 0 || gy === 0 || gz === 0) break;
        const res = this.stageDispatchBindGroup(pipe, p + 16);
        if (!res) break;
        const pass = this.beginComputeDispatch(pipe, cp, res);
        pass.dispatchWorkgroups(gx, gy, gz);
        pass.end();
        break;
      }
      case 4: { // BeginScreenPass
        this.resetPassState();
        this.passActive = true;
        this.passLabel = this.currentLabel || "screen pass";
        this.passColorCount = 1;
        this.passColorMeta[0] = SCREEN_HANDLE;
        this.passColorMeta[1] = 0;
        this.passColorMeta[2] = 0;
        this.passColorMeta[3] = 0;
        this.passColorClear[0] = dv.getFloat32(p, true);
        this.passColorClear[1] = dv.getFloat32(p + 4, true);
        this.passColorClear[2] = dv.getFloat32(p + 8, true);
        this.passColorClear[3] = dv.getFloat32(p + 12, true);
        this.passHasDepth = false;
        const sIdx = this.screenFmtIdx;
        this.passTargetKey = sIdx >= 0 ? (1 << 1) | (sIdx << 4) : -1;
        this.passTargetValid = true;
        this.passTargetFormats.length = 1;
        this.passTargetFormats[0] = this.screenFormat;
        break;
      }
      case 5: { // Draw
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const verts = dv.getUint32(p + 4, true);
        const insts = dv.getUint32(p + 8, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj) break;
        const base = this.stageDrawBindings(pipe, p + 12, 5);
        this.passInts[base] = verts;
        this.passInts[base + 1] = insts;
        this.passIntLen = base + 2;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passOpKinds[this.passOpCount++] = PASS_OP_DRAW;
        break;
      }
      case 6: // Present
      case 15: { // EndPass
        this.flushActivePass();
        break;
      }
      case 7: { // DestroyBuffer
        const handle = dv.getUint32(p, true);
        this.bufferDescs.delete(handle);
        const b = this.buffers.get(handle);
        if (b) {
          this.buffers.delete(handle);
          this.bindGroupGen++;
          this.trackFree(b.tag, b.bytes);
          this.pendingDestroyBuffers.push(b.raw);
        }
        break;
      }
      case 8: { // CopyBuffer
        const src = this.buffers.get(dv.getUint32(p, true));
        const srcOff = dv.getUint32(p + 4, true);
        const dst = this.buffers.get(dv.getUint32(p + 8, true));
        const dstOff = dv.getUint32(p + 12, true);
        const size = dv.getUint32(p + 16, true);
        if (src && dst && size > 0) {
          this.takeEncoder().copyBufferToBuffer(src.raw, srcOff, dst.raw, dstOff, size);
        }
        break;
      }
      case 9: { // CreateTexture
        const handle = dv.getUint32(p, true);
        const width = Math.max(1, dv.getUint32(p + 4, true));
        const height = Math.max(1, dv.getUint32(p + 8, true));
        const fmtWord = dv.getUint32(p + 12, true);
        const kind = dv.getUint32(p + 16, true);
        const depth = Math.max(1, dv.getUint32(p + 20, true));
        const levels = Math.max(1, dv.getUint32(p + 24, true));
        this.createTextureHandle(handle, width, height, fmtWord, kind, depth, levels);
        break;
      }
      case 10: { // WriteTexture
        const handle = dv.getUint32(p, true);
        const level = dv.getUint32(p + 4, true);
        const layer = dv.getUint32(p + 8, true);
        const x = dv.getUint32(p + 12, true);
        const y = dv.getUint32(p + 16, true);
        const w = dv.getUint32(p + 20, true);
        const h = dv.getUint32(p + 24, true);
        const len = dv.getUint32(p + 28, true);
        const tex = this.textures.get(handle);
        if (!tex || len === 0) break;
        const data = this.u8.subarray(p + 32, p + 32 + len);
        const [block, bpb] = FORMAT_BLOCK[tex.fmtIdx] || [1, 4];
        const bx = Math.max(1, Math.ceil(w / block));
        const by = Math.max(1, Math.ceil(h / block));
        const bytesPerRow = bx * bpb;
        const copyW = bx * block;
        const copyH = by * block;
        this.flush();
        this.device.queue.writeTexture(
          { texture: tex.raw, mipLevel: level, origin: { x, y, z: layer } },
          data,
          { bytesPerRow, rowsPerImage: by },
          { width: copyW, height: copyH, depthOrArrayLayers: 1 },
        );
        break;
      }
      case 11: { // DestroyTexture
        const handle = dv.getUint32(p, true);
        this.textureDescs.delete(handle);
        const t = this.textures.get(handle);
        if (t) {
          this.textures.delete(handle);
          this.bindGroupGen++;
          this.trackFree(t.tag, t.bytes);
          this.pendingDestroyTextures.push(t.raw);
        }
        break;
      }
      case 12: { // CreateSampler
        const handle = dv.getUint32(p, true);
        const filter: GPUFilterMode = dv.getUint32(p + 4, true) === 1 ? "linear" : "nearest";
        const addr: GPUAddressMode = dv.getUint32(p + 8, true) === 1 ? "repeat" : "clamp-to-edge";
        const cmp = COMPARE_FUNCS[dv.getUint32(p + 12, true)];
        const mip: GPUMipmapFilterMode = dv.getUint32(p + 16, true) === 1 ? "linear" : "nearest";
        const aniso = Math.max(1, Math.min(16, dv.getUint32(p + 20, true) || 1));
        this.createSamplerHandle(handle, filter, addr, cmp, mip, aniso);
        break;
      }
      case 13: { // DestroySampler
        const handle = dv.getUint32(p, true);
        this.samplerDescs.delete(handle);
        this.samplers.delete(handle);
        this.bindGroupGen++;
        break;
      }
      case 14: { // BeginPass
        this.resetPassState();
        const count = Math.min(MAX_PASS_COLORS, dv.getUint32(p, true));
        const flags = dv.getUint32(p + 4, true);
        let at = p + 8;
        let isScreen = false;
        let valid = true;
        let key = count <= 4 ? (count << 1) : -1;
        this.passColorCount = count;
        this.passTargetFormats.length = count;
        const screenFmtIdx = this.screenFmtIdx;
        for (let i = 0; i < count; i++) {
          const handle = dv.getUint32(at, true);
          const mi = i * 4;
          this.passColorMeta[mi] = handle;
          this.passColorMeta[mi + 1] = dv.getUint32(at + 4, true);
          this.passColorMeta[mi + 2] = dv.getUint32(at + 8, true);
          const loadBit = dv.getUint32(at + 12, true) === 1 ? 1 : 0;
          const discardBit = ((flags >> (PASS_COLOR_DONT_CARE_SHIFT + i)) & 1) << 1;
          this.passColorMeta[mi + 3] = loadBit | discardBit;
          this.passColorClear[mi] = dv.getFloat32(at + 16, true);
          this.passColorClear[mi + 1] = dv.getFloat32(at + 20, true);
          this.passColorClear[mi + 2] = dv.getFloat32(at + 24, true);
          this.passColorClear[mi + 3] = dv.getFloat32(at + 28, true);
          if (handle === SCREEN_HANDLE) {
            isScreen = true;
            this.passTargetFormats[i] = this.screenFormat;
            if (key >= 0) {
              if (screenFmtIdx >= 0) key |= screenFmtIdx << (4 + i * 5);
              else key = -1;
            }
          } else {
            const tex = this.textures.get(handle);
            if (!tex) {
              valid = false;
            } else {
              this.passTargetFormats[i] = tex.format;
              if (key >= 0) key |= tex.fmtIdx << (4 + i * 5);
            }
          }
          at += 32;
        }
        const dHandle = dv.getUint32(at, true);
        if (dHandle === NONE_HANDLE) {
          this.passHasDepth = false;
        } else {
          this.passHasDepth = true;
          this.passDepthHandle = dHandle;
          this.passDepthLayer = dv.getUint32(at + 4, true);
          this.passDepthLoad = dv.getUint32(at + 8, true);
          this.passDepthClear = dv.getFloat32(at + 12, true);
          this.passDepthDiscard = (flags & PASS_DEPTH_DONT_CARE) !== 0;
          if (key >= 0) key |= 1;
        }
        this.passActive = true;
        this.passLabel = this.currentLabel || (isScreen ? "screen pass" : "pass");
        this.passTargetKey = key;
        this.passTargetValid = valid;
        break;
      }
      case 16: { // DispatchIndirect
        const pipe = dv.getUint32(p, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const argOff = dv.getUint32(p + 8, true);
        const cp = this.ensureComputePipeline(pipe);
        if (!cp || !argBuf) break;
        const res = this.stageDispatchBindGroup(pipe, p + 16);
        if (!res) break;
        const pass = this.beginComputeDispatch(pipe, cp, res);
        pass.dispatchWorkgroupsIndirect(argBuf.raw, argOff);
        pass.end();
        break;
      }
      case 17: { // DrawIndirect
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const argOff = dv.getUint32(p + 8, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj || !argBuf) break;
        const base = this.stageDrawBindings(pipe, p + 12, 4);
        this.passInts[base] = argOff;
        this.passIntLen = base + 1;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passObjs[this.passObjLen++] = argBuf.raw;
        this.passOpKinds[this.passOpCount++] = PASS_OP_DRAW_INDIRECT;
        break;
      }
      case 18: // ReadBuffer
      case 40: { // ReadSettled
        const req = dv.getUint32(p, true);
        const buf = this.buffers.get(dv.getUint32(p + 4, true));
        const off = dv.getUint32(p + 8, true);
        const size = dv.getUint32(p + 12, true);
        if (!buf) {
          this.setRequest(req, REQUEST_FAILED);
          break;
        }
        this.setRequest(req, REQUEST_PENDING);
        const readSize = Math.max(4, alignTo(size, 4));
        const staging = this.device.createBuffer({
          size: readSize,
          usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
        });
        this.takeEncoder().copyBufferToBuffer(buf.raw, off, staging, 0, readSize);
        this.flush();
        staging.mapAsync(GPUMapMode.READ).then(
          () => {
            const out = new Uint8Array(staging.getMappedRange(0, size)).slice();
            staging.unmap();
            staging.destroy();
            this.setRequest(req, out.length, out);
          },
          () => {
            staging.destroy();
            this.setRequest(req, REQUEST_FAILED);
          },
        );
        break;
      }
      case 19: { // StorageRead (OPFS / IndexedDB)
        const req = dv.getUint32(p, true);
        const pathLen = dv.getUint32(p + 4, true);
        const path = decodeWasmStr(this.u8, p + 8, pathLen);
        this.setRequest(req, REQUEST_PENDING);
        this.storage.read(path).then((bytes) => {
          if (bytes) this.setRequest(req, bytes.length, bytes);
          else this.setRequest(req, REQUEST_MISSING);
        });
        break;
      }
      case 20: { // StorageWrite (OPFS / IndexedDB)
        const req = dv.getUint32(p, true);
        const pathLen = dv.getUint32(p + 4, true);
        const dataLen = dv.getUint32(p + 8, true);
        const path = decodeWasmStr(this.u8, p + 12, pathLen);
        const dataAt = p + 12 + alignTo(pathLen, 4);
        const data = new Uint8Array(this.u8.subarray(dataAt, dataAt + dataLen)).slice();
        this.setRequest(req, REQUEST_PENDING);
        this.storage.write(path, data).then((ok) => {
          this.setRequest(req, ok ? 0 : REQUEST_FAILED, ok ? EMPTY_U8 : null);
        });
        break;
      }
      case 21: { // Fetch
        const req = dv.getUint32(p, true);
        const urlLen = dv.getUint32(p + 4, true);
        const url = decodeWasmStr(this.u8, p + 8, urlLen);
        this.setRequest(req, REQUEST_PENDING);
        fetch(`${this.buildBase}${url}`)
          .then((r) => (r.ok ? r.arrayBuffer() : Promise.reject(new Error(String(r.status)))))
          .then((ab) => this.setRequest(req, ab.byteLength, new Uint8Array(ab)))
          .catch(() => this.setRequest(req, REQUEST_FAILED));
        break;
      }
      case 23: { // Post
        const req = dv.getUint32(p, true);
        const urlLen = dv.getUint32(p + 4, true);
        const bodyLen = dv.getUint32(p + 8, true);
        const url = decodeWasmStr(this.u8, p + 12, urlLen);
        const bodyAt = p + 12 + alignTo(urlLen, 4);
        const body = new Uint8Array(this.u8.subarray(bodyAt, bodyAt + bodyLen)).slice();
        this.setRequest(req, REQUEST_PENDING);
        fetch(`${this.buildBase}${url}`, { method: "POST", body })
          .then((r) => (r.ok ? r.arrayBuffer() : Promise.reject(new Error(String(r.status)))))
          .then((ab) => this.setRequest(req, ab.byteLength, new Uint8Array(ab)))
          .catch(() => this.setRequest(req, REQUEST_FAILED));
        break;
      }
      case 24: { // DrawIndexedIndirect
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const idxBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const idxOff = dv.getUint32(p + 8, true);
        const idxSize = dv.getUint32(p + 12, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 16, true));
        const argOff = dv.getUint32(p + 20, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj || !idxBuf || !argBuf) break;
        const base = this.stageDrawBindings(pipe, p + 24, 6);
        this.passInts[base] = idxOff;
        this.passInts[base + 1] = idxSize;
        this.passInts[base + 2] = argOff;
        this.passIntLen = base + 3;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passObjs[this.passObjLen++] = idxBuf.raw;
        this.passObjs[this.passObjLen++] = argBuf.raw;
        this.passOpKinds[this.passOpCount++] = PASS_OP_DRAW_INDEXED_INDIRECT;
        break;
      }
      case 25: { // Label
        const len = dv.getUint32(p, true);
        this.currentLabel = decodeWasmStr(this.u8, p + 4, len);
        break;
      }
      case 26: { // Prepare
        const req = dv.getUint32(p, true);
        const pathLen = dv.getUint32(p + 4, true);
        const rel = decodeWasmStr(this.u8, p + 8, pathLen);
        this.setRequest(req, REQUEST_PENDING);
        const clean = rel.replace(/^\/+|\/+$/g, "");
        fetch(`${this.buildBase}${clean}/manifest.json`)
          .then((r) => {
            if (!r.ok) throw new Error(String(r.status));
            this.preparedBuilds.add(clean);
            this.setRequest(req, 0, EMPTY_U8);
          })
          .catch(() => this.setRequest(req, REQUEST_FAILED));
        break;
      }
      case 27: { // Unprepare
        const pathLen = dv.getUint32(p, true);
        const rel = decodeWasmStr(this.u8, p + 4, pathLen);
        this.preparedBuilds.delete(rel.replace(/^\/+|\/+$/g, ""));
        break;
      }
      case 28: { // HandOver
        const req = dv.getUint32(p, true);
        // Single-build browser pages cannot hot-swap WASM in place; report REQUEST_FAILED so the
        // running program continues cleanly per ABI spec.
        this.setRequest(req, REQUEST_FAILED);
        break;
      }
      case 29: { // HostRequest (UI diffs, environment, cursor, net, auth, trade, guild, replay)
        const req = dv.getUint32(p, true);
        const svcLen = dv.getUint32(p + 4, true);
        const bodyLen = dv.getUint32(p + 8, true);
        const service = decodeWasmStr(this.u8, p + 12, svcLen);
        const bodyAt = p + 12 + alignTo(svcLen, 4);
        const body = bodyLen > 0 ? new Uint8Array(this.u8.subarray(bodyAt, bodyAt + bodyLen)).slice() : EMPTY_U8;
        this.handleHostRequest(req, service, body);
        break;
      }
      case 30: { // Timed
        const req = dv.getUint32(p, true);
        const lblLen = dv.getUint32(p + 4, true);
        const label = decodeWasmStr(this.u8, p + 8, lblLen);
        if (!this.tsQuerySet) {
          this.setRequest(req, REQUEST_FAILED);
        } else {
          this.setRequest(req, REQUEST_PENDING);
          this.pendingTimed.push({ req, label });
        }
        break;
      }
      case 31: { // CopyTexture
        const src = this.textures.get(dv.getUint32(p, true));
        const sLvl = dv.getUint32(p + 4, true);
        const sLay = dv.getUint32(p + 8, true);
        const sx = dv.getUint32(p + 12, true);
        const sy = dv.getUint32(p + 16, true);
        const dst = this.textures.get(dv.getUint32(p + 20, true));
        const dLvl = dv.getUint32(p + 24, true);
        const dLay = dv.getUint32(p + 28, true);
        const dx = dv.getUint32(p + 32, true);
        const dy = dv.getUint32(p + 36, true);
        const w = dv.getUint32(p + 40, true);
        const h = dv.getUint32(p + 44, true);
        if (src && dst) {
          this.takeEncoder().copyTextureToTexture(
            { texture: src.raw, mipLevel: sLvl, origin: { x: sx, y: sy, z: sLay } },
            { texture: dst.raw, mipLevel: dLvl, origin: { x: dx, y: dy, z: dLay } },
            { width: w, height: h, depthOrArrayLayers: 1 },
          );
        }
        break;
      }
      case 32: { // CopyTextureToBuffer
        const tex = this.textures.get(dv.getUint32(p, true));
        const lvl = dv.getUint32(p + 4, true);
        const lay = dv.getUint32(p + 8, true);
        const x = dv.getUint32(p + 12, true);
        const y = dv.getUint32(p + 16, true);
        const w = dv.getUint32(p + 20, true);
        const h = dv.getUint32(p + 24, true);
        const buf = this.buffers.get(dv.getUint32(p + 28, true));
        const off = dv.getUint32(p + 32, true);
        const bpr = dv.getUint32(p + 36, true);
        if (tex && buf) {
          this.takeEncoder().copyTextureToBuffer(
            { texture: tex.raw, mipLevel: lvl, origin: { x, y, z: lay } },
            { buffer: buf.raw, offset: off, bytesPerRow: bpr, rowsPerImage: h },
            { width: w, height: h, depthOrArrayLayers: 1 },
          );
        }
        break;
      }
      case 33: { // CopyBufferToTexture
        const buf = this.buffers.get(dv.getUint32(p, true));
        const off = dv.getUint32(p + 4, true);
        const bpr = dv.getUint32(p + 8, true);
        const tex = this.textures.get(dv.getUint32(p + 12, true));
        const lvl = dv.getUint32(p + 16, true);
        const lay = dv.getUint32(p + 20, true);
        const x = dv.getUint32(p + 24, true);
        const y = dv.getUint32(p + 28, true);
        const w = dv.getUint32(p + 32, true);
        const h = dv.getUint32(p + 36, true);
        if (buf && tex) {
          this.takeEncoder().copyBufferToTexture(
            { buffer: buf.raw, offset: off, bytesPerRow: bpr, rowsPerImage: h },
            { texture: tex.raw, mipLevel: lvl, origin: { x, y, z: lay } },
            { width: w, height: h, depthOrArrayLayers: 1 },
          );
        }
        break;
      }
      case 34: { // SetScissor
        if (!this.passActive) break;
        this.ensurePassCapacity(4, 0, 0);
        const b = this.passIntLen;
        this.passInts[b] = dv.getUint32(p, true);
        this.passInts[b + 1] = dv.getUint32(p + 4, true);
        this.passInts[b + 2] = dv.getUint32(p + 8, true);
        this.passInts[b + 3] = dv.getUint32(p + 12, true);
        this.passIntLen = b + 4;
        this.passOpKinds[this.passOpCount++] = PASS_OP_SCISSOR;
        break;
      }
      case 35: { // SetViewport
        if (!this.passActive) break;
        this.ensurePassCapacity(0, 6, 0);
        const b = this.passFloatLen;
        this.passFloats[b] = dv.getFloat32(p, true);
        this.passFloats[b + 1] = dv.getFloat32(p + 4, true);
        this.passFloats[b + 2] = dv.getFloat32(p + 8, true);
        this.passFloats[b + 3] = dv.getFloat32(p + 12, true);
        this.passFloats[b + 4] = dv.getFloat32(p + 16, true);
        this.passFloats[b + 5] = dv.getFloat32(p + 20, true);
        this.passFloatLen = b + 6;
        this.passOpKinds[this.passOpCount++] = PASS_OP_VIEWPORT;
        break;
      }
      case 36: { // DrawIndexed
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const idxBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const idxOff = dv.getUint32(p + 8, true);
        const idxSize = dv.getUint32(p + 12, true);
        const idxCount = dv.getUint32(p + 16, true);
        const insts = dv.getUint32(p + 20, true);
        const firstIdx = dv.getUint32(p + 24, true);
        const baseVert = dv.getInt32(p + 28, true);
        const firstInst = dv.getUint32(p + 32, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj || !idxBuf) break;
        const base = this.stageDrawBindings(pipe, p + 36, 10);
        this.passInts[base] = idxOff;
        this.passInts[base + 1] = idxSize;
        this.passInts[base + 2] = idxCount;
        this.passInts[base + 3] = insts;
        this.passInts[base + 4] = firstIdx;
        this.passInts[base + 5] = baseVert;
        this.passInts[base + 6] = firstInst;
        this.passIntLen = base + 7;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passObjs[this.passObjLen++] = idxBuf.raw;
        this.passOpKinds[this.passOpCount++] = PASS_OP_DRAW_INDEXED;
        break;
      }
      case 37: { // MultiDrawIndirect
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const argOff = dv.getUint32(p + 8, true);
        const count = dv.getUint32(p + 12, true);
        const countBufHandle = dv.getUint32(p + 16, true);
        const countOff = dv.getUint32(p + 20, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj || !argBuf) break;
        const countBuf = countBufHandle === NONE_HANDLE ? null : this.buffers.get(countBufHandle);
        const base = this.stageDrawBindings(pipe, p + 24, 6);
        this.passInts[base] = argOff;
        this.passInts[base + 1] = count;
        this.passInts[base + 2] = countOff;
        this.passIntLen = base + 3;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passObjs[this.passObjLen++] = argBuf.raw;
        this.passObjs[this.passObjLen++] = countBuf ? countBuf.raw : null;
        this.passOpKinds[this.passOpCount++] = PASS_OP_MULTI_DRAW_INDIRECT;
        break;
      }
      case 38: { // MultiDrawIndexedIndirect
        if (!this.passActive) break;
        const pipe = dv.getUint32(p, true);
        const idxBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const idxOff = dv.getUint32(p + 8, true);
        const idxSize = dv.getUint32(p + 12, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 16, true));
        const argOff = dv.getUint32(p + 20, true);
        const count = dv.getUint32(p + 24, true);
        const countBufHandle = dv.getUint32(p + 28, true);
        const countOff = dv.getUint32(p + 32, true);
        const rpObj = this.resolveRenderPipeline(pipe);
        if (!rpObj || !idxBuf || !argBuf) break;
        const countBuf = countBufHandle === NONE_HANDLE ? null : this.buffers.get(countBufHandle);
        const base = this.stageDrawBindings(pipe, p + 36, 8);
        this.passInts[base] = idxOff;
        this.passInts[base + 1] = idxSize;
        this.passInts[base + 2] = argOff;
        this.passInts[base + 3] = count;
        this.passInts[base + 4] = countOff;
        this.passIntLen = base + 5;
        this.passObjs[this.passObjLen++] = rpObj;
        this.passObjs[this.passObjLen++] = idxBuf.raw;
        this.passObjs[this.passObjLen++] = argBuf.raw;
        this.passObjs[this.passObjLen++] = countBuf ? countBuf.raw : null;
        this.passOpKinds[this.passOpCount++] = PASS_OP_MULTI_DRAW_INDEXED_INDIRECT;
        break;
      }
      case 39: { // ConfigureScreen (applied cleanly between frames before the next frame starts)
        const hdr = dv.getUint32(p, true) !== 0;
        const p3 = dv.getUint32(p + 4, true) !== 0;
        this.pendingScreenConfig = { hdr, p3 };
        break;
      }
      default: {
        throw new Error(`unknown WRCS opcode ${op}`);
      }
    }
  }

  private resolveRenderPipeline(pipeIdx: number): GPURenderPipeline | undefined {
    if (!this.passTargetValid) return undefined;
    const key = this.passTargetKey;
    if (key >= 0 && this.renderPipeLastKey[pipeIdx] === key) {
      return this.renderPipeLastObj[pipeIdx] || undefined;
    }
    const map = this.renderPipelines[pipeIdx];
    const p = this.manifest.pipelines[pipeIdx];
    const layout = this.pipelineLayouts[pipeIdx];
    if (!map || !p || !layout) return undefined;
    const mapKey: number | string =
      key >= 0 ? key : `${this.passTargetFormats.join(",")}|${this.passHasDepth ? 1 : 0}`;
    let rp = map.get(mapKey);
    if (!rp) {
      const mod = this.getOrCreateModule(p.shader);
      const tKey = `${this.passTargetFormats.join(",")}|${this.passHasDepth ? 1 : 0}`;
      rp = this.device.createRenderPipeline(
        this.makeRenderPipelineDesc(p, mod, layout.pl, this.passTargetFormats, this.passHasDepth, tKey),
      );
      map.set(mapKey, rp);
    }
    if (key >= 0) {
      this.renderPipeLastKey[pipeIdx] = key;
      this.renderPipeLastObj[pipeIdx] = rp;
    }
    return rp;
  }

  private handleHostRequest(req: number, service: string, body: Uint8Array): void {
    if (service === "environment") {
      const out = new Uint8Array(15);
      const dv = new DataView(out.buffer);
      out[0] = window.matchMedia?.("(prefers-reduced-motion: reduce)").matches ? 1 : 0;
      dv.setUint32(1, Math.floor(Date.now() / 1000), true);
      dv.setUint32(5, Math.round((window.devicePixelRatio || 1) * 1024), true);
      out[9] = 0;
      dv.setUint32(10, 0, true);
      out[14] = window.matchMedia?.("(prefers-color-scheme: light)").matches ? 1 : 0;
      this.setRequest(req, out.length, out);
      return;
    }
    if (service === "cursor") {
      this.canvas.style.cursor = TEXT_DEC.decode(body) || "default";
      this.setRequest(req, 0, EMPTY_U8);
      return;
    }
    if (service === "net/connect") {
      this.setRequest(req, REQUEST_PENDING);
      this.net.connect(TEXT_DEC.decode(body)).then(
        (id) => {
          const out = new Uint8Array(4);
          new DataView(out.buffer).setUint32(0, id, true);
          this.setRequest(req, 4, out);
        },
        () => this.setRequest(req, REQUEST_FAILED),
      );
      return;
    }
    if (service === "net/send" && body.length >= 4) {
      const conn = new DataView(body.buffer, body.byteOffset, 4).getUint32(0, true);
      const ok = this.net.send(conn, body.subarray(4));
      this.setRequest(req, ok ? 0 : REQUEST_FAILED, ok ? EMPTY_U8 : null);
      return;
    }
    if (service.startsWith("ui/") || service.startsWith("auth/") || service.startsWith("trade/") || service.startsWith("guild/") || service.startsWith("verify/") || service.startsWith("replay/")) {
      this.setRequest(req, REQUEST_PENDING);
      Promise.resolve(this.overlay?.handleHostService?.(service, body)).then(
        (res: Uint8Array | string | null | undefined) => {
          const bytes =
            res instanceof Uint8Array
              ? res
              : typeof res === "string"
                ? TEXT_ENC.encode(res)
                : EMPTY_U8;
          this.setRequest(req, bytes.length, bytes);
        },
        () => this.setRequest(req, REQUEST_FAILED),
      );
      return;
    }
    this.setRequest(req, REQUEST_FAILED);
  }

  // ---- Main Frame Loop & Calibration ------------------------------------------------------------

  private startLoop(): void {
    this.running = true;
    const step = (rafTs: number) => {
      if (!this.running) return;
      try {
        if (this.recovering) return;
        const t0 = performance.now();
        if (this.prevRafTs > 0 && rafTs > this.prevRafTs) {
          this.lastRafMs = this.lastRafMs * 0.8 + (rafTs - this.prevRafTs) * 0.2;
        }
        this.prevRafTs = rafTs;

        // Apply deferred ConfigureScreen cleanly between frames (never mid-frame).
        if (this.pendingScreenConfig) {
          const cfg = this.pendingScreenConfig;
          this.pendingScreenConfig = null;
          this.configureCanvas(cfg.hdr, cfg.p3);
        }
        // Reset per-frame debug label (matches native Gpu::begin_frame).
        this.currentLabel = "";

        this.pollGamepads();
        this.pumpTicks(t0);
        this.pumpAudio();

        if (this.canvasRectDirty) this.syncCanvasMetrics();
        const dpr = Math.min(window.devicePixelRatio || 1, 2);
        const w = Math.max(1, Math.floor(this.canvasCssW * dpr));
        const h = Math.max(1, Math.floor(this.canvasCssH * dpr));
        if (this.canvas.width !== w || this.canvas.height !== h) {
          this.canvas.width = w;
          this.canvas.height = h;
        }

        const simTime = this.overlay?.getFrameTime?.((t0 - this.startPerf) * 0.001) ?? (t0 - this.startPerf) * 0.001;
        if (this.frameFn) {
          this.frameFn(simTime, w, h);
        }
        this.flushActivePass();
        this.flush();
        this.shrinkUploadRing();

        this.lastFrameMs = performance.now() - t0;
        this.frameCount++;

        if (this.calibrateMode) {
          this.calFrameTimes.push(this.lastFrameMs);
          if (this.calFrameTimes.length > 64) this.calFrameTimes.shift();

          // On browsers without timestamp-query, measure wall GPU completion via onSubmittedWorkDone().
          if (!this.tsQuerySet && !this.calWorkDoneInFlight) {
            this.calWorkDoneInFlight = true;
            const submitAt = t0;
            this.device.queue.onSubmittedWorkDone().then(
              () => {
                const gpuMs = performance.now() - submitAt;
                this.calGpuFrameTimes.push(gpuMs);
                if (this.calGpuFrameTimes.length > 64) this.calGpuFrameTimes.shift();
                this.calWorkDoneInFlight = false;
              },
              () => {
                this.calWorkDoneInFlight = false;
              },
            );
          }

          if (this.frameCount >= 24 && (this.frameCount % 8 === 0 || !(window as any).__wrelaCalibration)) {
            const pickMedian = (arr: number[]) => {
              if (arr.length === 0) return 0;
              const s = [...arr].sort((a, b) => a - b);
              return s[Math.floor(s.length / 2)] || 0;
            };
            const cpuMed = pickMedian(this.calFrameTimes);
            const gpuMed = pickMedian(this.calGpuFrameTimes);
            const passBreakdown: Record<string, number> = {};
            for (const [k, v] of this.calPassUs) passBreakdown[k] = Number(v.toFixed(1));
            (window as any).__wrelaCalibration = {
              browser: navigator.userAgent,
              adapter: (this.adapter.info as any)?.device || (this.adapter.info as any)?.description || "webgpu",
              cold_compile_ms: Number(this.coldCompileMs.toFixed(2)),
              median_frame_ms: Number((gpuMed > 0 ? gpuMed : cpuMed).toFixed(3)),
              median_cpu_frame_ms: Number(cpuMed.toFixed(3)),
              median_gpu_frame_ms: Number(gpuMed.toFixed(3)),
              timestamp_query: Boolean(this.tsQuerySet),
              pass_us: passBreakdown,
              vram_live_mib: Number((this.vramLive / 1048576).toFixed(2)),
              vram_peak_mib: Number((this.vramPeak / 1048576).toFixed(2)),
              wasm_linear_mib: Number((this.memory.buffer.byteLength / 1048576).toFixed(2)),
              frames_sampled: Math.max(this.calGpuFrameTimes.length, this.calFrameTimes.length),
            };
          }
        }

        if (this.overlay?.onFrameTick) {
          const m = this.frameTickMetrics;
          m.fps = this.lastRafMs > 0 ? 1000 / this.lastRafMs : 60;
          m.frameMs = this.lastFrameMs;
          m.vramLiveMib = this.vramLive / 1048576;
          m.vramPeakMib = this.vramPeak / 1048576;
          m.vramBudgetMib = this.vramBudgetMib;
          m.wasmMib = this.memory.buffer.byteLength / 1048576;
          m.epoch = this.deviceEpoch;
          this.overlay.onFrameTick(m);
        }
      } catch (err: any) {
        const msg = err?.message || String(err);
        this.validationErrors.push(`frame error: ${msg}`);
        console.error("[wrela-host] frame error:", err);
      } finally {
        if (this.running) requestAnimationFrame(step);
      }
    };
    requestAnimationFrame(step);
  }

  getDiagnostics() {
    return {
      ok: this.validationErrors.length === 0,
      frameCount: this.frameCount,
      coldCompileMs: Number(this.coldCompileMs.toFixed(1)),
      lastFrameMs: Number(this.lastFrameMs.toFixed(2)),
      vramLiveMib: Number((this.vramLive / 1048576).toFixed(1)),
      vramPeakMib: Number((this.vramPeak / 1048576).toFixed(1)),
      vramBudgetMib: this.vramBudgetMib,
      wasmLinearMib: Number((this.memory?.buffer?.byteLength || 0) / 1048576),
      deviceEpoch: this.deviceEpoch,
      validationErrors: [...this.validationErrors],
      crossOriginIsolated: self.crossOriginIsolated,
      workers: this.workers.length,
      replayLoaded: Boolean(this.replayState),
    };
  }
}

// Auto-boot on page load.
const canvas = document.getElementById("wrela-canvas") as HTMLCanvasElement | null;
if (canvas) {
  const host = new WrelaBrowserHost(canvas, "/build/");
  host.boot().catch((err) => {
    console.error("[wrela-host] boot failed:", err);
    const txt = document.getElementById("load-text");
    if (txt) txt.textContent = `Boot error: ${err?.message || err}`;
    (window as any).__wrelaBootError = String(err?.message || err);
  });
}
