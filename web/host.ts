// Thin hand-rolled browser WebGPU + WASM host for wrela-next (zero JS frameworks).
//
// Decodes WRCS v14 command batches directly into `navigator.gpu`, runs shared-memory WASM
// threads (`std::par`), OPFS/IndexedDB storage (`std::store`), WebTransport/WebSocket
// networking (`std::net`), AudioWorklet sound (`std::audio`), Gamepad/Keyboard/PointerLock
// input (`std::input`), HDR / Display P3 presentation (`ConfigureScreen`), explicit
// post-submit `.destroy()` with a live VRAM ledger and bounded 8 MiB upload ring,
// automatic `device.lost` recovery, and `?calibrate=1` per-pass browser calibration.

import { mountOverlay } from "./ui/overlay.js";
import { parseReplayUrl, encodeReplayUrl } from "./ui/replay.js";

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
const AUDIO_OUT = 0x13_0000;
const AUDIO_QUANTUM = 128;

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

const FORMAT_BPP: readonly number[] = [
  4, 8, 4, 2, 4, 4, 4, 1, 2, 4, 8, 16, 8, 4, 1, 1, 1, 1, 1, 1,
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
  kind: number;
  writable: boolean;
  transient: boolean;
  bytes: number;
  tag: number;
  views: Map<string, GPUTextureView>;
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

interface RecordedPass {
  screen: boolean;
  colors: Array<{
    handle: number;
    level: number;
    layer: number;
    load: number;
    clear: [number, number, number, number];
    discard: boolean;
  }>;
  depth: {
    handle: number;
    layer: number;
    load: number;
    clear: number;
    discard: boolean;
  } | null;
  join: boolean;
  label: string;
  ops: Array<() => void>;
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

// ---- Network: WebTransport with automatic WebSocket fallback ------------------------------------

class WrelaNet {
  private nextConn = 1;
  private conns = new Map<number, { kind: "wt" | "ws"; send: (data: Uint8Array) => void; close: () => void }>();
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
        const writer = wt.datagrams.writable.getWriter();
        const reader = wt.datagrams.readable.getReader();
        this.conns.set(id, {
          kind: "wt",
          send: (d) => { writer.write(d).catch(() => {}); },
          close: () => { wt.close(); },
        });
        this.onState(id, true);
        (async () => {
          try {
            while (true) {
              const { value, done } = await reader.read();
              if (done) break;
              if (value) this.onMessage(id, new Uint8Array(value));
            }
          } finally {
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
    ws.onopen = () => this.onState(id, true);
    ws.onmessage = (ev) => {
      if (ev.data instanceof ArrayBuffer) {
        this.onMessage(id, new Uint8Array(ev.data));
      }
    };
    ws.onclose = () => {
      this.conns.delete(id);
      this.onState(id, false);
    };
    this.conns.set(id, {
      kind: "ws",
      send: (d) => { if (ws.readyState === WebSocket.OPEN) ws.send(d); },
      close: () => ws.close(),
    });
    return id;
  }

  send(conn: number, bytes: Uint8Array): boolean {
    const c = this.conns.get(conn);
    if (!c) return false;
    c.send(bytes);
    return true;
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
  private renderPipelines: Array<Map<string, GPURenderPipeline>> = [];
  private pipelineLayouts: Array<{ bgl: GPUBindGroupLayout; pl: GPUPipelineLayout } | null> = [];

  private buffers = new Map<number, TrackedBuf>();
  private textures = new Map<number, TrackedTex>();
  private samplers = new Map<number, GPUSampler>();
  private bindGroupCache = new Map<string, GPUBindGroup>();
  private pendingDestroyBuffers: GPUBuffer[] = [];
  private pendingDestroyTextures: GPUTexture[] = [];

  // Uniform & upload rings (bounded 8 MiB upload ceiling).
  private uniformBuf!: GPUBuffer;
  private uniformCap = UNIFORM_RING_START;
  private uniformData = new Uint8Array(UNIFORM_RING_START);
  private uniformOff = 0;

  private uploadBuf!: GPUBuffer;
  private uploadCap = UPLOAD_START;
  private uploadData = new Uint8Array(UPLOAD_START);
  private uploadOff = 0;

  private debugFlagBuf!: GPUBuffer;
  private encoder: GPUCommandEncoder | null = null;
  private activePass: RecordedPass | null = null;
  private currentLabel = "";

  // VRAM accounting (6 tags: Atlas, Substance, Index, RadianceCache, Targets, Scratch).
  vramLive = 0;
  vramPeak = 0;
  vramByTag = [0, 0, 0, 0, 0, 0];
  vramBudgetMib = 512;

  // Device capabilities, HDR/P3 screen state, epoch.
  private featureMask = 0;
  private screenFormat: GPUTextureFormat = "rgba8unorm";
  private screenBits = 0;
  private headroom = 1000;
  private deviceEpoch = 0;
  private supportsTransient = false;
  private uniformAlign = 256;

  // Requests, storage, net, input, audio, workers.
  private requests = new Map<number, RequestSlot>();
  private storage = new WrelaStorage();
  private net: WrelaNet;
  private inputQueue: Uint32Array[] = [];
  private payloads = new Map<string, Uint8Array>();
  private nextPayloadSerial = 1;
  private prevPadButtons: number[][] = [];
  private prevPadAxes: number[][] = [];
  private workers: Worker[] = [];
  private audioCtx: AudioContext | null = null;
  private audioSab: SharedArrayBuffer | null = null;
  private audioWorkletReady = false;
  private audioTask = 0;
  private audioCtxPtr = 0;

  // Diagnostics & calibration.
  validationErrors: string[] = [];
  logs: string[] = [];
  coldCompileMs = 0;
  frameCount = 0;
  lastFrameMs = 0;
  private startPerf = performance.now();
  private running = false;
  private replayState: any = null;
  private overlay: any = null;
  private calibrateMode = false;
  private calFrameTimes: number[] = [];
  private calPassNames: string[] = [];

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

  private setLoadProgress(pct: number, label: string): void {
    const bar = document.getElementById("load-bar");
    const txt = document.getElementById("load-text");
    if (bar) bar.style.transform = `scaleX(${Math.max(0, Math.min(1, pct))})`;
    if (txt) txt.textContent = label;
  }

  async boot(): Promise<void> {
    const params = new URLSearchParams(location.search);
    this.calibrateMode = params.get("calibrate") === "1";

    // Parse instant URL-shareable deterministic replay (#replay=... or ?replay=...).
    this.replayState = parseReplayUrl(location.href);

    // Mount controller-first HTML/CSS/SVG UI overlay immediately so HUD & loading bar are responsive.
    this.overlay = mountOverlay({
      host: this,
      replay: this.replayState,
      onReplayShare: (state: any) => encodeReplayUrl(state),
      onInputEvent: (kind: number, mods: number, a: number, b: number, c: number, d: number) =>
        this.pushInputEvent(kind, mods, a, b, c, d),
    });

    this.setLoadProgress(0.08, "Opening WebGPU adapter…");
    await this.openDevice();

    this.setLoadProgress(0.2, "Loading manifest & shaders…");
    const manifestResp = await fetch(`${this.buildBase}manifest.json`);
    if (!manifestResp.ok) {
      throw new Error(`failed to fetch manifest.json: HTTP ${manifestResp.status}`);
    }
    this.manifest = await manifestResp.json();
    if (this.manifest.manifest_version !== MANIFEST_VERSION || this.manifest.stream_version !== WRCS_VERSION) {
      throw new Error(
        `ABI mismatch: manifest=${this.manifest.manifest_version}/${this.manifest.stream_version} expected=${MANIFEST_VERSION}/${WRCS_VERSION}`,
      );
    }

    // Fetch unique WGSL modules in parallel (at most 6 modules after Phase 3!).
    const uniqueShaders = [...new Set(this.manifest.pipelines.map((p) => p.shader))];
    const wasmPromise = fetch(`${this.buildBase}${this.manifest.wasm}`).then((r) => {
      if (!r.ok) throw new Error(`failed to fetch ${this.manifest.wasm}: HTTP ${r.status}`);
      return r.arrayBuffer();
    });

    const shaderTexts = await Promise.all(
      uniqueShaders.map(async (name) => {
        const r = await fetch(`${this.buildBase}${name}`);
        if (!r.ok) throw new Error(`failed to fetch ${name}: HTTP ${r.status}`);
        return [name, await r.text()] as const;
      }),
    );
    for (const [name, src] of shaderTexts) this.shaderSources.set(name, src);

    this.setLoadProgress(0.45, `Compiling ${uniqueShaders.length} WGSL modules & pipelines…`);
    const tCompile0 = performance.now();
    await this.compileAllPipelines();
    this.coldCompileMs = performance.now() - tCompile0;

    this.setLoadProgress(0.85, "Instantiating WASM engine…");
    const wasmBytes = await wasmPromise;
    await this.instantiateWasm(wasmBytes);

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

    // Adaptive VRAM budget tier (matches Phase 4 desktop / 8 GiB laptop / 256 MiB fallback).
    const envVram = Number(params.get("vram"));
    if (Number.isFinite(envVram) && envVram >= 128) {
      this.vramBudgetMib = Math.floor(envVram);
    } else if (this.device.limits.maxBufferSize <= 256 * 1024 * 1024) {
      this.vramBudgetMib = 256;
    } else if (typeof (navigator as any).deviceMemory === "number" && (navigator as any).deviceMemory <= 8) {
      this.vramBudgetMib = 512;
    } else {
      this.vramBudgetMib = 1024;
    }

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
    const tallyWords = Math.max(1, this.manifest?.tally_words || 1);
    this.debugFlagBuf = this.device.createBuffer({
      label: "debug flag",
      size: tallyWords * 4,
      usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
    });
    this.trackAlloc(5, this.uniformCap + this.uploadCap + tallyWords * 4);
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
      this.screenBits = (hdrOn ? 1 : 0) | (p3On ? 2 : 0);
    } catch {
      this.ctx.configure({
        device: this.device,
        format: "rgba8unorm",
        alphaMode: "premultiplied",
        usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
      });
      this.screenFormat = "rgba8unorm";
      this.screenBits = 0;
      this.headroom = 1000;
    }
  }

  private async recoverDevice(): Promise<void> {
    this.deviceEpoch += 1;
    this.buffers.clear();
    this.textures.clear();
    this.samplers.clear();
    this.bindGroupCache.clear();
    this.shaderModules.clear();
    this.bglCache.clear();
    this.vramLive = 0;
    this.vramByTag.fill(0);
    await this.openDevice();
    await this.compileAllPipelines();
  }

  async triggerSyntheticDeviceLoss(): Promise<number> {
    (this as any)._testingLoss = true;
    this.device.destroy();
    await new Promise((r) => setTimeout(r, 120));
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
    this.pipelineLayouts = new Array(n).fill(null);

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
      if (eager && !p.conditional) {
        const mod = this.getOrCreateModule(p.shader);
        const layout = this.pipelineLayouts[i]!;
        if (p.kind === "compute") {
          tasks.push(
            this.device
              .createComputePipelineAsync({
                label: p.name,
                layout: layout.pl,
                compute: { module: mod, entryPoint: p.entry! },
              })
              .then((cp) => {
                this.computePipelines[i] = cp;
              }),
          );
        } else {
          for (const t of p.targets || []) {
            const colors = t.screen ? [this.screenFormat] : t.colors;
            const tKey = `${colors.join(",")}|${t.depth ? 1 : 0}`;
            tasks.push(
              this.device.createRenderPipelineAsync(this.makeRenderPipelineDesc(p, mod, layout.pl, colors, t.depth, tKey)).then((rp) => {
                this.renderPipelines[i].set(tKey, rp);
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
    const desc: GPURenderPipelineDescriptor = {
      label: `${p.name}:${tKey}`,
      layout: pl,
      vertex: { module: mod, entryPoint: p.vertex_entry! },
      fragment: { module: mod, entryPoint: p.fragment_entry!, targets: colorTargets },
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
      compute: { module: this.getOrCreateModule(p.shader), entryPoint: p.entry! },
    });
    this.computePipelines[pipeIdx] = cp;
    return cp;
  }

  private async instantiateWasm(wasmBytes: ArrayBuffer): Promise<void> {
    const memSpec = this.manifest.wasm_abi?.memory || { initial: 256, maximum: 16384, shared: true };
    const canShare = Boolean(memSpec.shared && typeof SharedArrayBuffer !== "undefined" && self.crossOriginIsolated);
    this.memory = new WebAssembly.Memory({
      initial: memSpec.initial,
      maximum: memSpec.maximum ?? 16384,
      shared: canShare,
    });
    this.refreshViews();

    const imports: WebAssembly.Imports = {
      wrela: {
        memory: this.memory,
        submit: (ptr: number, len: number) => this.handleSubmit(ptr >>> 0, len >>> 0),
        request_status: (id: number) => this.handleRequestStatus(id >>> 0),
        request_take: (id: number, ptr: number) => this.handleRequestTake(id >>> 0, ptr >>> 0),
        limit: (idx: number) => this.handleLimit(idx >>> 0),
        audio: (task: number, ctx: number) => this.handleStartAudio(task >>> 0, ctx >>> 0),
        input: (ptr: number, cap: number) => this.handleDrainInput(ptr >>> 0, cap >>> 0),
        payload: (lo: number, hi: number, ptr: number, cap: number) =>
          this.handlePayload(lo >>> 0, hi >>> 0, ptr >>> 0, cap >>> 0),
        tick: (_task: number, _ctx: number, _hz: number) => {},
        keep: (_ptr: number, _len: number) => {},
        kept: (_ptr: number, _cap: number) => 0,
        clock: (ptr: number) => {
          this.refreshViews();
          this.dv.setFloat64(ptr >>> 0, (performance.now() - this.startPerf) * 0.001, true);
        },
        print: (ptr: number, len: number) => {
          this.refreshViews();
          const slice = new Uint8Array(this.u8.subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
          const line = new TextDecoder().decode(slice);
          this.logs.push(line);
          if (this.logs.length > 512) this.logs.shift();
          console.log(`[wrela] ${line}`);
        },
        phase: (_ptr: number, _len: number) => {},
      },
    };

    const compiled = await WebAssembly.compile(wasmBytes);
    this.instance = await WebAssembly.instantiate(compiled, imports);
    this.exports = this.instance.exports as Record<string, any>;

    // Spawn Web Worker pool for `std::par` when crossOriginIsolated + `__worker` export exist.
    if (canShare && typeof this.exports.__worker === "function") {
      const nWorkers = Math.max(0, Math.min((navigator.hardwareConcurrency || 4) - 1, 8));
      this.refreshViews();
      Atomics.store(new Int32Array(this.memory.buffer), PAR_HELPERS >> 2, nWorkers);
      for (let i = 0; i < nWorkers; i++) {
        const w = new Worker("/worker.js", { type: "module" });
        w.postMessage({ module: compiled, memory: this.memory, threadId: 3 + i });
        this.workers.push(w);
      }
    }

    if (typeof this.exports.init === "function") {
      this.exports.init();
    }
  }

  private handleLimit(idx: number): number {
    const l = this.device.limits;
    const clamp32 = (v: number) => Math.min(0xffff_ffff, Math.max(0, Math.floor(v)));
    switch (idx) {
      case 0: return clamp32(l.maxTextureDimension2D);
      case 1: return clamp32(Math.min(l.maxBufferSize, l.maxStorageBufferBindingSize));
      case 2: return clamp32(l.maxStorageBuffersPerShaderStage);
      case 3: return clamp32(l.maxUniformBufferBindingSize);
      case 4: return clamp32(l.maxComputeWorkgroupStorageSize);
      case 5: return clamp32(l.maxComputeInvocationsPerWorkgroup);
      case 6: return clamp32(l.maxComputeWorkgroupSizeX);
      case 7: return clamp32(l.maxComputeWorkgroupSizeY);
      case 8: return clamp32(l.maxComputeWorkgroupSizeZ);
      case 9: return clamp32(l.maxComputeWorkgroupsPerDimension);
      case 10: return this.featureMask >>> 0;
      case 11: return (this.adapter.info as any)?.subgroupMinSize || 32;
      case 12: return (this.adapter.info as any)?.subgroupMaxSize || 32;
      case 13: return 20_000_000;
      case 14: return this.screenBits >>> 0;
      case 15: return this.headroom >>> 0;
      case 16: return this.deviceEpoch >>> 0;
      case 17: return 2_441_406;
      case 18: return this.vramBudgetMib >>> 0;
      default: return 0;
    }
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

  private pumpAudio(): void {
    if (!this.audioWorkletReady || !this.audioSab || typeof this.exports.__audio !== "function") return;
    const ctrl = new Int32Array(this.audioSab, 0, 4);
    const ring = new Float32Array(this.audioSab, 16);
    const cap = ring.length >> 1;
    let writeIdx = Atomics.load(ctrl, 0);
    const readIdx = Atomics.load(ctrl, 1);
    while (((writeIdx - readIdx) & (cap - 1)) < cap - AUDIO_QUANTUM * 2) {
      this.exports.__audio(2, this.audioTask, this.audioCtxPtr);
      this.refreshViews();
      const left = AUDIO_OUT >> 2;
      const right = left + AUDIO_QUANTUM;
      for (let i = 0; i < AUDIO_QUANTUM; i++) {
        const pos = ((writeIdx + i) & (cap - 1)) * 2;
        ring[pos] = this.f32[left + i];
        ring[pos + 1] = this.f32[right + i];
      }
      writeIdx = (writeIdx + AUDIO_QUANTUM) & (cap - 1);
      Atomics.store(ctrl, 0, writeIdx);
    }
  }

  // ---- Input: Gamepad API (primary), Keyboard, Pointer / Pointer Lock ---------------------------

  pushInputEvent(kind: number, mods: number, a: number, b: number, c: number, d: number): void {
    if (this.inputQueue.length >= 256) return;
    const ev = new Uint32Array(6);
    ev[0] = kind >>> 0;
    ev[1] = mods >>> 0;
    ev[2] = a >>> 0;
    ev[3] = b >>> 0;
    ev[4] = c >>> 0;
    ev[5] = d >>> 0;
    this.inputQueue.push(ev);
  }

  private pushNetMessage(conn: number, bytes: Uint8Array): void {
    const serial = this.nextPayloadSerial++;
    const lo = serial >>> 0;
    const hi = Math.floor(serial / 0x1_0000_0000) >>> 0;
    this.payloads.set(`${hi}:${lo}`, bytes);
    this.pushInputEvent(13, 0, conn, lo, hi, bytes.length);
  }

  private handleDrainInput(ptr: number, cap: number): number {
    this.refreshViews();
    const n = Math.min(this.inputQueue.length, cap);
    for (let i = 0; i < n; i++) {
      const ev = this.inputQueue[i];
      const base = (ptr + i * 24) >>> 2;
      for (let w = 0; w < 6; w++) this.u32[base + w] = ev[w];
    }
    this.inputQueue.splice(0, n);
    return n;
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

  private installInputListeners(): void {
    const f32Bits = (v: number): number => {
      const tmp = new DataView(new ArrayBuffer(4));
      tmp.setFloat32(0, v, true);
      return tmp.getUint32(0, true);
    };
    const mods = (e: KeyboardEvent | MouseEvent): number =>
      (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0);

    this.canvas.addEventListener("pointermove", (e) => {
      const rect = this.canvas.getBoundingClientRect();
      const x = (e.clientX - rect.left) * (this.canvas.width / Math.max(1, rect.width));
      const y = (e.clientY - rect.top) * (this.canvas.height / Math.max(1, rect.height));
      this.pushInputEvent(1, mods(e), f32Bits(x), f32Bits(y), 0, 0);
    });
    this.canvas.addEventListener("pointerdown", (e) => {
      const rect = this.canvas.getBoundingClientRect();
      const x = (e.clientX - rect.left) * (this.canvas.width / Math.max(1, rect.width));
      const y = (e.clientY - rect.top) * (this.canvas.height / Math.max(1, rect.height));
      this.pushInputEvent(2, mods(e), f32Bits(x), f32Bits(y), e.button, 0);
    });
    this.canvas.addEventListener("pointerup", (e) => {
      const rect = this.canvas.getBoundingClientRect();
      const x = (e.clientX - rect.left) * (this.canvas.width / Math.max(1, rect.width));
      const y = (e.clientY - rect.top) * (this.canvas.height / Math.max(1, rect.height));
      this.pushInputEvent(3, mods(e), f32Bits(x), f32Bits(y), e.button, 0);
    });
    this.canvas.addEventListener("wheel", (e) => {
      this.pushInputEvent(4, mods(e), f32Bits(e.clientX), f32Bits(e.clientY), f32Bits(e.deltaX), f32Bits(e.deltaY));
    }, { passive: true });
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
    const pads = navigator.getGamepads ? navigator.getGamepads() : [];
    const f32Bits = (v: number): number => {
      const tmp = new DataView(new ArrayBuffer(4));
      tmp.setFloat32(0, v, true);
      return tmp.getUint32(0, true);
    };
    for (let p = 0; p < Math.min(4, pads.length); p++) {
      const pad = pads[p];
      if (!pad) continue;
      const prevB = (this.prevPadButtons[p] ||= []);
      const prevA = (this.prevPadAxes[p] ||= []);
      for (let b = 0; b < Math.min(17, pad.buttons.length); b++) {
        const val = pad.buttons[b].value;
        const pressed = pad.buttons[b].pressed ? 1 : 0;
        const packed = Math.round(val * 1000) * 2 + pressed;
        if (prevB[b] !== packed) {
          prevB[b] = packed;
          this.pushInputEvent(8, 0, p, b, f32Bits(val), pressed);
          this.overlay?.onGamepadButton?.(p, b, pressed === 1, val);
        }
      }
      for (let a = 0; a < Math.min(4, pad.axes.length); a++) {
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
    const cb = this.encoder.finish();
    this.encoder = null;
    this.device.queue.submit([cb]);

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

  private stageUniform(bytes: Uint8Array): number {
    const off = alignTo(this.uniformOff, this.uniformAlign);
    const need = off + bytes.length;
    if (need > this.uniformCap) {
      this.flush();
      const nextCap = Math.max(this.uniformCap * 2, alignTo(bytes.length, 4096));
      this.trackFree(5, this.uniformCap);
      this.pendingDestroyBuffers.push(this.uniformBuf);
      this.uniformCap = nextCap;
      this.uniformData = new Uint8Array(nextCap);
      this.uniformBuf = this.device.createBuffer({
        label: "uniform ring",
        size: nextCap,
        usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST,
      });
      this.trackAlloc(5, nextCap);
      this.uniformData.set(bytes, 0);
      this.uniformOff = alignTo(bytes.length, this.uniformAlign);
      return 0;
    }
    this.uniformData.set(bytes, off);
    this.uniformOff = alignTo(need, this.uniformAlign);
    return off;
  }

  private getTextureView(tex: TrackedTex, levelWord: number, layerWord: number, dim: GPUTextureViewDimension, storage: boolean): GPUTextureView {
    const key = `${levelWord}:${layerWord}:${dim}:${storage ? 1 : 0}`;
    let view = tex.views.get(key);
    if (!view) {
      const baseMipLevel = levelWord > 0 ? levelWord - 1 : 0;
      const mipLevelCount = levelWord > 0 || storage ? 1 : tex.levels;
      const baseArrayLayer = layerWord > 0 ? layerWord - 1 : 0;
      const arrayLayerCount =
        dim === "3d" ? 1 : layerWord > 0 ? 1 : tex.depth;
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

  private makeBindGroup(pipeIdx: number, rawBindings: Array<[number, number, number]>): GPUBindGroup | null {
    const p = this.manifest.pipelines[pipeIdx];
    const layout = this.pipelineLayouts[pipeIdx];
    if (!p || !layout) return null;

    let key = `${pipeIdx}`;
    for (let i = 0; i < rawBindings.length; i++) {
      const b = rawBindings[i];
      key += `|${b[0]},${b[1]},${b[2]}`;
    }
    const hit = this.bindGroupCache.get(key);
    if (hit) return hit;

    const entries: GPUBindGroupEntry[] = [];
    if (p.uniform) {
      entries.push({
        binding: p.uniform.binding,
        resource: { buffer: this.uniformBuf, offset: 0, size: p.uniform.size },
      });
    }
    for (let i = 0; i < p.bindings.length; i++) {
      const mb = p.bindings[i];
      const [handle, w1, w2] = rawBindings[i];
      if (mb.kind === "read" || mb.kind === "read_write") {
        const buf = this.buffers.get(handle);
        if (!buf) return null;
        entries.push({ binding: mb.binding, resource: { buffer: buf.raw, offset: w1, size: w2 } });
      } else if (mb.kind.includes("sampler")) {
        const samp = this.samplers.get(handle);
        if (!samp) return null;
        entries.push({ binding: mb.binding, resource: samp });
      } else {
        const tex = this.textures.get(handle);
        if (!tex) return null;
        const dim: GPUTextureViewDimension = mb.kind.includes("3d")
          ? "3d"
          : mb.kind.includes("array")
            ? "2d-array"
            : mb.kind.includes("cube")
              ? "cube"
              : "2d";
        const storage = mb.kind.startsWith("storage_");
        entries.push({ binding: mb.binding, resource: this.getTextureView(tex, w1, w2, dim, storage) });
      }
    }
    if (p.debug_flag !== undefined) {
      entries.push({ binding: p.debug_flag, resource: { buffer: this.debugFlagBuf } });
    }
    const bg = this.device.createBindGroup({ layout: layout.bgl, entries });
    if (this.bindGroupCache.size > 4096) this.bindGroupCache.clear();
    this.bindGroupCache.set(key, bg);
    return bg;
  }

  private flushActivePass(): void {
    const pass = this.activePass;
    if (!pass) return;
    this.activePass = null;
    const enc = this.takeEncoder();

    const colorAttachments: GPURenderPassColorAttachment[] = [];
    for (const c of pass.colors) {
      const view =
        c.handle === SCREEN_HANDLE
          ? this.ctx.getCurrentTexture().createView()
          : this.getTextureView(this.textures.get(c.handle)!, c.level + 1, c.layer + 1, "2d", false);
      colorAttachments.push({
        view,
        loadOp: c.load === 1 ? "load" : "clear",
        storeOp: c.discard ? "discard" : "store",
        clearValue: { r: c.clear[0], g: c.clear[1], b: c.clear[2], a: c.clear[3] },
      });
    }
    const desc: GPURenderPassDescriptor = { label: pass.label || "pass", colorAttachments };
    if (pass.depth) {
      const dTex = this.textures.get(pass.depth.handle)!;
      desc.depthStencilAttachment = {
        view: this.getTextureView(dTex, 1, pass.depth.layer + 1, "2d", false),
        depthLoadOp: pass.depth.load === 1 ? "load" : "clear",
        depthStoreOp: pass.depth.discard ? "discard" : "store",
        depthClearValue: pass.depth.clear,
      };
    }
    const rp = enc.beginRenderPass(desc);
    (this as any)._liveRp = rp;
    for (let i = 0; i < pass.ops.length; i++) pass.ops[i]();
    (this as any)._liveRp = null;
    rp.end();
  }

  private handleSubmit(ptr: number, len: number): void {
    this.refreshViews();
    if (len < 12) return;
    const magic = this.dv.getUint32(ptr, true);
    const version = this.dv.getUint32(ptr + 4, true);
    const bodyLen = this.dv.getUint32(ptr + 8, true);
    if (magic !== WRCS_MAGIC || version !== WRCS_VERSION) {
      throw new Error(`invalid WRCS header: magic=0x${magic.toString(16)} ver=${version}`);
    }

    let pos = ptr + 12;
    const end = pos + bodyLen;
    while (pos < end) {
      const op = this.dv.getUint32(pos, true);
      const payLen = this.dv.getUint32(pos + 4, true);
      const p = pos + 8;
      pos = p + payLen;
      this.execOp(op, p, payLen);
    }
  }

  private readBindingsAndUniforms(base: number): {
    bindings: Array<[number, number, number]>;
    uniforms: Uint8Array;
  } {
    let at = base;
    const bCount = this.dv.getUint32(at, true);
    at += 4;
    const bindings: Array<[number, number, number]> = [];
    for (let i = 0; i < bCount; i++) {
      bindings.push([
        this.dv.getUint32(at, true),
        this.dv.getUint32(at + 4, true),
        this.dv.getUint32(at + 8, true),
      ]);
      at += 12;
    }
    const uLen = this.dv.getUint32(at, true);
    at += 4;
    const uniforms = uLen > 0 ? this.u8.subarray(at, at + uLen) : new Uint8Array(0);
    return { bindings, uniforms };
  }

  private execOp(op: number, p: number, _payLen: number): void {
    const dv = this.dv;
    switch (op) {
      case 1: { // CreateBuffer
        const handle = dv.getUint32(p, true);
        const size = dv.getUint32(p + 4, true);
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
        this.trackAlloc(tag, alloc);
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
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 16);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!bg) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        const pass = this.takeEncoder().beginComputePass({ label: this.currentLabel || this.manifest.pipelines[pipe].name });
        pass.setPipeline(cp);
        pass.setBindGroup(0, bg, dyn);
        pass.dispatchWorkgroups(gx, gy, gz);
        pass.end();
        break;
      }
      case 4: { // BeginScreenPass
        this.activePass = {
          screen: true,
          colors: [{
            handle: SCREEN_HANDLE,
            level: 0,
            layer: 0,
            load: 0,
            clear: [dv.getFloat32(p, true), dv.getFloat32(p + 4, true), dv.getFloat32(p + 8, true), dv.getFloat32(p + 12, true)],
            discard: false,
          }],
          depth: null,
          join: false,
          label: this.currentLabel || "screen pass",
          ops: [],
        };
        break;
      }
      case 5: { // Draw
        if (!this.activePass) break;
        const pipe = dv.getUint32(p, true);
        const verts = dv.getUint32(p + 4, true);
        const insts = dv.getUint32(p + 8, true);
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 12);
        const rpObj = this.resolveRenderPipeline(pipe, this.activePass);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!rpObj || !bg) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        this.activePass.ops.push(() => {
          const rp: GPURenderPassEncoder = (this as any)._liveRp;
          rp.setPipeline(rpObj);
          rp.setBindGroup(0, bg, dyn);
          rp.draw(verts, insts, 0, 0);
        });
        break;
      }
      case 6: // Present
      case 15: { // EndPass
        this.flushActivePass();
        break;
      }
      case 7: { // DestroyBuffer
        const handle = dv.getUint32(p, true);
        const b = this.buffers.get(handle);
        if (b) {
          this.buffers.delete(handle);
          this.bindGroupCache.clear();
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
        const writable = (fmtWord & TEX_WRITABLE) !== 0;
        const transient = (fmtWord & TEX_TRANSIENT) !== 0;
        const fmtIdx = fmtWord & 0xffff;
        const format = TEXTURE_FORMATS[fmtIdx] || "rgba8unorm";
        const isDepth = format === "depth32float";
        const dim: GPUTextureDimension = kind === 1 ? "3d" : "2d";

        let usage: number;
        if (transient) {
          usage = GPUTextureUsage.RENDER_ATTACHMENT | (this.supportsTransient ? (GPUTextureUsage as any).TRANSIENT_ATTACHMENT : 0);
        } else {
          usage = GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_SRC | GPUTextureUsage.COPY_DST;
          if (dim === "2d" && !format.startsWith("bc") && !format.startsWith("etc") && !format.startsWith("astc")) {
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
        const bpp = FORMAT_BPP[fmtIdx] || 4;
        const bytes = transient ? 0 : width * height * depth * bpp;
        const tag = kind === 1 ? (format === "r16float" ? 0 : format === "rgba8unorm" ? 1 : 3) : 4;
        this.textures.set(handle, { raw, width, height, depth, levels, format, kind, writable, transient, bytes, tag, views: new Map() });
        this.trackAlloc(tag, bytes);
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
        const bytesPerRow = Math.floor(len / Math.max(1, h));
        this.flush();
        this.device.queue.writeTexture(
          { texture: tex.raw, mipLevel: level, origin: { x, y, z: layer } },
          data,
          { bytesPerRow, rowsPerImage: h },
          { width: w, height: h, depthOrArrayLayers: 1 },
        );
        break;
      }
      case 11: { // DestroyTexture
        const handle = dv.getUint32(p, true);
        const t = this.textures.get(handle);
        if (t) {
          this.textures.delete(handle);
          this.bindGroupCache.clear();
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
        break;
      }
      case 13: { // DestroySampler
        this.samplers.delete(dv.getUint32(p, true));
        this.bindGroupCache.clear();
        break;
      }
      case 14: { // BeginPass
        const count = dv.getUint32(p, true);
        const flags = dv.getUint32(p + 4, true);
        let at = p + 8;
        const colors: RecordedPass["colors"] = [];
        let isScreen = false;
        for (let i = 0; i < count; i++) {
          const handle = dv.getUint32(at, true);
          if (handle === SCREEN_HANDLE) isScreen = true;
          colors.push({
            handle,
            level: dv.getUint32(at + 4, true),
            layer: dv.getUint32(at + 8, true),
            load: dv.getUint32(at + 12, true),
            clear: [
              dv.getFloat32(at + 16, true),
              dv.getFloat32(at + 20, true),
              dv.getFloat32(at + 24, true),
              dv.getFloat32(at + 28, true),
            ],
            discard: ((flags >> (PASS_COLOR_DONT_CARE_SHIFT + i)) & 1) !== 0,
          });
          at += 32;
        }
        const dHandle = dv.getUint32(at, true);
        const depth =
          dHandle === NONE_HANDLE
            ? null
            : {
                handle: dHandle,
                layer: dv.getUint32(at + 4, true),
                load: dv.getUint32(at + 8, true),
                clear: dv.getFloat32(at + 12, true),
                discard: (flags & PASS_DEPTH_DONT_CARE) !== 0,
              };
        this.activePass = {
          screen: isScreen,
          colors,
          depth,
          join: (flags & PASS_JOIN) !== 0,
          label: this.currentLabel || (isScreen ? "screen pass" : "pass"),
          ops: [],
        };
        break;
      }
      case 16: { // DispatchIndirect
        const pipe = dv.getUint32(p, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const argOff = dv.getUint32(p + 8, true);
        const cp = this.ensureComputePipeline(pipe);
        if (!cp || !argBuf) break;
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 16);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!bg) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        const pass = this.takeEncoder().beginComputePass({ label: this.currentLabel || this.manifest.pipelines[pipe].name });
        pass.setPipeline(cp);
        pass.setBindGroup(0, bg, dyn);
        pass.dispatchWorkgroupsIndirect(argBuf.raw, argOff);
        pass.end();
        break;
      }
      case 17: { // DrawIndirect
        if (!this.activePass) break;
        const pipe = dv.getUint32(p, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const argOff = dv.getUint32(p + 8, true);
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 12);
        const rpObj = this.resolveRenderPipeline(pipe, this.activePass);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!rpObj || !bg || !argBuf) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        this.activePass.ops.push(() => {
          const rp: GPURenderPassEncoder = (this as any)._liveRp;
          rp.setPipeline(rpObj);
          rp.setBindGroup(0, bg, dyn);
          rp.drawIndirect(argBuf.raw, argOff);
        });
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
        const path = new TextDecoder().decode(new Uint8Array(this.u8.subarray(p + 8, p + 8 + pathLen)));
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
        const path = new TextDecoder().decode(new Uint8Array(this.u8.subarray(p + 12, p + 12 + pathLen)));
        const dataAt = p + 12 + alignTo(pathLen, 4);
        const data = new Uint8Array(this.u8.subarray(dataAt, dataAt + dataLen)).slice();
        this.setRequest(req, REQUEST_PENDING);
        this.storage.write(path, data).then((ok) => {
          this.setRequest(req, ok ? 0 : REQUEST_FAILED, ok ? new Uint8Array(0) : null);
        });
        break;
      }
      case 21: { // Fetch
        const req = dv.getUint32(p, true);
        const urlLen = dv.getUint32(p + 4, true);
        const url = new TextDecoder().decode(new Uint8Array(this.u8.subarray(p + 8, p + 8 + urlLen)));
        this.setRequest(req, REQUEST_PENDING);
        fetch(`${this.buildBase}${url}`)
          .then((r) => (r.ok ? r.arrayBuffer() : Promise.reject(new Error(String(r.status)))))
          .then((ab) => this.setRequest(req, ab.byteLength, new Uint8Array(ab)))
          .catch(() => this.setRequest(req, REQUEST_FAILED));
        break;
      }
      case 24: { // DrawIndexedIndirect
        if (!this.activePass) break;
        const pipe = dv.getUint32(p, true);
        const idxBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const idxOff = dv.getUint32(p + 8, true);
        const idxSize = dv.getUint32(p + 12, true);
        const argBuf = this.buffers.get(dv.getUint32(p + 16, true));
        const argOff = dv.getUint32(p + 20, true);
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 24);
        const rpObj = this.resolveRenderPipeline(pipe, this.activePass);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!rpObj || !bg || !idxBuf || !argBuf) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        this.activePass.ops.push(() => {
          const rp: GPURenderPassEncoder = (this as any)._liveRp;
          rp.setPipeline(rpObj);
          rp.setBindGroup(0, bg, dyn);
          rp.setIndexBuffer(idxBuf.raw, "uint32", idxOff, idxSize);
          rp.drawIndexedIndirect(argBuf.raw, argOff);
        });
        break;
      }
      case 25: { // Label
        const len = dv.getUint32(p, true);
        this.currentLabel = new TextDecoder().decode(new Uint8Array(this.u8.subarray(p + 4, p + 4 + len)));
        break;
      }
      case 29: { // HostRequest (UI diffs, environment, cursor, net, auth, trade, guild, replay)
        const req = dv.getUint32(p, true);
        const svcLen = dv.getUint32(p + 4, true);
        const bodyLen = dv.getUint32(p + 8, true);
        const service = new TextDecoder().decode(new Uint8Array(this.u8.subarray(p + 12, p + 12 + svcLen)));
        const bodyAt = p + 12 + alignTo(svcLen, 4);
        const body = new Uint8Array(this.u8.subarray(bodyAt, bodyAt + bodyLen)).slice();
        this.handleHostRequest(req, service, body);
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
        if (!this.activePass) break;
        const x = dv.getUint32(p, true), y = dv.getUint32(p + 4, true);
        const w = dv.getUint32(p + 8, true), h = dv.getUint32(p + 12, true);
        this.activePass.ops.push(() => (this as any)._liveRp.setScissorRect(x, y, w, h));
        break;
      }
      case 35: { // SetViewport
        if (!this.activePass) break;
        const x = dv.getFloat32(p, true), y = dv.getFloat32(p + 4, true);
        const w = dv.getFloat32(p + 8, true), h = dv.getFloat32(p + 12, true);
        const z0 = dv.getFloat32(p + 16, true), z1 = dv.getFloat32(p + 20, true);
        this.activePass.ops.push(() => (this as any)._liveRp.setViewport(x, y, w, h, z0, z1));
        break;
      }
      case 36: { // DrawIndexed
        if (!this.activePass) break;
        const pipe = dv.getUint32(p, true);
        const idxBuf = this.buffers.get(dv.getUint32(p + 4, true));
        const idxOff = dv.getUint32(p + 8, true);
        const idxSize = dv.getUint32(p + 12, true);
        const idxCount = dv.getUint32(p + 16, true);
        const insts = dv.getUint32(p + 20, true);
        const firstIdx = dv.getUint32(p + 24, true);
        const baseVert = dv.getInt32(p + 28, true);
        const firstInst = dv.getUint32(p + 32, true);
        const { bindings, uniforms } = this.readBindingsAndUniforms(p + 36);
        const rpObj = this.resolveRenderPipeline(pipe, this.activePass);
        const bg = this.makeBindGroup(pipe, bindings);
        if (!rpObj || !bg || !idxBuf) break;
        const dyn = this.manifest.pipelines[pipe].uniform ? [this.stageUniform(uniforms)] : [];
        this.activePass.ops.push(() => {
          const rp: GPURenderPassEncoder = (this as any)._liveRp;
          rp.setPipeline(rpObj);
          rp.setBindGroup(0, bg, dyn);
          rp.setIndexBuffer(idxBuf.raw, "uint32", idxOff, idxSize);
          rp.drawIndexed(idxCount, insts, firstIdx, baseVert, firstInst);
        });
        break;
      }
      case 39: { // ConfigureScreen
        const hdr = dv.getUint32(p, true) !== 0;
        const p3 = dv.getUint32(p + 4, true) !== 0;
        this.configureCanvas(hdr, p3);
        break;
      }
    }
  }

  private resolveRenderPipeline(pipeIdx: number, pass: RecordedPass): GPURenderPipeline | undefined {
    const map = this.renderPipelines[pipeIdx];
    const p = this.manifest.pipelines[pipeIdx];
    const layout = this.pipelineLayouts[pipeIdx];
    if (!map || !p || !layout) return undefined;
    const colors = pass.colors.map((c) =>
      c.handle === SCREEN_HANDLE ? this.screenFormat : this.textures.get(c.handle)!.format,
    );
    const hasDepth = Boolean(pass.depth);
    const key = `${colors.join(",")}|${hasDepth ? 1 : 0}`;
    let rp = map.get(key);
    if (!rp) {
      const mod = this.getOrCreateModule(p.shader);
      rp = this.device.createRenderPipeline(
        this.makeRenderPipelineDesc(p, mod, layout.pl, colors, hasDepth, key),
      );
      map.set(key, rp);
    }
    return rp;
  }

  private handleHostRequest(req: number, service: string, body: Uint8Array): void {
    const dec = new TextDecoder();
    const enc = new TextEncoder();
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
      this.canvas.style.cursor = dec.decode(body) || "default";
      this.setRequest(req, 0, new Uint8Array(0));
      return;
    }
    if (service === "net/connect") {
      this.setRequest(req, REQUEST_PENDING);
      this.net.connect(dec.decode(body)).then(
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
      this.setRequest(req, ok ? 0 : REQUEST_FAILED, ok ? new Uint8Array(0) : null);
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
                ? enc.encode(res)
                : new Uint8Array(0);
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
    const step = () => {
      if (!this.running) return;
      const t0 = performance.now();
      this.pollGamepads();
      this.pumpAudio();

      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(1, Math.floor(this.canvas.clientWidth * dpr));
      const h = Math.max(1, Math.floor(this.canvas.clientHeight * dpr));
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }

      const simTime = this.overlay?.getFrameTime?.((t0 - this.startPerf) * 0.001) ?? (t0 - this.startPerf) * 0.001;
      if (typeof this.exports.frame === "function") {
        this.exports.frame(simTime, w, h);
      }
      this.flushActivePass();
      this.flush();
      this.shrinkUploadRing();

      this.lastFrameMs = performance.now() - t0;
      this.frameCount++;

      if (this.calibrateMode) {
        this.calFrameTimes.push(this.lastFrameMs);
        if (this.calFrameTimes.length >= 24) {
          const sorted = [...this.calFrameTimes.slice(4)].sort((a, b) => a - b);
          const med = sorted[Math.floor(sorted.length / 2)] || 0;
          (window as any).__wrelaCalibration = {
            browser: navigator.userAgent,
            adapter: (this.adapter.info as any)?.device || (this.adapter.info as any)?.description || "webgpu",
            cold_compile_ms: Number(this.coldCompileMs.toFixed(2)),
            median_frame_ms: Number(med.toFixed(3)),
            vram_live_mib: Number((this.vramLive / 1048576).toFixed(2)),
            vram_peak_mib: Number((this.vramPeak / 1048576).toFixed(2)),
            wasm_linear_mib: Number((this.memory.buffer.byteLength / 1048576).toFixed(2)),
            frames_sampled: sorted.length,
          };
        }
      }

      this.overlay?.onFrameTick?.({
        fps: this.lastFrameMs > 0 ? 1000 / this.lastFrameMs : 60,
        frameMs: this.lastFrameMs,
        vramLiveMib: this.vramLive / 1048576,
        vramPeakMib: this.vramPeak / 1048576,
        vramBudgetMib: this.vramBudgetMib,
        wasmMib: this.memory.buffer.byteLength / 1048576,
        epoch: this.deviceEpoch,
      });

      requestAnimationFrame(step);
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
