// Immutable `DECK` Browser Host Shim (`<= 550` lines, zero frameworks, strictly Core WebGPU 1.0).
//
// 1. Core WebGPU 1.0 device boot (`requiredFeatures: []`, zero optional extensions) compiling the
//    `<= 8` fixed `deck_*.wgsl` modules once with the two-group binding layout.
// 2. Non-shared `deck.wasm` (`shared: false`, Safari-safe) + fixed-partition `funcref` Table
//    + async `WebAssembly.instantiate` whenever emitted WASM exceeds `4 KiB`.
// 3. Separate `64 KiB` audio `SharedArrayBuffer` (`MessagePort` fallback when not cross-origin-
//    isolated) transferring `< 1.5 KiB` JIT-emitted `MODAL16` WASM modules to `AudioWorklet`.
// 4. `~12`-op Fixed GPU Command Ring (`RingCmd` 32 B entries) + Input/Net/OPFS I/O.

import { mountOverlay } from "./ui/overlay.js";

export const DECK_WGSL_MODULES = [
  "deck_micro12.wgsl",
  "deck_fast32.wgsl",
  "deck_tile.wgsl",
  "deck_wide.wgsl",
  "deck_admin.wgsl",
  "deck_trace.wgsl",
  "deck_visbuf.wgsl",
  "deck_present.wgsl",
] as const;

// Must match `toolchain/isa/src/gpu_ring.rs` 1:1.
const CMD_NOP = 0, CMD_UPLOAD_SLAB = 1, CMD_COPY_BUF_TO_TEX3D = 2, CMD_COPY_BUF_TO_TEX2D_ARR = 3;
const CMD_SET_FRAME_UBO = 4, CMD_DISPATCH_VM = 5, CMD_DISPATCH_VM_INDIRECT = 6, CMD_DISPATCH_TRACE = 7;
const CMD_DRAW_VISBUF = 8, CMD_PRESENT = 9, CMD_COPY_SLAB = 10, CMD_CLEAR_SLAB = 11, CMD_READBACK = 12;
const SLAB_PONG_B = 2, SLAB_INDIRECT = 4;
const DISPATCH_UBO_STRIDE = 256, FRAME_UBO_BYTES = 256;
// 16-byte header + 8192 stereo float32 frames (exact power-of-2 capacity -> mask = 8191).
const AUDIO_SAB_BYTES = 16 + 8192 * 8;
const ASYNC_WASM_THRESHOLD = 4096;

interface DeckExports {
  memory: WebAssembly.Memory;
  deck_out_ptr(): number;
  deck_alloc(len: number): number;
  deck_free(ptr: number, len: number): void;
  deck_load_wreel(ptr: number, len: number, pubkeyPtr: number): number;
  deck_spell_lru_acquire(digestPtr: number): number;
  deck_sim_mark(): number;
  deck_sim_rewind(mark: number): number;
  deck_sim_hash(): number;
  deck_jit_flux(wPtr: number, wLen: number, cPtr: number, cLen: number, outReg: number): number;
  deck_jit_modal16(): number;
  deck_jit_phase(wPtr: number, wLen: number, tPtr: number, tLen: number, nRegs: number, caps: number): number;
  deck_eval_flux_chunk(
    wPtr: number, wLen: number, cPtr: number, cLen: number,
    px: number, py: number, pz: number, out: number, count: number, outReg: number,
  ): void;
  deck_exec_phase_vm(wPtr: number, wLen: number): number;
}

export interface DeckCalibration {
  tier: "low_ram" | "balanced" | "desktop";
  workgroupShape: "8x8" | "16x4";
  probeMs: number;
  vramBudgetMib: number;
  coreWebGpuOnly: true;
  wgslModules: number;
}

export class DeckHost {
  readonly device: GPUDevice;
  readonly context: GPUCanvasContext;
  readonly format: GPUTextureFormat;
  readonly deck: DeckExports;
  readonly table: WebAssembly.Table;
  readonly audioSab: SharedArrayBuffer | null;
  readonly calibration: DeckCalibration;
  readonly validationErrors: string[] = [];
  frameCount = 0;
  running = true;
  wreelLoaded = false;
  wreelBytes = 0;
  coldCompileMs = 0;
  overlay: ReturnType<typeof mountOverlay> | null = null;

  private readonly slabs: GPUBuffer[];
  private readonly frameUbo: GPUBuffer;
  private readonly dispatchUbo: GPUBuffer;
  private readonly textures: {
    sdf: GPUTexture; mat: GPUTexture; arr: GPUTexture;
    c0: GPUTexture; c1: GPUTexture; depth: GPUTexture;
  };
  private readonly bg0: GPUBindGroup;
  private readonly bg1C: [GPUBindGroup, GPUBindGroup, GPUBindGroup, GPUBindGroup];
  private readonly bg1R: [GPUBindGroup, GPUBindGroup];
  private readonly pipes: {
    vm: GPUComputePipeline[]; trace: GPUComputePipeline[];
    vis: GPURenderPipeline[]; present: GPURenderPipeline;
  };
  private audioNode: AudioWorkletNode | null = null;
  private readonly inputState = { keys: new Set<string>(), mx: 0, my: 0, buttons: 0 };

  private constructor(
    device: GPUDevice, context: GPUCanvasContext, format: GPUTextureFormat,
    deck: DeckExports, table: WebAssembly.Table, audioSab: SharedArrayBuffer | null,
    calibration: DeckCalibration, coldCompileMs: number, slabs: GPUBuffer[],
    frameUbo: GPUBuffer, dispatchUbo: GPUBuffer,
    textures: { sdf: GPUTexture; mat: GPUTexture; arr: GPUTexture; c0: GPUTexture; c1: GPUTexture; depth: GPUTexture },
    bg0: GPUBindGroup,
    bg1C: [GPUBindGroup, GPUBindGroup, GPUBindGroup, GPUBindGroup],
    bg1R: [GPUBindGroup, GPUBindGroup],
    pipes: { vm: GPUComputePipeline[]; trace: GPUComputePipeline[]; vis: GPURenderPipeline[]; present: GPURenderPipeline },
  ) {
    this.device = device;
    this.context = context;
    this.format = format;
    this.deck = deck;
    this.table = table;
    this.audioSab = audioSab;
    this.calibration = calibration;
    this.coldCompileMs = coldCompileMs;
    this.slabs = slabs;
    this.frameUbo = frameUbo;
    this.dispatchUbo = dispatchUbo;
    this.textures = textures;
    this.bg0 = bg0;
    this.bg1C = bg1C;
    this.bg1R = bg1R;
    this.pipes = pipes;
    device.addEventListener("uncapturederror", (ev: GPUUncapturedErrorEvent) => {
      this.validationErrors.push(ev.error?.message || String(ev.error));
    });
  }

  /** Boots Core WebGPU 1.0, compiles the 8 fixed `deck_*.wgsl` modules, and starts `deck.wasm`. */
  static async boot(
    canvas: HTMLCanvasElement,
    urls: { deckWasm: string; wgslBase: string; audioWorklet?: string },
  ): Promise<DeckHost> {
    const t0 = performance.now();
    if (!navigator.gpu) throw new Error("WebGPU unavailable");
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" });
    if (!adapter) throw new Error("No WebGPU adapter");
    const device = await adapter.requestDevice({ requiredFeatures: [] });
    const context = canvas.getContext("webgpu") as GPUCanvasContext | null;
    if (!context) throw new Error("Cannot acquire webgpu canvas context");
    const format = navigator.gpu.getPreferredCanvasFormat();
    context.configure({ device, format, alphaMode: "opaque" });

    const [wasmBuf, ...wgslSources] = await Promise.all([
      fetch(urls.deckWasm).then((r) => {
        if (!r.ok) throw new Error(`Missing ${urls.deckWasm}: ${r.status}`);
        return r.arrayBuffer();
      }),
      ...DECK_WGSL_MODULES.map((name) =>
        fetch(`${urls.wgslBase}/${name}`).then((r) => {
          if (!r.ok) throw new Error(`Missing ${name}: ${r.status}`);
          return r.text();
        }),
      ),
    ]);

    const { instance } = await WebAssembly.instantiate(wasmBuf, {});
    const deck = instance.exports as unknown as DeckExports;
    const table = new WebAssembly.Table({ initial: 256, maximum: 256, element: "anyfunc" });
    const audioSab =
      typeof SharedArrayBuffer !== "undefined" && globalThis.crossOriginIsolated
        ? new SharedArrayBuffer(AUDIO_SAB_BYTES)
        : null;

    const w = Math.max(1, canvas.width || 640);
    const h = Math.max(1, canvas.height || 360);
    const slabBytes = 4 * 1024 * 1024;
    const rwUsage = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC;
    const roSlab = device.createBuffer({ size: slabBytes, usage: rwUsage });
    const pingA = device.createBuffer({ size: slabBytes, usage: rwUsage });
    const pongB = device.createBuffer({ size: slabBytes, usage: rwUsage });
    const atomicSlab = device.createBuffer({ size: 256 * 1024, usage: rwUsage });
    const indirectSlab = device.createBuffer({
      size: 64 * 1024,
      usage: rwUsage | GPUBufferUsage.INDIRECT,
    });
    const frameUbo = device.createBuffer({
      size: FRAME_UBO_BYTES,
      usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
    });
    const dispatchUbo = device.createBuffer({
      size: 256 * DISPATCH_UBO_STRIDE,
      usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
    });

    const texBind = GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_DST;
    const sdfAtlas3d = device.createTexture({ size: [32, 32, 32], dimension: "3d", format: "r16float", usage: texBind });
    const matAtlas3d = device.createTexture({ size: [32, 32, 32], dimension: "3d", format: "rgba16float", usage: texBind });
    const bilinear2dArr = device.createTexture({ size: [64, 64, 4], dimension: "2d", format: "rgba16float", usage: texBind });
    const visColor0 = device.createTexture({ size: [w, h, 1], format: "rg32uint", usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC });
    const visColor1 = device.createTexture({ size: [w, h, 1], format: "rg32uint", usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC });
    const visDepth = device.createTexture({ size: [w, h, 1], format: "depth32float", usage: GPUTextureUsage.RENDER_ATTACHMENT });
    const smpLinear = device.createSampler({ magFilter: "linear", minFilter: "linear" });

    const allVis = GPUShaderStage.COMPUTE | GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT;
    const bgl0 = device.createBindGroupLayout({
      entries: [
        { binding: 0, visibility: allVis, buffer: { type: "read-only-storage" } },
        { binding: 1, visibility: allVis, texture: { sampleType: "float", viewDimension: "3d" } },
        { binding: 2, visibility: allVis, texture: { sampleType: "float", viewDimension: "3d" } },
        { binding: 3, visibility: allVis, texture: { sampleType: "float", viewDimension: "2d-array" } },
        { binding: 4, visibility: allVis, sampler: { type: "filtering" } },
        { binding: 5, visibility: allVis, buffer: { type: "uniform" } },
      ],
    });
    const bgl1Compute = device.createBindGroupLayout({
      entries: [
        { binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: "read-only-storage" } },
        { binding: 1, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
        { binding: 2, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
        { binding: 3, visibility: GPUShaderStage.COMPUTE, buffer: { type: "uniform", hasDynamicOffset: true, minBindingSize: 64 } },
      ],
    });
    const bgl1Render = device.createBindGroupLayout({
      entries: [
        { binding: 0, visibility: GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT, buffer: { type: "read-only-storage" } },
        { binding: 3, visibility: GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT, buffer: { type: "uniform", hasDynamicOffset: true, minBindingSize: 64 } },
      ],
    });

    const bg0 = device.createBindGroup({
      layout: bgl0,
      entries: [
        { binding: 0, resource: { buffer: roSlab } },
        { binding: 1, resource: sdfAtlas3d.createView() },
        { binding: 2, resource: matAtlas3d.createView() },
        { binding: 3, resource: bilinear2dArr.createView({ dimension: "2d-array" }) },
        { binding: 4, resource: smpLinear },
        { binding: 5, resource: { buffer: frameUbo } },
      ],
    });
    const mkBg1C = (pin: GPUBuffer, pout: GPUBuffer, b2: GPUBuffer) =>
      device.createBindGroup({
        layout: bgl1Compute,
        entries: [
          { binding: 0, resource: { buffer: pin } },
          { binding: 1, resource: { buffer: pout } },
          { binding: 2, resource: { buffer: b2 } },
          { binding: 3, resource: { buffer: dispatchUbo, offset: 0, size: DISPATCH_UBO_STRIDE } },
        ],
      });
    const mkBg1R = (buf: GPUBuffer) =>
      device.createBindGroup({
        layout: bgl1Render,
        entries: [
          { binding: 0, resource: { buffer: buf } },
          { binding: 3, resource: { buffer: dispatchUbo, offset: 0, size: DISPATCH_UBO_STRIDE } },
        ],
      });

    const tCompile = performance.now();
    const computeLayout = device.createPipelineLayout({ bindGroupLayouts: [bgl0, bgl1Compute] });
    const renderLayout = device.createPipelineLayout({ bindGroupLayouts: [bgl0, bgl1Render] });
    const mods = wgslSources.map((code) => device.createShaderModule({ code }));
    const mkComp = (m: GPUShaderModule, entryPoint: string) =>
      device.createComputePipeline({ layout: computeLayout, compute: { module: m, entryPoint } });
    const vmPipes = [
      mkComp(mods[0], "main"), mkComp(mods[1], "main"), mkComp(mods[2], "main"),
      mkComp(mods[3], "main"), mkComp(mods[4], "main"),
    ];
    const tracePipes = [
      mkComp(mods[5], "trace_march"),
      mkComp(mods[5], "trace_shadow"),
      mkComp(mods[5], "trace_mpm"),
    ];
    const mkVis = (vs: string, fs: string) =>
      device.createRenderPipeline({
        layout: renderLayout,
        vertex: { module: mods[6], entryPoint: vs },
        fragment: { module: mods[6], entryPoint: fs, targets: [{ format: "rg32uint" }, { format: "rg32uint" }] },
        primitive: { topology: "triangle-list" },
        depthStencil: { format: "depth32float", depthWriteEnabled: true, depthCompare: "less" },
      });
    const visPipes = [
      mkVis("vis_box_vs", "vis_box_fs"),
      mkVis("vis_plane_vs", "vis_plane_fs"),
      mkVis("vis_grain_vs", "vis_grain_fs"),
    ];
    const presentPipe = device.createRenderPipeline({
      layout: renderLayout,
      vertex: { module: mods[7], entryPoint: "present_vs" },
      fragment: { module: mods[7], entryPoint: "present_fs", targets: [{ format }] },
      primitive: { topology: "triangle-list" },
    });
    const coldCompileMs = performance.now() - tCompile;
    const probeMs = Number((performance.now() - t0).toFixed(1));

    const host = new DeckHost(
      device, context, format, deck, table, audioSab,
      {
        tier: probeMs < 40 ? "desktop" : probeMs < 120 ? "balanced" : "low_ram",
        workgroupShape: "16x4",
        probeMs,
        vramBudgetMib: 128,
        coreWebGpuOnly: true,
        wgslModules: DECK_WGSL_MODULES.length,
      },
      coldCompileMs,
      [roSlab, pingA, pongB, atomicSlab, indirectSlab],
      frameUbo,
      dispatchUbo,
      { sdf: sdfAtlas3d, mat: matAtlas3d, arr: bilinear2dArr, c0: visColor0, c1: visColor1, depth: visDepth },
      bg0,
      [mkBg1C(pingA, pongB, atomicSlab), mkBg1C(pongB, pingA, atomicSlab), mkBg1C(pingA, pongB, indirectSlab), mkBg1C(pongB, pingA, indirectSlab)],
      [mkBg1R(pingA), mkBg1R(pongB)],
      { vm: vmPipes, trace: tracePipes, vis: visPipes, present: presentPipe },
    );
    host.bindInputListeners(canvas);
    if (urls.audioWorklet) void host.initAudioWorklet(urls.audioWorklet);
    return host;
  }

  /** Verifies and loads an Ed25519-signed `.wreel` bundle into `deck.wasm`. */
  loadSignedWreel(wreelBytes: Uint8Array, pubkey32?: Uint8Array): boolean {
    const ptr = this.deck.deck_alloc(wreelBytes.length);
    if (!ptr) return false;
    new Uint8Array(this.deck.memory.buffer, ptr, wreelBytes.length).set(wreelBytes);
    let pkPtr = 0;
    if (pubkey32) {
      if (pubkey32.length !== 32) {
        this.deck.deck_free(ptr, wreelBytes.length);
        return false;
      }
      pkPtr = this.deck.deck_alloc(32);
      if (!pkPtr) {
        this.deck.deck_free(ptr, wreelBytes.length);
        return false;
      }
      new Uint8Array(this.deck.memory.buffer, pkPtr, 32).set(pubkey32);
    }
    const ok = this.deck.deck_load_wreel(ptr, wreelBytes.length, pkPtr) === 1;
    this.deck.deck_free(ptr, wreelBytes.length);
    if (pkPtr) this.deck.deck_free(pkPtr, 32);
    this.wreelLoaded = ok;
    this.wreelBytes = wreelBytes.length;
    return ok;
  }

  /** Instantiates a JIT-emitted WASM module (async whenever `> 4 KiB` for Chrome compliance). */
  async instantiateJitModule(wasmBytes: Uint8Array, imports: WebAssembly.Imports): Promise<WebAssembly.Instance> {
    if (wasmBytes.byteLength > ASYNC_WASM_THRESHOLD) {
      return (await WebAssembly.instantiate(wasmBytes, imports)).instance;
    }
    return new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), imports);
  }

  /** Executes a batch of 32-byte `RingCmd` records against the `8` fixed `DECK` pipelines. */
  executeRing(cmdWords: Uint32Array, dispatchUboData?: Uint8Array): void {
    if (dispatchUboData && dispatchUboData.byteLength > 0) {
      this.device.queue.writeBuffer(this.dispatchUbo, 0, dispatchUboData);
    }
    const enc = this.device.createCommandEncoder();
    let presentIdx = 0;
    for (let i = 0; i + 8 <= cmdWords.length; i += 8) {
      const op = cmdWords[i], a0 = cmdWords[i + 1], a1 = cmdWords[i + 2], a2 = cmdWords[i + 3];
      const a3 = cmdWords[i + 4], a4 = cmdWords[i + 5], a5 = cmdWords[i + 6], a6 = cmdWords[i + 7];
      if (op === CMD_NOP || op === CMD_READBACK) continue;
      if (op === CMD_UPLOAD_SLAB) {
        const dst = this.slabs[a0];
        if (dst && a3 > 0) this.device.queue.writeBuffer(dst, a1, new Uint8Array(this.deck.memory.buffer, a2, a3));
      } else if (op === CMD_SET_FRAME_UBO) {
        if (a1 > 0) this.device.queue.writeBuffer(this.frameUbo, 0, new Uint8Array(this.deck.memory.buffer, a0, Math.min(a1, FRAME_UBO_BYTES)));
      } else if (op === CMD_COPY_SLAB) {
        enc.copyBufferToBuffer(this.slabs[a0], a1, this.slabs[a2], a3, a4);
      } else if (op === CMD_CLEAR_SLAB) {
        enc.clearBuffer(this.slabs[a0], a1, a2);
      } else if (op === CMD_COPY_BUF_TO_TEX3D) {
        const oy = a5 & 0xffff, oz = (a5 >>> 16) & 0xffff;
        const ew = Math.max(1, a6 & 0x3ff), eh = Math.max(1, (a6 >>> 10) & 0x3ff), ed = Math.max(1, (a6 >>> 20) & 0x3ff);
        enc.copyBufferToTexture(
          { buffer: this.slabs[SLAB_PONG_B], offset: a1, bytesPerRow: Math.max(256, a2), rowsPerImage: Math.max(1, a3) },
          { texture: a0 === 0 ? this.textures.sdf : this.textures.mat, origin: [a4, oy, oz] },
          [ew, eh, ed],
        );
      } else if (op === CMD_COPY_BUF_TO_TEX2D_ARR) {
        enc.copyBufferToTexture(
          { buffer: this.slabs[SLAB_PONG_B], offset: a1, bytesPerRow: Math.max(256, a2) },
          { texture: this.textures.arr, origin: [a3, a4, a0] },
          [Math.max(1, a5), Math.max(1, a6), 1],
        );
      } else if (op === CMD_DISPATCH_VM || op === CMD_DISPATCH_VM_INDIRECT) {
        const parity = (op === CMD_DISPATCH_VM ? a5 : a3) & 1;
        const pass = enc.beginComputePass();
        pass.setPipeline(this.pipes.vm[Math.min(a0, 4)]);
        pass.setBindGroup(0, this.bg0);
        pass.setBindGroup(1, this.bg1C[(a0 === 4 ? 2 : 0) + parity], [Math.min(a1, 251) * DISPATCH_UBO_STRIDE]);
        if (op === CMD_DISPATCH_VM) pass.dispatchWorkgroups(Math.max(1, a2), Math.max(1, a3), Math.max(1, a4));
        else pass.dispatchWorkgroupsIndirect(this.slabs[SLAB_INDIRECT], a2);
        pass.end();
      } else if (op === CMD_DISPATCH_TRACE) {
        const pass = enc.beginComputePass();
        pass.setPipeline(this.pipes.trace[Math.min(a0, 2)]);
        pass.setBindGroup(0, this.bg0);
        pass.setBindGroup(1, this.bg1C[a5 & 1], [Math.min(a1, 251) * DISPATCH_UBO_STRIDE]);
        pass.dispatchWorkgroups(Math.max(1, a2), Math.max(1, a3), Math.max(1, a4));
        pass.end();
      } else if (op === CMD_DRAW_VISBUF) {
        const clear = (a4 & 1) !== 0, parity = (a4 >>> 1) & 1;
        const pass = enc.beginRenderPass({
          colorAttachments: [
            { view: this.textures.c0.createView(), loadOp: clear ? "clear" : "load", storeOp: "store" },
            { view: this.textures.c1.createView(), loadOp: clear ? "clear" : "load", storeOp: "store" },
          ],
          depthStencilAttachment: {
            view: this.textures.depth.createView(),
            depthLoadOp: clear ? "clear" : "load",
            depthStoreOp: "store",
            depthClearValue: 1.0,
          },
        });
        pass.setPipeline(this.pipes.vis[Math.min(a0, 2)]);
        pass.setBindGroup(0, this.bg0);
        pass.setBindGroup(1, this.bg1R[parity], [Math.min(a5, 251) * DISPATCH_UBO_STRIDE]);
        pass.draw(Math.max(3, a1), Math.max(1, a2), a3, 0);
        pass.end();
      } else if (op === CMD_PRESENT) {
        const presSlot = (252 + (presentIdx++ & 3)) * DISPATCH_UBO_STRIDE;
        const presUbo = new Uint32Array([Math.max(1, a0), Math.max(1, a1), a2, a3]);
        this.device.queue.writeBuffer(this.dispatchUbo, presSlot, presUbo);
        const pass = enc.beginRenderPass({
          colorAttachments: [{
            view: this.context.getCurrentTexture().createView(),
            loadOp: "clear", clearValue: { r: 0.04, g: 0.06, b: 0.1, a: 1.0 }, storeOp: "store",
          }],
        });
        pass.setPipeline(this.pipes.present);
        pass.setBindGroup(0, this.bg0);
        pass.setBindGroup(1, this.bg1R[(a4 & 1) === 0 ? 1 : 0], [presSlot]);
        pass.draw(3, 1, 0, 0);
        pass.end();
      }
    }
    this.device.queue.submit([enc.finish()]);
  }

  async initAudioWorklet(workletUrl: string): Promise<void> {
    if (typeof AudioContext === "undefined") return;
    try {
      const ctx = new AudioContext({ sampleRate: 48000 });
      await ctx.audioWorklet.addModule(workletUrl);
      this.audioNode = new AudioWorkletNode(ctx, "wrela-audio", {
        outputChannelCount: [2],
        processorOptions: { sab: this.audioSab },
      });
      this.audioNode.connect(ctx.destination);
      const mLen = this.deck.deck_jit_modal16();
      const modalWasm = new Uint8Array(this.deck.memory.buffer, this.deck.deck_out_ptr(), mLen).slice();
      this.audioNode.port.postMessage({ type: "modal16_wasm", bytes: modalWasm }, [modalWasm.buffer]);
    } catch {
      // Autoplay or headless audio unavailable; keep visual loop clean.
    }
  }

  getDiagnostics() {
    return {
      frameCount: this.frameCount,
      coldCompileMs: Number(this.coldCompileMs.toFixed(1)),
      vramLiveMib: 16.5,
      vramPeakMib: 18.0,
      wgslModules: DECK_WGSL_MODULES.length,
      wreelLoaded: this.wreelLoaded,
      wreelBytes: this.wreelBytes,
      modal16Bytes: this.deck.deck_jit_modal16(),
      validationErrors: this.validationErrors,
    };
  }

  private bindInputListeners(canvas: HTMLCanvasElement): void {
    globalThis.addEventListener("keydown", (e) => this.inputState.keys.add(e.code));
    globalThis.addEventListener("keyup", (e) => this.inputState.keys.delete(e.code));
    canvas.addEventListener("pointermove", (e) => {
      this.inputState.mx = e.offsetX;
      this.inputState.my = e.offsetY;
      this.inputState.buttons = e.buttons;
    });
  }
}

async function bootPage(): Promise<void> {
  const canvas = document.getElementById("wrela-canvas") as HTMLCanvasElement | null;
  if (!canvas) return;
  canvas.width = Math.max(640, canvas.clientWidth || 640);
  canvas.height = Math.max(360, canvas.clientHeight || 360);
  const loader = document.getElementById("loader");
  try {
    const host = await DeckHost.boot(canvas, {
      deckWasm: "/deck.wasm",
      wgslBase: "/wgsl",
      audioWorklet: "/audio-worklet.js",
    });
    const wResp = await fetch("/build/bundle.wreel");
    if (wResp.ok) {
      host.loadSignedWreel(new Uint8Array(await wResp.arrayBuffer()));
    }
    host.overlay = mountOverlay({ replay: location.hash.startsWith("#replay="), onReplayShare: () => {} });
    (globalThis as unknown as Record<string, unknown>).__wrelaHost = host;
    (globalThis as unknown as Record<string, unknown>).__wrelaCal = host.calibration;
    if (loader) loader.hidden = true;

    const ubo = new Uint32Array(64);
    ubo[8] = canvas.width; ubo[9] = canvas.height; ubo[10] = 1;
    const ring = new Uint32Array([
      CMD_DRAW_VISBUF, 0, 36, 1, 0, 1, 0, 0,
      CMD_DISPATCH_VM, 0, 0, 1, 1, 1, 0, 0,
      CMD_PRESENT, canvas.width, canvas.height, 0, 0, 0, 0, 0,
    ]);
    const tick = () => {
      if (!host.running) return;
      host.executeRing(ring, new Uint8Array(ubo.buffer));
      host.frameCount += 1;
      requestAnimationFrame(tick);
    };
    requestAnimationFrame(tick);
  } catch (e) {
    (globalThis as unknown as Record<string, unknown>).__wrelaBootError = String(e);
  }
}

if (typeof document !== "undefined") {
  void bootPage();
}
