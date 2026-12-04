# Plan: WebGPU-only web-native engine, fast shader compilation, and bounded memory

Status: proposed plan on branch `t3/evaluate-webgpu-graphics-pipeline`, aligned with `main` commit `c12e247`. This plan replaces the native Metal and Vulkan backends with one WebGPU path for browser and headless test hosts.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

## 1. Purpose

The game ships as a web-native application in a browser. WebGPU and WGSL become the only GPU path of the engine and toolchain (`AGENTS.md`).

This plan solves five problems in one direction:

1. **One GPU path.** Remove the separate Metal and Vulkan backends and shader writers. Compile all GPU code to WGSL and run it on WebGPU.
2. **Cross-browser compatibility.** Fit every shader and pass within the 2026 W3C WebGPU core specification across Chrome, Edge, Safari, and Firefox. Use optional extensions only behind feature checks with clean fallbacks.
3. **Fast shader compilation.** Cut `SCENE 21` from 286 pipelines and 286 separate shader files to 45 or fewer pipelines in 6 or fewer WGSL modules. Keep shader count constant (`O(1)`) as the open world adds kinds.
4. **Bounded browser memory.** Size GPU memory dynamically to hardware tiers (512 MiB on 8 GiB laptops, 750 MiB to 1 GiB on desktops, with a 256 MiB fallback only when `maxBufferSize <= 256 MiB`) and keep WASM heap memory at 128 MiB or less.
5. **Web-native UI and instant replays.** Layer an HTML, CSS, and SVG UI over the WebGPU canvas through `std::host`, and load full 3D deterministic duel replays from a URL in seconds.

The engine keeps one draw path (`AGENTS.md`). No native-only Metal or Vulkan fallback stays in the tree after Phase 2.

## 2. Targets

All targets hold on desktop Chrome, Safari, and Firefox, and on the headless native WebGPU test host (`tools/w check`).

### Browser compatibility and limits

| Subject | Target |
| --- | --- |
| Required WebGPU features | Core WebGPU 1.0 plus `indirect-first-instance` only |
| Storage buffers per shader stage | 8 or fewer (core WebGPU floor) |
| Sampled textures per shader stage | 16 or fewer (core WebGPU floor) |
| Storage textures per shader stage | 4 or fewer (core WebGPU floor) |
| Color attachment bytes per sample | 32 bytes or fewer (already satisfied after `c12e247` moved resolve to compute) |
| `r16float` storage texture requirement | Optional (`texture-formats-tier1` / `tier2`); core fallback runs on all browsers |
| `subgroups` and `shader-f16` requirement | Optional; core fallback runs on all browsers |

### Shader compile time and bundle size

| Subject | Target |
| --- | --- |
| Total pipelines in `SCENE 21` (all-features canary) | 45 or fewer (down from 286 on `c12e247`) |
| Total pipelines in a 64-kind open world (`SCENE 20`) | 45 or fewer (O(1) with kind count) |
| Total WGSL shader modules per build | 6 or fewer (down from 286 shader files) |
| Cold first-visit pipeline compile (desktop Chrome, async) | 2.0 s or less to first playable duel frame |
| Warm repeat-visit startup (browser cache hit) | 300 ms or less |
| Total compressed web download (WASM + WGSL + UI, Brotli) | 6.0 MiB or less |

### Memory budget

| Subject | Target |
| --- | --- |
| Total GPU VRAM on 8 GiB laptop adapter | 512 MiB or less |
| Total GPU VRAM on desktop adapter (16+ GiB unified or discrete GPU) | 750 MiB to 1.0 GiB (matching `m4-visual-and-perf.md`; request `adapter.limits` at device creation) |
| Total GPU VRAM on ultra-constrained adapter (`maxBufferSize <= 256 MiB`) | 256 MiB or less (automatic fallback) |
| Duplicate GPU buffer/texture copies in `Store` | 0 bytes (down from ~70+ MiB) |
| WASM linear memory heap (steady state) | 128 MiB or less |
| Browser tab `device.lost` recovery | Clean rebuild via `std::gpu::device_epoch` with zero page reload |

### Frame speed and visual parity

| Subject | Target |
| --- | --- |
| Frame time on desktop GPU (RTX 4060 / M4 Pro, 2560 x 1664 `SCALE=2`) | 16.6 ms or less (60 fps; `c12e247` native baseline: 8.55 ms M4 Pro, 16.60 ms RTX 4060 on `SCENE 21`) |
| Frame time on base M4 Air (browser WebGPU, 2560 x 1664 `SCALE=2`) | 16.6 ms or less on duels (`SCENE 16`), 20.0 ms or less on heavy scenes (`SCENE 10`, `SCENE 21`; `c12e247` native baseline: 18.18 ms) |
| CPU command decode and WebGPU IPC overhead (~90 passes) | 1.5 ms or less per frame |
| Visual judges (`samples`, `still`, `bodies`, `far`, `light`, `upscale`, `audit`) | All existing `tools/gate.json` visual marks pass with 0 holes, 0 NaNs, and 0 M4 TBDR tile spills |
| `wrela-sim` prediction accuracy across `(GPU x OS x Browser)` targets | 8.0% or less median error against calibrated Chrome, Safari, and Firefox hardware runs |
| `tools/w check` warm verification time (headless native WebGPU host) | 200 ms or less (hold the 144 ms baseline from `52295df`) |
| Warm devloop RAM (`wrela daemon` + `wrela-host --serve` RSS on <=16 GiB hosts) | 750 MiB or less (hold `182fd14`) |
| Full pipeline-miss daemon peak RAM (HWM) | 1.0 GiB or less after Phase 3 (down from 2.38 GiB on 286 pipelines) |
| `tools/w` CLI surface | Keep the single `tools/w` CLI; add at most `tools/w web` (no extra helper scripts) |

## 3. Rules

Obey `AGENTS.md` in every phase. These rules apply to all phases of this plan:

- Build the check before the change. Measure before and after numbers on the same machine.
- Keep one draw path and one shader target (WGSL). Do not keep a Metal or Vulkan backend after Phase 2 lands.
- Do not add a quality toggle or a low-detail graphics setting. Size memory pools strictly from physical device limits and eviction.
- Test every WebGPU core fallback by running `tools/w check` with all optional features masked off (`--webgpu-core-only`).
- Keep `tools/w check` fast, simple, and headless through the warm `wrela daemon` and `wrela-host --serve` (backed by native `wgpu` enforcing exact browser limits) plus offline Naga and Tint WGSL validation. Never start a browser during `tools/w check` unless files under `web/` changed.
- Protect all existing `tools/w` devloop guarantees in every phase: warm `tools/w check` <= 200 ms, warm daemon + host RSS <= 750 MiB, shared GPU pipeline pool, live shader hot-swap, persisted `DaemonMemo`, cached `layers`, linked-worktree binary reuse, auto-prune/trim, and `shot`/`clip`/`diff`/`sheet`/`probe`/`perf` + 9-GPU `wrela-sim`.
- Do not add standalone wrapper scripts under `tools/`. Keep one simple `tools/w` CLI with no `fast`/`full` split.
- Hand-roll everything the game ships: write `wrela_ir -> WGSL` directly in `toolchain/shader/src/wgsl.rs` (zero `naga` codegen dependency in `wrela`) and write `web/host.ts` directly against `navigator.gpu` (zero JS frameworks or engine wrappers).
- Use `wgpu` strictly inside `toolchain/gpu/` for the headless dev/test host (`wrela-host`), with minimal Cargo features (`wgsl` and the host OS backend only) so incremental Rust rebuilds and warm `wrela-host` RAM stay lean. Validate our hand-rolled WGSL via external `naga` and `tint` CLI binaries in `toolchain/shader/src/offline.rs`.
- Cite the W3C WebGPU specification, WGSL specification, and any outside algorithm in `docs/citations.md` in the same commit.

## 4. 2026 WebGPU specification and cross-browser baseline

Core WebGPU ships by default in Chrome, Edge, Safari (macOS and iOS), and Firefox. Optional features differ across browsers, operating systems, and drivers. The engine targets the strict core floor and enables optional extensions only when `adapter.features.has(...)` returns true.

| Capability | Core WebGPU 1.0 | Chrome / Edge (Dawn) | Safari (WebKit / Metal) | Firefox (wgpu / Naga) | Engine strategy |
| --- | --- | --- | --- | --- | --- |
| `maxStorageBuffersPerShaderStage` | 8 | 10+ (D3D12 often caps at 10) | 8–16 (shared Metal table) | 8+ (driver dependent) | Fit every shader in 8 or fewer. |
| `maxSampledTexturesPerShaderStage` | 16 | 16+ | 16 | 16+ | Fit every shader in 16 or fewer. |
| `maxStorageTexturesPerShaderStage` | 4 | 4–8 | 4–8 | 4+ | Fit every shader in 4 or fewer (`resolve_cs` at 5 and `resolve_joined_cs` at 7 must pack into a 2D texture array). |
| `maxColorAttachmentBytesPerSample` | 32 B | 32–64 B | 32–64 B | 32–64 B | Fit every render pass in 32 B or fewer (already 0 violations after `c12e247`). |
| `maxBufferSize` / `maxStorageBufferBindingSize` | 256 MiB / 128 MiB | Requestable up to 2–4 GiB | Requestable (unified RAM ceiling) | Requestable (driver ceiling) | Request adapter limits; keep every single buffer at 128 MiB or less. |
| `r16float` storage texture | Not in core | `texture-formats-tier1` / `tier2` | Partial (`tier1` on Metal 3+) | Limited | Use `tier1`/`tier2` direct write when present; else bake to scratch buffer + `copyBufferToTexture`. |
| `shader-f16` | Optional | Broad on modern GPUs | Broad on Apple Silicon | Partial | Emit `f16` via `ir::opt::narrow_f16` when `shader-f16` is present; emit `f32` otherwise. |
| `subgroups` | Optional | Supported on modern desktop/mobile | Supported on modern Metal | Rolling out | Use `subgroup_*` when present; use workgroup shared-memory reduction otherwise. |
| `TRANSIENT_ATTACHMENT` + `storeOp: "discard"` | `discard` in core; transient flag standardized | Supported | Supported (Metal memoryless) | Rolling out | Always set `storeOp: "discard"` on scratch/depth; add `TRANSIENT_ATTACHMENT` when exposed. |
| Conservative depth (`depth_greater`) | Not in WGSL | Not available | Not available | Not available | Remove `WithDepthBehind`; recover Early-Z culling with Hi-Z brick culling in `box_listed`. |
| Binary pipeline cache API | Forbidden by spec (security) | Internal `DawnWebGPUCache` | Internal OS Metal cache | Internal cache | Cut pipeline count to 45 or fewer, share WGSL modules, and compile lazily with `create*PipelineAsync`. |
| Bindless `binding_array` | Not finalized in core | Experimental | Tier 2 rollout | Not in core | Do not rely on bindless; use cached `GPUBindGroup`s and packed buffers. |

## 5. Phase order

Shrink bindings and recover Early-Z first (Phase 1). Switch the toolchain and host to WGSL and WebGPU as the only path second (Phase 2). Kill the shader compile bottleneck third (Phase 3). Enforce the browser memory budget fourth (Phase 4). Ship the web-native client shell, HTML/CSS/JS UI, and automated browser gate fifth (Phase 5).

| Phase | Goal | Main files |
| --- | --- | --- |
| 1. WebGPU core contract and Hi-Z | Fit all shaders inside core 8/16/4/32 B limits; remove conservative depth and `r16float` storage dependency | `lib/engine/march/store.wrela`, `store/boxes.wrela`, `store/cache.wrela`, `store/finish.wrela`, `baked.wrela`, `march.wrela`, `caustics.wrela`, `reflect.wrela`, `radiance_cache.wrela` |
| 2. WGSL backend and single WebGPU runtime | Add `toolchain/shader/src/wgsl.rs`; replace `metal.rs` and `vulkan.rs` with one WebGPU runtime; delete native Metal/Vulkan paths | `toolchain/shader/`, `toolchain/gpu/`, `toolchain/abi/`, `toolchain/host/`, `tools/w` |
| 3. Kill shader compile time (`286 -> <=45`) | Collapse step/boolean ladders, move per-kind kernels and `caustic_splat` to `std::stage::Tape`, share multi-entry WGSL modules, add lazy async pipeline compilation | `lib/engine/march/march.wrela`, `store.wrela`, `store/cache.wrela`, `caustics.wrela`, `lib/std/stage.wrela`, `toolchain/lower/`, `toolchain/shader/`, `toolchain/host/` |
| 4. Bounded browser memory | Remove mirrored tables, size atlas dynamically from device budget with LRU eviction, evaluate `R8Snorm` distance bricks, enforce explicit `.destroy()` and OPFS tree streaming | `lib/engine/march/sight.wrela`, `store.wrela`, `store/cache.wrela`, `store/codec.wrela`, `toolchain/host/` |
| 5. Web-native shell, HTML/CSS/JS UI, and browser gate | Ship browser host (WASM threads, OPFS, WebTransport/WebSocket, Gamepad API), HTML/CSS/SVG UI over `<canvas>`, instant URL replays, and Playwright WebGPU CI checks | `web/`, `lib/std/host.wrela`, `game/scenes/`, `tools/w`, `tools/soak` |

## 6. Phase 1: WebGPU core contract and Hi-Z brick culling

Goal: make every engine shader legal under strict core WebGPU 1.0 limits (`8` storage buffers, `16` sampled textures, `4` storage textures, `32 B` color attachments, zero conservative depth, zero required `r16float` storage writes, and optional `subgroups`).

### Check first

1. Add a static manifest checker in `toolchain/abi/src/check.rs` that validates every compiled pipeline against strict WebGPU core limits (`8` storage buffers/stage, `16` sampled textures/stage, `4` storage textures/stage, `32 B/sample` color attachments, `128 MiB` max single buffer binding).
2. Record baseline `SCENE 10`, `SCENE 13`, `SCENE 16`, and `SCENE 21` pass times, store memory, and visual judge results before changing bindings.

### Work

1. **Remove duplicate 3D lookup textures and cut sampled textures to 16 or fewer (`lib/engine/march/store.wrela`, `baked.wrela`, `caustics.wrela`, `reflect.wrela`, `march.wrela`, `radiance_cache.wrela`).**
   - Delete the mirrored 3D texture copies `index`, `stuff_map`, `kind_stuff_tex`, `placed`, `trees_tex`, `cells_tex`, and `nodes_tex`.
   - Read `kept`, `qa_of`/`qbc_of`, `kind_flags`/`kind_uniform`, `places`, `trees`, `cells`, and `nodes` directly from packed storage buffers in `Baked`.
   - Confirm every shader (`caustic_splat` down from 25, `refract_glass` down from 24, `reflect_trace` down from 24, `lit` down from 18, `rc_trace_rays` down from 17) binds 16 or fewer sampled textures per stage.
2. **Pack small metadata and argument buffers to 8 or fewer storage buffers per stage (`lib/engine/march/store.wrela`, `store/boxes.wrela`, `store/cache.wrela`, `store/shadows.wrela`).**
   - Combine related per-kind and per-slot `u32` metadata buffers into unified slab buffers addressed by fixed word offsets in uniforms:
     - `store_meta`: `boxes`, `trees`, `cells`, `nodes`, `plane_nodes`, `kind_flags`, `kind_uniform`.
     - `store_slots`: `keys`, `used`, `parts`, `tight`, `kind_of`, `qa_of`, `qbc_of`, `qa_owner`, `qb_owner`, `qc_owner`.
     - `store_queues`: `asks`, `jobs`, `state`, `ranks`, `counts`, `lists`, `job_count`, `job_live`, `oct_f`, `oct_mask`, `thin_mask`, `run_descs`, `run_args`.
     - `store_draw_lists`: `listed`, `sorted_listed`, `bucket_counts`, `bucket_offsets`, `late_listed`, `joined_listed`, `joined_partners`, `planes_listed`, `indirect_args`.
   - Keep `kept` (the hash index) and `places` (per-instance transforms and joins) as clean dedicated buffers.
   - Verify all 16 previously over-limit shaders (`box_listed` down from 21, `store_take` down from 14, `sun_through` down from 12, `store_parts` down from 11, `resolve_joined_cs` down from 10) bind 8 or fewer storage buffers per stage.
3. **Pack compute VisBuffer resolve outputs to 4 or fewer storage textures per stage (`lib/engine/march/store/boxes.wrela`, `store.wrela`, `store/finish.wrela`, `march.wrela`, `reflect.wrela`, `upscale.wrela`).**
   - Commit `c12e247` moved VisBuffer resolve to `@compute(8, 8)` (`resolve_place_cs`, `resolve_cs`, `resolve_joined_cs`), which already eliminated all >32 B/sample color-attachment violations and M4 TBDR tile spills, but `resolve_cs` now writes 5 storage textures and `resolve_joined_cs` writes 7 storage textures (past WebGPU's core limit of 4).
   - Combine the `Rgba16Float` G-buffer outputs (`stuff_a`, `stuff_b`, `stuff_c`, `shade_n`, plus `motion` and `strain` for joined bodies) into one 6-layer 2D texture array (`texture_storage_2d_array<rgba16float, write>`).
   - Reduce `resolve_cs` from 5 storage textures to 2 (`place_out` + `gbuf_array`) and `resolve_joined_cs` from 7 storage textures to 2 (`place_out` + `gbuf_array`) with zero extra passes and zero M4 tile spills.
   - Sample `gbuf_array` in `finish_fs`, `lit`, `refract_glass`, `reflect_trace`, and `upscaled_cs`, cutting another 3 to 5 sampled texture bindings per shader.
4. **Replace `r16float` storage texture writes with a core-compatible bake upload path (`lib/engine/march/store/cache.wrela`, `store.wrela`).**
   - When `features().r16float_storage` (`texture-formats-tier1`) is true, write bricks directly to `Texels3d<R16Float>`.
   - When it is false, write newly baked bricks (`<= JOBS` bricks, each `9 x 9 x 9 x 2 B = 1,458 B`, padded to 256 B rows) into a small reusable scratch storage buffer and issue `CopyBufferToTexture` into the `R16Float` 3D atlas.
   - Keep the atlas itself in `R16Float` on all browsers so distance VRAM never doubles to `R32Float`.
5. **Add workgroup-memory fallbacks for the 6 subgroup kernels (`lib/engine/march/march.wrela`).**
   - Add a workgroup shared-memory reduction fallback to `tiles_listed`, `moving_tiles_listed`, `refract_tiles_listed`, `tile_eye_prune`, `tile_sun_prune`, and `tile_light_prune` when `!features().subgroups`.
   - Gate both paths against identical tile-list output in CPU and GPU tests.
6. **Remove conservative depth (`WithDepthBehind`) and add Hi-Z occlusion culling (`lib/engine/march/store/boxes.wrela`, `store.wrela`).**
   - Remove `WithDepthBehind` (`depth(greater)` / `DepthGreater`) from `box_fs`, `joined_fs`, `plane_fs`, and `grain_fs`, and remove `DepthPromise` from `toolchain/ir/`.
   - Build a 6-level reversed-Z Hi-Z min-depth pyramid (`R32Float` 2D mip chain) from the previous frame's depth, reprojected into the current frame's view.
   - Reject occluded instances and brick boxes in `box_listed` against the Hi-Z pyramid before rasterization, and test a 1-tap `place` depth pre-check at the top of `box_fs` for bricks behind closer buckets.
   - Verify zero holes on fast camera turns and moving bodies (`SCENE 13 VIEW 7`, `SCENE 18`, `audit full`).

### Done when

The strict WebGPU core manifest checker passes with 0 violations on all scenes (`SCENE 0` through `SCENE 22`). `SCENE 13` primary visibility stays within 10% of the Phase 0 baseline without conservative depth. All visual judges and `tools/w check` pass.

## 7. Phase 2: WGSL backend and single WebGPU runtime

Goal: make WGSL the sole shader output of the compiler and WebGPU the sole GPU API of the toolchain. Remove Metal (`metal.rs`) and Vulkan (`vulkan.rs`, `spirv.rs`) in the same phase.

### Check first

1. Add a WGSL validation harness in `toolchain/shader/src/offline.rs` that shells out to external `naga` (Firefox/wgpu validator) and `tint` (Chrome/Edge/Dawn validator, when installed) CLI binaries to validate every emitted WGSL module offline in `cargo test` and `tools/w check` with zero browser startup and zero extra crates in `wrela`.
2. Add a `--webgpu-core-only` mode to `wrela-host` that strips all optional WebGPU features and clamps device limits to the W3C core defaults (`8` storage buffers, `16` sampled textures, `4` storage textures, `32 B` color attachments, `128 MiB` storage buffer binding).

### Work

1. **Hand-roll the direct `wrela_ir -> WGSL` backend (`toolchain/shader/src/wgsl.rs`).**
   - Emit clean, readable, deterministic WGSL directly from `wrela_ir::Module` with zero `naga` codegen dependency.
   - Emit `enable f16;` only for modules narrowed by `ir::opt::narrow_f16` when the `f16` variant is requested; keep an `f32` fallback for adapters without `shader-f16`.
   - Emit `enable subgroups;` only for modules that call subgroup builtins.
   - Emit `override` constants for specialization parameters (workgroup sizes, static feature flags, LOD octave ceilings).
   - Keep `Checks::bounds`, `Checks::loops`, and `Checks::int_div` aligned with WGSL rules so browser translation adds minimal extra guards.
   - Support multi-entry WGSL modules (multiple `@compute`, `@vertex`, and `@fragment` entry points sharing common helper functions and struct declarations in one file).
2. **Replace `toolchain/gpu/` with one WebGPU backend (`toolchain/gpu/src/webgpu.rs`).**
   - Drive the native headless host (`wrela-host`) through Rust `wgpu` (minimal Cargo features: `wgsl` plus the host OS backend only, no unused shader frontends or foreign backends) using strictly WebGPU-standard features and limits.
   - Preserve the existing `wrela-host --serve` HTTP `/rpc` protocol, shared GPU pipeline pool, live shader hot-swap, 3-tier `trim` support, and `--tally` / `wrela-sim` telemetry unchanged so `tools/w` (`check`, `shot`, `clip`, `diff`, `sheet`, `probe`, `perf`, `trim`, `status`) keeps working with zero workflow changes.
   - Implement `GPUBindGroup` caching keyed by `(layout_id, resource_handles, dynamic_offsets)` so the ~90 passes per frame reuse cached bind groups with zero per-frame descriptor allocations.
   - Keep `wrela-host --serve` warm with disk-backed pipeline caching (`wgpu` pipeline cache where supported plus in-memory shared pool) and verify warm `tools/w check` stays at 200 ms or less and combined warm RSS stays at 750 MiB or less.
3. **Remove the old Metal and Vulkan backends in the same change (`AGENTS.md`).**
   - Delete `toolchain/shader/src/metal.rs`, `toolchain/shader/src/spirv.rs`, `toolchain/gpu/src/metal.rs`, `toolchain/gpu/src/vulkan.rs`, `toolchain/abi/src/metal.rs`, `toolchain/abi/src/vulkan.rs`, and `toolchain/abi/src/table.rs`.
   - Collapse `wrela_abi::Target` to one target: `Target::WebGpu`.
   - Update `tools/w`, `tools/gate`, and `toolchain/sim` to target WebGPU and record the exact before/after GPU and CPU numbers on `SCENE 10`, `SCENE 13`, `SCENE 16`, and `SCENE 21`.
4. **Extend `wrela-sim` for `(GPU x OS x Browser)` performance prediction (`toolchain/sim/src/machine.rs`, `dag.rs`, `vendor.rs`, `calibrate.rs`, `tools/machines/browsers/`).**
   - Keep Level 1 (`StaticCost`) and Levels 3–4 (WGSL `--tally` counters plus cache/TBDR/roofline DAG) intact, and verify `timestamp-query` pass timings through `wgpu`.
   - Use `vendor.rs`'s deterministic `ir_estimate` (plus optional offline `tint` -> `dxc`/`rga`/`xcrun metal` ISA checks) in place of live Vulkan `VK_KHR_pipeline_executable_properties`.
   - Add a `BrowserProfile` overlay (`tools/machines/browsers/*.json`: `chrome_win_d3d12`, `chrome_macos_metal`, `safari_macos_metal`, `firefox_win_d3d12`, `safari_ios_metal`) composed with `MachineProfile` to model per-pass WebGPU IPC/barrier overhead, shader-translator factors (Tint/DXC, Tint/MSL, WebKit/MSL, Naga), and optional feature availability (`has_f16`, `has_subgroups`, `has_transient`, `has_r16f_storage`).

### Done when

`toolchain/shader` emits WGSL only. `toolchain/gpu` runs on WebGPU only. `tools/w check` passes in both full-feature and `--webgpu-core-only` modes in 200 ms or less warm, with combined warm daemon + host RSS at 750 MiB or less. All `tools/w` commands (`shot`, `clip`, `diff`, `sheet`, `probe`, `perf`, `test`, `status`, `trim`, `prune`) and all `tools/gate` visual judges pass with 0 holes and 0 NaNs.

## 8. Phase 3: kill the shader compile time bottleneck

Goal: reduce `SCENE 21` from 286 pipelines and 286 shader files to 45 or fewer pipelines in 6 or fewer WGSL modules, make pipeline count `O(1)` in open-world kind count, and eliminate cold-start browser freezes.

### Check first

1. Add a pipeline-budget check to `tools/w check` that fails if `SCENE 21` exceeds 45 pipelines or 6 WGSL modules, or if `SCENE 20` (64 kinds) compiles more pipelines than `SCENE 21`.
2. Measure cold first-visit compile time (with cleared browser shader cache) and warm compile time in headless Chromium on `SCENE 16` and `SCENE 21`.

### Work

1. **Collapse the march step-count and boolean permutation ladders (`lib/engine/march/march.wrela`).**
   - Replace the 12-way `steps in {256, 128, 64, 32, 16, 8} x use_live in {true, false}` monomorphization in `eye_round`, `eye_tile_round`, `sun_round`, `sun_tile_round`, and `coarse_round` (60 pipelines total) with **5 pipelines** taking `steps` and `use_live` as uniform inputs (with one static upper loop cap).
   - Collapse the 16-way `refract_glass` and 12-way `lit` boolean permutations (`given`, `two`, `store_trans`, `has_bump`, `has_med`, `use_live`) into **2 pipelines** (`refract_glass` and `lit`) using warp-uniform uniform-buffer flags (or WGSL `override` constants sharing one parsed `GPUShaderModule` only where dead-code elimination proves a >5% GPU speedup).
   - Collapse `cover+reflect_trace` (`6x -> 1x`) and `cover+reflect_apply` (`3x -> 1x`) the same way, and keep `upscaled_cs` (`scale_2x: const bool`) as one shader using a WGSL `override` constant.
   - Verify with `tools/w perf --diff` that collapsing warp-uniform branches costs less than 2% GPU time.
2. **Move per-kind baking, weighing, lighting, caustics, and finishes onto `std::stage::Tape` (`lib/std/stage.wrela`, `lib/engine/march/store.wrela`, `store/cache.wrela`, `store/finish.wrela`, `caustics.wrela`, `toolchain/lower/`).**
   - Extend `std::stage::Tape` (which already interprets distance, gradient, interval, and noise bit-identically on CPU and GPU) with compact material/finish ops (`ALBEDO`, `ROUGHNESS`, `METALLIC`, `EMISSIVE`, `BUMP`, `MICRO`, `TRANSMIT`, `FBM3_LOD`).
   - Encode every static world `Kind`'s geometry and finish as a compact `Tape` bytecode buffer uploaded when the kind loads.
   - Replace the per-kind monomorphized pipelines (`store_live`, `store_prep_{fine,mid,coarse}`, `store_far_{fine,mid,coarse}`, `store_thin`, `store_stuff`, `mass_cells`, `light_cells`, `finish_fs`, and `caustic_splat` — currently `12 x N_kinds` plus transmissive caustic variants, or `768+` pipelines in a 64-kind world) with **one fixed set of 7 universal tape-driven pipelines** (`store_prep_tape`, `store_far_tape`, `store_thin_tape`, `store_stuff_tape`, `kind_measure_tape`, `finish_tape`, `caustic_splat_tape`).
   - Pass voxel size into `FBM3_LOD` so the tape interpreter skips sub-voxel noise octaves at runtime without duplicating coarse/mid/fine shaders.
   - Verify that brick bake time stays within the 4.0 ms/frame budget on `SCENE 13` tour and `SCENE 1` stack, and that `samples` / `still` visual judges pass unchanged.
3. **Merge static shaders into multi-entry WGSL modules (`toolchain/lower/src/gpu.rs`, `toolchain/shader/src/wgsl.rs`).**
   - Group all engine entry points into at most 6 shared WGSL modules by domain:
     - `store_core.wgsl` (visbuffer, boxes, planes, resolve, cache index, tape bakers)
     - `march_core.wgsl` (direct fields, grains, tile pruning, shadows)
     - `light_core.wgsl` (lighting, radiance cache, reflections, caustics, refraction)
     - `post_core.wgsl` (upscale, bloom, tone mapping, screen blit)
     - `ref_core.wgsl` (deterministic path-traced replay refinement, loaded only when entering replay mode)
     - `judge_core.wgsl` (test/judge builds only, omitted from shipped game builds)
   - Share common structs and helper functions once per module so `device.createShaderModule()` parses WGSL once per group instead of 286 times.
   - Strip whitespace and shorten local identifiers in release WGSL output to shrink download and parse time.
4. **Add lazy parallel `create*PipelineAsync` compilation (`toolchain/host/`, browser host).**
   - Never compile all pipelines synchronously at boot.
   - At boot, compile only the active scene's core pipelines in parallel via `Promise.all(ids.map(create*PipelineAsync))` behind a responsive HTML loading progress bar.
   - Compile optional feature pipelines (`ref_core.wgsl` path-traced replay, caustic splatting, water menisci) asynchronously on demand before their first frame, or warm them in the background while the player is in the title/grimoire screen.
   - Share explicit `GPUPipelineLayout` objects across pipelines with matching bind group layouts to maximize internal browser cache hits.

### Done when

`SCENE 21` and `SCENE 20` (64 kinds) both compile 45 or fewer total pipelines across 6 or fewer WGSL modules. Cold browser first-visit compile to first playable frame is 2.0 s or less in Chrome. Warm browser startup is 300 ms or less. Compressed WASM + WGSL bundle is 6.0 MiB or less. Full pipeline-miss `wrela daemon` peak RAM drops to 1.0 GiB or less, and cold `tools/w check` gets faster alongside the 200 ms or less warm mark.

## 9. Phase 4: bounded browser memory (VRAM and WASM heap)

Goal: size GPU memory dynamically to safe browser tiers (512 MiB on 8 GiB laptops, 750 MiB to 1.0 GiB on desktops, and 256 MiB fallback only when `maxBufferSize <= 256 MiB`), hold WASM heap at 128 MiB or less, and survive browser GPU device loss cleanly.

### Check first

1. Add a live GPU allocation ledger in `toolchain/gpu/` and the browser host that tracks total live `GPUBuffer` + `GPUTexture` bytes by tag (`atlas`, `substance`, `index`, `radiance_cache`, `targets` — including `c12e247`'s half-res `half_depth`, half-res `raw_rc`, and quarter-res macro-AO — and `scratch`) and reports peak VRAM in `tools/w check` and `tools/w perf`. Note that `c12e247` already removed the full 262,144-slot ping-pong `rad_b` radiance-cache copy.
2. Add a WASM memory check in `tools/w check` that fails if steady-state WASM linear memory exceeds 128 MiB.

### Work

1. **Replace hardcoded `ATLAS = vec3u(64, 64, 96)` with adaptive budget sizing (`lib/engine/march/sight.wrela`, `store.wrela`).**
   - Request `adapter.limits.maxBufferSize` and `maxStorageBufferBindingSize` during `requestDevice()` so desktop browsers do not stay clamped to the 256 MiB / 128 MiB defaults.
   - Query `std::gpu::limits()` and host memory tier (`navigator.deviceMemory`, adapter `maxBufferSize` and `maxStorageBufferBindingSize`) at `Store` startup.
   - Size the brick atlas automatically from a single physical VRAM budget:
     - **Desktop tier (750 MiB to 1.0 GiB VRAM budget, 16+ GiB unified or discrete GPU):** `ATLAS = (64, 64, 64)` (`262,144` bricks -> `365 MiB` distance + `31 MiB` `qa` + `62 MiB` lazy `qb`/`qc`, total store `<= 540 MiB`, leaving ~210 to 460 MiB for render targets, radiance cache, and scratch).
     - **8 GiB laptop tier (512 MiB VRAM budget):** `ATLAS = (64, 32, 64)` (`131,072` bricks -> `182 MiB` distance + `16 MiB` `qa` + `31 MiB` lazy `qb`/`qc`, total store `<= 295 MiB`, leaving ~215 MiB for render targets, radiance cache, and scratch).
     - **Ultra-constrained fallback (256 MiB VRAM budget, only when `maxBufferSize <= 256 MiB`):** `ATLAS = (32, 32, 64)` (`65,536` bricks -> `91 MiB` distance + `8 MiB` `qa` + `16 MiB` lazy `qb`/`qc`, total store `<= 160 MiB`).
   - Keep every single storage buffer binding at `min(128 MiB, adapter.limits.maxStorageBufferBindingSize)` or less so no buffer ever trips a per-buffer cap.
2. **Verify true LRU brick eviction under the 512 MiB laptop tier (`lib/engine/march/store/cache.wrela`, `store.wrela`).**
   - Stress-test `SCENE 13` tour and `SCENE 20` (64-kind open world) on the 512 MiB tier (and smoke-test the 256 MiB fallback).
   - Ensure `store_take` evicts least-recently-used fine bricks cleanly with 0 refused bricks and longest late-detail run of 5 frames or less.
3. **Evaluate `R8Snorm` brick distance quantization as a 2x VRAM and bandwidth reduction (`lib/engine/march/store/codec.wrela`, `cache.wrela`, `boxes.wrela`).**
   - Prototype storing normalized brick distances in `R8Snorm` (scaled by `brick_side * cell_lipschitz`, giving `~0.03` voxel precision inside the surface shell).
   - Test against the `samples`, `still`, `bodies`, and `far` judges (`facing <= 0.79 deg`, `hits <= 0.5%`, `0` holes).
   - Keep `R8Snorm` if all judges pass (halving distance atlas VRAM and `box_fs` DRAM reads, allowing the 512 MiB laptop tier to hold `262,144` bricks and the desktop tier to hold `524,288` bricks); otherwise keep `R16Float`.
4. **Use `TRANSIENT_ATTACHMENT`, `storeOp: "discard"`, and explicit `.destroy()` (`toolchain/gpu/`, browser host, `lib/engine/march/`).**
   - Mark depth and intra-pass scratch textures with `GPUTextureUsage.TRANSIENT_ATTACHMENT` when supported by the browser, and always set `storeOp: "discard"` when a later pass does not read them.
   - Call `buffer.destroy()` and `texture.destroy()` immediately on every `DestroyBuffer` / `DestroyTexture` opcode and on canvas resize so browser VRAM never waits on JS garbage collection.
   - Pool transient per-frame upload staging buffers in a bounded 8 MiB ring.
5. **Bound WASM linear memory to 128 MiB and stream survey trees to OPFS (`lib/engine/march/store.wrela`, `survey.wrela`).**
   - Drop CPU-side survey node arrays immediately after uploading them to GPU and persisting them to OPFS (`std::store`).
   - Bound `Store` CPU-side scratch vectors and pre-size buffers cleanly to avoid WASM heap fragmentation.
6. **Verify `device.lost` recovery (`toolchain/host/`, browser host, `lib/engine/march/store.wrela`).**
   - Wire WebGPU `device.lost` to request a fresh device, increment `EPOCH_LIMIT` (`std::gpu::device_epoch`), and trigger a clean `Store` / render-target rebuild on the next tick.
   - Add an automated test that triggers synthetic `device.destroy()` mid-duel and verifies clean visual recovery within 10 frames.

### Done when

Peak GPU VRAM stays at 512 MiB or less on the 8 GiB laptop tier and 750 MiB to 1.0 GiB or less on the desktop tier (with the 256 MiB fallback passing smoke tests) across `SCENE 10`, `SCENE 13`, `SCENE 16`, `SCENE 20`, and `SCENE 21`. WASM linear memory stays at 128 MiB or less. Synthetic `device.lost` recovers cleanly without crashing the tab.

## 10. Phase 5: web-native client shell, HTML/CSS/JS UI, and browser gate

Goal: ship the complete web-native client with a controller-first HTML/CSS/SVG UI overlay, instant URL duel replays, and automated multi-browser verification.

### Check first

1. Add a lazy, warm, idle-exiting headless Chromium runner under `tools/w web` (zero RAM until touched; auto-exits after 15 minutes idle) that boots the real browser build, renders `SCENE 16` and `SCENE 21` with the HTML/CSS/SVG UI overlay, supports composited `--shot` and `--diff`, and asserts 0 console errors, 0 WebGPU validation errors, cold compile time, peak VRAM, and frame time.

### Work

1. **Hand-roll the thin browser host runtime (`web/host.ts`).**
   - Decode the WRCS command stream ([toolchain/abi/src/stream.rs](file:///home/ryanwible/.t3/worktrees/wrela-next/t3-cb8d3d6a-41c139dfbe3a6f8b/toolchain/abi/src/stream.rs)) directly into `navigator.gpu` WebGPU calls with zero JS frameworks, cached `GPUBindGroup`s, and zero per-frame JS allocations in the hot loop.
   - Serve the app with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp` so WASM threads and `SharedArrayBuffer` power `std::par` natively.
   - Wire `std::store` to Origin Private File System (OPFS) with IndexedDB fallback for cached kind trees, inertial weights, offline saves, and grimoire pages.
   - Wire `std::net` (`Room` / `Log` message frames) to WebTransport with automatic WebSocket fallback.
   - Wire audio (`std::audio`) to an `AudioWorklet` reading directly from a lock-free `SharedArrayBuffer` ring.
   - Wire input (`std::input`) to the browser Gamepad API (primary controller target, `docs/lore.md` section 6), Keyboard, and Pointer Lock with unified virtual-stick/wheel events.
   - Support HDR canvas (`rgba16float`, `toneMapping: { mode: "extended" }`) and Display P3 when the display exposes them (`ConfigureScreen`, `SCREEN_LIMIT`).
2. **Build the HTML, CSS, and SVG UI overlay (`web/ui/`, `lib/std/host.wrela`).**
   - Mount the UI in a full-viewport overlay (`pointer-events: none` root; `pointer-events: auto` on active panels) above the `<canvas>`.
   - Keep all diegetic 3D light glyphs, heat shimmer, wards, and shattering glass inside the WebGPU field engine.
   - Build the structured game UI in HTML/CSS/SVG driven by compact `HostRequest` state diffs from Wrela WASM:
     - **8-way word wheel and parry telegraph indicator:** SVG radial wheel animated strictly with GPU-composited `transform` and `opacity` (<0.1 ms/frame in duels).
     - **Grimoire and tongue-tree workbench:** 8-page grimoire manager, branching 8-way tongue-tree editor with preset import/export, organic root+ending guessing desk, and private notes.
     - **Spectator read overlay and replay controls:** live opponent tree branch probabilities, slow-motion scrub bar, free-orbit camera toggle, and side-by-side cast/parry sentence breakdown.
     - **Atomic trade, guild records, passkey auth, and 18+ verification shell:** web-native flows wired through `std::host`.
   - Build a unified controller-first focus router so every panel works cleanly on a gamepad without touching a mouse.
3. **Wire instant URL-shareable deterministic duel replays (`game/scenes/`, `web/`).**
   - Encode a duel replay (season seed id + compact input stream, a few kilobytes) in the URL fragment or fetchable replay blob.
   - Open the URL straight into the 3D arena replay with orbit camera, slow-motion contact pause, and progressive path-traced freeze-frame refinement (`ref_core.wgsl`), plus a one-click jump into free offline play.
4. **Integrate browser verification cleanly into `tools/w` and `tools/soak` (`tools/w`, `tools/soak`).**
   - Keep `tools/w check` 100% browser-free (<=200 ms warm, <=750 MiB warm RSS) for all `toolchain/`, `lib/`, and `game/` edits using the warm native `wgpu` host (`wrela-host --serve`) plus offline Naga/Tint WGSL validation.
   - When files under `web/` are dirty, trigger the lazy warm headless Chromium check automatically inside `tools/w check` (~300–600 ms warm) so UI and JS-host edits are always verified in a real browser.
   - Expose one subcommand `tools/w web [--serve | --check | --shot | --diff]` inside `tools/w` to run the local COOP/COEP dev server (reusing the warm `wrela daemon` for sub-second incremental rebuilds), capture composited canvas + HTML/CSS screenshots and visual diffs, or run the real-browser check on demand.
   - Allow SwiftShader fallback on Linux headless Chromium strictly for DOM, CSS, and JS-host verification when Linux Chrome Vulkan drivers flake, while native `wgpu` verifies real hardware GPU rendering and timings.
   - Run `tools/w web --check` automatically in background `tools/soak` so any engine change that trips Chrome/Dawn surfaces via `WARN soak ALERT` without adding latency to `tools/w check`.

5. **Calibrate `wrela-sim` `BrowserProfile`s against real browsers (`toolchain/sim/src/calibrate.rs`, `tools/machines/browsers/`, `web/`).**
   - Add a compact browser calibration route that records per-pass `timestamp-query` and frame wall times on real Chrome (Windows D3D12, macOS Metal), Safari (macOS/iOS Metal), and Firefox (Windows D3D12).
   - Disable browser timestamp quantization during Chrome calibration (`--disable-dawn-features=timestamp_quantization`) and average across repeated frames on Safari and Firefox where timestamps are quantized to 100 us.
   - Fit `BrowserProfile` parameters in `calibrate.rs` to 8.0% or less median error so every `tools/w check` and `tools/w perf` run on `pop-os` accurately predicts FPS across target `(GPU x OS x Browser)` combinations.

### Done when

A cold browser tab loads the compressed build (6.0 MiB or less), compiles active shaders in 2.0 s or less, renders `SCENE 16` (parry) and `SCENE 21` (canary) with 0 WebGPU validation errors within memory and frame budgets, plays smoothly with a controller through the HTML/CSS/SVG wheel and grimoire UI, opens a 3D slow-motion duel replay directly from a URL, and matches calibrated `wrela-sim` `(GPU x OS x Browser)` predictions within 8.0% median error.

## 11. Deferred and excluded items

- **Maintaining separate Metal or Vulkan backends alongside WebGPU.** Excluded. Two native backends plus WebGPU violates the single-path rule (`AGENTS.md`) and doubles maintenance cost.
- **Standalone Electron / bundled Chromium desktop shell.** Excluded. If an optional desktop wrapper is ever wanted later (for Linux or Steam Deck users), use a thin OS-WebView wrapper (such as `wry` / Tauri) running the exact same WASM + WebGPU + HTML/CSS bundle.
- **Custom GPU-rendered 2D UI toolkit for menus and text.** Excluded. HTML, CSS, and SVG solve layout, text shaping, HiDPI scaling, and accessibility natively in the browser.
- **Manual shader binary cache serialization in JavaScript.** Excluded. The W3C WebGPU specification forbids exporting raw driver shader binaries for security reasons; Phase 3 solves cold start by cutting pipeline count to 45 or fewer and sharing WGSL modules.
- **Using `naga` for WGSL code generation or keeping hand-rolled Vulkan/Metal solely for the headless test runner.** Excluded. Hand-rolling `wgsl.rs` and `web/host.ts` keeps shipped code minimal and dependency-free, while `wgpu` in `toolchain/gpu/` deletes ~535 KB of platform code and runs real WebGPU validation on the exact shipped WGSL.
- **Bindless descriptor arrays (`binding_array`).** Excluded until finalized across Chrome, Safari, and Firefox core WebGPU.

## 12. Risks

| Risk | Mitigation |
| --- | --- |
| Removing conservative depth increases primary `box_fs` overdraw on dense architecture (`SCENE 1`, `SCENE 13`) | Land Hi-Z brick culling in `box_listed` and measure exact before/after `store_boxes` timing in Phase 1 before deleting `WithDepthBehind`. |
| `std::stage::Tape` interpreter slows brick baking on complex noise fields | Keep `FBM3_LOD` octave stripping and workgroup octant culling inside `store_far_tape`, and benchmark against the 4.0 ms/frame bake budget on `SCENE 13` tour and `SCENE 1`. |
| Windows Chrome D3D12 (Tint -> HLSL -> DXC) compiles long SDF loops slower or with higher register pressure than Metal/Vulkan | Run automated Windows D3D12 timing checks in `tools/soak`, keep `@budget` / `kept` register guards enforced, and keep shaders small and modular. |
| Safari / 8 GiB unified-memory tabs experience memory pressure with many open tabs | Use the 512 MiB tier on 8 GiB laptops (and 256 MiB fallback when `maxBufferSize <= 256 MiB`), use `TRANSIENT_ATTACHMENT` + `storeOp: "discard"`, call `.destroy()` explicitly, and verify `device.lost` recovery in Phase 4. |
| Linux browser WebGPU lags behind Windows and macOS | Keep the native headless `wgpu` runner for Pop!_OS development (`tools/w check`) and treat an optional thin native desktop wrapper as the clean fallback for Linux desktop players. |
| Adding `wgpu` regresses `cargo build` time, warm `tools/w check` latency, or warm `wrela-host --serve` RAM | Enable only minimal `wgpu` Cargo features (`wgsl` + current OS backend), keep `wrela-host` linked-worktree binary reuse (`f90ff29`), and gate Phase 2 on `tools/w check` <= 200 ms warm and warm RSS <= 750 MiB. |
| HTML/CSS UI looks dimmer than peak HDR highlights on an `rgba16float` HDR WebGPU canvas | Keep combat HUD high-contrast with CSS Color 4 (`display-p3`) styling and keep luminous spell effects diegetic inside the HDR WebGPU canvas. |
