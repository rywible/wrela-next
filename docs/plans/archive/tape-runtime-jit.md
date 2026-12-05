# Plan: minimal immutable engine, 3-tier shipped Tape JIT, generative PGO, and adaptive browser memory

Status: proposed master plan on `t3/cutting-edge-compiler-ideas`, aligned with commit `7d74829` (Compiler Frontier Phases 0–11, Tape ISA v4, `.wprof` PGO v1, Dual-Kawase/SPD, Wavefront secondary-ray compaction, and ReSTIR DI/Volumetric ReSTIR baseline).

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

This plan defines the architecture, phased work, numeric checks, and completion criteria to shrink the shipped Wrela client below `500 KiB` compressed (`zstd` primary with `br` fallback; `<= 16` immutable WGSL pipelines + one thin `engine.wasm`), move 100% of world content onto dictionary-trained Zstd-compressed Tape v4 blobs, boot from a static Cloudflare edge URL in `< 400 ms` cold (`< 150 ms` warm), ship a 3-tier adaptive Runtime Tape JIT, push PGO and superoptimization to sub-kernel generative synthesis, and lock runtime memory onto the browser Pareto knee (`65–120 MiB` VRAM, `15–20 MiB` WASM).

## 1. Purpose

The current stack (`7d74829`) achieves `~2.0 ms` (`~500 fps`) on `wrela-sim` `m4_air`, `~7.6 ms` (`~132 fps`) on `amd_rdna2_handheld`, `~1.7 ms` (`~590 fps`) on `nvidia_rtx4060`, `123 MiB` peak VRAM, and `47 MiB` WASM linear memory on `SCENE 21`. Five structural ceilings remain:

1. **PGO and superoptimization stop at coarse kernel knobs.** Today `.wprof` (`wprof 1`) records whole-kernel totals only. The compiler does not measure per-Kind pixel coverage, dynamic opcode-pair heat, branch bias, or real hardware pass deltas. `isa_mine.rs` does not emit synthesized opcodes into live WGSL, and `egraph.rs` applies fixed hand-written identities only.
2. **Shipped WGSL is still multi-megabyte and split across ~56 pipelines.** Scene, Kind, Look, Sky, and Medium generics still monomorphize shader entry points. Multiple micro-passes repeat G-buffer DRAM round-trips and duplicate Tape interpreter helpers.
3. **Live battles and long seasons grow Tape complexity without runtime re-optimization.** `toolchain/tape-jit` compiles single spells in `< 200 us` (Tier 0), but overlapping craters, glass trees, and ward edits accumulate inside hot spatial cells until evaluation slows down.
4. **`game.wasm` still compiles static world content into client code.** Scene layouts, Kind CPU evaluators, and season data live inside `game.wasm` (`47 MiB` live linear memory), coupling world content to client binary updates.
5. **Memory budgets are fixed instead of hardware-adaptive.** Every megabyte of VRAM (`atlas`, `store_world`, `radiance_cache`, `continuum`) is a regenerable cache of kilobyte Tapes, yet browser tabs cannot slide their working set dynamically between low-RAM devices (`65 MiB`) and desktop GPUs (`120–180 MiB`).

This plan removes all five ceilings across seven ordered phases while preserving `O(1)` pipeline invariance and strict WebGPU 1.0 core compatibility (`--webgpu-core-only`).

## 2. Targets

All targets hold on desktop Chrome, Safari, and Firefox, on the headless native WebGPU host (`tools/w check`), and in strict core mode (`--webgpu-core-only`). Baseline numbers come from commit `7d74829` on Apple M4 (`SCENE 21`, `640x360`).

### Client download size, pipelines, and Cloudflare edge cold boot

| Subject | Baseline (`7d74829`) | Target |
| --- | --- | --- |
| Total shipped WGSL (raw / `zstd` or `br`) | Multi-MiB across 4 modules | `<= 150 KiB` raw / `<= 35 KiB` compressed (`<= 2` modules) |
| Total WebGPU pipelines (`SCENE 21` and `SCENE 22`) | 56 pipelines (`O(1)`) | `<= 16` immutable pipelines (`O(1)` in world and spell count) |
| Active GPU passes per frame (`SCENE 21`) | ~38 passes | `<= 15` passes |
| Shipped `engine.wasm` binary (`zstd` / `br`) | Multi-MiB `game.wasm` | `<= 350 KiB` compressed (includes `<= 32 KiB` Tape Zstd dictionary; zero game content) |
| Bootstrap `index.html` + critical CSS + host shim (`zstd` / `br`) | `2.7K` HTML + `8.4K` CSS + `109K` `host.ts` + 7 eager `ui/*.js` | `<= 2 KiB` `index.html` + `<= 15 KiB` minified host shim; modals lazy-loaded via `import()` |
| Active combat HUD CPU & compositor cost | Eager `backdrop-filter: blur(16px)` over WebGPU canvas | `<= 0.05 ms` CPU/frame, `0` GC allocs, `0` combat `backdrop-filter` (100% direct WebGPU scanout) |
| UI accessibility and photosensitivity safety | Partial (`aria-live` + focus router) | WCAG AAA (`>= 7:1` HUD contrast), `hidden`/`inert` modal trapping, `prefers-reduced-motion` strobe/blur clamp, `forced-colors` support |
| Total cold-boot browser client (HTML + WGSL + WASM + `boot.wtape`) | Multi-MiB | `< 500 KiB` compressed (`zstd` preferred, `br` fallback) |
| Cold first-frame boot from Cloudflare edge (100 Mbps / 20 Mbps) | Multi-second | `< 400 ms` (100 Mbps) / `< 700 ms` (20 Mbps) |
| Warm repeat-visit first-frame boot (cache + GPU pipeline cache) | Not measured | `< 150 ms` |
| Dictionary-trained Zstd compression on `300 B–4 KiB` `.wtape` blobs | Raw uncompressed | `2.5x to 4.0x` smaller (`<= 500 B` per spell, `<= 15 us` decode) |
| New season world update (islands, spells, creatures, rules) | Client rebuild required | `0 B` WGSL delta, `0 B` WASM delta, `<= 1 MiB` dictionary-Zstd Tapes |

### Runtime performance and shipped JIT scaling

| Subject | Baseline (`7d74829`) | Target |
| --- | --- | --- |
| `SCENE 21` (`640x360`, `wrela-sim` `m4_air`) | `~2.0 ms` (`~500 fps`) | `<= 1.1 ms` (`>= 900 fps`) |
| `SCENE 21` (`640x360`, `wrela-sim` `amd_rdna2_handheld`) | `~7.6 ms` (`~132 fps`) | `<= 4.5 ms` (`>= 220 fps`) |
| `SCENE 21` (`640x360`, `wrela-sim` `nvidia_rtx4060`) | `~1.7 ms` (`~590 fps`) | `<= 0.95 ms` (`>= 1,050 fps`) |
| Hot-cell Tape throughput vs specialized WGSL | ~75% to 85% | `>= 95%` via GPU Tier-1 Trace-JIT and `f16x2` |
| Tier-0 spell compile latency (WASM `tape-jit`) | `<= 200 us` | `<= 100 us` p99 (`<= 1,200 B` wire packet) |
| Tier-1 spatial-cell trace specialization latency | Not supported | `<= 2.0 ms` async (`0` new WebGPU pipelines) |
| `SCENE 22` 100-overlapping-edit courtyard stress test | Scales linearly `O(E)` | `< 8%` frame-time drift vs 1 edit (`O(1)` via cell GC) |
| Tier-2 hot CPU Tape compile latency (`WebAssembly.compile`) | Not supported | `<= 0.5 ms` per `< 2 KiB` WASM-SIMD128 micro-module |

### Adaptive browser memory and verification

| Subject | Baseline (`7d74829`) | Target |
| --- | --- | --- |
| Peak VRAM — desktop balanced tier (`SCENE 21`) | `123.1 MiB` | `<= 95 MiB` (calm) / `<= 160 MiB` (active battle continuum) |
| Peak VRAM — low-RAM browser tier (iPad / Safari / Chromebook) | Not adaptive | `<= 65 MiB` with `0` visual quality loss (`PSNR >= 42 dB`) |
| Live WASM linear memory (`SCENE 21`) | `47.0 MiB` | `<= 20 MiB` (`<= 16 MiB` on low-RAM tier) |
| Warm `tools/w check` latency | `<= 200 ms` | `<= 200 ms` (zero devloop regression) |
| Differential verification (`wrela verify-opt`) | 4 targets (no Tier-1/Tier-2) | 5 targets (`IR`, `wgpu WGSL`, `Tier-1 Trace Tape`, `WASM-SIMD128`, `Tier-2 WASM`) with `0` mismatches |
| Lean 4 proof suite (`theory/Theory/`) | 0 sorry | 0 sorry across all synthesized superops and cell-GC rewrite rules |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Immutable Engine | The fixed `<= 16`-pipeline WGSL kernel set and `<= 350 KiB` `engine.wasm` runtime that never change when world content or seasons change. |
| Tape World | All geometry, materials, creatures, spells, Reaction Tapes, force fields, sky/media, world manifests, and modal audio expressed as SHA-256 content-addressed Tape v4 blobs. |
| `wprof 2` | Extended profile format carrying per-kernel tallies, real hardware pass timings, per-Kind pixel histograms, dynamic opcode-pair frequencies, and `SKIP_IF` branch bias. |
| Generative Auto-ISA | Build-time synthesis of up to 16 compound superinstructions directly into the WGSL Tape VM `switch`, paired with dead-opcode pruning and translation validation. |
| Visibility Buffer | A compact 64-bit per-pixel hit handle `(packed_t, node_id, cell_or_kind)` written by primary rasterization, replacing the 4-layer `Rgba16Float` G-buffer. |
| `shade_mega_cs` | Single warp-binned compute pass that evaluates Tape v4 materials into registers, runs ReSTIR DI/GI and multi-scatter volumes, and writes HDR directly. |
| `trace_wavefront_cs` | Single cell-and-octant-sorted secondary ray kernel that executes shadows, reflections, refractions, GI, caustics, and acoustic rays in lockstep. |
| Tier-0 JIT | The `< 100 us` in-WASM `wrela-tape-jit` compiler that turns a new spell or parry into a certified, Ward-masked Tape with zero stutter. |
| Tier-1 Trace-JIT | The shipped async WASM + GPU compute optimizer (`tape_jit_cell_cs`) that specializes hot or multi-edit spatial cells into branchless flat Tapes or Bernstein surrogates with zero new WebGPU pipelines. |
| Reality GC | Cell-local E-Graph dead-edit elimination inside Tier 1 that deletes old destruction/spell edits superseded by newer cavities or fills. |
| Tier-2 CPU Micro-JIT | Optional browser `WebAssembly.compile` lowering of hot CPU physics or Reaction Tapes into `< 2 KiB` native WASM-SIMD128 modules (and native Cranelift/SIMD on the authoritative server). |
| Residual Brick | A high-frequency `8^3` brick stored as an `unorm8` quantized delta around a coarse Bernstein polynomial (`2x` smaller than `f16` bricks). |
| Adaptive Memory Slider | Runtime LRU controller that scales VRAM caches (`65–180 MiB`) and WASM arenas (`16–20 MiB`) to device capacity without lowering visual fidelity. |
| Tape Zstd Dictionary | A `16–32 KiB` dictionary (`tape.zdict`) trained offline with `zstd --train` on corpus Tape v4 bytecode and survey headers, shipped once inside `engine.wasm` for `2.5x–4x` compression of tiny `300 B–4 KiB` `.wtape` and spell packets at `< 15 us` decode latency. |
| Zero-Waterfall Bootstrap | A `<= 2 KiB` static `index.html` paired with Cloudflare HTTP/3 `103 Early Hints` that launches `requestAdapter()`, `WebAssembly.instantiateStreaming()`, `fetch(engine.wgsl)`, and `fetch(boot.wtape)` simultaneously at `t = 0 ms`, rendering Frame 1 from pre-baked Bernstein surrogates before fine bricks stream in. |

## 4. Rules

Obey `AGENTS.md` and `docs/plans/compiler-frontier.md` §4 in every phase. Apply these six additional rules:

1. **Preserve strict `O(1)` WebGPU pipelines.** Never call `createComputePipeline` or `createRenderPipeline` for a live spell, creature, biome, or cell specialization. All GPU runtime specialization targets Tape bytecode or Bernstein buffers only.
2. **Keep engine plumbing in WASM and math/world in Tapes.** Do not interpret hash maps, WebGPU encoders, network framing, UI layout, or the Tier-1 JIT itself in Tape bytecode. Keep pure spatial, material, physical, reaction, and audio algebra in Tape v4.
3. **Prove every synthesized opcode and Tier-1 rewrite before execution.** Every mined superinstruction, minimax approximation, `f16x2` narrowing, and Reality GC rule must pass interval/error bounds, `wrela verify-opt`, and Lean 4 checks where applicable.
4. **Keep `@strict` and `@deterministic` bit-exact.** `f16x2` narrowing, minimax approximations, and non-deterministic GPU sweeps apply strictly outside `@strict` and `@deterministic` simulation contracts.
5. **Delete superseded passes and monomorphized shaders in the same commit.** When `shade_mega_cs`, `trace_wavefront_cs`, or streamed Tape manifests land, delete the replaced G-buffer passes, separate ray kernels, and compiled scene structs immediately.
6. **Build the check first and record same-machine before/after numbers.** Every commit records `tools/w check`, `tools/w perf --serial`, bundle byte sizes (raw + Brotli), peak VRAM, WASM linear memory, and visual diff PSNR on the same machine.

## 5. Architecture overview

```text
  ┌───────────────────────────────────────────────────────────────────────────┐
  │  CLOUDFLARE STATIC EDGE (< 500 KiB zstd/br, HTTP/3 + 103 Early Hints)     │
  │  • index.html (<= 2 KiB inline loader: fires GPU/WASM/WGSL/Tape at t=0)   │
  │                                                                           │
  │  engine.wgsl (<= 35 KiB zstd/br, <= 16 Immutable O(1) Pipelines)          │
  │   1. vis_raster         2. spd_hiz + cull     3. trace_wavefront_cs       │
  │   4. shade_mega_cs      5. continuum_step_cs  6. tape_jit_cell_cs (Tier1) │
  │   7. post_upscale_cs    8. telemetry_hist_cs (live on-device PGO)         │
  │                                                                           │
  │  engine.wasm (<= 350 KiB zstd/br, <= 20 MiB Adaptive Linear Memory)       │
  │   • WebGPU frame encoder + Adaptive LRU Memory Slider (65..180 MiB VRAM)  │
  │   • Deterministic net / rollback / Merkle-DAG Tape sync + UI + Audio      │
  │   • Minimal no_std Zstd decoder + 16–32 KiB trained tape.zdict            │
  │   • WASM-SIMD128 7-Algebra Tape VM + Tier-2 <2 KiB WASM Micro-JIT         │
  │   • Tier-0 (<100 us) + Tier-1 Spatial-Cell E-Graph / Reality GC JIT       │
  └─────────────────────────────────────┬─────────────────────────────────────┘
                                        │ streams & self-optimizes
                                        ▼
  ┌───────────────────────────────────────────────────────────────────────────┐
  │  100% STREAMED TAPE WORLD (Dictionary-Zstd SHA-256 Blobs, 120 B–1.5 KiB)  │
  │  • Islands, Ruins, Materials, Parametric Bodies, Sky, Media, Modal Audio  │
  │  • Live Spells, Parries, Destruction Edits, Seasonal Reaction Tapes       │
  └─────────────────────────────────────┬─────────────────────────────────────┘
                                        │ runtime 3-tier adaptive optimization
                                        ▼
     Tier 0 (<100 us, WASM)  ──►  Tier 1 (0.2–2 ms, GPU/WASM)  ──►  Tier 2 (<0.5 ms, CPU)
     Instant certified Tape       Branchless Hot-Trace Tape         WASM-SIMD128 / Server
     (zero frame stutter)         or degree-1/2/3 Bernstein         native machine code
                                  + Reality GC (0 new pipelines)    for hot physics loops
```

## 6. Phase order

Each phase delivers measurable gains on live `SCENE 21` and `SCENE 22` benchmarks and deletes its obsolete path in the same phase.

| Phase | Title | Main crates and files | Primary win |
| --- | --- | --- | --- |
| 0 | Sub-kernel `wprof 2`, Generative Auto-ISA, and Hardware PGO | `toolchain/ir/src/{pgo,egraph,tape/isa_mine,verify_opt}.rs`, `tools/w`, `lib/engine/march/store/tape.wrela` | Per-Kind/opcode/branch histograms; live WGSL superop synthesis + dead-opcode pruning; real GPU-timer tuning |
| 1 | Proven `f16x2` Narrowing and Visibility-Buffer `shade_mega_cs` | `toolchain/ir/src/{precision_opt,vram_alias}.rs`, `toolchain/shader/`, `lib/engine/march/{march,store,lights,reflect}.wrela` | Delete 4-layer G-buffer DRAM trips; fuse finish + ReSTIR + volumes + reflect; `2x` ALU/half VGPRs on M4/RDNA2 |
| 2 | Unified `trace_wavefront_cs` and Immutable WGSL Core (`<= 16p`) | `lib/engine/march/`, `toolchain/driver/`, `toolchain/shader/` | Collapse 56p -> `<= 16p` (`<= 35 KiB` Brotli); unify all secondary ray passes; strip generic shader bloat |
| 3 | Shipped Tier-1 Spatial-Cell Trace-JIT and Reality GC | `toolchain/tape-jit/`, `lib/engine/march/store/{splice,fit_tape,tape}.wrela` | Branchless hot-cell traces (`>= 95%` native speed); `O(1)` frame time under 100 overlapping battle edits |
| 4 | Minimal `engine.wasm` (`<= 350 KiB`), Streamed Tape World, and Tier-2 CPU Micro-JIT | `toolchain/wasm/`, `toolchain/tape-jit/`, `lib/std/`, `game/world/` | Remove compiled world content from WASM (`47 -> <= 20 MiB`); shared WASM-SIMD128 VM; `< 0.5 ms` CPU micro-JIT |
| 5 | Residual Bricks, Adaptive Memory Slider, and On-Device Live PGO | `lib/engine/march/{sight,store,survey}.wrela`, `toolchain/gpu/`, `toolchain/host/` | `65 MiB` low-RAM browser tier (`0` quality loss); `unorm8` residual bricks; client self-tunes per player GPU |
| 6 | Cold-Boot Browser Gate, 100-Edit Stress Suite, and 5-Target Certification | `toolchain/ir/src/{verify_opt,lean_export}.rs`, `theory/Theory/`, `tools/` | `< 500 KiB` Brotli client; `< 1.0 s` browser first-frame; 5-target fuzzer + 0-sorry Lean proofs |

---

## 7. Phase 0: sub-kernel `wprof 2`, generative Auto-ISA, and hardware PGO

Goal: upgrade PGO from whole-kernel counters to sub-kernel opcode, Kind, branch, and real-hardware-timing feedback that synthesizes and prunes the WGSL Tape VM automatically.

### Check first

1. Record baseline `7d74829` numbers on `SCENE 21` and `SCENE 22`: `tools/w perf --serial` real Metal pass times, 9-GPU `wrela-sim` predictions, active Tape opcode histogram, and `finish_binned_cs` VGPR/ALU counts.
2. Add a unit test in `toolchain/ir/src/pgo.rs` that verifies deterministic round-trip serialization of `wprof 2` (kernel tallies, hardware `serial_ms`, `kind_pixels`, `opcode_pairs`, and `branch_bias`).
3. Add a differential test in `toolchain/ir/src/verify_opt.rs` asserting `max_err <= 1e-5` between every candidate synthesized superinstruction / minimax rewrite and exact `f32` IR evaluation across 10,000 samples.

### Work

1. **Add lightweight GPU atomic telemetry histograms (`lib/engine/march/store/tape.wrela`, `toolchain/host/src/gpu/mod.rs`, `tools/w`).**
   - Gate atomic counters (`kind_pixels[256]`, `opcode_pairs[128]`, `skip_taken[64]`) behind a profile-capture override so normal frames pay zero atomic overhead.
   - Extend `tools/w pgo` to capture both `wrela-sim` tallies and `--serial` hardware GPU pass timings into `wprof 2` (`~/.wrela/pgo.wprof`).
2. **Wire generative Auto-ISA synthesis and dead-opcode pruning into `wrela build` (`toolchain/ir/src/tape/isa_mine.rs`, `toolchain/driver/src/lib.rs`, `toolchain/shader/src/lib.rs`).**
   - Weight candidate multi-op Tape subgraphs by `kind_pixels * dynamic_exec_count * hardware_cost_saved`.
   - Synthesize up to `16` verified compound opcodes directly into the emitted WGSL Tape VM `switch` (replacing hardcoded fixed peephole tables) and translation-validate each opcode with `verify_opt` before emission.
   - Prune unreferenced cold opcodes from the hot `finish_binned_cs` / `shade_mega_cs` `switch` to reduce VGPR allocation and shader instruction-cache size.
3. **Add bounded minimax superoptimization and real-hardware schedule sweeps (`toolchain/ir/src/egraph.rs`, `toolchain/ir/src/reg_pressure.rs`).**
   - Add a fuel-bounded minimax synthesizer for hot bounded transcendental and shading subgraphs (such as Fresnel, smoothstep, and hash trig) certified against `ValueFacts` interval domains and an explicit error budget (`<= 1e-4` outside `@strict`).
   - Add an offline `tools/w pgo --tune` sweep that tests `2–3` candidate workgroup shapes (`8x8`, `16x4`, `32x2`) and remat knees on the top 5 hot kernels using real `--serial` hardware timings and writes the winning schedule into `wprof 2`.

### Done when

`tools/w pgo 21 0 --rebuild` produces a `wprof 2` profile with live Kind, opcode-pair, branch, and hardware-timing records. Generated WGSL contains PGO-mined superinstructions and zero dead opcodes in hot loops. Real M4 Metal `store_finish` drops at least `20%`, `wrela verify-opt --fuzz 2000` passes with `0` failures, and `tools/w check` passes with zero visual regressions.

---

## 8. Phase 1: proven `f16x2` narrowing and visibility-buffer `shade_mega_cs`

Goal: eliminate the 4-layer `Rgba16Float` G-buffer DRAM round-trips and halve shading VGPR pressure via proven `f16x2` precision synthesis.

### Check first

1. Measure current `resolve_cs`, `finish_binned_cs`, `cover+lit`, and `reflect_apply` combined DRAM lines (`> 650k` lines/frame), target VRAM (`~19 MiB`), and real Metal pass times on `SCENE 21`.
2. Add an error-budget proof test in `toolchain/ir/src/precision_opt.rs` verifying that `f16x2` narrowed shading produces `PSNR >= 44 dB`, `0` NaNs, and `0` subnormal underflows across HDR luminance `[1e-4, 65000.0]`.

### Work

1. **Wire `precision_opt.rs` end-to-end into WGSL and Tape ISA v4 (`toolchain/ir/src/precision_opt.rs`, `toolchain/shader/src/lib.rs`, `lib/engine/march/store/tape.wrela`).**
   - Emit native WGSL `f16` / `vec2<f16>` / `vec4<f16>` arithmetic (with automatic `f32` fallback when `shader-f16` is absent in `--webgpu-core-only`) for proven-bounded local coordinates, normals, albedo, roughness, and color accumulators.
   - Keep world-space ray origins, ray parameter `t`, and SDF zero-crossings strictly in `f32`.
   - Pack Tape v4 `tape_32` shading registers into `f16x2` pairs on `shader-f16` devices, cutting register-file footprint by `50%`.
2. **Replace the 4-layer G-buffer with a 64-bit Visibility Buffer (`lib/engine/march/store/boxes.wrela`, `grains.wrela`, `store.wrela`).**
   - Write one `Rg32Uint` visibility target `(packed_t_and_flags, node_and_cell_id)` from primary visibility rasterization.
   - Delete `GBUF_A`, `GBUF_B`, `GBUF_C`, `GBUF_N`, `fin_gbuf`, and the standalone `resolve_cs` material writeout pass.
3. **Fuse finish, ReSTIR DI/GI, volumetric integration, and reflection compose into `shade_mega_cs` (`lib/engine/march/march.wrela`, `lights.wrela`, `reflect.wrela`, `store/finish.wrela`).**
   - Bin `8x8` screen tiles by `(tape_id, cell_tape_id)` in `var<workgroup>`.
   - Evaluate Tape v4 `Substance` directly into registers (never writing `Substance` to VRAM), run ReSTIR DI + GI + volumetric scattering + reflection compose immediately, and output directly to HDR.
   - Apply `vram_alias.rs` 2D lifetime coloring to alias all remaining transient targets.

### Done when

`GBUF_A/B/C/N` and `fin_gbuf` are deleted. Target VRAM drops from `~19 MiB` to `<= 12 MiB`. Combined shading DRAM cache lines drop by at least `45%`. `wrela-sim` `m4_air` drops below `1.5 ms`, `amd_rdna2_handheld` drops below `6.0 ms`, and `SCENE 21` visual diff holds `PSNR >= 42 dB` with `0` holes and `0` NaNs.

---

## 9. Phase 2: unified `trace_wavefront_cs` and immutable WGSL core (`<= 16` pipelines)

Goal: cut shipped WGSL from 56 pipelines / multi-MiB down to `<= 16` immutable pipelines / `<= 35 KiB` Brotli while breaking the desktop `LAUNCH` bottleneck.

### Check first

1. Add a build-size check to `tools/w check` reporting total WGSL pipeline count, raw WGSL byte size, and Brotli-compressed WGSL byte size.
2. Record baseline pass counts (`~38`), `rtx4060` launch-bound frame time (`~1.7 ms`), and per-pass secondary-ray DRAM lines across `light_depths`, `rc_trace_rays`, `reflect_trace_wf_cs`, `sun_through_wf_cs`, `half_depth_macro_ao_cs`, and `caustics`.

### Work

1. **Unify all secondary rays into `trace_wavefront_cs` (`lib/engine/march/wavefront.wrela`, `reflect.wrela`, `lights.wrela`, `radiance_cache.wrela`, `caustics.wrela`, `store/shadows.wrela`).**
   - Define one compact 32-byte `RayPacket` `(origin, dir_oct_tmax, flags_and_kind, dst_slot)` in a shared GPU queue.
   - Sort active packets by `(spatial_cell_hash, dir_octant)` so every warp traverses coherent survey nodes and Bernstein cells in lockstep.
   - Execute shadows, ReSTIR visibility, glossy reflections, multi-bounce glass refraction, Weingarten caustics, and early acoustic rays through ONE universal `trace_wavefront_cs` pipeline, deleting the five separate raymarch pipelines.
2. **Collapse tiny indirect-setup and post passes (`lib/engine/march/march.wrela`, `post.wrela`, `upscale.wrela`).**
   - Merge `draw_args_setup`, `march_args_cs`, `light_depth_setup_cs`, `rc_setup_cs`, and `caustic_prep_cs` into one `frame_prep_cs` dispatch (`-4` launches).
   - Fuse temporal upscale, exact-velocity shutter motion blur, SPD bloom compose, physical eye exposure, and tonemap into one `post_upscale_cs` kernel.
3. **Strip generic shader monomorphization and deduplicate WGSL helpers (`toolchain/driver/src/build.rs`, `toolchain/shader/src/lib.rs`, `lib/engine/`).**
   - Replace `<M: Field>`, `<L: Look>`, `<S: Sky>`, `<D: Medium>`, and `<SW: Swarm>` GPU shader generics with uniform Tape table handles and `@id(k) override` constants so every scene uses the exact same `<= 16` immutable pipelines.
   - Emit shared WGSL Tape interpreter functions once per module instead of duplicating per entry point.

### Done when

`SCENE 21` and `SCENE 22` compile `<= 16` WebGPU pipelines across `<= 2` WGSL modules totaling `<= 150 KiB` raw and `<= 35 KiB` Brotli. Active GPU passes per frame drop to `<= 15`. `wrela-sim` `nvidia_rtx4060` drops below `1.0 ms` (`>= 1,000 fps`), `m4_air` drops below `1.2 ms`, and cold WGSL pipeline compilation completes in `<= 35 ms`.

---

## 10. Phase 3: shipped Tier-1 spatial-cell Trace-JIT and Reality GC

Goal: keep dynamic unscripted battles and months-old destructible worlds at `O(1)` frame time and `>= 95%` of native WGSL speed with zero new WebGPU pipelines.

### Check first

1. Create a 100-edit battle stress benchmark on `SCENE 22` that splices 100 overlapping spell craters, fused glass branches, and ward shields into one courtyard and measures frame time at 1, 10, 50, and 100 edits.
2. Add a differential soundness test comparing unoptimized spliced Cell Tapes against Tier-1 specialized Hot-Trace Tapes and refit Bernstein cells across 50,000 random points (`max_err <= 1e-4`, `0` holes).

### Work

1. **Add GPU hot-cell hit tracking and edit-dirtiness queue (`lib/engine/march/store/tape.wrela`, `splice.wrela`).**
   - Record per-cell screen hits into a compact ring counter to identify the top `256` screen-dominating cells and every cell modified by live spell splicing (`splice.wrela`).
2. **Build the Tier-1 Spatial-Cell Trace-JIT and Reality GC (`toolchain/tape-jit/src/tier1.rs`, `lib/engine/march/store/tape_jit_cell.wrela`).**
   - On dirty multi-edit cells, run **Reality GC**: propagate exact interval bounds over the cell AABB, prove which earlier CSG edits are completely occluded or superseded by newer cavities/fills, delete dead subtrees, and collapse remaining ops via cell-local E-Graph saturation.
   - For the top `256` hot cells, resolve constant `SKIP_IF_GT` and `SKIP_IF_SCALE_LT` branches, inline `CALL_SUBTAPE`, and emit either:
     - a **branchless straight-line Hot-Trace Tape** into a fixed GPU trace ring buffer (for high-frequency carved geometry), or
     - a certified **degree-1/2/3 Bernstein surrogate** via `fit_tape.wrela` (for smooth surfaces, replacing the entire Tape with `64–192 B`).
   - Run fast constant/branch flattening and Bernstein fitting directly on the GPU in `tape_jit_cell_cs` (`<= 0.3 ms/frame` budgeted), and offload heavy multi-edit E-Graph GC to an async WASM worker (`<= 2.0 ms`, zero frame stalls).
3. **Tighten Tier-0 `wrela-tape-jit` latency (`toolchain/tape-jit/src/lib.rs`).**
   - Add Tape v4 superinstruction emission (`AFFINE_P`, `SMOOTHSTEP_C`, `MIX_C`, `FBM3`) and pre-allocated scratch arenas so p99 Tier-0 spell compilation drops below `100 us`.

### Done when

The 100-overlapping-edit courtyard stress test holds within `8%` of 1-edit frame time (`O(1)` scaling) with `0` new WebGPU pipelines created. Hot-cell Tape evaluation reaches `>= 95%` of hand-written specialized WGSL throughput. Tier-0 spell JIT runs in `<= 100 us` p99, and 50,000-point differential checks pass with `0` holes and `0` NaNs.

---

## 11. Phase 4: minimal `engine.wasm` (`<= 350 KiB`), streamed Tape World, and Tier-2 CPU Micro-JIT

Goal: strip all compiled world content out of `game.wasm` into streamed SHA-256 Tape manifests and run CPU simulation on one shared WASM-SIMD128 Tape VM with optional `< 0.5 ms` Tier-2 CPU micro-JIT lowering.

### Check first

1. Add `engine.wasm` raw size, Brotli size, and live linear memory assertions to `tools/w check`.
2. Measure current `game.wasm` size breakdown by symbol/module (engine runtime vs compiled scenes/Kinds/rules) and baseline CPU physics tick time on `SCENE 21` and `SCENE 22`.

### Work

1. **Extract all game content into dictionary-Zstd SHA-256 Tape World manifests (`toolchain/driver/`, `toolchain/abi/`, `game/world/`, `game/scenes/`, `lib/std/stage.wrela`).**
   - Compile scenes, Kinds, materials, parametric bodies, sky, media, Reaction Tapes, and modal audio into content-addressed `.wtape` manifest bundles loaded via HTTP/WebSocket or disk instead of linking them into `game.wasm`.
   - Train a deterministic `16–32 KiB` Zstd dictionary (`tape.zdict`) over corpus Tape v4 instructions, constant tables, and compact `TREE_VERSION = 10` survey roots during `wrela build`, and embed a compact `no_std` Zstd frame decoder (`<= 14 KiB` WASM) + `tape.zdict` inside `engine.wasm`.
   - Compress every `.wtape` manifest chunk and every single-MTU live spell/edit packet with `tape.zdict` (`2.5x to 4.0x` smaller, `<= 15 us` decode across Chrome, Safari, Firefox, and native host).
   - Pack pre-baked Bernstein surrogates and coarse survey roots at the front of `boot.wtape` (`<= 150 KiB` compressed) so Frame 1 renders immediately with zero CPU bake while fine residual bricks stream in over frames 2–10.
   - Delete compiled per-scene and per-Kind CPU code paths from the client WASM binary.
2. **Ship the unified WASM-SIMD128 7-Algebra CPU Tape VM inside `engine.wasm` (`toolchain/wasm/`, `toolchain/tape-jit/src/vm_simd.rs`, `lib/std/audio.wrela`).**
   - Execute deterministic CPU collision, CCD4, Reaction Tapes, server-synced duel state, and AudioWorklet modal synthesis on one 4-wide `v128` WASM-SIMD Tape VM executing the exact same Tape v4 blobs used by the GPU.
   - Keep imperative engine plumbing (WebGPU command encoding, slab allocators, rollback ring, network framing, UI, Tier-0/1 JIT) as compact compiled WASM (`<= 350 KiB` Brotli).
3. **Add Tier-2 Browser WASM-SIMD128 CPU Micro-JIT (`toolchain/tape-jit/src/wasm_emit.rs`, `toolchain/host/`).**
   - For hot CPU physics, collision, or Reaction Tapes executed `> 1,000` times per second, emit a minimal `< 2 KiB` standalone WASM-SIMD128 module directly from the Tape v4 buffer and compile it asynchronously via `WebAssembly.compile()` (`<= 0.5 ms` in Chrome/Safari/Firefox, `wasmtime`/Cranelift on native/server).
   - Keep bit-identical determinism with the Tier-0/1 interpreter under `@deterministic`.

### Done when

`engine.wasm` compresses to `<= 350 KiB` (`zstd` / `br`, including `tape.zdict` and decoder), dictionary-trained Zstd shrinks `.wtape` and spell packets by `>= 2.5x` with `<= 15 us` decode latency, live WASM linear memory on `SCENE 21` drops from `47.0 MiB` to `<= 20 MiB`, and swapping between `SCENE 21`, `SCENE 22`, and a new season manifest requires `0 B` of new WASM and `0 B` of new WGSL. Tier-2 CPU Micro-JIT compiles hot Tapes in `<= 0.5 ms` and matches the WASM-SIMD128 VM bit-for-bit on `@deterministic` tests.

---

## 12. Phase 5: residual bricks, adaptive memory slider, and on-device live PGO

Goal: lock runtime memory onto the browser Pareto knee (`65–120 MiB` VRAM, `16–20 MiB` WASM) and let every player's client adapt automatically to its own GPU and RAM ceiling.

### Check first

1. Measure current VRAM breakdown (`atlas`, `index`, `substance`, `radiance_cache`, `targets`, `scratch`) across `SCENE 21` and `SCENE 22`.
2. Add automated low-RAM (`65 MiB`), balanced (`120 MiB`), and high-battle (`180 MiB`) budget checks to `tools/w check` verifying `0` OOMs, `0` brick thrashing spikes, and `PSNR >= 42 dB` across all three tiers.

### Work

1. **Add `unorm8` quantized residual bricks (`lib/engine/march/store/cache.wrela`, `boxes.wrela`, `codec.wrela`).**
   - For cells whose geometry cannot be captured by a pure degree-3 Bernstein surrogate alone, store the smooth macro field as a Bernstein polynomial and store only the bounded fine residual as an `8^3` `unorm8` brick (`1 B/voxel` instead of `2 B/voxel`).
   - Delete uncompressed `f16` brick storage for residual-eligible cells, cutting atlas VRAM by `40% to 50%` and improving L1/L2 texture cache hit rates.
2. **Implement the Adaptive LRU Memory Slider (`lib/engine/march/sight.wrela`, `store.wrela`, `toolchain/gpu/src/webgpu.rs`).**
   - Query WebGPU adapter limits (`maxBufferSize`, device memory hints) and frame-time pressure at startup and dynamically size three evictable LRU pools (`atlas`, `store_world`, `continuum`) across three tiers:
     - **Low-RAM browser tier (`<= 65 MiB` VRAM, `<= 16 MiB` WASM):** tighter brick LRU + higher Bernstein coverage + aggressive Tier-1 flat traces, preserving identical lossless visual fidelity.
     - **Balanced tier (`<= 95–120 MiB` VRAM, `<= 20 MiB` WASM):** default laptop/handheld Pareto knee.
     - **Battle/desktop tier (`<= 160–180 MiB` VRAM):** opens sparse MLS-MPM / smoke / lightning continuum bricks during active duels and releases them back to the pool when calm.
3. **Ship lightweight on-device live PGO (`lib/engine/march/sight.wrela`, `toolchain/tape-jit/src/tier1.rs`).**
   - Sample GPU timestamp queries (when available) or frame-time deltas every `120` frames to classify the player's live GPU as `ALU`-bound, `DRAM`-bound, or `LAUNCH`-bound.
   - Automatically adjust Tier-1 Trace-JIT promotion thresholds, Bernstein fitting aggressiveness, and LRU eviction weights per device without server intervention.

### Done when

`SCENE 21` runs cleanly at `<= 65 MiB` peak VRAM / `<= 16 MiB` WASM in low-RAM mode with `PSNR >= 42 dB`, and `<= 95 MiB` peak VRAM / `<= 20 MiB` WASM in balanced mode. `SCENE 22` active battles stay `<= 160 MiB` peak VRAM and return to `<= 95 MiB` when calm. `unorm8` residual bricks cut atlas memory by at least `40%` while lowering DRAM cache lines.

---

## 13. Phase 6: cold-boot browser gate, 100-edit stress suite, and 5-target certification

Goal: lock every architectural invariant into automated gates so future game or engine changes cannot regress bundle size, pipeline count, memory ceilings, or mathematical soundness.

### Check first

1. Verify that all targets in Section 2 pass on Apple M4 (`macOS` Metal) and `pop-os` (`Vulkan`) before tightening gate marks in `tools/gate.json`.

### Work

1. **Ship the Cloudflare static edge bootstrap, zero-jank UI shell, and browser cold-boot gate (`web/`, `tools/w`, `tools/gate.json`).**
   - Emit a `<= 2 KiB` zero-waterfall `index.html` with inline critical boot CSS + inline `<script>` + Cloudflare `_headers` (`103 Early Hints` for `engine.wasm`, `engine.wgsl`, `boot.wtape`, immutable SHA-256 cache headers, `Content-Encoding: zstd` preferred with automatic `br` fallback for Safari, plus optional Chrome `dcz` shared-dictionary support).
   - Bundle and minify the hot WebGPU bootstrap shim (`web/host.ts` -> `<= 15 KiB` compressed) and split cold workspace modals (`grimoire.js`, `shell.js`, `replay.js`) behind dynamic `import()` loaded only on panel open or idle prefetch after Frame 1.
   - Build a zero-framework keyboard-first **Spell Workbench** inside the lazy-loaded Grimoire (`web/ui/grimoire.js`, `<= 12 KiB` compressed total) using native `<dialog>`, CSS Grid/Container Queries/`@starting-style`, and a `<= 1.5 KiB` fine-grained signal + keyed DOM reconciler (zero VDOM, zero boot cost): support organic root-and-affix typing with `Tab`/arrow completion, live SVG glyph stroke previews, `< 100 us` `engine.wasm` (`tape-jit`) grammar/resonance/failure diagnostics on each keystroke, `Enter` live sandbox casting into the 3D viewport, and `1–8` binding onto the combat word wheel.
   - Load non-critical `styles.css` (`<= 2.5 KiB` minified/compressed) and any subsetted display WOFF2 font (`<= 18 KiB`, `font-display: swap`) asynchronously after Frame 1 with zero render-blocking `<link>` tags.
   - Remove `backdrop-filter: blur(...)` from active combat HUD layers in `web/styles.css` so WebGPU maintains direct zero-copy scanout at 120+ FPS; reuse Wrela's existing Dual-Kawase blurred HDR pyramid for frosted glass effects or restrict `backdrop-filter` strictly to paused modal panels with `contain: layout style paint` and `content-visibility: auto`.
   - Update combat HUD DOM nodes strictly on dirty state changes using pre-allocated leaf `textContent` slots and compositor-only `transform`/`opacity` animations (`<= 0.05 ms` CPU/frame, zero per-frame `innerHTML` or layout reads, zero JS allocations in the `rAF` loop).
   - Enforce zero-cost accessibility across the DOM and renderer: keep closed modals `hidden`/`inert` (never apply `content-visibility: auto` to active `aria-live` regions), mirror diegetic 3D glyph and parry cues into semantic DOM text (`#hud-sentence`, `#parry-telegraph`), wire `@media (prefers-reduced-motion: reduce)` and an in-game toggle to clamp `post_upscale_cs` flash slew rate `dL/dt`, disable shutter motion blur, and replace spring UI animations with instant/crossfade transitions, and enforce `>= 7:1` contrast, distinct shape/audio encoding beyond color, and `@media (forced-colors: active)` support.
   - Launch `navigator.gpu.requestAdapter()`, `WebAssembly.instantiateStreaming(engine.wasm)`, `fetch(engine.wgsl)`, and `fetch(boot.wtape)` concurrently at `t = 0 ms`, compile all `<= 16` pipelines concurrently via `Promise.all(createComputePipelineAsync)`, and present Frame 1 immediately from Bernstein surrogates before fine bricks stream in.
   - Assert `engine.wgsl <= 35 KiB` compressed, `engine.wasm <= 350 KiB` compressed, total cold-boot bundle `< 500 KiB` compressed, `pipelines <= 16`, `passes <= 15`, balanced peak VRAM `<= 95 MiB`, low-RAM peak VRAM `<= 65 MiB`, and WASM linear memory `<= 20 MiB`.
   - Measure headless browser time-to-first-frame (`< 400 ms` on 100 Mbps / 15 ms RTT, `< 700 ms` on 20 Mbps, `< 150 ms` warm cache).
2. **Extend 5-target differential verification and Lean 4 proofs (`toolchain/ir/src/{verify_opt,lean_export}.rs`, `theory/Theory/Compiler/`).**
   - Fuzz `5,000` random field, material, and multi-edit spliced programs across all five targets: `IR`, `wgpu WGSL`, `wgpu Tier-1 Hot-Trace Tape`, `WASM-SIMD128 Tape VM`, and `Tier-2 WASM Micro-JIT`.
   - Export and prove every generative Auto-ISA superop rule, minimax error bound, and Reality GC dead-edit elimination rule in Lean 4 with `0 sorry`.
3. **Update citations (`docs/citations.md`).**
   - Cite every outside method used across Phases 0–5 (Visibility Buffer: Burns & Hunt 2013; Wavefront Path Tracing: Laine, Karras, Aila 2013; Superoptimization / Equality Saturation: Willsey et al. POPL 2021; Zstandard & Dictionary Compression: Collet RFC 8878; HTTP `103 Early Hints`: Oku RFC 8297; Quantized Residual Fields) in the commit that introduces each method.

### Done when

`tools/w check` passes in `<= 200 ms` warm, `wrela verify-opt --fuzz 5000` passes `5/5` execution targets with `0` mismatches, Lean 4 passes with `0 sorry`, the Cloudflare static cold-boot gate loads in `< 400 ms` cold (`< 150 ms` warm) under `< 500 KiB` `zstd`/`br`, UI accessibility checks pass (`>= 7:1` HUD contrast, `prefers-reduced-motion` strobe/blur clamp, `forced-colors`, and keyboard/gamepad focus isolation), `SCENE 21` hits all Section 2 FPS and memory targets, and the `SCENE 22` 100-edit battle stress suite stays `O(1)` with `0` holes and `0` NaNs.
