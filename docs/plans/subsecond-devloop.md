# Plan: Colab-first sub-second devloop, agent swarms, and multi-machine performance simulation

Status: proposed plan on branch `colab-devloop` (base commit `7a59112`). This plan builds on the samples engine (`docs/plans/samples-engine.md`), the fast lookdev loop (`docs/plans/aaa-and-fast-loop.md`), and the Colab GPU tool (`tools/colab`).

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

## 1. Purpose

This plan has four goals.

1. Make Colab L4 the first-class primary GPU machine for all daily work, with automatic fallback to T4.
2. Let a swarm of 10 to 50 concurrent agents share one warm Colab GPU through a single local broker with zero SSH collisions.
3. Reduce the full inner loop (edit, build, test, judge, and performance diff) to less than 1.0 s for common edits.
4. Build a 4-level machine-independent performance simulator (`wrela-sim`) that predicts frame time and bottlenecks across M4 Air, Intel integrated GPUs, AMD handhelds, and discrete NVIDIA GPUs.

The engine keeps one draw path (`AGENTS.md`). Each phase builds its check first. Next, it measures before and after on the same workload. Then it removes the replaced code in the same commit.

### Terms

| Term | Meaning in this plan |
| --- | --- |
| Primary machine | Colab NVIDIA L4 (24 GiB VRAM, 12 vCPUs, 53 GiB RAM), with automatic fallback to T4. |
| Broker | One local daemon (`tools/colab broker`) that owns the SSH tunnel and routes all agent requests to the Colab GPU pool. |
| Inner loop | One cycle from a saved edit to pass/fail results, a simulated multi-machine FPS diff, and an optional picture. |
| Pipeline | One compiled GPU program (compute or render) in `manifest.json`. |
| Static cost | Deterministic op and live-value counts that the compiler calculates from optimized IR with no GPU run. |
| Vendor stats | Exact register counts, scratch spill bytes, and occupancy from offline vendor shader compilers. |
| Dynamic tally | Deterministic counts that instrumented shaders record in one GPU frame (`wrela build --tally`). |
| Warp trace | A compact sampled record (1% of warps) of basic-block masks, buffer addresses, and 3D texture coordinates from one frame. |
| Machine profile | A JSON file (`tools/machines/<name>.json`) that defines one target GPU class (cores, clocks, caches, TBDR or IMR, bandwidth). |
| Settled store | A GPU brick store that holds all bricks for a scene and needs zero bake frames before draw. |
| Canary scene | One compact scene that holds every engine feature in one camera view for a one-frame check. |
| Calibration run | A periodic run on real hardware (M4, T4, L4, and A100) that checks and tunes `wrela-sim` accuracy. |

## 2. Targets

All inner-loop targets apply to a warm daemon, a warm Colab L4 broker, and a single-file edit in `game/`, `lib/kit/`, or one engine module.

### Speed and swarm scale

| Check | Today | Target (Colab L4 primary) | Target (local M4) |
| --- | --- | --- | --- |
| Fresh Colab VM boot (cached Linux binaries) | 10 min (T4) / 2 min (L4) | 20 s or less | n/a |
| Parse and typecheck (warm local daemon) | 250 to 600 ms | 80 ms or less | 80 ms or less |
| Incremental lower, optimize, and shader emit (1 to 4 dirty pipelines) | 10 to 30 s (M4) / 260 s (T4) | 300 ms or less | 300 ms or less |
| Incremental `wrela test` (affected tests only) | 5 to 25 s | 250 ms or less | 250 ms or less |
| Delta RPC upload and hot-swap in warm host | 2.5 s sync + 3 s launch | 120 ms or less | 80 ms or less |
| One settled frame (judge, dynamic tally, and 1% warp trace) | 5 to 30 s (90 to 800 frames) | 80 ms or less | 60 ms or less |
| `wrela-sim` multi-machine FPS replay (CPU) | n/a | 150 ms or less | 150 ms or less |
| Total inner loop (edit to pass/fail and simulated FPS diff) | 60 to 300 s | **950 ms or less** | **650 ms or less** |
| Concurrent swarm agents per shared GPU (p95 wait under 100 ms) | 1 (serial lock) | **30 to 50 on L4** (10 to 20 on T4) | 1 |
| Monthly Colab credit budget (full-time multi-agent use) | n/a | 2,000 CU/mo or less | n/a |

### Accuracy of 4-level performance simulation

| Subject | Target |
| --- | --- |
| Run-to-run variance of static cost and vendor stats | 0% (bit-exact across all machines) |
| Run-to-run variance of dynamic tally and sampled warp trace | 0.1% or less across M4, T4, L4, and A100 |
| Median error on known calibrated GPUs (M4, T4, L4, A100) | 6% or less across all gate scenes |
| Leave-one-out median error on a held-out unseen GPU architecture | 12% or less across all gate scenes |
| Direction match (faster or slower vs real M4) | 95% or more across algorithm and shader edits |
| Bottleneck match (ALU, SFU, texture, cache, DRAM, TBDR tile, or latency) | 90% or more against hardware counters |

### Coverage of the inner loop

| Subject | Target |
| --- | --- |
| Build-time proof checks (SDF bounds, NaN-freedom, material ranges, static budgets) | 100% of compiled fields and pipelines |
| CPU micro-judge (sparse deterministic rays in WASM) | 256 rays a scene in 150 ms or less, zero GPU use |
| Offline shader validation (`spirv-val`, vendor compilers, and Apple `metal` on macOS) | 100% of dirty shaders in 80 ms or less |
| One-frame canary scene judge | 0 holes, 0 extras, accuracy within `tools/gate.json` marks |

## 3. Rules

Obey `AGENTS.md` in every phase.

- Build the check or benchmark before you build the optimization.
- Keep one draw path. Do not add a fast-only shader mode that changes pixels or physics.
- Keep all dynamic tallies and warp traces hardware-independent so L4, T4, A100, and M4 give the same numbers.
- Do not overwrite real M4 marks in `tools/gate.json` with simulated numbers. Store simulated targets in `tools/machines/`.
- Validate both SPIR-V and MSL on dirty pipelines. Run `spirv-val` and offline vendor compilers on Colab, and Apple `metal` on macOS CPU.
- Do not cache a build, test, or binary without a complete transitive hash of every input file, flag, and `--set` value.
- Isolate each agent GPU job so one bad shader or timeout never kills the shared Colab host.
- Auto-stop idle Colab VMs after a set timeout so unused sessions do not burn credits.
- Remove replaced cache paths or old test runners in the same commit as the new path.

## 4. Phase order

Cut build waste first so every later phase iterates fast (Phase 1). Make Colab L4 a fast, swarm-ready shared GPU service second so all agents can run concurrently right away (Phase 2). Push invariant proofs and CPU ray probes to build time third so bad edits fail with zero GPU cost (Phase 3). Build the warm compiler daemon, warm GPU server, and settled store snapshots fourth to hit the `< 1 s` inner loop (Phase 4). Build the 4-level `wrela-sim` performance engine and validate it across M4, T4, L4, and A100 fifth (Phase 5). Add the one-frame canary scene and update `AGENTS.md` for the Colab-first workflow last (Phase 6).

| Phase | Goal | Main files |
| --- | --- | --- |
| 1. Cache before lower and incremental tests | Lower only dirty pipelines and run only affected tests | `toolchain/lower/src/lib.rs`, `toolchain/lower/src/gpu.rs`, `toolchain/driver/src/pipeline_cache.rs`, `toolchain/driver/src/lib.rs`, `toolchain/cli/src/test.rs` |
| 2. Colab L4 binary cache and swarm broker | Boot VMs in 20 s and let 10 to 50 agents share one GPU safely | `tools/colab`, `toolchain/host/src/tool/drive.rs` |
| 3. Build-time proofs and CPU micro-judge | Catch NaNs, bad materials, bad bounds, and holes with no GPU | `toolchain/ir/src/ranges.rs`, `toolchain/ir/src/derive/`, `lib/engine/judge/`, `toolchain/cli/src/build.rs` |
| 4. Warm daemon, warm GPU host, and store snapshots | Cut cold start and brick warm-up to less than 100 ms | `toolchain/driver/src/query.rs`, `toolchain/cli/src/main.rs`, `toolchain/host/src/gpu/mod.rs`, `toolchain/host/src/main.rs`, `lib/engine/march/store.wrela`, `tools/colab` |
| 5. Four-level `wrela-sim` performance engine | Predict multi-class FPS and bottlenecks from static, vendor, tally, and warp traces | `toolchain/ir/src/tally.rs`, `toolchain/ir/src/uniformity.rs`, `toolchain/abi/src/manifest.rs`, `toolchain/gpu/src/vulkan.rs`, `toolchain/sim/`, `tools/cost`, `tools/machines/` |
| 6. Canary scene and Colab-first `AGENTS.md` | Check all engine paths in one settled frame and update team rules | `game/scenes/main.wrela`, `tools/gate`, `tools/cost`, `AGENTS.md` |

## 5. Phase 1: Cache before lower and incremental tests

### Goal

Do not lower unchanged pipelines. Do not run unchanged tests in `wrela test`. Cut warm incremental builds from 15 to 30 s down to less than 1.0 s.

### Check first

1. Add a benchmark script that edits `game/world/parry.wrela` and `lib/engine/march/post.wrela`. Measure `wrela build` and `wrela test` wall time.
2. Add a cache soundness test. Build once with the cache on and once with `WRELA_PIPELINE_CACHE=off`.
3. Confirm that `game.wasm`, all shader files, and `manifest.json` match byte for byte.

### Work

1. Compute a semantic hash for each GPU pipeline before the compiler lowers it.
   - Walk the transitive call graph of each pipeline entry point in `wrela_sema::Checked`.
   - Include function bodies, struct and enum layouts, constant values, `--set` flags, target, shader checks, and the compiler binary digest.
2. Check `DiskPipelineCache` with this hash before `toolchain/lower/src/gpu.rs` runs on the pipeline.
   - On a cache hit, read the cached `PipelineOut`, emitted shader bytes, and static analysis from disk.
   - Skip IR lower, IR optimization, and shader emit for that pipeline.
3. Cache `wrela test` results per test function in `~/.wrela/test-cache/`.
   - Compute the hash of each test from its transitive semantic call graph and the compiler binary digest.
   - On a cache hit, print `ok (cached)` with no WASM compile or execution.
   - Add `--no-cache` to run all tests.
4. Apply the same per-test cache to world contract checks at build time (`wrela: the contracts took ...`). An edit to one asset then runs only the contract for that asset.

### Exit criteria

- An edit to `game/world/parry.wrela` lowers 6 or fewer pipelines out of 154.
- Warm `wrela build game/scenes --target vulkan` after a single-file edit finishes in 1.0 s or less.
- Warm `wrela test lib/engine lib/kit game/world` after a single-file edit finishes in 0.5 s or less.
- The cache soundness test passes with zero byte diffs against an uncached build.

## 6. Phase 2: Colab L4 binary cache and swarm broker

### Goal

Make Colab L4 the default primary GPU with 20 s cold starts, automatic fallback to T4, and idle auto-stop. Let many agents share one GPU safely through one local broker.

### Check first

1. Measure current `tools/colab up --gpu L4` cold start time from zero to first rendered PNG.
2. Add a concurrency test that launches 10 parallel `tools/colab` client requests against one shared VM and verifies zero HTTP 429 errors.

### Work

1. Make `L4` the default GPU in `tools/colab` with an automatic fallback list (`L4,T4` by default).
   - If `colab new --gpu L4` fails or times out on HTTP 503, fall back to `T4 --high-mem` and then `T4`.
2. Add a prebuilt Linux binary cache keyed by the git tree hash of `toolchain/`.
   - After a Colab build of `wrela` and `wrela-host`, pull the two binaries into `~/.wrela/colab/bin-cache/<toolchain-hash>/`.
   - On a fresh VM boot, upload the cached binaries in ~3 s. Do not run a cold `cargo build`.
   - Keep `cargo build` only when the `toolchain/` hash changes.
3. Add `tools/colab broker` (a lightweight local HTTP/Unix-socket daemon) for multi-agent swarms.
   - Hold one OpenSSH `ControlMaster` tunnel per active Colab VM (1 to N VMs in a pool).
   - Forward one remote worker port per VM (`127.0.0.1:<port> -> colab:<port>`).
   - Route requests from all local worktrees and subagents through the broker so agents never open extra SSH sessions.
   - Load-balance across multiple VMs when a swarm pool has more than one GPU.
4. Add an idle auto-stop timer on the broker (default 30 min with zero requests) so idle VMs stop automatically and save credits.
5. Add per-request isolation on the remote GPU worker (like `toolchain/host/src/tool/drive.rs`).
   - If one agent's shader hits the 50 ms guard or traps, return an error to that agent. Respawn the worker cleanly with no impact on other agents.

### Exit criteria

- Fresh `tools/colab up` with a warm binary cache boots an L4 (or fallback T4) and renders its first PNG in 20 s or less.
- 10 concurrent agents run `tools/colab shot` against one shared L4 through `tools/colab broker` with zero HTTP 429s and zero failed jobs.
- Idle auto-stop terminates an unused VM cleanly and leaves 0 active sessions in `colab sessions`.

## 7. Phase 3: Build-time proofs and CPU micro-judge

### Goal

Catch broken fields, bad materials, NaNs, static cost regressions, and ray holes at build time or on CPU. Finish these checks in less than 0.5 s with zero GPU use.

### Check first

1. List each failure class that currently needs a GPU run (holes, NaN or Inf outputs, bad material ranges, wrong SDF gradients, and static cost spikes).
2. Add regression tests that fail for each class so each new check proves it catches the fault.

### Work

1. Extend compile-time interval checks (`toolchain/ir/src/ranges.rs`) on GPU pipelines and `Material` or `Substance` functions.
   - Report definite NaN or Inf expressions at compile time (divide by zero, `sqrt` of a negative range, `log` of a non-positive range).
   - Verify physical ranges for `Material` outputs (albedo in `[0, 1]`, roughness in `[0.04, 1]`, density above `0`).
2. Add optional static cost budgets (`tools/cost-budget.json`) that `wrela build` checks.
   - Fail the build if a pipeline raises `kept` bytes, static work, or 3D texture samples past its budget without an explicit budget update.
3. Add a deterministic CPU micro-judge (`wrela test --micro-judge` or inside `lib/engine/judge/`).
   - Cast 256 deterministic golden-ratio rays per scene through the CPU field and brick-tree queries in WASM.
   - Check hit distance error, normal error, NaN or Inf count, energy bounds, and mean march steps per ray.
   - Run all scenes in parallel across CPU cores with a per-scene dependency cache.
4. Run offline shader validation on dirty pipelines only (`spirv-val` everywhere and Apple `metal` on macOS CPU).

### Exit criteria

- All 5 injected regression faults fail at build time or in the CPU micro-judge with zero GPU execution.
- Warm CPU micro-judge finishes in 150 ms or less for one changed scene.
- Offline shader validation of 1 to 4 dirty shaders finishes in 50 ms or less.

## 8. Phase 4: Warm daemon, warm GPU host, and store snapshots

### Goal

Remove cold process startup, cold shader compile, and 90 to 800 frames of brick-store warm-up. Cut the full Tier 1 GPU check to less than 1.0 s on Colab L4 and local M4.

### Check first

1. Profile wall time for each step from file save to JSON result. Measure process spawn, parse, lower, host startup, pipeline compile, store settle, frame run, and network delta.
2. Confirm that a reloaded store snapshot produces the same `baked judge` numbers (within `0.01%`) as a cold settle from frame 0.

### Work

1. Add `wrela daemon` (`toolchain/cli/` and `toolchain/driver/`).
   - Listen on a local Unix socket (`~/.wrela/daemon-<worktree>.sock`).
   - Keep parsed `SourceMap`, `lib/std`, `lib/engine`, `lib/kit`, and `wasmtime` compiled modules in memory.
   - On a `check`, `test`, or `build` request, re-read only files with a new mtime or hash. Re-check affected modules and lower only dirty pipelines (Phase 1).
   - Emit a delta manifest that lists only pipelines whose bytes changed since the last build.
2. Add `wrela-host --serve <addr>` (`toolchain/host/src/main.rs` and `toolchain/host/src/gpu/mod.rs`).
   - Keep one GPU device, one command queue, all compiled pipelines, and an LRU pool of settled brick stores alive in VRAM.
   - Accept a delta update (new `game.wasm` plus only the dirty `.spv` or `.metal` blobs, 50 to 200 KB).
   - Compile only the dirty pipelines with the `spare` and `keep_ready` hot-reload code in `toolchain/host/src/gpu/mod.rs`.
   - Run 1 requested step (`judge`, `tally`, `trace`, `shot`, or `frames N`) and return compact JSON and optional PNG bytes.
3. Add VRAM retention and kind-level invalidation for the settled brick store (`lib/engine/march/store.wrela` and `toolchain/host/`).
   - Keep 5 to 12 settled hero scenes live in L4's 24 GiB VRAM across agent requests.
   - Hash each world kind's field definition separately from lighting, marcher, and post-process code.
   - When only lighting, material finish, marcher, or post-process code changes, keep 100% of baked bricks (0 settle frames).
   - When one kind's geometry changes, evict and re-bake only that kind's bricks. Do not clear the whole store.
   - Save settled store snapshots to disk (`~/.wrela/store-snapshots/<scene-hash>/`) so a restarted host reloads a settled scene in 1 frame.
4. Connect `tools/colab broker` to `wrela-host --serve` and local `wrela daemon`.
   - On `tools/colab dev`, compile the `--target vulkan` delta locally and send dirty bytes to the broker. Run 1 settled frame on Colab L4 and print the result.

### Exit criteria

- On a shader, material, or game-logic edit, the warm Tier 1 loop finishes in **950 ms or less** on Colab L4. On local M4, it finishes in **650 ms or less**.
- Under a 20-agent simulated swarm load on one Colab L4, p95 request wait stays under 100 ms.
- A reloaded store snapshot matches cold-settled `baked judge` metrics within 0.01% on `SCENE 13 VIEW 1`.
- A geometry edit to one kind re-bakes only that kind and keeps all other kinds cached.

## 9. Phase 5: Four-level `wrela-sim` performance engine

### Goal

Simulate FPS and exact hardware bottlenecks across machine classes from one hardware-independent run. Cover M4 Air, M4 Pro, Intel Iris Xe, Intel Arc, AMD RDNA2, RTX 4060, T4, L4, and A100. Cross-validate accuracy on 4 real GPUs (M4, T4, L4, and A100).

### Check first

1. Collect real wall-clock per-pass timings (`--timestamps --serial`) across 6 gate scenes (`SCENE 1`, `10`, `11`, `13`, `16`, `19`). Run on M4, Colab T4, Colab L4, and Colab A100.
2. Save this 4-GPU ground-truth dataset in `tools/machines/calibration/` as the accuracy benchmark for all 4 levels.

### Work

#### Level 1: Build-time static IR cost envelopes (0 ms GPU)
1. Emit a static cost vector per pipeline in `manifest.json` (`toolchain/abi/src/manifest.rs` and `toolchain/driver/src/build.rs`).
   - Count f32 ALU ops, f16 ALU ops, transcendental SFU ops (`sin`, `cos`, `exp`, `log`, `pow`, `sqrt`), and integer ops.
   - Count storage buffer loads, storage buffer stores, 2D texture samples, 3D texture samples, and atomic ops.
   - Record peak live scalar values per function (register pressure estimate) and non-uniform branch counts (`toolchain/ir/src/uniformity.rs`).
2. Add `tools/cost --diff <old-manifest> <new-manifest>` to flag static regressions at build time.

#### Level 2: Offline real vendor compiler stats (0 ms target GPU)
1. Query `VK_KHR_pipeline_executable_properties` in `toolchain/gpu/src/vulkan.rs` on Colab to extract real NVIDIA register counts, local scratch spill bytes, and internal instruction counts.
2. Add offline compiler adapters on Linux/Colab CPU for non-NVIDIA targets:
   - AMD RDNA2/3/4 via Radeon GPU Analyzer (`rga`) or LLVM `amdgpu` (`VGPR`, `SGPR`, scratch spills, occupancy).
   - Intel Xe/Arc via Mesa/IGC `shader-db` (`SIMD8/16/32` instruction counts, register spills).
   - Apple M4 via Apple `metal` offline compiler on macOS CPU.
3. Cache vendor stats per pipeline hash in `DiskPipelineCache` so unchanged pipelines pay 0 ms.

#### Level 3: Per-pass roofline, TBDR/IMR, and machine profiles
1. Extend `toolchain/ir/src/tally.rs` and `wrela_abi::TALLY_WORDS` with dynamic memory, texture, and divergence counts:
   - Storage buffer read bytes and write bytes (lane sum and subgroup stream for widths 16, 32, and 64).
   - 2D texture samples, 3D trilinear texture samples, and atomic ops.
   - Engine algorithm counts: march steps, box tests, shadow rays, and bricks baked.
2. Define target machine specs in `tools/machines/*.json`:
   - `m4_air.json` (10-core TBDR, 120 GB/s unified memory, 16 MB SLC, 32-wide SIMD).
   - `m4_pro.json` (20-core TBDR, 273 GB/s unified memory, 24 MB SLC, 32-wide SIMD).
   - `intel_iris_xe.json` (96 EU IMR, 68 GB/s LPDDR, 4 MB L3, 16/32-wide SIMD).
   - `intel_arc_b580.json` (20 Xe-core IMR, 456 GB/s GDDR6, 18 MB L2).
   - `amd_rdna2_handheld.json` (8 CU IMR, 88 GB/s LPDDR5, 1 MB L2, 32/64-wide wave).
   - `nvidia_rtx4060.json` (24 SM IMR, 272 GB/s GDDR6, 24 MB L2, 32-wide warp).
   - `nvidia_t4.json`, `nvidia_l4.json`, and `nvidia_a100.json` (calibration machines).
3. Model parallel hardware units per pass as `T_launch + occupancy_factor * max(T_ALU, T_SFU, T_TEX, T_MEM, T_ROP)` with wave quantization (`ceil(groups / active_waves)`).
4. Model TBDR vs IMR render-target traffic directly from `wrela-host` pass load/store actions (0 DRAM bytes for transient TBDR tile attachments; full L2/DRAM bytes on IMR).

#### Level 4: Trace-driven cache, warp-scheduler, and TBDR tile simulator (`toolchain/sim/`, `wrela-sim`)
1. Add a `--trace` instrumentation mode beside `--tally`. Log 1 in every 64 or 128 warps (about 1% of tiles, 1 to 4 MB per frame).
   - Record each sampled warp's basic-block path and active lane mask (`ballot`) at branches and loops.
   - Record per-lane storage buffer byte addresses and 3D brick-atlas `(x, y, z, mip)` coordinates.
2. Build a pure-Rust discrete-event simulator crate (`toolchain/sim`, `wrela-sim`). Replay the 1% warp trace in 150 ms or less on CPU for all profiles in `tools/machines/`.
   - **Set-associative L1, texture, L2, and SLC cache simulator:** replays sampled addresses with each GPU's line size, associativity, capacity, and 2D/3D Morton tiling. Reports exact hit rates, non-coalesced transactions, and 3D brick-atlas thrash.
   - **Warp-scheduler and latency-hiding simulator:** combines Level 2 occupancy, the IR dependency graph, and cache-miss latencies. Measures dependent pointer-chase stalls in `store_boxes` tree walks and hash lookups.
   - **TBDR tile-memory simulator:** models 32x32 tile bins and on-chip attachment byte limits for M4 Air and mobile profiles. Flags tile-memory spills to DRAM.
   - **Barrier-DAG critical-path simulator:** replays `wrela-host` pass barriers across SMs/cores to model launch gaps, tail warps, and DRAM channel saturation.
3. Print a multi-machine FPS and bottleneck report from one Colab run.
   - For each profile, print predicted ms, FPS, and delta vs baseline. Also print the top bottleneck (ALU, SFU, 3D tex, cache, DRAM, tile spill, occupancy, or latency).
4. Run 4-GPU leave-one-out validation:
   - Fit global simulator constants on 3 real GPUs and predict the held-out 4th GPU across all 4 rotations (`M4`, `T4`, `L4`, `A100`).

### Exit criteria

- `wrela-sim` replays a 1% warp trace across 6 machine profiles in 150 ms or less on CPU.
- Dynamic tally and 1% warp trace metrics agree within 0.1% between M4, T4, L4, and A100.
- Calibrated median error on M4, T4, L4, and A100 is 6% or less across all 6 gate scenes.
- Leave-one-out median error on a held-out unseen GPU architecture is 12% or less.
- Bottleneck classification matches real hardware counters at least 90% of the time.

## 10. Phase 6: Canary scene and Colab-first `AGENTS.md`

### Goal

Cover all critical engine paths in one 1-frame settled scene so daily work runs entirely on Colab L4 in less than 1.0 s. Update `AGENTS.md` to make Colab L4 the primary workflow and M4 a periodic calibration check.

### Check first

1. List every engine path that `still` (11 scenes), `bodies` (5 poses), `light` (4 scenes), and `upscale` (4 views) test.
2. Confirm that the canary scene contains every path in that list.

### Work

1. Add one compact canary scene (`CANARY`, e.g., `SCENE 21` in `game/scenes/main.wrela`) that places every engine path in one camera view.
   - Include a carved oak table with fine grain and bump (primary visibility and finish).
   - Include thin staves and sharp creases (crease normals and distant anti-flicker).
   - Include a transmissive glass branch over a bright background (refraction and dispersion).
   - Include a hot emissive light source and shadow caster (dynamic probes, shadow cubes, and light judge).
   - Include a joined creature limb in motion and a CSG-cut column (motion vectors, upscale, and dynamic kinds).
2. Cache the brute-force path-traced reference PNG for the canary scene in `~/.wrela/light-ref/` with the same content hash as `tools/gate`.
3. Make the canary scene the default target of `tools/colab dev` (and local `tools/dev`).
   - Run `tools/layers`, incremental `wrela test`, build-time proofs, static cost diff, and offline shader validation.
   - Run 1 settled frame on the shared Colab L4 broker for judge, light reference diff, dynamic tally, 1% warp trace, and `wrela-sim` multi-machine FPS diff.
4. Add `tools/cost --calibrate` to re-verify M4, T4, L4, and A100 calibration marks periodically.
5. Update `AGENTS.md` Rule 4 and Rule 5.
   - Make Colab L4 (through `tools/colab broker` and `tools/colab dev`) the primary machine for all daily work and agent swarms.
   - Keep M4 `tools/gate` and `tools/cost --calibrate` for periodic silicon calibration, Metal backend changes, macOS window checks, and pre-merge milestones.

### Exit criteria

- The one-frame canary check finishes in less than 1.0 s on Colab L4. It catches injected faults in holes, creases, refraction, light, motion, cache thrash, and spills.
- `tools/cost --calibrate` passes across M4, T4, L4, and A100 within all accuracy targets.
- `AGENTS.md` documents the Colab-first workflow, swarm broker usage, and periodic M4 calibration rules clearly.

## 11. Known limits

Some edits cannot finish in less than 1.0 s, and no simulator replaces real silicon 100%. This plan states these limits directly.

1. **Core shared header edits.** An edit to `lib/std/field.wrela` or `lib/engine/march/common.wrela` changes the transitive hash of most pipelines. A full lower and compile of all 154 pipelines takes 5 to 15 s.
2. **Rust toolchain edits.** An edit to files under `toolchain/` needs `cargo build` (3 to 15 s incrementally) and a binary cache refresh.
3. **Large geometry edits.** An edit to the SDF of a large kind needs a re-bake of that kind's bricks. That re-bake adds 0.3 to 1.5 s to the first frame after the edit.
4. **Private compiler and compression effects.** Apple's private AGX compiler, hardware framebuffer compression (AFBC/DCC), and thin-laptop thermal limits do not appear in IR counts. Run periodic M4 calibration and pre-merge `tools/gate` checks.
5. **Colab assign volatility.** Colab L4 pools can return brief HTTP 503 errors during peak demand. Automatic fallback to T4 keeps work on track with identical deterministic counts.

## 12. Plan verification

The plan is done only when all six checks pass on the same revision.

1. **Speed check:** Time 10 single-file edits across `game/world/`, `lib/kit/`, and `lib/engine/march/`. Median wall time is 950 ms or less on Colab L4 and 650 ms or less on local M4.
2. **Swarm check:** Run 20 concurrent agent clients against one shared Colab L4 through `tools/colab broker` for 5 minutes. Confirm zero HTTP 429s, zero cross-agent faults, and p95 queue wait of 100 ms or less.
3. **Determinism check:** Run dynamic tally and 1% warp trace twice each on M4, T4, L4, and A100 on the settled canary scene. All counts agree within 0.1%.
4. **4-GPU leave-one-out check:** Validate `wrela-sim` on all 4 held-out GPU rotations (`M4`, `T4`, `L4`, `A100`) across 6 gate scenes. Calibrated median error is 6% or less and held-out unseen GPU error is 12% or less.
5. **Soundness check:** Compare daemon incremental builds and cached tests against fresh uncached builds. Outputs match byte for byte.
6. **Gate check:** Run full `tools/gate` on the M4 once at completion. Put before and after numbers in the final commit message.
