# Plan: Epoch 3 Toolchain — Full-Language Verified RVSDG Compiler, Wave-Trace GPU Simulator, Build-Time Visual/Spatial Certifier, and Wrela Intent Spec DSL (Rev 2)

Status: blocking Epoch 3 toolchain plan on branch `t3/lean-verified-stack`. Start after `docs/plans/strand-isa-and-verified-fp.md` passes its Section 7.3 Exit Gate (`tools/stage-gate.json == 7`). Complete this plan (`tools/stage-gate.json: 7 -> 8`) before starting `docs/plans/verified-world-engine.md`.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Upgrade the locked Epoch 2 toolchain into a full-language verified compiler, a millisecond microarchitectural GPU simulator, a build-time visual and spatial certifier, and a declarative intent specification system for Pure `.wrela`.

1. **Full-Language Verified RVSDG Compiler and E-Graph Optimizer (Track C1):**
   * Unify surface `.wrela` desugaring, const-generic monomorphization, `FullCore`, and Dual RVSDG (`Simple`, `Gamma`, `Theta`, `Lambda`) into one verified compiler pipeline.
   * Close all three soundness links: `FullCore -> RVSDG`, `RVSDG -> RVSDG` (proof-producing E-Graph optimization), and `RVSDG -> 8-register FluxV2 + sandboxed AOT WASM`.
   * Compile all `9` Epoch-2-compatible static and showcase scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`), all `lib/kit/shapes/*` craft assets, and all `game/rules/*` + `game/ui/*` modules into signed `.wreel` v2 bundles with zero per-scene WGSL compilation.
   * Convert diagnostic `SCENE 5` and multi-eye audit `SCENE 6` into native build-time `spec field` contracts.
2. **Tile-Cluster Wave-Trace 9-GPU Simulator (`wrela-sim` v2, Track C2):**
   * Replace the empirical scene constants in `Wrela/Impl/Cli/SimPerf.lean` with a unified native CPU `FluxV2` evaluator over `FloatArray` Structure-of-Arrays (SoA) data.
   * Trace `M = 16` stratified contiguous `16x16` screen tiles (`4,096` fine rays across `64` full `8x8` workgroups plus exact `4x4` coarse `160x90` sub-tiles) to preserve real workgroup divergence and `needs_refine` depth-skip behavior.
   * Consume `100%` of the hardware fields in `tools/machines/*.json` (`architecture`, `wave_width`, `max_waves_per_cu`, `reg_file_kb_per_cu`, `max_workgroup_sram_kb_per_cu`, `l1`/`l2`/`dram` bandwidth and latency, `alu_f32`/`alu_f16`/`sfu`/`tex_2d`/`tex_3d`/`rop`, and tile memory).
   * Predict frame times across all `9` GPUs in `< 10 ms` on CPU using one analytical stack-distance cache model and static WGSL liveness analysis, achieving `<= 8%` median drift (`<= 12%` max drift) against live Dawn timestamps with zero per-scene overrides.
3. **Build-Time Visual and Spatial Certifier with CPU Reference Oracle (Track C3):**
   * Share one typeclass-polymorphic `FluxDomain D` interpreter across concrete execution (`ConcreteVec4F32`) and nonsmooth analysis (`ClarkeAffineJet4`).
   * Certify finite Clarke-Lipschitz bounds (`lipSpace`, `lipTime`) using Lebourg's Mean Value Theorem and fold `floor_f12(1 / L_b)` directly into non-unit brick `FluxV2` sub-tapes without modifying Epoch 2's locked `8 B` `BrickTapeHeader`.
   * Certify finite non-NaN radiance, totalized surface normals, compositional BSDF energy conservation (`rho_hd + tau_hd <= 1`) with `eta^2`-scaled reciprocity, and witness-verified spatial invariants (`resting_on`, `disjoint`, `navigable`).
   * Reuse `ConcreteVec4F32` as an offline, ULP-bounded CPU reference oracle (`w check --cpu`) while keeping strictly one runtime draw path (Core WebGPU 1.0).
4. **First-Class Wrela Intent Spec DSL and Unified `LratCgCert` Verifier (Track C4):**
   * Replace ad-hoc unit `@test` suites for pure game logic, rules, and geometry plus all string-scraping and hardcoded fallbacks in `Wrela/Impl/Frontend/GameVerify.lean` with native `.wrela` `spec` blocks.
   * Support three polarities: `law`/`always` (`forall`), `witness`/`scenario` (`exists` for constructive intent and non-vacuity), and `forbid` (`not exists` for exploit refutation).
   * Unify propositional LRAT, rational Simplex, Chvatal-Gomory integer cuts, bounded `PdrIc3`, and `NoSoftlockCert` ranking proofs under one compact Pure-Kernel certificate checker (`checkLratCgCert`) with mandatory integer-overflow checks.
   * Bind external Leaf Mathlib proofs through `tools/proof-lock.json` verified by `w prove --math` and `wrela-audit`.
5. **MMO Gameplay Applications and Certified Auto-Tuning (Track C5):**
   * Prove bit-exact N-peer optimistic rollback convergence over a confirmed-horizon `256 KiB` checkpoint (`snap_confirmed`) matching `canonicalEpoch2Layout`.
   * Compile live player-authored spells synchronously in Pure `.wrela` AOT WASM (`game/rules/spell_workbench.wrela`) into sandboxed `<= 260`-op `WTZ3` `FluxV2` sub-tapes with zero client private signing keys and zero runtime shader compilation.
   * Connect Track C1's certified E-Graph rewrite space to Track C2's `< 10 ms` multi-GPU simulator (`w optimize`) with a `<= 5%` max-regression guard across all `9` GPUs.

## 2. Architectural Principles

Obey these nine rules in every Epoch 3 commit:

1. **Keep one runtime draw path.** Execute all live browser and gameplay rendering on Core WebGPU 1.0 (`5` fixed ISA-derived WGSL passes with zero per-scene WGSL compiles). Use the CPU `FluxV2` evaluator strictly as a build-time verifier, wave micro-tracer, and offline reference oracle. Never link `CpuRefImage` into `web/` or `deck.wasm`.
2. **Keep `Wrela/Spec/Genesis.lean` and Epoch 2 binary layouts intact.** Stage all new Epoch 3 specifications under `Wrela/Spec/Epoch3/` in spec-only commits (`0` `Impl`/`Proof` edits, `nanoda_bin` and `leanchecker-paranoid` verified, `< 30 s` per module, `0` wildcards on closed enums, `>= 2` independent audits). Never alter locked `8 B` `BrickTapeHeader` or `4 MiB` `canonicalEpoch2Layout`.
3. **Keep Mathlib strictly in leaf `proofs/`.** Follow `Theory -> Spec <- Impl`. Prove all nonsmooth analysis, BSDF, octree, integer-cut, and rollback theorems in `proofs/Theory/` with `0` `sorry` and `0` custom axioms. Keep standalone `.lake/build/bin/wrela` at `0` `Lean.*` imports and `0` external solver binaries.
4. **Use one polymorphic math semantics.** Define `FluxDomain D` once in `Wrela/Spec/Epoch3/FluxDomain.lean` with one generic lifting theorem. Instantiate `D` for concrete execution, Clarke-Lipschitz verification, and downstream World Engine 4D algebras (`AD`, `Weingarten`, `ChebAff`, `Time-Dual`).
5. **Separate Tier A exact rewrites from Tier C enclosed rewrites.** Allow bit-exact rewrites (`i32`/`i64`/`Q3.12`/`min`/`max`/boolean/DCE/struct scalarization) under Tier A `EGraphInv` certificates. Require outward-rounded `FluxBounds` enclosure certificates for every Tier C floating-point rewrite.
6. **Forbid vacuous specifications.** Require every `spec law` precondition to pass a constructive satisfiability witness. Require every `spec machine` block to cover `100%` of reachable transition branches with concrete `witness` traces. Preserve cross-boundary hardware and differential checks (`deck.wasm`, V8, Dawn, CDP, `modal16.wasm`).
7. **Bind every proof to production symbols and real `.wrela` files.** Delete all string-scraping helpers and hardcoded game-graph fallbacks in `Wrela/Impl/Frontend/GameVerify.lean`. Prove every `Wrela/Proof/Epoch3/*.lean` theorem directly over production `Wrela/Impl/*` symbols.
8. **Eliminate per-scene calibration overrides.** Fit `wrela-sim` v2 VM-loop parameters strictly from `10` synthetic `.wreel` basis tapes per GPU family. Validate out-of-sample across real scenes. Ban scene-ID conditionals inside `Wrela/Impl/Sim/`.
9. **Obey file-size, cost, naming, and warning ratchets.** Keep every `.lean` and `.wrela` file at `<= 2,500` non-test lines under locked `SyntaxAudit.lean`. Keep `0` warnings (`warningAsError = true`), `kept == 0`, `regFileVec4Count <= 9`, `SRAM <= 12,288 B`, and `deck.wasm <= 24 KiB` raw. Never name external games, films, books, or commercial game middleware.

## 3. Blocking Order and Handoff Into `docs/plans/verified-world-engine.md`

### 3.1 Monotonic Execution Order

1. **Epoch 2 (`docs/plans/strand-isa-and-verified-fp.md`, `stage-gate: 6 -> 7`):** Locks `4 B` `FluxV2`, `5` ISA-derived WGSL passes, and AOT Core WASM 2.0 + SIMD128.
2. **Epoch 3 (This Plan, `Tracks C1–C5`, `stage-gate: 7 -> 8`):** Delivers the full-language verified Dual RVSDG compiler, `FluxDomain`, `wrela-sim` v2, build-time `FieldCert`/`OpticalCert`/`SpatialCert`, `SpecDsl`, verified rollback convergence, and pure-`.wrela` `WTZ3` spell certification.
3. **World Engine (`docs/plans/verified-world-engine.md`, starting at `stage-gate == 8`):** Consumes Epoch 3 directly without building duplicate compilers or ad-hoc verifiers.

### 3.2 Clean Handoff Contract Into `docs/plans/verified-world-engine.md`

| World Engine Stage | Consumed Epoch 3 Capability |
| --- | --- |
| **Stage 8 (Physics Proofs, `PhysicsExt`, Multi-Algebra 4D Compiler)** | Builds `Point`, `AD`, `Weingarten`, `ChebAff`, `Time-Dual`, and `Width` directly as `FluxDomain` functors over Track C1's Dual RVSDG. Refreshes `wrela-sim` v2 automatically via `w sim --calibrate` after `PhysicsExt` adds Ring 1 ops. |
| **Stages 9–10 (4D Brick Store, Continuum, Spectral Transport)** | Uses Track C1's spatial brick-pruning compiler and Track C3's compositional BSDF `OpticalCert` + `ClarkeAffineJet4` Lipschitz normalization. Unlocks live rendering of the remaining `12` dynamic/volume/skeletal/swarm/ocean scenes (`SCENE 0, 2, 3, 8, 9, 10, 11, 16, 17, 18, 20, 23`). |
| **Stages 11–12 (Craft Kit, Settling, Botany)** | Runs Track C3's `FieldCert` (`polar_wave`, Clarke-Lipschitz) and `SpatialCert` (`resting_on`, `disjoint`, `navigable`) on every hero craft prop and world placement at build time. |
| **Stages 13–14 (Actors, Masonry, Landmark & MMO Prototypes)** | Uses Track C4's `SpecDsl` (`LratCgCert`, `NoSoftlockCert`), Track C5's confirmed-horizon rollback convergence, and live AOT WASM `WTZ3` spell certification upgraded to Stage 9's Port-Hamiltonian energy ledger. |

## 4. Target System Architecture

```text
┌──────────────────────────────────────────────────────────────────────────────┐
│  LAYER 4 — MMO APPLICATIONS & CERTIFIED AUTO-TUNER (Track C5)                │
│  • Confirmed-Horizon Rollback Convergence (`snap_confirmed` + `SIM_HASH`)    │
│  • Pure `.wrela` Live `WTZ3` Spell Certification (`spell_workbench.wrela`)   │
│  • Certified Auto-Tuner (`w optimize`: E-Graph x `wrela-sim` v2, 9-GPU guard)│
└───────────────────────────────┬──────────────────────────────┬───────────────┘
                                │ consumes certs & specs       │ consumes <10ms cost
┌───────────────────────────────▼──────────────┐ ┌─────────────▼───────────────┐
│  LAYER 3 — INTENT SPEC DSL & CERTIFIERS      │ │  LAYER 2 — NATIVE CPU       │
│  (Tracks C3 & C4)                            │ │  `FluxV2` ENGINE (Track C2) │
│  • `.wrela` `spec` (`law`/`witness`/`forbid`)│ │  • `FluxDomain` Concrete    │
│  • `FluxDomain` `ClarkeAffineJet4` (Lebourg  │ │    SoA `FloatArray` Eval    │
│    Lipschitz, NaN-free, in-tape `1 / L_b`)   │ │  • 16 Contiguous 16x16      │
│  • `OpticalCert` (BSDF combinators + eta^2)  │ │    Tiles + Coarse 160x90    │
│  • `SpatialCert` (`resting_on`, `navigable`) │ │  • Stack-Distance L1/L2 +   │
│  • Unified `checkLratCgCert` (LRAT + CG cuts │ │    TBDR/IMR + Occupancy     │
│    + `PdrIc3` + `NoSoftlockCert` + overflow) │ │  • ULP-Bounded CPU Oracle   │
└───────────────────────────────┬──────────────┘ └─────────────┬───────────────┘
                                │ verifies real RVSDG          │ executes real `.wreel`
┌───────────────────────────────▼──────────────────────────────▼───────────────┐
│  LAYER 1 — FULL-LANGUAGE VERIFIED RVSDG COMPILER & E-GRAPH TV (Track C1)     │
│  • Surface Desugar & Monomorphize (`<const N>`, `[T; N]`, SI units, UFCS,    │
│    named/default args, `vec2/3/4`, `u32`, `enum`) -> `FullCore` -> Dual RVSDG│
│  • 3-Link Proof: `FullCore->RVSDG`, E-Graph TV, `RVSDG->8-reg FluxV2/WASM`   │
│  • Live `.wreel` Cutover for Static/Craft Scenes (`SCENE 1,4,12-15,19,21,22`)│
└───────────────────────────────┬──────────────────────────────────────────────┘
                                │ targets locked Epoch 2 ISA (`stage-gate == 7`)
┌───────────────────────────────▼──────────────────────────────────────────────┐
│  LOCKED EPOCH 2 SUBSTRATE (`Wrela/Spec/Epoch2/`, `web/deck*.wgsl`, `deck.wasm`)│
│  • `5` fixed WGSL passes · `8 B` `BrickTapeHeader` · `4 MiB` `deck.wasm`     │
└──────────────────────────────────────────────────────────────────────────────┘
```

## 5. Staged Implementation Plan (Tracks C1–C5)

Execute Tracks `C1` through `C5` in strict monotonic order after `docs/plans/strand-isa-and-verified-fp.md` passes its Section 7.3 Exit Gate (`tools/stage-gate.json == 7`).

---

### Track C1: Full-Language Verified RVSDG Compiler, E-Graph TV & Static-Scene Cutover

**Goal:** Compile real `.wrela` world, kit, rule, and UI modules through one 3-link verified Dual RVSDG pipeline into signed `.wreel` v2 bundles without modifying Epoch 2 binary layouts.

#### Work

1. **Specify `FluxDomain` and `RvsdgCompiler` (`Wrela/Spec/Epoch3/FluxDomain.lean`, `Wrela/Spec/Epoch3/RvsdgCompiler.lean`, spec-only commit `E3a`):**
   * Define the polymorphic `FluxDomain D` typeclass and prove one generic soundness lifting theorem connecting concrete `f32` execution and abstract enclosures.
   * Define `FullCore` types (`tyI64`, `tyU32`, `tyF32`, `tyBool`, `tyVec2`, `tyVec3`, `tyVec4`, `tyArray`, `tyStruct`, `tyEnum`, `tyRegionPtr`) superseding fragmented Epoch 1/2 ASTs upon Epoch 3 ratification.
   * Define structured Dual RVSDG nodes (`RvsdgNode`: `simple`, `gamma`, `theta` with static `maxTrips : Nat`, `lambda`) with fuel-monotonic deterministic semantics `evalRvsdg`.
   * Specify `checkRvsdgRewriteCert` for Tier A exact `EGraphInv` steps and Tier C `FluxBounds`-enclosed float steps.
2. **Implement Surface Desugaring, Monomorphization, and Dual RVSDG Lowering (`Wrela/Impl/Frontend/Desugar.lean`, `Wrela/Impl/Ir/Rvsdg.lean`):**
   * Desugar const generics (`<const N: u32>`), fixed-size and mutable local arrays (`[T; N]`), SI unit literals (`cm`, `mm`), named and default arguments, UFCS method chains, and `enum` tags into `FullCore` with source-span tracking.
   * Lower `FullCore` into Dual RVSDG using deterministic struct scalarization, acyclic call inlining for `field fn`, direct AOT WASM calls for `tick_sim`/`fiber fn`, and static loop-bound extraction into `theta`.
   * Reject unbounded loops and recursive `field fn` cycles statically in `Sema`.
   * Add a `polar_wave(p.xz, r_inner, r_outer, freq)` kit primitive to `lib/kit/shapes/` so radially damped masonry relief avoids differentiating `atan2` at `r_xz == 0`.
3. **Implement Proof-Producing E-Graph Optimizer and Certified Codegen (`Wrela/Impl/Ir/EGraphOpt.lean`, `Wrela/Impl/Frontend/LowerV2.lean`):**
   * Run fuel-capped equality saturation for CSE, DCE, algebraic folding, struct projection elimination, domain-fold hoisting, 4-wide SLP batching (`MIN4_H`/`MAX4_H`/`SUM4_H`), and Ring 2 MDT macro packing (`<= 30` slots).
   * Schedule each `field fn` RVSDG to `<= 8` live `vec4` registers (`r0..r7`) using Sethi-Ullman ordering plus pure-expression rematerialization.
   * Synthesize high-precision `f32` craft constants (`<= 0.6 mm` bevels) as two-word `hi_f12 + lo_f12` `FluxV2` sums whenever single `f12` quantization exceeds tolerance.
   * Apply spatial brick-pruning (`HblTile.lean`) so every brick sub-tape fits `<= 768` `FluxV2` words within Epoch 2's locked `8 B` `BrickTapeHeader`.
   * Route `UI_COMMIT` and `PERSIST` intents through a dedicated `SIM` outbox slice `[0x07E000, 0x080000)` read by `deck.wasm` so AOT WASM obeys locked `Certifier.lean` `SIM`-only store bounds.
   * Prove all three compiler links in `Wrela/Proof/Epoch3/RvsdgCompiler.lean` (`lowerFullCoreToRvsdg_sound`, `checkRvsdgRewriteCert_sound`, `emitRvsdgToWreel_sound` including `Certifier.certifyBundle = true`) plus Tier C enclosure lemmas in `proofs/Theory/Compiler/RewriteSound.lean`.
4. **Delete Stubs and Cut Over Static Scenes (`Wrela/Impl/Cli/WrelaMain.lean`, `LowerV2.lean`, `SimPerf.lean`, `EmitJs.lean`):**
   * Delete the token-hash `lowerParsedUnitsToWorldAst` stub in `WrelaMain.lean` and all hardcoded `SCENE 21`/`22` branches in `LowerV2.lean`, `SimPerf.lean`, `EmitJs.lean`, and `WrelaMain.lean`.
   * Split `game/scenes/main.wrela` into per-scene modules so every file stays well below locked `SyntaxAudit.lean`'s `2,500`-line limit.
   * Compile and render all `9` Epoch-2-compatible static and showcase scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`) plus all `game/rules/*` and `game/ui/*` modules as real signed `.wreel` v2 bundles.

#### Done when

* `Wrela/Spec/Epoch3/{FluxDomain,RvsdgCompiler}.lean` pass `nanoda_bin` and `leanchecker-paranoid` (`< 30 s` each) and lock in `tools/spec-lock.json`.
* All three soundness theorems in `Wrela/Proof/Epoch3/RvsdgCompiler.lean` bind directly to production `Wrela/Impl/` symbols, and `proofs/Theory/Compiler/RewriteSound.lean` passes `w prove --math` (`0` `sorry`, `0` axioms).
* All `9` static/showcase scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`) and `game/rules/*` compile via `wrela build` (`<= 50 ms` incremental, `0` WGSL compiles) into certified `.wreel` bundles with zero hardcoded `21`/`22` branches.
* Negative mutants `witness_reject_rvsdg_unsound_rewrite` and `witness_reject_rvsdg_unbounded_loop` fail as expected under `w check --mutants`.

---

### Track C2: Tile-Cluster Wave-Trace 9-GPU Simulator (`wrela-sim` v2)

**Goal:** Predict real hardware frame time across all `9` GPUs in `< 10 ms` on CPU using contiguous tile-cluster ray tracing, analytical reuse-distance caching, and `100%` of `tools/machines/*.json`.

#### Work

1. **Specify `GpuSim` Contract (`Wrela/Spec/Epoch3/GpuSim.lean`, spec-only commit `E3b`):**
   * Define `TileTraceSummary` storing per-pass workgroup counts, per-lane step counts inside each `16x16` tile (for per-GPU `wave_width` regrouping), `needs_refine` coarse-skip ratios, dynamic op-class histograms, stack-distance reuse histogram `H(d)`, and static WCET step bounds.
   * Define `FullGpuProfile` binding every field in `tools/machines/*.json` plus explicit `max_workgroup_sram_kb_per_cu` added to all `9` machine JSON profiles.
   * Define `KernelStaticStats` extracted deterministically by static live-register and `var<workgroup>` SRAM analysis of `EmitFluxVm.lean`'s `5` emitted `WgslModuleAst` passes (no hand-typed VGPR files).
   * State Pure-Kernel laws: monotonicity in dynamic ops/bytes, inverse monotonicity in clock/CU/bandwidth, `predictFrameWcetMs >= predictFrameExpectedMs`, and bottleneck-regime elasticity `>= 5%` for every `FullGpuProfile` field.
2. **Build Shared Native CPU `FluxV2` Tile Micro-Tracer (`Wrela/Impl/Sim/WaveTrace.lean`):**
   * Instantiate `FluxDomain ConcreteVec4F32` over unboxed Lean `FloatArray` Structure-of-Arrays (SoA) buffers (`0` `@[extern]`, `0` boxed `Array Vec4U` hot loops).
   * Trace `M = 16` QMC-stratified contiguous `16x16` screen tiles (`4,096` fine rays = `64` full `8x8` workgroups) preceded by their exact `4x4` coarse `160x90` depth-skip sub-tiles, matching `EmitFluxVm.lean`'s real two-pass `trace_vm.wgsl` algorithm (`--full` traces all `640x360` pixels).
   * Record one hardware-independent stack-distance (reuse-distance) histogram `H(d)` of brick and slab cache-line accesses per tile.
3. **Implement Microarchitectural Execution Model (`Wrela/Impl/Sim/ArchModel.lean`):**
   * Regroup traced `8x8` workgroup lanes by each target machine's actual `profile.waveWidth` (`16`, `32`, or `64`) to compute exact SIMT lockstep `max_steps_in_wave` divergence.
   * Compute active waves per CU from `min(maxWavesPerCu, floor(regFileBytes / waveRegBytes), floor(maxWorkgroupSramBytes / wgSramBytes) * wavesPerWg)` using static WGSL liveness scaled by the GPU family's calibrated register packing factor.
   * Evaluate L1 hit rates (`workingSet = activeWavesPerCu * waveFootprint` against `l1_kb_per_cu` and `l1_ways`) and L2 hit rates (scaled by `totalTiles / sampledTiles` against `l2_mb`, `l2_ways`, `l2_bw_gbps`, and `dram_bw_gbps`) analytically from `H(d)` in `< 0.1 ms` across all `9` GPUs.
   * Apply Little's Law latency-hiding for L1, L2, and DRAM stall cycles, separate `tbdr` on-chip tile memory from `imr` cross-pass DRAM traffic, and compute both `predictFrameExpectedMs` and `predictFrameWcetMs`.
4. **Implement Basis-Tape Calibration and Retire Legacy Roofline (`Wrela/Impl/Cli/SimPerf.lean`):**
   * Add `.lake/build/bin/w sim [SCENE] [VIEW] [--full] [--calibrate]` and wire `w perf` to report live Dawn 5-pass `timestamp-query` timings alongside `wrela-sim` v2.
   * Synthesize `10` orthogonal `.wreel` basis micro-tapes (pure ALU, pure SFU, pure `tex3d`, pure DRAM stream, high-divergence silhouette, heavy MDT, empty sky, dense brick boundary, continuum `SWAR_WAVE_Q312`, lighting pass).
   * Store SHA-256-pinned real hardware captures (`m4_air` and Linux Vulkan) in `tools/machines/calibration/basis_measurements.json` and fit minimal physical VM-loop CPI, register-packing, launch, and barrier parameters into `basis_fit.json` (with architecture-family priors for unattached reference profiles).
   * Delete the empirical `12.0 * (1.0 + 0.16 * extraFolds)` formula from `SimPerf.lean` and enforce via `w layers` that `Wrela/Impl/Sim/` contains zero scene-ID conditionals.

#### Done when

* `Wrela/Proof/Epoch3/GpuSim.lean` proves all monotonicity, elasticity, and `WCET >= Expected` laws over production `Wrela/Impl/Sim/ArchModel.lean`.
* `w sim <scene> 0` runs in `< 10 ms` on CPU (`0` Chromium launches) and predicts all `9` GPUs.
* Out-of-sample drift against live Dawn 5-pass `timestamp-query` across all `9` live Epoch 3 scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`) is `<= 8%` median and `<= 12%` max on the host GPU with zero per-scene overrides.
* Negative mutants `witness_reject_sim_unused_arch_field`, `witness_reject_sim_non_monotonic`, `witness_reject_sim_wcet_below_expected`, and `witness_reject_sim_scene_id_cheat` fail as expected under `w check --mutants`.

---

### Track C3: Build-Time Zero-Visual-Artifact Certifier & ULP-Bounded CPU Reference Oracle

**Goal:** Prove nonsmooth SDF raymarching safety, finite radiance, BSDF energy conservation, and world spatial invariants at build time on CPU, and provide an offline ULP-bounded CPU visual reference oracle.

#### Work

1. **Specify `VisualCert` and `SpatialCert` (`Wrela/Spec/Epoch3/VisualCert.lean`, spec-only commit `E3c`):**
   * Define `ClarkeAffineJet4` (`val : ScaledInterval`, `lipSpace : Nat`, `lipTime : Nat`, `finite : Bool`) as an instance of `FluxDomain` with fused nonsmooth Clarke-Lipschitz combinators:
     * `norm3(v) = sqrt(dot3(v, v))` preserves `lipSpace = lip(v)` with zero `1 / sqrt(0)` blowup at `v = 0`.
     * `abs(a)` preserves `lipSpace = lip(a)`.
     * `min(a, b)`, `max(a, b)`, and `sminMax4(a, b, k)` take `lipSpace = max(lip(a), lip(b))` with zero `sqrt(3)` Cartesian wrapping inflation.
     * `polar_wave` carries an analytical bounded Clarke-Lipschitz transfer rule across `r_xz = 0`.
     * Discontinuous ops (`floor4`, `fract4`, straddling `select4`) yield `lipSpace = unbounded` unless proven constant-branch on the brick.
   * Specify per-op WGSL §14.6 outward-rounded `f32` semantics for all Tier C `FluxV2` ops so CPU-to-WGSL ULP bounds are formally provable.
   * Define a closed compositional BSDF combinator algebra (`Lambert`, `GGX`, `OrenNayar`, `SGGX`, `FresnelLayer(coat, base)`, `ConvexMix(w, a, b)`, dielectric/conductor interfaces) over valid parameter hyperbox `S_valid` (`albedo in [0, 1]^3`, `roughness in [0.045, 1]`, `metallic in [0, 1]`, `ior in [1.0, 3.0]`).
   * Define witness-driven spatial predicates:
     * `restingOn A B tolMicro contactPt` requiring universal non-interpenetration over `BBox(A) inter BBox(B)` (fail-closed octree depth cap) plus existential upward-supported contact at `contactPt` (`|d_A| <= tol`, `|d_B| <= tol`, `n_B · y_hat >= cos(35 deg)`).
     * `disjoint A B clearanceMicro` over fail-closed octree subdivision.
     * `navigable world start goal capsuleRadiusMicro waypoints` verifying a 1D piecewise-linear corridor `[p_0, ..., p_k]` by Lipschitz sphere-covering (`d_world(q_j) >= r_caps + L_b * ds_j`).
     * `nyquistWidth field camBox minPixels` as an opt-in `spec field` predicate (respecting deliberate sub-pixel anti-aliasing stress scenes such as `SCENE 19`).
2. **Prove Leaf Mathlib Soundness Lemmas (`proofs/Theory/Visual/`):**
   * Prove `FieldAdSound.lean`: `ClarkeAffineJet4` encloses Clarke's generalized gradient and Lebourg's Mean Value Theorem guarantees sphere-tracing step `d(p) / L_b` never crosses the zero isosurface (`0` holes, `0` slicing).
   * Prove `BrdfSound.lean`: every expression in the BSDF combinator algebra satisfies non-negativity, `eta^2`-scaled Helmholtz reciprocity, and directional-hemispherical energy conservation (`rho_hd + tau_hd <= 1`) over `S_valid`.
   * Prove `SpatialOctreeSound.lean`: fail-closed octree pruning and 1D Lipschitz segment covering soundly imply non-interpenetration, clearance, and collision-free capsule corridors.
3. **Implement Build-Time Certifiers and Normalize Lighting (`Wrela/Impl/Verify/{FieldCert,OpticalCert,SpatialCert}.lean`, `EmitFluxVm.lean`):**
   * Run `FieldCert` on every compiled `field fn` RVSDG during `wrela build`.
   * Fold `MUL4 r0, floor_f12(1 / L_b)` (outward-rounded downward) as the final instruction of any brick `FluxV2` sub-tape where `1 < L_b < unbounded`.
   * Abort the build with the exact failing `(x, y, z, t)` box and AST node if `L_b` is unbounded or any evaluation path can emit `NaN` or `Inf`.
   * Enforce totalized `safe_normalize(g, eps)` (`g * inverseSqrt(max(dot(g, g), eps^2))`) in RVSDG lowering so `C^0` creases never divide by zero.
   * Replace unnormalized Blinn-Phong in `EmitFluxVm.lean` (`lighting_vm.wgsl`) with the proved energy-conserving BSDF kernel from `BrdfSound.lean`, and certify every `lib/kit/` material field by `ClarkeAffineJet4` range enclosure into `S_valid`.
   * Run coarse A* pathfinding and projected contact search at build time to synthesize `waypoints` and `contactPt` witnesses checked by `SpatialCert` (`< 0.5 ms` per scene).
4. **Wire ULP-Bounded CPU Reference Oracle (`Wrela/Impl/Sim/CpuRefImage.lean`, `w check --cpu`):**
   * Run Track C2's exact 5-pass `ConcreteVec4F32` pipeline (including `r16float` trilinear `tex3dSampleLvl` and `present` tone-mapping) offline on CPU for `w check --cpu`, `w shot --cpu-oracle`, and `w probe --cpu-oracle`.
   * Enforce a two-part ULP-aware parity check against live Dawn WebGPU inside `w gate`: smooth-interior `PSNR >= 44 dB` (pixels whose `3x3` `ClarkeAffineJet4` footprint crosses no depth or branch discontinuity) and full-frame `1 px`-neighborhood envelope `PSNR >= 42 dB` (`< 1.5%` boundary pixels).
   * Enforce via `w layers` that `Wrela/Impl/Deck/` and `Wrela/Impl/JsEmit/` never import `CpuRefImage`.

#### Done when

* `proofs/Theory/Visual/{FieldAdSound,BrdfSound,SpatialOctreeSound}.lean` pass `w prove --math` with `0` `sorry` and `0` custom axioms.
* All `9` live Epoch 3 scenes and all `lib/kit/shapes/*` + `game/world/*` SDF modules pass `FieldCert`, `OpticalCert`, and `SpatialCert` at build time on CPU (including positive control `norm3(p)` containing `p = 0`).
* `w check --cpu` completes build, visual/spatial certification, `wrela-sim` v2 perf check, and CPU-oracle `probe` with `0` Chromium launches, while `w gate` confirms two-part CPU-oracle vs Dawn parity (`>= 44 dB` interior / `>= 42 dB` envelope).
* Negative mutants `witness_reject_field_lipschitz_overstep`, `witness_reject_field_nan_radiance`, `witness_reject_brdf_energy_gain`, `witness_reject_spatial_interpenetration`, `witness_reject_spatial_floating_gap`, `witness_reject_spatial_blocked_corridor`, and `witness_reject_cpu_ref_web_leak` fail as expected under `w check --mutants`.

---

### Track C4: First-Class Wrela Intent Spec DSL & Unified `LratCgCert` Verifier

**Goal:** Express pure game logic, rule, geometry, grammar, and budget intent natively in `.wrela` `spec` blocks verified by one Pure-Kernel `LratCgCert` checker, retiring ad-hoc unit `@test` boilerplate and `GameVerify.lean` string-scraping.

#### Work

1. **Specify `SpecDsl` and Unified `LratCgCert` (`Wrela/Spec/Epoch3/SpecDsl.lean`, spec-only commit `E3d`):**
   * Add native `.wrela` `spec` declarations to the verified parser and `FullCore` AST:
     * `spec law <name> { forall <typed_vars> requires <P> => <Q> }` (algebraic, relational, conservation, non-interference).
     * `spec machine <name> over <fn>(state: <Struct>) { always <P>; eventually[<= N] (<A> => <B>); no_softlock(<target>, bound: K); witness <wname> within N { <goal> }; forbid <fname> within N { <bad> }; }` (scoped to extracted finite-control or bounded-integer state structs).
     * `spec field <name> over <field_fn> { lipschitz <= L; finite_radiance; resting_on(...); disjoint(...); navigable(...); [nyquist_width(...)]; }`.
     * `spec grammar <name> over <grammar> { unambiguous; bijective_cipher; }`.
     * `spec budget <name> { wcet <= K; m4_air <= <ms>; rdna2 <= <ms>; }`.
   * Define one unified Pure-Kernel proof checker `checkLratCgCert` extending `CoreSemantics.checkPropCert` (LRAT) with an inductive `LiaCutCert` theory-lemma rule:
     * `farkasLeaf (mults : List Nat)` for rational/real unsatisfiability,
     * `cgCut (mults : List Nat) (divPos : Nat)` for integer Chvatal-Gomory rounding cuts, and
     * `splitBranch (expr : LinExpr) (c : Int) (leCert geCert : LiaCutCert)` for integer branch-and-bound splits.
   * Define three compact temporal certificates checked by `checkLratCgCert` and `evalRvsdg`:
     * `WitnessTraceCert`: explicit input list verified by direct `evalRvsdg` execution.
     * `Ic3InvariantCert`: inductive invariant `I` discharging `Init => I`, `I /\ Step => I'`, and `I => Safety` via `checkLratCgCert`.
     * `NoSoftlockCert`: inductive reachable-set enclosure `I` plus piecewise-linear Skolem policy `pi(s)` and ranking function `V(s) : Int` certified by `checkLratCgCert` (`I(s) /\ not target(s) => 0 < V(s) <= K /\ Step(s, pi(s), s') /\ V(s') < V(s)`).
2. **Implement Proof-Producing Solvers and Overflow-Safe VC Generation (`Wrela/Impl/Solver/{SimplexLra,PdrIc3}.lean`, `Wrela/Impl/Frontend/SpecLower.lean`):**
   * Inject mandatory non-overflow VCs (`-2^(w-1) <= x op y < 2^(w-1)`) or explicit wrap-quotient witnesses (`q in {-1, 0, 1}`) before linearizing `.wrela` `i32`/`u32`/`i64` arithmetic to mathematical `Int`.
   * Implement deterministic fuel-capped rational Simplex plus Chvatal-Gomory / branch-and-bound cut generation (`SimplexLra.lean`) emitting `LiaCutCert` clauses.
   * Implement finite/bounded-state bit-blasted `PdrIc3` plus `k`-induction and bounded unrolling (`PdrIc3.lean`) emitting `WitnessTraceCert`, `Ic3InvariantCert`, and `NoSoftlockCert`.
   * Emit minimal structured counterexamples (exact failing tick trace, `(x, y, z, t)` box, or variable assignment) on every failed `spec`.
   * Implement the external Lean proof interface (`wrela prove --export-lean`): hash both the canonicalized `FullCore`/`Rvsdg` function body and the normalized VC AST into `vcSha256`, and accept external proofs in standalone `wrela prove` strictly when `(vcSha256, theoremName, proofFileSha256)` is ratified in `tools/proof-lock.json` by `w prove --math` and `wrela-audit`.
3. **Implement Anti-Vacuity Spec-Tightness Auditor (`Wrela/Impl/Frontend/SpecAudit.lean`, `w prove --spec-audit`):**
   * Reject any `spec law` whose `requires` clause fails a constructive satisfiability witness.
   * Require every `spec machine` block to supply passing `witness` traces covering `100%` of reachable transition branches.
   * Synthesize up to `K` extremal boundary traces permitted by each `spec` block (`--show-boundaries`) for intent review.
   * Enforce positive verification floors in `w layers` (`evaluatedSpecs >= moduleCount`, `evaluatedWitnesses >= specMachineCount`) so retiring `@test` suites never produces a vacuous `0 >= 0` pass.
4. **Migrate Game Rules, Diagnostics, and Delete String-Scraping (`Wrela/Impl/Frontend/GameVerify.lean`):**
   * Express all `6` Stage 5 game invariants (`parry_duel.wrela`, `spell_workbench.wrela`, `spell_grammar.wrela`, `spell_lexicon.wrela`, `shell.wrela`) plus diagnostic `SCENE 5` (range check) and `SCENE 6` (hole audit) as native `.wrela` `spec` blocks.
   * Delete `extractConstNat?`, `extractShellUiNodes`, and all hardcoded fallbacks (`canonicalCcgLex`, `canonicalCounterGraph`, `canonicalUiGraph`) from `GameVerify.lean`.
   * Retire redundant pure-logic `@test` suites replaced by `spec` + `witness` blocks while keeping all cross-boundary runtime and hardware gates (`deck.wasm`, V8, Dawn, CDP, `modal16.wasm`).

#### Done when

* `Wrela/Proof/Epoch3/SpecDsl.lean` proves Pure-Kernel soundness of `checkLratCgCert`, `WitnessTraceCert`, `Ic3InvariantCert`, and `NoSoftlockCert` over production `Wrela/Impl/Solver/*` symbols.
* `GameVerify.lean` contains `0` string-scraping helpers and `0` hardcoded fallback tables, and all `game/rules/*` + `game/ui/*` specs pass `wrela prove` and `w prove --spec-audit`.
* Negative mutants `witness_reject_spec_vacuous_precond`, `witness_reject_spec_uncovered_transition`, `witness_reject_spec_violated_forbid`, `witness_reject_spec_bad_lia_cut`, `witness_reject_spec_bad_ic3_or_rank`, and `witness_reject_spec_stale_bound_proof` fail as expected under `w check --mutants`.

---

### Track C5: Verified MMO Rollback Netcode, Pure-`.wrela` Proof-Carrying Spells & Certified Auto-Tuner

**Goal:** Turn Tracks C1–C4 into bit-exact MMO rollback synchronization, zero-compile client-safe player spells, and automated multi-GPU scene optimization.

#### Work

1. **Specify and Prove Confirmed-Horizon Rollback Convergence (`Wrela/Spec/Epoch3/Netcode.lean`, spec-only commit `E3e`, + `proofs/Theory/Netcode/RollbackConverge.lean`):**
   * Use Epoch 2's single locked `256 KiB` `snap` region (`[0x0C0000, 0x100000)`) as the confirmed horizon checkpoint `snap_confirmed` at highest all-peers-confirmed tick `T_conf`, keeping `SimRollback`'s `undo_ring` strictly for intra-tick speculation (preventing unbounded LIFO stack growth).
   * Store a circular input log (`<= 64` ticks x `N` peers, `< 16 KiB` in `SCRATCH`) with canonical peer ordering `0 .. N - 1`, non-equivocating authenticated `(peerId, tick)` inputs, and deterministic freeze or timeout-default input when `T_head - T_conf == D_max` (`D_max = 16`).
   * Restrict authoritative `tick_sim` AOT WASM to Tier A integer/bitwise and canonical-NaN-enforced operations so Core WASM 2.0 §4.3.3 NaN payloads never diverge across CPUs.
   * Prove **Rollback Convergence:** given bit-identical initial `SIM` memory `mem_A(0) = mem_B(0)`, non-equivocating input logs, and delivery of all confirmed inputs through tick `T`, every peer computes bit-identical `SIM` memory `peerSimState A T = peerSimState B T` and bit-identical `SIM_HASH` regardless of packet arrival order.
2. **Compile Live Pure-`.wrela` Proof-Carrying `WTZ3` Spells (`game/rules/spell_workbench.wrela`):**
   * Author the live spell parser, `CYK` grammar unambiguity check, `energy_q16` conservation check (upgraded to Port-Hamiltonian ledgers in World Engine Stage 9), `BFS` counter-spell reachability check, and `<= 260`-op `WTZ3` `FluxV2` emitter in Pure `.wrela` inside `game/rules/spell_workbench.wrela`.
   * Compile `spell_workbench.wrela` once at build time via Track C1 into the signed game `.wreel` AOT WASM section and prove its safety invariants via Track C4 `spec` blocks (`0` Lean runtime in browser, `0` private signing keys on untrusted clients).
   * At cast time (`< 0.5 ms` in V8 AOT WASM), emit a capability-sandboxed `WTZ3` sub-tape verified by locked `DeckWasm.validWtz3SpellTape` on every peer during rollback simulation (`0` runtime shader or WASM compiles).
3. **Implement Certified Closed-Loop Auto-Tuner (`Wrela/Impl/Opt/AutoTune.lean`, `.lake/build/bin/w optimize`):**
   * Search over Track C1's E-Graph rewrite space, 4-wide SLP primitive groupings, Ring 2 MDT macro packings (`<= 30` slots), and brick split depths.
   * Score each candidate in `< 10 ms` using Track C2's `wrela-sim` v2 multi-GPU cost vector, optimizing the Pareto frontier on `(m4_air_ms, amd_rdna2_handheld_ms)` subject to a hard `<= 5%` max-regression guard across all `9/9` profiles in `tools/machines/*.json`.
   * Require every accepted candidate to pass `checkRvsdgRewriteCert` (Track C1) and `FieldCert` (Track C3) before writing the optimized `.wreel` schedule.

#### Done when

* `Wrela/Proof/Epoch3/Netcode.lean` and `proofs/Theory/Netcode/RollbackConverge.lean` prove bit-exact `SIM` memory and `SIM_HASH` rollback convergence with `0` `sorry` and `0` custom axioms.
* Live `spell_workbench.wrela` executes in AOT WASM in `< 0.5 ms` per cast, rejects ambiguous, over-budget, non-conserving, or uncounterable spells, and runs valid `WTZ3` sub-tapes identically on CPU and GPU with `0` client signing keys and `0` runtime compiles.
* `w optimize` improves both predicted and live Dawn frame time on `>= 3` scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`) with `<= 5%` regression on all `9` GPUs while passing `checkRvsdgRewriteCert`, `FieldCert`, and two-part Dawn parity.
* Negative mutants `witness_reject_netcode_rollback_desync`, `witness_reject_spell_policy_violation`, and `witness_reject_autotune_unverified_rewrite` fail as expected under `w check --mutants`.

## 6. Budgets, Mandatory Negative Mutants & Blocking Exit Gate

### 6.1 Target Numbers (Same-Machine Roofline)

| Metric | Epoch 2 Baseline (`stage-gate == 7`) | Epoch 3 Target (`stage-gate == 8`) |
| --- | --- | --- |
| Verified `.wrela` lowering coverage | Straight-line `tick_sim`, `<= 8`-stmt `field fn`, `SCENE 21/22` | **Full `.wrela` (`<const N>`, `[T; N]`, `struct`, `vec2/3/4`, `if`, bounded loops, calls, `fiber fn`), `3`-link proof, `9/9` static scenes + `SCENE 5/6` specs** |
| Incremental `wrela build` + `FieldCert` | `< 30 ms` (`SCENE 21/22`, no `FieldCert`) | **`<= 50 ms` incremental (`0` WGSL compiles, Clarke-Lipschitz `FieldCert` + `checkRvsdgRewriteCert`)** |
| `wrela-sim` v2 speed and accuracy | Empirical roofline (`S21/S22` only) | **`< 10 ms` CPU SoA tile-cluster trace (`16` `16x16` tiles), `<= 8%` median / `<= 12%` max drift across `9` live scenes, `0` per-scene overrides** |
| CPU-only daily devloop (`w check --cpu`) | Requires Chromium for visual/perf checks | **`0` Chromium launches; Clarke-Lipschitz/NaN/BSDF/spatial proofs + `< 10 ms` `wrela-sim` + CPU oracle (`>= 44 dB` interior / `>= 42 dB` envelope vs Dawn in `w gate`)** |
| Pure-logic verification | `GameVerify.lean` string-scraping + diff-logic `VcGen` | **`0` string-scraping, `0` hardcoded fallbacks, `100%` native `.wrela` `spec` blocks, unified Pure-Kernel `checkLratCgCert`** |
| Live player `WTZ3` spell certification | Static fixture check | **`< 0.5 ms` in Pure `.wrela` AOT WASM (`<= 260` ops, unambiguous, energy-conserved, counterable, `0` client signing keys, `0` runtime compiles)** |
| Runtime draw paths and WebGPU limits | `1` path (`5` fixed WGSL passes, `8 B` brick hdr, `deck.wasm <= 24 KiB`) | **Unchanged: strictly `1` Core WebGPU 1.0 draw path, `0` CPU fallback renderer, `kept == 0`, `SRAM <= 12,288 B`, `8 B` `BrickTapeHeader`, `deck.wasm <= 24 KiB`** |

### 6.2 Mandatory Negative Mutants (`witness_reject_*` in `tools/spec-lock.json`)

Every track must prove its verifier rejects these `22` concrete exploits in `w check --mutants` alongside positive controls:

1. `witness_reject_rvsdg_unsound_rewrite`: rejecting non-associative Tier C float reassociation, forged enclosure certificates, Tier A `sub` commutation, or dropped lowering statements.
2. `witness_reject_rvsdg_unbounded_loop`: rejecting any `while` or `for` loop without a statically proved `Theta` trip bound.
3. `witness_reject_sim_unused_arch_field`: failing if any `FullGpuProfile` field perturbed `2x` under its physical bottleneck regime changes predicted time by `< 5%`.
4. `witness_reject_sim_non_monotonic`: rejecting any model update where adding ALU or SFU ops reduces predicted pass time.
5. `witness_reject_sim_wcet_below_expected`: rejecting any prediction where `ms_wcet < ms_expected`.
6. `witness_reject_sim_scene_id_cheat`: `w layers` rejecting any scene-ID conditional inside `Wrela/Impl/Sim/`.
7. `witness_reject_field_lipschitz_overstep`: rejecting `||d_C f|| = 2.5` without `floor_f12(1 / L_b)` tape scaling and rejecting discontinuous `fract`/`floor` (`L = unbounded`), paired with positive control `norm3(p)` containing `p = 0`.
8. `witness_reject_field_nan_radiance`: rejecting an unguarded `0 / 0` normal or `sqrt(neg)` radiance path in `FieldCert`.
9. `witness_reject_brdf_energy_gain`: rejecting an uncertified additive BSDF lobe or material violating `rho_hd + tau_hd <= 1` or `eta^2`-reciprocity.
10. `witness_reject_spatial_interpenetration`: rejecting two props overlapping by `5 mm` under `resting_on(A, B, 1mm)`.
11. `witness_reject_spatial_floating_gap`: rejecting a prop floating `10 mm` above its support under `resting_on(A, B, 1mm)`.
12. `witness_reject_spatial_blocked_corridor`: rejecting a wall-blocked waypoint corridor under `navigable`.
13. `witness_reject_cpu_ref_web_leak`: `w layers` rejecting any import of `CpuRefImage` inside `Wrela/Impl/Deck/` or `Wrela/Impl/JsEmit/`.
14. `witness_reject_spec_vacuous_precond`: rejecting any `spec law` with an unsatisfiable `requires` clause.
15. `witness_reject_spec_uncovered_transition`: rejecting any `spec machine` whose `witness` traces omit a reachable transition branch.
16. `witness_reject_spec_violated_forbid`: rejecting any `spec machine` where a `forbid` state is reachable.
17. `witness_reject_spec_bad_lia_cut`: `checkLratCgCert` rejecting a negative Farkas multiplier, invalid Chvatal-Gomory rounding cut on `2x <= 1 /\ -2x <= -1`, or missing integer-overflow VC.
18. `witness_reject_spec_bad_ic3_or_rank`: rejecting invalid `Ic3InvariantCert` obligations (`Init`, `Step`, `Safety`), a forged `WitnessTraceCert`, or a non-decreasing `NoSoftlockCert` ranking function.
19. `witness_reject_spec_stale_bound_proof`: `wrela prove` rejecting an external Lean proof whose `vcSha256` or `tools/proof-lock.json` entry is missing or stale after implementation edits.
20. `witness_reject_netcode_rollback_desync`: rejecting duplicate or reordered packet double-apply, speculative depth exceeding `D_max` without `snap_confirmed`, or uncanonicalized NaN `SIM` writes.
21. `witness_reject_spell_policy_violation`: rejecting a player `WTZ3` spell exceeding `260` ops, violating `energy_q16` conservation, parsing ambiguously, or lacking a counter-spell path.
22. `witness_reject_autotune_unverified_rewrite`: rejecting any `w optimize` candidate that fails `checkRvsdgRewriteCert`, `FieldCert`, or the `<= 5%` 9-GPU non-regression guard.

### 6.3 Blocking Exit Gate (Required Before Starting `docs/plans/verified-world-engine.md`)

Do not advance `tools/stage-gate.json` from `7` to `8` or start `docs/plans/verified-world-engine.md` until all seven conditions pass on the same machine:

1. All `6` Epoch 3 specs (`Wrela/Spec/Epoch3/{FluxDomain,RvsdgCompiler,GpuSim,VisualCert,SpecDsl,Netcode}.lean`) pass `nanoda_bin` and `leanchecker-paranoid` (`< 30 s` each, `0` wildcards) and lock in `tools/spec-lock.json`.
2. All new leaf Mathlib modules (`proofs/Theory/{Compiler,Visual,Netcode}/`) pass `w prove --math` with `0` `sorry` and `0` custom axioms.
3. All `22` Section 6.2 negative mutants fail as expected under `w check --mutants` alongside positive controls.
4. All `9` Epoch-2-compatible scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`) compile via `wrela build`, pass `FieldCert`, `OpticalCert`, and `SpatialCert`, achieve `<= 8%` median / `<= 12%` max `wrela-sim` v2 drift against live Dawn timestamps, and pass two-part CPU-oracle vs Dawn parity (`>= 44 dB` interior / `>= 42 dB` envelope).
5. `GameVerify.lean` has `0` string-scraping helpers and `0` hardcoded fallback tables, all `game/rules/*` + `game/ui/*` + `SCENE 5/6` specs pass `wrela prove` and `w prove --spec-audit`, and `spell_workbench.wrela` certifies live `WTZ3` spells in `< 0.5 ms` in AOT WASM.
6. `w optimize` improves live Dawn frame time on `>= 3` scenes with `<= 5%` max regression across all `9` GPU profiles while preserving certified equivalence.
7. `tools/stage-gate.json` advances monotonically from `7` to `8`, and uncached `.lake/build/bin/w gate` passes with `0` errors and `0` warnings.

## 7. Research References (Add to `docs/citations.md` Upon Implementation)

| Area | Primary Reference | How Wrela Uses It |
| --- | --- | --- |
| Regionalized Value State Dependence Graphs | N. Reissmann, J. C. Meyer, H. Bahmann, M. Sjalander, *ACM TACO* 17 (2020) | Single structured Dual RVSDG IR (`Simple`/`Gamma`/`Theta`/`Lambda`) with zero raw CFG jumps. |
| Proof-Producing Equality Saturation | M. Willsey, C. Nandi, Y. R. Wang, O. Flatt, Z. Tatlock, P. Panchekha, *POPL* (2021) | Deterministic E-Graph optimization emitting linear Pure-Kernel-checked `RvsdgRewriteCert` traces. |
| GPU Microarchitectural Performance Modeling | S. Hong, H. Kim, *ISCA* (2009); M. Khairy et al., *ISCA* (2020) | Little's Law memory-level parallelism, occupancy, SIMT warp divergence, and TBDR/IMR cache modeling in `wrela-sim` v2. |
| Stack-Distance Cache Analysis | R. L. Mattson, J. Gecsei, D. R. Slutz, I. L. Traiger, *IBM Systems Journal* 9 (1970) | Hardware-independent cache-line reuse-distance histogram `H(d)` driving analytical 9-GPU L1/L2 hit prediction. |
| Nonsmooth Analysis & Clarke Generalized Gradients | F. H. Clarke, *Optimization and Nonsmooth Analysis* (1983); G. Lebourg, *CRAS* 281 (1975) | `ClarkeAffineJet4` Lipschitz semi-norm certification and Lebourg Mean Value Theorem proving sphere-tracing safety across `C^0` creases. |
| Proof-Producing Linear & Integer Arithmetic | B. Dutertre, L. de Moura, *CAV* (2006); V. Chvatal, *Discrete Math.* 4 (1973) | Pure-Lean rational Simplex plus Chvatal-Gomory / split proof DAG unified inside `checkLratCgCert`. |
| Property-Directed Reachability (IC3/PDR) | A. R. Bradley, *VMCAI* (2011) | Inductive invariant synthesis for bounded `spec machine` safety and reachable-set enclosures for `NoSoftlockCert`. |
| Optimistic Rollback State Synchronization | D. R. Jefferson, "Virtual Time," *ACM TOPLAS* 7(3) (1985); L. Lamport, *CACM* 21(7) (1978) | Verified N-peer optimistic input-log replay over confirmed `256 KiB` `snap_confirmed` checkpoints and bit-exact `SIM_HASH` desync detection. |
