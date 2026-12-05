# Plan: next-generation compiler, Structured SSA IR, optimizing Tape backend, and mathematical derivations

Status: proposed master plan on `main`, aligned with commit `1c80681` (WebGPU-native single-backend baseline). This plan upgrades the Wrela compiler across every layer (`syntax`, `sema`, `lower`, `ir`, `derive`, `opt`, `shader/wgsl`, `wasm`, `sim`, and `driver`) while preserving the single WGSL/WebGPU 1.0 core path and `O(1)` pipeline architecture.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

This plan states what to build, how to measure each step, and when each phase is complete. Commit messages hold before and after measurements from the same machine (`AGENTS.md`).

## 1. Purpose

Agents write the entire toolchain, engine, and game (`AGENTS.md`). The game is only as fast, compact, and reliable as the compiler and proof checks that agents have.

The WebGPU-native architecture (`1c80681`) creates a rare compiler opportunity:

1. **One language across every processor.** The compiler sees CPU code (WASM), GPU code (WGSL), build-time cooks (`consts`), static field geometry (`Kind`), and the full frame pass schedule (`schedule.rs`) in one program.
2. **One GPU target and one universal bytecode VM.** Every GPU shader emits standard W3C WGSL for WebGPU 1.0 core. Every static world `Kind` executes as bytecode on `std::stage::Tape` with `O(1)` GPU pipelines.
3. **Mathematical derivations as compiler passes.** The compiler already derives gradients, first-order filters, target-sound intervals, affine forms, Clarke-Lipschitz bounds, precision walks, and tapes directly from IR.
4. **A calibrated simulator inside the toolchain.** `wrela-sim` predicts frame times across nine GPUs and five browser profiles (`GPU x OS x Browser`).

Today, the mid-level IR (`toolchain/ir`) limits how far these assets compose. Control-flow merges route through mutable `LocalId` loads and stores. Optimization passes cannot cross branches or loops cleanly. `std::stage::Tape` runs unoptimized 128-bit scalar bytecode expanded on the CPU at startup. `wrela-sim` grades builds only after compilation finishes.

This plan removes every one of those ceilings in twelve ordered phases:

- **Immediate wins (Phase 0):** Re-enable `f16` on WGSL, merge WGSL modules at IR level, emit translator-friendly WGSL, unlock checked integer WASM SIMD, and lower `const` parameters to WGSL `override` constants.
- **IR core upgrade (Phase 1):** Replace mutable control-flow merges with Structured SSA (RVSDG-style regions) and attach a unified Value-Fact Lattice (`Rate`, `Domain`, `Shape`, `Tolerance`).
- **Equality saturation (Phase 2):** Add a bounded E-Graph rewriter with two cost models: execution speed (`StaticCost`) and mathematical enclosure tightness.
- **Optimizing Tape compiler (Phase 3):** Turn `std::stage::Tape` into a build-time optimizing compiler backend with a compact 64-bit vector/superinstruction ISA, minimum-register scheduling, tiered register-file entry points, predicated skips, and zero-shader-compile per-cell spatial pruning.
- **Symbolic geometry and calculus (Phase 4):** Add 2nd-order Taylor Models with analytical Quadric Nodes, compile-time reverse-mode AD, 1D directional ray jets, inductive Convexity and exact-Eikonal (`L = 1`) proofs, 2nd-order discontinuity filtering, and symbolic ray-space lifting.
- **Multi-rate compiler (Phase 5):** Generalize `hoist.rs` and `uniformity.rs` across seven execution rates, including Lipschitz-driven automatic 2x2 quad variable-rate sub-expression shading.
- **Provably sound mixed precision (Phase 6):** Combine backward error-budget propagation with forward intervals to lower loops, branches, and inter-pass textures safely to `f16` and packed formats.
- **Simulator-closed-loop GPU optimizer (Phase 7):** Drive register-pressure rematerialization, compute-to-compute pass fusion (with automatic workgroup halo tiling), and automatic WebGPU binding slabbing directly from `wrela-sim`.
- **Cross-boundary layout synthesis (Phase 8):** Transform internal CPU-to-GPU buffers automatically between AoS, SoA, AoSoA, and range-driven bitpacked words.
- **CPU SIMD and WASM zero-copy backend (Phase 9):** Add compiler-derived 4-wide SPMD vectorization (`std::derive::simd4`), WASM multi-value SROA, escape-driven arena promotion, and build-time pre-baked Kind artifacts.
- **Deterministic MMO language and verification (Phase 10 & Phase 11):** Add compiler-derived network delta codecs, minimal rollback diffs, full polymorphic physical unit inference, translation validation, differential fuzzing, and Lean 4 rewrite-schema export.

## 2. Targets

All targets hold on desktop Chrome, Safari, and Firefox, on the headless native WebGPU test host (`tools/w check`), and on strict core mode (`--webgpu-core-only`). Baseline numbers come from commit `1c80681` and `b723279` (`SCENE 21` at `640x360` and `2560x1664` `SCALE=2`).

### Frame and Tape VM performance

| Subject | Baseline (`1c80681`) | Target |
| --- | --- | --- |
| `SCENE 21` (`640x360`, `wrela-sim` `m4_air`) | 4.5 ms (220 fps) | 2.0 ms or less (500+ fps) |
| `SCENE 21` (`640x360`, `wrela-sim` `handheld`) | 17.0 ms (59 fps) | 7.5 ms or less (133+ fps) |
| `SCENE 21` (`2560x1664` `SCALE=2`, base M4 Air browser WebGPU) | <= 20.0 ms target | 12.0 ms or less (80+ fps) |
| `SCENE 16` duel (`2560x1664` `SCALE=2`, desktop RTX 4060 / M4 Pro) | <= 16.6 ms target | 8.0 ms or less (120+ fps) |
| Tape bytecode size and fetch bandwidth per Kind | 16 B/op scalar (`vec4u`) | 4x to 8x reduction (8 B/op `vec2u` + superinstructions + per-cell pruning) |
| Tape peak private register pressure (`finish_fs`) | 128 regs (512 B cliff) | 32 to 64 regs for 90% or more of Kinds (tiered `tape_32`/`64`/`128`) |
| CPU command decode and WebGPU IPC pass count (`SCENE 21`) | ~90 passes (~1.5 ms) | 50 passes or fewer (<= 0.8 ms) via compute pass fusion |

### Shader compilation, VRAM, and WASM memory

| Subject | Baseline (`1c80681`) | Target |
| --- | --- | --- |
| Total WGSL shader modules per build | 6 modules | 6 modules or fewer (IR-deduplicated) |
| Total pipelines in `SCENE 21` / `SCENE 20` (64 kinds) | 114 / 110 (`O(1)`) | 45 or fewer (`O(1)` in Kind count, via `override` constants and fusion) |
| Compressed web download (WASM + WGSL + UI, Brotli) | <= 6.0 MiB target | 3.5 MiB or less |
| Cold browser pipeline compile to first frame (desktop Chrome) | <= 2.0 s target | 1.0 s or less |
| Brick atlas VRAM on smooth architectural/body scenes | 100% 8x8x8 bricks | 35% to 55% fewer bricks via Quadric Nodes (2nd-order Taylor Models) |
| CPU survey tree build time (`SCENE 1`, 740,000 boxes) | 8.8 s scalar | 0 ms at runtime (pre-baked) and 2.5 s or less live via `simd4` |
| Steady-state WASM linear memory | 198.6 MiB measured (128 MiB budget) | 64 MiB or less |

### Compiler devloop and soundness

| Subject | Baseline (`1c80681`) | Target |
| --- | --- | --- |
| Warm `tools/w check` latency | 144 to 184 ms | 200 ms or less (zero regression) |
| Warm `wrela daemon` + `wrela-host --serve` RSS | <= 750 MiB | 750 MiB or less (zero regression) |
| Full pipeline-miss daemon peak RAM (HWM) | <= 1.0 GiB target | 850 MiB or less |
| Visual judges (`samples`, `still`, `bodies`, `far`, `light`, `upscale`, `audit`) | All pass, 0 holes, 0 NaNs | All pass, 0 holes, 0 NaNs, zero precision regressions |
| Compiler pass soundness (`wrela verify-opt`) | Manual unit tests | 100% of IR passes differential-tested and translation-validated |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Structured SSA | An IR representation where `If` and `Loop` take and yield SSA values directly instead of merging through mutable locals. |
| Value Fact | A sound static property attached to an SSA `ValueId`: execution rate, numeric domain, known bits, algebraic shape, or precision tolerance. |
| Rate | The frequency at which a value changes: `Const`, `Build`, `Kind`, `Command`, `Workgroup`, `Subgroup`, `Quad`, `RayInvariant`, or `Invocation`. |
| E-Graph | An equivalence graph that stores many algebraically equivalent forms of a pure expression and extracts the lowest-cost form. |
| Tape | A compact GPU bytecode program for a `Kind`, derived from Wrela IR and executed by universal `O(1)` WGSL interpreters. |
| Superinstruction | One fused Tape opcode that executes a frequent multi-operation subgraph (`FADE5`, `NOISE3_FAST`, `SMIN_QUAD`, `SD_CAPSULE`, `AFFINE3`). |
| Cell Tape | A Tape specialized to one spatial box of a Kind's survey tree by pruning dead branches, dead CSG children, and sub-voxel noise octaves. |
| Taylor Model | A sound 2nd-order polynomial enclosure `c + g·u + 0.5 u^T H u + [-e, +e]` over a box `u` in `[-1, 1]^3`, widened for target rounding. |
| Quadric Node | A survey tree node that stores the 10 polynomial coefficients of a Taylor Model whose remainder `e` lies inside the half-pixel error budget. |
| Ray Jet | A 1D directional derivative tuple `(f, f', f'')` along a ray direction `rd`. |
| Adjoint | A compile-time reverse-mode derivative pass that propagates output sensitivities backward through SSA operations. |
| Pass Graph | The static DAG of CPU-recorded GPU dispatches, draws, and buffer/texture edges extracted from `schedule.rs`. |
| Translation Validator | A checker that compares unoptimized IR against transformed IR, Tape bytecode, WGSL, and WASM on boundary and random inputs. |

## 4. Rules

Obey `AGENTS.md` in every phase. These additional rules apply to all phases of this plan:

1. **Preserve the three layers.** Nothing in `toolchain/` names a scene, a creature, a material, or an engine pass by game identity. Every compiler pass operates strictly on general IR, type, effect, and cost properties.
2. **Keep one GPU target and one draw path.** Emit standard W3C WGSL only. Pass `--webgpu-core-only` (`8` storage buffers, `16` sampled textures, `4` storage textures, `32 B` color attachments, zero required optional features) in every phase.
3. **Hold `O(1)` pipeline invariance.** No optimization may increase WGSL pipeline count with scene Kind count. Per-Kind specialization belongs strictly inside `Tape` bytecode or `Quadric Node` data.
4. **Build the check first.** Add the benchmark, sound-proof test, or translation-validation check before changing compiler code. Record exact before and after numbers in the commit message.
5. **Delete old paths in the same change.** When Structured SSA replaces `LocalId` merges, or Tape ISA v2 replaces v1, remove the obsolete path in the same commit.
6. **Protect the sub-second devloop.** Keep warm `tools/w check` at 200 ms or less and warm daemon + host RSS at 750 MiB or less. Bound every saturation, scheduling, and search pass with deterministic fuel limits.
7. **Keep exact mode bit-identical.** `@strict` pipelines and `Checks::exact` builds allow only IEEE-exact rewrites. Relaxed algebraic identities, `f16` narrowing, and quad coarsening apply only to non-strict code.
8. **Cite every outside method in `docs/citations.md`.** Add each published algorithm, paper, or specification to `docs/citations.md` in the same commit that implements it.

## 5. Architecture overview

The upgraded compiler pipeline runs as one unified flow from source to three targets (WGSL, Tape v2, and WASM):

```text
  Wrela Source (.wrela)
        │
        ▼
  syntax ──► sema (types, effects, borrowck, polymorphic dimensional units)
        │
        ▼
  lower (MIR -> Structured SSA IR, zero LocalId control-flow merges)
        │
        ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  toolchain/ir (Unified Structured SSA + Value-Fact Lattice)         │
  │                                                                     │
  │  1. IrIndex + Facts (Rate, IntRange/FloatRange, KnownBits, Shape)   │
  │  2. Inductive Proofs (Convex, Eikonal L=1, NonNaN, Termination)     │
  │  3. E-Graph Saturation (Dual Cost: StaticCost OR Enclosure-Tight)   │
  │  4. Generic AbstractInterpreter (derive/*):                         │
  │     • Forward AD & 1D Ray Jets       • Reverse-Mode Adjoints (VJP)  │
  │     • Sound Interval & Affine (AFk)  • 2nd-Order Taylor Models      │
  │     • Clarke-Lipschitz               • 2nd-Order Discontinuity AA   │
  │     • 4-Wide SPMD SIMD (simd4)       • MMO Delta & Rollback Codecs  │
  │  5. Multi-Rate Lifting (Build/Kind/CPU/WG/Subgroup/Quad/RayLift)    │
  │  6. Sound Mixed-Precision Allocator (Backward Budget + Intervals)   │
  │  7. wrela-sim Closed-Loop Optimizer:                                │
  │     • Occupancy-Aware Rematerialization & Reg-Pressure Scheduler    │
  │     • Compute Pass Fusion + Workgroup Halo Tiling                   │
  │     • Automatic WebGPU Binding Slabbing & Texture-Array Packing     │
  │     • Cross-Boundary AoS -> SoA / AoSoA & Range Bitpacking          │
  └───────────┬───────────────────────┬───────────────────────┬─────────┘
              │                       │                       │
              ▼                       ▼                       ▼
     IR-Merged WGSL            Tape v2 Backend           WASM SIMD Backend
  (<= 6 modules, override,   (64-bit vec2u, vec3,      (Multi-value SROA,
   translator-provable,       superinstructions,        checked i32x4 SIMD,
   dual f16 / core f32)       Sethi-Ullman regalloc,    simd4 survey, arena
                              SKIP_IF, Cell Tapes)      promotion, pre-bake)
              │                       │                       │
              └───────────────────────┴───────────────────────┘
                                      │
                                      ▼
                wrela verify-opt (Translation Validation,
                CPU-vs-GPU Differential Fuzzer, Lean 4 Export)
```

## 6. Phase order

Each phase delivers measurable value on its own and builds directly on the previous phase.

| Phase | Title | Main crates and files | Primary win |
| --- | --- | --- | --- |
| 0 | Low-hanging WebGPU, WGSL, and WASM wins | `toolchain/shader/`, `toolchain/ir/`, `toolchain/driver/`, `toolchain/wasm/` | Restore `f16` on WGSL, IR module merge, `override` constants, `i32x4` CPU SIMD |
| 1 | Structured SSA (RVSDG) IR and Value-Fact Lattice | `toolchain/ir/src/lib.rs`, `ssa.rs`, `facts.rs`, `verify.rs`, `derive/` | Eliminate mutable-local drag; halve `derive/` code; unlock loop-crossing passes |
| 2 | Dual-cost E-Graph equality saturation | `toolchain/ir/src/egraph.rs`, `opt.rs`, `derive/` | Algebraic SDF/math simplification; exact single-use enclosures |
| 3 | Optimizing Tape v2 compiler and per-cell pruning | `toolchain/ir/src/tape/`, `lib/std/stage.wrela`, `lib/engine/march/store/tape.wrela` | 4x to 8x Tape speedup; tiered reg files; zero-compile spatial pruning |
| 4 | 2nd-order Taylor Models, Reverse AD, Ray Jets, and Proofs | `toolchain/ir/src/derive/`, `proofs.rs`, `ray_lift.rs`, `lib/engine/march/` | Analytical Quadric Nodes (cut VRAM 35%+); `O(1)` multi-param AD; ray lifting |
| 5 | 7-Rate compiler and Lipschitz variable-rate shading | `toolchain/ir/src/rates_opt.rs`, `hoist.rs`, `uniformity.rs` | Automatic SGPR/workgroup hoisting and 2x2 quad sub-expression shading |
| 6 | Whole-kernel sound mixed precision | `toolchain/ir/src/precision_opt.rs`, `toolchain/shader/src/wgsl.rs` | Provably safe `f16` through loops/branches and packed inter-pass targets |
| 7 | `wrela-sim` closed-loop scheduling, pass fusion, and slabbing | `toolchain/ir/src/reg_pressure.rs`, `fuse_passes.rs`, `toolchain/lower/src/pack_bindings.rs`, `toolchain/sim/` | Eliminate register spills; halve WebGPU IPC passes; automate core binding limits |
| 8 | Cross-boundary AoS to SoA/AoSoA and range bitpacking | `toolchain/ir/src/layout_opt.rs`, `bitpack.rs`, `gpu_memory.rs` | Coalesced GPU cache lines and 2x to 4x smaller struct buffers transparently |
| 9 | `SIMD x 4` SPMD CPU vectorization, WASM SROA, and pre-baking | `toolchain/ir/src/derive/simd4.rs`, `toolchain/wasm/`, `toolchain/driver/src/consts.rs` | 3.5x faster survey/cooks; WASM heap `<= 64 MiB`; instant browser boot |
| 10 | Deterministic MMO netcode, rollback diffs, and full units | `toolchain/ir/src/derive/delta.rs`, `toolchain/sema/src/check/units.rs` | Zero-handwritten netcode bitpacking, minimal rollbacks, sound physical units |
| 11 | Translation validation, differential fuzzing, and Lean bridge | `toolchain/ir/src/verify_opt.rs`, `toolchain/cli/`, `theory/` | Automated soundness proof for every compiler pass and rewrite schema |

---

## 7. Phase 0: low-hanging WebGPU, WGSL, and WASM wins

Goal: capture immediate speed, bundle-size, and pipeline-count wins on `1c80681` before changing the core IR representation.

### Check first

1. Record exact `SCENE 10`, `SCENE 13`, `SCENE 16`, `SCENE 20`, and `SCENE 21` numbers on `1c80681`: pipeline count, Brotli WGSL + WASM download bytes, cold Chrome compile time, `tools/w perf` GPU pass times, `wrela-sim` 9-GPU predictions, and warm `tools/w check` time.
2. Add a Rust integration test in `toolchain/shader/src/tests.rs` that validates every merged WGSL module and `f16` variant through offline `naga` and `tint`.

### Work

1. **Re-enable `ir::opt::narrow_f16` in WGSL emission with dual variants (`toolchain/shader/src/lib.rs`, `wgsl.rs`, `toolchain/driver/src/build.rs`, `web/host.ts`).**
   - Emit `enable f16;` variants whenever `narrow_f16` narrows one or more operations on non-exact pipelines.
   - Keep the unnarrowed `f32` module as the core fallback when `adapter.features.has("shader-f16")` is false.
   - Verify bit-safe visual parity on `SCENE 13`, `SCENE 16`, and `SCENE 21` via `tools/w diff` (`PSNR >= 45 dB`).
2. **Replace text-based `wgsl::merge_modules` with IR-level multi-entry module merging (`toolchain/ir/src/merge.rs`, `toolchain/shader/src/wgsl.rs`, `toolchain/driver/src/build.rs`).**
   - Merge compatible `ir::Module` pipelines into one `ir::Module` before calling `wgsl::write`.
   - Deduplicate identical `TypeDef` structs, constant tables (`Module::data`), and outlined pure helper functions across entry points by structural hash.
   - Remove the line-scanning prefix renamer in `wgsl::merge_modules`.
   - Minify internal local identifiers and redundant whitespace directly inside `wgsl::Writer` in release builds.
3. **Lower `PipelineKey::consts` to WGSL `override` constants (`toolchain/lower/src/gpu.rs`, `toolchain/shader/src/wgsl.rs`, `toolchain/abi/src/manifest.rs`, `toolchain/gpu/src/webgpu.rs`, `web/host.ts`).**
   - Emit scalar/boolean `const` pipeline parameters as `@id(k) override` declarations inside one shared WGSL entry point whenever dead-code elimination does not change resource bindings.
   - Pass override values in `GPUProgrammableStage.constants` at pipeline creation.
   - Collapse remaining step-count and boolean pipeline variants from `114` down toward `<= 45` pipelines while keeping `<= 6` WGSL modules.
4. **Emit translator-provable WGSL patterns (`toolchain/shader/src/wgsl.rs`, `toolchain/ir/src/ranges.rs`).**
   - Emit canonical `for (var i = 0u; i < N; i += 1u)` headers when `FlowEnv` proves a constant upper bound, avoiding browser infinite-loop instrumentation overhead in Tint and Naga.
   - Replace clamped array indexing `min(i, N - 1)` with `i & (N - 1)` when `FlowEnv` proves `N` is a power of two and `i` is masked or non-negative.
   - Omit redundant division-by-zero and float-to-int clamps whenever `Ranges` proves the denominator is non-zero or the float lies inside the target integer range.
5. **Unlock checked integer WASM SIMD (`toolchain/ir/src/scalarize.rs`, `toolchain/ir/src/ranges.rs`, `toolchain/wasm/src/func.rs`).**
   - Query `FlowEnv` before scalarizing `vec2<i32>`, `vec3<i32>`, `vec4<i32>`, and `u32` vectors on CPU.
   - Keep operations whose operands are proven overflow-free (`add`, `sub`, `mul`, bitwise ops, `min`, `max`, comparisons) as native WASM `i32x4` SIMD instructions.
   - Scalarizing remains only for operations that may trap on overflow.

### Done when

`SCENE 21` compiles `<= 60` pipelines in `<= 6` IR-merged WGSL modules, Brotli WGSL bytes drop by at least 25%, `f16` WGSL variants validate under `naga` and `tint`, `tools/w check` stays `<= 200 ms` warm, and `--webgpu-core-only` passes with zero errors.

---

## 8. Phase 1: Structured SSA (RVSDG) IR core and Value-Fact Lattice

Goal: eliminate mutable `LocalId` control-flow merges from `toolchain/ir` and attach a unified Value-Fact Lattice that every optimization and derivation shares.

### Check first

1. Add a round-trip IR verifier and property test suite in `toolchain/ir/src/verify.rs` checking SSA dominance, block-yield arity and types, loop `iter_arg` types, and strict structural invariants.
2. Add an execution equivalence test in `toolchain/tests/` that runs all 99+ Wrela CPU tests and GPU golden tests before and after SSA conversion with zero output drift.

### Work

1. **Upgrade `Stmt::If` and `Stmt::Loop` to Structured SSA regions (`toolchain/ir/src/lib.rs`, `toolchain/ir/src/verify.rs`, `toolchain/ir/src/print.rs`).**
   - Change `Stmt::If` to carry `results: Vec<ValueId>` with `Stmt::Yield(Vec<ValueId>)` terminating each branch block.
   - Change `Stmt::Loop` to carry `iter_args: Vec<(ValueId, ValueId)>` (initial value and loop-body SSA parameter), `results: Vec<ValueId>`, `Stmt::Continue(Vec<ValueId>)` (next iteration values), and `Stmt::Break(Vec<ValueId>)` (exit values).
   - Keep `LocalId` strictly for genuinely addressable memory: dynamic-indexed private arrays and by-reference (`Param::by_ref`) stack places.
2. **Implement SSA construction (`mem2reg`) and a shared `IrIndex` (`toolchain/ir/src/ssa.rs`, `toolchain/ir/src/index.rs`).**
   - Run `promote_to_ssa` immediately after lowering and SROA (`split_locals`) so all scalar, vector, and small-struct control-flow merges become SSA `If`/`Loop` values.
   - Build `IrIndex` storing O(1) value definitions, use lists, parent region IDs, and dominance depth so optimization passes stop scanning `Block` trees repeatedly.
   - Update `wgsl.rs` and `toolchain/wasm/` to emit Structured SSA regions directly (binding yielded results to temporary locals only at backend emission boundaries).
3. **Build the unified Value-Fact Lattice (`toolchain/ir/src/facts.rs`).**
   - Run one forward-backward sparse conditional dataflow pass over Structured SSA to populate `ValueFacts` per `ValueId`:
     - **Rate**: ordered lattice `Const < Build < Kind < Command < Workgroup < Subgroup < Quad < RayInvariant < Invocation`.
     - **Numeric Domain**: `IntRange` (`i128` closed interval), `KnownBits` (`zeros: u64`, `ones: u64`), and `FloatDomain` (`lo`, `hi`, `non_nan`, `non_inf`, `non_neg`, `unit_norm`).
     - **Algebraic Shape**: `AffineIn(ValueId)`, `ConvexIn(ValueId)`, `EikonalIn(ValueId)`, `LipschitzBound(f32)`.
     - **Precision Tolerance**: optional backward absolute/relative error budget `(abs_err, rel_err)`.
   - Replace duplicated local analyses in `ranges.rs`, `bounds.rs`, `same.rs`, and `uniformity.rs` with queries against `ValueFacts`.
4. **Unify `toolchain/ir/src/derive/` onto one Structured SSA `AbstractInterpreter` trait (`toolchain/ir/src/derive/mod.rs`).**
   - Define a generic `AbstractDomain` trait (abstract value representation, operation transfer rules, branch join, loop fixpoint/unroll).
   - Port `ad`, `interval`, `affine`, `lipschitz`, `literal`, and `tape` onto `AbstractDomain` over Structured SSA, removing `single_exit.rs` and per-derivation mutable-local shadowing boilerplate.

### Done when

Zero scalar or vector `LocalId` control-flow merges remain after `promote_to_ssa`, `toolchain/ir/src/derive/` code shrinks by at least 35%, all Rust and Wrela tests pass with zero visual or numeric drift, and warm `tools/w check` stays `<= 200 ms`.

---

## 9. Phase 2: pure-subgraph equality saturation (E-Graph) with dual cost models

Goal: add a fast, deterministic E-Graph rewriter on Structured SSA pure subgraphs that optimizes both runtime instruction cost and mathematical enclosure tightness.

### Check first

1. Build an algebraic micro-benchmark suite over real `game/` SDFs, noise octaves, material finishes, and `affine_form` survey boxes measuring both `StaticCost` and enclosure over-approximation width (`hi - lo`).
2. Add a randomized IEEE/WGSL numeric check in `toolchain/ir/src/egraph.rs` verifying every rewrite rule on 10,000 random, boundary, zero, negative-zero, and subnormal inputs before enabling it.

### Work

1. **Implement a hand-rolled, fuel-bounded E-Graph engine (`toolchain/ir/src/egraph.rs`).**
   - Extract maximal pure expression DAGs from Structured SSA blocks (no side effects, no memory writes, no barriers).
   - Represent e-nodes compactly with union-find, hash-consing, and a hard node/iteration fuel cap (`MAX_ENODES = 4096`, `MAX_ITERS = 6`) so saturation completes in under 1 ms per function.
   - Maintain two strict rewrite rule sets:
     - **Exact rules (safe for `@strict` and `Checks::exact`):** identity/zero elimination (`x + 0`, `x * 1`, `select(true, a, b)`), idempotence (`min(x, x)`, `abs(abs(x))`), exact commutativity (`a + b == b + a`), constant folding, `pow(x, 2.0) -> x * x`, `pow(x, 0.5) -> sqrt(x)`, bitmask identities.
     - **Relaxed rules (non-strict GPU and enclosure prep):** `length(v) * length(v) <-> dot(v, v)`, `a / sqrt(x) -> a * inverseSqrt(x)`, shared `rsqrt` between `length(v)` and `normalize(v)`, orthogonal rotation invariance `length(R * p) -> length(p)` when `ValueFacts` proves `R` orthonormal, `dot(a, b) + dot(a, c) <-> dot(a, b + c)`, Horner polynomial factoring, `smin(a + c, b + c, k) <-> smin(a, b, k) + c`, quadratic completion `x * x + b * x + c <-> (x + b/2)^2 + (c - b^2/4)`.
2. **Implement Dual Cost Extraction (`toolchain/ir/src/egraph.rs`).**
   - **Execution Cost Extractor:** minimizes weighted `StaticCost` (ALU, SFU, vector lane width, and live-value fanout) for WGSL shaders and Tape v2 codegen.
   - **Enclosure-Tightness Extractor:** runs immediately before `derive::interval`, `derive::affine`, `derive::lipschitz`, and `derive::taylor2`. Scores each e-class by **minimum active-variable occurrence count** (single-use expression / centered Horner form) plus lowest nonlinear operation count. Eliminates interval dependency blowup automatically (for example rewriting `x * x - x` into `(x - 0.5)^2 - 0.25`).
3. **Wire E-Graph saturation into `opt.rs` and `derive/mod.rs`.**
   - Run execution extraction during GPU/Tape optimization after constant folding and before register-pressure scheduling.
   - Run enclosure extraction on a cloned pure subgraph inside `derive/mod.rs` before interval/affine/Lipschitz/Taylor derivation.

### Done when

`StaticCost` drops by 10% to 25% on complex procedural fields and finishes, `affine_form` survey box unclassified-cell counts drop by at least 15% on curved kinds, `@strict` tests stay bit-identical, and warm `tools/w check` stays `<= 200 ms`.

---

## 10. Phase 3: optimizing Tape v2 compiler, compact vector ISA, and zero-compile spatial pruning

Goal: make the `O(1)` universal Tape VM approach native specialized shader speed by moving tape compilation into `toolchain/ir`, compacting the ISA, eliminating private-array register spills, and specializing tapes per spatial cell with zero extra WebGPU pipelines.

### Check first

1. Add a Tape benchmark in `tools/w perf` reporting per-Kind tape op count, bytecode KiB, `peak_regs`, GPU `store_prep_tape` / `store_far_tape` / `store_stuff_tape` / `finish_tape` timings, and `SCENE 21` `wrela-sim` predictions across all 9 GPUs.
2. Add a bit-equivalence test verifying Tape v2 outputs match direct IR evaluation and Tape v1 outputs within `1e-5` on every Kind in `SCENE 10`, `SCENE 13`, `SCENE 16`, `SCENE 20`, and `SCENE 21`.

### Work

1. **Move Tape compilation and optimization into `toolchain/ir/src/tape/` (build-time, not runtime Wrela).**
   - Replace the runtime Wrela expansion and naive linear-scan allocator in `lib/engine/march/store/tape.wrela` with a real compiler backend in `toolchain/ir/src/tape/`:
     - Lower field SSA directly to Tape SSA IR.
     - Run E-Graph execution extraction, GVN/CSE, constant-pool deduplication, and dead-op elimination.
     - Run **Sethi-Ullman / minimum-register-pressure DAG list scheduling** before allocation so expression subtrees evaluate deepest-first and cut live register count sharply.
     - Run coalescing graph-coloring / linear-scan register allocation supporting contiguous vector registers without spurious `COPY` cascades.
   - Pre-bake static Kinds' optimized Tape v2 bytecode at build time in `toolchain/driver/src/consts.rs` (content-cached) so browser startup loads ready-to-upload binary blobs with zero runtime tape compilation.
2. **Design and ship Tape ISA v2 (`64-bit` `vec2u` instructions + native `vec3` ops + superinstructions).**
   - Pack each instruction into 64 bits (`vec2u`: 8-bit opcode, 8-bit dst reg, 8-bit srcA, 8-bit srcB, plus 32-bit word holding either an inline `f32` constant, `(srcC, imm16)`, or a const-pool offset). Halves bytecode VRAM and L1 fetch bandwidth compared to 128-bit `vec4u`.
   - Add native 3-wide vector register operations (`VADD3`, `VSUB3`, `VMUL3`, `VFMA3`, `VABS3`, `VMIN3`, `VMAX3`, `VDOT3`, `VLEN3`, `VNORM3`, `AFFINE3` for 3x4 transforms).
   - Add fused **Superinstructions** directly in the universal interpreter (no scalar expansion into 45 to 70 ops):
     - `FMA`, `FADE5`, `SMOOTHSTEP`, `SMIN_QUAD`, `SMAX_QUAD`
     - `NOISE3_FAST`, `BOXNOISE3_LOD`, `FBM3_LOD` (accepts voxel/pixel footprint at runtime and stops octaves immediately when frequency exceeds Nyquist)
     - `SD_BOX`, `SD_CAPSULE`, `SD_ROUND_CONE`, `SD_TORUS` (single-instruction exact primitives)
   - Add **predicated short-circuit skip opcodes (`SKIP_IF_GT`, `SKIP_IF_GE`, `SKIP_IF_FALSE`)** with an integer jump offset. When a composite Kind tests a coarse bounding sphere or box and proves `d_bound > d_best`, it jumps past the entire child CSG and material subgraph. Under `enable subgroups;`, test `subgroupAll(cond)` before skipping so coherent warps jump cleanly with zero divergence penalty.
3. **Emit tiered register-file entry points in `store_core.wgsl` (still `O(1)` pipelines).**
   - Replace one monolithic `array<f32, 256>` kernel with three fixed entry points selected by each Kind's static `peak_regs`:
     - `tape_32` (`32` floats = `128 B`): unroll register file into `8 x vec4f` hardware locals with tiny constant-index switch accessors so Tint/DXC, WebKit/MSL, and Naga keep 100% of state in hardware vector registers with **zero scratch DRAM spill**.
     - `tape_64` (`64` floats = `256 B`): compact private array for medium Kinds.
     - `tape_128` (`128` floats = `512 B`, plus `tape_256` for one-time `store_stuff` brick bakes only).
   - Sort per-pixel `finish_tape` tiles by tier so every warp executes one compact tier with maximum occupancy.
4. **Implement zero-shader-compile spatial partial evaluation (`Cell Tapes`).**
   - At survey-tree build time (for every `Samples` cell in a Kind's tree), run `derive::interval` and `derive::affine_form` over the Kind's Tape SSA IR specialized to that cell's `Box3`.
   - Delete every `min`/`max` child where `hi(a) < lo(b)`, collapse `smin(a, b, k)` where `hi(a - b) < -k` to plain `a`, fold settled `SELECT` branches, and strip `FBM3_LOD` octaves finer than the cell's brick voxel size.
   - Re-run minimum-register scheduling on the pruned Cell Tape and deduplicate identical Cell Tapes by SHA-256 content hash in the shared `tapes` buffer.
   - Store the Cell Tape offset directly in the survey tree's cell header (`store_world`), costing **zero** new WebGPU pipelines.

### Done when

`SCENE 21` `wrela-sim` `m4_air` drops from `4.5 ms` back below `2.5 ms` and `handheld` drops from `17.0 ms` below `9.0 ms`, `90%` or more of static Kinds fit in `tape_32` or `tape_64` for `finish_fs`, bytecode fetch bytes per evaluation drop by at least `4x`, and all visual judges pass with 0 holes.

---

## 11. Phase 4: 2nd-order Taylor Models, Reverse-Mode AD, Ray Jets, and algebraic proofs

Goal: turn `toolchain/ir/src/derive/` into a symbolic geometry and calculus engine that directly implements the proven theorems of `theory/` and eliminates bricks wherever surfaces are smooth.

### Check first

1. Prove the 2nd-order Taylor Model composition rules (arithmetic, `smin`, `sqrt`, `value_noise`, remainder widening) in Lean 4 inside `theory/Theory/Taylor/` before coding them in Rust (`theory/README.md` Next item 1).
2. Add sound enclosure stress tests (100,000 stratified + corner + critical-point samples per box) proving every Taylor Model, Convexity proof, Exact-Eikonal proof, Reverse-Mode gradient, and Ray Jet holds with zero violations on CPU and GPU rounding modes.

### Work

1. **Implement 2nd-Order Taylor Model derivation (`std::derive::taylor2`, `toolchain/ir/src/derive/taylor2.rs`).**
   - Represent each active float over normalized box coordinates `u` in `[-1, 1]^3` as:
     `T2(u) = c + g0*u0 + g1*u1 + g2*u2 + h00*u0^2 + h11*u1^2 + h22*u2^2 + h01*u0*u1 + h02*u0*u2 + h12*u1*u2 + [-e, +e]`
     (10 symmetric polynomial coefficients plus 1 sound remainder `e`, widened outward for WGSL/CPU rounding).
   - Implement exact quadratic multiplication (keeping degree `<= 2` terms and bounding degree 3 and 4 cross terms tightly into `e`), Chebyshev/Taylor-2 rules for `sqrt`, `length`, `sin`, `cos`, `exp`, `smin`, `smoothstep`, and `value_noise` (exact centre value, gradient, Hessian, and bounded 3rd-derivative remainder).
   - Add a **Quadric Node** variant to `engine::march::survey`. Whenever `|e|` lies within the engine's half-pixel error budget (`e <= err_budget`) and the cell contains a zero crossing, store the 10 floats in the tree instead of allocating an 8x8x8 `R16Float` brick.
   - Intersect Quadric Nodes analytically in `box_fs` and `sun_through` by solving one scalar quadratic `a*t^2 + b*t + c = 0` (using Press et al.'s cancellation-free root formula, already cited in `docs/citations.md`) with exact analytical normal `normalize(g + H * u)`.
2. **Implement Compile-Time Reverse-Mode Automatic Differentiation (`std::derive::grad_rev`, `std::derive::vjp`, `toolchain/ir/src/derive/rev_ad.rs`).**
   - Synthesize a static reverse-mode adjoint function directly from Structured SSA IR:
     - Forward sweep computes primal SSA values (storing bounded loop intermediates in fixed-size SSA/local checkpoints when needed; zero heap allocation).
     - Reverse sweep walks SSA instructions in reverse topological order accumulating adjoint sensitivities `dL/dv`.
   - Use reverse-mode AD automatically for `std::derive::value_and_gradient` when `input_dims >= 3` and output is scalar `f32`, cutting SDF gradient work by ~40% vs 3-lane forward AD.
   - Expose `std::derive::vjp` for multi-parameter optimization (`N = 10..512` scalar/vector parameters in `O(1)` passes): analytical IK/pose fitting, strain-energy minimization, and offline differentiable shape/material fitting.
3. **Implement 1D Directional Derivatives and 2nd-Order Ray Jets (`std::derive::ray_jet`, `toolchain/ir/src/derive/jet.rs`).**
   - Given a field `f(p)` and a ray `(ro, rd)`, derive a 1-lane directional evaluation returning `(f(p), D_rd f(p))` or `(f(p), D_rd f(p), D_rd^2 f(p))` at one-third the cost of a full 3D gradient.
   - Use `ray_jet` to execute `theory/README.md`'s proven `Step.tangent_step` (`g / -m`), `Step.miss_ahead`, and `Step.chord_hit` on grazing rays inside `march.wrela` and `boxes.wrela`, cutting grazing step counts by 2x to 3x.
4. **Implement Inductive Algebraic Geometry Proofs (`toolchain/ir/src/proofs.rs`).**
   - **Exact Eikonal Proof (`L == 1.0`):** Prove inductively on IR that primitives (`sd_sphere`, `sd_box`, `sd_capsule`, `sd_plane`), rigid isometries (`R * p + t` with `R^T R = I`), exact offsets (`d - r`), `min`, and `max` maintain exact Lipschitz constant `1.0` with zero interval widening. Eliminates the reach collapse proven by `Ball.loose_reach` in `theory/README.md`.
   - **Convexity Proof (`ConvexIn(p)`):** Prove inductively that convex primitives, affine transforms, positive linear combinations, and `max` (CSG intersection) are convex. Unlocks `Convex.air_halfspace` single-sample empty-cell certification in `march::survey` and guaranteed `miss_ahead` termination.
   - **Build-Time Exact Moments (`std::derive::moments`):** Integrate volume, mass, center of mass, and inertia tensor at build time via adaptive `taylor2`/`affine_form`-pruned octree quadrature (closing `samples-engine.md` Phase 2's open GPU-weighing item with zero runtime GPU cost).
5. **Implement Symbolic Ray-Space Partial Evaluation (`toolchain/ir/src/ray_lift.rs`).**
   - Inside any loop whose active position satisfies `p = ro + rd * t` (detected via `ValueFacts::AffineIn(t)`), hoist every affine transform `M * p + b` into `p0 = M * ro + b` and `d0 = M * rd` computed once before the loop, replacing per-step 3x3 matrix multiplies with `p0 + d0 * t`.
   - Lift every linear dot product `dot(p - a, u)` into `c0 = dot(ro - a, u)` and `c1 = dot(rd, u)` before the loop, replacing per-step 3D dot products with one scalar FMA `c0 + c1 * t`.
6. **Upgrade `std::derive::filtered` to 2nd-Order Analytic Discontinuity Filtering (`toolchain/ir/src/derive/ad.rs`).**
   - Combine `taylor2` curvature bounds with footprint width to analytically pre-filter `step`, `fract`, `smoothstep`, and periodic noise transitions on grazing surfaces, removing high-frequency moire and shimmer without supersampling.

### Done when

Smooth curved kinds (`SCENE 13`, `SCENE 16`, `SCENE 18`) replace at least 35% of surface bricks with Quadric Nodes while passing all `samples`/`still`/`bodies` judges with 0 holes, `value_and_gradient` work drops by at least 35% on `vec3` fields, grazing ray evaluations drop by at least 40% via `ray_jet`, and mass/inertia compute at build time.

---

## 12. Phase 5: 7-rate compiler and Lipschitz-driven variable-rate sub-expression shading

Goal: generalize `hoist.rs` and `uniformity.rs` into one compiler pass that moves every pure expression to the slowest valid execution rate across the entire GPU frame.

### Check first

1. Add a rate-audit diagnostic (`wrela profile --rates`) reporting what fraction of each pipeline's `StaticCost` runs at each of the seven rates (`Build`, `Kind`, `Command`, `Workgroup`, `Subgroup`, `Quad`, `RayInvariant`, `Invocation`).
2. Add a visual judge test on `SCENE 10`, `SCENE 13`, and `SCENE 21` verifying that automatic 2x2 quad sub-expression coarsening stays within `0.5/255` mean color delta and passes all `light` and `still` marks.

### Work

1. **Unify `hoist.rs` and `uniformity.rs` into the 7-Rate Motion Pass (`toolchain/ir/src/rates_opt.rs`).**
   - Read each `ValueId`'s `Rate` from `ValueFacts` (Phase 1) and move pure expression cones upward across all seven boundaries:
     - **Rate 0 (`Build`):** Fold into compile-time constants or module constant tables.
     - **Rate 1 (`Kind`):** Emit into the Kind's pre-baked Tape constant pool once per Kind.
     - **Rate 2 (`Command` / CPU):** Upgraded `hoist.rs` over Structured SSA—hoists arbitrary uniform subgraphs (including bounded uniform loops, matrix inverses, trig tables, and smooth-union reciprocals) onto the CPU into the command uniform block without mutable-local barriers.
     - **Rate 3 (`Workgroup` / Tile):** Expressions uniform across a workgroup (tile frustum planes, light-cluster headers, coarse grid lookups) execute on local invocation `0`, write to `var<workgroup>`, synchronize once, and broadcast to all lanes.
     - **Rate 4 (`Subgroup` / Wavefront):** When `subgroups` is enabled, wrap `Subgroup`-uniform values in `subgroupBroadcastFirst` so hardware allocates them in scalar registers (SGPRs) instead of per-lane vector registers, cutting `peak_live_scalars`.
     - **Rate 6 (`RayInvariant` / Loop-Invariant):** Full SSA LICM combined with Phase 4's `ray_lift.rs`.
2. **Implement Lipschitz-Driven Variable-Rate Sub-Expression Shading (Rate 5: `Quad`).**
   - In fragment shaders and 2D screen-space compute kernels (`workgroup_size = [8, 8, 1]`), run `derive::lipschitz` on pure shading subexpressions with respect to screen-space position `(x, y)` (or surface point scaled by pixel footprint).
   - Any shading subgraph whose proven spatial variation across a 2x2 pixel quad lies below the pass error tolerance (for example sky irradiance, macro ambient occlusion, broad diffuse tint, distant fog optical depth) is promoted to `Rate::Quad`:
     - Under `subgroups` (`quadBroadcast` / `subgroupShuffleXor`), lane 0 of each 2x2 quad evaluates the subgraph and broadcasts the result to the other 3 lanes.
     - Under strict core WebGPU (`--webgpu-core-only`), each 8x8 workgroup writes 16 quad values into a tiny `var<workgroup> quad_buf: array<vec4f, 16>` (`256 B`), synchronizes, and reads the shared quad value.
   - High-frequency subgraphs (wood grain, bump normals, sharp specular lobes, shadow edges) remain automatically at full 1x1 `Invocation` rate.

### Done when

`lit` and `finish_tape` GPU frame time drops by 20% to 35% on `SCENE 10`, `SCENE 13`, and `SCENE 21`, `peak_live_scalars` drops by at least 15% on subgroup-enabled targets, `--webgpu-core-only` passes cleanly, and all visual judges pass unchanged.

---

## 13. Phase 6: whole-kernel sound mixed-precision synthesis

Goal: unify `derive::precision`, Phase 4's reverse-mode sensitivities, and `narrow_f16` into one provably sound precision allocator that lowers loops, branches, intermediates, and inter-pass textures safely to `f16` and packed formats.

### Check first

1. Add a precision-soundness test harness (`wrela precision --check`) that computes the worst-case output error bound between full `f32` execution and mixed-precision `f16` execution across every shader pass.
2. Verify all 9 GPU profiles in `wrela-sim` report accurate `alu_f16` vs `alu_f32` throughput and register pressure reduction.

### Work

1. **Build Backward Error-Budget Propagation (`toolchain/ir/src/precision_opt.rs`).**
   - Attach physical accuracy contracts to shader outputs (e.g., final display color `<= 0.5 / 255`, unit normal `<= 0.0025 rad`, surface roughness/albedo `<= 0.002`, depth/world position `f32` strictly locked).
   - Propagate required precision backward through Structured SSA values using reverse-mode sensitivity magnitudes (`|dOut/dv|`), computing the maximum safe rounding noise `tol(v)` at every `ValueId`.
   - Intersect with forward `FloatDomain` (`ValueFacts`) to prove `|v| < 65504.0` (zero `f16` overflow), zero `f16` underflow below `2^-14` where cancellation occurs, and `ulp_f16(|v|) * |dOut/dv| <= tol_share(v)`.
2. **Lower loops, branches, and Tape evaluations to `f16` cleanly.**
   - Because Phase 1 uses Structured SSA, narrow `Loop` `iter_args`, `If` yielded values, lighting accumulators, FBM color sums, and post-processing filters across arbitrary control flow—not just straight-line top-level texture reads.
   - Keep world coordinates, ray origins, `t` march distances, and SDF zero-level-set distances strictly `f32`.
   - Add an `f16` register-file mode to `finish_tape` (`array<vec2<f16>, 64>`, `256 B` for 128 registers) when `shader-f16` is present. This halves Tape private state again.
3. **Add inter-pass format and varying tightening (`toolchain/lower/src/gpu.rs`, `toolchain/shader/src/wgsl.rs`).**
   - Narrow vertex-to-fragment varyings (normals, UVs, colors) to `vec4<f16>` / `vec2<f16>` whenever proven safe, cutting TBDR parameter-buffer traffic on Apple Silicon and mobile GPUs.
   - Report (and automatically apply on compiler-owned transient targets) optimal texture formats (`rg11b10ufloat`, `rgb10a2unorm`, `rgba8unorm`, octahedral `rg16snorm` normals) whenever the backward precision proof certifies them.

### Done when

At least 55% of ALU operations in `lit`, `post`, `upscale`, and `finish_tape` run provably in `f16` on `shader-f16` adapters, core `f32` fallback remains bit-clean under `--webgpu-core-only`, `SCENE 21` passes every visual judge (`PSNR >= 46 dB` vs full `f32`), and M4/RTX `wrela-sim` frame times drop by 15% to 25%.

---

## 14. Phase 7: `wrela-sim` closed-loop scheduling, compute pass fusion, and automatic binding slabbing

Goal: wire `toolchain/sim/` (`wrela-sim`, including all 9 GPUs and 5 `BrowserProfile`s) directly into compiler optimization decisions to eliminate register spills, cut WebGPU pass/IPC count in half, and automate core WebGPU binding limits.

### Check first

1. Add a compile-time `wrela-sim` oracle API (`wrela_sim::estimate_kernel_cost` and `wrela_sim::estimate_fusion_delta`) that runs in under `50 us` per candidate with zero heap churn.
2. Add a frame-schedule regression test verifying that pass fusion preserves exact barrier semantics, produces identical final frame outputs (`PSNR >= 50 dB`), and strictly reduces pass count and predicted `(GPU x Browser)` frame time.

### Work

1. **Build an Occupancy-Aware Register-Pressure Scheduler and Rematerializer (`toolchain/ir/src/reg_pressure.rs`).**
   - Track exact live scalar counts (`peak_live_scalars`) across Structured SSA blocks and loops.
   - Query `wrela-sim` hardware occupancy knees (`32`, `48`, `64`, `96` scalars/thread across M4, RTX 4060, L4, RDNA, Intel Iris Xe).
   - Replace blind global CSE and hardcoded thresholds (`SELECT_SIZE = 32`, `MERGE_SIZE = 96`, `outlined` limits) with cost-guided decisions:
     - **Rematerialize** cheap ALU expressions (`ro + rd * t`, reciprocals, offsets, unit vectors) after long-latency texture fetches or across loop boundaries whenever keeping them live crosses an occupancy cliff or pushes `kept` higher.
     - Choose `if_convert` vs dynamic branch and loop unroll factors by minimizing predicted `(GPU x Browser)` cycle cost across the target machine set.
2. **Implement Whole-Frame Compute-to-Compute Pass Fusion (`toolchain/ir/src/fuse_passes.rs`, `toolchain/driver/src/schedule_opt.rs`).**
   - Upgrade `schedule.rs` into a full **Pass Graph** tracking every `HostOp::Dispatch`, `HostOp::Draw`, buffer/texture resource handle, read/write access mode, grid domain (`over`), and workgroup size.
   - Fuse adjacent compute passes `P1 -> P2` automatically into one merged WGSL compute entry point when:
     - Both dispatches run unconditionally on compatible grids (or `P2` is an integer downsample of `P1`).
     - The intermediate buffer or texture has a single consumer (`P2`), is discarded or overwritten next frame, and has no CPU readback.
     - **Element-wise fusion:** Keep the intermediate texel or element in hardware registers. This eliminates the DRAM write, the DRAM read, and the WebGPU pass boundary.
     - **Stencil / Halo fusion (for bilateral filters, Hi-Z downsamples, spatial radiance filters):** synthesize a cooperative `var<workgroup>` tile with a 1- or 2-pixel halo loaded by `P1`, synchronize once, and run `P2` directly from workgroup memory.
   - Gate every fusion candidate on `wrela-sim` confirming that the fused kernel does not cross a register-occupancy cliff or exceed WebGPU's `8 / 16 / 4` core binding limits.
3. **Implement Automatic WebGPU Binding Slabbing and Texture-Array Packing (`toolchain/lower/src/pack_bindings.rs`).**
   - Allow engine code in `lib/engine/` to declare clean, individually typed `GpuBuffer<T>` and `Texels2d<Fmt>` bindings instead of manually packing word offsets into `store_world`/`store_queues`/`gbuf_array`.
   - When any lowered pipeline stage exceeds WebGPU 1.0 core limits (`> 8` storage buffers, `> 4` storage textures, or `> 16` sampled textures):
     - Coalesce compatible same-lifetime storage buffers into one compiler-managed slab buffer, rewriting CPU allocations/uploads and GPU buffer accesses with static or uniform base offsets.
     - Pack matching same-dimension, same-format storage textures into one `texture_storage_2d_array`, rewriting reads and writes with constant layer indices.
   - Validate automatically via `check_webgpu_core_manifest` with zero manual offset boilerplate.

### Done when

`SCENE 21` GPU pass count drops from ~90 to `<= 50` passes, CPU WebGPU IPC time drops to `<= 0.8 ms`, `peak_live_scalars` spills drop to `0` across all core passes, `wrela-sim` improves across all 9 GPUs and all 5 browser profiles, and `lib/engine/` removes manual offset slab boilerplate cleanly.

---

## 15. Phase 8: transparent cross-boundary CPU-to-GPU memory layout synthesis

Goal: exploit whole-program visibility across CPU writers and GPU readers to optimize internal GPU buffer layouts automatically for coalesced cache lines and minimal VRAM.

### Check first

1. Add a cache-coalescing telemetry check in `wrela-sim` (`sim/src/cache.rs`) measuring L1 cache-line utilization and wasted bytes per memory transaction for every storage buffer in `SCENE 10`, `SCENE 13`, and `SCENE 21`.
2. Add an ABI boundary audit ensuring layout transformation runs strictly on internal `GpuBuffer<T>` types that never cross external host, network, or disk ABI boundaries.

### Work

1. **Implement Hot/Cold Field Splitting and AoS to SoA / AoSoA Transposition (`toolchain/ir/src/layout_opt.rs`).**
   - Intersect `field_deps.rs` across all pipelines reading or writing a non-escaping `GpuBuffer<T>`.
   - Identify structs with bimodal access patterns (for example, bounding boxes and flags read on every loop iteration while material/join metadata is read only on hit).
   - Split cold fields into a parallel section of the same slab buffer to stay inside WebGPU's 8-buffer limit. Transpose hot arrays into **cache-line-aligned AoSoA** (4-wide or 8-wide blocks sized to 64/128-byte GPU cache lines).
   - Rewrite CPU `WriteBuffer` marshaling in `toolchain/lower/` and GPU loads/stores in `toolchain/ir/` identically, verified by `sim/src/cache.rs` predicting a net L1/DRAM bandwidth win.
2. **Implement Range-Driven Automatic Bitpacking (`toolchain/ir/src/bitpack.rs`, `toolchain/ir/src/gpu_memory.rs`).**
   - Replace `gpu_memory.rs`'s 4-byte `u32` expansion for every `bool` and padded word array for small enums.
   - Query `ValueFacts` (`IntRange`, `KnownBits`, enum variant count, and `FloatDomain`) across all writes to each internal struct field:
     - Pack `bool` fields into 1 bit.
     - Pack enums with `K` variants into `ceil(log2(K))` bits.
     - Pack bounded integers (`0..N`) into `ceil(log2(N + 1))` bits.
     - Pack proven unit vectors (`UnitNorm`) into 32-bit octahedral `snorm16x2` when the precision budget (Phase 6) permits.
   - Emit automatic bitfield pack/unpack shifts on CPU writes and GPU reads, shrinking instance/grid/queue buffer footprints by 2x to 4x transparently.

### Done when

Internal GPU metadata and instance buffers shrink by at least 35% in VRAM, L1 cache-line utilization improves by at least 25% in `wrela-sim`, all visual judges and CPU/GPU unit tests pass with zero drift, and zero game or engine struct definitions require manual bit-shifting.

---

## 16. Phase 9: `SIMD x 4` SPMD CPU vectorization, WASM zero-copy SROA, and build-time Kind cooking

Goal: eliminate CPU survey and load-time bottlenecks, halve steady-state WASM linear memory (`<= 64 MiB`), and deliver near-instant browser startup.

### Check first

1. Benchmark live CPU survey tree construction on `SCENE 1` (`740,000` boxes), steady-state WASM linear memory on `SCENE 20` and `SCENE 21`, and cold browser boot time in `tools/w web`.
2. Add IEEE-754 bit-exactness tests verifying that `simd4` lane `k` produces the exact same bits as scalar execution on input `k` for every supported operation.

### Work

1. **Implement Compiler-Derived 4-Wide SPMD Vectorization (`std::derive::simd4`, `toolchain/ir/src/derive/simd4.rs`).**
   - Transform any pure Structured SSA function over `f32`, `vec2`, `vec3`, `vec4`, `i32`, `u32`, and `bool`—including derived `interval`, `affine_form`, `lipschitz`, and `taylor2` functions—into a 4-wide SoA function where every scalar becomes a 4-lane vector (`v128` `f32x4` / `i32x4` in WASM SIMD).
   - Convert active branches inside `simd4` into predicated `v128.bitselect` merges with early lane-mask checks (`all_true` and `none_true` fast skip) so coherent boxes skip untaken branches.
   - Keep lane-by-lane IEEE-754 bit identity with scalar execution (`toolchain/wasm/src/lib.rs` guarantees standard `f32x4` rounding matches scalar `f32`).
   - Vectorize `march::survey`'s 4x4x4 cell subdivision (evaluating 4 child boxes simultaneously per call), cutting live survey time by 3.0x to 3.8x with zero hand-written SIMD.
2. **Implement WASM Multi-Value SROA and Escape-Driven Arena Promotion (`toolchain/wasm/src/sroa.rs`, `toolchain/wasm/src/func.rs`).**
   - Stop placing small aggregates (`<= 32 B`, such as `Interval`, `Box3`, `Affine1`, `Ray`, `(f32, vec3)`) on the linear-memory shadow stack (`toolchain/wasm/src/lib.rs`).
   - Promote non-escaping small structs and tuples into WASM scalar/v128 locals and return them directly via WebAssembly multi-value returns (`--enable-multivalue`), eliminating shadow-stack loads, stores, and `memory.copy` calls.
   - Run intra-procedural escape analysis on temporary `Vec` and scratch allocations in `survey` and `Store` initialization, promoting non-escaping buffers into a reusable reset-on-exit scratch arena so WASM linear memory stays `<= 64 MiB`.
3. **Pre-Bake Static Kind Artifacts at Build Time (`toolchain/driver/src/consts.rs`, `lib/engine/march/store.wrela`).**
   - Compute static Kinds' survey trees (including Phase 4 Quadric Nodes), pre-optimized Tape v2 bytecode (Phase 3), and build-time inertial moments (Phase 4) inside content-cached `consts` cooks.
   - Stream compact pre-baked Kind blobs straight into GPU buffers and OPFS cache, cutting browser cold startup survey time to ~0 ms.

### Done when

Live `SCENE 1` CPU survey drops from `8.8 s` to `<= 2.5 s` via `simd4`, pre-baked browser boot runs survey in `<= 20 ms`, WASM binary size shrinks via shadow-stack removal, steady-state WASM linear memory holds `<= 64 MiB`, and all 99+ Wrela CPU tests pass bit-identically.

---

## 17. Phase 10: deterministic MMO compiler superpowers and full dimensional unit inference

Goal: use Wrela's deterministic effect system, field-dependence analysis, and numeric ranges to synthesize bug-free MMO networking, minimal rollback snapshots, and sound physical unit checks directly in the compiler.

### Check first

1. Add a round-trip property test suite for simulation state serialization verifying `decode(encode(prev, next)) == next` within declared physical tolerances across 10,000 random simulation ticks.
2. Add a negative test suite in `toolchain/tests/` confirming that dimensional mismatches across variables, struct fields, and generic helper functions fail at compile time with clear `E0305` diagnostics.

### Work

1. **Implement Compiler-Derived Network Delta Codecs (`std::derive::delta_codec`, `toolchain/ir/src/derive/delta.rs`).**
   - Given any `@deterministic` state struct and its tick function, analyze `field_deps.rs` and `ValueFacts` (`IntRange`, `FloatDomain`, enum cardinality) to synthesize a minimal bitstream delta encoder and decoder:
     - Emit hierarchical dirty-field bitmasks so unchanged sub-structs cost 1 bit.
     - Quantize range-bounded floats automatically to the exact bit width implied by `(range, physical_tolerance)` (for example, a coordinate in `[-512m, 512m]` at `1 mm` precision packs into 20 bits automatically).
     - Guarantee bit-identical codec layout between client WASM (`game.wasm`) and authoritative server WASM (`server/game.wasm`) under the shared `pair_id`.
2. **Implement Compiler-Derived Minimal Rollback Checkpoints (`std::derive::rollback_diff`, `toolchain/ir/src/derive/rollback.rs`).**
   - Analyze mutated places in `@deterministic` tick functions using `field_deps.rs` and `sema/effects.rs`.
   - Synthesize compact, zero-allocation state snapshot and restore routines covering strictly the mutated fields of active entities, powering smooth client-side prediction and instant URL duel replay seeking.
3. **Upgrade `toolchain/sema/src/check/units.rs` to Full Erased Polymorphic Dimensional Inference.**
   - Extend dimensional exponents `[L, M, T, Theta, I]` (length, mass, time, temperature, current—covering mechanics, optics, thermal conduction, and electrical strokes in `docs/plans/samples-engine.md`) from literals alone to variables, struct fields, and functions.
   - Infer dimensional constraints across assignments, calls, and generics via unification during type checking, then erase dimensions completely before lowering (zero runtime cost, zero IR overhead).
   - Keep bare dimensionless literals polymorphic so existing ergonomic code stays clean while any mismatched physical quantity (mixing `m` with `s`, `J` with `W`, `K` with `Pa`) fails immediately at compile time.

### Done when

Duel and world simulation state deltas pack at least 4x smaller than raw structs with zero hand-written bitpacking code, client/server `pair_id` codec round-trips pass 100% of fuzz tests, and full dimensional unit inference catches variable-level mismatches across `lib/` and `game/` with zero false positives.

---

## 18. Phase 11: translation validation, differential fuzzing, and Lean 4 proof bridge

Goal: prove that every compiler optimization and mathematical derivation in Phases 0 through 10 is sound, preventing silent miscompilations from ever reaching the game.

### Check first

1. Build an IR reference interpreter (`toolchain/ir/src/eval.rs`) that executes both unoptimized and optimized Structured SSA IR directly in Rust with exact IEEE-754, subnormal-flush, and NaN tracking.
2. Add a CLI entry point `wrela verify-opt` wired into `cargo test` and background `tools/soak`.

### Work

1. **Build Automated Translation Validation (`toolchain/ir/src/verify_opt.rs`).**
   - For every compiler pass (Structured SSA `promote_to_ssa`, E-Graph extraction, Tape v2 compiler, Cell Tape pruning, `ray_lift`, Multi-Rate hoisting, `f16` precision narrowing, Compute Pass Fusion, Layout Synthesis, `simd4`):
     - Snapshot pre-pass IR and post-pass IR on a corpus of unit kernels and real `game/` functions.
     - Run structured random + corner-case + boundary + NaN + `-0.0` + subnormal inputs through `ir::eval` on both versions and assert exact equality (for `@strict` / exact passes) or certified error-bound containment (for relaxed / `f16` / enclosure passes).
   - Check that every derived `interval`, `affine_form`, `taylor2`, and `lipschitz` enclosure strictly contains every sampled point evaluation under the target rounding mode.
2. **Build Cross-Target Differential Fuzzing (IR vs Tape v2 vs WGSL vs WASM).**
   - Generate random valid field/math IR programs (combinations of primitives, transforms, `smin`, branches, bounded loops, noise, and finishes).
   - Execute each generated program across four targets: `ir::eval` reference, Tape v2 on headless `wgpu`, direct WGSL on headless `wgpu`, and `wasmtime` WASM (`simd` and `simd4`).
   - Fail immediately with a minimized counterexample IR snippet if any pair diverges past target rounding bounds.
3. **Build the Lean 4 Proof Bridge (`toolchain/ir/src/lean_export.rs`, `theory/Theory/Compiler/`).**
   - Export the compiler's E-Graph rewrite rule schemas, `ValueFacts` interval transfer functions, and `taylor2` composition lemmas as generated Lean 4 theorem stubs inside `theory/Theory/Compiler/`.
   - Keep `theory/` outside the runtime build (`theory/README.md`), using it as the formal proof workshop where every new rewrite rule or enclosure rule is machine-checked before landing in `toolchain/ir`.

### Done when

`wrela verify-opt` runs on every optimization pass with zero failures, cross-target differential fuzzing passes 100,000 generated field programs across IR, Tape v2, WGSL, and WASM without a single mismatch, and every E-Graph and Taylor Model rule schema has a matching proof obligation in `theory/Theory/Compiler/`.

---

## 19. Excluded items

- **Adding LLVM, Cranelift codegen inside `wrela`, or Naga codegen as a shader backend.** Excluded. Hand-rolled `wrela_ir -> WGSL`, `Tape v2`, and `WASM` keep compile times sub-second, bundle sizes tiny, and full mathematical control inside the toolchain.
- **Re-introducing native Metal MSL or Vulkan SPIR-V backends.** Excluded. WebGPU and WGSL remain the single GPU target (`AGENTS.md`, `docs/plans/webgpu-native.md`).
- **Per-Kind WGSL pipeline specialization.** Excluded. Pipeline count stays `O(1)` in open-world Kind count; all per-Kind and per-Cell specialization lives in `Tape v2` bytecode and `Quadric Node` data.
- **Unchecked unsafe fast-math flags on `@strict` or `@deterministic` code.** Excluded. Determinism and lockstep replay parity take priority over relaxed shortcuts.
- **Unbounded compile-time search or multi-second autotuning inside `tools/w check`.** Excluded. Every E-Graph, scheduling, and fusion pass enforces strict deterministic fuel caps so warm `tools/w check` stays at 200 ms or less.

## 20. Risks

| Risk | Mitigation |
| --- | --- |
| Structured SSA migration touches every pass in `toolchain/ir` and causes regressions | Migrate incrementally behind `verify.rs` strict invariants, keep a working bridge from lowering, and run all 99+ Wrela tests + GPU judges after each sub-step. |
| E-Graph saturation slows incremental builds or spikes daemon RAM past 750 MiB | Restrict saturation to pure expression DAGs, enforce hard fuel caps (`MAX_ENODES = 4096`, `MAX_ITERS = 6`), and cache per-function optimized IR by content hash. |
| Tape v2 superinstructions grow `store_core.wgsl` size and hurt cold browser compile time | Limit superinstructions to the top 10 to 12 field subgraphs measured across `game/`, share helper functions once via IR module merging, and enforce the `<= 2.0 s` cold Chrome compile gate. |
| `var<private>` register arrays in `tape_64`/`tape_128` spill on Windows Chrome D3D12 (DXC) | Route 90%+ of Kinds into `tape_32` (vector-local unrolled registers, zero dynamic array indexing) via Sethi-Ullman scheduling + per-cell pruning, and track D3D12 timings in `tools/soak`. |
| 2nd-order Taylor Model remainder bounds widen too loosely across `smin` or `value_noise` | Prove exact composition lemmas in Lean 4 (`theory/Theory/Taylor/`) first, run Phase 2's enclosure-tightness E-Graph pass beforehand, and fall back seamlessly to standard bricks wherever `e > err_budget`. |
| Compute pass fusion increases register pressure and lowers GPU occupancy | Gate every fusion decision on `wrela-sim` occupancy and predicted `(GPU x Browser)` frame time; reject any fusion that crosses an occupancy cliff or WebGPU core binding limit. |
| Mixed-precision `f16` or 2x2 quad coarsening introduces visible color banding or shimmer | Drive both strictly from backward error-budget proofs and Lipschitz bounds; require `tools/gate` visual judges (`still`, `light`, `samples`, `audit`) to pass with zero loosened marks. |
| Automatic binding slabbing or AoSoA layout synthesis complicates shader debugging | Emit human-readable WGSL comments mapping slab offsets back to original Wrela field names in debug builds and preserve full source-span mapping through `Stmt::At`. |
