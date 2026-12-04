# Plan: frontier compiler, multi-algebra Tape VM, adaptive Bernstein surrogates, 4D space-time fields, and certified superoptimization

Status: proposed master plan on `t3/cutting-edge-compiler-ideas`, aligned with commit `faa3381` (Structured SSA, Tape v2 library, Taylor2/RayJet/Simd4/SROA wiring baseline). This plan finishes end-to-end wiring of the `faa3381` baseline and then pushes the Wrela compiler and Tape VM to first-principles limits across twelve ordered phases while preserving the single WGSL/WebGPU 1.0 core path and `O(1)` pipeline architecture.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

This plan states what to build, how to measure each phase, and when each phase is complete. Commit messages hold before and after measurements from the same machine (`AGENTS.md`).

## 1. Purpose

Agents write the entire toolchain, engine, and game (`AGENTS.md`). The quality, speed, and expressive power of the game depend directly on the compiler and proof system.

Commit `faa3381` established a rare compiler baseline across `toolchain/`, `lib/`, `game/`, and `theory/`:

1. **Structured SSA IR and mathematical derivations exist.** `toolchain/ir` contains Structured SSA, `ValueFacts`, fuel-bounded dual-cost E-Graphs, 2nd-order Taylor Models, reverse-mode AD, 1D ray jets, 7-rate lifting, whole-kernel `f16` precision synthesis, `wrela-sim` scheduling oracles, cross-boundary AoSoA/bitpacking, 4-wide `simd4`, MMO delta/rollback synthesis, and a Lean 4 proof bridge.
2. **Core runtime wiring started in `faa3381`.** WASM multi-value SROA and compacted helper stacks lowered `SCENE 21` live WASM memory from `198.6 MiB` to `104.1 MiB`. `std::derive::{simd4, ray_jet}`, `RayJet`, `Quadric3`, `pack_bindings`, `PrebakedKind` codecs, `lib/std/pack.wrela`, `lib/std/tick.wrela`, and `game/rules/caster.wrela` are now active.
3. **Large gains remain unharvested.** `SCENE 21` still compiles `116` pipelines, uses `345 / 350 MiB` VRAM, runs `4.2 ms` on `wrela-sim` `m4_air` (`13.0 ms` on `handheld`), and expands tapes on the CPU in `lib/engine/march/store/tape.wrela`. Several passes in `toolchain/ir/` (`tape/`, `rev_ad.rs`, `proofs.rs`, `fuse_passes.rs`, `layout_opt.rs`, `bitpack.rs`) and helpers in `lib/engine/march/` (`fit_quadric3`, `march_convex_jet`) are not yet connected to the primary frame loop.
4. **Tapes are severely underutilized.** Today a Tape runs only scalar point evaluation as a fallback for `O(1)` pipeline invariance. From first principles, a Tape is a first-class, content-addressed, GPU-resident algebraic program where code is data across GPU, CPU, disk, and network.
5. **The Engine and the World separate cleanly at the Tape boundary.** The fixed Engine (transport, spatial indexing, memory management, rasterizer, ray-marcher loop, lighting/GI integrator, upscaler, network framing, UI, and the 7-Algebra Tape VM) compiles once into immutable WGSL and thin WASM. Everything that exists or happens inside the World—static geometry, materials, parametric animated bodies, creatures, spells, live destruction, sky/weather/media, force fields, seasonal material reactions, and procedural audio—executes as content-addressed Tapes. New biomes, creatures, spells, and three-month seasons (`docs/lore.md`) stream live from the server as kilobytes of certified Tapes with zero client binary updates and zero shader compilation stutter.

This plan harvests the remaining `faa3381` baseline wins first and then builds eleven frontier systems on top of them:

- **Phase 0 (Complete `faa3381` wiring):** Move `promote_to_ssa` ahead of legacy local passes, auto-dispatch `rev_ad`, activate `@id(k) override` pipeline collapsing, wire real pass fusion and layout/bitpacking transforms, activate `Quadric3` and `march_convex_jet` in `box_fs`/`sun_through`, and load build-time `PrebakedKindArtifact` cooks.
- **Phase 1 (Tape ISA v3 hardware VM):** Build a lockstep warp-binned, accumulator-hybrid, 4-wide packet, zero-spill Tape v3 VM with `CALL_SUBTAPE` content-addressed sharing.
- **Phase 2 (Multi-algebra Tape VM):** Execute one compact Tape v3 buffer under seven universal `O(1)` mathematical interpreters (point, reverse-mode adjoint gradient, 1D ray-jet, GPU interval/affine, 4-wide SIMD packet, time dual, and scale-space filtered).
- **Phase 3 (Automatic ISA synthesis and algebraic BVH inside Tapes):** Mine recurring `game/` IR subgraphs to synthesize optimal superinstructions automatically, compile associative CSG `min`/`smin` clusters into an `O(log N)` SAH BVH inside Tape v3, and run cell-local E-Graph re-saturation per survey box.
- **Phase 4 (Adaptive degree-3 Bernstein/Chebyshev surrogates and Bézier clipping):** Replace 70% to 85% of voxel bricks with certified adaptive-degree (`d in {1, 2, 3}`) Bernstein polynomial nodes intersected analytically along rays with exact `C^inf` normals.
- **Phase 5 (GPU-resident Tape algebra, live destruction, and tracing-JIT specialization):** Splice and compose Cell Tapes directly on the GPU for infinite-resolution destruction, optimize Tape constants via GPU backprop for automatic LODs, and trace-specialize hot visible cells.
- **Phase 6 (Sub-200 us in-WASM live spell JIT, zero-knowledge MMO Tape streaming, and seasonal reaction Tapes):** Embed a tiny deterministic Tape v3 compiler + safety certifier in game WASM to compile player-spoken spells and duel parries live, express seasonal material reactions as pure state-transition Tapes, and stream constant-folded world and spell Tapes from the server without leaking the secret season seed (`docs/lore.md` §3).
- **Phase 7 (4D space-time field compilation and parametric body Tapes):** Factor diffeomorphic domain warps from topology changes so animated bodies and creatures execute as immutable parametric Tapes `f(p, pose[])` reusing rest-space bricks, derive exact analytical implicit surface velocities for zero-ghosting temporal reprojection, and synthesize zero-tunneling 4D continuous collision detection.
- **Phase 8 (2nd-order differential geometry and automatic implicit differentiation):** Derive Hessians and Weingarten principal curvatures `(k1, k2)` for exact specular anti-aliasing and caustic focusing, and apply the Implicit Function Theorem as a compiler pass for `O(1)`-memory gradients through ray marching, IK, and physics equilibria.
- **Phase 9 (Symbolic scale-space compilation and analytic control-variate light transport):** Synthesize multiscale `(macro_sdf, subpixel_opacity + SGGX NDF)` fields automatically, integrate polynomial surrogates analytically as zero-variance Monte Carlo control variates, and integrate heterogeneous media optical depth in closed form.
- **Phase 10 (Universal non-geometry Tapes):** Execute sky/weather/media, physics/thermal force fields (with automatic CFL timesteps), procedural modal audio (`AudioWorklet` SIMD), and spectral-norm Lipschitz-certified hybrid micro-neural residual fields (`MAT4_ACT`) on the same Tape v3 VM, completing the Immutable Engine / 100% Tape World boundary.
- **Phase 11 (Whole-frame VRAM coloring, stability superoptimization, refinement types, and proof-carrying compilation):** Add 2D lifetime-graph VRAM aliasing, divergence-driven warp compaction, numerical-stability E-Graph rewrites with `wrela-sim` DAG extraction, erased refinement types with causal light-cone MMO culling, 4-target real hardware differential fuzzing with `ddmin` shrinking, and machine-checked IEEE-rounded Lean 4 proof certificates.

## 2. Targets

All targets hold on desktop Chrome, Safari, and Firefox, on the headless native WebGPU test host (`tools/w check`), and on strict core mode (`--webgpu-core-only`). Baseline numbers come from commit `faa3381` on `pop-os`.

### Frame, pipeline, and Tape VM performance

| Subject | Baseline (`faa3381`) | Target |
| --- | --- | --- |
| `SCENE 21` (`640x360`, `wrela-sim` `m4_air`) | 4.2 ms (237 fps) | 1.4 ms or less (700+ fps) |
| `SCENE 21` (`640x360`, `wrela-sim` `handheld`) | 13.0 ms (77 fps) | 5.0 ms or less (200+ fps) |
| `SCENE 21` (`640x360`, `wrela-sim` `rtx4060`) | 3.1 ms (327 fps) | 1.1 ms or less (900+ fps) |
| `SCENE 21` (`2560x1664` `SCALE=2`, base M4 Air WebGPU) | ~18 ms est. | 8.0 ms or less (120+ fps) |
| Total WGSL pipelines (`SCENE 21` / `SCENE 20`) | 116 / 110 (`O(1)`) | 40 or fewer (`O(1)` in Kind count) |
| Total GPU passes per frame (`SCENE 21`) | ~90 passes | 40 passes or fewer |
| Tape VM throughput vs native specialized WGSL | ~25% to 40% | 85% to 95% (warp-binned + accumulator + 4-wide packet) |
| Complex composite Kind evaluation scaling (`N` parts) | `O(N)` linear tape | `O(log N)` via Tape SAH BVH + cell-local E-Graph collapse |
| Live spell sentence compile to certified GPU Tape | Not supported | 200 us or less in WASM (`<= 1,200 B` network payload) |
| New season biomes, creatures, spells, and material reactions | Requires client rebuild | 0 client binary updates and 0 new WebGPU pipelines (100% streamed Tapes) |

### Memory, bricks, and rendering quality

| Subject | Baseline (`faa3381`) | Target |
| --- | --- | --- |
| Brick atlas count on smooth/curved scenes | 100% 8x8x8 bricks | 70% to 85% fewer bricks via Bernstein degree-1/2/3 surrogates |
| `SCENE 21` GPU VRAM (live / peak) | 345 / 350 MiB | 160 / 180 MiB or less (Bernstein + VRAM lifetime coloring) |
| `SCENE 21` live WASM linear memory | 104.1 MiB | 56 MiB or less (pre-baked Kinds + arena promotion) |
| Heterogeneous volumetric optical-depth evals per ray | 32 to 64 march steps | 2 to 4 analytic quadratic segments (`<= 1e-3` error) |
| Monte Carlo radiance/shadow estimator variance | 1.0x baseline | 100x or greater reduction via Taylor/Bernstein control variates |
| Temporal reprojection ghosting on deforming/melting fields | Approximate/none | Zero ghosting via exact level-set velocity `v(p)` |
| Visual judges (`samples`, `still`, `bodies`, `far`, `light`, `upscale`, `audit`) | All pass, 0 holes, 0 NaNs | All pass, 0 holes, 0 NaNs, zero precision regressions |

### Compiler devloop and formal soundness

| Subject | Baseline (`faa3381`) | Target |
| --- | --- | --- |
| Warm `tools/w check` latency | 140 ms | 200 ms or less (zero regression) |
| Warm `wrela daemon` + `wrela-host --serve` RSS | <= 750 MiB | 750 MiB or less (zero regression) |
| Cross-target differential verification (`wrela verify-opt`) | IR vs IR only | 4-target real execution (IR, `wgpu` WGSL, `wgpu` Tape v3, `wasmtime`) |
| Lean 4 compiler proof suite (`theory/Theory/`) | 6544 jobs, 0 sorry | 100% of E-Graph, Bernstein, Motion, and IEEE-rounded enclosure rules proven with 0 sorry |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Immutable Engine | The fixed compiled WGSL and WASM runtime that owns transport, spatial indexing, VRAM/WASM memory management, lighting/upscaling passes, IO/UI, and the Tape v3 VM. |
| Tape World | All game content and physical rules expressed as content-addressed Tapes: geometry, materials, parametric bodies, spells, destruction, sky/media, force fields, material reactions, and procedural audio. |
| Reaction Tape | A pure, deterministic state-transition Tape `(matter_a, matter_b, energy) -> (d_temp, d_phase, new_matter, force)` defining physical and magical matter interactions for a season. |
| Tape v3 | The 64-bit accumulator-hybrid, warp-binned, subroutine-capable World-State ISA executed by universal `O(1)` GPU and CPU interpreters. |
| Symmetry Opcode | A domain-native Tape v3 coordinate instruction (`FOLD_SYMM`, `MOD_CELL`, `MOD_POLAR`) that folds or tiles space in one op and emits a cell ID for unique per-instance wear or variation. |
| Scale Slice | A physical feature-size threshold (`SKIP_IF_SCALE_LT(lambda)`) inside a Tape so coarse queries (GI, collision, distant silhouettes) skip fine detail automatically from the same bytecode. |
| World Merkle DAG | An immutable content-addressed graph of SHA-256 Tape nodes linking base terrain to timestamped destruction and spell splices for minimal delta sync and local GPU Echoes (`docs/lore.md` §2). |
| Ward Mask | A VM-enforced capability guard (`MASK_OUTSIDE_WARD`) preventing any spell or reaction Tape from mutating matter inside a living caster's true-name ward (`docs/lore.md` §2). |
| Accumulator Hybrid | A Tape register architecture where three hardware-pinned registers (`acc`, `tos`, `nos`) satisfy most operands without dynamic register-array indexing. |
| Subtape | A content-addressed, SHA-256-deduplicated bytecode subroutine invoked via `CALL_SUBTAPE` from multiple Kind or Cell Tapes. |
| Multi-Algebra VM | A fixed set of universal interpreters that execute one unchanged Tape v3 buffer under different value domains (scalar, adjoint, ray-jet, interval, affine, SIMD packet, dual, filtered). |
| Tape BVH | A Surface-Area-Heuristic bounding volume hierarchy compiled directly from associative SDF `min`/`smin` IR clusters into `SKIP_IF` Tape jumps. |
| Bernstein Surrogate | A 3D tensor-product polynomial of degree `d in {1, 2, 3}` in Bernstein basis over `[0, 1]^3`, paired with a certified `L_inf` remainder `e`. |
| Bézier Clipping | An exact root-finding algorithm that uses the convex-hull property of 1D Bernstein polynomials to shrink the ray parameter interval `[t0, t1]` quadratically. |
| Warp Binning | A 1-pass `var<workgroup>` counting sort that groups active pixels or rays by `(tape_id, cell_tape_id)` so every lane in a warp runs the same instruction stream in lockstep. |
| Zero-Knowledge Spell Tape | A constant-folded Tape v3 blob compiled on the authoritative server from secret season vocabulary constants and a player sentence, hiding the secret seed while delivering exact local physics and rendering. |
| Diffeomorphic Warp | A smooth invertible coordinate map `p' = Phi(p, q)` separated from intrinsic topology changes so rest-space geometry caches remain valid under deformation. |
| Implicit Velocity | The exact 3D velocity `v(p) = -(df/dt) / ||grad f||^2 * grad f` of a moving or morphing zero level set `f(p, t) = 0`. |
| Implicit Function Pass | A compiler AD transform that differentiates a root or equilibrium `F(x*, theta) = 0` directly via `dx*/dtheta = -(dF/dx)^-1 * (dF/dtheta)` without differentiating through solver iterations. |
| Weingarten Curvature | The exact principal curvatures `(k1, k2)` computed from `(grad f, H_f)` restricted to the tangent plane of the level set `f(p) = 0`. |
| Analytic Control Variate | A polynomial surrogate `P` integrated analytically in closed form so Monte Carlo integration samples only the tiny bounded residual `g - P`. |
| Stability Cost Model | An E-Graph extraction objective that minimizes floating-point condition number and catastrophic cancellation over proven `ValueFacts` domains. |
| Refinement Type | An erased compile-time type predicate (`Eikonal`, `Convex`, `UnitNorm`, `Finite`, `InRange`) proven by `ValueFacts` and `proofs.rs` across function boundaries. |
| Causal Light-Cone | The statically proven maximum spatial propagation radius of a `@deterministic` simulation entity or spell over `N` ticks. |

## 4. Rules

Obey `AGENTS.md` and `docs/plans/compiler-architecture.md` §4 in every phase. These additional rules apply to all phases of this plan:

1. **Preserve the three layers.** Nothing in `toolchain/` names a scene, creature, spell, or material by game identity. Every compiler pass operates strictly on general IR, type, effect, and cost properties.
2. **Keep one GPU target and one draw path.** Emit standard W3C WGSL only. Pass `--webgpu-core-only` (`8` storage buffers, `16` sampled textures, `4` storage textures, `32 B` color attachments, zero required optional features) in every phase.
3. **Hold `O(1)` pipeline invariance.** Pipeline count stays `O(1)` in Kind count and live spell count. All per-Kind, per-Cell, and per-Spell specialization lives in Tape v3 bytecode, Subtapes, and Bernstein Surrogate buffers.
4. **Build the check first.** Add the numeric benchmark, soundness stress test, or Lean 4 theorem before modifying compiler or engine code. Record exact before and after measurements from the same machine in the commit message.
5. **Realize every phase through the whole stack before calling it done.** A phase is not complete when its Rust library module and unit tests pass. Every phase must be wired end-to-end through `toolchain/` (sema, lower, ir, driver, shader/wasm), `lib/std/`, `lib/engine/`, and active `game/` scenes, and must move the live `SCENE` measurements (`tools/w check`, `tools/w perf`, `tools/w probe`, VRAM, WASM memory, or pipeline count) in the same phase. Do not leave standalone library passes or uncalled engine helpers behind for a later phase.
6. **Delete obsolete paths in the same commit.** When Tape v3 replaces CPU tape expansion, or Bernstein Surrogates generalize Quadric Nodes, or Multi-Algebra filtered interpretation replaces separate filtered tapes, remove the old path immediately.
7. **Protect the sub-second devloop.** Keep warm `tools/w check` at `200 ms` or less and warm daemon + host RSS at `750 MiB` or less. Bound every saturation, mining, BVH, and extraction pass with deterministic fuel caps.
8. **Keep `@strict` and `@deterministic` bit-exact.** Relaxed algebraic identities, `f16` narrowing, quad coarsening, and neural residual opcodes apply only outside `@strict` and `@deterministic` contracts unless explicitly IEEE-exact.
9. **Cite every outside method in `docs/citations.md`.** Add every published algorithm, paper, or specification in the same commit that implements it.
10. **Hold the Immutable Engine / Tape World boundary.** Keep fixed transport, spatial indexing, memory allocators, outer ray-march and lighting loops, network framing, and UI in compiled WGSL and WASM. Express all world geometry, animated bodies, spells, destruction edits, sky/media, force fields, seasonal material reactions, and procedural audio as safety-certified Tapes.

## 5. Architecture overview

The frontier compiler enforces a strict split between the **Immutable Engine** (fixed WGSL + fixed WASM plumbing) and the **100% Tape World** (all content and physical/magical rules as content-addressed Tapes):

```text
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  IMMUTABLE ENGINE  (Compiled ONCE: <= 6 WGSL modules + thin WASM)       │
  │  • Transport, spatial indexing, VRAM/WASM allocators, rasterizer,       │
  │    ray-marcher, light/GI/upscaler, rollback/net/UI, 7-Algebra Tape VM   │
  └──────────────────────────────────┬──────────────────────────────────────┘
                                     │ executes content-addressed Tapes
                                     ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  100% TAPE WORLD  (Streamed SHA-256 Data: 300 B – 4 KiB per Tape)       │
  │  • Static Kinds & Cell Tapes      • Parametric 4D Bodies & Creatures    │
  │  • Live Spells, Parries & Edits   • Seasonal Material-Reaction Tapes    │
  │  • Sky, Weather, Media & Forces   • Procedural Modal Audio Tapes        │
  └─────────────────────────────────────────────────────────────────────────┘

  Wrela Source (.wrela) + Runtime Spell / Reaction AST (docs/lore.md)
        │
        ▼
  syntax ──► sema (effects, borrowck, 5-axis SI units, erased Refinement Types)
        │
        ▼
  lower (MIR -> Structured SSA IR, SSA-first opt order, zero LocalId merges)
        │
        ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  toolchain/ir (Certified Mathematical & Whole-Frame Compiler)           │
  │                                                                         │
  │  1. ValueFacts Lattice (Rate, Divergence, Range, KnownBits, Shape)      │
  │  2. 3-Cost E-Graph (Execution | Enclosure | Numerical Stability)        │
  │     + wrela-sim DAG/Occupancy Extractor + Lean 4 Proof Certificates     │
  │  3. Symbolic Geometry & Calculus Derivations (derive/*):                │
  │     • Adaptive Degree-1/2/3 Bernstein Surrogates + Bézier Clipping      │
  │     • 4D Space-Time Warp Factorization, Implicit Velocity & CCD4        │
  │     • Reverse-Mode AD, Weingarten Hessians, & Implicit Function AD      │
  │     • Multiscale (Macro SDF + SGGX) & Analytic Control Variates         │
  │     • 4-Wide SPMD SIMD (simd4), MMO Delta/Rollback, Causal Light-Cones  │
  │  4. Whole-Frame Synthesis (wrela-sim closed loop):                      │
  │     • Compute Pass Fusion + Workgroup Halo Tiling + Override Collapse   │
  │     • 2D Lifetime-Graph VRAM Aliasing + Divergence Warp Compaction      │
  │     • Cross-Boundary AoSoA/Bitpacking + Automatic Binding Slabbing      │
  └──────────┬───────────────────────────┬───────────────────────┬──────────┘
             │                           │                       │
             ▼                           ▼                       ▼
     IR-Merged WGSL              Tape v3 Stack            WASM SIMD + JIT
  (<= 40 O(1) pipelines,   (64-bit acc/tos hybrid,     (Multi-value SROA,
   <= 6 modules, f16/f32,   PGO-mined superinstructions, simd4, AudioWorklet
   VRAM-aliased heaps,      SAH BVH + CALL_SUBTAPE,      Tape VM, <= 60 KiB
   warp-binned lockstep)    Cell-local E-Graph collapse, Live Spell JIT)
                            GPU live splicing + 7 Algebras)
             │                           │                       │
             └───────────────────────────┴───────────────────────┘
                                         │
                                         ▼
           4-Target Differential Fuzzer (IR vs wgpu WGSL vs wgpu Tape
           vs wasmtime WASM) + ddmin Shrinker + Lean 4 Certified Rules
```

## 6. Phase order

Each phase delivers measurable value on its own and builds directly on the previous phase. By Rule 5, no phase is done until its feature runs end-to-end through `toolchain/`, `lib/`, and active `game/` scenes and moves live `SCENE` benchmarks in the same phase.

| Phase | Title | Main crates and files | Primary win |
| --- | --- | --- | --- |
| 0 | Complete `faa3381` end-to-end wiring | `toolchain/ir/src/opt.rs`, `derive/mod.rs`, `driver/src/build.rs`, `lower/`, `lib/engine/march/` | Harvest 2x speedup, `<= 55p`, `<= 50` passes, active Quadrics/RayJets/Prebake |
| 1 | Tape ISA v3 hardware VM | `toolchain/ir/src/tape/`, `lib/engine/march/store/tape.wrela` | 85%–95% native WGSL speed; zero scratch spills; warp-binned lockstep; `CALL_SUBTAPE` |
| 2 | Multi-algebra Tape VM (7 interpreters) | `lib/engine/march/store/tape.wrela`, `lib/std/stage.wrela`, `toolchain/ir/src/tape/` | One Tape buffer for eval, exact AD grad, ray-jet, GPU survey, 4-wide packet, velocity, AA |
| 3 | PGO ISA synthesis and Tape SAH BVH | `toolchain/ir/src/tape/isa_mine.rs`, `bvh.rs`, `toolchain/ir/src/egraph.rs` | Compiler-mined superinstructions; `O(log N)` composite Kinds; cell-local E-Graph collapse |
| 4 | Degree-3 Bernstein surrogates and Bézier clipping | `theory/Theory/Bernstein/`, `toolchain/ir/src/derive/bernstein.rs`, `lib/engine/march/` | Cut 70%–85% of voxel bricks; exact analytical cubics with `C^inf` normals |
| 5 | GPU Tape algebra, live splicing, and tracing JIT | `lib/engine/march/store/splice.wrela`, `lib/engine/march/store/tape.wrela` | Infinite-resolution GPU destruction; GPU backprop LODs; hot-cell trace specialization |
| 6 | In-WASM live spell JIT, ZK streaming, and Reaction Tapes | `toolchain/tape-jit/`, `game/rules/`, `lib/std/net.wrela` | `<= 200 us` live spells; `<= 1.2 KB` ZK packets; zero-patch seasonal chemistry |
| 7 | 4D space-time compilation and parametric body Tapes | `theory/Theory/Motion/`, `toolchain/ir/src/derive/spacetime.rs`, `lib/engine/march/` | Immutable parametric creature Tapes; exact implicit velocity; zero-tunneling CCD |
| 8 | Weingarten Hessians and Implicit Function AD | `toolchain/ir/src/derive/hessian.rs`, `implicit_ad.rs`, `lib/engine/march/` | Exact curvature specular AA and caustics; `O(1)`-memory solver/ray-march gradients |
| 9 | Multiscale SGGX and analytic control variates | `toolchain/ir/src/derive/multiscale.rs`, `control_variate.rs`, `lib/engine/matter/medium.wrela` | Sub-pixel SDF-to-SGGX AA; 100x+ MC variance drop; 2–4 step heterogeneous media |
| 10 | Universal non-geometry Tapes (sky, physics, audio, neural) | `lib/engine/matter/`, `lib/std/audio.wrela`, `toolchain/ir/src/tape/` | 100% Tape World boundary: sky/media, CFL force Tapes, SIMD audio, `MAT4_ACT` hybrids |
| 11 | VRAM coloring, stability superopt, refinements, 4-target fuzz | `toolchain/ir/src/{vram_alias,egraph,verify_opt,lean_export}.rs`, `toolchain/sema/` | `-30%` peak VRAM; Herbie stability -> more `f16`; refinement types; 4-target proof soundness |

---

## 7. Phase 0: complete end-to-end wiring of the `faa3381` baseline

Goal: connect every compiler pass and engine primitive already built in commits `6aae408`..`faa3381` into the live build and frame loop before adding new frontier systems.

### Check first

1. Record exact `faa3381` baseline numbers on `SCENE 1`, `SCENE 10`, `SCENE 13`, `SCENE 16`, `SCENE 20`, and `SCENE 21`: pipeline count (`116p`), pass count (`~90`), VRAM (`345 / 350 MiB`), WASM linear memory (`104.1 MiB`), CPU survey time, `tools/w perf` per-pass GPU timings, and 9-GPU `wrela-sim` predictions.
2. Add end-to-end assertions in `toolchain/tests/` verifying that `@id(k) override` collapsing, compute pass fusion, AoSoA/bitpacking rewrites, `rev_ad`, `Quadric3` intersections, and `PrebakedKindArtifact` loading execute on real engine kernels with zero visual drift (`PSNR >= 46 dB`).

### Work

1. **Make Structured SSA run first in GPU optimization (`toolchain/ir/src/opt.rs`).**
   - Move `ssa::promote_to_ssa` ahead of `const_fold`, `range_simplify`, `fold_constant_branches`, `cse`, and `if_convert` in `flatten_gpu_folded`.
   - Upgrade `const_fold`, `if_convert`, and `cse` to operate directly on `If::results` and `Loop::iter_args` without mutable-local fallbacks.
2. **Wire `rev_ad`, `proofs.rs`, `Quadric3`, and `march_convex_jet` into the primary engine paths (`toolchain/ir/src/derive/mod.rs`, `lib/engine/march/`, `lib/engine/matter/mass.wrela`).**
   - Dispatch `derive::value_and_gradient` automatically to `rev_ad` whenever the input has `>= 3` scalar components and the output is scalar `f32`.
   - Add a `QUADRIC` node tag to `lib/engine/march/survey.wrela` using `fit_quadric3` and intersect `QUADRIC` nodes analytically in `lib/engine/march/store/boxes.wrela` and `shadows.wrela`.
   - Call `march_convex_jet` on grazing rays and proven-convex kinds using `proofs::prove_convex` and `proofs::prove_exact_eikonal` (`L == 1`).
   - Compute static Kind inertial moments at build time via `proofs::compute_moments` and load them from `PrebakedKindArtifact` in `toolchain/driver/src/consts.rs` and `lib/engine/march/store/codec.wrela`.
3. **Wire `@id(k) override` collapsing, real compute pass fusion, and internal buffer layout synthesis (`toolchain/driver/src/build.rs`, `schedule_opt.rs`, `toolchain/lower/src/gpu.rs`).**
   - Collapse `PipelineKey::consts` scalar and boolean specializations into WGSL `@id(k) override` constants whenever bindings stay identical, reducing `SCENE 21` from `116p` to `<= 55p`.
   - Wire `schedule_opt::plan_frame_fusions` and `fuse_passes::fuse_compute_modules` into `driver/src/build.rs` to fuse eligible single-consumer compute pairs (`~90` passes to `<= 50` passes).
   - Apply `layout_opt` (hot/cold AoSoA) and `bitpack` to non-escaping internal `GpuBuffer<T>` structs instead of reporting savings only.

### Done when

All Phase 0 passes execute in the live build and frame loop across `toolchain/`, `lib/engine/`, and `game/` with zero uncalled helpers. `SCENE 21` compiles `<= 55` pipelines, runs `<= 50` GPU passes, lowers `wrela-sim` `m4_air` below `2.5 ms` and `handheld` below `8.5 ms`, cuts VRAM by at least `25%`, lowers live WASM linear memory below `70 MiB`, passes all visual judges with `0` holes, and keeps warm `tools/w check <= 200 ms`.

---

## 8. Phase 1: Tape ISA v3 — lockstep warp-binned, accumulator-hybrid, zero-spill VM

Goal: make the universal `O(1)` Tape VM reach `85% to 95%` of native specialized WGSL speed by removing all four GPU interpreter bottlenecks: warp `switch` divergence, `var<private>` array spilling, fetch/decode overhead, and bytecode cache pressure.

### Check first

1. Build a micro-benchmark comparing native specialized WGSL vs Tape v2 vs Tape v3 on five representative `game/` Kinds (simple primitive, carved furniture, noisy terrain, multi-part creature, complex finish) reporting GPU microseconds, `wrela-sim` occupancy, L1 cache hit rate, and scratch spill bytes.
2. Verify bit-level agreement (`max_err <= 1e-5`, `0` NaNs) between Tape v3 and `ir::eval` across all Kinds in `SCENE 10`, `SCENE 13`, `SCENE 16`, `SCENE 20`, and `SCENE 21`.

### Work

1. **Replace runtime CPU tape expansion with build-time Tape v3 compilation (`toolchain/ir/src/tape/`, `lib/engine/march/store/tape.wrela`).**
   - Emit optimized 64-bit `vec2u` Tape v3 blobs directly from `toolchain/ir/src/tape/` inside `PrebakedKindArtifact`.
   - Delete the runtime CPU scalar tape expander and naive linear-scan allocator in `lib/engine/march/store/tape.wrela`.
2. **Ship the Accumulator-Hybrid Register File and Zero-Spill Hardware Tiers (`toolchain/ir/src/tape/mod.rs`, `lib/engine/march/store/tape.wrela`).**
   - Add three hardware-pinned registers (`acc`, `tos`, `nos`, both scalar and `vec3` lanes) to the Tape v3 ISA.
   - Upgrade the Sethi-Ullman scheduler to route tree-local temporaries through `acc`/`tos`/`nos` so at least `70%` of instructions require zero register-file indexing.
   - Unroll `tape_32` into eight local `vec4f` variables (`r0..r7`, zero array indexing, zero scratch spill) and add an `f16` local tier (`8 x vec4<f16>` = 64 registers in 256 B) when `shader-f16` is enabled and Phase 6 certifies precision safety.
3. **Add 1-pass `var<workgroup>` Warp Binning for Lockstep Execution (`lib/engine/march/store/finish.wrela`, `boxes.wrela`).**
   - Sort active pixels/rays inside each `8x8` or `16x16` tile by `(tape_id, cell_tape_id)` using a 1-pass `var<workgroup>` histogram and prefix sum.
   - Execute binned warps in lockstep so every lane shares the same `pc` and `opcode`, making `switch(op)` a uniform scalar branch and `tapes[pc]` a single uniform L1/constant broadcast.
4. **Add 4-Wide Packet Execution, Software Pipelining, `CALL_SUBTAPE`, Symmetry Opcodes, and Scale Slicing (`toolchain/ir/src/tape/`, `lib/engine/march/store/tape.wrela`).**
   - Add a 4-wide `vec4f` packet loop for brick baking (`store_stuff`) and 2×2 screen quads, amortizing instruction fetch and decode by `4x`.
   - Prefetch `next_word = tapes[pc + 1]` while executing `cur_word` to hide memory latency behind ALU.
   - Add `CALL_SUBTAPE(sub_off, sub_len, arg_base)` (non-recursive, max call depth `2` so static work bounds stay trivial) backed by a SHA-256 content-addressed subroutine table so shared noise, grain, wear, and primitive blocks fit inside `<= 64 KiB` of GPU L1/L2 cache.
   - Add domain-native **Symmetry and Repetition Opcodes** (`FOLD_SYMM` for reflection planes, `MOD_CELL` for bounded lattice repetition with `cell_id` output, `MOD_POLAR` for radial repetition with `sector_id` output) with exact analytical Lipschitz and interval rules, shrinking repeated architecture and crystals by `10x to 100x` while preserving unique per-cell wear.
   - Add **Semantic Scale Slicing (`SKIP_IF_SCALE_LT(lambda, jump_off)`)** so coarse queries (horizon silhouettes, collision hulls, coarse GI, shadow rays) skip instructions finer than their footprint `sigma` inside the exact same Tape, retiring the separate manual `coarse` vs `fine` distance tape pair in `KIND_TAPE_VECS`.

### Done when

Tape v3 executes end-to-end from build-time `toolchain/ir/src/tape/` through `PrebakedKindArtifact` into live GPU `store` and `finish_fs` passes across all `game/` scenes, and the old runtime CPU tape expander is deleted. Tape v3 runs within `85% to 95%` of native specialized WGSL on benchmark Kinds, `95%` or more of `finish_fs` Kinds run in zero-spill local tiers, Tape VRAM bytecode size drops by `6x` or more vs `faa3381`, `SCENE 21` `wrela-sim` `m4_air` drops below `1.9 ms`, and all visual judges pass.

---

## 9. Phase 2: multi-algebra Tape VM (one Tape, seven mathematical interpreters)

Goal: eliminate redundant derived Tape bytecode buffers and unlock GPU-side survey, exact Tape gradients, and ray-jet acceleration by executing one compact Tape v3 buffer under seven universal `O(1)` interpreters.

### Check first

1. Add a cross-algebra soundness test verifying that all seven interpreters executing the exact same Tape v3 blob agree with the corresponding compiled IR derivations (`eval`, `rev_ad`, `ray_jet`, `interval`, `affine_form`, `simd4`, `filtered`) within target rounding bounds on 10,000 random points and boxes.
2. Measure Tape buffer VRAM and GPU brick/survey time before and after removing separate derived filtered and gradient tapes.

### Work

1. **Implement the Seven Universal `O(1)` Tape v3 Interpreters (`lib/engine/march/store/tape.wrela`, `lib/std/stage.wrela`).**
   - **Algebra 1 — Point (`f32`):** standard scalar evaluation `f(p)`.
   - **Algebra 2 — In-Place Reverse-Mode Adjoint (`(f, grad f)`):** run the Tape forward into the register file, then walk `pc` backward from `op_len - 1` to `0` accumulating adjoint sensitivities. Produces exact analytical surface normals in `~2.2x` a single evaluation with zero finite-difference noise and zero extra bytecode.
   - **Algebra 3 — 1D Directional Ray-Jet (`(f, f', f'')`):** run `vec3f` jet registers along `(ro, rd)` to power `Step.tangent_step` and `Step.miss_ahead` on any taped or live-edited field.
   - **Algebra 4 — GPU Interval and Affine Enclosures (`vec2f` / `vec4f`):** evaluate sound box enclosures directly on the GPU over any `Box3`, unlocking GPU-side survey tree construction and dynamic empty-cell certification for destructible and spell-modified fields at `1000x` CPU speed.
   - **Algebra 5 — 4-Wide SIMD Packet (`vec4f` SoA):** evaluate 4 neighbor voxels or 4 coherent rays per invocation on both WGSL (`vec4f`) and WASM (`v128 f32x4`).
   - **Algebra 6 — Forward Time/Pose Dual (`(f, df/dt)`):** propagate a 1-lane tangent seed from tagged parameter inputs to compute exact analytical surface velocities on animated or morphing Tapes.
   - **Algebra 7 — Automatic Scale-Space Filtered (`(val, width)`):** propagate local footprint width directly through discontinuous opcodes (`STEP`, `FRACT`, `SMOOTHSTEP`, `NOISE3_FAST`, `FBM3_LOD`), removing the separate pre-derived `tape_filtered_sized` bytecode stream.
2. **Retire duplicate Tape streams (`lib/engine/march/store/tape.wrela`).**
   - Collapse separate fine/coarse distance tapes, filtered-substance tapes, and finite-difference evaluation paths onto the single scale-sliced canonical Kind/Cell Tape header so visual surfaces, shadows, GI proxies, and collision hulls stay mathematically identical at every scale.

### Done when

All seven interpreters run in live engine paths (`box_fs`, `shadows`, `finish_fs`, `store_stuff`, GPU survey, and temporal reprojection) with duplicate filtered/gradient tape streams deleted. All seven interpreters pass 10,000-sample equivalence checks against compiled IR derivations with zero violations, total Tape bytecode VRAM drops by an additional `40%` or more, GPU-side Tape interval survey classifies `100,000` boxes in `<= 2.0 ms`, and all visual judges pass unchanged.

---

## 10. Phase 3: profile-guided automatic ISA synthesis and compile-time algebraic BVH inside Tapes

Goal: let the compiler synthesize its own optimal Tape superinstructions from real `game/` workloads, turn `O(N)` composite Kinds into `O(log N)` tree-structured Tapes, and collapse per-cell Tapes via range-seeded E-Graph re-saturation.

### Check first

1. Add a benchmark over the 10 largest composite Kinds in `game/` measuring average executed Tape ops per sample before and after Tape BVH compilation and cell-local E-Graph collapse.
2. Verify via `wrela verify-opt` that every mined superinstruction and every BVH `SKIP_IF` bound preserves exact distance and zero holes across 100,000 stratified and boundary rays.

### Work

1. **Build Profile-Guided Automatic ISA Synthesis (`toolchain/ir/src/tape/isa_mine.rs`).**
   - Mine all pure field IR across the build for the top 16 frequent connected expression subgraphs ranked by `(frequency * wrela_sim_cost_saved)`.
   - Auto-generate both the Tape v3 peephole matcher table and the matching WGSL interpreter `case` bodies into one content-hashed generated module, keeping WGSL module size within the `<= 2.0 s` cold browser compile gate.
2. **Build Compile-Time Algebraic BVH Compilation Inside Tapes (`toolchain/ir/src/tape/bvh.rs`).**
   - Use the E-Graph to canonicalize associative and commutative `min` and `smin` clusters (plus bounded CSG `max(a, -b)` intersections).
   - Run `derive::interval` + `taylor2` + `proofs::convex` at build time to compute tight analytical bounding volumes (AABBs, spheres, convex half-spaces) for each child subgraph.
   - Construct a Surface-Area-Heuristic (SAH) binary/4-wide BVH over the pure math children and emit `SKIP_IF_GT` bounding-test headers directly into Tape v3 bytecode.
   - Under `enable subgroups;`, guard skips with `subgroupAll` so coherent warps jump cleanly with zero divergence.
3. **Upgrade Cell Tapes to Cell-Local E-Graph Re-Saturation (`toolchain/ir/src/tape/mod.rs`, `egraph.rs`).**
   - For each `Samples` cell in a Kind's survey tree, seed `ValueFacts` with the cell's exact `Box3` coordinate intervals.
   - Re-run bounded E-Graph saturation (`MAX_ENODES = 1024`, `MAX_ITERS = 4`) using those cell-local facts to collapse settled `abs`, `clamp`, `floor`, `step`, `min`/`max`, and `smin` expressions, and replace narrow-range transcendentals (`sin`, `cos`, `exp`) with certified low-degree minimax polynomials.
   - Deduplicate resulting Cell Tapes by SHA-256 content hash.

### Done when

PGO-mined superinstructions, Tape SAH BVHs, and cell-local E-Graph re-saturation run in the live build and render real `game/` scenes with `tools/w perf` confirming live GPU frame-time reduction. Average executed Tape ops per sample on 50+ part composite Kinds drop by `4x to 10x` (`O(log N)` scaling), PGO-mined superinstructions cut remaining Tape op counts by at least `25%`, cold Chrome shader compile stays `<= 1.5 s`, and `wrela verify-opt` reports zero mismatches.

---

## 11. Phase 4: adaptive degree-3 Bernstein/Chebyshev implicit surrogates and Bézier clipping

Goal: replace 70% to 85% of 8×8×8 voxel surface bricks with compact, certified adaptive-degree (`d in {1, 2, 3}`) Bernstein polynomial nodes intersected analytically along rays with exact `C^inf` normals and zero trilinear stepping.

### Check first

1. Prove 3D Bernstein tensor-product arithmetic, degree elevation, convex-hull enclosure soundness (`min c_ijk <= P(u) <= max c_ijk`), and 1D Bézier clipping root containment in Lean 4 inside `theory/Theory/Bernstein/` (`0` warnings, `0` sorry) before writing Rust code.
2. Add a 100,000-sample stress test (corners, edges, inflection points, grazing rays) verifying zero false misses and exact root accuracy (`<= 0.25` pixel) on curved, filleted (`smin`), and twisted geometry.

### Work

1. **Implement Adaptive Bernstein/Chebyshev Surrogate Derivation (`std::derive::bernstein3`, `toolchain/ir/src/derive/bernstein.rs`).**
   - Given a field `f(p)` and cell `Box3`, transform to normalized `[0, 1]^3` coordinates and synthesize the lowest degree `d in {1, 2, 3}` whose certified `L_inf` remainder `e` lies inside the engine's half-pixel error budget:
     - `d = 1` (Plane): `4` coefficients (`16 B`).
     - `d = 2` (Quadric, superseding standalone `Quadric3`): `10` coefficients (`40 B`).
     - `d = 3` (Cubic, capturing inflections, `smin` fillets, robe folds, and curved glass shards): `20` compact coefficients (`40 B` in `f16` delta-encoded form or `80 B` in `f32`).
   - Certify remainder `e` soundly by evaluating `f(u) - P(u)` through `derive::taylor2` / Bernstein convex-hull interval arithmetic widened for GPU rounding.
2. **Implement Analytical Ray-Bernstein Intersection via Bézier Clipping (`lib/engine/march/store/boxes.wrela`, `shadows.wrela`).**
   - Add `BERNSTEIN_1`, `BERNSTEIN_2`, and `BERNSTEIN_3` node variants to `march::survey` and delete the superseded standalone `Quadric3` node path in the same commit.
   - Restrict the 3D Bernstein polynomial to ray `u(t) = u0 + t * d` to obtain a 1D Bernstein polynomial `p(t)` of degree `<= 3`.
   - Solve the first root inside `[t0, t1]` in 2 to 3 iterations of Bézier Clipping (Nishita 1990; cite in `docs/citations.md`) or Cardano + 1 Halley refinement step, computing exact analytical normal `normalize(grad P(u(t*)))` with zero brick texture fetches.
3. **Store Bernstein Surrogates in `PrebakedKindArtifact` and GPU Survey Heaps (`toolchain/driver/src/consts.rs`, `lib/engine/march/store/`).**
   - Pack surrogate coefficients contiguously in `store_world` with zero new WebGPU bindings or pipelines.

### Done when

`BERNSTEIN_1/2/3` nodes are emitted at build time, loaded in `lib/engine/march/store/`, and intersected live in `box_fs` and `sun_through` with the superseded standalone `Quadric3` path deleted. Smooth architectural, organic, and glass scenes (`SCENE 13`, `SCENE 16`, `SCENE 18`, `SCENE 21`) eliminate `70% to 85%` of surface voxel bricks, `SCENE 21` GPU VRAM drops by at least `35%`, grazing silhouette facing error drops below `0.8 deg`, all visual judges pass with `0` holes, and Lean 4 `theory/Theory/Bernstein/` builds with `0` sorry.

---

## 12. Phase 5: GPU-resident Tape algebra, live destruction splicing, and tracing-JIT cell specialization

Goal: turn Tapes into mutable, self-optimizing GPU data structures supporting infinite-resolution live destruction, automatic GPU-fitted LODs, and runtime hot-cell trace specialization with zero CPU stalls.

### Check first

1. Add a stress test applying 1,000 consecutive dynamic CSG craters, fractures, and spell burns to a live Kind, asserting `0` holes, `<= 0.3 ms` GPU splice latency per edit, bounded VRAM growth, exact normals on every carved edge, and valid `parent_hash` Merkle DAG traversal for local GPU Echoes.
2. Add a GPU backprop LOD benchmark measuring silhouette error (`<= 1.0` pixel) and op-count compression ratio (`>= 10x`) when fitting distant LOD Tapes from hero Kinds.

### Work

1. **Implement GPU-Resident Tape Splicing and the World Merkle DAG (`lib/engine/march/store/splice.wrela`).**
   - Allocate a ring-buffered GPU dynamic Tape heap inside the existing `tapes` storage buffer (`O(1)` bindings).
   - Tag every spliced Cell Tape node with its immutable `parent_hash` and simulation tick timestamp, forming a content-addressed **World Merkle DAG** over all persistent destruction and spell edits.
   - When a destruction event, carve, or spell contact occurs in a bounding sphere/box:
     - Use Algebra 4 (GPU Interval Tape interpreter) to find only the intersecting survey cells.
     - Append a compact 6-to-12-op spliced Cell Tape (`CALL_SUBTAPE(old_cell)` + `smax(old, -crater)` or `smin + thermal_phase_blend`) directly in a compute shader and atomically swap the cell's Tape pointer.
   - Support local GPU **Temporal Echoes (`docs/lore.md` §2)** by evaluating an earlier `parent_hash` Tape pointer inside a bounded query sphere with zero extra scene copies.
   - Maintain infinite geometric zoom resolution and exact analytical normals (via Algebra 2) on every fractured or melted edge with zero CPU roundtrip.
2. **Implement Differentiable GPU Tape Compression and Dynamic-to-Static Freezing (`lib/engine/march/store/fit_tape.wrela`).**
   - Use Algebra 2 (in-place reverse-mode backprop on `consts[0..K]`) inside a compute pass running 32 to 64 steps of Adam/L-BFGS to fit compact 20-to-32-op distant LOD Tapes to expensive 1,000+ op hero Kinds.
   - Freeze cooled battle scars (such as hardened fulgurite glass branches after lightning strikes sand) into permanent compact Cell Tapes so persistent world edits cost near-zero steady-state frame time.
3. **Implement Trace-Guided Hot-Cell Runtime Specialization (`lib/engine/march/store/cache.wrela`, `tape.wrela`).**
   - Record one atomic telemetry word per visible cell tracking branch/skip mask hits and active pixel footprint.
   - Promote cells visible for more than 4 frames by stripping sub-Nyquist noise octaves, pruning untaken skips, and fitting local Bernstein surrogates on the fly; evict specializations when cells leave the frustum.

### Done when

GPU Tape splicing, backprop LOD fitting, and hot-cell trace specialization run live inside `lib/engine/march/store/` and active `game/` destruction and duel scenes. Live GPU destruction splicing completes in `<= 0.3 ms` with zero CPU stalls and `0` holes, GPU-fitted LOD Tapes shrink distant Kind op counts by `10x` or more within `1.0` pixel error, and hot-cell trace specialization improves steady-state `SCENE 21` frame time by an additional `10% to 20%`.

---

## 13. Phase 6: sub-200 us in-WASM live spell JIT, zero-knowledge MMO Tape streaming, and seasonal Reaction Tapes

Goal: make Wrela's core game design (`docs/lore.md` — live spoken spell language, mid-duel parries, server-sealed season vocabulary, and seasonal magical physics) run natively on the Tape v3 stack at `120 fps` with zero client binary updates and zero shader compile stutter.

### Check first

1. Add a latency and safety benchmark compiling 1,000 randomly composed spell sentences and duel parry combinations inside WASM, asserting p99 compile time `<= 200 us`, `100%` pass rate on static work/Lipschitz/NaN safety certification, and `<= 1,200 B` compressed payload size.
2. Add a security/information-leakage test confirming that server-compiled spell and reaction Tapes contain zero secret vocabulary seed bytes or un-folded rule tables.
3. Add a zero-patch content streaming and invariant test confirming that a client running an unchanged engine binary loads a newly authored biome Kind, spell, Reaction Tape, and Merkle-diff edit stream from the server with `0` new WebGPU pipelines, `0` energy/mass conservation violations, and `0` mutations inside any active caster's `MASK_OUTSIDE_WARD` volume.

### Work

1. **Extract a Compact Deterministic In-WASM Tape JIT Crate (`toolchain/tape-jit/`).**
   - Factor a `no_std`-compatible subset (`<= 60 KiB` Brotli WASM) of Structured SSA -> fuel-bounded E-Graph (`MAX_ENODES = 512`, `MAX_ITERS = 3`) -> Tape v3 compiler -> Interval/Lipschitz/StaticCost certifier.
   - Compile composed runtime spell ASTs (including live duel parries that combine two spell fields into a third physical interaction, such as lightning through sand producing glowing glass fulgurite) into certified Tape v3 bytecode in `<= 200 us`.
   - Reject or automatically clamp any expression exceeding the static work budget or Lipschitz cap before uploading to the GPU `tapes` buffer.
2. **Implement Seasonal Material-Reaction Tapes with ISA-Enforced Conservation and Ward Masks (`lib/engine/matter/edits.wrela`, `game/rules/`).**
   - Express physical and magical matter interactions as pure deterministic state-transition Tapes `(matter_a, matter_b, energy, temp, charge) -> (d_temp, d_phase, new_matter, impulse)` (for example lightning + sand -> molten glass -> cooling fulgurite shards).
   - Enforce physical invariants directly in the Reaction Tape ISA: restrict energy and mass mutation strictly to conserving opcodes (`TRANSFER(src, dst, delta)` and `CONVERT_PHASE(energy_in -> thermal + kinetic + light)`) and enforce a VM-level **`MASK_OUTSIDE_WARD`** capability guard so no spell or reaction Tape can ever mutate matter inside a living caster's true-name ward (`docs/lore.md` §2).
   - Execute Reaction Tapes identically on server WASM, client prediction WASM, and GPU thermal/contact passes so every three-month season can introduce new elemental chemistry without changing the Immutable Engine binary.
3. **Implement Zero-Knowledge Server-to-Client World, Spell, and Merkle-Diff Tape Streaming (`lib/std/net.wrela`, `game/rules/`).**
   - On the authoritative server, bind the secret season vocabulary seed and material resonance constants as compile-time constants into the spell or reaction IR, then run constant folding + partial evaluation + Tape v3 emission.
   - Stream the resulting SHA-256-addressed, self-contained physical Tape (`300 B to 1,200 B`, single MTU packet) over WebRTC/WebSocket to nearby clients.
   - Synchronize reconnecting or traveling clients against the **World Merkle DAG** by transferring only missing SHA-256 Tape edit nodes (kilobytes to sync days of world battles and Cataclysm scars).
   - Clients verify the Tape's static work budget, conservation/ward mask validity, and `pair_id` header in `<= 10 us`, upload it directly into the live `O(1)` GPU `tapes` buffer, and render full-physics caustics, refraction, melting, and fracture with zero WebGPU pipeline creation and zero exposure of the secret season seed.

### Done when

`toolchain/tape-jit`, Reaction Tapes, and zero-knowledge Tape streaming run end-to-end inside client and server WASM for live `game/` duel spells, parries, and streamed world Kinds with `0` client binary updates and `0` runtime GPU pipeline creations. 1,000 live spell and parry sentences compile in WASM with p99 `<= 200 us`, `<= 60 KiB` WASM size impact, `<= 1,200 B` network packet size per spell, zero secret-seed leakage, and `100%` pass rate across visual and safety judges.

---

## 14. Phase 7: 4D space-time field compilation ("motion by structure") and parametric body Tapes

Goal: represent all animated bodies and creatures as immutable parametric Tapes `f(p, pose[])`, eliminate per-frame brick re-baking via warp factorization, synthesize exact temporal motion vectors, and guarantee zero-tunneling continuous collision detection for high-speed duel parries.

### Check first

1. Prove rest-space diffeomorphism graph theorems (`f(p, q) = f0(Phi_q^-1(p))`), warp Jacobian Lipschitz bounds (`L_warped <= L_0 * ||J_{Phi^-1}||_2`), and 4D time-of-impact containment in Lean 4 inside `theory/Theory/Motion/` (`theory/README.md` Next item 2; `0` warnings, `0` sorry).
2. Add a temporal reprojection judge on animated limbs, swaying foliage, and morphing spells measuring ghosting pixel error (`<= 1/255` mean) and verifying zero missed collisions across 10,000 high-speed projectile/parry trajectories.

### Work

1. **Implement Symbolic Diffeomorphic Warp Factorization and Parametric Body Tapes (`toolchain/ir/src/derive/spacetime.rs`, `lib/engine/march/store/tape.wrela`).**
   - Analyze parametric fields `f(p, q)` (pose vector `q` or time `t`) on Structured SSA to factor coordinate warps `p' = Phi(p, q)` (rigid transforms, bone skinning, bend, twist, cloth sway, wind) from intrinsic topology edits (`smin`, fracture, melting).
   - Emit animated casters, robes, and creatures as immutable parametric Tape v3 programs whose bytecode never changes; update only their compact per-instance uniform parameter slice each frame.
   - Keep rest-space bricks and Bernstein Surrogates cached in canonical `p'` coordinates and map rays and boxes backward through `Phi^-1` using the compiler-derived Jacobian norm bound `||J_{Phi^-1}||_2`.
   - Enclose non-diffeomorphic deformations over 4D space-time cells `(Box3 x [t0, t1])` via 4D Taylor/Bernstein enclosures so cached survey trees survive multi-frame motion windows cleanly.
2. **Synthesize Exact Implicit Level-Set Motion Vectors (`std::derive::surface_velocity`).**
   - Derive `v(p) = -(df/dt) / max(||grad f||^2, eps) * grad f` (combining `rev_ad` spatial gradient with Algebra 6 / forward `df/dt`) for every moving, bending, boiling, or fracturing field.
   - Feed exact motion vectors directly into `lib/engine/march/upscale.wrela` and `radiance_cache.wrela`, eliminating temporal trails and disocclusion ghosting on vertex-free implicit geometry.
3. **Implement 4D Continuous Collision Detection (`std::derive::ccd4`, `toolchain/ir/src/derive/spacetime.rs`, `lib/engine/matter/contact.wrela`).**
   - Given two moving or morphing fields `f_A(p, t)` and `f_B(p, t)` over tick interval `[t0, t1]`, synthesize a 4D Bernstein/Taylor branch-and-bound solver proving either strict separation or exact sub-millisecond first time-of-impact `t*` and contact point `p*` with zero tunneling.

### Done when

Warp factorization, `surface_velocity`, and `ccd4` run live in `lib/engine/march/`, `lib/engine/matter/contact.wrela`, and active `game/` animated and duel scenes. Animated bodies and wind-swayed flora cut per-frame brick re-baking by `80%` or more, temporal upscaling and radiance cache pass the moving-camera and moving-body judges with zero ghosting, `ccd4` achieves `0` tunneling events across 10,000 high-speed parry tests, and `theory/Theory/Motion/` builds with `0` sorry.

---

## 15. Phase 8: 2nd-order differential geometry (Weingarten Hessians) and automatic implicit differentiation

Goal: extract exact surface curvature for physically exact specular anti-aliasing and curved-glass optics, and differentiate through ray-marching, IK, and physics equilibrium loops in `O(1)` memory via the Implicit Function Theorem.

### Check first

1. Add a differential geometry check verifying compiler-derived `(grad f, H_f, k1, k2)` against closed-form analytical curvatures on spheres, tori, cylinders, and smooth-min fillets within `1e-5`.
2. Add an implicit-differentiation check verifying `std::derive::implicit_grad` matches high-precision finite differences of ray-hit distance `t*(theta)` and IK equilibrium `x*(theta)` within `1e-5` while executing in `O(1)` memory independent of solver iteration count.

### Work

1. **Implement Reverse-over-Forward Hessian and Weingarten Curvature Synthesis (`std::derive::curvature`, `toolchain/ir/src/derive/hessian.rs`).**
   - Derive `(f, grad f, H_f)` over Structured SSA by applying forward directional tangents to the reverse-mode adjoint graph (exploiting symmetry of the 3×3 Hessian to compute 6 unique components cleanly).
   - Project `H_f` onto the tangent basis of `n = normalize(grad f)` to obtain exact principal curvatures `(k1, k2)`, Gaussian curvature `K = k1 * k2`, and mean curvature `H = 0.5 * (k1 + k2)`.
   - Wire exact principal curvature into:
     - **Specular anti-aliasing (`lib/engine/march/lights.wrela`):** broaden microfacet roughness directly from exact `max(|k1|, |k2|) * footprint`, eliminating grazing specular fireflies.
     - **Curved-surface caustics and refraction (`lib/engine/march/caustics.wrela`):** compute exact optical focal curvature on curved glass and fulgurite shards.
     - **1-step Halley contact projection and curvature-guided fracture initiation (`lib/engine/matter/`).**
2. **Implement the Implicit Function Theorem Compiler Pass (`std::derive::implicit_grad`, `toolchain/ir/src/derive/implicit_ad.rs`).**
   - Recognize root-finding and fixed-point loops (`f(ro + t*rd, theta) = 0` or `F(x*, theta) = 0`) annotated or structurally matched on Structured SSA.
   - Instead of unrolling or checkpointing loop iterations, evaluate the primal loop to convergence `x*` and emit the exact `O(1)`-memory implicit adjoint:
     - Scalar ray hit: `dt*/dtheta = -(df/dtheta) / dot(grad f, rd)`.
     - Vector equilibrium (`N <= 16`): solve `(dF/dx)^T * lambda = dL/dx*` once and return `-lambda^T * (dF/dtheta)`.
   - Expose `std::derive::implicit_grad` in `lib/std/derive.wrela` for analytical IK, strain-energy equilibria, and inverse shape/material optimization.

### Done when

`std::derive::curvature` and `std::derive::implicit_grad` are wired end-to-end through `toolchain/`, `lib/std/derive.wrela`, `lib/engine/march/{lights,caustics}.wrela`, `lib/engine/matter/`, and live `game/` IK and curved-glass duel scenes. Specular firefly pixel variance on thin curved edges drops by `70%` or more in `still` and `flicker` judges, curved-glass caustics match reference path-traced focal intensity within `3%`, and `implicit_grad` runs `10x` faster with `O(1)` stack/register usage vs unrolled loop differentiation.

---

## 16. Phase 9: symbolic scale-space compilation and analytic control-variate light transport

Goal: solve sub-pixel SDF aliasing from first principles via automatic geometry-to-SGGX compilation, cut Monte Carlo lighting variance by two orders of magnitude via analytic polynomial control variates, and evaluate heterogeneous volumetric media in 2 to 4 closed-form steps.

### Check first

1. Add a thin-feature grazing/distance judge (`SCENE` with thin needles, blades, and high-frequency grain across `1x` to `32x` camera pullback) measuring sub-pixel hole rate (`0%`), shimmer RMS (`<= 1.0/255`), and energy conservation vs a 64-spp ground-truth path-traced reference (`lib/engine/reference/traced.wrela`).
2. Add a volumetric optical-depth and indirect-lighting benchmark comparing 64-step / 16-spp baselines against closed-form quadratic media integration and Taylor/Bernstein control variates at equal sample budgets.

### Work

1. **Upgrade `std::derive::filtered` to Symbolic Multiscale Field Compilation (`std::derive::multiscale`, `toolchain/ir/src/derive/multiscale.rs`).**
   - Track local spatial frequency `w` through periodic and noise operators (`sin`, `cos`, `noise3`, `fbm3`) and inject exact Gaussian/box spectral attenuation `exp(-0.5 * (w * sigma)^2)` automatically.
   - Detect sub-pixel geometric features where local feature thickness (bounded by `taylor2`/`bernstein3` and curvature) falls below pixel footprint `sigma`.
   - Synthesize a dual `(macro_sdf, subpixel_coverage_opacity, SGGX_ndf)` representation directly from the field IR so sub-pixel needles, reeds, and fine carvings transition smoothly into energy-conserving volumetric microflake scattering instead of popping into holes or fireflies.
2. **Implement Compiler-Derived Analytic Control Variates (`std::derive::control_variate`, `toolchain/ir/src/derive/control_variate.rs`).**
   - Given a pure radiance, transmittance, or indirect-lighting integrand `g(u)` over a cell, disk, or hemisphere patch, compute its degree-2 Taylor or Bernstein surrogate `P(u)` with remainder `e`.
   - Emit the closed-form analytical integral `I_P = integral(P)` and restrict Monte Carlo sampling strictly to the bounded residual `g(u) - P(u)`, cutting estimator variance proportionally to `(e / range)^2` (`100x to 10,000x` lower noise at identical sample counts).
3. **Implement Closed-Form Heterogeneous Media Integration (`lib/engine/matter/medium.wrela`, `lib/engine/march/march.wrela`).**
   - Evaluate 1D directional `taylor2` along each ray segment through fire, smoke, sandstorms, and molten cores (`sigma(t) = a + b*t + c*t^2`).
   - Integrate Beer-Lambert optical depth `tau = a*dt + 0.5*b*dt^2 + (1/3)*c*dt^3` analytically, subdividing adaptively only where `e * dt > tol`.

### Done when

`multiscale`, `control_variate`, and closed-form quadratic media integration run live in `lib/engine/march/`, `lib/engine/matter/medium.wrela`, and `game/` scenes with legacy fixed-step heterogeneous media loops removed. Sub-pixel thin geometry renders with `0` holes and shimmer RMS `<= 1.0/255` matching 64-spp reference energy within `2%`, indirect light and soft shadow noise drops by `>= 10x` RMSE (`>= 100x` variance) at equal sample count, and heterogeneous volumetric passes drop from `32–64` steps to `2–4` segments with `<= 1e-3` optical-depth error.

---

## 17. Phase 10: universal non-geometry Tapes — sky, media, physics force fields, procedural audio, and hybrid neural Tapes

Goal: complete the Immutable Engine / 100% Tape World boundary by routing sky/weather/media, physics force fields, procedural audio, and spectral-norm Lipschitz-certified neural residual fields onto the same zero-compile Tape v3 VM.

### Check first

1. Add a CFL stability test verifying that Tape-driven force/thermal fields compute sound maximum wave/advection speeds via Algebra 4 (Interval/Lipschitz) with zero numerical blowups across 10,000 simulation ticks.
2. Add an `AudioWorklet` benchmark verifying 4-wide WASM SIMD Audio Tape synthesis renders `128` stereo samples at `48 kHz` in `<= 0.15 ms` with zero heap allocations.
3. Add a Lipschitz soundness test proving that hybrid `MAT4_ACT` neural residual Tapes satisfy exact sphere-tracing reach `v / L` with `0` surface holes.
4. Add a zero-patch world-swap test confirming that an unchanged Immutable Engine binary loads a complete new scene (sky, media, forces, bodies, props, audio, and reactions) strictly from a content-addressed Tape manifest with `0` new pipelines.

### Work

1. **Unify Sky, Weather, Media, Force-Field, and Thermal Sources on Tape v3 (`lib/engine/matter/{sky,medium,thermal,swarm}.wrela`).**
   - Express atmospheric scattering profiles, clouds, fog/dust densities, wind, gravity wells, spell shockwaves, electrical arcs, and heat sources as Tape v3 programs evaluated on the GPU.
   - Query Algebra 4 (Interval + Lipschitz) over each simulation grid cell to derive exact CFL-safe per-cell timesteps automatically.
2. **Compile Procedural Foley and Modal Audio Into Tape v3 (`lib/std/audio.wrela`, `toolchain/wasm/`).**
   - Represent procedural sound and modal impact resonators as pure 1D time fields `s(t) -> f32` compiled into Tape v3 and executed via Algebra 5 (`vec4f` WASM `f32x4` SIMD) inside the browser `AudioWorklet`.
   - Parameterize modal resonant frequencies and decay envelopes directly from compiler-derived mass, inertia tensor, and principal curvature of colliding SDFs (larger shards produce lower modal pitch automatically).
3. **Add Spectral-Norm Lipschitz-Certified `MAT4_ACT` Micro-Neural Opcode (`toolchain/ir/src/tape/mod.rs`, `lib/engine/march/store/tape.wrela`).**
   - Add one compact `f16` 4×4 matrix-multiply-plus-activation opcode (`MAT4_ACT`, with 1-Lipschitz activation such as `tanh` or `GroupSort`) to Tape v3.
   - Compute exact upper-bound Lipschitz constants at compile time via the product of matrix spectral norms (`prod ||W_i||_2`), enabling hybrid Tapes that combine razor-sharp analytical CSG with tiny 16-neuron learned residual details (cloth wrinkles, complex flame emission, organic micro-relief) inside the exact same `O(1)` WebGPU pipeline with zero holes.

### Done when

Sky/media Tapes, force-field Tapes, modal Audio Tapes, and `MAT4_ACT` hybrid Tapes run live across `lib/engine/matter/`, `lib/std/audio.wrela`, browser `AudioWorklet`, and `game/` scenes, and an unchanged Immutable Engine binary loads a full alternate world strictly from a Tape manifest with `0` new pipelines. Physics/thermal force Tapes maintain zero CFL blowups across 10,000 ticks, Audio Tapes synthesize `128` stereo samples in `<= 0.15 ms` with zero allocations, and hybrid `MAT4_ACT` Tapes pass all `samples`/`still` judges with `0` holes and verified spectral-norm Lipschitz bounds.

---

## 18. Phase 11: whole-frame VRAM coloring, stability superoptimization, refinement types, and proof-carrying compilation

Goal: close every remaining ceiling in GPU memory, floating-point stability, cross-module type safety, MMO scalability, and end-to-end compiler soundness.

### Check first

1. Add a frame-heap aliasing verifier asserting that no two overlapping resource lifetimes ever share overlapping byte/texel ranges, and measure live/peak VRAM on `SCENE 21`.
2. Add a condition-number regression suite measuring `max |dOut/dv|` and `f16`-certified ALU fraction before and after `CostModel::Stability` E-Graph rewriting.
3. Add a 4-target real execution differential test (`ir::eval` vs headless `wgpu` WGSL vs headless `wgpu` Tape v3 vs `wasmtime` WASM) with `ddmin` test-case shrinking.

### Work

1. **Implement Whole-Frame 2D Lifetime-Graph VRAM Aliasing and Divergence Warp Compaction (`toolchain/ir/src/vram_alias.rs`, `rates_opt.rs`, `toolchain/driver/src/schedule_opt.rs`).**
   - Compute exact first-write and last-read pass indices across the frame Pass Graph for every transient buffer and texture.
   - Solve 2D interval-graph memory packing at compile time so non-overlapping transient targets share backing pools automatically, cutting peak VRAM by `30% to 50%` with zero manual engine aliasing.
   - Add a `Divergence` lattice (`Uniform < Workgroup < Subgroup < CoherentSpatial < Divergent`) to `ValueFacts`; insert automatic `subgroupBallot` / `var<workgroup>` prefix-sum lane compaction ahead of heavy divergent loops and Tape dispatches.
2. **Add Herbie-Style Numerical-Stability E-Graph and `wrela-sim` DAG-Aware Extraction (`toolchain/ir/src/egraph.rs`, `toolchain/sim/src/oracle.rs`).**
   - Add `CostModel::Stability` (Panchekha et al., PLDI 2015; cite in `docs/citations.md`) rewriting catastrophic cancellations (`sqrt(x+1) - sqrt(x)`, `1 - cos(x)`, ill-conditioned quadratics) using `ValueFacts` ranges to minimize condition number `|dOut/dv|`, unlocking higher `f16` coverage in Phase 6's precision allocator.
   - Replace greedy bottom-up tree extraction with a fuel-bounded DAG-sharing and register-pressure-aware extractor scored directly by `wrela-sim::oracle` so extraction never duplicates expensive nodes or crosses hardware occupancy cliffs (`32/48/64/96` regs).
3. **Add Erased Refinement Types and Causal Light-Cone MMO Synthesis (`toolchain/sema/src/check/`, `toolchain/ir/src/derive/delta.rs`).**
   - Lift properties already proven by `ValueFacts` and `proofs.rs` (`Eikonal`, `Convex`, `UnitNorm`, `Finite`, `InRange<lo, hi>`) into erased zero-cost refinement types in `sema`, propagating proofs across function and package boundaries and eliminating redundant runtime `normalize`, `clamp`, and `isnan` checks.
   - Combine 5-axis SI dimensional units (`m/s`, `m`) with `@deterministic` velocity range bounds to synthesize exact **Causal Light-Cone** spatial interest culling and predictive dead-reckoning bounds alongside `delta_codec` and `rollback_diff`.
4. **Upgrade `verify_opt` to 4-Target Hardware Differential Fuzzing and Certified Lean 4 Proof Export (`toolchain/ir/src/verify_opt.rs`, `lean_export.rs`, `theory/Theory/Compiler/`).**
   - Execute 100,000 generated field, branch, loop, and Tape programs across all four real backends (`ir::eval`, real `wgpu` WGSL, real `wgpu` Tape v3, and `wasmtime` WASM).
   - Add automatic structural delta-debugging (`ddmin`) to shrink any miscompilation into a minimal `.wrela` reproducer.
   - Upgrade `lean_export.rs` from lemma stubs to machine-checked proof-carrying Lean 4 certificates covering every E-Graph rule, Bernstein/Taylor composition lemma, and outward IEEE-754 rounding bound (`lake build` with `0` warnings and `0` sorry).

### Done when

VRAM lifetime coloring, divergence compaction, `CostModel::Stability` + DAG extraction, refinement types, causal light-cone culling, and 4-target hardware fuzzing are active across `toolchain/`, `lib/`, and `game/`. `SCENE 21` hits `<= 1.4 ms` (`m4_air`), `<= 5.0 ms` (`handheld`), `<= 40` pipelines, `<= 40` GPU passes, `<= 180 MiB` peak VRAM, and `<= 56 MiB` live WASM memory; `f16` certified ALU coverage reaches `>= 70%`; 4-target real hardware fuzzing passes 100,000 programs with `0` failures; `theory/` builds with `0` sorry; and warm `tools/w check` stays `<= 200 ms`.

---

## 19. Excluded items

- **Replacing `wrela_ir` with LLVM, MLIR, Cranelift, or Naga IR.** Excluded. Full mathematical control, sub-second incremental builds, tiny WASM payloads, and direct Lean 4 proof export require owning the full IR stack.
- **Adding native Metal MSL, Vulkan SPIR-V, or D3D12 HLSL backends.** Excluded. Standard W3C WGSL on WebGPU 1.0 core remains the single GPU backend (`AGENTS.md`).
- **Compiling WGSL pipelines at runtime per Kind or per player spell.** Excluded. Pipeline count stays strictly `O(1)`; all runtime geometry and spell specialization executes on Tape v3 and Bernstein Surrogates.
- **Moving Immutable Engine plumbing into the Tape VM.** Excluded. Memory allocators, spatial index structures, outer ray-march and lighting transport loops, WebGPU command encoding, network sockets, authentication, and UI remain compiled native WGSL and WASM because there is only one engine and pointer-heavy plumbing would run `10x to 30x` slower inside a numeric bytecode VM with zero `O(1)` pipeline benefit.
- **Unbounded neural networks without analytical Lipschitz proofs.** Excluded. Only spectral-norm Lipschitz-certified micro-layers (`MAT4_ACT`) are permitted so sphere-tracing and survey bounds remain mathematically sound.
- **Unbounded compile-time SMT or autotuning searches during `tools/w check`.** Excluded. Every saturation, mining, BVH, and extraction pass uses strict deterministic fuel caps to protect the `<= 200 ms` devloop.

## 20. Risks

| Risk | Mitigation |
| --- | --- |
| A phase lands as an isolated IR library with unit tests but does not move live `SCENE` metrics | Enforce Rule 5: require an end-to-end `game/` or `lib/engine/` caller, deletion of the superseded path, and before/after live `SCENE` numbers in every phase commit before marking the phase done. |
| Moving `promote_to_ssa` earlier in `opt.rs` exposes edge cases in legacy local passes | Gate on `verify_opt` translation validation and all 102+ Wrela tests + visual judges before deleting legacy local-merge handlers. |
| Warp binning adds a `var<workgroup>` sort pass that hurts tiny scenes with 1 Kind | Bypass binning automatically when a tile has `<= 1` active Tape ID (single atomic check in shared memory). |
| PGO-mined superinstructions bloat `store_core.wgsl` and slow cold browser shader compile | Cap mined superinstructions at `<= 16` opcodes with a hard WGSL size and cold Chrome compile gate (`<= 1.5 s`). |
| Degree-3 Bernstein coefficients or Bézier clipping diverge on grazing cubic roots | Prove root containment in Lean 4 (`theory/Theory/Bernstein/`) first, add 100,000-ray grazing stress tests, and fall back to bricks whenever `e > err_budget`. |
| GPU-resident Tape splicing fragments the dynamic Tape heap during long battles | Use generation-tagged ring arenas with background compaction of cold/evicted Cell Tapes and hard VRAM caps. |
| In-WASM Live Spell JIT exceeds `200 us` or bloats browser download size | Keep `toolchain/tape-jit` `no_std`, cap E-Graph fuel (`512` e-nodes, `3` iters), and verify Brotli bundle size stays `<= 3.5 MiB`. |
| Implicit Function AD divides by near-zero `dot(grad f, rd)` on exact grazing silhouettes | Clamp denominator with a proven safety threshold and fall back cleanly to finite-radius tangent regularization on zero-measure grazing rays. |
| 4-target real GPU differential fuzzing slows down interactive `tools/w check` | Run fast IR + unit checks in `tools/w check` (`<= 200 ms`) and run the 100,000-program 4-target GPU/WASM sweep in `wrela verify-opt` and idle `tools/soak`. |
