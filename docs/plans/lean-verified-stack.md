# Plan: Clean-Room 100% Lean 4 Verified Toolchain + Standalone Verifiable Pure `.wrela` + Browser-Only WebGPU Runtime (Rev 5 — Final Converged)

Status: converged clean-room architecture plan after two rounds of independent first-principles cross-examination by Gemini 4 Neon High and Gemini 4 Carbon High, direct verification against installed Lean `v4.36.0` toolchain internals, and browser-only runtime simplification (zero native GPU host, zero C/ObjC FFI, zero third-party C libraries). Starts cleanly in a greenfield workspace (`wrela-lean/` or fresh repository) immediately after `docs/plans/tape-native-architecture.md` lands; supersedes `docs/plans/active.md`.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Build the entire `wrela-next` toolchain, `DECK` browser evaluation shell (`deck.wasm`), fixed Core WebGPU 1.0 shaders (`<= 8` `deck_*.wgsl`), browser shim (`web/*.gen.*`), and devloop CLI (`w`) cleanly from scratch in **100% Lean 4 (`v4.36.0`)** while keeping **Pure Wrela (`.wrela`)** as a standalone, verifiable language for `lib/` and `game/` so game repositories run purely on `.wrela` files and the compiled `wrela` binary with **zero Lean, Lake, or Mathlib installed**.

Run the client and GPU renderer **exclusively on Core WebGPU 1.0 + Core WebAssembly 2.0 in the browser** (with devloop checks driving a warm persistent headless Chromium server over CDP). Eliminate `100%` of native GPU host code, native window/audio/gamepad FFI, `libwgpu_native.a`, `DeckIR.emitC99`, `.wreel → C99` AOT, and all C/Objective-C glue (handwritten or generated).

Enforce five foundational pillars from Commit #1:

1. **Strict Two-Layer Language Boundary (`0` C/ObjC, `0` Native Third-Party Libs):** Author `100%` of the toolchain, compiler, `DECK` runtime, WGSL shaders, browser shim, and `w` CLI in **Lean 4** (`Wrela/`, `proofs/`), and `100%` of the standard library, craft kit, engine passes, and game worlds in **Pure `.wrela`** (`lib/`, `game/`). Keep root `lakefile.toml` pure declarative TOML with **`0` external Lake dependencies**, **`0` `extern_lib`s**, and **`0` C/ObjC files (handwritten or generated)**.
2. **Built-In Decidable Verification Inside `.wrela` (Zero Lean in Game Repos):** Bake Wrela’s Lean-proven verification engines directly into the standalone `wrela` binary—(a) compositional `FluxIR` physical/spatial analysis (`NoNaN`, `Lipschitz`, `AABB`, `SlopeBox`, `TimeRate`, SI units), (b) linear resource & `fiber fn` `Sema` (`MemToken`/`TileToken`, zero `SCRATCH` across `yield`), and (c) decidable `requires`/`ensures`/`prove` contracts discharged by deterministic pure-Lean solvers (Presburger LIA, E-Graph round-by-round invertibility, CYK chart DP for bounded CCG unambiguity, BFS fixed-point for counter-spell reachability, and conflict-capped pure-Lean CDCL SAT + proven `Std.Tactic.BVDecide.LRAT.check`) with verified concrete `.wrela` counterexamples and opt-in `wrela prove --export-lean`.
3. **Zero-Human Spec Governance (`Genesis Laws` + Observable-Preserving Monotonic Refinement):** Freeze immutable **Genesis Safety Laws (`Wrela/Spec/Genesis.lean`)** plus `Wrela/Impl/Audit/` and `SpecRatify.lean`, lock `15` versioned Pure-Kernel specs (`Wrela/Spec/*.lean`) at stage exit after live hardware grounding and independent Red-Team exploit audits, and require every spec upgrade `V1 → V2` to prove both `V2 impl → V1 (project impl)` **and** `ObsV1 (project impl) = ObsV2 impl` on concrete `Genesis` byte observables so no agent can forge a constant `project` bypass.
4. **Zero-Stub Completeness (`100%` Closed-Enum Exhaustiveness):** Ban wildcard (`| _ =>`) and variable catch-all arms on closed inductive `FluxOp`, `PhaseOp`, `RingOp`, `UiOp`, `DeckIR`, `WgslIR`, and `WrelaAst` enums via CST + elaborated `Matcher`/`casesOn` auditing. Require a `100%` (`N/N`) live opcode differential coverage matrix in `w check`.
5. **Inverted Leaf Mathlib Isolation (`0` External Deps in Root `lakefile.toml`):** Place continuous `ℝ → f32` WGSL §14.6 proofs strictly in a leaf `proofs/lakefile.toml` (`Theory -> Spec <- Impl`, never `Impl -> Theory`) requiring only pure `WrelaSpec` from `".."` plus `mathlib` `v4.36.0`.

Remove `film-judge` (`tools/film_judge.py`, `tools/judge-cal/`, `.judge-bank/`, `~/.wrela/judge-venv`) completely.

## 2. Clean-room baseline and numeric targets

Start in a clean-room workspace referencing `wrela-next` (`HEAD 49c60127` + completed `tape-native-architecture.md`) strictly for lore (`docs/lore.md`), scene definitions (`SCENE 0..22`), ratified golden PSNR parity, and calibrated GPU performance marks.

| Metric | Reference (`tape-native-architecture`) | Clean-Room Lean 4 + Browser-Only Target |
| --- | --- | --- |
| Handwritten languages in git | `5` (Wrela, Rust, WGSL, TS/JS, Python) + Lean | `2` strictly by layer: **Lean 4** (`Wrela/`, `proofs/`) + **`.wrela`** (`lib/`, `game/`) |
| External deps required by a pure `.wrela` game repo | Rust + `wrela` + Python | **`0` Lean/Lake/Mathlib/Python/Rust/C** — strictly the standalone `wrela` binary |
| Root manifest & external Lake deps | `2` manifests (`mathlib` pulls `9` repos) | Pure declarative **`lakefile.toml`** with **`0` external deps** (`mathlib` strictly in leaf `proofs/lakefile.toml`) |
| Third-party native C libraries & generated C/ObjC | `wgpu`, `wasmtime`, `winit`, `cpal`, `gilrs`, `png`, etc. | **`0` third-party C libraries; `0` lines of C/ObjC (handwritten or generated)** |
| Client / GPU runtime | Dual native `wrela-host` + browser `host.ts` | **1** browser Core WebGPU 1.0 + Core WASM 2.0 runtime (warm headless Chromium over CDP for devloop; zero native-vs-browser drift) |
| Browser `deck.wasm` size | `<= 96 KiB` raw / `<= 42 KiB` Brotli | `<= 80 KiB` raw / `<= 36 KiB` Brotli (`DeckIR` direct WASM, `0 B` Lean runtime, proven `evalWasmBytes = evalDeckIR`) |
| Browser emitted JS (`web/*.gen.*`) | `493` L `host.ts` + `128` L worklet + `244` L `io.js` + `1,266` L game-specific UI | `100%` `@generated` game-agnostic shell from `JsEmit` (`host.gen.js <= 550` L + `ui.gen.js <= 250` L `UI_COMMIT` DOM/ARIA projector + `index.gen.html ~25` L + `styles.gen.css ~120` L; all game UI in `.wrela`; `< 500 KiB` cold boot) |
| Fixed WGSL modules | `<= 8` (`3` handwritten + `5` generated) | `<= 8` (`0` handwritten; `100%` emitted & proven from `WgslIR`; checked by Chromium Dawn/Tint + optional offline `naga`) |
| Authoritative CPU tests & headless servers | `wasmtime` + `simd_chunk` | Pure-Lean `DeckOracle` (`0` C FFI, `0` GPU) + Chromium V8 `deck.wasm` |
| Visual judge (`film-judge`) | `884`-line Python + PyTorch venv | Deleted (`0` Python, `0` ML weights; gated on `JUDGE=true`, `light/* <= 10%`, `PSNR >= 42 dB` goldens) |
| Locked formal specs (`tools/spec-lock.json`) | `0` locked specs | `15` Pure-Kernel SHA-256-locked `Wrela/Spec/*.lean` contracts + immutable `Genesis.lean` + locked `wrela-audit` |
| Opcode differential coverage (`w check`) | Partial (`~6` FLUX / `~25` PHASE stubs) | `100%` (`N/N` `FluxOp`, `PhaseOp`, `RingOp`, `UiOp`; `0` wildcard arms; `100k` runs `< 1 s`) |
| Warm `wrela-daemon` recompile & RSS | `< 30 ms` Rust; `<= 750 MiB` combined RSS | **`< 30 ms`** incremental; **`<= 50 MiB`** daemon RSS (`0` `Lean.*` module roots); `<= 750 MiB` combined with warm Chromium |
| Warm `w check` | `<= 200 ms` clean | `<= 200 ms` clean (warm headless Chromium CDP tab); `< 2 s` dirty Lean (cached `nanoda_bin`) |
| `SCENE 21` (`640x360`, calibrated `wrela-sim`) | `m4_air <= 1.4 ms`, `amd_rdna2_handheld <= 5.0 ms` | `m4_air <= 1.1 ms` (verified `SlopeBox`/convex `tangent_step` + guard elision), `0` holes, `0` NaNs |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Pure `.wrela` | The standalone spacetime & simulation language authored in `lib/` and `game/` (`field fn`, `kernel flux fn`, `fn`, `fiber fn`, `@exact`, SI units, `requires`/`ensures`/`invariant`/`decreases`/`modifies`/`prove`), compiled by the standalone Lean-built `wrela` binary with zero Lean installed in game repos. |
| Built-In `.wrela` Verifier | The decidable verification engine compiled inside `wrela` (`FluxIR` abstract interpreter + linear `Sema` + `VCGen` + Presburger LIA + E-Graph invertibility + CYK chart DP + BFS reachability + conflict-capped pure-Lean CDCL SAT + proven `Std.Tactic.BVDecide.LRAT.check`). |
| Genesis Laws (`Wrela/Spec/Genesis.lean`) | Permanently immutable core safety theorems importing strictly `Init.*`/`Std.*` and anchoring concrete byte-level observables (`Obs`) for all `7` safety laws. Cannot be unlocked even via `w spec --ratify`. |
| Observable-Preserving Monotonic Refinement | Additive, versioned spec upgrade (`Spec.FooV2` added in a spec-only commit + bridge proof in `Wrela/Spec/Refinements/` proving `V2 impl → V1 (project impl)` **and** `ObsV1 (project impl) = ObsV2 impl`), followed by `Impl`/`Proof` migration and `V1` deletion. |
| `wrela-audit` | Standalone compiled Lean 4 executable (locked in `tools/spec-lock.json`) using `Lean.importModules (loadExts := true) (level := .private)` to audit `.olean.private` constants, re-evaluate `bv_decide` `verifyBVExpr` axioms, run `leanchecker-paranoid` + `LeanExport.dumpEnv` → `nanoda_bin`, audit CST/IR exhaustiveness, and check `tools/deps-lock.json`. |
| Pure-Kernel Tier | Theorems depending strictly on `[propext, Classical.choice, Quot.sound]` (all `Wrela/Spec/*.lean`, `Genesis`, `Certifier`, `SimRollback`, `GpuRing`, `UiA11y`, `AudioRing`, `FrontendSema`, `GameInvariants`), verified by `leanchecker-paranoid` and `LeanExport.dumpEnv` (all private + public `constNames`) → `nanoda_bin`. |
| Verified-SAT Tier | `Wrela/Proof/` bitvector proofs using `bv_decide` (`Lean.Meta.nativeEqTrue`), where `wrela-audit` allows an extra `.axiomInfo` **iff** its type is `Std.Tactic.BVDecide.Reflect.verifyBVExpr <e> <c> = true`, `<e>`/`<c>` are pure/axiom-free, **and** `wrela-audit` re-evaluates compiled `Reflect.verifyBVExpr e c == true` directly. |
| Leaf Math Package (`proofs/lakefile.toml`) | Separate Lake workspace (`[[require]] name = "wrela" path = ".."` + `mathlib` `v4.36.0` + matching `proofs/lean-toolchain` and `[leanOptions]`) depending strictly on pure `WrelaSpec` (`Theory -> Spec <- Impl`). |
| `DeckIR` | Allocation-free, ~15-construct Core WebAssembly 2.0 + SIMD128 Lean eDSL emitting strictly `deck.wasm` (`<= 80 KiB`, proven `evalWasmBytes (emitWasm m) = evalDeckIR m` via `parseWasm`). |
| `WgslIR` | Typed Core WebGPU 1.0 WGSL Lean eDSL covering all `<= 8` fixed shaders (`deck_micro12..admin`, `deck_trace`, `deck_visbuf`, `deck_present`) with static SRAM, binding, `FtzRel`, and uniform barrier proofs. |
| `JsEmit` | Two-level staged Lean 4 eDSL (`Code α` with staged `for_`/`switch_`/`letMut`/`await_`/`tryCatch`/`class_`) emitting the fixed game-agnostic browser shell: `web/host.gen.js`, `web/audio-worklet.gen.js`, `web/io.gen.js`, `web/ui.gen.js` (`~10`-op `UI_COMMIT` DOM/ARIA projector), `web/index.gen.html` (`~25` L), and `web/styles.gen.css` (`~120` L). |
| Warm Chromium Server | A persistent pinned headless Chromium instance managed by `w` over localhost HTTP + WebSocket/CDP (Dawn/Metal on macOS, Dawn/Vulkan on `pop-os`) that hot-reloads `.wreel` bundles for `w check`/`shot`/`clip`/`diff`/`perf`/`soak`/`gate` and idle-exits after `20` min on `<= 16 GiB` laptops. |

## 4. Hard architectural rules

Obey these fourteen rules in every commit from Commit #1 (with cumulative stage gates tracked monotonically by `tools/stage-gate.json` `0..6`):

1. **Zero-human spec governance (`Genesis Laws` + Observable-Preserving Monotonic Refinement + Locked Auditor).** Freeze `Wrela/Spec/Genesis.lean`, `Wrela/Impl/Audit/`, and `Wrela/Impl/Cli/SpecRatify.lean` in `tools/spec-lock.json`. Every locked `Wrela/Spec/*.lean` may transitively import **only** `Init.*`, `Std.*`, and other locked `Wrela/Spec/*.lean` (zero `Wrela/Impl/` imports). Lock each stage’s draft specs in a spec-lock-only commit at stage exit via `w spec --ratify` (the mixed `Spec`+`Impl` commit ban applies strictly to already-locked specs). To evolve a locked spec `V1 → V2`, add `V2` plus a Pure-Kernel refinement proof in `Wrela/Spec/Refinements/` proving `V2 impl → V1 (project impl)` **and** `ObsV1 (project impl) = ObsV2 impl` on concrete `Genesis` byte observables, migrate `Impl`/`Proof` in the next commit, and delete `V1` + refinement bridge in a cleanup commit.
2. **Require refinement-to-bytes specs + staged hardware witnesses.** Ban tautological specs detached from executable bytes. Every locked spec must bind directly to executable decoders/interpreters, keep all `Wrela/Spec/*.lean` files strictly Pure-Kernel Tier (placing any SAT-discharged witness proofs in `Wrela/Proof/`), and pass stage-appropriate hardware witnesses (`Stage 0`: `DeckOracle` + synthetic `.wreel`; `Stage 1`: Chromium V8 + Dawn/Tint + optional offline `naga`; `Stage 2`: warm headless Chromium WebGPU; `Stage 5`: `SCENE 21`/`22` `JUDGE=true`) plus every Red-Team `witness_reject_*` exploit.
3. **Enforce Lean `v4.36.0` `.olean.private` Structural Kernel Audit (`wrela-audit`).** Run `wrela-audit` as a **standalone executable** invoked by `w check` (so `w`, `wrela`, `wrela-daemon`, and `deck-oracle` contain zero `Lean.*` module roots in `transImports`). `wrela-audit` loads environments via `Lean.importModules (loadExts := true) (level := .private)` and enforces:
   - Scoped to ALL project namespaces (`Wrela.*`, `Theory.*`, `ProofMath.*`): **zero** `sorryAx`, `.opaqueInfo` (`partial`), `isUnsafe`, `@[csimp]`, `@[implemented_by]`, `@[extern]`, or `@[init]` — **zero exceptions** (no C FFI exists anywhere in the project).
   - **Pure-Kernel Tier** (all `Wrela/Spec/*.lean`, `Genesis`, `Certifier`, `SimRollback`, `GpuRing`, `UiA11y`, `AudioRing`, `FrontendSema`, `GameInvariants`): allow strictly `[propext, Classical.choice, Quot.sound]`, verified by built-in `leanchecker-paranoid` AND `LeanExport.dumpEnv` (passing all public + private `Wrela.*` `constNames` explicitly, never `!·.isInternal`) piped into `nanoda_bin` (`unpermitted_axiom_hard_error: true`, cached by `(module, transitive-import .olean SHA-256)` in `w check` and uncached in `w gate`; do not use broken `lean4lean`).
   - **Verified-SAT Tier** (`Wrela/Proof/` only): because Lean `v4.36.0`’s `Lean.Meta.nativeEqTrue` injects a plain `.axiomInfo` per `bv_decide` goal, allow an extra `.axiomInfo` **iff** its type is `Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr <e> <c>) Bool.true`, `<e>` and `<c>` depend on zero axioms/`unsafe`/`extern`/`partial`/`opaque` decls, **AND** `wrela-audit` reifies `<e>`/`<c>` from `.olean.private` and executes compiled `Reflect.verifyBVExpr e c == true` directly (blocking `native_decide` and forged `axiom`/`addDecl` smuggling).
4. **Enforce Zero-Stub Completeness (`0` wildcards, `100%` opcode coverage).** Pattern-match exhaustively on closed inductive `FluxOp`, `PhaseOp`, `RingOp`, `UiOp`, `DeckIR`, `WgslIR`, and `WrelaAst` enums. Audit both source CST (`Lean.Parser.parseFile`) and elaborated `Matcher`/`casesOn` IR in `.olean.private` to ban both `| _ =>` and named catch-all variable arms. Hard-fail `w check` on `sorry`, `panic!`, `unreachable!`, `TODO`, `FIXME`, `unimplemented`, or `< 100%` (`N/N`) live opcode differential coverage across active stage targets.
5. **Enforce Zero-Leak Language & Dependency Lock (`tools/deps-lock.json`, `layers` Rule 12) from Commit #1.** Scan `git ls-files` plus file shebangs on every `w check`:
   - **Handwritten code files in git:** strictly `.lean` (`Wrela/`, `proofs/`) and strictly `.wrela` (`lib/`, `game/`). **`0`** `.rs`, `.ts`, `.js`/`.mjs` (non-`.gen.js`), `.py`, `.sh`, `.c`, `.cpp`, `.m`, `.h`, `.wgsl` (non-generated), extensionless Python/Bash scripts, `Cargo.toml`, `package.json`, `node_modules/`, or Python venvs.
   - **Root `lakefile.toml` external Lake deps & `extern_lib`s:** **`0`** external deps, **`0`** `extern_lib`s.
   - **Leaf `proofs/lakefile.toml` external Lake deps:** `[[require]] name = "wrela" path = ".."` + `[[require]] name = "mathlib"` (`v4.36.0`), with all `10` package entries of `proofs/lake-manifest.json` SHA-256 pinned in `tools/deps-lock.json` and matching `proofs/lean-toolchain` + `[leanOptions]`.
   - **Third-party native C libraries:** **`0`**. External devloop tools only: pinned headless Chromium binary (plus optional `naga` CLI and `ffmpeg` for `w clip`, never linked or shipped).
   - **Generated artifacts:** `web/*.gen.{js,html,css}`, `deck_*.wgsl`, and `deck.wasm` carry `@generated by wrela-lean` and match Lean’s emitters byte-for-byte. Zero generated C/ObjC files anywhere.
6. **Keep `.wrela` game repos `100%` zero-Lean and keep `.wrela` `VCGen` sound and decidable.** Never require `lean`, `lake`, `mathlib`, or external `cadical` in a `.wrela` game repo or in `wrela-daemon`. Enforce in `VCGen`:
   - Model `Sim` as an explicit store array over masked `(base + off) & (sim_mask & !(W - 1))` (handling `SimRef<T>` aliasing & wrap soundly).
   - Require `decreases` (or acyclicity) and explicit `modifies` frames (havocing writable state at call sites) on verified recursive/impure `fn`s, and explicit `invariant` clauses on loops with trip count `> 64`.
   - Ban raw `f32` inside BitVec/LIA VCs (verify `field fn`s strictly via `FluxIR` `FtzRel` abstract-interpreter predicates); route linear `i64`/`Q32.32` to Presburger LIA + E-Graph, seasonal ciphers to E-Graph round-by-round invertibility (`dec(enc(x)) = x`), bounded CCG unambiguity to proven CYK chart DP, counter-spell reachability to proven BFS fixed-point, and finite `BitVec` goals to conflict-capped pure-Lean CDCL + `Std.Tactic.BVDecide.LRAT.check`.
   - Split verdicts cleanly into `.proved | .refutedConcrete cex` (verified `vc.eval cex == false`) `| .failedAbstract diag`. Hash transitive imported contract signatures in `wrela-daemon`’s incremental VC cache. Route unbounded proofs strictly through offline `wrela prove --export-lean` emitting obligations over `Wrela.Spec.FrontendSema` IR (never discharging `.wrela` obligations).
7. **Invert the continuous-math dependency arrow (`Theory -> Spec <- Impl`).** Declare concrete `BitVec 32` / `Int × Nat` outward-rounding constants in zero-Mathlib `Wrela/Spec/FluxBoundsConst.lean` (exported by `WrelaSpec`). `Wrela/Impl/` imports only `Wrela/Spec/FluxBoundsConst.lean`. `proofs/` sits strictly *above* root with Mathlib and proves those constants sound over `ℝ`. Never run `cd proofs && lake build` concurrently with root `lake build`.
8. **Enforce complete WGSL §14.6 + `±2^-126` FTZ + `SlopeBox`/Brick/`4D CCD4` outward-rounding soundness.**
   - Jump across `(-2^-126, +2^-126)` to `±MIN_POSITIVE_NORMAL` (`±0x0080_0000`).
   - Enforce `[-π, π]` range reduction before applying `sin`/`cos` `2^-11` abs bounds; parameterize `exp2` by interval `|x|_hi`; check finite-range closure (`65504` / `2^-14` for `r16float`, `FLT_MAX` for `f32`).
   - Gate `miss_ahead` on outward-rounded `fl_down(m_fl - ε_grad) ≥ 0`; clamp `SlopeBox` `tangent_step` to `min(t_exit(B), fl_down(t + fl_down((f_lo - L * δ_ray_pos) / (-m_lo))))` on continuous `Gamma`-free boxes; subtract convex trilinear cell sagitta `(√3 / 2) h · L` plus `r16float`/8-bit quantization from baked bricks; center `4D CCD4` time intervals on `t_hi` including rotational `‖ω‖ · R_max` (`∞` on `DynamicTopology`).
9. **Keep compilation and `.wrela` verification 100% deterministic (zero wall-clock timeouts).** Use deterministic `maxConflicts` and `maxSteps` budgets across all SAT, LIA, E-Graph, and PGO passes so identical `.wrela` inputs produce bit-identical `.wreel` binaries on every machine.
10. **Fix `SIM` rollback, `VEC3`, `undo_ring`, and `Memory`/`Table` contracts by construction.**
    - **Delete both `LD_VEC3` and `ST_VEC3` from `PhaseOp`** (lower both identically in `PhaseIR -> PHASE` to `3` individually masked `32`-bit lane accesses after `V128_LANE` extraction, eliminating 2-cacheline straddling, guard-pad state leakage, and wrap mismatch).
    - Size `undo_ring >= 2 * sim_total_lines * sizeof(UndoEntry)` with snapshot overflow fallback. Keep fixed `sim_total_lines` `cow_saved_bitmap` + `hash_dirty_bitmap` gated by **one inline `gate_bitmap`** cleared on **both** `SIM_MARK` and `SIM_HASH` (preserving the 4-op inline JIT hot check while guaranteeing zero stale hashes on repeat writes, zero nested-mark misses, and zero double-XOR on `SIM_COMMIT`/`SIM_DELTA_DEC`). Return full 128-bit `SIM_HASH` as `(i64, i64)` into `(r[rd], r[rd+1])` (WebAssembly JS-API safe).
    - Unify `phase_vm`, `phase_jit`, and `flux_jit` inside `deck.wasm` onto one fixed-size (`initial == maximum`, zero `memory.grow`) non-shared `WebAssembly.Memory` (`shared: false`), export/import the `256`-slot `WebAssembly.Table` cleanly, and tag `64..127` spell LRU handles with a generation counter.
11. **Model WebGPU `upload_belt`, `MAP_READ` staging pool, and devloop `timestamp-query` explicitly.** Stage mid-ring `UPLOAD_SLAB`/`SET_FRAME_UBO`/`PRESENT` through an `upload_belt` `copyBufferToBuffer` + `256 B`-aligned dynamic UBO ring offsets inside a single `CommandEncoder` (enforcing `bytesPerRow % 256 == 0`). Model a double-buffered `MAP_READ | COPY_DST` staging pool (`Idle | Submitted | Mapping | Mapped`) for async post-submit `CMD_READBACK`. Enable optional `timestamp-query` strictly when devloop `w perf` launches Chromium with `--enable-dawn-features=allow_unsafe_apis`; keep shipping browser boot at `requiredFeatures: []`.
12. **Ban dependent-type index gymnastics in runtime and compiler code.** Author `Frontend`, `DeckIR`, `WgslIR`, `JsEmit`, `FluxIR`, `PhaseIR`, and `Certifier` with unindexed types (`Array`, `ByteArray`, `BitVec 32`, `UInt32`, `Nat`) + separate propositional invariants closed by `bv_decide`, `grind`, and `omega`.
13. **Stay strictly Core WebGPU 1.0 and `@exact` bit-identical.** Keep `<= 8` `deck_*.wgsl` modules, `2` bind groups (`<= 4` storage buffers, `3` filtered textures, `0` unfilterable `R32Float` textures, `0` storage textures, `<= 16,384 B` `var<workgroup>`), async WASM instantiate whenever `> 4 KiB`, working `64 KiB` audio SAB **and** real non-COI `MessagePort` PCM ring fallback, zero `backdrop-filter`, and exact `-0.0` / trap-free `DIV`/`REM` parity.
14. **Cite every external tool and mathematical method in `docs/citations.md`.** Record pinned Chromium, `wasm-opt`, optional `naga`/`ffmpeg`, Lean `v4.36.0`/Mathlib, and every mathematical method carried from `wrela-next`.

## 5. Top-down architecture specification

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  PURE `.wrela` WORLD / GAME LAYER (`lib/`, `game/` — ZERO Lean installed!) │
│  • Standalone `.wrela` files (`field fn`, `kernel flux fn`, `fn`,          │
│    `fiber fn`, `@exact`, SI units, `Surface`/`Field<T>`, decidable         │
│    `requires`/`ensures`/`invariant`/`decreases`/`modifies`/`prove`)        │
│  • Separable into standalone pure-`.wrela` game repos depending ONLY on    │
│    the compiled `wrela` binary (`< 30 ms` incremental, `<= 50 MiB` daemon) │
└───────────────────────────────┬────────────────────────────────────────────┘
                                │ compiled & verified by standalone `wrela`
┌───────────────────────────────▼────────────────────────────────────────────┐
│  ROOT `lakefile.toml` (`0` external deps, `0` `extern_lib`, `0` C/ObjC!)   │
│                                                                            │
│  `WrelaSpec` (`lean_lib`, pure Lean)                                       │
│  • `Wrela/Spec/`: `Genesis.lean` + 15 Pure-Kernel locked specs             │
│  • `Wrela/Spec/Refinements/`: additive `V2 → V1` + `Obs` equality bridges  │
│                                                                            │
│  `Wrela/Impl/` (`0` Mathlib; `0` `@[extern]`; `0` `Lean.*` module roots in │
│                `w`, `wrela`, `wrela-daemon`, `deck-oracle`)                │
│  1. Pure Wrela Frontend (`Lexer`, `Parser`, linear `Sema`, `Lower`,        │
│     `VCGen`, LIA + E-Graph invertibility + CYK + BFS + CDCL+`LRAT.check`)  │
│  2. RVSDG Compiler (`FluxIR`/`PhaseIR` + deterministic PGO + cached TV)    │
│  3. ISA, Certifier, `DeckOracle` daemon (`100%` closed-enum coverage)      │
│  4. `DeckIR` (~15-op Core WASM 2.0 eDSL)                                   │
│     └──► `emitWasm` (+ proven `evalWasmBytes = evalDeckIR`) ──► `deck.wasm`│
│  5. `WgslIR` (Core WebGPU 1.0 eDSL) ──► `<= 8` `deck_*.wgsl`               │
│  6. 2-Level Staged Browser Shim (`JsEmit` `Code α` + `upload_belt` +       │
│     `MAP_READ` pool + fixed `~10`-op `UI_COMMIT` DOM/ARIA projector)       │
│     └──► `web/{host,audio-worklet,io,ui}.gen.js`, `index.gen.html`, `css`  │
│  7. Native `w` CLI (spawns standalone `wrela-audit` exe + warm headless    │
│     Chromium CDP server; includes `layers`, `wrela-sim`, PNG/DEFLATE/JSON) │
│                                                                            │
│  `Wrela/Proof/` (`0` Mathlib — Pure-Kernel + re-evaluated `bv_decide` SAT) │
└───────────────────────────────▲────────────────────────────────────────────┘
                                │ (imports `WrelaSpec` ONLY — ZERO reverse!)
┌───────────────────────────────┴────────────────────────────────────────────┐
│  LEAF `proofs/lakefile.toml` (`[[require]] name="wrela" path=".."` +       │
│  `mathlib` v4.36.0; matching `proofs/lean-toolchain` + `[leanOptions]`)    │
│  `proofs/Theory/`: Air · Bernstein · Taylor · Motion · FloatError · CCD4   │
│  `proofs/ProofMath/`: proves `Wrela/Spec/FluxBoundsConst` over `ℝ → f32`   │
└────────────────────────────────────────────────────────────────────────────┘
```

### 5.1 Spec Governance, Standalone `wrela-audit`, and `tools/deps-lock.json`

1. **`Wrela/Spec/Genesis.lean` (immutable):** Imports strictly `Init.*`/`Std.*`, defines concrete byte-level observable extractors (`Obs`), and defines the `7` permanent safety laws (`SandboxContained`, `WcetHalts`, `RewindExact`, `ExactBitDet`, `NoVramAlias`, `UniformBarrier`, `EnclosureSound`).
2. **`tools/spec-lock.json`:** Pins SHA-256 of `Genesis.lean`, `Wrela/Impl/Audit/`, `Wrela/Impl/Cli/SpecRatify.lean`, every locked `Wrela/Spec/*.lean` (all Pure-Kernel Tier), and every cumulative Red-Team `witness_reject_*` name.
3. **Automated Zero-Human Ratification (`w spec --ratify <Spec.lean>`):** Succeeds strictly when:
   - The commit modifies zero files in `Wrela/Impl/` or `Wrela/Proof/` (for already-locked specs, changes are strictly spec-lock-only commits).
   - Every transitive `Wrela.*` import of `<Spec.lean>` is already locked in `tools/spec-lock.json` (zero `Wrela/Impl/` imports).
   - If upgrading `V1 → V2`, a Pure-Kernel proof in `Wrela/Spec/Refinements/` passes `nanoda_bin` proving `∀ impl, V2 impl → V1 (project impl)` **and** `∀ impl, ObsV1 (project impl) = ObsV2 impl`, preserving every prior `witness_reject_*`.
   - Every `witness_accept` passes against the stage’s active hardware targets (`tools/stage-gate.json`) and at least `2` independent fresh-context Red-Team review logs confirm `0` spec-bypass exploits.
4. **Standalone `wrela-audit` executable (`Wrela/Impl/Audit/`):**
   - Loads modules via `Lean.importModules (loadExts := true) (level := .private)`.
   - Enforces zero `sorryAx`, `.opaqueInfo` (`partial`), `isUnsafe`, `@[csimp]`, `@[implemented_by]`, `@[extern]`, or `@[init]` across **all** project namespaces (`Wrela.*`, `Theory.*`, `ProofMath.*` — zero exceptions).
   - On Pure-Kernel modules: runs `leanchecker-paranoid` AND `LeanExport.dumpEnv` (explicitly passing all public + private `constNames`) piped into `nanoda_bin` (`unpermitted_axiom_hard_error: true`, cached by `(module, transitive-import .olean SHA-256)` in `w check`, uncached in `w gate`).
   - On Verified-SAT `Wrela/Proof/` modules: verifies every non-standard `.axiomInfo` has type `Std.Tactic.BVDecide.Reflect.verifyBVExpr <e> <c> = true` with pure/axiom-free `<e>`/`<c>` **and** executes compiled `Reflect.verifyBVExpr e c == true` directly.
   - Verifies zero `Mathlib` or `Lean` module roots (`mod.getRoot != `Lean && mod.getRoot != `Mathlib`) in `transImports` of `w`, `wrela`, `wrela-daemon`, and `deck-oracle`.
   - Audits `Lean.Parser.parseFile` CST + elaborated `Matcher`/`casesOn` IR for zero wildcard (`_`) or variable catch-all arms on closed enums, and audits `git ls-files` + file shebangs + `proofs/lake-manifest.json` (`10` entries) against `tools/deps-lock.json`.

### 5.2 The 15 Lockable Pure-Kernel Specifications (`Wrela/Spec/`)

*(All `15` `Wrela/Spec/*.lean` files are strictly Pure-Kernel Tier; any SAT-discharged witness or theorem proof lives in `Wrela/Proof/`.)*

| Spec File | Proof Tier (`Wrela/Proof/`) | Locked Contract (`structure Verified*`) | Staged Hardware / Negative Witnesses |
| --- | --- | --- | --- |
| `Spec/Genesis.lean` | Pure-Kernel (immutable) | `Init`/`Std` only; byte-level `Obs` extractors + `7` permanent safety laws | Concrete positive & negative models for all `7` laws |
| `Spec/FluxIsa.lean` | Verified-SAT | Closed `FluxOp` enum (`0` wildcards), Formats R/M/I/S/P/C/E, `f12` normal/zero validity, `OP_EXT` even-PC alignment, `FtzRel`, `@exact` bit laws, WCET fuel | Synthetic `FLUX` (Stage 0) -> `SCENE 21` SDF subtape (Stage 5); odd-PC `OP_EXT`, NaN `f12` (reject) |
| `Spec/PhaseIsa.lean` | Verified-SAT | Closed `PhaseOp` enum (`0` wildcards, `LD_VEC3`/`ST_VEC3` deleted — lowered to `3 × LD_32`/`ST_32`), `code >> 3` bands, natural-alignment bitmask sandbox (`W ∈ {1,2,4,8,16}`), trap-free `DIV`/`REM`, branchless `MEM_COPY_R` clamp | Loop + `3×ST_32` + `MEM_COPY_R` (accept); `DATA` write, `u32` clamp underflow (reject) |
| `Spec/Certifier.lean` | Pure-Kernel | Refinement-to-bytes `certifyWreel` soundness: `.ok` implies WCET `<= W_tier`, `first_write(60) >= last_read(61..63)` + remapped `58, 59`, `vmBranchTarget == jitBranchTarget`, zero jump into `W1`, zero `vram_alias` slab overlap | Full certified `.wreel` (accept); early-clobber macro, overlapping slab pass, `W1` jump (reject) |
| `Spec/SimRollback.lean` | Pure-Kernel | Unified `RegionLayout`, `undo_ring >= 2 * sim_total_lines * sizeof(UndoEntry)` + snapshot overflow fallback, single inline `gate_bitmap` (cleared on `SIM_MARK` & `SIM_HASH`) gating `cow_saved_bitmap` + `hash_dirty_bitmap`, full 128-bit `(i64, i64)` `φ_norm` XOR-128 `SIM_HASH`, `SIM_DELTA_ENC`/`DEC` round-trip (algebraic `BitVec` proofs) | Nested `SIM_MARK` + repeat write after `SIM_HASH` + `SIM_COMMIT` + delta sync (accept); stale repeat-write hash, double-XOR, `undo_ring` overflow (reject) |
| `Spec/DeckWasm.lean` | Verified-SAT | Core WASM 2.0 + SIMD128 (`~45` ops), proven `evalWasmBytes (emitWasm m) = evalDeckIR m` (via `parseWasm`) for `DeckIR.WF m`, fixed-size (`initial == maximum`) non-shared `Memory`, imported/exported `256`-slot `Table` with generation-tagged `64..127` spell LRU, `phase_jit`/`flux_jit` bit-exact refinement (`-0.0` `bitselect`, unfused `@exact` `FMA`), and `< 1.5 KiB` `MODAL16` AudioWorklet WASM emission | `.wreel` + `MODAL16` on Chromium V8 (accept); `pmin` `-0.0` mismatch, detached memory, stale LRU `funcref` (reject) |
| `Spec/GpuRing.lean` | Pure-Kernel | Closed `13`-op `RingOp` (`0` wildcards), exact `32 B` `RingCmd` & `64 B` `DispatchUbo`, `upload_belt` `copyBufferToBuffer` + `256 B`-aligned dynamic UBO offsets inside single `CommandEncoder` (`bytesPerRow % 256 == 0`), double-buffered `MAP_READ` staging pool (`Idle | Submitted | Mapping | Mapped`) for async `CMD_READBACK`, indexed `Idle`/`InCompute`/`InRender` pass states, Core WebGPU 1.0 limits (`requiredFeatures: []` in shipping mode; optional `timestamp-query` strictly in devloop `w perf`), `> 4 KiB` async WASM, COI SAB + non-COI `MessagePort` PCM ring | Frame ring on headless Chromium Dawn/Metal & Dawn/Vulkan (accept); mid-encoder `writeBuffer` race, `MAP_READ` reuse while `Mapping`, `bytesPerRow = 300`, `128 B` UBO, `Read`+`ReadWrite` same slab (reject) |
| `Spec/UiA11y.lean` | Pure-Kernel | Closed `~10`-op `UiOp` (`Region`, `Dialog`, `Button`, `Input`, `LiveRegion`, `List`, `Table`, `Slider`, `SvgPath`, `FocusGroup`, `0` wildcards), game-agnostic `UI_COMMIT` binary diff protocol, required non-empty `label` + valid WAI-ARIA 1.2 role on interactive nodes, static WCAG AAA contrast (`>= 7:1` text, `>= 4.5:1` UI via IEC 61966-2-1 luminance), modal focus-trap & restore-on-close, BFS keyboard + gamepad reachability, zero `backdrop-filter`, `:focus-visible`, `prefers-reduced-motion`, and `forced-colors` | Live Chromium CDP `Accessibility.getFullAXTree` on `SCENE 22` duel + grimoire UI (accept); unlabeled button, `3:1` low-contrast pair, mouse-only control, `backdrop-filter` CSS (reject) |
| `Spec/WgslVm.lean` | Pure-Kernel + SAT | Core WGSL 1.0 semantics covering all `<= 8` modules (`deck_micro12..admin` with `9 x vec4u` incl. `acc`, `deck_trace`, `deck_visbuf`, `deck_present`), `sh_prog` `workgroupUniformLoad`, `<= 16,384 B` SRAM, `FLUX` refinement under `FtzRel`, zero divergent `workgroupBarrier()` | Emitted `deck_*.wgsl` validated by Dawn Tint + optional offline `naga` (accept); barrier inside divergent `if` (reject) |
| `Spec/CompilerTV.lean` | Pure-Kernel + SAT | Formal RVSDG operational semantics for `FluxIR` and `PhaseIR`, verified E-Graph rewrite table, deterministic `maxSteps`/`maxConflicts` PGO, digest-cached Translation Validator soundness (keyed by full context: `ValueFacts`, `AccuracyClass`, `MDT`, region masks) | Compiled pass fixtures (accept); unsound FMA under `@exact`, stale TV cache across changed `AccuracyClass` (reject) |
| `Spec/FrontendSema.lean` | Pure-Kernel + SAT | Formal Pure `.wrela` AST, typing/SI-unit/linear `MemToken`/`TileToken`/`SCRATCH`-across-`yield` soundness, `Frontend -> FluxIR/PhaseIR` lowering refinement, explicit masked `Sim` store array + `decreases` + `modifies` + loop `invariant` `VCGen` soundness, `VerifyResult` (`.proved` → holds; `.refutedConcrete cex` → `vc.eval cex == false`; `.failedAbstract`), polynomial solver soundness (LIA, E-Graph invertibility, CYK, BFS, CDCL+`LRAT.check`) | `table.wrela` + `parry.wrela` contracts (accept); recursive `fn bad() ensures false`, `SimRef` alias bug, `SCRATCH` across `yield`, broken cipher returning concrete counterexample (reject) |
| `Spec/CryptoWreel.lean` | Pure-Kernel + SAT | Canonical `.wreel` container decode/encode (`parse (serialize x) = some x`, bounded allocation), RFC 8032 Ed25519 + FIPS 180-4 SHA-256 verification, canonical `#replay` / `SIM_DELTA` wire framing | Signed `.wreel` + NIST/RFC 8032 vectors (accept); forged signature, truncated/non-canonical packet (reject) |
| `Spec/AudioRing.lean` | Pure-Kernel | Lock-free SPSC audio ring index wrap safety (`64 KiB` SAB / non-COI `MessagePort` PCM ring), finite `[-1.0, 1.0]` sample clamping (`0` NaN/Inf spikes) | Live 48 kHz `MODAL16` AudioWorklet stream (accept); index wrap race, NaN sample escape (reject) |
| `Spec/SpatialBvh.lean` | Pure-Kernel + SAT | Conservative Morton/LBVH overlap completeness (`object_overlaps_query → returned_by_query`) and capability-mask filtering (`SPATIAL_QUERY_MASK`) | `SCENE 22` parry clash spatial query (accept); missed overlapping AABB (reject) |
| `Spec/FluxBoundsConst.lean` + `Spec/GameInvariants.lean` | Leaf Mathlib (`proofs/`); Pure-Kernel (`GameInvariants`) | Concrete `BitVec 32` / `Int × Nat` WGSL §14.6 per-op error, `±2^-126` FTZ, `[-π, π]` trig, `|x|_hi` `exp2`, `r16float` (`65504`/`2^-14`) + convex brick sagitta `(√3/2) h·L`, `SlopeBox` `miss_ahead`/`tangent_step` bounds, `t_hi`-centered `4D CCD4` (`‖ω‖·R_max`); parametric §16 parry liveness, deterministic `#replay`, CCG unambiguity, bijective seasonal cipher, counter-spell reachability | `SCENE 21` `SlopeBox`/convex `tangent_step` + `SCENE 22` duel cipher `.wrela` (accept); `0`-ULP bound, `2^-149` subnormal bound, unreduced `sin`, ambiguous homonym lexicon (reject) |

### 5.3 Clean-Room Repository Topology (`0` C/ObjC, `0` Native Third-Party Libs)

```text
wrela-lean/
├── lean-toolchain        # `leanprover/lean4:v4.36.0`
├── lakefile.toml         # Pure declarative ROOT manifest (`0` external deps, `0` `extern_lib`!)
├── Wrela/                # 100% Lean 4 toolchain, browser runtime emitters, & CLI
│   ├── Spec/             # `Genesis.lean` + 15 Pure-Kernel locked specs + `Refinements/`
│   ├── Impl/             # Frontend, Ir, Isa, Certify, Deck, Wgsl, JsEmit, Codec (PNG/DEFLATE/JSON),
│   │                     # Daemon, Audit (standalone exe), Cli (`w` + warm Chromium CDP server)
│   └── Proof/            # Zero-Mathlib proofs (Pure-Kernel + re-evaluated `bv_decide` SAT)
├── proofs/
│   ├── lean-toolchain    # Exact match: `leanprover/lean4:v4.36.0`
│   ├── lakefile.toml     # LEAF manifest (`[[require]] name="wrela" path=".."` + `mathlib` v4.36.0)
│   ├── lake-manifest.json# All 10 entries SHA-256 pinned in `tools/deps-lock.json`
│   └── Theory/           # `Air`, `Bernstein`, `Taylor`, `Motion`, `FloatError`, `CCD4`, `SGGX`
├── lib/                  # 100% Pure `.wrela` (`std/`, `std/ui.wrela`, `kit/shapes/`, `engine/`) — ZERO Lean!
├── game/                 # 100% Pure `.wrela` (`world/`, `rules/`, `ui/`, `SCENE 0..22`) — ZERO Lean!
├── tools/
│   ├── stage-gate.json   # Monotone active stage (`0..6`) controlling cumulative Section 7 gates
│   ├── spec-lock.json    # Locked `Genesis`, `Audit`, `SpecRatify`, & `Wrela/Spec/` SHA-256s
│   ├── deps-lock.json    # Hard two-layer language lock (`0` C/ObjC, `0` native C libs)
│   ├── cost-budget.json  # Dual-level WGSL + `.wreel` pass budgets
│   └── goldens/          # Ratified golden PNGs
└── web/                  # Strictly `@generated` game-agnostic shell (`host.gen.js`, `audio-worklet.gen.js`,
                          # `io.gen.js`, `ui.gen.js`, `index.gen.html`, `styles.gen.css`, `deck.wasm`, `deck_*.wgsl`)
```

### 5.4 Pure `.wrela` Frontend & Built-In Decidable Verifier (`Wrela/Impl/Frontend/`)

1. **Lexer, Parser, & Linear `Sema`:** Parses Pure `.wrela` into a closed `WrelaAst` (`0` wildcards), enforces ownership, linear `MemToken`/`TileToken`, zero `SCRATCH` across `yield`, acyclic `fiber fn` graphs, `decreases` + `modifies` on verified `fn`s, `invariant` on loops with trip count `> 64`, SI units, and `0` raw SDF primitives in `game/world/`. Lowers `Surface`/`Field<T>` via build-time static partial evaluation directly into `FluxIR`/`PhaseIR` RVSDGs with explicit `let`-DAG sharing.
2. **Built-In Decidable Verifier (`VCGen` + Proven Pure-Lean Solvers, `0` `Lean.*` / `0` external `cadical`):**
   - **Physical contracts on `field fn` (`< 5 ms`):** Automatic `NoNaN`, SI units, and compositional `FluxIR` `FtzRel` bounds (`Lipschitz`, `AABB`, `SlopeBox`, `TimeRate`, WGSL §14.6 + `±2^-126` FTZ outward rounding).
   - **Decidable `requires`/`ensures`/`prove` solver pipeline:** Models `Sim` as an explicit masked store array; bans raw `f32` in BitVec/LIA VCs; routes linear `i64`/`Q32.32` to proven Presburger LIA + E-Graph, seasonal ciphers to E-Graph round-by-round invertibility (`dec(enc(x)) = x`), bounded CCG unambiguity to proven CYK chart DP, counter-spell reachability to proven BFS fixed-point, and finite `BitVec` VCs (capping 64-bit nonlinear `*`/`/`) to deterministic conflict-capped pure-Lean CDCL emitting LRAT checked by Lean’s **proven `Std.Tactic.BVDecide.LRAT.check`** (`0` `Lean.*` imports, statically links into a `~3 MiB` binary without `libleanshared`).
   - **Verdicts & Caching:** Emits `.proved`, `.refutedConcrete cex` (checked `vc.eval cex == false`), or `.failedAbstract diag` (hard `FAIL`, never silently passes). `wrela-daemon` (`<= 50 MiB` RSS, `< 30 ms` incremental) keys VC cache entries by module hash plus **transitive imported contract-signature hashes**.
   - **Offline Lean export:** `wrela prove --export-lean` emits standalone `.lean` obligations over `Wrela.Spec.FrontendSema` IR strictly for external unbounded proofs.

### 5.5 Browser-Only Runtime: `DeckIR`, `WgslIR`, `JsEmit`, and Warm Headless Chromium CDP Server

1. **`DeckIR` (`Wrela/Impl/Deck/`):** Emits strictly **`web/deck.wasm`** (`<= 80 KiB` raw / `<= 36 KiB` Brotli after `wasm-opt -Oz --enable-simd --enable-tail-call`, `0 B` Lean runtime) with proven `evalWasmBytes (emitWasm m) = evalDeckIR m` (via `parseWasm`) for `DeckIR.WF m`, plus `< 1.5 KiB` `MODAL16` WASM audio modules transferred to `AudioWorklet`.
2. **`WgslIR` (`Wrela/Impl/Wgsl/`):** Emits all `<= 8` Core WebGPU 1.0 shaders (`deck_micro12..admin` with `9 x vec4u`, `deck_trace`, `deck_visbuf`, `deck_present`) with proven `FtzRel` refinement, `<= 16,384 B` SRAM, and uniform `workgroupBarrier()`.
3. **2-Level Staged Browser Shim & Game-Agnostic `UI_COMMIT` DOM/ARIA Projector (`Wrela/Impl/JsEmit/`):** Stages `executeGpuRing` (`upload_belt` `copyBufferToBuffer` + `256 B`-aligned dynamic UBO ring offsets inside one `CommandEncoder`, `bytesPerRow % 256 == 0`, double-buffered `MAP_READ | COPY_DST` pool for async `CMD_READBACK`), Browser APIs (`Code α`), and a fixed `~10`-op `UI_COMMIT` DOM/ARIA projector (`Region`, `Dialog`, `Button`, `Input`, `LiveRegion`, `List`, `Table`, `Slider`, `SvgPath`, `FocusGroup` with unified keyboard+gamepad focus routing) into `web/host.gen.js` (`<= 550` L), `web/ui.gen.js` (`<= 250` L, `<= 0.05 ms/frame` dirty-only DOM patching), `web/audio-worklet.gen.js` (with real non-COI `MessagePort` PCM ring), `web/io.gen.js` (OPFS/IndexedDB/WebTransport/WebSocket), `web/index.gen.html` (`~25` L), and `web/styles.gen.css` (`~120` L typed CSS rules: `:focus-visible`, `prefers-reduced-motion`, `forced-colors`, `display-p3`, zero `backdrop-filter`). All game screens (`wheel`, `grimoire`, `replay`, `shell`) live strictly in Pure `.wrela` (`lib/std/ui.wrela`, `game/ui/*.wrela`), requiring zero HTML/CSS/JS additions to Lean when adding new game UIs.
4. **Warm Headless Chromium Devloop Server (`Wrela/Impl/Cli/BrowserServer.lean`):**
   - Pure-Lean COOP/COEP localhost HTTP server + WebSocket/CDP client managing one persistent headless Chromium tab (Dawn/Metal on macOS, Dawn/Vulkan on Linux `pop-os`).
   - Hot-reloads compiled `.wreel` bundles into the warm tab for `w check` (`<= 200 ms`), `w shot`, `w clip` (piping PNG frames to `ffmpeg`), `w diff`, `w sheet`, `w probe`, `w perf` (`--enable-dawn-features=allow_unsafe_apis` per-pass GPU timestamps), `w soak`, and `w gate`, using pure-Lean PNG/DEFLATE/JSON codecs and idle-exiting after `20` min on `<= 16 GiB` laptops.

## 6. Clean-room implementation stages (`0` stubs, `0` C/ObjC, cumulative gates via `tools/stage-gate.json`)

Execute Stages 0–6 strictly in order inside the clean-room workspace. Advance `tools/stage-gate.json` monotonically at each stage exit. Lock each stage’s specs in a dedicated spec-lock-only commit at stage exit via `w spec --ratify`.

---

### Stage 0: Minimal `w` CLI, `wrela-audit`, `Genesis Laws`, ISA, `Certifier`, `CryptoWreel`, and `DeckOracle`

Goal: Bootstrap Commit #1 with pure declarative `0`-dep root `lakefile.toml`, standalone `wrela-audit`, minimal `w` (`check`, `spec --ratify`), `tools/stage-gate.json = 0`, `tools/deps-lock.json`, immutable `Genesis.lean`, closed-enum `FLUX`/`PHASE` ISAs, executable `.wreel` + `FrameGraph` certifier, `SimRollback`, `CryptoWreel`, `SpatialBvh`, `AudioRing`, and persistent `100%`-coverage `DeckOracle`.

#### Work

1. **Commit #1 bootstrap:** Create `lean-toolchain` (`v4.36.0`), pure declarative `0`-dep root `lakefile.toml`, `tools/stage-gate.json` (`0`), `tools/deps-lock.json`, `Wrela/Spec/Genesis.lean`, standalone `wrela-audit` (`.olean.private` audit, `verifyBVExpr` re-evaluation, cached `LeanExport.dumpEnv` → `nanoda_bin`, `leanchecker-paranoid`, `0` `@[extern]` across all project namespaces, CST+IR zero-wildcard check, `git ls-files` + shebang check), and minimal `w` (`check`, `spec --ratify`); lock `Genesis.lean`, `Wrela/Impl/Audit/`, and `SpecRatify.lean` in `tools/spec-lock.json`.
2. Draft, implement, and prove `FluxIsa`, `PhaseIsa` (`LD_VEC3`/`ST_VEC3` deleted), `Certifier`, `SimRollback` (single `gate_bitmap` + `cow_saved_bitmap` + `hash_dirty_bitmap`, `undo_ring >= 2 * sim_total_lines * sizeof(UndoEntry)` + snapshot fallback, 128-bit `(i64, i64)` `SIM_HASH`, Pure-Kernel algebraic `BitVec` proofs), `CryptoWreel`, `SpatialBvh`, and `AudioRing`, plus persistent binary-framed `DeckOracle` covering `100%` (`N/N`) `FluxOp`/`PhaseOp`.
3. Run independent multi-model Red-Team audit on all `7` Stage 0 specs, add discovered exploit witnesses (`witness_reject_*`), and lock all `7` specs in a spec-lock-only commit via `w spec --ratify`.

#### Done when

`wrela-audit` passes in `< 300 ms` (cached `nanoda_bin`) with `0` forbidden axioms, `0` non-Lean files, `0` `@[extern]` decls, and `0` wildcards; `Genesis` + `Audit` + `7` Stage 0 specs are locked in `tools/spec-lock.json`; `DeckOracle` runs `100,000` differential checks covering `100%` (`N/N`) opcodes in `< 1 s` with `0` mismatches; `tools/stage-gate.json` advances to `1`.

---

### Stage 1: `DeckIR` (`web/deck.wasm <= 80 KiB`) + `WgslIR` (`<= 8` Core WebGPU 1.0 modules)

Goal: Implement and verify `DeckIR` (emitting strictly `web/deck.wasm`) and `WgslIR` (all `<= 8` Core WebGPU 1.0 modules).

#### Work

1. Implement `DeckIR`, `emitWasm`, and proven `evalWasmBytes (emitWasm m) = evalDeckIR m` (via `parseWasm`).
2. Implement `mem_layout` (fixed-size `initial == maximum` `Memory`, imported/exported `256`-slot `Table`, generation-tagged `64..127` spell LRU), `certify_fast`, `phase_vm`, `phase_jit`, `flux_jit` (including `< 1.5 KiB` `MODAL16` WASM audio modules), `sim_cow`, `graph`, `spatial`, and `ed25519` in `DeckIR` and prove against `DeckWasm` + `SimRollback`.
3. Implement `WgslIR` emitting all `<= 8` fixed `deck_*.wgsl` modules (`deck_micro12..admin` with `9 x vec4u`, `deck_trace`, `deck_visbuf`, `deck_present`) with proven `FtzRel` refinement, `<= 16,384 B` SRAM, and uniform `workgroupBarrier()`.
4. Validate `deck.wasm` (`wasm-opt -Oz --enable-simd --enable-tail-call`) on Chromium V8 and all `<= 8` `deck_*.wgsl` on Dawn/Tint + optional offline `naga` (`kept == 0`, VGPR budgets met); Red-Team audit and lock `DeckWasm.lean` and `WgslVm.lean` in a spec-lock-only commit.

#### Done when

`deck.wasm <= 80 KiB` raw (`<= 36 KiB` Brotli, `0 B` Lean runtime), `100%` (`N/N`) opcode parity holds across `DeckOracle` == `deck.wasm` (Chromium V8) == `deck_*.wgsl` (Dawn/Tint + optional `naga`), `10,000` live spell compiles show `0` table/RSS leaks, `DeckWasm` + `WgslVm` are locked, and `tools/stage-gate.json` advances to `2`.

---

### Stage 2: 2-Level `JsEmit` Browser Runtime (`web/*.gen.*`) + Warm Headless Chromium CDP Server

Goal: Build the complete verified browser WebGPU/WASM/AudioWorklet/UI client (`web/*.gen.*`) and the pure-Lean warm headless Chromium CDP server driving devloop rendering and profiling on macOS Metal and Linux Vulkan.

#### Work

1. Implement `upload_belt` + double-buffered `MAP_READ` `executeGpuRing` (`100%` `13/13` `RingOp` coverage, `bytesPerRow % 256 == 0`), the fixed `~10`-op `UI_COMMIT` DOM/ARIA projector (`100%` `UiOp` coverage, unified keyboard+gamepad focus router), and 2-level staged `JsEmit` (`Code α`) emitting `web/host.gen.js` (`<= 550` L), `web/ui.gen.js` (`<= 250` L), `web/audio-worklet.gen.js` (with real non-COI `MessagePort` PCM ring), `web/io.gen.js`, `web/index.gen.html` (`~25` L), and `web/styles.gen.css` (`~120` L, zero `backdrop-filter`).
2. Implement pure-Lean PNG/DEFLATE/JSON codecs and the persistent COOP/COEP HTTP + WebSocket/CDP server (`Wrela/Impl/Cli/BrowserServer.lean`) driving pinned headless Chromium on macOS (Dawn/Metal) and Linux `pop-os` (Dawn/Vulkan), including `--enable-dawn-features=allow_unsafe_apis` GPU timestamps for `w perf` and `Accessibility.getFullAXTree` auditing for `w web --check`.
3. Red-Team audit and lock `Wrela/Spec/GpuRing.lean` and `Wrela/Spec/UiA11y.lean` in a spec-lock-only commit.

#### Done when

A standalone `.wreel` test scene with interactive `UI_COMMIT` widgets renders identically on headless Chromium (macOS Dawn/Metal + Linux `pop-os` Dawn/Vulkan) with `< 500 KiB` browser cold boot, `<= 50 ms` Startup Device Calibration, `13/13` `RingOp` + `100%` `UiOp` coverage, `0` `Accessibility.getFullAXTree` violations, `<= 0.05 ms/frame` DOM patch cost, `0` leaks over `1,000` frames, warm reload-to-PNG `< 100 ms`, `GpuRing.lean` + `UiA11y.lean` locked, and `tools/stage-gate.json` advances to `3`.

---

### Stage 3: Dual RVSDG Compiler (`FluxIR` + `PhaseIR`), Deterministic Proof-Guided Opt, and Digest-Cached TV

Goal: Build the complete verified `.wreel` compiler backend with deterministic Proof-Guided Optimization and context-keyed digest-cached Translation Validation.

#### Work

1. Implement `FluxIR` and `PhaseIR` RVSDG IRs, verified E-Graph saturation, deterministic solver suite (Presburger LIA, E-Graph invertibility, CYK, BFS, and conflict-capped pure-Lean CDCL SAT + proven `Std.Tactic.BVDecide.LRAT.check`, `0` `Lean.*` imports, `0` wall-clock timeouts), Ring 2 PGO bisimulation prover, and context-keyed digest-cached Translation Validation.
2. Red-Team audit and lock `Wrela/Spec/CompilerTV.lean` in a spec-lock-only commit.

#### Done when

`100%` of compiled test fixtures pass Translation Validation with bit-identical `.wreel` output across macOS and Linux (`0` nondeterminism), `CompilerTV.lean` is locked, `wrela-audit` passes, and `tools/stage-gate.json` advances to `4`.

---

### Stage 4: Leaf Mathlib `ℝ → f32` Outward-Rounding Proofs (`proofs/lakefile.toml`)

Goal: Prove full WGSL §14.6 per-op outward-rounding + `±2^-126` FTZ + convex brick sagitta + `SlopeBox` + `4D CCD4` bounds in the isolated leaf `proofs/` package (`Theory -> Spec <- Impl`).

#### Work

1. Create `proofs/lean-toolchain` (`v4.36.0`) and `proofs/lakefile.toml` (`[[require]] name = "wrela" path = ".."` + `[[require]] name = "mathlib"` with matching `[leanOptions]`), pin all `10` entries of `proofs/lake-manifest.json` in `tools/deps-lock.json`, and port `Air`, `Bernstein`, `Taylor`, `Motion` proofs into `proofs/Theory/`.
2. Formalize `toReal : BitVec 32 → Option ℝ`, `±2^-126` FTZ jumps, `[-π, π]` trig reduction, `|x|_hi` `exp2`, `r16float` (`65504`/`2^-14`) + convex brick sagitta `(√3/2) h·L`, outward-rounded `miss_ahead`, clamped `SlopeBox` `tangent_step`, and `t_hi`-centered `4D CCD4` (`‖ω‖·R_max`) in `proofs/Theory/FloatError/`.
3. Define concrete rational/`BitVec 32` margins in zero-Mathlib `Wrela/Spec/FluxBoundsConst.lean`, prove them sound in `proofs/Theory/FloatError/`, and wire `SlopeBox`/convex `tangent_step` and `4D CCD4` culling into `FluxIR` and `WgslIR`.
4. Red-Team audit and lock `Wrela/Spec/FluxBoundsConst.lean` in a spec-lock-only commit.

#### Done when

`proofs/` builds with `0` sorry (`lake exe cache get`), root `lakefile.toml` stays at `0` external deps with `0` Mathlib `.olean`/`.o`s in any root binary, `FluxBoundsConst.lean` is locked, and `tools/stage-gate.json` advances to `5`.

---

### Stage 5: Pure `.wrela` Frontend, Built-In Decidable Verifier, `wrela-daemon`, `SCENE 0..22`, and §16 Prototypes

Goal: Implement the standalone Pure `.wrela` frontend (`Lexer`, `Parser`, linear `Sema`, `Lower`, `VCGen` + built-in pure-Lean verifier + `--export-lean`), tiny zero-`Lean.*` `wrela-daemon` (`<= 50 MiB` RSS, `< 30 ms` incremental), port `lib/` and `game/` as pure `.wrela` files (`SCENE 0..22` + §16 Prototype 1 & Prototype 2), and prove standalone pure-`.wrela` game repo operation with zero Lean installed.

#### Work

1. Implement `Wrela/Impl/Frontend/` (`Lexer`, `Parser`, linear `Sema`, `Lower`, `VCGen` with explicit masked `Sim` store array + `decreases`/`modifies`/`invariant`, built-in decidable solver suite + `.proved`/`.refutedConcrete`/`.failedAbstract` verdicts, and offline `wrela prove --export-lean`) and prove soundness in `Wrela/Proof/Frontend/` against `Wrela/Spec/FrontendSema.lean`.
2. Implement persistent zero-`Lean.*` `wrela-daemon` (`<= 50 MiB` RSS, `< 30 ms` incremental recompile, transitive contract-signature VC cache invalidation).
3. Port `lib/std/` (including `lib/std/ui.wrela` with compile-time WCAG AAA contrast & ARIA label types), `lib/kit/shapes/`, `lib/engine/`, and `game/` (`SCENE 0..22` + `game/ui/*.wrela` + §16 Prototype 1 controller parry duel + Prototype 2 CCG deciphering workbench) as Pure `.wrela` files (`0` raw SDF primitives in `game/world/`) with built-in `requires`/`ensures`/`prove` blocks checking parry liveness, deterministic `#replay`, CCG unambiguity (CYK), bijective seasonal cipher (E-Graph invertibility), counter-spell reachability (BFS), and keyboard/gamepad UI reachability (BFS).
4. Run an isolated **Zero-Lean Game Repo Smoke Test**: copy `lib/` + `game/` into a clean temp directory with `PATH` stripped of `lean`, `lake`, `cargo`, `python3`, and `node`, and verify standalone `wrela build` + `wrela test` + `wrela prove` succeed `100%`.
5. Red-Team audit and lock `Wrela/Spec/FrontendSema.lean` and `Wrela/Spec/GameInvariants.lean` in a spec-lock-only commit.

#### Done when

`SCENE 0..22` compile in `< 30 ms` incremental via `wrela-daemon` (`<= 50 MiB` daemon RSS) and render on headless Chromium (macOS Dawn/Metal + Linux `pop-os` Dawn/Vulkan); `SCENE 21` hits `m4_air <= 1.1 ms`, `amd_rdna2_handheld <= 5.0 ms`, `JUDGE=true < 40 ms` with `0` holes, `0` extras, `0` NaNs, `light/* <= 10.0%`; all `.wrela` contracts pass in the zero-Lean isolated repo test; `FrontendSema.lean` and `GameInvariants.lean` are locked; `tools/stage-gate.json` advances to `6`.

---

### Stage 6: Complete Native Lean `w` CLI (`soak`, `gate`, `wrela-sim`) and Final Verification Lock

Goal: Finalize remaining native Lean `w` CLI subcommands (`shot`, `clip`, `diff`, `sheet`, `probe`, `perf`, `golden --ratify`, `pgo --tune`, `test`, `soak`, `gate`, `status`, `trim`, `prune`, `stop`, `wrela-sim`, `layers` Rules 1–12), calibrate `wrela-sim` on live Chromium Dawn GPU timestamps, ratify goldens, and cut over as the canonical repository.

#### Work

1. Implement remaining `w` CLI subcommands (`soak`, `gate`, `wrela-sim` 9-GPU predictor, `layers` Rules 1–12) in `Wrela/Impl/Cli/`.
2. Calibrate `wrela-sim` against live Chromium Dawn `--serial` M4 Metal and `pop-os` Vulkan timestamps (`<= 12%` trained / `<= 18%` unseen error, `0` `FAIL sim-drift`), ratify goldens (`PSNR >= 42 dB`), and lock `tools/cost-budget.json` and `tools/gate.json`.
3. Run uncached `nanoda_bin` across all Pure-Kernel modules, `100,000`-bundle differential soak (`DeckOracle` == `deck.wasm` V8 == `deck_*.wgsl` Chromium Dawn/Metal & Dawn/Vulkan), and full `w gate` sweep on macOS M4 and Linux `pop-os`.
4. Update `AGENTS.md` (removing `film-judge`, native `wrela-host`, and legacy Rust/Python references) and `docs/citations.md`.

#### Done when

All Section 7 verification gates pass at `stage-gate = 6` on both macOS Apple Silicon and Linux `pop-os` with strictly Lean 4 in `Wrela/`+`proofs/` and Pure `.wrela` in `lib/`+`game/`, `0` C/ObjC files, `0` third-party C libraries, `0` stubs, `100%` opcode coverage, `15/15` locked Pure-Kernel specs plus immutable `Genesis Laws` and locked `wrela-audit`, and passing zero-Lean standalone `.wrela` game repo test.

## 7. Verification gates and Trusted Computing Base (TCB)

Gates activate cumulatively per `tools/stage-gate.json` (`0..6`); every active gate must pass on every commit:

1. **Structural Kernel & Zero-Leak Audit (`wrela-audit`, Stage 0+):** `0` edits to `Genesis.lean`/`Wrela/Impl/Audit/`/`SpecRatify.lean`, `0` unratified edits to locked `Spec/` or mixed locked-`Spec`+`Impl` commits, `0` handwritten non-Lean/non-`.wrela` files (`git ls-files` + shebang check), `0` external Lake deps and `0` `extern_lib`s in root `lakefile.toml`, `0` C/ObjC files (handwritten or generated), `0` `Mathlib`/`Lean` module roots in `transImports` of `w`/`wrela`/`wrela-daemon`/`deck-oracle`, `0` CST/IR wildcard or catch-all arms on closed enums, `0` `sorryAx`/`.opaqueInfo`/`isUnsafe`/`@[csimp]`/`@[extern]`/`@[implemented_by]`/`@[init]` in all project namespaces, `100%` re-evaluated `Reflect.verifyBVExpr == true` on every Verified-SAT `.axiomInfo`, and `100%` Pure-Kernel pass under `leanchecker-paranoid` + `LeanExport.dumpEnv` → `nanoda_bin` (cached in `w check`, uncached in `w gate`).
2. **Single commit gate (`w check`, Stage 0+):** Zero warnings, `0` drift on `@generated` `deck.wasm`/`deck_*.wgsl`/`web/*.gen.*`, `100%` (`N/N`) live opcode differential coverage matrix, `100%` `.wrela` contracts pass including isolated zero-Lean game repo check (Stage 5+), `0` holes, `0` extras, `0` NaNs, golden `PSNR >= 42 dB` (Stage 5+), file size `<= 2,500` non-test lines, and dual-level `tools/cost-budget.json` within `+5%`.
3. **Browser runtime & accessibility gate (`w web --check`, Stage 2+):** Warm headless Chromium CDP server on strict Core WebGPU 1.0 (Dawn/Metal on macOS + Dawn/Vulkan on `pop-os`), `deck.wasm <= 80 KiB` raw (`<= 36 KiB` Brotli), `web/host.gen.js <= 550` L, `web/ui.gen.js <= 250` L, `< 500 KiB` cold boot, `<= 50 ms` Startup Device Calibration, `<= 0.05 ms/frame` DOM patch cost, `0` CDP `Accessibility.getFullAXTree` violations, static WCAG AAA contrast, working COI SAB + non-COI `MessagePort` PCM ring audio, zero `backdrop-filter`, and macOS-vs-Linux golden parity (`PSNR >= 46 dB`).
4. **Field-truth & lighting gate (Stage 5+):** `SCENE 21` and `SCENE 22` pass `JUDGE=true` (`0` holes, `0` extras, `0` NaNs), ratified goldens (`PSNR >= 42 dB`), and all `light/*` marks `<= 10.0%`.
5. **Leaf Mathlib proof gate (`w prove --math`, Stage 4+):** Triggered whenever `proofs/` or `Wrela/Spec/FluxBoundsConst.lean` is dirty; `0` sorry.
6. **Performance & devloop budgets:** Warm `w check <= 200 ms`, warm incremental `wrela-daemon` recompile `< 30 ms` (`<= 50 MiB` daemon RSS, `<= 750 MiB` combined RSS with warm Chromium), `SCENE 21` `m4_air <= 1.1 ms`, `amd_rdna2_handheld <= 5.0 ms`, `JUDGE=true < 40 ms`.
7. **Before/after evidence:** Record exact same-machine before and after metrics in every commit message.

### Final Trusted Computing Base (TCB) & Dependency Ledger

| Component | Exact Scope | How it is locked & checked |
| --- | --- | --- |
| Handwritten source files in git | Strictly `.lean` (`Wrela/`, `proofs/`) + `.wrela` (`lib/`, `game/`) — **`0` other code files** | Hard-enforced by `wrela-audit` (`git ls-files` + shebang check) + `tools/deps-lock.json` |
| C / ObjC code & third-party C libraries | **`0` lines (handwritten or generated); `0` third-party C libraries** | Pure declarative `0`-dep root `lakefile.toml` + `0` `@[extern]` in `wrela-audit` |
| Lean `v4.36.0` Pure Kernel + Independent Checker | Upstream Apache-2.0 (`lean-toolchain` + `leanchecker-paranoid` + `nanoda_bin`) | Independent Pure-Kernel re-check on `Genesis`, all `15` `Wrela/Spec/`, `Certifier`, `SimRollback`, `GpuRing`, `UiA11y`, `AudioRing`, `FrontendSema`, `GameInvariants` |
| Verified-SAT `bv_decide` re-evaluator | Compiled `Std.Tactic.BVDecide.Reflect.verifyBVExpr` | Re-evaluated directly in `wrela-audit` on every `.axiomInfo` in `Wrela/Proof/` (zero forged axioms, zero `native_decide`) |
| Built-in `.wrela` solver | Pure-Lean CDCL SAT is **untrusted**; `Std.Tactic.BVDecide.LRAT.check`, LIA, E-Graph invertibility, CYK, BFS, and `FluxIR` abstract interpreter are **proven** | Proven against `Wrela/Spec/FrontendSema.lean` |
| Lean emitters (`WgslIR`, `JsEmit`; `DeckIR.emitWasm` verified via `parseWasm`) | `~1,000` lines audited Lean | `100k` `100%`-opcode differential check vs `DeckOracle`, Chromium V8, Dawn/Tint (+ optional `naga`) |
| External Lake dependencies | **`0`** in root `lakefile.toml`; **`1`** (`mathlib` `v4.36.0`, `10` pinned manifest entries) in leaf `proofs/lakefile.toml` | `tools/deps-lock.json` + `proofs/lake-manifest.json` SHA-256 + `transImports` check |
| External devloop/browser runtime | Pinned Chromium (V8 + Dawn/Metal & Dawn/Vulkan), `wasm-opt`, optional offline `naga` & `ffmpeg` | `w check`, `w web --check`, `w soak`, `w gate` |
