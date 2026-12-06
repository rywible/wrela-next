# Plan: Pure Wrela, `.wreel` bundles (`FLUX` + `PHASE` ISAs), RVSDG IR, live Lean 4 proofs, and the `DECK` evaluation shell (Rev 2 — Converged)

Status: converged top-down cutover plan on `main` (baselined at `HEAD bab14926`), revised after two rounds of independent cross-examination by Gemini 4 Neon High and Gemini 4 Carbon High plus external systems research.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Cut the repository over to a pure Tape-native architecture with zero backwards compatibility for legacy WebGPU-coupled Wrela, Tape v1–v4c, `game.wasm`, WRCS v14, or `std::tool`.

Make Wrela a pure mathematical spacetime and simulation language that compiles strictly to Ed25519-signed `.wreel` bundles containing two orthogonal, RISC-V-shaped, fixed 32-bit register ISAs:

1. **`FLUX` (4D spacetime math ISA, `FLUX` section):** the fixed 32-bit (`4` ops / `vec4u`) bounded-WCET, NaN-free, 7-algebra spacetime ISA for geometry, materials, lighting, post-processing, sky, media, physics, reactions, live spells, and modal audio.
2. **`PHASE` (transactional control ISA, `PHASE` section):** the fixed 32-bit RISC-V-shaped structured-branch register ISA with unified typed `i32`/`i64`/`f32`/`f64`/`v128` locals, formally sandboxed three-region transactional rollback memory (`SIM` / `SCRATCH` / `PERSIST`), first-class algebraic `FLUX` metaprogramming, declarative GPU frame graphs, and native spatial queries.

Build the immutable evaluation shell (**`DECK`**) in the systems languages built for each target:

- **Rust (`toolchain/deck/` + `toolchain/host/`):** one `#![no_std]` Rust microkernel compiled both into a single `<= 96 KiB` raw (`<= 42 KiB` Brotli) browser `deck.wasm` and directly into native `wrela-host` (with `wgpu` and `wasmtime`).
- **Generated and hand-crafted WGSL (`toolchain/isa/src/gen/wgsl.rs` + fixed silicon hooks):** strictly `<= 8` immutable Core WebGPU 1.0 shader modules (`deck_micro12`, `deck_fast32`, `deck_tile`, `deck_wide`, `deck_admin`, `deck_trace`, `deck_visbuf`, `deck_present`) using one clean Core WebGPU 1.0 two-group binding layout (`<= 4` storage buffers, `3` filtered sampled textures, zero unfilterable `R32Float` textures).
- **Thin TypeScript shim (`web/host.ts`):** `<= 550` lines of WebGPU device boot, fixed shader compilation, `deck.wasm` / `AudioWorklet` startup, input/net/OPFS I/O, and a `~12`-op Fixed GPU Command Ring.

Integrate Lean 4 directly into the toolchain as a live zero-Mathlib soundness gate (`BitVec 32` `bv_decide` ISA/sandbox/macro/rollback proofs, single-source E-Graph rewrite obligations, and a compiled native `deck-oracle` in the 5-oracle differential fuzzer).

Delete `toolchain/shader/`, `toolchain/wasm/`, `toolchain/sema/src/gpu.rs`, `lib/std/gpu/`, `lib/std/tool/`, `toolchain/host/src/tool/`, `lib/std/stage.wrela`, `web/worker.js`, `web/ui/engine-bridge.js`, and all Tape v1–v4c compiler and VM code in one clean atomic flip stage so `tools/w check` stays green on every commit.

## 2. Verified repo baseline and targets (`HEAD bab14926`)

Baseline measurements come directly from `HEAD bab14926`.

### 2.1 Audited baseline facts

1. Four Tape generations coexist: `toolchain/ir/src/tape/{mod,v3,v4c,v5}.rs`, `toolchain/ir/src/derive/tape_v3/` (`7` files), `lib/std/stage.wrela` (`1,794` lines), and `lib/engine/march/store/tape_{core,filtered,interval,v4c}.wrela` (`4,950` lines).
2. `lib/engine/vm/gpu_vm.wrela` (`1,336` lines) has zero live callers inside `lib/engine/march/` and declares dynamically indexed `var regs: [u32; 32]` (which spills on RDNA2).
3. `tools/cost-budget.json` tracks `50` active WGSL pipelines compiled from Wrela `@compute`/`@vertex`/`@fragment` functions (plus `lib/engine/reference/` `JUDGE=true` shaders).
4. Compiled `wrela_tape_jit.wasm` is `78,343` bytes (`76.51 KiB`) today (`58.2 KiB` code + `9.0 KiB` data + `10.3 KiB` unstripped custom sections + `~18 KiB` `core::fmt`/`flt2dec` + `~10 KiB` `workbench.rs`), alongside a `5.2 MiB` `game.wasm` and `3,120`-line `web/host.ts`.
5. `toolchain/isa/src/mdt.rs` has active early-clobber (`dst == a/b/t`) and unchecked `scratch_mask` aliasing bugs.
6. `toolchain/tape-jit/src/wasm_jit.rs` emits private per-Tape memories, covers only `~25` opcodes, and mixes `f32x4.min`/`max` `-0.0` semantics with unfused `FMA`.
7. `toolchain/tape-jit/src/wasm_abi.rs` uses a silently wrapping `BumpArena` that can overwrite live `Vec` allocations.
8. `refract_transmissive` (`shade.wrela`) implements Snell refraction + TIR + Beer-Lambert + 3-channel dispersion, not `MBOIT4`.
9. `game/` (`12,398` lines) and `lib/kit/` (`10,730` lines) contain zero `std::gpu` or shader attributes and author `23,000+` lines of `Surface`/`Field<T>` craft structs.
10. `lib/std/tool/` (`11` files) and `toolchain/host/src/tool/` (`16` files) have zero callers in `game/`, `lib/`, or `tools/`.

### 2.2 Numeric targets

| Metric | Baseline (`HEAD bab14926`) | Target (Cutover complete) |
| --- | --- | --- |
| Fixed WGSL shader modules | `50` compiled Wrela pipelines + `reference` | `<= 8` fixed `DECK` WGSL modules (`5` VM tiers + `deck_trace` + `deck_visbuf` + `deck_present`) |
| Core WebGPU 1.0 compute layout | Dynamic per-pipeline manifest (`<= 19` bindings) | `2` fixed bind groups (`@group(0)` frame-static + `@group(1)` per-pass; `<= 4/8` storage buffers, `3/16` filtered textures, `0` unfilterable `R32Float` textures) |
| WASM runtime binaries | `5.2 MiB` `game.wasm` + `76.5 KiB` `engine.wasm` | `1` `deck.wasm` (`<= 96 KiB` raw / `<= 42 KiB` Brotli, zero `game.wasm`, zero `core::fmt`/`flt2dec`) |
| Browser host shim (`web/host.ts`) | `3,120` lines (WRCS v14 + manifest) | `<= 550` lines (`~12`-op GPU command ring + I/O + `64 KiB` audio SAB handoff) |
| Compiler backend crates | `shader` (`5,269` L) + `wasm` (`7,154` L) + `tape` v2/v3/v4c/v5 | `0` (`shader` and `wasm` deleted; `1` `.wreel` emitter) |
| `toolchain/ir/src/` size | `70,160` lines (`80` files) | `<= 25,000` lines (RVSDG `FluxIR` + `PhaseIR`) |
| `std::gpu`, `std::stage`, `std::tool` | `~6,500+` lines + `16` host tool files | `0` lines (deleted) |
| Emitted WASM memory model | `1` private `Memory` per Tape | `1` non-shared `Memory` + `1` fixed-partition `funcref` `Table` + bundle compile + `64`-slot spell LRU + separate `64 KiB` audio SAB |
| `SIM` rollback & `SIM_HASH` cost | Manual snapshot serialization | Inline `4`-op dirty-cacheline check (`~0.6–1.5 ns`), `O(dirty)` `SIM_REWIND`, `< 5 us`/tick zero-table `φ_norm` XOR-128 `SIM_HASH` |
| `SCENE 21` (`640x360`, calibrated `wrela-sim`) | `m4_air` / `amd_rdna2_handheld` baseline | `m4_air <= 1.4 ms`, `amd_rdna2_handheld <= 5.0 ms`, `JUDGE=true < 40 ms` |
| Live Lean 4 proofs & devloop | Disconnected side folder | Zero-Mathlib `BitVec 32` proofs + compiled `deck-oracle` + E-Graph rules gated in `tools/w check` (`<= 200 ms` clean, RSS `<= 750 MiB`) |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Pure Wrela | The Wrela language without GPU stage attributes, WRCS ops, `std::gpu`, `std::tool`, or CPU/GPU semantic splits; compiles exclusively to `.wreel`. |
| `.wreel` | The single Ed25519-signed binary reel container holding `HEADER`, `FLUX`, `PHASE`, `MDT` (`FLUX` Ring 2 only), `CONTENT_TABLE` (128-bit digest subtapes/subphases), and `DATA`. |
| `FLUX` | The fixed 32-bit RISC-V-shaped 4D spacetime math ISA (`4` ops / `vec4u`, raw `u32` regs, Ring 0/1/2 + `OP_EXT`, 7-algebra liftable, statically NaN-free and WCET-bounded). |
| `PHASE` | The fixed 32-bit RISC-V-shaped structured-branch transactional control ISA (no Ring 2; `code >> 3` zero-overlap bands; unified 3-bit typed `i32`/`i64`/`f32`/`f64`/`v128` locals; formally sandboxed `SIM`/`SCRATCH`/`PERSIST`/`DATA` regions; `TAIL_CALL`). |
| `DECK` | The immutable Rust + WGSL + thin JS evaluation shell (`toolchain/deck/`, `deck.wasm`, `deck_*.wgsl`, `wrela-host`) that verifies, JITs, schedules, and plays `.wreel` bundles. |
| `FluxIR` | Pure mathematical RVSDG (`Gamma`/`Theta` + `ValueFacts` including 4D `time_rate` and `velocity_bound`) with per-region bounded E-Graph saturation, compiled directly to `FLUX`. |
| `PhaseIR` | Structured transactional RVSDG (`Gamma`/`Theta`/multi-exit `BlockRegion` + 4 disjoint linear state tokens `tok_scratch`/`tok_sim`/`tok_persist`/`tok_io_graph`), compiled directly to `PHASE`. |
| `field fn` vs `kernel flux fn` | `field fn` is 100% pure, stateless, and 7-algebra liftable (`game/`, `lib/kit/`, spells). `kernel flux fn` is restricted to `lib/engine/` (`POINT_SIMD_ONLY`, linear `MemToken`/`TileToken` edges) for GPU passes. |
| `SIM` Memory | The power-of-2 rollback-tracked state region of `PHASE` partitioned into `64`-byte cachelines with an inline L1 dirty bitmap, `64 B` CoW undo ring, and zero-table `φ_norm` XOR-128 `SIM_HASH`. |
| Deterministic Fiber | A Pure Wrela `fiber fn` lowered pre-SROA in `PhaseIR` into a fixed-size `Sim<FiberFrame>` struct + `BR_TABLE` step function (zero fiber opcodes in `PHASE`, free `SIM` rollback). |
| `deck-oracle` | The native binary compiled from zero-Mathlib Lean 4 `step_flux` / `step_phase` semantics used as the ground-truth oracle in the 5-oracle differential fuzzer. |

## 4. Hard architectural rules

Obey `AGENTS.md` and these twelve cutover rules in every stage:

1. **No backwards compatibility after the atomic flip.** During additive bring-up (Stages 0–3), keep the legacy path untouched solely so `tools/w check` stays green on every commit with zero cross-path adapters. Delete 100% of legacy code atomically in Stage 4.
2. **Keep `toolchain/isa/` as the single source of truth.** Generate Rust codecs, `FLUX`/`PHASE` tables, `DECK` WGSL compute modules, and zero-Mathlib Lean 4 `BitVec 32` proofs from `toolchain/isa/src/`. Fail `tools/w check` on any drift.
3. **Never write evaluation shells in Wrela.** Write `DECK` (`toolchain/deck/`, `toolchain/host/`, `toolchain/gpu/`) in Rust. Generate or hand-craft the `<= 8` fixed GPU modules directly in WGSL. Write the thin browser I/O shim in TypeScript (`<= 550` lines).
4. **Stay strictly Core WebGPU 1.0.** Require zero optional features (`shader-f16`, `subgroups`, `texture-formats-tier1/2`, `depth-clip-control`, `float32-filterable`, or `TRANSIENT_ATTACHMENT`), `<= 8` storage buffers per stage (`<= 128 MiB` each), `<= 16` sampled textures, `<= 4` storage textures, and `<= 16,384 B` `var<workgroup>`. Permit Core WebGPU 1.0 `@builtin(frag_depth)` in `deck_visbuf.wgsl`.
5. **Keep `FLUX` and `PHASE` strictly orthogonal.** Keep `FLUX` bounded-WCET, allocation-free, NaN-free, and 7-algebra liftable (`field fn`). Put transactional `SIM` state, `FLUX` metaprogramming, frame-graph scheduling, spatial queries, and I/O strictly in `PHASE`. Drop Ring 2 MDT from `PHASE`.
6. **Enforce natural-alignment bitmask sandboxing on every `PHASE` memory access.** Size every memory region (`SCRATCH`, `SIM`, `PERSIST`, `DATA`) to a power of `2` followed by a `64 B` guard pad, and mask addresses to `(base + off) & (region_mask & !(WIDTH - 1))` with `REGION_BASE` folded into WASM `memarg.offset`. Prove in Lean 4 `bv_decide` that every load/store stays strictly inside its region and touches at most `1` `64 B` `SIM` cacheline.
7. **Keep `deck.wasm` non-shared, Safari-safe, and free of per-Tape memories.** Use `1` non-shared `WebAssembly.Memory` (`shared: false`) + `1` pre-allocated fixed-partition `WebAssembly.Table` shared across `deck.wasm`, `phase_jit`, and `flux_jit`. Bridge audio to `AudioWorklet` via a separate `64 KiB` `SharedArrayBuffer` (`MessagePort` fallback when not cross-origin-isolated) and JIT-emitted `< 1.5 KiB` `MODAL16` WASM modules (zero second Rust `.wasm` artifact). Use async `WebAssembly.instantiate` whenever emitted WASM exceeds `4 KiB`. Run transient live spells natively via `simd_chunk` on `wrela-host` (avoiding `wasmtime::Store` leaks).
8. **Keep `@exact` bit-identical across every target.** Never emit hardware `fma` contraction, WASM `relaxed-simd`, or `f32x4.min`/`max` (`pmin`) for `@exact` code. Use `lt/gt + select`, canonicalize `-0.0 -> +0.0` before `bitcast_u32`/hashing, use trap-free branchless integer `DIV`/`REM` (`b == 0 -> 0`, `MIN / -1 -> MIN`, `MIN % -1 -> 0`), and use `Fixed32`/`Q32.32`/`MotorQ32` (or explicit FTZ flush on `f32`) for `@exact` `Sim<T>`.
9. **Gate Stage 3 on physical truth and re-ratify goldens once at Stage 4.** Do not block Stage 3 bring-up on pixel-exact `PSNR >= 42 dB` against legacy 50-pipeline PNGs. Gate Stage 3 strictly on `JUDGE=true` (`0` holes, `0` extras, `0` NaNs), `tools/w film-judge` `PASS`, `light/* <= 10%`, and native-vs-browser `PSNR >= 46 dB`. Inspect `tools/w diff` and ratify new `DECK` goldens once at Stage 4.
10. **Enforce live Lean 4 soundness gates without slowing the devloop.** Keep `theory/Theory/TapeISA/` and `theory/Theory/Compiler/Rules.lean` zero-Mathlib (`~1–2 s` build). Automatically run `lake build` in `tools/w check` whenever `toolchain/isa/`, `egraph`, or `theory/` is dirty, and run `deck-oracle` in the 5-oracle fuzzer.
11. **Enforce dual-level cost budgets (`tools/cost-budget.json`).** Ratchet both the `<= 8` fixed `deck_*.wgsl` shell modules (`kept == 0`, VGPRs, SRAM) and every named `.wreel` `FLUX` engine pass (`tier`, `wcet_ops`, `peak_regs`, `tex_ops`, `ext_ops`).
12. **Preserve the three layers and craft exemplars.** Nothing in `toolchain/` names a game scene, creature, spell, or biome (move `workbench.rs` out of `toolchain/` into Pure Wrela). Preserve `Surface`/`Field<T>` structs in `game/world/` and `lib/kit/` via `field fn` trait methods and build-time static partial evaluation.

## 5. Top-down architecture specification

```text
  PURE WRELA SOURCE (lib/std, lib/kit, lib/engine, game/)
        │  `field fn` (pure 4D)  |  `kernel flux fn` (lib/engine/)  |  `fn` / `fiber fn`
        ▼
  syntax ──► sema (ownership, traits, SI units, `@exact`, FLUX algebras, PHASE regions/caps)
        │
        ▼
  lower ──► Dual RVSDG IR (toolchain/ir, <= 25k lines)
        ├── FluxIR  (RVSDG Gamma/Theta + 4D ValueFacts + per-region Lean-verified E-Graph)
        │         └──► FLUX ISA  (32-bit 4-ops/vec4u spacetime math, `FLUX` section)
        └── PhaseIR (RVSDG Gamma/Theta/BlockRegion + 4 state tokens + pre-SROA fiber split)
                  └──► PHASE ISA (32-bit structured-branch control, `PHASE` section)
        │
        ▼
  Ed25519-Signed `.wreel` Bundle (`HEADER | FLUX | PHASE | MDT | CONTENT_TABLE | DATA`)
        │
        ├──────────────────────────────┬────────────────────────────────┐
        ▼                              ▼                                ▼
  RUST `DECK` MICROKERNEL        FIXED `DECK` WGSL SHELL         THIN JS SHIM
  (`toolchain/deck/`             (`<= 8` Core WebGPU 1.0          (`web/host.ts`,
   -> `deck.wasm <= 96 KiB`       modules, 2 bind groups)          `<= 550` lines)
   AND native `wrela-host`)      • 5 generated VM tiers:          • WebGPU boot +
  • Ed25519 / `WTZ3` verifier      `deck_micro12.wgsl` (<=44sc)     fixed modules
  • `phase_jit` (1-pass WASM)      `deck_fast32.wgsl`  (<=64sc)   • `deck.wasm` +
  • `flux_jit` (SIMD128 + audio)   `deck_tile.wgsl`    (<=88sc)     `64 KiB` audio
  • Non-shared `Memory` + `Table`  `deck_wide.wgsl`    (<=96sc)     SAB / fallback
  • Inline `SIM` CoW + XOR-128     `deck_admin.wgsl`   (<=48sc)   • ~12-op GPU ring
  • `FLUX` compose + spatial     • 3 fixed silicon/trace hooks:   • Input/Net/OPFS
  • `FrameGraph` -> GPU ring       `deck_trace.wgsl`   (<64 VGPR)
                                   `deck_visbuf.wgsl`  (Targets2)
                                   `deck_present.wgsl` (swapchain)
```

### 5.1 Layer 0: `.wreel` container, `FLUX` ISA, and `PHASE` ISA

#### 5.1.1 `.wreel` binary container (`toolchain/isa/src/wreel.rs`)

1. **Header (`64` bytes + `64`-byte Ed25519 signature):** magic `"WREL"`, version `1`, `flux_cap_mask`, `phase_cap_mask`, `sha256` payload digest, section offsets/lengths (`FLUX`, `PHASE`, `MDT`, `CONTENT_TABLE`, `DATA`, `EXPORTS`), and standard entry IDs (`init`, `tick`, `render`, `audio_init`, `test_*`).
2. **`CONTENT_TABLE`:** deduplicates shared `FLUX` subtapes and `PHASE` helpers by 128-bit BLAKE3/SHA-256 content digest so `flux_jit` memoizes compiled `funcref` slots by digest (`0.0 ms` re-JIT on composed spells).
3. **`FLUX` section:** Tape ISA v5 spacetime streams (`4` ops / `vec4u`, `spec.rs`) with three Stage 0 upgrades:
   - **MDT soundness fix (`mdt.rs`):** enforce `first_write(60) >= last_read(61..63)` in `MacroTable::certify()`, treat `58, 59` as **remapped scratch sentinels** (`MACRO_SCRATCH_0/1` substituted to `peak_regs` / `peak_regs + 1 < tier_reg_cap` so Ring 2 works on `VM_MICRO_12` and `VM_FAST_32`), and reject multi-reg writes on `MACRO_ARG_DST` unless `dst + width <= peak_regs`.
   - **4D spacetime `ENV` slot:** reserve `ENV(w_t)` (temporal filter width alongside `w.x/y/z`) for Algebra 7 4D spatiotemporal pre-filtering, alongside existing `(t_hi, t_lo)`, `dt`, and `pose[]`/`twist[]`.
   - **Tier-partitioned transport `OP_EXT`:** `TEX2D_ARR_SAMPLE_LVL`, `GGX_SGGX_EVAL`, `CATMULL_ROM_5TAP`, `YCOCG_HISTORY_CLIP`, `HI_Z_SSR_MARCH` in `deck_tile`; `SNELL_REFRACT_STEP`, `RAY_JET2_STEP`, `BERNSTEIN_CLIP` in `deck_wide`.
4. **`PHASE` section:** fixed 32-bit `PHASE` streams (`phase.rs`) with per-function header (`n_regs <= 64`, 3-bit-per-reg static type table `<= 24 B/fn` for `{0: Unused, 1: I32, 2: I64, 3: F32, 4: F64, 5: V128}`, `argc`, `retc`, `sim_bytes`, `scratch_bytes`, `cap_mask`).

#### 5.1.2 `PHASE` fixed 32-bit RISC-V-shaped instruction formats (`toolchain/isa/src/phase.rs`)

Pack `1` `PHASE` instruction per 32-bit word (`u32`). Every format is determined cleanly by `code >> 3` (`0..=15`) with zero overlap, provable via Lean 4 `bv_decide`:

| Format | 32-bit bit layout | Canonical invariants |
| --- | --- | --- |
| **Format R** (Reg ALU) | `7b code \| 6b rd \| 6b ra \| 6b rb \| 6b rc_or_sub \| 1b 0` | Bit `31 == 0`; unused operand fields `== 0`; register operands `< n_regs` and match static 3-bit type table |
| **Format I** (Imm / Pool) | `7b code \| 6b rd \| 6b ra \| 13b imm13` | Signed `i13` immediate or typed `DATA_POOL` index (`0..=8191`, supports up to `v128`) |
| **Format M** (3-Region Mem) | `7b code \| 6b rd \| 6b base \| 2b region \| 11b uoff11` | `region ∈ {0: SCRATCH, 1: SIM, 2: PERSIST, 3: DATA}`; unsigned `uoff11` scaled by `×1/2/4/8` (`LD/ST_VEC3` and `LD/ST_128` use `×4` = `8 KiB` at 4-byte alignment); `DATA` writes rejected statically; natural-alignment mask `(base + off) & (region_mask & !(W - 1))` |
| **Format M-Idx** (Indexed Mem) | `7b code \| 6b rd \| 6b base \| 6b idx \| 2b region \| 2b scale \| 3b 0` | Indexed `base + (idx << scale)` with identical natural-alignment bitmask sandbox |
| **Format B** (Structured Ctrl) | `BLOCK`/`LOOP`/`ELSE`: `7b code \| 25b rel_end`<br>`IF`: `7b code \| 6b r_cond \| 19b rel_target`<br>`BR`/`BR_IF`/`BR_IF_Z`: `7b code \| 6b r_cond \| 6b depth \| 13b signed_rel` | Well-parenthesized void-typed (`0x40`) CSSA blocks; `phase_vm` jumps in `O(1)` via `pc + rel` (negative for `LOOP`); `phase_jit` emits WASM `block`/`loop`/`if`/`br`/`br_if` in `1` linear pass with `CMP+BR_IF` 1-op peephole |
| **Format C** (Call / Domain) | `CALL`/`TAIL_CALL`: `7b code \| 6b rd \| 6b arg_base \| 13b sym`<br>`CALL_IND`/`TAIL_IND`: `7b code \| 6b rd \| 6b arg_base \| 6b r_fn \| 7b sig`<br>Domain ops: `7b code \| 6b rd \| 6b arg_base \| 13b sub_op` | Passes contiguous heterogeneous `r[arg_base..+argc]` (verified against `sig`); writes multi-value returns into `r[rd..+retc]`; `TAIL_CALL*` emits Baseline WASM `return_call*` |
| **Format E** (`OP_EXT`) | W0: `7b code \| 12b ext_op \| 6b rd \| 6b ra \| 1b flag`<br>W1: `6b rb \| 6b rc \| 20b imm20` | Unaligned 2-word instruction (zero `NOP` padding on CPU); jump-target bitmap certifies no branch lands on `W1` |

#### 5.1.3 `PHASE` zero-overlap 7-bit band map (`code >> 3`, `0..=127`)

| `code >> 3` | Range | Format & Ring | Opcodes |
| --- | --- | --- | --- |
| `0..=1` | `0..=15` | **R**, Ring 0 | `NOP=0`, `TRAP`, `MOV`, `SELECT`, `CONVERT`, `MEM_COPY_R`, `MEM_FILL_R`, `I32_ADD`, `I32_SUB`, `I32_MUL`, `I32_DIV_S`, `I32_DIV_U`, `I32_REM_S`, `I32_REM_U`, `I32_AND`, `I32_OR` |
| `2..=3` | `16..=31` | **R**, Ring 0 | `I32_XOR`, `I32_SHL`, `I32_SHR_S`, `I32_SHR_U`, `I32_UNARY`, `I32_CMP`, `I64_ADD`, `I64_SUB`, `I64_MUL`, `I64_DIV_S`, `I64_DIV_U`, `I64_REM_S`, `I64_REM_U`, `I64_AND`, `I64_OR`, `I64_XOR` |
| `4..=5` | `32..=47` | **R**, Ring 0 | `I64_SHL`, `I64_SHR_S`, `I64_SHR_U`, `I64_CMP`, `F32_ADD`, `F32_SUB`, `F32_MUL`, `F32_DIV`, `F32_MIN`, `F32_MAX`, `F32_UNARY`, `F32_CMP`, `F64_ADD`, `F64_SUB`, `F64_MUL`, `F64_DIV` |
| `6..=7` | `48..=63` | **R**, Ring 0 + `CAP_MATH` | `F64_MIN`, `F64_MAX`, `F64_UNARY`, `F64_CMP`, `V128_F32X4_ADD`, `V128_F32X4_SUB`, `V128_F32X4_MUL`, `V128_F32X4_DIV`, `V128_F32X4_MISC`, `V128_I32X4_BIT`, `V128_LANE`, `Q32_ALU`, `MOTOR_OP`, `VEC3_OP`, `STRICT_MATH`, `HASH_PRNG` |
| `8..=9` | `64..=79` | **I**, Ring 0 | `CONST_I13`, `CONST_POOL`, `I32_ADDI`, `I32_ANDI`, `I32_ORI`, `I32_XORI`, `I32_SHLI`, `I32_SHRI_S`, `I32_SHRI_U`, `I32_CMPI_EQ`, `I32_CMPI_LT_S`, `I32_CMPI_LT_U`, `SCRATCH_ALLOC`, `SCRATCH_RESET`, `FLUX_REF`, `REGION_SIZE` |
| `10..=11` | `80..=95` | **M** / **M-Idx**, Ring 0 + `CAP_SIM` | `LD_U8`, `LD_I8`, `LD_U16`, `LD_I16`, `LD_32`, `LD_64`, `LD_VEC3`, `LD_128`, `ST_8`, `ST_16`, `ST_32`, `ST_64`, `ST_VEC3`, `ST_128` (`Format M`); `LD_IDX`, `ST_IDX` (`94..=95`, `Format M-Idx`) |
| `12..=13` | `96..=111` | **B**, Ring 0 | `BLOCK`, `LOOP`, `ELSE`, `END`, `RETURN`, `IF`, `BR`, `BR_IF`, `BR_IF_Z`, plus `7` reserved Format B slots |
| `14` | `112..=119` | **C**, Ring 0 + Ring 1 | `CALL`, `CALL_INDIRECT`, `TAIL_CALL`, `TAIL_CALL_INDIRECT`, `CAP_SIM_OP` (`mark/rewind/commit/hash/delta_enc/dec`), `CAP_FLUX_OP` (`compose/specialize/enclose/eval/certify/audio`), `CAP_GRAPH_SPATIAL_OP`, `CAP_IO_OP` |
| `15` | `120..=127` | **E**, 2-word | `CONST_64`, `CONST_V128`, `BR_TABLE`, `BR_FAR`, `LD_WIDE`, `ST_WIDE`, `GRAPH_PASS_DESC`, `OP_EXT=127` |

*(Note: `LD_VEC3` loads `3 x f32` and sets lane `3 = +0.0`; `ST_VEC3` writes `12` bytes only, marking `1` or `2` `SIM` cachelines when spanning a `64 B` boundary. `MEM_COPY_R`/`MEM_FILL_R` clamp length branchlessly to `min(len, min(dst_sz - d, src_sz - s))`, reject `dst == DATA`, and mark touched `SIM` cachelines before `memory.copy`/`fill`.)*

#### 5.1.4 `PHASE` Ring 1 capability extensions (`phase_cap_mask`)

| Bit | Capability | What it unlocks | Trust / Sandbox usage |
| --- | --- | --- | --- |
| `0` | `CAP_MATH` | `Q32_ALU`, `MOTOR_OP`, `VEC3_OP`, `STRICT_MATH`, `HASH_PRNG` | Safe for all bundles (exact parity with `FLUX`) |
| `1` | `CAP_SIM` | `SIM` region writes, `CAP_SIM_OP` (`mark`, `rewind`, `commit`, `hash`, `delta_enc`, `delta_dec`) | Authoritative gameplay and rollback |
| `2` | `CAP_FLUX` | `CAP_FLUX_OP` (`compose`, `specialize`, `enclose`, `eval`, `certify`, `audio`) | Live algebraic Tape metaprogramming and audio |
| `3` | `CAP_GRAPH` | `SLAB_*`, `GRAPH_BEGIN`, `GRAPH_PASS_VM`, `GRAPH_PASS_HOOK`, `GRAPH_COMMIT` | Declarative GPU frame graphs (signed engine reels) |
| `4` | `CAP_SPATIAL` | `SPATIAL_UPDATE`, `SPATIAL_QUERY`, `SPATIAL_QUERY_MASK` | Native Morton/BVH overlap and capability-masked queries |
| `5` | `CAP_IO` | `INPUT_POLL`, `NET_SEND/RECV`, `STORE_IO`, `UI_COMMIT`, `CLOCK_NS` | Platform I/O (denied to untrusted scripts) |

### 5.2 Layer 1: The `DECK` evaluation shell (Rust + WGSL + thin JS)

#### 5.2.1 Shared `#![no_std]` Rust microkernel (`toolchain/deck/`)

1. **Binary budget and cleanup:** Strip `sec_id == 0` custom sections (`-10.3 KiB`), ban `core::fmt`/`flt2dec` via CI symbol check (`-18 KiB`, binary IPC only), move `workbench.rs` into Pure Wrela (`-10 KiB`, fixes Rule 10), replace wrapping `BumpArena` with fixed region partitions + tiny free-list allocator, and run `wasm-opt -Oz --enable-simd --enable-tail-call`. Enforce **`deck.wasm <= 96 KiB` raw / `<= 42 KiB` Brotli**.
2. **Memory and `Table` layout (`shared: false`, Safari-safe):**
   - `deck.wasm` owns `1` non-shared `WebAssembly.Memory` partitioned into power-of-2 regions separated by `64 B` guard pads (`DECK_STATE | DIRTY_BITMAP | UNDO_RING | SIM | SCRATCH | PERSIST | DATA | GPU_RING`) and `1` pre-allocated fixed-partition `WebAssembly.Table` (`0..63` bundle entries, `64..127` `64`-slot live spell LRU, `128..255` `CALL_INDIRECT` targets).
   - `phase_jit.rs` (`<= 8 KiB`) and `flux_jit.rs` (`<= 8 KiB`) receive exact region base offsets from `deck.wasm` as compile-time `memarg.offset` immediates, emit shared-memory/table imports (`shared: false`), and never emit `relaxed-simd`.
   - `phase_vm.rs` (`<= 4.5 KiB`, `[u128; 64]` register file) and `simd_chunk.rs` (`Reg8`/`Reg16`) serve cold/ephemeral Tapes, frame-0 async-compile warming (`> 4 KiB` Chrome limit), and strict CSP environments.
   - On `FLUX_AUDIO`, `flux_jit.rs` emits a `< 1.5 KiB` standalone WASM-SIMD128 `MODAL16` module transferred via `port.postMessage` to `AudioWorklet`, fed through a separate `64 KiB` `SharedArrayBuffer` (`MessagePort` fallback when not cross-origin-isolated).
   - On native `wrela-host`, static `.wreel` bundles run in one persistent `wasmtime::Store`, and transient live spells execute natively via `simd_chunk` (`Reg8`/`Reg16` NEON/AVX2 — zero `Store` retention leaks).
3. **Inline `SIM` rollback + zero-table `φ_norm` XOR-128 `SIM_HASH`:**
   - `phase_jit` emits `4` inline WASM ops before `SIM` stores checking the `16 KiB` L1 dirty-cacheline bitmap (`~0.6–1.5 ns` hot path, zero call when already dirty). Only on first write to a `64 B` line (`bit == 0`) does it call `$deck_sim_cow_line(line)` to save the `64 B` pre-image into `undo_ring`.
   - Define `φ_norm(i, L) = φ(i, L) ^ φ(i, 0)` (keyed 128-bit `wyhash`/`SipHash-1-3`, `0 B` tables) and `H(SIM) = ⊕_i φ_norm(i, SIM[i])` (`H = 0` at cold boot). Save the `16 B` `H` per `SIM_MARK` frame for `O(1)` `SIM_REWIND` with zero re-hashing, fold only dirty undo entries `[hashed_up_to..undo_top)` on `SIM_HASH` / `SIM_COMMIT` (`< 5 us`/tick), and support `O(K)` incremental `SIM_DELTA_DEC` updates. Document `SIM_HASH` explicitly as a cooperative rollback/desync checksum (while `.wreel` authenticity uses Ed25519 + SHA-256).

#### 5.2.2 Fixed `DECK` WGSL shell (`<= 8` Core WebGPU 1.0 modules)

Generate modules `1–5` directly from `toolchain/isa/src/gen/wgsl.rs`; maintain modules `6–8` as audited fixed WGSL under `toolchain/deck/wgsl/`:

1. **`deck_micro12.wgsl`** (`<= 44` sc, `kept = 0 B`, pure `FLUX` math/SDF only — includes `sky_meaned`).
2. **`deck_fast32.wgsl`** (`<= 64` sc, `kept = 0 B`, `4`-wide homogeneous `store_bake`, `store_far`, `finish`, `resolve`, `resolve_grains`).
3. **`deck_tile.wgsl`** (`<= 88` sc, `kept = 0 B`, `8x8` @ `<= 4 KiB` and `16x16` @ `<= 16 KiB` SRAM with `18x18` halo, **`8 x vec4u` register file**, **`sh_prog` cooperative instruction preload via `workgroupUniformLoad`**, screen-tile `OP_EXT` only: `GGX_SGGX_EVAL`, `SG_IRRAD`, `SGGX_EVAL`, `HERO_SPEC4`, `CATMULL_ROM_5TAP`, `YCOCG_HISTORY_CLIP`, `RES_UPDATE_RIS`, `HI_Z_SSR_MARCH`, `MBOIT4_*`, `WG_SCAN` — runs `ao+lit`, `restir_di`, `upscaled+bloom+post`, `hiz_build`, `reference` full-screen maps).
4. **`deck_wide.wgsl`** (`<= 96` sc, `kept = 0 B`, **`8 x vec4u` + `sh_prog`**, trace/dynamic `OP_EXT` only: `SNELL_REFRACT_STEP`, `RAY_JET2_STEP`, `BERNSTEIN_CLIP`, `LEAPFROG_STEP`, `MOTOR_XFORM` — runs 2-stage active-tile **Snell refraction + TIR + dispersion**, `med_pass`, dynamic `moving_surface` / live spells, `paced` `JUDGE=true`).
5. **`deck_admin.wgsl`** (`<= 48` sc, Bernstein-checked 1D `task_wg_offsets` super-dispatch writing exclusive `indirect_args`).
6. **`deck_trace.wgsl`** (`< 64` VGPRs — fixed content-agnostic brick-octree + `sdf_atlas_3d` hardware raymarcher and fixed-point `3x3x3` B-spline P2G/G2P covering `march_round`, `light_depths`, `sun_through_wf`, `reflect_trace_wf`, `rc_march`, `caustic_trace`, `med_sun_cast`, and `mpm_step`, queuing dynamic-Kind intersections to `deck_wide`).
7. **`deck_visbuf.wgsl`** (`1` WGSL module, `3` zero-vertex-buffer `GPURenderPipeline`s sharing identical `Targets2<Rg32Uint, Rg32Uint> + Depth32Float` + Core `@builtin(frag_depth)` state: `vis_box` [unifying `box` + `joined`], `vis_plane`, and `Targets2`-unified `vis_grain`).
8. **`deck_present.wgsl`** (`1` fullscreen-triangle swapchain present pipeline).

**Core WebGPU 1.0 two-group compute binding layout:**
- `@group(0)` (frame-static, bound once per frame): `0: ro_slab` (`storage, read`, `<= 128 MiB` `.wreel` + world/lights), `1: sdf_atlas_3d` (`texture_3d<f32>`, `R16Float`), `2: mat_atlas_3d` (`texture_3d<f32>`, `Rgba16Float`), `3: bilinear_2d_array` (`texture_2d_array<f32>`, `Rgba16Float` sky + TAA prev + half-res), `4: smp_linear` (`sampler`), `5: frame_uni` (`uniform`).
- `@group(1)` (per-pass): `0: ping_in_slab` (`storage, read`, `<= 128 MiB`), `1: pong_out_slab` (`storage, read_write`, `<= 128 MiB`), `2: atomic_slab` (`storage, read_write`, swapped for `indirect_args` in `deck_admin.wgsl`), `3: dispatch_ubo` (`uniform`, `256 B` dynamic offset).
- **Zero unfilterable `R32Float` textures:** store `light_depth`, `static_depth`, `med_sun`, `med_depth`, and `radiance_cache` as `4x4` Morton-tiled slices inside storage slabs.
- **Zero storage textures:** `store_bake`/`splice` write brick data to `pong_out_slab` and issue `CMD_COPY_BUF_TO_TEX3D` on the Fixed GPU Command Ring into `sdf_atlas_3d`/`mat_atlas_3d`.

### 5.3 Layer 2: Pure Tape-native Wrela language

1. **Explicit semantic split:**
   - `field fn`: 100% pure, stateless, 4D-ready (`field fn(p: vec3, t: Time)`), 7-algebra liftable (`Flux<In, Out>`), allowed everywhere (`game/`, `lib/kit/`, `lib/engine/`, live spells).
   - `kernel flux fn`: restricted by `tools/layers` Rule 1 strictly to `lib/engine/`, compiled through `FluxIR -> FLUX` with `POINT_SIMD_ONLY` + `Trust::EnginePass` and linear `MemToken`/`TileToken` edges.
   - `fn` and `fiber fn`: compiled through `PhaseIR -> PHASE`. `sema` rejects any `SCRATCH` borrow live across `yield_ticks`/`yield_event`, rejects cyclic `fiber fn` graphs, and requires offset-based `SimRef<T>`.
   - `@exact`: unifies `@strict` and `@deterministic` across `FLUX` and `PHASE`.
2. **Preserve `Surface` / `Field<T>` craft exemplars:** keep `trait Surface` and `trait Field<T>` in `game/world/` and `lib/kit/` (`23,000+` lines) with `field fn` trait methods, lowered automatically via build-time static partial evaluation (`Flux::from_surface` / `Flux::from_field`, lowering `distance_within` to `SKIP_IF_GT` and auto-splitting `Field<Substance>` into distance + hit-only substance entries sharing one `SubtapeTable`).
3. **First-class types (`lib/std/flux.wrela` & `lib/std/deck.wrela`):** `Flux<In, Out>` (`.eval`, `.grad`, `.jet`, `.enclose`, `.enclose4d`, `.curv`, `.filter`, `.dual`, `.compose`, `.specialize`), `Motor`, `Spectral4`, `ChebAff`, `Fixed32`, `Q32_32`, `ModalBank`, `Region<T>`, `Sim<T>`, `SimRef<T>`, `FrameGraph`, `SpatialIndex`.
4. **Deleted at Stage 4:** `@compute`, `@vertex`, `@fragment`, `@standin`, `const` entry-point overrides, `f16`, `GpuData`, `toolchain/sema/src/gpu.rs`, `lib/std/gpu/`, `lib/std/stage.wrela`, and `lib/std/tool/`.

### 5.4 Layer 3: Dual RVSDG IR (`FluxIR` + `PhaseIR`) and live Lean 4 integration

1. **`FluxIR` (`toolchain/ir/src/flux/`):** pure mathematical RVSDG (`Gamma`/`Theta`) where every SSA value carries `ValueFacts` (`ChebAff`/Interval bounds, Lipschitz, 4D `time_rate` [`Static`/`RigidMotor`/`DynamicTopology`], `velocity_bound`, `AccuracyClass`, `AlgebraMask`). Runs per-region bounded DAG E-Graph saturation (`MAX_ENODES = 4096`, `MAX_ITERS = 6`), rate hoisting, SAH-BVH `SKIP_IF`, cell-local collapse, Bernstein surrogates, backward width liveness, Ring 2 PGO mining, and `VM_MICRO_12`/`SPILL_LD_ST` regalloc -> `FLUX`.
2. **`PhaseIR` (`toolchain/ir/src/phase/`):** structured transactional RVSDG (`Gamma`, `Theta`, and multi-exit `BlockRegion` for clean early `return`/`break` without predicate pyramids) with **4 disjoint linear state tokens** (`tok_scratch`, `tok_sim`, `tok_persist`, `tok_io_graph`), lexically scoped read-only captures (no pass-through port bloat), pre-SROA `fiber fn` splitting, `SIM` store-coalescing (`4x–8x` fewer dirty-bitmap checks), and per-function daemon caching (`< 30 ms` incremental recompile) -> `PHASE`.
3. **Live zero-Mathlib Lean 4 soundness architecture (`theory/Theory/TapeISA/` + `theory/Theory/Compiler/Rules.lean`):**
   - `FluxEncoding.lean` & `PhaseEncoding.lean`: generated from `toolchain/isa/src/`, proving `decode(encode(w)) = w` and `code >> 3` / `code >> 4` band disjointness via `bv_decide`.
   - `PhaseSandbox.lean`: proves over `BitVec 32` that natural-alignment bitmasking + `64 B` guard pads guarantees zero region escape and `1` store `<= 1` `SIM` cacheline for all `u32` inputs.
   - `PhaseCtrl.lean`: proves certified Format B structured blocks guarantee `phase_vm(pc + rel) == phase_jit(br depth)`.
   - `Macros.lean`: proves `FLUX` Ring 2 expansion (`first_write(60) >= last_read(61..63)` + remapped scratch sentinels `58, 59`) is bisimilar to atomic macro execution.
   - `SimRollback.lean`: proves `SIM_REWIND` restores the exact byte image and `φ_norm` XOR-128 `SIM_HASH` is write-order-invariant and identical after `SIM_DELTA_DEC`.
   - `Rules.lean`: single-source E-Graph rewrite table generating both `toolchain/ir/src/egraph.rs` and `ValueFacts`-guarded IEEE-754 Lean proof obligations.
   - `deck-oracle`: compiled native Lean 4 executable (`step_flux` + `step_phase`, zero Mathlib) wired directly into the 5-oracle differential fuzzer.

## 6. Non-circular top-down cutover stages (`tools/w check` green on every commit)

Execute stages strictly in order. Every stage keeps `tools/w check` and `tools/layers` Rule 9 green. Record exact same-machine before and after metrics in every commit message.

---

### Stage 0: Freeze `FLUX` + `PHASE` + `.wreel`, fix `mdt.rs`, generate `DECK` WGSL, and wire live Lean 4 proofs

Goal: lock Layer 0 in `toolchain/isa/`, fix the `mdt.rs` Ring 2 soundness bug, generate the `5` `DECK` WGSL VM modules directly from `spec.rs`, author the `3` fixed WGSL hooks (`deck_trace`, `deck_visbuf`, `deck_present`), and bring live zero-Mathlib Lean 4 proofs online.

#### Check first

1. Build zero-Mathlib `theory/Theory/TapeISA/{FluxEncoding,PhaseEncoding,PhaseSandbox,PhaseCtrl,Macros,SimRollback}.lean` + `deck-oracle` (`0` sorry, `< 2 s` build).
2. Validate all `8` fixed `DECK` WGSL modules under `naga` + `--webgpu-core-only` + `uniformity.rs` + `wrela-sim v2` (`kept == 0` on all `5` VM tiers, `deck_micro12 <= 44` sc, `deck_fast32 <= 64` sc, `deck_tile <= 88` sc, `deck_wide <= 96` sc, `deck_admin <= 48` sc, `deck_trace < 64` VGPRs).

#### Work

1. Add `toolchain/isa/src/{phase,wreel,gpu_ring}.rs`, fix `mdt.rs` (`first_write(60) >= last_read(61..63)` + remapped scratch sentinels `58, 59`), add `ENV(w_t)` + tier-partitioned transport `OP_EXT` to `spec.rs`, and wire `wrela isa-check` into `wrela` CLI (satisfying Rule 9).
2. Add `toolchain/isa/src/gen/wgsl.rs` emitting `deck_{micro12,fast32,tile,wide,admin}.wgsl` with `8 x vec4u` register files, `sh_prog` `workgroupUniformLoad`, and the two-group Core WebGPU 1.0 layout. *(Keep `gen/wrela_vm.rs` untouched until Stage 4 so legacy `lib/engine` builds cleanly.)*
3. Author hand-crafted `toolchain/deck/wgsl/{deck_trace,deck_visbuf,deck_present}.wgsl`.
4. Add generated-file drift checks and dirty-triggered zero-Mathlib `lake build` to `tools/layers` and `tools/w check`.

#### Done when

`toolchain/isa/` generates all Rust, WGSL, and Lean 4 artifacts with `0` drift and `0` sorry. All `8` `DECK` WGSL modules pass `naga`, uniformity, and VGPR/spill checks. Legacy `tools/w check` stays `100%` green.

---

### Stage 1: Build Rust `DECK` microkernel (`toolchain/deck/`) and native `wrela-host --wreel`

Goal: evolve `toolchain/tape-jit/` into `toolchain/deck/` (`<= 96 KiB` raw / `<= 42 KiB` Brotli), wire `wrela-host --wreel` + `toolchain/gpu/` ring executor (satisfying Rule 9), and prove bit-exact 5-oracle equivalence.

#### Check first

1. Strip `~38 KiB` of existing fat (`sec_id == 0` custom sections, `core::fmt`/`flt2dec` CI symbol ban, move `workbench.rs` out of `toolchain/`) and verify baseline drops to `~38 KiB` before adding `DECK`.
2. Run `10,000`-case differential fuzz tests against `deck-oracle`: (a) `PHASE` `phase_vm` vs `phase_jit` WASM including `SIM` dirty-bitmap CoW, `SIM_REWIND`, `φ_norm` XOR-128 `SIM_HASH`, and `SIM_DELTA_DEC`; (b) `FLUX` Rust ref vs `flux_jit` (fixed `-0.0` `bitselect` and unfused `@exact` `FMA`) vs `Reg8`/`Reg16` vs `wgpu` `deck_*.wgsl` (`0` mismatches).
3. Assert `deck.wasm <= 96 KiB` raw / `<= 42 KiB` Brotli, zero `BumpArena` wrap, and zero `Table`/RSS leaks over `10,000` live spell compiles.

#### Work

1. Evolve `toolchain/tape-jit/` -> `toolchain/deck/` (`#![no_std]` + fixed-region free-list allocator):
   - Implement non-shared `Memory` + fixed-partition `Table` ABI, `phase_jit.rs` (`<= 8 KiB`), `phase_vm.rs` (`<= 4.5 KiB`), upgraded `flux_jit.rs` (`<= 8 KiB` covering full `FLUX` ops + `< 1.5 KiB` `MODAL16` audio module emission), inline `SIM` CoW + `φ_norm` XOR-128, live `FLUX` compose/specialize/enclose + Ed25519/`WTZ3` verifier, Morton/BVH `SPATIAL_*`, and Bernstein-checked `GRAPH_COMMIT` -> `~12`-op GPU command ring.
2. Add the thin `wgpu` Fixed GPU Command Ring executor in `toolchain/gpu/` and `wrela-host --wreel` entry point (native live spells run on `simd_chunk`).

#### Done when

A standalone `.wreel` fixture exercising `PHASE` (`SIM` rollback/hash, `FLUX_COMPOSE`, `GRAPH_COMMIT`, `SPATIAL_QUERY`), `FLUX` rendering, and `MODAL16` audio passes identically on `deck-oracle`, native `wrela-host --wreel`, and headless Chromium `deck.wasm` with `deck.wasm <= 96 KiB` raw and `0` mismatches.

---

### Stage 2: Add Pure Wrela syntax/`sema` + RVSDG `FluxIR`/`PhaseIR` -> `.wreel` (`wrela build --wreel`)

Goal: land the complete Pure Wrela frontend (`field fn`, `kernel flux fn`, `fiber fn`, `@exact`, `lib/std/{flux,deck}.wrela`) and dual RVSDG IR (`FluxIR` + `PhaseIR`) emitting signed `.wreel` bundles directly via `wrela build --wreel`, and migrate `lib/kit/`, `game/`, and Spell Workbench (`workbench.rs` -> Pure Wrela).

#### Check first

1. Add parser, `sema`, and Lean-verified E-Graph (`Rules.lean`) tests covering `field fn` vs `kernel flux fn`, `fiber fn` `SCRATCH`-across-`yield` rejection, `SimRef<T>`, `Surface`/`Field<T>` build-time static lowering, and `@exact` bit-parity.
2. Verify all CPU Wrela tests pass via `tools/w test --wreel` on `wrela-deck`.

#### Work

1. Add `field fn`, `kernel flux fn`, `fiber fn`, and `@exact` to `toolchain/syntax/` and `toolchain/sema/src/{flux,phase}.rs`, plus `lib/std/{flux,deck}.wrela`.
2. Build RVSDG `toolchain/ir/src/{flux,phase}/` with multi-exit `BlockRegion`, `4` disjoint state tokens, lexically scoped captures, pre-SROA `fiber fn` lowering, per-region Lean-verified E-Graph saturation, 4D `time_rate`/`velocity_bound` facts, and per-function daemon caching.
3. Wire `wrela build --wreel` and `tools/w test --wreel` in `toolchain/driver/` + `toolchain/cli/`.
4. Port `lib/kit/`, `game/`, and the Spell Workbench (`game/rules/`) onto Pure Wrela (preserving `Surface`/`Field<T>` craft structs). *(Keep legacy `std::gpu`/`shader/`/`wasm/` intact until Stage 4 so legacy `SCENE 21` canary stays green.)*

#### Done when

`wrela build --wreel` compiles `lib/std/`, `lib/kit/`, and `game/` into signed `.wreel` bundles with `< 30 ms` incremental daemon recompile. `tools/w test --wreel` and legacy `tools/w check` both pass `100%`.

---

### Stage 3: Port `lib/engine/{march,matter,picture,reference}/` onto `.wreel` + `DECK` and prove `SCENE 0..22`

Goal: port all `50` render/sim passes and `lib/engine/reference/` (`JUDGE=true`) onto Pure Wrela `kernel flux fn` + `PHASE` `FrameGraph` running exclusively on the `<= 8` fixed `DECK` WGSL modules, consolidating `moving_surface_cs` + `light_depths_moving` via 4D PGA Motor reuse + Algebra 6 velocity.

#### Check first

1. Record exact `HEAD bab14926` baselines on `SCENE 1`, `10`, `13`, `16`, `20`, `21`, and `22` (`--serial` M4 GPU ms, 9-GPU `wrela-sim v2` ms, VRAM MiB, `light/*`, `tools/w film-judge`).

#### Work

1. Express all engine passes as Pure Wrela `.wreel` passes scheduled via `PHASE` `GRAPH_*` onto the `8` fixed `DECK` WGSL modules:
   - `deck_visbuf` (`vis_box` [box+joined], `vis_plane`, `Targets2` `vis_grain`) + `deck_present`.
   - `deck_trace` (`march_round`, `light_depths`, `sun_through_wf`, `reflect_trace_wf`, `rc_march`, `caustic_trace`, `med_sun_cast`, `mpm_step`).
   - `deck_micro12` / `deck_fast32` (`sky_bake`+`sky_meaned`, `store_bake`+`CMD_COPY_BUF_TO_TEX3D`, `store_far`, `WG_SCAN`-compacted `4`-wide `finish` preserving `7/8` `last_gbuf` reuse, `resolve`, `resolve_grains`).
   - `deck_tile` (`ao+lit`, `restir_di`, `upscaled+bloom+post`, `hiz_build`, `reference` full-screen maps).
   - `deck_wide` (2-stage active-tile **Snell refraction + TIR + dispersion**, `med_pass`, live `splice`, dynamic spells, `paced` `JUDGE=true`).
   - `deck_admin` (Bernstein-checked 1D `task_wg_offsets` super-dispatch writing `indirect_args`).
2. Eliminate `moving_surface_cs` (`448` sc) and `light_depths_moving` via 4D PGA Motor rest-space reuse + Algebra 6 exact velocity.
3. Build the thin `web/host.ts` (`<= 550` lines) preview path for browser verification.

#### Done when

Every scene (`SCENE 0..22`) renders via `--wreel` on the `<= 8` fixed `DECK` WGSL modules. `SCENE 21` hits `m4_air <= 1.4 ms`, `amd_rdna2_handheld <= 5.0 ms`, `JUDGE=true < 40 ms` with `0` holes, `0` extras, `0` NaNs, `light/* <= 10%`, `tools/w film-judge` `PASS` across all views, and native-vs-browser `PSNR >= 46 dB`.

---

### Stage 4: Atomic flip, mass legacy deletion, thin `wrela-host` & `web/host.ts`, and golden ratification

Goal: flip default `wrela build`, `wrela-host`, `web/host.ts`, and `tools/w check` exclusively to `.wreel` + `DECK`, delete 100% of legacy code in one atomic commit series, and ratify the new `DECK` goldens.

#### Check first

1. Inspect side-by-side `tools/w diff` between legacy and `DECK` renders on `SCENE 21` and `SCENE 22` to verify every pixel delta is an improvement or sub-pixel rounding difference.

#### Work

1. Flip `wrela build`, `wrela-host`, `tools/w`, and `web/host.ts` (`<= 550` lines) exclusively to `.wreel` + `DECK` (dropping `--wreel` flag).
2. **Atomically delete all legacy crates, shaders, stdlib, and Tape v1–v4c code:**
   - `toolchain/shader/` (`5,269` lines), `toolchain/wasm/` (`7,154` lines), `toolchain/sema/src/gpu.rs` (`862` lines), `toolchain/host/src/tool/` (`16` files), `toolchain/isa/src/gen/wrela_vm.rs`.
   - `toolchain/ir/src/tape/{mod,v3,v4c}.rs`, `toolchain/ir/src/derive/tape_v3/`, and legacy GPU IR passes (`toolchain/ir/src/ <= 25,000` lines).
   - `lib/std/gpu/`, `lib/std/stage.wrela`, `lib/std/tool/` (`11` files), `lib/engine/march/store/tape_{core,filtered,interval,v4c,vm_gen}.wrela`, `lib/engine/vm/gpu_vm.wrela`.
   - `web/ui/engine-bridge.js`, `web/worker.js`, WRCS v14 / manifest v16 in `toolchain/abi/`, and `game.wasm`.
3. Ratify new `DECK` goldens once via `tools/w golden --ratify` after visual sign-off.

#### Done when

Zero legacy WGSL, `game.wasm`, WRCS v14, `std::gpu`, `std::tool`, or Tape v1–v4c code remains anywhere in the repository. `tools/w check` and `tools/w web --check` (`web/host.ts <= 550` lines, `deck.wasm <= 96 KiB` raw, `< 500 KiB` cold boot) pass `100%`.

---

### Stage 5: Recalibrate `wrela-sim v2`, 100k 5-oracle fuzz soak, and lock dual-level ratchets

Goal: recalibrate the performance simulator to the `<= 8` fixed `DECK` WGSL modules, prove 5-oracle cross-target soundness across `100,000` randomized `.wreel` bundles, and lock all budgets.

#### Check first

1. Run `100,000` randomized differential fuzz bundles across: (a) compiled Lean 4 `deck-oracle`, (b) Rust `wrela-isa` ref, (c) `flux_jit` + `phase_jit` WASM (`wasmtime` + Chromium), (d) `Reg8`/`Reg16` + `phase_vm` fallbacks, and (e) Core WebGPU `wgpu` `deck_*.wgsl` (`0` mismatches).

#### Work

1. Recalibrate `tools/machines/calibration/dataset.json` and `wrela-sim v2` against live `--serial` timestamps of the `<= 8` fixed `DECK` WGSL modules (`<= 10%` extinct entries, `<= 12%` trained / `<= 18%` unseen error, zero `FAIL sim-drift`).
2. Lock dual-level `tools/cost-budget.json` (`deck_modules` + `flux_passes`), `tools/gate.json` (`--update`), Pure Wrela rules in `tools/layers`, and update `docs/plans/active.md` to point directly to §16 gameplay prototypes + post-cutover 4D spacetime passes (`CCD4`, 4D shutter filtering, 4D light-cone selective rollback).

#### Done when

All verification gates in Section 7 pass on both macOS (Apple Silicon) and Linux (`pop-os`).

## 7. Verification gates

Every stage commit must pass all gates below:

1. **Single commit gate:** `tools/w check` passes with zero warnings, `0` holes, `0` extras, zero `toolchain/isa/` drift, every file `<= 2,500` non-test lines (`tools/layers` Rule 11), and dual-level `tools/cost-budget.json` within `+5%`. (Golden `PSNR >= 42 dB` enforced on Stages 0–2 and post-ratification from Stage 4 onward.)
2. **Visual and lighting gates:** `tools/w film-judge` passes on `SCENE 21` and `SCENE 22` across establishing, `0.5 m` close-up, and silhouette views, and all `light/*` marks stay inside `tools/gate-ceilings.json`.
3. **Browser gate:** `tools/w web --check` passes on strict Core WebGPU with `deck.wasm <= 96 KiB` raw (`<= 42 KiB` Brotli), `web/host.ts <= 550` lines, `< 500 KiB` total cold boot, and zero `core::fmt`/`flt2dec` symbols.
4. **Live Lean 4 and differential gates:** zero-Mathlib `theory/Theory/TapeISA/` + `Rules.lean` build with `0` sorry whenever `toolchain/isa/`, `egraph`, or `theory/` is dirty; the 5-oracle fuzzer (with compiled `deck-oracle`) reports `0` violations across `FLUX` and `PHASE` (including `SIM` rollback and `φ_norm` XOR-128 `SIM_HASH`); `vram_alias` reports `0` slab overlaps.
5. **Simulator and devloop gates:** `wrela-sim v2` passes anti-drift checks (`0` `FAIL sim-drift`), warm `tools/w check` stays `<= 200 ms`, `JUDGE=true < 40 ms`, and warm daemon + host RSS stays `<= 750 MiB`.
6. **Before/after evidence:** Record exact same-machine before and after metrics (WGSL module count, `deck.wasm` KiB, `web/host.ts` lines, live `--serial` GPU ms, calibrated `wrela-sim v2` ms, VRAM MiB, and `PSNR`) in every commit message.
