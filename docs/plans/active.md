# Active roadmap

Status: Tape-native Pure Wrela + `.wreel` + `DECK` foundation landed on branch `t3/tape-native-wreel-deck` as of `2026-12-06`.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Completed foundation (`docs/plans/tape-native-architecture.md`)

- **Layer 0 (`toolchain/isa/` + zero-Mathlib Lean 4):** frozen `FLUX` 4D spacetime math ISA (`ENV(w_t)`, tier-partitioned transport `OP_EXT`, Ring 2 MDT early-clobber & multi-reg peak scanning), fixed 32-bit RISC-V `PHASE` transactional control ISA (`code >> 3` zero-overlap bands, static `PhaseType`/Format E/capability certifier, natural-alignment bitmask sandbox, `64 B` CoW `SIM` rollback including guard cacheline, decoupled `hash_dirty_bitmap` `φ_norm` XOR-128 `SIM_HASH`), canonical `FluxRecord`/`PhaseRecord` `.wreel` container with full 256-bit domain-separated Ed25519 signing, and 13-op Fixed GPU Command Ring. Zero-Mathlib Lean 4 proofs (`theory/tape_isa.toml`: 35 jobs, `0` sorry, compiled 4-region `deck-oracle`) pass `wrela isa-check`.
- **Immutable `DECK` evaluation shell (`toolchain/deck/`, `toolchain/deck/wgsl/`, `web/host.ts`):**
  - `#![no_std]` `wrela-deck` compiles to `deck.wasm` (`71.30 KiB` raw, `<= 96 KiB` raw / `<= 42 KiB` br budget; `0` `core::fmt`, `flt2dec`, or `workbench` symbols verified on the unstripped binary before `wasm-opt`; 16-byte-aligned non-wrapping `FreeListGlobalAlloc`; disjoint 64-byte-aligned `DECK_ARENA` for `phase_jit`; `BTreeMap` + binary LBVH `SpatialIndex`; `573 B` `MODAL16` AudioWorklet WASM wired into `web/audio-worklet.js`).
  - Strictly `8` fixed Core WebGPU 1.0 WGSL modules (`deck_{micro12,fast32,tile,wide,admin,trace,visbuf,present}.wgsl`, `kept = 0 B`, `2` bind groups, zero optional WebGPU features) passing `naga` and live Metal `DeckGpuExecutor` verification (`16`-stream randomized GPU differential test + `23/23` `wrela-host --wreel --scenes` pass).
  - Thin `web/host.ts` (`520` lines, `<= 550` budget, down from `3,120` lines) aligned 1:1 with `gpu_ring.rs` and `deck_trace.wgsl`/`deck_present.wgsl`, verified in headless Chromium via `tools/w web --check`.
- **Pure Wrela frontend & dual RVSDG IR:** `field fn`, `kernel flux fn` (strict `std`/`engine` allowlist, transitive effect + recursion checks), `fiber fn` (cross-block CFG borrow-across-yield liveness and transitive `fiber -> fn -> fiber` cycle detection), `@exact`, `lib/std/{flux,deck}.wrela`, `lib/engine/deck_graph.wrela`, Pure Wrela Spell Workbench (`game/rules/spell_workbench.wrela`), RVSDG `FluxIR` + `PhaseIR` + `.wreel` emitter (`wrela build --wreel`, `tools/w test --wreel`).
- **Deleted legacy subsystems:** `toolchain/tape-jit/`, `lib/std/tool/`, `toolchain/host/src/tool/`, `lib/engine/vm/gpu_vm.wrela`, `toolchain/isa/src/gen/wrela_vm.rs`, `web/worker.js`, and `web/ui/engine-bridge.js`.
- **Verification & ratchets:** `100,000`-case differential fuzz soak (`eval_v5_u32`, `simd_chunk`, `flux_jit`, `eval_phase_ref`, `phase_vm`, executed `phase_jit` WASM, and Lean 4 `deck-oracle` subprocess checks), dual-level `tools/cost-budget.json`, Pure Wrela / `DECK` rules in `tools/layers`, ratified `tools/goldens/scene21_v0.png`, and `tools/w check` + `tools/w web --check` green.

## 2. Remaining full-cutover & gameplay work

1. **Full engine pass migration onto `DECK`:** port the 50 legacy `@compute` passes under `lib/engine/{march,matter,picture,reference}/` into Pure Wrela `lib/engine/deck_graph.wrela` `.wreel` passes, complete remaining `OP_EXT` arms in `deck_tile.wgsl` / `deck_wide.wgsl` and full 3×3×3 B-spline MPM in `deck_trace.wgsl`, and drive real `SCENE 0..22` frames end-to-end from `.wreel` on both native and browser `DeckHost`.
2. **Final legacy compiler crate retirement:** once all engine passes and CPU `@test`s run natively on `.wreel` + `DECK`, delete `toolchain/shader/`, `toolchain/wasm/`, `toolchain/sema/src/gpu.rs`, `lib/std/gpu/`, `lib/std/stage.wrela`, and Tape v1–v4c legacy IR passes (`toolchain/ir/src/` target `<= 25,000` lines).
3. **Browser Spell Workbench `.wreel` wiring & gameplay prototypes (`docs/lore.md` §16):** route `web/ui/overlay.js` spell compilation through `deck.wasm` executing compiled `game/rules/spell_workbench.wrela` `.wreel` exports, then build Prototype 1 (1v1 controller parry duel) and Prototype 2 (2D language deciphering workbench).
