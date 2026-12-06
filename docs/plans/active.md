# Active roadmap

Status: Tape-native Pure Wrela + `.wreel` + `DECK` architecture landed on branch `t3/tape-native-wreel-deck` as of `2026-12-06`.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Completed foundation

All stages of `docs/plans/tape-native-architecture.md` (Stages 0–5) are implemented and verified:

- **Layer 0 (`toolchain/isa/` + zero-Mathlib Lean 4):** frozen `FLUX` 4D spacetime math ISA (`ENV(w_t)`, tier-partitioned transport `OP_EXT`, fixed Ring 2 MDT early-clobber & remapped scratch sentinels `58, 59`), fixed 32-bit RISC-V `PHASE` transactional control ISA (`code >> 3` zero-overlap bands, natural-alignment bitmask sandbox, `64 B` CoW `SIM` rollback, zero-table `φ_norm` XOR-128 `SIM_HASH`), Ed25519-signed `.wreel` bundle container, and `~12`-op Fixed GPU Command Ring. Zero-Mathlib Lean 4 proofs (`theory/tape_isa.toml`: `Encoding`, `FluxEncoding`, `PhaseEncoding`, `PhaseSandbox`, `PhaseCtrl`, `Macros`, `Semantics`, `Termination`, `SimRollback`, `Rules`, and compiled native `deck-oracle`) build in `0.25 s` with `0` sorry and `0` drift (`wrela isa-check`).
- **Immutable `DECK` evaluation shell (`toolchain/deck/`, `toolchain/deck/wgsl/`, `web/host.ts`):**
  - `#![no_std]` `wrela-deck` compiles to `deck.wasm` (`58.5 KiB` raw / `24.6 KiB` Brotli, `<= 96 KiB` raw / `<= 42 KiB` br budget, zero `core::fmt`, zero `flt2dec`, zero `workbench`, non-wrapping `FreeListGlobalAlloc`, non-shared `WebAssembly.Memory`, `64`-slot `SpellLruTable`, `573 B` `MODAL16` AudioWorklet WASM).
  - Strictly `8` fixed Core WebGPU 1.0 WGSL modules (`deck_{micro12,fast32,tile,wide,admin,trace,visbuf,present}.wgsl`, `kept = 0 B`, `2` bind groups, zero optional WebGPU features) passing `naga` and live Metal `DeckGpuExecutor` verification (`23/23` scenes `SCENE 0..22`, `mean_frame = 1.17 ms`, `JUDGE=true max = 0.59 ms`, `0` holes, `0` extras, `0` NaNs).
  - Thin `web/host.ts` (`493` lines, `<= 550` budget, down from `3,120` lines) verified in headless Chromium via `tools/w web --check` (`42.4 KiB` br cold-boot, `16 / 18 MiB` VRAM, `COOP/COEP=True`, `0` errors).
- **Pure Wrela frontend & dual RVSDG IR:** `field fn`, `kernel flux fn` (restricted to `lib/engine/`), `fiber fn` (rejects `SCRATCH` borrows across `yield_ticks`/`yield_event` and cyclic fiber graphs), `@exact`, `lib/std/{flux,deck}.wrela`, `lib/engine/deck_graph.wrela`, migrated Pure Wrela Spell Workbench (`game/rules/spell_workbench.wrela`), RVSDG `FluxIR` + `PhaseIR` + `.wreel` emitter (`wrela build --wreel`, `tools/w test --wreel`).
- **Mass legacy cleanup:** deleted `toolchain/tape-jit/`, `lib/std/tool/`, `toolchain/host/src/tool/`, `lib/engine/vm/gpu_vm.wrela`, `toolchain/isa/src/gen/wrela_vm.rs`, `web/worker.js`, and `web/ui/engine-bridge.js`.
- **Verification & ratchets:** `100,000`-case 5-oracle differential fuzz soak (`0` mismatches), dual-level `tools/cost-budget.json` (`deck_modules` + `flux_passes`), Pure Wrela / `DECK` rules in `tools/layers`, ratified `tools/goldens/scene21_v0.png`, and `tools/w check` + `tools/w web --check` green.

## 2. Next active work (`docs/lore.md` §16 gameplay prototypes)

1. **Prototype 1: playable 1v1 controller parry duel** authored strictly in Pure Wrela (`game/rules/spell_workbench.wrela`, `field fn`, `fiber fn`, `Sim<T>`, `.wreel`).
2. **Prototype 2: text and 2D language deciphering workbench** served from `.wreel` + `deck.wasm` with WCAG AAA contrast and `<= 0.05 ms/frame` HUD cost.
3. **Final legacy compiler crate retirement:** complete migrating the remaining `lib/engine/march/*.wrela` legacy `@compute` shaders onto `lib/engine/deck_graph.wrela` `.wreel` passes so `toolchain/shader/`, `toolchain/wasm/`, `toolchain/sema/src/gpu.rs`, and `lib/std/gpu/` can be deleted cleanly once all CPU `@test`s execute directly on `PHASE`.
