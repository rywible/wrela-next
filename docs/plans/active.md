# Active roadmap

Status: single active roadmap on branch `t3/cutting-edge-compiler-ideas` as of `2026-12-05`.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Completed foundation

All seven phases of `docs/plans/quality-and-tooling-remediation.md` finished on `2026-12-05` (`c947a90` through `b9ddf54`).

- Zero warnings exist across the Wrela compiler, Rust workspace, `tools/layers`, and `tools/w`.
- `tools/w check` runs `tools/layers` (Rules 1–11), field-truth verification (`JUDGE=true`), ratified golden diff (`PSNR >= 42 dB`), dirty-crate `cargo test`, dirty `web/` headless Chromium verification, and binary soak checks.
- `tools/w film-judge` runs deterministic Tier 1 AOV physics and Tier 2 local DINOv2/SigLIP visual checks (`4/4` real photos `PASS`, `4/4` toys `FAIL`).
- `lib/kit/shapes/` provides craft vocabularies across furniture, masonry, garment, energy, and terrain (`tools/layers` Rule 10).
- `SCENE 21` and `SCENE 22` pass `tools/w film-judge`, and all five previously broken `light/*` gate marks pass at `<= 10.0%`.
- `tools/w web --check` verifies the `< 500 KiB` streamed cold-boot client (`62.2 KiB` Brotli / `68.9 KiB` Zstd), thin `engine.wasm` (`67.7 KiB` raw, `wrela-tape-jit` + SIMD128 VM), `boot.wtape` (`11.4 KiB`), `<= 50 ms` Startup Device Calibration, and the wired Spell Workbench.
- Earlier completed and superseded plans live in `docs/plans/archive/`.

## 2. Next active work (`docs/lore.md` §16 gameplay prototypes)

Do not add new biomes or speculative engine tiers until the two gameplay proofs in `docs/lore.md` §16 are playable and validated:

1. **Prototype 1: playable 1v1 controller parry duel.**
   - Wire the 8-way radial word wheel (`web/ui/wheel.js` and native gamepad input) to live incoming telegraphs and the `engine.wasm` CCG spell compiler (`rules::spell_grammar`, `rules::spell_bus`, Tier-0 `wrela-tape-jit`).
   - Drive real-time clash timing, parry windows, reaction feedback (`fulgurite_sinter_parry`, steam, scatter), and camera framing in `SCENE 22` at `>= 60 fps` on balanced hardware.
   - Verify deterministic replay round-trips (`#replay=...`) and frame-accurate parry verdicts via automated tests.
2. **Prototype 2: text and 2D language deciphering workbench.**
   - Expand the keyboard-first Spell Workbench (`web/ui/grimoire.js`) and `game/rules` seasonal cipher so a player deduces unknown word roots, inflections, and counter-spells strictly from physical field observations and duel logs.
   - Keep zero hardcoded JS spell tables; serve every grammar rule, lexeme, and verification result from `engine.wasm` / `wrela-tape-jit`.
   - Measure deciphering legibility, WCAG AAA contrast, and `<= 0.05 ms/frame` HUD cost in `tools/w web --check`.

## 3. Deferred items (revisit only on empirical trigger)

Keep the deferred items in `docs/plans/quality-and-tooling-remediation.md` §13 closed unless real gameplay hits their stated numeric triggers:

- Tier-1 Spatial-Cell Trace-JIT and Reality GC: only if real duels accumulate `> 10` overlapping persistent edits in one cell with measurable frame-time drift.
- Tier-2 Runtime CPU WASM Micro-JIT (`WebAssembly.compile()`): only if the WASM-SIMD128 Tape interpreter exceeds `1.5 ms/tick` in real duels.
- `unorm8` quantized residual bricks: only if low-RAM browser streaming hits VRAM exhaustion.
- New procedural biomes or islands (`SCENE 23`): only after both §16 gameplay prototypes pass.
