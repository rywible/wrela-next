# Plan: quality remediation, immutable Tape engine, deterministic film-quality judge, and craft vocabulary

Status: completed on `2026-12-05` on branch `t3/cutting-edge-compiler-ideas` (`c947a90` through `b9ddf54`). Active work continues in `docs/plans/active.md`.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

This plan states what to fix, what gates to add, what parts of `tape-runtime-jit.md` to integrate, what parts to defer, and when each phase is complete. Commit messages hold before and after measurements from the same machine (`AGENTS.md`).

## 1. Purpose

Agents write the toolchain, the engine, and the game (`AGENTS.md`). Experience in this repository shows one clear law: agents obey mechanical checks every time, and agents drift past prose rules over time.

The three-layer rules in `tools/layers` hold because `tools/layers` fails the build on any fault. Seven concrete faults built up where no mechanical check exists:

1. **Warnings create ignored noise.** The Wrela compiler defines `16` warning codes (`W0001` to `W0016` in `toolchain/diag/src/codes.rs`), `toolchain/Cargo.toml` sets `dbg_macro` and `todo` to `warn`, and `tools/w` prints `WARN` lines that agents ignore. Every check in this repository must emit either a pass or an error.
2. **Visual defects survive `tools/w check`.** `tools/w check` renders one frame of `SCENE 21` without a field-truth check (`JUDGE=true`) and without a ratified golden diff. Stair-step shadows and vertical wall streaks persisted in `SCENE 21` across many commits. `tools/w judge` passed broken frames because its thresholds accept `12%` clipped pixels, `8%` black pixels, and coarse gradient proxies.
3. **No hard film-quality judge exists.** Agents cannot judge scale, materials, composition, or lighting reliably. Scenes still read as toys (`SCENE 21`, `SCENE 22`) because no deterministic gate separates real-world film fidelity from primitive SDF renders.
4. **Agents bypass the craft vocabulary.** `game/world/table.wrela` looks like real woodcraft because it uses the `lib/kit/shapes/` craft DSL (`slab`, `lathe`, `apron`, `carve`, `ornament`, `wear`, physical `cm`/`mm` units) without mesh fitting. Later scenes (`game/world/duel_court.wrela`) ignored `lib/kit/shapes/` and wrote raw `cylinder_distance`, `box_distance`, and `smin` primitives inline.
5. **Monomorphized shaders and compiled world data bloat pipelines, cold boot, and RAM.** `SCENE 21` still compiles `57` pipelines across multi-MiB WGSL, links world content into `game.wasm` (`47.0 MiB` linear memory), takes `68 s` to `87 s` cold on M4, and holds `4.05 GiB` combined RSS in `wrela-host --serve` (`2.95 GiB`, `199p`) and `wrela daemon` (`1.10 GiB`).
6. **Unwired code and broken light baselines accumulate.** Several `toolchain/ir/src/derive/` modules and `ccd4_spheres` run only in unit tests or `verify_opt`. Five `light/*` marks in `tools/gate.json` hold error rates between `18.6%` and `79.72%`, and `tools/w status` reports zero soak runs.
7. **Monolith files and open pipeline budgets slow agents down.** Fifteen production files exceed `3,000` lines each (`lib/std/field.wrela` has `8,743` lines; `toolchain/ir/src/opt.rs` has `6,308` lines). `tools/cost-budget.json` has an empty `pipelines` map.

This plan fixes all seven faults in one conflict-free sequence:

- Lock zero warnings and binary correctness gates first (Phase 1).
- Build the high-leverage compiler and engine consolidation from `tape-runtime-jit.md`: `wprof 2` + Generative Auto-ISA, Visibility Buffer `shade_mega_cs` (with gated AOV export), `vram_alias`, and `trace_wavefront_cs` (`<= 16` immutable pipelines) (Phase 2).
- Build the deterministic two-tier film-quality visual judge (`tools/w film-judge`) on top of `shade_mega_cs` AOVs (Phase 3).
- Lock live-reachability and craft-vocabulary rules in `tools/layers` and prune dead code (Phase 4).
- Expand `lib/kit/shapes/` to four new game domains, repair `SCENE 21`, rebuild `SCENE 22` until it passes `tools/w film-judge`, and fix the five broken `light/*` gate marks (Phase 5).
- Lock the `2,500` non-test-line file ratchet, split remaining monoliths, lock the `<= 16` pipeline cost budgets, and cap devloop RSS and disk use (Phase 6).
- Ship the `< 500 KiB` streamed `.wtape` browser client, deterministic Startup Device Calibration, wired Spell Workbench UI, plan consolidation, and full `AGENTS.md` workflow integration (Phase 7).

## 2. Targets

All targets hold on the M4 (`16 GiB` RAM), on `pop-os`, and in strict WebGPU 1.0 core mode (`--webgpu-core-only`). Baselines come from commit `a698906` on the M4.

### Zero warnings, visual truth, and deterministic film-quality judge

| Subject | Baseline (`a698906`) | Target |
| --- | --- | --- |
| Wrela compiler warning codes (`W0001`–`W0016`, `Severity::Warning`) | `16` warning codes | `0` (`Severity::Warning` deleted; errors or passes only) |
| Rust/Clippy warnings and `tools/w` `WARN` lines | `warn` lints + `WARN` prints | `0` (all lints `deny` or deleted; binary `PASS`/`FAIL` only) |
| `SCENE 21` field-truth check in `tools/w check` | Not run | Runs every check (`0` holes, `0` extras) |
| `SCENE 21` ratified golden check in `tools/w check` | Rolling `HEAD` ref only | Checked against in-repo ratified golden (`PSNR >= 42 dB`) |
| `tools/w film-judge` runtime (Tier 1 AOV + Tier 2 local models) | Not built | `<= 1.0 s` local on M4 MPS / `pop-os`; zero API cost; `100%` deterministic |
| `tools/w film-judge` calibration suite (`tools/judge-cal/`) | Not built | `4/4` real CC0 photos `PASS`; `4/4` known toys (`SCENE 21`, `22`, `15`, `1`) `FAIL` |
| `SCENE 22` under `tools/w film-judge` (Tier 1 + Tier 2) | Fails (toy look) | `PASS` on establishing, `0.5 m` close-up, and silhouette views |
| `light/flash_alcove` error (`tools/gate.json`) | `79.72%` | `10.0%` or less |
| `light/offscreen_refl` error (`tools/gate.json`) | `54.29%` | `10.0%` or less |
| `light/parry_shatter` error (`tools/gate.json`) | `29.81%` | `10.0%` or less |
| `light/parry_branch` error (`tools/gate.json`) | `23.05%` | `10.0%` or less |
| `light/glass_caustic` error (`tools/gate.json`) | `18.60%` | `10.0%` or less |
| Background soak freshness (`tools/w status`) | `no runs yet` | Last green run `<= 24 h` old; `FAIL` on soak-enabled hosts if stale |

### Immutable engine, Auto-ISA, browser boot, and Startup Device Calibration

| Subject | Baseline (`a698906`) | Target |
| --- | --- | --- |
| Total WebGPU pipelines (`SCENE 21` and `SCENE 22`) | `57` pipelines | `<= 16` immutable pipelines (`O(1)` in world and spell count) |
| Active GPU passes per frame (`SCENE 21`) | `~38` passes | `<= 15` passes |
| Total shipped WGSL (raw / compressed `zstd` or `br`) | Multi-MiB across `4` modules | `<= 150 KiB` raw / `<= 35 KiB` compressed (`<= 2` modules) |
| Real M4 Metal `store_finish` / `shade_mega_cs` after Phase 2 | Baseline | At least `20%` faster via `wprof 2` Auto-ISA + `f16x2` + VisBuffer |
| `SCENE 21` (`640x360`, `wrela-sim` `m4_air` / `rtx4060`) | `2.1 ms` / `1.8 ms` | `<= 1.2 ms` / `<= 1.0 ms` |
| Shipped `engine.wasm` binary (`zstd` / `br`, includes `tape.zdict`) | Multi-MiB `game.wasm` | `<= 350 KiB` compressed (zero compiled world content) |
| Live WASM linear memory (`SCENE 21`) | `47.0 MiB` | `<= 20 MiB` (`<= 16 MiB` on low-RAM startup tier) |
| Peak VRAM (`SCENE 21` balanced / low-RAM startup tier) | `123.1 MiB` (fixed) | `<= 95 MiB` balanced / `<= 65 MiB` low-RAM (`0` quality loss) |
| Startup Device Calibration probe time (first visit / cached) | Not built | `<= 50 ms` first visit (`0 ms` cached; works without `timestamp-query`) |
| Cold browser first-frame boot (`< 500 KiB` `zstd`/`br`) | Multi-MiB / multi-second | `< 400 ms` (100 Mbps) / `< 700 ms` (20 Mbps) / `< 150 ms` warm |
| New season world update (islands, spells, creatures, rules) | Client rebuild required | `0 B` WGSL delta, `0 B` WASM delta, dictionary-Zstd `.wtape` stream |

### Reachability, craft vocabulary, modularity, and devloop hygiene

| Subject | Baseline (`a698906`) | Target |
| --- | --- | --- |
| Orphan workspace crates (`toolchain/Cargo.toml`) | `1` (`wrela-tape-jit`) | `0` (`wrela-tape-jit` wired into `engine.wasm` in Phase 7) |
| Unwired IR modules or `std::derive::*` intrinsics | `8+` modules | `0` outside explicit capped `<= 2` experimental list |
| Raw `std::field` primitive calls in `game/world/` hero assets | Allowed everywhere | `0` (`tools/layers` Rule 10 enforces `lib/kit/` craft vocabulary) |
| Gold-exemplar craft domains in `lib/kit/shapes/` | `1` (furniture) | `5` (furniture, masonry/ruins, robed casters, physical magic, landscape/coast) |
| Automatic `cargo test` on dirty Rust crates in `tools/w check` | Manual only | Runs automatically on every dirty crate |
| New `.rs` or `.wrela` file size limit (non-test lines) | None | `2,500` non-test lines or less (silent below; hard error above; no function cap) |
| Hot GPU pipelines locked in `tools/cost-budget.json` | `0` (`pipelines: {}`) | All `<= 16` immutable pipelines locked within `+5%` headroom |
| Combined `wrela daemon` + `wrela-host --serve` RSS | `4.05 GiB` (`1.10` + `2.95`) | `750 MiB` or less after `10` sequential scene renders (`<= 80p` LRU pool) |
| `~/.wrela` disk cache size | `12.55 GB` | `2.0 GiB` or less via automatic LRU prune |
| Cold `SCENE 21` / `SCENE 22` GPU run time on M4 | `68 s` to `87 s` | `<= 10 s` cold; `<= 200 ms` warm `tools/w check` |
| Active plan documents in `docs/plans/` | `11` overlapping files | `1` active roadmap (`docs/plans/active.md`); rest archived |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Binary Check | A compiler diagnostic or tool rule that emits only `PASS` or `FAIL` (`Error`), never a warning. |
| Ratified Golden | A reference PNG stored in `tools/goldens/` that a human reviewed and approved. A script updates it only with an explicit `--ratify` flag. |
| `wprof 2` | Extended profile format carrying per-kernel tallies, real `--serial` hardware pass timings, per-Kind pixel histograms, dynamic opcode-pair heat, and `SKIP_IF` branch bias. |
| Generative Auto-ISA | Build-time synthesis of up to `16` verified compound opcodes directly into the WGSL Tape VM `switch`, paired with dead-opcode pruning and `verify_opt` validation. |
| Visibility Buffer | A compact 64-bit per-pixel hit handle (`Rg32Uint`) written by primary visibility rasterization, replacing the 4-layer `Rgba16Float` G-buffer. |
| `shade_mega_cs` | Single warp-binned compute pass that evaluates Tape v4 materials into registers, runs ReSTIR DI/GI and volumes, writes HDR directly, and optionally writes AOV buffers under `--aov-dir`. |
| `trace_wavefront_cs` | Single cell-and-octant-sorted secondary ray kernel executing shadows, reflections, refractions, GI, caustics, and acoustic rays in lockstep. |
| AOV Buffer | An engine output buffer dumped beside the beauty image under `--aov-dir`: `depth`, `world_normal`, `albedo`, `roughness`, `emissive`, `direct`, and `indirect`. |
| Tier 1 Judge | Deterministic AOV physics, multi-octave normal/depth frequency energy, depth-band tonal hierarchy, contact grounding, and artifact defect checks. |
| Tier 2 Judge | Local deterministic learned-vision checks: DINOv2 patch Real-vs-Toy margin, Patch Toyness Heatmap, Q-Align/TOPIQ perceptual realism floor, and SigLIP brief alignment. |
| Patch Toyness Heatmap | A spatial overlay PNG highlighting the exact `14x14` DINOv2 patches whose embeddings sit closer to the Toy Bank than to the Real-Photo Bank. |
| Calibration Suite | Twelve fixed images (`4` real CC0 photos, `4` high-craft renders, `4` known toys) that `tools/w film-judge` must classify with `100%` positive/negative separation. |
| Craft Vocabulary | Reusable domain abstractions in `lib/kit/shapes/` (`Craft`, `slab`, `lathe`, `carve`, `ornament`, `wear`, masonry, robes, magic, terrain) that encode multi-scale bevels, seams, and wear. |
| Gold Exemplar | One reference `.wrela` asset per domain (like `game/world/table.wrela`) demonstrating idiomatic `lib/kit/` craft composition, physical units, and passing `tools/w film-judge`. |
| Startup Device Calibration | One-shot boot probe (`<= 50 ms`, cached per GPU adapter signature) using `adapter.limits`, `adapter.features`, and `onSubmittedWorkDone()` to select deterministic LRU pool caps, `@id(k)` workgroup shape, and drawn `SCALE` factor with zero mid-frame drift. |
| Live Reachability | A static proof that a crate, compiler module, or `std::derive::*` intrinsic executes during `wrela build` or an active `SCENE`. |
| Size Ratchet | A JSON file (`tools/size-ratchet.json`) recording the current non-test line count of each file over `2,500` non-test lines and rejecting any increase. |
| Ceiling | A hard maximum allowed error in `tools/gate-ceilings.json` that `tools/gate --update` cannot raise. |
| Wire-or-Delete | The rule that every compiler pass, crate, or engine helper must either run on a live scene or be removed from the tree. |

## 4. Rules

Obey `AGENTS.md` in every phase. Add these rules for this plan:

1. **Freeze new biomes and speculative runtime JIT tiers until this plan is done.** Do not add new islands (`SCENE 23`), Tier-1 Reality GC, Tier-2 runtime `WebAssembly.compile()`, or `unorm8` residual bricks during this plan (section 13).
2. **Emit zero warnings across the repository.** Never add a warning to the Wrela compiler, Rust lints, `tools/layers`, or `tools/w`. If a condition matters, make it an error. If it does not justify blocking a commit, stay silent.
3. **Build the mechanical check before the change.** Add each gate rule or verification test first, observe it fail, and then implement the fix until it passes.
4. **Keep the automated visual judge 100% deterministic.** Do not add non-deterministic VLM critic calls to automated gates. Use AOV physics (Tier 1), local vision-encoder metrics with spatial heatmaps (Tier 2), and the Calibration Suite.
5. **Keep `@strict` and `@deterministic` bit-exact.** `f16x2` narrowing and bounded minimax rewrites apply strictly outside `@strict` and `@deterministic` contracts.
6. **Delete superseded passes and dead code in the same commit.** When `shade_mega_cs`, `trace_wavefront_cs`, or streamed `.wtape` manifests land, delete the replaced G-buffer passes, separate ray pipelines, and compiled scene paths immediately.
7. **Change one concern per commit.** Do not combine unrelated subsystems in one commit. Record exact before and after numbers from the same machine in the commit message.
8. **Cite every outside model, algorithm, and dataset in `docs/citations.md`.** Add `DINOv2`, `Q-Align`/`TOPIQ`, `SigLIP`, Zstandard dictionary compression, Visibility Buffer, Wavefront Path Tracing, and CC0 reference photography sources in the commit that introduces them. Keep `.judge-bank/` and `.forge/` git-ignored so nothing external ships in the game.
9. **Keep `tools/w check` fast when warm.** Warm `tools/w check` stays at `200 ms` or less for unchanged shaders, or within `500 ms` when the fast canary truth check runs.

## 5. Phase order

Execute the seven phases in strict order so every phase builds cleanly on the previous phase with zero rework.

| Phase | Title | Main files | Primary outcome |
| --- | --- | --- | --- |
| 1 | Zero warnings and uncheatable correctness gates | `toolchain/diag/`, `toolchain/sema/`, `toolchain/Cargo.toml`, `tools/w`, `tools/gate`, `tools/gate-ceilings.json` | Delete `Severity::Warning`; binary `PASS`/`FAIL` everywhere; field-truth canary, ratified goldens, auto `cargo test`, `gate` ceilings |
| 2 | `wprof 2` Generative Auto-ISA and `<= 16`-pipeline Immutable Engine | `toolchain/ir/src/{pgo,egraph,tape/isa_mine,precision_opt,vram_alias}.rs`, `toolchain/shader/`, `lib/engine/march/` | Live WGSL superop synthesis + dead-opcode pruning; `f16x2` + VisBuffer `shade_mega_cs` (with `--aov-dir`) + `vram_alias`; `trace_wavefront_cs` (`<= 16p`, `<= 35 KiB` WGSL) |
| 3 | Deterministic two-tier film-quality visual judge | `toolchain/host/`, `tools/w`, `tools/film_judge.py`, `tools/judge-cal/`, `docs/citations.md` | Tier 1 AOV physics + Tier 2 DINOv2 patch toyness heatmap / Q-Align / SigLIP, calibrated `4/4` real photos `PASS` vs `4/4` known toys `FAIL` |
| 4 | Live reachability, craft-vocabulary rules, and dead-code removal | `tools/layers`, `tools/forge`, `toolchain/ir/`, `theory/` | Rules 9 and 10 in `tools/layers`; dead IR passes deleted (`tape-jit` allowlisted until Phase 7); `.glb` mesh fitting retired from `tools/forge`; accurate Lean docs |
| 5 | Craft vocabulary expansion, scene repair, and light-judge recovery | `lib/kit/shapes/`, `lib/engine/march/`, `game/world/`, `game/scenes/main.wrela`, `tools/gate.json` | Four new `lib/kit/shapes/` domain vocabularies + gold exemplars; `SCENE 21` and `SCENE 22` pass `tools/w film-judge`; five `light/*` cases `<= 10%` |
| 6 | File-size ratchets, monolith splits, cost budgets, and devloop hygiene | `tools/layers`, `tools/size-ratchet.json`, `tools/cost-budget.json`, `lib/std/`, `toolchain/`, `tools/w` | Binary `2,500` non-test LOC cap; remaining monoliths split; all `<= 16p` locked in `cost-budget.json`; RSS `<= 750 MiB`; `~/.wrela <= 2 GiB`; cold M4 `<= 10 s` |
| 7 | `< 500 KiB` streamed client, Startup Device Calibration, Spell Workbench, and `AGENTS.md` | `toolchain/{wasm,tape-jit,driver}/`, `web/`, `docs/plans/`, `AGENTS.md` | Thin `engine.wasm` (`<= 350 KiB`) + dictionary-Zstd `.wtape` + wired Tier-0 `tape-jit`; `<= 50 ms` Startup Device Calibration; Cloudflare `< 500 KiB` boot + Spell Workbench; `AGENTS.md` updated + plans consolidated |

---

## 6. Phase 1: zero warnings and uncheatable correctness gates

Done on 2026-12-05 (`c947a90`, `cc1f103`).

---

## 7. Phase 2: `wprof 2` Generative Auto-ISA and `<= 16`-pipeline Immutable Engine

Done on 2026-12-05 (`9abb39e`, `bd5f4a5`, `7326363`).

---

## 8. Phase 3: deterministic two-tier film-quality visual judge

Done on 2026-12-05 (`ec2f8b9`).

---

## 9. Phase 4: live reachability, craft-vocabulary rules, and dead-code removal

Done on 2026-12-05 (`5aa6890`).

---

## 10. Phase 5: craft vocabulary expansion, scene repair, and light-judge recovery

Done on 2026-12-05 (`a372141`, `bcb7707`).

---

## 11. Phase 6: file-size ratchets, monolith splits, cost budgets, and devloop hygiene

Done on 2026-12-05 (`8cd4b60`, `f98dc3b`, `0b5dc72`, `fa3caa9`).

---

## 12. Phase 7: `< 500 KiB` streamed client, Startup Device Calibration, Spell Workbench, and `AGENTS.md`

Done on 2026-12-05 (`de2f0f4`, `788e75f`, `598917c`, `b9ddf54`, and the plan/AGENTS consolidation commit).

---

## 13. Do not build these (deferred or excluded)

Each item below is explicitly excluded from this plan. Revisit deferred items only when the stated empirical trigger occurs in real gameplay:

- **Tier-1 Spatial-Cell Trace-JIT and Reality GC (`tape-runtime-jit.md` Phase 3):** `docs/lore.md` §8 and §11 state that shaped duel matter decays cleanly after each bout. Revisit only if playable duels accumulate `> 10` overlapping persistent edits in one cell with measurable frame-time drift.
- **Tier-2 Runtime CPU WASM Micro-JIT (`WebAssembly.compile()` at runtime, `tape-runtime-jit.md` Phase 4):** avoids `'wasm-unsafe-eval'` CSP friction and a fifth determinism target. Revisit only if the WASM-SIMD128 Tape interpreter exceeds `1.5 ms/tick` in real duels.
- **`unorm8` Quantized Residual Bricks (`tape-runtime-jit.md` Phase 5):** avoids brick-boundary normal seams while VRAM is already `<= 95 MiB`. Revisit only if real low-RAM browser streaming hits VRAM exhaustion.
- **Dynamic 120-frame mid-session live GPU PGO loops (`tape-runtime-jit.md` Phase 5):** replaced by deterministic Startup Device Calibration (Phase 7) so frames never drift mid-session and Safari/Firefox work without `timestamp-query`.
- **Per-superop manual Lean 4 proofs and 5-target fuzzers (`tape-runtime-jit.md` Phase 6):** existing `wrela verify-opt` + interval bounds certify all active targets; keep Lean 4 (`theory/`) for core mathematical laws.
- **Non-deterministic VLM critic calls inside automated commit or scene gates.**
- **`.glb` / external 3D-mesh fitting pipelines in `tools/forge`.**
- **New procedural biomes or islands (`SCENE 23` stays paused until this plan and the `docs/lore.md` §16 prototypes complete).**
- **Warnings of any kind in the Wrela compiler, Rust lints, `tools/layers`, or `tools/w`.**

## 14. How to keep this plan

- Update a phase section to one line ("Done on YYYY-MM-DD", with its commit hash) when its `Done when` criteria hold.
- Keep measurements in commit messages, not in this file, except baseline and target tables in section 2.
- Keep this file in ASD-STE100: short sentences, active voice, one instruction or one fact per sentence, and one term for one meaning.
