# Plan: quality remediation, immutable Tape engine, deterministic film-quality judge, and craft vocabulary

Status: unified master remediation and engine-consolidation plan on branch `t3/cutting-edge-compiler-ideas`, written against commit `a698906`. This plan supersedes the overlapping parts of `docs/plans/tape-runtime-jit.md` and executes before new game content or new biomes.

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

Goal: remove all warnings from the Wrela compiler, Rust workspace, and `tools/w`, and make `tools/w check` fail automatically on visual regressions, Rust test failures, and soak alerts.

### Check first

1. Run `tools/w judge --image` on the current `SCENE 21` frame and record that it reports `PASS` despite visible shadow stair-stepping and wall streaks.
2. List all `16` warning codes (`W0001`–`W0016`) in `toolchain/diag/src/codes.rs` and count current warning occurrences across `lib/` and `game/`.
3. Record current `tools/w check` runtime, the five `light/*` values in `tools/gate.json`, and `tools/w status` soak state.

### Work

1. **Remove warnings from the Wrela compiler and Rust workspace (`toolchain/diag/`, `toolchain/sema/`, `toolchain/driver/`, `toolchain/cli/`, `toolchain/Cargo.toml`).**
   - Delete `Severity::Warning` from `toolchain/diag/src/diagnostic.rs` and remove warning suppression plumbing (`std_warnings`, warning counters) from `toolchain/driver/` and `toolchain/cli/`.
   - Classify each of the `16` warning codes (`W0001`–`W0016`) into one of two buckets, then retire all `W00xx` codes:
     - **Promote to hard `E****` error** (real bugs and dead code with zero false positives): `W0001` (unused local without `_` prefix), `W0002` (unreachable code), `W0003` (case-conflicting module file), `W0004` (`Clone` beside `Copy`), `W0006` (`var` never mutated), `W0008` (unused private fn or const), `W0009` (redundant `take`), `W0011` (`@test` that cannot fail), `W0012` (request polled in same call), and `W0015` (local shadowing a `const` parameter).
     - **Promote to `E****` only if exact, otherwise delete** (heuristic/style nags): `W0005` (positional arg swap), `W0007` (`GpuData` field packing), `W0010` (copy of read-only place), `W0013` (counted `while`), `W0014` (un-hoistable GPU uniform work), and `W0016` (idle-clock draw work). Delete any check that cannot be a zero-false-positive hard error.
   - Fix every promoted error across `lib/`, `game/`, and `toolchain/tests/`.
   - Set `[workspace.lints.clippy]` `dbg_macro = "deny"` and `todo = "deny"` in `toolchain/Cargo.toml`, and pass `RUSTFLAGS="-D warnings"` for toolchain builds inside `tools/w`.
   - Remove all `WARN` prints from `tools/w`: make an unresolved soak failure a hard `FAIL` in `tools/w check` (with an explicit recovery flag only for commits fixing the alert).
2. **Delete the fake `tools/w judge` verdict (`tools/w`).**
   - Remove `cmd_judge`'s `PASS/FAIL` banner immediately so no agent can cite coarse histograms as visual approval.
3. **Add field-truth and ratified-golden checks to `tools/w check` (`tools/w`, `tools/goldens/`).**
   - Run a compact settled `JUDGE=true` field-truth check (`320x180`, `JUDGE_SETTLE=true`) on `SCENE 21` inside `tools/w check`, failing on any hole (`> 0`), any extra (`> 0`), or error above the `SCENE 21` mark.
   - Store a human-approved golden PNG at `tools/goldens/scene21_v0.png`.
   - Diff the rendered `SCENE 21` frame against `tools/goldens/scene21_v0.png` on every `tools/w check` and fail if `PSNR < 42 dB` or any `16x16` tile has `MAE > 12/255`.
   - Allow updating `tools/goldens/` only through an explicit `tools/w golden --ratify SCENE VIEW` command that writes a 3-panel diff image for inspection.
4. **Run dirty Rust crate tests automatically inside `tools/w check` (`tools/w`).**
   - Inspect `git diff --name-only HEAD` (and untracked files) for paths under `toolchain/<crate>/`.
   - Map modified paths to Cargo package names and run `cargo test --release -p <pkg>` in parallel with the Wrela test step.
5. **Add hard ceilings to `tools/gate.json` and enforce soak status (`tools/gate`, `tools/gate-ceilings.json`, `tools/w`).**
   - Create `tools/gate-ceilings.json` beside `tools/gate.json`; `tools/gate --update` must never raise a ceiling.
   - Fail `tools/gate` whenever any metric exceeds its ceiling, even if it matches a degraded baseline.
   - Fail `tools/w check` if `~/.wrela/soak-status.json` reports an unresolved soak failure, or if a soak-configured host has no green soak within `24` hours.

### Done when

`Severity::Warning` and all `W00xx` codes are gone from `toolchain/`, `cargo build --release` builds with `-D warnings`, `tools/w` prints zero `WARN` lines, and `tools/w check` fails on an injected 1-pixel hole, a broken Rust unit test under `toolchain/`, or a `SCENE 21` regression against `tools/goldens/scene21_v0.png`.

---

## 7. Phase 2: `wprof 2` Generative Auto-ISA and `<= 16`-pipeline Immutable Engine

Goal: land the high-leverage compiler and engine core from `tape-runtime-jit.md` (Phases 0, 1, and 2) on top of Phase 1's strict safety net, collapsing `57` monomorphized pipelines down to `<= 16` immutable pipelines (`<= 35 KiB` compressed WGSL) with gated AOV export ready for Phase 3.

### Check first

1. Record baseline numbers on `SCENE 21` and `SCENE 22`: `tools/w perf --serial` real Metal pass times, 9-GPU `wrela-sim` predictions, raw and compressed WGSL byte sizes, pipeline count (`57p`), pass count (`~38`), and peak VRAM (`123.1 MiB`).
2. Add a deterministic serialization test for `wprof 2` in `toolchain/ir/src/pgo.rs`, a `10,000`-sample `verify_opt` soundness test (`max_err <= 1e-5`) for synthesized superops and minimax rewrites, and a `precision_opt.rs` proof test (`PSNR >= 44 dB`, `0` NaNs across HDR `[1e-4, 65000.0]`).

### Work

1. **Ship `wprof 2`, Generative Auto-ISA, and Hardware PGO (`toolchain/ir/src/{pgo,egraph,tape/isa_mine,reg_pressure,verify_opt}.rs`, `toolchain/shader/`, `lib/engine/march/store/tape.wrela`, `tools/w`).**
   - Add profile-override-gated GPU atomic counters (`kind_pixels[256]`, `opcode_pairs[128]`, `skip_taken[64]`) with `0` overhead on normal frames, and extend `tools/w pgo` to capture real `--serial` hardware pass timings into `wprof 2`.
   - Weight candidate multi-op Tape subgraphs by `kind_pixels * dynamic_exec_count * hardware_cost_saved`, synthesize up to `16` verified compound opcodes directly into the emitted WGSL Tape VM `switch`, translation-validate every opcode with `verify_opt`, and prune unreferenced cold opcodes from hot shading loops.
   - Add a fuel-bounded minimax synthesizer in `egraph.rs` for hot bounded shading subgraphs certified against `ValueFacts` domains (`<= 1e-4` error, strictly outside `@strict`/`@deterministic`), plus offline `tools/w pgo --tune` sweeps over candidate workgroup shapes (`8x8`, `16x4`, `32x2`) using real `--serial` hardware timings.
2. **Ship proven `f16x2` narrowing, 64-bit Visibility Buffer, `shade_mega_cs` (with gated `--aov-dir`), and live `vram_alias` (`toolchain/ir/src/{precision_opt,vram_alias}.rs`, `toolchain/host/src/gpu/`, `lib/engine/march/`).**
   - Wire `precision_opt.rs` into WGSL (`f16`/`vec2<f16>`/`vec4<f16>` with automatic `f32` fallback when `shader-f16` is absent) and pack Tape v4 shading registers into `f16x2` pairs while keeping ray origins, `t`, and SDF zero-crossings strictly in `f32`.
   - Replace `GBUF_A/B/C/N`, `fin_gbuf`, and `resolve_cs` with one 64-bit `Rg32Uint` Visibility Buffer target `(packed_t_and_flags, node_and_cell_id)`.
   - Fuse finish, ReSTIR DI/GI, volumetric integration, and reflection compose into warp-binned `shade_mega_cs`, keeping `Substance` strictly in registers during normal frames.
   - Add an override-gated `--aov-dir <dir>` debug path inside `shade_mega_cs` (`0 B` and `0 ms` when disabled) that exports `depth`, `world_normal`, `albedo`, `roughness`, `emissive`, `direct`, and `indirect` buffers for Phase 3's Tier 1 judge.
   - Wire `vram_alias.rs` 2D lifetime coloring into live transient target allocation in `toolchain/host/src/gpu/` so peak transient VRAM drops measurably.
3. **Unify secondary rays into `trace_wavefront_cs` and lock `<= 16` immutable pipelines (`lib/engine/march/`, `toolchain/driver/src/build.rs`, `toolchain/shader/`).**
   - Define one 32-byte `RayPacket` queue sorted by `(spatial_cell_hash, dir_octant)` and execute shadows, ReSTIR visibility, glossy reflections, glass refraction, Weingarten caustics, and acoustic rays through one `trace_wavefront_cs` pipeline, deleting the five separate raymarch pipelines.
   - Merge tiny indirect-setup passes into `frame_prep_cs` and fuse upscale, motion blur, bloom compose, exposure, and tonemap into `post_upscale_cs`.
   - Replace `<M, L, S, D, SW>` GPU shader generics with uniform Tape table handles and `@id(k)` overrides, and deduplicate WGSL Tape interpreter helpers across entry points.
   - Keep each new engine module (`shade_mega.wrela`, `wavefront.wrela`, `post_upscale.wrela`) under `2,500` non-test lines from the start.
   - Cite Visibility Buffer, Wavefront Path Tracing, and Equality Saturation in `docs/citations.md`.

### Done when

`SCENE 21` and `SCENE 22` compile `<= 16` immutable WebGPU pipelines (`<= 15` passes, `<= 150 KiB` raw / `<= 35 KiB` compressed WGSL across `<= 2` modules). `GBUF_A/B/C/N` and the five separate secondary-ray pipelines are deleted. Real M4 Metal `shade_mega_cs` is at least `20%` faster, `wrela-sim` `m4_air <= 1.2 ms` and `rtx4060 <= 1.0 ms`, `vram_alias` cuts live transient VRAM, `--aov-dir` exports clean AOV buffers, `wrela verify-opt --fuzz 2000` passes with `0` mismatches, and `tools/w check` passes against `tools/goldens/scene21_v0.png`.

---

## 8. Phase 3: deterministic two-tier film-quality visual judge

Goal: build a fast, local, `100%` deterministic, binary (`PASS` / `FAIL`) visual judge (`tools/w film-judge`) using Phase 2's `--aov-dir` buffers and local vision encoders—with zero VLM critics and zero API cost.

### Check first

1. Assemble a `12`-image Calibration Suite under git-ignored `.judge-bank/cal/` (with SHA-256 manifest in `tools/judge-cal/manifest.json`):
   - `4` real-world CC0 photographs matching game moods (carved wood/antique book in raking light, sunlit weathered stone ruins, volcanic basalt coast at golden hour, dramatic storm/candlelight).
   - `4` high-craft renders (starting with `SCENE 13` close-ups of the carved oak table and grimoire).
   - `4` known toy renders (current `SCENE 21`, current `SCENE 22`, untextured `SCENE 15`, blurry `SCENE 1`).
2. Record that current `SCENE 21` and `SCENE 22` fail Tier 1 and Tier 2 checks while all `4` CC0 photos pass.

### Work

1. **Add automatic 3-view stress capture (`tools/w`, `toolchain/host/src/`).**
   - Extend `tools/w film-judge [SCENE] [VIEW]` to render three deterministic views via `--aov-dir`: establishing view, `0.5 m` detail close-up crop on the hero subject/contact, and a depth-only silhouette cutout (subject black on white).
2. **Build Tier 1: AOV Physics, Multi-Scale Geometry, and Defect Gate (`tools/film_judge.py`, `tools/w`).**
   - **Multi-octave normal and depth frequency check (kills smooth primitive toys):** compute a 4-band Laplacian pyramid (`64 px`, `16 px`, `4 px`, `1 px`) on `world_normal` and `depth` inside foreground/hero masks. Fail if the middle craft bands (`16 px`, `4 px`) fall below the calibrated floor relative to the macro band (`64 px`).
   - **True depth-band tonal hierarchy (kills white-on-white blowout):** segment foreground (`< 6 m`), midground (`6–25 m`), and background (`> 25 m`) from the real `depth` AOV. Require clear foreground-to-background luminance separation, `clip <= 1.5%` and `black <= 0.5%` on daylight scenes, and a real key-to-fill lighting ratio (`p90 / p20` on lit surfaces).
   - **Physical material and contact-grounding invariants:** fail any non-snow dielectric `albedo > 0.85` or `< 0.02`, fail any non-glass hero material with near-zero local albedo/roughness variance (flat plastic), and fail foreground objects that lack contact AO darkening within `5 cm` of the ground depth plane.
   - **Strict rendering defect detectors:** fail on 2x2 checkerboard shadow stair-stepping, isolated pixel spikes (`> 0.05%` of pixels differing by `> 40/255` from their `3x3` median), or any `JUDGE=true` hole/extra.
3. **Build Tier 2: Local Learned Realism Manifold + Patch Toyness Heatmap (`tools/film_judge.py`, `tools/w`, `docs/citations.md`).**
   - Populate git-ignored `.judge-bank/` with mood-grouped CC0 Real-Photo Anchors (`50` to `100` photographs) and a Toy Anchor Bank (known toy renders from this repo).
   - Run three local pretrained models on M4 MPS or `pop-os` GPU (zero API calls, bit-reproducible):
     - **DINOv2 (`ViT-L/14`) Patch Real-vs-Toy Margin:** score every `14x14` spatial patch embedding against the mood-matched Real-Photo Bank vs. the Toy Bank. Fail unless the global margin sits strictly on the Real-Photo side by a calibrated delta.
     - **Patch Toyness Heatmap output:** whenever a render fails Tier 2, emit a red-tinted overlay PNG and exact pixel bounding boxes of the `3` worst toy regions (paired with any Tier 1 AOV fault in those same boxes) so the authoring agent sees exactly where to work next.
     - **Q-Align or TOPIQ no-reference perceptual realism floor:** enforce a hard binary score floor calibrated against real CC0 photos.
     - **SigLIP image–brief alignment:** verify cosine similarity between the beauty render and the scene's plain physical brief so an agent cannot game realism by rendering an unrelated subject.
   - Cite `DINOv2`, `Q-Align`/`TOPIQ`, `SigLIP`, and CC0 reference photography sources in `docs/citations.md`.
4. **Gate the judge itself with `tools/w film-judge --calibrate`.**
   - Run all `12` Calibration Suite images through Tier 1 and Tier 2.
   - Fail calibration unless `4/4` real CC0 photos `PASS` and `4/4` known toy renders (`SCENE 21`, `SCENE 22`, `SCENE 15`, `SCENE 1`) `FAIL`.
   - Require `tools/w film-judge --calibrate` to pass whenever `tools/film_judge.py` or `.judge-bank/` thresholds change.

### Done when

`tools/w film-judge --calibrate` passes `4/4` real photos and fails `4/4` known toys deterministically in `<= 1.0 s` per frame locally with zero API calls. Running `tools/w film-judge 22 0` fails cleanly and emits a Patch Toyness Heatmap pointing at the uniform glowing capsules, blown-out court, and clay mannequins.

---

## 9. Phase 4: live reachability, craft-vocabulary rules, and dead-code removal

Goal: enforce Wire-or-Delete (Rule 9) and Craft Vocabulary use (Rule 10) mechanically in `tools/layers`, remove unwired IR modules, and streamline `tools/forge`.

### Check first

1. Run a workspace dependency and symbol-reachability audit across `toolchain/`, `lib/`, and `game/`.
2. List every raw `std::field` geometric primitive call (`cuboid`, `sphere`, `box_distance`, `cylinder_distance`, `round_cone`) inside `game/world/`.

### Work

1. **Add Rule 9 (Live Reachability) to `tools/layers` (`tools/layers`, `tools/experimental-allowlist.json`).**
   - Check `toolchain/Cargo.toml`: fail if any workspace member crate is not a binary (`cli`, `host`, `sim`), the test runner (`tests`), or a transitive dependency of at least one binary crate (allow `wrela-tape-jit` on the `<= 2`-entry allowlist until Phase 7 wires it into `engine.wasm`).
   - Check `toolchain/ir/src/**/*.rs`: fail if any module has zero non-test callers outside `lib.rs`, `mod.rs`, and `verify_opt.rs`.
   - Check `std::derive::*` declarations in `lib/std/derive.wrela`: fail if any intrinsic has zero non-test callers in `lib/engine/`, `lib/kit/`, or `game/` (excluding `*_test.wrela`).
   - Cap `tools/experimental-allowlist.json` at `2` entries maximum, each with an owner and expiry date.
2. **Add Rule 10 (Craft Vocabulary in `game/world/`) to `tools/layers` (`tools/layers`).**
   - Reject raw `std::field` primitive calls (`cuboid`, `sphere`, `box_distance`, `cylinder_distance`, `round_cone`) inside `game/world/` hero asset files (allow them only inside `lib/kit/` craft abstractions and explicitly tagged minimal test fixtures like `stage.wrela` and `staves.wrela`).
   - Force every hero structure, prop, character, terrain feature, and spell body in `game/world/` to compose through `lib/kit/` craft abstractions.
3. **Delete unwired compiler IR passes and helpers.**
   - Audit `toolchain/ir/src/derive/{abstract_interp,rev_ad,spacetime,hessian,implicit_ad,control_variate,multiscale}.rs` and `ccd4_spheres` in `lib/engine/matter/contact.wrela`. Wire each module that improves a live `SCENE` metric, and delete every module with no live caller (`vram_alias.rs` is already live from Phase 2).
4. **Streamline `tools/forge` to serve vocabulary building (`tools/forge`).**
   - Remove the unused `.glb`/mesh-sampling and `wrela solve --fit` code paths from `tools/forge`.
   - Keep only the lightweight brief, offline real-world reference photo organization (`.forge/`), provenance record, and `tools/w film-judge` look-check loop used to build and verify new `lib/kit/` craft abstractions and gold exemplars.
5. **Align `theory/` documentation with reality (`docs/plans/compiler-frontier.md`, `theory/README.md`).**
   - Keep `theory/` intact as the design-time Lean 4 proof workshop.
   - Replace claims of "proof-carrying compilation" and "6544 jobs" with the exact count of proven theorems in `theory/Theory/`.

### Done when

`tools/layers` passes with Rules 9 and 10 enabled, unwired IR module count is `0`, `tools/forge` holds only the brief/exemplar/judge loop, `tools/w check` passes, and `cargo test --release --workspace` passes.

---

## 10. Phase 5: craft vocabulary expansion, scene repair, and light-judge recovery

Goal: expand `lib/kit/shapes/` into four new game craft vocabularies (matching `table.wrela`'s craft bar), repair `SCENE 21` and `SCENE 22` until they pass `tools/w film-judge`, and bring all five broken `light/*` gate marks to `<= 10.0%`.

### Check first

1. Render baseline stills, AOVs, and `tools/w film-judge` Patch Toyness Heatmaps for `SCENE 21` and `SCENE 22`.
2. Run `tools/gate --only light` and record exact current errors on the M4.

### Work

1. **Build four new reusable craft vocabularies in `lib/kit/shapes/` with one gold exemplar each.**
   - **Masonry & Ruins (`lib/kit/shapes/masonry.wrela`):** `flagstone_paving` (real joint bevels, recessed mortar, slight tile settle), `fluted_column` (plinth, torus/scotia base moulding via `lathe`, entasis, fluted shaft, capital), `ashlar_wall`, `voussoir_arch`, and stone `wear` (chipped arris, hollow dust/lichen).
   - **Robed Caster Garments (`lib/kit/shapes/garment.wrela`):** draped hooded cloak, layered tunic, wide sleeves, belt, boots, and carved focus staff built with `sweep`, `lathe`, and crease folds so casters read as iconic robed figures in pure SDFs rather than exposed clay mannequins.
   - **Physical Magic & Energy (`lib/kit/shapes/energy.wrela`):** tapered multi-scale dielectric filaments (bright narrow core plus soft ionized corona), sintered fulgurite crust, conchoidal fracture facets, and refractive heat/shock envelopes—replacing uniform glowing capsules everywhere.
   - **Landscape & Coast (`lib/kit/shapes/terrain.wrela`):** upgrade geology, basalt columns, and wind-rippled sand to compose with `Craft` bevelled strata, talus scree contact blends, and cavity wear.
   - Verify each domain's gold exemplar passes `tools/w film-judge` (Tier 1 + Tier 2) on establishing, `0.5 m` close-up, and silhouette views.
2. **Fix `SCENE 21` visual defects (`lib/engine/march/`, `game/scenes/main.wrela`).**
   - Root-cause and eliminate the blocky stair-step shadow beneath the creature and the vertical dark glitch streaks on the limestone wall behind the thin staves.
   - Replace the clay-mannequin caster and overlapping column/rod composition with clean craft-vocabulary instances.
   - Pass `tools/w film-judge 21 0` and ratify `tools/goldens/scene21_v0.png`.
3. **Rebuild `SCENE 22` using the craft vocabulary (`game/world/duel_court.wrela`, `game/scenes/main.wrela`).**
   - Rebuild the ruined courtyard, perimeter columns, sand bank, robed casters, and lightning-to-glass parry using `masonry`, `garment`, and `energy` abstractions from `lib/kit/shapes/`.
   - Re-balance albedo, sky, key-to-fill ratio, and bloom so foreground silhouettes, court flagstones, and sky separate cleanly.
   - Iterate against `tools/w film-judge 22 0` (using the Patch Toyness Heatmap and Tier 1 AOV diagnostics) until `SCENE 22` passes Tier 1 and Tier 2 on establishing, `0.5 m` close-up, and silhouette views, then ratify `tools/goldens/scene22_v0.png`.
4. **Repair the five broken `light/*` gate cases (`lib/engine/march/`, `tools/gate.json`).**
   - Fix `light/flash_alcove` (`79.72%`), `light/offscreen_refl` (`54.29%`), `light/parry_shatter` (`29.81%`), `light/parry_branch` (`23.05%`), and `light/glass_caustic` (`18.60%`) until every case measures `10.0%` or less against the path-traced reference.
   - Update `tools/gate.json` with `--update` and lock `10.0%` ceilings in `tools/gate-ceilings.json`.

### Done when

All four new `lib/kit/shapes/` domain vocabularies have passing gold exemplars, `SCENE 21` and `SCENE 22` pass `tools/w film-judge` (Tier 1 + Tier 2) with ratified goldens, all `light/*` cases in `tools/gate --only light` pass at `<= 10.0%`, and `tools/w check` passes.

---

## 11. Phase 6: file-size ratchets, monolith splits, cost budgets, and devloop hygiene

Goal: prevent extreme god-files without blocking active design, split remaining compiler/stdlib monoliths, lock all `<= 16` immutable pipelines in `tools/cost-budget.json`, and cap devloop RAM, disk, and cold-start latency.

### Check first

1. Generate the non-test line-count table of all `.rs` and `.wrela` files over `2,500` non-test lines (excluding `#[cfg(test)]` blocks and `@test` functions).
2. Measure combined RSS (`wrela daemon` + `wrela-host --serve`) across `10` sequential scene renders, `~/.wrela` disk size, cold M4 wall-clock breakdown, and per-pipeline `kept`/`tex3d`/`peak_live_scalars` for all `<= 16` pipelines.

### Work

1. **Add a binary file-size ratchet to `tools/layers` (`tools/layers`, `tools/size-ratchet.json`).**
   - Count non-test lines only so inline Rust `#[cfg(test)]` blocks and Wrela `@test` functions are never penalized.
   - Stay completely silent for any file at `2,500` non-test lines or less (zero warnings, no function-length cap).
   - Fail any new `.rs` or `.wrela` file over `2,500` non-test lines.
   - Record every existing file over `2,500` non-test lines in `tools/size-ratchet.json`; fail if any recorded file increases in non-test line count.
   - Update `tools/size-ratchet.json` downward in each split commit so limits only move down.
2. **Split the remaining monolith files in focused, behavior-preserving commits.**
   - `lib/std/field.wrela` (`8,743` lines) -> `primitives.wrela`, `combinators.wrela`, `bounds.wrela`, `enclosures.wrela`, `materials.wrela`.
   - `toolchain/ir/src/opt.rs` (`6,308` lines) -> `opt/{mod,const_fold,cse,dce,if_convert,range_simplify,loop_opt}.rs`.
   - `lib/std/gpu.wrela` (`5,794` lines) -> split by resource types, passes, math/atomics, and intrinsics.
   - `toolchain/lower/src/gpu.rs` (`5,697` lines) -> split by entry lowering, bindings/layout, intrinsics, and control flow.
   - `toolchain/ir/src/derive/tape_v3.rs` (`5,305` lines) -> split into `sym_exec.rs`, `opt.rs`, `regalloc.rs`, `subtape.rs`, `emit.rs`.
   - `toolchain/host/src/gpu/mod.rs` (`5,013` lines) -> split into `pool.rs`, `dispatch.rs`, `textures.rs`, `telemetry.rs`.
   - Split any surviving engine file in `lib/engine/march/` (such as `store.wrela` or `store/tape.wrela`) that still exceeds `2,500` non-test lines after Phase 2.
3. **Lock all `<= 16` immutable pipelines in `tools/cost-budget.json`.**
   - Populate the `pipelines` map with exact `+5%` headroom caps for every surviving immutable pipeline, and tighten global defaults.
4. **Enforce devloop RSS (`<= 750 MiB`), disk (`<= 2.0 GiB`), cold M4 latency (`<= 10 s`), and repo cleanup (`toolchain/host/`, `toolchain/cli/`, `tools/w`).**
   - Cap `wrela-host --serve` at `<= 80` pooled pipelines / `<= 450 MiB` RSS and `wrela daemon` at `<= 300 MiB` RSS; auto-run `trim --soft` whenever combined RSS exceeds `750 MiB`.
   - Upgrade `tools/w prune` to evict oldest `~/.wrela` caches by LRU until `<= 2.0 GiB`.
   - Verify cold `SCENE 21` and `SCENE 22` M4 runs finish in `<= 10 s` (now aided by `<= 16` immutable pipelines) and fix any remaining `MTLBinaryArchive` or CPU-survey cold bottleneck.
   - Remove stale `game/{gale,hakuro,moves,opening}/build/` directories and prune stale merged/abandoned branches (with owner confirmation for remote branches).

### Done when

No hot source file exceeds `2,500` non-test lines, `tools/size-ratchet.json` and per-pipeline `tools/cost-budget.json` pass, combined daemon+host RSS stays `<= 750 MiB` across `10` sequential renders, `~/.wrela <= 2.0 GiB`, cold M4 runs finish in `<= 10 s`, and stale build outputs are removed.

---

## 12. Phase 7: `< 500 KiB` streamed client, Startup Device Calibration, Spell Workbench, and `AGENTS.md`

Goal: separate world content into streamed dictionary-Zstd `.wtape` bundles, wire Tier-0 `wrela-tape-jit` + WASM-SIMD128 VM into a `<= 350 KiB` `engine.wasm`, add cheap deterministic Startup Device Calibration, wire the real Spell Workbench UI, consolidate plans, and integrate every new workflow into `AGENTS.md`.

### Check first

1. Measure current `game.wasm`, `web/host.ts`, `web/ui/*`, and total Brotli/Zstd browser boot payload, plus cold first-frame time in headless Chromium (`tools/w web --check`).
2. Review every section of `AGENTS.md` and list every stale command, legacy `WARN` reference, or missing workflow.

### Work

1. **Extract world content into dictionary-Zstd `.wtape` manifests and thin `engine.wasm` (`toolchain/{driver,abi,wasm,tape-jit}/`, `game/`, `lib/std/stage.wrela`).**
   - Compile scenes, Kinds, materials, parametric bodies, sky, media, Reaction Tapes, and modal audio into content-addressed `.wtape` manifests instead of linking them into `game.wasm`.
   - Train a deterministic `16–32 KiB` Zstd dictionary (`tape.zdict`) over corpus Tape v4 bytecode and survey headers at build time, embed a `no_std` Zstd decoder (`<= 14 KiB` WASM) + `tape.zdict` inside `engine.wasm` (`<= 350 KiB` compressed), and compress `.wtape` blobs and spell packets by `2.5x to 4.0x` (`<= 15 us` decode).
   - Pack pre-baked Bernstein surrogates and coarse survey roots at the front of `boot.wtape` (`<= 150 KiB` compressed) so Frame 1 renders immediately while fine bricks stream in over frames `2–10`.
   - Wire the unified 4-wide `v128` WASM-SIMD128 7-Algebra CPU Tape VM and Tier-0 `wrela-tape-jit` (`<= 100 us` p99 live spell compile) into `engine.wasm`, removing `wrela-tape-jit` from `tools/experimental-allowlist.json` (allowlist count becomes `0`).
   - Delete compiled per-scene and per-Kind CPU code paths from the client WASM binary.
2. **Add cheap, deterministic Startup Device Calibration (`web/host.ts`, `toolchain/gpu/src/webgpu.rs`, `lib/engine/march/sight.wrela`).**
   - At boot (`t = 0 ms`), inspect `adapter.limits`, `adapter.features` (`shader-f16`, `subgroups`), `navigator.deviceMemory` (where exposed), and display DPR to select one static VRAM/WASM LRU pool cap:
     - **Low-RAM tier (`<= 65 MiB` VRAM, `<= 16 MiB` WASM):** tighter brick LRU and higher Bernstein coverage, zero visual quality loss (`PSNR >= 42 dB`).
     - **Balanced tier (`<= 95–120 MiB` VRAM, `<= 20 MiB` WASM):** default laptop/handheld pool.
     - **Desktop/Battle tier (`<= 160–180 MiB` VRAM):** opens sparse continuum bricks during active duels and releases them when calm.
   - On a first visit for an unseen GPU adapter signature, run one fixed `<= 50 ms` 1-frame `shade_mega_cs` + `trace_wavefront_cs` micro-probe timed via `queue.onSubmittedWorkDone()` (works on Chrome, Safari, and Firefox without `timestamp-query`) to choose the static `@id(k)` workgroup shape (`8x8` vs `16x4`) and initial drawn `SCALE` factor for the existing temporal upscaler.
   - Cache the calibration record per adapter signature in `localStorage`/OPFS so repeat visits take `0 ms` to calibrate and never drift mid-session.
3. **Ship `< 500 KiB` Cloudflare edge boot, zero-jank accessible UI, and wired Spell Workbench (`web/`, `tools/w`).**
   - Emit `<= 2 KiB` zero-waterfall `index.html` with Cloudflare `_headers` (`103 Early Hints`, `zstd` primary with `br` fallback), minify `web/host.ts` to `<= 15 KiB` compressed, and lazy-load modal panels via dynamic `import()`.
   - Remove active combat `backdrop-filter: blur(...)` for direct WebGPU scanout, update HUD slots strictly on dirty state (`<= 0.05 ms` CPU/frame, `0` per-frame allocs), and enforce WCAG AAA (`>= 7:1` contrast), `hidden`/`inert` modal trapping, `prefers-reduced-motion` strobe/blur clamping, and `forced-colors` support.
   - Wire `web/ui/wheel.js`, `web/ui/overlay.js`, and the keyboard-first **Spell Workbench** (`web/ui/grimoire.js`) directly to `engine.wasm` (`rules::spell_grammar`, `rules::spell_bus`, Tier-0 `tape-jit`), deleting the hardcoded JS `DEFAULT_TONGUE_TREE` and hardcoded `"through" && "sand"` check.
   - Cite Zstandard RFC 8878 and HTTP `103 Early Hints` RFC 8297 in `docs/citations.md`.
4. **Consolidate `docs/plans/` and update `AGENTS.md` to integrate all new workflows.**
   - Move completed and superseded plans (`samples-engine.md`, `m4-visual-and-perf.md`, `aaa-and-fast-loop.md`, `subsecond-devloop.md`, `webgpu-native.md`, `compiler-architecture.md`, `compiler-frontier.md`, `archipelago-slice.md`, `tape-runtime-jit.md`, `bodies-and-movement.md`, `movement-sources.md`) into `docs/plans/archive/`.
   - Create one concise `docs/plans/active.md` pointing next to the two `docs/lore.md` §16 gameplay prototypes (playable 1v1 controller parry and text/2D language deciphering).
   - Update `AGENTS.md` completely:
     - Update the `tools/w` command table with `tools/w check` (including `JUDGE=true`, ratified golden, dirty-crate `cargo test`, `tools/layers` Rules 1–10, binary soak check), `tools/w film-judge [SCENE] [VIEW] [--brief "..."] [-o heatmap.png]`, `tools/w film-judge --calibrate`, `tools/w golden --ratify`, and `tools/w pgo --tune`.
     - Add the **Craft Vocabulary & Gold Exemplar** workflow section (study gold exemplars, compose through `lib/kit/shapes/`, extend `lib/kit/shapes/` before authoring raw primitives, enforced by `tools/layers` Rule 10).
     - Add the **Deterministic Visual Iteration Loop** section (run `tools/w film-judge` on establishing, `0.5 m` close-up, and silhouette views; on `FAIL`, inspect Tier 1 AOV diagnostics and the Tier 2 Patch Toyness Heatmap, fix highlighted regions, and repeat until `PASS`; escalate to owner after `5` failed iterations).
     - Add five permanent binary-gate rules: **Errors or passes only** (zero warnings anywhere), **One concern per commit**, **Wire-or-Delete** (Rule 9), **Size and cost ratchets** (`<= 2,500` non-test lines, `size-ratchet.json`, `cost-budget.json`), and **Honest technical naming**.

### Done when

Total cold-boot browser client is `< 500 KiB` compressed (`engine.wasm <= 350 KiB`, `engine.wgsl <= 35 KiB`, `<= 16` immutable pipelines), boots in `< 400 ms` cold / `< 150 ms` warm, runs Startup Device Calibration cleanly in `<= 50 ms` across Chrome/Safari/Firefox, runs the wired Spell Workbench with `0` hardcoded JS spell rules, `tools/experimental-allowlist.json` is empty (`0` entries), `docs/plans/active.md` is the single active roadmap, `AGENTS.md` integrates every new workflow with zero stale `WARN` references, and `tools/w check` passes.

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
