# wrela-next agent instructions

Agents write all of this MMO: the toolchain, the engine and the game. No person writes code or makes assets. The game is only as good as the tools and checks that agents have.

## The game

Read the game design in `docs/lore.md` and the active roadmap in `docs/plans/active.md`.

- Do not name or copy other games, films or books in code, documents, commit messages or image prompts.
- Make light, materials and motion physically correct first. Then add style.
- Put lore and design changes in `docs/lore.md`. Lore changes to fit the game.

## Three layers

| Layer | Directory | Role |
| --- | --- | --- |
| Game | `game/` | What is in the world and what it does |
| Engine | `lib/` | How to draw, move, light and simulate things |
| Toolchain | `toolchain/` | Compiler and build-time work: types, costs, cooks |

Dependencies point down. A game file that imports `std::gpu` is an engine bug. The toolchain does not know the things of this game.

The engine draws each frame from samples of the fields (`docs/plans/archive/samples-engine.md`). It has one draw path. Do not add a second path or a setting that selects one.

The boundary between `game/` and `lib/` is the Tape ABI (`docs/plans/archive/compiler-frontier.md`). Pipeline count stays `O(1)` in world content and live spells: express new Kinds, bodies, spells, reactions, forces, and audio as certified Tapes executed by `lib/`'s universal Tape VM, and keep fixed engine plumbing (transport, spatial indexing, allocators, IO, and UI) in compiled WGSL and WASM.

## How to work

**Solve each problem one time, in the engine.**

- Repair the engine fault that all scenes share.
- Do not add a constant, special case or flag for one scene or caller. Every control must have a physical meaning in a general system.
- Remove the old method in the same change when a new method lands.
- Make the obvious author code correct and fast.

**All content is a field.**

- The game says what a thing is. The engine selects how to draw it.
- Do not write meshes, textures or vertices. Draw from samples of the fields.
- Add a new type of thing as a field, not a special asset path.

**Build the check with the system.**

- Change a check by eye into a number.
- Give each system diagnostics, queries, image checks and a slow reference.
- If you guess that something works, build the missing check next.
- Put before and after numbers from the same machine and run in the commit message.

**Work until it is good.**

- Work is done when the picture is correct, the numbers are in target and all checks pass.
- If a result fails, find the cause and use another method. Do not stop or revert to leave a fault open.
- A difficult target is still the target. Say how far the work is from it. Then continue.

## Craft Vocabulary & Gold Exemplars

Hero assets under `game/world/` must never be authored as raw inline SDF primitives (`box_distance`, `sphere_distance`, `cylinder_distance`, `capsule_distance`, `torus_distance`, `cone_distance`). `tools/layers` Rule 10 rejects raw primitive calls in `game/world/`.

- Study the gold exemplars (`game/world/table.wrela` and the domain vocabularies in `lib/kit/shapes/{masonry,garment,energy,terrain}.wrela`) before authoring new assets.
- Compose scenes and props through `lib/kit/shapes/` using physical units (`cm`, `mm`), multi-scale bevels, seams, joints, and wear.
- When a new domain lacks an abstraction (for example, rigging, sails, pottery, or foliage), extend `lib/kit/shapes/` with a reusable craft vocabulary and a passing gold exemplar first, then compose the game asset from it.

## Deterministic Visual Iteration Loop

Do not judge visual quality by eye alone. Use `tools/w film-judge` (100% deterministic Tier 1 AOV physics + Tier 2 local DINOv2 14×14 patch margin & SigLIP realism, zero VLM calls):

1. Run `tools/w film-judge [SCENE] [VIEW] [-o heatmap.png]` across the establishing view, a `0.5 m` close-up view, and a silhouette view (add `--brief "..."` to check prompt alignment).
2. On `FAIL`, inspect the Tier 1 AOV diagnostics (octave normal/depth frequency energy, depth-band tonal hierarchy, PBR roughness variance, contact grounding, clipping/banding) and open the Tier 2 Patch Toyness Heatmap (`heatmap.png`) to locate the exact failing `14×14` patches.
3. Fix the highlighted engine transport fault or `lib/kit/shapes/` geometry/material defect and repeat from step 1 until every view returns `PASS`.
4. After `5` failed iterations on the same defect, escalate to the owner with the AOV metrics and heatmap instead of guessing blindly.
5. Once every view passes and a human approves the new visual baseline, ratify the in-repo golden with `tools/w golden --ratify [SCENE] [VIEW]`.

## Devloop (`tools/w`)

Sessions can run natively on either macOS (Apple Silicon / Metal) or the Linux build server (`pop-os`, linked in T3 Code). Every daily command lives under **`tools/w`** and uses the shared warm compiler daemon (`wrela daemon`) and warm GPU server (`wrela-host --serve`).

| Command | What it does |
| --- | --- |
| `tools/w check` | **The single commit check.** Runs `tools/layers` (Rules 1–11), incremental build with NaN/bounds/`kept`/cost-budget proofs (`tools/cost-budget.json`), dirty shader validation, cached Wrela unit tests, automatic dirty-crate `cargo test --release`, settled GPU canary (`SCENE 21`) with `JUDGE=true` field truth (`0` holes, `0` extras) and ratified golden diff (`PSNR >= 42 dB`), dirty `web/` headless Chromium check, binary soak freshness check, and 9-GPU `wrela-sim` FPS prediction. |
| `tools/w film-judge [SCENE] [VIEW] [--brief "..."] [-o heatmap.png]` | Runs the deterministic two-tier film-quality visual judge (Tier 1 AOV physics + Tier 2 local DINOv2 patch margin, Patch Toyness Heatmap, and SigLIP alignment). Emits binary `PASS` or `FAIL`. |
| `tools/w film-judge --calibrate` | Runs the 12-image calibration suite (`tools/judge-cal/`): verifies `4/4` real CC0 photos `PASS` and `4/4` known toy scenes `FAIL`. |
| `tools/w golden --ratify [SCENE] [VIEW]` | Explicitly updates the in-repo ratified golden PNG under `tools/goldens/` after visual approval. |
| `tools/w pgo --tune [SCENE] [VIEW]` | Captures a `wprof 2` hardware profile (`--serial` timings, per-Kind histograms, dynamic opcode heat) and feeds it into `wrela build --pgo` / Auto-ISA synthesis. |
| `tools/w web [--check \| --serve \| --shot \| --diff \| --stop]` | Serves or verifies the `< 500 KiB` streamed COOP/COEP browser client (`engine.wasm` + `boot.wtape`), `<= 50 ms` Startup Device Calibration, zero-`backdrop-filter` accessible UI, and wired Spell Workbench in headless Chromium. |
| `tools/w shot [SCENE] [VIEW] -o out.png` | Renders a settled still PNG via the warm GPU server. |
| `tools/w clip [SCENE] [VIEW] -o out.mp4` | Streams a motion MP4 straight into `ffmpeg` (default 16 frames @ 16 fps, `640x360`). |
| `tools/w diff [SCENE] [VIEW] [-o diff.png]` | Sub-second before/after visual diff against auto-saved `HEAD` ref (or `--ref`): PSNR, MAE, % changed, bbox, and 3-panel amplified heatmap PNG. |
| `tools/w sheet [SCENE] [--views 0,1,2,3 \| --frames 4]` | One-shot labeled multi-view or multi-time contact sheet PNG via the warm GPU server. |
| `tools/w probe [SCENE] [VIEW] [--at X,Y] [--box X,Y,W,H]` | Numeric frame/pixel/crop diagnostics (luma percentiles, black/clipped %, quadrant brightness, edge RMS, 5×5 std). |
| `tools/w perf [SCENE] [VIEW] [--diff] [--serial]` | Prints per-pass GPU timings and 9-GPU `wrela-sim` FPS predictions (`--diff` compares against auto-saved `HEAD` baseline). |
| `tools/w test [pkg ...]` | Runs `tools/layers` and cached CPU Wrela tests with zero GPU use. |
| `tools/w status` / `tools/w trim` / `tools/w prune` / `tools/w stop` | Inspects daemon/GPU/RAM/disk/soak health, trims live daemon/GPU RAM caches (`<= 750 MiB` combined cap), LRU-prunes `~/.wrela` disk caches to `<= 2.0 GiB`, or stops warm servers. |

There is no `fast` vs `full` split in the agent workflow:

- **Before committing:** Pass `tools/w check` (which automatically runs `cargo test --release` for every dirty crate under `toolchain/` and `tools/w web --check` when `web/` is dirty).
- **Heavy multi-thousand-frame regression sweeps** (`tools/soak` running `tools/gate`) run automatically in the background on `pop-os` when idle. If `tools/w check` fails with `FAIL soak`, fix the regression, add coverage to the canary or CPU tests so `tools/w check` catches it directly, and pass `--allow-soak-recovery` only while verifying the fix commit.
- **Leave the warm daemons running** between turns (they auto-trim idle RAM caches and idle-exit automatically after 20–25 min on ≤16 GiB laptops or 60 min on larger hosts).

## Rules

1. **Errors or passes only.** Zero warnings exist anywhere in this repository (`Severity::Warning` is deleted from Wrela, `[workspace.lints.rust] warnings = "deny"`, and `tools/layers` and `tools/w` emit only `PASS` or `FAIL`). If a check matters, make it a hard error; otherwise keep it silent.
2. **One concern per commit.** Never mix unrelated subsystems in one commit. Put exact before and after numbers from the same machine and run in the commit message.
3. **Wire-or-Delete (`tools/layers` Rule 9).** Every workspace crate, `toolchain/ir/src/` module, and engine helper must be live-reachable from `wrela` or `wrela-host`. Delete unused code in the same commit that supersedes it.
4. **Size and cost ratchets (`tools/layers` Rule 11 & `tools/cost-budget.json`).** Keep every new `.rs` and `.wrela` file at `<= 2,500` non-test lines (excluding `#[cfg(test)]` and `@test` blocks; silent below `2,500`, hard error above). Never raise a limit in `tools/size-ratchet.json`, and keep every GPU pipeline within its `+5%` static budget in `tools/cost-budget.json`.
5. **Honest technical naming.** Name algorithms, passes, and tools strictly for what they compute and verify. Never copy or name external games, films, or books.
6. **Cite each outside source in `docs/citations.md`.** Say what it is, its rights, and how and why we use it. Correct wrong lines in the same change.
7. **Pass `tools/w check` before you call work done.** Do not run long full-gate sweeps interactively from agent sessions unless explicitly asked.
8. **Change a mark in `tools/gate.json` only with `--update` in the commit that moves it.** Never exceed hard limits in `tools/gate-ceilings.json`. Say why and put before/after numbers in the commit message.
9. **Commit and push to `origin` (`github.com/rywible/wrela-next`).** Do not open pull requests. Write a one-sentence commit title that states what is now true, with no period at the end.
