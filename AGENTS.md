# wrela-next agent instructions

Agents write all of this MMO: the toolchain, the engine and the game. No person writes code or makes assets. The game is only as good as the tools and checks that agents have.

## The game

Read the game design in `docs/lore.md`.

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

The engine draws each frame from samples of the fields (`docs/plans/samples-engine.md`). It has one draw path. Do not add a second path or a setting that selects one.

The boundary between `game/` and `lib/` is the Tape ABI (`docs/plans/compiler-frontier.md`). Pipeline count stays `O(1)` in world content and live spells: express new Kinds, bodies, spells, reactions, forces, and audio as certified Tapes executed by `lib/`'s universal Tape VM, and keep fixed engine plumbing (transport, spatial indexing, allocators, IO, and UI) in compiled WGSL and WASM.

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

## Devloop (`tools/w`)

Sessions can run natively on either macOS (Apple Silicon / Metal) or the Linux build server (`pop-os`, linked in T3 Code). Every daily command lives under **`tools/w`** and uses the shared warm compiler daemon (`wrela daemon`) and warm GPU server (`wrela-host --serve`).

| Command | What it does |
| --- | --- |
| `tools/w check` | **The single commit check.** Runs `layers`, incremental build with NaN/bounds/`kept`/cost-budget proofs, dirty shader validation, cached Wrela unit tests, 1 settled GPU canary frame (`SCENE 21`), and 9-GPU `wrela-sim` FPS prediction. |
| `tools/w shot [SCENE] [VIEW] -o out.png` | Renders a settled still PNG via the warm GPU server. |
| `tools/w clip [SCENE] [VIEW] -o out.mp4` | Streams a motion MP4 straight into `ffmpeg` (default 16 frames @ 16 fps, `640x360`). |
| `tools/w diff [SCENE] [VIEW] [-o diff.png]` | Sub-second before/after visual diff against auto-saved `HEAD` ref (or `--ref`): PSNR, MAE, % changed, bbox, and 3-panel amplified heatmap PNG. |
| `tools/w sheet [SCENE] [--views 0,1,2,3 \| --frames 4]` | One-shot labeled multi-view or multi-time contact sheet PNG via the warm GPU server. |
| `tools/w probe [SCENE] [VIEW] [--at X,Y] [--box X,Y,W,H]` | Numeric frame/pixel/crop diagnostics (luma percentiles, black/clipped %, quadrant brightness, edge RMS, 5×5 std). |
| `tools/w perf [SCENE] [VIEW] [--diff] [--serial]` | Prints per-pass GPU timings and 9-GPU `wrela-sim` FPS predictions (`--diff` compares against auto-saved `HEAD` baseline). |
| `tools/w test [pkg ...]` | Runs `layers` and cached CPU Wrela tests with zero GPU use. |
| `tools/w status` / `tools/w trim` / `tools/w prune` / `tools/w stop` | Inspects daemon/GPU/RAM/disk health, trims live daemon/GPU RAM caches on demand, prunes old disk caches (also runs automatically every 30 min & on soak), or stops warm servers. |

There is no `fast` vs `full` split in the agent workflow:

- **Before committing:** Pass `tools/w check` (and `cargo test --release -p <crate>` if you edited Rust under `toolchain/`).
- **Heavy multi-thousand-frame regression sweeps** (`tools/soak` running `tools/gate`) run automatically in the background on `pop-os` when idle. If `tools/w check` prints a `WARN soak ALERT`, fix the regression and add coverage to the canary or CPU tests so `tools/w check` catches it directly.
- **Leave the warm daemons running** between turns (they auto-trim idle RAM caches and idle-exit automatically after 20–25 min on ≤16 GiB laptops or 60 min on larger hosts).

## Rules

1. **Cite each outside source in `docs/citations.md`.** Say what it is, its rights, and how and why we use it. Correct wrong lines in the same change.
2. **Pass `tools/w check` before you call work done.** Do not run long full-gate sweeps interactively from agent sessions unless explicitly asked.
3. **Change a mark in `tools/gate.json` only with `--update` in the commit that moves it.** Say why and put before/after numbers in the commit message.
4. **Commit and push to `origin` (`github.com/rywible/wrela-next`).** Do not open pull requests. Write a one-sentence commit title that states what is now true, with no period at the end.
