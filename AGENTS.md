# wrela-next agent instructions

Agents write all of this MMO: the toolchain, the engine and the game. No person writes code or
makes assets. Thus the game is only as good as the tools and the checks that agents have.

## The game

The design is open. The idea today is a spellcraft game about the parry: a spell that answers a
spell at the correct time and changes it. The world is open. The camera is behind the shoulder of
the caster.

Build toward this image. One caster throws lightning. The other throws sand into its path. The
lightning melts the sand into a branch of glass that hangs in the air, glows, and then breaks.

- Do not name or copy other games, films or books in code, documents, commit messages or image
  prompts.
- Make light, materials and motion physically correct first. Then add style.
- Lore and the design it serves go in `docs/lore.md`. Lore changes to fit the game.

## Three layers

| Layer     | Where        | Its job                                                         |
| --------- | ------------ | --------------------------------------------------------------- |
| Game      | `game/`      | What is in the world and what it does                           |
| Engine    | `lib/`       | How to draw, move, light and simulate things                    |
| Toolchain | `toolchain/` | The compiler and all work before the frame: types, costs, cooks |

Dependencies point down. A game file that imports `std::gpu` is an engine bug. The toolchain does
not know the things of this game.

The engine draws each frame from samples of the fields (`docs/plans/samples-engine.md`). It has
one path. Do not add a second method to draw, or a setting that selects one.

## How to work

**Solve each problem one time, in the engine.** The engine is for this MMO only.

- If a scene needs a correction, repair the engine fault that all scenes have.
- Do not add a constant, a special case or a flag for one scene or one caller. A control must
  have a physical meaning in a general system.
- When a new method lands, remove the old method in the same change.
- The obvious code of an author must be correct and fast.

**All content is a field:** a function over a domain, such as a distance, a density or a height.

- The game says what a thing is. The engine selects how to draw it.
- Do not write meshes, textures or vertices. The engine draws from samples of the fields.
- A new type of thing is a new field or a new type of field, not a special asset path.

**Build the check with the system.**

- Change a judgement by eye into a number.
- Give each system the means to examine it: diagnostics, queries, screenshots to compare, and a
  slow reference for the fast path.
- If you made a guess that something works, build the missing check next.
- Put measurements in the commit message: before and after, same machine, same run.

**Work until it is good.**

- Work is done when the picture is correct, the measurement is in its target and the gate
  passes. It is not done before that.
- If a result is not good, find the cause and use a different method. Do not stop. Do not revert
  and leave the problem open.
- A difficult target is still the target. Say how far the work is from it. Then continue.

## Rules

1. **Cite each outside source in `docs/citations.md`:** what it is, its rights, and how and why
   we use it. If a change makes a line there wrong, correct the line in the same change.
2. **Start each GPU run with `tools/gpu`.** Do not run the host by a different method. Only one
   run can use the GPU at a time.
   - Keep each dispatch below approximately 50 ms, or draw the work as a render pass. You cannot
     stop a long dispatch, and two of them made the machine fail.
   - Do the first run of new work at a small size with `--frames 2 --timestamps --serial`. Read
     the times before a larger run.
   - Do not increase `WRELA_GPU_BEHIND`.
   - Do not open a full-screen or borderless window. One hung the Mac.
   - Keep display sync on. Open a window only after the user says yes to that run.
3. **Run one Rust build at a time.** The machine has 16 GB. Each cargo command uses
   `toolchain/target` and waits for other cargo commands.
4. **Use Colab L4 as the primary daily GPU machine (`tools/colab` + `tools/dev` + `tools/cost`).**
   Colab L4 (with automatic `L4 -> T4:high-mem -> T4` fallback) runs daily inner loops, lookdev
   stills/clips, Vulkan validation, and concurrent agent swarms without queueing on the local M4:
   - **Swarm broker (`tools/colab broker`):** Start one shared broker (`tools/colab broker start`
     `--gpu L4,T4:high-mem,T4 --workers 1`) so 10–50 concurrent agents can share one Colab GPU
     over a single SSH tunnel with content-addressed delta blob uploads and zero HTTP 429 collisions.
     Linux `wrela` and `wrela-host` binaries are cached locally in `~/.wrela/colab/bin-cache/<sha>/`.
   - **Sub-second inner loop (`tools/dev` / `tools/colab dev`):** Runs incremental `wrela daemon build`,
     dirty-only shader validation, and 1-frame hot-swap on the warm `wrela-host --serve` server
     (defaulting to the all-features canary `SCENE 21` with persistent store snapshots). Pass
     `--remote` (or use `tools/colab dev`) to route to the Colab L4 broker, `--sim` / `--tally` to
     predict multi-machine FPS, and `--stop` when finished locally.
   - **Machine-independent cost & FPS simulation (`tools/cost`):** Run `tools/cost --diff` for
     zero-GPU bit-exact static cost diffs, `tools/cost --sim <build-dir> [--tally-log <log>]` to
     predict FPS, hardware bottlenecks, and TBDR tile spills across all 9 machine profiles
     (`tools/machines/`), and `tools/cost --calibrate` for multi-GPU leave-one-out calibration.
   - **Session commands:** `tools/colab up`, `tools/colab test`, `tools/colab shot`, `tools/colab judge`,
     `tools/colab run -- <cmd...>`, `tools/colab pull`, `tools/colab swarm-test --clients N`.
   - **Always shut down Colab when done:** Run `tools/colab broker stop` and `tools/colab down`
     (verify with `tools/colab status`) so idle VMs do not burn compute units.
   - **Keep the M4 as the calibration and sign-off machine:** Metal backend changes, macOS window
     checks, `tools/cost --calibrate` ground-truth runs, M4 timing marks (`tools/gate.json`), and
     final pre-merge `tools/gate` sign-off run on the M4.
5. **Pass the tiered checks before calling a change done.**
   - **Tier 0 (build & test, zero GPU, `< 0.5 s`):** `tools/layers`, `wrela test` (including the
     256-ray CPU micro-judge `lib/engine/judge/micro.wrela`), `E0715` NaN/Inf interval checks, and
     `tools/cost --diff` / `--budget`.
   - **Tier 1 (sub-second warm loop, `< 1 s`):** `tools/colab dev` (or `tools/dev` on M4) on
     `SCENE 21` (`CANARY`) + `tools/cost --sim` across all 9 machine profiles.
   - **Tier 2 (`tools/gate` on M4 for engine rendering sign-off):** Holds the layers, tests, hole
     audit, samples judge, light judge, and tour to `tools/gate.json`.
     - You can commit and push work in progress before the gate passes. Do not merge it to `main`.
     - Use `tools/gate --fast` (~60 s) or `--only` / `--quick` while iterating; run default
       `tools/gate` before calling an engine rendering change done (`--full` for marcher/eye
       changes, `--uncached-light` for fresh reference path-tracing).
     - A mark changes only with `--update`, in the commit of the change that moves it. Say why in
       the message. Put the results of the gate in the message of the commit that completes the change.
     - A phase of a plan is done only when the work is in its target.
6. **Commit and push freely to `origin` (`github.com/rywible/wrela-next`). Do not open pull
   requests.** A commit message is one sentence that says what is now true, with no period at
   the end.
