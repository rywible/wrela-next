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
4. **Work on the M4.** It is the one machine of this project. It uses Metal. All measurements
   and all targets are the M4's. We also have a vulkan backend. It will be tuned eventually, but for now you can ignore it so that we can go fast.
   - **Offloading non-perf devloops to Colab (`tools/colab`):** When the M4 GPU is busy or the work
     is not performance tuning (building on top of the engine in `game/` or `lib/kit/`, correctness
     checks, lookdev stills/clips, or SPIR-V/Vulkan validation), run a fast Vulkan devloop on a
     persistent Colab GPU VM instead of queueing on the M4:
     - `tools/colab up [--gpu T4|L4|A100] [--high-mem]` — starts one isolated session per worktree,
       sets up headless NVIDIA Vulkan, syncs the tree, and builds `wrela` + `wrela-host` (pass
       `--high-mem` or `--gpu L4` for more vCPUs and faster remote builds).
     - `tools/colab test [pkg ...]` — syncs local edits and runs `tools/layers` + `wrela test`.
     - `tools/colab shot --scene N --view V --frame F --size WxH -o out.png [--local-build] [--validate]`
       — builds, renders on the Colab GPU, and pulls `out.png` back locally (`--local-build`
       cross-compiles `--target vulkan` on the local CPU for quick edit-to-picture turnaround
       without touching the M4 GPU).
     - `tools/colab judge [--only layers,tests,audit,kinds,still,light,upscale]` and
       `tools/colab run -- <cmd...>` — run correctness checks or arbitrary tools (`tools/lookdev`,
       `cargo test`, etc.) on the warm VM; pull files back with `tools/colab pull <remote> [local]`.
     - Always run `tools/colab down` when done (check `tools/colab status`) so idle VMs do not burn
       compute units. M4 timing marks (`tools/gate.json`) and final `tools/gate` sign-off for
       engine rendering changes still run on the M4.
5. **Pass `tools/gate` before you call a change to how the engine draws done.** It holds these
   to `tools/gate.json`: the layers, the tests, the hole audit of the marcher, the judge of
   samples against the field, and the tour (its span, its late detail and the store's memory).
   - You can commit and push work in progress before the gate passes. Do not merge it to `main`.
   - Use `tools/gate --fast` (~60 s: layers, engine unit tests, cached `lights` reference check,
     settled `samples` judge, and `SCENE 11` 256-creature Retina span) or `--only` / `--quick`
     while you iterate.
   - Run default `tools/gate` (reusing hash-matched cached light references in `~/.wrela/light-ref/`)
     before calling a change done. Add `--full` for a change to the marcher's hole/outline
     correctness or to the passes of the eye, and `--uncached-light` to force fresh reference
     path-tracing.
   - A mark changes only with `--update`, in the commit of the change that moves it. Say why in
     the message.
   - Put the results of the gate in the message of the commit that completes the change.
   - A phase of a plan is done only when the work is in its target.
6. **Commit and push freely to `origin` (`github.com/rywible/wrela-next`). Do not open pull
   requests.** A commit message is one sentence that says what is now true, with no period at
   the end.
