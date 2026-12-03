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

## Rules

1. **Cite each outside source in `docs/citations.md`.** Say what it is, its rights, and how and why we use it. Correct wrong lines in the same change.
2. **Run all builds, tests, simulations, renders and gates on Colab with `tools/colab`.** Read `docs/colab.md` before you start. Edit files locally only; do not run local `cargo`, local `wrela`, local `wrela-sim` or local GPU builds. Leave the shared broker running between prompts (it stops automatically after 90 min idle); stop isolated direct sessions (`tools/colab down`) when work ends.
3. **Pass the checks before you call work done.**
   - Run fast tests and layers on the broker first: `tools/colab test` and `tools/colab cost --diff`.
   - Run the warm Colab loop while you iterate: `tools/colab dev` (with `--tally --sim` for 9-GPU performance simulation).
   - Run `tools/colab judge` and `tools/colab run -- ./tools/gate` before you finish an engine rendering change.
   - You can commit and push work in progress before the gate passes. Do not merge it to `main`.
   - Change a mark in `tools/gate.json` only with `--update` in the commit that moves it. Say why and put the gate results in the commit message.
4. **Commit and push to `origin` (`github.com/rywible/wrela-next`).** Do not open pull requests. Write a one-sentence commit title that states what is now true, with no period at the end.
