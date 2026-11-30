# Plan: the samples engine

Status: proposed on 2026-11-29. The owner has not approved it. This plan replaces the open work
of `docs/plans/one-field-one-marcher.md` (section 16, phases B to D and the work after D). That
file keeps the record of the experiments and of phase A.

This plan uses Simplified Technical English. A sentence gives one instruction or one fact.

## 1. Purpose

The engine draws each frame from samples of the fields. The owner made this decision on
2026-11-29. The experiments and the first builds show that the method is correct and that its
time does not follow the cost of a field.

This plan does two things:

- It builds the remaining parts of the samples engine.
- It removes the old engine (the mesh path) when the samples engine does all of its work.

The promise to an author does not change: "If your kind compiles, the engine draws it correctly.
The compiler counts its cost. If the cost is too high, the compiler tells you the part that
causes it."

This plan does not promise these things:

- **A picture with zero error.** The promise is a stated error against the field. Judges
  measure it.
- **Detail that is fully there in the first frame of a new view.** Late detail is soft for a
  small number of frames. Section 3 gives the limit.

## 2. The condition of the work on 2026-11-29

Branch: `one-marcher`, commit `0c8d5d6`. Machine: the M4. Size: 1280 x 832. Scene: SCENE 13.

### The parts that are built

| Part | Where | Condition |
| --- | --- | --- |
| The store: bricks of samples at five levels, baked when a pixel asks | `engine::march::store` | Built |
| Flat bricks kept as planes, empty bricks kept as empty | `store_take` | Built. The largest is 31 mm. |
| The eye's rays through the boxes of the bricks | `Store::boxed` | Built |
| The sun's rays through the bricks | `Store::sun_begun` | Built |
| Kinds and instances with a turn and a move | `Store::kind`, `Store::place` | Built for things that do not move. The game sets them by hand. |
| The grid of near things | `engine::march::march` | Built for the marcher. The store does not use it. |
| The judge of samples against the field | `Bake::judged` | Built. It is not in the gate. |
| The dense grids below the store | `engine::march::baked` | A prototype. It is in world space. It must go. |

### The measurements

| Subject | No kinds | Four kinds | Target of phase A |
| --- | --- | --- | --- |
| Holes and extras, from 0.7 m | 0, 0 | 0, 0 | 0, 0 |
| Hits more than half a pixel from the surface | 1.14% | 0.94% | 1.3% |
| Facing error, mean | 1.16 degrees | 1.15 (1.58 with a turned frame) | 1.4 |
| Colours more than 8/255 apart | 8.90% | 9.54% | 8.9% |
| Passes of a frame from 0.7 m, no bake | 14.3 ms | 15.7 ms | none |
| Span of the tour at 1,024 bricks each frame | 19.70 ms | 22.15 ms | 15 ms |
| Longest late run (frames) at 1,024 bricks each frame | 110 | 122 | 10 |
| Store that refuses no brick on the tour | 393,216 bricks, 1.67 GiB | the same | none |

The quality targets hold. The span and the late run do not hold.

### The old engine in the same gate

`tools/gate.json` holds the old engine to these numbers on the M4 at 1920 x 1080:

| Scene | Still frame |
| --- | --- |
| 10 | 20.0 ms |
| 11 | 14.0 ms |
| 13 | 12.3 ms |
| 14 | 19.4 ms |
| 16 | 7.9 ms |

| Moving view | Median | Highest |
| --- | --- | --- |
| SCENE 10, the walk | 27.1 ms | 35.6 ms |
| SCENE 10, the run | 30.1 ms | 40.3 ms |
| SCENE 10, the turn | 15.2 ms | 24.5 ms |
| SCENE 13, the tour | 55.8 ms | 97.1 ms |
| SCENE 13, the run | 19.1 ms | 28.1 ms |
| SCENE 13, the turn | 9.1 ms | 16.7 ms |

Read these facts together:

- On a still frame, the samples engine is not faster than the old engine today. It draws
  1,064,960 pixels in 14.3 ms. The old engine draws 2,073,600 pixels in 12.3 ms.
- On the tour of SCENE 13, the samples engine takes 19.7 ms. The old engine takes 55.8 ms on
  the median and 97.1 ms at the most. The two sizes are different, thus the two numbers are
  not one comparison.
- The old engine goes above 33.3 ms on three of its six moving views. The time of the samples
  engine does not follow the cost of a field.

### The parts that are not built

- A kind that the engine finds from the world, with no work by the author.
- Samples that are below each kind in its own frame. Thus an instance cannot move.
- Bodies, things that change fully, media, particles and height fields in the samples engine.
- Indirect light, and lights other than the sun, from samples.
- Substances at the fineness of a pixel.
- The upscale to the full display, judged.
- The checks of the gate for the samples engine, on the two machines.
- The second machine has not run this branch. Its checkout holds the work of a different
  session.

## 3. Targets

All targets are for the M4. The second machine is for correctness only.

### The frame

| Subject | Target |
| --- | --- |
| Frame time | 33.3 ms or less, still and moving |
| Size of the picture | 2560 x 1664 |
| Size that the engine draws | 1280 x 832. Phase 10 sets it from measurements. |

### The budget of one frame at the drawn size

The column "Now" is a measurement. The column "Target" is a limit that this plan sets. It is not
a prediction.

| Part of the frame | Now | Target |
| --- | --- | --- |
| The eye's rays | 6.4 to 7.0 ms | 6.0 ms |
| The sun's rays | 5.2 to 6.3 ms | 4.5 ms |
| Light at the surface (sky light, substances) | 1.7 to 2.4 ms | 2.5 ms |
| Indirect light and other lights | not built | 3.0 ms |
| Things that stay fields, and media | not measured | 3.0 ms |
| What the frame saw, the lists, the grid of near things | 0.5 ms and 0.9 ms | 1.5 ms |
| The bake of new bricks | 3.2 to 4.5 ms | 4.0 ms |
| The upscale | not measured | 2.5 ms |
| Margin | none | 6.3 ms |
| Total | | 33.3 ms |

### The picture

The judge compares the picture from samples with the picture from the field, on each pixel.

| Subject | Now | Target |
| --- | --- | --- |
| Holes and extras | 0, 0 | 0, 0 |
| Hits more than half a pixel from the surface | 0.9% to 1.2% | 1.5% or less |
| Facing error, mean | 1.15 to 1.58 degrees | 1.5 degrees or less. Phase 9 examines turned frames. |
| Colours more than 8/255 apart | 8.9% to 9.5% | 9.5% or less until phase 8. Then 4% or less. |
| Change of a pixel when a level changes | 0.035% of pixels in one frame | 0.05% or less |

### Lateness and memory

| Subject | Now | Target |
| --- | --- | --- |
| Longest run of frames with more than 0.1% of pixels more than one level coarse | 31 to 122 | 10 or less while the eye walks |
| Memory of the store | 1.67 GiB | 2 GiB or less |
| Bricks that the store refuses | 0 | 0 |

## 4. Terms

| Term | Meaning |
| --- | --- |
| Field | A function of a point: a distance and a substance |
| Kind | A field in its own frame. The engine bakes its bricks one time. |
| Instance | A kind that is put in the world by a turn and a move |
| Brick | A cube of samples of one kind at one level: 8 cells on each side |
| Level | The size of a voxel. Each level is two times the size of the level below it. |
| Store | The memory that holds the bricks, and the index that finds them |
| Tree of a kind | A small tree, made at build, that says what each part of the kind's box is |
| Node | One part of the tree of a kind: empty, solid, a plane, or samples |
| Box | The box of a brick. The rasterizer draws it for the eye's rays. |
| Marcher | The pass that sends a ray through a field's code |
| Judge | A check that compares a picture with the field, in numbers |
| Old engine | `engine::mesh` and the parts that serve only it |

## 5. The engine when this plan is complete

### One frame

1. The simulation gives the pose of each thing that moves.
2. The engine makes the grid of near things from the instances.
3. The rasterizer draws the boxes of the bricks and the planes in view. Each pixel marches one
   brick, or meets one plane.
4. The marcher draws the things that stay fields. It compares depth with the result of step 3.
5. One pass sends the rays to the sun and to the other lights through the bricks.
6. One pass calculates the light at each surface: the direct light, the sky light, the indirect
   light and the substance.
7. The media are added.
8. The upscale makes the full picture.
9. The store reads what the frame saw. It bakes the bricks that the frame asked for, inside its
   share of the frame.

### The rules that do not change

- A brick is a pure function of its kind, its level and its place. The engine does not change a
  brick. It makes a new brick.
- A brick that is not there is read from a coarser level. The tree of a kind is always there.
  Thus each read has an answer.
- One queue fills the store. It fills the coarse levels first.
- A point is read from two levels, blended by the size of the pixel there.
- The compiler cuts each field's tree by its work. A part above the work budget is read from
  samples. An operator above the cut stays code.
- A field that is cheap, or that changes fully each frame, stays a field.
- The judges and the reference read the field only.

### The layers

The three layers of `AGENTS.md` do not change. A game file gives the world as fields. A game
file does not name a brick, a kind's box or an instance. The engine finds them.

## 6. Rules for each phase

Obey `AGENTS.md` in each phase. These rules are added:

- Start each phase with its check. If the check is not there, build the check first.
- Put each new number in `tools/gate.json` in the phase that makes it.
- When a new method lands, remove the old method in the same change.
- Complete each phase on the two machines. Do the frame-time measurements on the M4 only.
- Write each measurement in this file at its phase, with the commit, the machine and the size.
- Write each method that was tried and not kept, with its numbers.
- If a phase does not get to its target, find the cause and use a different method. If the
  target is wrong, tell the owner how far the work is from it. The owner decides.
- Do not merge to `main` before the full gate passes on the two machines.

## 7. The phases

The phases are in the order of the work. Section 8 shows what each phase needs.

### Phase 1: the gate holds the samples engine

Goal: each later change is held to numbers.

1. Add a step `samples` to `tools/gate`. It runs the judge on SCENE 13 from 0.7 m.
2. Add the tour of SCENE 13 to that step: its span, its longest late run and the bricks that
   the store refused.
3. Add the count of bricks and the memory of the store.
4. Put the numbers of section 2 in `tools/gate.json` as the first marks.
5. Make the second machine ready. The owner must free its checkout or permit a second one
   (section 10).
6. Do the run on the second machine. Record its judge numbers.

Done when: `tools/gate --only samples` passes on the two machines, and a change that makes a
judge number worse fails it.

### Phase 2: the engine finds the kinds

Goal: an author writes a world, and the engine makes its kinds and instances.

Today the game calls `Store::kind` and `Store::place` with boxes that it calculated by hand.
That is an engine fault.

1. Take the kinds from the type of the world. Each part of a world (`One`, `And`) is one thing.
2. Remove the outer turn and move of each thing. What remains is the kind. The turn and the
   move are the instance.
3. Give each kind an identity from its state (`StateHash`). Two things with the same identity
   are one kind.
4. Calculate a tight box for each kind in its own frame, on the CPU, from the field's own
   bounds. Add a box to `Surface::bound` if the sphere is the only bound that a field gives.
5. Bake each brick from the field of its kind only. Today each brick asks the fields of all
   kinds. Measure the work of one brick before and after.
6. Remove `Store::kind`, `Store::place` and the hand-made boxes from the game.
7. Draw SCENE 13 and SCENE 14 from kinds that the engine found.

Done when: no game file names a kind's box or an instance, SCENE 13 and SCENE 14 pass the
judge, a kind that is in the world two times is baked one time, and the gate passes.

### Phase 3: the tree of each kind, made at build

Goal: each kind has its own coarse data, and the world-space dense grids go.

1. For each kind, make a tree over its box at build, on the CPU. A node is one of these: empty,
   solid, a plane, or samples.
2. Make the decision for each node by proof (`Surface::slope_affine`), not by samples. A node
   that the proof cannot decide is a samples node.
3. Split a node only where it is not one of the first three. A wall in the open is one node.
4. Keep the tree as a small grid for each kind. One read says what a point's node is.
5. Bake the coarsest level of each samples node when the kind loads. The store does not remove
   these bricks.
6. Change each reader to read the tree where it now reads the dense grids: the boxes, the sun's
   rays, what the frame saw, and the marcher's read.
7. Draw a plane node as a plane. A pixel on a plane is one intersection.
8. Remove the dense grids (`Bake`, `Baked::alone`) and the run-time flat test for a node that
   the tree decided. Keep the run-time test for a brick whose field changed (phase 14).
9. Measure the load time of each scene. If it is more than the owner's limit, section 10 has
   the decision about a file on disk.

Done when: no pass reads a dense grid in world space, an instance that turns and moves each
frame passes the judge, the bricks baked on the tour decrease (flat bricks were 19% of them),
and the gate passes.

Not in this phase: a node that holds one primitive of the field. It is in section 9.

### Phase 4: instances through the grid of near things

Goal: the number of instances has no limit, and no read tests each instance.

1. Put the instances in the grid of near things. Use the grid that the marcher has.
2. Change each reader to get the instances near a point from the grid: what the frame saw, the
   sun's rays and the marcher's read.
3. List the boxes for each instance through the grid, for the instances in view only.
4. Remove the list of 16 instances and its loop. Remove the limit of three instances at a
   point if the grid makes it not necessary.
5. Do a test with 1,000 instances of 4 kinds. Measure the passes against the same scene with 4
   instances.

Done when: the passes of SCENE 13 with no kinds and with kinds are less than 0.5 ms apart, the
test with 1,000 instances holds 33.3 ms, and the gate passes.

### Phase 5: the time and the lateness of the still scenes

Goal: the still scenes are inside the budget of section 3, and late detail is short.

Do these steps in the order of the measured cost. Stop when the targets hold.

1. Measure each pass of the tour again after phases 2 to 4. Phase 3 removes the flat tests, and
   phase 2 makes each brick cheaper.
2. Ask for bricks before the eye needs them: one level finer than the pixel asks, where the
   eye moves toward a surface.
3. Set the bricks of each frame from the time that the frame has left, not from a fixed number.
4. Decrease the cost of the boxes. Examine the number of boxes that a pixel marches and does
   not keep.
5. Decrease the cost of the sun's rays. Examine the steps of a ray near its own surface.
6. Remove the bricks that are baked two times (an eye's brick and a brick kept for its
   distances alone in the same box).

Done when, on the M4 at 1280 x 832, on SCENE 13 and SCENE 14:

| Check | Target |
| --- | --- |
| The eye's rays, the sun's rays and the light at the surface | 13 ms or less together |
| The bake, on the tour | 4 ms or less |
| The longest late run, on the tour | 10 frames or less |
| The judge | The targets of section 3 |

### Phase 6: bodies

Goal: a creature is drawn from samples, and it moves.

Start with an experiment. Do not build the full path first.

1. Make each bone of the creature a kind. Make each bone an instance with the pose of its
   frame.
2. Keep a joint as an operator above the cut. It joins the samples of two bones smoothly.
3. Draw a pixel near a joint from the two bones. Measure the cost of that pixel against a pixel
   of one bone.
4. Add a judge of the body: the picture from samples against the picture from the field, with
   the body in five poses.
5. If the numbers hold, build the path for all bodies. If they do not hold, give the owner the
   numbers. Option B of `one-field-one-marcher.md` (section 10) is the other method.
6. Draw the far bodies from coarse levels. Measure SCENE 11 with its 256 bodies.
7. Give each body's shadow from the same bricks.

Done when: SCENE 10 and SCENE 11 hold 33.3 ms with their bodies from samples, the judge of the
body holds the targets of section 3, and the gate passes.

### Phase 7: the things that stay fields

Goal: each thing that is in the old engine is in the samples engine.

1. Make the list of the things that change fully each frame: the bolt, the sand in the air, the
   pulse of the ward, a flame. Each stays a field.
2. Draw them with the marcher after the boxes. Compare depth with the boxes.
3. Let them make and get shadows. A ray to the sun asks the bricks and these fields.
4. Hold the work of each such field to a budget in the compiler. A field above it is a compiler
   error with the part that causes it.
5. Move the media (`mesh::volume`) out of the old engine. Give them the depth of the new frame.
6. Move the particles (`mesh::swarm`) out of the old engine in the same way.
7. Make a height field a kind. Its samples are bricks, as for each other kind. Remove the clipmap
   of `mesh::height` at phase 13.
8. Draw SCENE 16 (the parry) fully in the samples engine: the bolt, the sand, the glass that
   hangs and breaks.

Done when: SCENE 16 holds 33.3 ms, each gate scene is drawn with no pass of the old engine, and
the gate passes.

### Phase 8: substances at the fineness of a pixel

Goal: the colour error goes from 9% to 4% or less.

The cause of the colour error is known. A brick keeps a substance at each second sample.

1. Separate the shape of a brick from its substance. A sample says which part of the kind it is
   of.
2. At a hit, run the substance of that part as code, if its work is inside the budget.
3. Keep sampled substances for a part whose substance is above the budget.
4. Let a flat surface with a pattern be a plane node. Today its pattern makes it a full brick.
5. Measure the judge and the time of the light pass before and after.

Done when: colours more than 8/255 apart are 4% or less on SCENE 13 from 0.7 m, the light at
the surface is inside its budget, and the gate passes.

### Phase 9: thin things, far things and turned frames

Goal: the picture is correct where a voxel is larger than the detail.

1. Add the check of flicker: the change of a far surface from frame to frame against the
   reference.
2. Add the check of work against distance: the work of a pixel on a long view.
3. Keep the cover of a thin thing at a coarse level. A voxel says how much of it the surface
   fills.
4. Keep a crease of two smooth parts as an operator above the cut. The parts are sampled. The
   minimum is code.
5. Examine the facing error of a turned frame (1.58 degrees against 1.15). Use the method of
   step 4 where a kind has the creases that cause it.

Done when: the two new checks are in the gate with marks, a thin thing does not go out of the
picture on the long view, and the facing error of a turned frame is 1.5 degrees or less.

### Phase 10: light from samples

Goal: all light of a frame comes from the samples engine.

1. Move the sky's light (`mesh::light`: `SkyCache`) into the new engine. It reads the bricks.
2. Make indirect light from the coarse levels of the store. They replace the clipmap of
   `mesh::sdf`.
3. Add lights other than the sun: a candle, the bolt. The pass of the sun's rays takes a list
   of lights.
4. Point the sun's judge (`judge::sunlight`) at the new pass. Add a judge of indirect light
   against the reference.

Done when: SCENE 14 with its candle and SCENE 16 with its bolt hold their judges, the light is
inside its budgets, and the gate passes.

### Phase 11: the upscale and the full display

Goal: 2560 x 1664 in 33.3 ms, with a judged error.

1. Judge the upscale that the engine has (`march::upscale`) against a full-size picture of the
   reference, still and moving.
2. If the error is above its target, send more rays to the edges and to the surfaces that the
   last frame did not see.
3. Give the upscale the motion of each instance. A box knows the instance that it draws.
4. Set the drawn size from the measurements.
5. Measure the time from an input to its light on the display. Put it in the gate.
6. Remove `mesh::tsr`.

Done when: each gate scene holds 33.3 ms at 2560 x 1664, still, with a walk and with a turn,
the upscale holds its error, and the input delay holds its limit.

A window on the M4 needs the owner's approval for each run (`AGENTS.md`, rule 2).

### Phase 12: the checks move

Goal: each check of the gate judges the samples engine.

1. Point the hole audit at the samples engine. It compares the picture from samples with the
   field, for each kind and each eye.
2. Change the audit's rule. It holds the stated error of section 3, not zero holes by proof.
3. Point the judges (`judge::judge`, `judge::judging`, `judge::sunlight`) at the samples
   engine.
4. Keep the reference (`engine::reference`). It reads the field only.
5. Replace the steps of the gate that judge only the old engine (`pool`, `kept`) with the steps
   of this plan.
6. Make `tools/gate.json` hold the two machines to the new marks. The second machine has no
   `frames`.
7. Pass `tools/gate --full` on the two machines.

Done when: the full gate passes on the two machines with no step that reads a mesh.

### Phase 13: the old engine goes

Goal: one engine.

Do this phase in one change, after phase 12 is complete.

1. Make the exact list of what goes. Start from the table below. Examine each `use` of
   `engine::mesh` in `lib/` and `game/` (26 in `game/scenes/main.wrela`, 9 in
   `game/world/certificates.wrela`).
2. Move the parts that stay out of `engine::mesh` first: the proofs that the new passes use
   (`mesh::proof`), and each part that phases 7 and 10 moved.
3. Remove the old engine.
4. Remove the `MARCH`, `BAKED` and `STORE` settings that select an engine. The samples engine
   is the only one.
5. Change `AGENTS.md` rule 5, `tools/gate`, `tools/audit`, `tools/bench` and `tools/march` in
   the same change.
6. Correct `docs/citations.md`: remove each source that only the old engine used.
7. Mark the older plans as closed.

| Part of the old engine | Lines | What happens |
| --- | --- | --- |
| `mesh::extract`, `dc`, `emit`, `grid`, `rings`, `census` | 12,080 | Removed |
| `mesh::pool`, `kept`, `outline`, and their tests | 7,097 | Removed |
| `mesh::draw`, `world_draw`, `shade`, `visbuf`, `cull` | 9,019 | Removed |
| `mesh::sunlight`, `sdf`, `tsr`, `height` | 2,208 | Removed. Phases 7, 10 and 11 replace them. |
| `mesh::light` | 1,916 | The sky's light moves (phase 10). The remainder is removed. |
| `mesh::volume`, `mesh::swarm` | 1,133 | Moved (phase 7) |
| `mesh::proof` | 1,648 | The proofs that the new passes use move. The remainder is removed. |
| `judge::pool`, `judge::bits` | 777 | Removed |
| `judge::audit`, `judge`, `judging`, `sunlight`, `samples` | 3,578 | Stay. Phase 12 points them at samples. |
| `engine::reference` | 1,569 | Stays |
| `matter::certify`, `game/world/certificates.wrela` | not counted | The certificates that prove a mesh only are removed |

The line counts are from `wc -l` on 2026-11-29. The table is a start. Step 1 makes it exact.

Done when: `lib/engine/mesh` is not there, no pass of a frame reads a mesh, and
`tools/gate --full` passes on the two machines.

### Phase 14: after the old engine

These are not necessary to remove the old engine. Do them in the order that the owner sets.

- **Edits.** A thing breaks, burns or is cut. The edit is an operator at once. The bricks in
  its box are baked again from the changed field. The tree of the kind is wrong in that box,
  and the run-time test takes its place there.
- **A file on disk.** The tree and the coarse levels of each kind, made at build and read at
  load.
- **The open world.** Kinds that load and go as the eye moves through the world.

## 8. What each phase needs

| Phase | Needs |
| --- | --- |
| 1. The gate | Nothing |
| 2. The engine finds the kinds | 1 |
| 3. The tree of each kind | 2 |
| 4. The grid of near things | 2 |
| 5. Time and lateness, still scenes | 3, 4 |
| 6. Bodies | 3, 4 |
| 7. Things that stay fields | 3 |
| 8. Substances | 3 |
| 9. Thin, far and turned | 3 |
| 10. Light | 3, 7 |
| 11. The upscale | 5, 6, 7, 10 |
| 12. The checks move | 5 to 11 |
| 13. The old engine goes | 12 |

Phases 5 to 9 do not need each other. Different agents can do them at the same time, each on
its own branch. Only one run can use the GPU of a machine at a time.

## 9. Methods that are held back

Do not build these before a measurement asks for them.

- **A node that holds one primitive.** A node where one cylinder or one sphere is the only
  thing near is exact at each size. It makes the frame read a field's code again. The decision
  of 2026-11-29 is that the frame reads samples.
- **A brick for each box of air that a ray crosses.** Measured: four times the bricks that the
  eye asks for. Not kept.
- **A ray that tells the field how near the surface is.** Measured: 15% less time, and the
  judge did not hold. Not kept.
- **Boxes listed by what the last frame showed.** Measured: holes that did not close. Not
  kept.
- **A network that makes pixels.** The upscale mixes pixels that the engine drew.

## 10. Decisions for the owner

| Decision | The recommendation |
| --- | --- |
| Approve this plan and its order | Approve |
| The size that the gate measures before phase 11 | 1280 x 832 for the samples engine. The old engine keeps 1920 x 1080 until phase 13. |
| The second machine: its checkout holds a different session's work | Free it, or permit a second checkout for this branch |
| The limit of the store's memory | 2 GiB on the M4 |
| The load time that makes a file on disk necessary (phase 3) | 2 seconds for a scene |
| The marks of section 3 as the condition to remove the old engine | Approve. The colour mark changes at phase 8. |
| Bodies: the method if rigid bones do not hold the numbers | Decide after the experiment of phase 6 |
| The order of phase 14 | Edits first, because the game is about a spell that changes matter |

## 11. Risks

| Risk | What the plan does |
| --- | --- |
| The time of a still frame stays above the old engine's | Phase 5 has a budget for each pass. The gate holds each pass, not only the total. |
| Late detail stays longer than 10 frames | Phase 3 removes 19% of the bakes. Phase 2 makes a brick cheaper. Phase 5 asks for bricks before the eye needs them. |
| A joint of a body costs too much or looks wrong | Phase 6 starts with an experiment and a judge. The owner decides before the full build. |
| The proof cannot decide many nodes | An undecided node is a samples node. The picture stays correct. Only the saving decreases. |
| A turned frame loses detail at creases | Phase 9 keeps a crease as an operator. Its check is the facing error of a turned frame. |
| A thing of the old engine has no place in the new engine | Phase 7 draws each gate scene with no pass of the old engine before phase 13 starts. |
| The two engines stay together for a long time | Phase 13 is one change. No new work goes into `engine::mesh` after this plan is approved. |
| A method works on one machine only | Each phase is complete only after the run on the second machine |
| The store is larger than its limit on a large world | Phase 14 loads kinds as the eye moves. Until then, the gate holds the store's memory on each gate scene. |
| The removal breaks a check that no one saw | Phase 12 passes the full gate on the two machines before phase 13 removes a line. |

## 12. Work that is not in this plan

- The simulation of sand, heat and glass (`matter::thermal`, `matter::contact`). It stays.
- The solver of movement (`docs/plans/bodies-and-movement.md`). Only the method to draw a body
  changes.
- The server, the network and the rules of the game.
- The lore.

## 13. How to keep this plan

- Change this file in the same commit as the work that makes a line wrong.
- Put each measurement at its phase, with the commit, the machine and the size.
- When a phase is complete, write what was tried and not kept, with the numbers.
- Keep the language of this file as it is: short sentences, one fact or one instruction in
  each, the same word for the same thing.
