# Plan: one field, one marcher

Status: approved by the owner. Revision 5 (2026-11-29, the owner's decision after phase 0 and
three experiments): the frame reads samples of a field, not the field. Section 16 has the
decision, the measurements and the phases that replace phases 1 to 7 of section 12. Where a
line above section 16 and section 16 differ, section 16 holds. This plan replaces the open work
of `docs/plans/build-time-engine-4d.md`.

The open work of this plan (phases B to D of section 16, and the work after D) is now in
`docs/plans/samples-engine.md`, proposed on 2026-11-29. This file keeps the record of the
experiments and of phase A.

## 1. Purpose

The engine draws each kind by one method:

- **One abstraction for content.** A field, with a contract that the compiler checks.
- **One method to draw.** A marcher that sends each ray through the field itself.
- **One memory of the surface: samples of the field.** (Revision 5. Before it: no memory of the
  surface between frames.) The engine keeps no mesh. It keeps samples of a field's distances
  and substances, which the marcher reads in place of the field's code. A field that is cheap
  or that changes fully stays a field (section 16).
- **One frame target.** 30 frames each second on the M4 at its full display, with an upscale
  that is the engine's own.

The promise to an author is: "If your kind compiles, the engine draws it correctly. The compiler
counts its cost. If the cost is too high, the compiler tells you the part that causes it."

This plan does not promise these things:

- **A fixed frame time for all fields.** The frame time depends on the cost of the fields in the
  picture. A work budget in the compiler and a change of the drawn size hold it (section 7).
- **A field with no finite bound on its steepness.** It is a compiler error.
- **Correct detail that is smaller than a pixel, in the first build.** Section 8 gives the
  faults, their checks and the repair.

## 2. Targets

| Subject | Target |
| --- | --- |
| Frame time on the M4 | 33.3 ms or less |
| Size of the picture | 2560 x 1664 (the display of the M4) |
| Size that the marcher draws | 1280 x 832 at the start. Phase 6 sets it from measurements. |
| Pixels that the marcher draws | 1,064,960 |
| Time for each drawn pixel | 31.3 ns |

- The M4 has a GPU of 8 cores.
- The second machine (an AMD "Lucienne", Vulkan) is for correctness only. It has no frame-time
  target.
- The upscale must hold a measured error against the reference (section 9).
- The time from an input to its light on the display must hold a measured limit (section 9).
  The parry is a game of time, thus this limit is as important as the frame time.

## 3. Terms

Each term has one meaning in this plan.

| Term | Meaning |
| --- | --- |
| Kind | One type of thing in the world (one `Field<Substance>` type) |
| Field | A function from a point to a signed distance and to channels (`std::field`) |
| Field of the world | The union of all kinds |
| Kit | A library of fields for one family of things, for example a lathe or a carving (`lib/kit`) |
| Contract | The structure and the facts that a kind must give before it compiles (section 5) |
| Fact | One number or one bound about a field, which the compiler derives or a kit states |
| Part | One leaf of the tree of a field, with its own box |
| Layer | Detail that a kit adds to a base shape, with a stated depth and a stated fineness |
| Generator | The shape of 1 or 2 dimensions that makes a field of 3 dimensions: the profile of a lathe, the height of a carving |
| Generator table | Samples of a generator that the compiler makes at build, with smoothed copies |
| Footprint | The width of one pixel at a point of a ray |
| Marcher | The engine part that moves a ray in proven steps until it hits a surface |
| Coarse round | A round of the marcher at a smaller size with a wider footprint. It gives each pixel a start that is proven safe. |
| Work budget | The largest count of work that one step of a kind can have |
| Level of detail | A field that becomes simpler when the footprint becomes larger |
| Upscale | The pass that makes the full picture from the smaller picture and from earlier frames |
| Span | The time on the GPU clock from the start of the first pass of a frame to the end of its last pass |
| Judge | A check that compares the picture with the answer of the reference |

## 4. Architecture

### The layers

```
 GAME        game/              A kind says what a thing is.
   |                            It uses kits. It does not know the engine.
   v
 KITS        lib/kit, ...       Lathe, carving, board, terrain, body.
   |                            Each is a field with a known structure:
   |                            generator, layers, symmetry, parts.
   v
 FIELD       lib/std/field      The one abstraction: distance, channels,
   |                            and the contract.
   v
 TOOLCHAIN   toolchain/         Derives the facts. Counts the work.
   |                            Refuses a kind that fails the contract.
   |                            Makes the kernels and the generator tables.
   v
 ENGINE      lib/engine         Draws all kinds by one method (below).
```

The dependencies point down. The toolchain knows fields and functions. It does not know the
passes of the engine or the kinds of the game.

### The engine in one frame

```
   from the build: the kernel of the marcher, the facts
   from the simulation: the state of each kind in this frame
                          |
                          v
   MARCHER      one kernel over the picture. For each ray it asks
                the field of the world (the union of all kinds):
                - the ray of the eye
                - the ray to the sun
                - a ray through glass or sand
                - the channels at a hit
                          |
                          v
   LIGHT  -->  UPSCALE  -->  DISPLAY
             1280 x 832     2560 x 1664

   The engine has no boxes, no tree and no list of its own.

   The engine keeps between frames:
   - the last picture and its depth (for the upscale and for the start of a ray)
   - one coarse volume of distances for indirect light (not in the path of the eye)

   JUDGES and REFERENCE: read the field only, at full size, with many rays.
```

The steps of a frame:

1. The simulation gives the state of each kind (its place, its pose, its parameters).
2. The marcher moves the ray of each pixel through the field of the world.
3. The marcher moves the other rays (sun, glass, sand) and reads the channels at each hit.
4. The light passes make the colour of each drawn pixel.
5. The upscale makes the full picture.

### The parts, and the code that each starts from

| Part | Its job | It starts from |
| --- | --- | --- |
| Contract | Makes each kind give its structure and its facts | `std::field` (`Surface`, `Field`), `toolchain/ir/src/derive` |
| Work count | Gives the work of one step of a kind | `--tally`, `toolchain/ir/src/work.rs`, `tools/cost` |
| Skip of far parts | A union asks a part only if the part can be near the point | `Surface::distance_within`, `Bound::below` |
| Marcher | Finds the hit of a ray | `proof::solve_cell_ray_lipschitz_grad`, `shade::exact_box_hit_fs` |
| Indirect light | Light that comes from other surfaces | The clipmap of distances in `mesh::sdf`, `mesh::light` |
| Upscale | Makes the full picture | `mesh::tsr` |
| Judges | Compare the picture with the field | `judge::audit`, `engine::reference` |

### What the engine removes

When the marcher draws all pixels, remove these in the same change (`AGENTS.md`: "When a new
method lands, remove the old method in the same change"):

- Dual contouring, its seams and its 2:1 balance (`mesh::dc`, `mesh::emit`, `mesh::extract`).
- The pool of mesh bricks and its judge (`mesh::pool`, `judge::pool`).
- The kept samples and their judge (`mesh::kept`).
- The outline and its watch (`mesh::outline`).
- The visibility buffer of triangles (`mesh::visbuf`).
- The posed and skinned vertex buffers.
- The certificates that prove a mesh only (`matter::certify`). The bounds that the marcher uses
  stay.

Phase 2 makes the exact list. The hole audit stays: it then judges the marcher.

## 5. The contract of a field

The contract has two halves. The author gives structure. The compiler derives facts from the
structure and refuses a kind that does not have them.

### What an author or a kit gives

The table is in the order of its value. An author who uses a kit gives nothing: the kit gives
the structure.

| # | Structure | What the compiler does with it |
| --- | --- | --- |
| 1 | The field is a tree of kit parts, not a closed function of a point | Derives the box, the range and the steepness of each part. A closed function has none of these. |
| 2 | The generator: a profile for a lathe, a height for a carving, an outline for a board | Solves a problem of 1 or 2 dimensions in place of 3. Can make a generator table. |
| 3 | The layers: a base shape, then each layer with its depth and its fineness | Marches the cheap base until the ray is near. Removes a layer that is finer than the footprint. Keeps the steepness bound small. |
| 4 | The symmetry: a mirror, a turn of 1/n, a row, a ring | Asks one sector of the field. Wear and damage must be a layer of their own, or they break the symmetry. |
| 5 | The box of each part and the reach of each blend | Skips a part that is far from the point of a step |
| 6 | The parameters that change, their ranges and their largest rates | Proves how far a surface can move in one frame. Thus a ray can start from the depth of the last frame. |
| 7 | The smallest feature and the smallest thickness | Knows where a ray must be careful and where the filter starts |
| 8 | The channels apart from the shape: constant for a part, or with their own fineness | Reads a constant, or filters the channels by the footprint |

### What the compiler makes sure of

| Fact | The engine uses it for | If the fact is absent |
| --- | --- | --- |
| A finite bound on the steepness (`lipschitz`) | The length of a safe step | Compiler error |
| A box that contains the surface (`bound`) | The skip of far parts | Compiler error |
| A range of the distance over a box (`interval`) | The checks of the bounds, the report | Compiler error if the range is not finite. A report if it is wide. |
| The work of one step, counted, for the full field and with the far parts skipped | The work budget | Compiler error above the budget. The error names the part and its work. |
| The smallest feature, in metres | The care of a ray, the filter | Compiler error |
| The motion class: still, rigid, or parameters in a box | The start of a ray from the last frame | The compiler uses "no start from the last frame" and reports the cost |

Rules for the contract:

- A report shows each fact of each kind, with the part that sets it. An author reads the report
  to find the expensive part.
- A budget is a count of work, not a time. Thus each machine makes the same build.
- A kit states a fact where the derivation is weak. A test holds each statement to the field.
- The toolchain adds only general checks. It does not know a lathe or a table.

## 6. The marcher

### The pure marcher

The marcher is one kernel for all kinds and all rays. For each pixel it does this:

1. It makes the ray of the pixel from the eye.
2. It asks the field of the world for the distance at the point of the ray.
3. It moves the point along the ray by the distance divided by the steepness bound.
4. It stops when the distance is smaller than half of the footprint (a hit), or when the ray is
   past the far limit (a miss).

The engine draws no boxes, builds no tree and keeps no list for a tile. All that the marcher
knows about the world comes from the field, through the contract.

### The order of the work

Each step below keeps the marcher pure. A step changes the kernel or the field. It adds no
structure to the engine. Build the steps in this order. After each step, record the span, the
histogram of steps for each ray and the work rate.

| # | Step | Where it is | Its number |
| --- | --- | --- | --- |
| 0 | The plain marcher above | One kernel | The line for all other steps |
| 1 | The kernel is not strict. Its enclosures are made wider by the error bounds of the target. | A property of the kernel | Work rate |
| 2 | The field skips far parts. A union asks a part only if the bound of the part is nearer than the distance that the union has. The field of the world is a tree of unions, thus one test can skip many parts. | In the field (`Surface::distance_within`) | Work for each step |
| 3 | Longer steps. A step is longer than the safe length, and the marcher keeps it only where the empty spheres of the two points overlap. | In the kernel (`proof::solve_cell_ray_lipschitz` has it) | Steps for each ray |
| 4 | A coarse round first. The same kernel runs at 1/8 of the size, with one ray for each tile. That ray stops when the empty sphere at its point does not cover the tile. Each pixel starts there. | The kernel, run two times | Steps for each ray |
| 5 | Rounds of fixed steps. A ray that is not done goes to a list, and the next round continues only the list. Subgroup operations make the list (`Features::subgroups`). | The kernel and one list of rays | Work rate against the peak of the GPU |
| 6 | A ray starts at the depth of the last frame less the proven motion (structure 6 of section 5) | The kernel | Steps for each ray, moving eye against still eye |

Rules for the marcher:

- A ray that has no more steps is a hit, not a miss. An extra surface is a smaller fault than a
  hole.
- The ray to the sun, a ray through glass and a ray through sand use the same kernel.
  Refraction and volumes are not special passes.
- The simulation stays strict. Step 1 changes only kernels that make the picture.
- All kernels use `f32`. Do not use half floats.
- The first round is a render pass of one triangle that covers the picture. The other rounds
  have a fixed count of steps. Thus each submission has a bound that is a count (`AGENTS.md`,
  rule 2).
- Where the host can join the marcher and the light passes into one render pass, it does. On
  the M4 the hit of a pixel then stays in the memory of the tile.
- Each published method that lands gets a line in `docs/citations.md`.

### Indirect light

Indirect light changes slowly in space, and a small error in it is not a hole. The engine keeps
its coarse volume of distances (`mesh::sdf`) and fills it from the fields, not from a mesh. This
volume is the only data about the world that stays between frames. The ray of the eye and the
ray to the sun do not read it.

### Methods that are held back

These methods make the marcher faster, and each adds structure to the engine. They are not in
this plan. If the order above stops short of the target, the owner decides if one comes in.
Then they come in one at a time, in this order, each with its count before and after.

| # | Method | What it adds to the engine |
| --- | --- | --- |
| 1 | Draw the box of each part with the rasterizer, from near to far. The depth test selects the nearest hit and skips a hidden box. | A list of boxes each frame, a kernel for each box, and the size of a box to tune |
| 2 | A tree of boxes for each kind, made at build, with facts on each box (its parts, its steepness, its flat enclosure) | A tree for each kind, and a level to select each frame |
| 3 | A box whose flat enclosure is thinner than half of a pixel: the hit is the plane, with no march | A second way to find a hit |
| 4 | A stencil test as the list of step 5 | A new feature of `std::gpu` |
| 5 | A store of distance samples that the marcher reads in place of the field | A store, blocks that are late, and blocks that are wrong after a thing moves |

### Do not build these

| Method | Cause |
| --- | --- |
| Ray tracing in hardware | The M4 has it. The second machine does not, thus it cannot check it. `std::gpu` does not have it. |
| Tile shaders of the M4 | No equal on Vulkan |
| Half floats | No gain that is worth a second number type |
| The upscale of a platform, and the neural processor of a platform | No code of a platform is in the path of the picture. Agents cannot examine it, and the two machines do not have the same one. |

## 7. How the frame time holds

The frame time depends on the fields in the picture. Three controls hold it:

1. **The work budget.** The compiler refuses a kind whose step costs too much (section 5). The
   budget comes from the target: the time for a pixel, divided by the steps that a ray takes.
   Phase 0 measures the steps.
2. **The drawn size.** If a frame is too long, the marcher draws fewer pixels in the next frame,
   and the upscale makes the full picture. The picture becomes softer. It does not become late
   or wrong. Phase 6 sets the smallest size that is permitted.
3. **The report.** The gate records the work of each kind in each gate scene. A change that
   makes a kind more expensive shows there before it shows in a frame.

## 8. Level of detail

### The first build has none

The first build asks the full field at each distance. The picture is correct: each ray hits the
true surface. Two faults increase with distance:

| Fault | Cause |
| --- | --- |
| A far pixel costs more than a near pixel | A wide footprint contains the full thing, thus the field cannot skip its parts |
| Far detail flickers | A ray samples one point of detail that is smaller than its pixel. The upscale needs a stable history, thus flicker becomes noise or ghosts. |

`SCENE 13`, `14` and `10` are metres across. The faults are small there. `SCENE 11` is 100 m
across and is the first scene for the two checks.

The marcher gives one part of the repair without cost: a ray stops at its footprint (section
6). Thus a far thin thing becomes slightly thick. It does not go off and on between frames.

### The two checks

Build these checks with the marcher, before level of detail:

1. **Work for each pixel against distance**, on a scene with a long view.
2. **Flicker**: how much a far surface changes from frame to frame with a moving eye, against
   the reference.

When a check is out of its target, add level of detail to the kit that causes it.

### How a field becomes simpler

A field with no level of detail uses the default of `Surface::filtered`, which is the plain
distance. Thus level of detail is an addition to a kit. It is not a change to the engine.

| Method | Use it for | A table is necessary |
| --- | --- | --- |
| A layer goes out | Detail that is a layer (structure 3). The compiler fades the layer when the footprint is larger than its fineness, then does not compute it. | No |
| A part goes out | A part that is smaller than the footprint. Its box takes its place. | No |
| The base shape becomes smooth | A shape that is not a sum of layers, for example the profile of a lathe with its beads | No, if the kit can smooth the shape by a formula. Yes, if it cannot. |

### Generator tables

A generator table is an option for the third method and for an expensive generator.

| Subject | A generator table |
| --- | --- |
| What it holds | Samples in 1 or 2 dimensions of one generator |
| When it is made | At build, one time |
| It depends on the eye | No |
| It can be late | No |
| Its size | Kilobytes to some megabytes |
| When the thing moves | No change |
| Who sees it | The kit and the compiler only |

Rules for generator tables:

- The compiler makes a table from the field of the generator. An author does not write one.
- The build proves the error of each table against its generator.
- A table is a texture with smoothed copies, thus one filtered read gives the value at a
  footprint.
- A kit gets a table only where a count shows that its generator is too expensive or that a
  formula cannot smooth it.

## 9. The upscale and the delay

- The marcher draws a smaller picture with a different offset in the pixel each frame.
- The upscale (`mesh::tsr`) makes the full picture from that picture and from earlier frames.
- A judge compares the upscaled picture with a full-size picture of the reference
  (`engine::reference`). The gate holds the error, still and with a moving eye.

**The upscale is the engine's own.** The engine does not use the upscale of a platform or the
neural processor of a platform. This is true for the game, for a measurement and for a
comparison. The reference is the only thing that the upscale is compared with.

Improve the upscale in this order. Stop when the judge holds its target.

1. **The upscale that the engine has**, judged.
2. **More rays where the upscale is not sure.** The marcher can ask the field at each point.
   Thus it sends more rays only to edges and to surfaces that the last frame did not see. It
   takes the cover of an edge from the distance at the hit. This is exact. It is not
   learned.
3. **A small network that the engine trains.** The network gives the weights that mix the
   history with the new frame. It does not make pixels. The reference makes its examples from
   the content of the game, thus the rights are clean. It runs as kernels of the engine on the
   GPU, at the drawn size. Its cost must be a measured part of the span.

For the delay:

- The simulation takes inputs at its own rate, not at the rate of the picture.
- A tool measures the time from an input to the change on the display. The gate holds it.

## 10. Motion

A field that moves costs the same as a field that is still, because the engine keeps nothing of
its surface. The motion class changes only one thing: if a ray can start from the depth of the
last frame.

| Motion class | Example | What the marcher does |
| --- | --- | --- |
| Still | A table, a wall | Starts each ray from the last depth where the eye's motion permits |
| Rigid | A thrown stone, a piece of glass | Moves the ray into the frame of the kind |
| Parameters in a box | The ward and its pulse | Starts from the last depth less the proven motion |
| Changes fully | Lightning, sand in the air | Starts from the coarse round only |

A body with joints has two options:

- **A. Rigid parts.** Each bone is a part in its own frame. A joint is a blend of two parts with
  a stated reach. The body is then a field of the same type as all other fields, and the
  engine has no special path for it.
- **B. Inverse map.** The ray moves from the world to the rest pose through the inverse of the
  pose. The compiler must derive a steepness bound for the map.

The plan uses option A, because a rigid frame keeps the steepness bound exact. Phase 4 measures
the two options on the creature first. If the numbers are against option A, the owner decides.

## 11. The checks and the gate

Each check is a number in `tools/gate.json`.

| Check | It holds |
| --- | --- |
| Hole audit | The marcher finds each surface that the field has (0 holes) |
| Contract report | Each kind of the game compiles, and each fact has its source |
| Work of each kind | The work of one step of each kind, full and with the far parts skipped, in each gate scene |
| Steps for each ray | The histogram of steps, still and with a moving eye |
| Work rate | The work each second of the marcher against the peak of the GPU |
| Work against distance | The work for each pixel against its distance, on a long view |
| Flicker | The change of a far surface from frame to frame against the reference |
| Upscale judge | The error of the upscaled picture against the reference |
| Drawn size | The smallest size that the marcher used in a run |
| Input delay | The time from an input to its light |
| Span | 33.3 ms or less on the M4 at 2560 x 1664, still, with a walk and with a turn |

The judges and the reference read the field only.

## 12. Phases

Follow `AGENTS.md` in each phase. Do the first run of new GPU work at a small size with
`tools/gpu DIR --size 320x180 --frames 2 --timestamps --serial`. Put the measurements in the
commit message. Do the work on the branch `one-marcher`. Do not merge to `main` before the gate
passes.

### Phase 0: how far the pure marcher gets

Purpose: make the pure marcher good beside the engine that is there, on the fields that are
there, and record how far it is from the target. Do not remove code in this phase.

1. Measure the engine at 1280 x 832 on `SCENE 10`, `11`, `13`, `14`, `16` and their `VIEW 3`,
   `4`, `5`. Measure its upscale to 2560 x 1664 against the reference. Measure the time from an
   input to its light. These are the lines.
2. Make the plain marcher (section 6, step 0) as a second way to draw a scene: the ray of the
   eye and the ray to the sun, with no mesh and no kept samples. Do its first run at 320 x 180
   (`AGENTS.md`, rule 2).
3. Run it at 1280 x 832 on `SCENE 13 VIEW 3`, `SCENE 14`, `SCENE 10` and `SCENE 11`. Record the
   table of passes, the steps for each ray (a histogram), the work for each step, the work rate
   and the work for each pixel against distance. Record the subgroup sizes of the two machines.
4. Build steps 1 to 6 of section 6, one at a time, in their order. After each step, do the runs
   and the records of step 3 again. Check each step with the hole audit.
5. Calculate the bound: the counted work of the last build at the best work rate that a pass of
   the engine has. This is the frame of the best possible marcher on these fields.
6. Judge the upscale of the marcher's picture from 1280 x 832 to 2560 x 1664 against the
   reference.

The span of step 3 will be large. It is the line for the steps, not the result.

Phase 0 ended on the owner's decision of revision 5 (section 16): the pure marcher's bound is
over the target on the views that move, and the frame reads samples.

Done when: this plan has the table of the steps, with the span after each one, and the owner
decides:

- Continue with the pure marcher if its span is at the target, or if its bound is below the
  target and the table shows where the difference is.
- If it stops short, the owner decides on the first held-back method (section 6).

#### Phase 0 records

Machine: the M4, at 1280 x 832 unless said. A span is `tools/bench`'s median (frames 10 to 39
still, 10 to 129 moving). "Serial" is the sum of the passes timed alone (`--timestamps
--serial`, frames 1 and 2). Work is the compiler's count, done, from a counting build (`--tally`,
frame 8). `tools/march SCENE/VIEW --set MARCH_STEP=k` makes each row. Step 0 is commit `717025c`'s
parent state (`b_*` of the first run), steps 2 to 6 commit `4114ab7`.

**Step 1 of phase 0: the lines (the engine of `ffdd581`).** Spans, still: SCENE 10 10.24 ms, 11
10.19, 13 6.65, 14 7.61, 16 5.21. Moving (frames 30 to 269): 10/3 15.38, 10/4 16.05, 10/5 11.55,
13/3 30.40, 13/4 16.76, 13/5 9.68. The engine has no upscale (`mesh::tsr` resolves at the drawn
size), thus there is no upscale of it to judge. The time from an input to its light: the M4's
needs a window on the Mac, which needs the owner's yes; on the Radeon (headless Weston, a window,
input sampled to shown, median): the engine 48.6 ms at 1280 x 832 (38 frames each second).

**The steps (section 6).** Spans (ms):

| Scene | step 0 | step 2 | step 3 | step 4 | step 5 | step 6 |
|---|---|---|---|---|---|---|
| 13 still | 367.2 | 66.7 | 64.2 | 48.5 | 49.0 | 25.9 |
| 13 tour (VIEW 3) | 463.9 | 127.1 | 103.9 | 77.8 | 80.1 | 82.1 |
| 14 still | 1044.6 | 104.5 | 90.5 | 73.1 | 81.8 | 43.0 |
| 10 | 635.3 | 101.9 | 72.6 | 52.1 | 53.2 | 55.1 |
| 11 | not run | 1193.5 | 913.2 | 726.3 | 781.7 | 810.6 |
| 16 | 244.3 | 46.3 | 32.7 | 19.1 | 19.1 | 16.5 |

Steps for each ray (eye / sun, the mean) and work done for each step (eye / sun):

| Scene | step 0 | step 2 | step 3 | step 4 | step 5 | step 6 |
|---|---|---|---|---|---|---|
| 13 still | 14.1 / 25.0; 11,168 / 10,401 | 15.1 / 25.1; 2,808 / 1,441 | 15.3 / 17.1; 3,106 / 1,619 | 6.9 / 17.1; 2,224 / 1,619 | 6.9 / 17.1; 1,968 / 1,617 | 1.0 / 0.04 |
| 13 tour | 14.2 / 25.1 | 15.2 / 25.1 | 15.3 / 17.1 | 6.9 / 17.1 | 6.9 / 17.1; 1,993 / 1,640 | as step 5 |
| 14 still | 14.2 / 24.2; 23,231 / 21,659 | 15.2 / 24.3; 3,328 / 1,610 | 15.2 / 16.8 | 6.8 / 16.8 | 6.8 / 16.8; 2,581 / 1,800 | 1.0 / 0.05 |
| 10 | 39.3 / 60.2; 15,357 / 15,290 | 39.9 / 60.7; 2,360 / 2,714 | 30.6 / 44.5 | 10.4 / 44.5 | 10.4 / 44.5; 2,587 / 2,619 | 10.4 / 44.2 |
| 11 | not run | 21.4 / 41.2; 13,877 / 13,377 | 18.3 / 28.2 | 7.0 / 28.2 | 7.0 / 28.2; 13,675 / 13,435 | as step 5 |
| 16 | 34.7 / 56.0; 4,290 / 4,313 | 35.2 / 56.6; 1,639 / 1,315 | 25.4 / 41.0 | 6.6 / 41.0 | 6.6 / 41.0; 1,266 / 1,295 | 6.6 / 28.4 |

Serial sum (ms); work for each pixel, all passes; work rate of the eye's and the sun's rounds
(10^12 a second; the GPU's peak, a pass of multiply-adds, `tools/march --peak`: 2.61):

| Scene | step 0 | step 2 | step 3 | step 4 | step 5 | step 6 |
|---|---|---|---|---|---|---|
| 13 still | 433.5; 466,167; 1.01/1.34 | 88.7; 112,544; 0.92/1.79 | 85.4; 108,991; 1.03/1.63 | 69.8; 77,425; 0.52/1.56 | 55.6; 75,714; 0.92/1.47 | 25.4; 36,608 |
| 13 tour | 421.6; 466,966 | 90.5 (step 3) | 90.5; 110,357 | 76.4; 78,143 | 54.8; 76,434; 0.92/1.56 | 56.0; 76,434 |
| 14 still | 1091.0; 942,249 | 178.8; 145,484 | 169.3; 139,394 | 111.4; 106,062 | 99.1; 104,335 | 65.6; 59,062 |
| 10 | 746.3; 968,193 | 166.7; 172,558 | 106.6; 135,967 | 86.5; 89,483 | 71.9; 88,552 | 76.5; 89,751; 0.75/1.56 |
| 11 | not run | 1193.8; 887,060 | 985.2; 681,912 | 713.8; 527,637 | 709.8; 525,772 | 723.0; 525,772; 0.65/0.77 |
| 16 | 230.6; 237,751 | 155.5; 88,081 | 45.5; 64,296 | 25.9; 32,627 | 21.4; 32,448 | 18.6; 28,057; 1.21/1.71 |

The tour's step-2 serial run was taken while another run held the GPU warm (346 ms, every pass
about 3.5 times step 3's); its span is the step's number.

What each step is, as built (`lib/engine/march/march.wrela`):

- **Step 0.** The plain march: each ray stepped by the world's distance over its steepness
  (`Matter::far`) to under half its footprint, in rounds of fixed steps drawn in bands of rows
  (no draw over the line), the ray to the sun by the same kernel, its normal by the derived
  gradient. SCENE 11 did not run: its 256 bodies as one uniform union are past what one command
  holds (1,142,912 bytes of 1,048,320), and the crowd's buffer came with step 2.
- **Step 1.** The kernels were never strict. Made strict, as a measured trial (SCENE 13, step 3
  state): eye 90.6 ms and sun 57.6 ms serial against 44.8 and 20.6, so not strict is 2.0 and 2.8
  times faster. The pure marcher has no enclosure to widen: a step is a value over a bound, and the
  hit's threshold, half a footprint, is far wider than the target's error in a value.
- **Step 2.** `Surface::distance_within` passes through every combinator of `std::field` and the
  kit (each part asked only within what is nearer), each thing of the world keeps its bound
  (`std::field::Held`, worked out once on the CPU: a deep tree's bound worked out at each point
  was refused by the compiler, E0712), a primitive asks its distance whole (cheaper than its
  bound), the normal is the slope over a tetrahedron of four asks a quarter of the footprint
  across (`facing_over`), and a crowd of one kind is read from a buffer, its four nearest kept
  bounds asked whole (`Asked::crowd_within`; the host charges a loop its worst pass, and a crowd's
  every pass asking a body whole ran out of fuel in three steps). The rays are the same to the
  bit as step 0's. Two faults found on the way: the kit's `Joined` asked a part twice and doubled
  the shader (eye 166 ms to 218 before the repair, 75 after), and a branch for a crowd a world
  doesn't have made the light pass 13 times slower until whether there is a crowd became each
  pipeline's constant.
- **Step 3.** Steps 1.6 times longer, kept only where the spheres overlap; after a failed one the
  ray takes plain steps (Keinert et al.'s rule). Sun rays 25 to 17 steps; eye rays meet surfaces
  head on and gain nothing (15.1 to 15.3).
- **Step 4.** A coarse round, a ray for each tile of 8 x 8 pixels whose step keeps the tile's
  cone in the sphere, stopped where the sphere holds less than twice the cone (closer, its steps
  shrink toward nothing: 438 steps a tile before that stop). Eye rays 15 to 7 steps; the round
  costs 0.18 steps a pixel.
- **Step 5.** The rounds after the first draw only the tiles still marching (`tiles_listed`,
  `subgroup_any`), as instanced quads, one indirect draw for each band. The serial sum falls
  (SCENE 13 69.8 to 55.6 ms) but not the span (48.5 to 49.0): overlapped frames already hid the
  first method's empty rounds. A compute round over a list of rays was not built: the host weighs
  a compute dispatch by its worst case, so the rounds would need hundreds of empty dispatches a
  frame.
- **Step 6.** A ray starts where the last frame proved it clear, the same ray through a world
  whose unchanged things are the same (`World::things`: each thing's state and bound), less where
  it enters a changed thing's bound then or now; the ray to the sun the same where its surface
  is the same to the bit. Still views: 1 step a ray. A moving eye: no gain (another ray). A
  jittered eye (the upscale's) is another ray too: with the upscale on, this step gives nothing.

**Subgroups:** the M4 4 to 64 invocations, the Radeon 64. The Radeon draws the same rays (SCENE
13 at 320 x 180: 412,783 eye steps against the M4's 412,782).

**The hole audit** (`tools/audit --size 160x90 --eyes 12 --set MARCH=true`, the audit pointed at
the marcher, `Auditing::frame_marched`): 0 holes in each of the 20 kinds, at the frame of the cut
and settled, at step 2 and with all six steps. It fails on extras at the outline (16 to 736 a
kind, nearly all one pixel out): the hit rule of section 6 stops a ray within half a footprint of
a surface, so an outline grows by up to half a pixel. Phase 2 makes the audit judge the marcher
by its own rule. The Radeon (Vulkan, SPIR-V, commit `4596206`, with all six steps): 0 holes in
each of the 20 kinds, and the same extras as the M4's to the count (the first 11 kinds in one run,
which then ran out of `tools/audit`'s frames; the other 9 a kind at a time).

**The time from an input to its light**, the marcher's, on the Radeon (headless Weston, input
sampled to shown, median): 154.8 ms at 1280 x 832 (3.8 frames each second), 292.3 ms at 2560 x
1664 from 1280 x 832 (2.5). The Radeon has no frame-time target; the M4's number waits for the
owner's yes to a window.

**The bound** (step 6's counted work at the best work rate a pass has shown, 1.79 x 10^12 a
second, the sun's round, SCENE 13, step 2; at the multiply-add peak, 2.61 x 10^12, in brackets):

| Scene | span | bound | largest shares of the work |
|---|---|---|---|
| 13 still | 25.9 | 21.7 (14.9) | light 77%, normal 16% |
| 13 tour | 82.1 | 45.4 (31.2) | sun 37%, light 37%, eye 18% |
| 14 still | 43.0 | 35.1 (24.1) | light 83%, normal 12% |
| 10 | 55.1 | 53.3 (36.6) | sun 48%, eye 31%, light 13% |
| 11 | 810.6 | 312.1 (214.5) | sun 68%, eye 18% |
| 16 | 16.5 | 16.7 (11.4) | sun 47%, eye 30% |

Where the difference is:

- **The light pass** asks a hit's substance of the whole world: a union's channels ask every
  part (`Union::channels` through `distance_and_channels`), and a kit's asset asks its whole
  shape for its story. It is most of a still view's work (13: 28,000 of 36,600 a pixel). Asking
  only the nearer part's channels by the same rule as step 2 was tried: the recursion writes each
  subtree's code twice, and the pass went from 16 to 92 ms; not kept. The repair is the
  contract's: channels with their own fineness (structure 8) and a story asked within, in the kit
  (phase 1, phase 3 step 2).
- **The ray to the sun** is the largest share of every moving view, 17 to 44 steps a ray. Nothing
  of the six steps but step 3 shortens it.
- **SCENE 11's citadel** is one closed function of 100 m (`Citadel::distance`): nothing in it can
  be skipped, 13,700 work a step. Contract structure 1 refuses it (phase 1). (Corrected in
  revision 5: the citadel's distance is bounded at 850 work. The 13,700 was the crowd: each step
  tested the bound of each of the 256 bodies. With a grid of the near bodies made once a frame,
  the same scene from its field takes 33.88 ms where it took 811.45: section 16.)
- **A moving eye** gets nothing from step 6, and the upscale's jitter makes a still eye a moving
  one.

**The upscale** (`lib/engine/march/upscale.wrela`, the engine's own, section 9 order 1): judged
at 640 x 416 from 320 x 208 against a reference of 8 looks a half (SCENE 13): lit pixels over
8/255 10.5% (the reference's own floor 9.4%), inner edge pixels over 8/255 94.9% (floor 51.0%),
outline holes 70 (floor 63). Its pass is 0.11 ms at 640 x 416. The judge at 2560 x 1664 is below.

### Phase 1: the contract in the compiler

1. Add the facts of section 5 that are absent: the smallest feature, the motion class, the work
   budget.
2. Make each absent fact a compiler error with the name of the part and its number.
3. Add the report of facts for each kind (`tools/wrela test game/world` prints it).
4. Repair each kind of the game that fails. The glass branch gets a finite steepness.
5. Make each kit state the ranges that the compiler cannot derive, with a test for each.
6. Set the first work budget from the steps that phase 0 measured.

Done when: each kind of the game compiles under the contract, and the report shows the source of
each fact.

### Phase 2: the marcher draws the still kinds

1. Make the marcher of phase 0 the method that draws the still kinds.
2. Make the field of the world a tree of unions, each with its bound.
3. Remove the mesh path and the kept samples of the still kinds in the same change. Write the
   exact list first.
4. Point the hole audit at the marcher.

Done when: the audit passes on the two machines, and the mesh of the still kinds is not in the
repository.

### Phase 3: all rays use the marcher

1. The ray to the sun uses the marcher.
2. The channels at a hit come from the field at the footprint of the hit.
3. A ray through glass and a ray through sand use the marcher.
4. Fill the volume of indirect light from the fields.
5. Remove the outline watch and each pass that reads a mesh.

Done when: no pass of a frame of the still kinds reads a mesh, and the judge of the sun passes on
the two machines.

### Phase 4: motion

1. Draw the rigid kinds, the kinds with parameters in a box and the kinds that change fully.
2. Start a ray from the depth of the last frame where the motion class proves it.
3. Measure the two body options (section 10) on the creature. Build option A unless the owner
   decides differently from the numbers.
4. Remove the mesh path of the moving kinds, with the posed and skinned buffers.

Done when: no kind uses a mesh, and the moving audit passes on the two machines.

### Phase 5: the speed of the marcher

1. Do the runs of phase 0 again on the full engine, with the moving kinds. Improve the steps of
   section 6 that the table of passes shows as the largest. If the target does not hold, the
   owner decides on a held-back method.
2. Build the control of the drawn size (section 7).
3. Build the two checks of section 8.

Done when: each gate scene is at or below 33.3 ms on the M4 at the marcher's size, still, with a
walk and with a turn.

### Phase 6: the full display

1. Add the upscale judge and the input delay to the gate.
2. Improve the upscale in the order of section 9 until its judge holds.
3. Set the marcher's size, and the smallest size that is permitted, from the upscale judge and
   from the span.
4. Change the targets in `tools/gate.json`, in `tools/gate` and in `AGENTS.md` (rule 5 names
   1080p).

Done when: `tools/gate --full` passes on the two machines, with each scene at or below 33.3 ms
on the M4 at 2560 x 1664.

### Phase 7: level of detail, when a check asks for it

1. Make a gate scene with a long view of the open world.
2. Read the two checks of section 8 on it.
3. For the kit that causes the largest fault, add layers that go out, parts that go out, or a
   smooth base shape.
4. Add a generator table only where the count of step 3 shows that a formula is not sufficient.

Done when: the work for each pixel does not increase with distance on the long view, and the
flicker check holds its target.

## 13. Risks

| Risk | What we do |
| --- | --- |
| The pure marcher stops short of the target | Phase 0 shows it before the engine changes. The held-back methods of section 6 are in an order, and the owner decides on each. |
| The field is too expensive to ask at each step | Phase 0 measures it. Step 2 of section 6 makes a step cheaper. The work budget refuses a kind that costs too much. |
| Rays wait for one another | Rounds of fixed steps and a list made with subgroup operations (section 6, step 5). Phase 0 records the work rate. |
| Rays at a grazing angle take many steps | The histogram of phase 0, then the longer steps and the coarse round (section 6, steps 3 and 4) |
| The kernel of the world holds each kind, thus it is large | The skip of far parts (step 2). The work count of the kernel is in the report. |
| One expensive kind breaks the frame | The work budget refuses it at build. The drawn size holds the frame. |
| A long view costs too much before phase 7 | The check of work against distance is in the gate from phase 5 |
| The kits do not have layers, thus level of detail has little to remove | Phase 7 changes a kit only when a check asks. The contract does not change. |
| Bodies cost too much without a mesh | Phase 4 measures the two options before the mesh of moving kinds goes |
| The engine's own upscale is not good enough | The reference is the measure. Section 9 gives three steps, and the marcher can send more rays where the upscale is not sure. |
| A method works on one machine only | Section 6 permits only methods that the two machines have. The gate of the second machine checks each one. |
| 30 frames each second makes the parry feel late | The input delay is a gated number. Phase 0 measures it first. |
| The work is large, and the gate fails for a long time | Each phase ends on its own check. Phase 0 removes nothing. Phase 1 lands alone. |

## 14. Work that is not in this plan

- The simulation of sand, heat and glass (`matter::thermal`, `matter::contact`). It stays.
- The solver of movement (`docs/plans/bodies-and-movement.md`). Only the method to draw a body
  changes.
- The server, the network and the rules of the game.
- A second target machine.

## 15. How to keep this plan

- Change this file in the same commit as the work that makes a line wrong.
- Put each measurement at the heading of its phase, with the commit, the machine and the size.
- When a phase ends, write what the plan tried and did not build, with the counts.

## 16. Revision 5 (2026-11-29): the frame reads samples

### The decision

Phase 0 showed that the pure marcher's bound is over the target on each view that moves (section
12: 45.4 ms on the SCENE 13 tour, 53.3 on SCENE 10, before an upscale or indirect light). The
cause is general: the frame's time grows with the cost of the author's field.

The owner's decision: **the frame never runs a field that is over the work budget. It reads
samples of that field.** The rules that follow from it:

- A field is a tree. The compiler or a kit says where the tree is cut. Below a cut, a part is
  read from its samples (`Baked`, a field type). Above it, the operators (a union, a smooth
  join, a rigid placement, a subtraction) stay code that the shader runs on what it read.
- Samples are in the part's own frame, in bricks, at levels whose voxel matches the pixel that
  sees them. A point is read from two levels, blended by the pixel's footprint.
- A brick is a pure function of its part's shape, its level and its place. It is never changed
  in place. A change to a field (an edit) is an operator at once and a new brick later.
- A brick that is not there yet is read from its coarser level. Late detail is soft. It is not
  absent and it does not stop the frame.
- A field that is cheap, or that changes fully each frame (the bolt, the sand), stays a field.
- The things that move are found through a grid of the near things, made once a frame. No step
  tests each thing.
- The picture is held to its field by judges, in numbers. The promise is a stated error, not
  zero holes by proof.

This replaces three lines above: "no memory of the surface between frames" (section 1), "the
engine has no boxes, no tree and no list of its own" (section 4: it has the samples' store and
the grid of near things), and held-back method 5 of section 6 (the store is now the plan).

### What was measured

Machine: the M4, 1280 x 832, on branch `one-marcher` (`0a6ea8f` to `b3f27dd`). The samples were
a prototype (`engine::march::baked`): five dense nested grids about one point, baked over a
run's first frames, read by eight loads. A span is `tools/march`'s (`tools/bench`'s median).
The field's spans are of the same session.

**Experiment 1: the frame's time when each ask is a read** (grids 256 across, 400 MiB, voxels
5.6 to 44 mm at the finest, the picture soft):

| Scene | From the field | From samples |
|---|---|---|
| 13 still, rays marching (step 5) | 47.67 | 6.67 |
| 13 tour | 79.24 | 7.93 |
| 10 walking, all baked as it stood | 55.67 | 8.26 |
| 10 walking, its moving things kept as fields | 55.67 | 32.36 |
| 11, the citadel alone, rays marching | not run alone | 8.52 |

A read is about 290 work a step where the fields' were 1,600 to 2,700. The rays take the same
steps. The sun's rays are the largest pass (3.5 to 5.2 ms).

**The grid of near things** (`engine::march` `crowd_celled`: each cell the four things whose
bounds come nearest it, and how far the rest are at the least). SCENE 11, its 256 bodies
walking:

| Build | Each step tests each body | With the grid |
|---|---|---|
| The citadel from its field | 811.45 | 33.88 |
| The citadel from samples | 880.56 | 24.98 |

The grid takes 0.93 ms a frame (38,784 cells, none reached by more than four bounds). The
marcher's small hole audit finds 0 holes in all 20 kinds, each kind's counts the same as at
`13e7b38`.

**Experiment 2: the picture at a voxel about a pixel** (`Bake::judged`: the same frame drawn by
the marcher from the field and from samples; SCENE 13 VIEW 1, the frieze from 0.7 m, grids 384
across):

| Voxel (pixels) | Holes, extras | Hits more than half a pixel off | Facing off, mean | Facing more than 15 degrees off | Colours more than 8/255 apart |
|---|---|---|---|---|---|
| 0.38 | 0, 0 | 0.8% | 0.8 degrees | 1.6% | 2.2% |
| 0.76 | 0, 0 | 1.3% | 1.4 | 3.0% | 8.9% |
| 1.5 | 0, 0 | 2.6% | 2.4 | 5.0% | 18.2% |
| 3.0 | 0, 0 | 7.9% | 4.9 | 10.7% | 23.7% |

The field's own hits stand 0.41 to 0.45 px off its surface on the mean, and the samples' the
same. The substances were kept at half the distances' fineness: the colours' error follows that.
The view takes 6.06 ms from samples and 94.14 from the field.

**Experiment 3: the blend of two levels** (`Bake::field_seen`, `Bake::changed`: the eye still,
the level asked at the frieze taken through three levels in 180 frames, 57,100 pixels):

| | A hard switch | Two levels blended |
|---|---|---|
| Pixels that change by more than 8/255 in one frame, at the most | 1.39% | 0.035% |
| The same, summed over the 180 frames | 15,703 | 1,198 |
| More than 2/255 in one frame, at the most | 4.96% | 0.196% |

**Not measured:** the second machine (its checkout held another branch's work on 2026-11-29; the
shaders of SCENE 6, 11 and 13 built for Vulkan pass `spirv-val` on the M4); a store that bakes on
demand; bodies from samples; thin things; the upscale and indirect light over samples.

### The phases that replace phases 1 to 7

Follow `AGENTS.md` and section 12's first paragraph in each phase.

**Phase A: the store.** Sparse bricks at levels matched to the pixel, baked on demand within a
fixed share of a frame, the coarse levels first. A brick that is absent is read from its
coarser level. Two levels are blended by the footprint. The bricks not used for the longest go
when the store is full. First on SCENE 13, all of it still, the tour as the test. Not in this
phase: things that move, edits, a disk, substances as procedures.

Done when, on the M4 at 1280 x 832:

| Check | Target |
|---|---|
| The tour's span, the bake in it | 15 ms or less |
| Lateness: the pixels drawn more than one level coarser than the footprint wants | No run of more than 10 frames with over 0.1% of the pixels so, while the eye walks |
| The judge of experiment 2, on all pixels | As measured at 0.76 px a voxel |
| Memory | Inside the store's set size over the whole tour |

#### Phase A records (2026-11-29, work in progress: two of its four checks hold)

Built: `engine::march::store` (the bricks, their index, a frame's `tend`) and the store's reads in
`engine::march::baked` (`Baked::distance`, `channels`). M4, 1280 x 832, SCENE 13, dense grids 128
across, a store of 196,608 bricks (836 MiB of samples) in five levels of voxels 0.48 to 7.7 mm,
`STORE_BIAS` -1 (a voxel half a pixel to a pixel), 1,024 bricks taken a frame at the most.

| Check | Target | Measured |
|---|---|---|
| The judge, on all pixels, from 0.7 m (VIEW 1) | As at 0.76 px a voxel: hits over half a pixel off 1.3%, facing 1.4 degrees off on the mean, colours over 8/255 apart 8.9% | Holds: 0 holes, 0 extras; 0.42%; 0.83 degrees; 8.45% (the room's view: 0.17%, 0.30 degrees, 5.1%) |
| Memory | Inside the store's set size | Holds: no brick refused for want of a slot over the tour |
| The tour's span, the bake in it | 15 ms or less | Does not hold: 30.1 ms (24.1 to 36.1). Passes alone at the tour's frames 2, 60 and 90: 22.6, 29.4 and 32.7 ms, of which the eye's rays 6.6, 9.6 and 11.9, the sun's 6.9, 9.3 and 11.3, the bake 3.1 |
| Lateness while the eye walks | No run of more than 10 frames with over 0.1% of the pixels more than one level coarse | Does not hold: a run of 101 frames, 8.5% at the worst (the tour's frame 90) |

What was found on the way:

- **A flat brick is not baked.** A brick whose distances at 125 points lie on what its corners
  span, and whose substances at its corners and middle are one, takes no slot, and its coarser
  level is read for it (the wall and the floor: 27,299 of the room's 74,309 bricks). It is a
  test at samples. The proof is the field's own enclosure (`Surface::slope_affine`), and a
  world's whole field keeps 9,768 B an invocation in it, past the guard's 8,192: a kind's own
  field does not (phase B).
- **A GPU is fast across invocations, not down one.** The flat test in one invocation a brick
  (133 asks of the field in turn) took 8.5 ms a frame; a point an invocation, 0.34.
- **The index's entries are written to a texture as they are taken** (`Texels3d::store_at`, new in
  `std::gpu`): a kernel could write only its own texel, and a brick's slot is a place only its
  job names.
- **The search through the coarser levels is half of a ray's cost.** A step near a surface that
  finds no brick of the level asked looks for a coarser one, a level at a time. With that search
  left out (a build to measure by: the dense grids read in its place) the eye's rays take 3.3,
  4.6 and 5.2 ms at the three frames and the sun's 4.3, 5.4 and 6.6, and the passes sum to 15.2,
  19.2 and 19.6. Four things tried and not kept as gains, each within the noise of the
  passes: the table's search stopped at its first free entry, a point far from every surface
  read from one sample, the search by the index alone with one brick read after it, and a
  cheaper hash. The cost is the search's being there for every step near a surface, not the
  count of its operations.
- **The bake does not keep up with the tour's approach.** The tour asks for 3,000 to 5,700
  bricks a frame as the eye closes from 2.9 m to 0.7 m, and 1,024 are taken (3.1 ms). A brick
  costs about 5.5 M work, 3.6 M of it its 125 substances: a substance asks every part of the
  world's union (28,700 work).

What the counts say is next, in this order:

1. **One filtered sample a read** (phase B's change to the compiler): eight loads become one.
2. **A kind's bricks from the kind's own field** (phase B): a substance then asks one kind, not
   the union, so a brick costs about half, and its flat test is a proof.
3. **The owner's decision on section 6's first held-back method**: each brick's box drawn by the
   rasterizer, so an eye's ray starts in its brick and searches nothing. The counts point here:
   the search is half of a ray's cost, and the one way tried to take it out of the read did not
   hold the judge.

**The owner's decision (2026-11-29): the third comes in.** Each brick's box is drawn by the
rasterizer for the eye's rays (section 6's first held-back method), so a pixel starts in its
brick and searches nothing. The store, its bake and its judges stay. The rays that go any way
(the sun's, bounce light, a ray through glass) still march the store. To build with it, as
counted and not yet measured: a box that holds only the part of a brick its surface is in; a
slab between two planes where the field's enclosure proves the surface thin; and the sun's
rays sharing work (each starts in the brick its eye's ray ended in, reads levels only as fine
as its shadow's edge is wide there, and past a few centimetres one ray a tile over the dense
grids answers for the tile where it is all lit or all dark).

**Built on that decision (2026-11-29, M4, 1280 x 832, SCENE 13, the same store):**

| | The marcher's read (the search) | Now |
|---|---|---|
| The eye's side from 0.7 m, passes alone | 13 to 15 ms | 6.4: the boxes 5.88, the pixels they leave 0.56 |
| The sun's rays from 0.7 m | 12.5 to 13.1 | 6.1: the bricks gone through 1.17, the dense grids 4.97 |
| The frame from 0.7 m, passes summed, nothing baked | about 33 | 14.7 |
| The tour's span, the bake in it | 30.1 | 20.0 (16.4 to 22.4); 16.6 with the sun's dense part in the store's pass (below) |
| The judge from 0.7 m: hits over half a pixel off; colours over 8/255 apart | 0.42%; 8.45% | 1.22%; 11.1% (9.1% with the sun's rays from the store's field) |

- **The boxes** (`Store::boxed`). Listed each frame on the GPU: a brick in view, no more than a
  level finer than its middle's pixel asks, and not wholly answered by finer bricks (each brick
  keeps which of its eight parts hold surface, `store_parts`; it is left out where every such
  part has a finer brick with samples). A box is the part of its brick that holds surface. A
  pixel marches its brick alone by a filtered sample a step (a texture bound to the pass is
  sampled between its texels: the boxes' reads are one sample, with no change to the compiler)
  and is kept where its brick is the one the marcher's read would choose. The pixels the boxes
  leave are marched from the dense grids (`MarchSight::over`). Lateness is as it was: the bake
  sets it.
- **Tried and not kept for the boxes.** Listing a brick by whether it was the answer at a seen
  surface in the frames before (3.9 ms where 8.1 with every level listed): a brick that fell
  out of the list was never seen again, and the picture kept holes. Drawing the boxes nearest
  first in six lists by distance: 5.83 ms against 5.88 (a pixel does not drop a box behind a
  drawn surface before it marches it).
- **The sun's rays** (`Store::sun_begun`, `MarchSight::sun_span`). What was measured first: the
  store's field asked only for a ray's first 0.2, 0.05 and 0.02 m and the dense grids past it
  takes 11.3, 9.6 and 8.6 ms (colours over 8/255 apart 9.3%, 9.9%, 10.0%), and the dense grids
  alone 5.1 ms (11.7%). So the store's cost to the sun is in a ray's first centimetres, where it
  climbs off its own surface. Built: a ray goes from brick to brick there (one read of the index
  a brick, its samples marched by a filtered sample a step), and the marcher carries on over
  the dense grids. It is half the time and it is not the store's shadows: 11.1% against 9.1%.
  A ray leaves its surface's bricks within millimetres, into boxes that have no brick (bricks
  are baked only where the eye sees a surface), and where the coarsest level says a surface is
  near it is given to the dense grids, whose shapes then cast the shadow. (Crossing every box
  with no brick as empty read 10.4%, and let light through flat surfaces, which have no
  bricks of their own: not kept.)
- **The dense grids' part of the sun's rays in the same pass.** The store's pass binds the
  dense grids' textures and marches them itself by a filtered sample a step (48 steps at the
  most; a ray with more to go is the marcher's): the sun's rays 2.8 ms where 6.1 (the pass 2.44,
  the marcher's rounds after it 0.34), the frame's passes from 0.7 m 11.35 ms, the same shadows
  (11.1%). This is phase B's "one filtered sample a read" with no change to the compiler: a
  texture a field holds is read a texel at a time, and a texture a pass binds is sampled
  between its texels. The reads that cost are now passes of the store's own.
- **The tour with it** (the bake in the span): 16.64 ms (13.8 to 18.6) at 1,024 bricks a frame,
  18.29 at 2,048 and 18.47 (14.0 to 24.7) at 3,072. Lateness, the longest run of frames with
  over 0.1% of the pixels more than one level coarse: 108, 59 and 38 frames; at the tour's
  frame 90, 7.9%, 0.19% and 0.18% of the pixels. At 2,048 and 3,072 the store is full at
  times (330 and 309 bricks refused a slot over the tour).
- **Not built: one ray a tile for the sun's far part.** The dense grids' part was 5.0 ms of the
  6.1 when this was counted, and is under 2.5 now, so the count is no longer worth its work. A tile's rays past a few centimetres share what is in their way; one ray a tile that
  proves the tile all lit would stand for most of them (in SCENE 13, 96% of the sun's rays get
  out). Counted at up to 3 ms, with a tile whose pixels' depths differ still marched a pixel
  at a time.
- **Shadows near detail, from samples** (`sun_through`, the whole ray in the store's pass). A
  ray keeps what a step learns: how far the surface is says which level's brick can hold the
  next point (the one whose brick is twice as wide as the surface is far), so a step is one
  read of the index and one filtered sample. Where the store has no brick the step is the
  dense grids'. Where the dense grids' answer decides the ray's light (it says the ray met
  matter, or narrows the share of the sun's disc it passed), the brick fine enough to say is
  read, or asked for by the ray itself and kept for its distances alone (`BARE_BIT`: no eye
  sees a surface in it, so it has no substances and no box). Fine enough is the wider of the
  eye's pixel and half the sun's disc at that far along the ray. The eye's asks are queued
  before the sun's. From 0.7 m: colours over 8/255 apart 8.92% where 11.1% (the mark 8.9%; with the
  sun's rays from the store's field by the marcher's read, 9.18% and 12.9 ms), the
  sun's rays 4.5 ms where 2.8 (the pass 4.2, the marcher's rounds after it 0.29), the frame's
  passes 13.2 ms where 11.35. With that branch off the pass is 3.96 ms and the colours 10.25%:
  the asking is 0.25 ms and most of the gain. The sun's asks add 10,300 bricks and 11,500 flat
  ones to the 53,700 and 13,500 taken without them, and nothing is asked for from frame 94.
- **Tried and not kept: a brick for every box of air a ray crosses near a surface.** The rays
  asked for 30,000 bricks and over 250,000 flat ones where the eye asks 53,700 and 13,500.
  At 1,024 bricks a frame the eye's bricks were starved (10.8% of the hits over half a pixel
  off after 200 frames), at 4,096 the flat bricks' planes went round their 262,144 places and
  were asked for again without end, and the colours read 9.6%.
- **A flat brick is kept as its plane** (`store_take`: fitted to its eight corners' distances,
  into a ring of 262,144 planes; its index entry has `FLAT_BIT` and the plane's place). A ray
  toward the sun reads the plane where it crosses a flat brick, so a shadow falls on a flat
  surface, and is cast by one, from the store. The eye's read is as it was: a flat brick is
  its coarser level's.
- **A larger store.** An index entry holds a 19-bit slot (524,288 bricks at the most where
  262,143), a key 13 bits a coordinate, and the index's texture runs to layers. The tour at
  393,216 bricks (`STORE` 96, 1.67 GiB of samples) refuses none at 1,024, 2,048 and 3,072
  bricks a frame; at 196,608 bricks, with the sun's bricks in it, 59,648 were refused at 3,072.
- **The tour with these** (the bake in the span, 393,216 bricks): 18.40 ms (14.8 to 20.1) at
  1,024 bricks a frame, 20.17 at 2,048 and 20.23 (15.6 to 26.1) at 3,072, where 16.64, 18.29
  and 18.47: the shadows' cost. Lateness, the longest run of frames with over 0.1% of the
  pixels more than one level coarse: 110, 57 and 31 frames where 108, 59 and 38; at the tour's
  frame 90, 8.3%, 0.28% and 0.28% of the pixels.

- **Kinds, each in its own part of the store's space, placed by instances** (phase B's first
  part; `Store::kind`, `Store::place`, `baked::Placing`). A kind's bricks are baked once, where
  the kind is in the store's space, and are in the world wherever an instance puts them (a turn
  and a move). Every reader asks a world's point of the store through the instances whose boxes
  hold it, three at the most: what the frame saw (`store_seen`), the boxes (a box is drawn once
  for each instance that holds its brick, its ray marched in the store's space), the sun's rays
  (the instances a ray crosses are found once before its steps, the three it enters first), and
  the marcher's read (`Baked::distance`, `channels`). A brick with nothing in it is kept as
  that (`VOID_BIT`: no surface nearer than half its side), so an instance whose surface a point
  is not on says so at one read. The dense grids alone are a field of their own
  (`Baked::alone`): a kernel is held to what its field's code may cost at the most, and a pass
  that asks nothing of the store was marched as if it did. With no kinds the store's space is
  the world's and there is one instance.
- **Measured** (M4, 1280 x 832, SCENE 13 from 0.7 m, the judge over every pixel; before
  instances: 0 holes, hits over half a pixel off 1.22%, facing 1.17 degrees, colours over
  8/255 apart 8.92%, passes 13.2 ms):

  | | Holes, extras | Hits over half a pixel off | Facing off, mean | Colours over 8/255 | Passes |
  |---|---|---|---|---|---|
  | No kinds, one instance | 0, 0 | 1.14% | 1.16 degrees | 8.90% | 14.3 ms |
  | Floor, wall, desk, book each a kind (`KINDS` 1, `KIND_TURN` 0) | 0, 0 | 0.94% | 1.15 | 9.54% | 15.7 |
  | The same, the desk's own frame turned 0.6 rad about an axis off every world axis and turned back where placed | 0, 0 | 0.92% | 1.58 | 9.52% | 16.8 |

  A turned lattice holds the surface (hits) and loses facing at creases: 1.58 degrees where
  1.15, over 15 degrees off 3.7% of pixels where 2.6%. The colours' 0.6% between one instance
  and four kinds was looked at in the pictures: a false shadow that was a fault is gone (a ray
  that crossed more than three instances' boxes anywhere was the dense grids' at every step),
  and what is left is the samples' phase and the shadows' edges a pixel apart; it is not
  separated further.
- **A kind drawn twice is baked once.** Two desks in view, the second turned 0.9 rad and moved
  (`KINDS` 2 against 3, the same world with no kinds): 54,871 bricks taken where 66,172, the
  pictures 5.4% of pixels over 8/255 apart (1.1% over 32/255). Not half: the floor and wall are
  most of the bricks, and the second desk is seen from another side and distance.
- **What instances cost, and what is left.** The passes with no kinds are 14.3 ms where 13.2
  (the sun's rays 5.2 where 4.5, the boxes 6.16 where 5.84), and with four kinds 15.7. The
  tour's span at 1,024 bricks a frame: 19.70 ms with no kinds where 18.40, 22.15 with four
  kinds; its longest late run 110 and 122 frames. Tried on the way: a loop over all 16
  instances in each read (the marcher's passes 1.9 ms where 0.24: its work is sized by a
  kernel's worst case), the eye and turn handed from a box's vertex to its pixels (the boxes
  6.99 ms: what a vertex hands on is kept for every vertex), a part reaching 0.25 m round its
  box (16.4 ms: most points asked of two instances). Left: instances found through the grid of
  near things (16 at the most now, by a loop); a body's bones as kinds, which need the dense
  grids' part done for each kind (the dense grids are the world's, so an instance cannot move
  yet); SCENE 14 from kinds; the frame's time back under what it was.

Tried after the list was first written, and not kept: **a ray telling the field how near the
surface is** (a `Surface::distance_near` given the ray's last distance and step, so a read asks
the one level whose brick is that wide, and one coarser, in place of the search). Predicted:
the passes' sum from 22.6 to about 16 at the tour's frame 2. Measured: 19.6, 25.0 and 27.7 at
the three frames (the eye's rays 5.5, 8.1 and 9.6), and the judge no longer held: 6.9% of the
hits over half a pixel off the field's surface (13,935 pixels over 2), the colours over 8/255
apart at 13.5%. A read that asks one level meets a coarser brick or the dense grids near the
surface more often than the search did, and a hit is taken there.

**Phase B: samples as a leaf of a field's tree.** Each kind has its bricks in its own frame and
is placed by a transform. A read is one filtered sample (a change to the compiler: a texture's
handle can be sampled). The prototype's dense grids go.

Done when: SCENE 13 and SCENE 14 are drawn from kinds placed by transforms, a kind drawn twice
is baked once, and phase A's checks hold.

**Phase C: bodies.** The creature as baked bones, each in its own frame, joined smoothly, found
through the grid of near things.

Done when: SCENE 10 and SCENE 11 hold 33.3 ms with their bodies from samples, and a judge holds
the body's picture to its field at stated numbers.

**Phase D: the mesh goes.** The hole audit and the judges are pointed at the samples. The mesh
path, its pool, its kept samples, its watch and their judges are removed in one change (section
4's list). `tools/gate.json`, `tools/gate` and `AGENTS.md` rule 5 change with it.

Done when: the audit passes from samples on the two machines and no pass of a frame reads a
mesh.

**After D, in the order the counts say:** the sun's rays (the largest pass), the things that
move in SCENE 10, substances as procedures, coverage at coarse levels for thin things, edits,
the upscale and the full display (section 9), level of detail's checks (section 8).

### Risks of revision 5

| Risk | What we do |
|---|---|
| The store brings back the pool's states (jammed, stuck, late) | Three rules: a brick is never changed in place, a miss reads coarser, one queue fills coarse first. Phase A's lateness check is a number in the gate. |
| A detailed body costs too much, or its joints look wrong | Phase C measures it on the creature before the mesh goes |
| Thin things vanish at coarse levels | Coverage at coarse levels, after D. Until then a thin kind stays a field. |
| Creases go soft closer than the finest level | A crease of two smooth parts is an operator above the cut: the parts are sampled, the minimum is code |
| Substances at a voxel's fineness lose detail | Substances as procedures: a voxel says which part it is of, and the hit runs that part's substance |
| A method works on one machine only | Each phase ends on the second machine's run |

