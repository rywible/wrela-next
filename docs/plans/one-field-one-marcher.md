# Plan: one field, one marcher

Status: draft (2026-11-29, revision 4). The owner agreed with the decisions of section 13 on
2026-11-29. The owner has not approved the plan as a whole. It records the discussion of
2026-11-29. If the owner approves it and phase 0 passes, it replaces the open work of
`docs/plans/build-time-engine-4d.md` (the old plan).

Revision 2 removes the store of distance samples from the design. The marcher asks the field
itself for each ray. The contract says what an author gives to the compiler. Level of detail is
a property of a field, and the first build has none. Revision 1 is commit `4e7f224`.

Revision 3 adds what the hardware does for the marcher (section 6) and one rule from the owner:
the upscale is the engine's own, and no code of the platform is in the path of the picture.
Half floats are not in the plan (a decision of the owner).

Revision 4 makes the marcher pure (a decision of the owner): one kernel over the picture asks
the field of the world, and the engine has no boxes, no tree and no list of its own. Section 6
gives the order of the work that makes the pure marcher good. Phase 0 does that work beside the
engine of today and records how far it gets. The methods that add structure are held back.

This plan has no new measurements. Each number comes from section 20 of the old plan (M4,
1080p) unless a line gives a different source. Phase 0 gets the numbers that are not there.

## 1. Purpose

Today the engine draws a kind by three methods:

1. A mesh, where a certificate proves that the mesh is correct.
2. Kept samples, for the cells that the mesh does not cover.
3. The field itself, for the cells that have no kept samples.

Each method has its own passes, its own proofs and its own faults. This plan replaces the three
methods with one design:

- **One abstraction for content.** A field, with a contract that the compiler checks.
- **One method to draw.** A marcher that sends each ray through the field itself.
- **No memory of the surface between frames.** The engine keeps no mesh and no samples of a
  kind. A field that moves costs the same as a field that is still.
- **One frame target.** 30 frames each second on the M4 at its full display, with an upscale.

The promise to an author is: "If your kind compiles, the engine draws it correctly. The compiler
counts its cost. If the cost is too high, the compiler tells you the part that causes it."

### Why we change

| Fact | Source |
| --- | --- |
| The game is about things that change: lightning, sand in the air, glass that forms and breaks. A mesh or a set of samples is most expensive for these things. | `AGENTS.md` |
| The mesh of the moving things of `SCENE 10` costs 7.25 ms before it draws a triangle (the schedule floor). | Old plan, section 17 |
| The mesh has open faults: seam folds, crease folds, and an outline watch that costs 3.65 ms on the tour. | Old plan, sections 1 and 20 |
| A set of samples has its own costs: approximately 220 MiB, blocks that are late, and blocks that are wrong after a thing moves. | Old plan, section 20 |
| The new target gives each drawn pixel 3.9 times the time that it has today (section 2). | This plan |
| The image of the game has sand as a volume and glass that refracts. A marcher draws these with the rays that it has. | `AGENTS.md` |

### What is against the change

The plan must answer these facts with measurements (phase 0):

| Fact | Source |
| --- | --- |
| The exact pass does its work at 0.33 T each second. The resolve does its work at 2.06 T each second. Rays of different lengths wait for one another. | Old plan, section 20 |
| The work to ask the field is approximately half of the tour (55.85 ms to 32.93 ms with a cheap field). | Old plan, section 20 |
| A field that is cut to its live parts is 387 operations for each cell of a leg, from 2,167. That was not sufficient for the old target. | Old plan, revision 5 |
| The eye pass draws 1,000,000 triangles in 1.0 ms today. A marcher pays for each step of each pixel. | Old plan, section 20 |

### What this plan does not promise

- **A fixed frame time for all fields.** The frame time depends on the cost of the fields in the
  picture. A work budget in the compiler and a change of the drawn size hold it (section 7).
- **A field with no finite bound on its steepness.** It is a compiler error. The glass branch is
  one today.
- **Correct detail that is smaller than a pixel, in the first build.** Section 8 gives the
  faults, their checks and the repair.

## 2. Targets

| Subject | Today | This plan |
| --- | --- | --- |
| Frame time on the M4 | 16.6 ms | 33.3 ms |
| Size of the picture | 1920 x 1080 | 2560 x 1664 (the display of the M4) |
| Size that the marcher draws | 1920 x 1080 | 1280 x 832 at the start. Phase 6 sets it from measurements. |
| Pixels that the marcher draws | 2,073,600 | 1,064,960 (0.51 of today) |
| Time for each drawn pixel | 8.0 ns | 31.3 ns (3.9 times today) |

- The M4 has a GPU of 8 cores.
- The Radeon stays a machine for correctness only. It has no frame-time target.
- The upscale must hold a measured error against the reference (section 9).
- The time from an input to its light on the display must hold a measured limit (section 9).
  The parry is a game of time, thus this limit is as important as the frame time.

## 3. Terms

Each term has one meaning in this plan.

| Term | Meaning |
| --- | --- |
| Kind | One type of thing in the world (one `Field<Substance>` type) |
| Field | A function from a point to a signed distance and to channels (`std::field`) |
| Kit | A library of fields for one family of things, for example a lathe or a carving (`lib/kit`) |
| Contract | The structure and the facts that a kind must give before it compiles (section 5) |
| Fact | One number or one bound about a field, which the compiler derives or a kit states |
| Part | One leaf of the tree of a field, with its own box |
| Live parts | The parts of a field that can change its distance in a given box |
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

When the marcher draws all pixels, the engine removes these in the same change (`AGENTS.md`:
"When a new method lands, remove the old method in the same change"):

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

**Decision of the owner (2026-11-29): make the pure marcher very good, then upscale.** The
methods that add structure to the engine are held back (below).

The marcher is one kernel for all kinds and all rays. For each pixel it does this:

1. It makes the ray of the pixel from the eye.
2. It asks the field of the world for the distance at the point of the ray. The field of the
   world is the union of all kinds.
3. It moves the point along the ray by the distance divided by the steepness bound.
4. It stops when the distance is smaller than half of the footprint (a hit), or when the ray is
   past the far limit (a miss).

The engine draws no boxes, builds no tree and keeps no list for a tile. All that the marcher
knows about the world comes from the field, through the contract.

### The order of the work

Each step below keeps the marcher pure. A step changes the kernel or the field. It adds no
structure to the engine. Build the steps in this order. After each step, record the span, the
histogram of steps for each ray and the work rate.

| # | Step | Where it is | Its number | Evidence |
| --- | --- | --- | --- | --- |
| 0 | The plain marcher above | One kernel | The line for all other steps | None |
| 1 | The kernel is not strict. Its enclosures are made wider by the error bounds of the target. | A property of the kernel | Work rate | The watch's proofs went from 4.04 ms to 1.28 ms, and the pose kernel from 1.04 ms to 0.48 ms (commits `702e9ff` and `3626bc6`) |
| 2 | The field skips far parts. A union asks a part only if the bound of the part is nearer than the distance that the union has. The union of the world is a tree, thus one test can skip many parts. | In the field (`Surface::distance_within`) | Work for each step | The method is there today for a union |
| 3 | Longer steps. A step is longer than the safe length, and the marcher keeps it only where the empty spheres of the two points overlap. | In the kernel (`proof::solve_cell_ray_lipschitz` has it) | Steps for each ray | In `docs/citations.md` |
| 4 | A coarse round first. The same kernel runs at 1/8 of the size, with one ray for each tile. That ray stops when the empty sphere at its point does not cover the tile. Each pixel starts there. | The kernel, run two times | Steps for each ray | Not measured |
| 5 | Rounds of fixed steps. A ray that is not done goes to a list, and the next round continues only the list. Subgroup operations make the list (`Features::subgroups`). | The kernel and one list of rays | Work rate against the peak of the GPU | The exact pass runs at 0.33 T each second and the resolve at 2.06 T each second |
| 6 | A ray starts at the depth of the last frame less the proven motion (structure 6 of section 5) | The kernel | Steps for each ray, moving eye against still eye | Not measured |

The simulation stays strict. Step 1 changes only kernels that make the picture.

Rules for the marcher:

- A ray that has no more steps is a hit, not a miss. An extra surface is a smaller fault than a
  hole.
- The ray to the sun, a ray through glass and a ray through sand use the same kernel.
  Refraction and volumes are not special passes.
- The first round is a render pass of one triangle that covers the picture. The other rounds
  have a fixed count of steps. Thus each submission has a bound that is a count (`AGENTS.md`,
  rule 2).
- Where the host can join the marcher and the light passes into one render pass, it does. On
  the M4 the hit of a pixel then stays in the memory of the tile.
- Each published method that lands gets a line in `docs/citations.md`.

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
| 5 | Kept samples (the store of revision 1, commit `4e7f224`) | A store, late blocks, and blocks that are wrong after a thing moves |

### Do not build these

| Method | Cause |
| --- | --- |
| Ray tracing in hardware | The M4 has it. The second machine (an AMD "Lucienne", a GPU in the processor) does not, thus it cannot check it. `std::gpu` does not have it. |
| Tile shaders of the M4 | No equal on Vulkan |
| Half floats | Decision of the owner (2026-11-29): each experiment in this repository showed no gain that was worth the second number type. All kernels use `f32`. |
| The upscale of the platform, and the neural processor of the platform | Rule of the owner: no code of the platform is in the path of the picture. Agents cannot examine it, and the two machines do not have the same one. |

### Indirect light

Indirect light changes slowly in space, and a small error in it is not a hole. The engine keeps
the coarse volume of distances that it has (`mesh::sdf`) and fills it from the fields, not from
a mesh. This volume is the only data about the world that stays between frames. The ray of the
eye and the ray to the sun do not read it.

## 7. How the frame time holds

Without a store, the frame time depends on the fields in the picture. Three controls hold it:

1. **The work budget.** The compiler refuses a kind whose step costs too much (section 5). The
   budget comes from the target: the time for a pixel, divided by the steps that a ray takes.
   Phase 0 measures the steps.
2. **The drawn size.** If a frame is too long, the marcher draws fewer pixels in the next frame,
   and the upscale makes the full picture. The picture becomes softer. It does not become late
   or wrong.
3. **The report.** The gate records the work of each kind in each gate scene. A change that
   makes a kind more expensive shows there before it shows in a frame.

A smallest drawn size is a decision of the owner (section 13, decision 3).

## 8. Level of detail

### The first build has none

The first build asks the full field at each distance. The picture is correct: each ray hits the
true surface. Two faults increase with distance:

| Fault | Cause |
| --- | --- |
| A far pixel costs more than a near pixel | A wide footprint contains the full thing, thus all its parts are live. A leg costs approximately 400 operations for each sample from 0.6 m and approximately 1,900 from 100 m (old plan, section 20). |
| Far detail flickers | A ray samples one point of detail that is smaller than its pixel. The upscale needs a stable history, thus flicker becomes noise or ghosts. |

The gate scenes of today are metres across (`SCENE 13`, `14`, `10`). The faults are small there.
`SCENE 11` is 100 m across and is the first scene for the two checks.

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

A generator table is an option for the third method and for an expensive generator. It is not
the store of revision 1:

| Subject | The store (removed) | A generator table |
| --- | --- | --- |
| What it holds | Samples in 3 dimensions of the final surface | Samples in 1 or 2 dimensions of one generator |
| When it is made | In the frame, as the eye moves | At build, one time |
| It depends on the eye | Yes | No |
| It can be late | Yes | No |
| Its size | Approximately 220 MiB | Kilobytes to some megabytes |
| When the thing moves | Its samples become wrong | No change |
| Who sees it | The full engine | The kit and the compiler only |

Rules for generator tables:

- The compiler makes a table from the field of the generator. An author does not write one.
- The build proves the error of each table against its generator.
- A table has smoothed copies, thus a read at a footprint is a filtered read.
- A kit gets a table only where a count shows that its generator is too expensive or that a
  formula cannot smooth it.

## 9. The upscale and the delay

- The marcher draws a smaller picture with a different offset in the pixel each frame.
- The upscale (`mesh::tsr`) makes the full picture from that picture and from earlier frames.
- A judge compares the upscaled picture with a full-size picture of the reference
  (`engine::reference`). The gate holds the error, still and with a moving eye.

Improve the upscale in this order. Stop when the judge holds its target.

1. **The upscale of today**, judged.
2. **More rays where the upscale is not sure.** The marcher can ask the field at each point.
   Thus it sends more rays only to edges and to surfaces that the last frame did not see. It
   takes the cover of an edge from the distance at the hit. This is exact. It is not
   learned.
3. **A small network that the engine trains.** The network gives the weights that mix the
   history with the new frame. It does not make pixels. The reference makes its examples from
   the content of the game, thus the rights are clean. It runs as kernels of the engine on the
   GPU, at the drawn size. Its cost must be a measured part of the span.

**Rule of the owner: the upscale is the engine's own.** The engine does not use the upscale of
a platform (for example MetalFX) or the neural processor of a platform. This is true for the
game, for a measurement and for a comparison. The reference is the only thing that the upscale
is compared with.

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

**A body with joints is a decision of the owner (section 13, decision 4).** The two options are:

- **A. Rigid parts.** Each bone is a part in its own frame. A joint is a blend of two parts with
  a stated reach. The body is then a field of the same type as all other fields, and the
  engine has no special path for it.
- **B. Inverse map.** The ray moves from the world to the rest pose through the inverse of the
  pose. The compiler must derive a steepness bound for the map.

This plan recommends option A. A rigid frame keeps the steepness bound exact. Phase 4 measures
the two on the creature before the build.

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
commit message. Do the work on a branch. Do not merge to `main` before the gate passes.

### Phase 0: how far the pure marcher gets

Purpose: make the pure marcher good beside the engine of today, on the fields of today, and
record how far it is from the target. Do not remove code in this phase.

1. Measure the engine of today at 1280 x 832 on `SCENE 10`, `11`, `13`, `14`, `16` and their
   `VIEW 3`, `4`, `5`. Measure its upscale to 2560 x 1664 against the reference. Measure the
   time from an input to its light. These are the lines.
2. Make the plain marcher (section 6, step 0) as a second way to draw a scene: the ray of the
   eye and the ray to the sun, with no mesh and no kept samples. Do its first run at 320 x 180
   (`AGENTS.md`, rule 2).
3. Run it at 1280 x 832 on `SCENE 13 VIEW 3`, `SCENE 14`, `SCENE 10` and `SCENE 11`. Record the
   table of passes, the steps for each ray (a histogram), the work for each step, the work rate
   and the work for each pixel against distance. Record the subgroup sizes of the two machines.
4. Build steps 1 to 6 of section 6, one at a time, in their order. After each step, do the runs
   and the records of step 3 again. Check each step with the hole audit.
5. Calculate the bound: the counted work of the last build at the work rate of the resolve. This
   is the frame of the best possible marcher on the fields of today.
6. Judge the upscale of the marcher's picture from 1280 x 832 to 2560 x 1664 against the
   reference.
7. Make one comparison build with the kept samples first and then the field. It shows what a
   store gives.

Done when: this plan has the table of the steps, with the span after each one, and the owner
decides. The recommendations are:

- Continue with the pure marcher if its span is at the target, or if its bound is below the
  target and the table shows where the difference is.
- If it stops short, the owner decides on the first held-back method (section 6).
- Stop if the engine of today holds 33.3 ms at 1280 x 832 and the owner does not want the
  simpler design for its own value.

The span of step 3 will be large. It is the line for the steps, not the result.

### Phase 1: the contract in the compiler

1. Add the facts of section 5 that are absent: the smallest feature, the motion class, the work
   budget.
2. Make each absent fact a compiler error with the name of the part and its number.
3. Add the report of facts for each kind (`tools/wrela test game/world` prints it).
4. Repair each kind of the game that fails. The glass branch gets a finite steepness.
5. Make each kit state the ranges that the compiler cannot derive, with a test for each.
6. Set the first work budget from the steps that phase 0 measured.

Done when: each kind of the game compiles under the contract, and the report shows the source of
each fact. This phase is useful with or without the other phases.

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
3. Measure the two body options (section 10) on the creature. Build the one that the owner
   selects.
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
3. Set the marcher's size from the upscale judge and from the span.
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

## 13. Decisions of the owner

The owner made these decisions on 2026-11-29.

| # | Subject | Decision |
| --- | --- | --- |
| 1 | The target | 30 frames each second at 2560 x 1664 with an upscale, and the input delay in the gate |
| 2 | The store | No store: the marcher asks the field itself, if phase 0 shows that the pure marcher can hold the target |
| 3 | A frame that is too long | Draw fewer pixels. Phase 6 sets the smallest size from the upscale judge. |
| 4 | A body | Rigid parts with joint blends (option A, section 10), after the measurement of phase 4 |
| 5 | The mesh path | Remove it fully. Two methods are the fault that this plan repairs. |
| 6 | Level of detail | None in the first build. The two checks say when to add it. |
| 7 | The upscale | The engine's own. No upscale of a platform and no neural processor of a platform, for the game or for a comparison. |
| 8 | The marcher | Pure: one kernel asks the field of the world. Make it very good, then upscale. Boxes, trees and boxes with no march are held back (section 6). |
| 9 | Half floats | Not used. All kernels use `f32`. |

Decision 2 waits for the numbers of phase 0. Decision 4 waits for the numbers of phase 4.

## 14. Risks

| Risk | What we do |
| --- | --- |
| The field is too expensive to ask at each step. It was half of the tour. | Phase 0 measures it before the engine changes. Step 2 of section 6 makes a step cheaper. The last held-back method is the store of revision 1. |
| Rays wait for one another (0.33 T each second against 2.06) | Rounds of fixed steps and a list made with subgroup operations (section 6, step 5). Phase 0 records the work rate. |
| A method of the hardware works on one machine only | Section 6 permits only methods that the two machines have. The Radeon's gate checks each one. |
| The engine's own upscale is not as good as the upscale of a platform | The reference is the measure. Section 9 gives three steps, and the marcher can send more rays where the upscale is not sure. |
| The marcher costs more than the mesh on plain scenes | Phase 0, step 1 gives the line. The owner decides with that fact. |
| Rays at a grazing angle take many steps | The histogram of phase 0, then the longer steps and the coarse round (section 6, steps 3 and 4) |
| The pure marcher stops short of the target | Phase 0 shows it before the engine changes. The held-back methods of section 6 are in an order, and the owner decides on each. |
| The kernel of the world holds each kind, thus it is large | The skip of far parts (step 2). The work count of the kernel is in the report. |
| One expensive kind breaks the frame | The work budget refuses it at build. The drawn size holds the frame. |
| The kits of today do not have layers. To remove fine terms gave back a tenth of a leg at most. | Phase 7 changes a kit only when a check asks. The contract does not change. |
| A long view costs too much before phase 7 | The check of work against distance is in the gate from phase 5 |
| Bodies cost too much without a mesh | Phase 4 measures the two options before the mesh of moving kinds goes |
| The work is large, and the gate fails for a long time | Each phase ends on its own check. Phase 1 lands alone. |
| 30 frames each second makes the parry feel late | The input delay is a gated number. Phase 0 measures it on the engine of today. |

## 15. Work that is not in this plan

- The simulation of sand, heat and glass (`matter::thermal`, `matter::contact`). It stays.
- The solver of movement (`docs/plans/bodies-and-movement.md`). Only the method to draw a body
  changes.
- The server, the network and the rules of the game.
- A second target machine.

## 16. How to keep this plan

- Change this file in the same commit as the work that makes a line wrong.
- Put each measurement at the heading of its phase, with the commit, the machine and the size.
- When a phase ends, write what the plan tried and did not build, with the counts.
