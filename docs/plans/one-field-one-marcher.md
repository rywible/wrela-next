# Plan: one field, one store, one marcher

Status: draft (2026-11-29). The owner has not approved this plan. It records the discussion of
2026-11-29. If the owner approves it and phase 0 passes, it replaces the open work of
`docs/plans/build-time-engine-4d.md` (the old plan).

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
- **One representation in the frame.** A store of distance samples that the engine makes from
  the field.
- **One method to draw.** A marcher that sends each ray through the store.
- **One fallback.** The same marcher, on the field itself.
- **One frame target.** 30 frames each second on the M4 at its full display, with an upscale.

The promise to an author is: "If your kind compiles, the engine draws it correctly and in the
frame time. If the compiler cannot make it fast, the compiler tells you the cause."

### Why we change

| Fact | Source |
| --- | --- |
| Five passes ask the author's field at each pixel or cell of each frame. They are 69% of the work of a frame of `SCENE 13 VIEW 3`. | Old plan, section 20 |
| The exact pass does its work at 0.33 T each second. The resolve does its work at 2.06 T each second. Rays of different lengths wait for one another. | Old plan, section 20 |
| Kept samples changed the exact pass of `SCENE 14` from 8.53 ms to 1.17 ms. A ray through samples is much cheaper than a ray through the field. | Old plan, section 20 |
| The mesh of the moving things of `SCENE 10` costs 7.25 ms before it draws a triangle (the schedule floor). | Old plan, section 17 |
| The mesh has open faults: seam folds, crease folds, and an outline watch that costs 3.65 ms on the tour. | Old plan, sections 1 and 20 |
| The image of the game has sand as a volume and glass that refracts. A marcher draws these with the rays that it has. A mesh does not. | `AGENTS.md` |

### What this plan does not promise

No method removes these limits. The contract (section 5) makes each one a compiler error or a
stated fact:

- A field with no finite bound on its steepness. The glass branch is one today.
- Detail smaller than a pixel. The engine must filter it. A ray cannot find it.
- A feature thinner than the distance between two samples. The store can miss it. A check finds
  each such block and sends its cell to the field.

## 2. Targets

| Subject | Today | This plan |
| --- | --- | --- |
| Frame time on the M4 | 16.6 ms | 33.3 ms |
| Size of the picture | 1920 x 1080 | 2560 x 1664 (the display of the M4) |
| Size that the marcher draws | 1920 x 1080 | 1280 x 832 at the start. Phase 7 sets it from measurements. |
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
| Contract | The facts that a kind must give before it compiles (section 5) |
| Fact | One number or one bound about a field, which the compiler derives or a kit states |
| Block | The distance samples of one box of the world, on a lattice of one class |
| Class | The size of the lattice of a block: 4, 8 or 16 intervals across today |
| Store | The memory of fixed size on the GPU that holds the blocks |
| Producer | The engine part that asks a field for samples and writes a block |
| Marcher | The engine part that moves a ray in proven steps until it hits a surface |
| Late block | A block that a ray wants and that the store does not have yet |
| Upscale | The pass that makes the full picture from the smaller picture and from earlier frames |
| Span | The time on the GPU clock from the start of the first pass of a frame to the end of its last pass |
| Judge | A check that compares the fast answer with the answer of the field |

## 4. Architecture

### The layers

```
 GAME        game/              A kind says what a thing is.
   |                            It uses kits. It does not know the engine.
   v
 KITS        lib/kit, ...       Lathe, carving, board, terrain, body.
   |                            Each is a field. Each states the proofs that
   |                            the compiler cannot derive.
   v
 FIELD       lib/std/field      The one abstraction: distance, channels,
   |                            and the facts of the contract.
   v
 TOOLCHAIN   toolchain/         Derives the facts. Counts the cost.
   |                            Refuses a kind that fails the contract.
   |                            Makes the kernels of each kind.
   v
 ENGINE      lib/engine         Draws all kinds by one method (below).
```

The dependencies point down. The toolchain knows fields and functions. It does not know the
passes of the engine or the kinds of the game.

### The engine in one frame

```
                 facts and kernels (from the build)
                              |
     +------------------------+------------------------+
     |                                                 |
     v                                                 v
 PRODUCER  --- writes blocks --->  STORE  --- read by --->  MARCHER
 asks the field,                  fixed size,              one method for:
 a fixed quantity                 keys in the world        - the ray of the eye
 of work each frame               or in the frame          - the ray to the sun
     ^                            of a rigid kind          - indirect light
     |                                                     - channels at a hit
     |        wants (blocks that rays did not find)            |
     +---------------------------------------------------------+
                                                               |
                                                               v
                                          LIGHT  -->  UPSCALE  -->  DISPLAY
                                                    1280 x 832     2560 x 1664

 JUDGES and REFERENCE: read the field only. They do not read the store.
```

The steps of a frame:

1. The simulation gives the state of each kind (its place, its pose, its parameters).
2. The engine makes the list of boxes that the eye can see, from the bounds of the kinds.
3. The marcher sends the ray of each pixel through the blocks of the store.
4. If a ray wants a block that the store does not have, the engine records the want. The ray
   then uses the fallback (section 7).
5. The producer makes the wanted blocks. It does a fixed quantity of work each frame.
6. The marcher sends the other rays (sun, indirect light) and reads the channels at each hit.
7. The light passes make the colour of each drawn pixel.
8. The upscale makes the full picture.

### The parts, and the code that each starts from

| Part | Its job | It starts from |
| --- | --- | --- |
| Contract | Makes each kind give its facts | `std::field` (`Surface`, `Field`), `toolchain/ir/src/derive` |
| Cost count | Gives the work of one step of a kind | `--tally`, `toolchain/ir/src/work.rs`, `tools/cost` |
| Producer | Samples a field into a block and checks the block | `mesh::kept` (`keep_check`) |
| Store | Holds the blocks, lets the oldest go | `mesh::kept` (classes, segments) |
| Marcher | Finds the hit of a ray | `proof::solve_ray_lipschitz_grad`, `shade::kept_box_hit_fs`, `shade::exact_box_hit_fs` |
| Upscale | Makes the full picture | `mesh::tsr` |
| Judges | Compare the store with the field | `MeshSight::judge_kept`, `judge::audit`, `engine::reference` |

### What the engine removes

When the marcher draws all pixels, the engine removes the mesh path in the same change
(`AGENTS.md`: "When a new method lands, remove the old method in the same change"):

- Dual contouring, its seams and its 2:1 balance (`mesh::dc`, `mesh::emit`, `mesh::extract`).
- The pool of mesh bricks and its judge (`mesh::pool`, `judge::pool`).
- The outline and its watch (`mesh::outline`).
- The visibility buffer of triangles (`mesh::visbuf`).
- The posed and skinned vertex buffers.
- The certificates that prove a mesh only (`matter::certify`). The bounds that the marcher uses
  stay.

Phase 3 makes the exact list. The hole audit stays: it then judges the marcher.

## 5. The contract of a field

A kind compiles only if the compiler has each fact below. The compiler derives a fact from the
code of the field where it can. A kit states a fact where the derivation is weak, and a test
holds the statement to the field.

| Fact | The engine uses it for | If the fact is absent |
| --- | --- | --- |
| A finite bound on the steepness (`lipschitz`) | The length of a safe step | Compiler error |
| A box that contains the surface (`bound`) | The list of boxes, the cull | Compiler error |
| A range of the distance over a box (`interval`) | An empty box costs no rays. A box prunes the field to its live parts. | Compiler error if the range is not finite. A report if it is wide. |
| The smallest feature, in metres | The class of a block. The filter for detail smaller than a pixel. | Compiler error |
| The motion class: still, rigid, or parameters in a box | The key of a block, and how long a block stays correct | The compiler uses "changes each frame" and reports the cost |
| The work of one step, counted | The budget of the producer and of the fallback | Compiler error above the budget. The error names the part and its work. |
| The channels apart from the distance, with their own smallest feature | The store of channels | The engine asks the field at each hit and reports the cost |

Rules for the contract:

- An author does not write these facts for a kind that a kit makes. The kit and the compiler
  give them.
- A report shows each fact of each kind, with the part that sets it. An author reads the report
  to find the expensive part.
- A budget is a count of work, not a time. Thus each machine makes the same build.
- The toolchain adds only general checks. It does not know a lathe or a table.

## 6. The marcher

The marcher is one kernel family for all kinds and all rays. "Really good" means these five
properties. Each has a count that proves it.

| Property | Method | Its number |
| --- | --- | --- |
| A step is safe | A step is the distance divided by the steepness of the block (`HEAD_SLOPE`) or of the field | Holes in the audit: 0 |
| Rays do not wait for one another | The kernel makes a list of the rays that are not done after N steps, then continues only those | Work each second of the pass against the peak of the GPU |
| Rays skip empty space | One range query for a tile of pixels gives a start that is safe for each of its rays | Steps for each ray, by histogram |
| Rays start near the answer | A ray starts at the depth of the last frame less a proven margin, where a proof holds | Steps for each ray, moving eye against still eye |
| A far thing costs less | A ray stops when its step is smaller than its pixel. A far box uses a coarser class. | Work for each pixel against distance |

Rules for the marcher:

- A ray that has no more steps is a hit, not a miss. An extra surface is a smaller fault than a
  hole.
- A ray through glass or sand continues with the same kernel. Refraction and volumes are not
  special passes.
- Each published method that lands gets a line in `docs/citations.md`.
- Each dispatch stays below 50 ms (`AGENTS.md`, rule 2). The list of rays that are not done makes
  this bound a count.

## 7. The store and the producer

- The store has a fixed size. It holds blocks of three classes today (approximately 220 MiB).
- The key of a block of a still kind is its box in the world.
- The key of a block of a rigid kind is its box in the frame of the kind. Thus a kind that moves
  keeps its blocks.
- The producer checks each block against its field when it makes the block (`keep_check`). A
  block that is not correct to an eighth of a pixel goes to the next finer class. After the
  finest class, the cell goes to the field.
- The store lets the oldest blocks go when it is full.
- The producer does a fixed quantity of work each frame.

**The fallback for a late block is a decision of the owner (section 12, decision 2).** The two
options are:

| Option | Frame time | Picture |
| --- | --- | --- |
| A. March the field in the frame | Not fixed. A kind with an expensive field can break the target. | Always correct |
| B. Draw the coarser block until the fine block is there | Fixed | Coarser for some frames. The old plan measured 0.16% to 0.29% of pixels different by more than 8/255 on the close view of the carving. |

This plan recommends option B, with the count of late pixels in the gate. Option B is the only
option that keeps the promise of section 1 for all fields.

## 8. Motion

| Motion class | Example | What the engine does |
| --- | --- | --- |
| Still | A table, a wall | Blocks in the world. They stay until the store lets them go. |
| Rigid | A thrown stone, a piece of glass | Blocks in the frame of the kind. The ray moves into that frame. |
| Parameters in a box | The ward and its pulse | Blocks stay correct while the parameters stay in a proven box |
| Deform | A body with joints | **A decision of the owner (section 12, decision 3)** |

For a body, the two options are:

- **A. Rigid parts.** Each bone is a rigid kind. A joint is a blend of two parts in a small
  region. The marcher asks the field only in the joint regions.
- **B. Inverse map.** The ray moves from the world to the rest pose through the inverse of the
  pose. The compiler must derive a steepness bound for the map.

This plan recommends option A. It uses the rigid path, and it agrees with one declaration for
each body (`docs/plans/bodies-and-movement.md`). Phase 5 measures the two before the build.

## 9. The upscale and the delay

- The marcher draws a smaller picture with a different offset in the pixel each frame.
- The upscale (`mesh::tsr`) makes the full picture from that picture and from earlier frames.
- A judge compares the upscaled picture with a full-size picture of the reference
  (`engine::reference`). The gate holds the error, still and with a moving eye.
- The simulation takes inputs at its own rate, not at the rate of the picture.
- A tool measures the time from an input to the change on the display. The gate holds it.

## 10. The checks and the gate

Each check is a number in `tools/gate.json`.

| Check | It holds |
| --- | --- |
| Hole audit | The marcher finds each surface that the field has (0 holes) |
| Store judge | For each pixel, the hit through the store against the hit through the field: misses, extras, distance in pixels, angle of the normal |
| Field work in a frame | The work that a frame does in kernels that ask a field. Target: only the work of the producer. |
| Source of each pixel | The share of pixels from the store, from a coarser block (late), and from the field |
| Late blocks | The largest count of frames that a block stays late, at the fastest speed of the game |
| Upscale judge | The error of the upscaled picture against the reference |
| Input delay | The time from an input to its light |
| Span | 33.3 ms or less on the M4 at 2560 x 1664, still, with a walk and with a turn |
| Contract report | Each kind of the game compiles, and each fact has its source |

The judges and the reference read the field only. They do not read the store.

## 11. Phases

Follow `AGENTS.md` in each phase. Do the first run of new GPU work at a small size with
`tools/gpu DIR --size 320x180 --frames 2 --timestamps --serial`. Put the measurements in the
commit message. Do the work on a branch. Do not merge to `main` before the gate passes.

### Phase 0: measure before the build

Purpose: decide with numbers if the design can hold the target. Do not remove code in this phase.

1. Measure the engine of today at 1280 x 832 on `SCENE 10`, `13`, `14`, `16` and their `VIEW 3`,
   `4`, `5`. This is the line that the new design must be better than, in time or in simplicity.
2. Make a build that draws each pixel through the marcher: kept samples first, then the field.
   Use the solvers that are there. Do not tune it.
3. Run it at 1280 x 832 on `SCENE 13 VIEW 3`, `SCENE 14` and `SCENE 10`. Include the ray of the
   eye and the ray to the sun. Record the table of passes.
4. Record the steps for each ray (a histogram), the work each second of each pass, the source of
   each pixel and the size of the store.
5. Make the two bound builds: one with a cheap field (the best possible store), and a count of
   the frame at the work rate of the resolve (the best possible marcher).
6. Measure the upscale of today from 1280 x 832 to 2560 x 1664 against the reference.
7. Measure the time from an input to its light on the engine of today.

Done when: this plan records these numbers, and the owner decides to continue,
to change the plan, or to stop. Continue only if the bound of step 5 is below 33.3 ms with the
light passes included. The measured span of step 3 says how far the work is from the target.

### Phase 1: the contract in the compiler

1. Add the facts of section 5 that are absent: the smallest feature, the motion class, the
   budget of work.
2. Make each absent fact a compiler error with the name of the part and its number.
3. Add the report of facts for each kind (`tools/wrela test game/world` prints it).
4. Repair each kind of the game that fails. The glass branch gets a finite steepness.
5. Make each kit state the ranges that the compiler cannot derive, with a test for each.

Done when: each kind of the game compiles under the contract, and the report shows the source of
each fact. This phase is useful with or without the other phases.

### Phase 2: the store holds all that the eye sees

1. Give blocks to all cells near a surface, not only to exact cells.
2. Add the key in the frame of a rigid kind.
3. Add the wants list and the budget of the producer.
4. Build the fallback that the owner selected (section 7).
5. Extend the store judge to all pixels.

Done when: the store judge holds on each gate scene, and the count of late blocks is in the gate.

### Phase 3: the marcher draws the eye's rays

1. Draw each pixel of the still kinds through the marcher.
2. Remove the mesh path of the still kinds in the same change. Write the exact list first.
3. Point the hole audit at the marcher.

Done when: the audit and the store judge pass on the two machines, and the mesh of the still
kinds is not in the repository.

### Phase 4: all queries go through the store

1. The ray to the sun reads the store.
2. Indirect light reads the store.
3. The channels at a hit come from a store of channels.
4. Remove the outline watch and each pass that asks a field in the frame.

Done when: the field work in a frame is only the work of the producer, and the gate holds that
count.

### Phase 5: motion

1. Draw the rigid kinds through their frames.
2. Draw the kinds with parameters in a box.
3. Measure the two body options (section 8) on the creature. Build the one that the owner
   selects.
4. Remove the mesh path of the moving kinds, with the posed and skinned buffers.

Done when: no kind uses a mesh, and the moving audit passes on the two machines.

### Phase 6: the speed of the marcher

Build the properties of section 6 in the order that the table of passes gives, largest first.
For each one, record the number of its row before and after.

Done when: each gate scene is at or below 33.3 ms on the M4 at the marcher's size, still, with a
walk and with a turn.

### Phase 7: the full display

1. Set the marcher's size from the measurements of the upscale judge and of the span.
2. Add the upscale judge and the input delay to the gate.
3. Change the targets in `tools/gate.json`, in `tools/gate` and in `AGENTS.md` (rule 5 names
   1080p).

Done when: `tools/gate --full` passes on the two machines, with each scene at or below 33.3 ms
on the M4 at 2560 x 1664.

## 12. Decisions of the owner

| # | Decision | Recommendation |
| --- | --- | --- |
| 1 | The target: 30 frames each second at 2560 x 1664 with an upscale | Yes, with the input delay in the gate |
| 2 | The fallback for a late block: the field in the frame, or the coarser block | The coarser block (option B, section 7) |
| 3 | A body: rigid parts with joint blends, or an inverse map | Rigid parts (option A, section 8), after the measurement of phase 5 |
| 4 | The mesh path: remove it fully, or keep it for some kinds | Remove it fully. Two methods are the fault that this plan repairs. |
| 5 | The smallest size that the marcher can draw | Set it in phase 7 from the upscale judge |

Decisions 1 and 2 are necessary before phase 2. Decision 3 is necessary before phase 5.

## 13. Risks

| Risk | What we do |
| --- | --- |
| The marcher costs more than the mesh on plain scenes. The eye pass draws 1,000,000 triangles in 1.0 ms today. | Phase 0, step 1 gives the line. If the mesh at 1280 x 832 already holds 33.3 ms, the only reason to change is simplicity, and the owner decides with that fact. |
| Rays at a grazing angle take many steps | The histogram of phase 0, then the tile query of section 6 |
| The store is too small for a close view at the full display | Phase 0 records its size. The classes follow the pixel, thus a smaller drawn picture needs fewer samples. |
| A sample of 8 bits rounds a sharp edge | The producer's check sends the cell to a finer class or to the field. The store judge counts it. |
| Bodies cost too much without a mesh | Phase 5 measures the two options before the mesh of moving kinds goes |
| The work is large, and the gate fails for a long time | Each phase ends on its own check. Phase 1 lands alone. |
| 30 frames each second makes the parry feel late | The input delay is a gated number from phase 7. Measure it on the engine of today in phase 0 also. |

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
