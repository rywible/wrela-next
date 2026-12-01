# Plan: the samples engine

Status: the owner directs this plan. The work stopped on 2026-11-30 at the owner's request
(section 13 says where, and what is left). Phases 1, 3, 4, 6, 7, 8, 9 and 11 are done. Phases 2,
5 and 10 are built, with items open. Each item of phase 12 is done, with items open. Each
section lists its open items. Five targets of section 2 do not hold yet (section 13).

This plan uses Simplified Technical English. A sentence gives one instruction or one fact.

This plan says what to build and when each part is complete. It does not record what the engine
was, and it does not compare two engines. The commit messages hold the measurements
(`AGENTS.md`).

## 1. Purpose

The engine has one method to draw. It draws each frame from samples of the fields.

- An author gives the world as fields.
- The engine keeps samples of each field's distances and substances in bricks.
- Each ray of a frame reads the bricks. It does not run the code of a field that is above the
  work budget.
- A field that is cheap, or that changes fully each frame, stays a field.

The promise to an author is: "If your kind compiles, the engine draws it correctly. The compiler
counts its cost. If the cost is too high, the compiler tells you the part that causes it."

This plan does not promise these things:

- **A picture with zero error.** The promise is a stated error against the field. Judges
  measure it.
- **Detail that is fully there in the first frame of a new view.** Late detail is soft for a
  small number of frames. Section 2 gives the limit.

## 2. Targets

All work and all targets of this plan are on the M4. This plan uses no other machine.

### The frame

| Subject | Target |
| --- | --- |
| Frame time | 33.3 ms or less, still and moving |
| Size of the picture | 2560 x 1664 |
| Size that the engine draws | 1280 x 832. Phase 11 sets it from measurements. |

### The budget of one frame at the drawn size

| Part of the frame | Limit |
| --- | --- |
| The eye's rays | 6.0 ms |
| The rays to the sun and to the other lights | 4.5 ms |
| Light at the surface (sky light, substances) | 2.5 ms |
| Indirect light | 3.0 ms |
| Things that stay fields, and media | 3.0 ms |
| What the frame saw, the lists, the grid of near things | 1.5 ms |
| The bake of new bricks | 4.0 ms |
| The upscale | 2.5 ms |
| Margin | 6.3 ms |
| Total | 33.3 ms |

### The picture

The judge compares the picture from samples with the picture from the field, on each pixel.

| Subject | Target |
| --- | --- |
| Holes and extras | 0 and 0 |
| Hits more than half a pixel from the surface | 1.5% or less |
| Facing error, mean | 1.5 degrees or less |
| Colours more than 8/255 apart | 9.5% or less. After phase 8: 4% or less. |
| Pixels that change in one frame when a level changes | 0.05% or less |

### Lateness and memory

| Subject | Target |
| --- | --- |
| Longest run of frames with more than 0.1% of pixels more than one level coarse | 10 frames or less while the eye walks |
| Memory of the store | 2 GiB or less |
| Bricks that the store refuses | 0 |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Field | A function of a point: a distance and a substance |
| Kind | A field in its own frame. The engine bakes its bricks one time. |
| Instance | A kind that is put in the world by a turn and a move |
| Brick | A cube of samples of one kind at one level: 8 cells on each side |
| Level | The size of a voxel. Each level is two times the size of the level below it. |
| Store | The memory that holds the bricks, and the index that finds them |
| Tree of a kind | A small tree, made at build, that says what each part of the kind's box is (the engine's `march::survey`) |
| Node | One part of the tree of a kind: empty, solid, a plane, or samples |
| Box | The box of a brick. The rasterizer draws it for the eye's rays. |
| Marcher | The pass that sends a ray through a field's code |
| Judge | A check that compares a picture with the field, in numbers |

## 4. The engine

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

### The rules

- A brick is a pure function of its kind, its level and its place. The engine does not change a
  brick. It makes a new brick.
- A brick that is not there is read from a coarser level. The tree of a kind is always there.
  Thus each read has an answer.
- One queue fills the store. It fills the coarse levels first.
- A point is read from two levels, blended by the size of the pixel there.
- The compiler cuts each field's tree by its work. A part above the work budget is read from
  samples. An operator above the cut stays code.
- The judges and the reference read the field only.
- The engine has one path. No setting selects a method to draw.

### The contract of a field

An author can draw each thing. The contract makes each thing say what it is.

- A field gives its shape: a distance, its bounds and its steepness.
- A field gives its matter. Each part of a field has a material and a finish. A thing that is
  not matter (a bolt, a ward, a glow) says that it is not matter.
- A material says what the part physically is. It is a set of constants with units. It does
  not change from point to point.
- A finish says how the surface looks. It can change from point to point.
- A kit gives materials with real values. Each value has its source in `docs/citations.md`. An
  author who uses a kit's material writes no physical number.
- A material that an author makes must give each attribute that the contract has. An absent
  attribute is a compiler error.

One rule holds the contract small: **an attribute is in the contract only if the compiler or a
pass reads it.** Add an attribute in the same change as its first reader and its check.

| Attribute | Its reader | Phase |
| --- | --- | --- |
| Density | The compiler calculates the mass, the centre and the inertia of each kind | 2 |
| Opaque or not (from the index of refraction and the absorption) | The store keeps no interior for an opaque kind. Glass gets the path of refracted light. | 8 |
| Emissivity | The light pass makes the glow from the temperature | 10 |
| The temperature it changes at (a melt point; or where it boils, chars or breaks down first), heat capacity, thermal conductivity | The engine cools a hot thing (`matter::thermal::cooled`: its heat conducted through it, given off as light and to the air), and holds a material to the strongest source of heat (`changed_depth`); the parry's glass cools by it from the sand's melt | 12 (done) |
| Brittle or not, fracture toughness, Young's modulus | The engine works out the size of a fragment (`fragment_size`), and the compiler cuts a thing into fragments of it at build | 12 (done) |
| Electrical conductivity | The path of a bolt. Not in the contract: no reader is built (phase 12, open) | 12 |

### The layers

The three layers of `AGENTS.md` do not change. A game file gives the world as fields. A game
file does not name a brick, a kind's box or an instance. The engine finds them.

## 5. Rules for each phase

Obey `AGENTS.md` in each phase. These rules are added:

- Start each phase with its check. If the check is not there, build the check first.
- Put each new number in `tools/gate.json` in the phase that makes it.
- Put the measurements in the commit message. Do not put them in this file.
- If a phase does not get to its target, find the cause and use a different method. If the
  target is wrong, tell the owner how far the work is from it. The owner decides.
- Do not keep a second path, a switch or a copy of removed code in the tree. Git keeps what was
  removed.

## 6. The phases

### Phase 1: one engine

Done on 2026-11-29. The tree holds the samples engine only, each scene is drawn through one
path, and `tools/gate --full` passes on the M4.

### Phase 2: the engine finds the kinds

Steps 1 to 12 are built (2026-11-30). The engine takes the kinds and the instances from the world
(`World::each`, `Surface::unplaced`, `Surface::placement`), finds each kind's box from the field's
own box and ranges (`Bound`'s box, `matter::extent`), bakes each brick from its kind's field
alone, and weighs each kind from the contract of matter (`std::field::Material`, `Physical`,
`kit::materials`, `matter::mass`). The gate's `kinds` and `still` steps hold it.

These do not yet hold. Each is the work of a later phase:

- The judge of SCENE 13 `VIEW` 2 (the book, 60 cm off): colours more than 8/255 apart 21.7%
  against 9.5%. The colours that differ are the table top's oak grain, a finish finer than the
  substances' samples. Phase 8 runs the finish as code at a hit.
- The passes of the frame went from 14.3 ms to about 17.9 ms: the reads through several
  instances (the sun's rays, the light, the boxes), and the bricks that the asks along an
  outline bring. Phases 4 and 5 hold the passes to the budget.
- The mass, the centre and the inertia are integrated on the GPU when the engine finds a kind,
  not by the compiler at build. No solver of movement is built; `Sight::inertial` gives them.

### Phase 3: the tree of each kind, made at build

Goal: each kind has its own coarse data in its own frame. Thus an instance can move.

1. For each kind, make a tree over its box at build, on the CPU. A node is one of these: empty,
   solid, a plane, or samples.
2. Make the decision for each node by proof (`Surface::slope_affine`), not by samples. A node
   that the proof cannot decide is a samples node.
3. Split a node only where it is not one of the first three. A wall in the open is one node.
4. Keep the tree as a small grid for each kind. One read says what a point's node is.
5. Bake the coarsest level of each samples node when the kind loads. The store does not remove
   these bricks.
6. Make each reader read the tree: the boxes, the rays to the lights, what the frame saw, and
   the marcher's read.
7. Draw a plane node as a plane. A pixel on a plane is one intersection.
8. Remove the dense grids in world space.
9. Measure the load time of each scene. Section 9 has the decision about a file on disk.

Done when: no pass reads a grid in world space, an instance that turns and moves each frame
passes the judge, and the gate passes.

Done on 2026-11-30. Each kind has its tree (`engine::march::survey`), made on the CPU when the
engine finds the kind. A cell that the proof cannot decide is split into its own grid of 4 cells
on each side. An empty node also keeps the plane under its distances and the box of the empty
node it was cut from. The store bakes the coarsest brick of each samples cell when the kind
loads. The boxes, the rays to the sun, what the frame saw and the marcher's read all read the
trees. The dense grids in world space are gone. SCENE 13 `VIEW` 7 turns and moves a table each
frame, and the gate's `still` step judges it.

The load time of each scene on the M4 (the engine finds the kinds, makes their trees and bakes
their coarsest bricks): SCENE 0, 4, 9 and 15 under 0.4 s, SCENE 13 1.0 s, SCENE 14 1.2 s,
SCENE 10 and 16 2.1 s, SCENE 8 6.0 s, SCENE 11 6.3 s, SCENE 1 8.9 s. The tree of a kind with
an expensive field takes most of it (SCENE 1: 8.8 s for 740,000 boxes asked).

These do not yet hold:

- Five scenes load in more than 2 seconds. Section 9 makes a file on disk necessary there: keep
  each kind's tree under its identity, and make the tree again only for a new kind. The host
  has no file for a client yet. A faster tree (decided on the GPU) is the other method.
- The passes went from 17.8 ms to 25.8 ms (the boxes 9.0, the sun 9.0, the light 3.7) and the
  tour's span from 22.5 to 23.7 ms. The trees answer where the dense grids did, and each read
  asks up to three instances. Phases 4 and 5 hold them to the budget.

### Phase 4: instances through the grid of near things

Done on 2026-11-30.

### Phase 5: the time and the lateness of the still scenes

Goal: the still scenes are inside the budget of section 2, and late detail is short.

Do these steps in the order of the measured cost. Stop when the targets hold.

1. Measure each pass on the tour.
2. Ask for bricks before the eye needs them: one level finer than the pixel asks, where the
   eye moves toward a surface.
3. Set the bricks of each frame from the time that the frame has left, not from a fixed number.
4. Decrease the cost of the boxes. Examine the boxes that a pixel marches and does not keep.
5. Decrease the cost of the rays to the sun. Examine the steps of a ray near its own surface.
6. Make sure that no box of the store's space is baked two times.
7. Make a run of the store the same each time. The bricks that it bakes differ between two
   runs of one build, because two asks that meet in the list are kept by the order of their
   writes. The judge's numbers differ with them, and the gate gives each mark room for it.

Done when, on the M4 at 1280 x 832, on each still scene:

| Check | Target |
| --- | --- |
| The eye's rays, the rays to the sun and the light at the surface | 13 ms or less together |
| The bake, on the tour | 4 ms or less |
| The longest late run, on the tour | 10 frames or less |
| The judge | The targets of section 2 |

Built on 2026-11-30. The eye's rays, the rays to the sun and the light at the surface take 3.6 to
10.7 ms together on the still scenes. The marcher marches no pixel of a still scene: every
surface of the store's matter is in a box or a plane node. A pixel asks a voxel of a pixel
(`march::sight::BIAS`). The boxes give the light each pixel's substance. A ray toward the sun
keeps the last frame's answer where its surface was seen then and nothing has moved, and an
instance's cells keep their clearance toward the sun. The store bakes 3,072 bricks a frame. The
bake takes 3.9 ms a frame on the tour (its median, in the gate).

These do not yet hold:

- The longest late run on the tour is 14 frames against 10. Asking for the level a pixel asks
  at once made the boxes cost 11.7 ms where 6.8 (a coarse brick's parts are left out only where
  bricks a level finer answer them), and asking a level ahead where the eye comes toward a
  surface flooded the store's queue (63 frames).
- The colours of the book's view are 17.4% apart against 9.5%: the oak's grain is finer than the
  substances' samples. Phase 8 runs the finish as code at a hit.

### Phase 6: bodies

Done on 2026-11-30. A body is its parts, each a kind placed by its own bone, joined smoothly
(`matter::world::Joined`; many alike, `JoinedMany`). A part's survey keeps samples within its
join's reach. The boxes draw each part's own surface; a second pass draws again the bricks a
partner may join, each partner read through its brick there (`store::joined_fs`). The grids of
near things and of the sun's shadows list a body once. The creature of every scene is a body
drawn from samples, and the marcher's crowd is gone. The gate's `bodies` step judges SCENE 18 in
five poses and holds the spans of SCENE 0 and SCENE 11.

The citadel's far wall, drawn off the field's surface at the end of this phase, holds the targets
after phase 9.

### Phase 7: the things that stay fields

Done on 2026-11-30. A frame of still things beside things that stay fields
(`march::sight::Sight::draw_beside`) draws the store's boxes and a swarm's grains
(`march::grains`: moved on the GPU against the store's samples, drawn as spheres), then marches
the eye's rays through the fields alone, each no farther than the surface drawn first. The rays
toward the sun go through the store and, apart, through the fields' boxes; the light takes the
less of the two, and a medium along each eye's ray (`through_medium`). A height is a thing as a
field (`matter::height::HeightField`). A field's work is held to its budget by the compiler
(`@budget`, E0710). The parry (SCENE 16) holds 12.7 ms a frame with its bolt, its veil of sand,
its branch of glass and its pieces; the arena (SCENE 10) draws its mist, its sea and its 16,384
grains.

These do not yet hold:

- SCENE 10 takes 36.6 ms a frame: the rays toward the low sun from its sea and through its
  fields (the store's 4.8 ms, the marcher's 7.6). A height's ray toward the sun asked of its
  height alone is the next method.
- What of the sun matter hides from a step of a medium is not asked: a mist in a shadow is lit
  (phase 10).

### Phase 8: substances at the fineness of a pixel

Done on 2026-11-30. Each pixel the store draws says its instance (`MarchSight::which`); a pass a
kind works out its finish as code at the pixel's point (`store::finish_fs`), where the finish's
work is the most or less (`FINISH_WORK_MOST`) and not alike over the kind's box, and keeps the last
frame's finish where the point is the same instance's within half a pixel (an eighth of the
pixels afresh each frame). A plane node may carry a pattern where its kind's finish is worked out
so; a kind that may let light into its matter (`FieldFacts::may_transmit`, proven at build) keeps
samples inside it, for the light's path through it. The judge's view's colours more than 8/255
apart are 3.56% (7.18% before), the book's 2.88% (17.4%); the light and the finishes take 1.9 ms
a frame on the still view.

This does not yet hold:

- SCENE 13 `VIEW` 6 and 7 (a second table, turned and moving) have 5.3% and 5.4% of their
  colours more than 8/255 apart: the moving table's finish is worked out afresh each frame, and
  the turned table's grain is the finest the view holds.

### Phase 9: thin things, far things and turned frames

Done on 2026-11-30. The judge of flicker (`judge::flicker`) counts each pixel's change from frame
to frame in the picture from samples against the picture from the field; the gate's `far` step
holds it, and the passes at 100 m and at 30 m, on SCENE 1 VIEW 1 (the stack, the eye coming from
100 m to 30 m): 0.0013% of the pixels change over 8/255 in the samples' picture alone a frame. A
ray stops within half its footprint of a surface, in the samples as in the field, so a thin thing
stays a pixel wide: SCENE 19's staves, 2 mm to 128 mm round from 61 m, are all drawn, with no
hole. The turned table (SCENE 13 VIEW 7) has a facing 0.67 degrees off. The citadel's far wall
(phase 6) is now within the targets: the citadel alone has 0.65% of hits over half a pixel off
and a facing 0.19 degrees off.

This does not yet hold:

- Step 4, the crease. A crease is rounded over a voxel, and its faces' band along the edge is a
  pixel wide on the long view (SCENE 19: a facing 1.8 degrees off, most of it there and on the
  staves under a pixel). A crease built from its cell's corners' tangent planes (their greatest
  at a convex crease, their least at a hollow one) cost the boxes 2.9 ms (7.75 to 10.68 ms on the
  judge's view) for 0.02% of the hits, and was not kept. Near a crease the corners' slopes are
  themselves blended; the field's own hit, within half a pixel outside an edge, faces between
  its parts too.

### Phase 10: light

Built on 2026-11-30. A substance states its temperature and its emissivity, and gives off its
emissivity times a black body's light at its temperature (`matter::thermal::glow`), in the
engine's unit of light (a radiance of 1 is 33,000 cd/m²); no hot thing sets its glow by hand. Each
thing that gives off light is a light the engine finds (`march::lights`: a still kind's summed by
the store when it is found, a moving thing's each frame), shadowed by a cube of rays it casts
through the store's samples; a candle's flame (`world::candle`, soot at 1,650 K) is 1.03 cd by its
own physics and lights SCENE 14 VIEW 1. Light from the world round each surface is read from
probes on two grids round the eye (`march::probes`), 3.0 ms a frame with their reading. The judge
of light (`judge::light`, the gate's `light` step) holds the engine's picture to the reference's:
the stage by day 1.84% of pixels over 8/255 apart by all the light (5.59% without the probes; the
reference's own noise 0.33%), 1.09% by the sun and the open sky alone.

These do not yet hold:

- The reference cannot draw the scene with a candle or the scene of the parry: their fields are
  over a pipeline's weight (the study's 397,049 against 300,000), and a path that never seeks out
  a small glow does not settle on a flame. The lights are judged on a block of hot iron instead
  (SCENE 19 VIEW 2): 40.6% of pixels over 8/255 apart against the reference's own 20.7%. A light
  is a ball at its middle; near a large hot thing (and under a face that lies on the ground) that
  is not its light.
- A light's shadow does not take things that stay fields (the bolt's light passes the creature's
  wand); the probes' rays do not either.

### Phase 11: the upscale and the full display

Done on 2026-11-30. The engine draws 1280 x 832 and its upscale makes 2560 x 1664 (the scenes'
`SCALE`, 2, from these measures). A drawn view says how many of the screen's pixels its own are
across (`picture::eye::View::across`): a ray stops within the screen pixel's footprint, so detail
the screen shows is kept, while the store's bricks are as fine as the drawn pixel needs. Each
instance's motion moves the upscale's history (`store::Store::motions`). The judge of the upscale
(`tools/upscale`, the gate's `upscale` step) holds the upscaled picture to the screen-size one: a
still view 1.68% of pixels over 8/255 apart from the screen-size picture supersampled (8.0% before
the footprint), the eye running 3.27%, turning 0.81%, a table turning and moving 5.45%. At 2560 x
1664 the tour (a walk) takes 25.8 ms a frame, 1,000 things 17.6, 256 creatures 31.8. A window keeps
the GPU's clock up (the host's `--let-clock-fall` leaves it to the system: the pacer's gaps let it
fall, and a frame of 12 ms took 55); the gate's `window` step, run only when named and with the
owner's yes, measures 40.7 ms from a frame's input to its being shown, on the median, against
66.7 (two frames).

These do not yet hold:

- A moving thing's surface is 5.45% of pixels apart against a still view's 1.68%: what it uncovers
  has no history, and its history is resampled each frame.
- The tour's bake is 3.7 to 4.03 ms a frame on the median against its 4 ms.

### Phase 12: after the frame holds

Do these in the order that the owner sets.

- **Edits.** Done: a thing cut since the last frame, its kind its alone, is made again by the
  store within its cuts' box (`Store::reshaped`). Open: an edit that adds matter outside the
  kind's box, and a cut of a kind that other things share (it needs a kind of its own first).
- **Pieces at build.** Done: a material says whether it is brittle, its fracture toughness and
  its Young's modulus (`std::field::Fracture`, held to real matter's ranges by
  `check_material`). The engine works out the size of its fragments as it breaks strained at a
  rate (`matter::fragments::fragment_size`, Grady's), and cuts a thing into fragments of that
  size as the compiler builds the program (`fragments_of`: a Voronoi cut, each fragment the
  thing's matter in one cell). The parry's branch breaks into 5 fragments of 0.42 m, each a
  kind of the store from the start: the break moves them and bakes nothing (SCENE 16 on the M4,
  every frame across the break 6.2 to 9.9 ms). Two faults of the engine it showed are repaired: a
  thing of no thickness was summed as a light (a line was counted as a surface; the stroke after
  it struck lit the whole court), and a ray toward the sun went dark at any matter it met, so a
  rod thinner than the sun's disc cast a hard, dark shadow ten metres long (now `march::hidden`:
  the disc's inner penumbra). Open: the count of a thing's fragments is a literal the game holds
  to the cut by a test (an array's length takes no call). (A field of no thickness, a line, is
  still drawn a pixel wide, as any thing thinner than a pixel is: the stroke and the branch say
  they are no matter once they are gone.)
- **The kinds that can change.** Done: a material says how it takes heat (`std::field::Heat`:
  the temperature it stops being what it is, its heat capacity, its thermal conductivity), each
  kit material's from its source and held to real matter's ranges by `check_material`. The
  engine cools a plate, a rod or a ball of a material (`matter::thermal::cooled`: its heat
  conducted through 16 shells, given off as light and to still air, `natural_convection`),
  held to two closed forms. The parry's glass starts at the sand's melt (2,001 K) and cools as a
  rod of fused silica 3.5 cm round: its Biot number 6, its surface 1,575 K as it breaks, its
  middle still 2,001 K. The compiler compares a material with the strongest source of heat
  (`changed_depth`: how deep a layer the source could bring to its change, none where the source
  is not hotter): the parry does not build if its stroke cannot fuse its sand (it fuses 1.0 mm).
  A thing whose material is not brittle cannot break, and `fragments_of` refuses it at build.
  Open: no cost of the engine is a changeable kind's alone (an edit makes any kind again,
  `reshaped`), so no kind takes a cheaper path for being unchangeable; the strongest force in
  the game is not stated, so "can break" is "is brittle"; electrical conductivity has no reader
  (the path of a bolt), and is not in the contract; the constants are at 20 °C (fused silica's
  heat capacity and conductivity rise by about half by 1,500 K: its surface cools faster than it
  would); the branch is thicker than a natural stroke fuses (1 mm of sand); the branch's pieces
  keep the heat they broke at (their glow is in their samples).
- **Lights that do not change.** Done: a light's cube of rays is cast again only where what its
  rays find could have changed (`march::lights::light_again`): it moved more than its depths are
  good to (`HAIR`, 2 mm), the store baked or dropped a brick since the last frame (`Store::
  lights_placed` hands it the bake's count of bricks taken), a still thing moved in or out of a
  box within its rays' reach (80 m; `Lights::moved`), or an edit dropped bricks (`Lights::
  changed`). A light keeps its place in the list from frame to frame (its key: the store's
  instance or the moving world's thing), and a moving thing whose state is as it was is not
  summed again. SCENE 16 on the M4, frames 40 to 299: the cubes 0.036 ms a frame where 2.47 ms,
  the frame 6.5 ms where 8.9; while the pieces fall every cube is cast (2.7 ms). Open: a cube is
  cast at the levels the eye asked when it was cast, so it does not follow the eye; a piece that
  falls casts every cube within 80 m again, not only the rays that cross it.
- **A file on disk.** Done for the tree: each kind's tree is kept in a file and read at the next
  load (`Store::tree_ready`, `tree_stored`). The coarse levels are not kept in a file: baking them
  is faster than a file could be read. On the M4, with each tree read from its file, the stack
  (SCENE 1) loads in 0.28 s and 12 frames, the citadel (SCENE 11) in 0.72 s and 6, the hall
  (SCENE 13 VIEW 1) in 0.56 s and 6, each under the 2 s of section 9. Their coarsest bricks bake in 19.8 ms, 2.9 ms and 1.6 ms of
  the GPU (the stack's 22,882 at 3,072 a frame, 2.5 ms a frame). A brick is 4,458 bytes (729
  distances of 2 bytes, 3 times 125 substances of 8), so the stack's would be a file of 102 MB,
  and its tree's file of 30 MB reads in 56 ms. Open: the rest of a load is the CPU's (finding
  the kinds, reading their trees) and the kinds' weights (`store_weigh`: 157 ms of the GPU in
  the citadel's load), which a kind's file could keep.
- **The open world.** Done: the store loads a thing only where the eye can see it. A thing is
  loaded where its bound looks at least an eighth of the eye's pixel wide (`LOAD_SHARE`:
  narrower, it covers at most 1.2% of one pixel, under 3/255 of its colour), a body by its widest
  part, and is dropped where it looks under half of that. A thing not loaded has no instance
  (`Store::absent`): no pass draws it, lights it, lists it or casts its shadow. A thing is drawn
  once its kind's first bricks are baked, and the frame does not wait for it. A kind none of whose
  things is loaded for `KIND_KEEP` frames (60) is freed: its index, its part of the store's space,
  its tree's words (`trees_compacted`) and its bricks (`Store::freed`). Its tree's file stays, in
  its part's own frame, so the kind is read from it where it comes back. A kind thinner than two
  of the coarsest voxels has its first bricks as fine as it is thin (`first_level`): its coarsest
  samples hold no surface, so no pixel saw it to ask for finer. SCENE 20 walks a trail of 64
  kinds out and back (the gate's `open` step). Open: a new kind that the store's space cannot
  hold waits (the first kinds set the finest voxel); the light of a thing that is not loaded is
  not in the frame (a far lamp lights what is near it); the reference marcher crosses open air
  in steps of a third of a metre (`SCOPE` over the steepness), so the judge holds the open world
  only where its rays leave the world at once; and a part of a thick kind that is thinner than a
  coarsest voxel (a chair's leg) is still drawn first from its coarsest samples.

## 7. What each phase needs

| Phase | Needs |
| --- | --- |
| 1. One engine | Done |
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

Phases 5 to 9 do not need each other. Different agents can do them at the same time, each on
its own branch. Only one run can use the GPU at a time.

## 8. Do not build these

Each of these was measured and did not hold, or is against a decision.

- A node that holds one primitive of a field. It makes the frame run a field's code again.
- A brick for each box of air that a ray crosses.
- A ray that tells the field how near the surface is.
- Boxes listed by what the last frame showed.
- A network that makes pixels. The upscale mixes pixels that the engine drew.
- A second method to draw a kind.
- An attribute of the contract that nothing reads.
- A density, or a different constant of a material, that changes from point to point. A thing
  of two materials is two parts.

## 9. Decisions for the owner

| Decision | The recommendation |
| --- | --- |
| Approve this plan and its order | Approve |
| The limit of the store's memory | 2 GiB on the M4 |
| The load time that makes a file on disk necessary (phase 3) | 2 seconds for a scene |
| Bodies: the method if rigid bones do not hold the numbers | Decide after the experiment of phase 6 |
| The order of phase 12 | Edits and the pieces at build first, because the game is about a spell that changes matter |
| Units as types in the compiler. Today only a number with a unit suffix has its unit examined. | Not in this plan. The test of physical ranges finds a wrong unit until then. |

## 10. Risks

| Risk | What the plan does |
| --- | --- |
| A later phase needs something that was removed | Git keeps what was removed. A later phase builds its part new. |
| A scene is not complete for some phases | A body is drawn slowly from its field, and a medium and particles are not drawn. Phases 6 and 7 complete them. The gate holds only what is complete. |
| The time of a still frame stays above its budget | Phase 5 has a limit for each pass. The gate holds each pass, not only the total. |
| Late detail stays longer than 10 frames | Phase 3 removes the tests of flat bricks at run time. Phase 2 makes a brick cheaper. Phase 5 asks for bricks before the eye needs them. |
| A joint of a body costs too much or looks wrong | Phase 6 starts with an experiment and a judge. The owner decides before the full build. |
| The proof cannot decide many nodes | An undecided node is a samples node. The picture stays correct. Only the saving decreases. |
| A turned frame loses detail at creases | Phase 9 keeps a crease as an operator, with a judge of a turned frame. |
| An author gives a material wrong values | A kit gives the materials. The test of physical ranges and the report of each kind's mass show a wrong value. |
| The contract grows and no one reads its attributes | The rule of the contract: an attribute comes with its first reader and its check |
| The store is larger than its limit on a large world | The gate holds the store's memory on each gate scene. The store loads kinds as the eye moves and frees those it left (phase 12; the gate's `open` step). |

## 11. Work that is not in this plan

- The simulation of sand, heat and glass. It stays.
- The solver of movement (`docs/plans/bodies-and-movement.md`). Only the method to draw a body
  changes.
- The server, the network and the rules of the game.
- The lore.

## 12. How to keep this plan

- This file holds the work that remains. When a phase is complete, replace its section with
  one line that says it is done, and the date.
- Change this file in the same commit as the work that makes a line wrong.
- Keep the language of this file as it is: short sentences, one fact or one instruction in
  each, the same word for the same thing.

## 13. Where the work stopped

The work stopped on 2026-11-30 at the owner's request. The last commit on `samples-engine` is
`62463d2`. On that commit, `tools/gate --full` passes on the M4 with no mark moved. The time
steps of the gate change with the state of the machine: after long runs on the GPU, HEAD itself
measured the tour's span from 24.5 to 29.5 ms and the crowd of 256 creatures from 31.8 to 34.8 ms.
Compare HEAD and a change back to back, in turn, before you trust one slow run.

### Work in progress

- Phase 5, the late run: a change to the store is on the branch `samples-engine-late-run-wip`
  (`d28541d`). It asks each brick from a level finer than the brick that is there to the level
  that the pixel asks, all at once. It ranks each ask by how coarse its point is read without
  the brick (`rank_of`). The take serves the highest rank first (`store_cut`). The change is not
  built, not measured and not judged. Build it, measure the tour, and keep it only if the late
  run, the bake and the boxes hold their targets.

### Targets of section 2 that do not hold

1. The longest late run on the tour is 14 frames. The target is 10 frames or less (phase 5).
   Two methods failed before: a pixel that asks its level at once made the boxes cost 11.7 ms
   where 6.8 ms, and an ask a level ahead along the eye's movement flooded the queue (63
   frames). The branch above is the third method.
2. The colours of SCENE 13 `VIEW` 6 and 7 (a second table, turned and moving) are 5.14% and
   5.27% more than 8/255 apart. The target after phase 8 is 4% or less (phase 8). The moving
   table's finish is made again each frame, and the turned table's grain is the finest that the
   view holds.
3. The rays to the sun and to the lights in the crowd of 256 creatures (SCENE 11) take about
   11 ms in the store and 11 ms in the marcher at 2560 x 1664. The budget is 4.5 ms. The frame
   is 31 to 34 ms against 33.3 ms, so the gate's "holds a frame" step for this scene fails on a
   slow run (HEAD too). Many rays toward the sun run out of the store's steps (`SUN_STEPS`) or
   its list of things in a cell (`SUN_MOST`) and the marcher carries them through the store's
   samples.
4. The judge of light on the lights (SCENE 19 `VIEW` 2, a block of hot iron at night) is 25.75%
   of pixels more than 8/255 apart. The reference's own noise is 20.69% (phase 10). A light is a
   ball at its middle, which is not true near a large hot thing.
5. The reference cannot draw the scene of the candle or the scene of the parry: their fields are
   over the weight of a pipeline (phase 10). So no judge of light holds those scenes.

### Other items that are open

- Phase 10: the shadow of a light does not include the things that stay fields, and the probes'
  rays do not include them.
- Phase 12, edits: an edit that adds matter outside the kind's box, and a cut of a kind that
  other things share.
- Phase 12, pieces: the count of a thing's fragments is a literal that a test holds to the cut
  (the length of an array cannot come from a call). A field thinner than a pixel is drawn a
  pixel wide.
- Phase 12, the kinds that can change: no cost of the engine belongs only to a kind that can
  change, so no kind takes a cheaper path. The strongest force of the game is not stated.
  Electrical conductivity has no reader and is not in the contract. The heat constants are the
  values at 20 °C. The fragments of the branch keep the heat that they broke at, because their
  glow is in their samples.
- Phase 12, a file on disk: the coarse levels are baked at load, because on the M4 a file of them
  is slower than the bake. A kind's file can keep its weight (157 ms of GPU at the citadel's
  load).
- Phase 12, the open world: a new kind that the store's space cannot hold waits; a far light that
  is not loaded does not light near things; the reference crosses open air in short steps, so
  the judge holds the open world only near the eye; a thin part of a thick kind is drawn first
  from its coarsest samples.
- Lights: a cube of rays keeps the level of detail of the frame that cast it; a falling piece
  makes every cube within 80 m cast again; more than 64 moved boxes in a frame are merged into one.

### The order to continue

1. Phase 5's late run, from the branch above (target 1).
2. The rays to the sun in the crowd (target 3), so the crowd holds its frame on a slow run.
3. The colours of the second table (target 2).
4. The judge of light near large hot things and on the candle and the parry (targets 4 and 5).
5. The open items above, in the order that the owner sets.
