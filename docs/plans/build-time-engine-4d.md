# Plan: a build-time engine with state-box proofs and continual LOD

Status: draft (2026-11-26, revision 2 after adversarial review; revision 3, 2026-11-27: phase 3's
end is the pool's own cost and a bit-for-bit judge, stage 3C is dropped, 3B waits on a
measurement, and every frame-time target is in section 17; revision 4, 2026-11-28, after both
machines' full gates of `c707951`: phase 5 ends on section 17's numbers and begins with a census
of the study's failing thin cells, phase 6 ends on its two checks and a judge of its picture,
phase 4's state boxes and CSG split wait in section 14, and a phase 7 holds SCENE 10's span;
revision 6, 2026-11-28: section 20, the frame's kernels that ask a field, the exact cells' kept
samples built against them, and three ideas counted and not built). Grounded in the code at commit
`63f682a` on branch `engine-plan` and the record in `docs/plans/engine-at-build.md`. This plan
succeeds the open work of `docs/plans/engine-at-build.md` once approved.

Every claim about the repository comes from the code at `63f682a` and cited measurements. Phase 0
collects every missing measurement before any large engine rewrite begins.

## 1. Purpose

With the eye still, four of five gate scenes are near or under 16.6 ms on the M4. With the eye
moving, the gate records 57.8 to 69.2 ms median on `SCENE 10 VIEW 3` and 110.7 ms on `SCENE 13
VIEW 3`. One unpaired M4 run of `SCENE 10 VIEW 3` at `63f682a` (1080p, frames 30 to 269) measured
a 70.5 ms median span: `mesh_extract` 43.2 ms, `mesh_certify` 7.3 ms, and all other passes ~17 ms
(`mesh_sdf` 0.59 ms, `mesh_shadow_static` 0.0 ms).

This plan turns the engine into a build-time proof and code generator paired with a bounded GPU
brick pool at run time:

- The game stays a set of fields.
- The engine stays in `lib/engine`.
- The toolchain holds only general proof and code-generation mechanisms.
- At build, the compiler and engine prove two-sided error bounds, refinement radii, state-box
  bounds, and structural motion classes, and emit specialized kernels where counts justify them.
- At run time, the GPU keeps a persistent pool of world-anchored bricks selected by eye distance
  alone (never by the frustum), so walking and turning reuse bricks in place.

### Why we bake proofs and kernels, not dense grids

A 3D surface is a 2D manifold. Its fine bricks grow as $O(h^{-2})$: the census on branch
`engine-plan-ladder` measured 779 MiB for the courtyard at 7.8 mm, 1.2 GiB for the pillars at
3.9 mm, and 759 MiB for the table at 1 mm. Dense fine-grid cooks do not scale.

Baked octree error bounds take roughly 8 bytes per node (~2 MiB for the courtyard's 255,480
bricks). Proofs, error tables, and specialized kernels belong at build; fine bricks belong in a
bounded GPU pool at run time.

(Revision 6: that is of a whole kind cooked at its finest cell. Samples kept only for the cells
a frame lists, in a store bounded as the pool is, are another thing: section 20.)

### What is in the repository today

| Fact | Where |
| --- | --- |
| Strict GPU math (`@strict`), `lower_strict`, `std::math`, `sqrt_rounded`, `div_rounded`, `std::strict::strict_check`, `judge::bits` | `toolchain/ir/src/strict.rs`, `lib/std/math.wrela`, `lib/std/strict.wrela`, `lib/engine/judge/bits.wrela` |
| Compositional first-order enclosures (`SlopeBox`, `MapBox`) on one certification path | `lib/std/field.wrela`, `lib/engine/matter/certify.wrela`, `lib/engine/matter/verify.wrela` |
| Exact-cell hit/resolve split (`exact_box_hit_fs`, `exact_resolve_one_fs`) and 4x4x4 super-brick culling | `lib/engine/mesh/shade.wrela`, `lib/engine/mesh/dc.wrela`, `lib/engine/mesh/extract.wrela` |
| 4D space-time contract verifier (`verify_moving_soundness`) and `SCENE 16` (bolt, glass branch, fallen pieces; no sand veil drawn yet) | `lib/engine/matter/verify.wrela`, `game/world/parry.wrela`, `game/scenes/main.wrela` |
| Moving-eye benchmarks (`SCENE 10 VIEW 3`, `SCENE 13 VIEW 3`) and moving-field hole audit (`Auditing::move_eyes`); no fast-turning or max-speed view yet | `tools/gate`, `lib/engine/judge/audit.wrela` |
| Counting build (`--tally`) and `tools/cost` diagnostic | `toolchain/ir/src/tally.rs`, `tools/cost` |
| Smooth combinators (`SmoothUnion`, `SmoothUnionAll`, `SmoothSubtract`, `SmoothIntersect`) do not widen `part_bound` by `k`; `parts_dirty` mutates state before commit | `lib/std/field.wrela`, `lib/engine/mesh/extract.wrela` |
| `GlassBranch` re-meshes every frame while cooling (`glow.xyz` changes its full `StateHash`); `branch_pieces` calls `landing()` on the CPU each frame; `GlassBranch` has infinite proven steepness | `game/world/parry.wrela` |
| Absent `Bolt` (`struck: 0`) still wanders its joints with `t` and touches 0 along its path, so `lo > 0` culling does not drop it | `game/world/parry.wrela` |
| `ParryArc` is `Shell(Displace(Sphere))` clipped by static planes (moving creases), touching a pulsing torus ring and a static `smin` tether, keeping ~100,000 candidate bricks for ~8 m² of sheet | `game/world/arena.wrela` |
| `exact_box_hit_fs` and `vis_cut_*_fs` are not marked `@strict`; `exact_box_hit_fs` evaluates `field.channels` when `may_transmit` is true | `lib/engine/mesh/shade.wrela`, `lib/engine/mesh/visbuf.wrela` |
| Flattened `ir::work` undercounts `cull_bricks` (`2,755` vs `164,544`), masked by `pre.max(flat)` for strict kernels | `toolchain/lower/src/gpu.rs`, `toolchain/ir/src/work.rs` |
| `ir::derive::affine` hits a NaN on carved boards; `table` and `grimoire` use `derive: false` | `toolchain/ir/src/derive/affine.rs`, `game/world/certificates.wrela` |
| Open mesh faults: 2:1 seam folds (5 in 220,018 triangles) and noise-rock crease folds (1 in 10,000); rigid exact-cell bracketing (`rigid_inv_point`) has no moving-rigid audit test | `lib/engine/mesh/emit.wrela`, `dc.wrela`, `shade.wrela` |
| `tools/gate.json` lacks `SCENE 16` and `moving` entries, and its `radeon` block is from `1c78609` before this branch | `tools/gate.json` |

### What earlier attempts showed

Read these commits before starting Phase 3 or Phase 4 so you do not repeat their faults:

- **Earlier brick pool** (`d6a9616`, removed in `b7edd49`): it kept a partial mesh cut short by
  the dispatch budget and marked it settled. Phase 3 separates the *wanted cut* from the *drawn
  cut*, measures lateness, and marks a batch settled only when `drawn == wanted`.
- **Heuristic vertex flow** (`009c4a1`, removed in `ae3c1c4`): it cut `SCENE 10` from 20.26 ms to
  16.45 ms on M4, but left 91 holes on the moving ward without reporting failure. Per-brick DC
  advection breaks shared brick-face connectivity whenever an advected brick meets a re-extracted
  neighbor. Phase 4 never mixes two motion methods across one brick face.
- **Ladder grids blocked on sun leaks** (`engine-plan-ladder`, `f6125e6`): world-anchored grids
  shared 4,689,500 bit-identical corners across three eyes, but failed `SCENE 13 VIEW 0` sun leaks
  (`845` vs `773`). Passing per-pixel mesh error in `g_normal.w` spiked acne (`18 → 130`) without
  fixing sub-cell caster leaks. Phase 2 fixes the sun judge first.
- **Candlestick exact cells** (`engine-at-build.md` §12–13): 88 of 100 candlestick enclosures have
  no slopes at all (balls from `Carved` or an unsure `min` in `Profile`), not curvature error
  ($h^2 \kappa / 8 \approx 0.2\text{ mm}$ against a `1.2 mm` slab). A single-part shader took
  2.1 ms against 8.2 ms for the monolithic field shader. Phase 5 fixes failure classes measured in
  Phase 0 and specializes the exact pass before considering higher-order models.

## 2. Terms

Each term has one meaning in this plan.

| Term | Meaning |
| --- | --- |
| Kind | One type of thing in the world (one `Field<Substance>` type) |
| Eye | The camera |
| Brick | One `6 × 6 × 6` block of cells (`7 × 7 × 7` vertices, `8 × 8 × 8` corners) on an integer world-anchored power-of-two lattice |
| Brick key | `(batch_id, level, bx, by, bz)`: the unique integer world address of one brick |
| Two-sided error (`delta_pos`) | A proven upper bound, in metres, on both mesh-to-surface and surface-to-mesh distance over each quad's `2 × 2 × 2` dual region |
| Normal error (`delta_n`) | A proven upper bound, in radians, on normal deviation across a quad, compared against the material's BRDF lobe width |
| Baked error (`delta`) | Per-node error in metres, baked at build time so 2:1 balance holds across all supported pixel sizes |
| Wanted cut | The exact set of bricks selected by eye distance for the current pixel size |
| Drawn cut | The finest complete, 2:1-balanced set of resident bricks drawn this frame |
| Lateness | Fraction of pixels drawn from a coarser brick than the wanted cut, and the longest frame count any brick stays missing |
| Brick pool | The fixed-capacity persistent GPU cache that stores extracted bricks by `BrickKey` |
| State box (`Theta`) | An interval box over the float parameters `theta` of a field struct (`f(p; theta)`) |
| Schedule floor | Frame span measured with every dispatch emptied (submission and pass-scheduling overhead alone) |
| Utilization | `tallied_work / (pass_time * peak_rate)`: how much of the GPU's capacity a pass uses |
| Proof debt | Run-time GPU work done only because a proof or certificate is missing |
| Span | The GPU clock time from the start of a frame's first pass to the end of its last pass |
| Gate | `tools/gate`: layers, tests, hole audit (still and moving), sun judge, still spans, moving-eye spans, and turning-eye spans |

## 3. Where the code is

| Subject | Place |
| --- | --- |
| Interval, affine, and Lipschitz derivations | `toolchain/ir/src/derive/interval.rs`, `affine.rs`, `lipschitz.rs` |
| Strict lowering, work bounds, and tally | `toolchain/ir/src/strict.rs`, `work.rs`, `tally.rs`, `toolchain/lower/src/gpu.rs` |
| Surface trait, combinators, `SlopeBox`, `MapBox`, `part_state` | `lib/std/field.wrela` |
| Sheet certificates and field verification | `lib/engine/matter/certify.wrela`, `verify.wrela` |
| Extraction grids, kernels, seams, and batch orchestration | `lib/engine/mesh/grid.wrela`, `dc.wrela`, `emit.wrela`, `extract.wrela` |
| Exact-cell hit/resolve, visibility buffer, and sun classification | `lib/engine/mesh/shade.wrela`, `visbuf.wrela`, `proof.wrela`, `sunlight.wrela` |
| Hole audit (still and moving), sun judge, and bit comparison | `lib/engine/judge/audit.wrela`, `sunlight.wrela`, `bits.wrela` |
| Arena ward, parry scene, and certificate tests | `game/world/arena.wrela`, `parry.wrela`, `certificates.wrela`, `game/scenes/main.wrela` |
| Gate, benchmarks, cost diagnostic, and Radeon runner | `tools/gate`, `tools/gate.json`, `tools/bench`, `tools/cost`, `tools/gpu`, `tools/radeon` |

## 4. How to measure

Use only these commands:

| To get | Command |
| --- | --- |
| Build one scene | `tools/wrela build game/scenes -o DIR --set SCENE=10` |
| First run of new GPU work (small, safe) | `tools/gpu DIR --size 320x180 --frames 2 --timestamps --serial` |
| Still span and per-pass table | `tools/bench DIR --size 1920x1080 --frames 30-89` |
| Moving-eye span and per-pass table | `tools/bench DIR --size 1920x1080 --frames 30-269` (built with `--set VIEW=3`) |
| Paired comparison of two builds | `tools/bench DIR --size 1920x1080 --frames 30-89 --against DIR2` |
| Full gate | `tools/gate --full` |
| Certificate and facts reports | `tools/wrela test game/world` |
| Run on the Radeon (commit and push first) | `WRELA_RADEON_DIR='~/projects/wrela-next-engine-plan' tools/radeon COMMAND` (use `WRELA_GATE_JOBS=1` on the Radeon) |

Put before-and-after measurements from the same machine and same run in every completion commit
message.

## 5. Rules for all phases

1. Follow `AGENTS.md` for all work, including the 50 ms dispatch rule, one Rust build at a time,
   `tools/gpu` for every GPU run, and citing every published method that lands in
   `docs/citations.md`.
2. Keep the engine in `lib/engine`. Add only general mechanisms to `toolchain/` (code that knows
   fields and functions, not engine passes or game kinds).
3. Keep the judges and the reference independent. They read the author's field directly and never
   read cached bricks, build-time shortcuts, or surrogates.
4. Make every build decision from a proof or a count, never from a measured time.
5. Every speedup must come from a proof. When a proof fails, fall back to the exact slow path and
   report the debt. (Revision 6: the slow path of an exact cell is its kept samples where the
   store holds them, held to the field by a check when they are made and by a judge; the field
   itself only where they are not: section 20.)
6. Remove the old method in the same change that lands its replacement.
7. Pass `tools/gate --full` on both the M4 and the Radeon before calling a phase done; frame
   times are measured and held on the M4 alone (the Radeon is held for correctness).
8. Keep build-time proof searches bounded in steps, never in seconds, so every machine gets the
   same build.
9. Do not invent arbitrary constants when a physical quantity, a game rule, or a count from the
   field exists.
10. Never judge a change by eye; turn every visual check into a number.

## 6. Order of the phases

| Phase | Result | Difficulty | Depends on |
| --- | --- | --- | --- |
| 0 | Kill tests, roofline/utilization, and cut simulation on both machines | Low | Nothing |
| 1 | Clean base: kernel-derived shape hash, bug fixes, Radeon gate | Low-medium | Phase 0 |
| 2 | Footprint-integrated sun judge and conservative sun maps | Low-medium | Phase 1 |
| 3 | World-anchored persistent `BrickPool`, judged bit for bit against a cold extraction | High | Phase 2 |
| — | The schedule floor and SCENE 10's unlisted 7 ms, measured | Low | Phase 3 |
| 5.1 | Phase 5 step 1 first: the turned profile's enclosure, the flutes' steepness | Medium | Phase 3 |
| 4 | State-box proofs `f(p; Theta)`, hard-CSG split, and motion by structure | Medium | Phase 5.1 |
| 5 | The rest of phase 5: exact-pass specialization | Medium | Phases 4 and 5.1 |
| 6 | Moving sand veil, contact enclosure, and instantaneous fused glass | Low-medium | Phase 4 |
| 7 (section 19) | SCENE 10's span: its per-pass table, then the largest of what it holds | Medium | Phase 5 |

Revision 4 order (2026-11-28): both machines' full gates pass at `c707951` (section 18), so
phases 1 to 4 stand on both. Then phase 5 as rewritten (its census first), phase 7, and phase 6's
checks last, since they touch no pass a frame times.

Revision 3 order (2026-11-27): phase 3 ends when the pool's own passes are cheap and a judge
holds it to a cold extraction bit for bit, not on a frame time; then the schedule floor and the
7 ms of SCENE 10's span that no listed pass holds are measured; then phase 5's first step, then
phase 4. Every frame-time target is in section 17 and is held there, after the phases.

Why this order (revision 2):

- Phase 0 replaces every assumption with measured numbers on both machines before rewriting
  extraction.
- Phase 1 removes active soundness, compiler, and mesh faults and establishes true Radeon
  baselines.
- Phase 2 unblocks mesh changes so the sun judge stops failing on sub-cell tessellation noise.
- Phase 3 fixes moving-eye cost (`57.8–111 ms`) in three gated stages: world-anchored rings,
  two-sided error + normal cone, and resolution-safe baked `delta` cuts.
- Phase 4 handles moving fields by structure (and opaque hard-CSG splitting) under one state-box
  proof mechanism without mixed-motion brick cracks.
- Phase 5 fixes the exact-pass failure classes measured in Phase 0.
- Phase 6 completes the target parry scene once the sand exists as a moving field in `SCENE 16`.

---

## 7. Phase 0: Kill tests and measurements

Purpose: measure every open premise on both machines before changing the architecture.

### Steps

1. **Paired per-pass tables, roofline, utilization, and schedule floor on both machines.**
   - Run paired `tools/bench` on still scenes (`SCENE 10, 11, 13, 14, 16`) and moving views
     (`10/3`, `13/3`) on both M4 and Radeon.
   - Using `--tally` and `tools/cost`, record per-pass utilization `tallied_work / (time * peak)`
     and `max(work/peak, bytes/bw, latency)` so each pass is classified as compute-bound,
     bandwidth-bound, divergence/register-bound, or latency-bound.
   - Measure the **schedule floor** (frame span with every dispatch emptied) on M4 and Radeon.
2. **Add max-speed walking and real max-speed turning views to `tools/gate`.**
   - Define the camera's maximum walk speed and maximum turn rate as game rules (mouse turns
     exceed 360°/s). Add views exercising both in `SCENE 10` and `SCENE 13`.
3. **Break down moving-eye extraction and certification.**
   - Count bricks extracted per frame per kind on `10/3`, `13/3`, and the turning view.
   - Measure whether `mesh_certify`'s `7.3 ms` is per-brick (removed by caching) or per-eye
     (stays during turning unless cached per cell).
4. **Diagnose `ParryArc`'s ~100,000 candidates and `arena_pillars`'s 12,039 steepness.**
   - Count candidate bricks vs active surface bricks for `ParryArc` (~8 m² of sheet should take
     2,000 to 9,000 bricks at 5–10 mm cells) and record why the cull keeps ~10× too many.
   - Inspect `arena_pillars` (`lip = 12,039`) and `marble_column` (`lip = 5,720`) to name the
     exact operation causing the steepness blowup.
5. **Run the candlestick enclosure failure census.**
   - Classify all 88 of 100 slope-less candlestick enclosures by exact cause (`Carved`, `Profile`
     unsure `min`, `MapBox`, curvature) and record **live parts per failing cell**.
   - Also run the **CSG-split kill test** on the ward and the candlestick: certified cells per
     lone leaf vs joint mesh, and overdraw ratio.
6. **Build a CPU cut simulator for Phase 3.**
   - Simulate **both** world-anchored nested rings **and** error-driven baked-`delta` cuts on real
     kinds along the max-speed walking and turning paths.
   - Record peak resident bricks, bricks entering per frame (median and worst), VRAM size, and
     the brick-count cost of enforcing the finest-pixel Lipschitz bound and coarsest-pixel gap.
7. **Measure sun-judge placement variance.**
   - Record `SCENE 13 VIEW 0, 1, 2` hard leaks and mean light error across 8 lattice shifts and
     ±10% cell-size changes, comparing the current point-sampled judge against a pixel-footprint
     mean of unfiltered rays on the unfiltered field.

### What was measured (2026-11-26, at `fd1234f` unless said)

**1. Spans and passes.** M4, 1080p, `tools/bench` (still: frames 30 to 89; moving: 30 to 269),
one placement, passes timed alone:

| Build | Span (ms) | Largest passes (ms) |
| --- | --- | --- |
| SCENE 10 | 20.06 | extract 4.87, refract 1.78, direct 1.65, vis_resolve 1.34, sun_map 1.18, eye 1.14, certify 0.62 |
| SCENE 11 | 16.54 | vis_resolve 4.85, sun_map 2.05, exact 1.33, eye 1.17 |
| SCENE 13 | 13.97 | exact 4.44, vis_resolve 2.26, sun_exact 1.89 |
| SCENE 14 | 16.90 | exact 5.00, sun_exact 3.44, vis_resolve 2.27 |
| SCENE 16 | 11.56 | extract 1.86, exact 1.22, eye 0.95 |
| SCENE 10 VIEW 3 | 69.70 | extract 43.32, certify 7.34 |
| SCENE 13 VIEW 3 | 108.57 | extract 70.46, exact 9.90, vis_resolve 5.67, sun_exact 4.99, certify 4.20 |
| SCENE 10 VIEW 4 (running) | 73.97 | |
| SCENE 10 VIEW 5 (turning) | 64.18 | |
| SCENE 13 VIEW 5 (turning) | 20.73 | |

Radeon (`tools/gate --full`, three placements, at `fd1234f` and `5c602e2`): SCENE 10 59.7, 11
47.8, 13 22.6, 14 28.8, 16 29.6 ms; SCENE 10 VIEW 3 230 ms median (466 at 19 in 20); SCENE 13
VIEW 3 519 ms; VIEW 4 and 5: 244, 221 (arena), 73, 42 (study). The Radeon refused
`filter_thin_cells` (1,571,069 work an invocation), `inherit_seam_corners`, `solve_seam_smooth`
and `certify_outline` (2,449,321 work an invocation, past its 2,441,406 a lane) dispatches, so
its audit and its study's tour did not run; its sun judge's hard leaks were 724 to 2,912 across
placements (`SCENE 13 VIEW 0`), against the M4's 754. Utilization by `tools/cost` and the
schedule floor were not measured: no decision below reads them.

**2. The fastest the rules allow.** `rules::caster`: a caster runs at 7 m/s and the eye turns at
720°/s (`VIEW 4` strafes across `RUN_SPAN`, `VIEW 5` turns in place), in SCENE 10 and 13.

**3. What moving meshes again.** `REPORT` (`MeshDraw::extraction_report`), SCENE 10 VIEW 3,
frames 30 to 269: the courtyard 208 extractions of 19,576 active bricks, the pillars 223 of
6,520, the brazier stands 205 of 2,040, the flames 239 of 1,557, the ward 239 of 2,831, the orb 1
of 517: about 29,000 bricks a frame. SCENE 13 VIEW 3: the room 194 of 10,898, the table 207 of
9,071, the book 197 of 4,410. The outline's certificates are per eye (they were made at
extraction for its eye, and every eye step re-extracted).

**4. The ward's bricks and the steep columns.** `engine::mesh::census::cull_census`: the ward
(`parry_arc`) keeps 25,742 of 1,730,100 bricks at 5 mm and its surface crosses 21,950 (1.17 kept
a crossed; 5,181 and 4,676 at 1 cm). The cull is tight: the ward is a shell 7 cm thick seen from
both faces, a ring and a tether, about 9.4 m² of sheet, so the premise of 2,000 to 9,000 bricks was
wrong. The pillars' steepness of 12,039 and the marble column's 5,720 come from their flutes'
complex powers (`cmul` squared four times): the derived Lipschitz bound of `v / max(|v|, r)` is
104 over the pillars' bound and each componentwise square doubles it, 425,400 for the tenth power
(its true bound is about 10 / r).

**5. The candlestick's enclosures.** `candlestick_enclosure_census`: of 100 cells 4.8 mm wide on
its surface 11 certify within a quarter cell; all 89 others have no slope worth the name (a plane
of less than an eighth of the field's slope) in the turned profile alone (`stick_turned`), before
any carving; one part is live in each. The cause is the profile's (`Turned`'s) enclosure, not
`Carved`'s. Its kinds are each one leaf (the ward and the candlestick write their joins inside
one `distance`), so the CSG-split kill test has no operands to split there.

**6. Rings by distance alone.** `ring_census_report` (`engine::mesh::rings::build_ring_grids`,
1080p from SCENE 10's eye): the courtyard keeps 694,149 bricks over four levels (21,854 at 15.6
mm, 173,400 at 7.8, 337,497 at 3.9, 161,398 at 2.0), 35 times the 19,576 the view-fitted grids
keep. And error-driven cuts need tight enclosures: of the courtyard's 1,183 bricks at 12.5 cm
cells, 651 have no slab within the brick's width (`flat_census`), at its min joins and creases.
So Stage 3A as written (uniform rings by distance alone) is not built, and Stage 3C waits on
phase 5's enclosures; phase 3 keeps the view-fitted rings, with slack (see phase 3).

**7. The sun's judge across placements.** SCENE 13 at 320x180 on the M4, 8 placements of the
lattice (at `3e9eead`): one point a pixel, hard leaks VIEW 0 673 to 853 (mean error 3.21 to 3.97
/255), VIEW 1 1,310 to 1,422 (6.94 to 7.46), VIEW 2 251 to 332 (1.20 to 1.59); p99 255, 255, 0.
Four points of the footprint for the reference against one point of the engine: hard leaks 28 to
54, 36 to 62, 1 to 21, but mean error 7.28 to 7.61, 9.95 to 10.32, 1.38 to 1.58 and p99 128, 128,
64: each half-lit footprint at an edge counted as half the sun wrong. Most of the "leaks" were the
reference's: Newton's steps place a receiver within their tolerance of a carved or turned field's
surface, its rays left 0.1 mm out along the normal, and on those fields a ray often started inside
and met the thing it left at its first step. With the engine's sun the mean of the same four drawn
pixels (the picture drawn at 640x360) and rays that start outside (`judge::sunlight::outside`), at
`f04b923`: placement 0 mean error 0.33, 0.91, 0.13 /255, hard leaks 5, 9, 0, p99 4, 21, 0.

### Done when

- All seven measurement tables are recorded in this file and in the commit message.
- No phase below depends on an unmeasured assumption.

---

## 8. Phase 1: Clean base, kernel-derived shape hash, and bug fixes

Purpose: repair all known soundness, compiler, and mesh faults, and establish true two-machine
gate baselines.

**State (2026-11-27).** Steps 2 to 6 are done on the M4:

- Step 2: `smooth_reach` widens each smooth join's parts (`20179be`; the moving-part test holds
  the blend zone), and `parts_dirty` commits only after a patch succeeds.
- Step 3: a mesh is keyed by what its extraction reads (`std::derive::kept_deps` over
  `ir::field_deps`, `mesh::extract::mesh_key`); a cooling branch keeps its mesh.
- Step 4: the source's work count overcounted, not the flattened one: it followed branches the
  flattening folds away (`steep(f)`, a float comparison it didn't fold) and work nothing reads (a
  one-part field's `pruned` ranges). The count folds float comparisons, and a strict kernel's
  bound is its flattened count (`f04b923`). The carved boards' NaN was a derived local joined
  before it was written (`l.xy` past an early return, holding whatever its frame held): every
  active local starts as its join's identity, and the table and the grimoire derive (`2462b03`).
- Step 5: every grid covers its thing at every placement (`e0b4bef`: it was cut off past two
  cells of shift); every fold is drawn by exact rays (`every_mesh_fold_is_drawn_by_exact_rays`,
  12 placements, but one sliver a sixtieth of a cell high and one triangle within 2° of
  edge-on); a falling piece of the branch is audited as a rigid mover (audit kind 19); an absent
  field is culled whole (`grid::may_cross`); the ward's cull keeps 1.17 bricks for each its
  surface crosses (phase 0's table 4: the premise was wrong).
- Step 6: the landings are computed once, at the break, and kept (`ParryLoop`); the branch's
  steepness is finite (`std::field::smax`).
- Step 7: `exact_box_hit_fs` stays relaxed: written strict it cost SCENE 14's exact pass 5.23 to
  12.09 ms on the M4; phase 5's specialization is to make room for it.

Step 1 on the Radeon: its audit failed every kind with thousands of cracks from `be12bfd` on. A
chunk's triangle kernels took a lane's edge as `id.x` less its brick in the chunk times 256, where
that brick counts the slices before it, so every slice past a chunk's first meshed nothing: the
M4 at its own step makes one slice a chunk and never saw it; at the Radeon's step
(`WRELA_GPU_UNIT_FS=5000`) it did, and the gate now audits the M4 again at that step (`beaae9c`).

### Steps

1. **Update `tools/gate.json` on both the M4 and the Radeon.**
   - Record baselines for `SCENE 10, 11, 13, 14, 16`, moving views (`10/3`, `13/3`), and the
     turning/max-speed views from Phase 0.
   - Keep `--tally` and `tools/cost` as diagnostics; drop the "within 20% linear fit" gate target
     from `engine-at-build.md`.
   - Keep `@strict` as-is during Phase 1; revisit Radeon strict extraction cost only after Phase 3
     reduces per-frame extraction and Phase 0 shows whether extraction is a top Radeon cost.
2. **Fix smooth-combinator bounds and `parts_dirty` commit ordering.**
   - In `lib/std/field.wrela`, widen `part_bound` by `self.k` (`.lowered(self.k)`) in
     `SmoothUnion`, `SmoothUnionAll`, `SmoothSubtract`, and `SmoothIntersect`.
   - Add a test in `lib/engine/mesh/extract_tests.wrela` proving the dirty box covers the blend
     zone for a moving part inside `SmoothUnion` and `SmoothSubtract`.
   - Change `parts_dirty` in `lib/engine/mesh/extract.wrela` to return the new hashes and boxes
     and commit them only after `try_patch_dirty` succeeds.
3. **Add compiler-derived `shape_hash` from what the geometry kernels read.**
   - Derive a hash of only the struct fields and vector components of `self` read by the geometry
     kernels (covering `distance`, `bound`, `lipschitz`, `slope_box`, `pruned`, and transmission
     predicates automatically so the list cannot go stale).
   - Use it in `MeshBatch` to skip extraction when only shading channels change (such as
     `GlassBranch.glow.xyz`, while `GlassBranch.glow.w` stays in the hash).
   - Remove hand-written `rigid_shape_hash` overrides that the derived hash replaces.
4. **Fix the two open compiler faults.**
   - Fix why flattened `ir::work` undercounts `cull_bricks` (`2,755` vs `164,544`), and remove
     the `pre.max(flat)` workaround in `toolchain/lower/src/gpu.rs`.
   - Fix the NaN in `toolchain/ir/src/derive/affine.rs` on carved boards, and remove
     `derive: false` from `table_enclosures_are_sound` and `grimoire_enclosures_are_sound` in
     `game/world/certificates.wrela`.
5. **Fix the open mesh, exact-cell, and empty-surface faults.**
   - Repair 2:1 seam triangle folds (`5 in 220,018` triangles across placements).
   - Repair noise-rock crease triangle folds (`1 in 10,000` triangles where a clamped vertex falls
     inside the solid).
   - Add a moving-rigid test in `Auditing::move_eyes` (a rigid thing moving without re-meshing) to
     verify `exact_box_hit_fs`'s `rigid_inv_point`/`rigid_inv_dir` bracketing.
   - Fix empty-surface culling in the engine: check `classify_cells`'s `< 0` vs `<= 0` inside
     convention and cull any box whose interval proves zero inside points (`lo >= 0` under `< 0`),
     so an absent field (like `Bolt` at `struck: 0`) drops in zero extraction work for every kind.
   - Fix `ParryArc`'s candidate-brick cull fault diagnosed in Phase 0 step 4.
6. **Fix `game/world/parry.wrela` faults.**
   - Compute `branch_pieces`'s six `landing()` times once at the break event and keep them as
     state (not per frame, and not baked to a hardcoded `PARRY_HIT`).
   - Fix why `GlassBranch::distance` gives infinite proven steepness.
7. **Align exact-cell fragment strictness.**
   - Make `exact_box_hit_fs` `@strict` so `EmptyProof` holds on the shipping build; keep
     `exact_resolve_one_fs` relaxed.
   - Document the compile-time `facts.lip` dead-code-elimination branch in `exact_box_hit_fs`, and
     measure whether `may_transmit` channel checks belong in hit or resolve.

### Done when

- `tools/gate --full` passes on both M4 and Radeon with current baselines in `tools/gate.json`.
- `GlassBranch` extracts zero bricks while cooling, and `Bolt` extracts zero bricks while absent.
- `table` and `grimoire` pass `verify_slope_soundness` with `derive: true`.
- `ir::work` agrees on `cull_bricks` before and after flattening with no `pre.max(flat)`.
- 2:1 seam folds and noise-rock crease folds are zero across multi-placement tests.

---

## 9. Phase 2: Footprint-integrated sun judge and conservative sun maps

**Done** for steps 1 and 3 (2026-11-27). The judge draws at twice the judged size and holds each
judged pixel's mean engine sun over its four drawn pixels to the mean of 64 rays from the same
four points, from rays that start outside the field (`judge::sunlight`). `tools/gate` holds it
over 8 placements and cells 2.25 and 2.75 px wide (`CELL_PX`, a setting of `mesh_sight`), with a
row for how far the mean error moves among them. M4: SCENE 13 VIEW 0, 1, 2 mean error 0.27, 0.91,
0.11 /255 (was 3.66, 7.07, 1.46), its move 0.12, 0.16, 0.08, p99 2, 21, 0; hard leaks 2.5, 11.2,
1.1 (was 773, 1,359, 307). Step 2 (dual conservative maps) is not built: the measured error is
already under one display step on average, the engine's map with its near band and exact rays
(`mesh::sunlight`) holding it; VIEW 1's p99 of 21 is a few lines along a moulding seen edge-on,
in the exact pass's pixels (acne 75 hard), named for phase 5. The plan's display-step `eps` is
not used: the gate holds the error's mean, p99 and move in 255ths of the sun.

Purpose: unblock every mesh change by making the sun judge measure physical pixel-footprint
radiance error rather than point-sampled sub-cell tessellation noise.

### What exists today

- `lib/engine/judge/sunlight.wrela` integrates the sun's disc (`theta_sun ≈ 9.3 mrad`) at one
  receiver point per pixel and counts binary `hard leaks` (reference `< 1/16`, engine `> 1/2`).
- A thin caster of width `w` at distance `d` across the sun disc blocks up to `(4/pi) * w /
  (d * theta_sun)` of the disc. A hard leak requires `d <= w / theta_sun` (~32 cm for a 3 mm
  bead), which is already in contact range.
- A 1% cell-size change moves `SCENE 13 VIEW 0` hard leaks from 754 to 882 because point sampling
  on the receiver aliases sub-cell beads.

### Steps

1. **Upgrade the sun judge to integrate over the receiver pixel's footprint.**
   - Replace the single-point receiver sample with the footprint mean of unfiltered rays on the
     unfiltered field (so sub-pixel detail is integrated physically instead of aliased by a single
     point).
   - Define the physical light tolerance `eps` as one display code step at that pixel's luminance
     after the tone curve (`Look::tone`), giving a concrete physical threshold instead of binary
     pixel counts.
2. **Use dual conservative sun shadow maps where needed.**
   - Render an inner map (proven dark) and an outer map (including boxes of thin cells: proven
     lit). Send only pixels between the two bounds to exact sun rays, keeping contact shadows
     exact via `trace_sun_near`.
3. **Run the placement-invariance kill test.**
   - Shift the world lattice across 8 placements and vary cell size by ±10%.
   - Hold the numeric footprint light-error mean and 99th percentile within the gate's slack
     (measured quantitatively, never by eye).

### Done when

- The footprint sun judge passes on both M4 and Radeon with variance across 8 lattice placements
  and ±10% cell-size shifts inside numeric slack.
- `SCENE 13 VIEW 0, 1, 2` numeric contact-shadow error does not regress.

---

## 10. Phase 3: World-anchored brick pool and continual LOD

Purpose: make a moving or turning eye cost little more than a still one, by keeping every brick
it extracted, and prove the kept mesh is the mesh a cold extraction makes.

**State (2026-11-28): steps 1, 2 and 3 built; on the M4 no resident brick is meshed again, no
watch runs short, no view is drawn late, the full audit passes and the pool judge holds 5 kinds;
the pool's passes are within 2 ms over still on four of the six views (SCENE 10 VIEW 4 2.57 ms,
SCENE 13 VIEW 3 4.4: below), and the Radeon is not run (this round of work is the M4's alone).**
A static, opaque mesh of nested rings is a `BrickPool` (`mesh::pool`). Its bricks are keyed by what their mesh reads
(`brick_key`: lattice brick, level, seam faces, hole mask, thing), every brick of a cut kept,
seam faces' too: a brick on a 2:1 seam face keeps six indices of its own slice for each quad of
the stitch across it (`count_lod_edge`, `emit_tris_lod`), and the stitch writes them there
(`finish_seam_tris`), for every extraction, pooled or not, so there is no transient tail. An
update culls and probes the cut, meshes as many misses as its frame's budget lets into new slots
(the one mesher of every extraction: `mesh_chunk_cells`, `mesh_chunk_quads`, `stitch_seams`,
`cull_cut`), and draws the cut only when every brick of it is in the pool (`pool_decide`); else
the last whole cut stays drawn and the next update takes up the rest. Slots are freed by age: each
slot is stamped by the commit that last drew it, and when what the pool may hold after an update
would pass its room, a rebase keeps the drawn cut and the most lately drawn slots up to a quarter
of the pool, moves their indices (each vertex renamed), vertices, certificates, outline records,
thin cells and exact cells into second buffers, and makes the hash again (`rebase_pool`); a kept
brick is never meshed again. Misses are dispatched for as many as the last readbacks found, twice
over and a chunk more, never past the cut's boxes' bound (`cut_bounds`): a bound sized dispatch
paid ~5 ms an update in chunks that found nothing (21 dispatches a chunk, most of them a few µs
each).

The judge (step 1): `judge::pool`, the gate's `pool` step, a run at the game's fastest and a turn,
a rebase forced a quarter of the way: the arena's courtyard (946,202 triangles, 1,654 exact cells,
470,660 outline records, 54,423 kept thin cells), the study's room (1,356,024) and its table close
up (329,590), the citadel after a walk and a turn (1,394,450), and the citadel cut to eyes round it
(1,182,894: a camera cut each eight frames, the pool full and freed as it goes), each the cold
extraction of its cut bit for bit (exact cells compared as a set: the seam's `first_seam_sight`
boxes a coarse cell twice when its slots are taken; kept thin cells compared as a set by place).
A key that ignores the hole mask fails it (1,524,398 triangles against 1,523,902), and so does a
brick that draws no triangle marked dead in a mesh made in place (its kept thin cells dropped from
the watch: the judge's cold extraction kept 51,085 of the courtyard's 54,423, and the walking
creature, meshed in place, lost 61 pixels at its outline; measured again with the rule put back,
under which the citadel's audit, a pool's, still passes).

M4, SCENE 10 VIEW 4 (running), 1080p, frames 30 to 269, the pool's passes a frame (means): cull
0.024, probe 0.015, misses 0.150, compaction 0.281 ms, no rebase in the run: 0.47 ms over still,
in step 2's target. The span is 27.9 ms, the outline's certificates (`mesh_watch*`, 6.0 ms) and the
moving kinds' extraction (2.9 ms, as still) the rest of the moving cost.

The rings (step 3) are `mesh::rings::build_ring_grids` for every ringed mesh, pooled or not, and
`build_lod_grids_distance` with its caps is gone. Level `k` reaches `2^(k+1) / (rule · pixel)`
from the eye (snapped to its parent's bricks two at a time, `RING_SLACK`), where the rule is
`CELL_PX` pixels a cell, finer for a steep field (`grid::cell_rule`: `STEEP_CELLS` past
`STEEP_LIPSCHITZ`, again past `STEEPEST_LIPSCHITZ`; the old builder hid a steep factor of 0.8 in
its fit, and the thin bolt lost its outline without it). The reach is held to what a cut may keep,
`CUT_ROOM` (half the pool's 65,536 slots), by `ring_reach`: the share of a cut's candidates the
batch's cull kept (its last readback's hits and misses: a pool update that drew nothing new
reports the drawn cut's count, not its own), steps of a quarter power of two below the rule's,
aimed at 0.7 of the room when chosen, kept while within it, grown only when a step out would keep
half of it or less and the share was read at the reach now drawn and since the eye's last jump (a
share read of another eye's cut set the citadel's reach three ways in twelve frames). A thing's
first cut takes the world's measured share (`ExtractScratch::density_prior`; one in eight before
any: a first cut at the rule's reach was the stack's 8.6 million candidates and the GPU fell
1.5 s behind). Cells coarsen (`cell_scale`) only when the reach can go no lower.

The rule's count (`rings::coarse_pixels`, the gate's `coarse` rows): one pixel in each 4 × 4
block of the frame held to its batch's drawn cut (16 per pixel cost 4.7 ms of SCENE 10's frame,
inside the frames the gate times; one in 16, each adding to the same few counts, 0.32 to 0.74 ms;
each writing a word of its own that a second kernel sums in runs, 0.11 ms: section 18). The number held is the levels a judged pixel is
drawn coarser than the rule, on average (how many times its cell halves to meet the rule's): how
many pixels are coarser at all read 877 to 1,000 of 1,000 on every scene and could show no change.
M4, 1080p: SCENE 10 still 0.96 levels (the courtyard 1.67, the near things 0.13, the arc and the
rest 0), SCENE 13 2.15 (the study's room, its reach 0.09 of the rule's, 2 to 3 levels over most
of its pixels), the Radeon's the same but SCENE 11 1.84, 14 2.09, 16 1.88. The room is what holds
them there: a cut keeps 32,768 bricks, and the rule at 1080p wants several times that of rings
that reach the same every way.

Distance-only against view-fitted with retention was decided by the old count (M4, 1080p, frames
30 to 86): the same on SCENE 10 still (547 of 1,000 against 547), and view-fitted turning 41.1 ms
with 120 late frames against distance-only's 22.3 ms with none: distance-only rings are kept, and
view-fitted rings are not built. **Open: the count that decided it could not tell the two apart;
by levels, a cut fitted to the view would stand nearer the rule (the rings' share out of view is
most of the room). It has not been measured again by levels.**

What the rule costs: SCENE 10's parry arc moves, so it is meshed every frame, and the rule wants
all 2.9 m of it at 7.8 mm (9,300 bricks, 8.6 ms on the M4, against the 4,125 the old caps let it
have). Phase 4's chart for the arc's clipped shell (no DC at all) is what pays it back.

The pool after step 2: an update that found the pool full and drew nothing new marks it jammed;
the next starts it afresh if no eighth of its slots is free of the drawn cut. The pool is sized for
the incoming cut by the measured share, not only the last drawn cut.

What the phase's three conditions read, each now a number a moving view says (`pool:`, `watch:`
and the pass table; the gate holds the first two):

- **Resident bricks meshed again** (`grid::TALLY_DOUBLED`, `TALLY_LOST`, `BrickPool::colds`): the
  bricks a pool held when it was emptied for the thing it was then filled for again, the keys it
  meshed while it held them, and the keys its hash lost. The count found the pool emptied on
  SCENE 13's moving views (59,664 bricks on view 4 and 2,760 on view 3, each run): its arenas grew
  in place (the vertices a brick doubled after an overflow; the slots and the index arena grew
  with the cut), and what is made anew is empty. Now a pool has every slot and its whole index
  arena from the first, grows its vertices' arena by a rebase into a larger one (`rebase_pool`'s
  `grow_to`), and voids an update whose misses outgrow an arena (`pool_void`: none of its bricks
  kept, its lists as it began, the reason said, and room made by age or by growth before they are
  meshed again), so no brick with a part missing is held and none is let go to be rid of one. The
  judge holds each of its five kinds through a growth and a voided update, bit for bit. M4, all
  six views: 0.
- **The pool's passes over still** (the bench's pass table, means a frame, M4, 1080p, frames 30 to
  269; still 0 on both scenes; at `724de08` and after): SCENE 10 view 3 0.98 ms, view 4 2.57 (cull
  0.61, probe 0.04, misses 0.86, the update's thin proofs 0.25, compaction 0.80: of it the cut's
  indices copied into the draw each commit, 0.53), view 5 0; SCENE 13 view 3 4.41 (its misses 2.13
  a frame after frame 120, 1.7 ms of it meshing the table's bricks, the rest of its dispatches
  under 10 µs each; frames 30 to 72 the cut still growing from cold, to 47.6 ms in one), view 4
  1.44, view 5 0. **Open: SCENE 10 VIEW 4 and SCENE 13 VIEW 3 over the 2 ms.** What is left there
  is work, not waiting: the cull and the compaction of a whole cut each update (a level whose
  grid did not move culls the same; a commit copies every drawn slot's indices, not the new
  ones'), and meshing a heavy field's bricks (phase 5's specialization, phase 4's motion by
  structure).
- **The reach held still.** A reach grew a step where its share said none fit and came back the
  next frame, out and back for as long as the eye stood (the arena's near things: an update a
  frame, 43 chunks dispatched for 4 of misses, 42 extractions in frames 30 to 120 of a still eye),
  and the share was held to no less than a 64th where the cull kept 0.7%. Now a reach grows only
  as far as its share predicts fits, the share is as read, and that batch stands at the rule's
  reach with no extraction once settled.
- **Watch runs short of their lists** (`grid::TALLY_SHORT`): none on the M4's six views (they
  were 2 to 30 a view, leaving up to 2.7 million cells unasked). Three changes ended it. A pool's
  update proves its kept thin cells for its own eye after its chunks (`prove_meshed_thin`), so a
  commit brings none due. A kept cell whose proof failed at a margin no finer than the eye's is
  given its exact cell by `thin_due` at once (7.5 million of SCENE 13 VIEW 3's 8.1 million due
  cells were such, asked each frame they were in view). And each list's slices are decided before
  its passes, so a cell put up past its list's room is given an exact cell (the watch's debt,
  `TALLY_ROOMLESS_*`, the slow exact path). A run is short now only where quads or kept cells went
  unexamined, which only the frame's dispatches running out does.

The outline's watch (its certificates and thin cells, done again each frame its eye moves) is
settled only once its own run's counts are read: each run writes its number beside its counts,
and a read put up before a run says nothing of it. The citadel's sixth eye stands where its fifth
stood, turned 45 degrees; its rings (by distance alone) kept their cut, its watch ran sized by
the fifth eye's counts, and with the fifth eye's counts read the frame was taken as settled with
454 pixels of its floor (a slab thinner than a far cell, drawn by its kept thin cells alone) as
sky. Now a sharp turn or a jump (`view_cut`, the test the extraction's cut uses) sizes the
watch's slices for its whole lists, a short verdict is its own run's (a verdict kept until the
next run was read ran the watch each frame, each read a run behind, and ten eyes never settled),
and a new run lets an older read go so its own is put up that frame (settling went from 5 frames
to 9 without). Every batch grows its reach as far as its share predicts (a step a readback, the
unpooled rule, held a falling piece of the branch past the audit's 12 frames to settle: from 0.71,
a readback and a watch a step). An exact list the watch overflows grows, and at its most the
overflow is said.

The small hole audit (160 × 90, 12 eyes, 20 kinds) passes, after these engine repairs it found:
an outline certificate held to the hole's width (`HOLE_PX` pixels across its slab, not twice it:
the crowd's near body lost a pixel at its outline); a thin cell skipped only beside a sheet across
its face (a neighbour with only some far corners inside may hold a feature thinner than a cell
going on into it: the bolt lost three pixels); no place-keyed certificates (a static citadel's far
floor, its cells taken as certified from earlier eyes, drew 203 pixels of sky; a certificate is
kept by its vertex alone, and a thin cell's proof by its place in the kept list, emptied with it);
and the audit measures a hole's
depth to the outline of the thing it is of (matter twice as far behind counts as past it), so a
near thing's outline pixel before a far thing is not a crack.

### Steps, in order

1. **A judge of the pool, first.** After a walk and a turn, the pooled mesh is the mesh a cold
   extraction of the same cut makes, bit for bit: the same triangles of the same vertices (each
   brick's indices and the vertices they name, compared by place, not by slot), the same exact
   cells, the same outline records. It replaces the path-independence test
   (`distance_grids_are_path_independent_and_rotation_invariant`, which compares grids, never a
   mesh) and is held by the gate. `quad_error_bound` and `brdf_normal_budget` (stage 3B's, read by
   no engine code) are deleted with their test.
2. **The pool frees slots as it goes.** A brick no cut has drawn for longest leaves when a slot,
   index or vertex range is wanted, instead of the pool being emptied and extracted again whole
   when full. An update fills the pool with the cut's misses up to the frame's budget even when the
   cut cannot commit, and commits when the cut is whole. The pool moves out of `extract.wrela` into
   its own module (`mesh::pool`), one path for its update.
3. **Rings by a rule, not by caps.** `build_lod_grids_distance`'s tuned caps (spans of 40 and 28
   bricks, volumes of 48,000 and 24,000, the area factors) are removed. A gated number counts the
   pixels drawn from a coarser cell than the pixel rule (`CELL_PX`) wants; each ring's reach is
   derived from that rule and the pool's size. Distance-only rings against view-fitted rings kept
   while they hold are decided by that count and the pool's cost, measured on both machines.
4. **Stage 3B only on a measurement.** The two-sided error and normal cone (`delta_pos`,
   `delta_n`) are built only if a gated measurement (the sun's judge, the hole audit, or a judge of
   the light) shows the slab certificates fail where they would not.

Stage 3C (baked `delta` cuts) is dropped: phase 0's census found 651 of the courtyard's 1,183
coarse bricks without a slab, and the pool's cuts by distance hold the moving eye without it.

### Done when

- The pool's own passes (cull, probe, misses, seam tail, compaction) cost under 2 ms over still
  on the moving views (`SCENE 10 VIEW 3, 4, 5`, `SCENE 13 VIEW 3, 4, 5`), on the M4.
- No resident brick is extracted again along those views (the pool's count of extractions of a
  key it holds is 0), and the judge of step 1 holds after a walk and a turn.
- `tools/gate --full` passes on the M4 and the Radeon.

## 11. Phase 4: State-box proofs `f(p; Theta)`, hard-CSG split, and motion by structure

**State (2026-11-28): its two conditions hold on the M4; steps 1 and 3's other methods are not
built.** A rest surface moved by a smooth map with an exact inverse is `std::field::Deformed<S,
D: Deform>`: its distance is the rest surface's at the point's source over the inverse's stretch
(a bound no greater than the distance), and the engine meshes it as a skinned template, at rest
and once (its key what the rest's distance reads, `kept_deps`), and moves each vertex by the map
(`Surface::DEFORMED`, `deform_skinned_verts`) with no projection: the surface now is the rest
surface's image. The ward is a still clipped shell moved by a radial ripple
(`world::arena::WardRipple`: each point's offset from the shell's centre scaled by `1 + w(u)/R` at
its way `u`, so its inverse divides by the same share), its halo (whose radius pulses) and its
tether things of their own (the tether met the ward with a smooth join before; now it meets it).
`the_ward_s_ripple_carries_its_shell_onto_its_surface` holds 5,400 rest points carried onto the
waving surface to 2.9e-7 m, the inverse back to 2.7e-7 m, the normals to 0.0026 rad (carried by
the compiler's derivative of the inverse, `Deform::carry`: section 18).

M4, 1080p, at `28b9933` and after, passes alone: SCENE 10's moving things' extraction 8.58 ms a
frame to 1.65 (the flames and the halo), and the ward's deformation 0.74 (`mesh_skin` 0.42 to
1.16): the ward's and flames' work 72% less; the watches of SCENE 10 5.3 ms to 0.27 (a deformed
template has no outline watch: the full audit's ward, still and waving, passes without it).
SCENE 10's span 34.46 to 24.01 ms still; moving (the gate's, frames 30 to 269) VIEW 3 40.60 to
31.73, VIEW 4 42.87 to 32.87, VIEW 5 23.06 to 17.95. The full gate on the M4 passes every step
but SCENE 10's and 14's still spans (23.98 and 20.78 against lines of 21.79 and 20.14). Not built:
step 1's state boxes (no decision read them yet), step 2 (phase 0 step 5: the kinds are each one
leaf, no operands to split), and step 3's narrow band, chart and transient methods.

**Revision 4 (2026-11-28): done on both machines** (`c707951`'s full gates, section 18). Steps 1
and 2 move to section 14, each with the measurement that reopens it; step 3's narrow band for the
flames is one of phase 7's candidates, decided by its per-pass table.

Purpose: unify dynamic proofs over field state boxes `f(p; Theta)` and select each moving kind's
mesh and ray strategy by structure at build time, with zero mixed-motion brick cracks.

### Why state boxes instead of time-only closures

GPU kernels receive structs of float state `theta`, not `fn(f32) -> S` closures. Proving over
`(space box B) × (state box Theta)` is one compiler mechanism that covers point hashing (`Theta`
is a point), cached expiry (valid while `theta in Theta`), baked worst-case moving `delta` for
Stage 3C, and parametric spell bounds.

### Steps

1. **Add state-box derivation `f(p; Theta)` to `toolchain/ir/src/derive/` and `lib/std/derive.wrela`.**
   - Derive intervals, enclosures, and parameter sensitivity bounds over `Box3 × Theta`.
   - Record each cached fact's valid `Theta` box.
2. **Split opaque CSG trees at hard joins for meshing, rejoined in the raster** (gated on Phase
   0 step 5's CSG-split kill test; Goldfeather et al. 1986, 1989 — cite in `docs/citations.md`).
   - **Opaque `Union`:** mesh operands separately and let the depth test compose them.
   - **Opaque `Intersect` / `Subtract`:** where the kill test confirms a net win, trim per
     fragment against the other operand during visibility write, skipping the trim wherever a
     brick is proven inside or outside.
   - **Smooth joins (`smin` / `smax`) and transmissive/glass surfaces:** keep a joint mesh only in
     the blend tube `|a - b| < k` (enabled by Phase 1's `k`-widened `part_bound`) and for
     transmissive kinds where inner faces would refract.
   - Also split static operands of `min` / `smin` that read no `self` (such as `ParryArc`'s
     tether) into never-changing parts.
   - Result: each operand of a moving composite gets its own cache and its own motion method, so
     two motion methods never share one brick.
3. **Select each moving operand's method by structure at build time** (and report the choice in
   `wrela pipelines` / `game/world` reports):
   - **Rigid, Skinned, Warp:** rest mesh once + transform (already exists; verified by
     `Auditing::move_eyes`).
   - **Explicit parametric graph (for smooth clipped waving sheets):** where a moving surface is
     an explicit graph over a fixed chart with static clip bounds—such as `ParryArc`'s clipped
     shell `r = R + wave(y, z, t) ± 0.036` over `(y, z)`—evaluate vertices directly on the chart
     with zero DC extraction and verified two-sided coverage.
   - **Unclipped `Displace(S, D(theta))`:** where `|D| < reach(S)` and `Lip(D) < 1` over `Theta`
     with no moving clip crease, mesh `S` once and project vertices along `S`'s normal by one
     monotone 1D root.
   - **Unstructured movers (such as flames and the pulsing torus ring):**
     - **Narrow band + proven empty-space expiry:** a corner keeps its sign while `|f(c, t0)| /
       rate` holds, and empty coarse boxes expire at `|f|_min / rate` (no arbitrary time window).
     - **Skip proven-sign corners in DC:** skip corner evaluations whose sign the brick's slab
       already proves (bit-equal to full extraction).
   - **Tiny fast transients (such as the 1.8 cm `Bolt`, 512 work):** when build-time work counts
     favour pixel-rate solving over meshing, skip DC and emit culled `ExactCell` boxes directly,
     using a per-leaf `ray` capability (closed under hard CSG, `k/4` bracket for `smin`) and 1D
     slab bracket (`2e / |l·d|`) / 1D interval Newton.
4. **Keep every fast path bit-verifiable** against full extraction where `judge::bits` applies.

### Done when

- `Auditing::move_eyes` passes with zero holes on the flame, the ward, the bolt, and a rigid mover
  on both M4 and Radeon.
- GPU extraction work for the ward and flames drops by at least 50% compared to Phase 3.

---

## 12. Phase 5: Exact-pass specialization and measured enclosure repairs

Purpose: remove the remaining exact-cell proof debt on heavy showcase assets (`SCENE 13`,
`SCENE 14`), driven by Phase 0's failure census.

### Steps

Step 1 runs before phase 4 (revision 3), its first two items first: the turned profile's
enclosure (`stick_turned`: 89 of the candlestick's 100 cells) and the flutes' steepness (the
pillars' 12,039 and the column's 5,720, from `cmul` squared).

**State (2026-11-27): step 1's first two items done.** The turned profile: where no one segment
is nearest over a box (a profile's joints, and a cell over two short segments), its distance's
enclosure is the near parts' (`kit::shapes::outline::near_parts_slope`: the gradient in the box
of the outward normals of every part near enough to be nearest, and of the joints' cones, by
Clarke's mean value theorem), not a slopeless ball. The candlestick's census at 4.8 mm: 15 of 100
cells certified within a quarter cell (11 before); slopeless in the turned profile 36 (89 before),
in the carving 11; 38 now have slopes and are curved past a quarter-cell slab (beads and coves of
a few mm at 4.8 mm cells), which is step 3's question (second order), not a first-order one. Its
enclosures stay proven sound (`candlestick_enclosures_are_sound`: 556 boxes proven, 1,585
sampled). The flutes were repaired before (`5160766`: `std::field::wave_cos` and `wave_sin`,
whose steepness the compiler bounds by `n / r0`): the pillars' derived bound is 2.35 (from
12,039), the column's flutes are `wave_sin` too.

**Revision 5 (2026-11-28): what would take the exact pass down by an order, measured first.**
The exact pass is fragments × steps × the field's work a step (370,000 marched, 6.2, about 3,700
on the desk), and the last was taken for the lever: the field evaluated whole where a cell asks a
segment or two of a profile and one element of a carving. Its kill test (`a_leg_cell_s_pruned_tape`):
a carved leg's distance as a tape (`std::derive::tape`, which now holds `round`, half to even as
the shaders round, signed zero included), pruned to each of 300 cells on its surface
(`Taped::prune`, which now also folds what reads only constants and what is one number over the
box): 2,167 operations whole, 387 a cell at 3.9 mm on the mean and 476 at 7.8 mm, about 150 where
only the lathe is near and about 1,000 on a carving, whose choices are exactly what is undecided
where the surface is. So a cell needs a fifth of the field on the mean and a half on a carving,
where the exact cells are; and a tape is interpreted, several times slower an operation than
compiled code. Neither a pruned tape at run time nor kernels specialized by cell clusters (step 2)
is the order sought: step 2's bound on the desk's exact pass is about 2.5×. What is left to
weigh, each with its bound measured before it is built:

- a carving's distance bound that is not divided by its steepest flank where its nearest element
  is gentler (steps 2.5 times as long cut the pass 35%);
- the outline's exact cells amortized over frames (each frame proves a share of the outline's
  pixels and the rest are carried by the motion of the eye), which changes what a frame promises
  of holes and is the user's to decide;
- relief drawn over its base mesh as a height (the march in a shell of the carving's height over
  the mesh, reading the motif and not the part), which would also drop the lathe's work a step.

**State (2026-11-28): step 0 done, step 1's carving repaired; SCENE 13 VIEW 3 55.5 ms on the
M4, 42 ms from its target.**

- **The census** (`game/world/thin_census.wrela`: `study_thin_census`, `leg_thin_census`,
  `study_sheet_census`). Of 300 of the table's thin candidates at 1.95, 3.9 and 7.8 mm, 110, 40
  and 11 failed; of the failing, none held the surface in its core at 3.9 and 7.8 mm and 3 at
  1.95; every one's enclosure had no slope; every one was put to a carved layer (the frieze's or
  the legs'), and the leg's lathe alone proved all 300. The cause: `Carved::slope_box` was a ball
  about its distance wherever the carving reached the box.
- **The repair** (`96ff221`). A carving's enclosure is now its part's, less its motif's range over
  the box's (s, t) (`Motif::height_range`): a blade's from its lens (0 past half its width and its
  bow from its spine, and below its cushion's height at the box's least distance from it), a
  groove's from its stroke, a row's and a ring's the union over the cells and sectors the box
  reaches, a set's, a mirror's and a pair's by their maps. Failing thin candidates 110, 40, 11 to
  30 (3 holding surface), 14, 7; the legs' 121 to 35 at 1.95 mm. Every motif's range holds every
  height at 68 points of each of 10,800 boxes 0.1 mm to 2 cm across
  (`each_motif_s_range_holds_its_heights`). SCENE 13 VIEW 3, M4 paired: 66.77 to 55.46 ms (the
  exact pass 37.00 to 24.33, the kept thin cells' watch 1.21 to 0.53).
- **Tried and not kept.** First-order forms of the motifs (the compiler's affine form of a
  blade's, a groove's or a row's one cell's height, carried through the face's coordinates):
  the table's sheet certificates within the watch's need rose on the CPU (151, 181, 199 of 300 at
  7.8, 3.9, 1.95 mm to 184, 212, 231), but the GPU's outline certificates that fail did not move
  (21,433 to 21,439 a frame on the desk), the span was 1 ms slower and `certify_watched` kept
  7.7 KB an invocation of the guard's 8. A slab per exact cell (its enclosure's plane, a ray
  clipped to it or proven empty by it before it marches): the exact pass 23.38 to 22.90 ms for
  2.5 ms of slabs. A profile passing over its far segments (bit for bit the same distance, 11.9
  of 15 segments a point passed over): the exact pass 22.8 to 24.7 ms slower on the GPU, and its
  derived ranges looser (the bound proofs' boxes sampled rose by half).
- **What the exact pass is now** (SCENE 13 VIEW 3, frame 150, the desk, a counting build): 2.38
  million fragments, of which 370,000 reach the march (the rest behind the mesh); of those 7% hit
  and 93% are proven empty, at 6.2 evaluations of the field a fragment, each about 3,700 work
  (`leg_distance_work`: a leg's 3,992, its lathe's 1,900, its three carvings' 1,670). Steps 2.5
  times as long cut it 35% and a march capped at 12 steps 30%; a tolerance of 0.1 pixel 15%. The
  pool's room is not the lever: with twice the slots the desk is drawn at the rule (0.05 levels
  coarser) and its exact pass is 21.8 ms, its outlines finer than a pixel's certificate anywhere
  so near. The compiler's Lipschitz bound of the table over its cells is 4 or more everywhere
  (`table_cell_lipschitz`), so no march can step by it. What is left is the field's cost a step
  where a cell is (the plan's step 2, by its parts: a cell of a leg reads one part of four, but
  every segment of the lathe's profile and every element of its carvings) and the steps of an
  empty ray at the outline.

**Revision 4 (2026-11-28).** Section 18 found SCENE 13 VIEW 3's 66 ms to be its exact pass
(36.7 ms at the median): about 30,000 kept thin cells a frame on the carved table whose proofs
fail, each an exact box marched at every pixel it covers; and halving a failing octant once made
the frame slower (its cells are not a level of halving from proven). So the steps are in this
order, each decided by the census before it:

0. **A census of the study's failing thin cells.** Of the table's (and the book's and the
   candlestick's) thin candidates as `classify_cells` keeps them at the cells the tour meshes
   them at, those `thin_watched` and its octants fail, each put to its cause: the surface is in
   the core (an exact cell is owed: only a cheaper exact pass or a finer mesh helps), the
   enclosure has no slope there (by layer: the carving, the turned profile, the moulding, the
   asset's dings), or it has slopes and is curved past the core's clearance (second order). With
   the clearance the core has (its sampled least distance) beside what the enclosure proves.
1. **Repair the enclosures of the classes the census finds,** largest first:
   - **Carving and profile repairs:** `Carved`'s fallback enclosure; turned profiles in `(r, y)`
     where straight segments are cones.
   - **Pruned `k`-term slab joins** (tropical polyhedra, Allamigeon, Gaubert & Goubault 2008 —
     cite in `docs/citations.md`): at an unsure `min`, both operands' slabs, dominated terms
     dropped over the box. This also gives a slab to the 651 of the courtyard's 1,183 coarse
     bricks that have none (phase 0 step 6).
   - **Two-slope linear bounds** (CROWN, Zhang et al. 2018; DeepPoly, Singh et al. 2019 — cite
     in `docs/citations.md`) only where the census shows the failures lopsided (one side of the
     plane loose).
   - **`Taylor2`** only for the cells the census finds sloped and curved past their clearance
     (the candlestick's 38 of 100, its beads and coves of a few mm at 4.8 mm cells).
   - Re-measure certified cell rates on `candlestick`, `table`, `grimoire`, `chair`, and `shelf`.
2. **Specialize the exact pass by live-part clusters** only if the exact pass is still over its
   target after step 1 (a single-part shader took 2.1 ms against 8.2 for the whole field's).
   - For static kinds whose exact pass still exceeds 1 ms after step 1, bucket exact cells by
     their live-part subsets at build time and emit specialized exact-hit kernels with dead parts
     removed and proven-redundant `smin` joins folded.
   - Gate cluster count by build-time work savings vs Vulkan build RAM (no arbitrary per-kind
     constant cap; `SCENE 6` Vulkan build RAM must not regress).
3. **Do not add `exact_quadric_hit_fs`:** any cell certified to pixel error is meshed directly
   (and lone quadric leaves can use closed-form ray casting via Sigg et al. 2006 if warranted).

### Done when

- The census and the certified cell rates of the candlestick, the table, the grimoire and the
  pillars are in this file, each failure class repaired or named with its share.
- On the M4, SCENE 13 VIEW 3's moving span is within 2 ms of SCENE 13's still span, the
  candlestick's exact cells take under 2.5 ms on SCENE 14, and SCENE 14's still span is at or
  under 16.6 ms (section 17).
- One-field rebuild time stays under 25 s on the M4, and `SCENE 6` Vulkan build RAM does not
  regress; `tools/gate --full` passes on both machines.

---

## 13. Phase 6: The parry — moving sand, contact enclosure, and instantaneous glass

**State (2026-11-27).** Steps 1 to 4 are built:

- Step 1: the thrown sand is `world::parry::SandVeil`, flung from the caster's other hand and
  spreading to its reach across the bolt's way, then falling out. Its grains are far finer than a
  pixel, so it is a medium (`engine::matter::medium::Medium`): its extinction is its mass in the
  air over what a kilogram of quartz grains 0.15 mm across takes from a beam, `(m / V) 3 Q / (4 ρ
  r)`, spread as `(1 - |q|²)²` (1.98 m⁻¹ at its middle once spread; `the_sands_cloud_holds_its_mass`
  holds its mass to 0.005%). Meshed as thousands of 12 mm clumps it took SCENE 16 to 234 ms a
  frame on the M4; as a medium 8.6 ms.
- Step 2: `engine::matter::contact` finds the earliest moment two moving surfaces share a point
  from the compiler's ranges over space and time (earliest-first boxes, a step bound, never
  samples alone): the bolt's leader meets the sand's region (`SandHull`) at 1.0000088 s, sure, in
  277 steps, the same bits every run (`the_bolt_meets_the_sand_when_the_contact_says_and_never_
  before`, which also holds that no point of the bolt's path is in the region before it).
- Step 3: the branch of glass is the bolt's path at `PARRY_HIT` kept to the sand's region then;
  its six pieces' landings are computed once at the break and kept (`ParryLoop`).
- Step 4: over a cast's moments the bolt, the branch and the sand's region are held to their
  contracts by `verify_moving_soundness` (bound and steepness over boxes of space and time, and
  how fast each changes), and every distance's work by its `@budget` at build.

SCENE 16 draws the bolt lighting the sand, the branch hanging and cooling over it, and the pieces
fallen on the court. Both machines' full gates pass it at `c707951` (M4 7.88 ms, Radeon 23.94).

**Revision 4 (2026-11-28): what is left is two checks.** The contact's moment held to the same
bits on the two machines, not only from run to run on one; and a judge of the parry's picture (the
gate holds SCENE 16's span, holes and sun, and nothing of whether its glass and its sand are
drawn as they physically are). (The Radeon's SCENE 16 span, 23.48 to 23.94 ms, is no longer a
target: the Radeon is held for correctness alone.) Step 4's proofs over a cast's parameters wait in
section 14 for the game rules that give a cast parameters.

**State (2026-11-28): two of the three checks built.** The contact's moment is held to its bits
on every machine (`CONTACT_BITS`, 1065353290: 1.0000088 s, the M4's), so each machine's gate
holds it to the other's. The glass's glow is a surface of its temperature's light
(`engine::matter::thermal::thermal_light`: Planck's spectrum weighed by the CIE 1931 observer
into linear sRGB, its luminance 0.3% off the 1948 candela's black body at platinum's freezing
point), held by `the_glass_glows_as_a_body_of_its_temperature` to Kim et al.'s Planckian locus
within 0.005 in (x, y) (0.0047 off, the observer's fit's; the single wavelength a channel it was
made from left it 0.085 off), and brought into sRGB's gamut with its luminance kept (a body below
about 1,900 K is redder than sRGB holds: 0.0126 at most). Its luminance just fused stays a stated
number: the picture states no physical unit and the glass no emissivity yet, and both are owed
before its brightness is physics. Not built: the sand's shadow on the court held to its extinction
(a judge of a drawn picture against `exp(-∫σ)` along the sun's rays).

Purpose: complete the target game scene (`SCENE 16`) with a real moving sand veil and derive the
fused glass branch from the instant the bolt meets the sand.

### Steps

1. **Make the thrown sand a moving field in `SCENE 16`** (built as a medium: its grains are far
   finer than a pixel).
   - Replace the static `veil(p)` helper in `game/world/parry.wrela` with a moving sand field
     present in `SCENE 16`'s world so both spells exist and meet at a real event time.
2. **Add a deterministic contact-enclosure solver.**
   - Given two moving surfaces `A(p; theta(t))` and `B(p; theta(t))` over a search window, use
     state-box / rate-bounded bisection with a fixed step cap to return either `None` (proven no
     contact) or a guaranteed contact enclosure `[t_enter, t_exit]` and contact box.
   - Use the lower end `t_enter` deterministically so any two machines agree to the bit.
3. **Derive `GlassBranch` at the instant of contact.**
   - A fulgurite fuses in microseconds along the instantaneous channel: define `GlassBranch` as
     `bolt(t_enter) ∩ veil(t_enter)` (do not sweep the oscillating bolt across the window).
   - Compute the six broken-piece `landing()` times once at the break event and keep them as
     state.
4. **Add build-time parametric safety proofs once spell parameter domains exist.**
   - Over the legal state box `Theta` of a cast, prove worst-case Lipschitz constant, spatial
     bound, and GPU kernel work bound at build time.

### Done when

- `SCENE 16` draws the lightning bolt, the moving sand veil, the fused glowing/cooling glass
  branch, and the falling broken pieces, and passes `tools/gate --full` on both M4 and Radeon.
- A CPU test proves the contact enclosure never misses a contact, and its `t_enter` is the same
  bits on the M4 and the Radeon (the test prints them; the gate holds them to `tools/gate.json`).
- A judge of the parry's picture is in the gate: the branch's glow held to the light a body of
  its temperature gives, and the sand's shadow on the court to its extinction, each a number
  with a line.

---

## 14. Work that is not in this plan

Each hypothesis stays out of the active phases until its listed measurement or trigger reopens it.
Any published method that later lands must be cited in `docs/citations.md`.

| Idea | Why it is not here | Measurement / trigger that reopens it |
| --- | --- | --- |
| Field-guided spatial upscaling and 4D-proven TSR | Upscaling must not hide extraction or caching faults; native 1080p must hit the bar first | Phases 3 and 4 pass the gate at native 1080p on both machines, or when targeting 4K / faster Radeon frames |
| Lighting cache upgrades: linear cached transfer for flickering emitters, Lipschitz sun-visibility spacing `(4/pi)/(d * theta_sun)` (Ward & Heckbert 1992; Arvo 1994), Fréchet static×dynamic sun bounds `max(0, Vs + Vd - 1) <= V <= min(Vs, Vd)`, and world-anchored `RadianceCache`/`SdfClipmap` | Extraction and exact cells are the measured bottlenecks today; `RadianceCache` already splits static and dynamic | Phase 0 still tables (or post-Phase-5 tables) show lighting passes dominate the remaining frame span; needs a frame-after-change light judge |
| Hybrid surface/volume microflakes (Loubet & Neyret 2017) scoped strictly to proven-thin cells (`filter_thin_cells`) | Exponential transmittance leaks light through thin opaque sheets (Vicini, Jakob & Kaplanyan 2021); SGGX at all levels recreates the dense cook | Phase 2 is done AND a gate scene has sub-pixel geometry at long distance held to a supersampled reference |
| Dense fine-grid disk cooks | Fine grids take 759 MiB to 1.2 GiB per kind (`engine-plan-ladder` census) | Only for an optional tiny warm-start cache of the coarsest 1–2 octree levels if cold start is too slow |
| A server build target | Deferred until multiplayer game rules require running fields on a server | Phase 6 is done and server spell rules exist |
| Per-brick DC vertex advection mixed with re-extracted neighbors | Breaks shared brick-face connectivity (`ae3c1c4`, 91 holes) | Do not look again |
| Subgroup frustum tracing & Bernstein ray clipping | Driver-defined fragment lane mapping violates no-driver-proofs rule; arithmetic is ~1% of exact pass; Bernstein requires derivative remainder bounds | Do not look again |
| Covariance tracing as a formal proof | Linearizes locally; occlusion has unbounded bandwidth so it estimates rather than proves | Do not look again |
| Trimmed parametric B-reps for general CSG | Watertight trimmed patch intersection is an unsolved robustness problem | Do not look again |
| State-box proofs `f(p; Theta)` (phase 4 step 1, phase 6 step 4) | No decision reads them: a moving kind's method is chosen by its structure, and a cast has no parameters yet | Game rules give a cast parameters (a spell's strength, reach or aim as state), so a build must prove a kernel over their range |
| Splitting opaque CSG at hard joins (phase 4 step 2) | Phase 0 step 5: the kinds are each one leaf (their joins written inside one `distance`), so there are no operands to split | A kind whose exact pass or extraction is led by a hard join of separate operands |
| Runtime shader compilation in the client | Adds attack surface, hitching, and driver variance | Never |
| Unbounded general SMT solvers in the build | Run time is unstable across inputs and machines | Never |

## 15. Main risks and open questions

1. **Radeon baseline and per-pass breakdown:** the Radeon's gate baseline is its full gate of
   `6c6adcc` (`94003ce`); its per-pass table is still to be taken beside the M4's.
2. **The pool's memory:** each pooled batch keeps its slots, its index and vertex arenas and an
   exact-cell arena (262,144 cells, 8 MiB) on the GPU; the pool's size is what step 3 derives the
   rings' reach from, so it is measured on both machines, not tuned.
3. **CSG split overdraw & glass (Phase 4 step 2):** Gate hard-CSG splitting on Phase 0 step 5's
   leaf certification and overdraw kill test; keep joint meshes for transmissive surfaces.
4. **Shader specialization vs Vulkan build RAM (Phase 5 step 2):** `SCENE 6` Vulkan builds already
   take 4.7 GB. Keep specialized exact-hit kernels strictly bounded by build RAM and compile time.

## 16. How to keep this plan

- Keep this file in `docs/plans/`.
- Record Phase 0's measured tables in Section 7 as soon as they run.
- Record "Done", the date, the commit, and the M4 and Radeon gate numbers at each phase heading
  when that phase completes.
- If a measurement proves a step wrong, update that step in the same commit.
- When all phases are done, remove this file.

## 17. Frame-time targets

Held after the phases (revision 3), on the gate's spans (`tools/gate`, 1080p, the mean over its
placements), each phase's measurements recorded at its heading on the way:

- Every gate scene (`SCENE 10, 11, 13, 14, 16`), still, walking and turning (`VIEW 3, 4, 5`), at
  or below 16.6 ms on the M4. (From 2026-11-28 the Radeon is held for correctness alone: its gate
  leaves `frames` out, `tools/gate`'s `HELD`, and no frame-time target is its.)
- Moving less still under 2 ms on `SCENE 10` and `SCENE 13`.
- The candlestick's exact cells under 2.5 ms on `SCENE 14` (from 8.2 ms).

**What "moving less still" measures (2026-11-28).** SCENE 13 VIEW 3 tours from the room's eye
(SCENE 13, 12.29 ms on the M4 at `c491221`) to the carving's (VIEW 1, still: 41.4 ms) and the
book's (VIEW 2, still: 24.9 ms), so most of its 55.35 ms is what its close views cost when the eye
stands, not what moving costs. The target as written holds the close views' own cost to the
room's; motion's own cost is the tour against its eyes held still. Measured with the scene's `HOLD`
(the tour's eye stops at a frame and stands; frames 40 to 99 after it, M4, 1080p): held at frames
40, 80, 120, 160 and 200, 34.1, 54.7, 42.4, 52.5 and 31.7 ms, a mean of 43.1 against the moving
tour's median of 55.35. So moving costs the tour about 12 ms, the target's 2 ms; and its views,
held, cost 32 to 55 ms, which is the target of 16.6 ms a still view and phase 5's (the exact
pass) more than any moving eye's.

Before phase 5's step 1 and phase 4, two measurements on both machines: the schedule floor (a
frame with every dispatch emptied: what submission and the passes' order cost alone), and the
7 ms of SCENE 10's 20.7 ms span that no pass of the per-pass table above 0.6 ms holds (passes
summed, the idle inside the span, the floor).

**The schedule floor, measured (2026-11-28, M4, at `6636b11` with the host's `WRELA_EMPTY_WORK`).**
From frame 25 on, every dispatch is recorded with no groups and every draw left out, the passes
as they were (the frames before run whole: a start's checks read their work back). 1080p, the
span's median, frames 30 to 89 still and 30 to 269 moving, one placement:

| Build | Span (ms) | Floor (ms) |
| --- | --- | --- |
| SCENE 10 | 33.15 | 7.25 |
| SCENE 11 | 15.34 | 1.25 |
| SCENE 13 | 14.31 | 0.70 |
| SCENE 14 | 20.54 | 0.69 |
| SCENE 16 | 9.35 | 1.03 |
| SCENE 10 VIEW 3 | 40.60 | 8.52 |
| SCENE 13 VIEW 3 | 70.05 | 4.55 |

SCENE 10's floor is its moving things' extraction made each frame: `mesh_extract`'s empty passes
alone are 2.06 ms of it (the ward's and the flames' chunks, a few hundred dispatches a frame
each holding nothing), and the rest is the passes of the watches and lights of those batches. It
is most of the 7 ms the per-pass table did not hold, and phase 4 (a moving kind meshed by its
structure, not by Dual Contouring each frame) is what removes it. SCENE 10's still span is 33 ms
now where it was 20.7 (`6c6adcc`): the ward meshed at the rule's cells (§10, 8.6 ms) and the
watches of moving batches made each frame. The Radeon's floor is not measured.

## 18. Review after phase 4 (2026-11-28)

A review of phases 1 to 4 as built (`df27765`), on the M4, with what it changed. Every number is
the M4's at 1080p unless said; a pair is `tools/bench --against`, runs interleaved.

### Faults found and repaired

| Fault | Where | Repair |
| --- | --- | --- |
| A pool's update grew (emptied) a buffer the drawn mesh is drawn from, then waited for a frame with room: the frame drew from empty buffers; and it forgot the pool's `jammed`, `stuck` and `spoiled` words before waiting, so the next frame took a pool of renamed vertices as whole | `mesh::pool::run_pool_update` | An update that emptied a buffer does not wait; the words are forgotten only by an update that runs |
| A still mesh made in place before its field was known still stayed in place till its cut changed: drawn whole by the eye's pass, and meshed whole again by the eye's first step after standing | `MeshBatch::sync_one_lod` | Moved into a pool once its field has stood a frame |
| A patch's dirty bricks were found without the lattice's `shift` (a few cm at a placement other than the world's own) | `MeshBatch::try_patch_dirty` | Each grid's corner is `grid::lattice`'s |
| A grid's far corner took a brick as `BRICK + 1` cells: a level wholly nearer than the surface could count as reaching it | `rings::grid_reached` | `BRICK` |
| `Deformed::bound` kept the rest surface's slope though the distance is over the map's stretch and the map moves points; `Deformed::lipschitz` asked the rest's steepness at this surface's reach, not its own | `std::field` | The slope is over both stretches (`Deform::forward_stretch`); the reach is times the stretch |
| On the Radeon, SCENE 13 VIEW 3 emptied a pool of 65,536 resident bricks and drew 5 frames late (`df27765`; that machine had gated no commit since phase 3's start). Three causes. A pool counted the slots its updates may have taken since the update whose read was last put up, not the one whose counts were last taken, so the updates between went uncounted where reads come back several updates late. A pool read jammed after a rebase was taken as stuck and emptied whatever its cuts' sizes (it held 65,536 slots with a drawn cut of 12,020 bricks and a new one of 13,063). And an eye cut's update, dispatched for its whole bound, was counted in the room check by the last readbacks' few misses | `mesh::pool::run_pool_update`, `took_pool_counts` | Counted since `BrickPool::read_gen`, none forgotten while unread; stuck only where the two cuts' bricks pass the pool's slots, else the next update frees by age; an eye cut's update counted by its bound. The gate's span run there, six times: 0 let go, 0 late (a report now says what a cold start found: `BrickPool::cold_last`) |
| A rebase dispatched `rebase_copy_slots` twice | `mesh::pool::rebase_pool` | Once |
| The coarse-pixel judge cost 0.32 to 0.74 ms of each frame the gate times | `rings::coarse_pixels` | A word a pixel, summed in runs: 0.11 ms, its counts the same to the bit |
| The batch's and the watch's counts were words by number (`tri_count[17]`, `c[14]`) at a hundred places | `mesh::emit`, `pool`, `extract`, `outline` | Named: `grid::TRI_*`, `outline::WATCH_*` |
| A read of a buffer in the frame's middle cut its submission (3.2 ms of SCENE 11's span when the sun's fit was read so) | `MeshSight` | Reads of counts are settled reads (`std::gpu::read_settled`) |

### What a frame no longer does

- **The eye's pass draws only what the eye may see of a pooled cut** (`mesh::pool::CutShare`,
  `MeshBatch::cull_eye`). A cut is kept all round the eye; SCENE 10's courtyard's is 3,553,524
  indices of which the eye's frustum may see 590,448. Each frame the eye or the mesh changes, the
  drawn slots are held to the frustum by their bricks' boxes and their indices copied into the
  eye's own list, while that share was last read to be no more than 0.6 of the cut (a share
  nearly the whole cut is counted and the whole list drawn: the copy costs about what the pass
  saves by the rest). Paired with the lists off: SCENE 10 still 21.66 to 20.69 ms, walking 30.70
  to 30.64, turning 17.41 to 15.76; SCENE 13 still 13.35 to 13.00.
- **The still casters' share of the sun's eye-fitted map is kept** (`MeshSight`'s `eye_static`,
  `sunlight::FIT_HOLD`, `FIT_KEEP`) while the eye, the sun and they stand and other things move:
  drawn once through a fit held with a penumbra's room, each frame's map begun from it
  (`eye_map_begin_fs`) and only the moving casters drawn over. A frame whose receivers leave the
  held fit takes the world's map (sound, at the world's texel) and says so; the next fit is held
  with twice the room. The check `MeshSight::check_eye_map` (in `extraction_report`) holds a map
  so begun to every caster drawn at once through the same view: 0 of 4,194,304 texels differ on
  SCENE 10 and 11, and no frame's receivers left. SCENE 10 paired 22.50 to 20.64 ms (the map's
  pass 2.81 to 0.92).
- **A watch run asks once a slot whether its brick is drawn and in view** (`outline::watch_slots`),
  where each quad and kept cell asked it with the slot's words loaded, and clears only those
  slots' sets (it cleared 2 million words of a pool's 65,536 slots a run): `mesh_watch` 1.80 to
  1.23 ms a frame of SCENE 10's walk.
- **The watch's proofs are not strict** (`certify_watched`, `thin_watched` and its octants): a
  proof of a cell for an eye is of this GPU's own arithmetic (the compiler's enclosures are
  widened by the target's error bounds) and no mesh's bits. The three's passes 4.04 to 1.28 ms a
  frame of SCENE 10's walk; the gate's median 31.00 to 27.63 ms, SCENE 13's tour 68.50 to 66.37.
  The watch's other kernels gained nothing relaxed (`mesh_watch` 1.19 to 1.13) and stay strict.
- **A deformed surface's normal is the compiler's derivative** (`Deform::carry`: the gradient of
  `dot(n, inverse(x))` where the point is carried), where it was three more evaluations of the
  map apart by a step: the ward's deformation 1.17 to 1.05 ms.
- **Posing is not strict** (`dc::deform_skinned_verts`): a posed or deformed vertex is this
  frame's and this GPU's. SCENE 10's skinning 1.04 to 0.48 ms a frame; its span paired 20.63 to
  20.13.
- **The ward's halo is a still hoop moved by its pulse** (`world::arena::HaloHoop`, `HaloPulse`:
  each point out from the hoop's axis by the pulse's reach, a torus of that radius exactly), a
  `Deformed` as the ward is, where a torus of pulsing radius was meshed again each frame: SCENE
  10's moving things' extraction 1.65 to 1.04 ms a frame and the halo's watch gone (0.20), passes
  alone; the span, where that work ran beside the frame's passes, 20.13 to 20.07 paired.
  `the_halo_s_pulse_carries_its_hoop_onto_its_torus` holds 3,584 rest points carried onto the
  torus to 6.4e-6 m (the ward's frame's axes are a ten-thousandth off unit) and back to 2.4e-7.

### The two machines' gates, before and after

`tools/gate --full`'s spans (ms; still: median of frames 30 to 89; moving: median of 30 to 269).
The M4's before is `df27765`'s; the Radeon's is its baseline of `6c6adcc` (it gated no commit
between: its first full gate of this work stopped on submissions held past the line while
another job ran on that machine, and passed when run again alone).

| Build | M4 before | M4 now | Radeon before | Radeon now |
| --- | --- | --- | --- | --- |
| SCENE 10 | 24.02 | 20.09 | 66.41 | 62.04 |
| SCENE 11 | 15.39 | 14.02 | 48.54 | 44.35 |
| SCENE 13 | 13.86 | 12.90 | 25.62 | 23.78 |
| SCENE 14 | 20.45 | 19.80 | 31.32 | 25.92 |
| SCENE 16 | 9.19 | 7.88 | 23.48 | 23.94 |
| SCENE 10 VIEW 3 | 31.68 | 27.17 | 96.02 | 79.03 |
| SCENE 13 VIEW 3 | 70.07 | 66.65 | 454.81 | 206.26 |
| SCENE 10 VIEW 4 | 32.87 | 30.05 | 298.59 | 95.49 |
| SCENE 10 VIEW 5 | 17.95 | 15.28 | 298.88 | 41.85 |
| SCENE 13 VIEW 4 | 20.80 | 19.31 | 75.36 | 51.54 |
| SCENE 13 VIEW 5 | 9.26 | 8.91 | 55.77 | 25.65 |

Every step of the full gate passes on both machines at `c707951` (on the M4, SCENE 10's and
14's still spans were over their lines at `df27765`): both audits and their variants, the pool
judge's 5 kinds, the sun's judge, every span, and no moving view late, short or meshing a
resident brick again. Both baselines in `tools/gate.json` are of that commit. (The Radeon's sun
on SCENE 13 VIEW 1 reads 242 hard leaks to the M4's 10, as its baseline did: not looked into
here.)

### Tried and not built

- **A share of a cut for the sun's fitted map.** The map fitted to the eye holds 82 to 100% of
  SCENE 10's pooled cuts (a caster shadows from anywhere up the sun's way), and a list made for
  it between the raster passes cost the frame 0.96 ms.
- **The compaction's copy in runs** (a lane 64 of the draw's indices, each slot found by halving
  the list): slower than 64 lanes a slot (the eye's lists 1.20 to 1.48 ms, a commit's 0.65 to
  0.78, passes alone on SCENE 10 VIEW 4).

- **A failing thin octant asked again by its own octants** (each of half the width, so of half
  its enclosure's error): on SCENE 13's tour the kept cells failed fell from 7.02 million to
  about 6 million over the run, the exact pass 36.3 to 35.0 ms, and the proofs' pass rose 1.08
  to 2.93 ms: a frame 0.7 ms slower. The cells that fail there are not a level of halving from
  proven; it is their enclosures' slopes that are missing (phase 5).
- **The watch's other kernels relaxed** (`outline_quads`, `cert_due`, `thin_due`, `watch_slots`):
  `mesh_watch` 1.19 to 1.13 ms, nothing else moved; they stay strict.

### What the measurements say is next

- **SCENE 13 VIEW 3's 66 ms is its exact pass** (36.7 ms at the median, 8 to 66): 30,000 kept
  thin cells a frame whose proofs fail on the carved table, each an exact box marched at every
  pixel it covers. It is phase 5's (the enclosures of the carving and the profile), not the
  pool's.
- **The outline's watch is 4 ms of SCENE 10's walk** (7.1 ms before its proofs were relaxed:
  the walk with no watch and none of its exact cells took 23.51 ms against 30.62). About a
  thousand cells come onto the outline each frame of the walk and are certified once each.
- **The rings spend most of a cut out of view**: the courtyard's reach stands at 0.18 of the
  rule's (1.67 levels coarser a pixel) with 83% of its cut outside the frustum. The open
  question of section 10 (a cut fitted to the view against rings by distance alone, judged by
  levels) is now also a question of the pool's room.

## 19. Phase 7: SCENE 10's span

Purpose: bring the arena (`SCENE 10`, still 20.09 ms; walking 27.17 and 30.05, turning 15.28 on
the M4 at `c707951`) to section 17's line, the one scene no phase owns once phase 5 holds the
study.

### Steps

1. **A per-pass table of SCENE 10 still and VIEW 3, 4 on the M4** at the head, passes
   alone and the idle within the span, beside the schedule floor (section 17).
2. **The largest of what it holds, in its order.** The candidates section 18 left: the outline's
   watch (about 4 ms of the walk: a thousand cells a frame come onto the outline and are each
   certified once); a cut fitted to the view against rings by distance alone (83% of the
   courtyard's cut is out of the frustum, its reach at 0.18 of the rule's), decided by the coarse
   number and the pool's room; and the flames' extraction each frame (phase 4 step 3's narrow
   band, about 1 ms). Each is built only where the table says it is the largest, and judged by
   the gate's audits and its coarse number as well as its span.

**State (2026-11-28): step 1 on the M4.** At `9a6c92d`, 1080p, passes alone (`tools/bench`):
SCENE 10 still 20.28 ms (passes summed 17.78), walking (VIEW 3) 27.14 (23.64). Still, no pass
leads: the eye 1.99, direct light 1.89, refraction 1.79, the visibility resolve 1.45, the moving
things' extraction 1.03, indirect 0.92, the sun's map 0.93, TSR 0.85. What walking adds: the
sun's map +1.61 (the still casters' share is kept only while the eye stands), the outline's watch
+2.51 (its four passes), the eye's cull of the pooled cuts +0.76, the exact pass +0.70, radiance
+0.26. So the largest of walking's cost is the sun's map and the watch; of the still frame's, the
16.6 ms line is 3.7 ms off and wants the eye's, the light's and refraction's passes each cheaper,
not one repair.

### Done when

- SCENE 10 still and VIEW 3, 4, 5 at or under 16.6 ms on the M4 (moving within 2 ms of still),
  `tools/gate --full` passes on both.

## 20. Revision 6 (2026-11-28): the frame asks the field

### What was measured first

At `d68de70`, M4, 1080p. SCENE 13 VIEW 3 (the study's tour: a room of three boxes, the carved
table and a book, from 2.9 m to 60 cm from the frieze): its passes summed 52.6 ms, of which five
ask the author's field at every pixel or cell of every frame: the exact cells 24.45, the
materials' resolve 5.55, the sun's exact rays 4.16, the outline's watch 3.65 and the exact
cells' resolve 0.40. A counting build's frame 150: 41.2 G work, 28.6 G of it (69%) in those five;
the eye's pass draws the whole mesh (a million triangles) in 1.0 ms. The exact pass runs its
9.0 G work at 0.33 T a second where the resolve runs 11.5 G at 2.06: lanes that march different
lengths wait for one another.

The bound (a build not kept: the field's call in `solve_cell_ray_lipschitz_grad`,
`trace_sun_near` and the resolve's `filter_channels` made a few operations; the same mesh, cells,
fragments and passes; the picture wrong):

| Build | Head | The exact solver's field cheap | And the sun's near rays' and the resolve's |
| --- | --- | --- | --- |
| SCENE 13 VIEW 3 span (ms) | 55.85 | 32.93 | 22.22 |
| SCENE 14 span (ms) | 19.15 | | 7.15 |

### What is built: an exact cell's kept samples (`mesh::kept`)

An exact cell's distances are asked of its field once, on a lattice of the cell 4, 8 or 16
intervals across (no coarser than `SAMPLE_PX`, 0.7, of the eye's pixel), kept 8 bits a sample in
a store every batch shares, and its pixels' rays are solved against the samples' trilinear
interpolant by the same solver, in one kernel that reads no field (`shade::kept_box_hit_fs`,
bounded at 14,585 work an invocation where the table's was 561,971). A block is held to its field
when it is made (`keep_check`: at the middle of each of its lattice's cells), and an eye draws
from it only where it stands off by no more than `KEEP_ERR_PX` (an eighth) of its pixel; else the
cell takes the next finer block, and past the last the field. A class's blocks are cut in four
segments taken in turn, the oldest let go once it has been kept half a second. A cell with no
block yet, too coarse for any, or refused for room is solved against the field as before. The
store: 131,072, 65,536 and 32,768 blocks of the three classes, about 220 MiB.

Its judge (`MeshSight::judge_kept`, the scenes' `KEPTJUDGE`, the gate's `kept` step) solves each
pixel of a kept cell both ways. SCENE 14, a frame at 1080p: of the 908 pixels the field hits in
kept cells the samples miss 101 and add 10; their hits stand 0.06 px off the field's surface on
the mean and 0.63 at most, 0.7% of them past a hole's reach; their normals 0.14 rad off the
field's on the mean. The CPU tests hold the argument (`mesh::kept_tests`): on a ball, a box and
two balls met at a crease the samples' sign differs from the field's no further than 0.011 of an
interval from the surface, on a slab an interval thick 0.39; the argument's band is 1.73.

M4, 1080p (work in progress at `a93423e`: the layers, the engine's tests and the three small
audits pass; the full gates of both machines are not run):

| Build | Head | Kept samples |
| --- | --- | --- |
| SCENE 14 span (ms) | 19.15 | 12.64 |
| its exact pass | 8.53 | 1.17 |
| SCENE 13 VIEW 3 span (ms) | 55.85 | 43.50 |
| its exact pass, and its sampling | 24.45 | 6.07 and 4.73 |

The tour is short of its bound for two reasons. Three of the four paths that ask the field are
not built (the resolve 5.5 ms, the sun's rays 4.2, the watch 3.7). And its cells are 1.8 levels
coarser than the pixel rule: of 61,000 exact cells a frame 21,000 want 8 across and 14,000 want
16 (6 and 40 times a cell at the rule's samples), 4,400 are too coarse for any block, and an eye
moving through cell sizes samples for 4.7 ms a frame. SCENE 14's made things stand at the rule.

A fault seen and not looked into: from the study's carving eye the frieze's beads are torn and
comb-edged at head too, with the exact cells solved against the field.

### Three ideas counted, and what the counts say

`game/world/certificates.wrela` (`the_made_things_parts`, `the_parts_live_at_a_pixel_of_the_
table_close`, `what_a_footprint_leaves_of_a_leg`, `what_a_footprint_leaves_of_the_table_near`,
`how_the_made_things_fold`), on each made thing's distance as a tape (`Taped::parts`,
`Taped::coarsened`):

- **Keeping a field's parts and composing them in the frame.** Cut at its joins and sums the
  table is 133 parts (126 distinct shapes up to an affine placement), the five made things 421
  (356): an author's code already folds its copies, so little is the same expression twice. At
  a pixel of the table's close view 25.8 of the 133 are live on the mean (39 at most), where the
  field pruned to that pixel is 714 of its 6,057 operations: composing kept parts would read
  about as much as asking the pruned field. Not built. (At the grain an author names, the table
  is four parts.)
- **A coarser program for a larger footprint.** With every term narrower than a quarter pixel
  over a brick of 20 pixels made its middle, a leg's brick asks 399 of 2,167 operations from
  0.6 m where pruning by place asks 404, and 1,894 where 2,121 from 100 m; the table 1,091 of
  6,057 where 1,136, and 4,178 where 4,300 from 25 m. A far brick holds more of the thing, so
  pruning by place leaves more, and dropping terms returns a tenth at most: the lathe's shape is
  no term to drop, and the tape's plain intervals find the carvings wide (the kit's stated
  ranges, `Motif::height_range`, would not; the carvings are 1,670 of a leg's 3,992 work, so
  two fifths at the very most). A far thing is cheaper by its fewer samples, not by cheaper
  ones. Not built.
- **Keys in the folded frame.** The candlestick is the same turned by a sixteenth; the shelf
  mirrors exactly in x and the grimoire in z; the table is the same turned by a half, and its
  mirrors move its distance 0.5 mm (its wear), the chair's 0.4 mm, a leg's 0.05. A store keyed
  in the folded frame keeps a half to a sixteenth of a made thing, a quarter of the table were
  its wear a layer of its own. Not built.

### What is left, largest first on the tour

1. A cut at the rule for what the eye sees (section 10's open question): the exact cells' row
   11.4 ms to about 3, the store to its first class. It trades the rings' zero lateness after a
   turn for bricks where the eye looks: the user's to decide.
2. The materials kept (5.5 ms to about 1), in blocks of the world, not carried from the last
   frame.
3. The sun's near rays from kept samples (4.2 ms to under 1).
4. The watch asking for samples once in place of a certificate each frame (3.7 ms to under 1).
5. The contract, the user's to decide: a frame of fixed time that never asks a field, a cell
   whose block is late drawn from its coarser parent. Drawn one and two levels coarse, the
   carving's close view differs from the fine at 0.16% and 0.29% of its pixels by more than
   8/255 (two runs of one build: 0.03%).
6. A gated count: the work a still frame spends in kernels that ask a field.

---

## 21. Revision 7 (2026-11-29): fifteen ideas predicted, and the ones built

Fifteen ideas for the frame were predicted from the counts above before any was built (the
predictions: a page of the work's own, not kept here). Four were chosen to build, in this order:
GPU worklists for the schedule floor, a sun map kept while the eye walks, the field factored into
proven tables at its calls of one or two numbers, and the kept samples' solver by lattice cell.
What each found and became:

**The schedule floor was three copies, not empty dispatches** (`48b9603`). At `cb01f1f` SCENE 10's
floor (`WRELA_EMPTY_WORK`) was 4.14 ms of a 19.44 ms span, but its passes emptied summed to
0.42 ms: the floor was not in them. The span's idle (`tools/bench`'s gaps) held three gaps of
0.83 ms each before `mesh_skin`: each posed batch copied its whole vertex buffer into its previous
frame's every frame (`copy`, which no pass times). The two are now exchanged. SCENE 10, M4, 1080p,
paired: 19.44 to 16.73 ms, the idle inside the span 3.19 to 0.46 ms. So GPU worklists have at
most the 0.42 ms of empty passes left on SCENE 10 still, and were not built.

**The sun's map keeps its still casters while the eye walks.** Walking added 1.61 ms of
`mesh_sun_map` (section 19) though the fit's own check (`FIT_KEEP`) holds a kept share only while
the frame's receivers are within its fit. Three things ended the share each time the eye moved:
its key held the eye's view; it waited for each still batch to be `settled`, which waits for the
outline's watch, which runs each frame the eye moves (`MeshBatch::meshed` is the triangles' half
of it); and a pooled cut changes its mesh (its `hash` holds the cut, its `still_frames` starts
again) every few frames as it follows the eye. Now a pooled batch of a still field casts still
(`MeshBatch::casts_still`), and the share follows its cut slot by slot: the slots whose brick
changed since the share took them mark the tiles their old and new boxes reach (64 a side,
`pool::sun_mark_slots`), those tiles are cleared (`sunlight::sun_tile_vs`), and every still caster
that reaches one is drawn again (`pool::sun_patch_slots`, `draw_shadow_casters`' `mode: 3`); a
caster drawn again where its tiles weren't marked writes the depth it wrote there. A build that
checks the map each frame of SCENE 10's walk (`check_eye_map`): the share kept 263 of 270
frames, patched in 59, and in 264 maps not one texel of 4,194,304 differs from every caster drawn
at once. A ceiling build (the share kept whatever changed: the picture wrong) took the walk 23.72
to 22.35 ms. Built, M4, 1080p, frames 30 to 269, paired against `48b9603`: SCENE 10 VIEW 3 (the
walk) 23.86 to 22.30 ms (`mesh_sun_map` 2.54 to 0.93), VIEW 4 (running) 27.53 to 26.81 (the map
2.56 to 1.32, and the world's map of the moving casters 1.26 to 0.72: the pooled cut is no longer
one of them), VIEW 5 (turning) 13.32 to 11.73 (the map 2.47 to 0.86).
