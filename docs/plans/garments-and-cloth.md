# Plan: body-relative tailoring, SDF-colliding cloth, and modular outfits

Status: draft for owner review on 2026-12-02, on branch `human-clay-ik` at commit `40ae264`.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

Each fact about the repository comes from the code at `40ae264`. A target with the words "first value" is an initial estimate. Phase 1 calibrates the judge against the current outfit. After that, a target changes only with a reason in the commit message.

## 1. Purpose

Outfits must look tailored, hang with real weight, and move cleanly on the articulated human body. They must draw through the engine's one path (`Store` and `Sight::draw_beside`), not through a bypass. Agents must author many distinct outfits in 150 to 250 lines each, without hand-typed 3D coordinates.

### What the current code shows

Six structural faults cause the current outfit to look like rigid rubber pipes and warped wings:

| Fault | Where | Effect |
| --- | --- | --- |
| The human body is absent from the clothed caster | `game/world/garb.wrela` (`clothed_caster`), `game/scenes/main.wrela` | Clothes wrap an empty void; inner tubes are 3 to 4 cm narrower than `human_body`; bare skin and real finger articulation are impossible |
| Multi-bone garments are cut into rigid cylinders and grouped by finish type into 7 `Joined` worlds | `game/world/garb.wrela` (`caster_garb_still`), `lib/engine/matter/world.wrela` (`Joined`) | Torso coats split into a horizontal shelf at `y = 1.15 m`; shoulders and elbows need hidden wool spheres; `smin` melts unrelated limbs together |
| Static radial sine waves imitate folds | `lib/kit/shapes/tailor.wrela` (`TailoredShell`) | Scarves look like stacked inner-tubes; pleated thighs look like corrugated hoses that rotate sideways during a run; high angular slopes inflate Lipschitz dividers |
| Flowing cloth projects onto a pelvis cylinder, and scarves use 7 rigid links against manual capsules | `lib/kit/shapes/drape.wrela` (`ClothSkirt`, `ClothSheet`), `game/world/garb.wrela` (`caster_body_capsules`) | Polar heightfields cannot fold over themselves or billow horizontally; 14.5 cm scarf links stick out like stiff rods |
| Fabric evaluates world-space noise with soot-dark albedos and no fiber sheen | `lib/kit/substances/fabric.wrela` (`Fabric::at`) | Weave texture freezes in air while cloth moves through it; dark wool and leather crush into one flat black blob from behind the shoulder |
| One outfit creates 39 static kinds (58 with `human_body`) and 10 to 14 stacked boxes at the chest | `lib/engine/march/store/cache.wrela` (`KINDS = 32`), `lib/engine/march/baked.wrela` (`HELD = 8`), `game/scenes/main.wrela` | Overflows the store; forces `SCENE 22` to bypass the store with `Sight::draw_fields`; requires 1,643 lines of magic coordinates for one outfit |

## 2. Terms

| Term | Meaning |
| --- | --- |
| Body hull | The smooth primary anatomical field (`base`) of one segment of `human.wrela`, without micro-carvings |
| Drape hull | A body hull with concavity bridging so cloth pulls taut across bone landmarks and spans across hollows |
| Fitted layer | A solid body-carried garment field offset outward from a drape hull or an inner layer, trimmed by a 2D pattern |
| Ease | The physical gap (m) between a garment layer and the body or inner layer beneath it |
| Cinch | An SDF operator that depresses an underlying layer inward under a belt, obi, or strap and raises gathered cloth beside it |
| Pattern | A 2D signed distance function in flat cloth space (`u`, `v`, m) that defines hems, vents, lapels, collars, and trim borders |
| Draped patch | A smooth $C^1$ quadratic B-spline sheet in $\mathbb{R}^3$ driven by cloth physics, trimmed by a pattern, with compression-driven folds |
| Cloth proxy | A small per-frame narrow-band 3D distance and `(u, v, side)` grid baked on the GPU from a draped patch for $O(1)$ raymarching |
| Garment bridge | A dual-bone segment that interpolates rotation across a joint (shoulder, elbow, waist, knee, glute) to keep cloth continuous |
| Linked body | A `Joined` body whose parts carry per-part join widths and a topological neighbor bitmask |
| Wardrobe slot | One named garment zone anchored to landmarks of the human skeleton (`Head`, `Collar`, `Underlayer`, `Outerwear`, `Arms`, `Waist`, `Legs`, `Boots`, `Drape`) |
| Outfit palette | A set of fabric finishes, leather finishes, metal finishes, trims, and wear parameters applied to a pattern assembly |
| Garment judge | Automated engine and kit checks that score pokethrough, standoff, joint continuity, cloth motion, value contrast, and weave lock |

## 3. Targets

All frame-time targets hold on the M4 at `2560 x 1664` display size (`1280 x 832` drawn size, `SCALE = 2`), measured with `tools/w perf` (`wrela-sim` 9-GPU predictions) and verified by `tools/w check` (and background `tools/soak` sweeps).

### Correctness and physical fit

| Subject | Target |
| --- | --- |
| Body and inner-layer pokethrough across 6 stress poses (`rest`, `turnaround`, `stride`, `squat`, `reach`, `cast`) with `human_body` enabled | `0.2 mm` or less (first value) |
| Anchored zone standoff gap (collar base, shoulders, waist obi, cuffs, boot tops) | `ease + 4 mm` or less at the 95th percentile (first value) |
| Joint axial profile step across spine, shoulder, elbow, hip, and knee | `3 mm` or less step discontinuity (first value) |
| Simulated cloth warp and weft stretch error | `2.0%` or less |
| Simulated cloth penetration into posed body and inner-layer SDFs | `0.0 mm` (strictly clear) |
| Cloth drape liveliness (rest gravity sag vs. sprint wave variance) | Rest tip within `10°` of vertical; sprint wave angular spread `>= 12°` (first value) |
| Behind-the-shoulder luminance separation between adjacent read zones | `>= 0.04` linear luminance delta or crisp specular edge separation (first value) |
| Weave stability in motion | Zero world-space weave drift on moving cloth (intrinsic `(u, v)` invariant) |

### Engine, store, and authoring scale

| Subject | Target |
| --- | --- |
| Unique `Kind`s per clothed human in `Store` | `14` or fewer (with L/R mirror sharing; `22` or fewer before mirror sharing) |
| Overlapping instance boxes at any point on a clothed human | `4` or fewer (`<= HELD = 8`) |
| Hero clothed caster frame time in `Sight::draw_beside` (M4) | `16.6 ms` or less (60 fps) |
| Active cloth proxy update + `moving` draw cost per caster (M4) | `0.25 ms` or less (first value) |
| Arena crowd (`16` clothed casters) frame time (M4) | `33.3 ms` or less |
| Code size for one complete new outfit | `150` to `250` lines (down from `1,643`) |

## 4. Rules for all phases

Obey `AGENTS.md` in every phase.

1. Run all daily builds, tests, renders, diffs, probes, and performance checks with `tools/w` (`tools/w check`, `tools/w test`, `tools/w shot`, `tools/w sheet`, `tools/w clip`, `tools/w diff`, `tools/w probe`, `tools/w perf`). Leave the warm compiler daemon and GPU server running between turns.
2. Keep the three layers. `game/` declares outfits from patterns, landmarks, and palettes. `lib/kit/` holds tailoring shapes, cloth simulation, fabric finishes, and garment judges. `lib/engine/` holds `Store`, `Joined`, and cloth proxy drawing.
3. Build each check before the code that must pass it.
4. Keep one draw path. Remove `Sight::draw_fields` from clothed gameplay and turnaround views once `Store` and `Sight::draw_beside` draw the clothed human.
5. Remove replaced methods in the same change: delete `TailoredShell`, `ClothSkirt`, `ClothTri`/`ClothSheet`, and `caster_body_capsules` when their replacements land.
6. Keep all content as fields. Do not add mesh files, texture files, or vertex asset paths.
7. Inspect still PNGs and motion strips on every visual phase before you call the phase done.
8. Cite every outside formula or paper in `docs/citations.md` in the same change.
9. Put before and after numbers from the same machine and run in every commit message.

## 5. Order of the phases

| Phase | Result | Uses the result of |
| --- | --- | --- |
| 1 | Garment judge, `KINDS = 128`, topological `LinkedJoined`, and real `human_body` inside the store | Nothing |
| 2 | Body-relative tailoring kit (`garment.wrela`), dual-bone bridges, intrinsic `(u, v)` in `Story`, and grazing microfiber `Fabric` | Phase 1 |
| 3 | SDF-colliding XPBD woven cloth, $C^1$ pattern-trimmed `DrapedPatch`, and GPU narrow-band cloth proxy in `Sight::draw_beside` | Phases 1 and 2 |
| 4 | Modular wardrobe slots, reusable 2D pattern library, and three distinct caster outfits | Phases 1 to 3 |

Reasons for this order:

- Phase 1 comes first because the judge must record baseline failures before any refactor, and the store must hold a full clothed human without overflowing.
- Phase 2 comes before Phase 3 because simulated flowing cloth must collide against the real body and the real fitted inner layers.
- Phase 3 replaces all flowing cloth before Phase 4 so every modular outfit shares one clean cloth system.

## 6. Phase 1: garment judge, unified body, and store limits — Done (2026-12-03)

Decision on Step 5: kept `Placement` rigid-only and relied on `KINDS = 128` (19 unique parts per clothed hero `<= 22` target; fits 5+ distinct clothed characters plus environment props without mirrored-handedness risk in `Store` shaders).

Purpose: measure the current outfit's faults in numbers, fix `Store` and `Joined` limits, and draw one unified clothed human (with `human_body` enabled) through `Sight::draw_beside`.

### Steps

1. **Build `lib/kit/shapes/garment_judge.wrela` (the check first).** Implement five pure-field audits:
   - Body and layer pokethrough across `rest`, `turnaround`, `stride`, `squat`, `reach`, and a new `cast_pose`.
   - Anchor standoff distance at collar, shoulder, waist, cuff, and boot zones.
   - Joint axial profile continuity across spine, shoulder, elbow, hip, and knee.
   - Cloth stretch, body SDF penetration, rest vertical sag, and sprint dynamic wave variance.
   - Behind-the-shoulder luminance zone contrast from rendered buffers.
2. **Run the judge on the current `garb.wrela` + `human_body`.** Record the baseline failure numbers in the commit message.
3. **Raise `KINDS` from `32` to `128` in `lib/engine/march/store/`.** Replace the 32-bit `patterned` mask with `vec4u` in `cache.wrela`, `boxes.wrela`, `finish.wrela`, and `store.wrela`. Update `kind_for_pair` binary search to 7 steps, `finish_tiles` to `SharedAtomics<4>`, and `finish_args` to `@compute(64)` over `(KINDS + 63) / 64` groups. Break early in `store_sorted` and `kind_holding` when `k >= kinds`.
4. **Add topological `LinkedJoined` (`joined_linked`) to `lib/engine/matter/world.wrela` and `Store`.** Add `Things::thing_linked` with a default delegation to `Things::thing`. Pass per-part join width `k_i` and a 32-bit neighbor bitmask `neighbors[i]`. Filter partner pairs in `Store::instances_sent` by the bitmask so `smin` never blends unrelated limbs. Match the exact topological rule in `LinkedJoined::field()` for reference parity.
5. **Add mirrored instance sharing (`scale_x = ±1`) to `Placement` and `Store` (or evaluate work vs. `KINDS = 128`).** Share one `Kind` and survey tree between mirrored left and right limbs where parity stays exact with `World::field()`.
6. **Composite `human_body` + rigid garment parts per anatomical segment into one unified `LinkedJoined` body.** Render `SCENE 22` through `Sight::draw_beside` instead of `Sight::draw_fields`.

### Done when

- `garb_judge` runs under `tools/w test` and reports baseline numbers for the old outfit.
- `SCENE 21` (canary) and all existing scenes show zero regression in `tools/w check` and `tools/w perf --diff`.
- `SCENE 22` includes the real `human_body` inside one `LinkedJoined` body (`<= 22` parts, `<= 4` overlapping boxes per point) and renders through `Sight::draw_beside`.
- `tools/w check` passes.

## 7. Phase 2: body-relative tailoring kit and intrinsic fabric — Done (2026-12-03)

Purpose: replace rigid cylindrical tubes and world-space weave noise with anatomical body-relative garment layers, real joint bridges, and surface-locked textile shading.

### Steps

1. **Expose the smooth `base` hulls and anatomical landmarks from `game/world/human.wrela`.** Export clean `Sculpt` base hulls per segment and a `HumanLandmarks` table (clavicles, acromion, sternum, waist, iliac crests, elbows, wrists, knees, ankles, knuckles, finger bones).
2. **Build `lib/kit/shapes/garment.wrela` (all 1-Lipschitz, verified by `verify_surface_soundness`).**
   - `drape_hull(base, slack)`: spans minor anatomical hollows while preserving bone tension landmarks.
   - `garment_layer(under, thick, ease_fn, pattern_2d, bevel_r)`: offsets outward from `under`, trims to `pattern_2d(u, v) <= 0`, rounds cut hems, and writes intrinsic `(u, v)` and hem border distance into `Story`.
   - `cinched(under, band, depth, blouse)`: pinches `under` inward along a belt/obi/strap band and adds asymmetric gathered blousing above and below.
   - `wrapped_bands(under, count, pitch, step_depth)`: builds overlapping flat leather/puttee/obi strips with crisp asymmetric step ledges (no sine waves).
   - `folded_rim(under, cut_2d, width, thick)`: builds continuous turned-back lapels and collars that ride the underlying garment surface cleanly.
3. **Add general dual-bone garment bridges to `lib/kit/motion/body.wrela`.** Generalize `glute_bridge_delta` into `joint_bridge_delta(parent_delta, child_delta, pivot_rest, weight, shift_fn)` for shoulders (`THORAX <-> UPPER_ARM`), elbows (`UPPER_ARM <-> FOREARM`), waist (`PELVIS <-> LUMBAR`), and knees (`THIGH <-> SHANK`).
4. **Upgrade `Story` (`lib/kit/shapes/made.wrela`) and `Fabric` (`lib/kit/substances/fabric.wrela`).**
   - Add `uv: vec2` (and optional `edge: f32`) to `Story`, packed into the two unused channels of `kept_of` (`vec4(..., u, v)`).
   - Update `Fabric::at` to evaluate weave, slub, seam stitching, and trim borders in intrinsic `(u, v)` coordinates when present, falling back to local `p` for unparameterized shapes.
   - Add physical grazing microfiber sheen (asperity retroreflection) to `Fabric` and calibrate dark-dye albedos (`0.045` to `0.09` linear for dark wool and leather; `< 0.02` only inside deep occlusion cavities). Cite the sheen model in `docs/citations.md`.
5. **Rebuild the body-carried caster layers over `human_body` using `garment.wrela`.** Bind glove fingers to real finger bones in `HUMAN_RIG` (or leave casting fingers bare on exposed variants).
6. **Delete `lib/kit/shapes/tailor.wrela` (`TailoredShell`) in the same commit.**

### Done when

- `verify_surface_soundness` passes for every new `garment.wrela` primitive.
- `garb_judge` passes zero pokethrough (`<= 0.2 mm`), anchor standoff, and joint continuity across all 6 stress poses with `human_body` enabled.
- Mid-torso coat shelf, shoulder/elbow ball plugs, and corrugated pipe sleeves are gone in turnaround and stride PNGs.
- Behind-the-shoulder renders show clear luminance separation across hood, shoulders, torso, waist, and legs, with zero weave swimming in motion.
- `tools/w test` and `tools/w check` pass.

## 8. Phase 3: SDF-colliding woven cloth and smooth draped patches — Done (2026-12-03)

Purpose: replace polar skirts, triangle soups, and manual capsules with real woven cloth colliding against the human SDF and drawing cleanly in `Sight::draw_beside` at 60 fps.

### Steps

1. **Upgrade `lib/kit/motion/cloth.wrela` to SDF-colliding XPBD woven cloth.**
   - Collide particles and edge midpoints directly against posed `human` + fitted inner-layer SDFs (using `distance` and finite-difference or analytic normal). Remove `BodyCapsule` and `caster_body_capsules`.
   - Separate inextensible warp/weft constraints from compliant diagonal bias shear (`shear_stiff << warp_stiff`) so cloth drapes in real diagonal folds.
   - Add dihedral bending constraints with configurable rest angles so ironed knife pleats, structured lapels, and stiffened collars hold crisp creases at rest and open during motion.
   - Support higher-resolution sheets (`10x10` to `12x12` panels; `16` to `20` scarf nodes) with deterministic substeps.
2. **Build `DrapedPatch<R, C, Pat>` in `lib/kit/shapes/drape.wrela`.**
   - Define the smooth midsurface as a $C^1$ quadratic B-spline sheet $S(u, v)$ over the simulated grid.
   - Trim the silhouette by an exact 2D `Pattern2D` SDF $d_{\text{pat}}(u, v) \le 0$ (swallowtails, vents, pointed hems, trim borders).
   - Compute local weft/warp compression $\lambda = \|\partial S / \partial v\| / L_v$ per cell and add arc-length-conserving buckling flutes where $\lambda < 1$, vanishing smoothly to zero when $\lambda \to 1$.
   - Output exact two-sided lining (`outer` vs. `inner` silk) and surface-locked `(u, v, d_pat)` in `Story`.
3. **Add a GPU narrow-band `ClothProxy` field in `lib/engine/march/` (for `Sight::draw_beside` `moving`).**
   - Once per frame, a lightweight compute pass splats/evaluates each active `DrapedPatch` into a tight local `32 x 40 x 32` `R16Float` signed distance grid plus a packed `(u, v, side, edge)` `Rgba8` / `Rgba16Float` grid.
   - Primary rays, sun shadow rays, and reflections read the proxy in $O(1)$ trilinear fetches, strictly 1-Lipschitz, with zero polygonal facets and zero self-fold root-finder failure.
   - Verify the proxy against direct slow-reference evaluation of `DrapedPatch` (`verify_field_soundness` + image diff judge).
4. **Delete `ClothSkirt`, `ClothTri`, and `ClothSheet` in the same commit.**
5. **Re-author the caster's flowing coat tails, draped hood/cowl, pleated hakama drape, and twin silk scarves as `DrapedPatch` panels.**

### Done when

- `garb_judge` passes cloth stretch (`< 2.0%`), zero SDF penetration (`0.0 mm`), and drape liveliness (rest vertical sag and dynamic sprint wave propagation) across a 2-second sprint + sudden stop + cast test.
- Proxy vs. direct-field reference passes the image judge within target.
- `tools/w perf 22 21` predicts `<= 16.6 ms` (60 fps) on M4 for the hero caster and `<= 0.25 ms` per active cloth proxy.
- Turnaround PNGs and 60 fps behind-the-shoulder + orbit clips (`tools/w sheet`, `tools/w clip`) show supple billowing fabric with zero chopstick rods, zero lampshade bells, and zero weave swimming.
- `tools/w check` passes.

## 9. Phase 4: modular wardrobe slots and three distinct outfits

Purpose: prove that agents can author many distinct, high-craft MMO outfits rapidly in 150 to 250 lines each.

### Steps

1. **Build the modular wardrobe API in `lib/kit/shapes/wardrobe.wrela`.**
   - Define standard slots: `HeadMask`, `HoodCollar`, `Underlayer`, `Outerwear`, `ArmsGloves`, `WaistRigging`, `Legs`, `Footwear`, `Drape`.
   - Build reusable 2D `Pattern2D` blocks in physical units (`cm`, `mm`): `v_lapel_bodice`, `swallowtail_coat`, `storm_mantle_cloak`, `pleated_hakama`, `wrap_trousers`, `raglan_bell_sleeve`, `cowl_hood`, `bandolier_strap`, `pointed_scarf`.
   - Separate `OutfitPalette` (dyes, weaves, sheen, trim embroidery, metal finish, wear) from geometry via `Story::piece` and border distance `d_pat`.
2. **Author three distinct caster silhouettes in `game/world/` (150 to 250 lines each):**
   - **Duelist split-coat**: open V-front obsidian wool coat with oxblood silk lining, faceted porcelain mask, knife-pleated hakama, draped cowl, and supple trailing scarves (replaces the 1,643-line `garb.wrela`).
   - **Storm-mantle scholar**: heavy layered hooded shoulder mantle over a wide belted tunic, exposed forearm skin and bare articulated casting hands (proving real `human_body` integration), leather satchel, and asymmetrical storm cloak.
   - **Glassweaver nomad**: draped multi-wrap sash and high collar over fitted quilted tunic, split desert riding skirt, wrapped puttees, and burnished brass instrument harness.
3. **Run `garb_judge`, turnaround sheets, and behind-the-shoulder motion strips on all three outfits.**

### Done when

- Each of the three outfits is 250 lines or fewer and compiles cleanly through `Sight::draw_beside`.
- All three pass every check in `garb_judge` across all 6 poses and sprint simulation.
- At least one outfit exposes bare skin and articulated hands from `human_body` with zero clipping at sleeve/collar hems.
- `tools/w check` passes with zero regressions on all existing scenes.

## 10. Risks

| Risk | Effect | What this plan does |
| --- | --- | --- |
| Mirrored `Kind` instances (`scale_x = -1`) invert triangle/gradient handedness in `Store` passes | Wrong normals or culling on right limbs | Verify with `World::field()` parity test first; if mirror sign complicates `Store` shaders, `KINDS = 128` still fits 22 unique parts per hero without mirroring |
| `ClothProxy` `32 x 40 x 32` grid aliases very thin (`2 mm`) cloth walls | Holes or thickened hems at close-up zoom | Store exact signed distance to the zero-thickness midsurface in the grid, then apply `abs(d) - half_thick` and exact `Pattern2D` edge trim analytically per ray step |
| Per-frame XPBD cloth + SDF collision costs too much CPU time for 16 casters | Frame time exceeds 33.3 ms in arenas | Use LOD substep rates by camera distance (full rate near eye, coarse/rigid fallback far from eye); measure with `tools/w perf` |
| `finish_fs` work exceeds `FINISH_WORK_MOST` on composite multi-material segments | Segments fall back to coarse brick colors | Keep `Fabric` and `garment_layer` branchless and compact; measure with `tools/w perf --diff` |

## 11. Work that is not in this plan

| Idea | Why it is not here | Look again when |
| --- | --- | --- |
| Cloth-to-cloth multi-layer self-collision between two separate simulated cloaks | High simulation cost; single-layer self-repulsion and body-SDF collision cover all planned silhouettes | Layered multi-cape outfits need it |
| Dynamic wet, burned, or torn cloth state during duels | Separate gameplay physics feature; `OutfitPalette` wear hooks leave room for it | After Phase 4 and spell-to-caster interaction land |
| Hair strand simulation | Different geometric representation (`lib/strands/`) | After Phase 4 |
| Character body morph sliders (height, build, gender) | Landmarks and body-relative `drape_hull` prepare for it, but only the current `human.wrela` rig exists today | When a second human body rig is added |

## 12. Open questions for the owner

1. **Mirrored `Kind` sharing vs. `KINDS = 128` only**: `KINDS = 128` alone already gives room for 5+ unique clothed characters plus environment props in one scene. Should Phase 1 add mirrored instance support (`scale_x = ±1`) to `Store`, or keep `Placement` rigid-only and rely on `KINDS = 128` first?
2. **Cloth proxy resolution and budget**: Storing the zero-thickness midsurface distance + `(u, v)` in a local `32 x 40 x 32` grid and applying `abs(d) - half_thick` + `Pattern2D` trim analytically avoids thin-wall voxel aliasing. Does this hybrid proxy design fit your vision for the samples engine?
3. **The three Phase 4 showcase outfits**: Are the three proposed archetypes (duelist split-coat, storm-mantle scholar with exposed casting hands, glassweaver nomad) the right visual targets for the game's lore (`docs/lore.md`), or do you want different silhouettes?

## 13. Sources

Add each source to `docs/citations.md` in the commit that first uses it:

- M. Müller, M. Macklin, N. Chentanez, S. Jeschke, and T. Y. Kim, "Detailed Rigid Body Simulation with Extended Position Based Dynamics" (*Eurographics / ACM SIGGRAPH Symposium on Computer Animation*, 2020) — XPBD cloth constraints with compliance and rest-angle bending (`lib/kit/motion/cloth.wrela`).
- C. de Boor, *A Practical Guide to Splines* (Springer, 1978) — $C^1$ quadratic B-spline surface evaluation for `DrapedPatch` (`lib/kit/shapes/drape.wrela`).
- A. Estevez and C. Kulla, "Production Friendly Microfacet Sheen BRDF" (*SIGGRAPH* 2017, Physically Based Shading course) or J. Conty / K. Zeltner sheen approximation — grazing microfiber retroreflection for wool, linen, velvet, and silk (`lib/kit/substances/fabric.wrela`).

## 14. How to keep this plan

Keep this file in `docs/plans/`.

- When a phase is done, write "Done" and the date at its heading. Put measurements in the commit message.
- If a step or a target changes, update this file in the same commit.
- When all four phases are done, remove this file.
