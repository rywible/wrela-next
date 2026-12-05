# Plan: M4 performance foundation, compiler geometry, and physical spell optics

Status: proposed plan on branch `samples-engine`. This plan builds on the completed samples engine (`docs/plans/samples-engine.md`) and lookdev pipeline (`docs/plans/aaa-and-fast-loop.md`).

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

## 1. Purpose

This plan aligns the engine and compiler with the game design in `docs/lore.md` and the signature parry in `AGENTS.md`.

The game requires five properties from the engine on the M4:

1. **Readable physical magic.** A caster reads an incoming spell during its 1.2 to 2.0 s buildup from heat shimmer, shockwaves, ionized arcs, glowing matter, and light response.
2. **Hero glass parry fidelity.** Lightning fuses sand into a rough fulgurite branch with a 2,001 K molten core inside clear silica. The branch casts dispersed caustics and shatters into curved, glowing shards without a frame drop.
3. **Sustained 60 fps combat and open-world streaming.** Duels, falling debris, 256-creature crowds, and fast travel stay within 16.6 ms and 750 MiB of store memory on the M4.
4. **Infinite-resolution carved detail.** Grimoire glyphs, ruined stone edges, and staves stay sharp up close and shimmer-free in motion.
5. **Deterministic duel replays.** Any recorded duel freezes or slows at contact and refines into an exact path-traced picture from the same field definitions.

The engine keeps one draw path (`AGENTS.md`). Every visual effect lands in `lib/engine/reference/` before it lands in the fast path.

## 2. Targets

All targets hold on the M4 at `2560 x 1664` display size (`1280 x 832` drawn size, `SCALE = 2`).

### Frame speed and memory

| Subject | Target |
| --- | --- |
| Primary visibility (`store_boxes` + resolve) | 3.0 ms or less (2.5 ms or less after Phase 5 local Lipschitz and transient depth) |
| Store memory on tour and open-world trail | 750 MiB or less (down from 1.67 GiB) |
| Tour longest late-detail run | 3 frames or less (down from 7) |
| Falling-shard shadow cubes (`SCENE 16`) | 0.25 ms or less (down from 2.7 ms) |
| Still and walk tour (`SCENE 13`) | 12.0 ms or less |
| Parry (`SCENE 16`) with caustics, internal glow, and shards | 14.0 ms or less |
| Arena (`SCENE 10`) with sea, mist, and 16,384 grains | 16.6 ms or less |
| Crowd (`SCENE 11`, 256 creatures) | 20.0 ms or less (down from 28.7 ms) |

### Visual and geometric quality

| Subject | Target |
| --- | --- |
| Sharp crease facing error (`SCENE 19`) | 0.30 degrees or less (down from 1.81 degrees) |
| Distant finish flicker (`SCENE 13`, `SCENE 1`) | 0.01% or fewer pixels a frame |
| Moving-body joint upscale error (`SCENE 18`, `SCENE 11`) | 2.0% or fewer pixels over 8/255 apart |
| Refracted molten glass (`SCENE 16`) against reference | 4.0% or fewer pixels over 8/255 apart |
| Multi-bounce flash GI response (`SCENE 16`) | 90% of bounce light in 2 frames or less, zero thin-wall leaks |
| Refractive caustic match (`SCENE 16` floor) against reference | Energy within 10% and zero missing highlights |
| Hole audit across all scenes and curved shards | 0 holes |
| Lookdev review | Pass on all hero PNG stills, `4x` crops, and MP4 clips |

## 3. Rules

Obey `AGENTS.md` in every phase.

- Start each phase with its judge or timing check. Record before and after M4 numbers in alternating pairs.
- Do not add a second draw path or a quality toggle.
- Do not add a `Material` or `Substance` attribute without its reader and its judge check in the same commit.
- Remove the replaced code path in the same commit as the new path.
- Keep every GPU dispatch below 50 ms and within the 8 KiB per-invocation `kept` guard.
- Start each new GPU pass at small resolution with `--frames 2 --timestamps --serial`.
- Cite every outside formula or paper in `docs/citations.md` in the same commit.
- Inspect still PNGs and MP4 motion clips from `tools/lookdev --compare` before you mark a phase done.

## 4. Phase order

Buy back GPU bandwidth, VRAM, and streaming speed first (Phase 1). Clean up geometry, filtering, and complex field costs next (Phase 2). Build the signature parry and readable spell optics third (Phase 3). Upgrade global lighting, off-screen reflections, and caustics fourth (Phase 4). Finish with portable transient-attachment hints, local Lipschitz over-relaxation, organic body strain, and deterministic replay refinement (Phase 5).

| Phase | Goal | Included items | Main files |
| --- | --- | --- | --- |
| 1. M4 bandwidth, memory, and dynamic shadows | Cut primary bandwidth 4x, cut store VRAM 60%, cut dynamic shadow spikes 90%, sharpen moving bodies | Perf #1, #2, #3, #4, #5 | `lib/engine/march/store.wrela`, `store/boxes.wrela`, `store/cache.wrela`, `store/finish.wrela`, `baked.wrela`, `lights.wrela` |
| 2. Compiler geometry, filtering, and fast fields | Razor-sharp creases/staves, zero distant shimmer, fast complex arenas and spells | Perf #6, #9, #10 + Visual E | `toolchain/ir/src/derive/ad.rs`, `affine.rs`, `const_fold.rs`, `lib/engine/march/survey.wrela`, `store/finish.wrela`, `lib/std/field.wrela` |
| 3. Signature parry and readable spell matter | Molten glass core, hot conchoidal shards, fulgurite crust, heat shimmer, shockwaves, thin-film wards | Visual F, H, I (fulgurite/melt), B, G | `lib/engine/march/march.wrela`, `lib/engine/matter/fragments.wrela`, `thermal.wrela`, `substance.wrela`, `game/world/parry.wrela`, `lib/engine/reference/paced.wrela` |
| 4. World radiance cache, macro-AO, and caustics | Fast multi-bounce flash GI, off-screen glossy reflections, coarse SDF AO, refractive caustics, water menisci | Perf #7 + Visual J, A (splatting), C (menisci) | `lib/engine/march/probes.wrela`, `reflect.wrela`, `march.wrela`, `baked.wrela`, `lib/engine/reference/paced.wrela` |
| 5. Portable transient targets, local Lipschitz, bodies, and replays | Backend-portable `Transient`/`DontCare` depth, faster organic marching, joint strain folds, progressive path-traced replays | Portable Perf #8 subset, #11 + Visual K, L | `toolchain/gpu/src/lib.rs`, `metal.rs`, `vulkan.rs`, `lib/std/gpu.wrela`, `store/boxes.wrela`, `matter/world.wrela`, `reference/paced.wrela` |

## 5. Phase 1: M4 bandwidth, memory, and dynamic shadows

Goal: cut primary-pass DRAM traffic by 4x, cut store memory under 750 MiB, cut falling-shard shadow cost under 0.25 ms, and remove motion blur across smooth-joined body seams.

### Check first

1. Record baseline serial pass times, median frame spans, store memory, and tour late-run length on `SCENE 10`, `SCENE 11`, `SCENE 13` (tour), `SCENE 16` (shatter frames), `SCENE 18`, and `SCENE 20`.
2. Add a `tools/upscale` check on a moving joined body (`SCENE 18` animated pose) to measure seam ghosting.

### Work

1. **Replace the 44 B/px primary G-buffer with an 8 B/px VisBuffer and front-to-back buckets (`lib/engine/march/store/boxes.wrela`, `store.wrela`, `store/finish.wrela`).**
   - Strip `box_fs` to distance-only marching. Output `(which, slot)` into an 8 B/px VisBuffer target (`R32Uint` + `R32Uint`) plus reversed-Z depth.
   - Remove `brick_slope` and `qa/qb/qc` reads from `box_fs`.
   - Bucket listed brick boxes into 8 coarse front-to-back depth slices in `box_listed` so M4 Early-Z rejects occluded bricks before fragment shading.
   - Add one resolve pass that runs once per surviving screen pixel to reconstruct world position, evaluate `brick_slope` with tight taps, and fetch `qa/qb/qc` only for non-patterned kinds.
   - Remove the old `Targets5` G-buffer writes in the same commit.
2. **Decouple the substance atlas from the distance atlas (`lib/engine/march/store.wrela`, `store/cache.wrela`, `store/codec.wrela`, `baked.wrela`).**
   - Separate `stuff_slot` from `dist_slot` in the brick index.
   - Allocate no substance brick for `BARE_BIT` (sun-only) bricks, `Field::uniform` kinds, or fine levels of patterned kinds whose finish runs in `finish_fs`.
   - Pack baked albedo and roughness into `Rgba8Unorm`.
   - Allocate `qb` and `qc` substance pages only for kinds whose `FieldFacts` prove emission, metal, transmission, subsurface, or clearcoat.
3. **Add curvature-bounded brick LOD (`lib/engine/march/survey.wrela`, `store/cache.wrela`, `store/boxes.wrela`).**
   - Record each survey cell's nonlinear error residual `a.e` from `slope_affine`.
   - Compute `max_needed_level` per cell so flat or gently curved geometry stops refining once proven geometric error is below 0.25 screen pixels.
   - Keep full refinement priority for curved carvings, hero props, and grimoires.
4. **Add projected-cone partial shadow-cube updates (`lib/engine/march/lights.wrela`).**
   - For each entry in `moved_buf`, project its `Bound` sphere onto each affected light's 6 shadow-cube faces.
   - Compute the covered tile rectangle on each face and re-trace only those tiles instead of all 6 full faces.
5. **Output smooth-min blended motion vectors for `Joined` bodies (`lib/engine/march/store/boxes.wrela`, `store.wrela`, `upscale.wrela`).**
   - In `joined_fs`, blend the previous-frame bone transforms of the part and its active partners using the exact `smin_and_weight` weights.
   - Write the blended screen velocity into the upscale motion buffer so seams stay sharp under TAAU.

### Lookdev check

Run `tools/lookdev --compare base`. Inspect `hall_tour.mp4`, `parry_clip.mp4`, `table_move.mp4`, and `SCENE 18` motion crops. Confirm zero VisBuffer seams, zero Early-Z holes, zero shadow-cube flicker during shard shatter, and crisp moving body joints.

### Done when

`store_boxes` plus resolve runs in 3.0 ms or less on `SCENE 13`. Store memory stays at 750 MiB or less on `SCENE 13` and `SCENE 20`. Tour late-run drops to 3 frames or less. `SCENE 16` falling-shard shadow cubes drop to 0.25 ms or less. `tools/gate --full` passes.

## 6. Phase 2: compiler geometry, filtering, and fast fields

Goal: make carved edges, grimoires, and thin staves razor-sharp at any distance, remove distant finish shimmer, and cut complex arena and spell field costs.

### Check first

1. Add a judge target for `SCENE 19` sharp-crease facing error (0.30 degrees or less).
2. Add a judge check for thin-part visibility at coarse LOD (chair legs and glass spurs must have 0 holes on load).
3. Record baseline `SCENE 10` direct-field pass times and `SCENE 1` / `SCENE 13` brick-bake times.

### Work

1. **Add analytic `CREASE` and `QUADRIC` survey nodes (`lib/engine/march/survey.wrela`, `toolchain/ir/src/derive/affine.rs`, `store/boxes.wrela`, `baked.wrela`).**
   - Assign unused survey tag bits `5`, `6`, and `7` to `CREASE` (sharp `min` or `max` of two planes), `SPHERE`, and `CAPSULE` / `CYLINDER`.
   - Prove `CREASE` nodes in `survey_of` by finding two candidate planes from corner gradients and verifying via `interval` that the residual `|d(p) - op(p1(p), p2(p))|` stays within `tol` across the cell.
   - Prove `QUADRIC` nodes from structural decomposition or residual interval bounds.
   - Intersect `CREASE` and `QUADRIC` nodes in closed form in `box_fs`, shadow rays, and `Baked` queries with exact analytic normals and zero brick allocation.
2. **Wire `std::derive::filtered`, NDF slope variance, and microfacet glints (`toolchain/ir/src/derive/ad.rs`, `lib/engine/march/store/finish.wrela`, `lib/engine/matter/substance.wrela`).**
   - Project screen pixel derivatives onto the surface tangent plane in `finish_fs` to compute an anisotropic 3D footprint.
   - Replace raw `m.made_of(q)` calls in `finish_fs` with `std::derive::filtered` at that footprint.
   - Extend `Variant::Filtered` in `toolchain/ir/src/derive/ad.rs` to accumulate sub-pixel bump slope variance and fold it automatically into GGX roughness (isotropic Toksvig first, then tangent-aligned anisotropy for directional grain).
   - Add footprint-scaled discrete microfacet glint reflectance in `substance.wrela` for high-frequency crystalline finishes (quartz sand and fractured silica).
3. **Add compile-time LOD octave stripping and interval thin-feature flagging (`toolchain/ir/src/const_fold.rs`, `lib/engine/march/store.wrela`, `store/cache.wrela`).**
   - Specialize `store_far` into coarse, mid, and fine brick-bake kernels so `const_fold` deletes procedural noise octaves below twice the voxel size.
   - During coarse brick baking, flag `parts` active wherever `interval_near(cell).lo <= 0.0`, without altering stored distance values, so thin features inside thick kinds never vanish before refinement.
4. **Add workgroup interval-bitmask pruning for multi-part fields (`lib/std/field.wrela`, `lib/engine/march/store.wrela`, `march.wrela`).**
   - Add a workgroup helper on `Union` / `All` / `HeldAll` collections that evaluates `interval_near` over a brick box or screen-tile frustum once per threadgroup in shared memory.
   - Store a warp-uniform active child bitmask and skip inactive CSG branches across all 729 voxels of a brick bake and across direct-field raymarches in `draw_beside`.

### Lookdev check

Run `tools/lookdev --compare phase1`. Inspect `staves_creases`, `hall_carving`, `hall_book`, `hall_tour.mp4`, `stack_approach.mp4`, and `arena_orbit.mp4`. Confirm sharp bevels and creases, zero wood or stone sparkle in motion, visible crystalline sand glints, and zero thin-feature pop-in.

### Done when

`SCENE 19` facing error drops to 0.30 degrees or less. `SCENE 13` and `SCENE 1` flicker drops to 0.01% or less. `SCENE 10` runs in 16.6 ms or less. Complex brick bakes drop by 40% or more. `tools/gate --full` passes.

## 7. Phase 3: signature parry and readable spell matter

Goal: make the lightning-sand-glass parry physically unmistakable from core to shatter, and give casters physical optical cues (heat shimmer, shockwaves, thin-film wards) to read live spells without UI icons.

### Check first

1. Add volumetric internal blackbody emission, curved conchoidal shards, GRIN ray bending, and Airy thin-film reflectance to `lib/engine/reference/traced.wrela` and `lib/engine/reference/paced.wrela`.
2. Add a `light` judge check on `SCENE 16` at both the hanging molten branch frame and the shattered falling-shard frame.
3. Add a unit test in `lib/engine/matter/fragments.wrela` verifying that curved conchoidal shards preserve exact `held == 1` partitioning and valid Lipschitz bounds.

### Work

1. **Integrate volumetric internal blackbody glow and exposed hot fracture cores (`lib/engine/march/march.wrela`, `lib/engine/matter/thermal.wrela`, `fragments.wrela`, `game/world/parry.wrela`).**
   - Expose the radial temperature shell profile from `thermal::cooled` to `GlassBranch` and `BranchShard`.
   - Inside `refract_glass`'s existing 14-step interior march, look up shell temperature from signed interior depth `|dv| / radius` and accumulate `emissive(T) * exp(-sigma_a * path)` along the refracted ray.
   - In `Fragment::channels(p)`, query `self.base.distance(p)` so original exterior skin renders at the cooled surface temperature (1,575 K) while newly cleaved interior faces expose the 2,001 K molten core.
   - Allow broken shards to cool over time after `PARRY_BREAK` (either by keeping active cooling shards in `draw_beside` until cool or via a per-instance thermal age fed to `finish_fs`).
2. **Upgrade `Fragment` to curved conchoidal fracture surfaces and 3D cut cross-sections (`lib/engine/matter/fragments.wrela`, `edits.wrela`).**
   - Perturb each shared Voronoi bisector plane `(i, j)` by an antisymmetric 3D conchoidal wave scaled by material `Fracture` toughness, keyed by canonical unordered pair `(min(i, j), max(i, j))` with sign `sign(j - i)`.
   - Expand `Cell::interval` by `+/- amplitude` and `Fragment::lipschitz` by `1.0 + max_slope` so sphere tracing and audits remain exact.
   - Expose distance-to-original-skin on `Fragment` and `edits.wrela` cuts so sliced wood, stone, and glass automatically show raw, unoxidized 3D interior grain and strata.
3. **Add sintered fulgurite crust and parametric melting fields (`game/world/parry.wrela`, `lib/engine/matter/edits.wrela`).**
   - Blend high-frequency sintered quartz nodules (`smin`) onto `GlassBranch` where its boundary meets `SandVeil`, grading roughness from gritty sand crust to smooth glass core within `@budget(work: 1024)`.
   - Establish the parametric direct-field pattern in `draw_beside` for actively melting or slumping matter (wax, ice, fused stone), committing the solidified shape back into `Store` when change stops.
4. **Add GRIN ray bending and refractive spell envelopes (`lib/engine/march/march.wrela`, `game/world/parry.wrela`).**
   - Inside `refract_glass`'s interior march, bend `cur_dir` along the refractive-index gradient `grad(n(T))` for thermal lensing inside molten glass.
   - Represent rising heat plumes (braziers, cooling glass) and wind or parry compression shockwaves as low-IOR (`1.001` to `1.02`) transmissive direct fields routed through `refract_glass`, reusing its existing screen-space HDR and `Baked` fallback rays for clean silhouettes.
5. **Add spectral Airy thin-film interference (`lib/engine/matter/substance.wrela`, `lib/engine/march/march.wrela`, `lib/engine/reference/traced.wrela`).**
   - Add film thickness (nm) to `Substance` together with its BRDF reader in both `march_light` and `paced.wrela`, and a judge check on a wet basalt / ward test view.
   - Apply thin-film reflectance to translucent duel wards (`docs/lore.md` section 8), wet arena basalt, puddles, and heat-tempered metal, plus subtle grazing Fresnel-polarized stress tint in high-Biot cooling glass.

### Lookdev check

Run `tools/lookdev --compare phase2`. Inspect `parry_strike`, `parry_glass`, `parry_shatter`, `arena_hero`, `parry_clip.mp4`, and `arena_orbit.mp4`. Confirm incandescent core visible through clear refractive glass, white-hot freshly cracked conchoidal faces cooling in flight, rough sintered fulgurite edges, clean heat shimmer around silhouettes, and subtle iridescent sheen on wet basalt and duel wards.

### Done when

`SCENE 16` molten branch and shattered shards pass the updated `light` judge within 4.0%. `fragments.wrela` tests and full hole audit report 0 holes. `SCENE 16` holds 14.0 ms or less. `tools/gate --full` passes.

## 8. Phase 4: world radiance cache, macro-AO, and caustics

Goal: replace slow 1-bounce probe lag and SSR-only reflections with fast multi-bounce global illumination, off-screen glossy reflections, coarse SDF occlusion, real-time refractive caustics, and water contact menisci.

### Check first

1. Add `light` judge cases for:
   - a lightning flash bouncing twice into a stone alcove within 2 frames;
   - an off-screen glowing emitter reflected in wet basalt;
   - refractive caustics projected from the glass branch onto the sand floor;
   - a thin wall separating sunlit space from a dark room (0 light leak).

### Work

1. **Add a world-space sparse surface radiance cache (`lib/engine/march/radiance_cache.wrela`, `probes.wrela`, `reflect.wrela`, `march.wrela`).**
   - Keep `Store` bricks pure kind-local geometry.
   - Add a 16 to 32 MiB world-space 4-way GPU spatial hash keyed by quantized `(world_pos, quantized_normal, cascade_level)` using the hash layout from `store/cache.wrela`.
   - Update visible and emitter-touched cache cells each frame by tracing short rays through `Baked::Beside`, feeding direct lights plus previous-frame cache radiance for multi-bounce GI with 1 to 2 frame flash response and zero thin-wall leakage.
   - On SSR miss in `reflect.wrela`, trace a coarse `Baked` cone ray and read the radiance cache at the hit for full, stable off-screen glossy reflections on wet basalt, armor, and glass.
   - Remove the old slow 64-frame probe update path in the same commit.
2. **Add coarse `Baked` SDF macro-AO and bent normals (`lib/engine/march/reflect.wrela`, `march.wrela`).**
   - Extend half-res `contact_ao_trace` with 2 to 3 coarse-level hardware-trilinear SDF taps in `Baked` (at 0.25 m, 0.70 m, and 1.50 m along `n` and tilted hemisphere axes).
   - Output combined micro-plus-macro AO and a bent normal to occlude diffuse sky and radiance-cache GI under arches, inside ruins, and beneath casters.
3. **Add forward refractive caustic splatting (`lib/engine/march/caustics.wrela`, `march.wrela`).**
   - Run only when transmissive kinds are visible (`do_refract`).
   - Trace a 64 x 64 to 128 x 128 grid of rays from the sun and dominant local emitters through transmissive bounding boxes (`GlassBranch`, `BranchPiece`, sea surface).
   - Refract rays via `snell` with 3-channel RGB dispersion offsets, march to the receiver surface in `Baked`, and scatter-splat energy into a filtered caustic buffer composited in `march_light`.
4. **Add SDF-proximity water menisci and contact dampness (`lib/engine/march/march.wrela`, `store/finish.wrela`).**
   - Where a water or wet surface lies within capillary reach of neighbor `Baked` geometry (rock-sea border, boots on wet basalt, glass shards on damp sand), tilt the surface normal smoothly into a concave meniscus and darken/gloss the adjacent contact rim.

### Lookdev check

Run `tools/lookdev --compare phase3 --debug-views`. Inspect `parry_strike`, `parry_glass`, `arena_hero`, `hall_carving`, `parry_clip.mp4`, and `arena_orbit.mp4`. Confirm instant blue-white multi-bounce lightning illumination, stable off-screen pillar and brazier reflections in wet stone, sharp dispersed caustic ribbons under the glass branch, deep architectural occlusion, and realistic water menisci along stone edges.

### Done when

All new `light` judge cases pass. Flash GI reaches 90% in 2 frames or less with zero thin-wall leaks. `SCENE 10` holds 16.6 ms or less and `SCENE 16` holds 14.0 ms or less. `tools/gate --full` passes.

## 9. Phase 5: portable transient targets, local Lipschitz, bodies, and replays

Goal: eliminate wasted depth-target writeback through a backend-portable lifetime hint, accelerate organic surface marching, add physical joint folds on casters, and enable deterministic path-traced duel replays.

### Check first

1. Measure M4 sustained frame times across a 5-minute `SCENE 13` tour and `SCENE 11` crowd run to capture thermal throttling baseline.
2. Add a `bodies` judge test for joint compression fold parity between `joined_fs` and `SmoothUnionAll`.
3. Add a deterministic replay test on `SCENE 16` verifying bit-identical geometry between live playback and progressive `paced` refinement.

### Work

1. **Add portable `Transient` attachment lifetimes and `DontCare` store actions (`lib/std/gpu.wrela`, `toolchain/gpu/src/lib.rs`, `metal.rs`, `vulkan.rs`, `lib/engine/march/store.wrela`).**
   - Expose a backend-agnostic `Transient` texture lifetime and `DontCare` pass store action for depth and scratch render-pass attachments that no later pass reads.
   - Lower `Transient` + `DontCare` to `MTLStorageMode::Memoryless` + `MTLStoreAction::DontCare` in `toolchain/gpu/src/metal.rs`.
   - Lower the same hint to `VK_IMAGE_USAGE_TRANSIENT_ATTACHMENT_BIT` (with `VK_MEMORY_PROPERTY_LAZILY_ALLOCATED_BIT` where supported, else device-local) + `VK_ATTACHMENT_STORE_OP_DONT_CARE` in `toolchain/gpu/src/vulkan.rs`.
   - Keep the VisBuffer resolve as a standard cross-API pass (8 B/px fits comfortably in M4 SLC and desktop GPU L2) so engine code stays 100% API-agnostic.
2. **Add local Clarke-Lipschitz steepness and Keinert safe over-relaxation (`lib/engine/march/survey.wrela`, `store/cache.wrela`, `store/boxes.wrela`).**
   - Compute and store local steepness per survey cell using `toolchain/ir/src/derive/lipschitz.rs` instead of applying one worst-case `m.steep` across the whole kind.
   - Enable Keinert safe over-relaxation (`over` 1.4 to 1.6 with automatic step-back when spheres do not overlap) in `box_fs` and `sun` marches for faster convergence on eroded basalt, bark, and organic terrain.
3. **Add strain-driven organic body folds (`lib/engine/march/store/boxes.wrela`, `lib/engine/matter/world.wrela`).**
   - Put a shared joint-strain helper in `lib/engine/matter/world.wrela` driven by the `smin_and_weight` overlap scalar.
   - Apply subtle compression-fold normal perturbation and stretched-skin subsurface modulation in both `joined_fs` and `SmoothUnionAll` so caster robes and limbs crease naturally in duels while matching the `bodies` judge.
4. **Enable deterministic path-traced freeze-frame and slow-motion replays (`lib/engine/reference/paced.wrela`, `lib/engine/march/post.wrela`, `game/scenes/main.wrela`).**
   - Wire the existing paced path tracer (`paced.wrela`, optionally tracing `Baked::Beside` for 10x faster convergence) to accumulate progressive samples during deterministic duel freeze-frames and slow-motion contact replays (`docs/lore.md` section 8).
   - Add physical thin-lens aperture jitter (depth-of-field bokeh) and HDR optical aperture diffraction starbursts for incandescent sources (`> 1,500 K` glass and `30,000 K` lightning).
   - Keep this strictly as the deterministic replay/reference path, never a runtime graphics-mode toggle.

### Lookdev check

Run `tools/lookdev --compare phase4` plus a 5-minute sustained M4 tour run and a slow-motion `SCENE 16` replay capture. Inspect `parry_glass` (live vs. accumulated replay), `SCENE 18` joint close-ups, and sustained thermal frame curves.

### Done when

Primary visibility plus resolve drops to 2.5 ms or less on `SCENE 13`. `SCENE 11` (256 creatures) holds 20.0 ms or less. Sustained 5-minute M4 tour holds 12.0 ms or less without throttling. `bodies` judge, hole audit, and full `tools/gate --full` pass.

## 10. Deferred and excluded items

These items are intentionally excluded or deferred from this plan.

- **Metal-specific `imageblock` tile shading (Apple-only part of Perf #8).** Excluded. Metal `imageblock` tile kernels are Apple-only and do not map cleanly to desktop Vulkan GPUs without splitting engine shader code. The 8 B/px VisBuffer already stays small (~8.5 MB at drawn size) and fits in M4 SLC and desktop L2 caches. If in-pass pixel-local fusion is ever needed later, expose it strictly as a portable fragment pixel-local read (`[[color(N)]]` on Metal, `VK_KHR_dynamic_rendering_local_read` with automatic two-pass fallback on Vulkan) so the engine keeps one portable code path.
- **Automatic cross-rate hoisting from `rates.rs` to GPU workgroup codegen (Perf #12).** Deferred. It requires a deep IR and workgroup-memory transform. Phases 1 and 2 already reduce `finish_fs` and brick-bake costs by 40% to 60%. Revisit only if future multi-layer open-world biome finishes exceed the `finish_fs` budget.
- **Real-time per-pixel compiler-AD MNEE caustics (original Visual A).** Excluded. Baked `R16Float` bricks are piecewise trilinear and hardware-quantized, not C2 continuous. Forward caustic splatting (Phase 4) achieves real-time dispersed caustics on both direct fields and baked shards within M4 budgets.
- **2nd-order compiler-AD Hessians over baked bricks (original Visual C).** Excluded. Primary rays never run field distance code on baked kinds, and 2nd finite differences on `R16Float` bricks are noisy. SDF proximity menisci (Phase 4) and 1st-order AD filtered slope variance (Phase 2) deliver the visual gains cleanly.
- **60 Hz continuous melting via CPU `Store::reshaped` (original Visual I part 2).** Excluded. `Store::reshaped` re-surveys on the CPU and is built for discrete cuts and craters (`SCENE 12`). Continuous melting uses parametric direct fields in `draw_beside` (Phase 3) and commits to `Store` on solidification.
- **Per-light SDF cone-traced soft shadows replacing shadow cubes (original Visual J part 2).** Excluded. Projected-cone partial shadow-cube updates (Phase 1, 0.25 ms) are an order of magnitude faster than per-pixel cone marching for dynamic local lights.

## 11. Risks

| Risk | Mitigation |
| --- | --- |
| Phase 1 VisBuffer resolve increases ALU or register pressure in `finish_fs` | Keep resolve lean (`brick_slope` + non-patterned substance fetch only) and verify occupancy with `KernelReport` (`toolchain/gpu/src/metal.rs`). |
| Phase 2 `CREASE` residual-interval proofs slow CPU survey build times | Cache all survey trees on disk (`trees/`) and bound residual checks to cells whose `slope_affine` error exceeds `tol`. |
| Phase 2 `std::derive::filtered` exceeds the 8 KiB `kept` guard on complex finishes | Keep `FINISH_WORK_MOST` enforced, start with scalar Toksvig slope variance before full 2x2 tangent covariance, and measure `kept` on every scene. |
| Phase 3 curved conchoidal shards introduce holes or gaps between pieces | Use strictly antisymmetric pair-waves (`d_ij == -d_ji`), add analytical interval and Lipschitz margins, and gate on `the_pieces_of_a_thing_are_all_of_it` plus `audit full`. |
| Phase 4 radiance cache causes shimmer or hash collisions in dense scenes | Use 4-way associative buckets (matching `store/cache.wrela`), temporal hysteresis with emitter-driven reset, and a dedicated thin-wall leak judge. |
| Phase 5 `Transient` attachment hints misconfigure Vulkan image usage flags | Keep the `Transient` flag strictly in `toolchain/gpu` with unit tests in `toolchain/gpu/tests/` covering both `metal.rs` and `vulkan.rs` fallback paths. |
