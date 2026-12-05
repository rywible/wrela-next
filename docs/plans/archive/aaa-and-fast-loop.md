# Plan: fast build loop, lookdev, and high-quality engine

Status: draft plan on branch `samples-engine` (base commit `c52d308`). All phases of
`docs/plans/samples-engine.md` are complete. This plan builds on top of that base.

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or
one fact.

## 1. Purpose

This plan has three goals.

1. Make the edit, build, test, and gate loop fast on the M4.
2. Raise the visual quality and the frame speed of the engine to feature-film standards on the M4.
3. Make visual lookdev with still pictures and motion videos a required check in every phase.

The engine keeps one draw path (`AGENTS.md`). Each phase adds its check first. Then it builds the
change, inspects still pictures and videos, and removes the old path in the same commit.

The visual target is the signature image of `AGENTS.md`. One caster throws lightning. The other
throws sand into its path. The lightning melts the sand into a glowing branch of glass that hangs
in the air and breaks.

## 2. Targets

All targets hold on the M4 at `2560 x 1664` display size (`1280 x 832` drawn size, `SCALE = 2`).

### Build, lookdev, and gate speed

| Subject | Target |
| --- | --- |
| Single-scene edit to picture (`tools/fast`) | 10 s or less (warm cache) |
| Lookdev capture (`tools/lookdev`, 5 hero stills + 2 clips) | 45 s or less |
| Metal pipeline startup on warm launch | 50 ms or less |
| Full `tools/gate` run | 50% or less of `c52d308` wall time |
| `tools/gate --quick` run | 60 s or less |
| Rebuilds of `game/scenes` in `tools/gate` | 12 or fewer (down from 26+) |

### Frame speed (M4, 2560 x 1664)

| Subject | Target |
| --- | --- |
| Still and walk scenes (`SCENE 13` tour) | 16.6 ms or less (60 fps) |
| Arena (`SCENE 10`) and parry (`SCENE 16`) | 16.6 ms or less (60 fps) |
| Heavy crowd (`SCENE 11`, 256 creatures) | 22.0 ms or less |
| Primary visibility (`store_boxes` + `store_finish`) | 3.5 ms or less (down from 8.06 ms + finish) |
| Secondary rays (`store_sun` + reflections + GI) | 5.0 ms or less |
| Lighting, volumetrics, post-process, and upscale | 5.0 ms or less |

### Visual quality

| Subject | Target |
| --- | --- |
| Refracted glass (`SCENE 16`) against reference | 4.0% or fewer pixels over 8/255 apart |
| Reflective surfaces against reference | 4.0% or fewer pixels over 8/255 apart |
| Subsurface wax (`SCENE 14 VIEW 1`) against reference | 4.5% or fewer pixels over 8/255 apart |
| Moving table upscale (`SCENE 13 VIEW 7`) | 2.5% or fewer pixels over 8/255 apart (down from 5.45%) |
| Distant grain shimmer (`SCENE 13`, `SCENE 1`) | 0.02% or fewer flicker pixels a frame |
| Probe GI response to a flash (`SCENE 16`) | 90% of bounce light in 4 frames or less (down from 64) |
| Lookdev visual review | Pass on all hero stills, diff sheets, and MP4 motion clips |

## 3. Rules

Obey `AGENTS.md` and `docs/plans/samples-engine.md` section 5 in each phase.

- Do not add a second draw path or a quality toggle.
- Do not add a neural network upscaler (`docs/plans/samples-engine.md` section 8).
- Add each visual effect to `lib/engine/reference/` before you add it to the fast path.
- Keep `Picture::colour` in linear display-toned colour so all judges continue to work.
- Start each new GPU pass at a small size with `--frames 2 --timestamps --serial`.
- Measure before and after on the M4 in alternating pairs. Record the numbers in the commit message.
- Capture and inspect still PNGs and MP4 videos directly before you call any phase done.
- Turn every flaw you find by eye into a number or judge check (`AGENTS.md`).
- Cite every outside formula or paper in `docs/citations.md` in the same commit.

## 4. Lookdev workflow

Numbers catch regressions. Pictures and videos catch flat lighting, dead materials, ghosting,
shimmer, and bad timing. Use both on every phase.

### Hero lookdev shots (still PNGs, 2560 x 1664)

| Shot | Scene | What to inspect |
| --- | --- | --- |
| `parry_strike` | `SCENE 16` (strike frame) | Lightning bloom, volumetric sand glow, flash GI bounce |
| `parry_glass` | `SCENE 16` (glass frame) | Glass refraction, dispersion, Beer-Lambert tint, thermal core |
| `parry_shatter` | `SCENE 16` (break frame) | Falling refractive shards, contact light, zero ghosting |
| `arena_hero` | `SCENE 10 VIEW 0` | Wet basalt reflections, sea refraction, mist shafts, braziers |
| `hall_carving` | `SCENE 13 VIEW 1` | AD bump relief, oak grain filtering, contact AO, brass gloss |
| `hall_book` | `SCENE 13 VIEW 2` | Leather pores, paper strata, fine crease sharpness |
| `candle_night` | `SCENE 14 VIEW 1` | Wax subsurface glow, soft local shadow, night exposure |
| `staves_creases` | `SCENE 19 VIEW 0` | Thin staves, sharp crease edges, zero rounding |

### Hero lookdev clips (MP4 videos via `wrela-host --every 1` and `ffmpeg`)

| Clip | Scene | What to inspect in motion |
| --- | --- | --- |
| `parry_clip.mp4` | `SCENE 16` (full parry) | Flash-to-glass-to-shatter timing, GI speed, bloom, reactive TAAU |
| `arena_orbit.mp4` | `SCENE 10 VIEW 3` | Reflection stability on wet stone, fog shafts, moving grains |
| `hall_tour.mp4` | `SCENE 13 VIEW 3` | Wood grain shimmer, LOD pop, reflection denoising, contact AO |
| `table_move.mp4` | `SCENE 13 VIEW 7` | Motion sharpness, disocclusion cleanliness, zero trailing |
| `stack_approach.mp4` | `SCENE 1 VIEW 1` | Distant micro-detail stability, aerial perspective, zero flicker |

### Review protocol

1. Run `tools/lookdev --baseline <dir>` before the phase starts.
2. Run `tools/lookdev --compare <baseline-dir>` after each major change.
3. Generate side-by-side before/after PNGs, `4x` zoomed crops of key details, and amplified diff
   maps.
4. Encode MP4 clips with hardware H.264 (`h264_videotoolbox` via `/opt/homebrew/bin/ffmpeg`).
5. Inspect every still PNG, contact sheet, and MP4 clip directly with native image and video
   input.
6. Log every visual defect seen in stills or video. Fix it or add a judge check before moving on.

## 5. Phase order

Build the fast loop and lookdev rig first (Phase 0). Every later phase runs and verifies faster
because of it. Buy back GPU time (Phase 1) before adding heavy lighting (Phases 2 to 4). End with
a dedicated hero lookdev pass (Phase 5).

| Phase | Goal | Main files |
| --- | --- | --- |
| 0. Fast devloop and lookdev rig | Cut build/gate time; add `tools/fast` and `tools/lookdev` | `tools/`, `toolchain/gpu/`, `toolchain/lower/`, `game/scenes/` |
| 1. M4 speed foundation | Visibility buffer, TBDR memory, `Baked` hardware filter and buffers | `lib/std/gpu.wrela`, `lib/engine/march/store.wrela`, `baked.wrela`, `toolchain/gpu/src/metal.rs` |
| 2. Wire existing materials | Linear HDR, bloom, auto-exposure, refraction, AD bump, SSS, multi-scatter GGX | `lib/engine/reference/`, `lib/engine/march/march.wrela`, `upscale.wrela`, `substance.wrela` |
| 3. AAA lighting and atmosphere | Hybrid reflections, SDF contact AO, LTC area specular, froxel volumetrics, fast GI | `lib/engine/march/probes.wrela`, `lights.wrela`, `march.wrela`, `lib/kit/sky/atmosphere.wrela` |
| 4. Compiler superpowers | GPU `filtered` + NDF roughness, auto-`f16`, 2-plane crease nodes, upgraded TAAU | `toolchain/ir/`, `lib/engine/march/survey.wrela`, `store.wrela`, `upscale.wrela` |
| 5. Hero lookdev calibration | Calibrate glass parry, arena, materials, lighting, and tone by stills and video | `lib/kit/`, `game/look/`, `game/world/parry.wrela`, `game/world/arena.wrela` |

## 6. Phase 0: fast devloop and lookdev rig

Goal: cut iteration time to seconds and establish the still-plus-video lookdev baseline on
`c52d308`.

### Check first

Measure and record baseline wall times on `c52d308` for:
- one `tools/wrela build game/scenes` edit cycle after touching `lib/engine/march/march.wrela`;
- one `tools/gpu` launch of `SCENE 13` (time to frame 1);
- `tools/gate --quick` and full `tools/gate`.

### Work

1. **Add `MTLBinaryArchive` pipeline cache (`toolchain/gpu/src/metal.rs`).**
   - Hash each MSL source, entry name, target format, blend state, depth state, and GPU driver
     version.
   - Store compiled Metal pipelines in `$HOME/.wrela/metal-cache`.
   - Load matching pipelines from the archive instead of calling `newLibraryWithSource`.
2. **Share MSL across render states (`toolchain/lower/src/gpu.rs`).**
   - Remove raster state (`cull`, `depth`, `blend`) from the shader-emission key.
   - Emit one `.metal` file per unique shader body. Bind multiple render pipeline descriptors to it.
3. **Make scene view and judge settings runtime inputs (`game/scenes/main.wrela`, `tools/gate`, `tools/upscale`).**
   - Move `VIEW`, `JUDGE_AT`, `FLICKER_FROM`, `FLICKER_TO`, `LIGHT_LOOKS`, and `SCALE` to runtime
     host arguments.
   - Keep `SCENE`, `JUDGE`, `FLICKER`, and `LIGHT_JUDGE` as compile-time constants so dead passes
     still fold away.
   - Build each scene once per `tools/gate` run instead of once per view.
4. **Stop `still` runs when the store settles (`lib/engine/march/store.wrela`, `tools/gate`).**
   - Run the judge after 8 consecutive frames with zero late bricks (capped at `STILL_AT`).
   - Pass `--until "baked judge:"` in `step_still` and `step_bodies`.
   - Combine judge and serial pass timing in `step_samples` so it does not run 320 frames twice.
5. **Pipeline CPU builds with GPU runs (`tools/gate`, `tools/upscale`).**
   - Build the next scene on a background CPU thread while the GPU runs the current scene.
   - Keep one GPU lock (`tools/gpu`) and one Rust build lock (`tools/built`).
6. **Narrow contract-test hashing (`tools/wrela`).**
   - Hash only `game/world`, `lib/kit/materials.wrela`, `lib/kit/shapes`, `lib/std/field.wrela`,
     and `lib/engine/matter` for the `are_sound` stamp.
   - Skip `game/world` contract re-runs when only `lib/engine/march` or `toolchain/gpu` changes.
7. **Build only the requested binary (`tools/built`).**
   - Build `-p wrela` alone for `tools/built wrela`. Build `-p wrela-host` alone for
     `tools/built wrela-host`.
8. **Add `tools/fast` and `tools/lookdev`.**
   - Add `tools/fast`: build once, run `SCENE 16`, `SCENE 10`, and `SCENE 13 VIEW 1`, print pass
     times against `tools/gate.json`, and save still PNGs.
   - Add `tools/lookdev`: capture all section 4 hero stills and MP4 clips (using `wrela-host --png
     --every 1` and `/opt/homebrew/bin/ffmpeg -c:v h264_videotoolbox`).
   - Make `tools/lookdev --compare <base>` build side-by-side PNGs, `4x` detail crops, and
     amplified diff images.
   - Support `--debug-views` (albedo, normal, roughness, indirect GI, reflection, and motion
     vectors) for fast visual fault isolation.

### Lookdev baseline

Run `tools/lookdev --baseline ~/.wrela/lookdev/base-c52d308`. Inspect all baseline hero PNGs and
MP4 clips natively. Record the top visual faults visible right now so later phases verify each fix.

### Done when

All Phase 0 targets in section 2 hold. Baseline stills and MP4 clips are captured and inspected.
`tools/gate` passes with zero mark regressions.

## 7. Phase 1: M4 speed foundation

Goal: cut base frame cost in half on the M4 with zero visual regressions to create budget for AAA
lighting and 60 fps.

### Check first

Record baseline serial pass times and median frame spans on `SCENE 13` (tour), `SCENE 10` (arena),
`SCENE 11` (256 creatures), `SCENE 16` (parry), and `SCENE 17` (1,000 instances).

### Work

1. **Add `Texture3dHandle::sample_level` and `BufferHandle<T>` (`lib/std/gpu.wrela`, `toolchain/sema`, `toolchain/lower`, `toolchain/shader/src/metal.rs`, `toolchain/gpu/src/metal.rs`).**
   - Add hardware trilinear `sample_level(self, s: Sampler, uvw: vec3)` on
     `Texture3dHandle<F: Storage + Filtered>`.
   - Add `BufferHandle<T>: Copy + GpuData` so `Field` structs carry read-only storage buffers.
   - Lower `BufferHandle<T>` to bound buffers or Metal `MTLBuffer.gpuAddress` pointers.
2. **Upgrade `Baked` to hardware trilinear and direct buffers (`lib/engine/march/baked.wrela`, `store.wrela`).**
   - Replace the 8 manual `.load()` calls in `Baked::brick_far` and 24 calls in `brick_stuff` with
     hardware trilinear `.sample_level()`.
   - Replace duplicate 3D-texture copies of `index`, `near`, `cells`, `nodes`, and `places` with
     direct `BufferHandle` reads. Remove `texel_of` integer division and modulo math.
3. **Replace 5-MRT G-buffer and per-kind `finish_fs` with a visibility buffer (`lib/engine/march/store.wrela`).**
   - Remove the 8 full-screen `copy_texture` blits in `Store::finished`.
   - Write a lean visibility buffer in `store_boxes`: reversed-Z `depth` (`32f`), `which`
     (`R32Uint`), and packed normal plus brick data.
   - Cut G-buffer write bandwidth from `48` B/px to `12` to `16` B/px.
   - Skip `qa/qb/qc` texture reads inside `box_fs` for kinds whose finish runs as code.
   - Add one compute tile-classification pass (`simd_ballot`) that lists active kinds and
     `FieldFacts` material buckets per `8 x 8` tile.
   - Shade each visible kind via indirect tile dispatch. Touch each pixel once with zero `discard`.
4. **Add Hi-Z occlusion culling and resident-level bitmask (`lib/engine/march/store.wrela`).**
   - Build a Hi-Z min-depth pyramid from the previous frame depth, reprojected into the current
     view.
   - Cull occluded instances and bricks against Hi-Z in `box_listed`.
   - Keep an 8-bit resident-level mask per brick cell. Replace the 8-level hash loop in
     `stands_here` with one bitmask test.
5. **Use Apple Silicon TBDR memory and unified memory (`toolchain/gpu/src/metal.rs`, `toolchain/host/src/gpu/mod.rs`).**
   - Expose `MTLStorageMode::Memoryless` and `MTLStoreAction::DontCare` for depth and transient
     targets inside one render pass.
   - Write dynamic uniforms and small uploads directly into a persistent `MTLStorageMode::Shared`
     ring buffer on M4 unified memory.
   - Remove the extra staging blit command buffer on M4.
   - Track buffer and texture read/write hazards in `ComputePass`. Replace unconditional
     `barrier_if_reused()` with barriers on real RAW and WAW dependencies only.
   - Encode `multi_draw_indirect` with a real `MTLIndirectCommandBuffer`.

### Lookdev check

Run `tools/lookdev --compare base-c52d308`. Inspect diff maps and `hall_tour.mp4` plus
`parry_clip.mp4` natively. Confirm zero holes, zero Hi-Z pop-in, and zero tile-seam artifacts.

### Done when

`store_boxes` plus `store_finish` drops to 3.5 ms or less on `SCENE 13`. `SCENE 10` and `SCENE 13`
tour run under 16.6 ms. Lookdev diff check and `tools/gate --full` pass.

## 8. Phase 2: wire existing materials and linear HDR post-processing

Goal: activate every material and optical feature that `Substance` and `Look` already declare,
held against an upgraded reference path tracer.

### Check first

1. Add refractive transmission to `lib/engine/reference/traced.wrela` and `paced.wrela`. Include
   Snell refraction, Fresnel split, internal march, Beer-Lambert absorption, and total internal
   reflection.
2. Add `bump` normal tilt (via `value_and_gradient`) and multi-scatter GGX energy compensation to
   `Substance`. Both the reference and the engine share the exact BRDF.
3. Add a `light` gate check on `SCENE 16` (the glass parry). Verify `SCENE 14 VIEW 1` (wax candle)
   against the updated reference.

### Work

1. **Move tone mapping after upscaling and add HDR bloom (`lib/engine/march/march.wrela`, `upscale.wrela`, `lib/engine/picture/look.wrela`).**
   - Output linear HDR radiance from `march::lit`.
   - Run `Upscale` in linear HDR when `SCALE > 1`.
   - Add a post-process pass at display size.
   - Compute optional log-luminance histogram auto-exposure (disabled for fixed-exposure judges).
   - Run 6-level dual-filter downsample and upsample HDR bloom when `L::BLOOMS` is true.
   - Run `Look::tone` into linear display colour (`Picture::colour` at `SCALE = 1`, screen buffer
     at `SCALE > 1`).
2. **Add real-time refraction for transmissive matter (`lib/engine/march/march.wrela`, `store.wrela`).**
   - Gate refraction on `FieldFacts::may_transmit` so opaque pixels pay zero cost.
   - For pixels with `s.transmission > 0.01`, march a refracted ray inside the interior bricks.
   - Measure optical path length `thickness` inside the medium and handle total internal
     reflection.
   - At exit, sample the screen-space background and fall back to a `Baked` ray trace plus sky.
   - Apply Beer-Lambert absorption `exp(-sigma_a * thickness)`.
   - Add 3-channel chromatic dispersion offsets when `ior > 1.2` and `roughness < 0.25`.
   - Attenuate sun and local shadow rays through transmissive surfaces by their tinted
     transmittance instead of black shadows.
3. **Wire compiler-AD bump mapping (`lib/engine/march/store.wrela`, `march.wrela`, `lib/engine/matter/substance.wrela`).**
   - When `FieldFacts::may_bump` is true, compute the exact 3D gradient of `finish.bump(q)` via
     `std::derive::value_and_gradient`.
   - Project that gradient onto the surface tangent plane (Mikkelsen 2010) to tilt normal `n`.
   - Keep zero UV coordinates and zero `2 x 2` quad blockiness.
   - Blend `micro` relief amplitude into the tangent-plane normal or roughness.
4. **Wire subsurface scattering and multi-scatter GGX (`lib/engine/matter/substance.wrela`, `march.wrela`, `lights.wrela`).**
   - Add Kulla-Conty / Turquin multi-scatter GGX compensation to `Substance::scatters` and
     `Substance::ambient` using `env_brdf_approx`.
   - Call `Substance::shade_direct` for sun and local lights when `FieldFacts::may_subsurface` is
     true.
   - Measure physical thickness with 1 to 2 `Baked` SDF reads along `-L`. Use that thickness to drive
     real back-lit glow in wax, flesh, foliage, and cooling glass.

### Lookdev check

Run `tools/lookdev --compare phase1`. Inspect `parry_strike`, `parry_glass`, `parry_shatter`,
`hall_carving`, `hall_book`, `candle_night`, and `parry_clip.mp4` natively. Verify transparent
refractive glass, clean HDR bloom without firefly strobing, crisp wood/leather bump relief, and
warm translucent candle wax.

### Done when

`SCENE 16` and `SCENE 14 VIEW 1` pass the light judge. Lookdev stills and `parry_clip.mp4` pass
visual review. `tools/gate --full` passes.

## 9. Phase 3: AAA lighting, reflections, GI, and atmospherics

Goal: replace flat probes, unlit fog, and missing reflections with unified physically based light
transport.

### Check first

Add `light` judge cases for:
- a wet dark basalt floor that reflects a glowing spell emitter (`SCENE 10` or `SCENE 19`);
- a glowing emitter inside a dusty medium (`SCENE 16` sand veil);
- a thin wall that separates a dark room from bright sunlight (light-leak check).

### Work

1. **Hybrid glossy reflections (`lib/engine/march/reflect.wrela`, `march.wrela`).**
   - Add a half-resolution reflection pass gated by `roughness < 0.7` or `coat > 0.05`.
   - Trace Hi-Z screen-space reflection rays first for sharp detail of lightning and nearby shapes.
   - On miss, trace GGX importance-sampled cones through coarser `Baked` brick levels
     (`level = want + log2(roughness * t)`).
   - Use the Phase 1 hardware trilinear `Baked` path for those cone rays.
   - Filter reflections with a spatiotemporal variance-guided denoiser (SVGF or ReBLUR) before
     compositing into `march::lit`.
2. **SDF cone-traced contact AO and bent normals (`lib/engine/march/march.wrela`).**
   - Take 4 exponentially spaced SDF cone taps in `Baked` along `n` and tilted hemisphere axes.
   - Output micro-AO and a bent normal to occlude diffuse sky, probe GI, and glossy IBL in creases
     and foot contacts.
3. **True area-light specular (`lib/engine/march/lights.wrela`).**
   - Replace the average-direction specular approximation in `lights_scattered` with LTC or MRP
     evaluation over each `LightPatch` quad and disc.
   - Store the 64 x 64 LTC inverse-M lookup table as a compile-time constant texture.
4. **3D froxel volumetrics lit by local spells and aerial perspective (`lib/engine/march/volumetrics.wrela`, `lib/kit/sky/atmosphere.wrela`).**
   - Replace inline `through_medium` marching in `march::lit` with a temporally reprojected
     `160 x 90 x 64` exponential-depth froxel grid.
   - Inject sun light shadowed by a `512 x 512` filtered sun map or `Baked` ray.
   - Inject all active local `Lights` (lightning, braziers, molten glass) using their shadow cubes.
   - Use dual-lobe multiple-scattering Henyey-Greenstein phase for realistic light shafts.
   - Integrate transmittance and in-scattering along depth slices in one compute pass. Sample once
     per pixel in `march::lit`.
   - Build a `32 x 32 x 32` aerial perspective LUT from `Sky` and apply it to all distant opaque
     surfaces.
5. **Fast, leak-free global illumination (`lib/engine/march/probes.wrela`).**
   - Add octahedral distance and distance-squared moments (Chebyshev visibility test) to each probe
     to stop light leaks through thin walls.
   - Add an emitter-driven priority queue for probes.
   - When a light spawns or changes (lightning strike, molten glass), update nearby probes within 1
     to 4 frames instead of 64 frames.
6. **Material richness (`lib/engine/matter/substance.wrela`).**
   - Add optional sheen (cloth, dust) and tangent anisotropy (wood grain, brushed metal).
   - Pack sheen and anisotropy only for kinds whose `FieldFacts` prove them active.

### Lookdev check

Run `tools/lookdev --compare phase2 --debug-views`. Inspect `arena_hero`, `parry_strike`,
`hall_carving`, `arena_orbit.mp4`, `parry_clip.mp4`, and `hall_tour.mp4` natively. Verify crisp
denoised reflections on wet basalt, volumetric shafts from lightning and braziers, grounded contact
shadows, zero wall light leaks, and instant GI flash response in video.

### Done when

All new light-judge cases pass within target. Lookdev stills and videos pass visual review. Frame
times hold within section 2 budgets. `tools/gate --full` passes.

## 10. Phase 4: compiler superpowers and crisp motion

Goal: use the compiler's math derivations to eliminate aliasing, round edges, and wasted precision
across every scene automatically.

### Check first

Add judge checks for:
- specular and albedo shimmer on `SCENE 13` wood grain and `SCENE 1` far stone across a camera walk;
- sharp crease facing error on `SCENE 19` (target: under 0.5 deg mean facing error, down from 1.81 deg);
- `f16` numerical parity against `f32` on all `still` and `light` judges.

### Work

1. **Wire `std::derive::filtered` and compiler NDF roughness variance (`toolchain/ir/src/derive/ad.rs`, `lib/engine/march/store.wrela`).**
   - Project screen pixel derivatives `dx` and `dy` onto the surface tangent plane to get an
     anisotropic 3D footprint.
   - Call `std::derive::filtered` on procedural finishes with that footprint inside tile-binned
     `finish`.
   - Add a slope-variance derivation in `toolchain/ir/src/derive/ad.rs` for `bump` and displacement.
   - Fold sub-pixel normal variance automatically into GGX roughness (Toksvig / LEAN NDF filtering).
   - Cull noise octaves whose wavelength is below twice the footprint.
2. **Compiler auto-`f16` narrowing pass (`toolchain/ir/src/`, `toolchain/shader/src/metal.rs`).**
   - Add a GPU IR pass driven by range analysis (`ranges.rs`) and `precision` error bounds.
   - Lower proven-safe subgraphs to `f16` (`half` / `half4`). Target unit normals, local brick
     coords in `[0, 8]`, albedo, roughness, SH, BRDF, and color math.
   - Verify lower register pressure and higher occupancy with `KernelReport`
     (`toolchain/gpu/src/metal.rs`).
3. **Analytic 2-plane crease and quadric survey nodes (`lib/engine/march/survey.wrela`, `store.wrela`, `baked.wrela`).**
   - Extend `survey_of` to prove `CREASE` nodes (sharp `min` or `max` of two affine planes).
   - Extend `survey_of` to prove `QUADRIC` nodes (analytic cylinder or sphere).
   - Intersect `CREASE` and `QUADRIC` nodes analytically in primary and secondary rays with exact
     normals and zero brick memory.
4. **Upgrade TAAU for crisp motion (`lib/engine/march/upscale.wrela`, `march.wrela`).**
   - Replace bilinear history fetch with a 5-tap Catmull-Rom sharpening filter.
   - Replace min/max YCoCg box clamp with Salvi variance clipping.
   - Add `3 x 3` closest-depth velocity dilation.
   - Add explicit depth and instance-ID disocclusion rejection that resets history weight.
   - Output analytic motion vectors for moving direct fields and grain swarms (`which == 0`).
   - Add a reactive mask for refractive glass, bright emissives, and fast spells so lightning and
     shattering glass never ghost.

### Lookdev check

Run `tools/lookdev --compare phase3`. Inspect `staves_creases`, `hall_carving`, `table_move.mp4`,
`stack_approach.mp4`, and `parry_clip.mp4` natively. Verify zero wood/stone sparkle in motion,
razor-sharp bevels and creases, crisp moving edges, and zero trailing behind lightning or shards.

### Done when

All section 2 speed and judge targets hold on the M4. Lookdev stills and videos pass visual review.
`tools/gate --full` passes.

## 11. Phase 5: hero lookdev calibration

Goal: calibrate materials, light ratios, atmospherics, and tone curves using real stills and
videos until every hero shot looks like a finished AAA frame.

### Check first

Run `tools/lookdev --compare base-c52d308` to review the full before/after progression across all
8 hero stills and all 5 hero MP4 clips.

### Work

1. **Calibrate the signature glass parry (`game/world/parry.wrela`, `lib/kit/materials.wrela`).**
   - Tune fused-silica IOR, dispersion, absorption tint, and cooling thermal gradient so the molten
     core glows inside clear refractive glass.
   - Tune `SandVeil` scattering density and forward phase `g` so the lightning bolt carves a bright
     volumetric flash through the sand cloud.
   - Inspect `parry_strike`, `parry_glass`, `parry_shatter`, and `parry_clip.mp4` after each edit.
2. **Calibrate the arena and carved hall (`game/world/arena.wrela`, `lib/kit/substances/`).**
   - Tune wet basalt clearcoat, stone micro-relief, ocean absorption, and brazier emission against
     real physical ranges (`docs/citations.md`).
   - Inspect `arena_hero`, `hall_carving`, `hall_book`, `arena_orbit.mp4`, and `hall_tour.mp4`.
3. **Calibrate exposure, bloom, and AgX look (`game/look/look.wrela`, `lib/kit/looks/curves.wrela`).**
   - Tune bloom threshold, soft knee, and radius so bright spells bloom naturally without washing
     out sunlit stone or skin.
   - Check day, golden-hour, and night contrast across all 8 stills and 5 MP4 clips.
   - Present final before/after hero stills and MP4 clips for owner sign-off.

### Done when

Every hero still and MP4 clip passes visual lookdev review. Every material value stays in physical
ranges (`are_sound` passes). `tools/gate --full` passes at 60 fps on `SCENE 13` tour, `SCENE 10`,
and `SCENE 16`.

## 12. Do not build these

- Do not add a neural network upscaler or platform ML upscaler (`MTLFXTemporalScaler`). Keep the
  upscaler engine-owned and deterministic.
- Do not add a second rendering path or a fallback shader switch.
- Do not add triangle meshes, UV maps, or hand-authored texture mip chains.
- Do not add an attribute to `Material` or `Substance` without its reader and its judge in the
  same commit.
- Do not relax `tools/gpu`'s 8 KiB per-invocation `kept` guard or the 50 ms dispatch limit.
