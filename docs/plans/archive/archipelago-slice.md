# Plan: endless procedural archipelago vertical slice — open sea, sailing skiff, film-grade optics, nature and architecture grammars, and three hero islands

Status: proposed vertical-slice plan on `t3/cutting-edge-compiler-ideas`, designed to execute on top of the Immutable Engine / 100% Tape World architecture of `docs/plans/compiler-frontier.md` (Phases 0 through 10).

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or one fact.

This plan states what to build, how to measure each phase, and when each phase is complete. Commit messages hold before and after measurements from the same machine (`AGENTS.md`).

## 1. Purpose

This plan defines the first playable visual and structural vertical slice of the game world: an endless procedural ocean archipelago where a player sails a physical wooden skiff between distinct magical islands.

The frontier compiler (`docs/plans/compiler-frontier.md`) removes frame-time and pipeline limits on the single WGSL/WebGPU 1.0 draw path. This plan invests that performance headroom directly into optical realism, geological and botanical truth, monumental architecture, and automated art-direction verification:

1. **Endless ocean streaming in `O(1)` memory.** Open sea separates islands. Distant islands render through Tape v3 scale slicing (`SKIP_IF_SCALE_LT`) and coarse Bernstein surrogates. Approaching islands stream compact Tapes and warm up bricks silently while the skiff crosses the water. Departing islands evict bricks back to a flat VRAM budget.
2. **Floating-origin precision at infinite distance.** World coordinates use a 64-bit integer sector index plus a local `f32` offset. Sub-millimeter detail remains exact at `100,000 m` or more from the origin.
3. **Film-grade sparse optics.** Warp binning and `SKIP_IF_SCALE_LT` restrict expensive optical paths to the exact 5% to 20% of pixels that need them: ReSTIR DI/GI, multi-bounce glossy and refractive chains, 4-band spectral dispersion, true 3D random-walk subsurface scattering (SSS), curved-ray eikonal refraction, multi-scattered heterogeneous volumes, and close-up ray-marched micro-relief.
4. **Four reusable world grammars instead of bespoke prop sprawl.** Rather than author thousands of one-off static props, `lib/kit/` encodes four physical grammars: tectonic/volcanic geology, aeolian dunes/wind-carved stone, multi-biome botanical forests, and symmetry-compressed monumental architecture.
5. **Automated Art Director Judge.** Agents verify visual quality numerically and visually on every change through multi-view contact sheets (`tools/w sheet`), 16-frame clips (`tools/w clip`), grayscale value-hierarchy separation, 60-30-10 spatial-frequency detail distribution, 4-rig material separation, and contact-grounding checks.
6. **Three hero islands and seamless sailing.** The vertical slice delivers one continuous ocean sector containing a sailing wooden skiff and three contrasting islands: a basalt volcanic coast, knife-edge desert dunes with a sunken observatory, and a misty cathedral forest with an overgrown stone aqueduct.

## 2. Targets

All targets hold on desktop Chrome, Safari, and Firefox, on the headless native WebGPU test host (`tools/w check`), and on strict core mode (`--webgpu-core-only`).

### Performance, memory, and `O(1)` scaling

| Subject | Target |
| --- | --- |
| Vertical slice (`640x360`, `wrela-sim` `m4_air`) | `2.8 ms` or less (`350+ fps`) with all Tier 1–3 optics active |
| Vertical slice (`1920x1080`, `wrela-sim` `m4_air`) | `10.0 ms` or less (`100+ fps`) |
| Vertical slice (`2560x1664` `SCALE=2`, base M4 Air WebGPU) | `15.0 ms` or less (`65+ fps`, half-res GI and volumes) |
| Vertical slice (`1920x1080`, `wrela-sim` `rtx4060`) | `8.0 ms` or less (`125+ fps`) |
| Vertical slice (`1280x800`, `wrela-sim` `handheld`) | `16.0 ms` or less (`60+ fps`, half-res GI and volumes) |
| Total WGSL pipelines (any number of islands or biomes) | `45` or fewer (`O(1)` in island count and Kind count) |
| Total GPU passes per frame | `40` or fewer |
| Live / peak GPU VRAM across 12+ streamed islands | `260 / 280 MiB` or less (zero unbounded growth over time) |
| Live WASM linear memory | `70 MiB` or less |
| Single island Tape streaming payload (geology + flora + ruin) | `64 KiB` or less per island |
| Warm `tools/w check` latency | `200 ms` or less |

### Optics and physical rendering quality

| Subject | Target |
| --- | --- |
| Floating-origin coordinate jitter at `100,000 m` from origin | `<= 1e-4 m` (`0` visible normal shimmer or seam pop) |
| Horizon blend from 3D ocean field to far ocean + atmosphere (`20 km`) | Zero hard clipping line (`max` seam delta `<= 2 / 255` luma) |
| ReSTIR DI + GI + control-variate temporal stability | `0` fireflies, `0` NaNs, `< 1%` frame-to-frame luma flicker on static shots |
| 3D random-walk SSS on leaves, wave crests, glacial pools, and wax | Visible backlit transmission with `0` dark rim artifacts |
| Spectral dispersion and thin-film interference (`4` hero wavelengths) | Visible chromatic separation through crystal and water; runs only on transmissive or `film_nm > 0` pixels |
| Curved-ray eikonal refraction inside fire, lava, and arcane wards | Smooth optical distortion with `0` screen-space border artifacts and `0 ms` cost when off-screen |
| Close-up micro-relief marching (`< 2 m` from camera) | True geometric self-shadowing and silhouette relief on bark, basalt, stone, and wood; fades cleanly via `SKIP_IF_SCALE_LT` |
| Analytical anti-aliasing (scale-space + normal-distribution roughness) | Zero sub-pixel sparkle on distant dunes, cliffs, foliage, and carved stonework in 16-frame `tools/w clip` pans |

### Art direction and automated judge metrics

| Subject | Target |
| --- | --- |
| Grayscale value-hierarchy check (`128x72` luminance thumbnail) | Clear separation of foreground, midground, background, and focal silhouette (`>= 15%` median luma separation between depth bands) |
| 60-30-10 spatial-frequency detail distribution (`tools/w probe`) | At least `50%` of screen tiles hold calm low-frequency rest; high-frequency edge energy concentrates in `<= 25%` of tiles (edges, seams, focal craft) |
| Material separation across 4 lighting rigs (`tools/w sheet`) | Distinct specular/roughness/albedo signatures for basalt, wet sand, dry sand, moss, bark, translucent leaf, limestone, oak, brass, and water under overcast, golden-hour, dusk, and lava/spell light |
| Contact and grounding verification | Zero floating structures, trees, boulders, or ruins; every ground junction shows bevel, root flare, talus scree, sand drift, or mortar transition |
| Visual judges (`samples`, `still`, `bodies`, `far`, `light`, `upscale`, `audit`) | All pass, `0` holes, `0` NaNs, `0.0%` dead black pixels, `<= 1.0%` clipped pixels |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Sector Coordinate | A world position stored as `(sector: vec3i64, local: vec3f32)` where `local` stays inside `[-512.0 m, +512.0 m]` and shifts relative to the camera or skiff origin. |
| Archipelago Sector | A deterministic ocean cell (for example `2 km x 2 km`) that contains zero or one seeded island Tape, wind vector field, and micro-climate parameters. |
| SDF Shoreline Coupling | The direct use of an island's signed distance field `d_island(p)` inside the ocean evaluator to drive shallow-water wave shoaling, shoreline foam rings, and wet-rock tidal darkening. |
| Skiff | The player's physical wooden sailing craft, built as a `Craft` with build-time exact inertia, real buoyancy on the 4D ocean field, a 4D cloth sail, a warm lantern, and a grimoire. |
| Craft Grammar | A parameterized, physically grounded field generator in `lib/kit/` that produces cohesive architectural, geological, or botanical structures with environmental weathering driven by curvature, slope, moisture, and wind. |
| Tectonic Geology Grammar | A 3D field generator for stratified cliffs, true overhangs, sea caves, hexagonal basalt columns (`MOD_CELL`), talus scree, and blackbody molten fissures. |
| Aeolian Dune Grammar | A wind-aligned field generator for sharp `32 deg` slip-face dunes, perpendicular micro-ripples, sunlit silica sparkle, wind-fluted sandstone, and directional sand drift against ruins. |
| Botanical Forest Grammar | A hierarchical field generator pairing curved buttress-rooted trunks (`smin` ground blend, furrowed bark) with instanced botanical leaf-spray, needle-fan, and fern-frond cluster Tapes that sway in 4D wind and transmit backlit 3D SSS light. |
| Monumental Architecture Grammar | A symmetry-compressed (`FOLD_SYMM`, `MOD_CELL`, `MOD_POLAR`) structural field generator for arches, colonnades, aqueducts, stepped sanctuaries, and observatories with `cell_id`-keyed edge chipping, mortar, moss, and sand drift. |
| Sparse Optical Pass | A warp-binned or footprint-gated GPU shading pass that executes an expensive optical model (SSS, spectral dispersion, curved rays, micro-relief) strictly on pixels that hold the matching physical property. |
| Curved-Ray Eikonal Step | A ray-marching step that bends ray direction along the spatial gradient of the refractive index `grad n(p)` inside heterogeneous thermal, fluid, or arcane media. |
| Art Director Judge | An automated suite of numeric probes, multi-angle/multi-light `tools/w sheet` contact sheets, and `tools/w clip` motion checks that grade value hierarchy, 60-30-10 detail density, material separation, grounding, and silhouette readability. |
| Biome Gold Scene | A deterministic test `SCENE` representing one complete island biome (or the full multi-island archipelago) used for automated regression checks and human Creative Director contact-sheet review. |

## 4. Rules

Obey `AGENTS.md` and `docs/plans/compiler-frontier.md` §4 in every phase. These additional rules apply to all phases of this plan:

1. **Preserve the three layers and Tape ABI.** General ocean transport, floating-origin transforms, sparse optical passes, and Tape streaming live in `lib/engine/`. Reusable geology, dune, forest, architecture, and craft grammars live in `lib/kit/`. Specific islands, biome recipes, skiff sailing controls, and archipelago sector seeds live in `game/`. Nothing in `toolchain/` names an island, biome, or ship.
2. **All content is a field.** Do not add meshes, triangles, heightmap-only terrain fallbacks, or UV-mapped textures for islands, trees, rocks, water, or architecture. Every surface and volume evaluates from certified Tapes and Bernstein surrogates on the single draw path.
3. **Keep pipeline count `O(1)` in island count and biome count.** Adding a fourth, tenth, or thousandth island adds zero WGSL pipelines and zero client binary updates. Every island streams as certified Tape v3 bytecode plus metadata.
4. **Make physics correct first, then apply restrained style.** Base all rock strata, dune slip angles (`32 deg`), tree branching, wave dispersion, shoreline shoaling, blackbody lava glow, and sky scattering on physical laws before tuning mood, color palette, or curvature ink.
5. **Avoid procedural noise soup.** Every biome and structure must obey the 60-30-10 detail law: calm low-frequency surfaces for visual rest, medium structural rhythm, and crisp high-frequency craft strictly at seams, ridges, high-curvature edges, and focal elements.
6. **Build the check before the content.** Write the numeric probe, physical invariant test, and `tools/w sheet` rubric before authoring each biome or optical pass. Record before and after numbers from the same machine in the commit message.
7. **Do not name or copy other games, films, studios, or books** in code, plans, commit messages, or visual briefs (`AGENTS.md`). Use physical, geological, botanical, and architectural references only.
8. **Cite every outside method in `docs/citations.md`** in the same commit that implements it (wave spectra, ReSTIR, random-walk SSS, hero-wavelength spectral sampling, eikonal ray bending, hydraulic/aeolian models).

## 5. Architecture overview

The archipelago vertical slice sits cleanly on top of the Immutable Engine / 100% Tape World boundary established by `docs/plans/compiler-frontier.md`:

```text
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  GAME LAYER (`game/`) — Infinite Archipelago & Hero Vertical Slice      │
  │  • Sector generator: deterministic `(ix, iz) -> IslandSeed`             │
  │  • 3 Hero Islands (`game/world/islands/`):                              │
  │      1. Basalt Coast & Volcanic Rift                                    │
  │      2. Knife-Edge Dunes & Sunken Observatory                           │
  │      3. Cathedral Misty Forest & Overgrown Aqueduct                     │
  │  • Sailing Skiff (`game/world/skiff.wrela`) + sailing & duel spells     │
  │  • Biome Gold Scenes (`game/scenes/main.wrela`)                         │
  └──────────────────────────────────┬──────────────────────────────────────┘
                                     │ composes reusable parametric grammars
                                     ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  KIT LAYER (`lib/kit/`) — 4 Compositional World Grammars + Craft        │
  │  • `lib/kit/nature/geology.wrela`  (strata, overhangs, basalt, lava)    │
  │  • `lib/kit/nature/dunes.wrela`    (32 deg slip-faces, ripples, drift)  │
  │  • `lib/kit/nature/forest.wrela`   (roots, bark, leaf-spray clusters)   │
  │  • `lib/kit/arch/monument.wrela`   (symmetry arches, columns, bridges)  │
  │  • `lib/kit/substances/`           (moss, wet stone, silica, magma)     │
  └──────────────────────────────────┬──────────────────────────────────────┘
                                     │ compiles to certified Tape v3 blobs
                                     ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  IMMUTABLE ENGINE (`lib/engine/`) — Single Draw Path, O(1) Pipelines    │
  │  • Floating-origin `SectorCoord` & seamless Tape streaming/eviction     │
  │  • 4D Ocean Field + SDF Shoreline Coupling + 20 km Horizon Blend        │
  │  • Sparse Optics: ReSTIR DI/GI, 3D SSS, Spectral, Curved Rays, Volumes  │
  │  • Close-up Micro-Relief Marching (`SKIP_IF_SCALE_LT`) + Toksvig AA     │
  │  • 7-Algebra Tape v3 VM + Bernstein Surrogates + Reaction Tapes + Audio │
  └─────────────────────────────────────────────────────────────────────────┘
```

## 6. Phase order

Each phase ends with a green `tools/w check`, passing Art Director Judge checks, passing unit/integration tests, and a clean commit with before and after measurements.

| Phase | Name | Primary outcome |
| --- | --- | --- |
| 0 | Floating-origin sectors, horizon blend, and Art Director Judge | Sub-millimeter precision at `100,000 m`, seamless `20 km` ocean horizon, automated visual/composition judge in `tools/w` |
| 1 | 4D physical ocean, SDF shoreline coupling, and sailing skiff | Real 4D waves with SSS/caustics, exact `d_island(p)` foam and wet tide bands, buoyant playable wooden skiff with cloth sail and wind spells |
| 2 | Film-grade sparse optics and volumetric atmosphere | Multi-scattered clouds/mist/god-rays, ReSTIR DI/GI, masked multi-bounce reflections, 3D SSS, 4-band spectral dispersion, curved rays, micro-relief |
| 3 | Four nature grammars and monumental architecture grammar | Reusable geology, dune, multi-forest, and symmetry-architecture field libraries in `lib/kit/` passing 4-rig material and grounding judges |
| 4 | Three hero islands and endless Tape-streamed archipelago | Basalt Volcano, Desert Observatory, and Cathedral Forest islands live in one seamless ocean with `O(1)` VRAM streaming and eviction |
| 5 | Live physical magic, Reaction Tapes, audio, and vertical-slice polish | Spells physically carve stone, freeze water, melt ice into steam, bend light; procedural sea/wind/lava/forest audio; full perf & soak sign-off |

---

## 7. Phase 0: floating-origin sectors, horizon blend, and Art Director Judge

Goal: make infinite-scale coordinates exact, remove hard distance clipping at the sea horizon, and establish the automated Art Director Judge before authoring biomes or optics.

### Check first

1. Add a precision stress test in `lib/engine/march/` that evaluates identical world geometry at `(0, 0, 0)` and at `(100_000, 0, 100_000)` meters using `SectorCoord`, verifying position and normal error `<= 1e-4`.
2. Add a horizon-seam probe test that samples luminance across the near-to-far ocean transition band and fails if seam delta exceeds `2 / 255`.
3. Add a unit test for the Art Director Judge numeric checks (grayscale value-hierarchy band separation, 60-30-10 edge-energy tile histogram, and contact-grounding gap detection) on synthetic clean vs. noisy/floating test frames.

### Work

1. **Add floating-origin `SectorCoord` to `lib/engine/march/sight.wrela` and `store.wrela`.**
   - Store camera, skiff, and island anchors as `(sector: vec3i64, local: vec3f32)` with sector width `1024.0 m`.
   - Re-center all GPU uniforms, survey boxes, and ray origins into camera-sector local `f32` space every frame so GPU shaders never see coordinates larger than `~20 km`.
   - Keep temporal reprojection (`last_view`, radiance cache keys, finish reuse) exact across sector-origin shifts by applying the integer sector delta offset cleanly on sector wrap frames.
2. **Add `20 km` horizon atmosphere and analytic far-ocean plane in `lib/engine/march/skylight.wrela` and `march.wrela`.**
   - Blend the bounded 3D near-field ocean smoothly into an analytic far-ocean plane with matching BRDF, sky reflection, and exponential aerial perspective between `400 m` and `20,000 m`.
   - Render distant island silhouettes beyond brick range using Tape v3 coarse scale-sliced evaluation (`SKIP_IF_SCALE_LT`) and coarse Bernstein terrain surrogates.
3. **Add the Art Director Judge command (`tools/w judge [SCENE]`) in `tools/w`.**
   - Render a labeled 4-panel contact sheet via `tools/w sheet` (wide establishing shot, mid shot, `10 cm` close-up, and `128x72` grayscale value thumbnail).
   - Compute and print numeric composition metrics:
     - Value-hierarchy separation across near/mid/far depth bands (`>= 15%` median luma delta).
     - 60-30-10 spatial-frequency tile histogram (`>= 50%` calm low-edge rest tiles, `<= 25%` high-edge focal tiles).
     - Per-material specular/roughness/luma separation across 4 lighting rigs (overcast, golden hour, dusk, emissive).
     - Contact-grounding check verifying zero ungrounded gap pixels along structure/terrain junctions.
   - Support `tools/w clip` temporal stability check reporting frame-to-frame shimmer RMS on static geometry during slow camera orbit.

### Done when

Floating-origin tests pass at `100,000 m` with `<= 1e-4` error and zero reprojection flicker on sector crossings. Horizon seam delta is `<= 2 / 255`. `tools/w judge` executes in under `2 s` warm via the warm GPU server and reports all four numeric rubrics cleanly. `tools/w check` passes.

---

## 8. Phase 1: 4D physical ocean, SDF shoreline coupling, and sailing skiff

Goal: build the living sea, physically exact coastlines, and a playable wooden sailing skiff that serves as the player's vessel across the archipelago.

### Check first

1. Add a 4D ocean physics test verifying wave height, analytic normal accuracy vs. finite difference (`<= 1e-4`), exact temporal velocity `v(p)` for zero-ghosting reprojection, and buoyancy equilibrium of the skiff hull (`0` NaNs, bounded pitch/roll oscillation).
2. Add an SDF shoreline coupling test verifying that wave amplitude attenuates smoothly as `d_island(p) -> 0`, foam peaks along the breaker/contact band, and rock/sand roughness drops in the wet tide zone.
3. Record baseline `tools/w perf` and `tools/w judge` numbers on an Open Sea + Single Rock Stack test `SCENE`.

### Work

1. **Upgrade `game/world/sea.wrela` and `lib/engine/march/` to a full 4D directional spectral ocean field.**
   - Combine 4 to 6 directional Gerstner/spectral wave trains driven by the local wind vector field `W(p)` with exact analytic gradients, exact Weingarten crest curvature (`k1 + k2`), and exact 4D surface velocity `v(p)`.
   - Drive whitecap foam generation from high crest curvature (`k1 + k2 > threshold`) plus wind speed.
   - Add optical water transmission (`ior = 1.333`), depth-dependent Beer-Lambert absorption (deep cobalt offshore transitioning to clear emerald/turquoise in shallows), backlit crest translucency (`subsurface`), and refracted caustics projected onto submerged terrain (`lib/engine/march/caustics.wrela`).
2. **Wire SDF shoreline coupling directly to island distance fields.**
   - Query the nearest island's coarse signed distance `d_island(p)` (and seabed depth `z_bed(p)`) inside ocean evaluation and shoreline material shading.
   - Attenuate wave height smoothly in shallow water, wrap crisp animated foam rings around boulders, cliffs, and beaches (`0 <= d_island(p) <= 3.0 m`), and apply wet clearcoat (`coat -> 0.9`, darkened porous `albedo`, tightened `roughness`) across the dynamic splash/tide band.
3. **Build the playable wooden skiff (`game/world/skiff.wrela`) using `lib/kit/` joinery.**
   - Author the clinker-built oak hull, ribs, floorboards, brass oarlocks/cleats, mast, boom, rudder, warm gimbaled brass lantern (`emits` + `kelvin`), and resting grimoire (`game/world/grimoire.wrela`) as a composite `Craft` compiled to Tape v3 with build-time exact inertia (`PrebakedKind`).
   - Simulate 4-point hydrostatic buoyancy and hydrodynamic keel drag over the exact 4D ocean field `h(p, t)` so the skiff pitches, rolls, and carves a subtle trailing foam wake cleanly.
   - Author the billowing canvas sail as a 4D diffeomorphic cloth field (Phase 7) deformed by apparent wind speed and sheet trim.
   - Wire direct sailing inputs (rudder turn, sail trim) and three sailing spells (tailwind gust, calm-water ward, fog parting) that act physically on the wind, wave, and mist fields.

### Done when

A player or scripted camera can sail the wooden skiff smoothly across open ocean swells and pull up beside a rocky shore with zero clipping, zero buoyancy instability, zero reprojection ghosting on moving waves or sail cloth, crisp SDF-driven shoreline foam and wet-rock bands, and passing `tools/w judge` + `tools/w clip` + `tools/w check`.

---

## 9. Phase 2: film-grade sparse optics and volumetric atmosphere

Goal: activate the Tier 1, Tier 2, and Tier 3 optical levers made affordable by the frontier compiler, strictly warp-binned and scale-sliced so each effect executes only on the pixels that physically need it.

### Check first

1. Add a per-pass cost and sparsity benchmark measuring the exact incremental GPU microseconds of each optical pass on `m4_air`, `rtx4060`, and `handheld` (`640x360` and `1920x1080` extrapolated), asserting every pass stays within its planned budget (`<= 0.3 ms` Tier 1, `<= 1.2 ms` Tier 2, `<= 2.2 ms` Tier 3 at `1080p`).
2. Add a physical correctness test suite for each optical effect: energy conservation of anisotropic/sheen BRDF, spectral dispersion separation across 4 wavelengths, random-walk SSS transmission vs. thin-slab reference, curved-ray deflection angle through a linear `grad n(p)` medium, and zero NaN/firefly counts.

### Work

1. **Tier 1 optics (always on, `<= 0.5 ms` total at `1080p`).**
   - Add anisotropic microfacet specular, fabric/moss sheen, and curvature-driven cavity wetness in `lib/engine/march/lights.wrela` using Phase 8 Weingarten tangent frames and principal curvatures `(k1, k2)`.
   - Enable analytical normal-distribution roughness filtering (Toksvig / Phase 9 scale-space) across all distant geometry so fine bark, sand ripples, and stone courses never sparkle in motion.
   - Add physical eye exposure adaptation and diffraction-based bloom glare in `lib/engine/march/post.wrela` on top of the AgX display transform.
   - Add subtle, optional 3D-coherent curvature/crease accent tuning grounded in `(k1, k2)` and velocity `v(p)` so silhouettes stay crisp against misty skies without screen-space swimming.
2. **Tier 2 sparse localized optics (warp-binned / footprint-gated, `<= 2.5 ms` total at `1080p`).**
   - **Multi-scattered sky, volumetric clouds, valley mist, and god-rays (`lib/engine/march/skylight.wrela`):** upgrade atmosphere to half-res/froxel multi-scattered volumetric clouds and height-dependent fog/mist using Phase 9's 2-to-4 analytic optical-depth segments, casting real cloud shadows onto the ocean and islands and receiving real mountain/canopy shadows for crepuscular rays.
   - **True 3D random-walk SSS (`lib/engine/march/lights.wrela`):** execute 2 to 3 internal Bernstein/field scatter hops strictly on pixels with `subsurface > 0.02` (leaves, wave crests, glacial pools, moss, wax).
   - **Hero-wavelength 4-band spectral dispersion and thin-film interference:** trace 1 hero wavelength + 3 secondary wavelengths strictly on `transmission > 0.05` or `film_nm > 0.0` pixels for real chromatic dispersion through crystal/water/ice and exact thin-film iridescence.
   - **Curved-ray eikonal refraction:** bend rays along `grad n(p)` strictly inside bounding volumes of active lava, fire, hot springs, or arcane wards (`0 ms` when no refractive volume intersects the ray).
   - **Close-up ray-marched micro-relief:** execute 4 to 8 micro-displacement steps along `Substance.bump` strictly where pixel footprint `sigma < 0.004 m` (within `~2 m` of the camera), fading smoothly into analytical normal/roughness filtering beyond `2 m` via `SKIP_IF_SCALE_LT`.
3. **Tier 3 ray transport (control-variate accelerated, `<= 3.5 ms` total at `1080p`).**
   - **ReSTIR DI + GI (`lib/engine/march/radiance_cache.wrela` and `lights.wrela`):** add temporal and 2-pass spatial reservoir reuse over emissive spells, lava fissures, lanterns, and sky/bounce irradiance (full-res on desktop, half-res checkerboard on handheld/Retina), using Phase 9 analytic control variates to hold variance low with 1 to 2 short Bernstein rays per pixel.
   - **Masked multi-bounce glossy and refractive reflections (`lib/engine/march/reflect.wrela`):** trace 2 to 3 bounce chains strictly on `roughness < 0.35 || transmission > 0.05` pixels so water, wet basalt, brass, glass, and crystal reflect and refract each other accurately.

### Done when

All Tier 1, Tier 2, and Tier 3 passes execute inside the single WebGPU 1.0 core draw path (`<= 45` pipelines, `<= 40` passes), pass energy-conservation and 0-NaN/0-firefly checks, pass `tools/w clip` shimmer checks, and meet the Section 2 frame-time targets on `m4_air`, `rtx4060`, and `handheld`.

---

## 10. Phase 3: four nature grammars and monumental architecture grammar

Goal: build the reusable physical craft grammars in `lib/kit/` so agents can compose diverse, museum-grade landscapes and ruins with zero one-off prop bloat.

### Check first

1. Create four isolated grammar test `SCENE` rigs (Geology, Dunes, Multi-Forest, Monumental Architecture) and run `tools/w judge` on each before and after authoring, enforcing 60-30-10 detail distribution, 4-rig material separation, and zero floating contacts.
2. Add Tape size and symmetry-compression checks verifying that every grammar compiles cleanly to build-time Tape v3 (`<= 16 KiB` per grammar module, `peak_regs <= 32` on `>= 90%` of surface finishes).

### Work

1. **Tectonic and volcanic geology grammar (`lib/kit/nature/geology.wrela`).**
   - Implement 3D landform composition supporting true overhangs, sea caves, volcanic arches, and stratified sedimentary cliff bands warped by tectonic fold fields.
   - Implement hexagonal basalt column fields via `MOD_CELL` / Voronoi prisms with stepped fracture crowns, vertical joint gaps, and scree talus slopes pooling automatically at steep cliff bases.
   - Implement cooled pahoehoe rope-lava crust (`roughness ~0.85`, high micro-relief) cracking open along strain lines to expose incandescent `1,200 K` blackbody magma (`kelvin` + `core_kelvin`, true HDR emission + thermal volume source).
   - Encode environmental weathering laws in `lib/kit/substances/`: vivid velvety moss (`subsurface`) on sheltered upward faces (`dot(n, up)` + cavity moisture), pale lichen on windward faces, and dark wet basalt near waterlines.
2. **Aeolian sand and wind-carved stone grammar (`lib/kit/nature/dunes.wrela`).**
   - Implement sharp ridge-crest dune fields separating gently curved windward faces from steep `32 deg` angle-of-repose slip faces, warped by a smooth global wind vector field `W(p)`.
   - Layer wind-perpendicular micro-ripples (`2 cm` to `15 cm` wavelength), stochastic silica-grain specular sparkle, and warm sunlit crest SSS.
   - Implement wind-fluted sandstone outcrops (horizontal aeolian abrasion grooves) and an automatic sand-drift operator that piles smooth windward snow/sand wedges against any architectural SDF placed inside a desert biome.
3. **Multi-biome botanical forest grammar (`lib/kit/nature/forest.wrela`).**
   - Author skeletal trunks, fluted buttress roots (`smin`-blended into forest soil with raised root mounds), curving boughs, and fallen nurse logs with deep anisotropic bark fissures and shade-side moss.
   - Replace blobby sphere canopies with crisp **instanced botanical foliage cluster Tapes** (conifer needle fans, broadleaf birch/beech sprays, redwood boughs, giant sword-fern fronds) placed across branch-tip lattices with 4D wind sway (Phase 7) and strong warm backlit 3D SSS.
   - Ship four parameterized forest profiles from the same grammar:
     - *Cathedral coastal redwood* (`40 m` to `65 m` fluted trunks, high canopy, sword ferns, mossy floor).
     - *Highland volcanic birch and pine* (gnarled pale-barked birch + dark wind-bent pine rooted in black basalt and vivid moss).
     - *Autumn beech and aspen* (backlit gold and crimson translucent leaf clusters + fallen leaf litter).
     - *Wind-sculpted coastal cypress* (twisted lean aligned with ocean wind vector).
4. **Monumental architecture grammar (`lib/kit/arch/monument.wrela`).**
   - Implement composable structural primitives using `FOLD_SYMM`, `MOD_CELL`, and `MOD_POLAR`: ashlar stone walls, recessed mortar joints, beveled arches with keystones, fluted colonnades, vaulted ribs, multi-tier aqueducts, stepped cyclopean sanctuaries, radial domed observatories, spiral stone stairs, and carved floor medallions.
   - Key unique per-block stone tone, hairline cracks, and mortar depth from `cell_id` so repeated colonnades never look tiled.
   - Apply automatic curvature-driven weathering: chipped edges strictly where convex curvature `k1 + k2` is high, moss/dust strictly on upward cavities, sand drift from `dunes.wrela`, or volcanic ash fallout from `geology.wrela`.

### Done when

All four grammar test scenes pass `tools/w judge` (value hierarchy, 60-30-10 rest-to-detail ratio, 4-rig material separation, zero floating contacts), compile to compact Tape v3 blobs (`<= 16 KiB` each), and pass `tools/w check` with zero new WebGPU pipelines.

---

## 11. Phase 4: three hero islands and endless Tape-streamed archipelago

Goal: compose three unforgettable, radically distinct hero islands inside one continuous endless ocean, backed by deterministic sector seeding and `O(1)` VRAM Tape streaming.

### Check first

1. Define three Biome Gold Scenes (`Island 1`, `Island 2`, `Island 3`) plus one full `Archipelago Vertical Slice` scene in `game/scenes/main.wrela`.
2. Add an automated streaming soak test that sails the camera/skiff across `12` sequential ocean sectors (`> 24 km` travel), asserting `O(1)` flat peak VRAM (`<= 280 MiB`), `O(1)` WASM linear memory (`<= 70 MiB`), `<= 64 KiB` Tape payload per island, and zero frame hitches (`<= 16 ms` worst frame on desktop).

### Work

1. **Author Island 1 — Basalt Coast & Volcanic Rift (`game/world/islands/basalt_volcano.wrela`).**
   - Compose hexagonal basalt sea stacks, a black wet-sand landing cove, sweeping volcanic scree cloaked in sheltered green moss, an active glowing `1,200 K` lava fissure feeding backlit volumetric ash/steam plumes with curved heat shimmer, and a weathered cliffside stone observatory overlooking the sea.
   - Color script: stark charcoal/obsidian basalt, silver coastal mist, emerald moss accents, and deep orange-gold blackbody magma glow.
2. **Author Island 2 — Knife-Edge Dunes & Sunken Observatory (`game/world/islands/desert_observatory.wrela`).**
   - Compose sweeping knife-edge golden dunes (`32 deg` slip faces), wind-fluted sandstone pillars, a half-buried monumental radial observatory with carved arches and sun-tracking stone rings emerging from drifted sand, a shallow turquoise salt lagoon with caustic floor, and shimmering horizon heat haze.
   - Color script: sun-bleached ochre and warm cream sandstone, crisp deep indigo cast shadows, turquoise shallows, and golden backlit dune crests.
3. **Author Island 3 — Cathedral Misty Forest & Overgrown Aqueduct (`game/world/islands/cathedral_forest.wrela`).**
   - Compose a steep coastal ravine filled with towering cathedral redwood trunks, sword-fern glades, mossy fallen logs, a clear mountain stream tumbling over wet pebbles with bright streambed caustics into a sheltered cove, volumetric sunbeams piercing backlit translucent foliage, and a colossal moss-draped stone aqueduct spanning the ravine.
   - Color script: cool blue-silver valley mist, deep cedar/moss greens, warm backlit amber leaf transmission, and golden shafts of low sun.
4. **Wire deterministic endless archipelago generation and seamless Tape streaming (`game/world/archipelago.wrela`, `lib/engine/march/store.wrela`).**
   - Seed an infinite grid of `2 km x 2 km` ocean sectors deterministically from `(sector_x, sector_z, world_seed)`, placing the three hero islands in the starting triangle (`~1.2 km` apart so each silhouette is visible on the misty horizon from open water) and generating varied biome islands infinitely beyond them using the four Phase 3 grammars.
   - Stream each approaching island's certified Tape v3 payload (`<= 64 KiB`) when within `2.5 km`, warm up Bernstein surrogates and surface bricks silently across background frames before shore arrival, and evict bricks cleanly beyond `3.0 km`.
5. **Run the Creative Director review loop on all three islands.**
   - Generate multi-view + close-up + 4-light-rig `tools/w sheet` contact sheets and 16-frame sailing approach `tools/w clip` MP4s for each island.
   - Iterate composition, silhouette framing, color temperature, and 60-30-10 detail density until every island clears `tools/w judge` with zero artifacts.

### Done when

A player can start on open ocean in the wooden skiff, spot all three hero islands rising out of horizon mist, sail seamlessly onto each shore with zero loading screens and zero pop-in, sail infinitely past them into newly generated archipelago islands with flat `O(1)` VRAM (`<= 280 MiB`), and pass all `tools/w judge` and `tools/w check` gates.

---

## 12. Phase 5: live physical magic, Reaction Tapes, procedural audio, and vertical-slice sign-off

Goal: connect the game's core physical magic (`docs/lore.md`, `docs/spell-language.md`) and procedural modal audio (Phase 10) directly to the archipelago so every island is alive, reactive, and playable.

### Check first

1. Add integration tests verifying that casting fire, frost, wind, and ward spells against island stone, ocean water, dunes, and forest foliage executes via Reaction Tapes with zero new pipelines, zero NaNs, and exact restoration/persistence in Cell Tapes.
2. Add an audio sanity check verifying non-silent, bounded (`[-1.0, +1.0]`, zero NaNs, zero clicks) procedural output from ocean surf, wind-in-sail, skiff wood creak, volcanic crackle, and forest wind Tapes.

### Work

1. **Connect live physical spells and Reaction Tapes to archipelago materials (`game/rules/`, `game/world/`).**
   - **Fire / magma spells:** raise `kelvin` on stone and wood (blackbody incandescence), char wood albedo, carve fractured pockets into solid veined rock, melt frost/ice into glossy wet clearcoat + rising volumetric steam, and trigger curved-ray heat shimmer.
   - **Frost spells:** flash-freeze ocean shallows or streams into specular translucent ice sheets (walkable/skatable with internal SSS and refracted bubbles) and grow crystalline frost needles along stone edges.
   - **Wind and calm spells:** inject localized vector impulses into the 4D wind and ocean wave fields — filling the skiff's sail, parting coastal fog, bending forest canopies, and kicking up drifting desert sand.
   - **Ward lenses:** summon solid refractive crystal barriers that bend incoming light via 4-band spectral dispersion and curved-ray refraction while enforcing `MASK_OUTSIDE_WARD`.
2. **Add procedural environmental audio Tapes (Phase 10 `AudioWorklet`).**
   - Author compact certified audio Tapes driven directly by live physical state: distance-to-shore surf intensity (`d_island(p)`), apparent wind speed in sail and canopy, hull buoyancy creak rate, volcanic fissure rumble/crackle, and stream water babble.
3. **Update `docs/lore.md` with the archipelago geography and sailing pillars.**
   - Record the endless archipelago setting, the skiff as a caster's vessel, and how seasonal cataclysms sweep across islands as evolving Tape fronts (`AGENTS.md`).
4. **Run full vertical-slice verification and soak.**
   - Verify `tools/w check`, `tools/w perf`, `tools/w judge` on all three hero islands + open sea sailing, 16-frame `tools/w clip` renders on each biome, and a 30-minute multi-island sailing soak confirming flat VRAM and WASM memory.

### Done when

Every Section 2 performance, memory, optical, streaming, and Art Director Judge target holds simultaneously on the live playable archipelago vertical slice across `m4_air`, `rtx4060`, and `handheld`, with zero new pipelines beyond `45`, flat `O(1)` VRAM over `12+` islands, working live Reaction Tape spells and procedural audio, and passing `tools/w check`.

## 13. Excluded items

This vertical-slice plan explicitly excludes:

1. **Modern urban clutter and hand-modeled prop sprawl.** Do not build dense city streets, interiors filled with hundreds of bespoke decorative clutter items, or unique one-off static meshes.
2. **Photorealistic human facial animation or motion-capture pipelines.** Characters and casters use expressive, stylized robed/cloaked/masked silhouettes that match the field engine's strengths.
3. **Polygon meshes, triangle terrain chunks, or UV-mapped textures.** All islands, trees, water, skiffs, and ruins stay 100% procedural fields compiled to certified Tapes and Bernstein surrogates.
4. **A second rendering path or quality-mode shader fork.** All machines share the single WGSL/WebGPU 1.0 draw path; handheld scaling adjusts only resolution scale and half-res GI/volume dispatch resolution.
5. **Full MMO backend networking, guild systems, or inventory UI.** This plan proves the endless client world, Tape streaming contract, skiff sailing, nature/architecture visual bar, and live physical spells; server persistence and multiplayer matchmaking build on top of this slice separately.

## 14. Risks

| Risk | Mitigation | Verification |
| --- | --- | --- |
| Procedural forests look like blobby spheres or exceed Tape op budgets | Use skeletal trunks plus instanced botanical leaf-spray/needle-fan cluster Tapes (`MOD_CELL`) with backlit 3D SSS and `SKIP_IF_SCALE_LT` canopy LOD | Close-up + wide `tools/w sheet` review, `tools/w judge`, and `finish_binned_cs` GPU timing check |
| Procedural landscapes look noisy everywhere ("procedural noise soup") | Enforce the 60-30-10 spatial-frequency law in every grammar; concentrate detail at ridges, strata seams, bevels, and high curvature | Automated `tools/w judge` spatial-frequency tile histogram (`>= 50%` calm rest tiles) |
| Floating-origin sector shift causes 1-frame temporal reprojection flash | Apply exact integer sector-offset translation to `last_view`, radiance cache lookup coordinates, and finish reuse on shift frames | Automated sector-crossing `tools/w clip` test asserting `0` single-frame luma spike |
| Sparse optical passes (SSS, spectral, curved rays, micro-relief) leak cost onto non-matching pixels | Gate each pass strictly by warp binning, material property mask, bounding volume, or `SKIP_IF_SCALE_LT` footprint threshold | Per-pass `tools/w perf` isolation test verifying `0 ms` delta when masked materials are absent |
| Brick atlas fragments or leaks VRAM while sailing across many islands | Evict departing island bricks cleanly beyond `3.0 km` and compact free slots in `lib/engine/march/store.wrela` | 12-island (`> 24 km`) automated sailing soak verifying flat `<= 280 MiB` peak VRAM |
| Hard seam between 3D wave ocean and `20 km` analytic horizon plane | Match far-ocean BRDF, average wave roughness (Toksvig), and aerial perspective across a smooth distance blend (`400 m` to `2,000 m`) | Horizon-seam numeric probe asserting `<= 2 / 255` max luminance jump |
| SDF shoreline foam or wet bands alias on grazing camera angles | Filter shoreline distance `d_island(p)` by pixel footprint `sigma` and clamp splash clearcoat smoothly | Grazing-angle `tools/w clip` shoreline shimmer check |
