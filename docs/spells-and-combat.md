# Spells and combat design

Status: design document (2026-12-01). Only the signature lightning-sand-glass parry prototype
(`game/world/parry.wrela`) and the compact world-edit primitives (`lib/engine/matter/edits.wrela`)
exist today. Everything else in this document specifies what to build next.

This document expands on `docs/lore.md` (language, controls, parry cadence, and duel wards),
pairs with `docs/spell-language.md` (constrained CCG grammar, morphology, rally mechanics,
pre-compiled grimoire Subtapes, and Tape v3 lowering), and connects both to
`docs/plans/m4-visual-and-perf.md` (physical spell optics, radiance cache, caustics, and M4 frame
budgets).

---

## 1. Purpose: spectacle through emergence

Most real-time magic systems force a choice between visual quality and emergence. Hand-authored
effects look sharp only for a fixed catalog of spells; emergent systems usually devolve into flat
glowing spheres and overlapping particle noise.

`wrela-next` avoids that split because **all content is a mathematical field drawn through one
physical renderer** (`AGENTS.md`). A spell is never a pre-baked mesh or sprite sheet. The game
compiles a spoken sentence into composable 3D fields (`Surface`, `Medium`, `Substance`, and grains),
and the engine lights, refracts, fractures, and bounces radiance off them using the same physical
path as the rest of the world.

Five invariants guide every spell and combat mechanic:

1. **Emergent spectacle, zero per-spell art hacks.** Visual drama comes from general field physics
   and optical transport, so any sentence a caster invents looks as rich as a showcase duel.
2. **Heroic physics, honest optics.** Light, blackbody emission, Fresnel, Snell refraction,
   dispersion, and energy conservation stay physically exact. Timescales, binding forces, and
   material thresholds are tuned for combat readability and theater.
3. **Readable in 1.2 to 2.0 seconds without UI clutter.** Every spoken word telegraphs through
   physical buildup in the world, 3D medium-born glyphs, and sound—never floating ground rings or
   stat overlays.
4. **Prior spells become physical fuel.** Raised walls, slumped mounds, vitrified glass, puddles,
   steam clouds, and scorched stone stay in the arena long enough for either caster to harvest,
   transmute, or weaponize on later beats.
5. **Bounded chaos inside the ward.** Arena deformation is tactical and visceral while staying
   movement-safe, sightline-safe, grief-proof, and within the M4 16.6 ms budget.

---

## 2. Heroic physics

Unmodified real-world physics is often visually dull at game timescales. Real lightning lasts tens
of microseconds, scatters dry sand into a dusty hole, and leaves an opaque brown tube underground.
The signature parry in `game/world/parry.wrela` works because its **light and silica optics are
real** (30,000 K plasma, 2,001 K Planckian glass core, IOR 1.5 refraction, dispersed caustics,
conchoidal fracture), while four world-level physical levers make the motion theatrical:

1. **Combat-beat thermal and phase timescales (0.4 s to 4.0 s).**
   Real phase transitions happen in microseconds (invisible) or minutes (boring). Thermal
   diffusivity, boiling expansion, and crystallization speed are scaled into readable combat beats:
   molten glass stays vividly incandescent for ~2 to 3 seconds while cooling; flash-steam domes
   expand over ~0.4 s; ice lattices visibly grow across a collision manifold in real time.
2. **Coherence as a physical binding field.**
   In `docs/lore.md`, spoken words impose *Form* against natural dispersion (coherence). Coherence
   acts as a real surface-tension and suspension field during a cast and for a short beat after
   contact:
   - It holds a freshly fused glass branch suspended in mid-air before gravity and thermal stress
     break it.
   - It holds a raised sand wall at a dramatic, crisp crest before it slumps into a mound.
   - It keeps water, dust, and molten metal shaped into sculptural ribbons, fans, and sheets rather
     than turning instantly into murky mist.
3. **Silhouette-readable optical thresholds and resonant fracture.**
   At over-the-shoulder duel distance (10 to 20 m), subtle real-world air refraction or powdery
   crumbling is hard to read. The engine keeps optical equations honest while using world constants
   that read cleanly at distance:
   - Distinct refractive dispersion (Abbe spread) so caustics from glass and ice pop across wet
     basalt and sand.
   - Clear air-GRIN refractive gradients around heat plumes and compression shockwaves so the
     background architecture visibly warps around energetic casts.
   - **Resonant brittle fracture:** cooling glass, flash-frozen ice, and stressed stone hold intact
     under rising internal stress (brightening along interior stress planes and ringing audibly),
     then snap all at once into large, readable curved conchoidal shards rather than fine gravel.
4. **Season-seeded material constants.**
   Per `docs/lore.md` section 3, each material carries magical constants whose equations live in the
   open code and whose values come from the season's seed (melt threshold, resonance frequency,
   conductivity, coherence decay). Heroic physics is not a hidden override—it is the physical law
   of the season's world, measurable in play.

---

## 3. The four-layer spell field contract

A sentence in `game/` compiles into a compact `SpellProgram`: a tree of Form SDFs, domain warps,
Source references, Timing curves, and Medium/Material descriptors. The engine never sees "fireball"
or "sand wall." Every active `SpellProgram` evaluates into **four coupled visual layers** from the
same underlying field math:

| Layer | Engine trait / pass | What it creates automatically |
| --- | --- | --- |
| **1. Matter** | `Surface` + `Substance` (`draw_beside` or `WorldEdits`) | Solid, molten, liquid, or crystalline geometry with exact normals, IOR, roughness, microsurface, and internal temperature. |
| **2. Participating medium** | `Medium` (`through_medium`) | Ionized plasma, lifted quartz sand clouds, flash-steam, frost mist, and soot driven by the field's density and temperature gradients. |
| **3. Optical distortion** | Low-IOR GRIN `Surface` (`refract_glass`) | Rising heat shimmer above fire and hot glass, compression shockwaves ahead of wind/kinetic casts, and electrostatic air lensing around lightning. |
| **4. Light and shadow coupling** | `given_off()` + Radiance Cache + Shadow Cubes + Caustics | True blackbody illumination bouncing across the arena in 1 to 2 frames, dynamic shadows through smoke and debris, and dispersed caustics on receiver surfaces. |

### Universal state channels

So arbitrary spells can collide and transmute without special-case branches, every `SpellProgram`
exposes four continuous physical fields over world position `p` and time `t` inside its `Bound`:

- **Temperature / thermal flux** $T(p, t)$ (heat, plasma, or heat-sink cooling).
- **Momentum / pressure** $\mathbf{v}(p, t), P(p, t)$ (wind shear, impact force, shockwave front).
- **Charge / ionization** $E(p, t)$ (arc paths, conductivity, static breakdown).
- **Matter** $(d(p), \text{Material}, \text{Coherence})$ (signed distance, physical material, and
  remaining binding strength).

---

## 4. Emergent parries and field algebra

Parrying is not a binary cancel or a table of hardcoded counters. When two active spell `Bound`s
overlap, `engine::matter::contact` resolves exact space-time intersection using compiler interval
arithmetic. Over the 3D intersection field `smax(d_A, d_B)`, the duel solver evaluates universal
**material phase-change rules** and optionally domain-warps the resulting field along the incoming
momentum $\mathbf{v}(p)$.

Because the intersection operates directly on arbitrary Form SDFs, **unauthored 3D sculptures emerge
from grammar alone**:
- A *veil* of sand into a *bolt* of lightning yields a jagged hanging fulgurite branch.
- A *fan* of sand into a *ring* of lightning yields a glowing, twisted crown of molten glass that
  hangs in mid-air before shattering into curved shards.
- A *wall* of water into a *stream* of fire yields a directional flash-steam pressure jet that blasts
  back along the impact normal.

### Core material interaction matrix

| Force / Energy | Matter | Emergent physical result |
| --- | --- | --- |
| **Lightning ($T, E$)** | **Sand** | Sintered fulgurite glass (`SILICA_GLASS`) with a 2,001 K molten core inside clear silica; hangs under coherence, casts dispersed caustics, then shatters into hot conchoidal shards. |
| **Lightning ($E$)** | **Water / Wet stone** | High-conductivity breakdown: bolt branches rapidly across the liquid/wet surface, amplifying spread and punishing a mistimed water parry. |
| **Lightning ($T, E$)** | **Metal** | Attracts and grounds the arc along the conductor; heats metal edges to incandescent temper temperatures with Airy thin-film oxide sheen as it cools. |
| **Fire / Heat ($T$)** | **Sand** | Surface-melts and glazes sand into heavy, viscous molten silica that slumps slowly and hardens into rough dark glass crust. |
| **Fire / Heat ($T$)** | **Water** | Violent phase change into a dense flash-steam `Medium` dome inside a spherical GRIN compression shockwave that pushes nearby debris and breaks line of sight. |
| **Fire / Heat ($T$)** | **Ice** | Rapid melt + steam veil, leaving a slick wet conductive film on the arena floor. |
| **Heat-sink ($-T$)** | **Water / Steam** | Crystallizes along the exact collision manifold into a sharp, translucent ice lattice throwing prism caustics. |
| **Heat-sink ($-T$)** | **Molten glass / Metal** | Thermal-shock quench: spikes internal Biot stress instantly, forcing immediate violent resonant shatter into flying shards. |
| **Wind / Shockwave ($P, \mathbf{v}$)** | **Loose sand / Steam** | Domain-warps and redirects the cloud along $\mathbf{v}(p)$, sculpting gusts, curtains, or dust blinds. |
| **Wind / Shockwave ($P, \mathbf{v}$)** | **Molten glass / Water** | Stretches fluid matter into spun filaments, arcs, or tearing liquid sheets along the velocity gradient. |
| **Wind / Shockwave ($P, \mathbf{v}$)** | **Rigid glass / Ice** | Triggers acoustic resonance shatter, launching curved `Fragment` shards downrange along the pressure gradient. |

### Physical rally outcomes and sculptural hang beats

Outcomes follow `docs/lore.md` section 7 and `docs/spell-language.md` section 4 directly from
overlap geometry, timing, and return mode (timing is the novice floor; setup is the master
ceiling):

- **Safe block, exact timing** (1 flick, e.g., raw `ward` or `sand`): survives on timing and
  physical sight alone; messy fused splatter, reduced knockback, neutral reset.
- **Volley / redirect, exact timing** (2 flicks, e.g., `back, wide` or `spin, fast`): keeps the
  rally live by returning the captured energy packet faster and hotter—escalating blackbody
  temperature and pace with each exchange so rallies build toward a decisive break.
- **Transmute / plant, exact timing** (2 flicks, e.g., `through, sand`): captures the full energy
  cleanly into a coherent transmuted sculpture. Zero damage, **physical matter left in play**, and a
  **sculptural hang beat** (~0.8 to 2.0 s of suspended glowing glass, hovering vapor torus, or
  ringing crystalline lattice). That hang beat gives the defender's earned counter-window an
  unmistakable visual climax—and the momentum window to fire a prepared signature grimoire page or
  harvest the new fuel immediately.
- **Bank / absorb, exact timing** (2 flicks, e.g., `into, floor` or `draw, heat`): kills rally pace
  and stores the energy in arena fuel or in hand for a fast follow-up beat.
- **Mistimed counter:** too early and the medium disperses before contact; too late and the leading
  edge strikes the caster's ward before the tail transmutes.
- **Wrong counter** (e.g., `water` into `lightning`): physical conduction makes the impact worse.

---

## 5. Matter as persistent fuel

Nothing a spell creates vanishes arbitrarily once the cast finishes. Matter remains in the duel ward
until it naturally cools, settles, or shatters—and **either caster can read it as a Source or Medium
for later sentences**.

Drawing from matter already gathered in the arena costs **less personal flux and fewer spoken
words** (defender's and opportunist's leverage, `docs/lore.md` section 3), turning a duel into a
layered physical conversation across multiple beats:

### Example multi-beat fuel chains

1. **Sand wall → slumped mound → hurled mass:**
   - *Beat 1:* Defender speaks `raise, wall, sand` to block an incoming bolt or break a fast line.
   - *Beat 2:* Over 10 to 15 seconds, the wall's coherence decays and it **slumps into a wide,
     settled sand mound** on the arena floor—still tracked as real loose sand inside the ward.
   - *Beat 3:* Later in the fight, either caster speaks a short sentence targeting that mound
     (`from mound, hurl, fan` or `through mound` during a parry), violently lifting the pre-gathered
     mass at a fraction of the flux cost of conjuring a fresh cloud.
2. **Sand wall → vitrified shield → shrapnel storm:**
   - *Beat 1:* Defender raises a sand wall to intercept lightning.
   - *Beat 2:* The lightning does not just stop—it **vitrifies the impact crater on the wall's face
     into glowing silica glass**, hardening the wall so it stops slumping.
   - *Beat 3:* On the next exchange, the attacker (or defender) hits the glass-faced wall with a
     wind shockwave, shattering the brittle wall outward into a cone of curved, white-hot shards.
3. **Fire + water → steam screen → frozen barrier or arc conductor:**
   - *Beat 1:* Fire parried with water creates a lingering flash-steam cloud in mid-arena.
   - *Beat 2:* One caster speaks a heat-sink word into the cloud to snap-freeze it into a jagged ice
     wall; or the opponent throws lightning *through* the humid vapor so the arc branches wide
     across the cloud.
4. **Scorched crater → borrowed heat:**
   - *Beat 1:* A heavy fire strike leaves a glowing, glazed crater on the stone floor.
   - *Beat 2:* A caster uses the residual thermal field as a Source (`from crater, burn`), pulling
     a visible shimmering filament of heat out of the floor to fire a hotter, faster follow-up.
5. **Hanging parry glass → immediate counter-weapon:**
   - *Beat 1:* A clean parry leaves a molten glass branch hanging between both casters.
   - *Beat 2:* During the earned counter-window, the defender speaks a short pressure word to shatter
     the hanging branch *toward* the attacker before its thermal stress pops it symmetrically.

### Tactical tension

Leftover matter is neutral: it belongs to **whoever speaks to it first**. Raising cover protects you
now and banks raw fuel for later—but it also hands your opponent a wall to vitrify, a mound to steal,
or glass shards to turn back against you.

---

## 6. Bounded arena and ward deformation

Arena deformation uses the engine's existing `WorldEdits` log (`lib/engine/matter/edits.wrela`):
up to **32 compact 48-byte CSG operators** (`MODE_UNION`, `MODE_SUBTRACT`, smooth blend `k`, and
optional interior `Substance`) fitting in **1,536 bytes—a single MMO network packet**. Each edit
records a tight `dirty_region()` `Box3` so `Store` re-bakes only the ~10 to 30 bricks touched by the
deformation.

### Two-tier M4 runtime lifecycle

Per `docs/plans/m4-visual-and-perf.md` section 10, continuous 60 Hz deformation never re-surveys
`Store` on the CPU every frame:

1. **In-motion phase (~0.5 to 1.5 s):** While a sand wall rises, melts, or slumps into a mound, it
   renders as a smooth parametric direct field in `draw_beside` (60 fps, zero brick re-bakes).
2. **Settled phase:** Once the shape reaches rest (a standing wall, a slumped mound, a carved
   crater, or a frozen ridge), it commits one 48-byte `EditOp` into `WorldEdits`. `Store` re-bakes
   only the intersecting bricks so the deformation casts full shadows, bounce GI, caustics, and
   exact foot/projectile collisions at near-zero steady-state cost.
3. **Fracture or collapse phase:** When shattered by a spell or decayed past coherence, the `EditOp`
   is removed and handed off to curved `Fragment` shards or a collapsing grain/`Medium` burst in
   `draw_beside`.

### Five bounds that keep arenas playable

Deformation must never soft-lock movement, hide spell telegraphs, enable griefing, or exceed M4
memory and frame targets. Five physical rules enforce those limits without arbitrary "cannot cast
here" error messages:

1. **Fixed grammar Forms only (`docs/lore.md` section 11).**
   Casters deform terrain exclusively through physical Forms (*wall, mound, ridge, crater, trench,
   pillar*). There is no freehand sculpting tool—eliminating inappropriate player-drawn shapes and
   guaranteeing analytic `Bound` and Lipschitz contracts.
2. **Finite ward budget and smooth eviction (32 `EditOp`s max).**
   - Raising terrain draws from the ward's loose deformable mantle (creating subtle companion
     depressions around a raised wall rather than conjuring infinite terrain).
   - If a long duel reaches 32 active edits, adding a new edit does not fail or pop old geometry
     out of existence: the oldest low-coherence edit triggers a natural slump or collapse transition
     in `draw_beside` to free its slot.
3. **Coherence decay and natural material lifecycles.**
   - *Unbound loose matter* (sand walls, snow ridges): holds steep height for ~10 to 15 s, then
     slumps smoothly into a low, traversable mound (~15 to 25 s) that remains harvestable as fuel
     before gradually settling back into the floor.
   - *Transmuted rigid matter* (vitrified glass walls, frozen ice barriers): persists longer (~25 to
     40 s) without slumping, but stays brittle so shockwaves or thermal shock clear it cleanly.
   - *Transient surface overlays* (scorch, melt glaze, wetness, residual heat shimmer): fade
     continuously over ~15 to 30 s.
4. **Structural and body-clearance guardrails.**
   - *Indestructible bedrock:* Deformation acts only within the arena's deformable mantle (first
     value: **0.5 m max excavation depth** below baseline floor) and respects a flux/coherence height
     ceiling (first value: **2.2 m max wall height**). No inescapable pits or sky-scraping towers.
   - *Personal ward clearance:* Every living caster's involuntary ward (`docs/lore.md` section 2)
     repels solid deformation. Rising walls or freezing lattices automatically part or fracture
     around a caster's body ward radius—no caster can be encased, buried, or pinned inside terrain.
   - *Yielding loose matter:* Slumped mounds and unconsolidated sand walls are steppable or
     breakable on contact so navigation never deadlocks.
5. **Sightline and telegraph preservation.**
   - Raised cover stays at chest-to-head height (or becomes refractive/translucent when vitrified
     into glass) so over-the-shoulder lock-on duels never lose track of the opponent.
   - An opponent's overhead 3D glyphs, ionization arcs, heat shimmer, and cast audio read clearly
     above or through cover, preserving the 1.2 to 2.0 s parry read even during terrain play.

### Clean bout reset and reactive duel wards

Every duel—in an arena or in the open world—takes place inside a translucent Airy thin-film ward
(`docs/lore.md` section 8; `docs/plans/m4-visual-and-perf.md` Phase 3):

- **During the duel:** Any shockwave, stray bolt, or flying shard striking the ward boundary drives
  a **traveling film-thickness wave (nm)** across the ward surface, producing a luminous iridescent
  ripple that visibly absorbs the impact while spectators stand safely inches outside.
- **When the duel closes:** Dropping the ward triggers a brief release wave that dissolves all
  `WorldEdits`, transient scorch/wetness overlays, and cooling shards back to the pristine arena.
  No permanent terrain clutter accumulates in the open world.

---

## 7. Staging, physical glyphs, and visual mastery

### Choreographing the 1.2 to 2.0 s cast

Because every spell takes 1.2 to 2.0 seconds to speak word by word (`docs/lore.md` section 7), the
grammar itself supplies cinema-grade anticipation, compression, and release:

1. **Word 1 — Source / Medium (Awakening):** The world physically responds before the spell forms.
   Speaking *sand* lifts sparkling quartz glints from the floor or nearest slumped mound; speaking
   *lightning* sends hairline corona filaments crawling up the caster's stave and nearby wet basalt;
   speaking *from the brazier* (or *from the crater*) stretches a visible shimmering thermal thread
   from that exact world object to the caster's hand.
2. **Word 2 — Form (Tension):** Refractive air lensing and field boundaries snap into geometry—a
   tightening spear, coiled ring, rising wall base, or sweeping fan—like a lens bringing light into
   focus.
3. **Word 3+ — Timing / Modifiers (Compression and feints):** *Hold* visibly compresses the field,
   raising temperature so blackbody emission climbs from orange toward blinding blue-white while the
   surrounding GRIN shockwave tightens. *Split* bifurcates the field into twin orbiting lobes.
   *From below* cracks and lifts shimmering dust across the floor beneath the target.

### Medium-born 3D glyphs

Spoken words never appear as flat floating UI icons. Each word's season-seeded glyph renders as a
3D field structure forged from the spell's own medium:

- **Lightning / energy words:** Razor-sharp 30,000 K plasma filaments with subtle HDR aperture
  diffraction starbursts.
- **Sand / earth words:** Suspended quartz grains locking briefly into shimmering **Chladni acoustic
  standing-wave patterns** with microfacet glints before collapsing into the cast.
- **Water / ward / air words:** Shimmering Airy thin-film ripples suspended in air that bend the
  architecture behind them.

**Readability and discovery:** For words the viewer already knows, the glyph snaps into crisp
harmonic focus (and clean spectral alignment); for words the viewer does not yet know, it stays raw,
untranslated geometry—turning language fluency directly into visual clarity.

### Mastery visible at a glance

Growth in `docs/lore.md` section 5 is horizontal—efficiency, coherence, and timing rather than level
numbers. Those physical parameters produce an unmistakable visual hierarchy with zero UI badges:

- **Novice cast (low efficiency, loose coherence):** Turbulent, smoky, leaking stray sparks and
  soot, warm amber-orange blackbody color (~1,800 K), soft noisy boundaries.
- **Master cast (near-100% efficiency, tight coherence):** Clean laminar geometry, minimal wasted
  smoke, blinding white or blue-white blackbody core (6,000 to 30,000 K), crisp optical starbursts,
  and needle-thin refractive shockwave shells.

### Contrast, exposure, and deterministic contact replays

Flashy effects fail when everything glows at full brightness simultaneously. Visual impact comes
from dynamic range and stillness:

- **HDR exposure punch (`picture::look`):** A 30,000 K lightning strike is orders of magnitude
  brighter than daylight. Brief physical exposure adaptation pulls the surrounding arena momentarily
  darker during the flash—making the bolt, 2-frame multi-bounce GI on wet stone, and aperture
  starburst pop—then recovers onto the warm 2,001 K glowing glass in the sudden quiet.
- **Deterministic path-traced slow-motion replays (`docs/plans/m4-visual-and-perf.md` Phase 5):**
  Because every duel runs deterministically inside its ward from recorded inputs and the season
  seed, any contact moment can slow down or freeze and refine progressively in `paced.wrela` with
  thin-lens bokeh, exact multi-bounce internal glass reflections, and razor-sharp caustics—turning
  live duel highlights into reference-grade footage directly from gameplay.

---

## 8. Layer boundaries and M4 budgets

Dependencies strictly point down (`AGENTS.md`):

| Layer | Where | Owns |
| --- | --- | --- |
| **Game** | `game/` | Language grammar, season-seeded vocabulary and material constants, `SpellProgram` compilation, reaction table, duel ward state, fuel tracking, and bout reset rules. |
| **Engine** | `lib/` | Field evaluation (`Surface`, `Medium`, `Substance`, `Grains`), `engine::matter::contact`, `WorldEdits` brick updates, curved `Fragment` shatter, GRIN refraction, Airy thin-film, 2-frame radiance cache, dispersive caustics, and `paced` replay refinement. |
| **Toolchain** | `toolchain/` | `@budget` work verification, interval and affine bounds, Lipschitz proofs, and compile-time field cost estimation (the compiler knows nothing about spell words or duel rules). |

### M4 performance and correctness targets

All combat states must hold inside the targets of `docs/plans/m4-visual-and-perf.md` at
`2560 x 1664` display (`1280 x 832` drawn, `SCALE = 2`):

- **Hero parry clash with caustics, internal glow, GRIN distortion, and shards:** 14.0 ms or less.
- **Full arena duel with active deformation, `Medium`, and 16,384 grains:** 16.6 ms or less.
- **Settled terrain commit (`WorldEdits` dirty-region re-bake):** 10 to 30 bricks per edit, zero
  visible hitch (amortized cleanly within budget).
- **Active terrain edits per ward:** 32 `EditOp`s max (`1,536` bytes).
- **Geometric soundness:** 0 holes across all deformed terrain, transmuted collision manifolds, and
  curved conchoidal `Fragment` sets (`tools/gate --full`).

---

## 9. Checks and first prototypes

Every claim in this design must ship with a numeric check (`AGENTS.md`):

### Measurable checks

1. **Field and reaction soundness:** Every emergent intersection field, domain-warped fluid,
   deformed `WorldEdits` terrain, and curved `Fragment` set passes interval bounds, Lipschitz
   verification (`verify_moving_soundness`), `the_pieces_of_a_thing_are_all_of_it`, and full hole
   audit (0 holes).
2. **Optical match against reference:** Every new spell medium, transmuted material, GRIN shockwave,
   and Airy ward ripple lands in `lib/engine/reference/paced.wrela` first and passes the `light`
   judge within target error.
3. **Telegraph readability score:** Measure silhouette contrast, frame occupancy, and time-to-first
   visible cue across the 1.2 to 2.0 s buildup (including behind chest-high cover) so no spell
   becomes unreadable visual noise.
4. **Playability & anti-grief invariant tests:** Automated duel fuzzing verifies no caster is ever
   trapped inside a deformation, excavation never breaches bedrock, wall height never exceeds the
   ceiling, 32-op overflow evicts smoothly, and bout end restores bit-identical baseline arena
   geometry.
5. **Fuel economy & balance checks (`docs/lore.md` section 15):** Agent populations test whether
   fuel-reuse combos reward setup and counterplay without creating a single dominant loop.

### Next prototypes (after `game/world/parry.wrela`)

Build three focused vertical slices to prove emergence, heroic physics, and bounded deformation
before scaling up the full vocabulary:

1. **Sand wall → slump → hurl loop:** Raise a sand wall in `draw_beside`, commit it to `WorldEdits`,
   slump it into a low mound as coherence decays, then harvest and hurl that mound in a follow-up
   cast. Measure brick re-bake time and frame stability.
2. **Vitrified wall → resonant shatter:** Throw lightning into a standing sand wall, vitrifying the
   impact crater into glowing silica (`MODE_SUBTRACT` with molten interior `Substance`), then hit
   the glass-faced wall with a shockwave to shatter it into cooling conchoidal shards.
3. **Fire + water flash-steam dome:** Collide a fire bolt with a water veil to spawn a volumetric
   steam `Medium` wrapped in an expanding GRIN compression shockwave, verifying background lensing,
   multi-bounce GI drop, and M4 frame time.

---

## 10. Open questions

- **Slump and persistence timings:** What exact lifetimes (first values: 10–15 s standing sand wall,
  15–25 s harvestable mound, 25–40 s rigid glass/ice) produce the richest 2- to 3-minute duel arc
  without cluttering the floor?
- **Fuel flux discount:** How much cheaper and faster should harvesting pre-existing arena matter be
  compared to conjuring fresh matter so setups feel rewarding without making first-cast defense
  overwhelming?
- **Simultaneous active `SpellProgram` cap:** How many concurrent active direct fields (`draw_beside`)
  can overlap in a 1v1 duel before flux naturally caps them, and what is the worst-case M4 shader
  work budget when two complex casts plus lingering shards coexist?
- **Ward reset presentation:** Should the end-of-duel arena reset sweep across the ward as a fast
  (~1.5 s) translucent coherence wave, or settle rapidly into dust and mist?
