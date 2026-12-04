# Plan: playable 3D arena and spellcraft prototype

Status: proposed prototype plan (2026-12-04). This plan aligns with `docs/spell-language.md`,
`docs/spells-and-combat.md`, `docs/lore.md`, and `docs/plans/compiler-frontier.md` (commit
`7dab1a8`, Tape ISA v3 and live 7-Algebra GPU VM).

This plan uses ASD-STE100 (Simplified Technical English). Each sentence gives one instruction or
one fact.

This plan specifies what to build, how to measure each phase, and when each phase is complete.
Commit messages hold before and after measurements from the same machine (`AGENTS.md`).

---

## 1. Purpose

This plan builds a playable 3D arena prototype (`SCENE 22` in `game/scenes/main.wrela`) for
keyboard and mouse. The prototype runs in the browser WebGPU host (`web/host.ts`) and verifies
headlessly through `tools/w`.

The prototype reuses existing engine and world assets:
- Coastal basalt courtyard, pillars, braziers, ocean swells, sea mist, and ward halo
  (`game/world/arena.wrela`).
- Stand-in caster bodies (`game/world/creature.wrela`).
- Lightning, sand veil, contact solver, glowing glass branch, and curved shard shatter
  (`game/world/parry.wrela`).
- Live compact CSG terrain edits (`lib/engine/matter/edits.wrela`).
- Procedural audio (`lib/std/audio.wrela`) and keyboard/mouse input (`lib/std/input.wrela`).
- Browser SVG wheel, grimoire panel, and replay shell (`web/ui/`).

The prototype provides two modes inside the same courtyard:
1. **Duel Mode:** You fight a stand-in AI rival in a 1v1 rally. You speak 1-to-3-word live spells
   and answer incoming spells on a 4-tier parry ladder. You also harvest persistent `ArenaFuel`
   and invoke four premade grimoire pages.
2. **Non-Combat Mode:** You walk freely in the courtyard without combat pressure. You compose
   custom spells in the workbench and test them on puddles, braziers, walls, or the `Practice
   Emitter`. You read physical `FailureCue` diagnostics, save your pages, and switch back to Duel
   Mode.

---

## 2. Targets

All targets hold in the browser WebGPU host and in the headless native WebGPU test host
(`tools/w check`, `--webgpu-core-only`).

| Subject | Target |
| --- | --- |
| Warm `tools/w check` latency | `200 ms` or less (zero regression on `SCENE 21`) |
| `SCENE 21` canary pipeline, VRAM, and WASM delta | `0` change (`SCENE 22` is dead-stripped from `SCENE 21`) |
| `SCENE 22` frame time (Apple M4, `SCALE = 2`, active clash + 16,384 grains) | `16.6 ms` or less (`60+ fps`) |
| `SCENE 22` idle courtyard frame time (Apple M4, `SCALE = 2`) | `14.0 ms` or less |
| Geometric soundness (`SCENE 22` spells, shards, terrain edits) | `0` ray-march holes and `0` NaNs |
| Grammar parse ambiguity over all wheel paths (depth `<= 4`) | `0` ambiguous parses and `0` dead-end prefixes |
| Client local wheel filter latency | `1 us` or less per step |
| Live duel cast telegraph duration | `1.2 s` to `2.0 s` |
| Novice 1-flick safe-block survival rate on clean timing (1,000 simulated serves) | `70%` or higher |
| Skilled average rally depth (1,000 simulated duels) | `2.5` to `5.5` exchanges |
| Active terrain edits per ward (`WorldEdits`) | `32` ops or fewer (`1,536 B` max) |

---

## 3. Terms

| Term | Meaning |
| --- | --- |
| `ArenaFuel` | Persistent matter in the courtyard that either caster can target (glass branch, sand mound, crater, steam cloud, puddle, or brazier). |
| `ArenaTerrain` | Thin adapter in `game/arena_proto/` that routes terrain edits to `WorldEdits` today and to Phase 5 GPU Tape splicing later. |
| `Cat` | Static syntactic-semantic category of a word or page in constrained Combinatory Categorial Grammar (6 atomic types, slash depth `<= 2`). |
| `CompiledPage` | Pre-compiled grimoire page header with its `Cat`, static cost (`flux`, `coherence`, `cast_time`), and `FieldBusIR` template. |
| `FailureCue` | Structured physical diagnostic returned when a cast misses a physical threshold (for example `ThermalDeficit` or `MissedContact`). |
| `FieldBusIR` | Bounded pure expression DAG over Tape ISA v3 ops representing a spell (`bound`, `form_sdf`, `temp_k`, `momentum`, `charge`, `matter`, `timing`, `contact_op`). |
| `Practice Emitter` | On-demand source in Non-Combat Mode that fires steady lightning, fire, or wind test bolts so you can test custom parry pages. |
| `RallyPacket` | Active energy, charge, momentum, temperature, and volley count moving between the two casters during a rally. |
| `Reaction` | Pure deterministic state transition `(matter_a, matter_b, energy, temp, charge) -> (d_temp, d_phase, new_matter, impulse)` matching `compiler-frontier.md` §13. |
| `SpellProgram` | Generalized parametric field evaluator in `game/arena_proto/` that renders any `FieldBusIR` through the engine's single `O(1)` draw path. |
| `Template Page` | Grimoire page with one open blank slot (`Spell / Matter` or `Spell / Fuel`) filled live by one wheel flick. |
| `Ward Mask` | Guard (`mask_outside_ward`) that prevents any spell, reaction, or terrain edit from mutating matter inside a living caster's body ward. |

---

## 4. Rules and alignment with the frontier compiler

Obey `AGENTS.md` in every phase. The frontier compiler branch (`t3/cutting-edge-compiler-ideas`)
completed Phase 0 (`553eed9`), Phase 1 (`0915a28`), and Phase 2 (`7dab1a8`). That branch is now
implementing Phases 3 through 11. Follow these rules so this prototype merges cleanly with that
branch:

1. **Use a dedicated worktree and branch.** Build the prototype in a separate worktree on branch
   `arena-prototype`, branched from `t3/cutting-edge-compiler-ideas`. Do not edit files in the
   compiler agent's active checkout.
2. **Hold a strict file boundary.** Put new code in `game/spell/` and `game/arena_proto/`. Edit
   only `web/ui/{wheel,grimoire,overlay}.js`, event hooks in `web/host.ts`, and one `else if
   SCENE == 22` dispatch in `game/scenes/main.wrela`. Do not edit `toolchain/`, `lib/std/`,
   `lib/engine/`, or `game/rules/`.
3. **Keep `SCENE 21` untouched.** Because `SCENE` is a compile-time `const`, the compiler removes
   `SCENE 22` from `SCENE 21`. Verify `0` regression on `SCENE 21` metrics in every phase.
4. **Use only Tape ISA v3 ops in `FieldBusIR`.** Restrict `FieldBusIR` nodes to ops in
   `toolchain/ir/src/tape/v3.rs` (`ADD` through `SMIN`, `SIN`, `COS`, `LEN3`, `NORM3`, `NOISE3`,
   `FOLD_SYMM`, `MOD_CELL`, `MOD_POLAR`, `CALL_SUBTAPE`). When Phase 6 (`toolchain/tape-jit/`)
   lands, `FieldBusIR` will lower directly to live Tape v3 bytecode without gameplay or UI
   changes.
5. **Keep all scene fields pure with `@budget`.** Write every new `Surface`, `Field<Substance>`,
   `Medium`, and `Swarm` in pure Wrela with explicit `@budget(work: ...)`. Phase 3 (Tape SAH BVH)
   and Phase 4 (Bernstein Surrogates) will optimize them automatically.
6. **Match the Phase 6 Reaction and Ward contracts.** Write every material clash in
   `game/arena_proto/reactions.wrela` as a pure conserving `Reaction` function with
   `mask_outside_ward`.
7. **Isolate upgrade seams for Phases 5, 7, and 10.**
   - Route terrain edits through `ArenaTerrain` so Phase 5 GPU splicing replaces `WorldEdits`
     cleanly.
   - Route spell intersections through `game/arena_proto/contact.wrela` so Phase 7 `ccd4` and
     `surface_velocity` upgrade them directly.
   - Write procedural sound as pure 1D time fields `s(t) -> f32` in `game/arena_proto/audio.wrela`
     so Phase 10 SIMD Audio Tapes accelerate them directly.
8. **Use zero per-spell art hacks.** Render every live cast and every premade grimoire page
   through the same `FieldBusIR` to `SpellProgram` pipeline.

---

## 5. Controls (keyboard and mouse)

The underlying 8-way wheel model preserves future controller parity. This prototype tunes all
controls for keyboard and mouse first.

| Action | Duel Mode (Locked-On) | Non-Combat Mode (Spellcraft) |
| --- | --- | --- |
| Move | `WASD` orbits and strafes inside the duel ring | `WASD` walks freely around the courtyard |
| Camera and aim | Over-the-shoulder lock-on framing both casters and court midpoint | Mouse look aims at floor, puddles, braziers, or target pillar |
| Cast (Attack) | Hold `LMB` and flick mouse on the 8-way Attack Wheel (or press `1`–`8`); release to cast | Same; casts toward the aimed world point |
| Answer (Parry) | Hold `RMB` to open the fixed 8-way Answer Wheel; flick 1 or 2 words; release at contact | Same; answers bolts from the Practice Emitter |
| Grimoire pages | Press `Q`, `E`, `R`, or `Shift+1..4`; for a `Template Page`, add 1 live wheel flick | Same; Pages V–VIII hold your saved spells |
| Workbench | Press `G` to pause and open the Grimoire and Tongue-Tree Workbench | Press `G` to open the live Sentence Composer and Root×Affix Forge |
| Practice Emitter | Disabled during live duels | Press `F` to fire a steady test bolt (cycles Lightning, Fire, Wind) |
| Switch mode | Press `Tab` to switch between Duel Mode and Non-Combat Mode | Same |
| Reset arena | Press `X` to trigger a ward wave that clears terrain edits and debris | Same |
| Contact replay | Press `V` to scrub and refine the last contact in slow motion (`paced.wrela`) | Same |
| Language view | Press `M` to toggle Fluent Mode (readable glosses) vs. Seeded Mystery Mode | Same |

---

## 6. Four premade grimoire pages

Author all four pages as standard `game/spell/` token sequences. Each page obeys the same flux
ceiling as a live cast and telegraphs over `1.5 s` to `2.0 s` as a harmonic glyph chord.

1. **Page I — *The Fulgurite Snare* (`Spell / Fuel` Template Page)**
   - *Sentence:* `[Blank: Fuel] · from · split · ring · hold · behind`
   - *Behavior:* You invoke the page and flick one live `ArenaFuel` word (for example `that`).
     Twin energy threads siphon heat or charge from that object, form two silent rings behind the
     rival, hold `0.6 s` to bait an early parry, and converge from behind.
2. **Page II — *The Quench Trap* (`Spell \ Spell` Specialist Parry Page)**
   - *Sentence:* `into · floor · split · through · water · un-fire`
   - *Behavior:* You bind this page to an `RMB` Answer slot. When you parry fire or lightning, half
     the energy grounds into a glowing crater at your feet as banked fuel. The other half expands
     into a flash-steam dome with a GRIN shockwave that can snap-freeze into a prism-ice wall.
3. **Page III — *The Slump Ambush* (`Spell` Signature Page)**
   - *Sentence:* `sand · wall · hold · lightning · through · wall · wall-al`
   - *Behavior:* The cast raises a normal defensive sand wall first. Midway through the hold,
     internal lightning vitrifies the front face into `2,001 K` molten silica glass. After a brief
     audible ring, the glass face shatters forward as curved glowing shards.
4. **Page IV — *The Borrowed Sun* (`Spell` Signature Page)**
   - *Sentence:* `from · brazier · fire-en · narrow · hold · bolt-os`
   - *Behavior:* A thermal filament draws heat from the nearest brazier and compresses into a
     narrow `6,000 K` blue-white lance. Even if the rival parries the first pulse cleanly, the
     `-os` echo suffix fires a silent second pulse `0.45 s` later along the same ionized channel.

---

## 7. Phase order

Each phase delivers a runnable, measured increment verified with `tools/w check` and unit or
visual checks.

| Phase | Title | Main files | Primary deliverable |
| --- | --- | --- | --- |
| 1 | Core spell language and seeded lexicon | `game/spell/{mod,grammar,morph,ir,cost,seed,test}.wrela` | Constrained CCG parser, 24 roots + 5 affixes, `FieldBusIR`, `FailureCue`, 0-ambiguity tests |
| 2 | Playable arena scene and live WASM-WebUI bridge | `game/arena_proto/{mod,state,input}.wrela`, `game/scenes/main.wrela`, `web/host.ts`, `web/ui/{wheel,overlay}.js` | Walkable `SCENE 22` courtyard, KB+Mouse lock-on/free cameras, live WASM-driven wheels |
| 3 | Four-layer emergent spell renderer and reactions | `game/arena_proto/{fields,reactions,terrain,contact,glyphs,audio}.wrela` | Generalized `SpellProgram`, full reaction matrix, persistent `ArenaFuel`, 3D glyphs, procedural sound |
| 4 | Rally loop, 4-tier parry, rival AI, and replay | `game/arena_proto/{rally,ai,replay}.wrela` | 1.2–2.0 s staged telegraphs, 4-tier parry ladder, 3 AI profiles, impact hang beat, slow-mo replay |
| 5 | Four premade grimoire pages | `game/arena_proto/pages.wrela`, `web/ui/wheel.js` | All 4 twist pages playable with chordal glyph unfolding and 1-blank live flick binding |
| 6 | Non-Combat Mode and interactive workbench | `game/arena_proto/sandbox.wrela`, `web/ui/grimoire.js` | `Tab` mode switch, Sentence Composer, Root×Affix Forge, Practice Emitter (`F`), Pages V–VIII |

---

## 8. Phase 1: core spell language and seeded lexicon

Goal: build and exhaustively test the deterministic spell language in `game/spell/` on the CPU.

### Check first

1. Write unit tests in `game/spell/test.wrela` that enumerate every reachable wheel path up to
   depth `4` over the 24 starter roots and 5 affixes. Assert `0` ambiguous parses and `0`
   dead-end prefixes.
2. Add parse and normalization tests for all four premade grimoire pages. Assert exact resolved
   `Cat` (`Spell / Fuel`, `Spell \ Spell`, `Spell`, `Spell`) and normalization in `< 20` steps.
3. Add deterministic `FailureCue` tests for `ThermalDeficit`, `CoherenceBreak`, `FluxExceeded`,
   and `MissedContact`.

### Work

1. Create `game/spell/wrela.toml` and `game/spell/grammar.wrela`.
   - Implement the 6 atomic `Cat` types (`Spell`, `Energy`, `Matter`, `Form`, `Fuel`, `Cadence`)
     with max slash depth `2`.
   - Implement forward application (`>`), backward application (`<`), forward composition (`>B`),
     and implicit defaults on early release.
   - Implement `can_follow(state: u32, cat: Cat) -> bool` for `< 1 us` client wheel masking.
2. Create `game/spell/morph.wrela` and `game/spell/seed.wrela`.
   - Implement `WordId { root: u16, affixes: u8 }` with 24 starter roots and 5 affixes (`un-`,
     `-en`, `-ir`, `-al`, `-os`).
   - Implement `SeededLexicon` supporting Fluent Mode (glosses) and Seeded Mystery Mode
     (season-seeded surface forms and glyph parameters).
3. Create `game/spell/ir.wrela` and `game/spell/cost.wrela`.
   - Implement `FieldBusIR` using only Tape ISA v3 ops.
   - Implement static flux, coherence, cast-time, Lipschitz, and `FailureCue` estimators.

### Done when

`tools/w test game/spell` passes 100% of exhaustive grammar, morphology, cost, and diagnostic
tests with `0` ambiguities. `tools/w check` passes in `<= 200 ms`.

---

## 9. Phase 2: playable arena scene and live WASM-WebUI bridge

Goal: run a walkable `SCENE 22` courtyard in the browser WebGPU host where keyboard and mouse
inputs drive real WASM wheel state.

### Check first

1. Capture a baseline `SCENE 22` still with `tools/w shot 22 0` and measure idle frame time with
   `tools/w perf 22 0` (`<= 14.0 ms` on Apple M4).
2. Add a scripted input test verifying that `WASD` moves the caster inside the duel ring and a
   2-flick LMB or RMB sequence commits a valid `game/spell/` token list.

### Work

1. Create `game/arena_proto/{wrela.toml,mod.wrela,state.wrela,input.wrela}`.
   - Assemble the static basalt courtyard, pillars, braziers, flames, ocean swells, sea mist,
     translucent ward halo, and two stand-in `creature_body` rigs.
   - Implement `WASD` movement clamped to the duel ring and personal ward clearance.
   - Implement Duel lock-on camera (both casters and court midpoint in frame) and Non-Combat free
     mouse-aim camera (`Tab` toggle).
   - Map `LMB` (Attack Wheel), `RMB` (fixed Answer Wheel), `1`–`8`, `Q`/`E`/`R`, `G`, `F`, `X`,
     `V`, and `M`.
2. Add a minimal `else if SCENE == 22` dispatch in `game/scenes/main.wrela`.
3. Connect `web/host.ts` and `web/ui/{wheel,overlay}.js` to live WASM state.
   - Remove the hardcoded mock parry strings in `web/ui/overlay.js`.
   - Render wheel labels, CCG legality dimming, active sentence, flux/coherence bars, and live
     telegraph banners directly from WASM simulation snapshots.

### Done when

You can walk the courtyard with `WASD` in the browser WebGPU host, switch cameras with `Tab`, and
flick live CCG-filtered Attack (`LMB`) and Answer (`RMB`) wheels with zero regression on
`SCENE 21`.

---

## 10. Phase 3: four-layer emergent spell renderer and physical reactions

Goal: render any `FieldBusIR` sentence across all four physical layers and simulate persistent
emergent material interactions inside the courtyard.

### Check first

1. Render contact sheets (`tools/w sheet 22`) and clips (`tools/w clip 22`) for four emergent
   clashes: lightning + sand (molten glass + shatter), fire + water (flash-steam + GRIN
   shockwave), `un-fire` + steam (prism ice + caustics), and sand wall -> slumped mound ->
   vitrified crater.
2. Verify `0` ray-march holes, `0` NaNs, and `<= 16.6 ms` M4 frame time during an active clash
   with 16,384 grains and `WorldEdits`.

### Work

1. Create `game/arena_proto/fields.wrela` and `game/arena_proto/terrain.wrela`.
   - Implement `ActiveSpellPool` with up to 6 concurrent `FieldBusIR` slots.
   - Evaluate pure SDF forms (`bolt`, `fan`, `wall`, `ring`, `stream`, orbiting ribbons) and
     curved conchoidal `Fragment` shatter.
   - Drive temperature-based blackbody `Medium` plumes, 16,384-grain `Swarm` bursts, and low-IOR
     GRIN shockwaves and heat shimmer.
   - Implement `ArenaTerrain` over `lib/engine/matter/edits.wrela` (`<= 32` ops, `0.5 m` max
     depth, `2.2 m` max wall height, personal-ward parting, and smooth slump decay).
2. Create `game/arena_proto/reactions.wrela` and `game/arena_proto/contact.wrela`.
   - Implement the core interaction matrix (`docs/spells-and-combat.md` §4) as pure conserving
     `Reaction` transitions with `mask_outside_ward`.
   - Maintain the `ArenaFuel` registry (hanging glass, slumped mounds, vitrified walls, steam
     clouds, scorched craters, braziers, puddles). Allow `from · that` and `from · brazier` to
     draw court energy at lower flux cost.
3. Create `game/arena_proto/glyphs.wrela` and `game/arena_proto/audio.wrela`.
   - Render 3D medium-born glyphs (plasma filaments, Chladni quartz patterns, Airy ripples) with
     consistent affix tail strokes.
   - Synthesize pure 1D time-field audio `s(t) -> f32` via `lib/std/audio.wrela` for cast
     buildup, `Hold` tension, arc crack, glass ringing, and brittle shatter.

### Done when

Arbitrary valid sentences render cleanly across all four physical layers with procedural sound.
Clashes create harvestable `ArenaFuel`. `tools/w check` passes and `SCENE 22` stays within `16.6
ms` on Apple M4 with `0` holes.

---

## 11. Phase 4: rally loop, 4-tier parry, rival AI, and replay

Goal: make 1v1 duels play as an escalating rally where timing guarantees survival and precision
sets up the next strike.

### Check first

1. Add a headless duel test (`game/arena_proto/duel_test.wrela`) running 1,000 simulated
   exchanges. Assert `>= 70%` Novice 1-flick safe-block survival on clean timing, strict energy
   conservation across `rally_depth = 1..5`, and average skilled rally depth between `2.5` and
   `5.5` exchanges.
2. Verify deterministic replay playback reproduces the exact contact frame bit-for-bit.

### Work

1. Create `game/arena_proto/rally.wrela`.
   - Implement `RallyPacket` to track energy, charge, temperature, momentum, `rally_depth`, and
     staged `1.2 s` to `2.0 s` prefix telegraphs.
   - Implement all four `RMB` answer tiers at contact: Safe Block (1 flick), Escalating Volley
     (2 flicks), Transmute/Plant (2 flicks + `0.10 s` impact hang beat + earned counter-window),
     and Bank/Absorb (2 flicks).
   - Trigger traveling Airy thin-film ripples on the duel ward at impact. Trigger a clean ward
     release wave on `X` or bout end.
2. Create `game/arena_proto/ai.wrela` with three HUD-selectable rival profiles:
   - **Calm Partner:** fires steady telegraphed serves so you can practice timing.
   - **Rhythm Sparrer:** volleys back 1 to 3 times and leaves `ArenaFuel` in play.
   - **Trickster Duelist:** uses `Hold` cadence feints, harvests leftover `ArenaFuel`, and casts
     signature grimoire pages.
3. Create `game/arena_proto/replay.wrela`. Record deterministic per-frame inputs and trigger
   slow-motion contact refinement on `V` (`paced.wrela`).

### Done when

Live keyboard-and-mouse rallies against all three AI profiles run at `60+ fps`. All four parry
tiers obey physical outcomes, `duel_test.wrela` passes, and `V` replays the last clash in slow
motion.

---

## 12. Phase 5: four premade grimoire pages

Goal: ship the four twist pages (§6) as compiled `game/spell/` pages with chordal telegraphing
and 1-blank live flick binding.

### Check first

1. Capture a `tools/w clip 22` showcase for each of the four pages.
2. Assert in unit tests that all four pages obey the static flux cap and the `1.5 s` to `2.0 s`
   manifestation window.

### Work

1. Create `game/arena_proto/pages.wrela`. Author *The Fulgurite Snare*, *The Quench Trap*, *The
   Slump Ambush*, and *The Borrowed Sun* as pure `game/spell/` token sequences compiled into
   `CompiledPage` headers.
2. Add harmonic chordal glyph unfolding in `glyphs.wrela` so invoked pages telegraph clearly over
   `1.5 s` to `2.0 s`.
3. Update `web/ui/wheel.js` and `game/arena_proto/input.wrela`.
   - When you invoke a `Template Page`, highlight its single blank slot for one live wheel flick
     (`That`, `Sand`, `Water`, `Brazier`).
   - Bind *The Quench Trap* directly to an `RMB` Answer slot.

### Done when

All four premade pages execute cleanly in Duel Mode and Non-Combat Mode. *The Fulgurite Snare*
accepts any live `ArenaFuel`, and *The Quench Trap* fires as a specialist `RMB` parry.

---

## 13. Phase 6: Non-Combat Mode and interactive grimoire workbench

Goal: let players invent, test, diagnose, and save custom spells inside the courtyard and duel
with them immediately.

### Check first

1. Run a scripted end-to-end test in Non-Combat Mode:
   - Create a new spell via `Root × Affix` assembly (`un-fire` + `stream`) and a custom `Template
     Page`.
   - Test both spells on a courtyard puddle and against a `Practice Emitter` bolt (`F`).
   - Trigger and read a real `FailureCue` diagnostic.
   - Save the spells to Pages V and VI, press `Tab` to enter Duel Mode, and cast Page V against
     the rival.

### Work

1. Create `game/arena_proto/sandbox.wrela`.
   - Implement the `Tab` switch into Non-Combat Mode. Dim the duel ward, move the rival to a
     perimeter observer stance, and unlock free mouse aim.
   - Add the on-demand `Practice Emitter` (`F`) that cycles steady Lightning, Fire, and Wind test
     bolts so you can test custom `RMB` parry pages at rest.
   - Add a conjurable training sand pillar beside existing puddles and braziers.
2. Connect `web/ui/grimoire.js` directly to live WASM `game/spell/` state:
   - **Sentence Composer:** add legal CCG continuations or a `[Blank: Matter]` / `[Blank: Fuel]`
     slot. Show live `Cat` and flux, coherence, and cast-time gauges, plus a **Test Cast in
     Arena** button.
   - **Root × Affix Forge:** combine any discovered root with up to 2 affixes (`un-`, `-en`,
     `-ir`, `-al`, `-os`). Cast immediately into the courtyard and display physical `FailureCue`
     messages.
   - **Page Save and Build Bind:** save custom spells to Pages V–VIII and bind them to `Q`/`E`/`R`
     or `RMB` slots. Support preset JSON export/import, **Fluent / Seeded Mystery Mode (`M`)**,
     and a **Spar With This Build (`Tab`)** button.

### Done when

You can enter Non-Combat Mode, invent an offensive spell and a custom parry page, and read real
physical failure diagnostics. You can save both pages, press `Tab`, and defeat the Trickster
Duelist with your own creations. All `tools/w check` and Apple M4 `16.6 ms` gates pass.

---

## 14. Excluded items

- **Gamepad and controller tuning.** Deferred until keyboard-and-mouse feel is validated. The
  8-way fixed-slot wheel architecture remains controller-ready.
- **Bespoke character models and full animation rigs.** Stand-in `creature_body` rigs with basic
  cast/parry/recovery stance cues suffice for this prototype.
- **Online multiplayer server, networking, and accounts.** The prototype runs locally with the
  same `SeededLexicon` boundary so server extraction later requires no grammar redesign.
- **In-WASM `toolchain/tape-jit` compiler (`compiler-frontier.md` Phase 6).** Owned by the
  frontier compiler branch. This prototype executes `FieldBusIR` through `SpellProgram` on the
  existing `O(1)` engine path and swaps cleanly to Phase 6 Tape JIT once it lands.

---

## 15. Risks

| Risk | Mitigation |
| --- | --- |
| Merge conflicts with active `t3/cutting-edge-compiler-ideas` commits | Work in a dedicated `arena-prototype` worktree and keep edits strictly inside `game/spell/`, `game/arena_proto/`, `web/ui/`, and a 5-line `SCENE 22` hook. |
| Six simultaneous `SpellProgram` fields plus 16,384 grains exceed `16.6 ms` on M4 | Measure `tools/w perf 22` in Phase 3; enforce static `@budget(work: ...)` caps, tight `Bound` culling, and smooth eviction on `ActiveSpellPool` and `WorldEdits`. |
| Keyboard-and-mouse flick wheel feels awkward compared to a thumbstick | Support both hold-and-flick mouse gestures and direct `1`–`8` key selection on the same fixed 8-slot layout, and tune deadzone/snap radius in Phase 2. |
| Custom spells composed in Non-Combat Mode produce dull or broken visuals | Constrain all spells to the 4-layer physical renderer (Matter, Medium, GRIN, Light/Audio) and return honest `FailureCue` diagnostics whenever energy or coherence falls short. |
| Premade grimoire pages feel unfair or unreadable in duels | Enforce the exact same flux cap as live casts, require a `1.5 s` to `2.0 s` chordal glyph + physical buildup, and validate parryability with automated rival tests in Phase 5. |
