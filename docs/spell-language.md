# Spell language and grammar architecture

Status: technical design specification (2026-12-04). Nothing here is built yet. This document
specifies the concrete grammar, morphology, duel rally semantics, pre-compiled grimoire model,
zero-knowledge seasonal seeding protocol, and Tape v3 lowering pipeline behind
`docs/lore.md` and `docs/spells-and-combat.md`.

---

## 1. Purpose and core invariants

The spell language must serve two jobs at once without splitting into two different systems:

1. **Fast, readable 1v1 duels ("rally" cadence).** Two skilled casters trade parries and returns
   like a tennis rally—feeling out rhythm, escalating live energy, and planting physical matter on
   the court—until one breaks the pattern with a cadence feint, a court bank-shot, or a prepared
   signature spell.
2. **Deep discovery and field engineering at rest.** Outside 1v1 pressure, casters decipher roots
   and inflections organically, compose intricate multi-stage spells in their grimoire, quiet wild
   magic, work ruins, and answer the three-month cataclysm.

Seven invariants hold across the entire design:

1. **Timing is the floor; setup is the ceiling.** A novice who does not know a veteran's rare words
   can always survive a spell on timing and physical readability alone (a 1-flick safe block).
   Mastery turns a parry into momentum, transmuted arena matter, and Beat 1 of the next strike.
2. **One grammar, two tempos.** Live 1–3 flick speech in a duel, 4–20+ word grimoire pages, and
   world-scale cataclysm answers all parse under the exact same constrained grammar and lower into
   the exact same 4-channel physical field IR.
3. **Muscle memory never moves.** Wheel slots stay fixed. Holding the Answer control (Left Trigger)
   snaps the wheel to defensive answers without highlighting or spoiling what the opponent is
   casting.
4. **Zero-knowledge seasonal seeding.** The open client runs 0 ms local wheel filtering and renders
   full physical Tape v3 fields without ever holding the secret season seed, word-to-meaning table,
   or seasonal material constants (`docs/lore.md` §3; `docs/plans/compiler-frontier.md` Phase 6).
5. **Non-Turing-complete and statically bounded.** Every legal sentence normalizes in finite steps
   with zero general recursion, yielding static flux, coherence, cast-time, Lipschitz, and
   `MASK_OUTSIDE_WARD` certificates before execution.
6. **Three-layer isolation (`AGENTS.md`).** The grammar, lexicon, morphology, rally state, and
   word-to-IR lowering live strictly in `game/`. The engine (`lib/`) executes only physical fields,
   contact intersections, and Tape v3 / Reaction Tapes. The toolchain (`toolchain/tape-jit/`) knows
   only general SSA, E-Graph, interval/Lipschitz, and Tape v3 compilation.
7. **Physical failure diagnostics.** Because the wheel prevents syntactic errors during live casts,
   failures at rest or in duels surface as physical causes derived from bounds and reaction
   thresholds (*"sand peaked at 1,420 K, below fusion threshold"*), never generic syntax errors.

---

## 2. Grammar formalism: Constrained CCG + Morphology

The language combines three mutually reinforcing mechanisms:

- **Surface syntax:** A **constrained Combinatory Categorial Grammar (CCG)** (Steedman, 2000;
  see `docs/citations.md`) with 6 atomic categories, max slash depth 2, and 3 combinator rules.
- **Word structure:** Orthogonal **Root + Affix morphology** (`WordId = (RootId, AffixMask)`),
  enabling organic deduction at rest while letting inflected favorites occupy single tongue-tree
  slots in duels.
- **Semantic target:** A pure **4-channel Physical Field Bus IR**
  `(SDF Form, Temperature T, Momentum/Pressure v/P, Charge E, Matter/Coherence)` lowered directly
  to Tape v3 via `toolchain/tape-jit/`.

### 2.1 Atomic categories and derived types

Every word or grimoire page has a static syntactic-semantic category `Cat` built from 6 atomic
types:

| Atomic `Cat` | Physical meaning | Examples |
| --- | --- | --- |
| `Spell` | Executable 4-channel field program with timing curve | complete cast, closed grimoire page |
| `Energy` | Thermal, electrical, or kinetic driver (`T`, `E`, `v/P`) | `lightning`, `fire`, `wind`, `heat-sink` |
| `Matter` | Physical substance (`d`, material ID, coherence) | `sand`, `water`, `glass`, `ice`, `stone` |
| `Form` | Bounded spatial SDF geometry and placement | `bolt`, `fan`, `wall`, `ring`, `stream` |
| `Fuel` | Reference to a live world/arena source or target locus | `that`, `mound`, `crater`, `glass-branch`, `floor`, `below` |
| `Cadence` | Temporal envelope, spin, or multiplicity transform | `hold`, `fast`, `split`, `again`, `wide`, `narrow` |

Derived function categories are strictly bounded to **slash depth <= 2** (`A / B` consumes `B` on
the right; `A \ B` consumes `B` on the left):

| Derived `Cat` | Role in the language | Examples |
| --- | --- | --- |
| `Spell / Form` | Energy or opener expecting a spatial shape | `lightning`, `fire`, `raise` |
| `Spell / Matter` | Open template or action expecting a substance | `vitrify`, parameterized grimoire page |
| `Spell / Fuel` | Action or template drawing from arena matter | `shatter`, `draw-from`, parameterized page |
| `Spell \ Spell` | **Modifier / Answer phrase:** attaches to an existing spell (live cadence tweak, duel parry, or cataclysm completion) | `hold`, `again`, `back`, `split`, `through sand`, pre-compiled parry page |
| `(Spell \ Spell) / Matter` | Relational answer/link expecting a substance | `through`, `into`, `against` |
| `(Spell \ Spell) / Fuel` | Relational answer/link redirecting into court fuel | `into`, `from`, `behind` |
| `(Spell \ Spell) / Cadence` | Return mode expecting a spin/shape modifier | `back`, `spin`, `curve` |
| `Form / Form` | Spatial modifier refining a shape | `wide`, `narrow`, `high`, `twin` |

### 2.2 Combinator rules and implicit physical defaults

Parsing uses exactly three deterministic reduction rules (no type-raising explosion, no crossed
composition):

1. **Forward application (`>`):** `A / B` + `B` ⇒ `A`
2. **Backward application (`<`):** `A` + `(A \ B)` ⇒ `B` (specifically `Spell` + `Spell \ Spell` ⇒ `Spell`)
3. **Forward composition (`>B`):** `A / B` + `B / C` ⇒ `A / C` (enables strict left-to-right
   incremental prefixes and live chaining onto 1-blank grimoire pages)

**Implicit default completion (so 1–2 flicks always fire cleanly):**
When the caster releases the trigger early on an open head (`Energy`, `Matter`, `Spell / Form`, or
`Spell / Matter`), deterministic physical defaults close the expression with zero guesswork:

- Open `Energy` (e.g. `lightning` alone) ⇒ default `Form = bolt`, `Source = caster`, `Target = lock`.
- Open `Matter` on Left Trigger (e.g. `sand` alone) ⇒ implicit `Against · sand` (Tier 1 safe block).
- Open `Matter` on Right Trigger (e.g. `sand` alone) ⇒ default `Form = veil/burst`, `Source = nearest loose mantle`.
- Open `Spell / Form` + `Cadence` (e.g. `lightning · hold`) ⇒ binds `hold` via composition and keeps default `Form = bolt` unless a third flick specifies another `Form`.

### 2.3 Incremental `O(1)` client wheel filtering

Because slash depth is `<= 2`, the parser state after any prefix `w_1 .. w_k` (for `k <= 8` in live
duels) reduces to a small stack of at most 3 `Cat` tags (each fits in 6 bits; the full parser
state fits in a `u32`).

- Each word in the caster's discovered tongue tree carries its `Cat` tag (a small opaque enum,
  **not** its secret physical meaning).
- Given current parser state `S` and an 8-slot wheel node `slots[0..8]`, legality is a constant-time
  table lookup `can_follow(S, slot.cat) -> bool` taking `< 1 us` locally on the client.
- Illegal slots dim cleanly without shifting the geometry of the 8 directions—preserving controller
  and mouse muscle memory (`docs/lore.md` §6).

### 2.4 Visual grammar on glyphs

Even before a caster translates a specific root word, the season-seeded procedural glyph generator
encodes **syntactic family and morphology** consistently in 3D field geometry:

- **Base strokes (Root):** encode the word's physical medium/family in its own material (plasma
  filaments for `Energy`, acoustic quartz patterns for `Matter`, refractive ripples for `Form`).
- **Attached inflection strokes (Affixes):** consistent structural marks (e.g., an inverted mirror
  arc for `un-`, a coiled trailing ring for `-en` / `hold`, a fractured split bar for `-al` /
  `split`).
- **Playability payoff:** A novice facing an unknown veteran spell can still spot *"they just
  appended a `hold` tail stroke and the pitch is tightening—don't release my parry early!"*

---

## 3. Morphology and organic discovery at rest

Every word is a compact pair:

```text
WordId {
    root: u16,        // opaque season-seeded root identifier
    affixes: u8,      // bitmask of up to 5 universal inflections (max 2 active per word)
}
```

### 3.1 Universal affixes

A small orthogonal set of 5 affixes applies predictably across roots, powering organic guessing at
rest (`docs/lore.md` §3) and single-flick compression on mature tongue trees:

| Affix slot | Semantic transform | Field-Bus effect | Example deduction |
| --- | --- | --- | --- |
| **`un-`** *(Invert)* | Reverses thermal, pressure, or kinetic polarity | `T -> -T`, `v -> -v`, or damping (`still`) | Know `burn` + `un-wind` (`still`) ⇒ guess `un-burn` (*heat-sink / freeze*) |
| **`-en`** *(Sustain)* | Trades burst amplitude for duration / hold | Stretches `timing.duration`, lowers peak flux, raises continuous coherence | Know `fire·bolt` + `fire-en·wall` ⇒ guess `fire-en·bolt` (*flamethrower stream*) |
| **`-ir`** *(Channel)* | Turns a `Matter` or `Fuel` into a `Spell \ Spell` conduit | Wraps incoming field via `Through(matter)` in one token | Compress 2-flick `through · sand` into 1-flick `sand-ir` on a dedicated tree leaf |
| **`-al`** *(Release)* | Converts stored/bound matter into brittle fracture or radial burst | Spikes Biot stress / outward pressure impulse along surface normals | Know `glass` + `wall-al` ⇒ guess `glass-al` (*shatter glass*) |
| **`-os`** *(Echo)* | Delays or repeats an envelope over a second beat | Adds phase-shifted second impulse `f(t) + alpha * f(t - dt)` | Know `burn·that` ⇒ guess `burn-os·that` (*burn again*) |

**Duel ergonomics rule:** In a live duel, casters never have to flick root and affix as two awkward
sub-menus. Inflected words that a caster has discovered and practiced can be bound directly onto a
leaf of their tongue tree, while free `Root × Affix` assembly happens at rest in the grimoire or
study bench.

### 3.2 Organic guessing and physical failure diagnostics

At rest, a caster may assemble any `(root, affixes)` combination from roots and affixes they have
witnessed, or any syntactically valid sentence, and test-cast it against the server:

1. **Syntactically invalid or physically vacuous combinations** fizzle cleanly with minimal flux
   spent.
2. **Valid combinations that miss a physical threshold** execute honestly and return a structured
   `FailureCue` derived directly from the server's interval / Reaction Tape evaluation:
   - `ThermalDeficit { peak_k, threshold_k, medium }` → *"the sand warmed and glowed dull orange,
     but did not fuse."*
   - `CoherenceBreak { required_coherence, available }` → *"the wall rose raggedly and slumped
     before holding shape."*
   - `FluxExceeded { required_flux, body_cap }` → *"the arc stalled mid-channel; draw from a
     stronger source or shorten the sentence."*
   - `MissedContact { early_ms | late_ms }` → *"the veil scattered just before the bolt arrived."*

Because cues come from the actual physical equations, players learn real magical constants through
experimentation (`docs/lore.md` §3).

---

## 4. Duel mechanics: the rally and parry model

A 1v1 duel is structured as a **rally** over two live state containers inside the duel ward:

1. **The live exchange (`RallyPacket`)** — the active energy, charge, momentum, and volley count
   crossing between casters.
2. **The court (`ArenaFuel` + `WorldEdits`)** — persistent matter left in the ward by earlier
   exchanges (hanging molten glass, slumped sand mounds, vitrified walls, steam clouds, scorched
   craters, wet stone).

### 4.1 Two triggers, fixed muscle memory

- **Right Trigger — Serve / Strike / Harvest:** Walks the caster's attack tongue tree
  (`[Energy/Source] → [Form] → [Cadence]`, or `[Action] → [Court Fuel]`, or `[Grimoire Page]`).
- **Left Trigger — Answer / Return:** Always opens the caster's **fixed 8-slot Answer Wheel**
  (never cluttered with attack openers, never rearranged based on the opponent's spell).

### 4.2 Two-tier answer resolution (Novice floor → Master ceiling)

In a fast 1.2–2.0 s duel, **a defender never needs to parse the opponent's exact words to survive.**
Every Left-Trigger answer compiles to a `Spell \ Spell` physical contact operator applied to the
incoming `RallyPacket` at intersection (`engine::matter::contact`):

| Tier | Input (Left Trigger) | Rally role | Physical & tactical outcome |
| --- | --- | --- | --- |
| **1. Safe Block** *(Novice floor)* | **1 flick** at contact: raw `Ward`, `Sand`, `Water`, `Wind` | Defensive lob | Survives on timing + visual/audio read alone. Messy grounding/splatter, minor knockback, resets rally to neutral. Wrong element (e.g., `Water` into lightning) still obeys physics and conducts. |
| **2. Volley / Redirect** *(Rally pace)* | **2 flicks:** `Back · Wide`, `Spin · Fast`, `Split · Bolt` | Keeps the ball live | Catches the incoming `RallyPacket` and immediately returns it, **carrying the rally's accumulated energy**. Each volley increments `rally_depth`, raising temperature/brightness and tightening timing so rallies naturally escalate rather than stalling forever. |
| **3. Transmute / Plant** *(Court shaping)* | **2 flicks:** `Through · Sand`, `Into · Wall`, `Un-burn · Steam` | Changes the court | Kills incoming velocity into a coherent physical sculpture (hanging 2,001 K glass branch, vitrified wall, prism ice lattice, flash-steam dome). Grants zero damage, **persistent fuel in play**, and an **earned counter-window** while the attacker recovers. |
| **4. Bank / Absorb** *(Tempo reset + setup)* | **2 flicks:** `Into · Floor`, `Draw · Heat` | Kills pace & banks fuel | Grounds incoming energy into a glowing crater or held charge in the defender's hand, enabling a cheaper, faster surprise strike on the next beat. |

### 4.3 Escalation and anti-stall physics

Why rallies feel tense and always reach a decisive break without artificial timers:

- **Conservation + flux compounding:** A clean volley transfers `eta * E_in + E_return` (with
  efficiency `eta <= 1.0` determined by timing accuracy and mastery) back across the ward. Energy
  and blackbody temperature climb with each return (amber → white → blue-white).
- **Coherence pressure:** Higher-energy volleys carry higher momentum and narrower clean-catch
  windows; a casual 1-flick safe block eventually suffers heavy guard knockback, pushing casters to
  either **transmute the rally into court matter**, **bank it**, or break rhythm with an
  unexpected shot (cadence `Hold`, court bank-shot `From · Glass · Below`, or a prepared Grimoire
  page).

### 4.4 Unified `Spell \ Spell` semantics (duels vs. world scale)

Because every Left-Trigger answer has CCG category `Spell \ Spell`, the **exact same grammar**
handles both tempos seamlessly:

- **Fast duels (1.2–2.0 s):** `Spell \ Spell` acts as a **physical contact operator** on the
  incoming compiled `RallyPacket` field—no syntactic parsing of the opponent's sentence required.
- **Slow world magic (Wild Magic storms, ruin locks, the 3-month Cataclysm):** The world spell's
  full sentence hangs visibly in the air and repeats over many seconds. Casters read it and speak
  `Spell \ Spell` continuations (`still`, `into · glass`, `through · sand`) that **literally
  splice onto its AST** to rewrite what the world spell does.

---

## 5. Pre-compiled grimoire pages (signature moves and field engineering)

A caster carries up to **8 grimoire pages** (`docs/lore.md` §4). Each page is a longer sentence
(4 to 20+ words) written, tested, and compiled at rest. Pre-compiled pages have two distinct roles
so they enrich duels without turning them into instant one-button macros.

### 5.1 Inside duels: signature playbook, never power creep

1. **Intricate behavior, same flux ceiling.** A 10-word grimoire page obeys the exact same body
   flux cap and conservation laws as a 2-word spoken bolt. What it buys is **unflickable physical
   choreography**: delayed orbiting twin arcs, converging sand vortices, refractive decoys, or
   multi-beat terrain traps.
2. **Fair chordal telegraphing (1.5–2.0 s).** Invoking a page never skips readability. Instead of
   speaking one word at a time, the page's glyphs unfold in the air as a **harmonic chord** while
   the physical buildup plays out across the ward.
3. **High coherence cost ⇒ earned cash-in.** Throwing a heavy page cold from neutral is slow and
   vulnerable. Landing a clean Tier 3 parry (`Through · Sand`) opens the **earned counter-window**
   and supplies court fuel—the natural "overhead smash" moment to unleash a prepared signature page.
4. **Parameterized templates (1-blank pages).** Under CCG, a page can be saved with a single open
   argument (`Spell / Matter` or `Spell / Fuel`), e.g. `"[Blank] → ring → spiral → collapse"`. In a
   duel, the caster invokes the page and adds **one live flick** (`Sand`, `Steam`, `From · Glass`)
   to feed current court fuel straight into their custom geometry.
5. **Specialist pre-compiled parries.** A page of type `Spell \ Spell` can be bound to a Left
   Trigger slot as a custom multi-step counter (e.g., *"catch incoming heat → split → ground half
   into a floor crater behind me, vent half as a steam screen"*).
6. **Public exposure tradeoff.** Unleashing a signature page in an arena shows its unfolding
   structure to the opponent and every spectator behind the ward (`docs/lore.md` §8), rewarding
   duelists who hold secret pages for decisive rounds.

### 5.2 Outside duels: field engineering, rituals, and the MMO economy

Where there is no 1.5 s reaction clock, long grimoire pages are the primary gameplay medium:

- **Wild magic & ruins:** Measuring a storm's resonance or a vault's thermal lock with instruments,
  composing a 12–20 word counter-sentence at rest, diagnosing physical partial failures, and
  executing the tuned page.
- **Rituals & the Cataclysm with a Second:** Casting massive multi-second engineered pages (giant
  heat-sinks, glass lattices, counter-charges) while a Second holds a ward or feeds energy
  (`docs/lore.md` §10).
- **Crafted trade goods & next-season relics:** Because the game has no stat gear and no free-form
  chat, clever, compact, safety-certified grimoire pages are the traded currency of Scholars and
  Duelists—and standout player-invented pages seed next season's lost ruins (`docs/lore.md` §9).

### 5.3 Tape VM realization (`CALL_SUBTAPE`)

When a caster writes and saves a grimoire page at rest, the server compiles, E-Graph-optimizes,
and certifies it **once** into a content-addressed **Tape v3 Subtape** (`compiler-frontier.md`
Phase 1 & Phase 6), stamping its exact static cost (`flux`, `coherence`, `cast_time`, `lipschitz`)
onto the page header.

Invoking a page in a duel—even with a live 1-word argument filling a blank—does not recompile the
page's AST; `toolchain/tape-jit` emits a tiny wrapper (`CALL_SUBTAPE(page_hash, live_arg)`) in
`< 20 us`.

---

## 6. Compilation pipeline: sentence to certified Tape v3

```text
  Controller / Keyboard Input (Right or Left Trigger + 8-way wheel)
         │
         ▼
  [1. Client Local Automaton — 0 ms, zero secret seed]
     • Opaque WordIds + discovered Cat tags -> O(1) wheel legality mask
     • Emits staged prefix events (Word 1, Word 2, Word 3, Release)
         │
         ▼ (compact 4–16 B token sequence over WebTransport/WebSocket)
  [2. Authoritative Server — game/spell_lang/]
     • CCG Parse + Typecheck (max slash depth 2, deterministic, 0 backtracking)
     • Apply implicit defaults on early release
     • Simply-typed beta-reduction (guaranteed finite normalization)
     • Lower to 4-Channel Field Bus IR:
         FieldBusIR { sdf, temp, velocity_pressure, charge, matter, coherence, timing }
     • Bind secret SeasonSeed vocabulary + material constants as compile-time literals
     • Resolve RallyPacket / Contact / Reaction Tape coupling if Left Trigger
         │
         ▼
  [3. toolchain/tape-jit/ — <= 200 us, fuel-bounded]
     • Lower FieldBusIR -> Structured SSA IR
     • Constant-fold & partial-evaluate (erases all secret seed tables)
     • Bounded E-Graph optimization (MAX_ENODES = 512, MAX_ITERS = 3)
     • Emit Tape v3 bytecode (reusing CALL_SUBTAPE for grimoire pages & shared noise)
     • Static Certifier:
         - Flux / Coherence / Cast-time cost model
         - Interval Bound + Clarke-Lipschitz cap (0 ray-march holes)
         - Reaction conservation check (TRANSFER / CONVERT_PHASE only)
         - VM capability guard: MASK_OUTSIDE_WARD
         │
         ▼ (300 B – 1,200 B zero-knowledge SHA-256 Tape blob; 1 MTU packet)
  [4. Client Verification & Execution — <= 10 us, 0 new WebGPU pipelines]
     • Verify work budget, Lipschitz header, pair_id, and MASK_OUTSIDE_WARD
     • Upload into GPU tapes ring buffer; execute across 7-Algebra Tape VM
     • Render 4 coupled layers: Matter (SDF), Medium, GRIN distortion, Light/Caustics
```

### 6.1 Core IR data structures (`game/` boundary)

```text
struct Token {
    word: WordId,           // (root: u16, affixes: u8) — or PAGE_SENTINEL + page_slot
    trigger: TriggerKind,   // Strike | Answer
    timestamp_ms: u16,      // exact flick cadence for timing / feint resolution
}

struct FieldBusIR {
    bound: Box3,            // analytic conservative spatial envelope
    form_sdf: ExprId,       // signed distance field (m)
    temp_k: ExprId,         // thermal field T(p, t) (K)
    momentum: ExprId,       // velocity/pressure field (v(p, t), P(p, t))
    charge: ExprId,         // ionization / electrical potential E(p, t)
    matter: MatterRef,      // material ID + coherence binding field [0, 1]
    timing: Envelope,       // anticipation, compression/hold, release, decay curves
    contact_op: ContactOp,  // None | Block | Volley | Transmute | Bank
}

struct CompiledPage {
    page_hash: [u8; 32],    // SHA-256 content address of certified Subtape
    cat: Cat,               // Spell | Spell/Matter | Spell/Fuel | Spell\Spell
    cost: StaticCost,       // flux_w, coherence_j, manifest_ms, max_ops, lipschitz
    subtape_bytes: Vec<u8>, // <= 1,200 B Tape v3 blob (seed-free)
}
```

### 6.2 Staged prefix evaluation (telegraphing Word 1 before Word 3 is spoken)

To deliver the 1.2–2.0 s visual and audio telegraph (`docs/spells-and-combat.md` §7), the compiler
supports **prefix projection** `project_prefix(tokens[0..k]) -> TelegraphSpec`:

- **After Word 1 (e.g., `lightning` or `sand`):** Projects an immediate awakening effect (corona
  arcs along stave, rising quartz grains, thermal shimmer thread from court fuel) plus the glyph's
  base field structure.
- **After Word 2 (e.g., `bolt` or `wall`):** Snaps the refractive boundary and charge/matter
  distribution into the chosen `Form` SDF.
- **After Word 3+ (e.g., `hold` or `split`):** Updates timing/compression uniforms on the already-
  live buildup Tape (raising blackbody color temperature, bifurcating lobes, tightening GRIN shell)
  with zero pipeline churn.

---

## 7. Zero-knowledge seasonal seeding and client/server split

Per `docs/lore.md` §3 and `docs/plans/compiler-frontier.md` Phase 6:

| Data | Where it lives | Visible to client? |
| --- | --- | --- |
| Season seed `S` and `RootId/Affix -> SemanticOp` table | Server only (hash published at season start; seed published at season end) | Never during the season |
| Seasonal material constants (melt thresholds, resonance frequencies, conductivity, coherence decay) | Server only (until discovered by measurement) | Only as constant-folded numbers inside compiled Tapes |
| Discovered `WordId -> Cat` syntactic class tag | Server sends when caster witnesses or studies a word | Yes — enables 0 ms local wheel filtering without revealing meaning |
| Procedural glyph geometry parameters (`GlyphSpec`) | Derived from `(SeasonSeed, WordId)` on server; streamed per witnessed word | Yes — purely visual 3D field parameters |
| Compiled spell Tapes, Reaction Tapes, and `CompiledPage` Subtapes | Compiled on server, SHA-256 cached on client | Yes — constant-folded, seed-free bytecode (`<= 1,200 B`) |

**Offline mode (`docs/lore.md` §12):** Runs the exact same server compiler locally in WASM with a
fresh random local seed per offline world, so offline practice exercises identical fluency, timing,
and rally physics without exposing the live season's seed.

**What resets every 3 months:**
- All root surface forms, glyph geometry, and material physical constants re-seed from the new
  season seed.
- **Preserved across seasons:** Core 8-way wheel ergonomics, the timing-floor / setup-ceiling parry
  cadence, and base CCG role flow (so veteran muscle memory and reading skill carry over cleanly).
- **Optional seasonal grammar shift (open test item for Prototype 1):** Whether a season may also
  flip 1–2 bounded syntactic parameters (e.g., pre- vs. post-nominal form modifiers) will be tested
  empirically against the `< 10 min` discovery-curve target before enabling.

---

## 8. Starter vocabulary and worked examples (Prototype 1 spec)

Prototype 1 (`docs/lore.md` §16) validates decipherment, organic guessing, and rally play using a
tight starter lexicon of **24 roots + 5 affixes**:

| Family | Starter roots (semantic gloss — hidden behind season seed) | Primary `Cat` |
| --- | --- | --- |
| **Energy (4)** | `lightning`, `fire`, `wind`, `force` | `Spell / Form` (or `Energy`) |
| **Matter (5)** | `sand`, `water`, `glass`, `ice`, `stone` | `Matter` |
| **Form (5)** | `bolt`, `fan`, `wall`, `ring`, `stream` | `Form` |
| **Relation / Return (5)** | `through`, `into`, `against`, `back`, `from` | `(Spell \ Spell) / Matter\|Fuel\|Cadence` |
| **Cadence / Spin (3)** | `hold`, `wide`, `split` | `Spell \ Spell` / `Cadence` |
| **Court Reference (2)** | `that` *(nearest/focused arena fuel)*, `below` *(ground beneath target)* | `Fuel` |

*(Plus the 5 affixes `un-`, `-en`, `-ir`, `-al`, `-os`, which generate concepts like `heat-sink =
un-fire`, `still = un-wind`, `shatter = -al`, `again = -os`, and 1-flick `sand-ir = through-sand`
without inflating root count.)*

### Worked trace: a 5-shot duel rally

1. **Serve (Caster A — Right Trigger, 2 flicks):** `lightning · bolt`
   - *Type:* `(Spell / Form) + Form => Spell`.
   - *Field Bus:* High `E`, 30,000 K plasma channel, `bolt` SDF, `1.3 s` cast.
2. **Return 1 (Caster B — Left Trigger, 2 flicks):** `back · wide`
   - *Type:* `((Spell \ Spell) / Cadence) + Cadence => Spell \ Spell` (`ContactOp::Volley`).
   - *Result:* Catches incoming `RallyPacket` (`rally_depth = 1`), fans charge wide back at A,
     raises energy temperature and pace.
3. **Return 2 (Caster A — Left Trigger, 2 flicks):** `through · sand`
   - *Type:* `((Spell \ Spell) / Matter) + Matter => Spell \ Spell` (`ContactOp::Transmute`).
   - *Result:* Reaction Tape (`lightning + sand -> SILICA_GLASS`) fuses the widened arc into a
     hanging 2,001 K glowing glass crown mid-court; A gains a `1.4 s` earned counter-window.
4. **Setup & Read (Caster B):** Anticipating `glass-al` (*shatter glass*), B prepares `sand · wall`.
5. **Unexpected Break (Caster A — Right Trigger, Parameterized Grimoire Page + 1 live flick):**
   Invokes signature page `[Blank: Fuel] → draw · hold · ring · below` + live flick **`that`**
   *(the hanging glowing glass crown)*.
   - *Type:* `(Spell / Fuel) + Fuel => Spell` (`CALL_SUBTAPE(page_hash, Fuel::GlassCrown)`).
   - *Result:* Yanks the stored 2,001 K thermal energy directly out of the hanging glass into a
     delayed rising heat ring beneath B's feet, breaking B's rhythm and punishing the early wall.

---

## 9. Measurable checks and Prototype 1 gates

Every design claim must be backed by a number (`AGENTS.md`; `docs/lore.md` §15):

1. **Zero-ambiguity & wheel-completeness proof:** Exhaustively enumerate all reachable wheel paths
   up to depth 4 over the starter lexicon; assert `0` ambiguous parses, `0` un-completable dead-end
   prefixes, and `<= 1 us` worst-case client wheel filter latency.
2. **Discovery & decipherment curve (Prototype 1 text/2D test):** Run human testers and blind agent
   players against a fresh seeded lexicon + 30 found grimoire pages. Targets:
   - First root deciphered: `<= 10 min` median.
   - First organic affix deduction (`un-` or `-en`) without a drop: `<= 25 min` median.
   - Zero sessions stalled on syntactic confusion (all failures produce actionable physical cues).
3. **Rally balance & skill-ladder check:** Simulate 10,000 automated duels across Novice (1-flick
   timing blocks), Intermediate (2-flick transmutations), and Master (volleys + court fuel harvest
   + 1-blank grimoire pages):
   - Novice survives `>= 70%` of neutral serves on clean timing alone.
   - Average skilled rally depth lands between `2.5` and `5.5` exchanges (neither instant 1-shot
     nor infinite stall).
   - No single sentence or grimoire page exceeds `55%` win rate across the population.
4. **Compiler & zero-knowledge gates (`compiler-frontier.md` Phase 6):**
   - 1,000 random spells, parries, and parameterized grimoire pages compile in WASM at p99
     `<= 200 us`.
   - Compressed Tape v3 payload `<= 1,200 B` per cast; `CALL_SUBTAPE` grimoire invocation wrapper
     `<= 64 B`.
   - Information-leakage check confirms `0` secret seed bytes or un-folded lookup tables appear in
     any streamed Tape or client-visible `Cat` metadata.
   - `100%` pass rate on Lipschitz bounds, `TRANSFER`/`CONVERT_PHASE` conservation, and
     `MASK_OUTSIDE_WARD` isolation.
