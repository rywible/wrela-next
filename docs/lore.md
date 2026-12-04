# Game design and lore

Status: ideas from talks with the owner on 2026-11-30. Nothing here is built. Lore changes to fit
the game. When the game shows that an idea here is wrong, correct this file in the same change.

This file is mostly a game design document, paired with the world and story that the design serves.
They are kept together because each explains the other.

## 1. The idea

All casters share one world and one server. A season is three months. At the end of the season a
cataclysm comes. To stop it, the casters must learn magic that no one has written down.

Magic is a language. To cast a spell is to speak a sentence in the language of all things. Each
season the words are lost, and the casters find them, learn them and put them together into spells
that no one has spoken before.

The heart of the game is the duel between two casters. The deepest skill in a duel is the parry:
to read a spell as it is spoken and answer it at contact with words that change what it means.
Lightning comes. The other caster answers "through sand". The lightning melts the sand into a
branch of glass that hangs in the air, glows, and then breaks.

## 2. The world

### The language of all things

Each thing in the world has a true name in one language: each matter, each force, each creature.
A sentence in that language does what it says. "Burn, that, again" burns that thing again.

The language has an order: how words join, which word can follow which, how a word that changes a
verb changes it.

### The forgetting

Each cataclysm scrambles the tongue of the world. After it, the old words mean nothing. A caster
who lived through a season keeps their skill with speaking, reading and parrying, and must find
each word again.

### True names

A thing that a caster studies for long enough tells its name. A stone you have studied is a stone
you can speak to. Each caster also has a true name, given when they enter the world. It is the
only name a caster has.

A living caster's true name also holds an involuntary ward around their body. Magic cannot act
inside another caster; it acts only on the matter and fields outside that ward.

### Grimoires

Casters of earlier seasons wrote their spells in grimoires. Many are lost in ruins. Some are
damaged: a word is missing, a page is torn, a spell half works. Their owners wrote notes in the
margins, and some notes tell what they knew of the cataclysm.

### The cataclysm

The cataclysm is a sentence. Something speaks it over the three months of a season, one stage
every two to three weeks. When the sentence is complete, it does what it says. At the start of the
season no one can read it. Each stage shows more of what it is.

To stop it, the world must answer it: many casters together speak a sentence that completes it
into something else. It is the parry at the size of the world.

### Dark sorcerers

Dark sorcerers already speak part of the cataclysm's sentence. They serve it, or worship it, or
it changed them. They know its words before anyone else does. As the season goes on they become
more fluent in it, because the cataclysm is nearer to its last word.

### Wild magic

All magic in the world is speech. A sandstorm is a sentence that is spoken again and again. A
wildfire is a sentence. A creature's nature is a sentence: a lightning beast is "burn, air,
again". To fight it, you read what it is and answer it.

### Echoes

Where a caster found a word, or fell, an echo stays for a time. To touch it is to see a ghost of
their last sentence.

### Silence

In a world where words are magic, casters do not spend them on small talk. Strangers do not
speak. They bow.

## 3. Magic

### Sealed words and open engine

The code of the game is open. The words of a season are not in the code. Each season, the meaning
of each word, the shape of its glyph and the constants that join magic to matter come from a seed
(whether parts of the grammar also shift each season is an open question in section 13).

- At the start of the season, publish a hash of the seed. At the end, publish the seed. Anyone
  can then verify that the season's vocabulary and material constants did not change during the
  season.
- The seed is only on the server. The server sends the client the result of a spell (the fields
  it changes), not its rules.
- The vocabulary seed is immutable for the season, while broken physics or grammar exploits in the
  engine and game code can still be patched.
- Each matter has magical constants with a form that the code shows (for example, "glass has a
  resonance") and a value that only the seed has. A caster gets the value by measuring it in the
  world. After that, a caster can simulate it with the open engine. Offline simulation is a
  reward for real experiments, not a way around them.

### How a caster learns words

- **From a witnessed spell.** A grimoire page shows the words of a spell. The caster casts it and
  sees what it does. Five fire spells with one shared word: that word is probably fire.
- **From true names.** Study a thing with an instrument and it tells its name.
- **From organic guessing at rest.** Words have consistent roots and endings. At rest (in the
  grimoire or at study), a caster can freely assemble roots and endings to test guesses—a caster
  who knows "burn" can try "burning" or "unburn" without needing a prior unlock. In a fight, a
  caster speaks only from their wheel and grimoire pages.
- **From failure.** A sentence that does not work fails in a way that tells what was wrong: "the
  sand warmed but did not fuse; something was missing at the moment of contact". A failed spell
  still looks physically correct.
- **From watching.** A word that a caster speaks shows in light. Other casters see it.

### Fluency beats a wiki

A shared language will be documented outside the game within days of each stage opening. The
design accepts that and builds around what a wiki cannot hand a player:

- **Fluency is muscle memory and timing.** Reading a dictionary entry for "sand" does not put it
  in your tongue tree, unseal your spells, or let you read and answer a live opponent under
  pressure.
- **Staggered unknowns.** Each cataclysm stage every two to three weeks introduces new regions,
  matter and word families, so discovery repeats throughout the three-month season.

### What a spell is

A spell is a sentence. The game compiles it into a field program: words become fields and the
combinators that join them. The server runs it in the physics of the world. The engine sees only
fields (AGENTS.md, three layers). The language belongs to the game, in `game/` (technical grammar,
morphology, rally mechanics, and Tape v3 lowering are specified in `docs/spell-language.md`).

A sentence has these parts:

- **Source:** where the energy comes from. The caster's body, a storm, the heat in rock, the
  spell of another caster.
- **Form:** the shape of the field.
- **Medium:** what it acts on: air, sand, water, metal, flesh, glass.
- **Timing:** when it acts, and in answer to what.

The toolchain's cost model gives the price of a sentence before it runs. A long sentence costs
more energy and more time to speak.

### Physical laws, not stat tables

Strict conservation of energy alone does not balance a fight (in real physics, a tiny pulse to a
heart or an eye costs far less energy than melting sand into glass). Instead, balance comes from
three physical laws of magic and a small set of world-level constants, not per-spell tables of
statistics:

- **The caster's ward.** A living caster's involuntary ward blocks magic from acting inside their
  body. Hurting a caster requires macroscopic force, heat or impact that overwhelms the ward.
  That rules out cheap micro-physics tricks and keeps spells large and physical.
- **Flux and coherence.** A caster can only push so much power per second (flux), and confining a
  field into a tiny, razor-sharp or hyper-fast shape fights natural dispersion (coherence cost).
  Big or sharply focused effects require either more words and time to speak—giving the opponent
  more time to read and parry—or external leverage from a storm, magma or another caster's spell.
- **Defender's leverage.** Creating lightning from scratch is slow and costly. Throwing sand into
  incoming lightning is fast and cheap because the attacker's spell supplies the energy to fuse
  the glass. Parrying is strong by physics, not by arbitrary multipliers.

### Elegance is power

The craft is to say a thing in fewer words. A master's firebolt has three words where a novice
needs seven. A short spell is what casters show to others.

### Emergence

The space of sentences is too large to search. To know the equations does not give each result.
Some magic also depends on the state of the world, which exists only on the server: a valley
where many fire spells were cast becomes attuned to heat. No one can simulate that offline.

## 4. The three layers of play

| Layer     | What a caster does                                  |
| --------- | --------------------------------------------------- |
| Discovery | Finds words: grimoires, inscriptions, true names    |
| Skill     | Speaks: reads a spell, answers it, times the parry  |
| Emergence | Writes sentences that no one has spoken before      |

The layers feed each other. Found spells teach the language. A caster who has opened ten fire
spells knows the fire words well enough to write an eleventh. Discovery is the tutorial for
emergence.

### A found spell starts sealed

A caster can cast a found spell but cannot see inside it. Each cast shows more of how it is made.
Its words show one at a time. When a word shows, the caster can change it.

- The firebolt, sealed: a ball of fire, thrown.
- The word for duration shows. Stretch it, and the bolt becomes a stream: a flamethrower.
- The word for form shows. Make it a fan, a wall or a ring.
- The word for source shows. Feed it from a campfire or a burning enemy.

The flamethrower is not stronger than the firebolt. It spends the same energy in a different
way. A stream gives burst for duration. A fan gives range for width.

### The grimoire

A caster carries one grimoire with a limited number of pages (eight, as a first value). A caster
can know forty spells and carry eight. To choose them is a build. Complex sentences are engineered
at rest, pre-compiled onto a page, and used in two ways:

- **Signature playbook in duels.** A page does not deal more raw damage than a short spoken cast;
  it spends the same flux ceiling on intricate choreography, traps, or specialist counter-parries
  that cannot be flicked live. A page can also leave one open blank slot (such as a matter or
  arena-fuel input) filled live with a single flick, and still telegraphs fairly as a harmonic
  chord over 1.5 to 2.0 seconds—best unleashed after earning momentum on a clean parry.
- **Field engineering outside duels.** Long multi-stage pages are the main tool for quieting wild
  magic, solving ruin locks, casting rituals behind a second's ward, and answering the cataclysm.

## 5. Power is horizontal

A veteran has more choices than a new caster, not more power.

Two kinds of growth:

- **The body.** Energy capacity, how much power a caster can push at once, precision, how well a
  caster reads a spell. These numbers are public and they rise each time a caster plays. Each has
  a ceiling that each caster can reach.
- **Knowledge.** What a caster can do with that body. It has no ceiling.

What rises, so that a caster feels that they grow:

- **Efficiency.** A novice's firebolt spends half its energy on light and stray heat. A master's
  spends almost all of it on the target. The ceiling is 100%.
- **Colour.** A more efficient fire is hotter. A master's firebolt is white or blue-white where a
  novice's is orange. The colour is blackbody colour, so it is true.
- **Timing and control.** A tighter window, a cleaner shape, a faster cast.
- **The tongue tree** (section 6). Fluency opens more of it.
- **The grimoire.** Its pages, their variants and their forks.

The gap in power between a new caster and a veteran must be small. Skill and knowledge decide a
duel. Level does not.

## 6. To speak in a fight

### Three tempos

- **Written.** A complex sentence engineered at rest, kept on a grimoire page and invoked on a
  button.
- **Spoken.** One to three words said in the fight from the wheel—either a quick live cast or
  live modifiers added to a written page ("wider", "delayed", "from below").
- **The parry.** One or two words primed while reading an incoming spell and released at the
  moment of contact to splice into what is coming.

### Two inputs, one duel

The game supports a controller and a keyboard with a mouse. The input must not decide a duel.
The skills of a duel are to read, to choose words and to time them. These do not depend on the
device. Design and tune on a controller first: it is the harder case, and the owner plays with
one.

- **Lock on in a duel.** A duel is one caster against one, so when it starts each caster locks
  on to the other. A spell goes to the target or to a place that the sentence names relative to
  it ("on the ground before them", "above"), not to a cursor. Precision comes from words, not from
  aim.
- **The same wheel.** Eight directions for each flick, on each input. There is no freehand glyph
  tracing.
- **The same timing.** Set the casting cadence and parry window from what a stick does with
  comfort. A mouse that is a few milliseconds faster does not decide it.
- **The same limits.** Each input has the same number of grimoire slots and wheel sets: the
  number that fits with comfort on a controller.
- **Measure it.** Record the arena's win rates by input (section 15). If one input wins more,
  find the part of the duel that causes it and change that part. Do not add a handicap.

### Two triggers, one wheel

- **Cast control** (right trigger, or a key/mouse button) walks the caster's attack tongue tree.
- **Answer control** (left trigger, or a key/mouse button) snaps straight to the caster's fixed
  eight-slot defensive answer wheel—priming a block, volley, transmutation, bank, or specialist
  counter page without moving slots or revealing what the opponent is casting.
- While either control is held, the right stick or mouse becomes a wheel of eight words. Flick to
  add a word; flick again for the next word; release to cast or parry.
- The left stick or movement keys still move the caster. While a speak control is held, the
  camera holds its aim.
- The wheel changes with each word, showing only words that can follow in the grammar. The
  grammar never guesses; it only prevents a sentence that cannot parse.
- A word stays in its slot. Muscle memory needs slots that do not move. As a default, each
  medium ("sand", "water", "wind", "glass") keeps the same direction in both casting and parrying.

### The tongue tree

The wheel is a tree. Each path from its root is a sentence that a caster can say in one motion.
The tree of a caster is their class. There is no list of classes.

- A caster has eight first words. For each, they choose the words that can follow, and so on.
- Branches inherit. Each verb shares one set of next words unless the caster changes one branch.
- The tree grows from use. Words that a caster often says after "burn" settle into its branch.
- Fluency opens the tree: wider branches, deeper paths. This is how a caster grows into their
  style.
- Each word costs flux and time. A deeper path is slower and more readable, unless earned after a
  clean parry or used as a feint.
- A path can end in a grimoire page: "delayed, [the written lightning page]".
- Casters can share the layout of their tree as a preset. A school is a family of similar trees.
  Casters name the shapes.

An opponent who has seen a caster fight knows the paths that can follow the first flick. Casters
shape their trees to hide what they mean: two branches that start the same and end differently.

### Glyphs

Each word has a glyph generated by the season's seed. Glyphs appear in light when a spell is
spoken and are carved on ruins and grimoire pages. Glyphs are read, not traced as an input.

### How long spells survive flick-parry combat

Fast one- and two-flick exchanges should not crowd out deeper spells. Long, intricate sentences
have four clear places in the game:

- **Grimoire pages.** Intricate sentences are engineered at rest, stored on a page, and invoked
  quickly in a fight with one or two spoken modifiers.
- **Cadence mix-ups.** Speaking a third or fourth word ("hold", "split", "from above") punishes
  an opponent who releases their parry early on the second word.
- **Earned counter-windows.** Landing a clean, well-timed parry opens a longer counter-window
  (from the attacker's recovery and captured momentum) to speak a deeper follow-up spell, and
  multi-beat setups can build on matter already in the air.
- **Out-of-duel and cataclysm scale.** Long live sentences shine when quieting wild magic,
  working ruins, or casting behind a second's ward during the cataclysm.

## 7. The parry

### Reading while the sentence is spoken

A spell is not an instant flash. It takes roughly 1.2 to 2.0 seconds to speak and manifest, word
by word. Word one ("lightning") ionizes the air; word two ("bolt") gathers the charge; word three
("at you") releases it. The duel happens during that buildup: the defender reads the incoming
sentence word by word while holding the answer trigger and flicking one or two words to prime
their counter, then releases at contact.

Every spoken word telegraphs through three channels at once:

1. **Its glyph in light** (translated for words the defender knows).
2. **Its physical buildup in the world** (crackling arcs, heat shimmer, rising dust).
3. **Its sound and cadence.**

A novice who does not yet know a veteran's rare words can still read the physical buildup and
land a basic counter. Fluency in the language sharpens the read—revealing delays, splits and
feints—without locking new casters out of parrying.

### The rally and the physical spectrum of outcomes

A duel between two skilled casters plays like a rally: both casters trade returns, feel out each
other's timing, build live momentum, and leave physical fuel across the arena until one breaks the
rhythm with a cadence feint, a court bank-shot, or a prepared signature page.

Parrying is not a binary pass or fail, and a novice never needs to parse a veteran's rare words to
survive. **Timing is the floor; turning the parry into your next strike is the ceiling.** Outcome
emerges physically from timing and what the chosen answer does with the incoming energy:

- **Safe block, exact timing** (one flick, such as raw "ward" or "sand"): survives on timing and
  eyeballs alone. Grounds or deflects the hit in a messy burst with minor knockback and resets to
  neutral.
- **Volley / redirect, exact timing** (two flicks, such as "back" → "wide" or "spin" → "fast"):
  keeps the rally live, sending the captured energy back across the arena faster and hotter. Each
  return escalates intensity until someone changes the court or breaks rhythm.
- **Transmute / plant, exact timing** (two flicks, such as "through" → "sand"): captures the full
  bolt cleanly into a hanging branch of glowing glass. Zero damage, physical fuel left in play,
  and a **longer counter-window** to launch a follow-up strike or prepared grimoire page.
- **Bank / absorb, exact timing** (two flicks, such as "into" → "floor" or "draw" → "heat"):
  kills pace and stores the opponent's energy in the arena or in hand for a fast, cheap surprise
  shot on a later beat.
- **Mistimed counter:** too early and the sand scatters before impact; too late and the front of
  the bolt hits the ward before the tail fuses.
- **Wrong counter** (such as "water" into "lightning"): physically conducts and makes the hit
  worse.

In a fast 1.2 to 2.0 second duel, an answer operates directly on the incoming physical field; on
slow world-scale magic (wild storms, ruins, and the cataclysm), the exact same modifier grammar
literally completes the sentence hanging in the air. Each spell is a physical thing with a cadence,
so each spell has a counter. A strong spell creates a new physical answer to discover, not a fixed
best play.

## 8. The three parts of the game

### Magic wards around duels

Every duel—in an arena or in the open world—is enclosed by a translucent magic ward. Spectators
can watch from outside, and several duels can happen side by side in the same ruin, but stray
magic cannot cross a ward. This prevents outside interference and keeps duel simulations and
replays exact.

### The arena

Casters duel in arenas in the world. Crowds stand behind wards.

- **The words show.** Each word a caster speaks shows as a glyph of light, part of the spell.
  For a spectator, each word they know is translated. Words they do not know stay glyphs. To
  watch duels teaches the language.
- **Replays are exact.** Each duel runs deterministically inside its ward, so a replay is the
  recorded inputs and the seed. A duel can be seen again from any angle.
- **Slow motion at contact.** The sentence that came and the answer that changed it, side by
  side.
- **A read overlay.** After a caster's first flick, show the paths their tree can take, from what
  they said before.
- **The crowd has one voice.** It roars when a clean parry lands and goes quiet when a master
  starts a long sentence. No spectator reacts alone.
- **Local reaction and decay.** Glass from a parry hangs, glows, breaks, cools and fades cleanly
  after the bout. Nothing needs permanent geometry storage.
- **A director camera** for spectators puts both casters and the point of contact in the frame.
- **To duel in public shows your words.** Each spectator who knows the language learns your tree.
  A duelist chooses between fame and secrecy.

### The open world

Each fight in the world is a warded duel.

- **Dark sorcerers are living grimoires.** Each has a tree that a caster learns to read. Words
  they speak are clues. A defeated sorcerer can drop pages.
- **Difficulty is fluency, not health.** Sorcerers deeper in the world speak shorter sentences,
  have deeper trees, feint, use rarer words and parry.
- **Wild magic is a duel.** Read the storm and add words: "still", "settle", "into glass".
- **The sorcerers carry the cataclysm's words.** Each region's sorcerers carry other fragments.
  To fight them, listen to them and take their grimoires is to research the cataclysm.
- **A duel needs consent.** One caster challenges, the other accepts, and both bow. A caster
  cannot attack a caster who did not accept. Lawless regions, where the cataclysm is strongest,
  are an open question (section 13).
- **A caster's magic outside a duel acts on the world, not on other casters.**
- **What a caster finds is theirs.** No caster can take a find from another, or wait at it.

### The cataclysm

- Its stages are clues. Early stages are events a caster can study.
- A new stage lands every two to three weeks, opening new regions, matter and word families, so
  the frontier moves through the whole three-month season. The deepest words stay sealed until
  late.
- It needs breadth. No one spell stops it. It can need a heat sink, a structure of glass and a
  counter-charge at the correct time, all together. A guild that keeps what it knows loses.
- **The finale is many duels.** The cataclysm's sentence breaks into fragments, and each caster
  duels one. Thousands of duels happen in the world at once. Each win adds to the world's answer.
  What the server learned in the season decides which words casters bring.
- **The result stays.** A win or a loss changes the world for the next season. This file records
  it. A lost season leaves scars that become new land and new matter.

## 9. The season

- One world, one server, three months (four seasons a year).
- The seed changes at each season. Veterans keep method, muscle memory and reading skill, not old
  answers.
- Matter from an old season can stay as a relic that holds the old constants.
- A spell that a caster invents can be written as a page. In the next season, these pages can be
  hidden in the world as lost grimoires. The work of veterans becomes what new casters find.
- A server-wide record of firsts: "First cast of a glass lattice, by" a caster's true name (with
  lineage credit where applicable).

## 10. Community without group combat

A fight is one caster against one. Five casters against five makes ten sentences at once that no
one can read. The game is about reading one opponent, so community comes from what is around the
fight.

- **The mystery.** No caster deciphers everything alone. One has seen a word on a ruin, another
  in a sorcerer's sentence, a third on a page where it appears twice.
- **Guilds are research societies.** Their value is shared experimentation: recorded examples,
  field measurements and casters exploring different regions.
- **Knowledge and craft are the economy.** Rare grimoire pages, instruments, measured constants
  and hard-won fluency drive trade and reputation.
- **Organic mentoring, no formal teacher role.** There is no game-sanctioned "teacher" button or
  one-way word gift. Skilled casters teach simply by sparring with newer casters inside a
  **practice ward** (a zero-stakes duel where they can slow down, repeat casts and drill parries)
  and by sharing tongue-tree layouts as presets. When casters decipher words for the first time
  from witnessing someone's casts or win arena bouts after sparring with them, the server quietly
  tracks that lineage—rewarding recognized masters with purely social prestige (a subtle cosmetic
  mark on their grimoire or bow, an honorific built from words in the language, and lineage credit
  in the record of firsts), never combat power or farmable items.
- **Roles.** Finders explore. Scholars decipher and write. Makers build instruments that read
  true names. Duelists test what words do under pressure. They need each other through trade,
  sparring and knowledge, not in a group brawl.
- **Instruments are gear.** A lens that shows the structure of a spell, a crystal that records a
  field, a scale that reads how matter answers.
- **Seconds.** A second stands with a duelist and does not cast at the opponent. They hold a ward
  against environmental hazards, feed energy during long ritual casts or read the opponent. A new
  caster can stand with a veteran and learn.
- **Shared places, warded duels.** Five casters can each duel a sorcerer of one coven in one
  ruin, visible to each other through translucent wards, without stray physics breaking another
  caster's fight.
- **The world remembers in totals.** Valleys attuned by seasons of casting, echoes that linger
  briefly, and server records—while shaped matter reacts locally and decays naturally.

## 11. Safe by design

The owner does not moderate. The game must be safe by its design and still good.

Two rules:

1. **Nothing is free-form.** No free text, no free names, no free drawing, no images.
2. **Each channel between two casters needs both to agree.**

### With strangers

- No text and no direct messages. A caster's name is their true name.
- Casting shows. A caster's magic cannot touch a stranger outside a consented duel, and duel
  wards block stray magic.
- Echoes, which fade.
- A few marks that point at things ("a word is here", "danger", "look"). They do not combine
  into phrases, and they fade.
- One gesture: the bow.
- **A total block.** A blocked caster leaves your world at once: you cannot see them, hear them
  or be touched by them, and they cannot see you. No one reviews it.

### With consent

- **A duel or practice ward.** Challenge and accept. Both bow at the start. At the end the duel
  closes with one fixed moment, the same for the winner and the loser. No caster can stand over
  another. The loser keeps the replay.
- **A second.**
- **A bond.** Two casters who agree to a bond can trade pages and instruments, share tongue-tree
  layouts, see each other's marks and echoes, and find each other in the world. No text.
- **A guild.** Its name is made of words in the language.

### Other rules

- A caster's notes on words are private. To share a word is to cast it where another caster can
  witness it, not to write free text about it.
- What casters shape reacts locally and decays. Glass breaks and cools, sand settles, scorch
  fades. The world remembers in coarse totals ("this valley is attuned to heat"), not in
  permanent player-placed geometry. Forms come from a fixed physical set (bolt, fan, wall, ring,
  stream). There is no tool to draw a free path.
- Outside a duel, a structure that another caster shaped does not block or touch you.
- Trades are atomic: each side sees what changes hands, both agree, or nothing happens.
- No one-way item gifts. A trade is an exchange. (Witnessing a cast or copying a tree layout is
  not an item transfer.)
- No loot boxes. No pay to win. Cosmetics only, at clear prices.
- No daily streaks and no events that pressure a caster to log in. The cataclysm's stages and
  date are enough.
- Keep minimal data: no location, no voice, no contacts.
- The server holds the authority. A cheat with macros climbs the ladder until it meets casters
  who read it. Reading, not flicking, is the skill.
- **The safety is in the code, not in a setting.** No setting turns on free chat, direct
  messages or attacks without consent. To make an unsafe server, a person must write those
  features.

Friends talk outside the game, in places they chose. Guides and wikis live outside the game. The
game hosts no forum.

## 12. Age, price and servers

- **Offline is free, for anyone.** Each offline world has its own random seed. To read that seed
  spoils only that player's game. The season's seed never goes to a client. Only skill moves
  from offline to online: the language craft, the reading, the parry.
- **Online is 18+, about 5 US dollars a month.** A caster verifies their age once, with an
  outside provider and a choice of methods. The game keeps one fact, "verified 18+", and no
  documents, photographs or dates of birth. A card is a weak signal, not the check.
- The online world is 18+ as a personal boundary of the owner: the owner does not want to run an
  online community that mixes children and adults. Say so plainly.
- Duels can be watched outside the game, as replays or streams.
- **The owner is responsible for the official server.** Others can run the open code. The
  official client has no list of other servers and connects only to the official server. The
  name of the game is a trademark that only the official server uses. A person who disagrees with
  these choices can fork the code.
- A small process for what the law requires: account security, payments, requests from
  authorities. With nothing free-form in the game, it should almost never be used.
- Before launch, a person who knows the law of games reviews age, payments and data in each
  region where the game is sold.

## 13. Open questions

- Which parts of the language change at each three-month season: only the vocabulary and material
  constants, or also sealed/shifting grammar rules (while keeping core muscle memory intact)?
- Lawless regions in the open world: yes or no?
- The number of grimoire pages, the size of the wheel and the depth of the tongue tree.
- How much the body can grow before level decides a duel.
- The exact casting cadence, parry release window, and counter-window bonus after a clean parry.
- How one server holds thousands of casters with physical spells: one world, regions with
  servers that hold authority, warded duel instances, the client sent only results.
- Pages that players invent: who can find them next season, and where?

## 14. Risks

- **The language is fun only for linguists.** If to decipher feels like homework, only a few
  casters stay. This is the largest risk.
- **A caster cannot read a spell in time.** The parry works only if the three-layer telegraph
  (glyph, physical buildup, sound) and 1.2–2.0 s casting cadence give enough time to read, flick
  one or two words, and release.
- **Public wikis collapse discovery.** With a shared language and no in-game chat, discoveries
  will be posted online within days. Fluency, muscle memory, unsealing, and staggered cataclysm
  stages every two to three weeks must keep play engaging after a word is known.
- **Automated science.** The code is open, so someone will make an agent that runs experiments
  all day. Experiments cost time, matter and presence in the world, so the world sets their rate.
- **A broken combination.** The caster's ward, flux/coherence costs, and defender's leverage
  limit degenerate tricks, and three-month seasons plus engine/exploit patches prevent a broken
  meta from stalling a whole year.
- **Silence feels lonely.** Echoes, visible warded duels, crowds, practice wards, lineage
  records, firsts and the shared cataclysm must make other casters present.
- **Age verification.** Many adults will walk away at an age check—potentially half or more of
  prospective players, especially among privacy-minded open-source players. The owner accepts
  that drop-off as the price of not mixing children and adults online. Free offline play and forks
  give everyone else a way to play.

## 15. Checks to build with the game

Change each judgement by eye into a number (AGENTS.md).

- **The discovery curve.** Before a season starts, a population of agent players plays it against
  its sealed seed. Measure the time to a new caster's first word of their own (target: under 10
  minutes, first value), the time to the first server-wide discovery, how discoveries spread
  across stages, and whether the cataclysm can be beaten.
- **A dominant combination.** Measure whether one sentence wins most duels among agents.
- **Reading in time and parry spectrum.** Measure how often a player reads an incoming spell in
  its casting window, how often a one-flick vs. two-flick parry lands cleanly, and how often a
  clean parry converts into a longer counter spell.
- **Input parity.** Measure the arena's win rates by input among casters of equal rating. The
  target is near half for each. If the measure shows a gap that design cannot close, the arena
  can let a caster choose to meet only casters with the same input. Do not build that before the
  measure asks for it.
- **The spectator's view.** Measure whether the point of contact is in the frame, in focus and
  readable at the moment of a parry.
- **The verification funnel.** Measure how many players reach the age check and stop. Test the
  words and the methods.

## 16. First prototypes

Test the two largest risks before the engine is ready for a world:

1. **The language.** Text or plain 2D: a seeded vocabulary, grammar, organic guessing at rest,
   and some dozens of found pages. Agent players and some people play it. Measure the time to the
   first word deciphered, the first new spell and the first "aha". If it is fun in text, it is
   good with lightning and glass.
2. **The parry.** The parry scene in the engine (lightning, sand, glass) with a 1.2–2.0 s spoken
   buildup, three-layer readability, two triggers on a controller, one-flick vs. two-flick
   counters, the physical spectrum of outcomes, and a longer counter-window after a clean parry.
   Show the words and a slow-motion replay of the contact. This also tests most of the arena.
