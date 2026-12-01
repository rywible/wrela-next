# Lore and the design it serves

Status: ideas from a talk with the owner on 2026-11-30. Nothing here is built. Lore changes to
fit the game. When the game shows that an idea here is wrong, correct this file in the same
change.

This file holds two things: the story of the world, and the design of the game that the story
serves. They are kept together because each explains the other.

## 1. The idea

All casters share one world and one server. A season is one year. At the end of the season a
cataclysm comes. To stop it, the casters must learn magic that no one has written down.

Magic is a language. To cast a spell is to speak a sentence in the language of all things. The
grammar of the language is known. Its words are lost, and each season they are lost again. The
casters find words, learn them and put them together into spells that no one has spoken before.

The heart of the game is the duel between two casters. The deepest skill in a duel is the parry:
to read a spell as it comes and add one word that changes what it means. Lightning comes. The
other caster says "through sand". The lightning melts the sand into a branch of glass that hangs
in the air, glows, and then breaks.

## 2. The world

### The language of all things

Each thing in the world has a true name in one language: each matter, each force, each creature.
A sentence in that language does what it says. "Burn, that, again" burns that thing again.

The language has an order that does not change: how words join, which word can follow which,
how a word that changes a verb changes it. It is the same in each season.

### The forgetting

Each cataclysm scrambles the tongue of the world. After it, the old words mean nothing. The
grammar stays, so a caster who lived through a season keeps their skill with sentences, but they
must find each word again.

### True names

A thing that a caster studies for long enough tells its name. A stone you have studied is a stone
you can speak to. Each caster also has a true name, given when they enter the world. It is the
only name a caster has.

### Grimoires

Casters of earlier seasons wrote their spells in grimoires. Many are lost in ruins. Some are
damaged: a word is missing, a page is torn, a spell half works. Their owners wrote notes in the
margins, and some notes tell what they knew of the cataclysm.

### The cataclysm

The cataclysm is a sentence. Something speaks it over the whole year, one word at each stage.
When the sentence is complete, it does what it says. At the start of the season no one can read
it. Each stage shows more of what it is.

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

### The grammar is open and the words are sealed

The code of the game is open. Anyone can read the grammar. The words are not in the code. Each
season, the meaning of each word, the shape of its glyph and the constants that join magic to
matter come from a seed.

- At the start of the season, publish a hash of the seed. At the end, publish the seed. Anyone
  can then verify that the rules did not change during the season.
- The seed is only on the server. The server sends the client the result of a spell (the fields
  it changes), not its rules.
- Each matter has magical constants with a form that the code shows (for example, "glass has a
  resonance") and a value that only the seed has. A caster gets the value by measuring it in the
  world. After that, a caster can simulate it with the open engine. Offline simulation is a
  reward for real experiments, not a way around them.

### How a caster learns words

- **From a witnessed spell.** A grimoire page shows the words of a spell. The caster casts it and
  sees what it does. Five fire spells with one shared word: that word is probably fire.
- **From true names.** Study a thing with an instrument and it tells its name.
- **From structure.** Words have roots and endings that are consistent. A caster who knows "burn"
  can guess "burning" and "unburn". To decipher is a skill that grows, not a lottery.
- **From failure.** A sentence that does not work fails in a way that tells what was wrong: "the
  sand warmed but did not fuse; something was missing at the moment of contact". A failed spell
  still looks physically correct.
- **From watching.** A word that a caster speaks shows in light. Other casters see it.

### What a spell is

A spell is a sentence. The game compiles it into a field program: words become fields and the
combinators that join them. The server runs it in the physics of the world. The engine sees only
fields (AGENTS.md, three layers). The language belongs to the game, in `game/`.

A sentence has these parts:

- **Source:** where the energy comes from. The caster's body, a storm, the heat in rock, the
  spell of another caster.
- **Form:** the shape of the field.
- **Medium:** what it acts on: air, sand, water, metal, flesh, glass.
- **Timing:** when it acts, and in answer to what.

The toolchain's cost model gives the price of a sentence before it runs. A long sentence costs
more energy and more time to speak.

### Energy is conserved

No spell gives more energy than it takes in. A strong spell needs leverage: a storm above, a
vent of magma, the fireball of a rival, or many casters who feed one sentence. This sets the
balance of the game. There are no tables of statistics.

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
can know forty spells and carry eight. To choose them is a build. Complex spells must be written
in the grimoire.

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

- **Written.** A full sentence, written when the caster is at rest, kept in the grimoire and
  put on a button.
- **Spoken.** One to three words, said in the fight from the wheel. They change a written spell:
  "wider", "again", "on the ground".
- **The parry.** One word, at the correct moment, added to the spell of another caster.

### Two inputs, one duel

The game supports a controller and a keyboard with a mouse. The input must not decide a duel.
The skills of a duel are to read, to choose a word and to time it. These do not depend on the
device. Design and tune on a controller first: it is the harder case, and the owner plays with
one.

- **Lock on in a duel.** A duel is one caster against one, so when it starts each caster locks
  on to the other. A spell goes to the target or to a place that the sentence names relative to
  it ("on the ground before them", "above"), not to a cursor. Precision comes from words, not from
  aim.
- **The same wheel.** Eight directions for each flick, on each input.
- **The same timing.** Set the window of the parry from what a stick does with comfort. A mouse
  that is a few milliseconds faster does not decide it.
- **The same limits.** Each input has the same number of grimoire slots and wheel sets: the
  number that fits with comfort on a controller.
- **Measure it.** Record the arena's win rates by input (section 15). If one input wins more,
  find the part of the duel that causes it and change that part. Do not add a handicap.

### The wheel

- Hold the speak control (a trigger, or a key or mouse button). The right stick or the mouse
  becomes a wheel of eight words.
- Flick to say a word. Flick again for the next word. Release the speak control to cast.
- The left stick or the keys still move the caster. While the speak control is held, the camera
  holds its aim.
- The wheel changes with each word. After a word, it shows only the words that can follow it in
  the grammar. The grammar never guesses. It only prevents a sentence that cannot parse.
- A word, when it is in a slot, stays in that slot. The memory of the hand needs slots that do
  not move.
- As a default, a word has the same direction in each place it appears.

### The tongue tree

The wheel is a tree. Each path from its root is a sentence that a caster can say in one motion.
The tree of a caster is their class. There is no list of classes.

- A caster has eight first words. For each, they choose the words that can follow, and so on.
- Branches inherit. Each verb shares one set of next words unless the caster changes one branch.
- The tree grows from use. Words that a caster often says after "burn" settle into its branch.
- Fluency opens the tree: wider branches, deeper paths. This is how a caster levels up.
- Each word costs energy and time. A deep path is strong and slow.
- A path can end in a grimoire page: "burn, that, [the written glass spell]".
- A teacher can give a student the shape of their tree. A school is a family of similar trees.
  Casters name the shapes.

An opponent who has seen a caster fight knows the paths that can follow the first flick. Casters
shape their trees to hide what they mean: two branches that start the same and end differently.

### The glyph

Each word has a glyph. A glyph is a short sequence of strokes, each in one of eight directions
(for example up, down-right, left), and the seed gives the sequence. A caster traces a glyph with
the stick or the mouse. A stick does a sequence of strokes as well as a mouse does, so tracing is
a skill of memory and rhythm, not of drawing. Tracing is slower than a flick, but it can say any
word that the caster knows. The glyph that shows is the true glyph, not the caster's stroke. A
caster who sees a glyph cut in a ruin can learn to trace it.

## 7. The parry

The spell that comes is a sentence. A caster who can read it can add one word at the correct
moment and change what it means. The lightning still arrives. Now it ends as glass.

The parry needs reading and timing. Each spell is a physical thing with a time, so each spell has
a parry. A strong spell makes a new counter to find, not a fixed best play.

## 8. The three parts of the game

### The arena

Casters duel in arenas in the world. Crowds stand behind wards.

- **The words show.** Each word a caster speaks shows as a glyph of light, part of the spell.
  For a spectator, each word they know is translated. Words they do not know stay glyphs. To
  watch duels teaches the language.
- **Replays are exact.** The server's simulation is deterministic, so a replay is the recorded
  inputs and the seed. A duel can be seen again from any angle.
- **Slow motion at contact.** The sentence that came and the word that changed it, side by side.
- **A read overlay.** After a caster's first flick, show the paths their tree can take, from what
  they said before.
- **The crowd has one voice.** It roars when a parry lands and goes quiet when a master starts a
  long sentence. No spectator reacts alone.
- **The arena remembers.** What a duel leaves stays. The glass of a famous parry hangs there
  until it breaks. The arena chooses what it keeps.
- **A director camera** for spectators puts both casters and the point of contact in the frame.
- **To duel in public shows your words.** Each spectator who knows the language learns your tree.
  A duelist chooses between fame and secrecy.

### The open world

Each fight in the world is a duel.

- **Dark sorcerers are living grimoires.** Each has a tree that a caster learns to read. Words
  they speak are clues. A defeated sorcerer can drop pages.
- **Difficulty is fluency, not health.** Sorcerers deeper in the world speak shorter sentences,
  have deeper trees, feint, use rarer words and parry.
- **Wild magic is a duel.** Read the storm and add a word: "still", "settle", "into glass".
- **The sorcerers carry the cataclysm's words.** Each region's sorcerers carry other fragments.
  To fight them, listen to them and take their grimoires is to research the cataclysm.
- **A duel needs consent.** One caster challenges, the other accepts, and both bow. A caster
  cannot attack a caster who did not accept. Lawless regions, where the cataclysm is strongest,
  are an open question (section 13).
- **A caster's magic outside a duel acts on the world, not on other casters.**
- **What a caster finds is theirs.** No caster can take a find from another, or wait at it.

### The cataclysm

- Its stages are clues. Early stages are events a caster can study.
- Each stage opens new regions, matter and words, so the frontier moves all year. The deepest
  words stay sealed until late.
- It needs breadth. No one spell stops it. It can need a heat sink, a structure of glass and a
  counter-charge at the correct time, all together. A guild that keeps what it knows loses.
- **The finale is many duels.** The cataclysm's sentence breaks into fragments, and each caster
  duels one. Thousands of duels happen in the world at once. Each win adds to the world's answer.
  What the server learned in the season decides which words casters bring.
- **The result stays.** A win or a loss changes the world for the next season. This file records
  it. A lost season leaves scars that become new land and new matter.

## 9. The season

- One world, one server, one year.
- The seed changes at each season. The grammar does not. Veterans keep method, not answers.
- Matter from an old season can stay as a relic that holds the old constants.
- A spell that a caster invents can be written as a page. In the next season, these pages can be
  hidden in the world as lost grimoires. The work of veterans becomes what new casters find.
- A server-wide record of firsts: "First cast of a glass lattice, by" a caster's true name.

## 10. Community without group combat

A fight is one caster against one. Five casters against five makes ten sentences at once that no
one can read. The game is about reading one opponent, so community comes from what is around the
fight.

- **The mystery.** No caster can decipher the language alone. One has seen a word on a ruin,
  another in a sorcerer's sentence, a third on a page where it is there twice.
- **Guilds are research societies.** Their value is what they know: a shared lexicon of recorded
  examples, casters sent to other regions.
- **Knowledge is the economy.** A rare word is worth much. A word given cannot be taken back.
- **Teaching.** A master gives words and a tree to a student. Lineages and schools form.
- **Roles.** Finders explore. Scholars decipher and write. Makers build instruments that read
  true names. Duelists test what words do under pressure. They need each other through trade and
  knowledge, not in a fight.
- **Instruments are gear.** A lens that shows the structure of a spell, a crystal that records a
  field, a scale that reads how matter answers.
- **Seconds.** A second stands with a duelist and does not cast at the opponent. They hold a ward
  against stray spells, feed energy or read the opponent. A new caster can stand with a master
  and learn.
- **Shared places, separate duels.** Five casters can each duel a sorcerer of one coven in one
  ruin. The physics is shared, so stray lightning from one duel can hit sand from another.
- **The world remembers.** Glass from famous duels, valleys attuned by years of casting, echoes.

## 11. Safe by design

The owner does not moderate. The game must be safe by its design and still good.

Two rules:

1. **Nothing is free-form.** No free text, no free names, no free drawing, no images.
2. **Each channel between two casters needs both to agree.**

### With strangers

- No text and no direct messages. A caster's name is their true name.
- Casting shows. A caster's magic cannot touch a stranger outside a duel.
- Echoes, which fade.
- A few marks that point at things ("a word is here", "danger", "look"). They do not combine
  into phrases, and they fade.
- One gesture: the bow.
- **A total block.** A blocked caster leaves your world at once: you cannot see them, hear them
  or be touched by them, and they cannot see you. No one reviews it.

### With consent

- **A duel.** Challenge and accept. Both bow at the start. At the end the duel closes with one
  fixed moment, the same for the winner and the loser. No caster can stand over another. The
  loser keeps the replay.
- **Teaching.** A teacher can speak words to a student, show recorded examples and give the shape
  of their tree.
- **A second.**
- **A bond.** Two casters who agree to a bond can trade pages and words, see each other's marks
  and echoes, and find each other in the world. No text.
- **A guild.** Its name is made of words in the language.

### Other rules

- A caster's notes on words are private. To share a word is to show it, not to write about it.
- What casters shape does not stay. Glass breaks, sand settles, scorch fades. The world remembers
  in totals ("this valley is attuned to heat"), not in exact shapes. Forms come from a fixed
  physical set (bolt, fan, wall, ring, stream). There is no tool to draw a free path.
- A structure that a caster made and that is in your way does not touch you.
- Trades are atomic: each side sees what changes hands, both agree, or nothing happens.
- No one-way gifts. A trade is an exchange.
- No loot boxes. No pay to win. Cosmetics only, at clear prices.
- No daily streaks and no events that pressure a caster to log in. The cataclysm's date is
  enough.
- Keep minimal data: no location, no voice, no contacts.
- The server holds the authority. A cheat with macros climbs the ladder until it meets casters
  who read it. Reading, not flicking, is the skill.
- **The safety is in the code, not in a setting.** No setting turns on free chat, direct
  messages or attacks without consent. To make an unsafe server, a person must write those
  features.

Friends talk outside the game, in places they chose. Guides live outside the game. The game hosts
no forum.

## 12. Age, price and servers

- **Offline is free, for anyone.** Each offline world has its own random seed. To read that seed
  spoils only that player's game. The season's seed never goes to a client. Only skill moves
  from offline to online: the grammar, the reading, the parry.
- **Online is 18+, about 5 US dollars a month.** A caster verifies their age once, with an
  outside provider and a choice of methods. The game keeps one fact, "verified 18+", and no
  documents, photographs or dates of birth. A card is a weak signal, not the check.
- The online world is for adults because of the design of the game, not because of a law. Say so.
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

- Which parts of the language change at each season: only the roots (the current choice), or
  more?
- Lawless regions in the open world: yes or no?
- The number of grimoire pages, the size of the wheel and the depth of the tongue tree.
- How much the body can grow before level decides a duel.
- How one server holds thousands of casters with physical spells: one world, regions with
  servers that hold authority, the client sent only results.
- How long glass and echoes stay.
- Pages that players invent: who can find them next season, and where?

## 14. Risks

- **The language is fun only for linguists.** If to decipher feels like homework, only a few
  casters stay. This is the largest risk.
- **A caster cannot read a spell in half a second.** The parry by a word works only if a spell
  that comes can be read in time.
- **Automated science.** The code is open, so someone will make an agent that runs experiments
  all day. Experiments cost time, matter and presence in the world, so the world sets their rate.
- **A broken combination.** Conservation of energy limits it. Each spell has a parry. The seed
  cannot change in a season, so balance must be in the design, not in a patch.
- **The first week.** A fast community can solve the start quickly. The stages of the cataclysm
  keep the deepest words sealed.
- **Silence feels lonely.** Echoes, far duels, glass, crowds, firsts and the shared cataclysm
  must make other casters present.
- **Age verification.** Some adults will not verify. A guess, not a measurement: one in ten to
  one in four of those who would pay. The privacy-minded crowd of an open-source game objects the
  most. Free offline play and forks give them a way to play.

## 15. Checks to build with the game

Change each judgement by eye into a number (AGENTS.md).

- **The discovery curve.** Before a season starts, a population of agent players plays it against
  its sealed seed. Measure the time to a new caster's first word of their own (target: under 10
  minutes, first value), the time to the first server-wide discovery, how discoveries spread
  over weeks, and whether the cataclysm can be beaten.
- **A dominant combination.** Measure whether one sentence wins most duels among agents.
- **Reading in time.** Measure how often a player reads a spell that comes and answers it in its
  window.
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

1. **The language.** Text or plain 2D: a seeded vocabulary, the grammar and some dozens of found
   pages. Agent players and some people play it. Measure the time to the first word deciphered,
   the first new spell and the first "aha". If it is fun in text, it is good with lightning and
   glass.
2. **The parry.** The parry scene in the engine (lightning, sand, glass) with a sealed spell that
   comes and one word as the answer. Can a player read it in time? Show the words, and show a
   slow-motion replay of the contact. This also tests most of the arena.
