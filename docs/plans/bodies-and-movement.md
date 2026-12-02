# Plan: one body declaration and one movement solver

Status: approved by the owner on 2026-11-25, with a limit of 300 compute units. Later that day
the owner added the changes that section 17 lists: laws of movement as measures, a prior of style
from the capture we have, muscles, spells that act on bodies, duels, and a learned preference.
Phase 0 is done. Phase 1 is done on the Linux machine. Phases 2 to 4 are in work. Each phase says
what is done.

The same evening the owner changed the body the work learns on. The creature (1.2 m to its ears'
tips, 39.6 kg with a head of 16.2 kg) is the volume spike's stand-in, and phase 2 retargeted human
capture onto it: so the judge's calibration, the tracker and the solver all learned the creature's
physics, and phase 3's own notes say that capture on the creature is not physical. The work now
learns on a real human body (phase 1 step 14): its capture goes onto the human (phase 2), the
judge is calibrated again on it (phase 3), and the tracker and the solver train on it. The
creature and the hound stay as test bodies that show the types are general; the four-legged body
of phase 6 becomes an anatomical one. No more Colab runs go on the creature (`p4-all-1` was
stopped: section 0.5's table).

This plan contains no new measurement. Each fact about the repository comes from the code at
`342c2e6`. Each fact about an outside source comes from the page in section 15. Where a fact is
not verified at its source, the plan says so.

A target with the words "first value" is an estimate. Phase 3 sets its final value from the
calibration. After that, a target changes only with a reason in the commit message.

## 1. Purpose

Agents cannot write movement that looks alive. Movement of a body comes from physics and from
recorded movement, not from curves that an author writes. This plan gives the engine the means to
make movement.

- The game says what a body is: its segments, its joints and its freedom.
- The game says what a body must do: a small number of goals, each with a time.
- The engine makes the pose for each tick.
- A net does the fast work. Physics teaches the net and measures the result.
- The released game contains the weights and their record. It contains no capture file.

The plan has two parts. Phases 1 to 3 change how the engine describes a body and how it measures
movement. They are useful with no net. Phases 4 to 6 use Colab to make the weights.

### What the earlier attempt showed

The branch `train_character_animation` (2026-11-22, not merged) made a net for movement. It
shows three faults that this plan must prevent.

- The net learned from one walk cycle. It could only play that cycle again.
- The inputs of the net named a book and a table of one scene.
- The judge measured slide, penetration and joint limits. A body that does not move passes all
  three.

Do not merge that branch. Do not copy its files.

### What is in the repository today

| Fact | Where |
| --- | --- |
| The kit knows only the humanoid: 55 bone names, and a pose of 64 free rotations | `lib/kit/motion/humanoid.wrela` |
| A second skeleton with 57 bones, and a hand-written table that maps the first to it | `game/world/skeleton.wrela` (`HAKURO_BONE`, `on_rig`) |
| The creature uses 16 of those bones, with hand-written tables from each part to its bones | `game/world/creature.wrela` (`CREATURE_RIG_BONES`, `PART_BONES_START`, `PART_BONES_END`) |
| The skin has a fixed limit of 24 bones | `lib/std/field.wrela` (`MAX_SKIN_BONES`) |
| The arm twist is a special case that names four bones | `lib/kit/motion/humanoid.wrela` (`SPREAD`, `TWIST_STEPS`) |
| No joint has a type, an axis, a limit, a mass or a strength | All of the above |
| No field states a physical density. A substance states only how matter answers light | `lib/engine/matter/substance.wrela` |
| The only movement is one walk cycle, played in place | `game/rules/walk.wrela`, `lib/kit/motion/cycle.wrela`, `lib/kit/motion/playback.wrela` |
| The engine has no solver for bodies with joints | `lib/` |

## 2. Terms

| Term | Meaning |
| --- | --- |
| Body | A tree of segments |
| Segment | One rigid part of a body: a field with a density |
| Joint | The connection of a segment to its parent |
| Degree of freedom | One number that a joint can change |
| Range field | A function over the degrees of freedom of a joint. It is negative in the range of the joint and positive out of the range |
| Strength | The largest torque that a degree of freedom can give |
| Pose | One value for each degree of freedom of a body, and the place of its root |
| Goal | One thing that a body must do, with the tick at which it must be true |
| Solver | The part of the engine that makes a pose for each tick |
| Net | A function with weights |
| Weights | The numbers of a net. A training run finds them |
| Capture | The recorded movement of a real person or animal |
| Retarget | To change a capture so that a different body can play it |
| Simulator | An outside program that calculates the physics of many bodies on a GPU |
| Tracker | A net that moves a body in the simulator so that the body follows a capture |
| Filtered capture | The movement that the tracker made when it followed a capture |
| Training run | A run on Colab that finds weights |
| Judge | The engine code that measures movement |
| Root residual | The force at the root that a movement needs and that contact with the world cannot give |
| Provenance record | A file that names the data, the code, the seed and the machine that made one file of weights |

## 3. Rules for all phases

1. Keep the layers. The game states bodies and goals. The engine holds the solver and the judge.
   The toolchain gets only general mechanisms.
2. Do not put the name of a body, a scene or a prop in the solver, the judge or the inputs of a
   net. An input must have a physical meaning for all bodies.
3. Keep the judge independent. It reads only the poses, the body declaration and the field of the
   world. It does not read the solver, the tracker or the weights.
4. Use a source for a training run only if `docs/citations.md` has its row and its rights permit
   the use. Add the row in the same change that first uses the source.
5. Give each file of weights a provenance record. Keep the two files together in git.
6. Keep capture files and the output of training runs in a directory that git ignores. No file
   in `game/` or `lib/` reads them.
7. Write each tool that reads the body declaration in wrela. Do not read a `.wrela` file with a
   script.
8. When a new method replaces an old method, remove the old method in the same change.
9. Work on each phase until each line of its "Done when" list is true. If a result is not good,
   find the cause and use a different method. Put each measurement in the commit message.
10. Obey the rules in `AGENTS.md`. Start each GPU run with `tools/gpu`. Measure on the two
    machines. Pass `tools/gate` on the two machines before you call a phase done.

### Rules for Colab

An agent starts each run with the `colab` command. No person starts a run. Section 5 (0.4 and
0.5) gives the GPU type, the faults of Colab and the run tool.

1. Use the L4 GPU with MuJoCo Warp. Start each run with the run tool of 0.5, not with
   `colab run`.
2. Do the first run of new work at a small size. Read the times before a larger run.
3. Write a checkpoint not less than one time each 10 minutes. A run must continue from its last
   checkpoint after the session stops.
4. Set the seed of each run and write it in the provenance record.
5. Put no secret in a script.
6. Keep each script in git. Keep the output out of git, but not the weights.
7. Read `colab usage` before and after each run. Put the compute units that the run used in the
   commit message.
8. Do not use more compute units than the limit that the owner gave: 300 for this plan. Write
   each run in the table of units in 0.5. Stop each session when its run is done.
9. Before a run, estimate its compute units from the measured rate. If the estimate is more than
   the units that remain in the limit, do not start the run. Tell the owner.

## 4. Order of the phases

| Phase | Result | Uses the result of | Uses Colab |
| --- | --- | --- | --- |
| 0 | Two decisions, the rights of each source and two measurements | Nothing | A small run |
| 1 | One declaration for each body, with its freedom (done on the Linux machine, 2026-11-25) | Nothing | No |
| 2 | Capture with clean rights, on our bodies (100STYLE and MPI EMBM on the creature, 2026-11-25) | Phases 0 and 1 | No |
| 3 | A judge that gives numbers for movement (calibrated on the Linux machine, 2026-11-25) | Phases 1 and 2 | No |
| 4 | A tracker, and filtered capture | Phases 2 and 3 | Yes |
| 5 | The solver in the engine, with a prior of style | Phases 3 and 4 | Yes |
| 5b | Spells that act on bodies, and duels between trained bodies | Phases 4 and 5 | Yes |
| 6 | Bodies and ground that have no capture, after muscles are measured | Phase 5 | Yes |

Reasons for this order:

- Phase 1 is first because all other phases read the body declaration. The judge needs the mass
  and the axis of each joint. The net takes its inputs and its outputs from the degrees of
  freedom.
- Phase 3 is before all training runs because the judge decides if a training run is good. The
  earlier attempt had no such judge.
- Phase 4 is before phase 5 because the tracker makes the data that the solver learns from.
- Phase 6 is last because it has the largest risk. It also uses each part that the phases before
  it make.

Phases 1 to 3 are useful if the owner stops the plan after them.

The owner's order of 2026-11-25 for the changes of section 17: the laws of movement now (phase 3),
the prior of style and the variants in phases 4 and 5, spells and duels as phase 5b, and muscles
measured before phase 6 commits to a method.

The rights rule leaves mostly 100STYLE: one performer, mostly walking. So the movement must come
from physics, from biology and from the goals of the game, not only from copying capture.

## 5. Phase 0: decisions, rights and two measurements

Write no engine code in this phase.

### 0.1 Two decisions of the owner

The owner made these decisions on 2026-11-25. Write them in `docs/citations.md` in this phase.

1. **The rule for what ships.** `docs/citations.md` says that no generative model makes
   something that ships. Weights from our own training runs can ship.
2. **A commercial release.** The game must be sold. The repository has the MIT licence, and the
   rights of each source must agree with it.

### 0.2 The rights of each source

The decisions of 0.1 give this rule. A source is sufficient only if its terms permit commercial
use and changed copies. A duty to give credit is permitted.

- Permitted: the public domain, CC0, MIT, BSD, Apache 2.0 and CC BY.
- Not permitted: terms that say "non-commercial", "no derivatives", "share-alike" or "research
  only".

One point is not certain. No lawyer has examined it. A CC BY source stays CC BY. Its duty to
give credit goes with the weights, and the MIT licence does not replace it. The repository does
this today for the walk of ACCAD.

A source with terms of its own that limit what a person can do with the data is not sufficient.
The owner decided this for the CMU set on 2026-11-25: its terms do not permit a person to sell
the data again, "even in converted form".

Done on 2026-11-25. Three searches read the terms of each source at the source. The result is
the register `docs/plans/movement-sources.md`. It is the list of sources for phase 2. A source
gets its row in `docs/citations.md` when a phase first uses it.

What the register shows:

| Movement | Sources that the rule permits | Effect on this plan |
| --- | --- | --- |
| Walk and run in many styles | 100STYLE and ACCAD | The base of phase 4 |
| Arms, hands and fingers | A CC0 archive of 2,710 sign movements, and two other sets with fingers | Fingers come into phase 2 |
| Strikes and fast actions | A CC0 set of 3,229 karate punches and kicks. A small parkour set | The nearest capture to a cast and a parry. No source has a sword or a staff |
| Gestures, idle, crouch | 417 clips with the MIT licence | Phase 2 |
| Stairs, slopes, rough ground, obstacles | More than 10 sets, most with measured ground forces | Phase 6 has capture for ground that is not flat |
| Pushes and recovery | 8 sets | Phase 4 can teach the tracker to stay up |
| Measured ground forces | Most laboratory sets | Phase 3 can compare the judge with a measurement |
| A dog, a horse or a cat as a skeleton | None | Phase 6 uses published numbers, as planned |
| Rats and birds | 3 rat sets and 5 bird sets | A check of the method of phase 6 on a real animal |

The CMU set is refused by the decision of the owner. Its terms do not permit a person to sell
the data again, "even in converted form".

### 0.3 The cost of a net on the CPU

Question: how many bodies can the solver move in one tick?

1. Write a net with random weights in wrela. It has three layers.
2. Make three sizes: 256, 512 and 1024 units in each layer.
3. Measure the time for one evaluation on the two machines, as WASM with strict floats.
4. Write the times in the commit message. They answer question 3 of section 14.

Result: the number of bodies at the full rate for a CPU budget of 1 ms for each tick.

Done on the Linux machine on 2026-11-25 (`tools/movement/netcost`, run with
`tools/wrela tool tools/movement/netcost`). The net has 256 inputs, three layers of n units with
ELU, and 64 outputs. Its weights are in rows of four (`vec4`), and four rows are summed at a time.
The median of 21 rounds of 20 evaluations, three runs, AMD Ryzen 5 5500U, one thread:

| n | Weights | One evaluation | Bodies in 1 ms |
| --- | --- | --- | --- |
| 128 | 73,728 | 31 µs | 31 |
| 256 | 212,992 | 86 µs | 11.6 |
| 512 | 688,128 | 254 µs | 3.9 |
| 1024 | 2,424,832 | 1,110 µs | 0.9 |

The simplest loop (one row at a time) took twice as long: 171, 520 and 1,829 µs for 256, 512
and 1024. The M4 is not measured: the owner gave this work to the Linux machine alone. Measure it
there before phase 5 sets the rates.

What it means for phase 5: one thread moves approximately 11 bodies at the full rate with a net
of 256, and 31 with a net of 128. Bodies far from the eye must get a pose at a lower rate (step
10), or the solver must use the workers (`std::par`).

### 0.4 The speed of the simulator on Colab

Question: is Colab sufficient for phase 4, and which accelerator is best?

Done on 2026-11-25, but the two lines of "Not measured" below.

Each run stepped the humanoid that comes with the benchmarks of MuJoCo Warp (27 degrees of
freedom, a step of 0.005 s, the Newton solver with 100 iterations) for 1000 steps, with no net.
The GPUs ran MuJoCo Warp 4.0.1. The TPU ran MJX with JAX 0.11.2, because MuJoCo Warp runs on
NVIDIA GPUs only. The scripts are `tools/movement/sim_speed.py` and
`tools/movement/sim_speed_jax.py`.

Steps in one second, for each number of bodies:

| Accelerator | Units in one hour | 256 | 1,024 | 4,096 | 16,384 | Steps for one unit |
| --- | --- | --- | --- | --- | --- | --- |
| L4 | 2.33 | 560,146 | 1,650,991 | 2,514,086 | 2,111,676 | 3.9 billion |
| T4 | 1.24 | 297,491 | 762,114 | 1,077,946 | 1,121,625 | 3.3 billion |
| A100 | 8.16 | 367,642 | 1,234,368 | 2,829,722 | 4,211,051 | 1.9 billion |
| TPU v5e | 3.26 | Not measured | 306,412 | 254,734 | 204,152 | 0.34 billion |

**Decision of the owner on 2026-11-25: use the L4, with MuJoCo Warp.**

- The L4 gives the most steps for one unit. It is 2.2 times as fast as the T4.
- Use approximately 4,096 bodies. The L4 was slower with 16,384.
- The T4 is the second selection, if Colab has no L4.
- The A100 is 1.7 times as fast as the L4 and uses 3.5 times the units. Use it only if a run
  must end in one session.
- Do not use a TPU. With the same model, the v5e was 8 times slower than the L4 and used more
  units. It did not have sufficient memory for 65,536 bodies.

The licence of MuJoCo Warp 4.0.1 and of Warp 1.19.0 is Apache 2.0 (read in the data of each
package). Add their rows to `docs/citations.md` in the change that first uses them.

What the limit gives: 300 units are approximately 129 hours of an L4, or 1.2 million million
steps with no net.

Estimate for the later phases. It is not a measurement. The numbers of samples come from memory
of published work, and a net in the loop makes each step slower.

| Phase | Assumption | Hours of an L4 | Units |
| --- | --- | --- | --- |
| 4 | 5 to 20 thousand million control steps, at 250,000 in one second | 6 to 22 | 13 to 52 |
| 5 | Learning from the filtered capture, with no simulator in the loop | 4 to 9 | 10 to 20 |
| 6 | Two bodies and ground that is not flat, each as phase 4 | 21 to 43 | 50 to 100 |

The first small run of phase 4 measures the control steps in one second with the net. Calculate
this table again from that measurement before a large run.

Not measured:

- How long a session stays alive.
- A run that stops and continues from its checkpoint. The run tool of 0.5 must show this.

Not measured, and not necessary: the TPU v6e (the run did not start before it was stopped), and
JAX on the L4. The v5e ran a different, light model at 1.7 million steps in one second, but that
model sets the solver to 1 iteration, so the number does not compare with the table.

### 0.5 The faults of Colab, and the run tool

The measurements of 0.4 were short, and they found these faults. A long training run will find
them again. The log of the `colab` command is `~/.config/colab-cli/colab.log`.

| Fault | What occurred on 2026-11-25 | What the run tool must do |
| --- | --- | --- |
| The connection is lost | An A100 session became ready. Then `colab run` gave "Connection was lost" and stopped the session. The second try was good | Try again, with a longer wait each time. Count the tries |
| A session does not start | `colab run --tpu V6E1` showed "Creating session" and then gave no more output for minutes | Stop a start that takes more than a set time. Try again |
| Colab refuses a session | With three sessions in work, the fourth got "Allocation refused (precondition failed)": HTTP 412. The cause is not known: the number of sessions, or the capacity | Use one session at a time. Wait and try again |
| A session stays alive with no owner | The local command was stopped. One TPU session stayed alive and used 3.26 units in one hour until `colab stop` | Read `colab sessions` when the tool starts and when it ends. Stop each session that is not in use. Stop the session if the tool gets a signal |
| The run depends on this machine | `colab run` holds the connection. If the laptop sleeps or the network drops, the run is lost | Start the work in the session so that it continues with no connection. Connect again to read its state |
| No output looks like a failure | `colab run` stops a run after 30 s with no output. The first step of MuJoCo Warp compiles for 60 s, and an install can be silent | Print a line not less than one time each 20 s. Set `--timeout` for the longest silent step |
| Each new session starts cold | Each new VM installs the packages (15 s) and compiles the kernels (60 s) | Count this time in the estimate. Do not use many short sessions |
| The balance is late | `colab usage` showed the same balance after a run. It shows the rate only while a session is alive | Read the rate while the session is alive. Calculate the units of a run from the rate and the time |
| A run gives no result and no error | `sim_speed.py mjx` on an L4 printed the model and then no speed. The cause was not examined | Examine the full output of a run. A run with no result line is a failure |

The length of a session is not known. Thus a run must not depend on it.

The tests of the run tool on 2026-11-25 found three more:

| Fault | What occurred on 2026-11-25 | What the run tool does |
| --- | --- | --- |
| A start that was cut still gets a VM | A `colab new` cut at 3 s left an L4, then a T4, with no session name ("[?]" in `colab sessions`). `colab stop` cannot name it | After each failed start, wait 10 s, read Colab's assignments, and release each new one with no local record. `sweep --orphans` releases all such |
| One session of each accelerator | While an L4 with no name was alive, each start of an L4 got HTTP 412. The tool asked for a T4, then a second orphan held the T4 the same way | The release above. A run on the T4 does not give the same bits as one on the L4 |
| A command hangs | One `colab exec` in five hung for more than 60 s, and one launch hung for 120 s | Cut each poll at 60 s and try again. A launch that hangs stops the session and starts a new one |

#### Steps

1. **Write the run tool** `tools/movement/colab-run`. It is the only method that starts a
   training run. It does what the table says.
2. **Keep the checkpoints out of the VM.** Mount Google Drive in the session, or download each
   checkpoint to this machine. A checkpoint in the VM only is lost when the session ends.
3. **Make the run continue.** The tool starts a new session and gives it the last checkpoint.
   The training script starts from that checkpoint.
4. **Keep the table of units below.** The tool adds a row for each run.
5. **Examine the tool with a small run** on an L4: 10 minutes of steps with a checkpoint each
   minute.

#### Done when

Done on 2026-11-25. The tool is `tools/movement/colab-run`, with `tools/movement/runlib.py` in the
VM. Its test job is `tools/movement/run_test.py`: a deterministic training of a small net, 600
steps of 1 s, a checkpoint each minute, after an install of MuJoCo Warp and its first steps (the
cold start: 70 s).

- Done: the local tool is stopped in the middle of the small run (`kill -9` at 4 minutes). The
  run continues in the session, and `colab-run follow` connects to it again.
- Done: the session is stopped in the middle of the small run. The tool starts a new session,
  and the run continues from its last checkpoint (step 184) to the same end result: the SHA-256 of
  the weights of run `l4-c` is the same as that of run `l4-a`, which did not stop
  (`89a7ca28...`).
- Done: after each of these tests, `colab sessions` shows no session.
- Done: the tool stops a start that hangs, and tries again (each start cut at 3 s, then 6 s; the
  VM that a cut start gets is released).
- Done: a run does not depend on the length of a session: it continues in a new one. The longest
  session of the tests was 10 minutes, so the length itself is not measured.

#### The table of units

The limit is 500 units for this plan (300 originally, raised by +200 by the owner on 2026-12-01). The balance was 413.09 on 2026-11-25, before the first
run. Other work can use the same account, so use this table, not the balance, to know what this
plan used. The tool writes a row as the rate of the account times the time of each session: more
than the balance fell (1.59 written, 1.12 fallen for the tests of 0.5).

| Date | Run | Units |
| --- | --- | --- |
| 2026-11-25 | The measurements of 0.4: T4, L4, A100 and TPU v5e | 0.13 |
| 2026-11-25 | `smoke1` (CPU): smoke test of the run tool, done | 0.00 |
| 2026-11-25 | `smoke3` (CPU): smoke test: the same run with no stop, done | 0.00 |
| 2026-11-25 | `smoke2` (CPU): smoke test: a session stopped in the run, done | 0.01 |
| 2026-11-25 | `l4-a` (L4): the run tool's test: 600 steps of 1 s, no stop (the reference), done | 0.46 |
| 2026-11-25 | `l4-b` (L4, then T4): the run tool's test; a start cut at 3 s left an L4 and a T4 with no session name, which held the account's one of each, so the run lost its session and found none (the balance's fall, the two orphans included), failed | 0.43 |
| 2026-11-25 | `l4-c` (L4): the run tool's test: the tool killed, the session stopped, a start cut at 3 s, done | 0.69 |
| 2026-11-25 | `p4-walk-256` (L4): phase 4 first small run: the neutral walk, 256 bodies, 60 updates, stopped at update 30 of 60: put_data's limits, meant per world, were given for all worlds (1,700 samples a second) | 0.13 |
| 2026-11-25 | `p4-walk-256b` (L4): phase 4 first small run: the neutral walk, 256 bodies, 60 updates, done | 0.34 |
| 2026-11-25 | `simspeed-body` (L4): phase 4: the body's step by solver settings and worlds, done | 0.22 |
| 2026-11-25 | `p4-walk-4096` (L4): phase 4: does the tracker learn one walk, 4,096 bodies, 700 updates, done | 1.37 |
| 2026-11-25 | `p4-all-1` (L4): phase 4: all 858 training clips, 123 test clips held out, 9000 updates; stopped at update 530 (69 million samples, 48,000 a second) by the owner's change of direction: the creature is not a human body (the balance fell 0.99) | 1.36 |
| 2026-11-26 | `p4h-small` (L4): phase 4 on the human: the speed of the tracker's training, 20 updates at 4096 worlds, done | 0.22 |
| 2026-11-26 | `p4h-1` (L4): phase 4 on the human: 629 training clips, 91 test clips held out, 8500 updates, failed | 2.87 |
| 2026-11-26 | `p4h-2` (L4): phase 4 on the human: 629 training clips, 91 test held out, 8500 updates; contacts sized from the model, stopped by a signal | 3.72 |
| 2026-11-26 | `p4h-3` (L4, and a T4 for 10 min): phase 4 on the human: 629 training clips, 91 test held out, 8500 updates; blown-up worlds reset (none blew up). A poll's 404 was taken for a lost session while the L4 ran on: a T4 was started and billed beside it, then stopped. Fell apart at update 980 as the two runs before; stopped at update 1033 | 2.97 |
| 2026-11-26 | `p4h-4` (L4): phase 4 on the human: 629 training clips, 91 test held out, 4000 updates; PPO's step held (KL 0.02) and collapses rolled back; past update 1,000 with no collapse, but its reward flat at 0.645 from update 600 (one epoch an update, its KL 0.034 to 0.049): stopped at update 1,110 for the rate that follows the KL | 2.25 |
| 2026-11-26 | `p4h-5` (L4): phase 4 on the human: 629 training clips, 91 test held out, 4000 updates; the rate of learning follows PPO's KL, collapses rolled back; the rate fell to 2.6e-5 and the reward stayed at 0.66 to update 1,000 (0.3% of clips followed at 500): stopped for a fixed spread of the actions | 2.80 |
| 2026-11-26 | `p4h-6` (L4): phase 4 on the human: 629 training clips, 91 test held out, 4000 updates; the actions' spread fixed at e^-2.3, the KL held to 0.05, collapses rolled back; stable, but the rate fell to 5.9e-5 and its falls a step at update 600 were 2.5% against p4h-3's 1.5%: stopped at update 690 for the bounds loss | 2.00 |
| 2026-11-26 | `p4h-7` (L4): phase 4 on the human: 629 training clips, 91 test held out, 4000 updates; p4h-3's rate (2e-4, five epochs) with the actions' means held within 1.1 and collapses rolled back; no collapse, its best at update 2,000 (32.8% of training clips and 25.3% of test clips followed for 20 s, 54 mm), flat after, done | 10.71 |
| 2026-11-26 | `p4h-8` (L4): phase 4 on the human with CeTI: 2038 clips of 100STYLE and CeTI (the fingers moved), 5000 updates; a quarter of the worlds started at their clip's first frame, the rate held to a KL of 0.1; 18.6, 22.4 and 24.6% of training clips followed for 20 s at updates 500, 1,000 and 1,500 (p4h-7 5.9, 20.3 and 28.6% of fewer clips), 47 mm: stopped at update 1,527 for the limit of a fall, its weights the start of `p4h-9` | 7.69 |
| 2026-11-26 | `p4h-9` (L4): phase 4 on the human with CeTI: 2038 clips, 3500 updates from p4h-8's weights at update 1527; a fall at 0.5 m on average (Luo et al. 2023), a quarter of the worlds started at their clip's first frame, the rate held to a KL of 0.1 from 5e-5, stopped after full-pipeline audit found 48% joint-limit violations, stale reset kinematics, finger hijacking and 42 m/s reference spikes | 1.42 |
| 2026-11-27 | `p4h-10-small` (L4): phase 4 on human3: 100-update L4 validation of audited physics/obs/PPO fixes, done | 0.80 |
| 2026-11-27 | `p4h-10` (L4): phase 4 on human3: 2038 sanitized clips, 25 active bodies, stable armature, 0% limit violations, multi-scale reward and value norm, 4000 updates, stopped | 2.26 |
| 2026-11-27 | `p4h-11` (L4): phase 4 on human3: critically damped STIFF=2.5 kv=0.04, per-dim target_kl=0.002, annealed log_std -1.6..-2.5, 12-frame lookahead + ref_vel, 4000 updates, done | 11.55 |
| 2026-11-27 | `p4h-12` (L4): phase 4 on human3 refs_clean: fine-tune from p4h-11 upd 4000 with startup-accel trim and 8x tail mining, 1200 updates, done | 4.07 |
| 2026-11-27 | `amp-walk` (L4): phase 5 step 14: AMP style prior + walk controller on human3 physics-filtered capture (1993 clips), 1500 updates, done | 3.29 |
| 2026-11-27 | `amp-walk2` (L4): phase 5 step 14: calibrated AMP walk with 200k replay buffer, logit reg, gp=10, and upright athletic style-caster prior (120 clips, 2.10 h), 1200 updates, done | 2.93 |
| 2026-11-27 | `p4h-13` (L4): phase 4 on sim-human5 (joints held to the body's ranges, cones collided as the judge measures them, 1/240 s steps with 10 ms contacts): fine-tune of p4h-12 with its last action read and its change paid for (the 7 Hz shake), the soles held where planted, the ball joints held to their cones, 1500 updates; the filtered capture with actions, servo and contact forces; training clips followed for 20 s 95.3% and test 90.0%, the shake halved, penetration 1.95 mm on average, done | 7.99 |
| 2026-11-27 | `p4h-14` (L4): phase 4 on sim-human5: fine-tune of p4h-13 with each muscle's activation (30 ms), the ball joints' weight 20, and ACCAD's clips (2300 clips, 26.3 h), 2000 updates; the filtered capture with actions, servo forces, contacts and momentum; flat from update 250 (training clips followed for 20 s 90.4% at update 1,000: 100STYLE 88.4%, CeTI 97.8%, ACCAD 55.5%; the ball joints 0.0042 rad past their ranges): stopped at update 1,151 when the retarget's faults were found (the clips it followed are to be imported again) | 5.18 |
| 2026-11-27 | `b1` (A100): the benchmark (144 clips of the new import): p4h-14's weights at update 1151, 300 updates, on an A100 to time it against the L4, done | 4.76 |
| 2026-11-27 | `b2` (L4): the benchmark: b1's weights, 200 updates with the joints' acceleration held to the clip's (weight 1000), for the tremor, stopped by a signal | 0.91 |
| 2026-11-27 | `b3` (L4): the benchmark: b1's weights, 200 updates with the actions' means held smooth in time and in place (Mysore et al. 2021, weights 10 and 10), for the tremor, done | 1.70 |
| 2026-11-27 | `b4` (L4): the benchmark, its clips low-passed at 6 Hz: b3's weights, 300 updates with the actions' means held smooth (weights 30 and 30), stopped by a signal | 0.55 |
| 2026-11-27 | `b5` (L4): the benchmark on a model whose servos damp as muscles do (0.2 s of strength): b3's weights, 300 updates, the actions smooth (10, 10), done | 2.13 |
| 2026-11-28 | `b6` (L4): the benchmark on muscles' damping: b5's weights, 400 updates, the actions smooth (30, 30), done | 2.63 |
| 2026-11-28 | `b7` (L4): the benchmark at 60 frames a second (the tracker's loop half the delay): b5's weights, 500 updates, the actions smooth (10, 10), stopped by a signal | 1.07 |
| 2026-11-28 | `b8` (L4): the benchmark at 60 frames a second: b7's weights, 400 updates, the actions smooth (30, 30), stopped by a signal | 1.40 |
| 2026-11-28 | `b9` (L4): the benchmark at 60 frames a second: b7's weights, 400 updates, the joints' speeds rewarded as DeepMimic's (6.2 on the mean), the actions smooth (10, 10), stopped by a signal | 1.29 |
| 2026-11-28 | `b10` (L4): the benchmark at 60 frames a second: b9's weights, 400 updates, the servos damping toward the clip's speed, the joints' speeds as DeepMimic's, stopped by a signal | 1.35 |
| 2026-11-28 | `b11` (L4): the benchmark at 60 frames a second, the servos damping 0.4 s of strength toward the clip's speed: b10's weights, 400 updates, stopped by a signal | 1.06 |
| 2026-11-28 | `b12` (L4): the benchmark from scratch, every fix of the night: 60 frames a second, servos damping 0.3 s of strength, the muscles' activation (30 ms), the actions smooth (10, 10), the joints' speeds as DeepMimic's, the ball joints held to their cones, 2000 updates, done | 7.81 |
| 2026-11-28 | `b13` (L4): the clean benchmark (130 clips: the first frame settled, held clips and far fits left out, landings above the floor): b12's weights, 800 updates, stopped by a signal | 0.57 |
| 2026-11-28 | `b14` (L4): the clean benchmark resampled to 60 a second on a cubic spline (130 clips): b12's weights, 800 updates, done | 3.62 |
| 2026-11-28 | `f1` (L4): the whole import, every repair of 2026-11-28 (2,061 clips at 60 a second on the spline, none with a fault), the horizon a time (3.3 s): b14's weights, 5000 updates, stopped by a signal | 0.58 |
| 2026-11-28 | `f2` (L4): the whole import, every repair of 2026-11-28 (2,061 clips at 60 a second on the spline, none with a fault), the horizon a time (3.3 s): b14's weights, 5000 updates, stopped by a signal | 4.20 |
| 2026-11-28 | `f3` (L4): the whole import from f2's 986 updates, PPO's step a quarter (KL 0.0003 a dimension, 0.02 in all, where 0.002 a dimension held the rate at its cap and 55% of samples clipped): 4000 updates, stopped by a signal | 10.54 |
| 2026-11-28 | `f4` (L4): the whole import from f3's 2867 updates, each training clip started as often as any other (by length ACCAD's 180 clips had 1.2% of the starts): 2000 updates, stopped by a signal | 3.81 |
| 2026-11-29 | `f5` (L4): the whole import with ACCAD from its markers at 120 Hz (2,066 clips): f4's weights, 2000 updates, stopped | 2.99 |
| 2026-11-29 | `r1` (L4): a test: ACCAD's runs alone (60 clips from its markers), can a tracker learn to run: f5's weights, 600 updates, done | 2.36 |
| 2026-11-29 | `r2` (L4): a test: ACCAD's runs alone with the muscles' force lengthened (1.5 times the strength, Katz): f5's weights, 600 updates, as r1, done | 2.41 |
| 2026-11-29 | `r3` (L4): a test: ACCAD's runs alone with Hill's force-velocity relation (a 0.25, the damping passive): f5's weights, 600 updates, as r1, done | 2.60 |
| 2026-11-29 | `r4` (L4): a test: ACCAD's runs alone with the servos damping toward the clip's speed (--feed-forward): f5's weights, 600 updates, as r1, done | 2.39 |
| 2026-11-29 | `r5` (L4): a test: ACCAD's runs alone, the servos damping toward the clip's speed, trained long (can a tracker learn to run): r4's weights, 3000 updates, stopped by a signal | 8.18 |
| 2026-11-29 | `a1` (L4): the nets measured: the benchmark (128 clips, ACCAD from its markers) from scratch, --arch mlp, 600 updates, done | 3.42 |
| 2026-11-29 | `a2` (L4): the nets measured: the benchmark (128 clips, ACCAD from its markers) from scratch, --arch res, 600 updates, stopped by a signal | 4.25 |
| 2026-11-29 | `a3` (L4): the nets measured: the benchmark (128 clips, ACCAD from its markers) from scratch, --arch moe, 600 updates, done | 5.38 |
| 2026-11-29 | `d1` (L4): distillation probe: f5 (1.55 M) teaches mlp 256,256,256 on the benchmark (128 clips), DAgger, 400 steps, done | 1.07 |
| 2026-11-29 | `w1` (L4): the whole import with karate, multiact and pushes (4,514 clips, 32.4 h): r5's weights (runs 60.7%), 3000 updates, stopped | 5.32 |
| 2026-11-29 | `w2` (L4): the whole import with each lost support lowered to the floor (4,517 clips): w1's weights (1052 updates, 69.4%), 2500 updates, stopped | 6.91 |
| 2026-11-29 | `k1-leaked` (L4): a karate specialist (trained on its 166 test clips too: stopped): karate's 1,190 clips alone, w2's 1474 updates (karate 28%), 1500 updates, stopped | 1.88 |
| 2026-11-30 | `k1` (L4): a karate specialist (its test clips held out): karate's 1,190 clips alone, w2's 1474 updates (karate 28%), 1500 updates, done | 6.05 |
| 2026-11-30 | `k2a` (L4): karate from k1's last checkpoint, 500 updates, as it is or reading 0.6 and 0.8 s ahead too: k2a (as it is), done | 2.15 |
| 2026-11-30 | `k2b` (L4): karate from k1's last checkpoint, 500 updates, as it is or reading 0.6 and 0.8 s ahead too: k2b --far 18,24, done | 2.43 |
| 2026-11-30 | `k3` (L4): karate long: its 1,026 training clips alone (164 test held out), k2a's end (64.7%), 3000 updates, done | 11.29 |
| 2026-11-30 | `c1` (L4): a accad specialist: its training clips alone (its test clips held out), w2's 1474 updates, 1500 updates, done | 5.85 |
| 2026-11-30 | `y1` (L4): a 100style specialist: its training clips alone (its test clips held out), w2's 1474 updates, 1500 updates, done | 6.12 |
| 2026-11-30 | `s1` (L4): one net (1024,512,256) taught by w2, k3 (karate) and y1 (100STYLE) on the whole import, DAgger, 800 steps, done | 3.09 |
| 2026-11-30 | `p1-oom` (L4): s1 played over the whole import (out of the GPU's memory at 4,096 worlds), stopped by a signal | 1.33 |
| 2026-11-30 | `p1` (L4): s1 played over the whole import, each clip to its end: each clip's result and the filtered capture, done | 1.73 |
| 2026-11-30 | `l1` (L4): a locomotion specialist: 100STYLE's and ACCAD's training clips (their test clips held out), y1's end, 1500 updates, done | 6.02 |
| 2026-11-30 | `s2` (L4): one net (1024,512,256) taught by w2, k3 (karate) and l1 (100STYLE and ACCAD) on the whole import, DAgger, 800 steps, done | 3.09 |
| 2026-12-01 | `p4-run-v2` (L4): phase 4 ACCAD runs probe: split-clamp unclamped velocity feed-forward + 1.2mm floor margin + fail-point RSI + perturb 0.04 from s2.pt, 1000 updates, done | 3.79 |
| 2026-12-01 | `p4-bench-v2` (L4): phase 4 benchmark probe: split-clamp + 1.2mm margin + rate-weight 8 + smooth 25/15 + fail-point RSI + perturb 0.08 from s2.pt, 800 updates, done | 3.63 |
| 2026-12-01 | `p4-loco-v3` (L4): phase 4 sim-new5 locomotion specialist (923 clips 100STYLE+ACCAD, split-clamp push-off, 1.2mm margin) from s2.pt with critic-warmup 40, fail-point RSI, perturb 0.05, 1500 updates, done | 6.16 |
| 2026-12-01 | `p4-all-v3` (L4): phase 4 full sim-new5 (4572 clips, fixed CeTI, split-clamp push-off, 1.2mm margin) from s2.pt with critic-warmup 40, fail-point RSI, perturb 0.04, 1500 updates, done | 6.89 |
| 2026-12-01 | `sec10c-muscle-probe` (L4): section 10c step 2: measure L4 simulator speed with Hill-type muscles vs torque servos at 4096 worlds on hound.xml, done | 0.09 |
| 2026-12-01 | `p4-loco-v4` (L4): phase 4 agile locomotion specialist on sim-new5/loco60.bin (923 clips 100STYLE+ACCAD) from s2.pt with fixed warmup guard, log-std -2.8..-3.0, rate-weight 0.8, smooth 4/4, lr 1.5e-4, no perturb, 2000 updates, stopped | 1.01 |
| 2026-12-01 | `p4-all-v4` (A100): phase 4 clean full-import sim-new5 tracker (4572 clips) from s2.pt with fixed warmup guard, log-std -2.9..-3.0, lr 1.5e-4, rate-weight 1.0, smooth 6/6, no perturb, 1500 updates on A100, stopped | 2.05 |
| 2026-12-01 | `p6-hound-flat` (L4): phase 6 step 5: muscle-driven 27-segment digitigrade hound on flat ground, energy-per-metre + Froude 0..2.6, 2000 updates, stopped | 0.30 |
| 2026-12-01 | `p6-hound-flat-v2` (L4): phase 6 step 5: muscle-driven 27-segment digitigrade hound on flat ground with torque-scaled multiplicative COT reward, Froude 0..2.6, 2000 updates, stopped | 1.09 |
| 2026-12-01 | `p4-all-v5` (A100): phase 4 clean full-import sim-new5 tracker (4572 clips) from s2.pt with total KL 0.008, 10-step actor LR ramp, fixed warmup guard, lr 1e-4, log-std -2.9..-3.0, rate-weight 1.0, smooth 6/6, 1500 updates on A100, stopped | 5.18 |
| 2026-12-01 | `p4-loco-v5` (L4): phase 4 agile locomotion specialist on sim-new5/loco60.bin (923 clips) from s2.pt with total KL 0.008, 10-step actor LR ramp, fixed warmup guard, lr 1e-4, log-std -2.8..-3.0, rate-weight 0.8, smooth 4/4, 2000 updates, stopped | 1.16 |
| 2026-12-01 | `p6-hound-flat-v3` (L4): phase 6 step 5: muscle-driven 27-segment digitigrade hound on flat ground with relaxed resting tone u=sigmoid(2a-2), multi-scale Froude velocity+progress reward, Froude 0..2.6, 2000 updates, stopped | 1.14 |
| 2026-12-01 | `p4-everyday-v1` (L4): phase 4 everyday+pushes specialist on sim-new5/everyday60.bin (2459 clips CeTI+multiact+pushes) from converged-critic t-w2.ckpt, 4x uniform RSI, total KL 0.02, smooth 4/4, 1000 updates on L4, done | 4.18 |
| 2026-12-01 | `p6-hound-flat-v4` (L4): phase 6 step 5: muscle-driven 27-segment digitigrade hound on flat ground with zero-standstill moving reward + swing clearance + relaxed muscles, Froude 0..2.6, 2000 updates, stopped | 0.99 |
| 2026-12-01 | `p4-loco-v6` (L4): phase 4 locomotion specialist on sim-new5/loco60.bin (923 clips) from converged-critic t-l1.ckpt, 4x uniform RSI, total KL 0.02, smooth 4/4, 1500 updates on L4, done | 6.88 |
| 2026-12-01 | `s3` (T4): phase 4 unified 4-teacher DAgger student s3 (1024,512,256) from t-everyday + t-k3 + t-loco + t-run on sim-new5/refs60s.bin (4572 clips, 1024 worlds x 32 horizon for safe T4 VRAM) with full-clip filtered capture, stopped | 1.79 |
| 2026-12-01 | `p6-hound-flat-v5` (T4): phase 6 step 5: muscle-driven 27-segment digitigrade hound with spinal muscle-spindle reflex + zero-standstill progress + touchdown air-time, Froude 0..2.6, 2000 updates, stopped | 2.05 |
| 2026-12-01 | `p6-hound-flat-v6` (T4): phase 6 step 5: muscle-driven 27-segment digitigrade hound with proximal-muscle-belly limb strengths (hock 37.7 Nm, knee 101 Nm, carpus 15.4 Nm) + spinal muscle-spindle reflex + capped r_air, Froude 0..2.6, 2000 updates, stopped | 0.81 |
| 2026-12-01 | `p6-hound-flat-v7` (T4): phase 6 step 5: muscle-driven 27-segment digitigrade hound with full-trunk clearance & posture (blocks nose-stand/elbow-crawl) + proximal muscle strengths + spinal stretch reflex, Froude 0..2.6, 2000 updates, stopped | 1.42 |
| 2026-12-01 | `s3b` (T4): phase 4 unified 4-teacher DAgger student s3b (1024,512,256) with streaming filtered.bin compression + distillation checkpoints on sim-new5/refs60s.bin (4572 clips, 1024 worlds x 32 horizon), failed | 0.58 |
| 2026-12-01 | `p6-hound-flat-v8` (T4): phase 6 step 5: muscle-driven 27-segment digitigrade hound with 240Hz per-substep Warp spinal stretch reflex (kp=2.0, kd=0.05, eliminates 727W->1.8W chatter) + high-Froude progress gradient, Froude 0..2.6, 2000 updates, stopped | 2.00 |
| 2026-12-01 | `s3c` (T4): phase 4 unified 4-teacher DAgger student s3c (1024,512,256) with streaming filtered.bin compression + distillation checkpoints on sim-new5/refs60s.bin (4572 clips, 1024 worlds x 32 horizon), stopped | 1.41 |
| 2026-12-01 | `human9-proto` (T4): human9-proto athletic solver v2 (batched 20x faster FK + speed/turn stratified + anti-cheat contact slide + heading goal + jerk + KL warmup, 16k steps on curated athletic 100style+accad), stopped | 0.47 |
| 2026-12-01 | `s3-ppo` (L4): phase 4 PPO polish of unified human tracker s3c (88.0% train / 82.6% test) with critic warmup 30, tight std -2.2..-2.8, sole+accel+rate+range smoothness targeting >=95% gating and <50mm segment error, stopped | 1.27 |
| 2026-12-01 | `s3-ppo2` (L4): phase 4 zero-shock PPO polish of unified human tracker s3c_init.pt on L4 (2048 worlds, lr 2e-5, kl 0.008, floor 3e-6, critic warmup 40) targeting >=95% gating and <50mm, stopped | 2.77 |
| 2026-12-01 | `s3c-filter` (L4): phase 4 fast physics-filtered capture + contact forces (filtered.bin + filtered_extra.bin) from s3c_init.pt on L4 (53 GB RAM) while s3-ppo polishes, done | 1.59 |
| 2026-12-01 | `amp-dodge-h1` (T4): phase 5 step 15 physics-filtered athletic combat human AMP dodge (193.6 MB refs_human_athletic_combat.bin: 2200 followed athletic+martial+dodge+karate+pushes clips, 2048 worlds on T4, activation-ms 30, read-last, rate 2.0, range 10.0), done | 1.52 |
| 2026-12-01 | `human10` (T4): human10 physics-filtered pure athletic human runtime solver v2 (s3c-filter 136 followed clips, 6.5 Hz Butterworth, 7000 steps with 45% full closed-loop fed_back=1.0, speed/turn stratification, 3D FK, anti-cheat contact slide 250 mm/s, heading goal, jerk smoothness), failed | 1.63 |
| 2026-12-01 | `amp-walk-h1` (L4): phase 5 step 14 physics-filtered pure athletic human AMP walk/run/sprint up to 3.0 m/s (41.9 MB refs_human_athletic_loco.bin, zero zombie/comedy clips, 4096 worlds, activation-ms 30, read-last, rate 2.0, range 10.0), done | 3.12 |
| 2026-12-01 | `p5b-cast-h1` (L4): phase 5b real-mass human spell casting with exact Newtonian recoil on L4 (4096 worlds, refs_human_athletic_combat.bin, spells.json, activation-ms 30, read-last, rate 2.0, range 10.0), done | 2.73 |
| 2026-12-01 | `amp-dodge-h2` (T4): phase 5 step 15 athletic human AMP dodge v2 with dense perpendicular flight-line clearance + hit penalty (warm-started from 96% combat style.pt, 2048 worlds on T4), done | 1.30 |
| 2026-12-01 | `p5b-parry-h1` (T4): phase 5b real-mass human spell parrying with exact Newtonian impact (warm-started from 96% combat discriminator style.pt, refs_human_athletic_combat.bin, spells.json, 2048 worlds on T4), done | 1.63 |
| 2026-12-01 | `human11` (L4): human11 anti-float ULTRA-PURE athletic human runtime solver v3 on L4 (97 pure Neutral+Rushed+ACCAD s3c clips, zero arms-out styles, GT-stance-gated slide 300 mm/s + 600x quad+L1 ground + goal 40 + 3D FK 12 + jerk 0.20 + speed/turn stratification, 7000 steps), stopped | 2.19 |
| 2026-12-01 | `amp-dodge-h3` (T4): phase 5 step 15 athletic human AMP dodge v3 with all-capsule sigmoid flight-line clearance + --fresh-policy from 96.2% combat disc + style 0.35 (2048 worlds on T4), done | 1.40 |
| 2026-12-01 | `amp-walk-h2` (L4): phase 5 step 14 ULTRA-PURE athletic human AMP walk/run/sprint v2 on L4 (97 pure Neutral+Rushed+ACCAD s3c clips, zero arms-out styles, 4-regime --balance-speed, --fresh-disc, --reset-std -1.7, style 0.55, fastest 3.0 m/s, 4096 worlds, 1000 steps), done | 2.67 |
| 2026-12-01 | `human12` (L4): human12 symmetric zero-kink anti-float ULTRA-PURE athletic human runtime solver v4 on L4 (97 pure Neutral+Rushed+ACCAD s3c clips, symmetric quadratic [0,10mm] contact band + GT-stance slide 300 mm/s + smooth ground 180 + goal 40 + 3D FK 12 + jerk 0.20 + lr 3e-4 + cosine-lr, 7000 steps), stopped | 2.47 |
| 2026-12-01 | `p5b-duel-h1` (T4): phase 5b real-mass human two-caster spell duel on T4 (exact Newtonian recoil + parry impact, warm-started from p5b-cast-h1 + p5b-parry-h1, 1024 paired worlds = 2048 bodies, 1000 steps), stopped | 1.56 |
| 2026-12-01 | `p6-human-slopes` (L4): phase 6 non-flat human locomotion on +-10 deg slopes on L4 (warm-started from Olympic amp-walk-h2 style.pt, 97 pure Neutral+Rushed+ACCAD clips, 4-regime --balance-speed, 4096 worlds, 800 steps, fastest 2.5 m/s), stopped | 0.37 |
| 2026-12-01 | `p6-human-steps` (T4): phase 6 non-flat human locomotion on procedural stairs/steps on T4 (warm-started from Olympic amp-walk-h2 style.pt, 97 pure Neutral+Rushed+ACCAD clips, 4-regime --balance-speed, 2048 worlds, 800 steps, fastest 2.0 m/s), stopped | 0.32 |

#### A new machine

- Install the command: `uv tool install google-colab-cli`. The version of 2026-11-25 is 0.8.0.
- The owner signs in to Colab one time. Then `colab usage` shows the balance.
- Before work, `colab sessions` must show no session.

### What is done in phase 0

| Part | State on 2026-11-25 |
| --- | --- |
| 0.1 The decisions of the owner | Done, and written in `docs/citations.md` |
| 0.2 The rights of each source | Done: the register |
| 0.3 The cost of a net on the CPU | Done on the Linux machine. The M4 is not measured |
| 0.4 The speed of the simulator | Done. The length of a session is not measured; 0.5 shows that a run does not depend on it |
| 0.5 The run tool | Done on 2026-11-25 |

### Done when

- `docs/citations.md` contains the two decisions. The register contains the verified rights of
  each source. (The register is done.)
- The commit message gives the time of each net size on the two machines. (Done on the Linux
  machine. The M4 is not measured.)
- The plan gives the simulator speed and the compute units in one hour for each accelerator.
  (Done: 0.4.)
- This plan gives the estimated hours and compute units for phases 4, 5 and 6. (Done as an
  estimate: 0.4. The first run of phase 4 replaces it.)
- Each line of "Done when" of 0.5 is true. (Done.)
- The owner gave a limit of compute units for the plan. (Done: 300.)

## 6. Phase 1: one declaration for each body

Done on the Linux machine on 2026-11-25, but for the M4 and one target ("What is done in phase 1",
below).

Purpose: the game states each body one time. The engine calculates all other data about the body.

### Steps

1. **Give matter a physical density** in kg/m³, as a channel of a field. Keep it apart from
   `Substance`, which states only how matter answers light. Cite the source of each value.
2. **Add the body types to the kit.** A body is a tree of segments. A segment is a field. A
   joint connects a segment to its parent. The root has six degrees of freedom.
3. **Add the joint types.** Start with four: fixed, hinge (one degree of freedom), universal
   (two) and ball (three). Each joint has its place in the parent, its axes, its range field and
   the strength of each degree of freedom.
4. **Write the range field as a function.** For a hinge it is an interval. For a ball joint it is
   a function of the swing direction and the twist. The compiler gives its gradient.
5. **Make the pose a list of degrees of freedom.** The build knows the length of the list. A
   knee has one number, so it cannot bend to the side.
6. **Write one function from a pose to the place of each segment.** All engine code uses it.
7. **Calculate the mass, the centre of mass and the inertia of each segment at build.** Integrate
   the density across the field of the segment. Make a slow sum of samples as the reference.
8. **Calculate the skin from the declaration.** The engine finds the segment of each part. The
   limits on the number of bones come from the body, not from a constant.
9. **Make the twist a degree of freedom.** The roll of a forearm is a hinge along its length.
   One general rule spreads a twist along the skin of a segment.
10. **Declare the creature one time** with the new types. Calculate its palette from its pose.
11. **Change the walk cycle to degrees of freedom** with a tool, one time. The creature must
    still walk at the end of this phase. Phase 5 removes the cycle.
12. **Declare a second body with four legs and a tail.** Draw it at rest. This shows that the
    types are not only for a humanoid.
13. **Remove the old descriptions in the same change:** the bone names, `Rig`, `RigBone` and the
    old `Pose` in the kit, `HAKURO_BONE`, `on_rig`, `CREATURE_RIG_BONES`, `PART_BONES_START`,
    `PART_BONES_END`, `SPREAD` and `TWIST_STEPS`.
14. **Declare the human body** (the owner's change of 2026-11-25): an adult man, anatomically
    sound, its skeleton, masses and ranges right before its skin looks right. A spine of several
    segments (ball joints with each level's ranges, until the chain joint of phase 6 step 1); a
    shoulder girdle of a clavicle and a scapula, so the shoulder can rise and protract; a neck of
    its own and the head; the forearm's twist; five fingers on each hand; a foot with its toes.
    Lengths and masses from published anthropometry (de Leva 1996, ANSUR II), ranges from
    published goniometry and then cut where the body's own flesh stops them, strengths from
    published maximum torques, each source in `docs/citations.md`. Checks: each group of segments
    weighs de Leva's share to 5% and the whole 73 kg to 2%; the fast mass sum agrees with the slow
    grid; each limb's centre of mass lies between de Leva's and Dempster's and its radii of
    gyration are de Leva's; each joint's numbers bend the anatomical way on each side; no joint
    in its range puts a part into another.

### Where it is

- The human (step 14, 2026-11-25): `game/world/human.wrela`. 55 segments, 112 numbers: the
  pelvis; the lumbar spine (L5 to L3, L2 to L1) and the thoracic (T12 to T7, T6 to T1); the neck
  (C7 to C1) and the head; each arm's clavicle, scapula, upper arm, forearm (the elbow's flexion
  and the forearm's twist) and hand; each hand's thumb (its metacarpal and two phalanges) and four
  fingers (three phalanges each); each leg's thigh, shank, foot (the ankle with the foot's turn and
  its inversion) and toes. Its joints are placed from ANSUR II's landmarks scaled to de Leva's
  man (1.741 m, 73.0 kg), each segment's frame from its bone and the direction of its first
  number, so every range keeps its anatomical sign (tested on each side). Its flesh is 81 round
  cones with Dempster's densities in three groups, each blended at its own width (the trunk's
  tissue 35 mm, the head and limbs 15, the fingers 6); the trunk, the neck, each shoulder girdle,
  each pectoral (sternum to humerus) and each buttock (pelvis to femur) is one tissue over its
  chain of joints (`Span`), so it bends with them and no joint of the chain counts it as a
  collision. It stands with its arms held out 30 degrees, so the flesh cuts a range only where
  the body runs into itself: 3 ranges are cut (the chin on the chest stops the neck's own flexion
  at 27.5 degrees of its 55; the arm against the trunk stops the shoulder's adduction at 32 on each
  side). Each group of segments weighs de Leva's share to 4.2% (73.1 kg in all); the fast sum and
  a slow grid of 3 mm agree to 0.3%; each limb's centre of mass lies between de Leva's and
  Dempster's (or within 4% of its length of them) and its radii of gyration across are de Leva's
  to 25% (about its own axis to 35%: a round cone is not an oval limb; the upper arm's is 14%
  under). Its skin's look is not done: the limbs' cones show their seams. Two engine faults that
  any body with many parts meets were repaired on the way: the sweep held at most 32 parts
  (`[f32; 1024]`), and the mass sum split every box inside the body down to its finest cell (now a
  box wholly inside one part, one segment and one density is weighed whole, with its own inertia:
  the creature's masses still within 1% of its slow sum).
- `lib/engine/matter/density.wrela`: `Density`, a channel apart from `Substance`.
  `lib/kit/substances/densities.wrela`: tissue and wood, each with its source.
- `lib/engine/body/`: `joint` (the four kinds, the range field and its gradient, a kind's turn
  and its inverse), `body` (`Body`, `Pose`, `Span`, and `Body::places`, the one function from a
  pose to each segment's frame), `mass` (the fast integration and the slow grid), `skin` (the
  skin from the declaration, `Cone`), `sweep` (the sweep of each joint, and `cleared`, which cuts
  a range where the body's own flesh stops it), `fit` (a damped least-squares fit of a pose to
  aims, for phase 2's retarget).
- `std::field::Skinned<S, B, P>` takes its numbers of bones and parts from the body: no
  `MAX_SKIN_BONES` or `MAX_SKIN_PARTS` (question 4: yes, an array's length can be a body's
  constant).
- The creature: `game/world/creature_segments.wrela` (written once by `tools/movement/onetime`
  from the old rig), `game/world/creature.wrela`. Its walk: `game/rules/walk.wrela`, a Fourier
  series of each of its 55 numbers, played by `lib/kit/motion/cycle.wrela`.
- The hound: `game/world/hound.wrela`, four legs and a tail of three, drawn at rest in the hole
  audit (its 16th kind).

Decisions that the steps did not give:

- The body types are in the engine (`lib/engine/body`), not the kit: the judge is in the engine
  and reads them, and the kit depends on the engine.
- A universal joint is a flex about x and then a twist about y, the segment's length: an elbow's
  bend and its forearm's roll, a knee's bend and its shin's turn. A knee is universal, not a
  hinge: the old walk turns the shin about its length up to 0.6 rad, which a hinge can't do. It
  still can't bend to the side. An ankle is a ball joint (the ankle and the joints of the foot
  below it).
- The twist of a universal joint spreads along the skin of each part on its segment alone (a
  second bone: the segment's frame with the bind pose's twist). The twist of a ball joint turns
  its segment whole.
- A range is a person's (or a dog's) from a published table, then cut where the body's own flesh
  stops it: each number moved alone from the bind pose until a part that moves with it goes 1 mm
  into a part of the segments it hangs from. One limb against another (the thighs as a leg
  crosses) is a collision, which the judge measures; it does not cut a range.
- A segment with no part of its own (each collarbone) has no mass. Phase 4 must give such a
  segment to the simulator in a form it takes.

### Checks to build in this phase

- The fast mass calculation against the slow sum of samples.
- A sweep of each joint through its range. It finds where two segments that are not neighbours
  go into each other.
- The pose function against the old palette, bone by bone, before the old code is removed.
- The mass calculation against a published table, for a test body of human form. The register
  gives the tables that have open rights.

### Done when

- Done: each body has one declaration. A search for each removed name finds nothing (the bone
  names, `Rig`, `RigBone`, the old `Pose`, `HAKURO_BONE`, `on_rig`, `CREATURE_RIG_BONES`,
  `PART_BONES_START`, `PART_BONES_END`, `SPREAD`, `TWIST_STEPS`, and `MAX_SKIN_BONES`,
  `MAX_SKIN_PARTS`, `pack_part_bones`; `humanoid.wrela`, `playback.wrela`, `gaits.wrela`,
  `rig.wrela` and `skeleton.wrela` are removed).
- Not met, by the decision above: frames 0 and 1 of SCENE 0 and SCENE 2 are the same as before
  but at the creature's outline. The old walk bends each knee to the side, which a knee of the new
  body can't: each part's ends are where the old palette put them to 5.2 mm at most (the left
  knee; 2 mm or less elsewhere but the feet and knees). By `tools/same` against a second run of
  the old build, at 1920x1080 on the Linux machine: SCENE 0 frame 0 has 185 pixels over 8/255
  (0.009%; the noise 3), frame 1 has 480 (0.023%; the noise 0); SCENE 2 frame 0 has 574 (0.028%;
  the noise 0), frame 1 1,502 (0.072%; the noise 3); each on the outline of the legs, the ears and
  the wand. The two pictures are otherwise the same. Not measured on the M4.
- Done: the mass of each segment agrees with the slow reference to 1%, but for a segment of less
  than 1% of the body, to 1% and 0.05% of the body (`creature.wrela`'s test). The creature's neck
  is a wedge of 7.6 g between the head's part and the chest's bone; grids of 3, 2 and 1 mm weigh it
  at 7.2, 8.0 and 7.4 g. Each other segment agrees to 0.5% or better (the toes at 1 mm to 0.04%).
  The creature weighs 39.6 kg (its head 16.2 kg), the hound 35.8 kg.
- Done: no two segments that are not neighbours go more than 2 mm into each other in the range
  (1 mm at most, both bodies), as `sweep` measures them (above).
- Done on the Linux machine: the time of the skin pass is not more than before (`mesh_skin`,
  SCENE 0 at 1920x1080, frames 30 to 89, the median of two runs each: 709 and 711 µs before, 709
  and 713 after). Not measured on the M4.
- Done on the Linux machine: the body with four legs builds and passes the hole audit at rest (12
  eyes at 320x180: no holes, no extras, 4 pixels off by more than a pixel).
- `tools/gate` on the Linux machine: in the commit message of this phase. Not run on the M4.

Checks that the steps asked for, and where they are: the fast mass against the slow sum
(`each_segment_weighs_what_the_slow_sum_says`); the sweep (`no_joint_in_its_range_puts_a_part_into_another`,
`no_joint_of_the_hound_puts_a_part_into_another`); the pose function against the old palette,
part end by part end, over the 119 frames of the walk (`tools/movement/onetime`'s report, run at
the change's parent: 5.2 mm at most); the mass against de Leva's table for a body of human form
(`a_human_shaped_body_turns_as_the_table_says`); and the walk in its ranges
(`the_walk_stays_in_each_joints_range`).

## 7. Phase 2: capture with clean rights

The owner's change of 2026-11-25: the capture goes onto the human (phase 1 step 14), not the
creature. "What is done" below is the import onto the creature, which stays as a test of the
types; the import onto the human repeats it with the human's maps.

Onto the human (2026-11-26, `tools/movement/capture -- human SOURCE`, then its smoothing and
ground passes): 100STYLE's 810 clips (18.28 h at the human's time, whose legs are the capture's
length) and MPI EMBM's 288 (0.37 h), no frame out of range (the worst 2.2e-7 rad). The first
import put the 5th percentile of each frame's lowest point on the floor, as the creature's did;
on the human that left a walk's stance foot 25 mm over the floor (the human's foot is longer from
its ankle to its ball than the capture's, 153 against 124 mm, so its toes dipped at push-off and
set the floor), and the judge found the walk in flight in 69% of its frames. The import now
measures every height from the capture's own floor (the height its ankles keep most, mapped to
where the body's ankle stands) and holds each sole above the floor with a one-sided aim of the
fit (`engine::body::fit::aim_floor`): the walk's lowest point is within 1.5 mm of the floor at the
median and 6.3 mm at the 5th percentile, standing within 0.7 mm; the ground pass then stands a
clip on the height its soles keep most (the densest 10 mm), a shift near 0. The mapped joints are
35 to 42 mm from the scaled capture's (the human's joints are anatomical centres: the hips' by
Bell's rule, the spine's discs, the shoulder 34.5 mm under the acromion; the capture's skeleton
puts its own elsewhere, and only the root, the hands and the feet are aimed at their places). Each spine bone of the capture sets one level of the human's spine; its scapulae and
fingers follow no bone (the fit moves a scapula as its arm's aims ask; the fingers hold their
rest, as no source has them). The import is 2.5 times as fast as at first: the fit searches only
the numbers an aim depends on (68 of the 112).

MPI EMBM's narrators sit: 239 of its 288 clips have their pelvis at 0.62 to 0.79 m (the human
stands at 0.90) and their knees bent 43 to 100 degrees, on a chair the capture does not hold.
On flat ground with no seat such a clip is not physical (on the creature too: a part of its wide
targets). The tools leave a clip out when its root's median height is under 0.9 of the body's
standing height (`bodies::seated`; no 100STYLE clip is: their lowest is 0.85 m), until a seat is
a field of the world that the judge and the simulator both have.

Purpose: each source that phase 0 permits becomes poses of our bodies.

### Steps

1. **Write the import tool in wrela.** It reads capture files and writes poses of one body. The
   bone names of a capture format stay in this tool. They do not go into the kit. Take the
   sources from the register, the sets with the mark 2 first. Read the licence file in each
   download before use.
2. **Retarget by the degrees of freedom.** Fit the pose of our body to each frame of the capture.
   Keep each pose in the range fields.
3. **Scale the time for the size of the body.** A body with shorter legs moves with a shorter
   period. Scale time by the square root of the ratio of leg lengths. This keeps the Froude
   number the same.
4. **Keep the output in a directory that git ignores.** Write a record for each clip: the source,
   the file, its hash and the credit.
5. **Divide the clips into three sets:** training, test and calibration. Keep the division in
   git as a list of names.
6. **Write a table of what the data contains:** the hours of each type of movement. This table
   shows what the solver can learn and what it cannot.

### What is done (2026-11-25)

- The import tool is `tools/movement/capture` (wrela): BVH, each source's bone names in its
  `maps`. The retarget fits each frame by `engine::body::fit` (each mapped segment turned as its
  bone turned from rest; the root, the hands and the feet at their scaled places; a number that no
  aim fixes held still; each joint put into its range at the end), scales lengths by the leg and
  time by the square root of that ratio, low-passes the result (a Gaussian of 0.8 frames at 30
  frames a second, as inverse dynamics needs: the fit's jitter from frame to frame made a clip
  played faster look *better* to the judge), and stands each clip on the ground (the 5th
  percentile of its lowest points at 0). A capture that rests in another pose than our body (its
  arms by its sides) has each such bone's rest turned to ours.
- Sources imported, onto the creature: 100STYLE (810 clips, 14.67 h, its clean frames by its
  `Frame_Cuts.csv`) and MPI EMBM (288 clips, 0.29 h: the archive figshare serves has lost its
  directory, and its local entries give 288 of its more than 1,440 clips).
- The division: `tools/movement/split` (a style of 100STYLE, or a clip of EMBM, in one set by the
  SHA-256 of its name): training 858 clips, test 123, calibration 117.
- The table of contents (`tools/movement/contents.py`), hours:

| Movement | Training | Test | Calibration | All |
| --- | --- | --- | --- | --- |
| Walk forward | 2.21 | 0.31 | 0.30 | 2.81 |
| Walk backward | 2.18 | 0.31 | 0.29 | 2.78 |
| Walk sideways | 1.54 | 0.21 | 0.20 | 1.96 |
| Run forward | 1.17 | 0.17 | 0.16 | 1.50 |
| Run backward | 1.22 | 0.18 | 0.17 | 1.57 |
| Run sideways | 0.70 | 0.10 | 0.11 | 0.91 |
| Turns | 2.21 | 0.34 | 0.30 | 2.85 |
| Stand (idle) | 0.23 | 0.03 | 0.03 | 0.29 |
| Gestures while standing (stories told) | 0.23 | 0.03 | 0.03 | 0.29 |
| All | | | | 14.96 |

  What the data can teach: walking and running in many styles, turning and standing. What it
  can't: reaching, casting, striking, crouching, falling, any movement with an object, and any
  body but a person's. Section 17's prior of style and skills is the answer to the gap.

### Done when

- Not met: each permitted source is imported. Imported: 100STYLE, MPI EMBM, CeTI-Age-Kinematics
  and (2026-11-27) ACCAD's Open Motion Project (296 clips, 29 minutes of three performers: Male 2's
  strikes, blocks, dodges and kicks are the nearest capture to a cast, a parry and a dodge; each
  performer's skeleton at rest as in its first frame of standing, its rotations all 0 no pose of a
  person; mapped joints 79 mm from the capture's at the median, its three spine bones at other
  heights than the human's and the legs' turns from standing pulling against the feet's places). Downloaded and not
  imported: CeTI-Age-Kinematics (BVH of reaches and daily tasks, 3.1 GB, in `.movement/capture`).
  Not imported, as each needs a reader this tool doesn't have yet: the FBX sets (Rocketbox, the
  sign archive, the Lanna dances), the C3D marker sets (karate, MHAD) and the CSV and Xsens sets.
- Done: each frame of each clip is in the range fields (0 of 1,616,010 frames more than 0.01 rad
  out).
- Done: the mean distance between the mapped joints of the capture (scaled) and of our body:
  100STYLE 42.3 mm, MPI EMBM 38.5 mm.

The lines as they were written:

- Each permitted source is imported. The table of contents is in the commit message.
- Each frame of each clip is in the range fields. If a frame is not, find the cause: the range,
  the retarget or the capture.
- The mean distance between the joints of the capture and of our body is in the commit message,
  for each source.

## 8. Phase 3: the judge of movement

The owner's change of 2026-11-25: the calibration is done again on the human's capture, and the
old and the new targets are reported side by side. The creature's targets were wide because
capture on the creature is not physical (a 16 kg head on short legs); the human's must be much
tighter.

Done on 2026-11-26 (`tools/movement/judge -- human calibrate`, the Linux machine): 89 calibration
clips of 100STYLE judged with their 13 damaged copies each; MPI EMBM's 28 calibration clips all
sit (left out: `bodies::seated`). Its own statistics are the human's training clips' (100STYLE's
alone: MPI EMBM's training clips sit too). The capture is preferred in 1,107 of 1,157 pairs
(95.7%; on the creature 95.4%). The targets, the clean clips' 95th percentile or a floor:

| Measure | Creature (2026-11-25) | Human (2026-11-26) | Change |
| --- | --- | --- | --- |
| Root residual (share of the weight) | 0.923 | 0.434 | -53% |
| Torque past strength (share) | 1.735 | 0.895 | -48% |
| Slide in contact (mm/s) | 984 | 1,220 | +24% |
| Penetration (mm) | 2 (floor) | 2.58 | +29% |
| Float (mm) | 40.9 | 32.2 | -21% |
| Out of range (rad) | 0.01 (floor) | 0.01 (floor) | 0 |
| Distance from capture | 4.79 | 2.32 | -51% |
| Goal error (m/s) | 0.320 | 0.412 | +29% |

The residual, the torque, the distance and the float are much tighter. The slide and the goal
error are wider: the import holds each sole above the floor but lets it slide along it where the
capture's foot (another skeleton's) slides, and a run's landings slide most (100STYLE's
`Neutral_FR`: 1,089 mm/s, its walk 207). Holding a sole where it was in the frame before (a
friction of the fit) made both worse (the walk's slide 408 mm/s, its mapped joints 79 mm from the
capture's instead of 42): not kept. The tracker of phase 4 makes the slide physical. Per kind:
slid 267 of 267, noisy 267 of 267, raised 267 of 267, faster 232 of 267, still 74 of 89; worse
with more damage in 89 of 89 clips for slid and noisy, 76 for faster, 70 for raised.

With CeTI (2026-11-26, 334 calibration clips: 89 of 100STYLE, 245 of CeTI): each source has its
own statistics (`refs_for`: a movement's distance from capture is from the training clips of its
own source, a source with none the pooled), and each target is the largest of the sources' 95th
percentiles, so a clean clip of each kind of movement passes. They are 100STYLE's (the table
above): CeTI's tasks of each day are slower, its percentiles a third to a half lower (the
residual 0.239, the torque 0.439, the slide 774 mm/s, the distance 0.455, the goal error 0.255).
A movement's score is now the length of its measures in units of their targets, not their sum:
with the sum, a body that stands still beat a fast run (still, the physics measures are 0, though
the goal error is 2.5 targets), and the capture won 4,097 of 4,342 pairs (94.4%; the still body
187 of 334). With the length it wins 4,153 (95.6%): slid 1,002 of 1,002, noisy 1,002, raised 996,
faster 833, still 320 of 334.

The laws of movement on the human (`laws-calibrate`, 27 s for 7,178 s of clean movement): noise
of 0.02, 0.05 and 0.1 rad puts 30, 78 and 102 of 117 clips outside the power law's band (0.019
to 0.219) and 30, 74 and 77 of 78 outside the turn order's (0.34 to 0.73); the standing laws' bands
are 3.4 to 25.8 mm of sway and 0.05 to 0.79 of the chest's power outside breath, a body that
does not move outside both in 39 of 39.

Purpose: a number says if a movement is correct and if it looks alive. No agent decides this by
eye.

The judge is in `lib/engine/judge`. It works for all bodies. It reads a sequence of poses, the
body declaration and the field of the world.

### What the judge measures

| Measure | Unit | Meaning |
| --- | --- | --- |
| Root residual | Share of the weight of the body | The movement needs a force that the world does not give |
| Torque above strength | Share of the strength | A joint is stronger than it can be |
| Slide in contact | mm/s | A part that touches the world moves along it |
| Penetration and float | mm | A part is in the world, or above it when it carries weight |
| Range | Value of the range field | A joint is out of its range |
| Goal error | mm and ticks | The body did not do the goal, or did it at the wrong tick |
| Gait numbers | No unit | The duty factor and the stride length against the speed, and the energy for each metre |
| Distance from capture | No unit | How far the statistics of the movement are from those of the capture |
| Response | ms | The time from a change of goal to the change of movement |
| Laws of movement | Each its own | How far a movement is from what published movement science says of people: a reach's speed against the minimum-jerk profile, the two-thirds power law of curved paths, Fitts' law of movement time, the order of a turn (head, then trunk, then pelvis), a response of 150 to 250 ms, the shift of weight before an arm is raised, and the sway and the breath of standing |

Where an action has no capture (a cast, a parry, a dodge), its distance from capture is replaced by
its distance from the laws of movement. They need no capture and carry no licence.

### Steps

1. **Write inverse dynamics on the CPU.** It gives the torque of each joint and the force at the
   root for a sequence of poses.
2. **Find the contact forces.** A part touches the world if its distance to the field of the
   world is near zero. Find the forces that make the root residual smallest. A contact can only
   push, and its force stays in the friction cone. Limit the number of steps of this search.
3. **Write each measure of the table.**
4. **Compare the judge with measured forces.** Use a source of the register that has force
   plates. Calculate the ground force of each step with the judge. Compare it with the measured
   force.
5. **Make the calibration set** from the calibration clips of phase 2. Add damaged copies of each
   clip: a faster time, a slide of the root, noise on the joints, a root that is too high and a
   body that does not move.
6. **Calibrate.** The judge must give a better result to each clip than to its damaged copies.
   More damage must give a worse result.
7. **Set the final value of each target** in this plan from the calibration.
8. **Add the judge to `tools/gate`** and its limits to `tools/gate.json`.
9. **Write a film of a movement to a file.** It shows one body from the side and from the front,
   with its contacts and its root residual drawn. Open no window. Phase 5 uses this for the one
   review by the owner.

10. **Measure the laws of movement** (`lib/engine/judge/laws.wrela`), each with a check that
    gives a number: a movement made to keep the law and one made to break it. Calibrate them as
    the other measures: on the calibration clips where an action has them (standing, turns,
    curved paths of the hands), and on movements made by the solver where capture has none
    (reaches, the shift of weight before a raised arm, responses).

The calibration needs no person. Thus the judge can be wrong in a way that only an eye finds. The
review in phase 5 is the check of that.

### What is done (2026-11-25)

- The judge: `lib/engine/judge/movement.wrela` (inverse dynamics, the contact forces by projected
  coordinate descent in a fixed number of sweeps, a sliding point's force weighed down, the
  measures of the table), `lib/engine/judge/laws.wrela` (the laws of movement), and its tool
  `tools/movement/judge` (`calibrate`, `one`, `laws`, `walk`, `ranges`, `contacts`, `dump`).
- Against force plates (`tools/movement/forces`, Moore et al. 2015, a body sized from each
  person's markers and de Leva's shares, markers low-passed): the judge's vertical force is off by
  3.1, 3.9, 6.3 and 7.9% of the weight on average (four trials of three people; along the ground
  4.2 to 8.7%).
- Against the simulator (phase 4 step 3, here because the judge is its subject): joint moments
  agree with MuJoCo's inverse dynamics to 0.08% (median) and 2.9% (95th percentile).
- The calibration (`tools/movement/judge -- calibrate`): 117 calibration clips (89 of 100STYLE,
  28 of MPI EMBM), each with 13 damaged copies. Each movement's distance from capture is from the
  training clips of its own source. The judge prefers the capture in 1,451 of 1,521 pairs
  (95.4%): slid 351 of 351, noisy 351 of 351, raised 350 of 351, faster 291 of 351, still 108 of
  117. The mean score (each measure over its target, summed) rises with each kind's damage:
  clean 2.14; faster 2.62, 3.36, 5.21; slid 2.63, 3.74, 5.73; noisy 15.1, 37.3, 73.8; raised 3.70,
  4.07, 4.99; still 4.31.
- The targets (the clean clips' 95th percentile, or a floor): root residual 0.92 of the weight,
  torque past strength 1.74 (a share of the strength), slide 984 mm/s, penetration 2 mm (floor),
  float 41 mm, out of range 0.01 rad (floor), distance from capture 4.79, goal error 0.32 m/s.
  They are wide: retargeted capture on the creature is not physical (a 16 kg head on short
  legs). The filtered capture of phase 4 is physical by construction; calibrate again on it.
- The film: `tools/movement/film` (side and front, contacts and the root residual drawn, on the
  CPU, no window).
- The gate: `tools/gate`'s step `movement` (the walk carried: its residual, torque, slide and
  penetration held to `tools/gate.json`; played in place, its slide must stay over 500 mm/s).

### Done when

- The ground force that the judge calculates agrees with the measured force. The mean error is
  not more than 10% of the weight of the body (first value).
- The judge gives the better result to the capture in not less than 95% of the pairs of a clip
  and a damaged copy (first value).
- The result gets worse with more damage, for each type of damage.
- The walk cycle of today, played in place on a body that moves, fails the slide measure.
- The body that does not move fails the goal error and the distance from capture.
- The judge measures one body for one second of movement in less than 50 ms on the two machines
  (first value).
- Each target in phases 4 to 6 has its final value.

State on 2026-11-25, on the Linux machine: the ground force, done (3.1 to 7.9%); the pairs, done
(95.4%); worse with more damage, done (on the mean score of each kind; per clip, 79% of clips
for faster and raised, 100% for slid and noisy); the walk in place fails slide, done (1,174 mm/s
against 984); the body that does not move fails the distance from capture on 78 of 78 moving
clips and the goal error on 71 (it can't be told from standing capture, which is right); the
judge's time, done (5.4 ms for a second of movement; the M4 not measured); the targets of phases
4 to 6: the judge's limits are the calibration's targets above, and phase 4's are kept (95% of
clips, 50 mm), which the first run of one walk met (43.8 mm, no fall).

The laws of movement, calibrated (`tools/movement/judge -- laws-calibrate`, the 117 calibration
clips, each with seven damaged copies; 14.3 s for 5,760 s of clean movement and its copies). Each
law's band is the clean clips' 5th to 95th percentile; a movement outside a band breaks that law
as capture does not:

| Law | Clean clips | Band | Noisy 0.02 / 0.05 / 0.1 rad outside | Faster 1.25 / 1.5 / 2 outside | Still outside |
| --- | --- | --- | --- | --- | --- |
| The hands' paths: \|power-law exponent + 1/3\| | 102 | 0.017 to 0.188 | 27 / 32 / 84 of 117 | 16 / 18 / 14 of about 100 | (no path) |
| Turns: share not head, trunk, pelvis | 78 | 0.27 to 0.72 | 7 / 39 / 73 of 78 | 12 / 5 / 11 of 78 | (no turn) |
| Standing: sway (mm RMS) | 39 | 2.9 to 20.9 | 3 / 13 / 39 of 39 | 4 / 3 / 3 of 39 | 39 of 39 |
| Standing: chest power outside breath | 39 | 0.12 to 0.79 | 4 / 8 / 14 of 39 | 8 / 9 / 16 of 39 | 39 of 39 |

Noise breaks each law more with more of it, and a body that does not move breaks standing every
time. A faster clip keeps the power law, as it must: the exponent does not change when time is
scaled. In this capture the order of a turn is weak (a median of 54% of turns are not head, then
trunk, then pelvis, by onsets of 0.1 rad), so its band is wide; the responses, reaches and the
shift of weight before a raised arm have no capture to calibrate on and wait for the solver's
movements (step 10).

## 9. Phase 4: the tracker

Purpose: a net moves our body in the simulator so that the body follows each capture. Physics
removes the faults of the retarget: slide, penetration and forces that cannot occur.

### Steps

1. **Write the export tool in wrela.** It writes the model of a body for the simulator from the
   body declaration. No person and no script writes the model by hand.
2. **Compare the two models.** The mass and the inertia of each segment in the simulator must
   agree with the engine.
3. **Compare the judge with the simulator.** Calculate inverse dynamics for three clips with
   each. This makes the simulator the slow reference for the judge.
4. **Write the training script.** It obeys the rules for Colab in section 3. The run tool of
   0.5 starts it, on an L4.
5. **Do the first run at a small size:** one clip, the walk, with 256 bodies. Read the times.
6. **Train the tracker.** The tracker reads the state of the body and the next poses of the
   capture. It gives a target for each degree of freedom. The reward is how near the body stays
   to the capture. A run stops a body that falls.
7. **Increase the set of clips** in steps. Find the clips that the tracker cannot follow. Give
   them more of the training run.
8. **Write the filtered capture.** For each clip, record the movement of the body in the
   simulator, with the contacts.
9. **Add the rows to `docs/citations.md`:** the simulator, the training library and the methods.

### What is done (2026-11-25)

- The export: `tools/movement/export` (wrela) writes the model of the creature from its
  declaration (each segment's inertial as the engine weighs it, a collarbone's 0 kg as 1 g, each
  ball joint three hinges with its narrowest range's axis in the middle, servos held to each
  joint's strength) and each clip's states.
- The two models agree (`tools/movement/check_model.py`): each mass and inertia to 0.00000%;
  each segment's place to 0.02 mm and turn to 0.74 mrad from its clip's states.
- The training script: `tools/movement/track.py` (PPO with reference state initialisation, early
  termination and a reward on all segments' places), started by the run tool; it ends by playing
  every clip to its end and writes the filtered capture (`filtered.bin`) and the weights.
- The simulator's speed for this body on the L4 (`tools/movement/sim_speed_body.py`): with steps
  of 1/120 s, 4 a frame, Newton with 10 iterations, about 95,000 frames a second at 4,096 worlds
  (51,000 with steps of 1/240 s; 50 iterations no faster than 10).
- The first small run (step 5): the walk, 256 bodies, 4,800 samples a second. With 4,096 bodies:
  45,000 samples a second, and in 92 million samples (34 minutes, 1.37 units) the tracker followed
  the walk for its whole evaluation (20 s) with no fall, its segments 43.8 mm from the clip on
  average.
- The estimate of 0.4 again, from the measured rate: 45,000 samples a second is 162 million an
  hour of an L4; phase 4's 5 to 20 thousand million samples are 31 to 123 hours, 72 to 287 units.
  More than the limit allows at its high end: rule 9 for Colab. The first long run is held to 20
  units and its curve decides the next.

### On the human (2026-11-26)

- The export of the human (`tools/movement/export -- human training test`, `.movement/sim-human`):
  720 clips of the training and test sets (16.3 h; the seated left out), 30 segments that no clip
  moves (the fingers) welded to their parents and their parts kept from colliding: qpos 69. The
  model agrees with the engine: every mass and inertia exactly, the segments' places to 0.002 mm
  and turns to 0.74 mrad; the judge's joint moments against MuJoCo's inverse dynamics to 0.06,
  0.22 and 0.04% at the median on a walk, a run and a turn (1.41, 3.72 and 1.42% at the 95th
  percentile).
- The tracker's speed on the L4 for the human: about 35,000 samples a second at 4,096 bodies
  (`p4h-small`, 0.22 units).
- The first long run (`p4h-1`) learned to update 980 (reward 0.77, falls 0.4% a step) and then
  fell apart: each world held 32 contacts and 160 constraint rows, sized for the creature's 18
  parts, and with the human's 81 the simulator dropped contacts. Its job ended there, and its
  resume from the checkpoint failed on a generator's state put on the GPU (2.87 units). The
  budgets now come from the model (two contacts a colliding part, four rows a contact and a row
  a joint) and a welded segment's parts do not collide; `p4h-2` runs the same training again.
- `p4h-2` fell apart at the same update (990, reward 0.77 to 0.42; 3.59 units). A world whose
  simulation blows up (a number not finite, or a speed past 200) now starts again with no reward
  and stays out of the observations' running mean and spread, and an update whose loss is not
  finite is skipped; `p4h-3` (8,500 updates) counts both in its log.
- `p4h-3` fell apart at the same place with no world blown up (reward 0.78 at update 960, 0.68 at
  980, 0.42 at 1,020; falls a step from 0.4% to 24%): the cause is the training's own step, not
  the simulator. The tracker now keeps PPO's step small and recovers from a collapse: no epoch
  after one whose mean KL passed 0.02, the actor's and the critic's gradients clipped apart, the
  actions' spread not below e^-3, the weights of the last good update (each 25 updates) brought
  back with half the rate of learning when the mean reward of 5 updates falls under 85% of the
  best, and the best tracker by evaluation kept and used for the filtered capture; its log gives
  the KL, the share clipped, the value loss, the epochs and the spread. The filtered capture was
  recorded at half precision (16 mm steps of a root 30 m out): now at full.
- Held so, the step was too small: `p4h-4` (one epoch an update, its KL 0.034 to 0.049 at the
  rate of 2e-4) stayed at a reward of 0.645 from update 600 to 1,110, and `p4h-5` (the rate down
  by 1.5 after an update past a KL of 0.02, to 2.6e-5) at 0.66 to update 1,000; `p4h-3`, unheld,
  was at 0.78. What changes over a run is the learned spread of the actions (a log of -1.6 at the
  start, -2.1 at `p4h-3`'s collapse): a KL grows as the square of the spread's inverse, so the
  same rate makes a larger step late in the run. `p4h-6` fixes the spread (a log of -2.3, as the
  trackers of this family do) and holds the KL to 0.05: stable, but slower than `p4h-3` (falls a
  step at update 600 2.5% against 1.5%).
- The cause of the collapse: the actions' means. `p4h-3`'s net after its collapse had 23.5% of
  its means past 1 (the servos take the actions clamped to 1) and 12.6% past 2, the most 6.05;
  `p4h-6`'s at update 611 at most 0.99. A mean past the clamp changes nothing the simulator does,
  while the likelihood's gradient can push it on, and the net loses its control. A bounds loss
  now holds each mean within 1.1 (weight 0.01, as rl_games does), and the log gives the share of
  means past 1; `p4h-7` runs `p4h-3`'s rate (2e-4, five epochs, no KL target) with it.
- `p4h-7` ran its 4,000 updates with no collapse (10.71 units): its reward 0.80 at update 1,000
  and 0.77 after, its best evaluation at update 2,000 (32.8% of the training clips followed for
  their first 20 s, 25.3% of the test clips, 54 mm) and flat to the end, while its KL grew from
  0.04 to 0.3 to 1.0 with 80% of samples clipped (a fixed rate's step too large late in a run).
  Every clip played from its start to its end: 23.2% of the training clips followed, 17.6% of
  the test; of the 558 that fell, 275 fell in their first second, 496 in their first 20 s. A
  clip of 100STYLE starts from standing and sets off into its style's gait, and a world started
  at a random frame starts at a clip's first frame once in 2,400: the tracker never learned to
  set off. `p4h-8` starts a quarter of its worlds at their clip's first frame, holds its rate to
  a KL of 0.1, and trains on CeTI's clips too (2,038 clips, 25.9 h; CeTI moves the fingers, so
  its model moves 35 segments, not 25).
- `p4h-8` followed 18.6% of its 1,898 training clips for 20 s at update 500 (`p4h-7` 5.9% of
  629), 22.4% at 1,000 and 24.6% at 1,500, its segments 47 mm from their places; its falls a step
  0.42% (one in 240 frames, where 95% of clips followed for 600 frames needs one in about 12,000).
  What ends a clip is not a fall: at the frame before each of `p4h-7`'s 558 (its filtered capture
  against the clips, the simulator's kinematics here) the body stood (its root 0.86 m up against
  the clip's 0.88 at the median, none under 0.6 of it) and had drifted, its root 0.185 m from the
  clip's (the larger part in 68% of them) and its pose about the root 0.153 m from the clip's, to
  the limit of 0.25 m on average (or any segment 0.5 m away). Luo et al. 2023 end a body, and
  count a failure, at 0.5 m on average; the tracker now does the same (`--fall-mean`, the plan's
  50 mm on average holds it near the clip), and `p4h-9` goes on from `p4h-8`'s weights at update
  1,527 (`--init`).
- Why the tracker loses a clip (`tools/movement/falls.py`, 2026-11-27, on `p4h-13`'s 113 falls
  of 2,038 clips): 45 are in the clip's first second, and of those 47% start with the centre of
  mass more than 3 cm outside what holds it up (6.4% of the clips it followed) and 36% more than
  10 mm in the floor (5.6%). The cause is before the tracker, in the capture's fit (phase 2):
  - started each frame from the frame before and given four steps, its root trailed a fast
    capture (CeTI's fast walk, task w04: by up to 0.9 m, the feet held back and the body laid out
    forward; its 32 clips 450 mm from their capture on average), and its first frame, started from
    the body at rest, kept a wrong basin for the whole clip (100STYLE's crouched styles, Crouched,
    Dinosaur, Sweep, Chicken and HandsBetweenLegs, stood with straight knees leaning 0.3 to 0.45 m
    past their ankles where the capture has bent knees and its hips behind its heels). The mean
    of 42 mm hid them: 61 of 810 clips of 100STYLE were more than 100 mm from their capture and
    103 of 1,563 of CeTI more than 150 mm;
  - the fit now starts each frame with its root where the capture has its pelvis and its legs
    turned as their bones are (and in the first frame every mapped segment), aims an arm's places
    from the body's own shoulder scaled by the arms' lengths (a performer's spine is not the
    body's: CeTI's neck is 68 cm over its hips, the body's 59), holds an upper arm to its bone's
    turn lightly (its roll about itself is the hand's to set) and takes each bone's direction at
    rest as it is (a difference under 20 degrees was left out). On six clips: the fast walk's
    feet 26 mm from the capture's, the crouched run 44 mm on average (64), ACCAD's jab's hands 7
    and 15 mm from their places (140) and its walk's 11 and 12 (70). The fast walk's arms are
    still off (its hands 0.16 and 0.38 m from their places: not yet found why);
  - every source is imported again with it (2026-11-27), and the tracker's references, the
    judge's calibration and the solver's poses follow from that import. `p4h-14` (the muscles'
    activation, ACCAD's clips), flat from its update 250 on the clips of the import before
    (training 90.4% followed for 20 s, ACCAD 55.5%), was stopped at update 1,151 (5.18 units).
- The rule of speed (2026-11-27): each gate ran on every clip (2,600 clips, 26 h of movement), so
  each fault cost half a day to find (an import 4 h, a run of the tracker 4 to 5 h, the check 1 h).
  Every gate now runs first on a fixed benchmark (`tools/movement/split/benchmark`: 148 clips, 116
  of training and 32 of test, the hard ones put in) and the whole sets only confirm what it
  passes: its import 19 minutes (`tools/movement/import-clips`), its export 14 s, the check of its
  references 20 s (`tools/movement/refs_check.py`: in the floor, unbalanced, far from the capture,
  before any training), a run of the tracker of 200 to 300 updates 20 to 40 minutes on the L4 (the
  A100: 1.7 times the samples a second at 3.5 times the units an hour), the phase's check 82 s.
  The tracker's evaluations give the check's measures as it trains (tremor, the power at 4 to
  7.5 Hz, the clips in the range's target), the training and test clips in one pass.
- What the benchmark found, in a night: the capture now stands each frame on the floor its stance
  keeps within a second (one height a clip left a third of ACCAD's clips starting 10 to 50 mm in
  it); it low-passes each clip at the judge's 6 Hz with the judge's filter (a Gaussian of 0.8
  frames left 4.0 to 4.6% of the joints' speed's power above 6 Hz, a quarter to two fifths of the
  clips past the tremor's target before any tracker); the filtered capture's poses are put into
  the body's ranges as they are read back (the clips in range's target 4% to 100%); and the shake
  was not gone but slowed under the 6 Hz line. The actions' means held smooth (`--smooth-time`,
  `--smooth-place`, Mysore et al. 2021) took the tremor above 6 Hz from 18.4 to 11.0% in 200
  updates (`b3`; the acceleration's reward, `b2`, 14.0% in 150 and its segments 11 mm further), but
  `b3`'s knees kept two thirds of their speed's power at 4.5 to 7.5 Hz (its clips 6%): a servo's
  damping of 0.04 of its stiffness, critical for a shank that swings, was an eighth of critical
  for a knee that holds the body up. The servos now damp as muscles do (`MUSCLE_DAMPING`, Hill
  1938: 0.2 s times the strength, twice before); the same net untrained for it rang a fifth as
  much (15.5% of its power at 4.5 to 7.5 Hz from 48.9%). `b5` trains on it.
- The shake, followed down (2026-11-28, `b5` to `b11` on the benchmark, 1 to 2.6 units each):
  each fix that softened the tracker moved the shake lower without ending it (7 Hz, 5.5 Hz at
  0.2 s of damping and smoothed actions, 3.5 Hz at 60 frames a second), under every band the
  measures held; the tracker's evaluations now give the body's joints' speed above 2 Hz against
  its clip's (`excess_speed`), which sees it at any frequency. What shakes is the body bouncing
  on its legs: the root's height's speed above 2 Hz 1 to 2.2 times its clip's while along the
  ground it follows its clip's spectrum, the net's own commands a third to two fifths of their
  power at 3 to 4.5 Hz (the joints' angles 3 to 6%). Tried, each on the benchmark: the actions
  smoothed harder (the shake under the clips' own level, `b6`: tremor in target for 72% of
  clips, its physics better than the capture's in each measure, but 65% of training clips
  followed to the end and 34% of test); 60 frames a second (`b7`: training clips followed for
  20 s 82% where 30 a second had 73%, the shake at 3.5 Hz); DeepMimic's reward on the joints'
  speeds (a hundred times the old, `b9`: the joints' speed 1.67 to 1.62 times the clip's); the
  servos damping toward the clip's speed (`b10`: no gain); a damped contact (no change on the
  CPU); 0.4 s of damping (`b11`: the joints' speed 1.42 times, its balance lost, 30% followed).
  Each fine-tune began from weights that learned to bounce on soft knees: `b12` trains from
  scratch with them all, at 0.3 s of damping: no bounce (the joints' speed above 2 Hz 0.72 to
  0.90 times the clip's), training clips followed for 20 s 18, 33, 46, 60, 61, 59, 66, 74% at 250
  to 2,000 updates (test 13, 13, 28, 31, 28, -, 34, 38%; 100STYLE's and CeTI's training clips
  89%, ACCAD's 39%), still rising. Its filtered capture against the check (`judge -- human
  check`, the benchmark): 76 of 108 training clips and 11 of 30 test followed to their end; the
  root's residual (0.015 of the weight against the capture's 0.085), torque (0.029 of strength
  against 0.051), slide (176 against 313 mm/s), float (0.5 against 12.2 mm) and range better than
  the capture's; penetration 2.74 mm on average (64% of clips in target, the capture 0.52: the
  contact's softness, 0.01 s, at its least for a step of 1/240 s), distance and goal error
  (24% in target: 55 of 144 clips cut at a fall) and tremor (4.5% of the power above 6 Hz on
  average, 69% in target) fail. Its weights on the benchmark's clips cleaned (below): 76.2% of
  training clips and 44.8% of test followed for 20 s; resampled to 60 a second on a spline,
  78.2% and 48.3%. `b14`, 800 updates more on them: 74.3% and 41.4%, its segments 56 mm from
  their clip's where they were 65 (each count a few of 101 and 29 clips: the benchmark is too
  small to tell such changes apart; the whole set next).
- The whole import again with each repair (2026-11-28: 2,669 clips, none failed, in 5.3 h on 10
  helpers, the fit 1.75 times as fast as it was): the export keeps 2,062 (505 held up by what
  the simulator has not, or fitted far from their capture), packed at 60 a second on the spline
  2,061 clips, 24.5 h (49.0 written then: the packer counted 60 a second's frames at 30); the clips' check finds no fault in any (100STYLE 716, ACCAD 200, CeTI
  1,145), where it found one in 11.8, 41.6 and 9.3% of each source's that morning.
- The tracker on the whole import (`f2`, from `b14`'s weights): training clips followed for 20 s
  67.0, 76.4, 76.1% at 0, 500, 1,000 updates (test 49.0, 60.8, 62.7%), its reward flat after 500:
  PPO's step was too large (its KL target 0.002 a dimension, 0.12 over 62 actions, held the
  rate at its cap and 55% of the samples past the clip). At 0.0003 a dimension (`f3`, from
  `f2`'s weights): 26% clipped, the rate 1.3e-4, and 77.2 to 84.8% of training clips and 61.4
  to 71.9% of test followed in 500 updates (CeTI's 91 and 93%, 100STYLE's 82 and 63%, ACCAD's 53
  and 65%), the segments 79 to 68 mm from the clip's.
- ACCAD, the source the tracker fails (2026-11-28): with each clip started as often as any other
  (`f4`, from `f3`'s 2,867 updates; by length ACCAD's 180 training clips, 4 s each, had 1.2% of
  the starts) the whole import's training clips followed rose 88.4 to 90.1% (CeTI 95%, 100STYLE
  90%) and ACCAD's 59 to 60%: not its share of practice. Its falls are drift past 0.5 m (the
  root 0.3 to 0.6 m from the clip's), not a joint too slow (the body's fastest joint 9.4 rad/s
  where the clip's 10.5 in the second before a fall, its servos at their limit 1.4% of it). The
  judge finds what its clips ask of the root that no contact gives: ACCAD's median 0.17 of the
  weight (fallen 0.33, followed 0.08), 100STYLE's 0.053, CeTI's 0.056, and ACCAD floats 26 mm
  where the movement needs holding up (others 0). In flight its clips' centre of mass falls at
  8.5 m/s2 (a quarter of them 6.1 or less), 100STYLE's hops at 9.8: ACCAD's BVH files are 30
  frames a second (a run's flight 3 frames) and our poses 30 a second whatever the capture's
  rate. ACCAD's own markers (C3D, 41 a performer, 120 Hz, the whole takes: 6.9 s where the BVH
  keeps 1.5) put the actor's centre of mass at 9.8 to 11.1 m/s2 in a run's flights (Dempster's
  segments), and the capture's smoothing at 6 Hz bends them to 12.2 to 13.6 (10 Hz: 10.3 to 12.0;
  15 Hz: 9.7 to 11.2). Next: ACCAD from its markers at 120 Hz, poses at the capture's own rate,
  and the smoothing's cutoff where the faster capture lets it (a run's content reaches past
  6 Hz). Fewer steps of smoothing raised the residual on the BVH (6 Hz 0.43, 10 Hz 0.64, none 0.82
  on 8 runs: the fit's jitter at 30 a second), so the cutoff is set on the faster capture.
  Done (2026-11-29): ACCAD's takes solved from their markers (`tools/movement/accad_c3d.py`: 285
  of 295, the BVH skeleton 4.8 mm from its markers on the median), its poses at 120 a second, each
  between the capture's frames. Its runs at 60 a second: the centre of mass's speed swings 0.12
  m/s about its mean (the 30 Hz BVH's 0.25, the actor's markers 0.11 to 0.16), the grip asked at
  the 95th percentile 0.68 of the floor's friction (1.00); 10 Hz of smoothing left 0.15 and 1.09,
  so 6 Hz it stays. The judge measures every clip at 30 a second (each 2nd or 4th pose of one at
  60 or 120: a second difference over a 120th of a second read sixteen times the fit's jitter);
  so judged, 8 runs and skips ask 0.27 of the weight of the root from nothing (0.43 from the BVH)
  and float 38 mm (48), and 4 walks 0.17 (0.10), their feet sliding 418 mm/s (314): the solve
  holds a foot's pitch in stance less than ACCAD's own did. The whole import with them: 2,066
  clips, none with a fault.
  Trained on (`f5`, from `f4`'s weights): ACCAD's training clips followed 53 to 54% (59 to 60%
  from the BVH), the rest as before (CeTI 96%, 100STYLE 90%). By its kinds (f5's weights, 185
  clips): walks 44 of 52, strikes and blocks 26 of 30, stances 9 of 12, its general 16 of 23,
  kicks 2 of 12, runs 4 of 56: the body does not run, and CeTI and 100STYLE have no running.
  A tracker of the runs alone (60 clips, 600 updates from `f5`'s weights) followed 12.5% of them
  four ways: as it is (`r1`), its servos' force to 1.5 times their strength while a muscle is
  lengthened (`r2`, Katz), Hill's relation with the damping a passive 0.02 s (`r3`: the shake
  back, tremor 0.21, the joints' speed above 2 Hz 1.43 times the clips'; 5.4%), and the servos
  damping toward the clip's speed (`r4`, `--feed-forward`), and the feet's torsional friction
  changed nothing on the CPU. In `r1` the knees reach 6.6 rad/s (95th percentile) where the runs
  ask 9.3, and the body is in the air 2% of the frames where the clips are 19%; in `r4` 9.7 rad/s
  against 9.4 and 7% against 22%: its servos let it run and its net does not. `r5`: the runs alone
  for 3,000 updates from `r4`, to see whether a net learns to run with the samples it is given
  (79 million over 56 clips in 600 updates, a single clip's tracker commonly tens of millions).
  It did: 12.5% of the runs followed at the start, 60.7% at 2,250 updates. The servos damping
  toward the clip's speed is now the tracker's only way (its flag is gone).
- The nets measured (2026-11-29, the benchmark of 128 clips from scratch, 600 updates each, one
  L4): the stack of 1024, 512, 256 (`a1`, 1.55 M weights, 22,370 samples a second) followed 15,
  19, 20, 21% of its training clips at 150, 300, 450, 600 updates and 10.7% of its test clips;
  the residual net (`a2`, 9.35 M, 8,600 a second) 18.0 and 7.1% at 300 (stopped at 397); 8
  experts and a gate (`a3`, 5.5 M, 10,750 a second) 16, 18, 22, 21% and 10.7%. A larger net
  learns no more an update and costs two to three times the time: the stack stays, and the
  game's net is to be taught by it (`--teacher`, DAgger) at 3 x 256, 0.37 M. `d1` (`f5` the
  teacher, on the benchmark, 400 steps, 52 million samples, 1.07 units): the teacher followed
  60.0% of the training clips and 46.4% of the test clips; the student 55.0 and 35.7% at 100
  steps, 59.0 and 46.4% at 300, 60.0 and 46.4% at 400 (its joints 83 mm from the clips against
  the teacher's 83, its tremor 0.053 against 0.054). A net of a quarter of the weights holds all
  a tracker learns: the game's net is taught by the best tracker, and training goes to the
  teacher.
- The whole import with the karate, multi-activity and push-recovery sets (2026-11-29): 4,514
  clips at 60 a second, 32.4 h (562 not exported, 1,017 trimmed at spikes), none with a fault
  (karate 1,189, pushes 1,135, multiact 124 of the clips). Trained on (`w1`, from `r5`'s weights,
  500 updates): 58.7% of the training clips followed, karate's 11% (pushes 98%, CeTI 78%). The
  karate set's kicks: the pelvis rolled 60 degrees over the stance leg, past the hip's 0.8 rad,
  the fit kept the pelvis's place (its weight twice a foot's) and the stance foot left the floor,
  the whole body 50 to 100 mm in the air for up to 0.25 s where the capture's toe was 3 mm from
  it; such stretches fell at 2.9 m/s2 (ACCAD's flights 10.1). A foot's weight raised near the
  capture's floor did not hold it (the capture's own foot 4 to 5 cm over its stance height in a
  kick, Plug-in Gait's knee 4 cm low on one side). The grounding lowers a stretch off the floor
  whose root does not fall at g (its parabola outside -0.7 g to -1.5 g, or under 4 frames) to the
  floor: of 36 karate clips 11 to 1 with the body more than 50 mm up, 2.00% of the frames to
  0.01%; ACCAD's 23 runs, jumps and kicks keep their flights (19 to 17, falling at 9.7 and 9.8
  m/s2); the ground pass alone on the poses as the whole import (the same numbers). Trained on
  (`w2`, from `w1`'s 1,052 updates, the 4,517 clips with the drop): 69.9% of the training clips
  followed at the start and 72.3% at 250 updates, karate's 23 and 27%. The set's own measures
  are as the others' (25 clips a source, the judge's medians: karate's slide 308 mm/s against
  ACCAD's 321 and 100STYLE's 398, its residual 0.055 of the weight against 0.089 and 0.053). Its
  codes by the movement (the set has no table of them): `S01` the hands' techniques (the feet
  rise 8 to 12 cm), `S02` to `S05` kicks (the foot 0.7 to 1.4 m up; `S05-E04` 18 cm): four
  fifths of its clips kick, each 7 to 12 s of kicks, as ACCAD's kicks (2 of 12 followed).
  `w2` held at 74.8% of the training clips and 65.7% of the test clips from 1,000 updates to
  1,250 (karate 29 and 28%), stopped at 1,474. Its checkpoint played on popos's CPU (34 karate
  clips, 1 min 54 s): the hands' techniques 5 of 7 followed, the kicks 3 of 27, nearly each
  falling in its first kick or half a second after. Before the kick the capture steps low and
  fast (the foot 3 to 5 cm up at up to 2.25 m/s): the body's foot is in the air through it (no
  friction holds it) and lands 250 to 380 mm short, its pelvis 250 to 300 mm off, and its kick
  from there reaches half the height. A tracker of karate's clips alone (`k1`, from `w2`), as
  the runs' (`r5`), then both taught to one net (`--teacher w2,k1 --teacher-for karate=1`).
  `k1` (karate's 1,026 training clips alone, its 164 test clips held out, 1,500 updates, 6.05
  units): 32.0, 37.9, 44.2, 48.0, 51.4, 57.0, 60.2% of the training clips followed at 0 to 1,500
  updates, the test clips with them (30.5% to 61.0% at its end). Then 500 updates more from its
  end as it is (`k2a`) and reading 0.6 and 0.8 s ahead too (`k2b`, `--far 18,24`: the net saw 0.4
  s, and a kick's step into it lasts 0.3 s after its weight shift). 500 updates each, the same seed:
  `k2a` 59.9, 62.1, 64.7% (the test clips 66.5% at its end), `k2b` 60.3, 64.8, 65.2% (65.2%),
  12% slower (21,260 samples a second against 24,160): the same within 5 clips, and the option
  is gone.
  `k3` (from `k2a`'s end, the karate clips alone): 64.6, 67.5, 70.7, 73.0, 73.3, 73.0, 75.8% at 0
  to 1,500 updates (the test clips 65.9 to 78.0%). Its checkpoint at 1,475 on the 34 clips of the
  CPU's sample: 26 followed (8 with `w2`). The 8 left are high kicks, each falling in a kick:
  the capture rolls the pelvis 42 to 67 degrees over the stance leg and puts the toe 1.0 to 1.5
  m up; the body rolls it 15 to 36 and its toe reaches half as high, its hips' speeds as the
  capture's (4 to 9 rad/s against 3 to 11) and their torques under the hip's (220 N m flexion,
  130 abduction). The stance hip's abduction (39 degrees, Roaas and Andersson) and the trunk's side
  bends are at their ends in such a frame of the capture.
  Open: the upper thorax's second number (`s4h1`) is at its lower end (-0.209) in 77 to 100% of
  the frames of every source but CeTI, where its segment stands level in the world (a push's
  thorax upright and its left-right axis 0.6 degrees from level): how the fit splits that turn
  `k3` to its end (3,000 updates, 11.29 units): 77.5, 78.1, 79.7, 79.1% at 2,250 to 3,000, 79.3%
  of the training clips and 77.4% of the test clips at its end: karate from 30.5% of its test
  clips (`w2`) to 77.4% over 5,000 updates of its clips alone, the last 1,500 adding 3.5.
  `c1` (ACCAD's 186 training clips alone, its 21 test clips held out, from `w2`, 1,500 updates,
  5.85 units): its training clips 58.1, 64.0, 69.9, 74.2, 73.7, 76.9, 76.9%, its test clips 66.7,
  71.4, 66.7, 66.7, 61.9, 57.1, 61.9% (one clip 4.8): 0.33 h of clips teach a tracker its own clips
  and not others (karate's 3 h, 1,026 clips, carried to its test clips). ACCAD stays `w2`'s.
  `y1` (100STYLE's 626 training clips alone, its 90 test clips held out, from `w2`, 1,500
  updates): its training clips 81.9, 88.0, 88.5, 90.6, 90.9, 91.4, 91.5%, its test clips 62.2,
  66.7, 71.1, 71.1, 71.1, 76.7, 73.3% (75.6% at its end). `s1`: one net (1024, 512, 256) taught by
  `w2`, `k3` (karate) and `y1` (100STYLE) on the whole import.
  `s1` (800 steps, 3.09 units): 86.6, 88.1, 88.4, 88.6% of the training clips and 80.2, 82.8,
  83.3, 82.8% of the test clips at 200 to 800 (`w2` 76.1 and 64.8%; each source's teacher together
  about 89%); at 800 100STYLE 91.9 and 71.1%, ACCAD 58 and 62%, CeTI 94.1 and 90.9%, karate 76
  and 76%, the multi-activity set 83.3 and 90.5%, pushes 99.6 and 100%.
- The target by kind (2026-11-30, the owner's decision; `Done when` below): 95% of each set for
  the kinds a caster needs, high kicks trained on and reported but not gating. 100STYLE, the
  multi-activity set, CeTI and pushes together are at 95.2% of their training clips and 88.4% of
  their test clips under `s1`; 100STYLE's test clips (71.1%) the largest gap, ACCAD's runs
  likely the other. `s1` played over the whole import, each clip's result, splits ACCAD and
  karate by kind before more training.
  `s1` so played (`p1`, 1.73 units; `tools/movement/kinds.py`), followed to the end, training
  and test: push recovery 99.6 and 100%, standing 97.8 and 100%, the hands' techniques and
  strikes 96.3 and 97.0%, everyday tasks 91.8 and 86.7%, walking 89.7 and 69.0% (88.1% of the
  test for 20 s: 100STYLE's walks fall late in clips to 141 s), turning 76.7 and 28.6%, running
  68.8 and 42.5% (ACCAD's 8 of 48 training runs, 39 falling in their first 5 s), stances 60%
  of 20, hops and jumps 20% of 20; kicks 69.4 and 70.6% (not gating). The kinds that gate: 91.4%
  of the training clips and 82.1% of the test clips. CeTI's falls in the first second (44) were
  its suit's first frames (a joint 0.95 m from frame 1 to 2), and its clips now start at frame
  3. `l1` (a locomotion tracker: 100STYLE's and ACCAD's 812 training clips, their 111 test clips
  held out, from `y1`, 1,500 updates): 100STYLE 91 to 92% of its training clips and 72 to 79% of
  its test clips, ACCAD 61 to 60% and 67%, flat from 500 updates. ACCAD's runs fall as the body
  runs crouched (its centre of mass 0.80 to 0.85 m up where the capture's is 0.95 to 1.04) and
  never leaves the floor where the capture flies (its lowest point 28 to 69 mm up), its feet
  0.3 to 0.9 m behind by the fall. Under `s1` its servos are at their strength in more of the
  runs' frames than of 100STYLE's (ankles 6.0 to 6.4% against 3.0 to 3.7, knees 3.4 against 0.3,
  hips' flexion 2.6 to 3.2 against 0.1 to 0.2; 100STYLE's walks 0.0 to 0.7), the ankles two thirds
  of those frames lengthening (landing) and a third shortening (push-off), the knees half and
  half: strength past the isometric while lengthening (`r2`, no gain) would serve some of them.
  `s2` (one net taught by `w2`, `k3` and `l1`, 800 steps, 3.09 units): 86.8, 88.3, 88.5, 89.6% of
  the training clips and 82.2, 83.9, 83.7, 84.1% of the test clips at 200 to 800 (`s1` 88.6 and
  82.8%): 100STYLE 93 and 82%, the multi-activity set 88 and 95%, karate 77 and 73%, ACCAD 63 and
  62%, CeTI 94 and 91%, pushes 100 and 100%.
- Deferred: a hip whose abduction grows as it bends (athletes about 37 degrees with the leg
  straight and 65 with the hip bent, de Ste Croix 2020, against the body's one 39). No hip
  joint is among the joints most often at their ends in any source; it serves the high kicks,
  now out of the target.
  into the joint's numbers, not a bent trunk; the pushes, so pinned, are followed 100%.
- The clips' own check on the whole import at 60 frames a second (2026-11-28, `refs_check.py`):
  ACCAD 41.6% of its clips with a fault, 100STYLE 11.8%, CeTI 9.3% (the benchmark 20.9, 10.7,
  13.3%): what a tracker is given before any training. Found and repaired:
  - the fit's first frame, at its full fit, stood the root 20 mm under the frames after it
    (84 of ACCAD's 243 clips started 20 to 30 mm in the floor): it is fitted again as the frames
    after it are until it settles;
  - the seat's rule let through a clip that sits five times between standing (CeTI's
    sit-to-stand), leans on a door's handle or a hook, or holds a box: a clip is left out where
    it is still outside its support longer than a body so placed stays still (0.50 s at 0.9 m,
    `bodies::held`), its support each touching part's patch (the parts' ends' centres alone
    stood it a heel's radius inside the soles and called a fighting stance unbalanced). The
    whole import: 115 of CeTI's 1,318, 45 of ACCAD's 268 and 1 of 100STYLE's 721 clips;
  - `unbalanced` in the check is the same rule (a hop's flight was unbalanced).
  The benchmark after: 100STYLE 7.1%, ACCAD 4.8%, CeTI 10.0% (CeTI's crate carried in both hands
  puts the hands 120 to 200 mm from the capture; 100STYLE's `Chicken` and `OnToesCrouched` 61 to
  70 mm: the export leaves out a clip whose fit stands its aimed joints more than 60 mm from the
  capture's, the record's `aimed_mm`). A landing went 30 to 46 mm into the floor (3 of 138 clips:
  the smoothing at 6 Hz moves each joint on its own, the planted foot with them): the grounding
  fits each frame with a part under the floor again, each segment held where it is and each part
  above the floor (a skip's landing -33 mm to -1, `CrowdAvoidance_BR`'s 524 frames more than 5 mm
  in to none, the root's vertical acceleration at most 34.7 to 34.5 m/s2).
- The filtered capture back as poses (`tools/movement/export -- human unfilter`, `--read
  filtered=` the run's outputs, `--read sim=` its export, `--write out=.movement/poses-filtered`):
  each clip's qpos up to its fall as the body's numbers (a welded segment at rest), so the solver
  and the judge read it as they read the capture. The inverse of the export's qpos is exact
  (`-- human inverse test`: 234,187 frames, each segment's place to 0.0015 mm and its turn to
  0.0017 mrad).
- Audit of `p4h-1`..`p4h-9` (2026-11-27): `p4h-9` was stopped after a full-pipeline audit found
  seven root causes holding 100STYLE follow rate to 11.1% (70/629; headline 24.6% was mostly
  standing CeTI clips): (1) welded finger bodies were still included in `observe()`, `errors()` and
  `reward()` (30 of 55 bodies, 54.5%), and unlocking 40 finger DOFs halved throughput; (2) swing-twist
  to Euler axis bounds caused 48.06% of reference frames (92.92% of CeTI, 21.66% of 100STYLE) to
  violate MuJoCo `jnt_range`, causing nonstop solver iteration warnings; (3) `Sim.reset()` never
  called `mjw.kinematics()`, so frame 0 of every reset episode observed stale segment poses from
  the prior dead episode; (4) underground reset frames (up to -11.8 cm) launched bodies at 2.01 m/s
  and 50 clips had velocity spikes up to 41.95 m/s; (5) averaged bidirectional strengths halved
  ankle plantarflexion (`kp = 320 < mgL = 702`), clamped `ctrlrange` starved straight-knee torque,
  and uniform `armature = 0.01` was 550x toe inertia; (6) unnormalized critic returns, narrow
  exponential reward (dead past 0.20 m), `±pi` quaternion sign flips, and missing direct per-body
  error features stalled PPO; (7) `lib/engine/judge/movement.wrela` truncated contact arrays at 64
  parts (corrupting duty on the 81-part human). All seven are fixed in `.movement/sim-human3`
  (2,038 sanitized clips, 25 active bodies, `nq = 69`, `nu = 62`, 0.0000% joint limit violations,
  max root speed 4.99 m/s, 0.0023 mm kinematic error), along with the human torso/limb/ankle
  geometry polish in `game/world/human.wrela`.
- Phase 4 completed on the human (2026-11-27, `p4h-11` and `p4h-12`): with explicit-stability
  armature (`max(0.01, 1.5 * kp * dt^2 - i_max)`), critically damped servos (`STIFF = 2.5`,
  `kv = 0.04 * kp`), per-dimension KL targeting (`0.002`), annealed action std (`-1.6` to `-2.5`),
  12-frame lookahead with target root velocity, and physical startup-acceleration transient
  trimming (`>10 m/s^2`, avg 1.7 frames on 634/2,038 clips = 0.04% of frames), `p4h-11` (4,000
  updates, 11.55 units) reached 90.8% training / 90.0% test follow rate and 37.4 mm full-clip
  error with 0 blown worlds and 0 solver overflows. Fine-tuning from `p4h-11` on `refs_clean.bin`
  with 8x tail mining (`p4h-12`, 1,200 updates, 4.07 units) reached **96.5% training** (37.2 mm;
  `100style` 93.0% / 40.5 mm, `ceti` 98.2% / 32.3 mm) and **95.0% test** (43.8 mm; `100style`
  93.4% / 45.0 mm, `ceti` 98.0% / 37.5 mm) at 20 s, and **95.6% training** (36.0 mm) / **87.9%
  test** (40.4 mm) played to the complete end of every clip (2,009 of 2,038 unfiltered to
  `.movement/poses-filtered`, 2,632,605 frames). By the judge on `100style/Neutral_{FW,FR,SW,TR1}`,
  physics filtering cut root residual by 58–87% (0.047–0.186 down to 0.013–0.024 of weight),
  torque past strength by 64–91% (down to 0.007–0.016), run slide by 43% (1,093 down to 624 mm/s),
  and turn float from 29 mm to 0 mm.
- Not done (a review of 2026-11-27): the line above judged four clips on two measures. The test
  clips followed to their ends are 87.9% (the target 95%), and `p4h-12`'s filtered capture fails
  three targets the retargeted capture keeps, which every net trained on it learned
  (`amp-walk`, `amp-walk2`, `human7`, `human8`):
  - It shakes. 83 to 99% of its joints' speed's power is above 6 Hz (the capture 0.6 to 2.4%),
    at 6.5 to 7.5 Hz: a quarter of the tracker's rate. The servos alone do not: with the root held
    on the clip's path and each servo's target the clip's, 1.9 to 2.1% (`p4h-12`'s model and the
    new one). The cause is the net's loop. It now reads its last action and pays for changing
    it (`--read-last`, `--rate-weight`); the judge measures it (tremor, below).
  - It penetrates the floor 7 to 15 mm on average (the target 2.6). Two causes, both the
    simulator's model: each part was a capsule of its two radii's mean, which left the heel's
    flesh 5.5 mm under the surface that carried it, and a contact of 20 ms (the least at steps of
    1/120 s) is stiff in acceleration, so a light segment (a toe, 57 g) carrying the body's weight
    sank 6 mm in a walk and 11 in a run. The export now collides each cone as the judge measures
    it (a capsule of its smaller radius and spheres at its larger end and middle), steps at
    1/240 s with contacts of 10 ms and a floor margin of 0.5 mm (`sim-human5`): `p4h-12`'s tracker
    on it, untrained there, 3.0, 4.6 and 0.7 mm on a walk, a run and a task of CeTI (it was 10.9,
    15.4 and 7.4), the simulator's own depth and the judge's equal to 0.01 mm.
  - Its joints leave the body's ranges by up to 0.25 rad (the capture's 95th percentile 0.014):
    each hinge had 0.1 rad more range than the body and its servo's target 0.6 rad past that,
    and a ball joint's three hinges hold a box of Euler angles that holds its cone of swing and
    more. The hinges now have the body's ranges and the servos' targets are held within them
    (0.22 to 0.11 rad on the walk); the tracker reads each ball joint's range from the model
    (`ball_s{segment}`), works out the body's numbers as the engine does (exact to the judge's,
    to the fourth decimal on every joint of a run) and its reward falls with the distance past
    them (`--range-weight`).
  - `p4h-13` fine-tunes `p4h-12` on `sim-human5` with all three, the soles held where the clip
    plants them (`--sole-weight`), and records each frame's action, servo forces and contact
    forces beside the filtered capture (`filtered_extra.bin`; the floor's upward force 720 N
    under a body of 716 N standing). At its start on the new model `p4h-12`'s weights follow
    85.1% of the training clips for 20 s.
- The phase's check (`tools/movement/judge -- human check`, `--read filtered=` the filtered poses,
  `--read targets=tools/movement/judge/targets`): every filtered clip judged beside its capture,
  each measure's share in its target, the share of each set followed to its end; the phase is
  done when the tracker follows 95% of each set to the end and the filtered capture keeps 95% of
  its clips in each target. A clip that needs a seat (`bodies::seated`: slow, and in most frames
  its centre of mass more than 3 cm outside the hull of what touches the floor) is left out.
- The check on `p4h-12` (2026-11-27, the targets of today's declaration): 2,009 filtered clips.
  Followed to the end: training 1,815 of 1,898 of 100STYLE and CeTI (95.6%; 100STYLE 91.1%, CeTI
  97.9%), test 123 of 140 (87.9%; 100STYLE 83.5%); ACCAD's 94, new, none. In target, filtered
  against captured: root residual 100% (mean 0.021 of the weight) against 97.6% (0.118); torque
  100% against 98.8%; slide 99.8% (333 mm/s) against 98.1% (388); float 99.1% against 94.8%; goal
  error 97.4% against 98.9%; penetration 0% (10.3 mm) against 97.1% (0.84); out of range 0%
  (0.274 rad) against 99.0% (0.012); distance from capture 58.7% (2.36) against 98.6% (0.30);
  tremor 0% (0.71) against 98.5% (0.018). Not done.
- The check on `p4h-13` (7.99 units: 1,500 updates on `sim-human5` from `p4h-12`, its last action
  read and its change paid for, the ball joints held to their cones, the soles held where
  planted): 1,993 filtered clips. Followed to the end: 100STYLE 89.6% of training and 84.6% of
  test, CeTI 97.9% and 95.8%; ACCAD's (not in its training) none. In target: penetration 70.7%
  (mean 1.95 mm, from 0%), out of range 2.9% (0.109 rad, from 0%), distance from capture 68.4%
  (1.59, from 58.7%), tremor 2.5% (0.32, from 0%); root residual (0.012 of the weight), torque,
  slide (233 mm/s), float and goal error as before. The shake is half what it was (the joints'
  speed above 6 Hz, RMS: a walk 0.82 rad/s from 1.63, a run 0.96 from 2.31, standing 0.07 from
  0.81), its peak at 5.9 Hz. Not done.
- Each muscle's activation (`--activation-ms`): a servo applies the net's command through a lag,
  as a muscle's force follows its excitation (F. E. Zajac 1989; D. G. Thelen 2003: some 15 ms
  rising and 50 falling), and the net reads what is applied. With 30 ms, `p4h-13`'s net (two
  updates on the CPU) keeps 12.7% of a walk's joints' speed's power above 6 Hz (51% without) and
  13.7% of a run's (28%). `p4h-14` trains with it, the ball joints' weight 20 (5), and ACCAD's
  clips (2,300 clips, 26.3 h).

### Done when

- The tracker follows not less than 95% of the training clips and 95% of the test clips to the
  end with no fall, each kind of movement a caster needs on its own: walking and its styles
  (100STYLE), running (ACCAD's runs among them), turning, standing and stances, push recovery,
  everyday tasks (CeTI, the multi-activity set), and the hands' techniques and strikes (karate's
  `S01`, ACCAD's strikes). High kicks (karate's `S02` to `S05`, ACCAD's kicks) are trained on and
  reported, and they do not gate the phase. (The owner's decision, 2026-11-30. It was 95% of all
  clips, a first value: the caster needs no head-high kick, and such a kick needs more hip than
  the body has, the average adult's 39 degrees of abduction with no more for a bent hip, where
  karate's athletes roll the pelvis 42 to 67 degrees over the stance leg.)
- The mean distance of a segment from its place in the capture is not more than 50 mm (first
  value).
- The simulator and the engine agree on each mass to 0.1%. (Done: 0.00000%.)
- The judge and the simulator agree on the torques of the three clips to 5% (first value). (Done
  for one clip: 0.08% median, 2.9% at the 95th percentile.)
- The filtered capture has less slide and a smaller root residual than the retargeted capture,
  by the judge.
- A stopped run continues from its checkpoint and gets the same result.
- The provenance record names the data, the commit, the seed, the simulator and the GPU.

## 10. Phase 5: the solver

Purpose: the engine makes the pose of each body for each tick from its goals. The creature walks
through the world with no cycle and no clip.

### Steps

1. **Add the goal types to the engine.** The first types are: a speed and a direction of the
   root, a direction to face, a part at a point at a tick, a part on a field at a tick and a
   point to look at. The rules of the game give the ticks.
2. **Write the evaluation of a net in wrela.** The build embeds the weights. Compare its output
   with the training library for 1000 inputs.
3. **Define the inputs for all bodies.** They are the pose and its rate, the goals in the frame
   of the body and samples of the field of the world at the parts that can touch it. The engine
   calculates the layout from the body declaration.
4. **Define the output.** It is the change of the pose and the contacts. Map each degree of
   freedom into its range, so that the net cannot give a pose out of range.
5. **Train on the filtered capture.** Make the goals of each example from the later frames of
   the same clip. Show some goals and hide the others.
6. **Train with the output of the net as its next input.** If not, small errors increase with
   time.
7. **Give the net a random input with a seed.** If not, the net gives the mean of many
   movements, and the mean does not look alive. Calculate the seed from the state, so that each
   client gets the same pose.
8. **Start with the smallest net of 0.3.** Use a larger net only if the judge shows that it is
   necessary.
9. **Correct the contacts after the net.** Put each part in contact on the field of the world.
   Keep each joint in its range.
10. **Set the rate by distance.** A body near the eye gets a pose at each tick. A body far from
    the eye gets a pose at a lower rate. The CPU budget of 0.3 sets the rates.
11. **Send goals on the network, not poses.** Each client calculates the same pose.
12. **Use the tracker as the slow reference.** For each new file of weights, the tracker follows
    the output of the solver in the simulator. Write the result in the provenance record.
13. **Show that the solver does not only play clips.** Search the output of the solver for each
    clip of the training set. The test fails if the solver gives a clip back.
14. **Learn a prior of style from the capture we have** (the adversarial motion priors of X. B.
    Peng et al. 2021): a discriminator trained on the filtered capture says how much a short
    stretch of movement looks like it. Check: it scores held-out test clips above the same clips
    damaged as in phase 3 in not less than 95% of pairs. First run: one discriminator with the
    tracker's samples, 30 minutes of an L4 (about 1.2 units).
15. **Learn skills that have no capture under that prior:** a cast, a parry and a dodge, each from a
    task reward (a part at a point at a tick, a direction to face, a hit avoided) and the prior's
    reward together. Check: the goal error of each skill's goal test, and the laws of movement in
    their calibrated limits. First run: one skill, 256 bodies, 20 minutes. Estimate: 12 to 21
    units for each skill, 35 to 65 for three.
16. **Make the filtered capture a generator, not a fixed set.** The tracker follows each clip
    under changes that physics permits: a push, a slope, another speed (the clip's time scaled),
    and other proportions (the clip retargeted to a body with longer or shorter limbs). Check:
    the share of variants followed with no fall, and each variant's measures by the judge. First
    run: 64 variants of one clip. Estimate: 5 to 10 units.
17. **Move the creature with the solver in each scene.** Remove `lib/kit/motion/cycle.wrela` and
    `game/rules/walk.wrela` in the same change (`playback.wrela` and `gaits.wrela` went in
    phase 1). Correct the rows of `docs/citations.md`.

### Where it is on the human (2026-11-26)

- The engine's solver (`engine::body::motion`): the state, the step and the goals in the
  heading frame; `solved` (a net's step from the state, a wish and a code drawn from a seed, the
  code changing over 8 ticks); `on_floor` (step 9: the root raised by its deepest part's depth
  under the floor). The net is evaluated in the engine (`engine::learned::net`, step 2: PyTorch's
  outputs to 3.4e-6 for 1,000 inputs) and its rollout is PyTorch's to 4.4e-6 over 10 s.
- The training (`tools/movement/solve.py`, on the CPU here): a conditional VAE of the step fed its
  own steps (scheduled sampling), 30% of its windows with codes drawn from the prior, and three
  losses beside the step's: each window's mean speed against its goal, the soles' depth and slide
  (the judge's, on the feet's kinematics alone), and each foot's height over the floor against
  the capture's same foot's. A decoder of 128, 128, 128 (84,346 weights), 6,000 updates of 512
  windows of 16 steps, 93 minutes. Each update's windows take steps of 1, 2 or 4 frames (1 half
  the time): the net reads the state of two poses that far apart and the period's log2, and gives
  a step of one frame that the period takes over again (`stretched`), for step 10.
- On held-out test clips (`human5`) it follows its speed goals to 0.075 m/s (0.076 solved each 2
  frames, 0.084 each 4; without the strides `human3` 0.12, without the goal's loss 0.60), its
  physics measure 0.89 (`human3` 1.27).
  The goal test (`tools/movement/solver -- human goaltest`, `tools/movement/judge -- human
  goals`, the human's targets), each at its gait's 90th-percentile speed in the training clips
  (a walk 0.9 m/s, a run 1.5, a step to the side 0.58): start, stop, walk, turn and the step to
  the side pass every target, the run all but its slide (1,366 mm/s against 1,220; `human3`
  1,415). 100STYLE is
  slow (its walks 0.56 m/s at the median, its runs 1.04; their 99th percentiles 1.23 and 1.92): at
  a person's usual walk (1.3 m/s) the walk's slide is 1,237 mm/s and at a run of 3 m/s the run
  fails four targets. Faster gaits need capture that holds them (CeTI's and the other sources of
  the register not yet imported).
- The CPU time of one tick of one body (`tools/movement/solver -- human time`, WASM, strict
  floats, the Linux machine): 46.6 microseconds for `human5` (56 to 72 for `human3` with another
  load on the machine; `solved` and `on_floor`, a net of 84,346 weights), so one thread moves 21
  bodies at the full rate in 1 ms (0.3's budget).
- The rate by distance (step 10): `engine::body::motion::periods` gives each body a period of 1,
  2 or 4 frames (a power of two, at most the most trained), the nearest each frame, as the
  budget allows (each body's cost over its period, summed; tested: 200 bodies from 1 to 200 m at
  64 microseconds in 1 ms a frame), and `due` spreads the bodies of a period over its frames;
  `between` gives the frames between two solves (a cubic of Hermite, its rates continuous where
  two periods meet). The goal test solved each 2 and each 4 frames (`goaltest NET SEED PERIOD`)
  keeps 7 of 8 movements in every target (the run's slide 1,376 and 1,410 mm/s); each 8 frames,
  a stride the net did not learn, none (they float 35 to 54 mm). Before the strides, a step of one
  frame stretched over 4 kept 2 of 8 (torque past strength, the root's residual), and the cubic
  between did not change that. So a body far from the eye costs a quarter: one thread moves 85
  bodies at the least rate in 1 ms.
- No clip given back (`tools/movement/solve.py copies`, step 13; `human5`): each second of the
  goal test's movements after its first (its start is a training clip's frames) is at least
  0.762 from its
  nearest training second (the joints' numbers at 6 of its frames), and two different training
  clips' seconds come as near as 0.588 to each other (0.936 at their 1st percentile, 1.853 at the
  median; the solver's median 1.531): no second of the solver's is nearer to the training set than
  the training set is to itself.
- The timed goals (step 1): `engine::body::motion::reaching` (a part's point at a point at a
  tick: each tick before it the part covers its share of the way left, one over the ticks left
  and one, by the joints between the root and the part, the root held: `fit`) and `looking` (a
  head turned a share of the way toward a point each tick). In the goal test the right palm is
  6.4 mm from its point at its tick (0 ticks late; the target 20 mm; `human3` 1.1) while walking,
  and the head ends 0.56 degrees from its point; both movements pass every target of the judge, as 7 of the
  test's 8 do (the run all but its slide).
- A heavier loss on the feet (3 times, `human4`) lowered the test's physics measure (0.94
  against 1.27) and kept the timed goals' tests (the palm 16.5 mm from its point), but its
  movements float (37 to 53 mm against 32) and their roots' residual rises (0.60 to 0.76 of the
  weight against 0.43): 1 of 8 in every target. Not kept: the feet's loss alone, on kinematics,
  lifts the root; the filtered capture is the means for the run's slide.
- With CeTI (`human6`, 2,039 clips of 100STYLE and CeTI, 25.9 h, MPI EMBM's seated clips left
  out; human5's settings, 30 minutes of 12 threads here): on held-out clips of both it follows its
  speed goals to 0.084 m/s (each 2 frames 0.085, each 4 0.104), its physics measure 0.97. In the
  goal test (today's judge, both nets) it keeps the same 7 of 8 movements in every target; it
  slides less in each (the walk 708 mm/s against human5's 839, the run 1,246 against 1,366 for a
  target of 1,220), its roots' residual and torque are lower (the run 0.051 and 0.038 against 0.140
  and 0.177) and it is nearer the capture (1.11 against 1.38), but it follows the goals' speeds
  less well (the goal error of the walk 0.19 m/s against 0.07, the run 0.28 against 0.13: inside
  the target of 0.41; the walk at 0.71 of its 0.9 m/s), as CeTI's tasks are slow. human5 stays
  the solver of the engine until one trains on the filtered capture.
- The prior of style (step 14, `tools/movement/amp.py`): a least-squares discriminator of
  stretches of 10 frames (a third of a second: one pair of frames cannot tell a held pose from a
  body that stands) read the same way from the capture, its damaged copies and the simulator
  (the root's height and tilt, the joints' numbers, each segment's place from the root, their
  rates, the root's speed and turn, in the heading frame), with the penalty on its gradient at the
  capture. Its input checked alone against damaged training clips (`--offline`, 1,500 updates on
  the CPU here, 60 training and 60 test clips of 100STYLE, EMBM and CeTI): the test clips score
  above their damaged copies in 97.1% of 780 pairs (the target 95%); a faster time is the hardest
  (83 to 92%), the slide, the noise, the raised root and the still body 98 to 100%. The run that
  trains a net under it, with the solver's wish of a speed and a direction as its task, is next on
  the L4.
- The skills (step 15, `tools/movement/tasks.py`, trained by `amp.py --task`): `cast` (the right
  palm, its hand's centre of mass, at a point within reach in front of the body, 0.4 to 1.5 s
  ahead), `parry` (either palm at a thrown spell, 8 to 15 m/s from 6 to 10 m, where it reaches the
  body's front, at its tick) and `dodge` (a spell of radius 0.12 m thrown at the trunk or the head,
  no capsule of the body within it as it passes, the body held near where it was); the walk's
  wish is the fourth. Each ends with a goal test of 20 s of the net's mean action in every world
  (the palm's distance at its tick, the share of spells avoided, the share that fell), its first
  16 worlds a filtered capture for the judge and the laws of movement. Checked on the CPU: a
  parry's spell reaches its point at its tick to 6 micrometres, and a body that stands still is
  hit by 285 of 285 spells.
- The generator (step 16, `tools/movement/track.py --weights W --variants N --clip CLIP`): the
  tracker follows N variants of a clip, a third pushed (50 to 300 N on the root along the ground
  for 0.2 s), a third on a slope (each world's own gravity tilted 2 to 10 degrees under its flat
  floor: the same physics), a third 0.8 to 1.25 times as fast; it writes the share followed by
  kind and the variants as a filtered capture. Checked on the CPU: a world tilted 30 degrees falls
  0.102 m along the ground and 0.177 m down in 0.2 s (half of g sin 30 and g cos 30 times t
  squared), and `p4h-7`'s tracker follows 3 s of a walk as it is, pushed (115 N) and faster (1.13)
  but not on a slope of 2.7 degrees. Another body's proportions need a second declaration: not
  yet.
- Not yet: the solver trained on the filtered capture (phase 4's tracker on the human is in work), the tracker following the
  solver's output, the bits on the two machines (the M4 is not measured), the prior of style and
  the skills.

### The goal test

Make a fixed list of goals that are not in the training set: start, stop, walk, run, turn, step
to the side, put a hand at a point at a tick, and look at a point. The judge measures each one.

### Done when

- Each measure of the judge is in its target for each goal of the test.
- The error of a timed goal is 0 ticks and not more than 20 mm (first value).
- The tracker follows the output of the solver with no fall in not less than 95% of the goal
  tests (first value).
- The prior of style scores held-out capture above its damaged copies in not less than 95% of
  pairs, and each skill with no capture is in the calibrated limits of the laws of movement.
- The poses have the same bits on the two machines.
- The CPU time for each body is in the budget of 0.3.
- The solver gives back no clip of the training set.
- `tools/gate` passes on the two machines, with the frame times in their limits.

### The owner's preference, learned

All lines above need no person. To bring the owner's eye in early and often:

1. **A tool that shows the owner two films a day,** a few minutes each, made with the tool of
   phase 3 step 9: two movements of the same goal (capture and the solver, or two solvers). The
   owner selects the one that looks more alive. Each choice is kept in git with the two films'
   records.
2. **A reward model** trained on the choices (a few hundred: the method of preference learning
   from pairs of P. F. Christiano et al. 2017): a net that scores a stretch of movement as the
   owner would. Check: it predicts held-out choices of the owner better than chance by a margin
   that its error says is not luck (at 300 choices, 65% or more). First run: on the first 100
   choices, on the CPU.
3. **Use it as a term of training** in phases 5 and 5b, beside the judge.

Where it is (2026-11-26): the film draws any body of `tools/movement/bodies` (`film human
SOURCE/CLIP`, the panel framed by the body's height), and `tools/movement/prefer.py make NAME human
A=ROOT:CLIP B=ROOT:CLIP` puts two films of one goal one above the other in an order kept from the
owner (`.movement/prefer/NAME/pair.mp4` and a page to watch it; 5.5 minutes on the CPU for two
films of 4 s); `prefer.py choose NAME left|right` keeps the choice and both films' records in
`tools/movement/preferences.jsonl`, and `prefer.py count` tallies them. No choice of the owner's
yet.

### The final review by the owner

When the lines above are true, make 20 pairs of films. One film of each pair is capture and one is
the solver. The owner selects the film that looks more alive. Chance is 10 of 20.

- The goal: the owner selects the capture in not more than 12 of the 20 pairs (first value).
- The phase is not done if the owner selects the capture in more than 14 of the 20 pairs: 14 stays
  the minimum.
- If not, the judge has a fault. Find what the eye saw and the judge did not. Add it to the
  judge as a measure, calibrate again and train again.

## 10b. Phase 5b: spells that act on bodies, and duels

Purpose: a cast and a parry are physics, not clips. A cast pushes back with real momentum, sand
has mass, and a parry must stop something with mass. Then bracing, recoil and the plant of the
feet come from physics, and anticipation and recovery from training against another body. No
capture set has them. This is where the plan can lead, not only match.

### Steps

1. **Give spells mass and momentum in the engine's spell and matter systems,** not as a special
   case for one move: what a spell throws is matter (`Density`), a cast's reaction pushes the
   caster, and a parry's impact pushes the parrier. The training simulator takes the same
   numbers from the same declarations. Check: momentum is conserved across a cast and a parry
   to 1% in the simulator; a cast with twice the mass gives twice the impulse. First run: one
   cast against a fixed body, on the CPU.
   - Done (2026-12-01): `lib/engine/matter/impulse.wrela` (`Payload`, `weigh_field`, `launch_impulse`, `intercept_impulse`), `lib/kit/substances/densities.wrela` (`SAND`, `STONE`, `GLASS`, `WATER`), `game/rules/spells.wrela` (`SAND_BOLT` 1.519 kg, `SAND_SCATTER` 0.797 kg, `GLASS_LANCE` 1.841 kg, `STONE_SHARD` 2.913 kg — all integrated directly from their `Field<Density>` shapes), exported to `.movement/sim-new5/spells.json` via `tools/movement/export -- spells` and consumed by `tools/movement/tasks.py` and `tools/movement/duel.py`. CPU conservation check (`duel.py --check` on `sim-new5/human.xml`): worst cast error `0.79%`, worst parry error `0.83%`, worst total-system error `0.99%` (all `< 1%`), 2x mass ratio `1.998–2.009` (`< 0.43%` error); grounded standing cast (`sand_bolt`, `-91.1 N` over 48 substeps, 4 foot contacts) displaces root `-94.1 mm` while keeping feet planted (`root_y = 0.891 m`).
2. **Train bodies to cast and to parry under the prior of style** (phase 5 step 14), with the
   reaction forces of their own spells. Check: the root residual of the judge stays in its
   limit through a cast (the feet, not a hidden hand, take the recoil). First run: one body
   casting, 256 bodies, 20 minutes.
3. **Duels between trained bodies:** one casts, the other must parry at the exact tick. The
   reward is the goal and its tick, the energy, and the measures of the judge; the judge is the
   guard against exploits (a reward gained by a movement that the judge fails is not a reward).
   Check: the parry's tick error (0 ticks, first value), the share of parries that stop the
   spell, and each measure of the judge in its limit. First run: 128 pairs, 30 minutes.

### Done when

- A parry stops a spell with mass at the correct tick in not less than 90% of duels (first value),
  with each measure of the judge in its limit.
- The bodies plant their feet and brace before a cast and recover after a parry, by the judge's
  measures (the shift of weight before the cast, the root residual and the contacts), with no
  capture of either.
- `tools/gate` passes on the two machines.

Estimate: 50 to 100 units.

## 10c. Muscles, measured before phase 6

Bodies driven by muscles with a metabolic cost and a delay of the nerves walk naturally with
little capture (S. Lee et al. 2019; S. Park et al. 2022). Phase 6 already takes each strength from
the cross-section of its segment, so muscles are the next step of the same idea.

1. **Add muscles as a field of the body declaration:** each muscle's attachments (points of
   segments), its path, its greatest force from its cross-section and a published muscle stress,
   a Hill-type relation of force to length and speed, its metabolic cost, and the delay of its
   nerve. Check: each muscle's moment arm about its joints against the derivative of its length
   (the same number two ways), and its greatest torque against the joint's strength of phase 6.
   - Done (2026-12-01): `lib/engine/body/muscle.wrela` (`Attachment`, `Muscle`, Hill-type `force_length_active`, `force_length_passive`, `force_velocity`, `step_activation` with 30 ms neural lag, `metabolic_power` after Umberger et al. 2003, `moment_arm_geometric` vs `moment_arm_derivative`); `wrela test lib/engine` passes `moment_arm_agrees_with_length_derivative` (`< 1 mm` across 8 angles) and peak isometric torque matches `body::strength::torque_from_radius` to `1e-4`. `tools/movement/muscle_speed.py` ready for L4 4,096-world benchmark (CPU smoke on `hound.xml`: 54 torque servos vs 108 Hill muscles, 0.87x slowdown).
2. **Measure the simulator's speed with muscles on the L4** before a decision: bodies a second at
   4,096 worlds, as 0.4 measured without them. Estimate: 0.5 units. Record the result here
   either way.
   - Done (2026-12-01, `sec10c-muscle-probe` on Colab L4, 0.09 units, `hound.xml` at 4,096 worlds, 120 frames × 8 substeps): 54 cross-section torque servos `33,111 bodies/s` (`14.84 s`), 108 agonist-antagonist Hill-type MuJoCo `<muscle>` actuators `34,410 bodies/s` (`14.28 s`), slowdown **`0.962x`** (within measurement noise of 1.0x: contact resolution dominates, not actuator count).
3. **Decide:** if the simulator with muscles is within a factor of three of the speed without them,
   phase 6 trains muscle-driven bodies; if not, phase 6 trains with torques from the
   cross-section and muscles wait. Estimate of a muscle-driven phase 6: 40 to 80 units more than
   with torques.
   - Decision (2026-12-01): **`0.962x <= 3.0x` → train Phase 6 muscle-driven** (`quadruped.py --muscles`, using Hill-type agonist-antagonist muscle actuators with physiological 15 ms rise / 50 ms fall neural delay and metabolic power cost).

## 11. Phase 6: bodies and ground that have no capture

Purpose: a body with four legs moves correctly, and each body moves correctly on ground that is
not flat. The register has no capture of a dog, a horse or a cat that the rule permits. It has
human capture on stairs, slopes and rough ground, and it has capture of rats and birds.

This phase has the largest risk. A gait that a training run finds with no capture can look
wrong. Expect more than one method before the targets are met.

### Steps

0. **Declare the four-legged body as an anatomical skeleton** (the owner's change of
   2026-11-25), as phase 1 step 14 declares the human: a spine of several segments (the chain
   joint of step 1), a scapula that slides on the thorax (it has no clavicle: a joint that
   translates as well as turns, a new kind of joint of the engine, with a range field of its
   own), digitigrade legs (the paw's digits on the ground and the wrist and the hock above it),
   and proportions, masses and ranges from published measurements of the animal's anatomy, each
   cited. The hound of phase 1 step 12 stays as the test of the types until this body replaces
   it. Checks as the human's: each segment's mass against the published share, the fast sum
   against the slow grid, each joint's numbers the anatomical way, no joint in its range puts a
   part into another.
   - Done (2026-12-01): `game/world/hound.wrela` (27 segments, 54 DOFs: 3-link `Kind::Chain` spine, `Kind::Chain` neck and 3-link tail, clavicless `Kind::Slide` scapulae, digitigrade fore/hind limbs with carpus at `0.113 m` and hock at `0.167 m`, paws at `-0.35 mm`, total `31.94 kg` — trunk `50.5%`, head+neck `10.2%`, fore `18.1%`, hind `20.5%`, tail `0.75%`, matching Amit et al. 2009 and slow grid to `< 1.5%`, `sweep <= 2 mm`, `verify_field_soundness` proven, exported to `hound.xml` with `qpos 61` and `<joint type="slide">`).
1. **Add the chain joint:** a spine or a tail with a limit on its curvature.
   - Done (2026-12-01): `Kind::Chain` and `Kind::Slide` added in `lib/engine/body/joint.wrela` (`chain_joint`, `chain_curvature`, `shift`, `placed`, `range`, `clamped`, `range_gradient`), handled across `judge::movement` and `tools/movement/export`.
2. **Calculate the strength of each degree of freedom** from the cross-section of its segment.
   Cite the source of the muscle stress.
   - Done (2026-12-01): `lib/engine/body/strength.wrela` (`MUSCLE_STRESS = 300,000 N/m²`, Zajac 1989 / Alexander 1983, cubic torque scaling `torque_from_radius` and quadratic slide force `slide_force_from_radius`, `from_cross_sections` used directly by `game/world/hound.wrela`).
3. **Write the objective for all bodies.** The body follows a speed and a direction and uses the
   least energy for each metre. It stays in its ranges and in its strengths. The objective has
   no term for one body.
   - Done (2026-12-01): `tools/movement/quadruped.py` (body-agnostic Froude-parameterized velocity tracking + normalized mechanical/isometric energy-per-metre + 30 ms muscle lag + smoothness + range limits + `flat|slopes|steps|rough` heightfield terrain).
4. **Set the targets before the first run.** Take them from published measurements of animals:
   the Froude number at which the gait changes, the duty factor against the speed and the energy
   for each metre against the mass. Cite each one.
   - Set before first run (2026-12-01, from `docs/plans/movement-sources.md` §6): walk→trot transition `Fr ≈ 0.5` (`0.35–0.70`, Alexander & Jayes 1983); trot→gallop transition `Fr ∈ [1.8, 3.0]` (Heglund & Taylor 1988: `1.54 M^0.216 = 3.26 m/s`, `Fr = 1.92` for 31.9 kg hound); duty factor: walk `> 0.50` (dog ~0.60, Wimberly et al. 2021), trot `0.38–0.52` (dog 0.44–0.49, Charles et al. 2025), gallop `< 0.40`; dimensionless mechanical COT `E / (M g d)` in `0.10–0.65` (Taylor, Heglund & Maloiy 1982: incremental metabolic COT `10.7 M^-0.316 = 3.58 J/(kg·m)` ≈ `0.365` mechanical at 25% efficiency).
5. **Train in the simulator** at a range of speeds, as in phase 4.
6. **Train each body on ground that is not flat.** Make the ground from fields: slopes, steps
   and rough ground. For the humanoid, the tracker follows the capture of the register on such
   ground.
7. **Examine the method on a real animal.** Train a body of a rat or of a bird with the
   objective of step 3 and no capture. Compare the result with the capture of that animal in
   the register. This shows how good the method is before the owner looks at it.
8. **Train the solver from this movement,** as in phase 5.

### Done when

- The body with four legs passes each physical measure of the judge for each goal of the test.
- Its gait numbers are in the published ranges.
- Its gait changes with speed at the published Froude number, in the published tolerance.
- The humanoid passes the goal test on a slope and on steps.
- `tools/gate` passes on the two machines.

No measure in this phase says that a body with no capture looks alive. Step 7 gives a part of
the answer. The rest is question 6.

## 12. Risks

| Risk | Effect | What the plan does |
| --- | --- | --- |
| No capture has a cast, a parry, a sword or a staff | The solver does these badly | The register has strikes, signs of the hands and gestures. Phase 2 step 6 shows the gap. Question 5 |
| Movement with no capture looks wrong | Phase 6 takes a long time | Phases 1 to 5 do not depend on it |
| A Colab session stops, or its connection is lost | A long run is lost, or a session uses units with no work | The run tool of 0.5, before the first run of phase 4 |
| A net is too slow for many bodies | Bodies far from the eye move at a low rate | 0.3 measures this before the design of the net |
| The judge does not agree with the eye | A training run gets a good number and a bad picture | The calibration of phase 3, then the one review by the owner in phase 5 |
| The compute units are not sufficient | A training run cannot end | The estimate of 0.4 is 73 to 172 of the 300 units. With section 17's changes, 168 to 418 at their high ends: more than the limit. Rule 9 for Colab: each first run measures its rate, and the owner decides what is cut when the estimates are measured |
| A licence field in a repository is wrong | The game ships weights with rights that are not clean | Read the licence file in each download. Use the sets with the mark 2 first |

## 13. Work that is not in this plan

| Idea | Why it is not here | Look again when |
| --- | --- | --- |
| Physics of bodies while the game runs | The engine has no solver for bodies with joints. It costs much for each body | Phase 5 is done and a hit must push a body |
| One file of weights for all bodies | It is research, and its results are poor today | Phase 6 is done for three bodies |
| Faces | It is a different system | The eye is near a face |
| Cloth and hair on a body | It is a different system | Phase 5 is done |
| A capture that the owner records | The rule is that no person makes assets | The owner answers question 5 |
| A capture file in the released game | The rule is that the build reads no motion file | Do not look again |
| Movement from a sentence | The game gives goals, not sentences | Do not look again |

## 14. Questions that are open

Each question has the phase or the person that must answer it.

1. Answered on 2026-11-25: weights from our training runs can ship.
2. Answered on 2026-11-25: the game must be sold, and each source must agree with the MIT
   licence.
3. What size of net is in the CPU budget? (0.3) Partly answered on 2026-11-25: on the Linux
   machine, 11 bodies a millisecond with three layers of 256, 31 with 128.
4. Answered on 2026-11-25: yes. `Skinned<S, B, P>` takes its lengths from the body (phase 1,
   step 8).
5. Where does the movement of a cast and of a parry come from? The register has strikes, hand
   signs and gestures, but no cast. The possible sources are those sets with goals, clips made
   by hand as goals for the tracker, and a new capture. (owner and phase 2, step 6)
6. What number says that a body with no capture looks alive? (phase 6)
7. Answered on 2026-11-25: the CMU set is not used (0.2).
8. Answered on 2026-11-25: a share-alike source is not used (0.2).
9. Does the server run the solver, or only the rules and the root? (phase 5, step 11)
10. How large can a file of weights be in git? (phase 5, step 2)
11. Answered on 2026-11-25: the limit is 300 compute units for the plan (raised by +200 to 500 on 2026-12-01).
12. May poses made from video, by a method that turns footage into poses, be used where the
    footage has commercial rights? (owner, for the register)
13. May the output of video models be used as capture? Their rights are not clear. (owner, for
    the register)

## 15. Sources

The sources of movement, with the terms of each one as read on 2026-11-25, are in the register
`docs/plans/movement-sources.md`. The phase that first uses a source adds its row to
`docs/citations.md`.

The simulator: [MuJoCo MJX](https://mujoco.readthedocs.io/en/stable/mjx.html) and
[MuJoCo Warp](https://mujoco.readthedocs.io/en/stable/mjwarp). Phase 0.4 reads the licence of
the version that it selects.

Published methods that the phases will cite when they use them:

- Tracking of capture with physics: X. B. Peng et al., "DeepMimic" (2018); Z. Luo et al.,
  "Perpetual Humanoid Control" (2023).
- Goals as a partial view of later frames: C. Tessler et al., "MaskedMimic" (2024).
- A random input so that a net does not give the mean: H. Y. Ling et al., "Character Controllers
  Using Motion VAEs" (2020).
- Gaits and the Froude number: R. McN. Alexander and A. S. Jayes, "A dynamic similarity
  hypothesis for the gaits of quadrupedal mammals" (1983).
- A prior of style: X. B. Peng, Z. Ma, P. Abbeel, S. Levine and A. Kanazawa, "AMP: Adversarial
  Motion Priors for Stylized Physics-Based Character Control" (2021).
- Muscles: S. Lee, M. Park, K. Lee and J. Lee, "Scalable Muscle-Actuated Human Simulation and
  Control" (2019); S. Park, H. Ryu, S. Lee, S. Lee and J. Lee, "Generative GaitNet" (2022).
- A learned preference: P. F. Christiano et al., "Deep Reinforcement Learning from Human
  Preferences" (2017).
- The laws of movement: T. Flash and N. Hogan, "The coordination of arm movements" (1985);
  F. Lacquaniti, C. Terzuolo and P. Viviani, "The law relating the kinematic and figural aspects
  of drawing movements" (1983); P. M. Fitts, "The information capacity of the human motor system
  in controlling the amplitude of movement" (1954); E. G. Freedman, "Coordination of the eyes and
  head during visual orienting" (2008); R. D. Luce, *Response Times* (1986); S. Bouisset and
  M. Zattara, "A sequence of postural movements precedes voluntary movement" (1981); J. J. Collins
  and C. J. De Luca, "Open-loop and closed-loop control of posture" (1993).

## 16. How to keep this plan

This file is the plan. Keep it in `docs/plans/`.

- When a phase is done, write "Done" and the date at its heading. Put the measurements in the
  commit message.
- If a step or a target changes, change it here in the same change.
- When all phases are done, remove this file.

## 17. The changes of 2026-11-25

The owner added these on 2026-11-25. Each has a check that gives a number and a small timed first
run.

| Change | Where | Its check | Its first run | Units (estimate until measured) |
| --- | --- | --- | --- | --- |
| Laws of movement as measures of the judge | Phase 3, now | Each law on a movement made to keep it and one made to break it (`laws.wrela`'s tests) | Done on 2026-11-25: 100STYLE clips on the CPU, 9 to 150 ms a clip | 0 (CPU) |
| A prior of style from 100STYLE, and skills with no capture under it | Phase 5, steps 14 and 15 | Held-out capture above its damaged copies in 95% of pairs; each skill's goal test and laws | One discriminator, 30 minutes; one skill, 20 minutes | 35 to 65 for three skills |
| The filtered capture as a generator (pushes, slopes, speeds, proportions) | Phase 5, step 16 | The share of variants followed with no fall, and their measures | 64 variants of one clip | 5 to 10 |
| Muscles instead of torque motors | Section 10c, before phase 6 | Moment arms two ways; greatest torques against strength | The simulator's speed with muscles on the L4 | 0.5 to measure; 40 to 80 more if phase 6 uses them |
| Spells that act on bodies, and duels | Phase 5b | Momentum conserved to 1%; a parry's tick error; the judge's measures | One cast on the CPU; 256 bodies casting; 128 duelling pairs | 50 to 100 |
| The owner's preference, learned | Phase 5's review | A reward model predicts held-out choices (65% at 300) | On the first 100 choices, on the CPU | 0 (CPU) |
| Questions for the owner: video turned into poses, and video models | Section 14, questions 12 and 13 | The owner's decision, in the register | None | 0 |
| A real human body, and the work learns on it (the capture on the creature was not physical) | Phase 1 step 14; phases 2 and 3 again on the human; phase 6 step 0 | Its masses against de Leva's, its slow sum, its limbs' centres and radii, its joints' signs, its sweep; then the judge's targets old and new | The human declared and tested on the CPU (2026-11-25) | 0 for the body; the tracker's runs as phase 4's |
