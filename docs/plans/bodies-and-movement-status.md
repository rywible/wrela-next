# Status of phase 4 (the tracker), 2026-12-01

Where the work on [bodies-and-movement.md](bodies-and-movement.md) stands, and what is left to do.
The plan holds the full notes and the table of units; this page is the short form for the next
session. Work is on the branch `colab-work`, on the Linux machine (popos). Nothing here was
measured on the M4.

## The target

Phase 4's "Done when" was changed by the owner on 2026-11-30. The target is now set by kind of
movement. It needs 95% of the training clips and 95% of the test clips followed to the end,
without a fall, for each of these kinds:

- walking and its styles (100STYLE);
- running (including ACCAD's runs);
- turning;
- standing and stances;
- push recovery;
- everyday tasks (CeTI, multiact);
- hand techniques and strikes (karate `S01`, ACCAD's strikes).

High kicks (karate `S02` to `S05`, ACCAD's kicks) are still trained on and reported, but they do
not gate the phase.

"Followed" means the mean distance of a segment from the capture is at most 0.5 m for the whole
clip. `tools/movement/kinds.py FILTERED.bin` prints the result by kind.

The phase also gates on more than following:

- the mean segment distance of at most 50 mm;
- the filtered capture beating the retargeted one, by the judge;
- the physics check.

None of these is met yet. The last check was on `p4h-13`: tremor, penetration and the distance
from the capture were far outside their targets. Under `s1`, tremor is within its target in only
18% of clips.

## Where it is

There is one network (1024,512,256, 1.55 M parameters), distilled by DAgger from specialist
teachers:

| Net | Teachers | Training clips followed | Test clips followed |
| --- | --- | --- | --- |
| `s1` | `w2` (all), `k3` (karate), `y1` (100STYLE) | 88.6% | 82.8% |
| `s2` | `w2`, `k3`, `l1` (100STYLE and ACCAD) | 89.6% | 84.1% (100STYLE test 82%, against 71%) |

These are 20 s evaluations over every source. `s2` has not yet been played to the end by kind.

`s1` played to the end (`p1`), by kind:

| Kind | Training | Test | Against 95% |
| --- | --- | --- | --- |
| Push recovery | 99.6% (1,015) | 100% (120) | met |
| Standing | 97.8% (91) | 100% (11) | met |
| Strikes | 96.3% (241) | 97.0% (33) | met |
| Everyday | 91.8% (1,184) | 86.7% (60) | short (CeTI start fault, being fixed) |
| Walk | 89.7% (282) | 69.0% (42) | short (falls late in long unseen styles) |
| Turn | 76.7% (86) | 28.6% (14) | short |
| Run | 68.8% (298) | 42.5% (40) | short (ACCAD runs crouched, no flight) |
| Stance | 60% (20) | 100% (1) | short |
| Hop and jump | 20% (20) | 0% (3) | short |
| Kick (does not gate) | 69.4% (820) | 70.6% (136) | none |
| **Kinds that gate** | **91.4%** | **82.1%** | short |

A 3×256 student (0.37 M) matched its teacher in `d1`, so a game-sized network should keep these
numbers.

## Units

228.15 of the 300 units are used (the sum of the plan's table of units), so about 72 are left.
Colab allows one GPU session at a time. `tools/movement/colab-run` estimates each run and writes
one row for it.

## Running now (CPU only, no units)

1. `mv-ceti3`: CeTI imported again from the suit's frame 3, into `.movement/poses-ceti3`. At the
   last check 1,374 of 1,563 files were done. The log is `.movement/logs/import-ceti3.txt`.
2. `mv-merge-new5` (`.movement/merge-new5.sh`): waits for `mv-ceti3`, then:
   - copies `poses-g` to `poses-h` with the new CeTI;
   - exports to `.movement/sim-new5`;
   - packs `refs60s.bin`;
   - runs `refs_check`.

   The logs are `.movement/logs/export-new5.txt`, `pack-new5.txt` and `refs-new5.txt`.

If the session that started them is gone, check them with
`systemctl --user status mv-ceti3 mv-merge-new5`.

## What to do next, in order

1. **Check the new set.** When `mv-merge-new5` ends, check that the export, pack and refs logs
   report 0 faults and that the clip count is about 4,517.
2. **Play `s2` by kind (`p2`, about 2 units).**
   - Copy `.movement/p1.sh` to `.movement/p2.sh`.
   - Change `p1` to `p2`, `sim-new4` to `sim-new5` and `s1.pt` to `.movement/sim-new4/s2.pt`.
   - Keep `--weights --filtered --worlds 2048`. At 4,096 worlds it runs out of the GPU's memory.
   - Run it as a `systemd-run --user` unit.
   - Download `filtered.bin` and run `tools/movement/kinds.py` on it. The run log stops early,
     so take the results from the file, not the log.
   - Record the result by kind in the plan and the units table, then commit.
3. **Distil a game-sized student.** This is a 3×256 MLP taught by the same teachers. Use
   `.movement/s2.sh` with `--hidden 256,256,256`, on `sim-new5`. It costs about 3 units.
4. **Decide with the owner how to spend the remaining units (about 65).** There is not enough
   for both options:
   - **(a) Running and turning:** ACCAD's runs and 100STYLE's test styles.
   - **(b) Tremor and the physics check:** this also gates the phase.

   My recommendation was to finish steps 1–3 and then ask. The owner has not yet answered.

## Open problems and what is known about them

### ACCAD's runs

The body runs crouched: its centre of mass is at 0.80–0.85 m, against the capture's 0.95–1.04 m,
and it never leaves the floor.

The legs' servos are at their strength more often than in 100STYLE's runs:

| Joint | ACCAD's runs | 100STYLE's runs |
| --- | --- | --- |
| Ankles | 6.0–6.4% of frames | 3.0–3.7% |
| Knees | 3.4% | 0.3% |

Two thirds of the ankle frames at their limit are while the muscle lengthens.

Already tried, with no gain:

- `r1` to `r5`: stronger lengthening force, Hill's force-velocity relation, the servos damping
  toward the clip's speed, and long training;
- `c1`: an ACCAD specialist, which overfit;
- `l1`: a locomotion specialist, with ACCAD at 60%.

No change to the body is justified yet.

### 100STYLE's test clips

These are unseen styles that fall late in clips up to 2 minutes long. `s2` raised them from 71% to
82%. 95% is not in reach by the current method.

### Turns, stances, hops

These are small sets of 20 clips each, except turns with 86. There has been no specific work on
them.

### Tremor and the physics check

This is not addressed in this round. The smoothing terms in use are `--smooth-time 10` and
`--smooth-place 10`. The plan's notes on `b2` to `b12` record what was tried.

### Bent-hip range

Deferred by the owner's decision. No hip joint is among the joints most often at their limits in
any source, so this work mainly serves the high kicks, which are now out of the target. The plan
gives the reason (De Ste Croix et al. 2020, in `docs/citations.md`).

### Wrong ideas, reverted

None of these gained anything:

- the foot contact weight;
- the CeTI lead-in;
- `--far` (reading 0.6 and 0.8 s ahead).

## Where the files are

Everything below is in the git-ignored `.movement/`.

- **The full set:**
  - `sim-new4/` holds the 4,517-clip set: `human.xml` and `refs60s.bin`.
  - `sim-new5/` will hold the same set with the fixed CeTI.
- **Teachers:** `sim-new4/t-w2.ckpt`, `t-k3.ckpt`, `t-l1.ckpt`, `t-y1.ckpt`.
- **Distilled nets:** `sim-new4/s1.pt` and `s2.pt`. `s1v.ckpt` is s1's checkpoint.
- **Per-source sets:** `sim-karate`, `sim-accad`, `sim-100style`, `sim-loco`.
- **`s1` played to the end:** `runs/p1/outputs/filtered.bin` and `filtered_extra.bin`, 1.6 GB
  each.
- **Run scripts:** `.movement/*.sh` (`p1.sh`, `s2.sh`, `l1.sh`, `merge-new5.sh`, ...). Each one
  loops `colab-run start`/`follow` and retries when Colab refuses an allocation.

## Rules to keep

- Colab runs need `PYTHON_KEYRING_BACKEND=keyrings.alt.file.PlaintextKeyring`. Stop a run with
  `colab-run stop NAME`, which writes a stop marker so the follower does not start a new session.
- Run one cargo build at a time.
- Use `systemd-run --user` units for long jobs.
- Data must have a licence with no NC, ND, SA or research-only terms. CMU is refused. The parkour
  set is left for the owner.
- A commit message is one sentence of what is now true, with measurements and no final period.
  Push to `origin colab-work` and open no pull requests.
- Cite every outside source in `docs/citations.md`.
