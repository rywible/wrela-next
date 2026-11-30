"""Each clip's kind of movement, and a tracker's result by kind against phase 4's target
(docs/plans/bodies-and-movement.md, "Done when": 95% of the training and of the test clips of
each kind a caster needs followed to the end; high kicks trained on and reported, not gating).

    python3 tools/movement/kinds.py FILTERED.bin

reads a filtered capture (`track.py --weights ... --filtered`: each clip's name, set, whether
it was followed to its end and its frames) and prints, for each kind and set, the share followed
to the end and the share followed for 20 s (the evaluation's measure), with the kinds that gate.
"""
import json
import re
import struct
import sys

# Kinds that do not gate the phase (the owner's decision, 2026-11-30).
NOT_GATING = {"kick"}

ACCAD = [
    ("kick", r"Kick|Roundhouse|Crescent|Sidekick|Capoeira|CartWheel"),
    ("strike", r"Jab|Hook|Cross|Uppercut|Backfist|Block|Duck|Dodge|Taunt"),
    ("stance", r"Ready|Stance|Advance|Retreat|SideStep|Sidestep|Bounce|Form_|Extended_"),
    ("hop and jump", r"Hop|Leap|Jump|Skip"),
    ("run", r"Run"),
    ("everyday", r"Box|Crouch|Lie|Crawl|PickUp|Pickup|Urban|RandomStuff"),
    ("walk", r"Walk"),
    ("turn", r"Turn"),
    ("stand", r"Stand|Sway|Look|Wait|Victory|Gesture|SwingArms|Swing|Bow"),
]


def kind(name):
    """The kind of the clip `SOURCE/CLIP`."""
    src, clip = name.split("/", 1)
    if src == "karate":
        return "strike" if re.search(r"-S01-", clip) else "kick"
    if src == "100style":
        take = clip.rsplit("_", 1)[-1]
        if take == "ID":
            return "stand"
        if take.startswith("TR"):
            return "turn"
        return "run" if take.endswith("R") else "walk"
    if src == "accad":
        for k, pat in ACCAD:
            if re.search(pat, clip):
                return k
        return "other"
    if src == "pushes":
        return "push recovery"
    if src == "multiact":
        act = clip.rsplit("-", 1)[-1]
        return {"walk": "walk", "run": "run"}.get(act, "everyday")
    return "everyday"  # CeTI's tasks


def report(path):
    b = open(path, "rb").read()
    assert b[:4] == b"WFLT", path
    n = struct.unpack("<I", b[4:8])[0]
    head = json.loads(b[8:8 + n])
    rate = head["rate"]
    rows = {}
    for c in head["clips"]:
        k = (kind(c["name"]), c.get("set", "training"))
        r = rows.setdefault(k, [0, 0, 0])
        r[0] += 1
        r[1] += bool(c["followed"])
        r[2] += c["frames"] >= min(c["length"], int(20 * rate)) - 2
    kinds = sorted({k for k, _ in rows})
    sets = sorted({s for _, s in rows}, key=lambda s: (s != "training", s != "test", s))
    print(f"{'kind':14s} {'set':9s} {'clips':>5s} {'to the end':>10s} {'20 s':>6s}  gates")
    gate = {s: [0, 0] for s in sets}
    for k in kinds:
        for s in sets:
            if (k, s) not in rows:
                continue
            n, end, twenty = rows[(k, s)]
            g = k not in NOT_GATING
            if g:
                gate[s][0] += n
                gate[s][1] += end
            print(f"{k:14s} {s:9s} {n:5d} {100 * end / n:9.1f}% {100 * twenty / n:5.1f}%  {'yes' if g else 'no'}"
                  f"{'' if not g or end / n >= 0.95 else '  (under 95%)'}")
    for s, (n, end) in gate.items():
        if n:
            print(f"the kinds that gate, {s}: {end} of {n} followed to the end ({100 * end / n:.1f}%)")


if __name__ == "__main__":
    report(sys.argv[1])
