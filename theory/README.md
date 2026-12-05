# The theory workshop

A place to work out the engine's mathematics in Lean 4, before it is engineered in wrela.

This folder is beside the three layers, not one of them. Nothing in `toolchain/`, `lib/`, `game/`,
the build or `tools/gate` reads it. A theorem here gives the engine no guarantee: its statement is
over the real numbers, and a person or an agent carries it into wrela by hand. The engine's own
judges, tests and audits still hold what is built.

## How to use it

1. **State the engine's claim as it is written in the code.** Name the file and the function.
2. **Prove it, or find why it does not hold.** A proof that fails names a missing hypothesis or a
   wrong constant. Write the counterexample down as a theorem.
3. **Prove rule schemas, not fields of the game.** Assume what a rule needs ("`f` is within `e` of
   a plane over the box") and prove what follows. Do not model a kind of thing.
4. **Record the result below**: the theorem, the engine code it speaks of, and what to carry
   over. When a result is carried into wrela, name the commit, and build the wrela test that
   attacks it.

What Lean does not settle here: rounding, the lattice, the order of GPU work. Those stay with the
judge of samples against the field, the hole audit and the gate.

## How to build

```
cd theory
lake exe cache get    # once: fetches Mathlib's compiled files (7.3 GB in .lake/)
lake build
```

- Lean 4.36.0 and Mathlib `v4.36.0` (`lean-toolchain`, `lake-manifest.json`).
- Never let Mathlib compile from source on a 16 GB machine: if `lake build` begins to build
  `Mathlib.*` files, stop it and run `lake exe cache get`.
- Do not run `lake build` beside a cargo build.
- Import the Mathlib files a proof needs and `Mathlib.Tactic`, not all of `Mathlib`.
- A file is done when it builds with no warning and no `sorry`.
- `checks/` holds numeric checks of claims that are not yet proven. Each says so.

## Results

Current suite: **53 proven theorems and lemmas across 6 Lean 4 files** in `theory/Theory/` (`Air/Ball.lean` 7, `Air/Convex.lean` 7, `Air/Step.lean` 5, `Bernstein/Clip.lean` 17, `Motion/Warp.lean` 6, `Taylor/Model2.lean` 11; `0` `sorry`). These are design-time mathematical proofs over the reals, not runtime proof-carrying compilation certificates.

### 1. Air from points (`Theory/Air/`)

The question: what does one point of a field prove about the space round it, with no enclosure
of the field over a box? The engine's samples are such points: a brick's samples
(`march::store`) and a ray's steps (`box_fs`, the marcher's).

| Theorem | It says | State |
| --- | --- | --- |
| `Ball.air_ball`, `solid_ball` | A point where the field reads `v` has no surface within `v / L`, `L` the field's bound. No enclosure | Proven |
| `Ball.hull_in_ball`, `copy_is_air` | A ball that holds a triangle's corners holds the triangle: one point proves a flat patch pushed off a surface air | Proven |
| `Ball.far_corner`, `held_from_afar` | Asked from `H` above a flat patch, a true distance's ball holds a copy `δ` above it out to `√(2Hδ - δ²)`, where asked on the copy it holds `δ` | Proven |
| `Ball.loose_reach` | With a bound `L > 1` no height holds a copy wider than `δ / √(L² - 1)` | Proven |
| `Convex.minorant_of_convex`, `air_halfspace`, `solid_behind` | A convex field lies over its tangent: one point with its slope proves a half-space of air | Proven |
| `Convex.inside_hull` | A convex field is at most its greatest corner value on a triangle: a triangle with its corners on the surface is inside the matter | Proven |
| `Convex.cap_below`, `cap_of_air` | A convex body with a point under a plane and none on it is all under it | Proven |
| `Convex.push_in` | Planes pushed out by `δ` hold a body within `δ / c` of the one they held (`c` the least their normals have along one direction): a wedge is held by its two planes | Proven |
| `Step.miss_ahead`, `tangent_step`, `chord_hit` | Along a ray through convex air: a slope that does not fall ends a miss at one point, a falling one steps `g / -m` (over the slope along the ray, not the bound), and the chord bounds the root from the other side | Proven |
| `Step.step_min`, `step_max` | Steps join as fields do: a union's is the lesser, an intersection's the greater | Proven |
| `checks/air.py` | A far point's reach by bound, and a grazing ray's evaluations by ball and by tangent steps | Numbers only |

#### To carry into wrela next

1. **Tangent steps for a grazing ray in a brick** (`Step.tangent_step`): a ray that grazes an
   edge takes `g / -m` steps where the samples' slope along the ray falls, and ends a miss at
   one point where it does not (`miss_ahead`). At an eased edge a ray takes 4, 6 and 10
   evaluations (median, 9 in 10, most) where ball steps take 5 to 7, 11 to 16 and the cap of 34
   (`checks/air.py`). The store's eye's rays (`box_fs`) and its rays toward the sun march near
   outlines most.
2. **A brick of air from one point** (`Ball.air_ball`, `Ball.loose_reach`): a brick whose
   samples all read more than its half diagonal holds no surface; a bound near 1 is what makes
   a far point pay (`Ball.loose_reach`: a bound 3% loose costs a far point most of its reach).
3. **A part that says it is convex** (`Convex.air_halfspace`): one point and its slope prove a
   half-space of air, for the tree of a kind (docs/plans/samples-engine.md, phase 3: an empty
   node by proof).

### Next

- Second-order enclosures: the form, how it composes through `smin` and the maps, the remainder.
- Motion by structure: when a displaced surface is a graph over its rest surface.
- Steepness rules for std's and the kit's operators.
