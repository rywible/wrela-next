/-
Air from points, part 3: a step. What a point on a ray says where the field is convex along it.

Engine: a ray through a brick's samples (`march::store`, `box_fs`: up to `BOX_STEPS` steps of
the distance read between its samples) and the marcher's (`march::march`, steps of
`f / lipschitz`).

`g t` is the field along a ray. A step of `g / L` is the ball of part 1 on the ray. A ray that
passes a surface at a grazing angle keeps `g` small all the way and takes the most steps: an
outline is where rays graze. Where `g` is convex (the ray crosses a convex
part's air), with `m` its slope at `t`:

* `miss_ahead`: `g t > 0` and `m ≥ 0`: nothing ahead, however far. One point ends a miss.
* `tangent_step`: `m < 0`: no surface before `t + g t / -m`. The step is over the SLOPE ALONG
  THE RAY, not over the bound `L`: a grazing ray's slope is near 0 and its step is long.
* `chord_hit`: a convex `g` is under its chord, so where the chord from `(a, g a)` to `(b, g b)`
  is at or under 0 the ray is in matter: the root is between the tangent's and the chord's.
* `step_min`, `step_max`: steps join as the fields do. A union's step is the lesser of its
  parts', an intersection's the greater: each part steps by its own slope.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Air

/-- A line through `g`'s value at `t`, with slope `m`, that is under `g` on `I`. -/
def Under (g : ℝ → ℝ) (I : Set ℝ) (t m : ℝ) : Prop :=
  ∀ s ∈ I, g t + m * (s - t) ≤ g s

/-- **A miss, from one point.** Air at `t` and a slope that does not fall: air all the way on. -/
theorem miss_ahead {g : ℝ → ℝ} {I : Set ℝ} {t m : ℝ} (h : Under g I t m) (hpos : 0 < g t)
    (hm : 0 ≤ m) {s : ℝ} (hs : s ∈ I) (hts : t ≤ s) : 0 < g s := by
  have h1 := h s hs
  have h2 : 0 ≤ m * (s - t) := mul_nonneg hm (by linarith)
  linarith

/-- **The tangent's step.** Air at `t` and a falling slope `m`: air until `t + g t / -m`. -/
theorem tangent_step {g : ℝ → ℝ} {I : Set ℝ} {t m : ℝ} (h : Under g I t m) (hm : m < 0)
    {s : ℝ} (hs : s ∈ I) (hstep : s < t + g t / -m) : 0 < g s := by
  have h1 := h s hs
  have hneg : 0 < -m := by linarith
  have h2 : (s - t) * -m < g t := by
    have : s - t < g t / -m := by linarith
    calc (s - t) * -m < g t / -m * -m := mul_lt_mul_of_pos_right this hneg
      _ = g t := div_mul_cancel₀ (g t) hneg.ne'
  nlinarith

/-- **The chord's hit.** A convex `g` is under its chord: where the chord is at or under 0, so
is `g`. `w` is how far along `[a, b]` the point is. -/
theorem chord_hit {g : ℝ → ℝ} {I : Set ℝ} (hg : ConvexOn ℝ I g) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hchord : (1 - w) * g a + w * g b ≤ 0) :
    g ((1 - w) * a + w * b) ≤ 0 := by
  have h := hg.2 ha hb (by linarith : 0 ≤ 1 - w) hw0 (by ring : 1 - w + w = 1)
  simp only [smul_eq_mul] at h
  linarith

/-- A union's step: air of both parts as far as the lesser of their steps. -/
theorem step_min {g₁ g₂ : ℝ → ℝ} {t r₁ r₂ : ℝ}
    (h₁ : ∀ s, t ≤ s → s < r₁ → 0 < g₁ s) (h₂ : ∀ s, t ≤ s → s < r₂ → 0 < g₂ s) {s : ℝ}
    (hts : t ≤ s) (hs : s < min r₁ r₂) : 0 < min (g₁ s) (g₂ s) :=
  lt_min (h₁ s hts (lt_of_lt_of_le hs (min_le_left _ _)))
    (h₂ s hts (lt_of_lt_of_le hs (min_le_right _ _)))

/-- An intersection's step: air of either part is air, so as far as the greater of their
steps. -/
theorem step_max {g₁ g₂ : ℝ → ℝ} {t r₁ r₂ : ℝ}
    (h₁ : ∀ s, t ≤ s → s < r₁ → 0 < g₁ s) (h₂ : ∀ s, t ≤ s → s < r₂ → 0 < g₂ s) {s : ℝ}
    (hts : t ≤ s) (hs : s < max r₁ r₂) : 0 < max (g₁ s) (g₂ s) := by
  rcases lt_max_iff.mp hs with h | h
  · exact lt_max_of_lt_left (h₁ s hts h)
  · exact lt_max_of_lt_right (h₂ s hts h)

end Theory.Air
