/-
Air from points, part 1: a ball.

Engine: `lib/engine/mesh/outline.wrela` (the outline's watch), `lib/engine/mesh/proof.wrela`
(`solve_cell_ray_lipschitz_grad`: a step of `f / lipschitz` along a ray is the same ball).

A sheet certificate (`Theory/Sheet`) asks the field's ENCLOSURE over a cell for a slab. Where the
enclosure is poor (a crease, a turned or carved part) it gives none, the cell is given an exact
cell, and each of its pixels pays a ray's march. This part asks the field itself, at points:

* `air_ball`, `solid_ball`: a point where the field reads `v` has no surface within `v / L` of
  it, `L` a bound on how fast the field changes (the engine's `lipschitz`). No enclosure.
* `hull_in_ball`, `copy_is_air`: a ball that holds a triangle's corners holds the triangle, so a
  copy of a mesh's triangle pushed out by `δ` is air where one ball holds its three corners.
* `far_corner`, `held_from_afar`: WHERE to ask. A point `H` above the mesh, over a copy `δ`
  above it whose corners are within `R` of the point's foot: a ball of radius `H` (what a true
  distance reads there, the surface at the mesh) holds the copy when `R² + δ² < 2 H δ`. Asked on
  the copy itself the ball's radius is `δ`; asked from `H` it holds a disc of radius
  `√(2 H δ - δ²)`. So a copy `R` wide wants one point at `H > (R² + δ²) / 2δ`, not `(R / δ)²`
  points.
* `loose_reach`: what a loose bound costs. If the field reads `H` but its bound is `L > 1`, the
  ball is `H / L`, and whatever `H` is taken the copy it holds is no wider than `δ / √(L² - 1)`:
  3.1 δ at `L = 1.05`, 1.5 δ at 1.2, 0.58 δ at 2. A bound near 1 is what makes a far point pay.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Air

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **A point's ball of air.** Where the field changes by at most `L` a metre between `q` and
`p`, and `p` is nearer `q` than `f q / L`, `p` is air. -/
theorem air_ball {f : E → ℝ} {L : ℝ} {q p : E}
    (hlip : |f p - f q| ≤ L * ‖p - q‖) (hnear : L * ‖p - q‖ < f q) : 0 < f p := by
  have h := (abs_le.mp hlip).1
  linarith

omit [InnerProductSpace ℝ E] in
/-- The same inside: a point where the field reads `-v` has matter all round it to `v / L`. -/
theorem solid_ball {f : E → ℝ} {L : ℝ} {q p : E}
    (hlip : |f p - f q| ≤ L * ‖p - q‖) (hnear : L * ‖p - q‖ < -f q) : f p < 0 := by
  have h := (abs_le.mp hlip).2
  linarith

/-- A ball that holds a set's points holds its hull: three corners, and so their triangle. -/
theorem hull_in_ball {s : Set E} {q : E} {ρ : ℝ} (hs : ∀ a ∈ s, ‖a - q‖ < ρ) {p : E}
    (hp : p ∈ convexHull ℝ s) : ‖p - q‖ < ρ := by
  have hsub : s ⊆ Metric.ball q ρ := fun a ha => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hs a ha
  have h := convexHull_min hsub (convex_ball q ρ) hp
  rwa [Metric.mem_ball, dist_eq_norm] at h

/-- **A copy held by one point.** If the corners of a copy are each nearer `q` than `f q / L`,
every point of the copy is air. -/
theorem copy_is_air {f : E → ℝ} {L : ℝ} (hL : 0 < L) {q : E} {s : Set E}
    (hlip : ∀ p, |f p - f q| ≤ L * ‖p - q‖) (hs : ∀ a ∈ s, ‖a - q‖ < f q / L) {p : E}
    (hp : p ∈ convexHull ℝ s) : 0 < f p := by
  have h1 : ‖p - q‖ < f q / L := hull_in_ball hs hp
  have h2 : L * ‖p - q‖ < L * (f q / L) := mul_lt_mul_of_pos_left h1 hL
  have h3 : L * (f q / L) = f q := by field_simp
  rw [h3] at h2
  exact air_ball (hlip p) h2

/-- A corner of the copy (`u` along the mesh from the foot `g`, `δ` above it) seen from the
point `H` above the foot. -/
theorem far_corner {g n u : E} {δ H : ℝ} (hn : ‖n‖ = 1) (hu : ⟪u, n⟫ = 0) :
    ‖(g + u + δ • n) - (g + H • n)‖ ^ 2 = ‖u‖ ^ 2 + (H - δ) ^ 2 := by
  have e : (g + u + δ • n) - (g + H • n) = u + (δ - H) • n := by
    rw [sub_smul]
    abel
  rw [e, norm_add_sq_real, inner_smul_right, hu, norm_smul, hn, Real.norm_eq_abs, mul_zero,
    mul_zero, add_zero, mul_one, sq_abs]
  ring

/-- **Asked from afar.** A ball of radius `H` about the point `H` above the mesh holds every
corner of the copy within `R` of its foot, when `R² + δ² < 2 H δ`. -/
theorem held_from_afar {g n u : E} {δ H R : ℝ} (hn : ‖n‖ = 1) (hu : ⟪u, n⟫ = 0)
    (hR : ‖u‖ ≤ R) (hH : 0 < H) (h : R ^ 2 + δ ^ 2 < 2 * H * δ) :
    ‖(g + u + δ • n) - (g + H • n)‖ < H := by
  have h1 := far_corner (g := g) (δ := δ) (H := H) hn hu
  have h2 : ‖u‖ ^ 2 ≤ R ^ 2 := by
    have := norm_nonneg u
    nlinarith
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_self_le_mul_self hH.le hc]

/-- **A loose bound's reach.** A field that reads `H` at the point with a bound `L > 1` has a
ball of `H / L` there. Whatever `H`, the square of the widest copy it holds, `(H / L)² - (H -
δ)²`, is at most `δ² / (L² - 1)`. -/
theorem loose_reach {δ H L : ℝ} (hL : 1 < L) :
    H ^ 2 / L ^ 2 - (H - δ) ^ 2 ≤ δ ^ 2 / (L ^ 2 - 1) := by
  have h1 : 0 < L ^ 2 - 1 := by nlinarith
  have h2 : 0 < L ^ 2 := by positivity
  have hne : L ^ 2 - 1 ≠ 0 := ne_of_gt h1
  have hL0 : L ≠ 0 := by positivity
  have key : δ ^ 2 / (L ^ 2 - 1) - (H ^ 2 / L ^ 2 - (H - δ) ^ 2) =
      ((L ^ 2 - 1) * H - L ^ 2 * δ) ^ 2 / (L ^ 2 * (L ^ 2 - 1)) := by
    field_simp
    ring
  have hnn : 0 ≤ ((L ^ 2 - 1) * H - L ^ 2 * δ) ^ 2 / (L ^ 2 * (L ^ 2 - 1)) :=
    div_nonneg (sq_nonneg _) (mul_pos h2 h1).le
  linarith

end Theory.Air
