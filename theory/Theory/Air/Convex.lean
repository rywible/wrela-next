/-
Air from points, part 2: a half-space. What a point says where the field is convex.

Engine: nothing yet. `lib/kit/shapes` makes its things of boards, turned and moulded parts: a
board's distance is convex, a turned part's is the least or the most of cones'. The census in
`README.md` says how many cells that is.

A ball (part 1) is what a point says of ANY field with a bound. Where the field is convex over a
region `U` (its matter there a convex body) a point says far more:

* `Minorant`, `air_halfspace`, `solid_behind`: the plane under a convex field at `q` (its
  tangent, `minorant_of_convex`) is under it everywhere in `U`. So one point with its slope
  proves a HALF-SPACE of air, not a ball, and all the matter in `U` lies behind one plane.
* `inside_hull`: a convex field is at most its greatest corner value on a triangle. A mesh whose
  corners are on the surface is inside the matter: no extra, with no proof asked of the field.
* `cap_below`: a convex body with a point under a plane and no point on it is all under it. So
  air on ONE flat patch `δ` above a triangle holds the whole body under it: the sandwich's outer
  copy is the whole proof, and the inner copy is `inside_hull`.
* `push_in`: planes pushed out by `δ` hold a body no further than `δ / c` from the one they held,
  `c` the least the planes' normals have along one direction. Two faces at a right angle:
  `δ √2`. A wedge is held as a sheet is, by its two planes.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Air

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A plane through `f`'s value at `q`, with slope `g`, that is under `f` on `U`. -/
def Minorant (f : E → ℝ) (U : Set E) (q g : E) : Prop :=
  ∀ p ∈ U, f q + ⟪g, p - q⟫ ≤ f p

/-- **A point's half-space of air.** Where the plane under the field is above 0, so is the
field. -/
theorem air_halfspace {f : E → ℝ} {U : Set E} {q g p : E} (h : Minorant f U q g) (hp : p ∈ U)
    (hpos : 0 < f q + ⟪g, p - q⟫) : 0 < f p :=
  lt_of_lt_of_le hpos (h p hp)

/-- All the matter in `U` is behind the plane. -/
theorem solid_behind {f : E → ℝ} {U : Set E} {q g p : E} (h : Minorant f U q g) (hp : p ∈ U)
    (hs : f p ≤ 0) : ⟪g, p - q⟫ ≤ -f q := by
  have := h p hp
  linarith

/-- **A convex field lies over its tangent.** `g` is the field's slope at `q`: along the way to
each `p` of `U` the field's derivative at `q` is `⟪g, p - q⟫`. -/
theorem minorant_of_convex {f : E → ℝ} {U : Set E} (hf : ConvexOn ℝ U f) {q g : E} (hq : q ∈ U)
    (hg : ∀ p ∈ U, HasDerivAt (fun t : ℝ => f (q + t • (p - q))) ⟪g, p - q⟫ 0) :
    Minorant f U q g := by
  intro p hp
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ => f (q + t • (p - q))) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxU : q + x • (p - q) ∈ U := hf.1.add_smul_sub_mem hq hp hx
    have hyU : q + y • (p - q) ∈ U := hf.1.add_smul_sub_mem hq hp hy
    have e : q + (a • x + b • y) • (p - q) =
        a • (q + x • (p - q)) + b • (q + y • (p - q)) := by
      have hq1 : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add, add_smul, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
      nth_rewrite 1 [← hq1]
      abel
    show f (q + (a • x + b • y) • (p - q)) ≤
      a • f (q + x • (p - q)) + b • f (q + y • (p - q))
    rw [e]
    exact hf.2 hxU hyU ha hb hab
  have h := hconv.le_slope_of_hasDerivAt (by simp) (by simp) one_pos (hg p hp)
  have hs : slope (fun t : ℝ => f (q + t • (p - q))) 0 1 = f p - f q := by
    simp [slope_def_field]
  rw [hs] at h
  linarith

/-- **No extra, for nothing.** A convex field is at most `τ` on the hull of points where it is
at most `τ`: a triangle with its corners on the surface is in the matter. -/
theorem inside_hull {f : E → ℝ} {U : Set E} (hf : ConvexOn ℝ U f) {s : Set E} (hsU : s ⊆ U)
    {τ : ℝ} (hs : ∀ v ∈ s, f v ≤ τ) {p : E} (hp : p ∈ convexHull ℝ s) : f p ≤ τ := by
  obtain ⟨y, hy, hle⟩ := hf.exists_ge_of_mem_convexHull hsU hp
  exact le_trans hle (hs y hy)

/-- **The cap.** A convex body with a point under the plane `⟪n, ·⟫ = c` and no point on it is
all under it. -/
theorem cap_below {S : Set E} (hS : Convex ℝ S) {n : E} {c : ℝ}
    (hplane : ∀ p ∈ S, ⟪n, p⟫ ≠ c) {v : E} (hv : v ∈ S) (hvc : ⟪n, v⟫ < c) :
    ∀ p ∈ S, ⟪n, p⟫ < c := by
  intro p hp
  by_contra hnot
  rw [not_lt] at hnot
  have hgt : c < ⟪n, p⟫ := lt_of_le_of_ne hnot (Ne.symm (hplane p hp))
  have hden : 0 < ⟪n, p⟫ - ⟪n, v⟫ := by linarith
  set t : ℝ := (c - ⟪n, v⟫) / (⟪n, p⟫ - ⟪n, v⟫) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    linarith
  have hm : v + t • (p - v) ∈ S := hS.add_smul_sub_mem hv hp ⟨ht0, ht1⟩
  have hval : ⟪n, v + t • (p - v)⟫ = c := by
    rw [inner_add_right, inner_smul_right, inner_sub_right, ht]
    field_simp
    ring
  exact hplane _ hm hval

/-- The cap, from the field: where a convex field is air on the plane's part in `U`, and has
matter at a point of `U` under the plane, all its matter in `U` is under the plane. -/
theorem cap_of_air {f : E → ℝ} {U : Set E} (hf : ConvexOn ℝ U f) {n : E} {c : ℝ}
    (hair : ∀ p ∈ U, ⟪n, p⟫ = c → 0 < f p) {v : E} (hvU : v ∈ U) (hv : f v ≤ 0)
    (hvc : ⟪n, v⟫ < c) {p : E} (hpU : p ∈ U) (hp : f p ≤ 0) : ⟪n, p⟫ < c := by
  have hS : Convex ℝ {x ∈ U | f x ≤ 0} := hf.convex_le 0
  refine cap_below hS (fun x hx hxc => ?_) (v := v) ⟨hvU, hv⟩ hvc p ⟨hpU, hp⟩
  exact absurd hx.2 (not_le.mpr (hair x hx.1 hxc))

/-- **Planes pushed out.** If `p` is within `δ` of every plane `⟪n i, ·⟫ ≤ d i` and `b` is a
direction every normal has at least `c` along, then `p - (δ / c) b` is behind every plane: the
pushed body is within `δ / c` of the body (`‖b‖ = 1`). -/
theorem push_in {ι : Type*} {n : ι → E} {d : ι → ℝ} {b p : E} {δ c : ℝ} (hδ : 0 ≤ δ)
    (hc : 0 < c) (hb : ∀ i, c ≤ ⟪n i, b⟫) (hp : ∀ i, ⟪n i, p⟫ ≤ d i + δ) :
    ∀ i, ⟪n i, p - (δ / c) • b⟫ ≤ d i := by
  intro i
  rw [inner_sub_right, inner_smul_right]
  have h1 : δ ≤ δ / c * ⟪n i, b⟫ := by
    have : δ / c * c ≤ δ / c * ⟪n i, b⟫ :=
      mul_le_mul_of_nonneg_left (hb i) (div_nonneg hδ hc.le)
    have e : δ / c * c = δ := by field_simp
    linarith
  linarith [hp i]

end Theory.Air
