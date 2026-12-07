/-
Adaptive Degree-1/2/3 Bernstein Polynomial Surrogates and 1D Bézier Clipping Root Containment
(`docs/plans/compiler-frontier.md` §11; `toolchain/ir/src/derive/bernstein.rs`;
Nishita, Sederberg & Kakimoto, SIGGRAPH 1990).

Proved here (0 `sorry`):
* `bern1_nonneg`, `bern2_nonneg`, `bern3_nonneg`: non-negativity of Bernstein basis polynomials on `[0, 1]`.
* `bern1_sum`, `bern2_sum`, `bern3_sum`: exact partition of unity `∑ B_{i,d}(t) = 1`.
* `elevate_1_to_2`, `elevate_2_to_3`: exact degree elevation preserving polynomial values identically.
* `convex_hull_1`, `convex_hull_2`, `convex_hull_3`: convex-hull enclosure soundness
  `min c_i ≤ P(t) ≤ max c_i` for all `t ∈ [0, 1]`.
* `tensor3_convex_hull`: 3D tensor-product Bernstein convex-hull soundness on `[0, 1]^3`.
* `power_to_bern3_eq`: exact identity converting a ray-restricted cubic `a0 + a1*t + a2*t^2 + a3*t^3`
  on `[0, 1]` into cubic Bernstein control points `[b0, b1, b2, b3]`.
* `bezier_clip_reject_pos`, `bezier_clip_reject_neg`: convex-hull root rejection soundness (zero false misses).
* `bezier_clip_root_containment`: if every control point lies above the linear lower hull
  `L(t) = α * t + β` (i.e. `b_i ≥ L(i / 3)`), then `P(t) ≥ L(t)` on `[0, 1]`, so any root
  `P(t*) = 0` with `t* ∈ [0, 1]` satisfies `L(t*) ≤ 0`, proving Bézier clipping never discards a root.
-/
module

public import Mathlib.Tactic

@[expose] public section

namespace Theory.Bernstein

/-- Unit interval predicate `t ∈ [0, 1]`. -/
def InUnit (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1

/-- Degree-1 Bernstein polynomial `B_1(b0, b1; t)`. -/
def eval1 (b0 b1 t : ℝ) : ℝ :=
  (1 - t) * b0 + t * b1

/-- Degree-2 Bernstein polynomial `B_2(b0, b1, b2; t)`. -/
def eval2 (b0 b1 b2 t : ℝ) : ℝ :=
  (1 - t) * (1 - t) * b0 + 2 * t * (1 - t) * b1 + t * t * b2

/-- Degree-3 Bernstein polynomial `B_3(b0, b1, b2, b3; t)`. -/
def eval3 (b0 b1 b2 b3 t : ℝ) : ℝ :=
  (1 - t) ^ 3 * b0 + 3 * t * (1 - t) ^ 2 * b1 + 3 * t ^ 2 * (1 - t) * b2 + t ^ 3 * b3

theorem bern1_sum (t : ℝ) : (1 - t) + t = 1 := by
  ring

theorem bern2_sum (t : ℝ) : (1 - t) * (1 - t) + 2 * t * (1 - t) + t * t = 1 := by
  ring

theorem bern3_sum (t : ℝ) :
    (1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1 := by
  ring

theorem bern1_nonneg {t : ℝ} (ht : InUnit t) : 0 ≤ 1 - t ∧ 0 ≤ t := by
  rcases ht with ⟨h0, h1⟩
  exact ⟨by linarith, h0⟩

theorem bern2_nonneg {t : ℝ} (ht : InUnit t) :
    0 ≤ (1 - t) * (1 - t) ∧ 0 ≤ 2 * t * (1 - t) ∧ 0 ≤ t * t := by
  rcases ht with ⟨h0, h1⟩
  have h1t : 0 ≤ 1 - t := by linarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem bern3_nonneg {t : ℝ} (ht : InUnit t) :
    0 ≤ (1 - t) ^ 3 ∧ 0 ≤ 3 * t * (1 - t) ^ 2 ∧ 0 ≤ 3 * t ^ 2 * (1 - t) ∧ 0 ≤ t ^ 3 := by
  rcases ht with ⟨h0, h1⟩
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Exact degree elevation from degree 1 to degree 2. -/
theorem elevate_1_to_2 (b0 b1 t : ℝ) :
    eval2 b0 ((b0 + b1) / 2) b1 t = eval1 b0 b1 t := by
  unfold eval1 eval2
  ring

/-- Exact degree elevation from degree 2 to degree 3. -/
theorem elevate_2_to_3 (b0 b1 b2 t : ℝ) :
    eval3 b0 ((b0 + 2 * b1) / 3) ((2 * b1 + b2) / 3) b2 t = eval2 b0 b1 b2 t := by
  unfold eval2 eval3
  ring

/-- Exact power-to-Bernstein conversion for a ray-restricted cubic `a0 + a1*t + a2*t^2 + a3*t^3`. -/
theorem power_to_bern3_eq (a0 a1 a2 a3 t : ℝ) :
    eval3 a0 (a0 + a1 / 3) (a0 + (2 * a1 + a2) / 3) (a0 + a1 + a2 + a3) t
      = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
  unfold eval3
  ring

/-- Convex-hull enclosure soundness for degree-1 Bernstein polynomials. -/
theorem convex_hull_1 {b0 b1 lo hi t : ℝ} (ht : InUnit t)
    (hl0 : lo ≤ b0) (hl1 : lo ≤ b1) (hh0 : b0 ≤ hi) (hh1 : b1 ≤ hi) :
    lo ≤ eval1 b0 b1 t ∧ eval1 b0 b1 t ≤ hi := by
  rcases bern1_nonneg ht with ⟨w0, w1⟩
  unfold eval1
  constructor
  · nlinarith
  · nlinarith

/-- Convex-hull enclosure soundness for degree-2 Bernstein polynomials. -/
theorem convex_hull_2 {b0 b1 b2 lo hi t : ℝ} (ht : InUnit t)
    (hl0 : lo ≤ b0) (hl1 : lo ≤ b1) (hl2 : lo ≤ b2)
    (hh0 : b0 ≤ hi) (hh1 : b1 ≤ hi) (hh2 : b2 ≤ hi) :
    lo ≤ eval2 b0 b1 b2 t ∧ eval2 b0 b1 b2 t ≤ hi := by
  rcases bern2_nonneg ht with ⟨w0, w1, w2⟩
  have hsum := bern2_sum t
  unfold eval2
  constructor
  · nlinarith
  · nlinarith

/-- Convex-hull enclosure soundness for degree-3 Bernstein polynomials. -/
theorem convex_hull_3 {b0 b1 b2 b3 lo hi t : ℝ} (ht : InUnit t)
    (hl0 : lo ≤ b0) (hl1 : lo ≤ b1) (hl2 : lo ≤ b2) (hl3 : lo ≤ b3)
    (hh0 : b0 ≤ hi) (hh1 : b1 ≤ hi) (hh2 : b2 ≤ hi) (hh3 : b3 ≤ hi) :
    lo ≤ eval3 b0 b1 b2 b3 t ∧ eval3 b0 b1 b2 b3 t ≤ hi := by
  rcases bern3_nonneg ht with ⟨w0, w1, w2, w3⟩
  have hsum := bern3_sum t
  unfold eval3
  constructor
  · nlinarith
  · nlinarith

/-- 3D tensor-product convex-hull soundness: any finite non-negative partition of unity weighting
    coefficients bounded in `[lo, hi]` evaluates inside `[lo, hi]` (covering degree 1/2/3 3D
    tensor-product Bernstein surrogates over `[0, 1]^3`). -/
theorem tensor3_convex_hull {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (lo hi : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hlo : ∀ i ∈ s, lo ≤ c i) (hhi : ∀ i ∈ s, c i ≤ hi) :
    lo ≤ (∑ i ∈ s, w i * c i) ∧ (∑ i ∈ s, w i * c i) ≤ hi := by
  constructor
  · calc lo = (∑ i ∈ s, w i) * lo := by rw [hsum, one_mul]
      _ = ∑ i ∈ s, w i * lo := by rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ s, w i * c i := by
        apply Finset.sum_le_sum
        intro i hi'
        exact mul_le_mul_of_nonneg_left (hlo i hi') (hw i hi')
  · calc ∑ i ∈ s, w i * c i
        ≤ ∑ i ∈ s, w i * hi := by
          apply Finset.sum_le_sum
          intro i hi'
          exact mul_le_mul_of_nonneg_left (hhi i hi') (hw i hi')
      _ = (∑ i ∈ s, w i) * hi := by rw [Finset.sum_mul]
      _ = hi := by rw [hsum, one_mul]

/-- Bézier clipping strictly positive hull rejection: zero false misses. -/
theorem bezier_clip_reject_pos {b0 b1 b2 b3 t : ℝ} (ht : InUnit t)
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) :
    0 < eval3 b0 b1 b2 b3 t := by
  let m := min (min b0 b1) (min b2 b3)
  have hm : 0 < m := by
    simp only [m, lt_min_iff]
    exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  have hge := (convex_hull_3 (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) ht
    (lo := m) (hi := max (max b0 b1) (max b2 b3))
    (by simp [m]) (by simp [m]) (by simp [m]) (by simp [m])
    (by simp) (by simp) (by simp) (by simp)).1
  linarith

/-- Bézier clipping strictly negative hull rejection: zero false misses. -/
theorem bezier_clip_reject_neg {b0 b1 b2 b3 t : ℝ} (ht : InUnit t)
    (h0 : b0 < 0) (h1 : b1 < 0) (h2 : b2 < 0) (h3 : b3 < 0) :
    eval3 b0 b1 b2 b3 t < 0 := by
  let M := max (max b0 b1) (max b2 b3)
  have hM : M < 0 := by
    simp only [M, max_lt_iff]
    exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  have hle := (convex_hull_3 (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) ht
    (lo := min (min b0 b1) (min b2 b3)) (hi := M)
    (by simp) (by simp) (by simp) (by simp)
    (by simp [M]) (by simp [M]) (by simp [M]) (by simp [M])).2
  linarith

/-- Linear reproduction of degree-3 Bernstein abscissae `(0, 1/3, 2/3, 1)`. -/
theorem bern3_linear_reproduction (α β t : ℝ) :
    eval3 β (α * (1 / 3) + β) (α * (2 / 3) + β) (α + β) t = α * t + β := by
  unfold eval3
  ring

/-- 1D Bézier clipping root containment (Nishita et al., SIGGRAPH 1990):
    if a linear lower bound `L(t) = α * t + β` lies below all 4 cubic Bernstein control points
    `(i / 3, b_i)`, then `L(t) ≤ P(t)` everywhere on `[0, 1]`; hence every root `P(t*) = 0` in
    `[0, 1]` MUST satisfy `L(t*) ≤ 0`, so clipping where `L(t) > 0` never discards a root. -/
theorem bezier_clip_root_containment {b0 b1 b2 b3 α β t : ℝ} (ht : InUnit t)
    (h0 : β ≤ b0)
    (h1 : α * (1 / 3) + β ≤ b1)
    (h2 : α * (2 / 3) + β ≤ b2)
    (h3 : α + β ≤ b3)
    (hroot : eval3 b0 b1 b2 b3 t = 0) :
    α * t + β ≤ 0 := by
  rcases bern3_nonneg ht with ⟨w0, w1, w2, w3⟩
  have hlin := bern3_linear_reproduction α β t
  have hle : eval3 β (α * (1 / 3) + β) (α * (2 / 3) + β) (α + β) t ≤ eval3 b0 b1 b2 b3 t := by
    unfold eval3
    nlinarith
  linarith

end Theory.Bernstein
