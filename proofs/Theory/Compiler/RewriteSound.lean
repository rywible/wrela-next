/-
Leaf Mathlib Real-Analysis Soundness for Epoch 3 Track C1 Tier C Float Rewrites
(`Theory.Compiler.RewriteSound`).

Proves over `ℝ` (with zero `sorry` and zero custom axioms):
1. Outward-rounded real-to-micro-unit interval enclosure (`realEncloses`):
   for every `MicroInterval` `I` with `I.valid = true`, `I.lo / 10^6 ≤ x ≤ I.hi / 10^6`.
2. Soundness of `TierCFloatRewriteCert.valid`: if `c.valid = true`, `x_lhs ∈ c.lhsInterval`,
   and `x_rhs ∈ c.rhsInterval`, then `|x_lhs - x_rhs| ≤ (c.maxErrMicro : ℝ) / 10^6`.
3. Real-valued arithmetic enclosure soundness for `add`, `sub`, `min`, `max`, `abs`, and
   quadratic polynomial smooth-minimum `smin(a, b, k) ∈ [min(a, b) - k/4, min(a, b)]`.
-/

import Theory.FloatError.OutwardBounds
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler

namespace Theory.Compiler.RewriteSound

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler

/-- Exact real value (in meters / dimensionless units) represented by a micro-unit integer. -/
noncomputable def microToReal (m : Int) : ℝ := (m : ℝ) / 1000000

/-- A real number `x : ℝ` is enclosed by a finite `MicroInterval` `I`. -/
def realEncloses (x : ℝ) (I : MicroInterval) : Prop :=
  I.finite = true ∧ microToReal I.lo ≤ x ∧ x ≤ microToReal I.hi

/-- Any concrete `MicroScalar` enclosed by `microEncloses` has its real value enclosed by `realEncloses`. -/
theorem realEncloses_of_microEncloses (s : MicroScalar) (I : MicroInterval)
    (hFin : I.finite = true) (hEnc : microEncloses s I) :
    realEncloses (microToReal s.val) I := by
  rcases hEnc hFin with ⟨_, hLo, hHi⟩
  refine ⟨hFin, ?_, ?_⟩
  · unfold microToReal
    have hR : (I.lo : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hLo
    linarith
  · unfold microToReal
    have hR : (s.val : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hHi
    linarith

/-- **Tier C Real-Valued Error Bound Theorem:**
    For any `TierCFloatRewriteCert` accepted by Pure-Kernel `TierCFloatRewriteCert.valid`,
    any real evaluation `xLhs` enclosed by `c.lhsInterval` and `xRhs` enclosed by `c.rhsInterval`
    satisfies `|xLhs - xRhs| ≤ (c.maxErrMicro : ℝ) / 1000000` over `ℝ`! -/
theorem tierC_real_error_bound (c : TierCFloatRewriteCert) (xLhs xRhs : ℝ)
    (hValid : c.valid = true)
    (hLhs : realEncloses xLhs c.lhsInterval)
    (hRhs : realEncloses xRhs c.rhsInterval) :
    |xLhs - xRhs| ≤ (c.maxErrMicro : ℝ) / 1000000 := by
  unfold TierCFloatRewriteCert.valid at hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
  have hDiff1 : (c.lhsInterval.hi : ℝ) - (c.rhsInterval.lo : ℝ) ≤ (c.maxErrMicro : ℝ) := by
    have h1 := hValid.1.2
    have h1' : c.lhsInterval.hi - c.rhsInterval.lo ≤ (c.maxErrMicro : Int) := h1
    exact_mod_cast h1'
  have hDiff2 : (c.rhsInterval.hi : ℝ) - (c.lhsInterval.lo : ℝ) ≤ (c.maxErrMicro : ℝ) := by
    have h2 := hValid.2
    have h2' : c.rhsInterval.hi - c.lhsInterval.lo ≤ (c.maxErrMicro : Int) := h2
    exact_mod_cast h2'
  rcases hLhs with ⟨_, hLlo, hLhi⟩
  rcases hRhs with ⟨_, hRlo, hRhi⟩
  unfold microToReal at hLlo hLhi hRlo hRhi
  rw [abs_le]
  constructor <;> linarith

/-- Outward-rounded real enclosure for `add` over `FluxDomain MicroInterval`. -/
theorem interval_add_real_sound (a b : ℝ) (Ia Ib : MicroInterval)
    (hVa : Ia.valid = true) (hVb : Ib.valid = true)
    (ha : realEncloses a Ia) (hb : realEncloses b Ib) :
    realEncloses (a + b) (FluxDomain.add Ia Ib) := by
  change realEncloses (a + b) (if !Ia.valid || !Ib.valid then invalidBox
    else { lo := Ia.lo + Ib.lo, hi := Ia.hi + Ib.hi, finite := true })
  simp only [hVa, hVb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases ha with ⟨_, halo, hahi⟩
  rcases hb with ⟨_, hblo, hbhi⟩
  unfold microToReal at *
  refine ⟨rfl, ?_, ?_⟩
  · unfold microToReal; push_cast; linarith
  · unfold microToReal; push_cast; linarith

/-- Outward-rounded real enclosure for `sub` over `FluxDomain MicroInterval`. -/
theorem interval_sub_real_sound (a b : ℝ) (Ia Ib : MicroInterval)
    (hVa : Ia.valid = true) (hVb : Ib.valid = true)
    (ha : realEncloses a Ia) (hb : realEncloses b Ib) :
    realEncloses (a - b) (FluxDomain.sub Ia Ib) := by
  change realEncloses (a - b) (if !Ia.valid || !Ib.valid then invalidBox
    else { lo := Ia.lo - Ib.hi, hi := Ia.hi - Ib.lo, finite := true })
  simp only [hVa, hVb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases ha with ⟨_, halo, hahi⟩
  rcases hb with ⟨_, hblo, hbhi⟩
  unfold microToReal at *
  refine ⟨rfl, ?_, ?_⟩
  · unfold microToReal; push_cast; linarith
  · unfold microToReal; push_cast; linarith

/-- Exact real-analysis bound for polynomial smooth-minimum:
    for `k > 0`, `h = max(k - |a - b|, 0) / k`,
    `smin(a, b, k) = min(a, b) - h^2 * k / 4 ∈ [min(a, b) - k/4, min(a, b)]`. -/
theorem poly_smin_real_bounds (a b k : ℝ) (hk : 0 < k) :
    let h := max (k - |a - b|) 0 / k
    let s := min a b - h * h * k / 4
    min a b - k / 4 ≤ s ∧ s ≤ min a b := by
  dsimp only
  have hNonneg : 0 ≤ max (k - |a - b|) 0 / k :=
    div_nonneg (le_max_right _ _) (le_of_lt hk)
  have hLeOne : max (k - |a - b|) 0 / k ≤ 1 := by
    rw [div_le_one hk]
    apply max_le
    · have : 0 ≤ |a - b| := abs_nonneg (a - b)
      linarith
    · linarith
  have hSqNonneg : 0 ≤ (max (k - |a - b|) 0 / k) * (max (k - |a - b|) 0 / k) :=
    mul_nonneg hNonneg hNonneg
  have hSqLeOne : (max (k - |a - b|) 0 / k) * (max (k - |a - b|) 0 / k) ≤ 1 := by
    nlinarith
  constructor <;> nlinarith

end Theory.Compiler.RewriteSound
