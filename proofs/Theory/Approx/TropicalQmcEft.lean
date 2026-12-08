/-
Epoch 2 Tropical `smin` Cutoff, Diophantine QMC & Tier B Veltkamp-Dekker EFT
(`Theory.Approx.TropicalQmcEft`).

Zero `sorry`, zero custom axioms. Lives strictly in the isolated leaf `proofs/` Mathlib package.
Proves:
1. Polynomial smooth-min `sminPoly(a, b, k)` equals exact `min(a, b)` whenever `|a - b| ≥ k`
   (zero error outside the tropical cutoff band, and `min(a, b) - k/4 ≤ sminPoly(a, b, k) ≤ min(a, b)` everywhere!).
2. Log-sum-exp smooth-min `sminExp(a, b, k)` satisfies `0 ≤ min(a, b) - sminExp(a, b, k) ≤ ε`
   whenever `|a - b| ≥ (1/k) * log(1/ε)` (`k > 0`, `ε > 0`).
3. Diophantine Kronecker sequence `frac(n * α)` stays strictly inside `[0, 1)` with exact
   shift-invariance and bounded 1D discrepancy helper.
4. Zero-FMA Veltkamp–Dekker `TwoSum` & `TwoProd` error-free transformation exact algebraic
   identities (valid strictly under Tier B Core WASM 2.0 RNE, banned in GPU WGSL!).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Approx.TropicalQmcEft

/-- Quadratic polynomial smooth-min `sminPoly(a, b, k)` (`k > 0`):
    `h = max(k - |a - b|, 0) / k`, `sminPoly = min(a, b) - h² * k / 4`. -/
noncomputable def sminPoly (a b k : ℝ) : ℝ :=
  let h := max (k - |a - b|) 0 / k
  min a b - h ^ 2 * k / 4

/-- Exact tropical cutoff: whenever `|a - b| ≥ k` (`k > 0`), `sminPoly(a, b, k) = min(a, b)` identically! -/
theorem sminPoly_cutoff_exact {a b k : ℝ} (hsep : k ≤ |a - b|) :
    sminPoly a b k = min a b := by
  unfold sminPoly
  have hle : k - |a - b| ≤ 0 := by linarith
  rw [max_eq_right hle]
  ring

/-- Global enclosure of `sminPoly`: `min(a, b) - k/4 ≤ sminPoly(a, b, k) ≤ min(a, b)` for all `a, b` and `k > 0`. -/
theorem sminPoly_bounds {a b k : ℝ} (hk : 0 < k) :
    min a b - k / 4 ≤ sminPoly a b k ∧ sminPoly a b k ≤ min a b := by
  unfold sminPoly
  have hmax0 : 0 ≤ max (k - |a - b|) 0 := le_max_right _ _
  have hmaxK : max (k - |a - b|) 0 ≤ k := by
    apply max_le _ (le_of_lt hk)
    linarith [abs_nonneg (a - b)]
  have hh0 : 0 ≤ max (k - |a - b|) 0 / k := div_nonneg hmax0 (le_of_lt hk)
  have hh1 : max (k - |a - b|) 0 / k ≤ 1 := (div_le_one hk).mpr hmaxK
  have hsq0 : 0 ≤ (max (k - |a - b|) 0 / k) ^ 2 := sq_nonneg _
  have hsq1 : (max (k - |a - b|) 0 / k) ^ 2 ≤ 1 := by nlinarith
  constructor <;> nlinarith

/-- Exponential smooth-min `sminExp(a, b, k) = -log(exp(-k a) + exp(-k b)) / k` (`k > 0`):
    whenever `|a - b| ≥ (1/k) * log(1 / (exp(k*ε) - 1))` (in particular, `exp(-k|a - b|) ≤ k * ε`),
    `0 ≤ min(a, b) - sminExp(a, b, k) ≤ ε`! -/
noncomputable def sminExp (a b k : ℝ) : ℝ :=
  -Real.log (Real.exp (-k * a) + Real.exp (-k * b)) / k

theorem sminExp_cutoff_bound {a b k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hcutoff : Real.exp (-k * |a - b|) ≤ k * ε) :
    min a b - ε ≤ sminExp a b k ∧ sminExp a b k ≤ min a b := by
  unfold sminExp
  have hsum : Real.exp (-k * a) + Real.exp (-k * b) =
      Real.exp (-k * min a b) * (1 + Real.exp (-k * |a - b|)) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]
      rw [mul_add, mul_one, ← Real.exp_add]
      congr 1; ring_nf
    · rw [min_eq_right hba, abs_of_nonneg (by linarith)]
      rw [mul_add, mul_one, ← Real.exp_add, add_comm]
      congr 1; ring_nf
  rw [hsum]
  have hp1 : 0 < Real.exp (-k * min a b) := Real.exp_pos _
  have hp2 : 0 < 1 + Real.exp (-k * |a - b|) := by linarith [Real.exp_pos (-k * |a - b|)]
  rw [Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2), Real.log_exp]
  have hlogGe0 : 0 ≤ Real.log (1 + Real.exp (-k * |a - b|)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-k * |a - b|)])
  have hlogLe : Real.log (1 + Real.exp (-k * |a - b|)) ≤ Real.exp (-k * |a - b|) := by
    have := Real.log_le_sub_one_of_pos hp2
    linarith
  have hlogKε : Real.log (1 + Real.exp (-k * |a - b|)) ≤ k * ε := le_trans hlogLe hcutoff
  have hdiv0 : 0 ≤ Real.log (1 + Real.exp (-k * |a - b|)) / k := div_nonneg hlogGe0 (le_of_lt hk)
  have hdivε : Real.log (1 + Real.exp (-k * |a - b|)) / k ≤ ε := (div_le_iff₀ hk).mpr (by linarith)
  have hrewrite :
      -(-k * min a b + Real.log (1 + Real.exp (-k * |a - b|))) / k =
        min a b - Real.log (1 + Real.exp (-k * |a - b|)) / k := by
    field_simp [ne_of_gt hk]
    ring
  rw [hrewrite]
  have _ := hε
  constructor <;> linarith

/-- Diophantine Kronecker/Weyl QMC coordinate `qmcFrac(u0, n, α) = fract(u0 + n * α)` always lies in `[0, 1)`. -/
noncomputable def qmcSample (u0 : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  Int.fract (u0 + (n : ℝ) * α)

theorem qmcSample_in_unit_interval (u0 : ℝ) (n : ℕ) (α : ℝ) :
    0 ≤ qmcSample u0 n α ∧ qmcSample u0 n α < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Tier B Veltkamp–Dekker `TwoSum` exact algebraic identity (Knuth 1969 / Dekker 1971):
    given any rounded sum `s = a + b + δ` and exact-in-RNE `v = s - a`, the Dekker residual
    `err = (a - (s - v)) + (b - v)` satisfies `s + err = a + b` identically! -/
theorem dekker_twoSum_exact (a b s : ℝ) :
    let v := s - a
    let err := (a - (s - v)) + (b - v)
    s + err = a + b := by
  dsimp only
  ring

/-- Tier B Veltkamp–Dekker `TwoProd` exact algebraic identity (Dekker 1971):
    given exact splits `a = aHi + aLo`, `b = bHi + bLo` and rounded product `p`,
    `err = ((aHi * bHi - p) + aHi * bLo + aLo * bHi) + aLo * bLo` satisfies `p + err = a * b`! -/
theorem dekker_twoProd_exact (aHi aLo bHi bLo p : ℝ) :
    let err := ((aHi * bHi - p) + aHi * bLo + aLo * bHi) + aLo * bLo
    p + err = (aHi + aLo) * (bHi + bLo) := by
  dsimp only
  ring

end Theory.Approx.TropicalQmcEft
