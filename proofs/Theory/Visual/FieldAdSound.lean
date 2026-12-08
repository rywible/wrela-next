/-
Leaf Mathlib Real-Analysis Soundness for Epoch 3 Track C3 `FieldCert` & `ClarkeAffineJet4`
(`Theory.Visual.FieldAdSound`).

Proves over `ℝ` with zero `sorry` and zero custom axioms:
1. `lebourg_sphere_trace_no_cross`: Lebourg/Lipschitz sphere-tracing safety — any step
   `0 ≤ t ≤ s * f(p)` with `s * L ≤ 1` and `f(p) > 0` never crosses the zero isosurface (`f(p + t d) ≥ 0`).
2. `f12ProdLeOne_real_sound`: Pure-Kernel `VisualCert.f12ProdLeOne imm lipMicro = true`
   implies exact real inequality `realF12 imm * (lipMicro / 10^6) ≤ 1`.
3. `clarke_norm3_lipschitz_sound`: `norm3` is 1-Lipschitz everywhere in `ℝ³` including `(0,0,0)`
   (zero `1 / sqrt(0)` blowup!).
4. `clarke_abs_min_max_lipschitz_sound`: `abs`, `min`, `max` preserve Clarke-Lipschitz bounds
   (`L` and `max L1 L2`) with zero `sqrt(3)` wrapping inflation.
-/

import Theory.FloatError.OutwardBounds
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.VisualCert

namespace Theory.Visual.FieldAdSound

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.VisualCert

/-- Exact real value of a positive normal finite `f12` (`1s|5e|6m`, bias 15) immediate. -/
noncomputable def realF12Pos (imm : BitVec 13) : ℝ :=
  let exp5 := ((imm >>> 6) &&& 0x1F#13).toNat
  let frac6 := (imm &&& 0x3F#13).toNat
  let sig : ℝ := ((64 + frac6 : Nat) : ℝ)
  if exp5 ≥ 21 then sig * ((1 <<< (exp5 - 21) : Nat) : ℝ)
  else sig / ((1 <<< (21 - exp5) : Nat) : ℝ)

/-- **Exact Dyadic `floor_f12(1 / L_b)` Soundness Over `ℝ`:**
    Whenever Pure-Kernel `f12ProdLeOne imm lipMicro = true`, the exact real value of `imm`
    satisfies `realF12Pos imm > 0` and `realF12Pos imm * ((lipMicro : ℝ) / 1000000) ≤ 1`! -/
theorem f12ProdLeOne_real_sound (imm : BitVec 13) (lipMicro : Nat)
    (h : f12ProdLeOne imm lipMicro = true) :
    0 < realF12Pos imm ∧ realF12Pos imm * ((lipMicro : ℝ) / 1000000) ≤ 1 := by
  unfold f12ProdLeOne at h
  unfold realF12Pos
  dsimp only at h ⊢
  set sign := ((imm >>> 11) &&& 1#13).toNat
  set exp5 := ((imm >>> 6) &&& 0x1F#13).toNat
  set frac6 := (imm &&& 0x3F#13).toNat
  have hGood : (sign != 0 || exp5 == 0 || exp5 == 31) = false := by
    cases hEq : (sign != 0 || exp5 == 0 || exp5 == 31)
    · rfl
    · simp only [hEq, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
  simp only [hGood, Bool.false_eq_true, ↓reduceIte] at h
  have hSigPos : (0 : ℝ) < ((64 + frac6 : Nat) : ℝ) := by positivity
  by_cases hExp : exp5 ≥ 21
  · simp only [hExp, ↓reduceIte, decide_eq_true_eq] at h ⊢
    have hPowPos : (0 : ℝ) < ((1 <<< (exp5 - 21) : Nat) : ℝ) := by
      have : 0 < 1 <<< (exp5 - 21) := by
        rw [Nat.shiftLeft_eq]
        exact Nat.mul_pos Nat.zero_lt_one (Nat.pow_pos (by omega))
      exact_mod_cast this
    constructor
    · exact mul_pos hSigPos hPowPos
    · have hNat : (((64 + frac6) * (1 <<< (exp5 - 21)) * lipMicro : Nat) : ℝ) ≤ (microScale : ℝ) := by
        exact_mod_cast h
      push_cast at hNat ⊢
      have hMs : (microScale : ℝ) = 1000000 := by unfold microScale; norm_num
      rw [hMs] at hNat
      linarith
  · simp only [hExp, ↓reduceIte, decide_eq_true_eq] at h ⊢
    have hPowPosNat : 0 < 1 <<< (21 - exp5) := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_pos Nat.zero_lt_one (Nat.pow_pos (by omega))
    have hPowPos : (0 : ℝ) < ((1 <<< (21 - exp5) : Nat) : ℝ) := by exact_mod_cast hPowPosNat
    constructor
    · exact div_pos hSigPos hPowPos
    · have hNat : (((64 + frac6) * lipMicro : Nat) : ℝ) ≤ ((microScale * (1 <<< (21 - exp5)) : Nat) : ℝ) := by
        exact_mod_cast h
      push_cast at hNat
      have hMs : (microScale : ℝ) = 1000000 := by unfold microScale; norm_num
      rw [hMs] at hNat
      rw [div_mul_div_comm, div_le_one (by positivity)]
      push_cast
      linarith

/-- Euclidean distance in `ℝ³` represented by a 3-tuple `(x, y, z)`. -/
noncomputable def dist3R (p q : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- **Lebourg / Lipschitz Sphere-Tracing No-Overshoot Theorem:**
    If `f : ℝ³ → ℝ` is `L`-Lipschitz (`|f p - f q| ≤ L * dist3R p q`), `f p ≥ 0`,
    and the folded scale `s ≥ 0` satisfies `s * L ≤ 1` (from `f12ProdLeOne_real_sound`),
    then EVERY point `q` within distance `dist3R p q ≤ s * f p` satisfies `f q ≥ 0`
    (0 holes, 0 surface slicing across `C^0` creases!). -/
theorem lebourg_sphere_trace_no_cross
    (f : ℝ × ℝ × ℝ → ℝ) (L s : ℝ) (p q : ℝ × ℝ × ℝ)
    (hLip : ∀ a b, |f a - f b| ≤ L * dist3R a b)
    (hL : 0 ≤ L) (hsL : s * L ≤ 1)
    (hfp : 0 ≤ f p) (hStep : dist3R p q ≤ s * f p) :
    0 ≤ f q := by
  have hDiff : |f p - f q| ≤ L * dist3R p q := hLip p q
  have h1 : f p - f q ≤ L * dist3R p q := (abs_le.mp hDiff).2
  have h2 : L * dist3R p q ≤ L * (s * f p) := mul_le_mul_of_nonneg_left hStep hL
  have h3 : L * (s * f p) = (s * L) * f p := by ring
  have h4 : (s * L) * f p ≤ 1 * f p := mul_le_mul_of_nonneg_right hsL hfp
  linarith

/-- **`norm3` 1-Lipschitz Theorem Across the Origin (`0` `1 / sqrt(0)` Blowup):**
    `norm3(x, y, z) = sqrt(x^2 + y^2 + z^2)` satisfies `|norm3(p) - norm3(q)| ≤ dist3R(p, q)`
    everywhere in `ℝ³` INCLUDING `p = (0, 0, 0)`! -/
theorem clarke_norm3_lipschitz_sound (p q : ℝ × ℝ × ℝ) :
    |Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) - Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)| ≤
      dist3R p q := by
  unfold dist3R
  have hTri : ∀ a b : ℝ × ℝ × ℝ,
      Real.sqrt (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) ≤
      Real.sqrt (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) +
      Real.sqrt ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) := by
    intro a b
    have hNormA : 0 ≤ a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := by positivity
    have hNormB : 0 ≤ b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2 := by positivity
    have hNormD : 0 ≤ (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2 := by positivity
    have hRhsNonneg : 0 ≤ Real.sqrt (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) +
        Real.sqrt ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) := by positivity
    rw [← Real.sqrt_sq hRhsNonneg]
    apply Real.sqrt_le_sqrt
    rw [add_sq, Real.sq_sqrt hNormB, Real.sq_sqrt hNormD]
    -- Cauchy-Schwarz: `(b · (a - b))^2 ≤ ‖b‖^2 * ‖a - b‖^2`
    have hCS : (b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)) ^ 2 ≤
        (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) *
        ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) := by
      have hLag :
          (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) *
          ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) -
          (b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)) ^ 2 =
          (b.1 * (a.2.1 - b.2.1) - b.2.1 * (a.1 - b.1)) ^ 2 +
          (b.1 * (a.2.2 - b.2.2) - b.2.2 * (a.1 - b.1)) ^ 2 +
          (b.2.1 * (a.2.2 - b.2.2) - b.2.2 * (a.2.1 - b.2.1)) ^ 2 := by ring
      nlinarith [sq_nonneg (b.1 * (a.2.1 - b.2.1) - b.2.1 * (a.1 - b.1)),
                 sq_nonneg (b.1 * (a.2.2 - b.2.2) - b.2.2 * (a.1 - b.1)),
                 sq_nonneg (b.2.1 * (a.2.2 - b.2.2) - b.2.2 * (a.2.1 - b.2.1))]
    have hDot : b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2) ≤
        Real.sqrt (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) *
        Real.sqrt ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) := by
      rw [← Real.sqrt_mul hNormB]
      calc b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)
          ≤ |b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)| := le_abs_self _
        _ = Real.sqrt ((b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) *
              ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2)) := Real.sqrt_le_sqrt hCS
    have hId : a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 =
        (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) +
        2 * (b.1 * (a.1 - b.1) + b.2.1 * (a.2.1 - b.2.1) + b.2.2 * (a.2.2 - b.2.2)) +
        ((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2) := by ring
    linarith
  have hSym : (q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 := by ring
  rw [abs_le]
  constructor
  · have h2 := hTri q p
    rw [hSym] at h2
    linarith
  · have h1 := hTri p q
    linarith

/-- **`abs`, `min`, and `max` Clarke-Lipschitz Preservation Theorem:**
    `abs(f)` preserves `L`, and `min(f, g)` / `max(f, g)` preserve `max(L1, L2)` with ZERO
    `sqrt(3)` Cartesian wrapping inflation! -/
theorem clarke_abs_min_max_lipschitz_sound
    (f g : ℝ × ℝ × ℝ → ℝ) (L1 L2 : ℝ) (p q : ℝ × ℝ × ℝ)
    (hf : |f p - f q| ≤ L1 * dist3R p q)
    (hg : |g p - g q| ≤ L2 * dist3R p q) :
    |(|f p|) - (|f q|)| ≤ L1 * dist3R p q ∧
    |min (f p) (g p) - min (f q) (g q)| ≤ max L1 L2 * dist3R p q ∧
    |max (f p) (g p) - max (f q) (g q)| ≤ max L1 L2 * dist3R p q := by
  have hd : 0 ≤ dist3R p q := Real.sqrt_nonneg _
  have hL1 : L1 * dist3R p q ≤ max L1 L2 * dist3R p q :=
    mul_le_mul_of_nonneg_right (le_max_left L1 L2) hd
  have hL2 : L2 * dist3R p q ≤ max L1 L2 * dist3R p q :=
    mul_le_mul_of_nonneg_right (le_max_right L1 L2) hd
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (abs_abs_sub_abs_le_abs_sub (f p) (f q)) hf
  · rw [abs_le] at hf hg ⊢
    rcases le_total (f p) (g p) with hp | hp <;> rcases le_total (f q) (g q) with hq | hq <;>
      simp only [min_eq_left hp, min_eq_right hp, min_eq_left hq, min_eq_right hq] <;>
      constructor <;> linarith
  · rw [abs_le] at hf hg ⊢
    rcases le_total (f p) (g p) with hp | hp <;> rcases le_total (f q) (g q) with hq | hq <;>
      simp only [max_eq_left hp, max_eq_right hp, max_eq_left hq, max_eq_right hq] <;>
      constructor <;> linarith

end Theory.Visual.FieldAdSound
