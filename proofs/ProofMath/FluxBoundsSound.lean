/-
Leaf Mathlib Soundness Bridge (`ProofMath.FluxBoundsSound`: `Theory -> Spec <- Impl`).

Imports zero-Mathlib `Wrela.Spec.FluxBoundsConst` AND Mathlib `Theory.FloatError.OutwardBounds`
to prove that EVERY concrete rational/`BitVec 32`/`BitVec 16` constant and formula in
`Wrela.Spec.FluxBoundsConst` is mathematically sound over `ℝ`, with ZERO `sorry`!
-/

import Wrela.Spec.FluxBoundsConst
import Theory.FloatError.OutwardBounds

namespace ProofMath.FluxBoundsSound

open Wrela.Spec.FluxBoundsConst
open Theory.FloatError

/-- `minNormalF32Bits` (`0x00800000#32`) decodes to exact `2^-126 : ℝ`. -/
theorem spec_minNormalF32Bits_is_ftz :
    toReal minNormalF32Bits = some ftzJumpReal :=
  toReal_minNormal

/-- Any `ftzBits` accepted by `isPositiveNormalF32` decodes to a finite positive real `≥ 2^-126`! -/
theorem spec_isPositiveNormalF32_sound (bits : BitVec 32)
    (h : isPositiveNormalF32 bits = true) :
    ∃ x : ℝ, toReal bits = some x ∧ ftzJumpReal ≤ x := by
  unfold isPositiveNormalF32 minNormalF32Bits maxNormalF32Bits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact posNormalF32_ge_ftz bits h.1 h.2

/-- Any `r16FtzBits` accepted by `isPositiveNormalF16` decodes to a finite positive real `≥ 2^-14`! -/
theorem spec_isPositiveNormalF16_sound (bits : BitVec 16)
    (h : isPositiveNormalF16 bits = true) :
    ∃ x : ℝ, toReal16 bits = some x ∧ r16FtzJumpReal ≤ x := by
  unfold isPositiveNormalF16 minNormalF16Bits maxNormalF16Bits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact posNormalF16_ge_ftz bits h.1 h.2

/-- `r16QuantMarginMicro` soundly upper-bounds BOTH binary16 FTZ `2^-14` AND normal quantization `|x| * 2^-10`! -/
theorem spec_r16QuantMarginMicro_sound (absValMicro : Nat) :
    r16FtzJumpReal ≤ (r16QuantMarginMicro absValMicro : ℝ) / 1000000 ∧
    ((absValMicro : ℝ) / 1000000) * (2 : ℝ) ^ (-10 : ℤ) ≤ (r16QuantMarginMicro absValMicro : ℝ) / 1000000 := by
  unfold r16QuantMarginMicro r16MinNormalMicroCeil r16FtzJumpReal
  constructor
  · have hge : (62 : ℕ) ≤ max 62 ((absValMicro + 1023) / 1024) := Nat.le_max_left _ _
    have hgeR : (62 : ℝ) ≤ ((max 62 ((absValMicro + 1023) / 1024) : ℕ) : ℝ) := by exact_mod_cast hge
    have h14 : (2 : ℝ) ^ (-14 : ℤ) ≤ (62 : ℝ) / 1000000 := by norm_num
    linarith
  · have hge : (absValMicro + 1023) / 1024 ≤ max 62 ((absValMicro + 1023) / 1024) := Nat.le_max_right _ _
    have hceil : absValMicro ≤ ((absValMicro + 1023) / 1024) * 1024 := by omega
    have hnat : absValMicro ≤ (max 62 ((absValMicro + 1023) / 1024)) * 1024 :=
      le_trans hceil (Nat.mul_le_mul_right 1024 hge)
    have hR : (absValMicro : ℝ) ≤ ((max 62 ((absValMicro + 1023) / 1024) : ℕ) : ℝ) * 1024 := by
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ (-10 : ℤ) = (1 : ℝ) / 1024 := by norm_num
    rw [hpow]
    linarith

/-- Direct Mathlib soundness proof of `convexSagittaUpperMicro`:
    `(√3 / 2) * (hMilli / 1000) * (lipMilli / 1000) ≤ convexSagittaUpperMicro hMilli lipMilli / 1_000_000`! -/
theorem spec_convexSagittaUpperMicro_sound (hMilli lipMilli : Nat) :
    (Real.sqrt 3 / 2) * ((hMilli : ℝ) / 1000) * ((lipMilli : ℝ) / 1000) ≤
      (convexSagittaUpperMicro hMilli lipMilli : ℝ) / 1000000 := by
  unfold convexSagittaUpperMicro sagittaNum sagittaDen
  have h1 := convex_sagitta_sound (h := (hMilli : ℝ) / 1000) (L := (lipMilli : ℝ) / 1000)
    (by positivity) (by positivity)
  have hceilNat : 867 * hMilli * lipMilli ≤ ((867 * hMilli * lipMilli + 999) / 1000) * 1000 := by
    omega
  have hceilR : (867 : ℝ) * (hMilli : ℝ) * (lipMilli : ℝ) ≤
      (((867 * hMilli * lipMilli + 999) / 1000 : ℕ) : ℝ) * 1000 := by
    exact_mod_cast hceilNat
  nlinarith

/-- `roundingPolicySound = true` implies ALL WGSL §14.6 + FTZ invariants over `ℝ`:
    1. `ulpMargin ≥ 1` and `≥ wgslOpUlpCeil op absArgHi`
    2. `toReal ftzBits = some x` with `2^-126 ≤ x`
    3. For ops with required absolute error `2^-reqE` (`sin`/`cos`: `2^-11`, `log2`: `2^-21`),
       `2^-reqE ≤ 2^-absErrNegExp`
    4. For `sin`/`cos`, `|trigMaxAbsMilli / 1000| < π` (strictly inside `[-π, π]`). -/
theorem spec_roundingPolicy_sound (op : WgslFloatOp) (absArgHi ulpMargin absErrNegExp : Nat)
    (ftzBits : BitVec 32) (trigMaxAbsMilli : Int)
    (h : roundingPolicySound op absArgHi ulpMargin absErrNegExp ftzBits trigMaxAbsMilli = true) :
    (1 ≤ ulpMargin ∧ wgslOpUlpCeil op absArgHi ≤ ulpMargin) ∧
    (∃ x : ℝ, toReal ftzBits = some x ∧ ftzJumpReal ≤ x) ∧
    (∀ reqE, wgslOpAbsErrNegExp? op = some reqE →
      (2 : ℝ) ^ (-(reqE : ℤ)) ≤ (2 : ℝ) ^ (-(absErrNegExp : ℤ))) ∧
    ((op = .fSin ∨ op = .fCos) → |((trigMaxAbsMilli : ℝ) / 1000)| < Real.pi) := by
  unfold roundingPolicySound at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hulp1, hulp2⟩, habs⟩, hftz⟩, htrig⟩ := h
  refine ⟨⟨of_decide_eq_true hulp2, of_decide_eq_true hulp1⟩,
          spec_isPositiveNormalF32_sound ftzBits hftz, ?_, ?_⟩
  · intro reqE hreq
    rw [hreq] at habs
    exact negExp_le_implies_margin_ge (of_decide_eq_true habs)
  · intro hsc
    have hbounds : 0 ≤ trigMaxAbsMilli ∧ trigMaxAbsMilli ≤ piLowerMilli := by
      rcases hsc with rfl | rfl <;>
        (simp only [Bool.and_eq_true, decide_eq_true_eq] at htrig; exact htrig)
    have hx0 : (0 : ℝ) ≤ (trigMaxAbsMilli : ℝ) / 1000 := by
      have : (0 : ℝ) ≤ (trigMaxAbsMilli : ℝ) := by exact_mod_cast hbounds.1
      linarith
    rw [abs_of_nonneg hx0]
    have hxle : (trigMaxAbsMilli : ℝ) / 1000 ≤ (3141 : ℝ) / 1000 := by
      have : (trigMaxAbsMilli : ℝ) ≤ (3141 : ℝ) := by exact_mod_cast hbounds.2
      linarith
    exact lt_of_le_of_lt hxle piLowerMilli_lt_pi

/-- `slopeBoxMissAhead q = true` implies `g s > 0` for all `s >= t` over `ℝ`. -/
theorem spec_slopeBox_miss_ahead_sound (q : SlopeBoxQuery) (g : ℝ → ℝ) (t m : ℝ)
    (hspec : slopeBoxMissAhead q = true)
    (hmin : ∀ s, t ≤ s → g t + m * (s - t) ≤ g s)
    (hgLo : (q.val.lo : ℝ) / 1000000 ≤ g t)
    (hmLo : (q.slope.lo : ℝ) / 1000000 ≤ m) :
    ∀ s, t ≤ s → 0 < g s := by
  unfold slopeBoxMissAhead at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  have hgPos : (0 : ℝ) < (q.val.lo : ℝ) / 1000000 := by
    have : (0 : ℝ) < (q.val.lo : ℝ) := by exact_mod_cast hspec.1.2
    linarith
  have hmNonneg : (0 : ℝ) ≤ (q.slope.lo : ℝ) / 1000000 := by
    have : (0 : ℝ) ≤ (q.slope.lo : ℝ) := by exact_mod_cast hspec.2
    linarith
  exact slopeBox_miss_ahead_sound hmin hgLo hgPos hmLo hmNonneg

/-- `slopeBoxTangentStep q maxStep = some step` implies `g s > 0` on `[t, t + step / 1e6)` over `ℝ`. -/
theorem spec_slopeBox_tangent_step_sound (q : SlopeBoxQuery) (maxStep step : Nat)
    (g : ℝ → ℝ) (t m : ℝ)
    (hspec : slopeBoxTangentStep q maxStep = some step)
    (hmin : ∀ s, t ≤ s → g t + m * (s - t) ≤ g s)
    (hgLo : (q.val.lo : ℝ) / 1000000 ≤ g t)
    (hmLo : (q.slope.lo : ℝ) / 1000000 ≤ m)
    (hmHi : m ≤ (q.slope.hi : ℝ) / 1000000) :
    ∀ s, t ≤ s → s < t + (step : ℝ) / 1000000 → 0 < g s := by
  unfold slopeBoxTangentStep at hspec
  cases hv : q.val.valid
  · simp [hv] at hspec
  cases hs : q.slope.valid
  · simp [hv, hs] at hspec
  cases hlo : decide (q.val.lo ≤ 0)
  · cases hhi : decide (q.slope.hi ≥ 0)
    · rw [hv, hs] at hspec
      simp only [Bool.not_true, Bool.false_or, hlo, hhi, Bool.false_eq_true, ↓reduceIte] at hspec
      have hgLoPosI : 0 < q.val.lo := by
        have := of_decide_eq_false hlo; omega
      have hmHiNegI : q.slope.hi < 0 := by
        have := of_decide_eq_false hhi; omega
      have hslopeLe : q.slope.lo ≤ q.slope.hi := of_decide_eq_true hs
      have hmLoNegI : q.slope.lo < 0 := lt_of_le_of_lt hslopeLe hmHiNegI
      have hdenomNe : ((-q.slope.lo).toNat == 0) = false := by
        cases h0 : ((-q.slope.lo).toNat == 0)
        · rfl
        · have := eq_of_beq h0; omega
      simp only [hdenomNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hspec
      have hstepLeRaw : step ≤ (q.val.lo.toNat * 1000000) / (-q.slope.lo).toNat := by
        rw [← hspec]; exact Nat.min_le_left _ _
      have hnatMul : step * (-q.slope.lo).toNat ≤ q.val.lo.toNat * 1000000 := by
        calc step * (-q.slope.lo).toNat
            ≤ ((q.val.lo.toNat * 1000000) / (-q.slope.lo).toNat) * (-q.slope.lo).toNat :=
              Nat.mul_le_mul_right _ hstepLeRaw
          _ ≤ q.val.lo.toNat * 1000000 := Nat.div_mul_le_self _ _
      have hrealMul : (step : ℝ) * ((-q.slope.lo).toNat : ℝ) ≤ (q.val.lo.toNat : ℝ) * 1000000 := by
        exact_mod_cast hnatMul
      have hnegEq : ((-q.slope.lo).toNat : ℝ) = -(q.slope.lo : ℝ) := by
        have : ((-q.slope.lo).toNat : Int) = -q.slope.lo := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hloEq : (q.val.lo.toNat : ℝ) = (q.val.lo : ℝ) := by
        have : (q.val.lo.toNat : Int) = q.val.lo := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hnegEq, hloEq] at hrealMul
      have hdenPosR : (0 : ℝ) < -((q.slope.lo : ℝ) / 1000000) := by
        have : (q.slope.lo : ℝ) < 0 := by exact_mod_cast hmLoNegI
        linarith
      have hstepDiv : (step : ℝ) / 1000000 ≤ ((q.val.lo : ℝ) / 1000000) / (-((q.slope.lo : ℝ) / 1000000)) := by
        rw [le_div_iff₀ hdenPosR]
        nlinarith
      have hgPosR : (0 : ℝ) < (q.val.lo : ℝ) / 1000000 := by
        have : (0 : ℝ) < (q.val.lo : ℝ) := by exact_mod_cast hgLoPosI
        linarith
      have hmHiNegR : (q.slope.hi : ℝ) / 1000000 < 0 := by
        have : (q.slope.hi : ℝ) < 0 := by exact_mod_cast hmHiNegI
        linarith
      exact slopeBox_tangent_step_sound hmin hgLo hgPosR hmLo hmHi hmHiNegR hstepDiv
    · rw [hv, hs, hlo, hhi] at hspec; simp at hspec
  · rw [hv, hs, hlo] at hspec; simp at hspec

/-- `ccd4StrictlySeparated q = true` implies strict separation (`f_t t > 0`) on `[tLo, tHi]` over `ℝ`. -/
theorem spec_ccd4_separated_sound (q : Ccd4Query) (f_t : ℝ → ℝ) (tLo tHi : ℝ)
    (hspec : ccd4StrictlySeparated q = true)
    (hdt : tHi - tLo = (q.dtMicro : ℝ) / 1000000)
    (hlip : ∀ t, tLo ≤ t → t ≤ tHi →
      |f_t tHi - f_t t| ≤
        ((q.lipUpper : ℝ) / 1000) *
          (((q.linVelMax : ℝ) / 1000000) + ((q.angVelMax : ℝ) / 1000) * ((q.radiusMax : ℝ) / 1000)) *
          (tHi - t))
    (hdLo : (q.distAtTHiLo : ℝ) / 1000000 ≤ f_t tHi) :
    ∀ t, tLo ≤ t → t ≤ tHi → 0 < f_t t := by
  unfold ccd4StrictlySeparated ccd4MotionMarginMicro at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  have hgt : Int.ofNat ((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000) < q.distAtTHiLo := hspec.2
  have hceilNat : q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro ≤
      ((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000) * 1000000000 := by
    omega
  have hceilR : ((q.lipUpper : ℝ) * ((q.linVelMax : ℝ) + (q.angVelMax : ℝ) * (q.radiusMax : ℝ)) * (q.dtMicro : ℝ)) ≤
      ((((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000 : ℕ) : ℝ) * 1000000000) := by
    exact_mod_cast hceilNat
  have hgtI : (((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000 : ℕ) : Int) < q.distAtTHiLo := hgt
  have hgtR : (((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000 : ℕ) : ℝ) < (q.distAtTHiLo : ℝ) := by
    have h1 : (((((q.lipUpper * (q.linVelMax + q.angVelMax * q.radiusMax) * q.dtMicro + 999999999) / 1000000000 : ℕ) : Int) : ℝ)) < (q.distAtTHiLo : ℝ) :=
      Int.cast_lt.mpr hgtI
    rw [Int.cast_natCast] at h1
    exact h1
  have hsep :
      ((q.lipUpper : ℝ) / 1000) *
        (((q.linVelMax : ℝ) / 1000000) + ((q.angVelMax : ℝ) / 1000) * ((q.radiusMax : ℝ) / 1000)) *
        (tHi - tLo) < (q.distAtTHiLo : ℝ) / 1000000 := by
    rw [hdt]
    nlinarith
  exact ccd4_t_hi_separation_sound (by positivity) (by positivity) (by positivity) (by positivity) hlip hdLo hsep

end ProofMath.FluxBoundsSound
