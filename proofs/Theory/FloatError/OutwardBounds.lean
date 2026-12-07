/-
Real-Analysis `ℝ → f32` and `ℝ → f16` (`r16float`) Outward-Rounding, FTZ (`±2^-126` & `±2^-14`),
Convex Brick Sagitta, `SlopeBox` (`miss_ahead` / `tangent_step`), and `t_hi`-Centered `4D CCD4`
(`‖ω‖ · R_max`) Soundness Proofs (`Theory.FloatError.OutwardBounds`).

Zero `sorry`, zero `axiom`. Lives strictly in the isolated leaf `proofs/` Mathlib package.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Theory.FloatError

-- ---- IEEE-754 binary32 (`f32`) ----

/-- IEEE-754 binary32 (`BitVec 32`) decoding to exact `Option ℝ`. -/
noncomputable def toReal (bits : BitVec 32) : Option ℝ :=
  let signBit : Nat := (bits.toNat >>> 31) &&& 1
  let expBits : Nat := (bits.toNat >>> 23) &&& 0xFF
  let mantBits : Nat := bits.toNat &&& 0x7FFFFF
  let sign : ℝ := if signBit == 0 then 1 else -1
  if expBits == 255 then
    none
  else if expBits == 0 then
    some (sign * ((mantBits : ℝ) / (2 : ℝ) ^ (23 : ℕ)) * (2 : ℝ) ^ (-126 : ℤ))
  else
    let e : ℤ := (expBits : ℤ) - 127
    some (sign * (1 + (mantBits : ℝ) / (2 : ℝ) ^ (23 : ℕ)) * (2 : ℝ) ^ e)

/-- Exact binary32 FTZ flush-to-zero threshold `2^-126 : ℝ`. -/
noncomputable def ftzJumpReal : ℝ := (2 : ℝ) ^ (-126 : ℤ)

theorem toReal_minNormal : toReal 0x00800000#32 = some ftzJumpReal := by
  unfold toReal ftzJumpReal
  norm_num

/-- Every IEEE-754 binary32 subnormal (`exp = 0`) has `|toReal b| ≤ 2^-126`. -/
theorem subnormal_ftz_jump_le (bits : BitVec 32)
    (hexp : ((bits.toNat >>> 23) &&& 0xFF) = 0) :
    ∃ x : ℝ, toReal bits = some x ∧ |x| ≤ ftzJumpReal := by
  unfold toReal ftzJumpReal
  have hne255 : (((bits.toNat >>> 23) &&& 0xFF) == 255) = false := by simp [hexp]
  have heq0 : (((bits.toNat >>> 23) &&& 0xFF) == 0) = true := by simp [hexp]
  simp only [hne255, heq0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have hmantLt : (bits.toNat &&& 0x7FFFFF) < 2 ^ 23 := by
    have hle : (bits.toNat &&& 0x7FFFFF) ≤ 0x7FFFFF := Nat.and_le_right
    omega
  have hmantR : ((bits.toNat &&& 0x7FFFFF : ℕ) : ℝ) / (2 : ℝ) ^ (23 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast le_of_lt hmantLt
  have hmantNonneg : (0 : ℝ) ≤ ((bits.toNat &&& 0x7FFFFF : ℕ) : ℝ) / (2 : ℝ) ^ (23 : ℕ) := by
    positivity
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ (-126 : ℤ) := by positivity
  cases hs : (((bits.toNat >>> 31) &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg]
    rw [abs_of_nonneg (mul_nonneg hmantNonneg (le_of_lt hpowPos))]
    nlinarith
  · simp only [↓reduceIte, one_mul]
    rw [abs_of_nonneg (mul_nonneg hmantNonneg (le_of_lt hpowPos))]
    nlinarith

/-- Any IEEE-754 binary32 pattern in `[0x00800000, 0x7F7FFFFF]` decodes to a finite positive
    real `x ≥ 2^-126 = ftzJumpReal` (zero NaN, zero Inf, zero subnormal, zero negative!). -/
theorem posNormalF32_ge_ftz (bits : BitVec 32)
    (hlo : 0x00800000 ≤ bits.toNat) (hhi : bits.toNat ≤ 0x7F7FFFFF) :
    ∃ x : ℝ, toReal bits = some x ∧ ftzJumpReal ≤ x := by
  have hsign0 : ((bits.toNat >>> 31) &&& 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hexpEq : ((bits.toNat >>> 23) &&& 0xFF) = (bits.toNat / 2 ^ 23) % 2 ^ 8 := by
    rw [Nat.shiftRight_eq_div_pow, show (0xFF : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hexpGe : 1 ≤ ((bits.toNat >>> 23) &&& 0xFF) := by rw [hexpEq]; omega
  have hexpLe : ((bits.toNat >>> 23) &&& 0xFF) ≤ 254 := by rw [hexpEq]; omega
  unfold toReal ftzJumpReal
  have hne255 : (((bits.toNat >>> 23) &&& 0xFF) == 255) = false := by
    cases h : (((bits.toNat >>> 23) &&& 0xFF) == 255)
    · rfl
    · have := eq_of_beq h; omega
  have hne0 : (((bits.toNat >>> 23) &&& 0xFF) == 0) = false := by
    cases h : (((bits.toNat >>> 23) &&& 0xFF) == 0)
    · rfl
    · have := eq_of_beq h; omega
  have hs0 : (((bits.toNat >>> 31) &&& 1) == 0) = true := by simp [hsign0]
  simp only [hne255, hne0, hs0, Bool.false_eq_true, ↓reduceIte, one_mul]
  refine ⟨_, rfl, ?_⟩
  have hmantNonneg : (0 : ℝ) ≤ ((bits.toNat &&& 0x7FFFFF : ℕ) : ℝ) / (2 : ℝ) ^ (23 : ℕ) := by
    positivity
  have hpowLe : (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ ((((bits.toNat >>> 23) &&& 0xFF : ℕ) : ℤ) - 127) := by
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ ((((bits.toNat >>> 23) &&& 0xFF : ℕ) : ℤ) - 127) := by positivity
  have hmul : (2 : ℝ) ^ ((((bits.toNat >>> 23) &&& 0xFF : ℕ) : ℤ) - 127) ≤
      ((1 : ℝ) + ((bits.toNat &&& 0x7FFFFF : ℕ) : ℝ) / (2 : ℝ) ^ (23 : ℕ)) *
        (2 : ℝ) ^ ((((bits.toNat >>> 23) &&& 0xFF : ℕ) : ℤ) - 127) := by
    simpa [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (1 : ℝ) + _ by linarith) (le_of_lt hpowPos)
  exact le_trans hpowLe hmul

-- ---- IEEE-754 binary16 (`r16float`) ----

/-- IEEE-754 binary16 (`BitVec 16`, `r16float`) decoding to exact `Option ℝ`. -/
noncomputable def toReal16 (bits : BitVec 16) : Option ℝ :=
  let signBit : Nat := (bits.toNat >>> 15) &&& 1
  let expBits : Nat := (bits.toNat >>> 10) &&& 0x1F
  let mantBits : Nat := bits.toNat &&& 0x3FF
  let sign : ℝ := if signBit == 0 then 1 else -1
  if expBits == 31 then
    none
  else if expBits == 0 then
    some (sign * ((mantBits : ℝ) / (2 : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ (-14 : ℤ))
  else
    let e : ℤ := (expBits : ℤ) - 15
    some (sign * (1 + (mantBits : ℝ) / (2 : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ e)

noncomputable def r16FtzJumpReal : ℝ := (2 : ℝ) ^ (-14 : ℤ)

theorem toReal16_minNormal : toReal16 0x0400#16 = some r16FtzJumpReal := by
  unfold toReal16 r16FtzJumpReal
  norm_num

theorem toReal16_maxNormal : toReal16 0x7BFF#16 = some (65504 : ℝ) := by
  unfold toReal16
  norm_num

/-- Every `r16float` subnormal (`exp = 0`) has `|toReal16 b| ≤ 2^-14`. -/
theorem subnormal16_ftz_jump_le (bits : BitVec 16)
    (hexp : ((bits.toNat >>> 10) &&& 0x1F) = 0) :
    ∃ x : ℝ, toReal16 bits = some x ∧ |x| ≤ r16FtzJumpReal := by
  unfold toReal16 r16FtzJumpReal
  have hne31 : (((bits.toNat >>> 10) &&& 0x1F) == 31) = false := by simp [hexp]
  have heq0 : (((bits.toNat >>> 10) &&& 0x1F) == 0) = true := by simp [hexp]
  simp only [hne31, heq0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have hmantLt : (bits.toNat &&& 0x3FF) < 2 ^ 10 := by
    have hle : (bits.toNat &&& 0x3FF) ≤ 0x3FF := Nat.and_le_right
    omega
  have hmantR : ((bits.toNat &&& 0x3FF : ℕ) : ℝ) / (2 : ℝ) ^ (10 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast le_of_lt hmantLt
  have hmantNonneg : (0 : ℝ) ≤ ((bits.toNat &&& 0x3FF : ℕ) : ℝ) / (2 : ℝ) ^ (10 : ℕ) := by
    positivity
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ (-14 : ℤ) := by positivity
  cases hs : (((bits.toNat >>> 15) &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg]
    rw [abs_of_nonneg (mul_nonneg hmantNonneg (le_of_lt hpowPos))]
    nlinarith
  · simp only [↓reduceIte, one_mul]
    rw [abs_of_nonneg (mul_nonneg hmantNonneg (le_of_lt hpowPos))]
    nlinarith

/-- Any `r16float` bit pattern in `[0x0400, 0x7BFF]` decodes to a finite positive real `≥ 2^-14`. -/
theorem posNormalF16_ge_ftz (bits : BitVec 16)
    (hlo : 0x0400 ≤ bits.toNat) (hhi : bits.toNat ≤ 0x7BFF) :
    ∃ x : ℝ, toReal16 bits = some x ∧ r16FtzJumpReal ≤ x := by
  have hsign0 : ((bits.toNat >>> 15) &&& 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hexpEq : ((bits.toNat >>> 10) &&& 0x1F) = (bits.toNat / 2 ^ 10) % 2 ^ 5 := by
    rw [Nat.shiftRight_eq_div_pow, show (0x1F : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hexpGe : 1 ≤ ((bits.toNat >>> 10) &&& 0x1F) := by rw [hexpEq]; omega
  have hexpLe : ((bits.toNat >>> 10) &&& 0x1F) ≤ 30 := by rw [hexpEq]; omega
  unfold toReal16 r16FtzJumpReal
  have hne31 : (((bits.toNat >>> 10) &&& 0x1F) == 31) = false := by
    cases h : (((bits.toNat >>> 10) &&& 0x1F) == 31)
    · rfl
    · have := eq_of_beq h; omega
  have hne0 : (((bits.toNat >>> 10) &&& 0x1F) == 0) = false := by
    cases h : (((bits.toNat >>> 10) &&& 0x1F) == 0)
    · rfl
    · have := eq_of_beq h; omega
  have hs0 : (((bits.toNat >>> 15) &&& 1) == 0) = true := by simp [hsign0]
  simp only [hne31, hne0, hs0, Bool.false_eq_true, ↓reduceIte, one_mul]
  refine ⟨_, rfl, ?_⟩
  have hmantNonneg : (0 : ℝ) ≤ ((bits.toNat &&& 0x3FF : ℕ) : ℝ) / (2 : ℝ) ^ (10 : ℕ) := by
    positivity
  have hpowLe : (2 : ℝ) ^ (-14 : ℤ) ≤ (2 : ℝ) ^ ((((bits.toNat >>> 10) &&& 0x1F : ℕ) : ℤ) - 15) := by
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ ((((bits.toNat >>> 10) &&& 0x1F : ℕ) : ℤ) - 15) := by positivity
  have hmul : (2 : ℝ) ^ ((((bits.toNat >>> 10) &&& 0x1F : ℕ) : ℤ) - 15) ≤
      ((1 : ℝ) + ((bits.toNat &&& 0x3FF : ℕ) : ℝ) / (2 : ℝ) ^ (10 : ℕ)) *
        (2 : ℝ) ^ ((((bits.toNat >>> 10) &&& 0x1F : ℕ) : ℤ) - 15) := by
    simpa [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (1 : ℝ) + _ by linarith) (le_of_lt hpowPos)
  exact le_trans hpowLe hmul

-- ---- Outward Rounding, Abs-Err Monotonicity, Sagitta, Trig, SlopeBox, CCD4 ----

/-- Negative-exponent monotonicity: smaller negative exponent means larger (more conservative)
    error envelope (`e ≤ reqE → 2^(-reqE) ≤ 2^(-e)`). -/
theorem negExp_le_implies_margin_ge {e reqE : ℕ} (h : e ≤ reqE) :
    (2 : ℝ) ^ (-(reqE : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) := by
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  omega

/-- Outward rounding soundness: if `x ∈ [lo, hi]` and `|x_hw - x| ≤ δ`, then `x_hw ∈ [lo - δ, hi + δ]`. -/
theorem outward_widen_sound {x x_hw lo hi δ : ℝ}
    (henc : lo ≤ x ∧ x ≤ hi) (herr : |x_hw - x| ≤ δ) :
    lo - δ ≤ x_hw ∧ x_hw ≤ hi + δ := by
  have h1 := abs_le.mp herr
  constructor <;> linarith

/-- Exact rational upper bound for convex brick sagitta: `√3 / 2 < 867 / 1000`. -/
theorem sqrt3_div2_lt_867_div1000 : Real.sqrt 3 / 2 < (867 : ℝ) / 1000 := by
  have hsq : (Real.sqrt 3 / 2) ^ 2 < ((867 : ℝ) / 1000) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hnonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
  nlinarith

/-- Convex brick sagitta bound: `(√3 / 2) * h * L ≤ (867 / 1000) * h * L`. -/
theorem convex_sagitta_sound {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) :
    (Real.sqrt 3 / 2) * h * L ≤ ((867 : ℝ) / 1000) * h * L := by
  have hlt := le_of_lt sqrt3_div2_lt_867_div1000
  have hprod : 0 ≤ h * L := mul_nonneg hh hL
  nlinarith

/-- `[-π, π]` trig domain soundness: `3141 / 1000 < π`. -/
theorem piLowerMilli_lt_pi : ((3141 : ℝ) / 1000) < Real.pi := by
  have h := Real.pi_gt_d4
  linarith

/-- Outward-rounded `SlopeBox` `miss_ahead` soundness over `ℝ`. -/
theorem slopeBox_miss_ahead_sound {g : ℝ → ℝ} {t gLo m mLo : ℝ}
    (hmin : ∀ s, t ≤ s → g t + m * (s - t) ≤ g s)
    (hgLo : gLo ≤ g t) (hpos : 0 < gLo)
    (hmLo : mLo ≤ m) (hnonneg : 0 ≤ mLo) :
    ∀ s, t ≤ s → 0 < g s := by
  intro s hs
  have h1 := hmin s hs
  have h2 : 0 ≤ m * (s - t) := mul_nonneg (le_trans hnonneg hmLo) (sub_nonneg.mpr hs)
  linarith

/-- Outward-rounded clamped `SlopeBox` `tangent_step` soundness over `ℝ`. -/
theorem slopeBox_tangent_step_sound {g : ℝ → ℝ} {t gLo m mLo mHi step : ℝ}
    (hmin : ∀ s, t ≤ s → g t + m * (s - t) ≤ g s)
    (hgLo : gLo ≤ g t) (_hpos : 0 < gLo)
    (hmLo : mLo ≤ m) (hmHi : m ≤ mHi) (hneg : mHi < 0)
    (hstep : step ≤ gLo / (-mLo)) :
    ∀ s, t ≤ s → s < t + step → 0 < g s := by
  intro s hs1 hs2
  have hmLoNeg : mLo < 0 := lt_of_le_of_lt (le_trans hmLo hmHi) hneg
  have hposDen : 0 < -mLo := neg_pos.mpr hmLoNeg
  have hmul : (-mLo) * step ≤ gLo := by
    have := (le_div_iff₀' hposDen).mp hstep
    linarith
  have hdt : s - t < step := by linarith
  have hdtNonneg : 0 ≤ s - t := sub_nonneg.mpr hs1
  have hbound : (-m) * (s - t) ≤ (-mLo) * (s - t) := by
    apply mul_le_mul_of_nonneg_right _ hdtNonneg
    linarith
  have hstrict : (-mLo) * (s - t) < (-mLo) * step :=
    mul_lt_mul_of_pos_left hdt hposDen
  have h1 := hmin s hs1
  linarith

/-- `t_hi`-centered `4D CCD4` (`‖ω‖ · R_max`) separation soundness over `ℝ`. -/
theorem ccd4_t_hi_separation_sound
    {f_t : ℝ → ℝ} {tLo tHi dLo L vMax ωMax RMax : ℝ}
    (hL : 0 ≤ L) (hv : 0 ≤ vMax) (hω : 0 ≤ ωMax) (hR : 0 ≤ RMax)
    (hlip : ∀ t, tLo ≤ t → t ≤ tHi →
      |f_t tHi - f_t t| ≤ L * (vMax + ωMax * RMax) * (tHi - t))
    (hdLo : dLo ≤ f_t tHi)
    (hsep : L * (vMax + ωMax * RMax) * (tHi - tLo) < dLo) :
    ∀ t, tLo ≤ t → t ≤ tHi → 0 < f_t t := by
  intro t ht1 ht2
  have hvel : 0 ≤ L * (vMax + ωMax * RMax) := by positivity
  have hdt : tHi - t ≤ tHi - tLo := by linarith
  have hstep : L * (vMax + ωMax * RMax) * (tHi - t) ≤ L * (vMax + ωMax * RMax) * (tHi - tLo) :=
    mul_le_mul_of_nonneg_left hdt hvel
  have habs := abs_le.mp (hlip t ht1 ht2)
  linarith

end Theory.FloatError
