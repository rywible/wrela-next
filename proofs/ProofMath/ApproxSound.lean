/-
Epoch 2 Leaf Mathlib Soundness Bridge (`ProofMath.ApproxSound`: `Theory.Approx -> Spec.Epoch2.ApproxConst`).

Imports zero-Mathlib `Wrela.Spec.Epoch2.ApproxConst` AND Mathlib `Theory.Approx.*` to prove
that EVERY concrete micro-unit / fixed-point `Q3.12` predicate in `Wrela.Spec.Epoch2.ApproxConst`
is mathematically sound over `ℝ` (`0` sorry, `0` custom axioms).
-/

import Wrela.Spec.Epoch2.ApproxConst
import Theory.Approx

namespace ProofMath.ApproxSound

open Wrela.Spec.Epoch2.ApproxConst
open Theory.Approx.BrickPrune
open Theory.Approx.ConeStep4D
open Theory.Approx.SwarWaveQ312
open Theory.Approx.TropicalQmcEft
open Theory.Approx.RawCanonical

/-- Converts a micro-unit `MicroInterval` into a Mathlib `RealInterval` (`lo/1e6 .. hi/1e6`). -/
noncomputable def microToRealInterval (iv : MicroInterval) : RealInterval :=
  { lo := (iv.lo : ℝ) / 1000000, hi := (iv.hi : ℝ) / 1000000 }

/-- `brickPruneMinSound ia ib e = true` implies exact `min(fa_hw p, fb_hw p) = fa_hw p`
    for every `p ∈ Ω` under WGSL rounding errors `|fa_hw - fa|, |fb_hw - fb| ≤ e / 1e6`! -/
theorem spec_brickPruneMinSound_exact {α : Type*} {Ω : α → Prop}
    (ia ib : MicroInterval) (wgslErrMicro : Nat)
    (fa fb fa_hw fb_hw : α → ℝ)
    (hspec : brickPruneMinSound ia ib wgslErrMicro = true)
    (ha : Encloses Ω fa (microToRealInterval ia))
    (hb : Encloses Ω fb (microToRealInterval ib))
    (herra : ∀ p, Ω p → |fa_hw p - fa p| ≤ (wgslErrMicro : ℝ) / 1000000)
    (herrb : ∀ p, Ω p → |fb_hw p - fb p| ≤ (wgslErrMicro : ℝ) / 1000000) :
    ∀ p, Ω p → min (fa_hw p) (fb_hw p) = fa_hw p := by
  unfold brickPruneMinSound at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspec
  have hR : ((ia.hi + (wgslErrMicro : Int) : Int) : ℝ) ≤ ((ib.lo - (wgslErrMicro : Int) : Int) : ℝ) :=
    Int.cast_le.mpr hspec.2
  push_cast at hR
  have hsep : (microToRealInterval ia).hi + (wgslErrMicro : ℝ) / 1000000 ≤
      (microToRealInterval ib).lo - (wgslErrMicro : ℝ) / 1000000 := by
    unfold microToRealInterval; linarith
  exact brick_prune_min_left_wgsl_exact ha hb herra herrb hsep

/-- `brickPruneMaxSound ia ib e = true` implies exact `max(fa p, fb p) = fa p` across brick `Ω`. -/
theorem spec_brickPruneMaxSound_exact {α : Type*} {Ω : α → Prop}
    (ia ib : MicroInterval) (wgslErrMicro : Nat)
    (fa fb : α → ℝ)
    (hspec : brickPruneMaxSound ia ib wgslErrMicro = true)
    (ha : Encloses Ω fa (microToRealInterval ia))
    (hb : Encloses Ω fb (microToRealInterval ib)) :
    ∀ p, Ω p → max (fa p) (fb p) = fa p := by
  unfold brickPruneMaxSound at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspec
  have hR : ((ib.hi + (wgslErrMicro : Int) : Int) : ℝ) ≤ ((ia.lo - (wgslErrMicro : Int) : Int) : ℝ) :=
    Int.cast_le.mpr hspec.2
  push_cast at hR
  have hpos : (0 : ℝ) ≤ (wgslErrMicro : ℝ) := by positivity
  have hsep : (microToRealInterval ib).hi ≤ (microToRealInterval ia).lo := by
    unfold microToRealInterval; linarith
  exact brick_prune_max_left_exact ha hb hsep

/-- `brickPruneGammaTrueSound ic e = true` implies the `else` branch is dead across brick `Ω`. -/
theorem spec_brickPruneGammaTrue_exact {α : Type*} {Ω : α → Prop}
    (ic : MicroInterval) (wgslErrMicro : Nat) (g ft fe : α → ℝ)
    (hspec : brickPruneGammaTrueSound ic wgslErrMicro = true)
    (hg : Encloses Ω g (microToRealInterval ic)) :
    ∀ p, Ω p → (if 0 < g p then ft p else fe p) = ft p := by
  unfold brickPruneGammaTrueSound at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspec
  have hpos : 0 < (microToRealInterval ic).lo := by
    unfold microToRealInterval
    have h1 : (0 : Int) < (wgslErrMicro : Int) := by omega
    have h2 : (0 : Int) < ic.lo := lt_of_lt_of_le h1 hspec.2
    have h3 : (0 : ℝ) < (ic.lo : ℝ) := by exact_mod_cast h2
    linarith
  exact brick_prune_gamma_true_exact hg hpos

/-- `brickPruneGammaFalseSound ic e = true` implies the `then` branch is dead across brick `Ω`. -/
theorem spec_brickPruneGammaFalse_exact {α : Type*} {Ω : α → Prop}
    (ic : MicroInterval) (wgslErrMicro : Nat) (g ft fe : α → ℝ)
    (hspec : brickPruneGammaFalseSound ic wgslErrMicro = true)
    (hg : Encloses Ω g (microToRealInterval ic)) :
    ∀ p, Ω p → (if 0 < g p then ft p else fe p) = fe p := by
  unfold brickPruneGammaFalseSound at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspec
  have hnonpos : (microToRealInterval ic).hi ≤ 0 := by
    unfold microToRealInterval
    have h1 : ic.hi ≤ 0 := by omega
    have h2 : (ic.hi : ℝ) ≤ 0 := by exact_mod_cast h1
    linarith
  exact brick_prune_gamma_false_exact hg hnonpos

/-- `safeConeStep4DMicro q` soundly lower-bounds the real `CONE_STEP_4D` formula `coneStep4D`. -/
theorem spec_safeConeStep4DMicro_le_real (q : ConeStep4DQuery)
    (hL : 0 < q.lipMilli) :
    ((safeConeStep4DMicro q : ℝ) / 1000000) ≤
      coneStep4D ((q.distMicro : ℝ) / 1000000) ((q.ccd4Margin : ℝ) / 1000000)
        ((q.wgslMargin : ℝ) / 1000000) ((q.lipMilli : ℝ) / 1000)
        ((q.tMicro : ℝ) / 1000000) ((q.sinThetaMicro : ℝ) / 1000000) := by
  unfold safeConeStep4DMicro coneStep4D microScale
  by_cases hbad : (q.lipMilli == 0 || q.wgslMargin == 0 || !coneTrigConsistent q.sinThetaMicro q.cosThetaMicro) = true
  · simp only [hbad, ↓reduceIte, Nat.cast_zero, zero_div]
    exact le_max_left _ _
  · have hbadF : (q.lipMilli == 0 || q.wgslMargin == 0 || !coneTrigConsistent q.sinThetaMicro q.cosThetaMicro) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
    set effD : Int := q.distMicro - Int.ofNat q.ccd4Margin - Int.ofNat q.wgslMargin
    by_cases heff : effD ≤ 0
    · simp only [heff, ↓reduceIte, Nat.cast_zero, zero_div]
      exact le_max_left _ _
    · simp only [heff, ↓reduceIte]
      set dOverL : Int := effD * 1000 / Int.ofNat q.lipMilli
      set coneRadCeil : Int := Int.ofNat ((q.tMicro * q.sinThetaMicro + 1000000 - 1) / 1000000)
      set num : Int := dOverL - coneRadCeil
      split_ifs with hnum
      · simp only [Nat.cast_zero, zero_div]
        exact le_max_left _ _
      · apply le_trans _ (le_max_right _ _)
        have hdenPos : (0 : ℝ) < 1 + (q.sinThetaMicro : ℝ) / 1000000 := by positivity
        have hLR : (0 : ℝ) < (q.lipMilli : ℝ) / 1000 := by
          have : (0 : ℝ) < (q.lipMilli : ℝ) := by exact_mod_cast hL
          linarith
        have hstepNat : ((num.toNat * 1000000) / (1000000 + q.sinThetaMicro)) * (1000000 + q.sinThetaMicro) ≤
            num.toNat * 1000000 := Nat.div_mul_le_self _ _
        have hstepR : (((num.toNat * 1000000) / (1000000 + q.sinThetaMicro) : ℕ) : ℝ) *
            ((1000000 + q.sinThetaMicro : ℕ) : ℝ) ≤ (num.toNat : ℝ) * 1000000 := by
          exact_mod_cast hstepNat
        have hnumToNat : (num.toNat : ℝ) = (num : ℝ) := by
          have : (num.toNat : Int) = num := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hdOverLInt : dOverL * Int.ofNat q.lipMilli ≤ effD * 1000 := by
          have hposL : (0 : Int) < Int.ofNat q.lipMilli := by
            rw [Int.ofNat_eq_natCast]; exact_mod_cast hL
          have hdiv := Int.ediv_mul_le (effD * 1000) (ne_of_gt hposL)
          exact hdiv
        have hdOverLR : (dOverL : ℝ) * (q.lipMilli : ℝ) ≤ (effD : ℝ) * 1000 := by
          have := Int.cast_le (R := ℝ).mpr hdOverLInt
          simp only [Int.ofNat_eq_natCast] at this
          push_cast at this
          linarith
        have hdOverLDiv : (dOverL : ℝ) / 1000000 ≤
            ((q.distMicro : ℝ) / 1000000 - (q.ccd4Margin : ℝ) / 1000000 - (q.wgslMargin : ℝ) / 1000000) /
            ((q.lipMilli : ℝ) / 1000) := by
          rw [le_div_iff₀ hLR]
          have heffR : (effD : ℝ) = (q.distMicro : ℝ) - (q.ccd4Margin : ℝ) - (q.wgslMargin : ℝ) := by
            simp only [effD, Int.ofNat_eq_natCast]; push_cast; ring
          rw [heffR] at hdOverLR
          nlinarith
        have hceilNat : q.tMicro * q.sinThetaMicro ≤
            ((q.tMicro * q.sinThetaMicro + 1000000 - 1) / 1000000) * 1000000 := by omega
        have hceilR : (q.tMicro : ℝ) * (q.sinThetaMicro : ℝ) ≤ (coneRadCeil : ℝ) * 1000000 := by
          have h1 : ((q.tMicro * q.sinThetaMicro : ℕ) : ℝ) ≤
              ((((q.tMicro * q.sinThetaMicro + 1000000 - 1) / 1000000) * 1000000 : ℕ) : ℝ) := by
            exact_mod_cast hceilNat
          have hEqN : q.tMicro * q.sinThetaMicro + 1000000 - 1 = q.tMicro * q.sinThetaMicro + 999999 := by omega
          have h2 : (coneRadCeil : ℝ) = (((q.tMicro * q.sinThetaMicro + 999999) / 1000000 : ℕ) : ℝ) := by
            simp only [coneRadCeil, hEqN, Int.ofNat_eq_natCast, Int.cast_natCast]
          rw [h2]
          push_cast at h1
          linarith
        rw [le_div_iff₀ hdenPos]
        have hnumDef : (num : ℝ) = (dOverL : ℝ) - (coneRadCeil : ℝ) := by
          simp only [num]; push_cast; ring
        rw [hnumToNat, hnumDef] at hstepR
        push_cast at hstepR
        nlinarith

/-- `safeConeBackoffMicro tStop cosThetaMicro` soundly lower-bounds `t_stop * cos θ_diag` over `ℝ`. -/
theorem spec_safeConeBackoffMicro_sound (tStopMicro cosThetaMicro : Nat)
    {θ_diag α t_hit : ℝ}
    (hcosLe : (cosThetaMicro : ℝ) / 1000000 ≤ Real.cos θ_diag)
    (hα0 : 0 ≤ α) (hαθ : α ≤ θ_diag) (hθPi : θ_diag ≤ Real.pi / 2)
    (hhit : ((tStopMicro : ℝ) / 1000000) * Real.cos α ≤ t_hit) :
    ((safeConeBackoffMicro tStopMicro cosThetaMicro : ℝ) / 1000000) ≤ t_hit := by
  have hback := coneBackoff_cos_sound (t_stop := (tStopMicro : ℝ) / 1000000)
    (by positivity) hα0 hαθ hθPi hhit
  unfold safeConeBackoffMicro microScale
  by_cases hgt : cosThetaMicro > 1000000
  · simp only [hgt, ↓reduceIte, Nat.cast_zero, zero_div]
    have hcos0 : 0 ≤ Real.cos θ_diag := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθPi⟩
    have h0 : 0 ≤ ((tStopMicro : ℝ) / 1000000) * Real.cos θ_diag := by positivity
    linarith
  · simp only [hgt, ↓reduceIte]
    have hnat : ((tStopMicro * cosThetaMicro) / 1000000) * 1000000 ≤ tStopMicro * cosThetaMicro :=
      Nat.div_mul_le_self _ _
    have hR : (((tStopMicro * cosThetaMicro) / 1000000 : ℕ) : ℝ) * 1000000 ≤
        (tStopMicro : ℝ) * (cosThetaMicro : ℝ) := by exact_mod_cast hnat
    have h1 : (((tStopMicro * cosThetaMicro) / 1000000 : ℕ) : ℝ) / 1000000 ≤
        ((tStopMicro : ℝ) / 1000000) * ((cosThetaMicro : ℝ) / 1000000) := by linarith
    have h2 : ((tStopMicro : ℝ) / 1000000) * ((cosThetaMicro : ℝ) / 1000000) ≤
        ((tStopMicro : ℝ) / 1000000) * Real.cos θ_diag :=
      mul_le_mul_of_nonneg_left hcosLe (by positivity)
    linarith

/-- `SwarWaveConfig.sound cfg = true` guarantees strict CFL `c2Q12 / 4096 < 1/2` and positive-definite
    symplectic leapfrog mode energy for EVERY 2D 5-point stencil eigenvalue `λ ∈ [0, 8]`! -/
theorem spec_swarWaveConfig_symplectic_sound (cfg : SwarWaveConfig)
    (hspec : cfg.sound = true) (lam hPrev hCur : ℝ)
    (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 8) :
    ((cfg.c2Q12 : ℝ) / (Wrela.Spec.Epoch2.ApproxConst.q312Scale : ℝ)) < (1 : ℝ) / 2 ∧
    0 ≤ symplecticModeEnergy (((cfg.c2Q12 : ℝ) / (Wrela.Spec.Epoch2.ApproxConst.q312Scale : ℝ)) * lam) hPrev hCur := by
  unfold SwarWaveConfig.sound q312MaxCflSq at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  have hc2Le : (cfg.c2Q12 : ℝ) ≤ 2047 := by exact_mod_cast hspec.1.2
  have hsc : (Wrela.Spec.Epoch2.ApproxConst.q312Scale : ℝ) = 4096 := by
    unfold Wrela.Spec.Epoch2.ApproxConst.q312Scale; norm_num
  rw [hsc]
  have hc2Lt : (cfg.c2Q12 : ℝ) / 4096 < (1 : ℝ) / 2 := by linarith
  have hc2Nonneg : (0 : ℝ) ≤ (cfg.c2Q12 : ℝ) / 4096 := by positivity
  refine ⟨hc2Lt, symplecticModeEnergy_nonneg (by positivity) (by nlinarith)⟩

/-- `tropicalSminCutoffSound a b k e = true` guarantees exact `sminPoly = min` over `ℝ`
    even under `±e / 1e6` WGSL rounding perturbations! -/
theorem spec_tropicalSminCutoffSound_exact (aMicro bMicro kMicro : Int) (wgslErrMicro : Nat)
    (δa δb : ℝ)
    (hspec : tropicalSminCutoffSound aMicro bMicro kMicro wgslErrMicro = true)
    (hδa : |δa| ≤ (wgslErrMicro : ℝ) / 1000000)
    (hδb : |δb| ≤ (wgslErrMicro : ℝ) / 1000000) :
    sminPoly ((aMicro : ℝ) / 1000000 + δa) ((bMicro : ℝ) / 1000000 + δb) ((kMicro : ℝ) / 1000000) =
      min ((aMicro : ℝ) / 1000000 + δa) ((bMicro : ℝ) / 1000000 + δb) := by
  unfold tropicalSminCutoffSound at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspec
  have h1 := Int.cast_le (R := ℝ).mpr hspec.2
  push_cast at h1
  have hnatAbs : ((aMicro - bMicro).natAbs : ℝ) = |(aMicro : ℝ) - (bMicro : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  have hsepR : (kMicro : ℝ) + 2 * (wgslErrMicro : ℝ) ≤ |(aMicro : ℝ) - (bMicro : ℝ)| := by
    linarith
  have htri : |((aMicro : ℝ) / 1000000 + δa) - ((bMicro : ℝ) / 1000000 + δb)| ≥ (kMicro : ℝ) / 1000000 := by
    have hδaB := abs_le.mp hδa
    have hδbB := abs_le.mp hδb
    have hkpos : (0 : ℝ) < (kMicro : ℝ) := by exact_mod_cast hspec.1.1
    rcases le_total (bMicro : ℝ) (aMicro : ℝ) with hba | hab
    · rw [abs_of_nonneg (by linarith)] at hsepR
      have hpos : 0 ≤ ((aMicro : ℝ) / 1000000 + δa) - ((bMicro : ℝ) / 1000000 + δb) := by linarith
      rw [abs_of_nonneg hpos]
      linarith
    · rw [abs_of_nonpos (by linarith)] at hsepR
      have hneg : ((aMicro : ℝ) / 1000000 + δa) - ((bMicro : ℝ) / 1000000 + δb) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith
  exact sminPoly_cutoff_exact htri

/-- `RawCanonical` bridge: on `FluxBounds`-certified finite outputs, single-exit `-0.0 -> +0.0`
    canonicalization is bit-identical to full guarded sanitization (zero NaN/Inf/signed-zero escape). -/
theorem spec_rawExitCanonical_eq_guarded (bits : BitVec 32) (hfin : isFiniteBits32 bits = true) :
    canonicalizeNegZero32 bits = guardedSanitize32 bits ∧
    canonicalizeNegZero32 bits ≠ 0x80000000#32 :=
  ⟨raw_exit_canonical_eq_guarded bits hfin, canonicalizeNegZero32_no_neg_zero bits⟩

/-- `RawCanonical` division closure bridge over `ℝ`: positive divisor lower bound `δ > 0`
    certifies finite hardware output bound `|q_hw| ≤ A / δ + ε`. -/
theorem spec_rawDivFiniteClosure {a b q_hw A δ ε : ℝ}
    (hA : |a| ≤ A) (hδPos : 0 < δ) (hδ : δ ≤ |b|) (herr : |q_hw - a / b| ≤ ε) :
    |q_hw| ≤ A / δ + ε :=
  raw_div_finite_closure hA hδPos hδ herr

/-- `RawCanonical` FMA closure bridge over `ℝ`: bounded operands certify finite hardware output
    `|r_hw| ≤ A * B + C + ε`. -/
theorem spec_rawFmaFiniteClosure {a b c r_hw A B C ε : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : |c| ≤ C)
    (herr : |r_hw - (a * b + c)| ≤ ε) :
    |r_hw| ≤ A * B + C + ε :=
  raw_fma_finite_closure hA hB hC herr

end ProofMath.ApproxSound
