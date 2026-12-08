/-
Epoch 2 Algebraic Structural WGSL Tape-VM Semantics & Tier B GPU Ban Proofs
(`Wrela.Proof.Epoch2.WgslSemantics`).

Pure-Kernel Tier (zero `bv_decide`; proves FTZ-immune `wgslCanonicalizeZero32 x = canonicalizeZero32 x`
across ALL `2^32` IEEE-754 `f32` bit patterns, `0` sorry, `0` custom axioms).
Instantiates `VerifiedWgslSemanticsV2` directly over production `EmitFluxVm.runtimeWgslSemanticsV2Impl`.
-/

import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Impl.Wgsl.EmitFluxVm

namespace Wrela.Proof.Epoch2.WgslSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Impl.Wgsl.EmitFluxVm

private theorem bit31_negZero32 : (0x80000000#32 : BitVec 32)[31] = true := by decide

private theorem wgslCanonicalizeZero32_eq_spec (x : BitVec 32) :
    wgslCanonicalizeZero32 x = canonicalizeZero32 x := by
  unfold wgslCanonicalizeZero32 canonicalizeZero32
  by_cases h : x = 0x80000000#32
  · subst h; decide
  · have hBeq : (x == 0x80000000#32) = false := beq_false_of_ne h
    have hZ : ((x &&& 0x7FFFFFFF#32) == 0#32) = (x == 0#32) := by
      by_cases hz : x = 0#32
      · subst hz; decide
      · rw [beq_false_of_ne hz]
        apply beq_false_of_ne
        intro hAnd
        have hBits : ∀ i (hi : i < 31), x[i] = false := fun i hi => by
          have hb := congrArg (fun b : BitVec 32 => b[i]'(by omega)) hAnd
          simp only [BitVec.getElem_and, BitVec.getElem_zero] at hb
          have hMask : (0x7FFFFFFF#32 : BitVec 32)[i]'(by omega) = true := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
            have hPow : 2 ^ i < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) hi
            have hMod : (0x7FFFFFFF : Nat) % 2 ^ 32 = 2 ^ 31 - 1 := by decide
            rw [hMod, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
          rw [hMask, Bool.and_true] at hb; exact hb
        by_cases hTop : x[31] = true
        · apply h; apply BitVec.eq_of_getElem_eq; intro i hi
          by_cases h31 : i = 31
          · subst h31; rw [hTop, bit31_negZero32]
          · rw [hBits i (by omega)]
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
              show (0x80000000 : Nat) % 2 ^ 32 = 2 ^ 31 by decide,
              Nat.testBit_two_pow, decide_eq_false (by omega : ¬ 31 = i)]
        · apply hz; apply BitVec.eq_of_getElem_eq; intro i hi
          by_cases h31 : i = 31
          · subst h31; simp [Bool.eq_false_iff.mpr hTop]
          · simp [hBits i (by omega)]
    rw [hBeq, hZ]
    cases hx0 : (x == 0#32) with
    | false => rfl
    | true => exact (beq_iff_eq.mp hx0).symm

private theorem allModules_valid : ∀ m, m ∈ allEpoch2WgslAsts → m.valid = true := by
  have hall : allEpoch2WgslAsts.all WgslModuleAst.valid = true := by decide
  intro m hm
  exact List.all_eq_true.mp hall m hm

private theorem tier_ne_of_bne (t : HardwareTier) (h : (t != .tierBStrictRne) = true) :
    t ≠ .tierBStrictRne := by
  cases t with
  | tierAExact => intro hc; cases hc
  | tierBStrictRne => cases h
  | tierCOutwardWgsl => intro hc; cases hc

private theorem allModules_noTierB : ∀ m, m ∈ allEpoch2WgslAsts →
    m.hasTierBFpHelper = false ∧ ∀ a, a ∈ m.arms → a.tier ≠ .tierBStrictRne := by
  have hall : allEpoch2WgslAsts.all (fun m =>
      !m.hasTierBFpHelper && m.arms.all (fun a => a.tier != .tierBStrictRne)) = true := by
    decide
  intro m hm
  have h1 := List.all_eq_true.mp hall m hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  refine ⟨h1.1, ?_⟩
  intro a ha
  exact tier_ne_of_bne a.tier (List.all_eq_true.mp h1.2 a ha)

theorem verifiedWgslSemanticsV2Witness : VerifiedWgslSemanticsV2 runtimeWgslSemanticsV2Impl := {
  validateMatches  := fun _ => rfl
  suiteValid       := by decide
  allModulesValid  := allModules_valid
  noTierBOnGpu     := allModules_noTierB
  canonZeroExact   := by
    unfold ExactBitDet runtimeWgslSemanticsV2Impl
    dsimp only
    intro x
    rw [wgslCanonicalizeZero32_eq_spec]
  evalExactMatches := fun _ _ _ => rfl
  obsMatches       := fun _ => ⟨rfl, rfl, rfl⟩
}

end Wrela.Proof.Epoch2.WgslSemantics
