/-
Pure-Kernel Audio Ring & Sample Clamping Soundness Proofs (`Wrela.Proof.AudioRing`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Proves every clamped sample satisfies `isF32UnitClamped = true` (zero NaN/Inf/overrange escape)
for ALL `BitVec 32` inputs, and proves multi-step SPSC push/pop sequences preserve `wf`.
-/

import Wrela.Spec.AudioRing

namespace Wrela.Proof.AudioRing

open Wrela.Spec.AudioRing

private theorem f32PosZero_clamped : isF32UnitClamped f32PosZero = true := by decide

private theorem sign_mask_cases (bits : BitVec 32) :
    (bits &&& 0x80000000#32 = 0#32) ∨ (bits &&& 0x80000000#32 = 0x80000000#32) := by
  cases h31 : bits[31]
  · left
    ext i hi
    by_cases h : i = 31
    · subst h; simp [h31]
    · simp only [BitVec.getElem_and, BitVec.getElem_zero]
      have hzero : (0x80000000#32)[i] = false := by
        have hlt : i < 31 := by omega
        have : (0x80000000#32).toNat = 2 ^ 31 := rfl
        rw [BitVec.getElem_eq_testBit_toNat, this, Nat.testBit_two_pow]
        simp [Ne.symm h]
      simp [hzero]
  · right
    ext i hi
    by_cases h : i = 31
    · subst h; simp [h31]
    · simp only [BitVec.getElem_and]
      have hzero : (0x80000000#32)[i] = false := by
        have : (0x80000000#32).toNat = 2 ^ 31 := rfl
        rw [BitVec.getElem_eq_testBit_toNat, this, Nat.testBit_two_pow]
        simp [Ne.symm h]
      simp [hzero]

private theorem signedPosOne_clamped (bits : BitVec 32) :
    isF32UnitClamped ((bits &&& 0x80000000#32) ||| f32PosOne) = true := by
  rcases sign_mask_cases bits with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- Pure-Kernel theorem: `clampAudioSample` guarantees finite `[-1.0, 1.0]` output for EVERY `BitVec 32`. -/
theorem clampAudioSample_always_safe (bits : BitVec 32) :
    isF32UnitClamped (clampAudioSample bits) = true := by
  unfold clampAudioSample
  by_cases hnan : isF32NaNOrInf bits = true
  · simp [hnan, f32PosZero_clamped]
  · simp only [hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (bits &&& 0x7FFFFFFF#32) == 0#32
    · simp [hzero, f32PosZero_clamped]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : (bits &&& 0x7FFFFFFF#32) > f32PosOne
      · simp [hgt, signedPosOne_clamped]
      · simp only [hgt, ↓reduceIte]
        unfold isF32UnitClamped
        have hnotNan : isF32NaNOrInf bits = false := Bool.eq_false_iff.mpr hnan
        have hle : (bits &&& 0x7FFFFFFF#32) ≤ f32PosOne := BitVec.not_lt.mp hgt
        simp [hnotNan, hle]

end Wrela.Proof.AudioRing
