/-
Epoch 2 Lock-Free 32-Bit Wrapping SPSC Audio Ring & `MODAL16` Proofs
(`Wrela.Proof.Epoch2.AudioRing`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Instantiates `VerifiedAudioRingV2` directly over production `EmitAotWasm.runtimeAudioRingV2Impl`.
-/

import Wrela.Spec.Epoch2.AudioRing
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.AudioRing

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.AudioRing
open Wrela.Impl.Deck.EmitAotWasm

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
    isF32UnitClamped ((bits &&& 0x80000000#32) ||| f32PosOne) = true ∧
    ((bits &&& 0x80000000#32) ||| f32PosOne) ≠ f32NegZero := by
  rcases sign_mask_cases bits with h0 | h1
  · rw [h0]; exact ⟨by decide, by decide⟩
  · rw [h1]; exact ⟨by decide, by decide⟩

theorem clampAudioSample_safe_and_nonzero (bits : BitVec 32) :
    isF32UnitClamped (clampAudioSample bits) = true ∧ clampAudioSample bits ≠ f32NegZero := by
  unfold clampAudioSample
  by_cases hnan : isF32NaNOrInf bits = true
  · simp [hnan, f32PosZero_clamped]; decide
  · simp only [hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (bits &&& 0x7FFFFFFF#32) == 0#32
    · simp [hzero, f32PosZero_clamped]; decide
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : (bits &&& 0x7FFFFFFF#32) > f32PosOne
      · simp [hgt, signedPosOne_clamped]
      · simp only [hgt, ↓reduceIte]
        have hnotNan : isF32NaNOrInf bits = false := Bool.eq_false_iff.mpr hnan
        have hle : (bits &&& 0x7FFFFFFF#32) ≤ f32PosOne := BitVec.not_lt.mp hgt
        refine ⟨by unfold isF32UnitClamped; simp [hnotNan, hle], ?_⟩
        intro heq
        subst heq
        simp [f32NegZero] at hzero

private theorem slot_lt_cap (idx cap : BitVec 32) (hcap : isValidAudioCap cap = true) :
    (idx &&& (cap - 1#32)).toNat < cap.toNat := by
  unfold isValidAudioCap at hcap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
  rcases hcap with ⟨⟨hge2, _⟩, _⟩
  have hpos : 0 < cap.toNat := by
    have : 2 ≤ cap.toNat := BitVec.le_def.mp hge2
    omega
  have hsub : (cap - 1#32).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have h1 : (1#32).toNat = 1 := rfl
    omega
  have hle : (idx &&& (cap - 1#32)).toNat ≤ (cap - 1#32).toNat := Nat.and_le_right
  omega

theorem spsc_pushSample_wf (r : SpscRingState) (raw : BitVec 32) (r' : SpscRingState)
    (hwf : r.wf) (h : r.pushSample raw = some r') :
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.writeIdx) 1 := by
  unfold SpscRingState.pushSample at h
  split at h
  · rename_i hlt
    injection h with heq; subst heq
    rcases hwf with ⟨hcap, _⟩
    have hslot := slot_lt_cap r.writeIdx r.cap hcap
    refine ⟨⟨hcap, ?_⟩, ⟨by decide, by unfold SpscRingState.slot; omega⟩⟩
    unfold SpscRingState.occupancy at hlt ⊢
    dsimp only
    have hEq : r.writeIdx + 1#32 - r.readIdx = (r.writeIdx - r.readIdx) + 1#32 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm 1#32 (-r.readIdx), ← BitVec.add_assoc]
    rw [hEq]
    unfold isValidAudioCap at hcap
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    have hcapLe : r.cap.toNat ≤ 16384 := BitVec.le_def.mp hcap.1.2
    have hltNat : (r.writeIdx - r.readIdx).toNat < r.cap.toNat := BitVec.lt_def.mp hlt
    rw [BitVec.le_def, BitVec.toNat_add]
    have h1 : (1#32).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

theorem spsc_popSample_wf (r : SpscRingState) (sample : BitVec 32) (r' : SpscRingState)
    (hwf : r.wf) (h : r.popSample = some (sample, r')) :
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.readIdx) 1 := by
  unfold SpscRingState.popSample at h
  split at h
  · rename_i hgt
    injection h with heq
    have hr' : r' = { r with readIdx := r.readIdx + 1#32 } := (Prod.mk.inj heq).2.symm
    subst hr'
    rcases hwf with ⟨hcap, hle⟩
    have hslot := slot_lt_cap r.readIdx r.cap hcap
    refine ⟨⟨hcap, ?_⟩, ⟨by decide, by unfold SpscRingState.slot; omega⟩⟩
    unfold SpscRingState.occupancy at hgt hle ⊢
    dsimp only
    have hEq : r.writeIdx - (r.readIdx + 1#32) = (r.writeIdx - r.readIdx) - 1#32 := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-r.readIdx) 1#32,
          ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]
    rw [hEq]
    have hgtNat : 0 < (r.writeIdx - r.readIdx).toNat := BitVec.lt_def.mp hgt
    have hleNat : (r.writeIdx - r.readIdx).toNat ≤ r.cap.toNat := BitVec.le_def.mp hle
    rw [BitVec.le_def, BitVec.toNat_sub]
    have h1 : (1#32).toNat = 1 := rfl
    omega
  · cases h

theorem verifiedAudioRingV2Witness : VerifiedAudioRingV2 runtimeAudioRingV2Impl := {
  clampMatches        := fun _ => rfl
  clampExactDet       := fun _ => rfl
  clampFinite         := clampAudioSample_safe_and_nonzero
  modalMatches        := fun _ => rfl
  pushMatches         := fun _ _ => rfl
  popMatches          := fun _ => rfl
  pushPreservesWf     := spsc_pushSample_wf
  popPreservesWf      := spsc_popSample_wf
  pushLive            := by
    intro r raw _ hlt
    exact ⟨{ r with writeIdx := r.writeIdx + 1#32, buf := fun i => if i == r.slot r.writeIdx then clampAudioSample raw else r.buf i },
           by simp [runtimeAudioRingV2Impl, SpscRingState.pushSample, hlt]⟩
  popLive             := by
    intro r _ hgt
    exact ⟨r.buf (r.slot r.readIdx), { r with readIdx := r.readIdx + 1#32 },
           by simp [runtimeAudioRingV2Impl, SpscRingState.popSample, hgt]⟩
  obsMatchesOccupancy := fun _ => rfl
}

end Wrela.Proof.Epoch2.AudioRing
