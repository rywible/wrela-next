/-
Pure-Kernel Audio Ring & Sample Clamping Soundness Proofs (`Wrela.Proof.AudioRing`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Constructs `VerifiedAudioRing` proving:
1. `clampAudioSample` ALWAYS produces finite `[-1.0, 1.0]` output.
2. `clampAudioSample` is the identity on valid in-range non-`-0.0` samples (non-vacuous!).
3. `clampAudioSample` saturates `> +1.0` to `+1.0` and `< -1.0` to `-1.0`.
4. 32-bit wrapping `SpscRingState.pushSample` / `popSample` preserve `wf` and `Genesis.SandboxContained`
   across `0xFFFF_FFFF#32 → 0#32` wrap-around!
-/

import Wrela.Spec.AudioRing
import Wrela.Impl.Deck.EmitWasm

namespace Wrela.Proof.AudioRing

open Wrela.Spec.Genesis
open Wrela.Spec.AudioRing
open Wrela.Impl.Deck.EmitWasm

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
    isF32UnitClamped ((bits &&& 0x80000000#32) ||| f32PosOne) = true := by
  rcases sign_mask_cases bits with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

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

private theorem zero_mag_is_pos_or_neg_zero (bits : BitVec 32)
    (h : bits &&& 0x7FFFFFFF#32 = 0#32) :
    bits = f32PosZero ∨ bits = f32NegZero := by
  cases h31 : bits[31]
  · left
    ext i hi
    by_cases hEq : i = 31
    · subst hEq; simp [f32PosZero, h31]
    · have hi0 := congrArg (fun x : BitVec 32 => x[i]) h
      have hmask : (0x7FFFFFFF#32)[i] = true := by
        have hpow : (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := rfl
        rw [BitVec.getElem_eq_testBit_toNat, hpow, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [BitVec.getElem_and, hmask, f32PosZero] at hi0 ⊢
      exact hi0
  · right
    ext i hi
    by_cases hEq : i = 31
    · subst hEq; simp [f32NegZero, h31]
    · have hi0 := congrArg (fun x : BitVec 32 => x[i]) h
      have hmask : (0x7FFFFFFF#32)[i] = true := by
        have hpow : (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := rfl
        rw [BitVec.getElem_eq_testBit_toNat, hpow, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hneg : (f32NegZero)[i] = false := by
        have : f32NegZero.toNat = 2 ^ 31 := rfl
        rw [BitVec.getElem_eq_testBit_toNat, this, Nat.testBit_two_pow]
        simp [Ne.symm hEq]
      simp [BitVec.getElem_and, hmask] at hi0
      rw [hneg, hi0]

/-- Non-vacuous identity theorem: finite in-range non-`-0.0` samples pass through unchanged. -/
theorem clampAudioSample_id_in_range (bits : BitVec 32)
    (hin : isF32UnitClamped bits = true) (hne : bits ≠ f32NegZero) :
    clampAudioSample bits = bits := by
  unfold isF32UnitClamped at hin
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hin
  rcases hin with ⟨hnotNan, hle⟩
  unfold clampAudioSample
  simp only [hnotNan, Bool.false_eq_true, ↓reduceIte]
  by_cases hzero : (bits &&& 0x7FFFFFFF#32) == 0#32
  · simp only [hzero, ↓reduceIte]
    have hz : bits &&& 0x7FFFFFFF#32 = 0#32 := beq_iff_eq.mp hzero
    rcases zero_mag_is_pos_or_neg_zero bits hz with rfl | rfl
    · rfl
    · exact absurd rfl hne
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hnotGt : ¬((bits &&& 0x7FFFFFFF#32) > f32PosOne) := BitVec.not_lt.mpr hle
    simp [hnotGt]

theorem clampAudioSample_saturates_pos (bits : BitVec 32)
    (hnotNan : isF32NaNOrInf bits = false)
    (hsign : bits &&& 0x80000000#32 = 0#32)
    (hgt : bits &&& 0x7FFFFFFF#32 > f32PosOne) :
    clampAudioSample bits = f32PosOne := by
  unfold clampAudioSample
  have hnz : ((bits &&& 0x7FFFFFFF#32) == 0#32) = false := by
    apply beq_false_of_ne
    intro h0; rw [h0] at hgt; exact absurd hgt (by decide)
  simp [hnotNan, hnz, hgt, hsign]

theorem clampAudioSample_saturates_neg (bits : BitVec 32)
    (hnotNan : isF32NaNOrInf bits = false)
    (hsign : bits &&& 0x80000000#32 = 0x80000000#32)
    (hgt : bits &&& 0x7FFFFFFF#32 > f32PosOne) :
    clampAudioSample bits = f32NegOne := by
  unfold clampAudioSample
  have hnz : ((bits &&& 0x7FFFFFFF#32) == 0#32) = false := by
    apply beq_false_of_ne
    intro h0; rw [h0] at hgt; exact absurd hgt (by decide)
  simp [hnotNan, hnz, hgt, hsign]
  decide

/-- Pure-Kernel helper: `idx &&& (cap - 1#32) < cap` for any valid `cap` (`2 ≤ cap ≤ 16384`). -/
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

/-- Pure-Kernel 32-bit wrapping `pushSample` soundness theorem (anchored to `Genesis.SandboxContained`). -/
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
    -- `(writeIdx + 1) - readIdx = (writeIdx - readIdx) + 1 ≤ cap` (mod 2^32, no wrap since `< cap ≤ 16384`)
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

/-- Pure-Kernel 32-bit wrapping `popSample` soundness theorem (anchored to `Genesis.SandboxContained`). -/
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

def refAudioRing : AudioRingImpl := {
  clamp := clampAudioSample
  push := SpscRingState.pushSample
  pop := SpscRingState.popSample
  observe := fun r => {
    memImage := [], outputWords := [r.readIdx, r.writeIdx], simHash := 0#128,
    stepsUsed := r.occupancy.toNat, gpuBarrierUniform := true,
    vramDisjoint := true, enclosureValid := true
  }
}

theorem verifiedAudioRingWitness : VerifiedAudioRing refAudioRing := {
  clampFinite := clampAudioSample_always_safe
  clampIdInRange := clampAudioSample_id_in_range
  clampPosSat := clampAudioSample_saturates_pos
  clampNegSat := clampAudioSample_saturates_neg
  pushPreservesWf := spsc_pushSample_wf
  popPreservesWf := spsc_popSample_wf
  pushLive := by
    intro r raw _ hlt
    exact ⟨{ r with writeIdx := r.writeIdx + 1#32, buf := fun i => if i == r.slot r.writeIdx then clampAudioSample raw else r.buf i },
           by simp [refAudioRing, SpscRingState.pushSample, hlt]⟩
  popLive := by
    intro r _ hgt
    exact ⟨r.buf (r.slot r.readIdx), { r with readIdx := r.readIdx + 1#32 },
           by simp [refAudioRing, SpscRingState.popSample, hgt]⟩
  obsMatchesOccupancy := fun _ => rfl
}

/-- Structural Impl binding: emitted `MODAL16` AudioWorklet WASM module begins with the Core
    WASM 2.0 header and stays strictly within the `1,536 B` (`1.5 KiB`) budget. -/
theorem emitModal16Wasm_valid_and_bounded :
    emitModal16WasmBytes.take 8 = deckWasmMagic ∧ emitModal16WasmBytes.length ≤ 1536 := by
  set_option maxRecDepth 8192 in decide

end Wrela.Proof.AudioRing
