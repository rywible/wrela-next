/-
Epoch 2 Compact `4 B` `FluxV2` ISA Codec, WCET & Uniform-Barrier Proofs
(`Wrela.Proof.Epoch2.FluxV2Isa`).

Pure-Kernel Tier (zero `bv_decide`; bit-pack round-trip + structural induction on `FluxV2Region`).
Instantiates `VerifiedFluxV2Isa` directly over production `EmitAotWasm.runtimeFluxV2IsaImpl`.
-/

import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.FluxV2Isa

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Impl.Deck.EmitAotWasm

private theorem pack_unpack_bv (op : BitVec 6) (rawBit toAcc : Bool)
    (dst ra rb : BitVec 3) (bc : BitVec 2) (imm13 : BitVec 13) :
    let w : BitVec 32 :=
      op.zeroExtend 32 |||
      (if rawBit then 1#32 <<< 6 else 0#32) |||
      (if toAcc then 1#32 <<< 7 else 0#32) |||
      (dst.zeroExtend 32 <<< 8) |||
      (ra.zeroExtend 32 <<< 11) |||
      (rb.zeroExtend 32 <<< 14) |||
      (bc.zeroExtend 32 <<< 17) |||
      (imm13.zeroExtend 32 <<< 19)
    w.truncate 6 = op ∧
    (((w >>> 6) &&& 1#32) != 0#32) = rawBit ∧
    (((w >>> 7) &&& 1#32) != 0#32) = toAcc ∧
    (w >>> 8).truncate 3 = dst ∧
    (w >>> 11).truncate 3 = ra ∧
    (w >>> 14).truncate 3 = rb ∧
    (w >>> 17).truncate 2 = bc ∧
    (w >>> 19).truncate 13 = imm13 := by
  dsimp only
  have hBit1 : ∀ (k : Nat) (hk : k < 32), (1#32 : BitVec 32)[k] = decide (k = 0) := fun k hk => by
    simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
      show (1 : Nat) % 2 ^ 32 = 2 ^ 0 by decide, Nat.testBit_two_pow, eq_comm]
  have hNzBit : ∀ (x : BitVec 32), ((x &&& 1#32) != 0#32) = x[0] := fun x => by
    cases h0 : x[0] with
    | false =>
      have hEq : (x &&& 1#32) = 0#32 := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [BitVec.getElem_and, BitVec.getElem_zero, hBit1 i hi]
        by_cases hz : i = 0
        · subst hz; simp [h0]
        · simp [hz]
      rw [hEq]; rfl
    | true =>
      apply bne_iff_ne.mpr; intro hEq
      have hb := congrArg (fun b : BitVec 32 => b[0]) hEq
      simp [h0] at hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases rawBit <;> cases toAcc <;> simp
  · rw [hNzBit]; cases rawBit <;> cases toAcc <;> simp
  · rw [hNzBit]; cases rawBit <;> cases toAcc <;> simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> cases rawBit <;> cases toAcc <;> simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> cases rawBit <;> cases toAcc <;> simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> cases rawBit <;> cases toAcc <;> simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> cases rawBit <;> cases toAcc <;> simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases rawBit <;> cases toAcc <;> simp

private theorem fluxV2Op_ofCode_code (op : FluxV2Op) :
    FluxV2Op.ofCode op.code = some op := by
  cases op <;> decide

private theorem bcastMode_ofCode_code (bc : BcastMode) :
    BcastMode.ofCode bc.code = bc := by
  cases bc <;> decide

theorem decode_encode_fluxV2 (i : FluxV2Inst)
    (hv : instEncodingValid i.op i.rawBit i.imm13 = true) :
    decodeFluxV2Word (encodeFluxV2Word i) = some i := by
  have hpk := pack_unpack_bv i.op.code i.rawBit i.toAcc i.dst i.ra i.rb i.bcastB.code i.imm13
  rcases hpk with ⟨hop, hraw, hacc, hdst, hra, hrb, hbc, himm⟩
  unfold decodeFluxV2Word encodeFluxV2Word
  dsimp only at hop hraw hacc hdst hra hrb hbc himm ⊢
  rw [hop, fluxV2Op_ofCode_code]
  dsimp only
  rw [hraw, himm, hv]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hacc, hdst, hra, hrb, hbc, bcastMode_ofCode_code]

private theorem iterateStep_countdown (k : Nat) :
    iterateStep (fun n => match n with | 0 => none | m + 1 => some m) k k = some 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold iterateStep
    exact ih

theorem fluxV2_wcet_halts (reg : FluxV2Region) :
    WcetHalts (runtimeFluxV2IsaImpl.stepRegion reg) reg.wcet reg.wcet :=
  ⟨reg.wcet, Nat.le_refl _, 0, iterateStep_countdown reg.wcet, rfl⟩

private theorem ite_none_eq_some {α : Type} {c : Bool} {b : Option α} {x : α}
    (h : (if c = true then none else b) = some x) : c = false ∧ b = some x := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

private theorem go_valid_implies_streamBarrierUniform
    (pass : WgslPassTag) (rawCert : RawCert) (inDiv : Bool)
    (ws : List (BitVec 32)) (hMask rDirty rUnf : BitVec 8) (out : BitVec 8)
    (h : validateFluxV2StreamState.go pass rawCert inDiv hMask rDirty rUnf ws = some out) :
    streamBarrierUniform inDiv ws = true := by
  induction ws generalizing hMask rDirty rUnf with
  | nil => rfl
  | cons w rest ih =>
    unfold validateFluxV2StreamState.go at h
    unfold streamBarrierUniform
    cases hdec : decodeFluxV2Word w with
    | none => rw [hdec] at h; cases h
    | some inst =>
      rw [hdec] at h
      dsimp only at h ⊢
      have ⟨_, h1⟩ := ite_none_eq_some h
      have ⟨hbar, h2⟩ := ite_none_eq_some h1
      have ⟨_, h3⟩ := ite_none_eq_some h2
      simp only [hbar, Bool.false_eq_true, ↓reduceIte]
      rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
      dsimp only at h3 ⊢
      cases op
      all_goals dsimp only at h3 ⊢
      case skipIfScaleLt =>
        have ⟨hc, h4⟩ := ite_none_eq_some h3
        have hskip : skipWindowSafe imm13.toNat rest = true := by
          cases hs : skipWindowSafe imm13.toNat rest with
          | true => rfl
          | false => simp [hs] at hc
        simp only [hskip, Bool.true_and]
        exact ih _ _ _ h4
      all_goals
        simp only [Bool.true_and]
        first
        | exact ih _ _ _ h3
        | (have ⟨_, h4⟩ := ite_none_eq_some h3
           first
           | exact ih _ _ _ h4
           | (have ⟨_, h5⟩ := ite_none_eq_some h4
              first
              | exact ih _ _ _ h5
              | (have ⟨_, h6⟩ := ite_none_eq_some h5
                 first
                 | exact ih _ _ _ h6
                 | (have ⟨_, h7⟩ := ite_none_eq_some h6
                    exact ih _ _ _ h7))))

private theorem validateStreamState_implies_barrierUniform
    (pass : WgslPassTag) (rawCert : RawCert) (inDiv : Bool) (inDirty out : BitVec 8)
    (ws : List (BitVec 32))
    (h : validateFluxV2StreamState pass rawCert inDiv inDirty ws = some out) :
    streamBarrierUniform inDiv ws = true := by
  unfold validateFluxV2StreamState at h
  split at h
  · cases h
  · exact go_valid_implies_streamBarrierUniform pass rawCert inDiv ws 0#8 inDirty 0#8 out h

private theorem kleeneFix8_some_implies_step_some
    (step : BitVec 8 → Option (BitVec 8)) (fuel : Nat) (cur out : BitVec 8)
    (h : kleeneFix8 step fuel cur = some out) :
    ∃ d, step cur = some d := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold kleeneFix8 at h
    cases hs : step cur with
    | none => rw [hs] at h; cases h
    | some d => exact ⟨d, rfl⟩

theorem validateRegionState_implies_barrierUniform
    (pass : WgslPassTag) (rawCert : RawCert) (reg : FluxV2Region) (inDiv : Bool)
    (inDirty out : BitVec 8)
    (h : validateFluxV2RegionState pass rawCert inDiv inDirty reg = some out) :
    regionBarrierUniform inDiv reg = true := by
  induction reg generalizing inDiv inDirty out with
  | hyperblock ws =>
    exact validateStreamState_implies_barrierUniform pass rawCert inDiv inDirty out ws h
  | seq a b iha ihb =>
    unfold validateFluxV2RegionState at h
    unfold regionBarrierUniform
    cases ha : validateFluxV2RegionState pass rawCert inDiv inDirty a with
    | none => rw [ha] at h; cases h
    | some d1 =>
      rw [ha] at h
      simp [iha inDiv inDirty d1 ha, ihb inDiv d1 out h]
  | gamma u t e iht ihe =>
    unfold validateFluxV2RegionState at h
    unfold regionBarrierUniform
    dsimp only at h ⊢
    cases ht : validateFluxV2RegionState pass rawCert (inDiv || !u) inDirty t with
    | none => rw [ht] at h; cases h
    | some dt =>
      cases he : validateFluxV2RegionState pass rawCert (inDiv || !u) inDirty e with
      | none => rw [ht, he] at h; cases h
      | some de =>
        simp [iht (inDiv || !u) inDirty dt ht, ihe (inDiv || !u) inDirty de he]
  | theta trips b ihb =>
    unfold validateFluxV2RegionState at h
    unfold regionBarrierUniform
    by_cases h0 : trips == 0
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : trips == 1
      · simp only [h1, ↓reduceIte] at h
        exact ihb inDiv inDirty out h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        rcases kleeneFix8_some_implies_step_some _ 9 inDirty out h with ⟨d, hd⟩
        exact ihb inDiv inDirty d hd

private theorem uniformBarrier_replicate (lanes : Nat) (flag : Bool) :
    UniformBarrier (List.replicate lanes flag) := by
  cases flag with
  | true =>
    left; intro b hb; exact List.eq_of_mem_replicate hb
  | false =>
    right; intro b hb; exact List.eq_of_mem_replicate hb

theorem verifiedFluxV2IsaWitness : VerifiedFluxV2Isa runtimeFluxV2IsaImpl := {
  encodeMatches    := fun _ => rfl
  decodeMatches    := fun _ => rfl
  roundtrip        := decode_encode_fluxV2
  validateMatches  := fun _ _ _ => rfl
  regMatches       := fun _ _ _ _ => rfl
  fullCoverage     := by decide
  allOpsExecutable := by
    intro inst hv a b
    change (evalFluxV2WordRuntime inst a b).isSome = true
    unfold evalFluxV2WordRuntime
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases inst.op <;>
      first
      | rfl
      | (split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))))
  nopExact         := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some a
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  i32AddExact      := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some (a + b)
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  i32SubExact      := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some (a - b)
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  i32MulExact      := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some (a * b)
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  qmcExact         := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some (evalQmcSampleU32 a b 1#32).1
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  storeOutCanon    := by
    intro inst a b hop hv
    change evalFluxV2WordRuntime inst a b = some (canonicalizeZero32 a)
    unfold evalFluxV2WordRuntime; rw [hv]; simp [hop]
  wcetProgress     := fun _ _ => rfl
  wcetHalts        := fluxV2_wcet_halts
  uniformBarrier   := by
    intro pass cert maxWcet reg lanes hval
    change validateFluxV2Region pass cert maxWcet reg = true at hval
    unfold validateFluxV2Region at hval
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hval
    rcases hval with ⟨_, ⟨out, hout⟩⟩
    exact ⟨validateRegionState_implies_barrierUniform pass cert reg false 0#8 out hout,
           rfl, uniformBarrier_replicate lanes (regionHasBarrier reg)⟩
  obsStepDet       := by
    intro inst a b out hstep
    refine ⟨?_, rfl⟩
    intro _
    change (match evalFluxV2WordRuntime inst a b with | some o => [canonicalizeZero32 o] | none => []) = [canonicalizeZero32 out]
    change evalFluxV2WordRuntime inst a b = some out at hstep
    rw [hstep]
}

end Wrela.Proof.Epoch2.FluxV2Isa
