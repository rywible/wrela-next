/-
Pure-Kernel Fixed GPU Command Ring Soundness Proofs (`Wrela.Proof.GpuRing`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Directly imports `Wrela.Impl.JsEmit.EmitJs` and instantiates `VerifiedGpuRing` over
the real emitted `hostBootCfg`, `hostCoveredRingOps`, `hostJsHeaderLine`, and
`audioJsHeaderLine`, proving `Genesis.NoVramAlias`, `Genesis.SandboxContained`,
`Genesis.WcetHalts`, `Genesis.ExactBitDet`, and `GenesisObs`.
-/

import Wrela.Spec.GpuRing
import Wrela.Impl.JsEmit.EmitJs

namespace Wrela.Proof.GpuRing

open Wrela.Spec.Genesis
open Wrela.Spec.GpuRing
open Wrela.Impl.JsEmit.EmitJs

theorem allRingOps_complete (op : RingOp) : op ∈ allRingOps := by
  cases op <;> simp [allRingOps]

private theorem stepRingCmd_guards (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') :
    slabsSafe cmd = true ∧
    (cmd.uboOffset % minUniformOffsetAlign == 0) = true ∧
    cmd.uboOffset + dispatchUboBytes ≤ s.uboCapacity ∧
    (s.beltOffset <= s.beltCapacity && s.beltOffset % copyBufferAlign == 0) = true ∧
    (!cmd.usesDirectWriteBuffer) = true := by
  unfold stepRingCmd at h
  dsimp only at h
  cases hs : slabsSafe cmd
  · rw [hs] at h; simp at h
  cases ha : (cmd.uboOffset % minUniformOffsetAlign == 0)
  · rw [hs, ha] at h; simp at h
  cases hb : decide (cmd.uboOffset + dispatchUboBytes ≤ s.uboCapacity)
  · rw [hs, ha, hb] at h; simp at h
  cases hbv : (decide (s.beltOffset ≤ s.beltCapacity) && s.beltOffset % copyBufferAlign == 0)
  · rw [hs, ha, hb, hbv] at h; simp at h
  cases hw : (!cmd.usesDirectWriteBuffer)
  · rw [hs, ha, hb, hbv, hw] at h; simp at h
  exact ⟨rfl, rfl, of_decide_eq_true hb, rfl, rfl⟩

theorem stepRingCmd_implies_noVramAlias (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') :
    NoVramAlias cmd.readSlabs cmd.writeSlabs := by
  have hsafe := (stepRingCmd_guards s cmd s' h).1
  unfold slabsSafe at hsafe
  have hdisj : cmd.readSlabs.all (fun r => !cmd.writeSlabs.contains r) = true := by
    cases h1 : cmd.readSlabs.all (fun r => !cmd.writeSlabs.contains r)
    · rw [h1] at hsafe; simp at hsafe
    · rfl
  intro r hr w hw heq
  subst heq
  rw [List.all_eq_true] at hdisj
  have hr' := hdisj r hr
  have hmem : cmd.writeSlabs.contains r = true := List.elem_eq_true_of_mem hw
  rw [hmem] at hr'
  cases hr'

theorem stepRingCmd_implies_uboSandbox (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') :
    SandboxContained s.uboCapacity cmd.uboOffset dispatchUboBytes := by
  have hb := (stepRingCmd_guards s cmd s' h).2.2.1
  exact ⟨by decide, hb⟩

theorem stepRingCmd_implies_beltSandbox (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') (hgt : s.beltOffset < s'.beltOffset) :
    SandboxContained s.beltCapacity s.beltOffset (s'.beltOffset - s.beltOffset) := by
  unfold SandboxContained
  unfold stepRingCmd at h
  dsimp only at h
  cases hs : slabsSafe cmd
  · rw [hs] at h; simp at h
  cases ha : (cmd.uboOffset % minUniformOffsetAlign == 0)
  · rw [hs, ha] at h; simp at h
  cases hb : decide (cmd.uboOffset + dispatchUboBytes ≤ s.uboCapacity)
  · rw [hs, ha, hb] at h; simp at h
  cases hbv : (decide (s.beltOffset ≤ s.beltCapacity) && s.beltOffset % copyBufferAlign == 0)
  · rw [hs, ha, hb, hbv] at h; simp at h
  cases hw : (!cmd.usesDirectWriteBuffer)
  · rw [hs, ha, hb, hbv, hw] at h; simp at h
  rw [hs, ha, hb, hbv, hw] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  cases hop : cmd.op <;> rw [hop] at h <;> dsimp only at h
  · cases h; omega
  · cases hf : decide (s.beltOffset + alignUpload256 cmd.uploadBytes ≤ s.beltCapacity)
    · rw [hf] at h; simp at h
    · cases hca : (decide (cmd.uploadBytes > 0) && cmd.uploadBytes % copyBufferAlign == 0)
      · rw [hf, hca] at h; simp at h
      · rw [hf, hca] at h; simp at h; cases h
        have hfit := of_decide_eq_true hf
        dsimp only at hgt ⊢; omega
  · cases hf : decide (s.beltOffset + alignUpload256 cmd.uploadBytes ≤ s.beltCapacity)
    · rw [hf] at h; simp at h
    · cases hca : (decide (cmd.uploadBytes > 0) && cmd.uploadBytes % copyBufferAlign == 0)
      · rw [hf, hca] at h; simp at h
      · rw [hf, hca] at h; simp at h; cases h
        have hfit := of_decide_eq_true hf
        dsimp only at hgt ⊢; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases h; dsimp only at hgt; omega
  · cases hf : decide (s.beltOffset + alignUpload256 cmd.uploadBytes ≤ s.beltCapacity)
    · rw [hf] at h; simp at h
    · cases hca : (decide (cmd.bytesPerRow > 0) && cmd.bytesPerRow % copyBytesPerRowAlign == 0)
      · rw [hf, hca] at h; simp at h
      · cases hcb : (decide (cmd.uploadBytes > 0) && cmd.uploadBytes % copyBufferAlign == 0 && decide (cmd.uploadBytes ≥ cmd.bytesPerRow))
        · rw [hf, hca, hcb] at h; simp at h
        · rw [hf, hca, hcb] at h; simp at h; cases h
          have hfit := of_decide_eq_true hf
          dsimp only at hgt ⊢; omega
  · cases hst : s.slotState? cmd.stagingSlot with
    | none => rw [hst] at h; cases h
    | some ms =>
      rw [hst] at h
      cases ms <;> try (cases h)
      cases hset : s.setSlotState? cmd.stagingSlot MapReadState.pendingSubmit with
      | none => rw [hset] at h; cases h
      | some s1 =>
        rw [hset] at h
        cases h
        cases hsl : cmd.stagingSlot with
        | zero => rw [hsl] at hset; simp [GpuRingState.setSlotState?] at hset; cases hset; dsimp only at hgt; omega
        | succ m =>
          cases m with
          | zero => rw [hsl] at hset; simp [GpuRingState.setSlotState?] at hset; cases hset; dsimp only at hgt; omega
          | succ _ => rw [hsl] at hset; simp [GpuRingState.setSlotState?] at hset
  · cases henc : s.encoderOpen
    · rw [henc] at h; simp at h
    · rw [henc] at h; simp at h; cases h; dsimp only at hgt; omega
  · split at h
    · cases h
    · cases h; dsimp only at hgt; omega
  · split at h
    · cases h
    · cases h; dsimp only at hgt; omega

theorem stepRingCmd_implies_slabSandbox (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') (hop : cmd.op = .copySlabToTex3d) :
    SandboxContained s.slabCapacity cmd.srcOffset cmd.uploadBytes := by
  unfold SandboxContained
  unfold stepRingCmd at h
  dsimp only at h
  rw [hop] at h
  cases hs : slabsSafe cmd
  · rw [hs] at h; simp at h
  cases ha : (cmd.uboOffset % minUniformOffsetAlign == 0)
  · rw [hs, ha] at h; simp at h
  cases hb : decide (cmd.uboOffset + dispatchUboBytes ≤ s.uboCapacity)
  · rw [hs, ha, hb] at h; simp at h
  cases hbv : (decide (s.beltOffset ≤ s.beltCapacity) && s.beltOffset % copyBufferAlign == 0)
  · rw [hs, ha, hb, hbv] at h; simp at h
  cases hw : (!cmd.usesDirectWriteBuffer)
  · rw [hs, ha, hb, hbv, hw] at h; simp at h
  rw [hs, ha, hb, hbv, hw] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  cases hpos : decide (cmd.uploadBytes > 0)
  · rw [hpos] at h; simp at h
  cases hfit : decide (cmd.srcOffset + cmd.uploadBytes ≤ s.slabCapacity)
  · rw [hpos, hfit] at h; simp at h
  · exact ⟨of_decide_eq_true hpos, of_decide_eq_true hfit⟩

theorem stepRingCmd_implies_indSandbox (s : GpuRingState) (cmd : RingCmd) (s' : GpuRingState)
    (h : stepRingCmd s cmd = some s') (hop : cmd.op = .dispatchIndirect) :
    SandboxContained s.slabCapacity cmd.srcOffset indirectDispatchBytes := by
  unfold SandboxContained
  unfold stepRingCmd at h
  dsimp only at h
  rw [hop] at h
  cases hs : slabsSafe cmd
  · rw [hs] at h; simp at h
  cases ha : (cmd.uboOffset % minUniformOffsetAlign == 0)
  · rw [hs, ha] at h; simp at h
  cases hb : decide (cmd.uboOffset + dispatchUboBytes ≤ s.uboCapacity)
  · rw [hs, ha, hb] at h; simp at h
  cases hbv : (decide (s.beltOffset ≤ s.beltCapacity) && s.beltOffset % copyBufferAlign == 0)
  · rw [hs, ha, hb, hbv] at h; simp at h
  cases hw : (!cmd.usesDirectWriteBuffer)
  · rw [hs, ha, hb, hbv, hw] at h; simp at h
  rw [hs, ha, hb, hbv, hw] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  cases hfit : decide (cmd.srcOffset + indirectDispatchBytes ≤ s.slabCapacity)
  · rw [hfit] at h; simp at h
  · exact ⟨by decide, of_decide_eq_true hfit⟩

theorem ringExec_halts : ∀ (cmds : List RingCmd) (s : GpuRingState),
    WcetHalts ringExecStep (cmds.length + 1) { ring := s, rem := cmds, ok := true } := by
  intro cmds
  induction cmds with
  | nil =>
    intro s
    refine ⟨0, Nat.zero_le _, { ring := s, rem := [], ok := true }, rfl, rfl⟩
  | cons c cs ih =>
    intro s
    cases hstep : stepRingCmd s c with
    | none =>
      refine ⟨1, by simp, { ring := s, rem := [], ok := false }, ?_, rfl⟩
      simp [iterateStep, ringExecStep, hstep]
    | some s' =>
      obtain ⟨k, hk, sf, hiter, hhalt⟩ := ih s'
      refine ⟨k + 1, by simp; omega, sf, ?_, hhalt⟩
      simpa [iterateStep, ringExecStep, hstep] using hiter

/-- Real `GpuRingImpl` bound directly to `Wrela.Impl.JsEmit.EmitJs`. -/
def emittedGpuRingImpl : GpuRingImpl := {
  bootCfg := hostBootCfg
  hostJsHeader := hostJsHeaderLine
  audioJsHeader := audioJsHeaderLine
  step := stepRingCmd
  stepWire := stepWireRingCmd
  stepMap := stepMapRead
  decodeWire := decodeWireRingCmd
  coveredOps := hostCoveredRingOps
  observe := fun _ cmds => specObserveRing cmds
}

theorem verifiedGpuRingWitness : VerifiedGpuRing emittedGpuRingImpl := {
  bootValid := by set_option maxRecDepth 32768 in decide
  hostHeaderGenerated := ⟨" (JsEmit Core WebGPU 1.0 + Core WASM 2.0 host)\n", rfl⟩
  audioHeaderGenerated := ⟨" (JsEmit MODAL16 AudioWorklet COI SAB + non-COI MessagePort PCM ring)\n", rfl⟩
  allOpsExact := rfl
  allOpsComplete := allRingOps_complete
  stepMatchesSpec := fun _ _ => rfl
  wireMatchesSpec := fun _ _ => rfl
  mapMatchesSpec := fun _ _ => rfl
  decodeMatchesSpec := fun _ => rfl
  acceptedNoVramAlias := stepRingCmd_implies_noVramAlias
  acceptedUboSandbox := stepRingCmd_implies_uboSandbox
  acceptedBeltSandbox := stepRingCmd_implies_beltSandbox
  acceptedSlabSandbox := stepRingCmd_implies_slabSandbox
  acceptedIndSandbox := stepRingCmd_implies_indSandbox
  execHalts := fun s cmds => ringExec_halts cmds s
  obsExact := fun _ _ => rfl
  obsDet := fun _ _ => rfl
}

end Wrela.Proof.GpuRing
