/-
Epoch 2 GPU Command Ring & `64 KiB` `indirect_buf` Containment Proofs
(`Wrela.Proof.Epoch2.GpuRing`).

Pure-Kernel Tier (`0` sorry, `0` custom axioms).
Instantiates `VerifiedGpuRingV2` directly over production `EmitFluxVm.runtimeGpuRingV2Impl`,
proving `32 B` wire codec round-trip, `Genesis.SandboxContained` for BOTH `64 KiB` `indirect_buf`
AND all `128 MiB` slab copy/upload ops, `Genesis.NoVramAlias`, and `GenesisObs`.
-/

import Wrela.Spec.Epoch2.GpuRing
import Wrela.Impl.Wgsl.EmitFluxVm

namespace Wrela.Proof.Epoch2.GpuRing

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Impl.Wgsl.EmitFluxVm

private theorem ringOp_roundtrip (op : RingOp) : RingOp.ofCode op.code = some op := by
  cases op <;> rfl

private theorem passWire_roundtrip (p : WgslPassTag) : passOfWireCode (passWireCode p) = some p := by
  cases p <;> rfl

private theorem ringCmd_roundtrip (c : RingCmd) :
    decodeRingCmd (encodeRingCmd c) = some c := by
  unfold decodeRingCmd encodeRingCmd decodeRingCmd8
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte,
             List.getD_cons_zero, List.getD_cons_succ, ringOp_roundtrip, passWire_roundtrip]

private theorem indirect_contained (c : RingCmd) (hop : c.op = .dispatchIndirect)
    (hv : c.valid = true) :
    SandboxContained maxIndirectBufBytes c.offset.toNat indirectDispatchArgBytes := by
  unfold RingCmd.valid at hv
  rw [hop] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨by decide, hv.2⟩

private theorem slab_copy_contained (c : RingCmd)
    (hop : c.op = .copySlabToTex3d ∨ c.op = .copySlabToTex2dArray ∨
           c.op = .uploadFluxV2Tape ∨ c.op = .uploadMdtTable ∨ c.op = .uploadBrickHeaders)
    (hv : c.valid = true) :
    SandboxContained maxStorageBufferBytes c.offset.toNat c.slabAccessBytes := by
  unfold RingCmd.valid at hv
  unfold RingCmd.slabAccessBytes
  rcases hop with h | h | h | h | h
  all_goals
    rw [h] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  · exact ⟨by unfold RingCmd.slabAccessBytes at hv; rw [h] at hv; exact hv.2.1,
           by unfold RingCmd.slabAccessBytes at hv; rw [h] at hv; exact hv.2.2⟩
  · exact ⟨by unfold RingCmd.slabAccessBytes at hv; rw [h] at hv; exact hv.2.1,
           by unfold RingCmd.slabAccessBytes at hv; rw [h] at hv; exact hv.2.2⟩
  · exact ⟨hv.1.2.1, hv.2⟩
  · exact ⟨hv.1.2.1, hv.2⟩
  · exact ⟨hv.2.1, hv.2.2⟩

private theorem ringCmd_noVramAlias (c : RingCmd) (hv : c.valid = true) :
    NoVramAlias [c.srcSlab.toNat] [c.dstSlab.toNat] := by
  have hne : c.srcSlab ≠ c.dstSlab := by
    unfold RingCmd.valid at hv
    cases hc : c.op <;> rw [hc] at hv <;> simp only [Bool.and_eq_true, bne_iff_ne] at hv
    · exact hv.1.1.1.2
    · exact hv.1.1.2
    · exact hv.1.1.1.1.1.1.2
    · exact hv.1.1.1.1.1.1.2
    · exact hv.1.1.1.1.2
    · exact hv.1.1.1.1.2
    · exact hv.1.1.1.2
    · exact hv.2
  intro r hr w hw
  simp only [List.mem_singleton] at hr hw
  subst hr; subst hw
  intro heq
  exact hne (BitVec.eq_of_toNat_eq heq)

theorem verifiedGpuRingV2Witness : VerifiedGpuRingV2 runtimeGpuRingV2Impl := {
  encodeMatches     := fun _ => rfl
  decodeMatches     := fun _ => rfl
  roundTrip         := ringCmd_roundtrip
  validateMatches   := fun _ => rfl
  indirectContained := indirect_contained
  slabCopyContained := slab_copy_contained
  noVramAlias       := ringCmd_noVramAlias
  obsMatches        := fun _ => rfl
}

end Wrela.Proof.Epoch2.GpuRing
