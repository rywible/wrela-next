/-
Epoch 2 Unified Pre-Load / Pre-Dispatch Safety Certifier Proofs
(`Wrela.Proof.Epoch2.Certifier`).

Pure-Kernel Tier (`0` sorry, `0` custom axioms).
Instantiates `VerifiedCertifierV2` directly over production `EmitFluxVm.runtimeCertifierV2Impl`,
anchored to `Wrela.Proof.Epoch2.CryptoWreel.verifiedCryptoWreelV2Witness` and proving every
end-to-end safety consequence (`parseWreelV2`, `verifySignedWreelV2`, `capMask`, `aotWasmSandboxValid`,
`fluxV2Bytes`/`dataBytes` CFG commitment, `regionBarrierUniform`, `validateBrickSubTapes`,
`validateMdtBytes`, `macroMdtSlotsInBounds`, `ringStreamValid`, `ringPhaseOrdered`,
`uploadRangesDisjoint`, `uploadedSlabsIsolated`, `ringHasWiredUploadAndDispatch`, and
zero Tier B GPU helpers + `NoVramAlias` across all WGSL modules).
-/

import Wrela.Spec.Epoch2.Certifier
import Wrela.Impl.Wgsl.EmitFluxVm
import Wrela.Proof.Epoch2.CryptoWreel
import Wrela.Proof.Epoch2.FluxV2Isa

namespace Wrela.Proof.Epoch2.Certifier

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Impl.Wgsl.EmitFluxVm

private theorem noVramAlias_of_slabsDisjoint (reads writes : List Nat)
    (h : slabsDisjoint reads writes = true) : NoVramAlias reads writes := by
  unfold slabsDisjoint at h
  simp only [Bool.and_eq_true] at h
  intro r hr w hw
  have h1 := List.all_eq_true.mp h.2 r hr
  have h2 := List.all_eq_true.mp h1 w hw
  exact ne_of_beq_false (by simpa [bne] using h2)

theorem verifiedCertifierV2Witness : VerifiedCertifierV2 runtimeCertifierV2Impl := {
  cryptoVerified  := Wrela.Proof.Epoch2.CryptoWreel.verifiedCryptoWreelV2Witness
  certifyMatches  := fun _ => rfl
  structMatches   := fun _ => rfl
  certImpliesSafe := by
    intro inp hcert
    unfold runtimeCertifierV2Impl certifyEpoch2 at hcert
    dsimp only at hcert
    cases hp : parseWreelV2 inp.wreelBytes with
    | none => rw [hp] at hcert; cases hcert
    | some bundle =>
      rw [hp] at hcert
      simp only [Bool.and_eq_true] at hcert
      rcases hcert with ⟨hsig, hstruct⟩
      unfold certifyStructureOnly at hstruct
      rw [hp] at hstruct
      dsimp only at hstruct
      simp only [Bool.and_eq_true, beq_iff_eq] at hstruct
      rcases hstruct with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcap⟩, haot⟩, hflux⟩, hdata⟩, hreg⟩, _⟩,
          hbricks⟩, hmdt⟩, hmdtb⟩, _⟩, hmods⟩, _⟩, hring⟩, hord⟩, hdisj⟩, hiso⟩, hwired⟩, _⟩
      have hbar : regionBarrierUniform false inp.fluxRegion = true := by
        unfold validateFluxV2Region at hreg
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hreg
        rcases hreg.2 with ⟨out, hout⟩
        exact Wrela.Proof.Epoch2.FluxV2Isa.validateRegionState_implies_barrierUniform
          inp.pass inp.rawCert inp.fluxRegion false 0#8 out hout
      refine ⟨bundle, rfl, hsig, hcap, haot, hflux, hdata, hbar, hbricks, hmdt, hmdtb,
              hring, hord, hdisj, hiso, hwired, ?_⟩
      intro m hm
      have hmv : m.valid = true := List.all_eq_true.mp hmods m hm
      unfold WgslModuleAst.valid at hmv
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmv
      have hdesc : m.desc.valid = true := hmv.1.1.1.1
      have htierB : m.hasTierBFpHelper = false := hmv.1.1.1.2
      unfold WgslPassDesc.valid at hdesc
      simp only [Bool.and_eq_true] at hdesc
      exact ⟨htierB, noVramAlias_of_slabsDisjoint m.desc.readSlabs m.desc.writeSlabs hdesc.1.1.2⟩
  obsMatches      := fun _ => rfl
}

end Wrela.Proof.Epoch2.Certifier
