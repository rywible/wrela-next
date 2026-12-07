/-
Pure-Kernel Concrete Bounds Soundness Proofs (`Wrela.Proof.FluxBoundsConst`).

Pure-Kernel Tier (zero Mathlib, zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Directly imports `Wrela.Impl.Ir.FluxBounds` and instantiates non-tautological
`VerifiedFluxBoundsConst` over `runtimeFluxBoundsImpl`. Full `ℝ → f32` and `ℝ → f16`
real-analysis soundness proofs live in `proofs/ProofMath/FluxBoundsSound.lean`.
-/

import Wrela.Spec.FluxBoundsConst
import Wrela.Impl.Ir.FluxBounds

namespace Wrela.Proof.FluxBoundsConst

open Wrela.Spec.Genesis
open Wrela.Spec.FluxBoundsConst
open Wrela.Impl.Ir.FluxBounds

theorem allWgslFloatOps_complete (op : WgslFloatOp) : op ∈ allWgslFloatOps := by
  cases op <;> simp [allWgslFloatOps]

theorem runtimePolicy_sound (op : WgslFloatOp) (absArgHi : Nat) :
    roundingPolicySound op absArgHi (runtimeFluxBoundsImpl.ulpMarginOf op absArgHi)
      (runtimeFluxBoundsImpl.absErrNegExpOf op) runtimeFluxBoundsImpl.ftzBits
      runtimeFluxBoundsImpl.trigMaxMilli = true := by
  unfold roundingPolicySound runtimeFluxBoundsImpl
  cases op <;> simp [wgslOpUlpCeil, defaultAbsErrNegExp, wgslOpAbsErrNegExp?, isPositiveNormalF32, minNormalF32Bits, maxNormalF32Bits, piLowerMilli] <;> omega

theorem widenOutward_preserves_enclosure (iv : ScaledInterval) (x xHw : Int) (m : Nat)
    (h : EnclosureSound iv.lo iv.hi x)
    (hlo : x - Int.ofNat m ≤ xHw) (hhi : xHw ≤ x + Int.ofNat m) :
    EnclosureSound (runtimeFluxBoundsImpl.widenOutward iv m).lo
      (runtimeFluxBoundsImpl.widenOutward iv m).hi xHw := by
  unfold EnclosureSound at h ⊢
  unfold runtimeFluxBoundsImpl ScaledInterval.widenOutward
  dsimp only
  omega

theorem verifiedFluxBoundsConstWitness : VerifiedFluxBoundsConst runtimeFluxBoundsImpl := {
  allOpsExact := rfl
  allOpsComplete := allWgslFloatOps_complete
  policySound := runtimePolicy_sound
  r16FtzSound := by decide
  r16InRangeMatches := fun _ => rfl
  r16QuantMatches := fun _ => rfl
  sagittaExact := fun _ _ => rfl
  brickMarginExact := fun _ _ _ => rfl
  missAheadMatches := fun _ => rfl
  tangentStepMatches := fun _ _ => rfl
  ccd4Matches := fun _ => rfl
  widenPreservesEnc := widenOutward_preserves_enclosure
  obsExact := fun _ _ => rfl
  obsDet := fun _ _ => rfl
}

end Wrela.Proof.FluxBoundsConst
