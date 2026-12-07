/-
Pure-Kernel §16 Game Invariants Proofs (`Wrela.Proof.GameInvariants`).

Pure-Kernel Tier (zero Mathlib, zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`,
registered in `wrela-audit`'s `pureKernelProofModules`).
Directly proves `VerifiedGameInvariants runtimeGameInvariantsImpl`.
-/

import Wrela.Spec.GameInvariants
import Wrela.Impl.Frontend.GameVerify

namespace Wrela.Proof.GameInvariants

open Wrela.Spec.Genesis
open Wrela.Spec.GameInvariants
open Wrela.Impl.Frontend.GameVerify

private theorem replayStepFn_halts (cfg : ParryDuelConfig)
    (inputs : List DuelInput) (h : UInt64) (ph : DuelPhase) :
    WcetHalts (replayStepFn cfg) inputs.length (h, ph, inputs) := by
  exact ⟨inputs.length, Nat.le_refl _,
    ((runReplayFrom cfg h ph inputs).1, (runReplayFrom cfg h ph inputs).2, []),
    iterateStep_replayStepFn_eq_runReplayFrom cfg inputs h ph, rfl⟩

private theorem counterDisjoint_sound (g : SpellCounterGraph)
    (h : everyStrikeCounterable g = true) :
    ∀ s ∈ g.strikeIds, s ∉ g.counterIds := by
  unfold everyStrikeCounterable at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro s hs hmem
  have hnot := h.1.2 s hs
  have hcont : g.counterIds.contains s = true := List.contains_iff_mem.mpr hmem
  rw [hcont] at hnot
  cases hnot

theorem verifiedGameInvariantsWitness : VerifiedGameInvariants runtimeGameInvariantsImpl := {
  parryExact := fun _ => rfl
  parryLivenessSound := fun cfg h => parry_liveness_parametric cfg h
  replayExact := fun _ _ _ => rfl
  replayWcet := fun cfg seed inputs =>
    ⟨replayStepFn_halts cfg inputs seed .idle,
     iterateStep_replayStepFn_eq_runReplayFrom cfg inputs seed .idle⟩
  ccgExact := fun _ _ _ => rfl
  cipherExact := fun _ => rfl
  cipherSound := cipherBijective_implies_roundtrip
  counterExact := fun _ => rfl
  counterPathSound := counterDisjoint_sound
  uiReachExact := fun _ => rfl
  obsExact := fun _ _ _ _ _ _ _ _ _ => rfl
  obsDet := fun _ _ _ _ _ _ _ _ _ => rfl
}

end Wrela.Proof.GameInvariants
