/-
Pure-Kernel `UI_COMMIT` DOM/ARIA Accessibility Soundness Proofs (`Wrela.Proof.UiA11y`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Directly imports `Wrela.Impl.JsEmit.EmitJs` and instantiates `VerifiedUiA11y` over
`uiProjectorOpTable`, `stylesCssSpec` (projected directly from `cssRuleDecls`/`cssMediaDecls`),
`uiJsHeaderLine`, and `stylesCssHeaderLine`, proving modal trap containment, exact focus
restoration on `impl`, idle close no-op, `Genesis.WcetHalts`, `Genesis.ExactBitDet`, and `GenesisObs`.
-/

import Wrela.Spec.UiA11y
import Wrela.Impl.JsEmit.EmitJs

namespace Wrela.Proof.UiA11y

open Wrela.Spec.Genesis
open Wrela.Spec.UiA11y
open Wrela.Impl.JsEmit.EmitJs

private theorem bfsMachine_halts_aux : ∀ (fuel : Nat) (ns : List UiNode) (v f : List Nat),
    WcetHalts bfsMachineStep (fuel + 1) { nodes := ns, visited := v, frontier := f, fuel := fuel } := by
  intro fuel
  induction fuel with
  | zero =>
    intro ns v f
    refine ⟨0, Nat.zero_le _, { nodes := ns, visited := v, frontier := f, fuel := 0 }, rfl, ?_⟩
    simp [bfsMachineStep]
  | succ k ih =>
    intro ns v f
    cases hf : f.isEmpty with
    | true =>
      refine ⟨0, Nat.zero_le _, { nodes := ns, visited := v, frontier := f, fuel := k + 1 }, rfl, ?_⟩
      simp [bfsMachineStep, hf]
    | false =>
      let res := bfsStepInteractive ns v f
      obtain ⟨steps, hle, sf, hiter, hhalt⟩ := ih ns res.1 res.2
      refine ⟨steps + 1, by omega, sf, ?_, hhalt⟩
      have hstep : bfsMachineStep { nodes := ns, visited := v, frontier := f, fuel := k + 1 } =
          some { nodes := ns, visited := res.1, frontier := res.2, fuel := k } := by
        simp [bfsMachineStep, hf, res]
      simpa [iterateStep, hstep] using hiter

/-- Real `UiProjectorImpl` bound directly to `Wrela.Impl.JsEmit.EmitJs`. -/
def emittedUiProjectorImpl : UiProjectorImpl := {
  opTable := uiProjectorOpTable
  cssStylesheet := stylesCssSpec
  uiJsHeader := uiJsHeaderLine
  stylesHeader := stylesCssHeaderLine
  decodeWire := decodeUiCommitWire
  openModal := openModalDialog
  stepFocus := stepModalFocus
  closeModal := closeModalDialog
  validate := validateUiTree
  observe := specObserveUi
}

theorem emittedModalTrapPreserved (ns : List UiNode) (m : ModalTrapState) (d target : Nat)
    (m' : ModalTrapState) (hopen : m.openDialogId = some d)
    (hstep : emittedUiProjectorImpl.stepFocus ns m target = some m') :
    m'.activeFocusId ∈ m.trappedIds := by
  unfold emittedUiProjectorImpl stepModalFocus at hstep
  dsimp only at hstep
  rw [hopen] at hstep
  cases hc : m.trappedIds.contains target
  · rw [hc] at hstep; simp at hstep
  · cases hi : isInteractiveId ns target
    · rw [hc, hi] at hstep; simp at hstep
    · rw [hc, hi] at hstep; simp at hstep; cases hstep
      exact List.mem_of_elem_eq_true hc

theorem emittedModalRestoreExact (m : ModalTrapState) (d : Nat) (hopen : m.openDialogId = some d) :
    (emittedUiProjectorImpl.closeModal m).activeFocusId = m.restoreFocusId ∧
    (emittedUiProjectorImpl.closeModal m).openDialogId = none := by
  simp [emittedUiProjectorImpl, closeModalDialog, hopen]

theorem emittedModalCloseIdleNoop (m : ModalTrapState) (hclosed : m.openDialogId = none) :
    emittedUiProjectorImpl.closeModal m = m := by
  simp [emittedUiProjectorImpl, closeModalDialog, hclosed]

theorem verifiedUiA11yWitness : VerifiedUiA11y emittedUiProjectorImpl := {
  allOpsExact := rfl
  cssValid := by decide
  uiHeaderGenerated := ⟨" (JsEmit 10-op UI_COMMIT DOM/ARIA projector)\n", rfl⟩
  cssHeaderGenerated := ⟨" (JsEmit WCAG AAA CSS; zero backdrop-filter) */\n", rfl⟩
  decodeMatchesSpec := fun _ => rfl
  openModalMatches := fun _ _ _ _ => rfl
  stepFocusMatches := fun _ _ _ => rfl
  closeModalMatches := fun _ => rfl
  modalTrapPreserved := emittedModalTrapPreserved
  modalRestoreExact := emittedModalRestoreExact
  modalCloseIdleNoop := emittedModalCloseIdleNoop
  validateMatchesSpec := fun _ _ _ _ => rfl
  bfsHalts := fun ns root => bfsMachine_halts_aux (ns.length + 1) ns [root] [root]
  obsExact := fun _ => rfl
  obsDet := fun _ => rfl
}

end Wrela.Proof.UiA11y
