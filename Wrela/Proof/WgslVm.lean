/-
Core WebGPU 1.0 `WgslIR` Uniform Barrier, Early-Return Propagation, VRAM Disjointness,
and `FtzRel` Refinement Proofs (`Wrela.Proof.WgslVm`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Instantiates `VerifiedWgslVm` over all `8` fixed `DECK` WGSL modules from `EmitWgsl`.
-/

import Wrela.Spec.WgslVm
import Wrela.Impl.Wgsl.EmitWgsl

namespace Wrela.Proof.WgslVm

open Wrela.Spec.Genesis
open Wrela.Spec.FluxIsa
open Wrela.Spec.WgslVm
open Wrela.Impl.Wgsl.EmitWgsl

private theorem replicate_true_uniform (n : Nat) : UniformBarrier (List.replicate n true) := by
  left
  intro b hb
  exact (List.mem_replicate.mp hb).2

/-- Mutual structural theorem: `checkUniformBarriersStmt` / `checkUniformBarriersList` (including
    divergent early-`returnStmt` propagation) implies `Genesis.UniformBarrier` for EVERY barrier. -/
theorem checkUniformBarriersList_sound (nLanes : Nat) (ss : List WgslIR) :
    ∀ (inDiv : Bool),
      checkUniformBarriersList inDiv ss = true →
      ∀ lanes, lanes ∈ simBarrierLanesList nLanes inDiv ss → UniformBarrier lanes := by
  induction ss using List.rec with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ihTl =>
    intro inDiv hchk lanes hmem
    unfold checkUniformBarriersList at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold simBarrierLanesList at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with hHd | hTl
    · -- Statement proof via mutual induction on `WgslIR`
      have hStmt : ∀ (s : WgslIR) (d : Bool),
          checkUniformBarriersStmt d s = true →
          ∀ ls, ls ∈ simBarrierLanes nLanes d s → UniformBarrier ls := by
        intro s
        induction s using WgslIR.rec
          (motive_2 := fun xs => ∀ d, checkUniformBarriersList d xs = true →
            ∀ ls, ls ∈ simBarrierLanesList nLanes d xs → UniformBarrier ls) with
        | noop => intro _ _ _ h; cases h
        | assignVar _ _ => intro _ _ _ h; cases h
        | storageWrite _ _ _ => intro _ _ _ h; cases h
        | returnStmt _ => intro _ _ _ h; cases h
        | workgroupLoad _ _ =>
          intro d hc ls hm; unfold checkUniformBarriersStmt at hc; cases d
          · simp only [simBarrierLanes, List.mem_singleton] at hm; subst hm; exact replicate_true_uniform nLanes
          · cases hc
        | workgroupBarrier =>
          intro d hc ls hm; unfold checkUniformBarriersStmt at hc; cases d
          · simp only [simBarrierLanes, List.mem_singleton] at hm; subst hm; exact replicate_true_uniform nLanes
          · cases hc
        | uniformIf _ _ _ iT iE =>
          intro d hc ls hm; unfold checkUniformBarriersStmt at hc; simp only [Bool.and_eq_true] at hc
          simp only [simBarrierLanes, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact iT d hc.1 ls h1
          · exact iE d hc.2 ls h2
        | divergentIf _ _ _ iT iE =>
          intro _ hc ls hm; unfold checkUniformBarriersStmt at hc; simp only [Bool.and_eq_true] at hc
          simp only [simBarrierLanes, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact iT true hc.1 ls h1
          · exact iE true hc.2 ls h2
        | uniformLoop _ _ iB => intro d hc ls hm; exact iB d hc ls hm
        | divergentLoop _ _ iB => intro _ hc ls hm; exact iB true hc ls hm
        | nil => rename_i d hc ls hm; cases hm
        | cons _ _ iH iT =>
          rename_i d hc ls hm
          unfold checkUniformBarriersList at hc
          simp only [Bool.and_eq_true] at hc
          unfold simBarrierLanesList at hm
          simp only [List.mem_append] at hm
          rcases hm with h1 | h2
          · exact iH d hc.1 ls h1
          · exact iT _ hc.2 ls h2
      exact hStmt hd inDiv hchk.1 lanes hHd
    · exact ihTl _ hchk.2 lanes hTl

/-- Pure-Kernel `FtzRel` theorem: `wgslFluxSafeF32` preserves `FtzRel` on all finite IEEE-754 `f32` values. -/
theorem wgslFluxSafeF32_ftzRel (x : BitVec 32) (hf : isF32Finite x = true) :
    FtzRel (wgslFluxSafeF32 x) x := by
  unfold isF32Finite at hf
  have hnotNan : (((x >>> 23) &&& 0xFF#32) == 0xFF#32) = false := by
    simp only [bne_iff_ne, ne_eq] at hf
    exact beq_false_of_ne hf
  unfold wgslFluxSafeF32
  simp only [hnotNan, Bool.false_eq_true, ↓reduceIte]
  by_cases hneg0 : x = 0x80000000#32
  · subst hneg0
    refine ⟨by decide, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · have hne : (x == 0x80000000#32) = false := beq_false_of_ne hneg0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hf, hf, Or.inl rfl⟩

def refWgslShellImpl : WgslShellImpl := {
  modules := allDeckModuleSpecs
  emitSource := emitWgslSource
  fluxSanitize := wgslFluxSafeF32
  observe := fun m => {
    memImage := [], outputWords := [], simHash := 0#128, stepsUsed := m.body.length,
    gpuBarrierUniform := checkUniformBarriers m.body,
    vramDisjoint := m.readSlabs.all (fun r => !m.writeSlabs.contains r),
    enclosureValid := true
  }
}

private theorem deck_modules_all_valid : ∀ m, m ∈ allDeckModuleSpecs → m.valid = true := by
  intro m hm
  simp only [allDeckModuleSpecs, allWgslModules, List.map_cons, List.map_nil,
             List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem verifiedWgslVmWitness : VerifiedWgslVm refWgslShellImpl := {
  exactEightModules := rfl
  allModulesValid := deck_modules_all_valid
  allBarriersUniform := by
    intro m hm lanes hlanes
    have hv := deck_modules_all_valid m hm
    unfold WgslModuleSpec.valid checkUniformBarriers at hv
    simp only [Bool.and_eq_true] at hv
    exact checkUniformBarriersList_sound 64 m.body false hv.2 lanes hlanes
  allSlabsDisjoint := by
    intro m hm
    have hv := deck_modules_all_valid m hm
    unfold WgslModuleSpec.valid at hv
    simp only [Bool.and_eq_true] at hv
    refine ⟨?_, hv.1.2⟩
    intro r hr w hw heq
    subst heq
    have hdisj := hv.1.1.2
    rw [List.all_eq_true] at hdisj
    have hr' := hdisj r hr
    have hmem : m.writeSlabs.contains r = true := List.elem_eq_true_of_mem hw
    rw [hmem] at hr'
    cases hr'
  fluxFtzRefines := wgslFluxSafeF32_ftzRel
  generatedHeader := fun m _ => ⟨emitWgslBody m, rfl⟩
  obsConsistent := fun _ _ => ⟨rfl, rfl⟩
}

end Wrela.Proof.WgslVm
