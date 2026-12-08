/-
Epoch 2 Pure-Kernel Proof for `Wrela.Spec.Epoch2.FrontendSema`
(`Wrela.Proof.Epoch2.FrontendSema`).

Proves `VerifiedFrontendSemaV2 runtimeFrontendSemaV2Impl` directly against the production
implementation in `Wrela.Impl.Frontend.LowerV2` (`0` sorry, `0` custom axioms).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FrontendSema
import Wrela.Impl.Frontend.LowerV2

namespace Wrela.Proof.Epoch2.FrontendSema

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Impl.Frontend.LowerV2

private theorem regionAccessValid_contained (reg : MemRegionTag) (off w : Nat)
    (h : regionAccessValid reg off w = true) :
    SandboxContained (regionCapacity reg) off w := by
  unfold regionAccessValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold SandboxContained
  omega

private theorem iterateStep_dec :
    ∀ k : Nat, iterateStep (fun n => match n with | 0 => none | m + 1 => some m) k k = some 0
  | 0 => rfl
  | n + 1 => by
    change iterateStep (fun n => match n with | 0 => none | m + 1 => some m) n n = some 0
    exact iterateStep_dec n

private theorem fuel_wcet_halts (fn : WrelaFnDecl) (k : Nat) (hk : k ≤ maxFnWcet) :
    WcetHalts (runtimeFrontendSemaV2Impl.stepFuel fn) maxFnWcet k := by
  refine ⟨k, hk, 0, ?_, rfl⟩
  exact iterateStep_dec k

/-- Bridge: `checkModuleV2 m = true` implies every entry in `moduleWcetTableAux m.name m.imports [] m.fns`
    has `p.2 ≤ maxFnWcet`. -/
private theorem checkModuleV2_wcet_table_bounded (m : WrelaModuleAst)
    (hm : checkModuleV2 m = true) :
    ∀ p ∈ moduleWcetTableAux m.name m.imports [] m.fns, p.2 ≤ maxFnWcet := by
  unfold checkModuleV2 at hm
  simp only [Bool.and_eq_true] at hm
  have hFns := hm.2
  revert hFns
  generalize hP : ([] : List WrelaFnDecl) = prior
  generalize hW : ([] : List (String × Nat)) = pw
  have hPw : ∀ p ∈ pw, p.2 ≤ maxFnWcet := by
    subst hW; intro _ hp; cases hp
  clear hP hW
  revert prior pw hPw
  induction m.fns with
  | nil =>
    intro prior pw hPw _ p hp
    exact hPw p hp
  | cons f rest ih =>
    intro prior pw hPw hCheck p hp
    simp only [moduleWcetTableAux] at hp
    change (checkFnDeclV2 m.layer m.name m.structs m.imports prior pw f && _) = true at hCheck
    simp only [Bool.and_eq_true] at hCheck
    have hW : stmtListWcet m.name m.imports pw f.body ≤ maxFnWcet := by
      have hf := hCheck.1
      unfold checkFnDeclV2 at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact hf.1.2
    apply ih (f :: prior) ((f.name, stmtListWcet m.name m.imports pw f.body) :: pw)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hW
      · exact hPw q hq'
    · exact hCheck.2
    · exact hp

private theorem computeFnWcet_le_maxFnWcet (m : WrelaModuleAst) (nm : String)
    (hm : checkModuleV2 m = true) :
    computeFnWcet m nm ≤ maxFnWcet := by
  have hAll := checkModuleV2_wcet_table_bounded m hm
  unfold computeFnWcet
  generalize hTbl : moduleWcetTableAux m.name m.imports [] m.fns = tbl at hAll ⊢
  clear hTbl
  induction tbl with
  | nil =>
    change 0 ≤ maxFnWcet
    exact Nat.zero_le _
  | cons hd tl ih =>
    change (if hd.1 == nm then hd.2 else _) ≤ maxFnWcet
    by_cases hEq : (hd.1 == nm) = true
    · simp only [hEq, ↓reduceIte]
      exact hAll hd (List.mem_cons_self ..)
    · simp only [Bool.not_eq_true] at hEq
      simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun p hp => hAll p (List.mem_cons_of_mem _ hp))

/-- Complete Pure-Kernel proof of `VerifiedFrontendSemaV2` over `runtimeFrontendSemaV2Impl`. -/
theorem verifiedFrontendSemaV2_runtime :
    VerifiedFrontendSemaV2 runtimeFrontendSemaV2Impl := by
  refine {
    checkMatches    := fun _ => rfl
    regionMatches   := fun _ _ _ => rfl
    regionContained := regionAccessValid_contained
    fnWcetMatches   := fun _ _ => rfl
    wcetBounded     := fun m fn hm _ => computeFnWcet_le_maxFnWcet m fn.name hm
    fuelProgress    := fun _ _ => rfl
    wcetHalts       := fun m fn hm _ => fuel_wcet_halts fn (computeFnWcet m fn.name) (computeFnWcet_le_maxFnWcet m fn.name hm)
    obsMatches      := fun _ => rfl
  }

end Wrela.Proof.Epoch2.FrontendSema
