import Wrela.Spec.Genesis
import Wrela.Spec.FrontendSema
import Wrela.Spec.Grammar
import Wrela.Spec.CoreSemantics
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.Certifier
import Wrela.Spec.CompilerTV
import Wrela.Spec.LowerRefinement
import Wrela.Impl.Frontend.Lower
import Wrela.Proof.LowerRefinementIsa
import Wrela.Proof.LowerRefinementRvsdg
import Wrela.Proof.LowerRefinementCoreExpr

/-!
# Stage C Pure-Kernel Refinement Proofs — Leg 1 Statements & Top-Level Witness

Proves structured statement/loop lowering refinement over production
`Wrela.Impl.Frontend.Lower.lowerCoreFnImpl` and assembles the top-level Pure-Kernel theorem:

  `theorem verifiedLowerRefinementWitness : VerifiedLowerRefinement runtimeLowerImpl`
-/

namespace Wrela.Proof.LowerRefinement

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.Certifier
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Impl.Frontend.Lower
open Wrela.Proof.LowerRefinementIsa
open Wrela.Proof.LowerRefinementRvsdg
open Wrela.Proof.LowerRefinementCoreExpr

-- ============================================================================
-- Section 1: Statement Static Properties, Acceptance, & `PhaseSegCert`
-- ============================================================================

private theorem compileCoreStmts_props_and_accepts (prog : WrelaCore) (kind : FnKind) (retTy : CoreTy) :
    (∀ (s : CoreStmt) (renv : CoreRegEnv) (nextReg : Nat) (ws : List (BitVec 32)) (renv' : CoreRegEnv) (nextReg' : Nat),
      compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') →
      coreStmtSize s ≤ 48 →
      ws.length ≤ 24 * coreStmtSize s ∧ PhaseSegCert ws ∧
      (∃ innerR, renv' = innerR ++ renv ∧ nextReg' = nextReg + innerR.length)) ∧
    (∀ (ss : List CoreStmt) (renv : CoreRegEnv) (nextReg : Nat) (ws : List (BitVec 32)),
      compileCoreStmts retTy renv nextReg ss = some ws →
      coreStmtsSize ss ≤ 48 →
      ws.length ≤ 24 * coreStmtsSize ss ∧ PhaseSegCert ws) ∧
    (∀ (s : CoreStmt) (renv : CoreRegEnv) (tenv tenv' : CoreTyEnv) (nextReg : Nat),
      CoreTyRel nextReg renv tenv →
      stmtCalls s = [] →
      coreStmtSize s ≤ 48 →
      checkCoreStmtTy prog kind retTy tenv s = some tenv' →
      ∃ ws renv' nextReg',
        compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') ∧
        CoreTyRel nextReg' renv' tenv') ∧
    (∀ (ss : List CoreStmt) (renv : CoreRegEnv) (tenv tenv' : CoreTyEnv) (nextReg : Nat),
      CoreTyRel nextReg renv tenv →
      stmtsCalls ss = [] →
      coreStmtsSize ss ≤ 48 →
      checkCoreStmtsTy prog kind retTy tenv ss = some tenv' →
      ∃ ws, compileCoreStmts retTy renv nextReg ss = some ws) := by
  have hMain : ∀ (n : Nat),
      (∀ s, coreStmtSize s ≤ n →
        (∀ renv nextReg ws renv' nextReg',
          compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') →
          coreStmtSize s ≤ 48 →
          ws.length ≤ 24 * coreStmtSize s ∧ PhaseSegCert ws ∧
          (∃ innerR, renv' = innerR ++ renv ∧ nextReg' = nextReg + innerR.length)) ∧
        (∀ renv tenv tenv' nextReg,
          CoreTyRel nextReg renv tenv →
          stmtCalls s = [] →
          coreStmtSize s ≤ 48 →
          checkCoreStmtTy prog kind retTy tenv s = some tenv' →
          ∃ ws renv' nextReg',
            compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') ∧
            CoreTyRel nextReg' renv' tenv')) ∧
      (∀ ss, coreStmtsSize ss ≤ n →
        (∀ renv nextReg ws,
          compileCoreStmts retTy renv nextReg ss = some ws →
          coreStmtsSize ss ≤ 48 →
          ws.length ≤ 24 * coreStmtsSize ss ∧ PhaseSegCert ws) ∧
        (∀ renv tenv tenv' nextReg,
          CoreTyRel nextReg renv tenv →
          stmtsCalls ss = [] →
          coreStmtsSize ss ≤ 48 →
          checkCoreStmtsTy prog kind retTy tenv ss = some tenv' →
          ∃ ws, compileCoreStmts retTy renv nextReg ss = some ws)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s hs => ?_, fun ss hss => ?_⟩
      · cases s <;> simp [coreStmtSize] at hs
      · cases ss with
        | nil =>
          refine ⟨fun _ _ ws hw _ => by simp [compileCoreStmts] at hw; subst hw; exact ⟨by simp [coreStmtsSize], phaseSegCert_nil⟩,
                  fun _ _ _ _ _ _ _ _ => ⟨[], rfl⟩⟩
        | cons s rest => simp [coreStmtsSize] at hss; cases s <;> simp [coreStmtSize] at hss
    | succ n ih =>
      have hStmt : ∀ s, coreStmtSize s ≤ n + 1 →
          (∀ renv nextReg ws renv' nextReg',
            compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') →
            coreStmtSize s ≤ 48 →
            ws.length ≤ 24 * coreStmtSize s ∧ PhaseSegCert ws ∧
            (∃ innerR, renv' = innerR ++ renv ∧ nextReg' = nextReg + innerR.length)) ∧
          (∀ renv tenv tenv' nextReg,
            CoreTyRel nextReg renv tenv →
            stmtCalls s = [] →
            coreStmtSize s ≤ 48 →
            checkCoreStmtTy prog kind retTy tenv s = some tenv' →
            ∃ ws renv' nextReg',
              compileCoreStmt retTy renv nextReg s = some (ws, renv', nextReg') ∧
              CoreTyRel nextReg' renv' tenv') := by
        intro s hs
        refine ⟨?_, ?_⟩
        · intro renv nextReg ws renv' nextReg' hcomp h48
          cases s with
          | letBind nm rhs =>
            simp only [coreStmtSize] at h48 ⊢
            simp only [compileCoreStmt] at hcomp
            cases he : compileCoreExpr renv nextReg rhs with
            | none => rw [he] at hcomp; cases hcomp
            | some p =>
              rcases p with ⟨ty, we⟩; rw [he] at hcomp
              injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
              subst hw1; subst hr1; subst hn1
              have ⟨_, _, hlen, hcert⟩ := compileCoreExpr_props rhs renv nextReg ty we he (by omega)
              exact ⟨by omega, hcert, ⟨[(nm, ty, nextReg)], rfl, by simp⟩⟩
          | assign nm rhs =>
            simp only [coreStmtSize] at h48 ⊢
            simp only [compileCoreStmt] at hcomp
            cases hl : coreRegLookup renv nm with
            | none => rw [hl] at hcomp; cases hcomp
            | some pl =>
              rcases pl with ⟨ety, tr⟩; rw [hl] at hcomp
              cases he : compileCoreExpr renv nextReg rhs with
              | none => rw [he] at hcomp; cases hcomp
              | some pe =>
                rcases pe with ⟨aty, we⟩; rw [he] at hcomp; dsimp only at hcomp
                split at hcomp
                · injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                  subst hw1; subst hr1; subst hn1
                  have ⟨_, _, hlen, hcert⟩ := compileCoreExpr_props rhs renv nextReg aty we he (by omega)
                  refine ⟨by simp; omega, ?_, ⟨[], rfl, by simp⟩⟩
                  cases ety
                  · exact phaseSegCert_append hcert (phaseSegCert_encPhaseR .i64Or _ _ _ rfl (by decide))
                  · exact phaseSegCert_append hcert (phaseSegCert_encPhaseR .mov _ _ _ rfl (by decide))
                  · exact phaseSegCert_append hcert (phaseSegCert_encPhaseR .mov _ _ _ rfl (by decide))
                · cases hcomp
          | ret val =>
            simp only [coreStmtSize] at h48 ⊢
            simp only [compileCoreStmt] at hcomp
            cases he : compileCoreExpr renv nextReg val with
            | none => rw [he] at hcomp; cases hcomp
            | some pe =>
              rcases pe with ⟨aty, we⟩; rw [he] at hcomp; dsimp only at hcomp
              split at hcomp
              · injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                subst hw1; subst hr1; subst hn1
                have ⟨_, _, hlen, hcert⟩ := compileCoreExpr_props val renv nextReg aty we he (by omega)
                have hretC := phaseSegCert_encPhaseR .retOp 0#6 0#6 0#6 rfl (by decide)
                refine ⟨by simp; omega, ?_, ⟨[], rfl, by simp⟩⟩
                cases retTy
                · exact phaseSegCert_append hcert (by simpa [List.append_assoc] using phaseSegCert_append (phaseSegCert_encPhaseR .i64Or _ _ _ rfl (by decide)) hretC)
                · exact phaseSegCert_append hcert (by simpa [List.append_assoc] using phaseSegCert_append (phaseSegCert_encPhaseR .mov _ _ _ rfl (by decide)) hretC)
                · exact phaseSegCert_append hcert (by simpa [List.append_assoc] using phaseSegCert_append (phaseSegCert_encPhaseR .mov _ _ _ rfl (by decide)) hretC)
              · cases hcomp
          | ifStmt cond tb eb =>
            simp only [coreStmtSize] at hs h48 ⊢
            have hcPos := coreExprSize_pos cond
            simp only [compileCoreStmt] at hcomp
            cases hc : compileCoreExpr renv nextReg cond with
            | none => rw [hc] at hcomp; cases hcomp
            | some pc =>
              rcases pc with ⟨tc, cw⟩; rw [hc] at hcomp
              cases tc with
              | tyBool =>
                cases ht : compileCoreStmts retTy renv nextReg tb with
                | none => rw [ht] at hcomp; cases hcomp
                | some tw =>
                  rw [ht] at hcomp
                  cases he : compileCoreStmts retTy renv nextReg eb with
                  | none => rw [he] at hcomp; cases hcomp
                  | some ew =>
                    rw [he] at hcomp
                    injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                    subst hw1; subst hr1; subst hn1
                    have ⟨_, _, hclen, hcc⟩ := compileCoreExpr_props cond renv nextReg .tyBool cw hc (by omega)
                    have ⟨htlen, htc⟩ := (ih.2 tb (by omega)).1 renv nextReg tw ht (by omega)
                    have ⟨helen, hec⟩ := (ih.2 eb (by omega)).1 renv nextReg ew he (by omega)
                    refine ⟨by simp; omega, ?_, ⟨[], rfl, by simp⟩⟩
                    have hIf := phaseSegCert_ifElse (rd := reg6 nextReg) htc hec (by omega) (by omega)
                    simpa [List.append_assoc] using phaseSegCert_append hcc hIf
              | tyI64 | tyF32 => cases hcomp
          | whileStmt cond inv body =>
            simp only [coreStmtSize] at hs h48 ⊢
            have hcPos := coreExprSize_pos cond
            simp only [compileCoreStmt] at hcomp
            cases hc : compileCoreExpr renv nextReg cond with
            | none => rw [hc] at hcomp; cases hcomp
            | some pc =>
              rcases pc with ⟨tc, cw⟩; rw [hc] at hcomp
              cases tc with
              | tyBool =>
                cases hb : compileCoreStmts retTy renv nextReg body with
                | none => rw [hb] at hcomp; cases hcomp
                | some bw =>
                  rw [hb] at hcomp; dsimp only at hcomp
                  split at hcomp
                  · rename_i hback
                    injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                    subst hw1; subst hr1; subst hn1
                    have ⟨_, hcWpos, hclen, hcc⟩ := compileCoreExpr_props cond renv nextReg .tyBool cw hc (by omega)
                    have ⟨hblen, hbc⟩ := (ih.2 body (by omega)).1 renv nextReg bw hb (by omega)
                    refine ⟨by simp; omega, ?_, ⟨[], rfl, by simp⟩⟩
                    exact phaseSegCert_while (rd := reg6 nextReg) hcc hbc hcWpos (by omega) (by omega)
                  · cases hcomp
              | tyI64 | tyF32 => cases hcomp
        · intro renv tenv tenv' nextReg hrel hnc h48 hchk
          cases s with
          | letBind nm rhs =>
            simp only [stmtCalls] at hnc
            simp only [checkCoreStmtTy] at hchk
            cases hi : inferCoreExprTy prog kind tenv rhs with
            | none => rw [hi] at hchk; cases hchk
            | some ty =>
              rw [hi] at hchk; injection hchk with htEq; subst htEq
              have ⟨htyOk, we, hwe⟩ := compileCoreExpr_accepts prog kind rhs nextReg renv tenv nextReg ty hrel hnc hi
              refine ⟨we, (nm, ty, nextReg) :: renv, nextReg + 1, by simp [compileCoreStmt, hwe], ?_⟩
              refine ⟨rfl, rfl, htyOk, by omega, ?_, coreTyRel_mono (by omega) hrel⟩
              intro e he; have := coreTyRel_regs_lt hrel e he; omega
          | assign nm rhs =>
            simp only [stmtCalls] at hnc
            simp only [checkCoreStmtTy] at hchk
            cases hl : tyEnvLookup tenv nm with
            | none => rw [hl] at hchk; cases hi : inferCoreExprTy prog kind tenv rhs <;> simp [hi] at hchk
            | some ety =>
              cases hi : inferCoreExprTy prog kind tenv rhs with
              | none => rw [hl, hi] at hchk; cases hchk
              | some aty =>
                rw [hl, hi] at hchk; dsimp only at hchk
                split at hchk
                · rename_i hteq; injection hchk with htEq; subst htEq
                  have hlook := coreTyRel_lookup nm hrel; rw [hl] at hlook
                  rcases hlook with ⟨r, _, _, hrEq⟩
                  have ⟨_, we, hwe⟩ := compileCoreExpr_accepts prog kind rhs nextReg renv tenv nextReg aty hrel hnc hi
                  exact ⟨_, renv, nextReg, by simp [compileCoreStmt, hrEq, hwe, hteq]; rfl, hrel⟩
                · cases hchk
          | ret val =>
            simp only [stmtCalls] at hnc
            simp only [checkCoreStmtTy] at hchk
            cases hi : inferCoreExprTy prog kind tenv val with
            | none => rw [hi] at hchk; cases hchk
            | some aty =>
              rw [hi] at hchk; dsimp only at hchk
              split at hchk
              · rename_i hteq; injection hchk with htEq; subst htEq
                have ⟨_, we, hwe⟩ := compileCoreExpr_accepts prog kind val nextReg renv tenv nextReg aty hrel hnc hi
                exact ⟨_, renv, nextReg, by simp [compileCoreStmt, hwe, hteq]; rfl, hrel⟩
              · cases hchk
          | ifStmt cond tb eb =>
            simp only [coreStmtSize] at hs h48
            have hcPos := coreExprSize_pos cond
            simp only [stmtCalls, List.append_eq_nil_iff] at hnc
            simp only [checkCoreStmtTy] at hchk
            cases hc : inferCoreExprTy prog kind tenv cond with
            | none => rw [hc] at hchk; cases hchk
            | some tc =>
              rw [hc] at hchk
              cases tc with
              | tyBool =>
                cases ht : checkCoreStmtsTy prog kind retTy tenv tb with
                | none => rw [ht] at hchk; cases he : checkCoreStmtsTy prog kind retTy tenv eb <;> simp [he] at hchk
                | some tt =>
                  cases he : checkCoreStmtsTy prog kind retTy tenv eb with
                  | none => rw [ht, he] at hchk; cases hchk
                  | some et =>
                    rw [ht, he] at hchk; dsimp only at hchk; injection hchk with htEq; subst htEq
                    have ⟨_, cw, hcw⟩ := compileCoreExpr_accepts prog kind cond nextReg renv tenv nextReg .tyBool hrel hnc.1.1 hc
                    have ⟨tw, htw⟩ := (ih.2 tb (by omega)).2 renv tenv tt nextReg hrel hnc.1.2 (by omega) ht
                    have ⟨ew, hew⟩ := (ih.2 eb (by omega)).2 renv tenv et nextReg hrel hnc.2 (by omega) he
                    exact ⟨_, renv, nextReg, by simp [compileCoreStmt, hcw, htw, hew]; rfl, hrel⟩
              | tyI64 | tyF32 => cases hchk
          | whileStmt cond inv body =>
            simp only [coreStmtSize] at hs h48
            have hcPos := coreExprSize_pos cond
            simp only [stmtCalls, List.append_eq_nil_iff] at hnc
            simp only [checkCoreStmtTy] at hchk
            cases hc : inferCoreExprTy prog kind tenv cond with
            | none => rw [hc] at hchk; cases hchk
            | some tc =>
              rw [hc] at hchk
              cases tc with
              | tyBool =>
                have hBody : ∃ bt, checkCoreStmtsTy prog kind retTy tenv body = some bt ∧ tenv' = tenv := by
                  cases hinv : inv with
                  | none =>
                    simp only [hinv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                    cases hb : checkCoreStmtsTy prog kind retTy tenv body with
                    | none => rw [hb] at hchk; cases hchk
                    | some bt => rw [hb] at hchk; dsimp only at hchk; injection hchk with htEq; exact ⟨bt, rfl, htEq.symm⟩
                  | some ie =>
                    simp only [hinv] at hchk
                    split at hchk
                    · cases hchk
                    · cases hb : checkCoreStmtsTy prog kind retTy tenv body with
                      | none => rw [hb] at hchk; cases hchk
                      | some bt => rw [hb] at hchk; dsimp only at hchk; injection hchk with htEq; exact ⟨bt, rfl, htEq.symm⟩
                rcases hBody with ⟨bt, hb, hteq⟩; subst tenv'
                have ⟨_, cw, hcw⟩ := compileCoreExpr_accepts prog kind cond nextReg renv tenv nextReg .tyBool hrel hnc.1.1 hc
                have ⟨bw, hbw⟩ := (ih.2 body (by omega)).2 renv tenv bt nextReg hrel hnc.2 (by omega) hb
                have ⟨_, _, hclen, _⟩ := compileCoreExpr_props cond renv nextReg .tyBool cw hcw (by omega)
                have ⟨hblen, _⟩ := (ih.2 body (by omega)).1 renv nextReg bw hbw (by omega)
                have hback : cw.length + 1 + bw.length ≤ 4096 := by omega
                exact ⟨_, renv, nextReg, by simp [compileCoreStmt, hcw, hbw, hback]; rfl, hrel⟩
              | tyI64 | tyF32 => cases hchk
      refine ⟨hStmt, fun ss hss => ⟨?_, ?_⟩⟩
      · intro renv nextReg ws hcomp h48
        cases ss with
        | nil =>
          simp only [compileCoreStmts] at hcomp; injection hcomp with hw; subst hw
          exact ⟨by simp [coreStmtsSize], phaseSegCert_nil⟩
        | cons s rest =>
          simp only [coreStmtsSize] at hss h48 ⊢
          have hsPos : 1 ≤ coreStmtSize s := by cases s <;> simp [coreStmtSize] <;> omega
          simp only [compileCoreStmts] at hcomp
          cases h1 : compileCoreStmt retTy renv nextReg s with
          | none => rw [h1] at hcomp; cases hcomp
          | some p1 =>
            rcases p1 with ⟨ws1, renv1, nextReg1⟩; rw [h1] at hcomp; dsimp only at hcomp
            cases h2 : compileCoreStmts retTy renv1 nextReg1 rest with
            | none => rw [h2] at hcomp; cases hcomp
            | some ws2 =>
              rw [h2] at hcomp; dsimp only at hcomp; injection hcomp with hw; subst hw
              have ⟨hl1, hc1, _⟩ := (hStmt s (by omega)).1 renv nextReg ws1 renv1 nextReg1 h1 (by omega)
              have ⟨hl2, hc2⟩ := (ih.2 rest (by omega)).1 renv1 nextReg1 ws2 h2 (by omega)
              exact ⟨by simp; omega, phaseSegCert_append hc1 hc2⟩
      · intro renv tenv tenv' nextReg hrel hnc h48 hchk
        cases ss with
        | nil => exact ⟨[], rfl⟩
        | cons s rest =>
          simp only [coreStmtsSize] at hss h48
          have hsPos : 1 ≤ coreStmtSize s := by cases s <;> simp [coreStmtSize] <;> omega
          simp only [stmtsCalls, List.append_eq_nil_iff] at hnc
          simp only [checkCoreStmtsTy] at hchk
          cases h1 : checkCoreStmtTy prog kind retTy tenv s with
          | none => rw [h1] at hchk; cases hchk
          | some tenv1 =>
            rw [h1] at hchk
            rcases (hStmt s (by omega)).2 renv tenv tenv1 nextReg hrel hnc.1 (by omega) h1 with ⟨ws1, renv1, nextReg1, hc1, hr1⟩
            have ⟨ws2, hc2⟩ := (ih.2 rest (by omega)).2 renv1 tenv1 tenv' nextReg1 hr1 hnc.2 (by omega) hchk
            exact ⟨ws1 ++ ws2, by simp [compileCoreStmts, hc1, hc2]⟩
  exact ⟨fun s => ((hMain (coreStmtSize s)).1 s (Nat.le_refl _)).1,
         fun ss => ((hMain (coreStmtsSize ss)).2 ss (Nat.le_refl _)).1,
         fun s => ((hMain (coreStmtSize s)).1 s (Nat.le_refl _)).2,
         fun ss => ((hMain (coreStmtsSize ss)).2 ss (Nat.le_refl _)).2⟩

-- ============================================================================
-- Section 2: Statement & While-Loop Dynamic Refinement (`compileCoreStmts_sound`)
-- ============================================================================

private theorem compileCoreStmts_sound (prog : WrelaCore) (retTy : CoreTy)
    (hretOk : retTy = .tyI64 ∨ retTy = .tyBool) :
    ∀ (fuel : Nat),
      (∀ (st : CoreStmt) (env : CoreEnv) (renv renv' : CoreRegEnv) (nextReg nextReg' : Nat)
         (ws pre suf : List (BitVec 32)) (s : PhaseExecState),
        CoreEnvRel nextReg env renv s →
        coreStmtRegNeed nextReg st ≤ 60 →
        coreStmtSize st ≤ 48 →
        compileCoreStmt retTy renv nextReg st = some (ws, renv', nextReg') →
        s.pc = pre.length → s.halted = false → s.trapped = false →
        s.regs32.length = 64 → s.regs64.length = 64 →
        (∀ env', evalCoreStmt prog fuel env st = .cont env' →
          ∃ steps s',
            evalPhaseStream (pre ++ ws ++ suf) steps s = s' ∧
            s'.pc = pre.length + ws.length ∧ s'.halted = false ∧ s'.trapped = false ∧
            s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
            CoreEnvRel nextReg' env' renv' s') ∧
        (∀ v, evalCoreStmt prog fuel env st = .ret v →
          ∃ steps, phaseStateMatchesCoreVal (evalPhaseStream (pre ++ ws ++ suf) steps s) v)) ∧
      (∀ (ss : List CoreStmt) (env : CoreEnv) (renv : CoreRegEnv) (nextReg : Nat)
         (ws pre suf : List (BitVec 32)) (s : PhaseExecState),
        CoreEnvRel nextReg env renv s →
        coreStmtsRegNeed nextReg ss ≤ 60 →
        coreStmtsSize ss ≤ 48 →
        compileCoreStmts retTy renv nextReg ss = some ws →
        s.pc = pre.length → s.halted = false → s.trapped = false →
        s.regs32.length = 64 → s.regs64.length = 64 →
        (∀ env', evalCoreStmts prog fuel env ss = .cont env' →
          ∃ steps s',
            evalPhaseStream (pre ++ ws ++ suf) steps s = s' ∧
            s'.pc = pre.length + ws.length ∧ s'.halted = false ∧ s'.trapped = false ∧
            s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
            CoreEnvRel nextReg (restoreScope env.length env') renv s') ∧
        (∀ v, evalCoreStmts prog fuel env ss = .ret v →
          ∃ steps, phaseStateMatchesCoreVal (evalPhaseStream (pre ++ ws ++ suf) steps s) v)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | succ f ih =>
    refine ⟨?_, ?_⟩
    · intro st env renv renv' nextReg nextReg' ws pre suf s hrel hreg hsz hcomp hpc hnh hnt hl32 hl64
      cases st with
      | letBind nm rhs =>
        simp only [coreStmtRegNeed] at hreg; simp only [coreStmtSize] at hsz
        simp only [compileCoreStmt] at hcomp
        cases heC : compileCoreExpr renv nextReg rhs with
        | none => rw [heC] at hcomp; cases hcomp
        | some p =>
          rcases p with ⟨ty, we⟩; rw [heC] at hcomp
          injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
          subst hw1; subst hr1; subst hn1
          refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
          · simp only [evalCoreStmt] at hev
            cases heE : evalCoreExpr prog f env rhs with
            | trap => rw [heE] at hev; cases hev
            | outOfFuel => rw [heE] at hev; cases hev
            | ok v =>
              rw [heE] at hev; injection hev with hEnvEq; subst hEnvEq
              rcases compileCoreExpr_sound prog rhs f env renv nextReg nextReg ty we v pre suf s
                hrel (Nat.le_refl _) (by omega) (by omega) heC heE hpc hnh hnt hl32 hl64 with
                ⟨ke, se, hEe, hpcE, hnhE, hntE, hl32E, hl64E, htyE, hwfE, hvalE, hpresE⟩
              have ⟨htyOk, _, _, _⟩ := compileCoreExpr_props rhs renv nextReg ty we heC (by omega)
              have hrel1 := coreEnvRel_pres hrel (fun r hr => (hpresE r hr).1) (fun r hr => (hpresE r hr).2)
              exact ⟨ke, se, hEe, hpcE, hnhE, hntE, hl32E, hl64E,
                coreEnvRel_bind nm v ty hrel1 htyE hwfE htyOk hvalE⟩
          · simp only [evalCoreStmt] at hev
            cases heE : evalCoreExpr prog f env rhs <;> rw [heE] at hev <;> cases hev
      | assign nm rhs =>
        simp only [coreStmtRegNeed] at hreg; simp only [coreStmtSize] at hsz
        simp only [compileCoreStmt] at hcomp
        cases hlC : coreRegLookup renv nm with
        | none => rw [hlC] at hcomp; cases hcomp
        | some pl =>
          rcases pl with ⟨ety, tr⟩; rw [hlC] at hcomp
          cases heC : compileCoreExpr renv nextReg rhs with
          | none => rw [heC] at hcomp; cases hcomp
          | some pe =>
            rcases pe with ⟨aty, we⟩; rw [heC] at hcomp; dsimp only at hcomp
            split at hcomp
            · rename_i hteq
              have htySame : ety = aty := eq_of_beq hteq; subst htySame
              injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
              subst hw1; subst hr1; subst hn1
              refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
              · simp only [evalCoreStmt] at hev
                cases heE : evalCoreExpr prog f env rhs with
                | trap => rw [heE] at hev; cases hev
                | outOfFuel => rw [heE] at hev; cases hev
                | ok v =>
                  rw [heE] at hev; dsimp only at hev
                  cases hupd : envUpdate env nm v with
                  | none => rw [hupd] at hev; cases hev
                  | some env1 =>
                    rw [hupd] at hev; dsimp only at hev; injection hev with hEnvEq; subst hEnvEq
                    let wmv := match ety with
                      | .tyI64  => encPhaseR .i64Or (reg6 tr) (reg6 nextReg) (reg6 nextReg)
                      | .tyBool => encPhaseR .mov (reg6 tr) (reg6 nextReg) 0#6
                      | .tyF32  => encPhaseR .mov (reg6 tr) (reg6 nextReg) 0#6
                    rcases compileCoreExpr_sound prog rhs f env renv nextReg nextReg ety we v pre ([wmv] ++ suf) s
                      hrel (Nat.le_refl _) (by omega) (by omega) heC heE hpc hnh hnt hl32 hl64 with
                      ⟨ke, se, hEe, hpcE, hnhE, hntE, hl32E, hl64E, htyE, hwfE, hvalE, hpresE⟩
                    have hrel1 := coreEnvRel_pres hrel (fun r hr => (hpresE r hr).1) (fun r hr => (hpresE r hr).2)
                    have htrLt : tr < nextReg := by
                      have hmem : ∀ re, coreRegLookup re nm = some (ety, tr) → ∃ x ∈ re, x.2.2 = tr := by
                        intro re; induction re with
                        | nil => intro h0; cases h0
                        | cons rh rt ihr =>
                          rcases rh with ⟨_, _, _⟩; simp only [coreRegLookup]; split
                          · intro h0; injection h0 with hp; injection hp with _ htr; subst htr; exact ⟨_, List.mem_cons_self .., rfl⟩
                          · intro h0; rcases ihr h0 with ⟨x, hx, htr⟩; exact ⟨x, List.mem_cons_of_mem _ hx, htr⟩
                      rcases hmem renv hlC with ⟨x, hx, htr⟩; rw [← htr]; exact coreEnvRel_regs_lt hrel x hx
                    have hRegPos := coreExprRegNeed_pos rhs
                    let full := pre ++ (we ++ [wmv]) ++ suf
                    have hfE : full = pre ++ we ++ ([wmv] ++ suf) := by simp [full, List.append_assoc]
                    have hfM : full = (pre ++ we) ++ [wmv] ++ suf := by simp [full, List.append_assoc]
                    cases ety with
                    | tyI64 =>
                      cases v with
                      | vInt k =>
                        let sOut := { se with pc := pre.length + we.length + 1, regs64 := reg64Set se.regs64 tr (BitVec.ofInt 64 k) }
                        have hst : stepPhaseWord wmv se = sOut := by
                          rw [(stepPhaseWord_i64Bin .i64Or tr nextReg nextReg (by omega) (by omega) (by omega) se).2.2.2.2.2.2.1 rfl, hvalE, hpcE]
                          simp [sOut]
                        have hRun : evalPhaseStream full (ke + 1) s = sOut := by
                          rw [evalPhaseStream_add]; have h1 : evalPhaseStream full ke s = se := by rw [hfE]; exact hEe
                          rw [h1]
                          exact (evalPhaseStream_step full se hnhE hntE (by rw [hpcE, hfM]; simp)
                            (by rw [hfM]; exact list_getD_at _ _ _ _ (by simp [hpcE]))).trans hst
                        refine ⟨ke + 1, sOut, hRun, by simp [sOut]; omega, hnhE, hntE, hl32E,
                          by simp [sOut, reg64Set_length, hl64E], ?_⟩
                        exact coreEnvRel_update nm (.vInt k) .tyI64 tr hrel1 hlC hupd rfl hwfE
                          (reg64Get_set_same _ tr _ (by omega))
                          (fun _ _ _ => rfl)
                          (fun r _ hne => reg64Get_set_ne _ tr r _ (Ne.symm hne))
                      | vBool _ | vF32 _ => simp [typeOfVal] at htyE
                    | tyBool =>
                      cases v with
                      | vBool b =>
                        let sOut := { se with pc := pre.length + we.length + 1, regs32 := reg32Set se.regs32 tr (if b then 1#32 else 0#32) }
                        have hst : stepPhaseWord wmv se = sOut := by
                          rw [stepPhaseWord_mov tr nextReg (by omega) (by omega) se, hvalE, hpcE]
                        have hRun : evalPhaseStream full (ke + 1) s = sOut := by
                          rw [evalPhaseStream_add]; have h1 : evalPhaseStream full ke s = se := by rw [hfE]; exact hEe
                          rw [h1]
                          exact (evalPhaseStream_step full se hnhE hntE (by rw [hpcE, hfM]; simp)
                            (by rw [hfM]; exact list_getD_at _ _ _ _ (by simp [hpcE]))).trans hst
                        refine ⟨ke + 1, sOut, hRun, by simp [sOut]; omega, hnhE, hntE,
                          by simp [sOut, reg32Set_length, hl32E], hl64E, ?_⟩
                        exact coreEnvRel_update nm (.vBool b) .tyBool tr hrel1 hlC hupd rfl rfl
                          (reg32Get_set_same _ tr _ (by omega))
                          (fun r _ hne => reg32Get_set_ne _ tr r _ (Ne.symm hne))
                          (fun _ _ _ => rfl)
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyE
                    | tyF32 =>
                      have ⟨htyOk, _, _, _⟩ := compileCoreExpr_props rhs renv nextReg .tyF32 we heC (by omega)
                      rcases htyOk with h1 | h2
                      · cases h1
                      · cases h2
              · simp only [evalCoreStmt] at hev
                cases heE : evalCoreExpr prog f env rhs <;> rw [heE] at hev
                · dsimp only at hev; cases hu : envUpdate env nm _ <;> rw [hu] at hev <;> cases hev
                · cases hev
                · cases hev
            · cases hcomp
      | ret val =>
        simp only [coreStmtRegNeed] at hreg; simp only [coreStmtSize] at hsz
        simp only [compileCoreStmt] at hcomp
        cases heC : compileCoreExpr renv nextReg val with
        | none => rw [heC] at hcomp; cases hcomp
        | some pe =>
          rcases pe with ⟨aty, we⟩; rw [heC] at hcomp; dsimp only at hcomp
          split at hcomp
          · rename_i hteq
            have htySame : aty = retTy := eq_of_beq hteq; subst aty
            injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
            subst hw1; subst hr1; subst hn1
            refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
            · simp only [evalCoreStmt] at hev
              cases heE : evalCoreExpr prog f env val <;> rw [heE] at hev <;> cases hev
            · simp only [evalCoreStmt] at hev
              cases heE : evalCoreExpr prog f env val with
              | trap => rw [heE] at hev; cases hev
              | outOfFuel => rw [heE] at hev; cases hev
              | ok v1 =>
                rw [heE] at hev; injection hev with hvEq; subst v1
                let wmv := match retTy with
                  | .tyI64  => encPhaseR .i64Or 0#6 (reg6 nextReg) (reg6 nextReg)
                  | .tyBool => encPhaseR .mov 0#6 (reg6 nextReg) 0#6
                  | .tyF32  => encPhaseR .mov 0#6 (reg6 nextReg) 0#6
                let wret := encPhaseR .retOp 0#6 0#6 0#6
                rcases compileCoreExpr_sound prog val f env renv nextReg nextReg retTy we v pre ([wmv, wret] ++ suf) s
                  hrel (Nat.le_refl _) (by omega) (by omega) heC heE hpc hnh hnt hl32 hl64 with
                  ⟨ke, se, hEe, hpcE, hnhE, hntE, hl32E, hl64E, htyE, _, hvalE, _⟩
                have hRegPos := coreExprRegNeed_pos val
                let full := pre ++ (we ++ [wmv, wret]) ++ suf
                have hfE : full = pre ++ we ++ ([wmv, wret] ++ suf) := by simp [full, List.append_assoc]
                have hfM : full = (pre ++ we) ++ [wmv] ++ ([wret] ++ suf) := by simp [full, List.append_assoc]
                have hfR : full = (pre ++ we ++ [wmv]) ++ [wret] ++ suf := by simp [full, List.append_assoc]
                rcases hretOk with rfl | rfl
                · cases v with
                  | vInt k =>
                    simp only [CoreValInReg] at hvalE
                    let s1 := { se with pc := pre.length + we.length + 1, regs64 := reg64Set se.regs64 0 (BitVec.ofInt 64 k) }
                    let s2 := { s1 with halted := true }
                    have hst1 : stepPhaseWord wmv se = s1 := by
                      change stepPhaseWord (encPhaseR .i64Or (reg6 0) (reg6 nextReg) (reg6 nextReg)) se = s1
                      rw [(stepPhaseWord_i64Bin .i64Or 0 nextReg nextReg (by decide) (by omega) (by omega) se).2.2.2.2.2.2.1 rfl, hvalE, hpcE]
                      simp [s1]
                    have hst2 : stepPhaseWord wret s1 = s2 := stepPhaseWord_retOp s1
                    have hRun : evalPhaseStream full (ke + 1 + 1) s = s2 := by
                      rw [evalPhaseStream_add, evalPhaseStream_add]
                      have h1 : evalPhaseStream full ke s = se := by rw [hfE]; exact hEe
                      rw [h1]
                      have h2 := (evalPhaseStream_step full se hnhE hntE (by rw [hpcE, hfM]; simp)
                        (by rw [hfM]; exact list_getD_at _ _ _ _ (by simp [hpcE]))).trans hst1
                      rw [h2]
                      exact (evalPhaseStream_step full s1 hnhE hntE (by rw [hfR]; simp [s1]; omega)
                        (by rw [hfR]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hst2
                    refine ⟨ke + 1 + 1, ?_⟩
                    change phaseStateMatchesCoreVal (evalPhaseStream full (ke + 1 + 1) s) (.vInt k)
                    rw [hRun]
                    exact ⟨rfl, hntE, reg64Get_set_same _ 0 _ (by omega)⟩
                  | vBool _ | vF32 _ => simp [typeOfVal] at htyE
                · cases v with
                  | vBool b =>
                    simp only [CoreValInReg] at hvalE
                    let s1 := { se with pc := pre.length + we.length + 1, regs32 := reg32Set se.regs32 0 (if b then 1#32 else 0#32) }
                    let s2 := { s1 with halted := true }
                    have hst1 : stepPhaseWord wmv se = s1 := by
                      change stepPhaseWord (encPhaseR .mov (reg6 0) (reg6 nextReg) 0#6) se = s1
                      rw [stepPhaseWord_mov 0 nextReg (by decide) (by omega) se, hvalE, hpcE]
                    have hst2 : stepPhaseWord wret s1 = s2 := stepPhaseWord_retOp s1
                    have hRun : evalPhaseStream full (ke + 1 + 1) s = s2 := by
                      rw [evalPhaseStream_add, evalPhaseStream_add]
                      have h1 : evalPhaseStream full ke s = se := by rw [hfE]; exact hEe
                      rw [h1]
                      have h2 := (evalPhaseStream_step full se hnhE hntE (by rw [hpcE, hfM]; simp)
                        (by rw [hfM]; exact list_getD_at _ _ _ _ (by simp [hpcE]))).trans hst1
                      rw [h2]
                      exact (evalPhaseStream_step full s1 hnhE hntE (by rw [hfR]; simp [s1]; omega)
                        (by rw [hfR]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hst2
                    refine ⟨ke + 1 + 1, ?_⟩
                    change phaseStateMatchesCoreVal (evalPhaseStream full (ke + 1 + 1) s) (.vBool b)
                    rw [hRun]
                    exact ⟨rfl, hntE, reg32Get_set_same _ 0 _ (by omega)⟩
                  | vInt _ | vF32 _ => simp [typeOfVal] at htyE
          · cases hcomp
      | ifStmt cond tb eb =>
        simp only [coreStmtRegNeed] at hreg; simp only [coreStmtSize] at hsz
        simp only [compileCoreStmt] at hcomp
        cases hcC : compileCoreExpr renv nextReg cond with
        | none => rw [hcC] at hcomp; cases hcomp
        | some pc =>
          rcases pc with ⟨tc, cw⟩; rw [hcC] at hcomp
          cases tc with
          | tyBool =>
            cases htC : compileCoreStmts retTy renv nextReg tb with
            | none => rw [htC] at hcomp; cases hcomp
            | some tw =>
              rw [htC] at hcomp
              cases heC : compileCoreStmts retTy renv nextReg eb with
              | none => rw [heC] at hcomp; cases hcomp
              | some ew =>
                rw [heC] at hcomp
                injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                subst hw1; subst hr1; subst hn1
                have ⟨htwLen, _⟩ := (compileCoreStmts_props_and_accepts prog .regularFn retTy).2.1 tb renv nextReg tw htC (by omega)
                have ⟨hewLen, _⟩ := (compileCoreStmts_props_and_accepts prog .regularFn retTy).2.1 eb renv nextReg ew heC (by omega)
                let wIf := encPhaseIf (reg6 nextReg) (BitVec.ofNat 19 (tw.length + 1))
                let wElse := encPhaseElse (BitVec.ofNat 25 ew.length)
                let wEnd := encPhaseR .endOp 0#6 0#6 0#6
                let full := pre ++ (cw ++ [wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd]) ++ suf
                have hfC : full = pre ++ cw ++ ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfIf : full = (pre ++ cw) ++ [wIf] ++ (tw ++ [wElse] ++ ew ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfT : full = (pre ++ cw ++ [wIf]) ++ tw ++ ([wElse] ++ ew ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfElse : full = (pre ++ cw ++ [wIf] ++ tw) ++ [wElse] ++ (ew ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfE : full = (pre ++ cw ++ [wIf] ++ tw ++ [wElse]) ++ ew ++ ([wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfEnd : full = (pre ++ cw ++ [wIf] ++ tw ++ [wElse] ++ ew) ++ [wEnd] ++ suf := by simp [full, List.append_assoc]
                have hCondPos := coreExprRegNeed_pos cond
                have hBranch : ∀ (cb : Bool) (sc : PhaseExecState) (kc : Nat),
                    evalCoreExpr prog f env cond = .ok (.vBool cb) →
                    evalPhaseStream full kc s = sc →
                    sc.pc = pre.length + cw.length → sc.halted = false → sc.trapped = false →
                    sc.regs32.length = 64 → sc.regs64.length = 64 →
                    reg32Get sc.regs32 nextReg = (if cb then 1#32 else 0#32) →
                    CoreEnvRel nextReg env renv sc →
                    (∀ env', (if cb then evalCoreStmts prog f env tb else evalCoreStmts prog f env eb) = .cont env' →
                      ∃ steps s',
                        evalPhaseStream full steps s = s' ∧
                        s'.pc = pre.length + (cw ++ [wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd]).length ∧
                        s'.halted = false ∧ s'.trapped = false ∧
                        s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
                        CoreEnvRel nextReg (restoreScope env.length env') renv s') ∧
                    (∀ v, (if cb then evalCoreStmts prog f env tb else evalCoreStmts prog f env eb) = .ret v →
                      ∃ steps, phaseStateMatchesCoreVal (evalPhaseStream full steps s) v) := by
                  intro cb sc kc _ hEc hpcC hnhC hntC hl32C hl64C hvalC hrelC
                  cases cb with
                  | true =>
                    simp only [↓reduceIte]
                    let s1 := { sc with pc := pre.length + cw.length + 1 }
                    have hstIf : stepPhaseWord wIf sc = s1 := by
                      rw [stepPhaseWord_ifOp nextReg (tw.length + 1) (by omega) (by omega) sc, hvalC, hpcC]; simp [s1]
                    have hRun1 : evalPhaseStream full (kc + 1) s = s1 := by
                      rw [evalPhaseStream_add, hEc]
                      exact (evalPhaseStream_step full sc hnhC hntC (by rw [hpcC, hfIf]; simp)
                        (by rw [hfIf]; exact list_getD_at _ _ _ _ (by simp [hpcC]))).trans hstIf
                    have hrel1 : CoreEnvRel nextReg env renv s1 := coreEnvRel_pres hrelC (fun _ _ => rfl) (fun _ _ => rfl)
                    have hT := ih.2 tb env renv nextReg tw (pre ++ cw ++ [wIf]) ([wElse] ++ ew ++ [wEnd] ++ suf) s1
                      hrel1 (by omega) (by omega) htC (by simp [s1]; omega) hnhC hntC hl32C hl64C
                    refine ⟨fun env' htE => ?_, fun v htE => ?_⟩
                    · rcases hT.1 env' htE with ⟨kt, st, hEt, hpcT, hnhT, hntT, hl32T, hl64T, hrelT⟩
                      let s2 := { st with pc := pre.length + cw.length + 1 + tw.length + ew.length + 1 }
                      let s3 := { s2 with pc := pre.length + cw.length + 1 + tw.length + ew.length + 2 }
                      have hstElse : stepPhaseWord wElse st = s2 := by
                        rw [stepPhaseWord_elseOp ew.length (by omega) st]; simp [s2, hpcT]; omega
                      have hstEnd : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                      refine ⟨kc + 1 + kt + 1 + 1, s3, ?_, by simp [s3, List.length_append]; omega, hnhT, hntT, hl32T, hl64T,
                        coreEnvRel_pres hrelT (fun _ _ => rfl) (fun _ _ => rfl)⟩
                      rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, hRun1]
                      have h2 : evalPhaseStream full kt s1 = st := by rw [hfT]; exact hEt
                      rw [h2]
                      have h3 := (evalPhaseStream_step full st hnhT hntT (by rw [hpcT, hfElse]; simp; omega)
                        (by rw [hfElse]; exact list_getD_at _ _ _ _ (by simp [hpcT]; omega))).trans hstElse
                      rw [h3]
                      exact (evalPhaseStream_step full s2 hnhT hntT (by rw [hfEnd]; simp [s2]; omega)
                        (by rw [hfEnd]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstEnd
                    · rcases hT.2 v htE with ⟨kt, hretT⟩
                      refine ⟨kc + 1 + kt, ?_⟩
                      rw [evalPhaseStream_add, hRun1, hfT]; exact hretT
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    let s1 := { sc with pc := pre.length + cw.length + tw.length + 2 }
                    have hstIf : stepPhaseWord wIf sc = s1 := by
                      rw [stepPhaseWord_ifOp nextReg (tw.length + 1) (by omega) (by omega) sc, hvalC, hpcC]
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, s1]; congr 1
                    have hRun1 : evalPhaseStream full (kc + 1) s = s1 := by
                      rw [evalPhaseStream_add, hEc]
                      exact (evalPhaseStream_step full sc hnhC hntC (by rw [hpcC, hfIf]; simp)
                        (by rw [hfIf]; exact list_getD_at _ _ _ _ (by simp [hpcC]))).trans hstIf
                    have hrel1 : CoreEnvRel nextReg env renv s1 := coreEnvRel_pres hrelC (fun _ _ => rfl) (fun _ _ => rfl)
                    have hE := ih.2 eb env renv nextReg ew (pre ++ cw ++ [wIf] ++ tw ++ [wElse]) ([wEnd] ++ suf) s1
                      hrel1 (by omega) (by omega) heC (by simp [s1]; omega) hnhC hntC hl32C hl64C
                    refine ⟨fun env' heE => ?_, fun v heE => ?_⟩
                    · rcases hE.1 env' heE with ⟨ke, se, hEe, hpcE, hnhE, hntE, hl32E, hl64E, hrelE⟩
                      let s2 := { se with pc := pre.length + cw.length + tw.length + ew.length + 3 }
                      have hstEnd : stepPhaseWord wEnd se = s2 := by
                        rw [stepPhaseWord_endOp se]; simp [s2, hpcE]; omega
                      refine ⟨kc + 1 + ke + 1, s2, ?_, by simp [s2, List.length_append]; omega, hnhE, hntE, hl32E, hl64E,
                        coreEnvRel_pres hrelE (fun _ _ => rfl) (fun _ _ => rfl)⟩
                      rw [evalPhaseStream_add, evalPhaseStream_add, hRun1]
                      have h2 : evalPhaseStream full ke s1 = se := by rw [hfE]; exact hEe
                      rw [h2]
                      exact (evalPhaseStream_step full se hnhE hntE (by rw [hpcE, hfEnd]; simp; omega)
                        (by rw [hfEnd]; exact list_getD_at _ _ _ _ (by simp [hpcE]; omega))).trans hstEnd
                    · rcases hE.2 v heE with ⟨ke, hretE⟩
                      refine ⟨kc + 1 + ke, ?_⟩
                      rw [evalPhaseStream_add, hRun1, hfE]; exact hretE
                refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
                · simp only [evalCoreStmt] at hev
                  cases hcE : evalCoreExpr prog f env cond with
                  | trap => rw [hcE] at hev; cases hev
                  | outOfFuel => rw [hcE] at hev; cases hev
                  | ok cv =>
                    rw [hcE] at hev
                    rcases compileCoreExpr_sound prog cond f env renv nextReg nextReg .tyBool cw cv
                      pre ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd] ++ suf) s
                      hrel (Nat.le_refl _) (by omega) (by omega) hcC hcE hpc hnh hnt hl32 hl64 with
                      ⟨kc, sc, hEc, hpcC, hnhC, hntC, hl32C, hl64C, htyC, _, hvalC, hpresC⟩
                    cases cv with
                    | vBool cb =>
                      have hrelC := coreEnvRel_pres hrel (fun r hr => (hpresC r hr).1) (fun r hr => (hpresC r hr).2)
                      have hBr := hBranch cb sc kc hcE (by rw [hfC]; exact hEc) hpcC hnhC hntC hl32C hl64C hvalC hrelC
                      cases cb with
                      | true =>
                        cases htE : evalCoreStmts prog f env tb with
                        | cont env1 => rw [htE] at hev; injection hev with hEq; subst hEq; exact hBr.1 env1 htE
                        | ret _ | trap | outOfFuel => rw [htE] at hev; cases hev
                      | false =>
                        cases heE : evalCoreStmts prog f env eb with
                        | cont env1 => rw [heE] at hev; injection hev with hEq; subst hEq; exact hBr.1 env1 heE
                        | ret _ | trap | outOfFuel => rw [heE] at hev; cases hev
                    | vInt _ | vF32 _ => simp [typeOfVal] at htyC
                · simp only [evalCoreStmt] at hev
                  cases hcE : evalCoreExpr prog f env cond with
                  | trap => rw [hcE] at hev; cases hev
                  | outOfFuel => rw [hcE] at hev; cases hev
                  | ok cv =>
                    rw [hcE] at hev
                    rcases compileCoreExpr_sound prog cond f env renv nextReg nextReg .tyBool cw cv
                      pre ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd] ++ suf) s
                      hrel (Nat.le_refl _) (by omega) (by omega) hcC hcE hpc hnh hnt hl32 hl64 with
                      ⟨kc, sc, hEc, hpcC, hnhC, hntC, hl32C, hl64C, htyC, _, hvalC, hpresC⟩
                    cases cv with
                    | vBool cb =>
                      have hrelC := coreEnvRel_pres hrel (fun r hr => (hpresC r hr).1) (fun r hr => (hpresC r hr).2)
                      have hBr := hBranch cb sc kc hcE (by rw [hfC]; exact hEc) hpcC hnhC hntC hl32C hl64C hvalC hrelC
                      cases cb with
                      | true =>
                        cases htE : evalCoreStmts prog f env tb with
                        | ret v1 => rw [htE] at hev; injection hev with hEq; subst hEq; exact hBr.2 v1 htE
                        | cont _ | trap | outOfFuel => rw [htE] at hev; cases hev
                      | false =>
                        cases heE : evalCoreStmts prog f env eb with
                        | ret v1 => rw [heE] at hev; injection hev with hEq; subst hEq; exact hBr.2 v1 heE
                        | cont _ | trap | outOfFuel => rw [heE] at hev; cases hev
                    | vInt _ | vF32 _ => simp [typeOfVal] at htyC
          | tyI64 | tyF32 => cases hcomp
      | whileStmt cond inv body =>
        simp only [coreStmtRegNeed] at hreg; simp only [coreStmtSize] at hsz
        simp only [compileCoreStmt] at hcomp
        cases hcC : compileCoreExpr renv nextReg cond with
        | none => rw [hcC] at hcomp; cases hcomp
        | some pc =>
          rcases pc with ⟨tc, cw⟩; rw [hcC] at hcomp
          cases tc with
          | tyBool =>
            cases hbC : compileCoreStmts retTy renv nextReg body with
            | none => rw [hbC] at hcomp; cases hcomp
            | some bw =>
              rw [hbC] at hcomp; dsimp only at hcomp
              split at hcomp
              · rename_i hback
                injection hcomp with h1; injection h1 with hw1 h2; injection h2 with hr1 hn1
                subst hw1; subst hr1; subst hn1
                have ⟨_, hcwPos, hcwLen, _⟩ := compileCoreExpr_props cond renv nextReg .tyBool cw hcC (by omega)
                have ⟨hbwLen, _⟩ := (compileCoreStmts_props_and_accepts prog .regularFn retTy).2.1 body renv nextReg bw hbC (by omega)
                have hCondPos := coreExprRegNeed_pos cond
                let backOff := cw.length + 1 + bw.length
                let wLoop := encPhaseR .loop 0#6 0#6 0#6
                let wIf := encPhaseIf (reg6 nextReg) (BitVec.ofNat 19 (bw.length + 1))
                let wBr := encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int)))
                let wEnd := encPhaseR .endOp 0#6 0#6 0#6
                let full := pre ++ ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]) ++ suf
                have hfLoop : full = pre ++ [wLoop] ++ (cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfC : full = (pre ++ [wLoop]) ++ cw ++ ([wIf] ++ bw ++ [wBr, wEnd, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfIf : full = (pre ++ [wLoop] ++ cw) ++ [wIf] ++ (bw ++ [wBr, wEnd, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfB : full = (pre ++ [wLoop] ++ cw ++ [wIf]) ++ bw ++ ([wBr, wEnd, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfBr : full = (pre ++ [wLoop] ++ cw ++ [wIf] ++ bw) ++ [wBr] ++ ([wEnd, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfEnd1 : full = (pre ++ [wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr]) ++ [wEnd] ++ ([wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfEnd2 : full = (pre ++ [wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd]) ++ [wEnd] ++ suf := by simp [full, List.append_assoc]
                let sLoop := { s with pc := pre.length + 1 }
                have hRunLoop : evalPhaseStream full 1 s = sLoop := by
                  have hst := stepPhaseWord_loop s; rw [hpc] at hst
                  exact (evalPhaseStream_step full s hnh hnt (by rw [hpc, hfLoop]; simp)
                    (by rw [hfLoop]; exact list_getD_at _ _ _ _ hpc)).trans hst
                have hFromS1 : ∀ (k : Nat) (s0 : PhaseExecState),
                    s0.pc = pre.length → s0.halted = false → s0.trapped = false →
                    (evalPhaseStream full k s0).halted = true ∨ (evalPhaseStream full k s0).pc ≠ pre.length →
                    ∃ k', evalPhaseStream full k' { s0 with pc := pre.length + 1 } = evalPhaseStream full k s0 := by
                  intro k s0 hpc0 hnh0 hnt0 hmv
                  cases k with
                  | zero =>
                    simp only [evalPhaseStream] at hmv
                    rcases hmv with hh | hne
                    · rw [hnh0] at hh; cases hh
                    · exact absurd hpc0 hne
                  | succ k' =>
                    have hst0 : evalPhaseStream full 1 s0 = { s0 with pc := pre.length + 1 } := by
                      have hst := stepPhaseWord_loop s0; rw [hpc0] at hst
                      exact (evalPhaseStream_step full s0 hnh0 hnt0 (by rw [hpc0, hfLoop]; simp)
                        (by rw [hfLoop]; exact list_getD_at _ _ _ _ hpc0)).trans hst
                    refine ⟨k', ?_⟩
                    have hadd : k' + 1 = 1 + k' := Nat.add_comm k' 1
                    rw [hadd, evalPhaseStream_add, hst0]
                have hrelLoop : CoreEnvRel nextReg env renv sLoop := coreEnvRel_pres hrel (fun _ _ => rfl) (fun _ _ => rfl)
                refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
                · simp only [evalCoreStmt] at hev
                  cases hinv : evalCoreReqOpt prog f env inv with
                  | trap => rw [hinv] at hev; cases hev
                  | outOfFuel => rw [hinv] at hev; cases hev
                  | ok u =>
                    cases u; rw [hinv] at hev
                    cases hcE : evalCoreExpr prog f env cond with
                    | trap => rw [hcE] at hev; cases hev
                    | outOfFuel => rw [hcE] at hev; cases hev
                    | ok cv =>
                      rw [hcE] at hev
                      rcases compileCoreExpr_sound prog cond f env renv nextReg nextReg .tyBool cw cv
                        (pre ++ [wLoop]) ([wIf] ++ bw ++ [wBr, wEnd, wEnd] ++ suf) sLoop
                        hrelLoop (Nat.le_refl _) (by omega) (by omega) hcC hcE (by simp [sLoop]) hnh hnt hl32 hl64 with
                        ⟨kc, sc, hEc, hpcC, hnhC, hntC, hl32C, hl64C, htyC, _, hvalC, hpresC⟩
                      have hrelC := coreEnvRel_pres hrelLoop (fun r hr => (hpresC r hr).1) (fun r hr => (hpresC r hr).2)
                      cases cv with
                      | vBool cb =>
                        cases cb with
                        | false =>
                          injection hev with hEq; subst hEq
                          let s1 := { sc with pc := pre.length + 1 + cw.length + bw.length + 2 }
                          let s2 := { s1 with pc := pre.length + 1 + cw.length + bw.length + 3 }
                          let s3 := { s2 with pc := pre.length + 1 + cw.length + bw.length + 4 }
                          have hstIf : stepPhaseWord wIf sc = s1 := by
                            rw [stepPhaseWord_ifOp nextReg (bw.length + 1) (by omega) (by omega) sc, hvalC, hpcC]
                            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, s1]; congr 1; simp; omega
                          have hstE1 : stepPhaseWord wEnd s1 = s2 := by rw [stepPhaseWord_endOp s1]
                          have hstE2 : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                          refine ⟨1 + kc + 1 + 1 + 1, s3, ?_, by simp [s3, List.length_append]; omega, hnhC, hntC, hl32C, hl64C,
                            coreEnvRel_pres hrelC (fun _ _ => rfl) (fun _ _ => rfl)⟩
                          rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, hRunLoop]
                          have h1 : evalPhaseStream full kc sLoop = sc := by rw [hfC]; exact hEc
                          rw [h1]
                          have h2 := (evalPhaseStream_step full sc hnhC hntC (by rw [hpcC, hfIf]; simp; omega)
                            (by rw [hfIf]; exact list_getD_at _ _ _ _ (by simp [hpcC]; omega))).trans hstIf
                          rw [h2]
                          have h3 := (evalPhaseStream_step full s1 hnhC hntC (by rw [hfEnd1]; simp [s1]; omega)
                            (by rw [hfEnd1]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hstE1
                          rw [h3]
                          exact (evalPhaseStream_step full s2 hnhC hntC (by rw [hfEnd2]; simp [s2]; omega)
                            (by rw [hfEnd2]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstE2
                        | true =>
                          cases hbE : evalCoreStmts prog f env body with
                          | cont env1 =>
                            rw [hbE] at hev
                            let s1 := { sc with pc := pre.length + 1 + cw.length + 1 }
                            have hstIf : stepPhaseWord wIf sc = s1 := by
                              rw [stepPhaseWord_ifOp nextReg (bw.length + 1) (by omega) (by omega) sc, hvalC, hpcC]
                              simp [s1]
                            have hrel1 : CoreEnvRel nextReg env renv s1 := coreEnvRel_pres hrelC (fun _ _ => rfl) (fun _ _ => rfl)
                            rcases (ih.2 body env renv nextReg bw (pre ++ [wLoop] ++ cw ++ [wIf]) ([wBr, wEnd, wEnd] ++ suf) s1
                              hrel1 (by omega) (by omega) hbC (by simp [s1]; omega) hnhC hntC hl32C hl64C).1 env1 hbE with
                              ⟨kb, sb, hEb, hpcB, hnhB, hntB, hl32B, hl64B, hrelB⟩
                            let sBack := { sb with pc := pre.length + 1 }
                            have hstBr : stepPhaseWord wBr sb = sBack := by
                              rw [stepPhaseWord_brNeg backOff (by omega) (by omega) sb (by simp [backOff, hpcB]; omega)]
                              simp only [sBack, backOff, hpcB]; congr 1; simp; omega
                            let sPrev := { sb with pc := pre.length }
                            have hrelPrev : CoreEnvRel nextReg (restoreScope env.length env1) renv sPrev :=
                              coreEnvRel_pres hrelB (fun _ _ => rfl) (fun _ _ => rfl)
                            have hCompAgain : compileCoreStmt retTy renv nextReg (.whileStmt cond inv body) =
                                some ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd], renv, nextReg) := by
                              simp [compileCoreStmt, hcC, hbC, hback, wLoop, wIf, wBr, wEnd, backOff]
                            rcases (ih.1 (.whileStmt cond inv body) (restoreScope env.length env1) renv renv nextReg nextReg
                              ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]) pre suf sPrev
                              hrelPrev (by simp [coreStmtRegNeed]; omega) (by simp [coreStmtSize]; omega) hCompAgain
                              rfl hnhB hntB hl32B hl64B).1 env' hev with
                              ⟨kw, sw, hEw, hpcW, hnhW, hntW, hl32W, hl64W, hrelW⟩
                            rcases hFromS1 kw sPrev rfl hnhB hntB
                              (Or.inr (by rw [hEw, hpcW]; simp)) with ⟨kw', hEw'⟩
                            refine ⟨1 + kc + 1 + kb + 1 + kw', sw, ?_, hpcW, hnhW, hntW, hl32W, hl64W, hrelW⟩
                            rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add,
                                evalPhaseStream_add, evalPhaseStream_add, hRunLoop]
                            have h1 : evalPhaseStream full kc sLoop = sc := by rw [hfC]; exact hEc
                            rw [h1]
                            have h2 := (evalPhaseStream_step full sc hnhC hntC (by rw [hpcC, hfIf]; simp; omega)
                              (by rw [hfIf]; exact list_getD_at _ _ _ _ (by simp [hpcC]; omega))).trans hstIf
                            rw [h2]
                            have h3 : evalPhaseStream full kb s1 = sb := by rw [hfB]; exact hEb
                            rw [h3]
                            have h4 := (evalPhaseStream_step full sb hnhB hntB (by rw [hpcB, hfBr]; simp; omega)
                              (by rw [hfBr]; exact list_getD_at _ _ _ _ (by simp [hpcB]; omega))).trans hstBr
                            rw [h4]
                            exact hEw'.trans hEw
                          | ret _ | trap | outOfFuel => rw [hbE] at hev; cases hev
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyC
                · simp only [evalCoreStmt] at hev
                  cases hinv : evalCoreReqOpt prog f env inv with
                  | trap => rw [hinv] at hev; cases hev
                  | outOfFuel => rw [hinv] at hev; cases hev
                  | ok u =>
                    cases u; rw [hinv] at hev
                    cases hcE : evalCoreExpr prog f env cond with
                    | trap => rw [hcE] at hev; cases hev
                    | outOfFuel => rw [hcE] at hev; cases hev
                    | ok cv =>
                      rw [hcE] at hev
                      rcases compileCoreExpr_sound prog cond f env renv nextReg nextReg .tyBool cw cv
                        (pre ++ [wLoop]) ([wIf] ++ bw ++ [wBr, wEnd, wEnd] ++ suf) sLoop
                        hrelLoop (Nat.le_refl _) (by omega) (by omega) hcC hcE (by simp [sLoop]) hnh hnt hl32 hl64 with
                        ⟨kc, sc, hEc, hpcC, hnhC, hntC, hl32C, hl64C, htyC, _, hvalC, hpresC⟩
                      have hrelC := coreEnvRel_pres hrelLoop (fun r hr => (hpresC r hr).1) (fun r hr => (hpresC r hr).2)
                      cases cv with
                      | vBool cb =>
                        cases cb with
                        | false => cases hev
                        | true =>
                          let s1 := { sc with pc := pre.length + 1 + cw.length + 1 }
                          have hstIf : stepPhaseWord wIf sc = s1 := by
                            rw [stepPhaseWord_ifOp nextReg (bw.length + 1) (by omega) (by omega) sc, hvalC, hpcC]; simp [s1]
                          have hRun1 : evalPhaseStream full (1 + kc + 1) s = s1 := by
                            rw [evalPhaseStream_add, evalPhaseStream_add, hRunLoop]
                            have h1 : evalPhaseStream full kc sLoop = sc := by rw [hfC]; exact hEc
                            rw [h1]
                            exact (evalPhaseStream_step full sc hnhC hntC (by rw [hpcC, hfIf]; simp; omega)
                              (by rw [hfIf]; exact list_getD_at _ _ _ _ (by simp [hpcC]; omega))).trans hstIf
                          have hrel1 : CoreEnvRel nextReg env renv s1 := coreEnvRel_pres hrelC (fun _ _ => rfl) (fun _ _ => rfl)
                          cases hbE : evalCoreStmts prog f env body with
                          | ret v1 =>
                            rw [hbE] at hev; injection hev with hvEq; subst v1
                            rcases (ih.2 body env renv nextReg bw (pre ++ [wLoop] ++ cw ++ [wIf]) ([wBr, wEnd, wEnd] ++ suf) s1
                              hrel1 (by omega) (by omega) hbC (by simp [s1]; omega) hnhC hntC hl32C hl64C).2 v hbE with
                              ⟨kb, hretB⟩
                            refine ⟨1 + kc + 1 + kb, ?_⟩
                            change phaseStateMatchesCoreVal (evalPhaseStream full (1 + kc + 1 + kb) s) v
                            rw [evalPhaseStream_add, hRun1, hfB]; exact hretB
                          | cont env1 =>
                            rw [hbE] at hev
                            rcases (ih.2 body env renv nextReg bw (pre ++ [wLoop] ++ cw ++ [wIf]) ([wBr, wEnd, wEnd] ++ suf) s1
                              hrel1 (by omega) (by omega) hbC (by simp [s1]; omega) hnhC hntC hl32C hl64C).1 env1 hbE with
                              ⟨kb, sb, hEb, hpcB, hnhB, hntB, hl32B, hl64B, hrelB⟩
                            let sBack := { sb with pc := pre.length + 1 }
                            have hstBr : stepPhaseWord wBr sb = sBack := by
                              rw [stepPhaseWord_brNeg backOff (by omega) (by omega) sb (by simp [backOff, hpcB]; omega)]
                              simp only [sBack, backOff, hpcB]; congr 1; simp; omega
                            let sPrev := { sb with pc := pre.length }
                            have hrelPrev : CoreEnvRel nextReg (restoreScope env.length env1) renv sPrev :=
                              coreEnvRel_pres hrelB (fun _ _ => rfl) (fun _ _ => rfl)
                            have hCompAgain : compileCoreStmt retTy renv nextReg (.whileStmt cond inv body) =
                                some ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd], renv, nextReg) := by
                              simp [compileCoreStmt, hcC, hbC, hback, wLoop, wIf, wBr, wEnd, backOff]
                            rcases (ih.1 (.whileStmt cond inv body) (restoreScope env.length env1) renv renv nextReg nextReg
                              ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]) pre suf sPrev
                              hrelPrev (by simp [coreStmtRegNeed]; omega) (by simp [coreStmtSize]; omega) hCompAgain
                              rfl hnhB hntB hl32B hl64B).2 v hev with
                              ⟨kw, hretW⟩
                            rcases hFromS1 kw sPrev rfl hnhB hntB (Or.inl hretW.1) with ⟨kw', hEw'⟩
                            refine ⟨1 + kc + 1 + kb + 1 + kw', ?_⟩
                            rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, hRun1]
                            have h3 : evalPhaseStream full kb s1 = sb := by rw [hfB]; exact hEb
                            rw [h3]
                            have h4 := (evalPhaseStream_step full sb hnhB hntB (by rw [hpcB, hfBr]; simp; omega)
                              (by rw [hfBr]; exact list_getD_at _ _ _ _ (by simp [hpcB]; omega))).trans hstBr
                            rw [h4, hEw']; exact hretW
                          | trap | outOfFuel => rw [hbE] at hev; cases hev
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyC
              · cases hcomp
          | tyI64 | tyF32 => cases hcomp
    · intro ss env renv nextReg ws pre suf s hrel hreg hsz hcomp hpc hnh hnt hl32 hl64
      cases ss with
      | nil =>
        simp only [compileCoreStmts] at hcomp; injection hcomp with hw; subst hw
        refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
        · simp only [evalCoreStmts] at hev; injection hev with hEq; subst hEq
          have hDrop : restoreScope env.length env = env := by simp [restoreScope]
          rw [hDrop]
          exact ⟨0, s, rfl, by simp [hpc], hnh, hnt, hl32, hl64, hrel⟩
        · simp only [evalCoreStmts] at hev; cases hev
      | cons st rest =>
        simp only [coreStmtsRegNeed] at hreg; simp only [coreStmtsSize] at hsz
        simp only [compileCoreStmts] at hcomp
        cases h1 : compileCoreStmt retTy renv nextReg st with
        | none => rw [h1] at hcomp; cases hcomp
        | some p1 =>
          rcases p1 with ⟨ws1, renv1, nextReg1⟩; rw [h1] at hcomp; dsimp only at hcomp
          cases h2 : compileCoreStmts retTy renv1 nextReg1 rest with
          | none => rw [h2] at hcomp; cases hcomp
          | some ws2 =>
            rw [h2] at hcomp; dsimp only at hcomp; injection hcomp with hwEq; subst hwEq
            have ⟨_, _, ⟨innerR, hrenv1, hnr1⟩⟩ :=
              (compileCoreStmts_props_and_accepts prog .regularFn retTy).1 st renv nextReg ws1 renv1 nextReg1 h1 (by omega)
            have hreg2 : coreStmtsRegNeed nextReg1 rest ≤ 60 := by
              have hnr : nextReg1 = match st with
                  | .letBind _ _ => nextReg + 1
                  | .assign _ _ | .ret _ | .ifStmt _ _ _ | .whileStmt _ _ _ => nextReg := by
                cases st with
                | letBind _ rhs =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg rhs with
                  | none => rw [h0] at h1; cases h1
                  | some _ => rw [h0] at h1; dsimp only at h1; injection h1 with hp; injection hp with _ hp2; injection hp2 with _ hn; exact hn.symm
                | assign nm rhs =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : coreRegLookup renv nm with
                  | none => rw [h0] at h1; cases h1
                  | some _ =>
                    rw [h0] at h1; dsimp only at h1
                    cases h0' : compileCoreExpr renv nextReg rhs with
                    | none => rw [h0'] at h1; cases h1
                    | some _ =>
                      rw [h0'] at h1; dsimp only at h1; split at h1
                      · injection h1 with hp; injection hp with _ hp2; injection hp2 with _ hn; exact hn.symm
                      · cases h1
                | ret val =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg val with
                  | none => rw [h0] at h1; cases h1
                  | some _ =>
                    rw [h0] at h1; dsimp only at h1; split at h1
                    · injection h1 with hp; injection hp with _ hp2; injection hp2 with _ hn; exact hn.symm
                    · cases h1
                | ifStmt cond tb eb =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg cond with
                  | none => rw [h0] at h1; cases h1
                  | some p =>
                    rcases p with ⟨tc, _⟩; rw [h0] at h1
                    cases tc with
                    | tyI64 | tyF32 => cases h1
                    | tyBool =>
                      cases ht : compileCoreStmts retTy renv nextReg tb with
                      | none => rw [ht] at h1; cases h1
                      | some _ =>
                        rw [ht] at h1; dsimp only at h1
                        cases he : compileCoreStmts retTy renv nextReg eb with
                        | none => rw [he] at h1; cases h1
                        | some _ => rw [he] at h1; dsimp only at h1; injection h1 with hp; injection hp with _ hp2; injection hp2 with _ hn; exact hn.symm
                | whileStmt cond _ body =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg cond with
                  | none => rw [h0] at h1; cases h1
                  | some p =>
                    rcases p with ⟨tc, _⟩; rw [h0] at h1
                    cases tc with
                    | tyI64 | tyF32 => cases h1
                    | tyBool =>
                      cases hb : compileCoreStmts retTy renv nextReg body with
                      | none => rw [hb] at h1; cases h1
                      | some _ =>
                        rw [hb] at h1; dsimp only at h1; split at h1
                        · injection h1 with hp; injection hp with _ hp2; injection hp2 with _ hn; exact hn.symm
                        · cases h1
              rw [hnr]
              cases st <;> dsimp only at hreg ⊢ <;> omega
            let full := pre ++ (ws1 ++ ws2) ++ suf
            have hf1 : full = pre ++ ws1 ++ (ws2 ++ suf) := by simp [full, List.append_assoc]
            have hf2 : full = (pre ++ ws1) ++ ws2 ++ suf := by simp [full, List.append_assoc]
            have hS1 := ih.1 st env renv renv1 nextReg nextReg1 ws1 pre (ws2 ++ suf) s
              hrel (by omega) (by omega) h1 hpc hnh hnt hl32 hl64
            refine ⟨fun env' hev => ?_, fun v hev => ?_⟩
            · simp only [evalCoreStmts] at hev
              cases hs1E : evalCoreStmt prog f env st with
              | cont env1 =>
                rw [hs1E] at hev
                rcases hS1.1 env1 hs1E with ⟨k1, s1, hE1, hpc1, hnh1, hnt1, hl321, hl641, hrel1⟩
                rcases (ih.2 rest env1 renv1 nextReg1 ws2 (pre ++ ws1) suf s1
                  hrel1 hreg2 (by omega) h2 (by simp [hpc1]) hnh1 hnt1 hl321 hl641).1 env' hev with
                  ⟨k2, s2, hE2, hpc2, hnh2, hnt2, hl322, hl642, hrel2⟩
                refine ⟨k1 + k2, s2, ?_, by simp [hpc2]; omega, hnh2, hnt2, hl322, hl642, ?_⟩
                · change evalPhaseStream full (k1 + k2) s = s2
                  rw [evalPhaseStream_add]
                  have ha : evalPhaseStream full k1 s = s1 := by rw [hf1]; exact hE1
                  rw [ha, hf2]; exact hE2
                · have hlenE : env.length = renv.length := coreEnvRel_len hrel
                  have hlenE1 : env1.length = renv1.length := coreEnvRel_len hrel1
                  have hlenR : renv1.length = innerR.length + renv.length := by rw [hrenv1, List.length_append]
                  have hlenRes : (restoreScope env1.length env').length = env1.length := by
                    rw [coreEnvRel_len hrel2, hlenE1]
                  have hlenLe : env1.length ≤ env'.length := by
                    have h0 : (env'.drop (env'.length - env1.length)).length = env1.length := hlenRes
                    rw [List.length_drop] at h0; omega
                  have hDropEq : restoreScope env.length env' = restoreScope renv.length (restoreScope env1.length env') := by
                    have hOuter : restoreScope renv.length (restoreScope env1.length env') =
                        (restoreScope env1.length env').drop (env1.length - renv.length) := by
                      unfold restoreScope; rw [List.length_drop]; congr 1; omega
                    rw [hOuter]; unfold restoreScope; rw [List.drop_drop, hlenE]
                    congr 1; omega
                  rw [hDropEq]
                  rw [hrenv1] at hrel2
                  exact coreEnvRel_drop hrel2 (coreEnvRel_regs_lt hrel)
              | ret _ | trap | outOfFuel => rw [hs1E] at hev; cases hev
            · simp only [evalCoreStmts] at hev
              cases hs1E : evalCoreStmt prog f env st with
              | ret v1 =>
                rw [hs1E] at hev; injection hev with hvEq; subst v1
                rcases hS1.2 v hs1E with ⟨k1, hret1⟩
                exact ⟨k1, by change phaseStateMatchesCoreVal (evalPhaseStream full k1 s) v; rw [hf1]; exact hret1⟩
              | cont env1 =>
                rw [hs1E] at hev
                rcases hS1.1 env1 hs1E with ⟨k1, s1, hE1, hpc1, hnh1, hnt1, hl321, hl641, hrel1⟩
                rcases (ih.2 rest env1 renv1 nextReg1 ws2 (pre ++ ws1) suf s1
                  hrel1 hreg2 (by omega) h2 (by simp [hpc1]) hnh1 hnt1 hl321 hl641).2 v hev with
                  ⟨k2, hret2⟩
                refine ⟨k1 + k2, ?_⟩
                change phaseStateMatchesCoreVal (evalPhaseStream full (k1 + k2) s) v
                rw [evalPhaseStream_add]
                have ha : evalPhaseStream full k1 s = s1 := by rw [hf1]; exact hE1
                rw [ha, hf2]; exact hret2
              | trap | outOfFuel => rw [hs1E] at hev; cases hev

-- ============================================================================
-- Section 3: Stage C Leg 1 Top-Level Theorems & `verifiedLowerRefinementWitness`
-- ============================================================================

theorem lowerCoreFnImpl_cert (fn : CoreFnDecl) (words : List (BitVec 32))
    (h : lowerCoreFnImpl fn = some words) :
    phaseWordsValid words = true := by
  unfold lowerCoreFnImpl at h
  split at h
  · cases h
  · dsimp only at h
    cases hc : compileCoreStmts fn.retTy (initCoreRegEnv 0 fn.params) fn.params.length fn.body with
    | none => rw [hc] at h; cases h
    | some ws =>
      rw [hc] at h; dsimp only at h
      split at h
      · rename_i hv; injection h with heq; subst heq; exact hv
      · cases h

theorem lowerCoreFnImpl_refines (prog : WrelaCore) (fn : CoreFnDecl) (args : List CoreVal)
    (words : List (BitVec 32)) (fuel : Nat) (v : CoreVal)
    (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (hsema : checkCoreProgSema prog = true) (hmem : fn ∈ prog.fns)
    (hlow : lowerCoreFnImpl fn = some words)
    (hj32 : junk32.length = 64) (hj64 : junk64.length = 64)
    (hev : evalCoreFn prog fuel fn.name args = .ok v) :
    ∃ steps, phaseStateMatchesCoreVal (evalPhaseStream words steps (initCorePhaseStateWith junk32 junk64 args)) v := by
  unfold checkCoreProgSema at hsema
  simp only [Bool.and_eq_true] at hsema
  have hlook := lookupCoreFn_of_mem_noDup prog fn hsema.1 hmem
  cases fuel with | zero => cases hev | succ f =>
  simp only [evalCoreFn, hlook] at hev
  cases hbind : bindCoreParams fn.params args with
  | none => rw [hbind] at hev; cases hev
  | some fnEnv =>
    rw [hbind] at hev; dsimp only at hev
    cases hbody : evalCoreStmts prog f fnEnv fn.body with
    | ret rv =>
      rw [hbody] at hev; dsimp only at hev
      split at hev
      · injection hev with hvEq; subst rv
        unfold lowerCoreFnImpl at hlow
        split at hlow
        · cases hlow
        · rename_i hLowNotFalse
          have hLowTrue : coreFnLowerable fn = true := by
            cases h0 : coreFnLowerable fn
            · exact absurd (by simp [h0]) hLowNotFalse
            · rfl
          dsimp only at hlow
          cases hc : compileCoreStmts fn.retTy (initCoreRegEnv 0 fn.params) fn.params.length fn.body with
          | none => rw [hc] at hlow; cases hlow
          | some ws =>
            rw [hc] at hlow; dsimp only at hlow
            split at hlow
            · injection hlow with hwEq; subst hwEq
              unfold coreFnLowerable at hLowTrue
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hLowTrue
              rcases hLowTrue with ⟨⟨⟨⟨⟨⟨⟨hpt, hretOk⟩, hplen⟩, _⟩, _⟩, _⟩, hreg⟩, hsz⟩
              let s0 := initCorePhaseStateWith junk32 junk64 args
              have hs0Len := loadCoreArgs_len 0 args { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false }
              have hrel0 : CoreEnvRel fn.params.length fnEnv (initCoreRegEnv 0 fn.params) s0 := by
                have := coreEnvRel_init 0 fn.params args fnEnv
                  { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false }
                  hbind hpt (by omega) hj32 hj64
                simpa [Nat.zero_add, s0, initCorePhaseStateWith] using this
              have hSound := (compileCoreStmts_sound prog fn.retTy hretOk f).2
                fn.body fnEnv (initCoreRegEnv 0 fn.params) fn.params.length ws [] [] s0
                hrel0 hreg hsz hc hs0Len.1 hs0Len.2.1 hs0Len.2.2.1 (hs0Len.2.2.2.1.trans hj32) (hs0Len.2.2.2.2.trans hj64)
              rcases hSound.2 v hbody with ⟨steps, hmatch⟩
              exact ⟨steps, by simpa using hmatch⟩
            · cases hlow
      · cases hev
    | cont _ | trap | outOfFuel => rw [hbody] at hev; cases hev

private theorem stmtsAlwaysReturn_nonempty_words (retTy : CoreTy) (renv : CoreRegEnv) (nextReg : Nat)
    (ss : List CoreStmt) (ws : List (BitVec 32))
    (hret : stmtsAlwaysReturn ss = true)
    (hcomp : compileCoreStmts retTy renv nextReg ss = some ws) :
    1 ≤ ws.length := by
  have hMain : ∀ (n : Nat),
      (∀ ss, coreStmtsSize ss ≤ n →
        ∀ renv nextReg ws,
          stmtsAlwaysReturn ss = true →
          compileCoreStmts retTy renv nextReg ss = some ws →
          1 ≤ ws.length) := by
    intro n
    induction n with
    | zero =>
      intro ss hss renv nextReg ws hr _
      cases ss with
      | nil => simp [stmtsAlwaysReturn] at hr
      | cons s _ => cases s <;> simp [coreStmtsSize, coreStmtSize] at hss
    | succ n ih =>
      intro ss hss renv nextReg ws hr hc
      cases ss with
      | nil => simp [stmtsAlwaysReturn] at hr
      | cons st rest =>
        simp only [coreStmtsSize] at hss
        have hsPos : 1 ≤ coreStmtSize st := by cases st <;> simp [coreStmtSize] <;> omega
        simp only [stmtsAlwaysReturn, Bool.or_eq_true] at hr
        simp only [compileCoreStmts] at hc
        cases h1 : compileCoreStmt retTy renv nextReg st with
        | none => rw [h1] at hc; cases hc
        | some p1 =>
          rcases p1 with ⟨ws1, renv1, nextReg1⟩; rw [h1] at hc; dsimp only at hc
          cases h2 : compileCoreStmts retTy renv1 nextReg1 rest with
          | none => rw [h2] at hc; cases hc
          | some ws2 =>
            rw [h2] at hc; dsimp only at hc; injection hc with hw; subst hw
            rcases hr with hr1 | hr2
            · have h1pos : 1 ≤ ws1.length := by
                cases st with
                | letBind _ _ | assign _ _ | whileStmt _ _ _ => simp [stmtAlwaysReturns] at hr1
                | ret val =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg val with
                  | none => rw [h0] at h1; cases h1
                  | some p =>
                    rw [h0] at h1; dsimp only at h1; split at h1
                    · injection h1 with hp; injection hp with hw1 _; subst hw1; simp
                    · cases h1
                | ifStmt cond tb eb =>
                  simp only [compileCoreStmt] at h1
                  cases h0 : compileCoreExpr renv nextReg cond with
                  | none => rw [h0] at h1; cases h1
                  | some p =>
                    rcases p with ⟨tc, _⟩; rw [h0] at h1
                    cases tc with
                    | tyBool =>
                      cases ht : compileCoreStmts retTy renv nextReg tb with
                      | none => rw [ht] at h1; cases h1
                      | some _ =>
                        rw [ht] at h1; dsimp only at h1
                        cases he : compileCoreStmts retTy renv nextReg eb with
                        | none => rw [he] at h1; cases h1
                        | some _ => rw [he] at h1; dsimp only at h1; injection h1 with hp; injection hp with hw1 _; subst hw1; simp; omega
                    | tyI64 | tyF32 => cases h1
              simp; omega
            · have h2pos := ih rest (by omega) renv1 nextReg1 ws2 hr2 h2
              simp; omega
  exact hMain (coreStmtsSize ss) ss (Nat.le_refl _) renv nextReg ws hret hcomp

theorem lowerCoreFnImpl_acceptsAll (prog : WrelaCore) (fn : CoreFnDecl)
    (hsema : checkCoreProgSema prog = true) (hmem : fn ∈ prog.fns)
    (hlow : coreFnLowerable fn = true) :
    (lowerCoreFnImpl fn).isSome = true := by
  unfold checkCoreProgSema at hsema
  simp only [Bool.and_eq_true, List.all_eq_true] at hsema
  have hfnSema := hsema.2 fn hmem
  unfold checkCoreFnSema at hfnSema
  simp only [Bool.and_eq_true] at hfnSema
  have hbodyOk := hfnSema.1.1.2
  cases hchk : checkCoreStmtsTy prog fn.kind fn.retTy (fn.params.map (fun p => (p.name, p.ty))) fn.body with
  | none => rw [hchk] at hbodyOk; cases hbodyOk
  | some tenv' =>
    have hlowSave := hlow
    unfold coreFnLowerable at hlow
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlow
    rcases hlow with ⟨⟨⟨⟨⟨⟨⟨hpt, _⟩, _⟩, _⟩, hnc⟩, hret⟩, _⟩, hsz⟩
    have hncNil : stmtsCalls fn.body = [] := by
      cases hc : stmtsCalls fn.body
      · rfl
      · rw [hc] at hnc; simp at hnc
    have htyRel : CoreTyRel fn.params.length (initCoreRegEnv 0 fn.params) (fn.params.map (fun p => (p.name, p.ty))) := by
      simpa [Nat.zero_add] using coreTyRel_init 0 fn.params hpt
    have hPA := compileCoreStmts_props_and_accepts prog fn.kind fn.retTy
    rcases hPA.2.2.2 fn.body (initCoreRegEnv 0 fn.params) _ tenv' fn.params.length htyRel hncNil hsz hchk with ⟨ws, hcomp⟩
    have ⟨hlen, hcert⟩ := hPA.2.1 fn.body (initCoreRegEnv 0 fn.params) fn.params.length ws hcomp hsz
    have hpos := stmtsAlwaysReturn_nonempty_words fn.retTy (initCoreRegEnv 0 fn.params) fn.params.length fn.body ws hret hcomp
    have hvalid : phaseWordsValid ws = true :=
      phaseWordsValid_of_segCert ws 4096 (by cases ws with | nil => simp at hpos | cons _ _ => rfl) (by omega) hcert
    unfold lowerCoreFnImpl
    simp [hlowSave, hcomp, hvalid]

theorem lowerCoreFnImpl_acceptsCanon :
    ∀ fn ∈ canonicalCoreAst.fns, (lowerCoreFnImpl fn).isSome = true := by
  decide

private theorem inI64Range_of_small (k : Int) (hlo : 0 ≤ k) (hhi : k ≤ 1000000) :
    inI64Range k = true := by
  unfold inI64Range i64Min i64Max
  simp only [decide_eq_true_eq]; omega

theorem lowerCoreFnImpl_acceptsAddFamily (fnName : String) (k : Int) (hlo : 0 ≤ k) (hhi : k ≤ 1000000) :
    (lowerCoreFnImpl (mkAddConstFn fnName k)).isSome = true := by
  have hk := inI64Range_of_small k hlo hhi
  have h0 : inI64Range 0 = true := by decide
  have h1m : inI64Range 1000000 = true := by decide
  have h1 : checkCoreProgSema { fns := [mkAddConstFn fnName k] } = true := by
    simp [checkCoreProgSema, checkCoreFnSema, mkAddConstFn, noDupStrings,
      inferCoreExprTy, checkCoreStmtsTy, checkCoreStmtTy, tyEnvLookup, checkBinOpTy,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, lookupCoreFn, lookupCoreFn.go,
      canReachFnWorklist, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls, hk, h0, h1m]
  have h2 : coreFnLowerable (mkAddConstFn fnName k) = true := by
    simp [coreFnLowerable, mkAddConstFn, noDupStrings, stmtsCalls, stmtCalls, exprCalls,
      stmtsAlwaysReturn, stmtAlwaysReturns, coreStmtsRegNeed, coreStmtRegNeed, coreExprRegNeed,
      coreStmtsSize, coreStmtSize, coreExprSize]
  exact lowerCoreFnImpl_acceptsAll { fns := [mkAddConstFn fnName k] } (mkAddConstFn fnName k) h1 (List.mem_cons_self ..) h2

theorem lowerCoreFnImpl_acceptsWhileSumFamily (fnName : String) (k : Int) (hlo : 0 ≤ k) (hhi : k ≤ 1000000) :
    (lowerCoreFnImpl (mkWhileSumFn fnName k)).isSome = true := by
  have hk := inI64Range_of_small k hlo hhi
  have h0 : inI64Range 0 = true := by decide
  have h1i : inI64Range 1 = true := by decide
  have h1 : checkCoreProgSema { fns := [mkWhileSumFn fnName k] } = true := by
    simp [checkCoreProgSema, checkCoreFnSema, mkWhileSumFn, noDupStrings,
      inferCoreExprTy, checkCoreStmtsTy, checkCoreStmtTy, tyEnvLookup, checkBinOpTy,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, lookupCoreFn, lookupCoreFn.go,
      canReachFnWorklist, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls, hk, h0, h1i]
  have h2 : coreFnLowerable (mkWhileSumFn fnName k) = true := by
    simp [coreFnLowerable, mkWhileSumFn, noDupStrings, stmtsCalls, stmtCalls, exprCalls, optExprCalls,
      stmtsAlwaysReturn, stmtAlwaysReturns, coreStmtsRegNeed, coreStmtRegNeed, coreExprRegNeed,
      coreStmtsSize, coreStmtSize, coreExprSize]
  exact lowerCoreFnImpl_acceptsAll { fns := [mkWhileSumFn fnName k] } (mkWhileSumFn fnName k) h1 (List.mem_cons_self ..) h2

theorem lowerCoreFnImpl_acceptsBranchFamily (fnName : String) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1000000) (hb0 : 1 ≤ b) (hb1 : b ≤ 1000000) :
    (lowerCoreFnImpl (mkBranchCoreFn fnName a b)).isSome = true := by
  have ha := inI64Range_of_small a ha0 ha1
  have hb := inI64Range_of_small b (by omega) hb1
  have h0 : inI64Range 0 = true := by decide
  have h1m : inI64Range 1000000 = true := by decide
  have h1 : checkCoreProgSema { fns := [mkBranchCoreFn fnName a b] } = true := by
    simp [checkCoreProgSema, checkCoreFnSema, mkBranchCoreFn, noDupStrings,
      inferCoreExprTy, checkCoreStmtsTy, checkCoreStmtTy, tyEnvLookup, checkBinOpTy, checkUnOpTy,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, lookupCoreFn, lookupCoreFn.go,
      canReachFnWorklist, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls, ha, hb, h0, h1m]
  have h2 : coreFnLowerable (mkBranchCoreFn fnName a b) = true := by
    simp [coreFnLowerable, mkBranchCoreFn, noDupStrings, stmtsCalls, stmtCalls, exprCalls,
      stmtsAlwaysReturn, stmtAlwaysReturns, coreStmtsRegNeed, coreStmtRegNeed, coreExprRegNeed,
      coreStmtsSize, coreStmtSize, coreExprSize]
  exact lowerCoreFnImpl_acceptsAll { fns := [mkBranchCoreFn fnName a b] } (mkBranchCoreFn fnName a b) h1 (List.mem_cons_self ..) h2

/-- Top-level Stage C Pure-Kernel refinement witness directly bound to production
    `Wrela.Impl.Frontend.Lower.runtimeLowerImpl` (`0` sorry, `0` custom axioms). -/
theorem verifiedLowerRefinementWitness : VerifiedLowerRefinement runtimeLowerImpl := {
  coreWordsCert              := lowerCoreFnImpl_cert
  coreRefines                := lowerCoreFnImpl_refines
  coreAcceptsAll             := lowerCoreFnImpl_acceptsAll
  coreAcceptsCanon           := lowerCoreFnImpl_acceptsCanon
  coreAcceptsAddFamily       := lowerCoreFnImpl_acceptsAddFamily
  coreAcceptsWhileSumFamily  := lowerCoreFnImpl_acceptsWhileSumFamily
  coreAcceptsBranchFamily    := lowerCoreFnImpl_acceptsBranchFamily
  phaseWordsCert             := lowerPhaseExprImpl_cert
  phaseExprRefines           := lowerPhaseExprImpl_refines
  phaseExprAcceptsAll        := lowerPhaseExprImpl_acceptsAll
  optLowerPhaseBindsOpt      := fun _ _ => rfl
  optLowerPhaseRefines       := optLowerPhaseImpl_refines
  fluxWordsCert              := lowerFluxExprImpl_cert
  fluxRejectsDisallowedExact := lowerFluxExprImpl_rejectsExact
  fluxExprRefines            := lowerFluxExprImpl_refines
  fluxExprAcceptsAll         := lowerFluxExprImpl_acceptsAll
  optLowerFluxBindsTv        := fun _ _ _ _ => rfl
  optLowerFluxRefines        := optLowerFluxImpl_refines
  fluxFtzSound               := sanitizeF32Impl_sound
  obsExact                   := fun _ => rfl
  obsDet                     := fun _ => rfl
}

end Wrela.Proof.LowerRefinement
