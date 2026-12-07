/-
Stage B Pure-Kernel Proof: Statement/While-Loop Soundness, Stratified Induction (`verifyCoreProg_sound`),
Countably Infinite Parametric Acceptance Families, and `VerifiedCoreSemantics runtimeCoreVerifierImpl`
(`Wrela.Proof.CoreSemantics`).

Pure-Kernel Tier (zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero wildcards on closed enums, verified by BOTH `leanchecker-paranoid` AND `nanoda_bin`).
-/

import Wrela.Spec.CoreSemantics
import Wrela.Impl.Frontend.CoreVerify
import Wrela.Proof.CoreSemanticsDomain
import Wrela.Proof.CoreSemanticsExpr

namespace Wrela.Proof.CoreSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.EGraphInv
open Wrela.Impl.Solver.CdclLrat
open Wrela.Impl.Frontend.CoreVerify

-- ============================================================================
-- Section 5: Expression & Statement Soundness (with Same-Rank Recursive Calls)
-- ============================================================================

/-- Clean call-site soundness hypothesis for `absEvalExpr` at a given `env`:
    whenever a call `calleeName(args)` passes `orderOk` and `callee.requiresClause`,
    `FnCallOK prog callee calleeEnv` holds. -/
def ExprCallHyp (ctx : VerifyCtx) (env : CoreEnv) : Prop :=
  LowerRankOK ctx.prog ctx.ranks ctx.callerRank ∧
  ∀ (aenv : AbsEnv) (calleeName : String) (args : List CoreExpr) (argVals : List CoreVal)
    (callee : CoreFnDecl) (calleeAenv : AbsEnv) (calleeEnv : CoreEnv),
    envSatisfiesAbs env aenv →
    lookupCoreFn ctx.prog calleeName = some callee →
    rankOf ctx.ranks calleeName = ctx.callerRank →
    ctx.inClause = false →
    (∃ fA, evalCoreArgs ctx.prog fA env args = .ok argVals) →
    bindCoreParams callee.params argVals = some calleeEnv →
    envSatisfiesAbs calleeEnv calleeAenv →
    checkSameRankDecreases ctx aenv callee args calleeAenv = true →
    ContractHolds ctx.prog calleeEnv callee.requiresClause →
    FnCallOK ctx.prog callee calleeEnv

/-- Helper for `absValOpt == some (.aBool (some true))`. -/
private theorem absValOpt_beq_true_eq {x : Option AbsVal}
    (h : (x == some (.aBool (some true))) = true) : x = some (.aBool (some true)) := by
  cases x with
  | none => cases h
  | some v =>
    cases v with
    | aInt _ _ => cases h
    | aF32 => cases h
    | aBool b? =>
      cases b? with
      | none => cases h
      | some b => cases b with | false => cases h | true => rfl

mutual
/-- Soundness of `absEvalExpr` under `ExprCallHyp ctx env`. -/
theorem absEvalExpr_sound (ctx : VerifyCtx) (env : CoreEnv) (hCall : ExprCallHyp ctx env) :
    ∀ (e : CoreExpr) (aenv : AbsEnv) (av : AbsVal),
      envSatisfiesAbs env aenv →
      absEvalExpr ctx aenv e = some av →
      ExprEvalOK ctx.prog env e av
  | .litInt n, _, av, _, habs => by
    simp only [absEvalExpr] at habs
    by_cases hr : inI64Range n = true
    · simp only [hr, ↓reduceIte, Option.some.injEq] at habs; subst habs
      exact ⟨fun f => by cases f <;> simp [evalCoreExpr, checkedI64, hr],
             ⟨1, .vInt n, by simp [evalCoreExpr, checkedI64, hr], ⟨Int.le_refl _, Int.le_refl _, hr⟩⟩⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | .litBool b, _, av, _, habs => by
    simp only [absEvalExpr, Option.some.injEq] at habs; subst habs
    exact ⟨fun f => by cases f <;> simp [evalCoreExpr], ⟨1, .vBool b, rfl, rfl⟩⟩
  | .var nm, aenv, av, hEnv, habs => by
    simp only [absEvalExpr] at habs
    rcases envSatisfiesAbs_lookup hEnv habs with ⟨v, hlk, hsat⟩
    exact ⟨fun f => by cases f <;> simp [evalCoreExpr, hlk], ⟨1, v, by simp [evalCoreExpr, hlk], hsat⟩⟩
  | .unOp op arg, aenv, av, hEnv, habs => by
    simp only [absEvalExpr] at habs
    cases ha : absEvalExpr ctx aenv arg with
    | none => rw [ha] at habs; cases habs
    | some aav =>
      rw [ha] at habs
      rcases absEvalExpr_sound ctx env hCall arg aenv aav hEnv ha with ⟨hAnt, fA, vA, hAok, hAsat⟩
      rcases absEvalUnOp_sound hAsat habs with ⟨res, hres, hresSat⟩
      refine ⟨?_, ⟨fA + 1, res, by simp [evalCoreExpr, hAok, hres], hresSat⟩⟩
      intro fuel
      cases fuel with
      | zero => intro hc; cases hc
      | succ f =>
        simp only [evalCoreExpr]
        cases he : evalCoreExpr ctx.prog f env arg with
        | trap => exact absurd he (hAnt f)
        | outOfFuel => intro hc; cases hc
        | ok v' =>
          have hv' := evalCoreExpr_det he hAok; subst hv'
          simp [hres]
  | .binOp op l r, aenv, av, hEnv, habs => by
    cases op with
    | and =>
      simp only [absEvalExpr] at habs
      cases hl : absEvalExpr ctx aenv l with
      | none => rw [hl] at habs; cases habs
      | some lav =>
        rw [hl] at habs
        cases lav with
        | aInt _ _ => cases habs
        | aF32 => cases habs
        | aBool lb? =>
          have hL := absEvalExpr_sound ctx env hCall l aenv (.aBool lb?) hEnv hl
          apply exprEvalOK_and hEnv hL
          · intro hF; subst hF; simp only [Option.some.injEq] at habs; exact habs.symm
          · intro hN; subst hN; simp only at habs
            cases hr1 : refineEnvBool aenv l true with
            | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
            | reachable aT =>
              simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aT r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                  | some rb0 =>
                    cases rb0 with
                    | false => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                    | true => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
          · intro aT hneF hEqT hRefT hSatT
            cases lb? with
            | some b0 =>
              cases b0 with
              | false => exact absurd rfl hneF
              | true =>
                have haTeq := hEqT rfl; subst haTeq; simp only at habs
                cases hr2 : absEvalExpr ctx aT r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    simp only [Option.some.injEq] at habs; subst habs
                    exact ⟨rb?, absEvalExpr_sound ctx env hCall r aT (.aBool rb?) hEnv hr2,
                           (fun _ => rfl), (fun h => by cases h)⟩
            | none =>
              have hr1 := hRefT rfl; simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aT r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  have hR := absEvalExpr_sound ctx env hCall r aT (.aBool rb?) hSatT hr2
                  refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact habs.symm
                  | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
    | or =>
      simp only [absEvalExpr] at habs
      cases hl : absEvalExpr ctx aenv l with
      | none => rw [hl] at habs; cases habs
      | some lav =>
        rw [hl] at habs
        cases lav with
        | aInt _ _ => cases habs
        | aF32 => cases habs
        | aBool lb? =>
          have hL := absEvalExpr_sound ctx env hCall l aenv (.aBool lb?) hEnv hl
          apply exprEvalOK_or hEnv hL
          · intro hT; subst hT; simp only [Option.some.injEq] at habs; exact habs.symm
          · intro hN; subst hN; simp only at habs
            cases hr1 : refineEnvBool aenv l false with
            | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
            | reachable aF =>
              simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aF r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                  | some rb0 =>
                    cases rb0 with
                    | true => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                    | false => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
          · intro aF hneT hEqF hRefF hSatF
            cases lb? with
            | some b0 =>
              cases b0 with
              | true => exact absurd rfl hneT
              | false =>
                have haFeq := hEqF rfl; subst haFeq; simp only at habs
                cases hr2 : absEvalExpr ctx aF r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    simp only [Option.some.injEq] at habs; subst habs
                    exact ⟨rb?, absEvalExpr_sound ctx env hCall r aF (.aBool rb?) hEnv hr2,
                           (fun _ => rfl), (fun h => by cases h)⟩
            | none =>
              have hr1 := hRefF rfl; simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aF r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  have hR := absEvalExpr_sound ctx env hCall r aF (.aBool rb?) hSatF hr2
                  refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact habs.symm
                  | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
    | implies =>
      simp only [absEvalExpr] at habs
      cases hl : absEvalExpr ctx aenv l with
      | none => rw [hl] at habs; cases habs
      | some lav =>
        rw [hl] at habs
        cases lav with
        | aInt _ _ => cases habs
        | aF32 => cases habs
        | aBool lb? =>
          have hL := absEvalExpr_sound ctx env hCall l aenv (.aBool lb?) hEnv hl
          apply exprEvalOK_implies hEnv hL
          · intro hF; subst hF; simp only [Option.some.injEq] at habs; exact habs.symm
          · intro hN; subst hN; simp only at habs
            cases hr1 : refineEnvBool aenv l true with
            | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
            | reachable aT =>
              simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aT r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                  | some rb0 =>
                    cases rb0 with
                    | true => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                    | false => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
          · intro aT hneF hEqT hRefT hSatT
            cases lb? with
            | some b0 =>
              cases b0 with
              | false => exact absurd rfl hneF
              | true =>
                have haTeq := hEqT rfl; subst haTeq; simp only at habs
                cases hr2 : absEvalExpr ctx aT r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    simp only [Option.some.injEq] at habs; subst habs
                    exact ⟨rb?, absEvalExpr_sound ctx env hCall r aT (.aBool rb?) hEnv hr2,
                           (fun _ => rfl), (fun h => by cases h)⟩
            | none =>
              have hr1 := hRefT rfl; simp only [hr1] at habs
              cases hr2 : absEvalExpr ctx aT r with
              | none => rw [hr2] at habs; cases habs
              | some rav =>
                rw [hr2] at habs
                cases rav with
                | aInt _ _ => cases habs
                | aF32 => cases habs
                | aBool rb? =>
                  have hR := absEvalExpr_sound ctx env hCall r aT (.aBool rb?) hSatT hr2
                  refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                  cases rb? with
                  | none => simp only [Option.some.injEq] at habs; exact habs.symm
                  | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
    | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
    | eq | ne | lt | le | gt | ge =>
      simp only [absEvalExpr] at habs
      cases hl : absEvalExpr ctx aenv l with
      | none => cases hr : absEvalExpr ctx aenv r <;> simp [hl, hr] at habs
      | some lav =>
        cases hr : absEvalExpr ctx aenv r with
        | none => simp [hl, hr] at habs
        | some rav =>
          simp only [hl, hr] at habs
          exact exprEvalOK_binOp_strict ⟨(by intro hc; cases hc), (by intro hc; cases hc), (by intro hc; cases hc)⟩
            (absEvalExpr_sound ctx env hCall l aenv lav hEnv hl)
            (absEvalExpr_sound ctx env hCall r aenv rav hEnv hr)
            habs
  | .call calleeName args, aenv, av, hEnv, habs => by
    simp only [absEvalExpr] at habs
    cases hea : absEvalArgs ctx aenv args with
    | none => cases hlk : lookupCoreFn ctx.prog calleeName <;> simp [hea, hlk] at habs
    | some argAbs =>
      cases hlk : lookupCoreFn ctx.prog calleeName with
      | none => simp [hea, hlk] at habs
      | some callee =>
        simp only [hea, hlk] at habs
        cases hbpA : bindParamAenv callee.params argAbs with
        | none => rw [hbpA] at habs; cases habs
        | some calleeAenv =>
          rw [hbpA] at habs
          rcases absEvalArgs_sound ctx env hCall args aenv argAbs hEnv hea with ⟨hArgsNT, fA, argVals, hArgsOk, hArgsSat⟩
          rcases bindParamAenv_sound hArgsSat hbpA with ⟨calleeEnv, hbpC, hCalleeSat⟩
          rcases lookupCoreFn_mem hlk with ⟨hMem, hNm⟩
          dsimp only at habs
          by_cases hlt : decide (rankOf ctx.ranks calleeName < ctx.callerRank) = true
          · have hlt' : rankOf ctx.ranks calleeName < ctx.callerRank := of_decide_eq_true hlt
            have hLowSub : LowerRankOK ctx.prog ctx.ranks (rankOf ctx.ranks calleeName) :=
              fun f hf hr => hCall.1 f hf (Nat.lt_trans hr hlt')
            simp only [hlt, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at habs
            cases hrc : callee.requiresClause with
            | none =>
              simp only [hrc, ↓reduceIte, Option.some.injEq] at habs; subst habs
              have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                rw [hrc]; trivial
              rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
              have hCallOK := (hCall.1 callee hMem (by rw [hNm]; exact hlt') argVals calleeEnv hbpC).2 hReqHolds
              exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
            | some req =>
              simp only [hrc] at habs
              by_cases hrok : (absEvalClauseExpr { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv clauseFuel req == some (.aBool (some true))) = true
              · simp only [hrok, ↓reduceIte, Option.some.injEq] at habs; subst habs
                have hrok' := absValOpt_beq_true_eq hrok
                have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                  rw [hrc]
                  exact absEvalClauseExpr_sound ctx.prog ctx.ranks clauseFuel { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv calleeEnv req (.aBool (some true)) rfl rfl hLowSub hCalleeSat hrok'
                rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
                have hCallOK := (hCall.1 callee hMem (by rw [hNm]; exact hlt') argVals calleeEnv hbpC).2 hReqHolds
                exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
              · simp only [hrok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at habs
            by_cases hsame : ((!ctx.inClause) && (rankOf ctx.ranks calleeName == ctx.callerRank)) = true
            · simp only [hsame, ↓reduceIte] at habs
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsame
              rcases hsame with ⟨hNotClause, hRankEq⟩
              by_cases hdec : checkSameRankDecreases ctx aenv callee args calleeAenv = true
              · simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at habs
                have hLowSub : LowerRankOK ctx.prog ctx.ranks (rankOf ctx.ranks calleeName) := by
                  rw [hRankEq]; exact hCall.1
                cases hrc : callee.requiresClause with
                | none =>
                  simp only [hrc, ↓reduceIte, Option.some.injEq] at habs; subst habs
                  have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                    rw [hrc]; trivial
                  rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
                  have hCallOK := hCall.2 aenv calleeName args argVals callee calleeAenv calleeEnv
                    hEnv hlk hRankEq hNotClause ⟨fA, hArgsOk⟩ hbpC hCalleeSat hdec hReqHolds
                  exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
                | some req =>
                  simp only [hrc] at habs
                  by_cases hrok : (absEvalClauseExpr { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv clauseFuel req == some (.aBool (some true))) = true
                  · simp only [hrok, ↓reduceIte, Option.some.injEq] at habs; subst habs
                    have hrok' := absValOpt_beq_true_eq hrok
                    have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                      rw [hrc]
                      exact absEvalClauseExpr_sound ctx.prog ctx.ranks clauseFuel { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv calleeEnv req (.aBool (some true)) rfl rfl hLowSub hCalleeSat hrok'
                    rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
                    have hCallOK := hCall.2 aenv calleeName args argVals callee calleeAenv calleeEnv
                      hEnv hlk hRankEq hNotClause ⟨fA, hArgsOk⟩ hbpC hCalleeSat hdec hReqHolds
                    exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
                  · simp only [hrok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
              · simp only [hdec, Bool.not_false, ↓reduceIte] at habs; cases habs
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at habs; cases habs

theorem absEvalArgs_sound (ctx : VerifyCtx) (env : CoreEnv) (hCall : ExprCallHyp ctx env) :
    ∀ (args : List CoreExpr) (aenv : AbsEnv) (argAbs : List AbsVal),
      envSatisfiesAbs env aenv →
      absEvalArgs ctx aenv args = some argAbs →
      (∀ fuel, evalCoreArgs ctx.prog fuel env args ≠ .trap) ∧
      (∃ fA vs, evalCoreArgs ctx.prog fA env args = .ok vs ∧ valsSatisfyAbs vs argAbs)
  | [], _, argAbs, _, habs => by
    simp only [absEvalArgs, Option.some.injEq] at habs; subst habs
    exact ⟨fun f => by cases f <;> simp [evalCoreArgs], ⟨1, [], rfl, trivial⟩⟩
  | a :: rest, aenv, argAbs, hEnv, habs => by
    simp only [absEvalArgs] at habs
    cases ha : absEvalExpr ctx aenv a with
    | none => cases hrest : absEvalArgs ctx aenv rest <;> simp [ha, hrest] at habs
    | some av0 =>
      cases hrest : absEvalArgs ctx aenv rest with
      | none => simp [ha, hrest] at habs
      | some avs0 =>
        simp only [ha, hrest, Option.some.injEq] at habs; subst habs
        rcases absEvalExpr_sound ctx env hCall a aenv av0 hEnv ha with ⟨hAnt, f1, v1, h1ok, h1sat⟩
        rcases absEvalArgs_sound ctx env hCall rest aenv avs0 hEnv hrest with ⟨hRnt, f2, vs2, h2ok, h2sat⟩
        refine ⟨?_, ⟨max f1 f2 + 1, v1 :: vs2, ?_, ⟨h1sat, h2sat⟩⟩⟩
        · intro fuel
          cases fuel with
          | zero => intro hc; cases hc
          | succ f =>
            simp only [evalCoreArgs]
            cases he1 : evalCoreExpr ctx.prog f env a with
            | trap => exact absurd he1 (hAnt f)
            | outOfFuel => intro hc; cases hc
            | ok _ =>
              cases he2 : evalCoreArgs ctx.prog f env rest with
              | trap => exact absurd he2 (hRnt f)
              | outOfFuel => intro hc; cases hc
              | ok _ => intro hc; cases hc
        · have m1 := (evalCoreAll_fuel_mono ctx.prog f1).1 env a (max f1 f2) (Nat.le_max_left ..) |>.1 v1 h1ok
          have m2 := (evalCoreAll_fuel_mono ctx.prog f2).2.2.1 env rest (max f1 f2) (Nat.le_max_right ..) |>.1 vs2 h2ok
          simp [evalCoreArgs, m1, m2]
end

/-- Statement evaluation soundness predicate matching `StmtAbsRes`. -/
def StmtEvalOK (prog : WrelaCore) (env : CoreEnv) (s : CoreStmt) (res : StmtAbsRes) : Prop :=
  (∀ fuel, evalCoreStmt prog fuel env s ≠ .trap) ∧
  ((∃ fuel env', evalCoreStmt prog fuel env s = .cont env' ∧
      match res.contEnv? with | some ce => envSatisfiesAbs env' ce | none => False) ∨
   (∃ fuel v, evalCoreStmt prog fuel env s = .ret v ∧
      match res.retVal? with | some rv => valSatisfiesAbs v rv | none => False))

def StmtsEvalOK (prog : WrelaCore) (env : CoreEnv) (ss : List CoreStmt) (res : StmtAbsRes) : Prop :=
  (∀ fuel, evalCoreStmts prog fuel env ss ≠ .trap) ∧
  ((∃ fuel env', evalCoreStmts prog fuel env ss = .cont env' ∧
      match res.contEnv? with | some ce => envSatisfiesAbs env' ce | none => False) ∨
   (∃ fuel v, evalCoreStmts prog fuel env ss = .ret v ∧
      match res.retVal? with | some rv => valSatisfiesAbs v rv | none => False))

/-- `ExprCallHyp` holds for ALL environments preserving `ctx.callerDecVar` (if any). -/
def BodyCallHyp (ctx : VerifyCtx) (paramEnv : CoreEnv) : Prop :=
  ∀ env, (∀ base, ctx.callerDecVar = some base → envLookup env base = envLookup paramEnv base) →
    ExprCallHyp ctx env

private theorem stmtEval_det {prog : WrelaCore} {f1 f2 : Nat} {env : CoreEnv} {s : CoreStmt} :
    (∀ e1 e2, evalCoreStmt prog f1 env s = .cont e1 → evalCoreStmt prog f2 env s = .cont e2 → e1 = e2) ∧
    (∀ e1 v2, evalCoreStmt prog f1 env s = .cont e1 → evalCoreStmt prog f2 env s = .ret v2 → False) ∧
    (∀ v1 v2, evalCoreStmt prog f1 env s = .ret v1 → evalCoreStmt prog f2 env s = .ret v2 → v1 = v2) := by
  refine ⟨fun e1 e2 h1 h2 => ?_, fun e1 v2 h1 h2 => ?_, fun v1 v2 h1 h2 => ?_⟩
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.1 env s (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.1 env s (max f1 f2) (Nat.le_max_right ..) |>.1 e2 h2
    rw [m1] at m2; cases m2; rfl
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.1 env s (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.1 env s (max f1 f2) (Nat.le_max_right ..) |>.2.1 v2 h2
    rw [m1] at m2; cases m2
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.1 env s (max f1 f2) (Nat.le_max_left ..) |>.2.1 v1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.1 env s (max f1 f2) (Nat.le_max_right ..) |>.2.1 v2 h2
    rw [m1] at m2; cases m2; rfl

private theorem stmtsEval_det {prog : WrelaCore} {f1 f2 : Nat} {env : CoreEnv} {ss : List CoreStmt} :
    (∀ e1 e2, evalCoreStmts prog f1 env ss = .cont e1 → evalCoreStmts prog f2 env ss = .cont e2 → e1 = e2) ∧
    (∀ e1 v2, evalCoreStmts prog f1 env ss = .cont e1 → evalCoreStmts prog f2 env ss = .ret v2 → False) ∧
    (∀ v1 v2, evalCoreStmts prog f1 env ss = .ret v1 → evalCoreStmts prog f2 env ss = .ret v2 → v1 = v2) := by
  refine ⟨fun e1 e2 h1 h2 => ?_, fun e1 v2 h1 h2 => ?_, fun v1 v2 h1 h2 => ?_⟩
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.2 env ss (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.2 env ss (max f1 f2) (Nat.le_max_right ..) |>.1 e2 h2
    rw [m1] at m2; cases m2; rfl
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.2 env ss (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.2 env ss (max f1 f2) (Nat.le_max_right ..) |>.2.1 v2 h2
    rw [m1] at m2; cases m2
  · have m1 := (evalCoreAll_fuel_mono prog f1).2.2.2.2 env ss (max f1 f2) (Nat.le_max_left ..) |>.2.1 v1 h1
    have m2 := (evalCoreAll_fuel_mono prog f2).2.2.2.2 env ss (max f1 f2) (Nat.le_max_right ..) |>.2.1 v2 h2
    rw [m1] at m2; cases m2; rfl

private theorem joinOptEnv_left {env : CoreEnv} {e1 e2 ce : Option AbsEnv}
    (h1 : match e1 with | some a => envSatisfiesAbs env a | none => False)
    (hj : joinOptEnv e1 e2 = some ce) :
    match ce with | some a => envSatisfiesAbs env a | none => False := by
  cases e1 with
  | none => cases h1
  | some a1 =>
    cases e2 with
    | none => simp [joinOptEnv] at hj; subst hj; exact h1
    | some a2 =>
      simp only [joinOptEnv] at hj
      cases hj' : absEnvJoin a1 a2 with
      | none => rw [hj'] at hj; cases hj
      | some aj => rw [hj'] at hj; simp only [Option.some.injEq] at hj; subst hj; exact envSatisfiesAbs_join_left h1 hj'

private theorem joinOptEnv_right {env : CoreEnv} {e1 e2 ce : Option AbsEnv}
    (h2 : match e2 with | some a => envSatisfiesAbs env a | none => False)
    (hj : joinOptEnv e1 e2 = some ce) :
    match ce with | some a => envSatisfiesAbs env a | none => False := by
  cases e2 with
  | none => cases h2
  | some a2 =>
    cases e1 with
    | none => simp [joinOptEnv] at hj; subst hj; exact h2
    | some a1 =>
      simp only [joinOptEnv] at hj
      cases hj' : absEnvJoin a1 a2 with
      | none => rw [hj'] at hj; cases hj
      | some aj => rw [hj'] at hj; simp only [Option.some.injEq] at hj; subst hj; exact envSatisfiesAbs_join_right h2 hj'

private theorem joinOptVal_left {v : CoreVal} {v1 v2 rv : Option AbsVal}
    (h1 : match v1 with | some a => valSatisfiesAbs v a | none => False)
    (hj : joinOptVal v1 v2 = some rv) :
    match rv with | some a => valSatisfiesAbs v a | none => False := by
  cases v1 with
  | none => cases h1
  | some a1 =>
    cases v2 with
    | none => simp [joinOptVal] at hj; subst hj; exact h1
    | some a2 =>
      simp only [joinOptVal] at hj
      cases hj' : absValJoin a1 a2 with
      | none => rw [hj'] at hj; cases hj
      | some aj => rw [hj'] at hj; simp only [Option.some.injEq] at hj; subst hj; exact valSatisfiesAbs_join_left h1 hj'

private theorem joinOptVal_right {v : CoreVal} {v1 v2 rv : Option AbsVal}
    (h2 : match v2 with | some a => valSatisfiesAbs v a | none => False)
    (hj : joinOptVal v1 v2 = some rv) :
    match rv with | some a => valSatisfiesAbs v a | none => False := by
  cases v2 with
  | none => cases h2
  | some a2 =>
    cases v1 with
    | none => simp [joinOptVal] at hj; subst hj; exact h2
    | some a1 =>
      simp only [joinOptVal] at hj
      cases hj' : absValJoin a1 a2 with
      | none => rw [hj'] at hj; cases hj
      | some aj => rw [hj'] at hj; simp only [Option.some.injEq] at hj; subst hj; exact valSatisfiesAbs_join_right h2 hj'

private theorem combineBranchRes_left {r1 : StmtAbsRes} {r2? : Option StmtAbsRes} {res : StmtAbsRes}
    (hc : combineBranchRes (some r1) r2? = some res) :
    (∀ env, (match r1.contEnv? with | some a => envSatisfiesAbs env a | none => False) →
            (match res.contEnv? with | some a => envSatisfiesAbs env a | none => False)) ∧
    (∀ v, (match r1.retVal? with | some a => valSatisfiesAbs v a | none => False) →
          (match res.retVal? with | some a => valSatisfiesAbs v a | none => False)) := by
  cases r2? with
  | none => simp [combineBranchRes] at hc; subst hc; exact ⟨fun _ h => h, fun _ h => h⟩
  | some r2 =>
    simp only [combineBranchRes] at hc
    cases hje : joinOptEnv r1.contEnv? r2.contEnv? with
    | none => cases hjv : joinOptVal r1.retVal? r2.retVal? <;> simp [hje, hjv] at hc
    | some ce =>
      cases hjv : joinOptVal r1.retVal? r2.retVal? with
      | none => simp [hje, hjv] at hc
      | some rv =>
        simp only [hje, hjv, Option.some.injEq] at hc; subst hc
        exact ⟨fun _ h => by have := joinOptEnv_left h hje; cases ce <;> exact this,
               fun _ h => by have := joinOptVal_left h hjv; cases rv <;> exact this⟩

private theorem combineBranchRes_right {r1? : Option StmtAbsRes} {r2 : StmtAbsRes} {res : StmtAbsRes}
    (hc : combineBranchRes r1? (some r2) = some res) :
    (∀ env, (match r2.contEnv? with | some a => envSatisfiesAbs env a | none => False) →
            (match res.contEnv? with | some a => envSatisfiesAbs env a | none => False)) ∧
    (∀ v, (match r2.retVal? with | some a => valSatisfiesAbs v a | none => False) →
          (match res.retVal? with | some a => valSatisfiesAbs v a | none => False)) := by
  cases r1? with
  | none => simp [combineBranchRes] at hc; subst hc; exact ⟨fun _ h => h, fun _ h => h⟩
  | some r1 =>
    simp only [combineBranchRes] at hc
    cases hje : joinOptEnv r1.contEnv? r2.contEnv? with
    | none => cases hjv : joinOptVal r1.retVal? r2.retVal? <;> simp [hje, hjv] at hc
    | some ce =>
      cases hjv : joinOptVal r1.retVal? r2.retVal? with
      | none => simp [hje, hjv] at hc
      | some rv =>
        simp only [hje, hjv, Option.some.injEq] at hc; subst hc
        exact ⟨fun _ h => by have := joinOptEnv_right h hje; cases ce <;> exact this,
               fun _ h => by have := joinOptVal_right h hjv; cases rv <;> exact this⟩

mutual
/-- Soundness of `absEvalStmt` (including `whileStmt` strong-induction termination!). -/
theorem absEvalStmt_sound (ctx : VerifyCtx) (retTy : CoreTy) (paramEnv : CoreEnv)
    (hBodyCall : BodyCallHyp ctx paramEnv) :
    ∀ (s : CoreStmt) (aenv : AbsEnv) (env : CoreEnv) (res : StmtAbsRes),
      (∀ base, ctx.callerDecVar = some base → stmtModifiesVar base s = false) →
      (∀ base, ctx.callerDecVar = some base → envLookup env base = envLookup paramEnv base) →
      envSatisfiesAbs env aenv →
      absEvalStmt ctx retTy aenv s = some res →
      StmtEvalOK ctx.prog env s res
  | .letBind nm rhs, aenv, env, res, _, hBaseEq, hEnv, habs => by
    simp only [absEvalStmt] at habs
    cases hr : absEvalExpr ctx aenv rhs with
    | none => rw [hr] at habs; cases habs
    | some rv =>
      rw [hr] at habs; simp only [Option.some.injEq] at habs; subst habs
      rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) rhs aenv rv hEnv hr with ⟨hRnt, fR, vR, hRok, hRsat⟩
      refine ⟨?_, Or.inl ⟨fR + 1, envBind env nm vR, by simp [evalCoreStmt, hRok], ⟨rfl, hRsat, hEnv⟩⟩⟩
      intro fuel
      cases fuel with
      | zero => intro hc; cases hc
      | succ f =>
        simp only [evalCoreStmt]
        cases he : evalCoreExpr ctx.prog f env rhs with
        | trap => exact absurd he (hRnt f)
        | outOfFuel => intro hc; cases hc
        | ok _ => intro hc; cases hc
  | .assign nm rhs, aenv, env, res, _, hBaseEq, hEnv, habs => by
    simp only [absEvalStmt] at habs
    cases hlk : absEnvLookup aenv nm with
    | none => cases hr : absEvalExpr ctx aenv rhs <;> simp [hlk, hr] at habs
    | some oldV =>
      cases hr : absEvalExpr ctx aenv rhs with
      | none => simp [hlk, hr] at habs
      | some rv =>
        simp only [hlk, hr] at habs
        by_cases hty : (tyOfAbsVal oldV == tyOfAbsVal rv) = true
        · simp only [hty, ↓reduceIte] at habs
          cases hu : absEnvUpdate aenv nm rv with
          | none => rw [hu] at habs; cases habs
          | some aenv' =>
            rw [hu] at habs; simp only [Option.some.injEq] at habs; subst habs
            rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) rhs aenv rv hEnv hr with ⟨hRnt, fR, vR, hRok, hRsat⟩
            rcases envSatisfiesAbs_update hEnv hRsat hu with ⟨env', hupd, hSat'⟩
            refine ⟨?_, Or.inl ⟨fR + 1, env', by simp [evalCoreStmt, hRok, hupd], hSat'⟩⟩
            intro fuel
            cases fuel with
            | zero => intro hc; cases hc
            | succ f =>
              simp only [evalCoreStmt]
              cases he : evalCoreExpr ctx.prog f env rhs with
              | trap => exact absurd he (hRnt f)
              | outOfFuel => intro hc; cases hc
              | ok v' =>
                have hv' := evalCoreExpr_det he hRok; subst hv'
                simp [hupd]
        · simp only [hty, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | .ret val, aenv, env, res, _, hBaseEq, hEnv, habs => by
    simp only [absEvalStmt] at habs
    cases hr : absEvalExpr ctx aenv val with
    | none => rw [hr] at habs; cases habs
    | some rv =>
      rw [hr] at habs
      by_cases hok : (tyOfAbsVal rv == retTy && absValWellFormed rv) = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
        rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) val aenv rv hEnv hr with ⟨hVnt, fV, vV, hVok, hVsat⟩
        refine ⟨?_, Or.inr ⟨fV + 1, vV, by simp [evalCoreStmt, hVok], hVsat⟩⟩
        intro fuel
        cases fuel with
        | zero => intro hc; cases hc
        | succ f =>
          simp only [evalCoreStmt]
          cases he : evalCoreExpr ctx.prog f env val with
          | trap => exact absurd he (hVnt f)
          | outOfFuel => intro hc; cases hc
          | ok _ => intro hc; cases hc
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | .ifStmt cond tb eb, aenv, env, res, hNoMod, hBaseEq, hEnv, habs => by
    simp only [absEvalStmt] at habs
    cases hc : absEvalExpr ctx aenv cond with
    | none => rw [hc] at habs; cases habs
    | some cv =>
      rw [hc] at habs
      cases cv with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool cb =>
        rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) cond aenv (.aBool cb) hEnv hc with ⟨hCnt, fC, vC, hCok, hCsat⟩
        cases vC with
        | vInt _ => cases cb <;> cases hCsat
        | vF32 _ => cases cb <;> cases hCsat
        | vBool b =>
          dsimp only at habs
          split at habs
          · rename_i rt? re? hThenDef hElseDef
            cases b with
            | true =>
              have hneF : (cb == some false) = false := by
                cases cb with
                | none => rfl
                | some b0 => simp only [valSatisfiesAbs] at hCsat; subst hCsat; rfl
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hThenDef
              have href := refineEnvBool_sound ctx.prog cond fC env aenv true hEnv hCok
              cases hrT : refineEnvBool aenv cond true with
              | unreachable => rw [hrT] at href; exact False.elim href
              | reachable aT =>
                rw [hrT] at href; simp only [hrT] at hThenDef
                cases htb : absEvalStmts ctx retTy aT tb with
                | none => rw [htb] at hThenDef; cases hThenDef
                | some rt =>
                  rw [htb] at hThenDef; simp only [Option.some.injEq] at hThenDef; subst hThenDef
                  have hNoModT : ∀ base, ctx.callerDecVar = some base → stmtsModifyVar base tb = false := by
                    intro base hb
                    have hm := hNoMod base hb
                    simp only [stmtModifiesVar, Bool.or_eq_false_iff] at hm; exact hm.1
                  rcases absEvalStmts_sound ctx retTy paramEnv hBodyCall tb aT env rt hNoModT hBaseEq href htb with ⟨hTnt, hTterm⟩
                  rcases combineBranchRes_left habs with ⟨hCmbE, hCmbV⟩
                  refine ⟨?_, ?_⟩
                  · intro fuel
                    cases fuel with
                    | zero => intro h; cases h
                    | succ f =>
                      simp only [evalCoreStmt]
                      cases hce : evalCoreExpr ctx.prog f env cond with
                      | trap => exact absurd hce (hCnt f)
                      | outOfFuel => intro h; cases h
                      | ok cv' =>
                        have hcv' := evalCoreExpr_det hce hCok; subst hcv'
                        cases hbe : evalCoreStmts ctx.prog f env tb with
                        | trap => exact absurd hbe (hTnt f)
                        | outOfFuel => intro h; cases h
                        | cont _ => intro h; cases h
                        | ret _ => intro h; cases h
                  · rcases hTterm with ⟨fB, e', hBok, hEsat⟩ | ⟨fB, v', hBok, hVsat⟩
                    · have hmC := (evalCoreAll_fuel_mono ctx.prog fC).1 env cond (max fC fB) (Nat.le_max_left ..) |>.1 (.vBool true) hCok
                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB).2.2.2.2 env tb (max fC fB) (Nat.le_max_right ..) |>.1 e' hBok
                      refine Or.inl ⟨max fC fB + 1, restoreScope env.length e', by simp [evalCoreStmt, hmC, hmB], ?_⟩
                      apply hCmbE
                      cases hce : rt.contEnv? with
                      | none => rw [hce] at hEsat; cases hEsat
                      | some ce =>
                        rw [hce] at hEsat
                        simp only [Option.map_some]
                        rw [envSatisfiesAbs_length hEnv]
                        exact envSatisfiesAbs_restore aenv.length hEsat
                    · have hmC := (evalCoreAll_fuel_mono ctx.prog fC).1 env cond (max fC fB) (Nat.le_max_left ..) |>.1 (.vBool true) hCok
                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB).2.2.2.2 env tb (max fC fB) (Nat.le_max_right ..) |>.2.1 v' hBok
                      exact Or.inr ⟨max fC fB + 1, v', by simp [evalCoreStmt, hmC, hmB], hCmbV v' hVsat⟩
            | false =>
              have hneT : (cb == some true) = false := by
                cases cb with
                | none => rfl
                | some b0 => simp only [valSatisfiesAbs] at hCsat; subst hCsat; rfl
              simp only [hneT, Bool.false_eq_true, ↓reduceIte] at hElseDef
              have href := refineEnvBool_sound ctx.prog cond fC env aenv false hEnv hCok
              cases hrE : refineEnvBool aenv cond false with
              | unreachable => rw [hrE] at href; exact False.elim href
              | reachable aE =>
                rw [hrE] at href; simp only [hrE] at hElseDef
                cases heb : absEvalStmts ctx retTy aE eb with
                | none => rw [heb] at hElseDef; cases hElseDef
                | some re =>
                  rw [heb] at hElseDef; simp only [Option.some.injEq] at hElseDef; subst hElseDef
                  have hNoModE : ∀ base, ctx.callerDecVar = some base → stmtsModifyVar base eb = false := by
                    intro base hb
                    have hm := hNoMod base hb
                    simp only [stmtModifiesVar, Bool.or_eq_false_iff] at hm; exact hm.2
                  rcases absEvalStmts_sound ctx retTy paramEnv hBodyCall eb aE env re hNoModE hBaseEq href heb with ⟨hEnt, hEterm⟩
                  rcases combineBranchRes_right habs with ⟨hCmbE, hCmbV⟩
                  refine ⟨?_, ?_⟩
                  · intro fuel
                    cases fuel with
                    | zero => intro h; cases h
                    | succ f =>
                      simp only [evalCoreStmt]
                      cases hce : evalCoreExpr ctx.prog f env cond with
                      | trap => exact absurd hce (hCnt f)
                      | outOfFuel => intro h; cases h
                      | ok cv' =>
                        have hcv' := evalCoreExpr_det hce hCok; subst hcv'
                        cases hbe : evalCoreStmts ctx.prog f env eb with
                        | trap => exact absurd hbe (hEnt f)
                        | outOfFuel => intro h; cases h
                        | cont _ => intro h; cases h
                        | ret _ => intro h; cases h
                  · rcases hEterm with ⟨fB, e', hBok, hEsat⟩ | ⟨fB, v', hBok, hVsat⟩
                    · have hmC := (evalCoreAll_fuel_mono ctx.prog fC).1 env cond (max fC fB) (Nat.le_max_left ..) |>.1 (.vBool false) hCok
                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB).2.2.2.2 env eb (max fC fB) (Nat.le_max_right ..) |>.1 e' hBok
                      refine Or.inl ⟨max fC fB + 1, restoreScope env.length e', by simp [evalCoreStmt, hmC, hmB], ?_⟩
                      apply hCmbE
                      cases hce : re.contEnv? with
                      | none => rw [hce] at hEsat; cases hEsat
                      | some ce =>
                        rw [hce] at hEsat
                        simp only [Option.map_some]
                        rw [envSatisfiesAbs_length hEnv]
                        exact envSatisfiesAbs_restore aenv.length hEsat
                    · have hmC := (evalCoreAll_fuel_mono ctx.prog fC).1 env cond (max fC fB) (Nat.le_max_left ..) |>.1 (.vBool false) hCok
                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB).2.2.2.2 env eb (max fC fB) (Nat.le_max_right ..) |>.2.1 v' hBok
                      exact Or.inr ⟨max fC fB + 1, v', by simp [evalCoreStmt, hmC, hmB], hCmbV v' hVsat⟩
          · cases habs
          · cases habs
          · cases habs
  | .whileStmt cond inv? body, aenv, env, res, hNoMod, hBaseEq, hEnv, habs => by
    simp only [absEvalStmt] at habs
    have hNoModB : ∀ base, ctx.callerDecVar = some base → stmtsModifyVar base body = false := by
      intro base hb; exact hNoMod base hb
    have hInvOk : ∀ ie, inv? = some ie → absEvalExpr ctx aenv ie = some (AbsVal.aBool (some true)) := by
      intro ie hie; rw [hie] at habs
      by_cases hk : (absEvalExpr ctx aenv ie == some (AbsVal.aBool (some true))) = true
      · exact absValOpt_beq_true_eq hk
      · simp [hk] at habs
    have habs' : (match absEvalExpr ctx aenv cond with
        | some (AbsVal.aBool cb) =>
          if cb == some false then some { contEnv? := some aenv, retVal? := none }
          else
            match (match refineEnvBool aenv cond true with
              | .unreachable => some (none, false)
              | .reachable bodyIn =>
                match absEvalStmts ctx retTy bodyIn body with
                | none => none
                | some br =>
                  match br.contEnv? with
                  | none => some (br.retVal?, false)
                  | some bOut =>
                    if absEnvLe (absEnvRestore aenv.length bOut) aenv && (findLoopVariant aenv body).isSome then
                      some (br.retVal?, true)
                    else none) with
            | none => none
            | some (bRet?, bodyCanCont) =>
              if cb == some true then
                if bodyCanCont then none else some { contEnv? := none, retVal? := bRet? }
              else
                match refineEnvBool aenv cond false with
                | .unreachable =>
                  if bodyCanCont then none else some { contEnv? := none, retVal? := bRet? }
                | .reachable exitAenv =>
                  some { contEnv? := some exitAenv, retVal? := bRet? }
        | some (AbsVal.aInt _ _) | some AbsVal.aF32 | none => none) = some res := by
      cases hi : inv? with
      | none => rw [hi] at habs; exact habs
      | some ie =>
        have h1 := hInvOk ie hi
        simp only [hi] at habs; rw [h1] at habs; exact habs
    clear habs
    have habs := habs'; clear habs'
    cases hc : absEvalExpr ctx aenv cond with
    | none => rw [hc] at habs; cases habs
    | some cv =>
      rw [hc] at habs
      cases cv with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool cb =>
        have hInvEval : ∀ e0, envSatisfiesAbs e0 aenv →
            (∀ base, ctx.callerDecVar = some base → envLookup e0 base = envLookup paramEnv base) →
            (∀ f, evalCoreReqOpt ctx.prog f e0 inv? ≠ .trap) ∧
            (∃ fI, evalCoreReqOpt ctx.prog fI e0 inv? = .ok ()) := by
          intro e0 he0 hbe0
          have hAll := @evalCoreReqOpt_ok_of_true ctx.prog e0 inv? (by
            cases hi : inv? with
            | none => trivial
            | some ie => exact absEvalExpr_sound ctx e0 (hBodyCall e0 hbe0) ie aenv (.aBool (some true)) he0 (hInvOk ie hi))
          exact ⟨hAll.1, hAll.2.1⟩
        -- Fast path: `cb == some false` (loop runs 0 iterations)
        by_cases hcbF : (cb == some false) = true
        · simp only [hcbF, ↓reduceIte, Option.some.injEq] at habs; subst habs
          have hcbEq : cb = some false := beq_iff_eq.mp hcbF; subst hcbEq
          rcases hInvEval env hEnv hBaseEq with ⟨hInt, fI, hIok⟩
          rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) cond aenv (.aBool (some false)) hEnv hc with ⟨hCnt, fC, vC, hCok, hCsat⟩
          cases vC with
          | vInt _ => cases hCsat
          | vF32 _ => cases hCsat
          | vBool b =>
            simp only [valSatisfiesAbs] at hCsat; subst hCsat
            have hmI := (evalCoreAll_fuel_mono ctx.prog fI).2.1 env inv? (max fI fC) (Nat.le_max_left ..) |>.1 () hIok
            have hmC := (evalCoreAll_fuel_mono ctx.prog fC).1 env cond (max fI fC) (Nat.le_max_right ..) |>.1 (.vBool false) hCok
            refine ⟨?_, Or.inl ⟨max fI fC + 1, env, by simp [evalCoreStmt, hmI, hmC], hEnv⟩⟩
            intro fuel
            cases fuel with
            | zero => intro h; cases h
            | succ f =>
              simp only [evalCoreStmt]
              cases hi' : evalCoreReqOpt ctx.prog f env inv? with
              | trap => exact absurd hi' (hInt f)
              | outOfFuel => intro h; cases h
              | ok u =>
                cases u
                cases hc' : evalCoreExpr ctx.prog f env cond with
                | trap => exact absurd hc' (hCnt f)
                | outOfFuel => intro h; cases h
                | ok cv' =>
                  have hcv' := evalCoreExpr_det hc' hCok; subst hcv'
                  intro h; cases h
        · -- General loop path
          simp only [hcbF, Bool.false_eq_true, ↓reduceIte] at habs
          -- Helper proving one-step or inductive loop termination
          have hLoopStep : ∀ (bodyRes : Option AbsVal × Bool),
              (match refineEnvBool aenv cond true with
                | .unreachable => some (none, false)
                | .reachable bodyIn =>
                  match absEvalStmts ctx retTy bodyIn body with
                  | none => none
                  | some br =>
                    match br.contEnv? with
                    | none => some (br.retVal?, false)
                    | some bOut =>
                      if absEnvLe (absEnvRestore aenv.length bOut) aenv && (findLoopVariant aenv body).isSome then
                        some (br.retVal?, true)
                      else none) = some bodyRes →
              (if cb == some true then
                  if bodyRes.2 then none else some { contEnv? := none, retVal? := bodyRes.1 }
               else
                  match refineEnvBool aenv cond false with
                  | .unreachable => if bodyRes.2 then none else some { contEnv? := none, retVal? := bodyRes.1 }
                  | .reachable exitAenv => some { contEnv? := some exitAenv, retVal? := bodyRes.1 }) = some res →
              StmtEvalOK ctx.prog env (.whileStmt cond inv? body) res := by
            intro bodyRes hBodyChk hResChk
            rcases bodyRes with ⟨bRet?, bodyCanCont⟩
            have hRetEq : res.retVal? = bRet? := by
              by_cases hcbT : (cb == some true) = true
              · simp only [hcbT, ↓reduceIte] at hResChk
                cases bodyCanCont with
                | true => simp at hResChk
                | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hResChk; subst hResChk; rfl
              · simp only [hcbT, Bool.false_eq_true, ↓reduceIte] at hResChk
                cases hrf : refineEnvBool aenv cond false with
                | unreachable =>
                  simp only [hrf] at hResChk
                  cases bodyCanCont with
                  | true => simp at hResChk
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hResChk; subst hResChk; rfl
                | reachable exitAenv =>
                  simp only [hrf, Option.some.injEq] at hResChk; subst hResChk; rfl
            -- Helper: single-step exit when `cond` evaluates to `false` on `e0`
            have hExitCase : ∀ (e0 : CoreEnv) (fI0 fC0 : Nat),
                envSatisfiesAbs e0 aenv →
                (∀ f, evalCoreReqOpt ctx.prog f e0 inv? ≠ .trap) →
                evalCoreReqOpt ctx.prog fI0 e0 inv? = .ok () →
                (∀ f, evalCoreExpr ctx.prog f e0 cond ≠ .trap) →
                evalCoreExpr ctx.prog fC0 e0 cond = .ok (.vBool false) →
                valSatisfiesAbs (.vBool false) (.aBool cb) →
                StmtEvalOK ctx.prog e0 (.whileStmt cond inv? body) res := by
              intro e0 fI0 fC0 he0 hInt0 hIok0 hCnt0 hCok0 hCsat0
              have hcbNeT : (cb == some true) = false := by
                cases cb with
                | none => rfl
                | some b0 => simp only [valSatisfiesAbs] at hCsat0; subst hCsat0; rfl
              have hExitEnv : match res.contEnv? with | some ce => envSatisfiesAbs e0 ce | none => False := by
                simp only [hcbNeT, Bool.false_eq_true, ↓reduceIte] at hResChk
                have hrefF := refineEnvBool_sound ctx.prog cond fC0 e0 aenv false he0 hCok0
                cases hrF : refineEnvBool aenv cond false with
                | unreachable => rw [hrF] at hrefF; exact False.elim hrefF
                | reachable exitAenv =>
                  rw [hrF] at hrefF hResChk
                  simp only [Option.some.injEq] at hResChk; subst hResChk; exact hrefF
              have hmI := (evalCoreAll_fuel_mono ctx.prog fI0).2.1 e0 inv? (max fI0 fC0) (Nat.le_max_left ..) |>.1 () hIok0
              have hmC := (evalCoreAll_fuel_mono ctx.prog fC0).1 e0 cond (max fI0 fC0) (Nat.le_max_right ..) |>.1 (.vBool false) hCok0
              refine ⟨?_, Or.inl ⟨max fI0 fC0 + 1, e0, by simp [evalCoreStmt, hmI, hmC], hExitEnv⟩⟩
              intro fuel
              cases fuel with
              | zero => intro h; cases h
              | succ f =>
                simp only [evalCoreStmt]
                cases hi' : evalCoreReqOpt ctx.prog f e0 inv? with
                | trap => exact absurd hi' (hInt0 f)
                | outOfFuel => intro h; cases h
                | ok u =>
                  cases u
                  cases hc' : evalCoreExpr ctx.prog f e0 cond with
                  | trap => exact absurd hc' (hCnt0 f)
                  | outOfFuel => intro h; cases h
                  | ok cv' =>
                    have hcv' := evalCoreExpr_det hc' hCok0; subst hcv'
                    intro h; cases h
            -- Helper: single-step body returning `.ret v` when `cond` evaluates to `true` on `e0`
            have hRetCase : ∀ (e0 : CoreEnv) (fI0 fC0 fB0 : Nat) (v0 : CoreVal),
                (∀ f, evalCoreReqOpt ctx.prog f e0 inv? ≠ .trap) →
                evalCoreReqOpt ctx.prog fI0 e0 inv? = .ok () →
                (∀ f, evalCoreExpr ctx.prog f e0 cond ≠ .trap) →
                evalCoreExpr ctx.prog fC0 e0 cond = .ok (.vBool true) →
                (∀ f, evalCoreStmts ctx.prog f e0 body ≠ .trap) →
                evalCoreStmts ctx.prog fB0 e0 body = .ret v0 →
                (∃ rv, bRet? = some rv ∧ valSatisfiesAbs v0 rv) →
                StmtEvalOK ctx.prog e0 (.whileStmt cond inv? body) res := by
              intro e0 fI0 fC0 fB0 v0 hInt0 hIok0 hCnt0 hCok0 hBnt0 hBok0 hVsat0
              rcases hVsat0 with ⟨rv, hrvEq, hrvSat⟩
              let F := max fI0 (max fC0 fB0)
              have hmI := (evalCoreAll_fuel_mono ctx.prog fI0).2.1 e0 inv? F (Nat.le_max_left ..) |>.1 () hIok0
              have hmC := (evalCoreAll_fuel_mono ctx.prog fC0).1 e0 cond F (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) |>.1 (.vBool true) hCok0
              have hmB := (evalCoreAll_fuel_mono ctx.prog fB0).2.2.2.2 e0 body F (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) |>.2.1 v0 hBok0
              refine ⟨?_, Or.inr ⟨F + 1, v0, by simp [evalCoreStmt, hmI, hmC, hmB], by rw [hRetEq, hrvEq]; exact hrvSat⟩⟩
              intro fuel
              cases fuel with
              | zero => intro h; cases h
              | succ f =>
                simp only [evalCoreStmt]
                cases hi' : evalCoreReqOpt ctx.prog f e0 inv? with
                | trap => exact absurd hi' (hInt0 f)
                | outOfFuel => intro h; cases h
                | ok u =>
                  cases u
                  cases hc' : evalCoreExpr ctx.prog f e0 cond with
                  | trap => exact absurd hc' (hCnt0 f)
                  | outOfFuel => intro h; cases h
                  | ok cv' =>
                    have hcv' := evalCoreExpr_det hc' hCok0; subst hcv'
                    cases hb' : evalCoreStmts ctx.prog f e0 body with
                    | trap => exact absurd hb' (hBnt0 f)
                    | outOfFuel => intro h; cases h
                    | cont e' => exact False.elim (stmtsEval_det.2.1 e' v0 hb' hBok0)
                    | ret _ => intro h; cases h
            -- Now case-split `bodyCanCont`: `false` (at most 1 iteration) vs `true` (strong induction on variant!)
            cases bodyCanCont with
            | false =>
              rcases hInvEval env hEnv hBaseEq with ⟨hInt0, fI0, hIok0⟩
              rcases absEvalExpr_sound ctx env (hBodyCall env hBaseEq) cond aenv (.aBool cb) hEnv hc with ⟨hCnt0, fC0, vC0, hCok0, hCsat0⟩
              cases vC0 with
              | vInt _ => cases cb <;> cases hCsat0
              | vF32 _ => cases cb <;> cases hCsat0
              | vBool b0 =>
                cases b0 with
                | false => exact hExitCase env fI0 fC0 hEnv hInt0 hIok0 hCnt0 hCok0 hCsat0
                | true =>
                  have hrefT := refineEnvBool_sound ctx.prog cond fC0 env aenv true hEnv hCok0
                  cases hrT : refineEnvBool aenv cond true with
                  | unreachable => rw [hrT] at hrefT; exact False.elim hrefT
                  | reachable bodyIn =>
                    rw [hrT] at hrefT; simp only [hrT] at hBodyChk
                    cases hbd : absEvalStmts ctx retTy bodyIn body with
                    | none => rw [hbd] at hBodyChk; cases hBodyChk
                    | some br =>
                      simp only [hbd] at hBodyChk
                      cases hbc' : br.contEnv? with
                      | some bOut =>
                        simp only [hbc'] at hBodyChk
                        by_cases hlv : (absEnvLe (absEnvRestore aenv.length bOut) aenv && (findLoopVariant aenv body).isSome) = true
                        · simp [hlv] at hBodyChk
                        · simp [hlv] at hBodyChk
                      | none =>
                        simp only [hbc', Option.some.injEq, Prod.mk.injEq] at hBodyChk
                        rcases hBodyChk with ⟨rfl, _⟩
                        rcases absEvalStmts_sound ctx retTy paramEnv hBodyCall body bodyIn env br hNoModB hBaseEq hrefT hbd with ⟨hBnt0, hBterm0⟩
                        rcases hBterm0 with ⟨fB0, e1, hBok0, hEsat0⟩ | ⟨fB0, v0, hBok0, hVsat0⟩
                        · rw [hbc'] at hEsat0; cases hEsat0
                        · exact hRetCase env fI0 fC0 fB0 v0 hInt0 hIok0 hCnt0 hCok0 hBnt0 hBok0
                            (by cases hr : br.retVal? with | none => rw [hr] at hVsat0; cases hVsat0 | some rv => rw [hr] at hVsat0; exact ⟨rv, rfl, hVsat0⟩)
            | true =>
              cases hrT : refineEnvBool aenv cond true with
              | unreachable => simp [hrT] at hBodyChk
              | reachable bodyIn =>
                simp only [hrT] at hBodyChk
                cases hbd : absEvalStmts ctx retTy bodyIn body with
                | none => rw [hbd] at hBodyChk; cases hBodyChk
                | some br =>
                  simp only [hbd] at hBodyChk
                  cases hbc' : br.contEnv? with
                  | none => simp [hbc'] at hBodyChk
                  | some bOut =>
                    simp only [hbc'] at hBodyChk
                    by_cases hlv : (absEnvLe (absEnvRestore aenv.length bOut) aenv && (findLoopVariant aenv body).isSome) = true
                    · simp only [hlv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBodyChk
                      rcases hBodyChk with ⟨rfl, _⟩
                      simp only [Bool.and_eq_true] at hlv
                      rcases hlv with ⟨hEnvLe, hVarSome⟩
                      cases hfv : findLoopVariant aenv body with
                      | none => rw [hfv] at hVarSome; cases hVarSome
                      | some vd =>
                        rcases vd with ⟨vName, decr⟩
                        rcases findLoopVariant_sound hfv with ⟨⟨lo, hi, hvLk⟩, hProg⟩
                        -- Strong induction on the ranking measure `k : Nat`!
                        suffices hInd : ∀ (k : Nat) (e0 : CoreEnv) (n0 : Int),
                            envSatisfiesAbs e0 aenv →
                            (∀ base, ctx.callerDecVar = some base → envLookup e0 base = envLookup paramEnv base) →
                            envLookup e0 vName = some (.vInt n0) →
                            (if decr then (n0 - lo).toNat else (hi - n0).toNat) = k →
                            StmtEvalOK ctx.prog e0 (.whileStmt cond inv? body) res by
                          rcases envSatisfiesAbs_lookup hEnv hvLk with ⟨v0, hv0Lk, hv0Sat⟩
                          cases v0 with
                          | vF32 _ => cases hv0Sat
                          | vBool _ => cases hv0Sat
                          | vInt n0 => exact hInd _ env n0 hEnv hBaseEq hv0Lk rfl
                        intro k
                        induction k using Nat.strongRecOn with
                        | ind k ih =>
                          intro e0 n0 he0 hbe0 hvLk0 hmeas0
                          have hvSat0 := envSatisfiesAbs_lookup_val he0 hvLk0 hvLk
                          rcases hvSat0 with ⟨hlo0, hhi0, _⟩
                          rcases hInvEval e0 he0 hbe0 with ⟨hInt0, fI0, hIok0⟩
                          rcases absEvalExpr_sound ctx e0 (hBodyCall e0 hbe0) cond aenv (.aBool cb) he0 hc with ⟨hCnt0, fC0, vC0, hCok0, hCsat0⟩
                          cases vC0 with
                          | vInt _ => cases cb <;> cases hCsat0
                          | vF32 _ => cases cb <;> cases hCsat0
                          | vBool b0 =>
                            cases b0 with
                            | false => exact hExitCase e0 fI0 fC0 he0 hInt0 hIok0 hCnt0 hCok0 hCsat0
                            | true =>
                              have hrefT := refineEnvBool_sound ctx.prog cond fC0 e0 aenv true he0 hCok0
                              rw [hrT] at hrefT
                              rcases absEvalStmts_sound ctx retTy paramEnv hBodyCall body bodyIn e0 br hNoModB hbe0 hrefT hbd with ⟨hBnt0, hBterm0⟩
                              rcases hBterm0 with ⟨fB0, e1, hBok0, hEsat0⟩ | ⟨fB0, v0, hBok0, hVsat0⟩
                              · rw [hbc'] at hEsat0
                                let e1' := restoreScope e0.length e1
                                have he1' : envSatisfiesAbs e1' aenv := by
                                  have hlen := envSatisfiesAbs_length he0
                                  have hR : envSatisfiesAbs e1' (absEnvRestore aenv.length bOut) := by
                                    change envSatisfiesAbs (restoreScope e0.length e1) (absEnvRestore aenv.length bOut)
                                    rw [hlen]
                                    exact envSatisfiesAbs_restore aenv.length hEsat0
                                  exact envSatisfiesAbs_le hR hEnvLe
                                have hbe1' : ∀ base, ctx.callerDecVar = some base → envLookup e1' base = envLookup paramEnv base := by
                                  intro base hb
                                  rcases (evalCoreStmt_unmodified_var ctx.prog base fB0).2 e0 body e1 (hNoModB base hb) hBok0 with ⟨hns, hlkU⟩
                                  rcases envKeysNoShadow_restore_keys hns with ⟨_, hrlk⟩
                                  change envLookup (restoreScope e0.length e1) base = _
                                  rw [hrlk, hlkU, hbe0 base hb]
                                -- Extract strict progress of `vName` via `evalCoreStmt_trackDelta`!
                                have hDelta0 : deltaHolds vName decr n0 e0 (.exact 0) :=
                                  ⟨n0, hvLk0, by cases decr <;> simp⟩
                                rcases (evalCoreStmt_trackDelta ctx.prog vName decr n0 fB0).2 e0 body e1 (.exact 0) hDelta0 hBok0 with ⟨hnsV, hDelV⟩
                                unfold stmtsStrictlyProgressVar at hProg
                                cases htd : stmtsTrackDelta vName decr (.exact 0) body with
                                | unknown => rw [htd] at hProg; cases hProg
                                | dead => rw [htd] at hDelV; cases hDelV
                                | exact dStep =>
                                  rw [htd] at hProg hDelV
                                  rcases hDelV with ⟨n1, hvLk1Raw, hcmp1⟩
                                  have hnsV' := hnsV (by rw [htd]; intro hc'; cases hc')
                                  rcases envKeysNoShadow_restore_keys hnsV' with ⟨_, hvLk1R⟩
                                  have hvLk1 : envLookup e1' vName = some (.vInt n1) := by
                                    change envLookup (restoreScope e0.length e1) vName = _
                                    rw [hvLk1R, hvLk1Raw]
                                  have hvSat1 := envSatisfiesAbs_lookup_val he1' hvLk1 hvLk
                                  rcases hvSat1 with ⟨hlo1, hhi1, _⟩
                                  have hltMeas : (if decr then (n1 - lo).toNat else (hi - n1).toNat) < k := by
                                    subst hmeas0
                                    cases decr with
                                    | true =>
                                      simp only [↓reduceIte, decide_eq_true_eq] at hProg hcmp1 ⊢
                                      omega
                                    | false =>
                                      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hProg hcmp1 ⊢
                                      omega
                                  rcases ih _ hltMeas e1' n1 he1' hbe1' hvLk1 rfl with ⟨hNextNT, hNextTerm⟩
                                  refine ⟨?_, ?_⟩
                                  · intro fuel
                                    cases fuel with
                                    | zero => intro h; cases h
                                    | succ f =>
                                      simp only [evalCoreStmt]
                                      cases hi' : evalCoreReqOpt ctx.prog f e0 inv? with
                                      | trap => exact absurd hi' (hInt0 f)
                                      | outOfFuel => intro h; cases h
                                      | ok u =>
                                        cases u
                                        cases hc' : evalCoreExpr ctx.prog f e0 cond with
                                        | trap => exact absurd hc' (hCnt0 f)
                                        | outOfFuel => intro h; cases h
                                        | ok cv' =>
                                          have hcv' := evalCoreExpr_det hc' hCok0; subst hcv'
                                          cases hb' : evalCoreStmts ctx.prog f e0 body with
                                          | trap => exact absurd hb' (hBnt0 f)
                                          | outOfFuel => intro h; cases h
                                          | ret v' => exact False.elim (stmtsEval_det.2.1 e1 v' hBok0 hb')
                                          | cont e1'' =>
                                            have heq := stmtsEval_det.1 e1'' e1 hb' hBok0; subst heq
                                            exact hNextNT f
                                  · rcases hNextTerm with ⟨fN, eFin, hNok, hNsat⟩ | ⟨fN, vFin, hNok, hNsat⟩
                                    · let F := max fI0 (max fC0 (max fB0 fN))
                                      have hmI := (evalCoreAll_fuel_mono ctx.prog fI0).2.1 e0 inv? F (Nat.le_max_left ..) |>.1 () hIok0
                                      have hmC := (evalCoreAll_fuel_mono ctx.prog fC0).1 e0 cond F (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) |>.1 (.vBool true) hCok0
                                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB0).2.2.2.2 e0 body F (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) |>.1 e1 hBok0
                                      have hmN := (evalCoreAll_fuel_mono ctx.prog fN).2.2.2.1 e1' (.whileStmt cond inv? body) F (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) |>.1 eFin hNok
                                      exact Or.inl ⟨F + 1, eFin, by simp [evalCoreStmt, hmI, hmC, hmB, e1', hmN], hNsat⟩
                                    · let F := max fI0 (max fC0 (max fB0 fN))
                                      have hmI := (evalCoreAll_fuel_mono ctx.prog fI0).2.1 e0 inv? F (Nat.le_max_left ..) |>.1 () hIok0
                                      have hmC := (evalCoreAll_fuel_mono ctx.prog fC0).1 e0 cond F (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) |>.1 (.vBool true) hCok0
                                      have hmB := (evalCoreAll_fuel_mono ctx.prog fB0).2.2.2.2 e0 body F (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) |>.1 e1 hBok0
                                      have hmN := (evalCoreAll_fuel_mono ctx.prog fN).2.2.2.1 e1' (.whileStmt cond inv? body) F (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) |>.2.1 vFin hNok
                                      exact Or.inr ⟨F + 1, vFin, by simp [evalCoreStmt, hmI, hmC, hmB, e1', hmN], hNsat⟩
                              · exact hRetCase e0 fI0 fC0 fB0 v0 hInt0 hIok0 hCnt0 hCok0 hBnt0 hBok0
                                  (by cases hr : br.retVal? with | none => rw [hr] at hVsat0; cases hVsat0 | some rv => rw [hr] at hVsat0; exact ⟨rv, rfl, hVsat0⟩)
                    · simp [hlv] at hBodyChk
          cases hbc : (match refineEnvBool aenv cond true with
              | .unreachable => some (none, false)
              | .reachable bodyIn =>
                match absEvalStmts ctx retTy bodyIn body with
                | none => none
                | some br =>
                  match br.contEnv? with
                  | none => some (br.retVal?, false)
                  | some bOut =>
                    if absEnvLe (absEnvRestore aenv.length bOut) aenv && (findLoopVariant aenv body).isSome then
                      some (br.retVal?, true)
                    else none) with
          | none => rw [hbc] at habs; cases habs
          | some bres => rw [hbc] at habs; exact hLoopStep bres hbc habs

theorem absEvalStmts_sound (ctx : VerifyCtx) (retTy : CoreTy) (paramEnv : CoreEnv)
    (hBodyCall : BodyCallHyp ctx paramEnv) :
    ∀ (ss : List CoreStmt) (aenv : AbsEnv) (env : CoreEnv) (res : StmtAbsRes),
      (∀ base, ctx.callerDecVar = some base → stmtsModifyVar base ss = false) →
      (∀ base, ctx.callerDecVar = some base → envLookup env base = envLookup paramEnv base) →
      envSatisfiesAbs env aenv →
      absEvalStmts ctx retTy aenv ss = some res →
      StmtsEvalOK ctx.prog env ss res
  | [], aenv, env, res, _, _, hEnv, habs => by
    simp only [absEvalStmts, Option.some.injEq] at habs; subst habs
    exact ⟨fun f => by cases f <;> simp [evalCoreStmts], Or.inl ⟨1, env, rfl, hEnv⟩⟩
  | s :: rest, aenv, env, res, hNoMod, hBaseEq, hEnv, habs => by
    simp only [absEvalStmts] at habs
    cases hs : absEvalStmt ctx retTy aenv s with
    | none => rw [hs] at habs; cases habs
    | some r1 =>
      simp only [hs] at habs
      have hNoModS : ∀ base, ctx.callerDecVar = some base → stmtModifiesVar base s = false := by
        intro base hb; have hm := hNoMod base hb; simp only [stmtsModifyVar, Bool.or_eq_false_iff] at hm; exact hm.1
      have hNoModR : ∀ base, ctx.callerDecVar = some base → stmtsModifyVar base rest = false := by
        intro base hb; have hm := hNoMod base hb; simp only [stmtsModifyVar, Bool.or_eq_false_iff] at hm; exact hm.2
      rcases absEvalStmt_sound ctx retTy paramEnv hBodyCall s aenv env r1 hNoModS hBaseEq hEnv hs with ⟨hSnt, hSterm⟩
      cases hc1 : r1.contEnv? with
      | none =>
        rw [hc1] at habs; simp only [Option.some.injEq] at habs; subst habs
        rcases hSterm with ⟨f1, e1, h1ok, h1sat⟩ | ⟨f1, v1, h1ok, h1sat⟩
        · rw [hc1] at h1sat; cases h1sat
        · refine ⟨?_, Or.inr ⟨f1 + 1, v1, by simp [evalCoreStmts, h1ok], h1sat⟩⟩
          intro fuel
          cases fuel with
          | zero => intro h; cases h
          | succ f =>
            simp only [evalCoreStmts]
            cases hse : evalCoreStmt ctx.prog f env s with
            | trap => exact absurd hse (hSnt f)
            | outOfFuel => intro h; cases h
            | cont e' => exact False.elim (stmtEval_det.2.1 e' v1 hse h1ok)
            | ret _ => intro h; cases h
      | some aenv' =>
        simp only [hc1] at habs
        cases hr2 : absEvalStmts ctx retTy aenv' rest with
        | none => rw [hr2] at habs; cases habs
        | some r2 =>
          simp only [hr2] at habs
          cases hjv : joinOptVal r1.retVal? r2.retVal? with
          | none => rw [hjv] at habs; cases habs
          | some rv =>
            rw [hjv] at habs; simp only [Option.some.injEq] at habs; subst habs
            rcases hSterm with ⟨f1, e1, h1ok, h1sat⟩ | ⟨f1, v1, h1ok, h1sat⟩
            · rw [hc1] at h1sat
              have hBaseEq1 : ∀ base, ctx.callerDecVar = some base → envLookup e1 base = envLookup paramEnv base := by
                intro base hb
                have hu := (evalCoreStmt_unmodified_var ctx.prog base f1).1 env s e1 (hNoModS base hb) h1ok
                rw [hu.2, hBaseEq base hb]
              rcases absEvalStmts_sound ctx retTy paramEnv hBodyCall rest aenv' e1 r2 hNoModR hBaseEq1 h1sat hr2 with ⟨hRnt, hRterm⟩
              refine ⟨?_, ?_⟩
              · intro fuel
                cases fuel with
                | zero => intro h; cases h
                | succ f =>
                  simp only [evalCoreStmts]
                  cases hse : evalCoreStmt ctx.prog f env s with
                  | trap => exact absurd hse (hSnt f)
                  | outOfFuel => intro h; cases h
                  | ret v' => exact False.elim (stmtEval_det.2.1 e1 v' h1ok hse)
                  | cont e1' =>
                    have heq := stmtEval_det.1 e1' e1 hse h1ok; subst heq
                    exact hRnt f
              · rcases hRterm with ⟨f2, e2, h2ok, h2sat⟩ | ⟨f2, v2, h2ok, h2sat⟩
                · have m1 := (evalCoreAll_fuel_mono ctx.prog f1).2.2.2.1 env s (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1ok
                  have m2 := (evalCoreAll_fuel_mono ctx.prog f2).2.2.2.2 e1 rest (max f1 f2) (Nat.le_max_right ..) |>.1 e2 h2ok
                  exact Or.inl ⟨max f1 f2 + 1, e2, by simp [evalCoreStmts, m1, m2], h2sat⟩
                · have m1 := (evalCoreAll_fuel_mono ctx.prog f1).2.2.2.1 env s (max f1 f2) (Nat.le_max_left ..) |>.1 e1 h1ok
                  have m2 := (evalCoreAll_fuel_mono ctx.prog f2).2.2.2.2 e1 rest (max f1 f2) (Nat.le_max_right ..) |>.2.1 v2 h2ok
                  exact Or.inr ⟨max f1 f2 + 1, v2, by simp [evalCoreStmts, m1, m2], by have := joinOptVal_right h2sat hjv; cases rv <;> exact this⟩
            · refine ⟨?_, Or.inr ⟨f1 + 1, v1, by simp [evalCoreStmts, h1ok], by have := joinOptVal_left h1sat hjv; cases rv <;> exact this⟩⟩
              intro fuel
              cases fuel with
              | zero => intro h; cases h
              | succ f =>
                simp only [evalCoreStmts]
                cases hse : evalCoreStmt ctx.prog f env s with
                | trap => exact absurd hse (hSnt f)
                | outOfFuel => intro h; cases h
                | cont e' => exact False.elim (stmtEval_det.2.1 e' v1 hse h1ok)
                | ret _ => intro h; cases h
end

-- ============================================================================
-- Section 6: Whole-Program Two-Level Stratified Induction (`verifyCoreProg_sound`)
-- ============================================================================

/-- Helper: `lookupArgForParam params args pName = some argExpr` binds `calleeEnv[pName]`
    to the exact value of `argExpr` when parameter names have no duplicates. -/
private theorem lookupArgForParam_eval {prog : WrelaCore} {env calleeEnv : CoreEnv}
    {params : List CoreParam} {args : List CoreExpr} {argVals : List CoreVal}
    {pName : String} {argExpr : CoreExpr} {fA : Nat}
    (hnd : noDupStrings (params.map (·.name)) = true)
    (heval : evalCoreArgs prog fA env args = .ok argVals)
    (hbp : bindCoreParams params argVals = some calleeEnv)
    (hlk : lookupArgForParam params args pName = some argExpr) :
    ∃ v, evalCoreExpr prog fA env argExpr = .ok v ∧ envLookup calleeEnv pName = some v := by
  induction params generalizing args argVals calleeEnv fA with
  | nil => cases hlk
  | cons p ps ih =>
    cases args with
    | nil => cases hlk
    | cons a arest =>
      cases fA with
      | zero => cases heval
      | succ f =>
        simp only [evalCoreArgs] at heval
        cases ha : evalCoreExpr prog f env a with
        | trap => rw [ha] at heval; cases heval
        | outOfFuel => rw [ha] at heval; cases heval
        | ok v0 =>
          rw [ha] at heval
          cases hrest : evalCoreArgs prog f env arest with
          | trap => rw [hrest] at heval; cases heval
          | outOfFuel => rw [hrest] at heval; cases heval
          | ok vs =>
            rw [hrest] at heval; simp only [EvalRes.ok.injEq] at heval; subst heval
            simp only [bindCoreParams] at hbp
            by_cases hok : (typeOfVal v0 == p.ty && valWellFormed v0) = true
            · simp only [hok, ↓reduceIte] at hbp
              cases hbr : bindCoreParams ps vs with
              | none => rw [hbr] at hbp; cases hbp
              | some rEnv =>
                rw [hbr] at hbp; simp only [Option.some.injEq] at hbp; subst hbp
                simp only [lookupArgForParam] at hlk
                by_cases heq : (p.name == pName) = true
                · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
                  have hm := (evalCoreAll_fuel_mono prog f).1 env a (f + 1) (Nat.le_succ f) |>.1 v0 ha
                  exact ⟨v0, hm, by simp [envLookup, heq]⟩
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
                  simp only [List.map_cons, noDupStrings, Bool.and_eq_true] at hnd
                  rcases ih hnd.2 hrest hbr hlk with ⟨v, hvOk, hvLk⟩
                  have hm := (evalCoreAll_fuel_mono prog f).1 env argExpr (f + 1) (Nat.le_succ f) |>.1 v hvOk
                  exact ⟨v, hm, by simp [envLookup, heq, hvLk]⟩
            · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hbp; cases hbp

/-- Phase 1 at rank `r`: using ONLY `LowerRankOK prog ranks r`, every verified function at rank `r`
    has total non-trapping `requiresClause` and (when `requires` holds) total non-negative `decreasesClause`. -/
private theorem verifyCoreFn_phase1 {prog : WrelaCore} {ranks : List (String × Nat)}
    {r : Nat} {fn : CoreFnDecl} {args : List CoreVal} {paramEnv : CoreEnv}
    (hlow : LowerRankOK prog ranks r)
    (hRank : rankOf ranks fn.name = r)
    (hVer : verifyCoreFn prog ranks fn = true)
    (hbp : bindCoreParams fn.params args = some paramEnv) :
    ClauseTotalNonTrap prog paramEnv fn.requiresClause ∧
    (ContractHolds prog paramEnv fn.requiresClause →
      DecreasesTotalNonNeg prog paramEnv fn.decreasesClause) := by
  have hInit : envSatisfiesAbs paramEnv (initialParamAenv fn) := bindCoreParams_satisfies_initial hbp
  let clauseCtx : VerifyCtx := {
    prog := prog, ranks := ranks, callerRank := rankOf ranks fn.name,
    callerDec? := none, callerDecVar := none, inClause := true
  }
  have hLowC : LowerRankOK prog ranks clauseCtx.callerRank := by
    change LowerRankOK prog ranks (rankOf ranks fn.name); rw [hRank]; exact hlow
  unfold verifyCoreFn at hVer
  -- Handle `fn.requiresClause = none` vs `some req` directly (zero `match` motive issues!)
  cases hrc : fn.requiresClause with
  | none =>
    simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer
    refine ⟨trivial, fun _ => ?_⟩
    cases hdc : fn.decreasesClause with
    | none => trivial
    | some dec =>
      simp only [hdc] at hVer
      cases ha : absEvalClauseExpr clauseCtx (initialParamAenv fn) clauseFuel dec with
      | none => simp [clauseCtx, ha] at hVer
      | some av =>
        cases av with
        | aF32 => simp [clauseCtx, ha] at hVer
        | aBool _ => simp [clauseCtx, ha] at hVer
        | aInt lo hi =>
          by_cases h0 : liaCertLe 0 lo = true
          · have h0le := liaCertLe_sound h0
            rcases absEvalClauseExpr_sound prog ranks clauseFuel clauseCtx (initialParamAenv fn) paramEnv dec (.aInt lo hi) rfl rfl hLowC hInit ha with ⟨hnt, f, v, hok, hsat⟩
            cases v with
            | vF32 _ => cases hsat
            | vBool _ => cases hsat
            | vInt n => rcases hsat with ⟨hlo, _, _⟩; exact ⟨hnt, f, n, hok, by omega⟩
          · simp [clauseCtx, ha, h0] at hVer
  | some req =>
    simp only [hrc] at hVer
    cases hreqA : absEvalClauseExpr clauseCtx (initialParamAenv fn) clauseFuel req with
    | none => simp [clauseCtx, hreqA] at hVer
    | some reqAv =>
      cases reqAv with
      | aInt _ _ => simp [clauseCtx, hreqA] at hVer
      | aF32 => simp [clauseCtx, hreqA] at hVer
      | aBool b? =>
        have hReqTotal : ClauseTotalNonTrap prog paramEnv (some req) := by
          rcases absEvalClauseExpr_sound prog ranks clauseFuel clauseCtx (initialParamAenv fn) paramEnv req (.aBool b?) rfl rfl hLowC hInit hreqA with ⟨hnt, f, v, hok, hsat⟩
          cases v with
          | vInt _ => cases b? <;> cases hsat
          | vF32 _ => cases b? <;> cases hsat
          | vBool b => exact ⟨hnt, f, b, hok⟩
        refine ⟨hReqTotal, fun hReqHolds => ?_⟩
        rcases hReqHolds with ⟨fR, hRok⟩
        have hRefSat := refineEnvBool_sound prog req fR paramEnv (initialParamAenv fn) true hInit hRok
        cases href : refineEnvBool (initialParamAenv fn) req true with
        | unreachable => rw [href] at hRefSat; exact False.elim hRefSat
        | reachable aenvReq =>
          rw [href] at hRefSat
          simp only [clauseCtx, hreqA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href] at hVer
          cases hdc : fn.decreasesClause with
          | none => trivial
          | some dec =>
            simp only [hdc] at hVer
            cases ha : absEvalClauseExpr clauseCtx aenvReq clauseFuel dec with
            | none => simp [clauseCtx, ha] at hVer
            | some av =>
              cases av with
              | aF32 => simp [clauseCtx, ha] at hVer
              | aBool _ => simp [clauseCtx, ha] at hVer
              | aInt lo hi =>
                by_cases h0 : liaCertLe 0 lo = true
                · have h0le := liaCertLe_sound h0
                  rcases absEvalClauseExpr_sound prog ranks clauseFuel clauseCtx aenvReq paramEnv dec (.aInt lo hi) rfl rfl hLowC hRefSat ha with ⟨hnt, f, v, hok, hsat⟩
                  cases v with
                  | vF32 _ => cases hsat
                  | vBool _ => cases hsat
                  | vInt n => rcases hsat with ⟨hlo, _, _⟩; exact ⟨hnt, f, n, hok, by omega⟩
                · simp [clauseCtx, ha, h0] at hVer

/-- Body & postcondition step: given `BodyCallHyp` for `fn`'s body, proves `FnCallOK prog fn paramEnv`. -/
private theorem verifyCoreFn_body_sound {prog : WrelaCore} {ranks : List (String × Nat)}
    {r : Nat} {fn : CoreFnDecl} {args : List CoreVal} {paramEnv : CoreEnv}
    (hlow : LowerRankOK prog ranks r)
    (hRank : rankOf ranks fn.name = r)
    (hVer : verifyCoreFn prog ranks fn = true)
    (hbp : bindCoreParams fn.params args = some paramEnv)
    (hReqHolds : ContractHolds prog paramEnv fn.requiresClause)
    (hDecOK : DecreasesTotalNonNeg prog paramEnv fn.decreasesClause)
    (hBodyCall : BodyCallHyp {
      prog := prog, ranks := ranks, callerRank := rankOf ranks fn.name,
      callerDec? := fn.decreasesClause,
      callerDecVar := match fn.decreasesClause with
        | none => none
        | some e => match e with
          | .var nm => if !stmtsModifyVar nm fn.body then some nm else none
          | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none,
      inClause := false
    } paramEnv) :
    FnCallOK prog fn paramEnv := by
  have hInit : envSatisfiesAbs paramEnv (initialParamAenv fn) := bindCoreParams_satisfies_initial hbp
  let clauseCtx : VerifyCtx := {
    prog := prog, ranks := ranks, callerRank := rankOf ranks fn.name,
    callerDec? := none, callerDecVar := none, inClause := true
  }
  have hLowC : LowerRankOK prog ranks clauseCtx.callerRank := by
    change LowerRankOK prog ranks (rankOf ranks fn.name); rw [hRank]; exact hlow
  let bodyCtx : VerifyCtx := {
    prog := prog, ranks := ranks, callerRank := rankOf ranks fn.name,
    callerDec? := fn.decreasesClause,
    callerDecVar := match fn.decreasesClause with
      | none => none
      | some e => match e with
        | .var nm => if !stmtsModifyVar nm fn.body then some nm else none
        | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none,
    inClause := false
  }
  -- Extract refined `aenvReq` and body+ensures check from `verifyCoreFn`
  have hStep : ∃ aenvReq, envSatisfiesAbs paramEnv aenvReq ∧
      (match absEvalStmts bodyCtx fn.retTy aenvReq fn.body with
        | none => false
        | some bRes =>
          match bRes.contEnv?, bRes.retVal? with
          | none, some retAbs =>
            if !(tyOfAbsVal retAbs == fn.retTy && absValWellFormed retAbs) then false
            else
              match fn.ensuresClause with
              | none => true
              | some ens => absEvalClauseExpr clauseCtx (("result", retAbs) :: aenvReq) clauseFuel ens == some (.aBool (some true))
          | some _, some _ | some _, none | none, none => false) = true := by
    unfold verifyCoreFn at hVer
    have hAfterReq : ∃ aenvReq, envSatisfiesAbs paramEnv aenvReq ∧
        (let decOk := match fn.decreasesClause with
            | none => true
            | some dec => match absEvalClauseExpr clauseCtx aenvReq clauseFuel dec with
              | some (.aInt lo _) => liaCertLe 0 lo | some .aF32 | some (.aBool _) | none => false
         if !decOk then false
         else
           match absEvalStmts bodyCtx fn.retTy aenvReq fn.body with
           | none => false
           | some bRes =>
             match bRes.contEnv?, bRes.retVal? with
             | none, some retAbs =>
               if !(tyOfAbsVal retAbs == fn.retTy && absValWellFormed retAbs) then false
               else
                 match fn.ensuresClause with
                 | none => true
                 | some ens => absEvalClauseExpr clauseCtx (("result", retAbs) :: aenvReq) clauseFuel ens == some (.aBool (some true))
             | some _, some _ | some _, none | none, none => false) = true := by
      cases hrc : fn.requiresClause with
      | none =>
        simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer
        exact ⟨initialParamAenv fn, hInit, hVer⟩
      | some req =>
        simp only [hrc] at hVer
        rw [hrc] at hReqHolds
        rcases hReqHolds with ⟨fR, hRok⟩
        have hRefSat := refineEnvBool_sound prog req fR paramEnv (initialParamAenv fn) true hInit hRok
        cases hreqA : absEvalClauseExpr clauseCtx (initialParamAenv fn) clauseFuel req with
        | none => simp [clauseCtx, hreqA] at hVer
        | some reqAv =>
          cases reqAv with
          | aInt _ _ => simp [clauseCtx, hreqA] at hVer
          | aF32 => simp [clauseCtx, hreqA] at hVer
          | aBool _ =>
            cases href : refineEnvBool (initialParamAenv fn) req true with
            | unreachable => rw [href] at hRefSat; exact False.elim hRefSat
            | reachable aenvReq =>
              rw [href] at hRefSat
              simp only [clauseCtx, hreqA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href] at hVer
              exact ⟨aenvReq, hRefSat, hVer⟩
    rcases hAfterReq with ⟨aenvReq, hRefSat, hVer'⟩
    refine ⟨aenvReq, hRefSat, ?_⟩
    cases hdc : fn.decreasesClause with
    | none => simp only [hdc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer'; exact hVer'
    | some dec =>
      simp only [hdc] at hVer'
      cases ha : absEvalClauseExpr clauseCtx aenvReq clauseFuel dec with
      | none => simp [ha] at hVer'
      | some av =>
        cases av with
        | aF32 => simp [ha] at hVer'
        | aBool _ => simp [ha] at hVer'
        | aInt lo hi =>
          by_cases h0 : liaCertLe 0 lo = true
          · simp only [ha, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer'; exact hVer'
          · simp [ha, h0] at hVer'
  rcases hStep with ⟨aenvReq, hRefSat, hBodyVer⟩
  cases hbRes : absEvalStmts bodyCtx fn.retTy aenvReq fn.body with
  | none => rw [hbRes] at hBodyVer; cases hBodyVer
  | some bRes =>
    simp only [hbRes] at hBodyVer
    cases hbc : bRes.contEnv? with
    | some _ => cases hbr : bRes.retVal? <;> simp [hbc, hbr] at hBodyVer
    | none =>
      cases hbr : bRes.retVal? with
      | none => simp [hbc, hbr] at hBodyVer
      | some retAbs =>
        simp only [hbc, hbr] at hBodyVer
        by_cases hRetTyOk : (tyOfAbsVal retAbs == fn.retTy && absValWellFormed retAbs) = true
        · simp only [hRetTyOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBodyVer
          simp only [Bool.and_eq_true, beq_iff_eq] at hRetTyOk
          have hNoMod : ∀ base, bodyCtx.callerDecVar = some base → stmtsModifyVar base fn.body = false := by
            intro base hdv
            change (match fn.decreasesClause with
              | none => none
              | some e => match e with
                | .var nm => if !stmtsModifyVar nm fn.body then some nm else none
                | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none) = some base at hdv
            cases hde : fn.decreasesClause with
            | none => rw [hde] at hdv; cases hdv
            | some e =>
              rw [hde] at hdv
              cases e with
              | var nm =>
                by_cases hm : (!stmtsModifyVar nm fn.body) = true
                · simp only [hm, ↓reduceIte, Option.some.injEq] at hdv; subst hdv
                  cases hsm : stmtsModifyVar nm fn.body <;> simp_all
                · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hdv; cases hdv
              | litInt _ | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => cases hdv
          rcases absEvalStmts_sound bodyCtx fn.retTy paramEnv hBodyCall fn.body aenvReq paramEnv bRes
            hNoMod (fun _ _ => rfl) hRefSat hbRes with ⟨hBnt, hBterm⟩
          rcases hBterm with ⟨fB, e', hBok, hEsat⟩ | ⟨fB, rv, hBok, hVsat⟩
          · rw [hbc] at hEsat; cases hEsat
          · rw [hbr] at hVsat
            rcases valSatisfiesAbs_ty_wf hVsat with ⟨hRty, hRwf⟩
            have hRty' : typeOfVal rv = fn.retTy := by rw [hRty, hRetTyOk.1]
            have hNoCont : ∀ fuel env', evalCoreStmts prog fuel paramEnv fn.body ≠ .cont env' := by
              intro fuel env' hc
              exact stmtsEval_det.2.1 env' rv hc hBok
            have hEnsPair : ClauseTotalNonTrap prog (envBind paramEnv "result" rv) fn.ensuresClause ∧
                ContractHolds prog (envBind paramEnv "result" rv) fn.ensuresClause := by
              cases hec : fn.ensuresClause with
              | none => exact ⟨trivial, trivial⟩
              | some ens =>
                rw [hec] at hBodyVer
                have hEqT := absValOpt_beq_true_eq hBodyVer
                have hEnsEnv : envSatisfiesAbs (envBind paramEnv "result" rv) (("result", retAbs) :: aenvReq) :=
                  ⟨rfl, hVsat, hRefSat⟩
                rcases absEvalClauseExpr_sound prog ranks clauseFuel clauseCtx (("result", retAbs) :: aenvReq)
                  (envBind paramEnv "result" rv) ens (.aBool (some true)) rfl rfl hLowC hEnsEnv hEqT with ⟨hEnt, fE, vE, hEok, hEsat⟩
                cases vE with
                | vInt _ => cases hEsat
                | vF32 _ => cases hEsat
                | vBool eb =>
                  simp only [valSatisfiesAbs] at hEsat; subst hEsat
                  exact ⟨⟨hEnt, fE, true, hEok⟩, ⟨fE, hEok⟩⟩
            have hRetAbsSat := fnRetAbs_sound hbp hRty' hRwf hEnsPair.2
            exact ⟨hDecOK, hBnt, hNoCont, fB, rv, hBok, hRty', hRwf, hRetAbsSat, hEnsPair.1, hEnsPair.2⟩
        · simp [hRetTyOk] at hBodyVer

private theorem checkSameRankDecreases_sound {prog : WrelaCore} {ranks : List (String × Nat)}
    {ctx : VerifyCtx} {aenv : AbsEnv} {env gEnv : CoreEnv} {callee : CoreFnDecl}
    {cArgs : List CoreExpr} {cArgVals : List CoreVal} {calleeAenv : AbsEnv} {calleeEnv : CoreEnv}
    {dG dCallee : CoreExpr} {fG fC : Nat} {nG nC : Int}
    (hProg : ctx.prog = prog) (hRanks : ctx.ranks = ranks)
    (hDecG : ctx.callerDec? = some dG) (hDecC : callee.decreasesClause = some dCallee)
    (hDecVarImp : ∀ base, ctx.callerDecVar = some base → dG = .var base ∧ envLookup env base = envLookup gEnv base)
    (hLowC : LowerRankOK prog ranks ctx.callerRank)
    (hLowG : LowerRankOK prog ranks (rankOf ranks callee.name))
    (hEnv : envSatisfiesAbs env aenv) (hCalleeSat : envSatisfiesAbs calleeEnv calleeAenv)
    (hNoDup : noDupStrings (callee.params.map (·.name)) = true)
    (hcArgsOk : ∃ f, evalCoreArgs prog f env cArgs = .ok cArgVals)
    (hcBp : bindCoreParams callee.params cArgVals = some calleeEnv)
    (hdgOk : evalCoreExpr prog fG gEnv dG = .ok (.vInt nG))
    (hCok : evalCoreExpr prog fC calleeEnv dCallee = .ok (.vInt nC))
    (hCheck : checkSameRankDecreases ctx aenv callee cArgs calleeAenv = true) :
    nC < nG := by
  unfold checkSameRankDecreases at hCheck
  rw [hDecG, hDecC] at hCheck
  dsimp only at hCheck
  let symFn : Option String → CoreExpr → Bool := fun cvar dc =>
    match cvar with
    | none => false
    | some base =>
      match dc with
      | .var pName =>
        match lookupArgForParam callee.params cArgs pName with
        | some argExpr =>
          match exprRelOffset base argExpr with
          | some d => decide (d < 0)
          | none => false
        | none => false
      | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => false
  by_cases hSym : symFn ctx.callerDecVar dCallee = true
  · unfold symFn at hSym
    cases hdv : ctx.callerDecVar with
    | none => rw [hdv] at hSym; cases hSym
    | some base =>
      rw [hdv] at hSym; dsimp only at hSym
      rcases hDecVarImp base hdv with ⟨hdGVar, hEnvEq⟩
      cases hdC : dCallee with
      | litInt _ | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => rw [hdC] at hSym; cases hSym
      | var pName =>
        rw [hdC] at hSym; dsimp only at hSym
        cases hArgLk : lookupArgForParam callee.params cArgs pName with
        | none => rw [hArgLk] at hSym; cases hSym
        | some argExpr =>
          rw [hArgLk] at hSym; dsimp only at hSym
          cases hRel : exprRelOffset base argExpr with
          | none => rw [hRel] at hSym; cases hSym
          | some d =>
            rw [hRel] at hSym; dsimp only at hSym
            have hdNeg : d < 0 := of_decide_eq_true hSym
            rcases hcArgsOk with ⟨fA, hfA⟩
            rcases lookupArgForParam_eval hNoDup hfA hcBp hArgLk with ⟨vArg, hArgOk, hArgEnvLk⟩
            have hBaseEnv : envLookup gEnv base = some (.vInt nG) := by
              rw [hdGVar] at hdgOk
              cases fG with
              | zero => cases hdgOk
              | succ fG' =>
                simp only [evalCoreExpr] at hdgOk
                cases hlkG : envLookup gEnv base with
                | none => rw [hlkG] at hdgOk; cases hdgOk
                | some vg => rw [hlkG] at hdgOk; simp only [EvalRes.ok.injEq] at hdgOk; subst hdgOk; rfl
            have hEnvBase : envLookup env base = some (.vInt nG) := by rw [hEnvEq, hBaseEnv]
            have hvArgEq := exprRelOffset_sound prog base nG argExpr fA env d vArg hEnvBase hRel hArgOk
            subst hvArgEq
            have hnCEq : nC = nG + d := by
              rw [hdC] at hCok
              cases fC with
              | zero => cases hCok
              | succ fC' =>
                simp only [evalCoreExpr, hArgEnvLk, EvalRes.ok.injEq, CoreVal.vInt.injEq] at hCok
                exact hCok.symm
            omega
  · have hSymF : symFn ctx.callerDecVar dCallee = false := Bool.eq_false_iff.mpr hSym
    change (if symFn ctx.callerDecVar dCallee = true then true else _) = true at hCheck
    rw [hSymF] at hCheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hCheck
    let pureFn : CoreExpr → Bool := fun dg =>
      match dg with
      | .litInt _ => true
      | .var nm => ctx.callerDecVar == some nm
      | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => false
    by_cases hPure : pureFn dG = true
    · change (if !pureFn dG = true then false else _) = true at hCheck
      rw [hPure] at hCheck
      simp at hCheck
      have hSameG : ∃ fG', evalCoreExpr prog fG' env dG = .ok (.vInt nG) := by
        unfold pureFn at hPure
        cases hdG : dG with
        | litInt c =>
          rw [hdG] at hdgOk
          cases fG with
          | zero => cases hdgOk
          | succ fG' => exact ⟨1, hdgOk⟩
        | var nm =>
          rw [hdG] at hPure hdgOk
          have hdv : ctx.callerDecVar = some nm := beq_iff_eq.mp hPure
          have hEnvEq := (hDecVarImp nm hdv).2
          cases fG with
          | zero => cases hdgOk
          | succ fG' =>
            simp only [evalCoreExpr] at hdgOk
            exact ⟨1, by simp only [evalCoreExpr, hEnvEq]; exact hdgOk⟩
        | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => rw [hdG] at hPure; cases hPure
      cases hc1 : absEvalClauseExpr { ctx with callerDec? := some dG, inClause := true } aenv clauseFuel dG with
      | none =>
        rw [hc1] at hCheck
        cases hc2 : absEvalClauseExpr
            { ctx with callerRank := rankOf ctx.ranks callee.name, callerDec? := none, callerDecVar := none, inClause := true }
            calleeAenv clauseFuel dCallee with
        | none => rw [hc2] at hCheck; cases hCheck
        | some av2 => rw [hc2] at hCheck; cases av2 <;> cases hCheck
      | some av1 =>
        cases hc2 : absEvalClauseExpr
            { ctx with callerRank := rankOf ctx.ranks callee.name, callerDec? := none, callerDecVar := none, inClause := true }
            calleeAenv clauseFuel dCallee with
        | none => rw [hc1, hc2] at hCheck; cases av1 <;> cases hCheck
        | some av2 =>
          rw [hc1, hc2] at hCheck
          cases av1 with
          | aF32 => cases av2 <;> cases hCheck
          | aBool _ => cases av2 <;> cases hCheck
          | aInt lCaller hCaller =>
            cases av2 with
            | aF32 => cases hCheck
            | aBool _ => cases hCheck
            | aInt lCallee hCallee =>
              have hltB := liaCertLt_sound hCheck
              rcases absEvalClauseExpr_sound prog ranks clauseFuel { ctx with callerDec? := some dG, inClause := true }
                aenv env dG (.aInt lCaller hCaller) hProg hRanks hLowC hEnv hc1 with ⟨_, f1, v1, h1ok, h1sat⟩
              rcases absEvalClauseExpr_sound prog ranks clauseFuel
                { ctx with callerRank := rankOf ctx.ranks callee.name, callerDec? := none, callerDecVar := none, inClause := true }
                calleeAenv calleeEnv dCallee (.aInt lCallee hCallee) hProg hRanks (by rw [hRanks]; exact hLowG) hCalleeSat hc2 with ⟨_, f2, v2, h2ok, h2sat⟩
              rcases hSameG with ⟨fG', hfG'⟩
              have hv1 := evalCoreExpr_det h1ok hfG'; subst hv1
              have hv2 := evalCoreExpr_det h2ok hCok; subst hv2
              rcases h1sat with ⟨hl1, _, _⟩
              rcases h2sat with ⟨_, hh2, _⟩
              omega
    · have hPureF : pureFn dG = false := Bool.eq_false_iff.mpr hPure
      change (if !pureFn dG = true then false else _) = true at hCheck
      rw [hPureF] at hCheck; simp at hCheck

/-- Two-level stratified induction proving `LowerRankOK prog ranks r` for ALL ranks `r : Nat`! -/
private theorem verifyCoreProg_all_ranks (prog : WrelaCore)
    (hSema : checkCoreProgSema prog = true)
    (hAll : prog.fns.all (verifyCoreFn prog (computeFnRanks prog)) = true) :
    ∀ (r : Nat), LowerRankOK prog (computeFnRanks prog) r := by
  let ranks := computeFnRanks prog
  have hVerFn : ∀ fn ∈ prog.fns, verifyCoreFn prog ranks fn = true := by
    intro fn hmem; rw [List.all_eq_true] at hAll; exact hAll fn hmem
  have hNoDupParams : ∀ fn ∈ prog.fns, noDupStrings (fn.params.map (·.name)) = true := by
    intro fn hmem
    unfold checkCoreProgSema at hSema
    simp only [Bool.and_eq_true, List.all_eq_true] at hSema
    have hfn := hSema.2 fn hmem
    unfold checkCoreFnSema at hfn
    simp only [Bool.and_eq_true] at hfn
    exact hfn.1.1.1.1.1.1.1
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihRank =>
    intro fn hMem hRankLt args paramEnv hbp
    let fnR := rankOf ranks fn.name
    have hLowFnR : LowerRankOK prog ranks fnR := ihRank fnR hRankLt
    -- Phase 1 at rank `fnR`: every function of rank `fnR` has total `requires` & non-negative `decreases`
    have hPhase1 : ∀ g ∈ prog.fns, rankOf ranks g.name = fnR →
        ∀ gArgs gEnv, bindCoreParams g.params gArgs = some gEnv →
          ClauseTotalNonTrap prog gEnv g.requiresClause ∧
          (ContractHolds prog gEnv g.requiresClause → DecreasesTotalNonNeg prog gEnv g.decreasesClause) :=
      fun g hg hgr gArgs gEnv hgbp => verifyCoreFn_phase1 hLowFnR hgr (hVerFn g hg) hgbp
    refine ⟨(hPhase1 fn hMem rfl args paramEnv hbp).1, ?_⟩
    intro hReqHolds
    -- Phase 2: inner strong induction on `m : Nat` for same-rank recursive functions with `decreases < m`
    have hInner : ∀ (m : Nat) (g : CoreFnDecl), g ∈ prog.fns → rankOf ranks g.name = fnR →
        ∀ gArgs gEnv, bindCoreParams g.params gArgs = some gEnv →
          ContractHolds prog gEnv g.requiresClause →
          ∀ dG fG nG, g.decreasesClause = some dG →
            evalCoreExpr prog fG gEnv dG = .ok (.vInt nG) →
            0 ≤ nG → nG.toNat < m →
            FnCallOK prog g gEnv := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihM =>
        intro g hg hgr gArgs gEnv hgbp hgReq dG fG nG hdgEq hdgOk hdgNN hdgLt
        have hgDecOK := (hPhase1 g hg hgr gArgs gEnv hgbp).2 hgReq
        apply verifyCoreFn_body_sound hLowFnR hgr (hVerFn g hg) hgbp hgReq hgDecOK
        -- Build `BodyCallHyp` for `g` using `ihM`!
        intro env hBaseEq
        refine ⟨by change LowerRankOK prog ranks (rankOf ranks g.name); rw [hgr]; exact hLowFnR, ?_⟩
        intro aenv calleeName cArgs cArgVals callee calleeAenv calleeEnv
          hEnv hlk hCalleeRank _ hcArgsOk hcBp hCalleeSat hCheckDec hCalleeReq
        rcases lookupCoreFn_mem hlk with ⟨hCalleeMem, hCalleeNm⟩
        have hCalleeR : rankOf ranks callee.name = fnR := by rw [hCalleeNm, hCalleeRank, hgr]
        have hCalleeDecOK := (hPhase1 callee hCalleeMem hCalleeR cArgVals calleeEnv hcBp).2 hCalleeReq
        -- Extract strict decrease `nC < nG` via `checkSameRankDecreases_sound`!
        cases hdc : callee.decreasesClause with
        | none =>
          unfold checkSameRankDecreases at hCheckDec
          dsimp only at hCheckDec
          rw [hdgEq, hdc] at hCheckDec; cases hCheckDec
        | some dCallee =>
          rw [hdc] at hCalleeDecOK
          rcases hCalleeDecOK with ⟨_, fC, nC, hCok, hCNN⟩
          have hDecVarImp : ∀ base,
              (VerifyCtx.mk prog ranks (rankOf ranks g.name) g.decreasesClause
                (match g.decreasesClause with
                 | none => none
                 | some e => match e with
                   | .var nm => if !stmtsModifyVar nm g.body then some nm else none
                   | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none) false).callerDecVar = some base →
              dG = .var base ∧ envLookup env base = envLookup gEnv base := by
            intro base hdv
            refine ⟨?_, hBaseEq base hdv⟩
            dsimp only at hdv; rw [hdgEq] at hdv
            cases dG with
            | var nm =>
              dsimp only at hdv
              by_cases hm : (!stmtsModifyVar nm g.body) = true
              · simp only [hm, ↓reduceIte, Option.some.injEq] at hdv; subst hdv; rfl
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hdv; cases hdv
            | litInt _ | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => cases hdv
          have hLtInt : nC < nG := checkSameRankDecreases_sound rfl rfl hdgEq hdc hDecVarImp
            (by change LowerRankOK prog ranks (rankOf ranks g.name); rw [hgr]; exact hLowFnR)
            (by rw [hCalleeR]; exact hLowFnR)
            hEnv hCalleeSat (hNoDupParams callee hCalleeMem) hcArgsOk hcBp hdgOk hCok hCheckDec
          have hLtNat : nC.toNat + 1 < m := by omega
          exact ihM (nC.toNat + 1) hLtNat callee hCalleeMem hCalleeR cArgVals calleeEnv hcBp hCalleeReq
            dCallee fC nC hdc hCok hCNN (Nat.lt_succ_self _)
    -- Now conclude `FnCallOK prog fn paramEnv` for `fn`!
    have hFnDecOK := (hPhase1 fn hMem rfl args paramEnv hbp).2 hReqHolds
    cases hfd : fn.decreasesClause with
    | some dF =>
      rw [hfd] at hFnDecOK
      rcases hFnDecOK with ⟨_, fD, nD, hDok, hDNN⟩
      exact hInner (nD.toNat + 1) fn hMem rfl args paramEnv hbp hReqHolds dF fD nD hfd hDok hDNN (Nat.lt_succ_self _)
    | none =>
      apply verifyCoreFn_body_sound hLowFnR rfl (hVerFn fn hMem) hbp hReqHolds hFnDecOK
      intro env _
      refine ⟨hLowFnR, ?_⟩
      intro aenv calleeName cArgs cArgVals callee calleeAenv calleeEnv _ _ _ _ _ _ _ hCheckDec _
      unfold checkSameRankDecreases at hCheckDec
      dsimp only at hCheckDec
      cases hcd : callee.decreasesClause <;> simp [hfd, hcd] at hCheckDec

/-- Whole-program soundness of production `verifyCoreProg`:
    EVERY accepted `WrelaCore` program satisfies `ProgContractsSound`! -/
theorem verifyCoreProg_sound (prog : WrelaCore) (h : verifyCoreProg prog = true) :
    ProgContractsSound prog := by
  unfold verifyCoreProg at h
  by_cases hSema : checkCoreProgSema prog = true
  · simp only [hSema, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hAllRanks := verifyCoreProg_all_ranks prog hSema h
    have hNoDup : noDupStrings (prog.fns.map (·.name)) = true := by
      unfold checkCoreProgSema at hSema
      simp only [Bool.and_eq_true] at hSema; exact hSema.1
    refine ⟨hSema, ?_⟩
    intro fn hMem args paramEnv hbp
    have hRankFn := hAllRanks (rankOf (computeFnRanks prog) fn.name + 1) fn hMem (Nat.lt_succ_self _) args paramEnv hbp
    refine ⟨hRankFn.1, ?_⟩
    intro hReqHolds
    rcases hRankFn.2 hReqHolds with ⟨hDecOK, hBnt, hBnc, fB, rv, hBok, hRty, hRwf, _, hEnsNT, hEnsHolds⟩
    have hLk := lookupCoreFn_of_mem hNoDup hMem
    have hTyOk : (typeOfVal rv == fn.retTy && valWellFormed rv) = true := by
      rw [hRty, hRwf]; simp
    have hFnOk : evalCoreFn prog (fB + 1) fn.name args = .ok rv := by
      simp [evalCoreFn, hLk, hbp, hBok, hTyOk]
    refine ⟨hDecOK, ?_, ⟨fB + 1, rv, hFnOk, hRty, hRwf⟩, ?_⟩
    · intro fuel
      cases fuel with
      | zero => intro hc; cases hc
      | succ f =>
        simp only [evalCoreFn, hLk, hbp]
        cases hb : evalCoreStmts prog f paramEnv fn.body with
        | trap => exact absurd hb (hBnt f)
        | cont e' => exact absurd hb (hBnc f e')
        | outOfFuel => intro hc; cases hc
        | ret v' =>
          have hv' := stmtsEval_det.2.2 v' rv hb hBok; subst hv'
          simp [hTyOk]
    · intro fuel v hEvalOk
      have hvEq := evalCoreFn_det hEvalOk hFnOk
      subst hvEq
      exact ⟨hEnsNT, hEnsHolds⟩
  · have hSemaF : checkCoreProgSema prog = false := by cases hs : checkCoreProgSema prog <;> simp_all
    simp [hSemaF] at h

-- ============================================================================
-- Section 7: Infinite Parametric Acceptance Families & Top-Level Witness
-- ============================================================================

private theorem inI64Range_of_bounds {n : Int} (hlo : i64Min ≤ n) (hhi : n ≤ i64Max) :
    inI64Range n = true := by
  unfold inI64Range; rw [decide_eq_true_eq]; exact ⟨hlo, hhi⟩

private theorem liaCertLt_false_of_ge {a b : Int} (h : b ≤ a) : liaCertLt a b = false := by
  cases hc : liaCertLt a b with
  | false => rfl
  | true => exfalso; have := liaCertLt_sound hc; omega

private theorem liaCertLe_false_of_gt {a b : Int} (h : b < a) : liaCertLe a b = false := by
  cases hc : liaCertLe a b with
  | false => rfl
  | true => exfalso; have := liaCertLe_sound hc; omega

/-- Shared helper for `refineEnvBool [(nm, aInt i64Min i64Max)] (0 <= nm && nm <= bound) true`. -/
private theorem refine_nonneg_upper (nm : String) (bound : Int) (h0 : 0 ≤ bound) (hb : inI64Range bound = true) :
    refineEnvBool [(nm, AbsVal.aInt i64Min i64Max)]
      (CoreExpr.binOp CoreBinOp.and
        (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var nm))
        (CoreExpr.binOp CoreBinOp.le (CoreExpr.var nm) (CoreExpr.litInt bound))) true =
    RefineRes.reachable [(nm, AbsVal.aInt 0 bound)] := by
  have h0Rng : inI64Range 0 = true := by decide
  have hmaxRng : inI64Range i64Max = true := by decide
  have h0LeMax : (0 : Int) ≤ i64Max := by decide
  have hLia1 : liaCertLt i64Max 0 = false := liaCertLt_false_of_ge h0LeMax
  have hLia2 : liaCertLt bound 0 = false := liaCertLt_false_of_ge h0
  have hmax1 : max i64Min 0 = 0 := by decide
  have hmin1 : min i64Max i64Max = i64Max := by decide
  have hmax2 : max 0 i64Min = 0 := by decide
  have hmin2 : min i64Max bound = bound := by
    have hr := of_decide_eq_true hb; omega
  simp [refineEnvBool, refineCmpTrue, refineVarCmpConst, swapRelOp, tightenIntVar,
    absEnvLookup, absEnvUpdate, h0Rng, hmaxRng, hb, h0LeMax, h0, hLia1, hLia2,
    hmax1, hmin1, hmax2, hmin2]

/-- Shared helper for `absEvalClauseExpr` of `(0 <= nm && nm <= bound)` on `[(nm, aInt i64Min i64Max)]`. -/
private theorem absEval_nonneg_upper (ctx : VerifyCtx) (nm : String) (bound : Int)
    (h0 : 0 ≤ bound) (hb : inI64Range bound = true) (hLtMax : bound < i64Max) :
    absEvalClauseExpr ctx [(nm, AbsVal.aInt i64Min i64Max)] 32
      (CoreExpr.binOp CoreBinOp.and
        (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var nm))
        (CoreExpr.binOp CoreBinOp.le (CoreExpr.var nm) (CoreExpr.litInt bound))) =
    some (AbsVal.aBool none) := by
  have h0Rng : inI64Range 0 = true := by decide
  have hmaxRng : inI64Range i64Max = true := by decide
  have h0LeMax : (0 : Int) ≤ i64Max := by decide
  have hLia1 : liaCertLe 0 i64Min = false := liaCertLe_false_of_gt (by decide)
  have hLia2 : liaCertLt i64Max 0 = false := liaCertLt_false_of_ge h0LeMax
  have hLia3 : liaCertLe i64Max bound = false := liaCertLe_false_of_gt hLtMax
  have hLia4 : liaCertLt bound 0 = false := liaCertLt_false_of_ge h0
  have hmax1 : max i64Min 0 = 0 := by decide
  have hmin1 : min i64Max i64Max = i64Max := by decide
  have hRefL : refineEnvBool [(nm, AbsVal.aInt i64Min i64Max)]
      (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var nm)) true =
      RefineRes.reachable [(nm, AbsVal.aInt 0 i64Max)] := by
    simp [refineEnvBool, refineCmpTrue, refineVarCmpConst, swapRelOp, tightenIntVar,
      absEnvLookup, absEnvUpdate, h0Rng, hmaxRng, h0LeMax, hLia2, hmax1, hmin1]
  simp [absEvalClauseExpr, absEnvLookup, absEvalBinOp, h0Rng, hb, hLia1, hLia2, hRefL, hLia3, hLia4]

private theorem absValBoolTrue_beq :
    (AbsVal.aBool (some true) == AbsVal.aBool (some true)) = true := rfl

private theorem absValOptBoolTrue_beq :
    (some (AbsVal.aBool (some true)) == some (AbsVal.aBool (some true))) = true := rfl

theorem verifyCoreProg_canonical : verifyCoreProg canonicalCoreProg = true := by
  have hSema : checkCoreProgSema canonicalCoreProg = true := by decide
  have hRanks : computeFnRanks canonicalCoreProg = [("clamp_nonneg", 0)] := by decide
  have h0Rng : inI64Range 0 = true := by decide
  have h1Rng : inI64Range 1 = true := by decide
  have hMaxRng : inI64Range i64Max = true := by decide
  have h0LeMax : (0 : Int) ≤ i64Max := by decide
  have hLia1 : liaCertLe 0 i64Min = false := liaCertLe_false_of_gt (by decide)
  have hLia2 : liaCertLt i64Max 0 = false := liaCertLt_false_of_ge h0LeMax
  have hLia3 : liaCertLe 0 1 = true := liaCertLe_of_le (by omega)
  have hLia4 : liaCertLe 0 0 = true := liaCertLe_of_le (Int.le_refl 0)
  have hmax1 : max i64Min 0 = 0 := by decide
  have hmin1 : min i64Max i64Max = i64Max := by decide
  unfold verifyCoreProg
  rw [hSema, hRanks]
  simp [canonicalCoreProg, canonicalCoreAst, verifyCoreFn, initialParamAenv, absValOfTy, rankOf,
    clauseFuel, absEvalClauseExpr, absEnvLookup, absEvalBinOp, refineEnvBool, refineCmpTrue,
    refineVarCmpConst, swapRelOp, tightenIntVar, absEnvUpdate, absEvalStmts, absEvalStmt,
    absEvalExpr, tyOfAbsVal, absValWellFormed, h0Rng, h1Rng, hMaxRng, h0LeMax,
    hLia1, hLia2, hLia3, hLia4, hmax1, hmin1, absValBoolTrue_beq]

theorem verifyCoreProg_addFamily (fnName : String) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ 1000000) :
    verifyCoreProg (mkAddConstProg fnName k) = true := by
  have hkRng : inI64Range k = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
  have hkSumRng : inI64Range (1000000 + k) = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
  have h0Rng : inI64Range 0 = true := by decide
  have h1MRng : inI64Range 1000000 = true := by decide
  have hLia4 : liaCertLe 0 k = true := liaCertLe_of_le h0
  have hSema : checkCoreProgSema (mkAddConstProg fnName k) = true := by
    unfold checkCoreProgSema mkAddConstProg checkCoreFnSema
    simp [noDupStrings, inferCoreExprTy, checkBinOpTy, tyEnvLookup, checkCoreStmtsTy, checkCoreStmtTy,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, lookupCoreFn, lookupCoreFn.go,
      canReachFnWorklist, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls,
      h0Rng, h1MRng, hkRng]
  have hRanks : computeFnRanks (mkAddConstProg fnName k) = [(fnName, 0)] := by
    unfold computeFnRanks mkAddConstProg
    simp [relaxRanksFuel, relaxRanksOnce, rankOf, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls]
  have hReqT := absEval_nonneg_upper
    { prog := mkAddConstProg fnName k, ranks := [(fnName, 0)], callerRank := 0, callerDec? := none, callerDecVar := none, inClause := true }
    "x" 1000000 (by omega) h1MRng (by decide)
  have hRef := refine_nonneg_upper "x" 1000000 (by omega) h1MRng
  unfold verifyCoreProg
  rw [hSema, hRanks]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change verifyCoreFn (mkAddConstProg fnName k) [(fnName, 0)]
      { isPub := true, kind := FnKind.regularFn, name := fnName,
        params := [{ name := "x", ty := CoreTy.tyI64 }], retTy := CoreTy.tyI64,
        requiresClause := some (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "x"))
          (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "x") (CoreExpr.litInt 1000000))),
        ensuresClause := some (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "result")),
        decreasesClause := none,
        body := [CoreStmt.letBind "y" (CoreExpr.binOp CoreBinOp.add (CoreExpr.var "x") (CoreExpr.litInt k)),
          CoreStmt.ret (CoreExpr.var "y")] } && true = true
  unfold verifyCoreFn
  simp only [initialParamAenv, List.map_cons, List.map_nil, absValOfTy, rankOf, beq_self_eq_true,
    List.find?_cons_of_pos, clauseFuel]
  rw [hReqT, hRef]
  have hkLeSum : k ≤ 1000000 + k := by omega
  simp [absEvalStmts, absEvalStmt, absEvalExpr, absEnvLookup, absEvalBinOp,
    hkRng, hkSumRng, h0Rng, tyOfAbsVal, absValWellFormed, joinOptVal,
    absEvalClauseExpr, hLia4, hkLeSum, absValBoolTrue_beq]

theorem verifyCoreProg_whileFamily (fnName : String) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ 1000000) :
    verifyCoreProg (mkWhileCountdownProg fnName k) = true := by
  have hkRng : inI64Range k = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
  have h0Rng : inI64Range 0 = true := by decide
  have h1Rng : inI64Range 1 = true := by decide
  have hSema : checkCoreProgSema (mkWhileCountdownProg fnName k) = true := by
    unfold checkCoreProgSema mkWhileCountdownProg checkCoreFnSema
    simp [noDupStrings, inferCoreExprTy, checkBinOpTy, tyEnvLookup, checkCoreStmtsTy, checkCoreStmtTy,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, lookupCoreFn, lookupCoreFn.go,
      canReachFnWorklist, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls,
      h0Rng, h1Rng, hkRng]
  have hRanks : computeFnRanks (mkWhileCountdownProg fnName k) = [(fnName, 0)] := by
    unfold computeFnRanks mkWhileCountdownProg
    simp [relaxRanksFuel, relaxRanksOnce, rankOf, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls]
  have hReqT := absEval_nonneg_upper
    { prog := mkWhileCountdownProg fnName k, ranks := [(fnName, 0)], callerRank := 0, callerDec? := none, callerDecVar := none, inClause := true }
    "n" k h0 hkRng (by unfold i64Max; omega)
  have hRef := refine_nonneg_upper "n" k h0 hkRng
  have hLia00Le : liaCertLe 0 0 = true := liaCertLe_of_le (Int.le_refl 0)
  have hLia00Lt : liaCertLt 0 0 = false := liaCertLt_false_of_ge (Int.le_refl 0)
  unfold verifyCoreProg
  rw [hSema, hRanks]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change verifyCoreFn (mkWhileCountdownProg fnName k) [(fnName, 0)]
      { isPub := true, kind := FnKind.regularFn, name := fnName,
        params := [{ name := "n", ty := CoreTy.tyI64 }], retTy := CoreTy.tyI64,
        requiresClause := some (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "n"))
          (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "n") (CoreExpr.litInt k))),
        ensuresClause := some (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "result") (CoreExpr.litInt 0)),
        decreasesClause := none,
        body := [CoreStmt.whileStmt (CoreExpr.binOp CoreBinOp.gt (CoreExpr.var "n") (CoreExpr.litInt 0))
          (some (CoreExpr.binOp CoreBinOp.ge (CoreExpr.var "n") (CoreExpr.litInt 0)))
          [CoreStmt.assign "n" (CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "n") (CoreExpr.litInt 1))],
          CoreStmt.ret (CoreExpr.var "n")] } && true = true
  unfold verifyCoreFn
  simp only [initialParamAenv, List.map_cons, List.map_nil, absValOfTy, rankOf, beq_self_eq_true,
    List.find?_cons_of_pos, clauseFuel]
  rw [hReqT, hRef]
  by_cases hk0 : k = 0
  · subst hk0
    simp [absEvalStmts, absEvalStmt, absEvalExpr, absEnvLookup, absEvalBinOp,
      h0Rng, hLia00Le, hLia00Lt, tyOfAbsVal, absValWellFormed, joinOptVal, absEvalClauseExpr,
      absValBoolTrue_beq]
  · have hkPos : 1 ≤ k := by omega
    have hkSubRng : inI64Range (k - 1) = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
    have hLiaK0Le : liaCertLe k 0 = false := liaCertLe_false_of_gt (by omega)
    have hLiaK1 : liaCertLt k 1 = false := liaCertLt_false_of_ge hkPos
    have hRefT : refineEnvBool [("n", AbsVal.aInt 0 k)]
        (CoreExpr.binOp CoreBinOp.gt (CoreExpr.var "n") (CoreExpr.litInt 0)) true =
        RefineRes.reachable [("n", AbsVal.aInt 1 k)] := by
      have hmax1 : max (0 : Int) 1 = 1 := by decide
      have hminK : min k i64Max = k := by unfold i64Max; omega
      simp [refineEnvBool, refineCmpTrue, refineVarCmpConst, tightenIntVar, absEnvLookup, absEnvUpdate,
        h0Rng, h1Rng, hkRng, hmax1, hminK, hLiaK1, hkPos]
    have hRefF : refineEnvBool [("n", AbsVal.aInt 0 k)]
        (CoreExpr.binOp CoreBinOp.gt (CoreExpr.var "n") (CoreExpr.litInt 0)) false =
        RefineRes.reachable [("n", AbsVal.aInt 0 0)] := by
      have hmax0 : max 0 i64Min = 0 := by unfold i64Min; omega
      have hmin0 : min k 0 = 0 := by omega
      simp [refineEnvBool, flipRelOp, refineCmpTrue, refineVarCmpConst, tightenIntVar, absEnvLookup,
        absEnvUpdate, h0Rng, hmax0, hmin0, hLia00Lt]
    have hVar : findLoopVariant [("n", AbsVal.aInt 0 k)]
        [CoreStmt.assign "n" (CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "n") (CoreExpr.litInt 1))] =
        some ("n", true) := by
      simp [findLoopVariant, findLoopVariantAux, absEnvLookup, stmtsStrictlyProgressVar,
        stmtsTrackDelta, stmtTrackDelta, exprRelOffset]
    have hStep2 : k - 1 ≤ k := by omega
    simp [absEvalStmts, absEvalStmt, absEvalExpr, absEnvLookup, absEvalBinOp,
      h0Rng, h1Rng, hkSubRng, hLia00Le, hLia00Lt, hLiaK0Le, hkPos,
      hRefT, hRefF, absEnvUpdate, absEnvRestore, absEnvLe, absValLe, hVar,
      tyOfAbsVal, absValWellFormed, joinOptVal, absEvalClauseExpr, hStep2,
      absValBoolTrue_beq]

theorem verifyCoreProg_recFamily (fnName : String) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ 1000000) :
    verifyCoreProg (mkCountdownRecProg fnName k) = true := by
  have hkRng : inI64Range k = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
  have h0Rng : inI64Range 0 = true := by decide
  have h1Rng : inI64Range 1 = true := by decide
  have hSema : checkCoreProgSema (mkCountdownRecProg fnName k) = true := by
    unfold checkCoreProgSema mkCountdownRecProg checkCoreFnSema
    simp [noDupStrings, inferCoreExprTy, checkBinOpTy, fnKindCallAllowed, tyEnvLookup,
      checkCoreStmtsTy, checkCoreStmtTy, checkCallArgsTy, lookupCoreFn, lookupCoreFn.go,
      stmtsAlwaysReturn, stmtAlwaysReturns, canReachFn, canReachFnWorklist, fnAllCalls,
      optExprCalls, stmtsCalls, stmtCalls, exprCalls, exprListCalls, h0Rng, h1Rng, hkRng]
  have hRanks : computeFnRanks (mkCountdownRecProg fnName k) = [(fnName, 0)] := by
    unfold computeFnRanks mkCountdownRecProg
    simp [relaxRanksFuel, relaxRanksOnce, rankOf, canReachFn, canReachFnWorklist,
      lookupCoreFn, lookupCoreFn.go, fnAllCalls, optExprCalls, stmtsCalls, stmtCalls, exprCalls, exprListCalls]
  have hReqT := absEval_nonneg_upper
    { prog := mkCountdownRecProg fnName k, ranks := [(fnName, 0)], callerRank := 0, callerDec? := none, callerDecVar := none, inClause := true }
    "x" k h0 hkRng (by unfold i64Max; omega)
  have hRef := refine_nonneg_upper "x" k h0 hkRng
  have hLia00Le : liaCertLe 0 0 = true := liaCertLe_of_le (Int.le_refl 0)
  have hLia00Lt : liaCertLt 0 0 = false := liaCertLt_false_of_ge (Int.le_refl 0)
  have hLia0k : liaCertLt k 0 = false := liaCertLt_false_of_ge h0
  have hNoModX : stmtsModifyVar "x"
      [CoreStmt.ifStmt (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0))
        [CoreStmt.ret (CoreExpr.litInt 0)]
        [CoreStmt.ret (CoreExpr.call fnName [CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "x") (CoreExpr.litInt 1)])]] = false := rfl
  have hRetAbs : fnRetAbs {
      isPub := true, kind := FnKind.regularFn, name := fnName,
      params := [{ name := "x", ty := CoreTy.tyI64 }], retTy := CoreTy.tyI64,
      requiresClause := some (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "x"))
        (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "x") (CoreExpr.litInt k))),
      ensuresClause := some (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "result") (CoreExpr.litInt 0)),
      decreasesClause := some (CoreExpr.var "x"),
      body := [CoreStmt.ifStmt (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0))
        [CoreStmt.ret (CoreExpr.litInt 0)]
        [CoreStmt.ret (CoreExpr.call fnName [CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "x") (CoreExpr.litInt 1)])]]
    } = AbsVal.aInt 0 0 := by
    have hmax0 : max i64Min 0 = 0 := by decide
    have hmin0 : min i64Max 0 = 0 := by decide
    simp [fnRetAbs, absValOfTy, initialParamAenv, refineEnvBool, refineCmpTrue, refineVarCmpConst,
      tightenIntVar, absEnvLookup, absEnvUpdate, h0Rng, hLia00Lt, hmax0, hmin0,
      absValWellFormed, tyOfAbsVal]
  unfold verifyCoreProg
  rw [hSema, hRanks]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change verifyCoreFn (mkCountdownRecProg fnName k) [(fnName, 0)]
      { isPub := true, kind := FnKind.regularFn, name := fnName,
        params := [{ name := "x", ty := CoreTy.tyI64 }], retTy := CoreTy.tyI64,
        requiresClause := some (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "x"))
          (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "x") (CoreExpr.litInt k))),
        ensuresClause := some (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "result") (CoreExpr.litInt 0)),
        decreasesClause := some (CoreExpr.var "x"),
        body := [CoreStmt.ifStmt (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0))
          [CoreStmt.ret (CoreExpr.litInt 0)]
          [CoreStmt.ret (CoreExpr.call fnName [CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "x") (CoreExpr.litInt 1)])]] } && true = true
  unfold verifyCoreFn
  simp only [initialParamAenv, List.map_cons, List.map_nil, absValOfTy, rankOf, beq_self_eq_true,
    List.find?_cons_of_pos, clauseFuel]
  rw [hReqT, hRef]
  by_cases hk0 : k = 0
  · subst hk0
    simp [absEvalClauseExpr, absEnvLookup, hLia00Le, absEvalStmts, absEvalStmt,
      absEvalExpr, absEvalBinOp, h0Rng, hLia00Lt, refineEnvBool, refineCmpTrue, refineVarCmpConst,
      tightenIntVar, absEnvUpdate, tyOfAbsVal, absValWellFormed, combineBranchRes,
      absValBoolTrue_beq]
  · have hkPos : 1 ≤ k := by omega
    have hkSubRng : inI64Range (k - 1) = true := inI64Range_of_bounds (by unfold i64Min; omega) (by unfold i64Max; omega)
    have h0NeK : (0 == k) = false := beq_false_of_ne (by omega)
    have hLiaK1 : liaCertLt k 1 = false := liaCertLt_false_of_ge hkPos
    have hLiaSubK : liaCertLe (k - 1) k = true := liaCertLe_of_le (by omega)
    have hRefT : refineEnvBool [("x", AbsVal.aInt 0 k)]
        (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0)) true =
        RefineRes.reachable [("x", AbsVal.aInt 0 0)] := by
      have hmin0 : min k 0 = 0 := by omega
      simp [refineEnvBool, refineCmpTrue, refineVarCmpConst, tightenIntVar, absEnvLookup, absEnvUpdate,
        h0Rng, hmin0, hLia00Lt]
    have hRefF : refineEnvBool [("x", AbsVal.aInt 0 k)]
        (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0)) false =
        RefineRes.reachable [("x", AbsVal.aInt 1 k)] := by
      have hmax1 : max (0 : Int) 1 = 1 := by decide
      have hminK : min k k = k := by omega
      simp [refineEnvBool, flipRelOp, refineCmpTrue, refineVarCmpConst, tightenNeIntVar, tightenIntVar,
        absEnvLookup, absEnvUpdate, h0Rng, h1Rng, hkRng, hmax1, hminK, hLiaK1, hkPos, hk0]
    have hLkFn : lookupCoreFn (mkCountdownRecProg fnName k) fnName = some {
        isPub := true, kind := FnKind.regularFn, name := fnName,
        params := [{ name := "x", ty := CoreTy.tyI64 }], retTy := CoreTy.tyI64,
        requiresClause := some (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "x"))
          (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "x") (CoreExpr.litInt k))),
        ensuresClause := some (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "result") (CoreExpr.litInt 0)),
        decreasesClause := some (CoreExpr.var "x"),
        body := [CoreStmt.ifStmt (CoreExpr.binOp CoreBinOp.eq (CoreExpr.var "x") (CoreExpr.litInt 0))
          [CoreStmt.ret (CoreExpr.litInt 0)]
          [CoreStmt.ret (CoreExpr.call fnName [CoreExpr.binOp CoreBinOp.sub (CoreExpr.var "x") (CoreExpr.litInt 1)])]]
      } := by
      simp [lookupCoreFn, lookupCoreFn.go, mkCountdownRecProg]
    have hCalleeReq : absEvalClauseExpr
        { prog := mkCountdownRecProg fnName k, ranks := [(fnName, 0)], callerRank := 0, callerDec? := none, callerDecVar := none, inClause := true }
        [("x", AbsVal.aInt 0 (k - 1))] clauseFuel
        (CoreExpr.binOp CoreBinOp.and (CoreExpr.binOp CoreBinOp.le (CoreExpr.litInt 0) (CoreExpr.var "x"))
          (CoreExpr.binOp CoreBinOp.le (CoreExpr.var "x") (CoreExpr.litInt k))) =
        some (AbsVal.aBool (some true)) := by
      simp [clauseFuel, absEvalClauseExpr, absEnvLookup, absEvalBinOp, h0Rng, hkRng, hLia00Le, hLiaSubK]
    simp [absEvalClauseExpr, absEnvLookup, hLia00Le, hNoModX, absEvalStmts, absEvalStmt,
      absEvalExpr, absEvalArgs, absEvalBinOp, h0Rng, h1Rng, hkSubRng, h0NeK, hLia00Lt, hLia0k, hkPos,
      hRefT, hRefF, hLkFn, bindParamAenv, rankOf, checkSameRankDecreases,
      lookupArgForParam, exprRelOffset, hCalleeReq, hRetAbs,
      tyOfAbsVal, absValWellFormed, combineBranchRes, joinOptEnv, joinOptVal, absValJoin,
      absValBoolTrue_beq]

/-- Top-level Stage B Pure-Kernel Verification Theorem directly binding production
    `Wrela.Impl.Frontend.CoreVerify.runtimeCoreVerifierImpl` to `VerifiedCoreSemantics`! -/
theorem verifiedCoreSemanticsWitness : VerifiedCoreSemantics runtimeCoreVerifierImpl := {
  verifySound        := verifyCoreProg_sound
  verifyAcceptsCanon := verifyCoreProg_canonical
  verifyAddFamily    := verifyCoreProg_addFamily
  verifyWhileFamily  := verifyCoreProg_whileFamily
  verifyRecFamily    := verifyCoreProg_recFamily
  liaCertSound       := proveLiaFarkasCert_sound 64
  liaParametric      := proveLiaFarkasCert_parametric 64
  egraphCertSound    := proveCoreAlgEq_sound 32
  egraphParametric   := proveCoreAlgEq_parametric
  propCertSound      := provePropRupCert_sound 256
  propParametric     := provePropRupCert_parametric
  obsExact           := fun _ => rfl
  obsDet             := fun _ => rfl
}

end Wrela.Proof.CoreSemantics

