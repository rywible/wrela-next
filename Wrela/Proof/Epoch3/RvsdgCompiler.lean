/-
Epoch 3 Link 1 & End-to-End Pure-Kernel Verification: `VerifiedRvsdgCompiler runtimeRvsdgCompilerImpl`
(`Wrela.Proof.Epoch3.RvsdgCompiler`).

Proves directly against production `Wrela.Impl.Ir.Rvsdg.runtimeRvsdgCompilerImpl`:
1. Link 1 (`rejectsInvalidMod`, `completeOnValidMod`, `completeOnValidExpr`, `lowerModWellFormed`,
   `lowerExprWellFormed`, `lowerFullCoreExpr_sound`, `lowerFullCoreModule_sound`): full operational
   refinement of `FullCoreExpr` AND `FullCoreStmt` (`letBind`, `ifStmt` CPS early-return & fallthrough,
   `simStore`, `outboxEmit`, `ret`) into well-formed Dual RVSDG.
2. Link 2 (`checkRewriteMatches`, `tierARewriteBidirectional`, `tierCRewriteEnclosed`) from
   `Wrela.Proof.Epoch3.RvsdgRewrites`.
3. Link 3 (`completeOnValidEmit`, `emitWreelValid`, `emitWreelSimRefines`, `emitWreelFieldRefines`,
   `obsMatches`) from `Wrela.Proof.Epoch3.RvsdgEmit`.
4. Assembles `verifiedRvsdgCompilerRuntime : VerifiedRvsdgCompiler runtimeRvsdgCompilerImpl`.

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Impl.Ir.Rvsdg
import Wrela.Proof.Epoch3.RvsdgRewrites
import Wrela.Proof.Epoch3.RvsdgEmit

namespace Wrela.Proof.Epoch3.RvsdgCompiler

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Impl.Ir.Rvsdg
open Wrela.Proof.Epoch3.RvsdgRewrites
open Wrela.Proof.Epoch3.RvsdgEmit

-- ============================================================================
-- Section 1: `-0.0` `f12` Canonicalization & Expression Lowering Completeness
-- ============================================================================

private theorem isValidF12Imm13_canon (imm : BitVec 13) (hFin : isFiniteF12 imm = true) :
    isValidF12Imm13 (if (imm &&& 0x0FFF#13) == 0x0800#13 then 0x0000#13 else imm) = true := by
  by_cases hNeg0 : ((imm &&& 0x0FFF#13) == 0x0800#13) = true
  · simp only [hNeg0, ↓reduceIte]; decide
  · have hNeg0F : ((imm &&& 0x0FFF#13) == 0x0800#13) = false := Bool.eq_false_iff.mpr hNeg0
    simp only [hNeg0F, Bool.false_eq_true, ↓reduceIte]
    unfold isValidF12Imm13
    unfold isFiniteF12 at hFin
    have hNe : ((imm &&& 0x0FFF#13) != 0x0800#13) = true := by
      simp [bne, hNeg0F]
    simp [hFin, hNe]

private theorem constF12_canon (imm : BitVec 13) (hFin : isFiniteF12 imm = true) :
    (FluxDomain.constF12 (if (imm &&& 0x0FFF#13) == 0x0800#13 then 0x0000#13 else imm) : MicroScalar) =
      FluxDomain.constF12 imm := by
  by_cases hNeg0 : ((imm &&& 0x0FFF#13) == 0x0800#13) = true
  · simp only [hNeg0, ↓reduceIte]
    have hMask : imm &&& 0x0FFF#13 = 0x0800#13 := beq_iff_eq.mp hNeg0
    have hExp0 : ((imm >>> 6) &&& 0x1F#13) = 0#13 := by
      have h1 : (((imm &&& 0x0FFF#13) >>> 6) &&& 0x1F#13) = 0#13 := by rw [hMask]; decide
      rw [← h1]
      apply BitVec.eq_of_getElem_eq; intro i hi
      have hcases :
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hDec : decodeF12Micro imm = 0 := by
      unfold decodeF12Micro
      have hExpNat : ((imm >>> 6) &&& 0x1F#13).toNat = 0 := by rw [hExp0]; rfl
      simp [hExpNat]
    show (if isFiniteF12 0x0000#13 then ({ val := decodeF12Micro 0x0000#13, finite := true } : MicroScalar)
          else { val := 0, finite := false }) =
         (if isFiniteF12 imm then { val := decodeF12Micro imm, finite := true }
          else { val := 0, finite := false })
    simp only [hFin, ↓reduceIte, hDec]
    decide
  · have hNeg0F : ((imm &&& 0x0FFF#13) == 0x0800#13) = false := Bool.eq_false_iff.mpr hNeg0
    simp only [hNeg0F, Bool.false_eq_true, ↓reduceIte]

private theorem lowerFullCoreExprList_length {es : List FullCoreExpr} {rs : List RvsdgNode}
    (h : lowerFullCoreExprList es = some rs) : rs.length = es.length := by
  induction es generalizing rs with
  | nil => simp only [lowerFullCoreExprList, Option.some.injEq] at h; subst h; rfl
  | cons e rest ih =>
    simp only [lowerFullCoreExprList] at h
    cases he : lowerFullCoreExpr e with
    | none => rw [he] at h; cases h
    | some r =>
      cases hrest : lowerFullCoreExprList rest with
      | none => rw [he, hrest] at h; cases h
      | some rs' =>
        rw [he, hrest] at h; simp only [Option.some.injEq] at h; subst h
        simp [ih hrest]

mutual
theorem completeOnValidExpr_any (allowSim : Bool) :
    ∀ (e : FullCoreExpr), fullCoreExprValid allowSim e = true → exprCalls e = [] →
      (lowerFullCoreExpr e).isSome = true
  | .litI64 _, _, _ => rfl
  | .litU32 _, _, _ => rfl
  | .litF12 imm, hv, _ => by
    simp only [fullCoreExprValid] at hv
    simp only [lowerFullCoreExpr, hv, ↓reduceIte, Option.isSome_some]
  | .litBool _, _, _ => rfl
  | .litEnum tag, hv, _ => by
    simp only [fullCoreExprValid, decide_eq_true_eq] at hv
    simp only [lowerFullCoreExpr, hv, ↓reduceIte, Option.isSome_some]
  | .var _, _, _ => rfl
  | .prim op args, hv, hc => by
    simp only [fullCoreExprValid, Bool.and_eq_true] at hv
    simp only [exprCalls] at hc
    rcases Option.isSome_iff_exists.mp (completeOnValidExprList_any allowSim args hv.2 hc) with ⟨rs, hrs⟩
    simp only [lowerFullCoreExpr, hv.1, ↓reduceIte, hrs, Option.map_some, Option.isSome_some]
  | .mkStruct fs, hv, hc => by
    simp only [fullCoreExprValid] at hv
    simp only [exprCalls] at hc
    rcases Option.isSome_iff_exists.mp (completeOnValidExprList_any allowSim fs hv hc) with ⟨rs, hrs⟩
    simp only [lowerFullCoreExpr, hrs, Option.map_some, Option.isSome_some]
  | .proj b idx, hv, hc => by
    simp only [fullCoreExprValid] at hv
    simp only [exprCalls] at hc
    rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim b hv hc) with ⟨rb, hrb⟩
    simp only [lowerFullCoreExpr, hrb, Option.map_some, Option.isSome_some]
  | .ifExpr c t e, hv, hc => by
    simp only [fullCoreExprValid, Bool.and_eq_true] at hv
    simp only [exprCalls, List.append_eq_nil_iff] at hc
    rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim c hv.1.1 hc.1.1) with ⟨rc, hrc⟩
    rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim t hv.1.2 hc.1.2) with ⟨rt, hrt⟩
    rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim e hv.2 hc.2) with ⟨re, hre⟩
    simp only [lowerFullCoreExpr, hrc, hrt, hre, Option.isSome_some]
  | .call _ _, _, hc => by simp [exprCalls] at hc
  | .simLoad off, hv, _ => by
    simp only [fullCoreExprValid, Bool.and_eq_true] at hv
    simp only [lowerFullCoreExpr, hv.2, ↓reduceIte, Option.isSome_some]

theorem completeOnValidExprList_any (allowSim : Bool) :
    ∀ (es : List FullCoreExpr), fullCoreExprListValid allowSim es = true → exprListCalls es = [] →
      (lowerFullCoreExprList es).isSome = true
  | [], _, _ => rfl
  | e :: rest, hv, hc => by
    simp only [fullCoreExprListValid, Bool.and_eq_true] at hv
    simp only [exprListCalls, List.append_eq_nil_iff] at hc
    rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim e hv.1 hc.1) with ⟨r, hr⟩
    rcases Option.isSome_iff_exists.mp (completeOnValidExprList_any allowSim rest hv.2 hc.2) with ⟨rs, hrs⟩
    simp only [lowerFullCoreExprList, hr, hrs, Option.isSome_some]
end

mutual
theorem lowerExprWellFormed_proof :
    ∀ (e : FullCoreExpr) (r : RvsdgNode), lowerFullCoreExpr e = some r → r.wellFormed = true
  | .litI64 _, r, h => by simp only [lowerFullCoreExpr, Option.some.injEq] at h; subst h; rfl
  | .litU32 _, r, h => by simp only [lowerFullCoreExpr, Option.some.injEq] at h; subst h; rfl
  | .litF12 imm, r, h => by
    simp only [lowerFullCoreExpr] at h
    by_cases hFin : isFiniteF12 imm = true
    · simp only [hFin, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.isEmpty_nil, Bool.and_true]
      exact isValidF12Imm13_canon imm hFin
    · simp [hFin] at h
  | .litBool _, r, h => by simp only [lowerFullCoreExpr, Option.some.injEq] at h; subst h; rfl
  | .litEnum tag, r, h => by
    simp only [lowerFullCoreExpr] at h
    by_cases hLt : tag < 64
    · simp only [hLt, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [RvsdgNode.wellFormed, rvsdgListWellFormed, hLt]
    · simp [hLt] at h
  | .var _, r, h => by simp only [lowerFullCoreExpr, Option.some.injEq] at h; subst h; rfl
  | .prim op args, r, h => by
    simp only [lowerFullCoreExpr] at h
    by_cases hAr : (args.length == op.arity) = true
    · simp only [hAr, ↓reduceIte] at h
      cases hL : lowerFullCoreExprList args with
      | none => rw [hL] at h; cases h
      | some rs =>
        rw [hL] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        simp only [RvsdgNode.wellFormed, Bool.and_eq_true]
        exact ⟨by rw [lowerFullCoreExprList_length hL]; exact hAr,
               lowerExprListWellFormed_proof args rs hL⟩
    · simp [hAr] at h
  | .mkStruct fs, r, h => by
    simp only [lowerFullCoreExpr] at h
    cases hL : lowerFullCoreExprList fs with
    | none => rw [hL] at h; cases h
    | some rs =>
      rw [hL] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [RvsdgNode.wellFormed, Bool.true_and]
      exact lowerExprListWellFormed_proof fs rs hL
  | .proj b idx, r, h => by
    simp only [lowerFullCoreExpr] at h
    cases hb : lowerFullCoreExpr b with
    | none => rw [hb] at h; cases h
    | some rb =>
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.length_cons, List.length_nil,
        beq_self_eq_true, Bool.true_and, Bool.and_true]
      exact lowerExprWellFormed_proof b rb hb
  | .ifExpr c t e, r, h => by
    simp only [lowerFullCoreExpr] at h
    cases hc : lowerFullCoreExpr c with | none => rw [hc] at h; cases h | some rc =>
    cases ht : lowerFullCoreExpr t with | none => rw [hc, ht] at h; cases h | some rt =>
    cases he : lowerFullCoreExpr e with | none => rw [hc, ht, he] at h; cases h | some re =>
    rw [hc, ht, he] at h; simp only [Option.some.injEq] at h; subst h
    simp only [RvsdgNode.wellFormed, Bool.and_eq_true]
    exact ⟨⟨lowerExprWellFormed_proof c rc hc, lowerExprWellFormed_proof t rt ht⟩,
           lowerExprWellFormed_proof e re he⟩
  | .call _ _, _, h => by cases h
  | .simLoad off, r, h => by
    simp only [lowerFullCoreExpr] at h
    by_cases hRd : simReadAccessValid off 4 = true
    · simp only [hRd, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [RvsdgNode.wellFormed, rvsdgListWellFormed, hRd]
    · simp [hRd] at h

theorem lowerExprListWellFormed_proof :
    ∀ (es : List FullCoreExpr) (rs : List RvsdgNode),
      lowerFullCoreExprList es = some rs → rvsdgListWellFormed rs = true
  | [], rs, h => by simp only [lowerFullCoreExprList, Option.some.injEq] at h; subst h; rfl
  | e :: rest, rs, h => by
    simp only [lowerFullCoreExprList] at h
    cases he : lowerFullCoreExpr e with | none => rw [he] at h; cases h | some r =>
    cases hrest : lowerFullCoreExprList rest with | none => rw [he, hrest] at h; cases h | some rs' =>
    rw [he, hrest] at h; simp only [Option.some.injEq] at h; subst h
    simp only [rvsdgListWellFormed, Bool.and_eq_true]
    exact ⟨lowerExprWellFormed_proof e r he, lowerExprListWellFormed_proof rest rs' hrest⟩
end

-- ============================================================================
-- Section 2: Statement Lowering Well-Formedness, Completeness & Module Rules
-- ============================================================================

private theorem lowerFullCoreStmtsFuel_wellFormed :
    ∀ (fuel : Nat) (stmts : List FullCoreStmt) (r : RvsdgNode),
      lowerFullCoreStmtsFuel fuel stmts = some r → r.wellFormed = true
  | 0, _, r, h => by simp only [lowerFullCoreStmtsFuel, Option.some.injEq] at h; subst h; rfl
  | _ + 1, [], r, h => by simp only [lowerFullCoreStmtsFuel, Option.some.injEq] at h; subst h; rfl
  | fuel + 1, s :: rest, r, h => by
    simp only [lowerFullCoreStmtsFuel] at h
    cases s with
    | letBind idx _ rhs =>
      dsimp only at h
      cases hr : lowerFullCoreExpr rhs with | none => rw [hr] at h; cases h | some rr =>
      cases hb : lowerFullCoreStmtsFuel fuel rest with | none => rw [hr, hb] at h; cases h | some rb =>
      rw [hr, hb] at h; simp only [Option.some.injEq] at h; subst h
      simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.length_cons, List.length_nil,
        beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨lowerExprWellFormed_proof rhs rr hr, lowerFullCoreStmtsFuel_wellFormed fuel rest rb hb⟩
    | ifStmt cond tb eb =>
      dsimp only at h
      cases hc : lowerFullCoreExpr cond with | none => rw [hc] at h; cases h | some rc =>
      cases ht : lowerFullCoreStmtsFuel fuel (tb ++ rest) with | none => rw [hc, ht] at h; cases h | some rt =>
      cases he : lowerFullCoreStmtsFuel fuel (eb ++ rest) with | none => rw [hc, ht, he] at h; cases h | some re =>
      rw [hc, ht, he] at h; simp only [Option.some.injEq] at h; subst h
      simp only [RvsdgNode.wellFormed, Bool.and_eq_true]
      exact ⟨⟨lowerExprWellFormed_proof cond rc hc, lowerFullCoreStmtsFuel_wellFormed fuel (tb ++ rest) rt ht⟩,
             lowerFullCoreStmtsFuel_wellFormed fuel (eb ++ rest) re he⟩
    | boundedFor maxTrips? varIdx init body =>
      dsimp only at h
      cases maxTrips? with
      | none => cases h
      | some trips =>
        by_cases hbad : (trips == 0 || decide (trips > maxRvsdgThetaTrips)) = true
        · simp [hbad] at h
        · have hbadF : (trips == 0 || decide (trips > maxRvsdgThetaTrips)) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
          cases hi : lowerFullCoreExpr init with | none => rw [hi] at h; cases h | some ri =>
          cases hb : lowerFullCoreStmtsFuel fuel body with | none => rw [hi, hb] at h; cases h | some rb =>
          cases hrr : lowerFullCoreStmtsFuel fuel rest with | none => rw [hi, hb, hrr] at h; cases h | some rr =>
          rw [hi, hb, hrr] at h; simp only [Option.some.injEq] at h; subst h
          have hTrips : 0 < trips ∧ trips ≤ maxRvsdgThetaTrips := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hbadF
            omega
          simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.isEmpty_cons, List.isEmpty_nil,
            Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
            hTrips, lowerExprWellFormed_proof init ri hi,
            lowerFullCoreStmtsFuel_wellFormed fuel body rb hb,
            lowerFullCoreStmtsFuel_wellFormed fuel rest rr hrr, and_self]
    | whileLoop maxTrips? cond body =>
      dsimp only at h
      cases maxTrips? with
      | none => cases h
      | some trips =>
        by_cases hbad : (trips == 0 || decide (trips > maxRvsdgThetaTrips)) = true
        · simp [hbad] at h
        · have hbadF : (trips == 0 || decide (trips > maxRvsdgThetaTrips)) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : lowerFullCoreExpr cond with | none => rw [hc] at h; cases h | some rc =>
          cases hb : lowerFullCoreStmtsFuel fuel body with | none => rw [hc, hb] at h; cases h | some rb =>
          cases hrr : lowerFullCoreStmtsFuel fuel rest with | none => rw [hc, hb, hrr] at h; cases h | some rr =>
          rw [hc, hb, hrr] at h; simp only [Option.some.injEq] at h; subst h
          have hTrips : 0 < trips ∧ trips ≤ maxRvsdgThetaTrips := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hbadF
            omega
          simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.isEmpty_cons, List.isEmpty_nil,
            Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
            hTrips, lowerExprWellFormed_proof cond rc hc,
            lowerFullCoreStmtsFuel_wellFormed fuel body rb hb,
            lowerFullCoreStmtsFuel_wellFormed fuel rest rr hrr, and_self]
    | simStore relOff val =>
      by_cases hOk : simDataAccessValid relOff 4 = true
      · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hv : lowerFullCoreExpr val with | none => rw [hv] at h; cases h | some rv =>
        cases hrr : lowerFullCoreStmtsFuel fuel rest with | none => rw [hv, hrr] at h; cases h | some rr =>
        rw [hv, hrr] at h; simp only [Option.some.injEq] at h; subst h
        simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.isEmpty_cons, Bool.not_false,
          List.length_cons, List.length_nil, beq_self_eq_true, hOk, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨lowerExprWellFormed_proof val rv hv, lowerFullCoreStmtsFuel_wellFormed fuel rest rr hrr⟩
      · have hOkF : simDataAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
        simp [hOkF] at h
    | outboxEmit relOff val =>
      by_cases hOk : simOutboxAccessValid relOff 4 = true
      · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hv : lowerFullCoreExpr val with | none => rw [hv] at h; cases h | some rv =>
        cases hrr : lowerFullCoreStmtsFuel fuel rest with | none => rw [hv, hrr] at h; cases h | some rr =>
        rw [hv, hrr] at h; simp only [Option.some.injEq] at h; subst h
        simp only [RvsdgNode.wellFormed, rvsdgListWellFormed, List.isEmpty_cons, Bool.not_false,
          List.length_cons, List.length_nil, beq_self_eq_true, hOk, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨lowerExprWellFormed_proof val rv hv, lowerFullCoreStmtsFuel_wellFormed fuel rest rr hrr⟩
      · have hOkF : simOutboxAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
        simp [hOkF] at h
    | ret val => exact lowerExprWellFormed_proof val r h

theorem rejectsInvalidMod_proof (m : FullCoreModule) (h : checkFullCoreModuleValid m = false) :
    lowerFullCoreModule m = none := by
  unfold lowerFullCoreModule; simp [h]

theorem completeOnValidMod_proof (m : FullCoreModule) (h : checkFullCoreModuleValid m = true) :
    (lowerFullCoreModule m).isSome = true := by
  have hNotEmpty : !m.fns.isEmpty = true := by
    unfold checkFullCoreModuleValid at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1
  unfold lowerFullCoreModule
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hf : m.fns.find? (fun f => f.kind == .tickSimFn) with
  | some fn =>
    change (match some fn with | none => none | some fn => _).isSome = true
    dsimp only; cases lowerFullCoreStmtsFuel (fullCoreStmtsDepth fn.body + 4) fn.body <;> rfl
  | none =>
    cases hFns : m.fns with
    | nil => rw [hFns] at hNotEmpty; cases hNotEmpty
    | cons fn rest =>
      change (match some fn with | none => none | some fn => _).isSome = true
      cases lowerFullCoreStmtsFuel (fullCoreStmtsDepth fn.body + 4) fn.body <;> rfl

theorem lowerModWellFormed_proof (m : FullCoreModule) (r : RvsdgNode)
    (h : lowerFullCoreModule m = some r) : r.wellFormed = true := by
  unfold lowerFullCoreModule at h
  by_cases hv : checkFullCoreModuleValid m = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases he : (m.fns.find? (fun f => f.kind == .tickSimFn) <|> m.fns.head?) with
    | none => rw [he] at h; cases h
    | some fn =>
      rw [he] at h; dsimp only at h
      cases hs : lowerFullCoreStmtsFuel (fullCoreStmtsDepth fn.body + 4) fn.body with
      | none =>
        rw [hs] at h; simp only [Option.some.injEq] at h; subst h; rfl
      | some rb =>
        rw [hs] at h; simp only [Option.some.injEq] at h; subst h
        exact lowerFullCoreStmtsFuel_wellFormed _ _ rb hs
  · have hvF : checkFullCoreModuleValid m = false := Bool.eq_false_iff.mpr hv
    simp [hvF] at h

-- ============================================================================
-- Section 3: Link 1 Expression Operational Soundness (`lowerFullCoreExpr_sound`)
-- ============================================================================

private theorem evalRvsdgArgs_step_mono' {f1 f2 : Nat} (hle : f1 ≤ f2)
    (env : Nat → CoreVal) (args : List RvsdgNode) (st : RvsdgSimState)
    (res : List CoreVal × RvsdgSimState)
    (h : evalRvsdgArgs (evalRvsdg f1) env args st = some res) :
    evalRvsdgArgs (evalRvsdg f2) env args st = some res := by
  induction args generalizing st res with
  | nil => exact h
  | cons a rest ih =>
    simp only [evalRvsdgArgs] at h ⊢
    cases ha : evalRvsdg f1 env st a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h; rw [evalRvsdg_fuel_mono f1 f2 env st a pa hle ha]; dsimp only at h ⊢
      cases hr : evalRvsdgArgs (evalRvsdg f1) env rest pa.2 with
      | none => rw [hr] at h; cases h
      | some pr =>
        rw [hr] at h; rw [ih pa.2 pr hr]; exact h

private def evalFullCoreExprList (env : Nat → CoreVal) (st : RvsdgSimState) :
    List FullCoreExpr → Option (List CoreVal)
  | [] => some []
  | e :: rest =>
    match evalFullCoreExpr env st e, evalFullCoreExprList env st rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

private theorem goPrim_eq_evalList (env : Nat → CoreVal) (st : RvsdgSimState) :
    ∀ es, evalFullCoreExpr.goPrim env st es = evalFullCoreExprList env st es
  | [] => rfl
  | e :: rest => by
    unfold evalFullCoreExpr.goPrim evalFullCoreExprList
    rw [goPrim_eq_evalList env st rest]
    rfl

private theorem goStruct_eq_evalList (env : Nat → CoreVal) (st : RvsdgSimState) :
    ∀ es, evalFullCoreExpr.goStruct env st es = evalFullCoreExprList env st es
  | [] => rfl
  | e :: rest => by
    unfold evalFullCoreExpr.goStruct evalFullCoreExprList
    rw [goStruct_eq_evalList env st rest]
    rfl

mutual
theorem lowerFullCoreExpr_sound_proof (env : Nat → CoreVal) (st : RvsdgSimState) :
    ∀ (e : FullCoreExpr) (r : RvsdgNode) (v : CoreVal),
      lowerFullCoreExpr e = some r →
      evalFullCoreExpr env st e = some v →
      ∃ fuel, evalRvsdg fuel env st r = some (v, st)
  | .litI64 x, r, v, hl, he => by
    simp only [lowerFullCoreExpr, Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExpr, Option.some.injEq] at he; subst he
    exact ⟨1, rfl⟩
  | .litU32 x, r, v, hl, he => by
    simp only [lowerFullCoreExpr, Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExpr, Option.some.injEq] at he; subst he
    exact ⟨1, rfl⟩
  | .litF12 imm, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    by_cases hFin : isFiniteF12 imm = true
    · simp only [hFin, ↓reduceIte, Option.some.injEq] at hl; subst hl
      simp only [evalFullCoreExpr, hFin, ↓reduceIte, Option.some.injEq] at he; subst he
      refine ⟨1, ?_⟩
      simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, ↓reduceIte]
      rw [constF12_canon imm hFin]
    · simp [hFin] at hl
  | .litBool b, r, v, hl, he => by
    simp only [lowerFullCoreExpr, Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExpr, Option.some.injEq] at he; subst he
    exact ⟨1, rfl⟩
  | .litEnum tag, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    by_cases hLt : tag < 64
    · simp only [hLt, ↓reduceIte, Option.some.injEq] at hl; subst hl
      simp only [evalFullCoreExpr, hLt, ↓reduceIte, Option.some.injEq] at he; subst he
      exact ⟨1, rfl⟩
    · simp [hLt] at hl
  | .var idx, r, v, hl, he => by
    simp only [lowerFullCoreExpr, Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExpr, Option.some.injEq] at he; subst he
    exact ⟨1, rfl⟩
  | .prim op args, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    by_cases hAr : (args.length == op.arity) = true
    · simp only [hAr, ↓reduceIte] at hl
      cases hL : lowerFullCoreExprList args with
      | none => rw [hL] at hl; cases hl
      | some rs =>
        rw [hL] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
        simp only [evalFullCoreExpr, goPrim_eq_evalList] at he
        cases hEv : evalFullCoreExprList env st args with
        | none => rw [hEv] at he; cases he
        | some vs =>
          rw [hEv] at he; dsimp only [Option.bind] at he
          rcases lowerFullCoreExprList_sound_proof env st args rs vs hL hEv with ⟨fa, ha⟩
          refine ⟨fa + 1, ?_⟩
          simp only [evalRvsdg, ha, he, Option.map_some]
    · simp [hAr] at hl
  | .mkStruct fs, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    cases hL : lowerFullCoreExprList fs with
    | none => rw [hL] at hl; cases hl
    | some rs =>
      rw [hL] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
      simp only [evalFullCoreExpr, goStruct_eq_evalList] at he
      cases hEv : evalFullCoreExprList env st fs with
      | none => rw [hEv] at he; cases he
      | some vs =>
        rw [hEv] at he; simp only [Option.map_some, Option.some.injEq] at he; subst he
        rcases lowerFullCoreExprList_sound_proof env st fs rs vs hL hEv with ⟨fa, ha⟩
        exact ⟨fa + 1, by simp only [evalRvsdg, ha]⟩
  | .proj b idx, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    cases hb : lowerFullCoreExpr b with
    | none => rw [hb] at hl; cases hl
    | some rb =>
      rw [hb] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
      simp only [evalFullCoreExpr] at he
      cases hEv : evalFullCoreExpr env st b with
      | none => rw [hEv] at he; cases he
      | some vb =>
        rw [hEv] at he
        cases vb with
        | vStruct fs =>
          rcases lowerFullCoreExpr_sound_proof env st b rb (.vStruct fs) hb hEv with ⟨fb, hfb⟩
          exact ⟨fb + 1, by simp only [evalRvsdg, evalRvsdgArgs, hfb, he, Option.map_some]⟩
        | vI64 _ | vU32 _ | vF32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ => cases he
  | .ifExpr c t e, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    cases hc : lowerFullCoreExpr c with | none => rw [hc] at hl; cases hl | some rc =>
    cases ht : lowerFullCoreExpr t with | none => rw [hc, ht] at hl; cases hl | some rt =>
    cases hle : lowerFullCoreExpr e with | none => rw [hc, ht, hle] at hl; cases hl | some re =>
    rw [hc, ht, hle] at hl; simp only [Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExpr] at he
    cases hEvC : evalFullCoreExpr env st c with
    | none => rw [hEvC] at he; cases he
    | some vc =>
      rw [hEvC] at he
      rcases lowerFullCoreExpr_sound_proof env st c rc vc hc hEvC with ⟨fc, hfc⟩
      by_cases hct : vc.asBool = true
      · simp only [hct, ↓reduceIte] at he
        rcases lowerFullCoreExpr_sound_proof env st t rt v ht he with ⟨ft, hft⟩
        let fm := max fc ft
        refine ⟨fm + 1, ?_⟩
        simp only [evalRvsdg]
        rw [evalRvsdg_fuel_mono fc fm env st rc (vc, st) (Nat.le_max_left fc ft) hfc]
        dsimp only; simp only [hct, ↓reduceIte]
        exact evalRvsdg_fuel_mono ft fm env st rt (v, st) (Nat.le_max_right fc ft) hft
      · simp only [hct] at he
        rcases lowerFullCoreExpr_sound_proof env st e re v hle he with ⟨fe, hfe⟩
        let fm := max fc fe
        refine ⟨fm + 1, ?_⟩
        simp only [evalRvsdg]
        rw [evalRvsdg_fuel_mono fc fm env st rc (vc, st) (Nat.le_max_left fc fe) hfc]
        dsimp only; simp only [hct]
        exact evalRvsdg_fuel_mono fe fm env st re (v, st) (Nat.le_max_right fc fe) hfe
  | .call _ _, _, _, hl, _ => by cases hl
  | .simLoad off, r, v, hl, he => by
    simp only [lowerFullCoreExpr] at hl
    by_cases hRd : simReadAccessValid off 4 = true
    · simp only [hRd, ↓reduceIte, Option.some.injEq] at hl; subst hl
      simp only [evalFullCoreExpr, hRd, ↓reduceIte, Option.some.injEq] at he; subst he
      exact ⟨1, by simp [evalRvsdg, evalRvsdgArgs, hRd]⟩
    · simp [hRd] at hl

theorem lowerFullCoreExprList_sound_proof (env : Nat → CoreVal) (st : RvsdgSimState) :
    ∀ (es : List FullCoreExpr) (rs : List RvsdgNode) (vs : List CoreVal),
      lowerFullCoreExprList es = some rs →
      evalFullCoreExprList env st es = some vs →
      ∃ fuel, evalRvsdgArgs (evalRvsdg fuel) env rs st = some (vs, st)
  | [], rs, vs, hl, he => by
    simp only [lowerFullCoreExprList, Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExprList, Option.some.injEq] at he; subst he
    exact ⟨0, rfl⟩
  | e :: rest, rs, vs, hl, he => by
    simp only [lowerFullCoreExprList] at hl
    cases heL : lowerFullCoreExpr e with | none => rw [heL] at hl; cases hl | some r =>
    cases hrL : lowerFullCoreExprList rest with | none => rw [heL, hrL] at hl; cases hl | some rs' =>
    rw [heL, hrL] at hl; simp only [Option.some.injEq] at hl; subst hl
    simp only [evalFullCoreExprList] at he
    cases heE : evalFullCoreExpr env st e with | none => rw [heE] at he; cases he | some v =>
    cases hrE : evalFullCoreExprList env st rest with | none => rw [heE, hrE] at he; cases he | some vs' =>
    rw [heE, hrE] at he; simp only [Option.some.injEq] at he; subst he
    rcases lowerFullCoreExpr_sound_proof env st e r v heL heE with ⟨f1, hf1⟩
    rcases lowerFullCoreExprList_sound_proof env st rest rs' vs' hrL hrE with ⟨f2, hf2⟩
    let fm := max f1 f2
    refine ⟨fm, ?_⟩
    simp only [evalRvsdgArgs]
    rw [evalRvsdg_fuel_mono f1 fm env st r (v, st) (Nat.le_max_left f1 f2) hf1]
    dsimp only
    rw [evalRvsdgArgs_step_mono' (Nat.le_max_right f1 f2) env rs' st (vs', st) hf2]
end

-- ============================================================================
-- Section 4: Link 1 Full Module Statement Soundness (`lowerFullCoreModule_sound`)
-- ============================================================================

private theorem fullCoreStmtDepth_pos : ∀ s : FullCoreStmt, 1 ≤ fullCoreStmtDepth s
  | .letBind _ _ _ | .simStore _ _ | .outboxEmit _ _ | .ret _ => Nat.le_refl 1
  | .ifStmt _ _ _ | .boundedFor _ _ _ _ | .whileLoop _ _ _ => by simp only [fullCoreStmtDepth]; omega

private theorem fullCoreStmtsDepth_pos : ∀ ss : List FullCoreStmt, 1 ≤ fullCoreStmtsDepth ss
  | [] => Nat.le_refl 1
  | s :: rest => by
    simp only [fullCoreStmtsDepth]
    have := fullCoreStmtDepth_pos s; have := fullCoreStmtsDepth_pos rest; omega

private theorem fullCoreStmtsDepth_append (a b : List FullCoreStmt) :
    fullCoreStmtsDepth (a ++ b) + 1 = fullCoreStmtsDepth a + fullCoreStmtsDepth b := by
  induction a with
  | nil => simp only [List.nil_append, fullCoreStmtsDepth]; omega
  | cons s rest ih => simp only [List.cons_append, fullCoreStmtsDepth] at ih ⊢; omega

private theorem fullCoreStmtsValid_append (allowSim : Bool) (a b : List FullCoreStmt) :
    fullCoreStmtsValid allowSim (a ++ b) = (fullCoreStmtsValid allowSim a && fullCoreStmtsValid allowSim b) := by
  induction a with
  | nil => simp [fullCoreStmtsValid]
  | cons s rest ih => simp [fullCoreStmtsValid, ih, Bool.and_assoc]

private theorem fullCoreStmtsLoopFree_append (a b : List FullCoreStmt) :
    fullCoreStmtsLoopFree (a ++ b) = (fullCoreStmtsLoopFree a && fullCoreStmtsLoopFree b) := by
  induction a with
  | nil => simp [fullCoreStmtsLoopFree]
  | cons s rest ih => simp [fullCoreStmtsLoopFree, ih, Bool.and_assoc]

private theorem lowerFullCoreStmtsFuel_complete (allowSim : Bool) :
    ∀ (lFuel : Nat) (stmts : List FullCoreStmt),
      fullCoreStmtsDepth stmts ≤ lFuel →
      fullCoreStmtsValid allowSim stmts = true →
      fullCoreStmtsLoopFree stmts = true →
      (lowerFullCoreStmtsFuel lFuel stmts).isSome = true := by
  intro lFuel
  induction lFuel with
  | zero => intro _ _ _ _; rfl
  | succ f ih =>
    intro stmts hDep hVal hLf
    cases stmts with
    | nil => rfl
    | cons s rest =>
      simp only [fullCoreStmtsDepth] at hDep
      simp only [fullCoreStmtsValid, Bool.and_eq_true] at hVal
      simp only [fullCoreStmtsLoopFree, Bool.and_eq_true] at hLf
      cases s with
      | letBind idx _ rhs =>
        simp only [fullCoreStmtDepth] at hDep
        simp only [fullCoreStmtValid] at hVal
        simp only [fullCoreStmtLoopFree, beq_iff_eq] at hLf
        rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim rhs hVal.1 hLf.1) with ⟨rr, hrr⟩
        rcases Option.isSome_iff_exists.mp (ih rest (by omega) hVal.2 hLf.2) with ⟨rb, hrb⟩
        simp only [lowerFullCoreStmtsFuel, hrr, hrb, Option.isSome_some]
      | ifStmt cond tb eb =>
        simp only [fullCoreStmtDepth] at hDep
        simp only [fullCoreStmtValid, Bool.and_eq_true] at hVal
        simp only [fullCoreStmtLoopFree, Bool.and_eq_true, beq_iff_eq] at hLf
        have hDepT : fullCoreStmtsDepth (tb ++ rest) ≤ f := by
          have := fullCoreStmtsDepth_append tb rest; omega
        have hDepE : fullCoreStmtsDepth (eb ++ rest) ≤ f := by
          have := fullCoreStmtsDepth_append eb rest; omega
        rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim cond hVal.1.1.1 hLf.1.1.1) with ⟨rc, hrc⟩
        rcases Option.isSome_iff_exists.mp (ih (tb ++ rest) hDepT
            (by rw [fullCoreStmtsValid_append]; simp [hVal.1.1.2, hVal.2])
            (by rw [fullCoreStmtsLoopFree_append]; simp [hLf.1.1.2, hLf.2])) with ⟨rt, hrt⟩
        rcases Option.isSome_iff_exists.mp (ih (eb ++ rest) hDepE
            (by rw [fullCoreStmtsValid_append]; simp [hVal.1.2, hVal.2])
            (by rw [fullCoreStmtsLoopFree_append]; simp [hLf.1.2, hLf.2])) with ⟨re, hre⟩
        simp only [lowerFullCoreStmtsFuel, hrc, hrt, hre, Option.isSome_some]
      | boundedFor _ _ _ _ | whileLoop _ _ _ => simp [fullCoreStmtLoopFree] at hLf
      | simStore relOff val =>
        simp only [fullCoreStmtDepth] at hDep
        simp only [fullCoreStmtValid, Bool.and_eq_true] at hVal
        simp only [fullCoreStmtLoopFree, beq_iff_eq] at hLf
        rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim val hVal.1.2 hLf.1) with ⟨rv, hrv⟩
        rcases Option.isSome_iff_exists.mp (ih rest (by omega) hVal.2 hLf.2) with ⟨rr, hrr⟩
        simp only [lowerFullCoreStmtsFuel, hVal.1.1.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrv, hrr, Option.isSome_some]
      | outboxEmit relOff val =>
        simp only [fullCoreStmtDepth] at hDep
        simp only [fullCoreStmtValid, Bool.and_eq_true] at hVal
        simp only [fullCoreStmtLoopFree, beq_iff_eq] at hLf
        rcases Option.isSome_iff_exists.mp (completeOnValidExpr_any allowSim val hVal.1.2 hLf.1) with ⟨rv, hrv⟩
        rcases Option.isSome_iff_exists.mp (ih rest (by omega) hVal.2 hLf.2) with ⟨rr, hrr⟩
        simp only [lowerFullCoreStmtsFuel, hVal.1.1.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrv, hrr, Option.isSome_some]
      | ret val =>
        simp only [fullCoreStmtValid] at hVal
        simp only [fullCoreStmtLoopFree, beq_iff_eq] at hLf
        exact completeOnValidExpr_any allowSim val hVal.1 hLf.1

private theorem evalFullCoreStmts_fuel_mono :
    ∀ f1 f2 stmts st0 st1, f1 ≤ f2 →
      fullCoreStmtsLoopFree stmts = true →
      evalFullCoreStmts f1 stmts st0 = some st1 →
      evalFullCoreStmts f2 stmts st0 = some st1 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f1' ih =>
    intro f2 stmts st0 st1 hle hlf h
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      simp only [evalFullCoreStmts] at h ⊢
      by_cases hRet : st0.retVal.isSome = true
      · simp only [hRet, ↓reduceIte] at h ⊢; exact h
      · have hRetF : st0.retVal.isSome = false := Bool.eq_false_iff.mpr hRet
        simp only [hRetF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases stmts with
        | nil => exact h
        | cons s rest =>
          simp only [fullCoreStmtsLoopFree, Bool.and_eq_true] at hlf
          cases s with
          | letBind idx _ rhs =>
            dsimp only at h ⊢
            cases hr : evalFullCoreExpr st0.env st0.simMem rhs with
            | none => rw [hr] at h; cases h
            | some v => rw [hr] at h; dsimp only at h ⊢; exact ih f2' rest _ st1 hle' hlf.2 h
          | ifStmt cond tb eb =>
            dsimp only at h ⊢
            simp only [fullCoreStmtLoopFree, Bool.and_eq_true] at hlf
            cases hc : evalFullCoreExpr st0.env st0.simMem cond with
            | none => rw [hc] at h; cases h
            | some vc =>
              rw [hc] at h; dsimp only at h ⊢
              have hBrLf : fullCoreStmtsLoopFree (if vc.asBool = true then tb else eb) = true := by
                by_cases hct : vc.asBool = true <;> simp [hct, hlf.1.1.2, hlf.1.2]
              cases h1 : evalFullCoreStmts f1' (if vc.asBool = true then tb else eb) st0 with
              | none => rw [h1] at h; cases h
              | some stMid =>
                rw [h1] at h; rw [ih f2' _ st0 stMid hle' hBrLf h1]
                exact ih f2' rest stMid st1 hle' hlf.2 h
          | boundedFor _ _ _ _ | whileLoop _ _ _ => simp [fullCoreStmtLoopFree] at hlf
          | simStore relOff val =>
            by_cases hOk : simDataAccessValid relOff 4 = true
            · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hv : evalFullCoreExpr st0.env st0.simMem val with
              | none => rw [hv] at h; cases h
              | some v => rw [hv] at h; dsimp only at h ⊢; exact ih f2' rest _ st1 hle' hlf.2 h
            · have hOkF : simDataAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
              simp [hOkF] at h
          | outboxEmit relOff val =>
            by_cases hOk : simOutboxAccessValid relOff 4 = true
            · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hv : evalFullCoreExpr st0.env st0.simMem val with
              | none => rw [hv] at h; cases h
              | some v => rw [hv] at h; dsimp only at h ⊢; exact ih f2' rest _ st1 hle' hlf.2 h
            · have hOkF : simOutboxAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
              simp [hOkF] at h
          | ret val => exact h

private theorem evalFullCoreStmts_append_loopFree :
    ∀ f1 a b st0 stMid st1,
      fullCoreStmtsLoopFree a = true →
      fullCoreStmtsLoopFree b = true →
      evalFullCoreStmts f1 a st0 = some stMid →
      ∀ f2, evalFullCoreStmts f2 b stMid = some st1 →
      ∃ fm, evalFullCoreStmts fm (a ++ b) st0 = some st1 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f1' ih =>
    intro a b st0 stMid st1 hlfA hlfB hA f2 hB
    simp only [evalFullCoreStmts] at hA
    by_cases hRet : st0.retVal.isSome = true
    · simp only [hRet, ↓reduceIte, Option.some.injEq] at hA; subst hA
      cases f2 with
      | zero => cases hB
      | succ f2' =>
        simp only [evalFullCoreStmts, hRet, ↓reduceIte, Option.some.injEq] at hB; subst hB
        exact ⟨1, by simp [evalFullCoreStmts, hRet]⟩
    · have hRetF : st0.retVal.isSome = false := Bool.eq_false_iff.mpr hRet
      simp only [hRetF, Bool.false_eq_true, ↓reduceIte] at hA
      cases a with
      | nil =>
        simp only [Option.some.injEq] at hA; subst hA
        exact ⟨f2, hB⟩
      | cons s rest =>
        simp only [fullCoreStmtsLoopFree, Bool.and_eq_true] at hlfA
        cases s with
        | letBind idx ty rhs =>
          dsimp only at hA
          cases hr : evalFullCoreExpr st0.env st0.simMem rhs with
          | none => rw [hr] at hA; cases hA
          | some v =>
            rw [hr] at hA
            rcases ih rest b _ stMid st1 hlfA.2 hlfB hA f2 hB with ⟨fm, hfm⟩
            refine ⟨fm + 1, ?_⟩
            simp only [List.cons_append, evalFullCoreStmts, hRetF, Bool.false_eq_true, ↓reduceIte, hr]
            exact hfm
        | ifStmt cond tb eb =>
          dsimp only at hA
          simp only [fullCoreStmtLoopFree, Bool.and_eq_true] at hlfA
          cases hc : evalFullCoreExpr st0.env st0.simMem cond with
          | none => rw [hc] at hA; cases hA
          | some vc =>
            rw [hc] at hA; dsimp only at hA
            have hBrLf : fullCoreStmtsLoopFree (if vc.asBool = true then tb else eb) = true := by
              by_cases hct : vc.asBool = true <;> simp [hct, hlfA.1.1.2, hlfA.1.2]
            cases h1 : evalFullCoreStmts f1' (if vc.asBool = true then tb else eb) st0 with
            | none => rw [h1] at hA; cases hA
            | some stAfterBr =>
              rw [h1] at hA
              rcases ih rest b stAfterBr stMid st1 hlfA.2 hlfB hA f2 hB with ⟨fmR, hfmR⟩
              let fm := max f1' fmR
              refine ⟨fm + 1, ?_⟩
              simp only [List.cons_append, evalFullCoreStmts, hRetF, Bool.false_eq_true, ↓reduceIte, hc]
              rw [evalFullCoreStmts_fuel_mono f1' fm _ st0 stAfterBr (Nat.le_max_left f1' fmR) hBrLf h1]
              exact evalFullCoreStmts_fuel_mono fmR fm (rest ++ b) stAfterBr st1 (Nat.le_max_right f1' fmR)
                (by rw [fullCoreStmtsLoopFree_append]; simp [hlfA.2, hlfB]) hfmR
        | boundedFor _ _ _ _ | whileLoop _ _ _ => simp [fullCoreStmtLoopFree] at hlfA
        | simStore relOff val =>
          by_cases hOk : simDataAccessValid relOff 4 = true
          · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA
            cases hv : evalFullCoreExpr st0.env st0.simMem val with
            | none => rw [hv] at hA; cases hA
            | some v =>
              rw [hv] at hA
              rcases ih rest b _ stMid st1 hlfA.2 hlfB hA f2 hB with ⟨fm, hfm⟩
              refine ⟨fm + 1, ?_⟩
              simp only [List.cons_append, evalFullCoreStmts, hRetF, Bool.false_eq_true, ↓reduceIte, hOk, Bool.not_true, hv]
              exact hfm
          · have hOkF : simDataAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
            simp [hOkF] at hA
        | outboxEmit relOff val =>
          by_cases hOk : simOutboxAccessValid relOff 4 = true
          · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA
            cases hv : evalFullCoreExpr st0.env st0.simMem val with
            | none => rw [hv] at hA; cases hA
            | some v =>
              rw [hv] at hA
              rcases ih rest b _ stMid st1 hlfA.2 hlfB hA f2 hB with ⟨fm, hfm⟩
              refine ⟨fm + 1, ?_⟩
              simp only [List.cons_append, evalFullCoreStmts, hRetF, Bool.false_eq_true, ↓reduceIte, hOk, Bool.not_true, hv]
              exact hfm
          · have hOkF : simOutboxAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
            simp [hOkF] at hA
        | ret val =>
          dsimp only at hA
          cases hv : evalFullCoreExpr st0.env st0.simMem val with
          | none => rw [hv] at hA; cases hA
          | some v =>
            rw [hv] at hA; simp only [Option.some.injEq] at hA; subst hA
            cases f2 with
            | zero => cases hB
            | succ f2' =>
              simp only [evalFullCoreStmts, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hB
              subst hB
              exact ⟨1, by simp [List.cons_append, evalFullCoreStmts, hRetF, hv]⟩

private theorem lowerFullCoreStmtsFuel_sound (lFuel : Nat) :
    ∀ (stmts : List FullCoreStmt) (r : RvsdgNode) (eFuel : Nat)
      (st0 st1 : FullCoreExecState) (retVal : CoreVal),
      fullCoreStmtsDepth stmts ≤ lFuel →
      fullCoreStmtsLoopFree stmts = true →
      lowerFullCoreStmtsFuel lFuel stmts = some r →
      st0.retVal = none →
      evalFullCoreStmts eFuel stmts st0 = some st1 →
      st1.retVal = some retVal →
      ∃ f2, evalRvsdg f2 st0.env st0.simMem r = some (retVal, st1.simMem) := by
  induction lFuel with
  | zero =>
    intro stmts _ _ _ _ _ hDep
    have := fullCoreStmtsDepth_pos stmts; omega
  | succ lf ih =>
    intro stmts r eFuel st0 st1 retVal hDep hLf hLow hRet0 hEv hRet1
    cases eFuel with
    | zero => cases hEv
    | succ ef =>
      simp only [evalFullCoreStmts, hRet0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEv
      cases stmts with
      | nil =>
        simp only [Option.some.injEq] at hEv; subst hEv
        rw [hRet0] at hRet1; cases hRet1
      | cons s rest =>
        simp only [fullCoreStmtsDepth] at hDep
        simp only [fullCoreStmtsLoopFree, Bool.and_eq_true] at hLf
        simp only [lowerFullCoreStmtsFuel] at hLow
        cases s with
        | letBind idx _ rhs =>
          dsimp only at hLow hEv
          simp only [fullCoreStmtDepth] at hDep
          cases hLr : lowerFullCoreExpr rhs with | none => rw [hLr] at hLow; cases hLow | some rr =>
          cases hLb : lowerFullCoreStmtsFuel lf rest with | none => rw [hLr, hLb] at hLow; cases hLow | some rb =>
          rw [hLr, hLb] at hLow; simp only [Option.some.injEq] at hLow; subst hLow
          cases hEr : evalFullCoreExpr st0.env st0.simMem rhs with
          | none => rw [hEr] at hEv; cases hEv
          | some vr =>
            rw [hEr] at hEv; dsimp only at hEv
            rcases lowerFullCoreExpr_sound_proof st0.env st0.simMem rhs rr vr hLr hEr with ⟨fr, hfr⟩
            rcases ih rest rb ef { env := fun i => if i == idx then vr else st0.env i, simMem := st0.simMem, retVal := none } st1 retVal
              (by omega) hLf.2 hLb rfl hEv hRet1 with ⟨fb, hfb⟩
            let fm := max fr fb
            refine ⟨fm + 1, ?_⟩
            simp only [evalRvsdg]
            rw [evalRvsdg_fuel_mono fr fm st0.env st0.simMem rr (vr, st0.simMem) (Nat.le_max_left fr fb) hfr]
            dsimp only
            exact evalRvsdg_fuel_mono fb fm _ st0.simMem rb (retVal, st1.simMem) (Nat.le_max_right fr fb) hfb
        | ifStmt cond tb eb =>
          dsimp only at hLow hEv
          simp only [fullCoreStmtDepth] at hDep
          simp only [fullCoreStmtLoopFree, Bool.and_eq_true] at hLf
          cases hLc : lowerFullCoreExpr cond with | none => rw [hLc] at hLow; cases hLow | some rc =>
          cases hLt : lowerFullCoreStmtsFuel lf (tb ++ rest) with | none => rw [hLc, hLt] at hLow; cases hLow | some rt =>
          cases hLe : lowerFullCoreStmtsFuel lf (eb ++ rest) with | none => rw [hLc, hLt, hLe] at hLow; cases hLow | some re =>
          rw [hLc, hLt, hLe] at hLow; simp only [Option.some.injEq] at hLow; subst hLow
          cases hEc : evalFullCoreExpr st0.env st0.simMem cond with
          | none => rw [hEc] at hEv; cases hEv
          | some vc =>
            rw [hEc] at hEv; dsimp only at hEv
            rcases lowerFullCoreExpr_sound_proof st0.env st0.simMem cond rc vc hLc hEc with ⟨fc, hfc⟩
            by_cases hct : vc.asBool = true
            · simp only [hct, ↓reduceIte] at hEv
              cases h1 : evalFullCoreStmts ef tb st0 with
              | none => rw [h1] at hEv; cases hEv
              | some stMid =>
                rw [h1] at hEv
                rcases evalFullCoreStmts_append_loopFree ef tb rest st0 stMid st1 hLf.1.1.2 hLf.2 h1 ef hEv with ⟨fApp, hfApp⟩
                have hDepT : fullCoreStmtsDepth (tb ++ rest) ≤ lf := by
                  have := fullCoreStmtsDepth_append tb rest; omega
                have hLfT : fullCoreStmtsLoopFree (tb ++ rest) = true := by
                  rw [fullCoreStmtsLoopFree_append]; simp [hLf.1.1.2, hLf.2]
                rcases ih (tb ++ rest) rt fApp st0 st1 retVal hDepT hLfT hLt hRet0 hfApp hRet1 with ⟨ft, hft⟩
                let fm := max fc ft
                refine ⟨fm + 1, ?_⟩
                simp only [evalRvsdg]
                rw [evalRvsdg_fuel_mono fc fm st0.env st0.simMem rc (vc, st0.simMem) (Nat.le_max_left fc ft) hfc]
                dsimp only; simp only [hct, ↓reduceIte]
                exact evalRvsdg_fuel_mono ft fm st0.env st0.simMem rt (retVal, st1.simMem) (Nat.le_max_right fc ft) hft
            · have hctF : vc.asBool = false := Bool.eq_false_iff.mpr hct
              simp only [hctF, Bool.false_eq_true, ↓reduceIte] at hEv
              cases h1 : evalFullCoreStmts ef eb st0 with
              | none => rw [h1] at hEv; cases hEv
              | some stMid =>
                rw [h1] at hEv
                rcases evalFullCoreStmts_append_loopFree ef eb rest st0 stMid st1 hLf.1.2 hLf.2 h1 ef hEv with ⟨fApp, hfApp⟩
                have hDepE : fullCoreStmtsDepth (eb ++ rest) ≤ lf := by
                  have := fullCoreStmtsDepth_append eb rest; omega
                have hLfE : fullCoreStmtsLoopFree (eb ++ rest) = true := by
                  rw [fullCoreStmtsLoopFree_append]; simp [hLf.1.2, hLf.2]
                rcases ih (eb ++ rest) re fApp st0 st1 retVal hDepE hLfE hLe hRet0 hfApp hRet1 with ⟨fe, hfe⟩
                let fm := max fc fe
                refine ⟨fm + 1, ?_⟩
                simp only [evalRvsdg]
                rw [evalRvsdg_fuel_mono fc fm st0.env st0.simMem rc (vc, st0.simMem) (Nat.le_max_left fc fe) hfc]
                dsimp only; simp only [hctF, Bool.false_eq_true, ↓reduceIte]
                exact evalRvsdg_fuel_mono fe fm st0.env st0.simMem re (retVal, st1.simMem) (Nat.le_max_right fc fe) hfe
        | boundedFor _ _ _ _ | whileLoop _ _ _ => simp [fullCoreStmtLoopFree] at hLf
        | simStore relOff val =>
          dsimp only at hLow hEv
          simp only [fullCoreStmtDepth] at hDep
          by_cases hOk : simDataAccessValid relOff 4 = true
          · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLow hEv
            cases hLv : lowerFullCoreExpr val with | none => rw [hLv] at hLow; cases hLow | some rv =>
            cases hLr : lowerFullCoreStmtsFuel lf rest with | none => rw [hLv, hLr] at hLow; cases hLow | some rr =>
            rw [hLv, hLr] at hLow; simp only [Option.some.injEq] at hLow; subst hLow
            cases hEvV : evalFullCoreExpr st0.env st0.simMem val with
            | none => rw [hEvV] at hEv; cases hEv
            | some vv =>
              rw [hEvV] at hEv; dsimp only at hEv
              rcases lowerFullCoreExpr_sound_proof st0.env st0.simMem val rv vv hLv hEvV with ⟨fv, hfv⟩
              let stMem1 : RvsdgSimState := fun k => if k == relOff then BitVec.ofInt 32 vv.asInt else st0.simMem k
              rcases ih rest rr ef { env := st0.env, simMem := stMem1, retVal := none } st1 retVal (by omega) hLf.2 hLr rfl hEv hRet1 with ⟨fr, hfr⟩
              let fm := max (fv + 1) fr
              refine ⟨fm + 1, ?_⟩
              have hStore : evalRvsdg (fv + 1) st0.env st0.simMem (.simple (.simStore relOff) [rv]) = some (vv, stMem1) := by
                simp only [evalRvsdg, evalRvsdgArgs, hfv, hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
              simp only [evalRvsdg, evalRvsdgArgs]
              rw [evalRvsdg_fuel_mono (fv + 1) fm st0.env st0.simMem _ (vv, stMem1) (Nat.le_max_left (fv + 1) fr) hStore]
              dsimp only
              rw [evalRvsdg_fuel_mono fr fm st0.env stMem1 rr (retVal, st1.simMem) (Nat.le_max_right (fv + 1) fr) hfr]
              rfl
          · have hOkF : simDataAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
            simp [hOkF] at hLow
        | outboxEmit relOff val =>
          dsimp only at hLow hEv
          simp only [fullCoreStmtDepth] at hDep
          by_cases hOk : simOutboxAccessValid relOff 4 = true
          · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLow hEv
            cases hLv : lowerFullCoreExpr val with | none => rw [hLv] at hLow; cases hLow | some rv =>
            cases hLr : lowerFullCoreStmtsFuel lf rest with | none => rw [hLv, hLr] at hLow; cases hLow | some rr =>
            rw [hLv, hLr] at hLow; simp only [Option.some.injEq] at hLow; subst hLow
            cases hEvV : evalFullCoreExpr st0.env st0.simMem val with
            | none => rw [hEvV] at hEv; cases hEv
            | some vv =>
              rw [hEvV] at hEv; dsimp only at hEv
              rcases lowerFullCoreExpr_sound_proof st0.env st0.simMem val rv vv hLv hEvV with ⟨fv, hfv⟩
              let stMem1 : RvsdgSimState := fun k => if k == relOff then BitVec.ofInt 32 vv.asInt else st0.simMem k
              rcases ih rest rr ef { env := st0.env, simMem := stMem1, retVal := none } st1 retVal (by omega) hLf.2 hLr rfl hEv hRet1 with ⟨fr, hfr⟩
              let fm := max (fv + 1) fr
              refine ⟨fm + 1, ?_⟩
              have hStore : evalRvsdg (fv + 1) st0.env st0.simMem (.simple (.outboxEmit relOff) [rv]) = some (vv, stMem1) := by
                simp only [evalRvsdg, evalRvsdgArgs, hfv, hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
              simp only [evalRvsdg, evalRvsdgArgs]
              rw [evalRvsdg_fuel_mono (fv + 1) fm st0.env st0.simMem _ (vv, stMem1) (Nat.le_max_left (fv + 1) fr) hStore]
              dsimp only
              rw [evalRvsdg_fuel_mono fr fm st0.env stMem1 rr (retVal, st1.simMem) (Nat.le_max_right (fv + 1) fr) hfr]
              rfl
          · have hOkF : simOutboxAccessValid relOff 4 = false := Bool.eq_false_iff.mpr hOk
            simp [hOkF] at hLow
        | ret val =>
          dsimp only at hLow hEv
          cases hEvV : evalFullCoreExpr st0.env st0.simMem val with
          | none => rw [hEvV] at hEv; cases hEv
          | some vv =>
            rw [hEvV] at hEv; simp only [Option.some.injEq] at hEv; subst hEv
            simp only [Option.some.injEq] at hRet1; subst hRet1
            exact lowerFullCoreExpr_sound_proof st0.env st0.simMem val r vv hLow hEvV

private theorem entryFn_mem (m : FullCoreModule) (fn : FullCoreFn)
    (h : (m.fns.find? (fun f => f.kind == .tickSimFn) <|> m.fns.head?) = some fn) :
    fn ∈ m.fns := by
  cases hf : m.fns.find? (fun f => f.kind == .tickSimFn) with
  | some fn1 =>
    rw [hf] at h
    have hEq : fn1 = fn := Option.some.inj h
    subst hEq; exact List.mem_of_find?_eq_some hf
  | none =>
    rw [hf] at h
    cases hFns : m.fns with
    | nil => rw [hFns] at h; cases h
    | cons hd tl =>
      rw [hFns] at h
      have hEq : hd = fn := Option.some.inj h
      subst hEq; exact List.mem_cons_self ..

theorem lowerFullCoreModule_sound_proof (m : FullCoreModule) (r : RvsdgNode) (fuel : Nat)
    (initEnv : Nat → CoreVal) (initSim : RvsdgSimState) (retVal : CoreVal) (simOut : RvsdgSimState)
    (hVal : checkFullCoreModuleValid m = true)
    (hLf : moduleEntryLoopFree m = true)
    (hLow : lowerFullCoreModule m = some r)
    (hEv : evalFullCoreModuleAt fuel initEnv m initSim = some (retVal, simOut)) :
    ∃ fuel2 simOut2,
      evalRvsdg fuel2 initEnv initSim r = some (retVal, simOut2) ∧
      ∀ off, simReadAccessValid off 4 = true → simOut2 off = simOut off := by
  unfold moduleEntryLoopFree at hLf
  unfold evalFullCoreModuleAt at hEv
  unfold lowerFullCoreModule at hLow
  simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLow
  cases hEnt : (m.fns.find? (fun f => f.kind == .tickSimFn) <|> m.fns.head?) with
  | none => rw [hEnt] at hLf; cases hLf
  | some fn =>
    rw [hEnt] at hLf hEv hLow; dsimp only at hEv hLow
    have hMem := entryFn_mem m fn hEnt
    have hFnValid : fullCoreStmtsValid (fn.kind != .fieldFn) fn.body = true := by
      unfold checkFullCoreModuleValid at hVal
      simp only [Bool.and_eq_true] at hVal
      exact List.all_eq_true.mp hVal.1.2 fn hMem
    rcases Option.isSome_iff_exists.mp (lowerFullCoreStmtsFuel_complete (fn.kind != .fieldFn)
        (fullCoreStmtsDepth fn.body + 4) fn.body (by omega) hFnValid hLf) with ⟨rb, hrb⟩
    rw [hrb] at hLow; simp only [Option.some.injEq] at hLow; subst hLow
    cases hSt : evalFullCoreStmts fuel fn.body { env := initEnv, simMem := initSim, retVal := none } with
    | none => rw [hSt] at hEv; cases hEv
    | some st1 =>
      rw [hSt] at hEv; dsimp only at hEv
      cases hRet : st1.retVal with
      | none => rw [hRet] at hEv; cases hEv
      | some rv =>
        rw [hRet] at hEv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEv
        rcases hEv with ⟨rfl, rfl⟩
        rcases lowerFullCoreStmtsFuel_sound (fullCoreStmtsDepth fn.body + 4) fn.body rb fuel
            { env := initEnv, simMem := initSim, retVal := none } st1 rv
            (by omega) hLf hrb rfl hSt hRet with ⟨f2, hf2⟩
        exact ⟨f2 + 1, st1.simMem, hf2, fun _ _ => rfl⟩

-- ============================================================================
-- Section 5: Final Assembly — `VerifiedRvsdgCompiler runtimeRvsdgCompilerImpl`
-- ============================================================================

theorem verifiedRvsdgCompilerRuntime : VerifiedRvsdgCompiler runtimeRvsdgCompilerImpl := {
  rejectsInvalidMod         := rejectsInvalidMod_proof
  completeOnValidMod        := completeOnValidMod_proof
  completeOnValidExpr       := fun e hv hc => completeOnValidExpr_any true e hv hc
  completeOnValidEmit       := completeOnValidEmit_proof
  lowerModWellFormed        := lowerModWellFormed_proof
  lowerExprWellFormed       := lowerExprWellFormed_proof
  lowerFullCoreExpr_sound   := fun e r env st v hl he => lowerFullCoreExpr_sound_proof env st e r v hl he
  lowerFullCoreModule_sound := lowerFullCoreModule_sound_proof
  checkRewriteMatches       := fun _ _ _ _ => rfl
  tierARewriteBidirectional := fun tyEnv c a b env st hp henv hchk =>
    tierARewriteBidirectional_proof c tyEnv a b env st hp henv hchk
  tierCRewriteEnclosed      := tierCRewriteEnclosed_proof
  emitWreelValid            := emitWreelValid_proof
  emitWreelSimRefines       := emitWreelSimRefines_proof
  emitWreelFieldRefines     := emitWreelFieldRefines_proof
  obsMatches                := obsMatches_proof
}

end Wrela.Proof.Epoch3.RvsdgCompiler
