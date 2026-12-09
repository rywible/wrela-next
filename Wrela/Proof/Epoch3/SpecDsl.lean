/-
Epoch 3 Track C4 Pure-Kernel Soundness Proof (`Wrela.Proof.Epoch3.SpecDsl`).

Binds directly to production `Wrela.Impl.Solver.PdrIc3.runtimeSpecDslImpl` (`SimplexLra` + `PdrIc3`)
and proves ALL 14 obligations of `Wrela.Spec.Epoch3.SpecDsl.VerifiedSpecDsl` with zero `sorry`
and zero custom axioms:
1. `lia_sound`: inductive soundness of `checkLiaCutCert` (`farkasLeaf` + Euclidean `Int.ediv`
   Chvatal-Gomory `cgCut` + integer dichotomy `splitBranch`).
2. `lrat_cg_sound`: unified soundness of `checkLratCgCert` combining `lia_sound` and
   `CoreSemantics.propCert_sound`.
3. `overflow_sound`, `law_sound`, `ic3_exec_sound` (over operational `execWitnessSteps`!),
   `no_softlock_sound`, and `obs_det` (`Genesis.ExactBitDet`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.CoreSemantics
import Wrela.Spec.Epoch3.SpecDsl
import Wrela.Impl.Solver.SimplexLra
import Wrela.Impl.Solver.PdrIc3

namespace Wrela.Proof.Epoch3.SpecDsl

open Wrela.Spec.Genesis
open Wrela.Spec.CoreSemantics
open Wrela.Spec.Epoch3.SpecDsl
open Wrela.Impl.Solver.SimplexLra
open Wrela.Impl.Solver.PdrIc3

-- ============================================================================
-- Section 1: Algebraic Preservation Lemmas for `LinExpr` & `canonicalizeTerms`
-- ============================================================================

private theorem evalLinTerms_append (env : Nat → Int) :
    ∀ xs ys, evalLinTerms env (xs ++ ys) = evalLinTerms env xs + evalLinTerms env ys
  | [], ys => by simp [evalLinTerms]
  | (v, c) :: xs, ys => by
    simp only [List.cons_append, evalLinTerms, evalLinTerms_append env xs ys]
    omega

private theorem evalLinTerms_scale (env : Nat → Int) (k : Int) :
    ∀ xs, evalLinTerms env (xs.map (fun (v, c) => (v, k * c))) = k * evalLinTerms env xs
  | [] => by simp [evalLinTerms]
  | (v, c) :: xs => by
    simp only [List.map_cons, evalLinTerms, evalLinTerms_scale env k xs]
    rw [Int.mul_add, Int.mul_assoc]

private theorem evalLinTerms_neg (env : Nat → Int) :
    ∀ xs, evalLinTerms env (xs.map (fun (v, c) => (v, -c))) = -evalLinTerms env xs
  | [] => by simp [evalLinTerms]
  | (v, c) :: xs => by
    simp only [List.map_cons, evalLinTerms, evalLinTerms_neg env xs]
    rw [Int.neg_mul, Int.neg_add]

private theorem evalLinTerms_insertCanon (env : Nat → Int) (v : Nat) (c : Int) :
    ∀ xs, evalLinTerms env (insertCanonTerm v c xs) = c * env v + evalLinTerms env xs
  | [] => by
    unfold insertCanonTerm
    by_cases hc : c = 0
    · subst hc; simp [evalLinTerms]
    · have hne : (c == 0) = false := beq_false_of_ne hc
      simp [hne, evalLinTerms]
  | (v0, c0) :: rest => by
    unfold insertCanonTerm
    by_cases hlt : v < v0
    · simp only [hlt, ↓reduceIte]
      by_cases hc : c = 0
      · subst hc; simp [evalLinTerms]
      · have hne : (c == 0) = false := beq_false_of_ne hc
        simp [hne, evalLinTerms]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : v = v0
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hs : c0 + c = 0
        · have hbe : (c0 + c == 0) = true := beq_iff_eq.mpr hs
          simp only [hbe, ↓reduceIte, evalLinTerms]
          have hmul : c * env v + c0 * env v = (c0 + c) * env v := by
            rw [Int.add_mul]; omega
          rw [← Int.add_assoc, hmul, hs, Int.zero_mul, Int.zero_add]
        · have hne : (c0 + c == 0) = false := beq_false_of_ne hs
          simp only [hne, Bool.false_eq_true, ↓reduceIte, evalLinTerms]
          rw [Int.add_mul]; omega
      · have hne : (v == v0) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, evalLinTerms,
          evalLinTerms_insertCanon env v c rest]
        omega

private theorem evalLinTerms_canonicalize (env : Nat → Int) :
    ∀ xs, evalLinTerms env (canonicalizeTerms xs) = evalLinTerms env xs
  | [] => rfl
  | (v, c) :: rest => by
    simp only [canonicalizeTerms, evalLinTerms_insertCanon, evalLinTerms_canonicalize env rest, evalLinTerms]

private theorem evalLinExpr_canonicalize (env : Nat → Int) (e : LinExpr) :
    evalLinExpr env (canonicalizeLinExpr e) = evalLinExpr env e := by
  unfold evalLinExpr canonicalizeLinExpr
  rw [evalLinTerms_canonicalize]

private theorem evalLinExpr_add (env : Nat → Int) (a b : LinExpr) :
    evalLinExpr env (addLinExpr a b) = evalLinExpr env a + evalLinExpr env b := by
  unfold addLinExpr
  rw [evalLinExpr_canonicalize]
  unfold evalLinExpr
  dsimp only
  rw [evalLinTerms_append]
  omega

private theorem evalLinExpr_scale (env : Nat → Int) (k : Int) (e : LinExpr) :
    evalLinExpr env (scaleLinExpr k e) = k * evalLinExpr env e := by
  unfold scaleLinExpr
  rw [evalLinExpr_canonicalize]
  unfold evalLinExpr
  dsimp only
  rw [evalLinTerms_scale, Int.mul_add]

private theorem evalLinExpr_neg (env : Nat → Int) (e : LinExpr) :
    evalLinExpr env (negateLinExpr e) = -evalLinExpr env e := by
  unfold evalLinExpr negateLinExpr
  dsimp only
  rw [evalLinTerms_neg]
  omega

private theorem evalLinConstraint_neg (env : Nat → Int) (c : LinConstraint) :
    evalLinConstraint env (negateLinConstraint c) = !(evalLinConstraint env c) := by
  unfold evalLinConstraint negateLinConstraint
  rw [evalLinExpr_neg]
  by_cases h : evalLinExpr env c.expr ≤ c.rhs
  · have h2 : ¬(-evalLinExpr env c.expr ≤ -(c.rhs + 1)) := by omega
    simp [h, h2]
  · have h2 : -evalLinExpr env c.expr ≤ -(c.rhs + 1) := by omega
    simp [h, h2]

-- ============================================================================
-- Section 2: `LiaCutCert` Soundness (`farkasLeaf` + `cgCut` + `splitBranch`)
-- ============================================================================

private theorem combineLinConstraintsAux_sound (env : Nat → Int) :
    ∀ mults hyps accTerms accConst accRhs comb,
      hyps.all (evalLinConstraint env) = true →
      evalLinTerms env accTerms + accConst ≤ accRhs →
      combineLinConstraintsAux mults hyps accTerms accConst accRhs = some comb →
      evalLinExpr env comb.expr ≤ comb.rhs
  | [], [], accTerms, accConst, accRhs, comb, _, hAcc, hEq => by
    unfold combineLinConstraintsAux at hEq
    cases hEq
    unfold evalLinExpr
    rw [evalLinTerms_canonicalize]
    exact hAcc
  | m :: ms, c :: cs, accTerms, accConst, accRhs, comb, hAll, hAcc, hEq => by
    unfold combineLinConstraintsAux at hEq
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hcSat, hcsSat⟩
    by_cases hmNeg : m < 0
    · simp only [hmNeg, ↓reduceIte] at hEq
      cases hEq
    · simp only [hmNeg, ↓reduceIte] at hEq
      by_cases hmZero : m = 0
      · have hbz : (m == 0) = true := beq_iff_eq.mpr hmZero
        simp only [hbz, ↓reduceIte] at hEq
        exact combineLinConstraintsAux_sound env ms cs accTerms accConst accRhs comb hcsSat hAcc hEq
      · have hbz : (m == 0) = false := beq_false_of_ne hmZero
        simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hEq
        apply combineLinConstraintsAux_sound env ms cs _ _ _ comb hcsSat _ hEq
        rw [evalLinTerms_append, evalLinTerms_scale]
        unfold evalLinConstraint evalLinExpr at hcSat
        simp only [decide_eq_true_eq] at hcSat
        have hMNonneg : 0 ≤ m := by omega
        have hProd : m * (evalLinTerms env c.expr.terms + c.expr.constTerm) ≤ m * c.rhs :=
          Int.mul_le_mul_of_nonneg_left hcSat hMNonneg
        rw [Int.mul_add] at hProd
        omega
  | _ :: _, [], _, _, _, _, _, _, hEq => by unfold combineLinConstraintsAux at hEq; cases hEq
  | [], _ :: _, _, _, _, _, _, _, hEq => by unfold combineLinConstraintsAux at hEq; cases hEq

private theorem combineLinConstraints_sound (env : Nat → Int) (mults : List Int)
    (hyps : List LinConstraint) (comb : LinConstraint)
    (hAll : hyps.all (evalLinConstraint env) = true)
    (hComb : combineLinConstraints mults hyps = some comb) :
    evalLinExpr env comb.expr ≤ comb.rhs :=
  combineLinConstraintsAux_sound env mults hyps [] 0 0 comb hAll (by simp [evalLinTerms]) hComb

/-- Key divisibility lemma for Chvatal-Gomory rounding cuts:
    if `divPos > 0` divides every coefficient in `ts`, then
    `divPos * evalLinTerms env (ts.map (v, c / divPos)) = evalLinTerms env ts`! -/
private theorem evalLinTerms_ediv_mul (env : Nat → Int) (divPos : Int) :
    ∀ ts, ts.all (fun (_, coeff) => decide (Int.emod coeff divPos = 0)) = true →
      divPos * evalLinTerms env (ts.map (fun (v, coeff) => (v, Int.ediv coeff divPos))) =
        evalLinTerms env ts
  | [], _ => by simp [evalLinTerms]
  | (v, coeff) :: rest, hAll => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
    rcases hAll with ⟨hMod, hRest⟩
    simp only [List.map_cons, evalLinTerms]
    rw [Int.mul_add, evalLinTerms_ediv_mul env divPos rest hRest]
    have hDiv : divPos * Int.ediv coeff divPos = coeff := by
      have h : divPos * Int.ediv coeff divPos + Int.emod coeff divPos = coeff :=
        Int.mul_ediv_add_emod coeff divPos
      rw [hMod, Int.add_zero] at h
      exact h
    rw [← Int.mul_assoc, hDiv]

/-- Exact Euclidean floor inequality: if `d > 0` and `d * q ≤ b`, then `q ≤ Int.ediv b d`! -/
private theorem int_le_ediv_of_mul_le {d q b : Int} (hd : 0 < d) (h : d * q ≤ b) :
    q ≤ Int.ediv b d := by
  have hMod : 0 ≤ Int.emod b d := Int.emod_nonneg b (by omega)
  have hModLt : Int.emod b d < d := Int.emod_lt_of_pos b hd
  have hEq : d * Int.ediv b d + Int.emod b d = b := Int.mul_ediv_add_emod b d
  by_cases hLe : q ≤ Int.ediv b d
  · exact hLe
  · have hGt : Int.ediv b d + 1 ≤ q := by omega
    have hMul : d * (Int.ediv b d + 1) ≤ d * q := Int.mul_le_mul_of_nonneg_left hGt (by omega)
    rw [Int.mul_add, Int.mul_one] at hMul
    omega

/-- **Pure-Kernel Soundness of `checkLiaCutCert` (`farkasLeaf` + `cgCut` + `splitBranch`):**
    If `checkLiaCutCert hyps cert = true`, then NO integer environment satisfies all `hyps`! -/
theorem checkLiaCutCert_sound :
    ∀ (cert : LiaCutCert) (hyps : List LinConstraint),
      checkLiaCutCert hyps cert = true →
      ∀ env : Nat → Int, hyps.all (evalLinConstraint env) = false
  | .farkasLeaf mults, hyps, hCheck, env => by
    cases hAll : hyps.all (evalLinConstraint env) with
    | false => rfl
    | true =>
      exfalso
      unfold checkLiaCutCert at hCheck
      cases hComb : combineLinConstraints mults hyps with
      | none => simp [hComb] at hCheck
      | some comb =>
        simp only [hComb, Bool.and_eq_true, decide_eq_true_eq] at hCheck
        rcases hCheck with ⟨hEmpty, hGt⟩
        have hLe := combineLinConstraints_sound env mults hyps comb hAll hComb
        unfold evalLinExpr at hLe
        cases hT : comb.expr.terms with
        | nil =>
          rw [hT] at hLe
          simp only [evalLinTerms, Int.zero_add] at hLe
          omega
        | cons _ _ =>
          rw [hT] at hEmpty
          simp at hEmpty
  | .cgCut mults divPos cont, hyps, hCheck, env => by
    cases hAll : hyps.all (evalLinConstraint env) with
    | false => rfl
    | true =>
      exfalso
      unfold checkLiaCutCert at hCheck
      by_cases hPos : divPos ≤ 0
      · simp only [hPos, ↓reduceIte] at hCheck; cases hCheck
      · simp only [hPos, ↓reduceIte] at hCheck
        cases hComb : combineLinConstraints mults hyps with
        | none => simp [hComb] at hCheck
        | some comb =>
          simp only [hComb] at hCheck
          cases hDiv : comb.expr.terms.all (fun (_, coeff) => decide (Int.emod coeff divPos = 0)) with
          | false => simp [hDiv] at hCheck
          | true =>
            simp only [hDiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
            have hLe := combineLinConstraints_sound env mults hyps comb hAll hComb
            unfold evalLinExpr at hLe
            have hMulEq := evalLinTerms_ediv_mul env divPos comb.expr.terms hDiv
            have hCutLe : evalLinTerms env (comb.expr.terms.map (fun (v, coeff) => (v, Int.ediv coeff divPos))) ≤
                Int.ediv (comb.rhs - comb.expr.constTerm) divPos :=
              int_le_ediv_of_mul_le (by omega) (by rw [hMulEq]; omega)
            have hCutSat : evalLinConstraint env
                { expr := { terms := comb.expr.terms.map (fun (v, coeff) => (v, Int.ediv coeff divPos)), constTerm := 0 },
                  rhs := Int.ediv (comb.rhs - comb.expr.constTerm) divPos } = true := by
              unfold evalLinConstraint evalLinExpr
              simp only [Int.add_zero, decide_eq_true_eq]
              exact hCutLe
            have hRec := checkLiaCutCert_sound cont _ hCheck env
            simp only [List.all_cons, hCutSat, hAll, Bool.and_self] at hRec
            cases hRec
  | .splitBranch expr c leCert geCert, hyps, hCheck, env => by
    cases hAll : hyps.all (evalLinConstraint env) with
    | false => rfl
    | true =>
      exfalso
      unfold checkLiaCutCert at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨hLeCheck, hGeCheck⟩
      by_cases hCmp : evalLinExpr env expr ≤ c
      · have hSat : evalLinConstraint env { expr := expr, rhs := c } = true := by
          unfold evalLinConstraint; simp [hCmp]
        have hRec := checkLiaCutCert_sound leCert _ hLeCheck env
        simp only [List.all_cons, hSat, hAll, Bool.and_self] at hRec
        cases hRec
      · have hSat : evalLinConstraint env (negateLinConstraint { expr := expr, rhs := c }) = true := by
          rw [evalLinConstraint_neg]
          unfold evalLinConstraint
          simp [hCmp]
        have hRec := checkLiaCutCert_sound geCert _ hGeCheck env
        simp only [List.all_cons, hSat, hAll, Bool.and_self] at hRec
        cases hRec

-- ============================================================================
-- Section 3: Unified `checkLratCgCert` Soundness
-- ============================================================================

private theorem evalTheoryClause_false_implies_negHyps (atoms : List TheoryAtom) (env : Nat → Int) :
    ∀ cl negHyps,
      negateTheoryClause atoms cl = some negHyps →
      evalPropClause (theoryValuation atoms env) cl = false →
      negHyps.all (evalLinConstraint env) = true
  | [], negHyps, hNeg, _ => by
    unfold negateTheoryClause at hNeg
    cases hNeg; rfl
  | lit :: rest, negHyps, hNeg, hClFalse => by
    unfold negateTheoryClause at hNeg
    by_cases hZero : lit = 0
    · have hbz : (lit == 0) = true := beq_iff_eq.mpr hZero
      simp only [hbz, ↓reduceIte] at hNeg; cases hNeg
    · have hbz : (lit == 0) = false := beq_false_of_ne hZero
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hNeg
      cases hLk : lookupTheoryAtom atoms lit.natAbs with
      | none => simp [hLk] at hNeg
      | some c =>
        cases hTail : negateTheoryClause atoms rest with
        | none => simp [hLk, hTail] at hNeg
        | some tail =>
          simp only [hLk, hTail, Option.some.injEq] at hNeg
          subst hNeg
          unfold evalPropClause at hClFalse
          simp only [List.any_cons, Bool.or_eq_false_iff] at hClFalse
          rcases hClFalse with ⟨hLitFalse, hRestFalse⟩
          simp only [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, evalTheoryClause_false_implies_negHyps atoms env rest tail hTail hRestFalse⟩
          unfold evalPropLit theoryValuation at hLitFalse
          by_cases hPos : lit > 0
          · simp only [hPos, ↓reduceIte] at hLitFalse ⊢
            have hEqNat : lit.toNat = lit.natAbs := by
              cases lit with
              | ofNat n => rfl
              | negSucc k => exact absurd hPos (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)))
            rw [hEqNat, hLk] at hLitFalse
            dsimp only at hLitFalse
            rw [evalLinConstraint_neg, hLitFalse]; rfl
          · simp only [hPos, ↓reduceIte] at hLitFalse ⊢
            have hEqNat : (-lit).toNat = lit.natAbs := by
              cases lit with
              | ofNat n =>
                cases n with
                | zero => exact absurd rfl hZero
                | succ k => exact absurd (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)) hPos
              | negSucc k => rfl
            rw [hEqNat, hLk] at hLitFalse
            dsimp only at hLitFalse
            cases hc : evalLinConstraint env c with
            | true => rfl
            | false => rw [hc] at hLitFalse; cases hLitFalse

private theorem checkTheoryLemmas_sound (atoms : List TheoryAtom) (env : Nat → Int) :
    ∀ lemmas, checkTheoryLemmas atoms lemmas = true →
      evalPropCnf (theoryValuation atoms env) (lemmas.map Prod.fst) = true
  | [], _ => rfl
  | (cl, cert) :: rest, hCheck => by
    unfold checkTheoryLemmas at hCheck
    cases hNeg : negateTheoryClause atoms cl with
    | none => simp [hNeg] at hCheck
    | some negHyps =>
      simp only [hNeg, Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨hLia, hRest⟩
      simp only [List.map_cons, evalPropCnf, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, checkTheoryLemmas_sound atoms env rest hRest⟩
      cases hCl : evalPropClause (theoryValuation atoms env) cl with
      | true => rfl
      | false =>
        exfalso
        have hNegSat := evalTheoryClause_false_implies_negHyps atoms env cl negHyps hNeg hCl
        have hUnsat := checkLiaCutCert_sound cert negHyps hLia env
        rw [hNegSat] at hUnsat
        cases hUnsat

/-- **Unified Pure-Kernel Soundness of `checkLratCgCert`:**
    Any `cnf` refuted by `checkLratCgCert` is unsatisfiable under EVERY integer assignment `env`! -/
theorem checkLratCgCert_sound (cnf : PropCnf) (cert : LratCgCert)
    (hCheck : checkLratCgCert cnf cert = true) :
    ∀ env : Nat → Int, evalPropCnf (theoryValuation cert.atoms env) cnf = false := by
  intro env
  unfold checkLratCgCert at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨_, hLemmas⟩, hProp⟩
  have hPropUnsat := propCert_sound hProp (theoryValuation cert.atoms env)
  have hLemSat := checkTheoryLemmas_sound cert.atoms env cert.theoryLemmas hLemmas
  unfold evalPropCnf at hPropUnsat hLemSat ⊢
  rw [List.all_append, hLemSat, Bool.and_true] at hPropUnsat
  exact hPropUnsat

-- ============================================================================
-- Section 4: `OverflowVc`, `SpecLaw`, `Ic3InvariantCert`, & `NoSoftlockCert` Soundness
-- ============================================================================

private theorem checkOverflowVc_sound (vc : OverflowVc) (hCheck : checkOverflowVc vc = true) :
    ∀ env : Nat → Int, vc.hyps.all (evalLinConstraint env) = true →
      vc.width.minVal ≤ evalLinExpr env vc.expr ∧ evalLinExpr env vc.expr ≤ vc.width.maxVal := by
  intro env hHyps
  unfold checkOverflowVc at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨hLo, hHi⟩
  have hLoU := checkLiaCutCert_sound vc.loCert _ hLo env
  have hHiU := checkLiaCutCert_sound vc.hiCert _ hHi env
  simp only [List.all_cons, hHyps, Bool.and_true] at hLoU hHiU
  unfold evalLinConstraint at hLoU hHiU
  rw [evalLinExpr_neg] at hHiU
  simp only [decide_eq_false_iff_not] at hLoU hHiU
  omega

-- Clean standalone atom-allocator inductions for `buildLawUnsatCnf`, `buildInvNotTargetCnf`, `buildPolicyCoverCnf`
private def mkLawAtomsAux (nextId : Nat) : List LinConstraint → List TheoryAtom × PropCnf
  | [] => ([], [])
  | c :: rest =>
    let (as, cs) := mkLawAtomsAux (nextId + 1) rest
    ({ atomId := nextId, constraint := c } :: as, [Int.ofNat nextId] :: cs)

private theorem buildLawUnsatCnf_mkAtoms_eq :
    ∀ (n : Nat) (cs : List LinConstraint), buildLawUnsatCnf.mkAtoms n cs = mkLawAtomsAux n cs
  | _, [] => rfl
  | n, c :: rest => by
    unfold buildLawUnsatCnf.mkAtoms mkLawAtomsAux
    rw [buildLawUnsatCnf_mkAtoms_eq (n + 1) rest]

private theorem buildLawUnsatCnf_eq (law : SpecLaw) :
    buildLawUnsatCnf law =
      mkLawAtomsAux 1 (law.vars.flatMap (fun (v, w) => varWidthConstraints v w) ++ law.requires ++ [negateLinConstraint law.ensures]) := by
  unfold buildLawUnsatCnf
  exact buildLawUnsatCnf_mkAtoms_eq 1 _

private theorem lookupTheoryAtom_append_right :
    ∀ (xs ys : List TheoryAtom) (id : Nat),
      (∀ a ∈ xs, a.atomId < id) →
      lookupTheoryAtom (xs ++ ys) id = lookupTheoryAtom ys id
  | [], _, _, _ => rfl
  | a :: rest, ys, id, hLt => by
    have hNe : a.atomId ≠ id := by
      have := hLt a (List.mem_cons_self ..); omega
    have hb : (a.atomId == id) = false := beq_false_of_ne hNe
    simp only [List.cons_append, lookupTheoryAtom, hb, Bool.false_eq_true, ↓reduceIte]
    exact lookupTheoryAtom_append_right rest ys id (fun b hbMem => hLt b (List.mem_cons_of_mem _ hbMem))

private theorem mkLawAtomsAux_eval_true (env : Nat → Int) :
    ∀ (base : Nat) (cs : List LinConstraint) (extra : List TheoryAtom),
      base > 0 →
      cs.all (evalLinConstraint env) = true →
      (∀ a ∈ extra, a.atomId < base) →
      evalPropCnf (theoryValuation (extra ++ (mkLawAtomsAux base cs).1) env) (mkLawAtomsAux base cs).2 = true
  | _, [], _, _, _, _ => rfl
  | base, c :: rest, extra, hPos, hAll, hExtra => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hc, hRest⟩
    unfold mkLawAtomsAux
    dsimp only
    unfold evalPropCnf
    simp only [List.all_cons, Bool.and_eq_true]
    constructor
    · unfold evalPropClause evalPropLit theoryValuation
      have hGt : Int.ofNat base > 0 := Int.ofNat_lt.mpr hPos
      simp only [List.any_cons, List.any_nil, Bool.or_false, hGt, ↓reduceIte]
      change (match lookupTheoryAtom (extra ++ { atomId := base, constraint := c } :: (mkLawAtomsAux (base + 1) rest).1) base with
        | some c => evalLinConstraint env c | none => false) = true
      rw [lookupTheoryAtom_append_right extra _ base hExtra]
      unfold lookupTheoryAtom
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hc
    · have hEq : extra ++ ({ atomId := base, constraint := c } :: (mkLawAtomsAux (base + 1) rest).1) =
          (extra ++ [{ atomId := base, constraint := c }]) ++ (mkLawAtomsAux (base + 1) rest).1 := by
        simp [List.append_assoc]
      rw [hEq]
      exact mkLawAtomsAux_eval_true env (base + 1) rest (extra ++ [{ atomId := base, constraint := c }])
        (by omega) hRest (fun a ha => by
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha1 | rfl
          · have := hExtra a ha1; omega
          · dsimp only; omega)

private theorem checkSpecLaw_sound (law : SpecLaw) (hCheck : checkSpecLaw law = true) :
    let reqHyps := law.vars.flatMap (fun (v, w) => varWidthConstraints v w) ++ law.requires
    (∃ env : Nat → Int, reqHyps.all (evalLinConstraint env) = true) ∧
    (∀ env : Nat → Int, reqHyps.all (evalLinConstraint env) = true → evalLinConstraint env law.ensures = true) := by
  unfold checkSpecLaw at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨_, _⟩, hWit⟩, _⟩, hAtoms⟩, hLrat⟩
  refine ⟨⟨lookupVarEnv law.reqWitness, hWit⟩, ?_⟩
  intro env hReq
  cases hEns : evalLinConstraint env law.ensures with
  | true => rfl
  | false =>
    exfalso
    have hNegEns : evalLinConstraint env (negateLinConstraint law.ensures) = true := by
      rw [evalLinConstraint_neg, hEns]; rfl
    have hAll : (law.vars.flatMap (fun (v, w) => varWidthConstraints v w) ++ law.requires ++ [negateLinConstraint law.ensures]).all (evalLinConstraint env) = true := by
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hReq, hNegEns]
    have hSat := mkLawAtomsAux_eval_true env 1 _ [] (by omega) hAll (fun _ h => by cases h)
    have hUnsat := checkLratCgCert_sound (buildLawUnsatCnf law).2 law.proofCert hLrat env
    rw [hAtoms, buildLawUnsatCnf_eq] at hUnsat
    simp only [List.nil_append] at hSat
    rw [hSat] at hUnsat
    cases hUnsat

-- ============================================================================
-- Section 5: Operational vs Symbolic Agreement & `Ic3InvariantCert` / `NoSoftlockCert` Soundness
-- ============================================================================

private theorem checkImplicationList_sound (hyps : List LinConstraint) (env : Nat → Int)
    (hHyps : hyps.all (evalLinConstraint env) = true) :
    ∀ goals certs, checkImplicationList hyps goals certs = true →
      goals.all (evalLinConstraint env) = true
  | [], [], _ => rfl
  | c :: cs, cert :: certs, hCheck => by
    unfold checkImplicationList at hCheck
    simp only [Bool.and_eq_true] at hCheck
    rcases hCheck with ⟨hOne, hRest⟩
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, checkImplicationList_sound hyps env hHyps cs certs hRest⟩
    cases hc : evalLinConstraint env c with
    | true => rfl
    | false =>
      exfalso
      have hNeg : evalLinConstraint env (negateLinConstraint c) = true := by
        rw [evalLinConstraint_neg, hc]; rfl
      have hUnsat := checkLiaCutCert_sound cert _ hOne env
      simp only [List.all_cons, hNeg, hHyps, Bool.and_self] at hUnsat
      cases hUnsat
  | [], _ :: _, hCheck => by unfold checkImplicationList at hCheck; cases hCheck
  | _ :: _, [], hCheck => by unfold checkImplicationList at hCheck; cases hCheck

private theorem evalLinTerms_congr (e1 e2 : Nat → Int) (allowed : List Nat)
    (hEq : ∀ v, allowed.contains v = true → e1 v = e2 v) :
    ∀ ts, ts.all (fun (v, _) => allowed.contains v) = true →
      evalLinTerms e1 ts = evalLinTerms e2 ts
  | [], _ => rfl
  | (v, c) :: rest, hIn => by
    simp only [List.all_cons, Bool.and_eq_true] at hIn
    rcases hIn with ⟨hv, hRest⟩
    simp only [evalLinTerms, hEq v hv, evalLinTerms_congr e1 e2 allowed hEq rest hRest]

private theorem evalLinExpr_congr (e1 e2 : Nat → Int) (allowed : List Nat) (e : LinExpr)
    (hEq : ∀ v, allowed.contains v = true → e1 v = e2 v)
    (hIn : linExprVarsIn allowed e = true) :
    evalLinExpr e1 e = evalLinExpr e2 e := by
  unfold evalLinExpr
  rw [evalLinTerms_congr e1 e2 allowed hEq e.terms hIn]

private theorem evalLinTerms_subst (env : Nat → Int) (updates : List (Nat × LinExpr)) :
    ∀ ts, evalLinExpr env (substLinTerms updates ts) =
      evalLinTerms (fun v => evalLinExpr env (lookupUpdate updates v)) ts
  | [] => by simp [substLinTerms, evalLinExpr, evalLinTerms]
  | (v, c) :: rest => by
    simp only [substLinTerms, evalLinExpr_add, evalLinExpr_scale,
      evalLinTerms_subst env updates rest, evalLinTerms]

private theorem evalLinExpr_subst (env : Nat → Int) (updates : List (Nat × LinExpr)) (e : LinExpr) :
    evalLinExpr env (substLinExpr updates e) =
      evalLinExpr (fun v => evalLinExpr env (lookupUpdate updates v)) e := by
  unfold substLinExpr
  rw [evalLinExpr_add, evalLinTerms_subst]
  simp [evalLinExpr, evalLinTerms]

private theorem evalLinConstraint_subst (env : Nat → Int) (updates : List (Nat × LinExpr)) (c : LinConstraint) :
    evalLinConstraint env (substLinConstraint updates c) =
      evalLinConstraint (fun v => evalLinExpr env (lookupUpdate updates v)) c := by
  unfold evalLinConstraint substLinConstraint
  rw [evalLinExpr_subst]

private theorem lookupVarEnv_map_apply (env : Nat → Int) (updates : List (Nat × LinExpr)) :
    ∀ (sv : List Nat) (v : Nat),
      sv.contains v = true →
      lookupVarEnv (sv.map (fun u => (u, evalLinExpr env (lookupUpdate updates u)))) v =
        evalLinExpr env (lookupUpdate updates v)
  | [], _, h => by simp at h
  | u :: rest, v, h => by
    simp only [List.map_cons, lookupVarEnv]
    by_cases heq : v = u
    · subst heq; simp
    · have hb : (v == u) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hRest : rest.contains v = true := by
        simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | hr
        · exact absurd rfl heq
        · exact hr
      exact lookupVarEnv_map_apply env updates rest v hRest

private theorem lookupTransition_mem :
    ∀ (trs : List TransitionRule) (bid : Nat) (tr : TransitionRule),
      lookupTransition trs bid = some tr → tr ∈ trs
  | [], _, _, h => by cases h
  | t :: rest, bid, tr, h => by
    unfold lookupTransition at h
    by_cases heq : t.branchId = bid
    · have hb : (t.branchId == bid) = true := beq_iff_eq.mpr heq
      simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
    · have hb : (t.branchId == bid) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupTransition_mem rest bid tr h)

private theorem ic3_step_preserves (m : SpecMachine) (st : List (Nat × Int)) (tr : TransitionRule)
    (hWf : machineVarsWellFormed m = true)
    (hIc3 : checkIc3Invariant m m.ic3Cert = true)
    (hMem : tr ∈ m.transitions)
    (hInv : m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv st)) = true)
    (hGuard : tr.guard.all (evalLinConstraint (lookupVarEnv st)) = true) :
    m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv (applyTransition m.stateVars st tr))) = true := by
  unfold checkIc3Invariant at hIc3
  simp only [Bool.and_eq_true] at hIc3
  rcases hIc3 with ⟨⟨⟨⟨_, _⟩, hStepAll⟩, _⟩, _⟩
  rw [List.all_eq_true] at hStepAll
  have hTr := hStepAll tr hMem
  cases hSC : lookupStepCerts m.ic3Cert.stepCerts tr.branchId with
  | none => simp [hSC] at hTr
  | some certs =>
    simp only [hSC] at hTr
    have hHyps : (tr.guard ++ m.ic3Cert.inv).all (evalLinConstraint (lookupVarEnv st)) = true := by
      simp [List.all_append, hGuard, hInv]
    have hNext := checkImplicationList_sound (tr.guard ++ m.ic3Cert.inv) (lookupVarEnv st) hHyps
      (m.ic3Cert.inv.map (substLinConstraint tr.updates)) certs hTr
    unfold machineVarsWellFormed at hWf
    simp only [Bool.and_eq_true] at hWf
    have hInvVars : linConstraintsVarsIn m.stateVars m.ic3Cert.inv = true := hWf.1.2
    unfold linConstraintsVarsIn at hInvVars
    rw [List.all_eq_true] at hNext hInvVars ⊢
    intro c hcMem
    have hSubstTrue := hNext (substLinConstraint tr.updates c) (List.mem_map_of_mem hcMem)
    rw [evalLinConstraint_subst] at hSubstTrue
    unfold evalLinConstraint at hSubstTrue ⊢
    have hEqExpr : evalLinExpr (lookupVarEnv (applyTransition m.stateVars st tr)) c.expr =
        evalLinExpr (fun v => evalLinExpr (lookupVarEnv st) (lookupUpdate tr.updates v)) c.expr := by
      apply evalLinExpr_congr _ _ m.stateVars c.expr _ (hInvVars c hcMem)
      intro v hv
      unfold applyTransition
      exact lookupVarEnv_map_apply (lookupVarEnv st) tr.updates m.stateVars v hv
    rw [hEqExpr]
    exact hSubstTrue

private theorem execWitnessSteps_preserves_inv (m : SpecMachine)
    (hWf : machineVarsWellFormed m = true)
    (hIc3 : checkIc3Invariant m m.ic3Cert = true) :
    ∀ steps st finalSt,
      m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv st)) = true →
      execWitnessSteps m st steps = some finalSt →
      m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv finalSt)) = true
  | [], st, finalSt, hInv, hExec => by
    unfold execWitnessSteps at hExec
    split at hExec
    · cases hExec
    · cases hExec; exact hInv
  | bid :: rest, st, finalSt, hInv, hExec => by
    unfold execWitnessSteps at hExec
    split at hExec
    · cases hExec
    · cases hLk : lookupTransition m.transitions bid with
      | none => simp [hLk] at hExec
      | some tr =>
        simp only [hLk] at hExec
        cases hG : tr.guard.all (evalLinConstraint (lookupVarEnv st)) with
        | false => simp [hG] at hExec
        | true =>
          simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExec
          have hInvNext := ic3_step_preserves m st tr hWf hIc3 (lookupTransition_mem m.transitions bid tr hLk) hInv hG
          exact execWitnessSteps_preserves_inv m hWf hIc3 rest (applyTransition m.stateVars st tr) finalSt hInvNext hExec

private theorem checkSpecMachine_ic3_exec_sound (m : SpecMachine) (init : List (Nat × Int))
    (steps : List Nat) (finalSt : List (Nat × Int))
    (hCheck : checkSpecMachine m = true)
    (hInit : m.initConstraints.all (evalLinConstraint (lookupVarEnv init)) = true)
    (hExec : execWitnessSteps m init steps = some finalSt) :
    m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv finalSt)) = true ∧
    m.safetyInv.all (evalLinConstraint (lookupVarEnv finalSt)) = true := by
  unfold checkSpecMachine at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨_, _⟩, hWf⟩, hIc3⟩, _⟩, _⟩
  have hIc3Copy := hIc3
  unfold checkIc3Invariant at hIc3Copy
  simp only [Bool.and_eq_true] at hIc3Copy
  rcases hIc3Copy with ⟨⟨⟨⟨_, hInitCert⟩, _⟩, hSafeCert⟩, _⟩
  have hInv0 := checkImplicationList_sound m.initConstraints (lookupVarEnv init) hInit m.ic3Cert.inv m.ic3Cert.initCerts hInitCert
  have hInvF := execWitnessSteps_preserves_inv m hWf hIc3 steps init finalSt hInv0 hExec
  have hSafeF := checkImplicationList_sound m.ic3Cert.inv (lookupVarEnv finalSt) hInvF m.safetyInv m.ic3Cert.safetyCerts hSafeCert
  exact ⟨hInvF, hSafeF⟩

-- Helper allocator for `buildInvNotTargetCnf` & `buildPolicyCoverCnf`
private def allocAtomsAux (nextId : Nat) : List LinConstraint → List TheoryAtom × List Nat × Nat
  | [] => ([], [], nextId)
  | c :: rest =>
    let (as, ids, fin) := allocAtomsAux (nextId + 1) rest
    ({ atomId := nextId, constraint := c } :: as, nextId :: ids, fin)

private theorem allocAtomsAux_bounds :
    ∀ (base : Nat) (cs : List LinConstraint),
      base ≤ (allocAtomsAux base cs).2.2 ∧
      ∀ a ∈ (allocAtomsAux base cs).1, base ≤ a.atomId ∧ a.atomId < (allocAtomsAux base cs).2.2
  | base, [] => ⟨Nat.le_refl base, fun _ h => by cases h⟩
  | base, c :: rest => by
    have ⟨hGe, hMem⟩ := allocAtomsAux_bounds (base + 1) rest
    unfold allocAtomsAux
    rcases hRec : allocAtomsAux (base + 1) rest with ⟨as, ids, fin⟩
    rw [hRec] at hGe hMem
    dsimp only at hGe hMem ⊢
    refine ⟨by omega, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hTail
    · exact ⟨Nat.le_refl base, by dsimp only; omega⟩
    · have ⟨h1, h2⟩ := hMem a hTail
      exact ⟨by omega, h2⟩

private theorem allocAtomsAux_units_true (env : Nat → Int) :
    ∀ (base : Nat) (cs : List LinConstraint) (pfx sfx : List TheoryAtom),
      base > 0 →
      (∀ a ∈ pfx, a.atomId < base) →
      cs.all (evalLinConstraint env) = true →
      evalPropCnf (theoryValuation (pfx ++ (allocAtomsAux base cs).1 ++ sfx) env)
        ((allocAtomsAux base cs).2.1.map (fun id => [Int.ofNat id])) = true
  | _, [], _, _, _, _, _ => rfl
  | base, c :: rest, pfx, sfx, hPos, hPfx, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hc, hRest⟩
    unfold allocAtomsAux
    dsimp only
    unfold evalPropCnf
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
    constructor
    · unfold evalPropClause evalPropLit theoryValuation
      have hGt : Int.ofNat base > 0 := Int.ofNat_lt.mpr hPos
      simp only [List.any_cons, List.any_nil, Bool.or_false, hGt, ↓reduceIte]
      change (match lookupTheoryAtom (pfx ++ ({ atomId := base, constraint := c } :: (allocAtomsAux (base + 1) rest).1) ++ sfx) base with
        | some c => evalLinConstraint env c | none => false) = true
      rw [List.append_assoc, lookupTheoryAtom_append_right pfx _ base hPfx]
      simp only [List.cons_append, lookupTheoryAtom, beq_self_eq_true, ↓reduceIte]
      exact hc
    · have hAssoc : pfx ++ ({ atomId := base, constraint := c } :: (allocAtomsAux (base + 1) rest).1) ++ sfx =
          (pfx ++ [{ atomId := base, constraint := c }]) ++ (allocAtomsAux (base + 1) rest).1 ++ sfx := by
        simp [List.append_assoc]
      rw [hAssoc]
      exact allocAtomsAux_units_true env (base + 1) rest (pfx ++ [{ atomId := base, constraint := c }]) sfx
        (by omega) (fun a ha => by
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with h1 | rfl
          · have := hPfx a h1; omega
          · dsimp only; omega) hRest

private theorem allocAtomsAux_negClause_true (env : Nat → Int) :
    ∀ (base : Nat) (cs : List LinConstraint) (pfx sfx : List TheoryAtom),
      base > 0 →
      (∀ a ∈ pfx, a.atomId < base) →
      cs.all (evalLinConstraint env) = false →
      evalPropClause (theoryValuation (pfx ++ (allocAtomsAux base cs).1 ++ sfx) env)
        ((allocAtomsAux base cs).2.1.map (fun id => -(Int.ofNat id))) = true
  | _, [], _, _, _, _, hFalse => by simp at hFalse
  | base, c :: rest, pfx, sfx, hPos, hPfx, hFalse => by
    unfold allocAtomsAux
    dsimp only
    unfold evalPropClause
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true]
    cases hc : evalLinConstraint env c with
    | false =>
      left
      unfold evalPropLit theoryValuation
      have hNotGt : ¬(-(Int.ofNat base) > 0) := by
        have hPosI : Int.ofNat base > 0 := Int.ofNat_lt.mpr hPos
        omega
      simp only [hNotGt, ↓reduceIte, Int.neg_neg]
      change !(match lookupTheoryAtom (pfx ++ ({ atomId := base, constraint := c } :: (allocAtomsAux (base + 1) rest).1) ++ sfx) base with
        | some c => evalLinConstraint env c | none => false) = true
      rw [List.append_assoc, lookupTheoryAtom_append_right pfx _ base hPfx]
      simp only [List.cons_append, lookupTheoryAtom, beq_self_eq_true, ↓reduceIte, hc]
      rfl
    | true =>
      right
      simp only [List.all_cons, hc, Bool.true_and] at hFalse
      have hAssoc : pfx ++ ({ atomId := base, constraint := c } :: (allocAtomsAux (base + 1) rest).1) ++ sfx =
          (pfx ++ [{ atomId := base, constraint := c }]) ++ (allocAtomsAux (base + 1) rest).1 ++ sfx := by
        simp [List.append_assoc]
      rw [hAssoc]
      exact allocAtomsAux_negClause_true env (base + 1) rest (pfx ++ [{ atomId := base, constraint := c }]) sfx
        (by omega) (fun a ha => by
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with h1 | rfl
          · have := hPfx a h1; omega
          · dsimp only; omega) hFalse

private def allocArmsAux (nextId : Nat) : List SoftlockPolicyArm → List TheoryAtom × PropCnf × Nat
  | [] => ([], [], nextId)
  | arm :: rest =>
    let (aAtoms, aIds, nA) := allocAtomsAux nextId arm.armGuard
    let (rAtoms, rCnf, nR) := allocArmsAux nA rest
    let negClause : PropClause := aIds.map (fun id => -(Int.ofNat id))
    (aAtoms ++ rAtoms, negClause :: rCnf, nR)

private theorem allocArmsAux_false_implies_all_sat (env : Nat → Int) :
    ∀ (base : Nat) (arms : List SoftlockPolicyArm) (pfx sfx : List TheoryAtom),
      base > 0 →
      (∀ a ∈ pfx, a.atomId < base) →
      (∀ arm ∈ arms, arm.armGuard.all (evalLinConstraint env) = false) →
      evalPropCnf (theoryValuation (pfx ++ (allocArmsAux base arms).1 ++ sfx) env)
        (allocArmsAux base arms).2.1 = true
  | _, [], _, _, _, _, _ => rfl
  | base, arm :: rest, pfx, sfx, hPos, hPfx, hAllFalse => by
    unfold allocArmsAux
    dsimp only
    unfold evalPropCnf
    simp only [List.all_cons, Bool.and_eq_true]
    have hArmF := hAllFalse arm (List.mem_cons_self ..)
    have ⟨hGe, hMem⟩ := allocAtomsAux_bounds base arm.armGuard
    constructor
    · have hAssoc : pfx ++ ((allocAtomsAux base arm.armGuard).1 ++ (allocArmsAux (allocAtomsAux base arm.armGuard).2.2 rest).1) ++ sfx =
          pfx ++ (allocAtomsAux base arm.armGuard).1 ++ ((allocArmsAux (allocAtomsAux base arm.armGuard).2.2 rest).1 ++ sfx) := by
        simp [List.append_assoc]
      rw [hAssoc]
      exact allocAtomsAux_negClause_true env base arm.armGuard pfx _ hPos hPfx hArmF
    · have hAssoc : pfx ++ ((allocAtomsAux base arm.armGuard).1 ++ (allocArmsAux (allocAtomsAux base arm.armGuard).2.2 rest).1) ++ sfx =
          (pfx ++ (allocAtomsAux base arm.armGuard).1) ++ (allocArmsAux (allocAtomsAux base arm.armGuard).2.2 rest).1 ++ sfx := by
        simp [List.append_assoc]
      rw [hAssoc]
      apply allocArmsAux_false_implies_all_sat env (allocAtomsAux base arm.armGuard).2.2 rest
        (pfx ++ (allocAtomsAux base arm.armGuard).1) sfx (by omega) _ (fun a ha => hAllFalse a (List.mem_cons_of_mem _ ha))
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with h1 | h2
      · have := hPfx a h1; omega
      · exact (hMem a h2).2

private theorem buildInvNotTargetCnf_allocAtoms_eq :
    ∀ (n : Nat) (cs : List LinConstraint), buildInvNotTargetCnf.allocAtoms n cs = allocAtomsAux n cs
  | _, [] => rfl
  | n, c :: rest => by
    unfold buildInvNotTargetCnf.allocAtoms allocAtomsAux
    rw [buildInvNotTargetCnf_allocAtoms_eq (n + 1) rest]

private theorem buildPolicyCoverCnf_allocAtoms_eq :
    ∀ (n : Nat) (cs : List LinConstraint), buildPolicyCoverCnf.allocAtoms n cs = allocAtomsAux n cs
  | _, [] => rfl
  | n, c :: rest => by
    unfold buildPolicyCoverCnf.allocAtoms allocAtomsAux
    rw [buildPolicyCoverCnf_allocAtoms_eq (n + 1) rest]

private theorem buildPolicyCoverCnf_allocArms_eq :
    ∀ (n : Nat) (arms : List SoftlockPolicyArm), buildPolicyCoverCnf.allocArms n arms = allocArmsAux n arms
  | _, [] => rfl
  | n, arm :: rest => by
    unfold buildPolicyCoverCnf.allocArms allocArmsAux
    rw [buildPolicyCoverCnf_allocAtoms_eq n arm.armGuard]
    rcases allocAtomsAux n arm.armGuard with ⟨aAtoms, aIds, nA⟩
    dsimp only
    rw [buildPolicyCoverCnf_allocArms_eq nA rest]

private theorem buildInvNotTargetCnf_eq (inv target ext : List LinConstraint) :
    buildInvNotTargetCnf inv target ext =
      let (invAtoms, invIds, n1) := allocAtomsAux 1 inv
      let (tgtAtoms, tgtIds, n2) := allocAtomsAux n1 target
      let (extAtoms, extIds, _)  := allocAtomsAux n2 ext
      (invAtoms ++ tgtAtoms ++ extAtoms,
       invIds.map (fun id => [Int.ofNat id]) ++ [tgtIds.map (fun id => -(Int.ofNat id))] ++ extIds.map (fun id => [Int.ofNat id])) := by
  unfold buildInvNotTargetCnf
  simp only [buildInvNotTargetCnf_allocAtoms_eq]

private theorem buildPolicyCoverCnf_eq (inv target : List LinConstraint) (arms : List SoftlockPolicyArm) :
    buildPolicyCoverCnf inv target arms =
      let (invAtoms, invIds, n1) := allocAtomsAux 1 inv
      let (tgtAtoms, tgtIds, n2) := allocAtomsAux n1 target
      let (armAtoms, armCnf, _)  := allocArmsAux n2 arms
      (invAtoms ++ tgtAtoms ++ armAtoms,
       invIds.map (fun id => [Int.ofNat id]) ++ [tgtIds.map (fun id => -(Int.ofNat id))] ++ armCnf) := by
  unfold buildPolicyCoverCnf
  simp only [buildPolicyCoverCnf_allocAtoms_eq, buildPolicyCoverCnf_allocArms_eq]

private theorem checkNoSoftlock_sound (m : SpecMachine) (ns : NoSoftlockCert) (env : Nat → Int)
    (hCheck : checkNoSoftlock m m.ic3Cert.inv ns = true)
    (hInv : m.ic3Cert.inv.all (evalLinConstraint env) = true)
    (hNotTgt : ns.target.all (evalLinConstraint env) = false) :
    (1 ≤ evalLinExpr env ns.rankExpr ∧ evalLinExpr env ns.rankExpr ≤ ns.boundK) ∧
    ∃ tr, tr ∈ m.transitions ∧
      tr.guard.all (evalLinConstraint env) = true ∧
      evalLinExpr env (substLinExpr tr.updates ns.rankExpr) ≤ evalLinExpr env ns.rankExpr - 1 := by
  unfold checkNoSoftlock at hCheck
  split at hCheck
  · cases hCheck
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
    rcases hCheck with ⟨⟨⟨⟨hPosAt, hPosLrat⟩, ⟨hBndAt, hBndLrat⟩⟩, ⟨hCovAt, hCovLrat⟩⟩, hArmsAll⟩
    have ⟨hN1Ge, hInvMem⟩ := allocAtomsAux_bounds 1 m.ic3Cert.inv
    have ⟨hN2Ge, hTgtMem⟩ := allocAtomsAux_bounds (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target
    -- 1. `1 ≤ evalLinExpr env ns.rankExpr`
    have hRankPos : 1 ≤ evalLinExpr env ns.rankExpr := by
      by_cases hLe0 : evalLinExpr env ns.rankExpr ≤ 0
      · exfalso
        let vLeZero : LinConstraint := { expr := ns.rankExpr, rhs := 0 }
        have hVSat : [vLeZero].all (evalLinConstraint env) = true := by
          simp [evalLinConstraint, vLeZero, hLe0]
        have hUnsat := checkLratCgCert_sound (buildInvNotTargetCnf m.ic3Cert.inv ns.target [vLeZero]).2 ns.rankPosCert hPosLrat env
        rw [hPosAt, buildInvNotTargetCnf_eq] at hUnsat
        dsimp only at hUnsat
        have h1 := allocAtomsAux_units_true env 1 m.ic3Cert.inv []
          ((allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1 ++
           (allocAtomsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 [vLeZero]).1)
          (by omega) (fun _ h => by cases h) hInv
        have h2 := allocAtomsAux_negClause_true env (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target
          (allocAtomsAux 1 m.ic3Cert.inv).1
          (allocAtomsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 [vLeZero]).1
          (by omega) (fun a ha => (hInvMem a ha).2) hNotTgt
        have h3 := allocAtomsAux_units_true env (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2
          [vLeZero] ((allocAtomsAux 1 m.ic3Cert.inv).1 ++ (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1)
          [] (by omega)
          (fun a ha => by
            simp only [List.mem_append] at ha
            rcases ha with ha1 | ha2
            · have := (hInvMem a ha1).2; omega
            · exact (hTgtMem a ha2).2) hVSat
        simp only [List.nil_append, List.append_nil, List.append_assoc] at h1 h2 h3 hUnsat
        unfold evalPropCnf at h1 h3 hUnsat
        rw [List.all_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hUnsat
        rw [h1, h2, h3] at hUnsat
        cases hUnsat
      · omega
    -- 2. `evalLinExpr env ns.rankExpr ≤ ns.boundK`
    have hRankBnd : evalLinExpr env ns.rankExpr ≤ ns.boundK := by
      by_cases hGtK : evalLinExpr env ns.rankExpr > ns.boundK
      · exfalso
        let vGtK : LinConstraint := { expr := negateLinExpr ns.rankExpr, rhs := -(ns.boundK + 1) }
        have hVSat : [vGtK].all (evalLinConstraint env) = true := by
          simp only [List.all_cons, List.all_nil, Bool.and_true, evalLinConstraint, vGtK, evalLinExpr_neg, decide_eq_true_eq]
          omega
        have hUnsat := checkLratCgCert_sound (buildInvNotTargetCnf m.ic3Cert.inv ns.target [vGtK]).2 ns.rankBoundCert hBndLrat env
        rw [hBndAt, buildInvNotTargetCnf_eq] at hUnsat
        dsimp only at hUnsat
        have h1 := allocAtomsAux_units_true env 1 m.ic3Cert.inv []
          ((allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1 ++
           (allocAtomsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 [vGtK]).1)
          (by omega) (fun _ h => by cases h) hInv
        have h2 := allocAtomsAux_negClause_true env (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target
          (allocAtomsAux 1 m.ic3Cert.inv).1
          (allocAtomsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 [vGtK]).1
          (by omega) (fun a ha => (hInvMem a ha).2) hNotTgt
        have h3 := allocAtomsAux_units_true env (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2
          [vGtK] ((allocAtomsAux 1 m.ic3Cert.inv).1 ++ (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1)
          [] (by omega)
          (fun a ha => by
            simp only [List.mem_append] at ha
            rcases ha with ha1 | ha2
            · have := (hInvMem a ha1).2; omega
            · exact (hTgtMem a ha2).2) hVSat
        simp only [List.nil_append, List.append_nil, List.append_assoc] at h1 h2 h3 hUnsat
        unfold evalPropCnf at h1 h3 hUnsat
        rw [List.all_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hUnsat
        rw [h1, h2, h3] at hUnsat
        cases hUnsat
      · omega
    -- 3. Some policy arm fires -> enabled transition with strict rank decrease!
    have hExArm : ∃ arm ∈ ns.policyArms, arm.armGuard.all (evalLinConstraint env) = true := by
      cases hAny : ns.policyArms.any (fun arm => arm.armGuard.all (evalLinConstraint env)) with
      | true =>
        rw [List.any_eq_true] at hAny
        exact hAny
      | false =>
        exfalso
        have hAllF : ∀ arm ∈ ns.policyArms, arm.armGuard.all (evalLinConstraint env) = false := by
          intro arm hMem
          cases hA : arm.armGuard.all (evalLinConstraint env) with
          | false => rfl
          | true =>
            have hT : ns.policyArms.any (fun a => a.armGuard.all (evalLinConstraint env)) = true :=
              List.any_eq_true.mpr ⟨arm, hMem, hA⟩
            rw [hT] at hAny; cases hAny
        have hUnsat := checkLratCgCert_sound (buildPolicyCoverCnf m.ic3Cert.inv ns.target ns.policyArms).2 ns.policyCoverCert hCovLrat env
        rw [hCovAt, buildPolicyCoverCnf_eq] at hUnsat
        dsimp only at hUnsat
        have h1 := allocAtomsAux_units_true env 1 m.ic3Cert.inv []
          ((allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1 ++
           (allocArmsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 ns.policyArms).1)
          (by omega) (fun _ h => by cases h) hInv
        have h2 := allocAtomsAux_negClause_true env (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target
          (allocAtomsAux 1 m.ic3Cert.inv).1
          (allocArmsAux (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 ns.policyArms).1
          (by omega) (fun a ha => (hInvMem a ha).2) hNotTgt
        have h3 := allocArmsAux_false_implies_all_sat env
          (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).2.2 ns.policyArms
          ((allocAtomsAux 1 m.ic3Cert.inv).1 ++ (allocAtomsAux (allocAtomsAux 1 m.ic3Cert.inv).2.2 ns.target).1)
          [] (by omega)
          (fun a ha => by
            simp only [List.mem_append] at ha
            rcases ha with ha1 | ha2
            · have := (hInvMem a ha1).2; omega
            · exact (hTgtMem a ha2).2) hAllF
        simp only [List.nil_append, List.append_nil, List.append_assoc] at h1 h2 h3 hUnsat
        unfold evalPropCnf at h1 h3 hUnsat
        rw [List.all_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hUnsat
        rw [h1, h2, h3] at hUnsat
        cases hUnsat
    rcases hExArm with ⟨arm, hArmMem, hArmGuard⟩
    rw [List.all_eq_true] at hArmsAll
    have hArmOk := hArmsAll arm hArmMem
    split at hArmOk
    · cases hArmOk
    · cases hLk : lookupTransition m.transitions arm.branchId with
      | none => simp [hLk] at hArmOk
      | some tr =>
        simp only [hLk, Bool.and_eq_true] at hArmOk
        rcases hArmOk with ⟨hGuardCert, hDecCert⟩
        have hHyps : (arm.armGuard ++ m.ic3Cert.inv).all (evalLinConstraint env) = true := by
          simp [List.all_append, hArmGuard, hInv]
        have hTrGuard := checkImplicationList_sound (arm.armGuard ++ m.ic3Cert.inv) env hHyps tr.guard arm.guardCerts hGuardCert
        have hDecU := checkLiaCutCert_sound arm.decreaseCert _ hDecCert env
        simp only [List.all_cons, hHyps, Bool.and_true] at hDecU
        rw [evalLinConstraint_neg] at hDecU
        cases hDec : evalLinConstraint env { expr := subLinExpr (substLinExpr tr.updates ns.rankExpr) ns.rankExpr, rhs := -1 } with
        | false => rw [hDec] at hDecU; cases hDecU
        | true =>
          unfold evalLinConstraint subLinExpr at hDec
          rw [evalLinExpr_add, evalLinExpr_neg] at hDec
          simp only [decide_eq_true_eq] at hDec
          exact ⟨⟨hRankPos, hRankBnd⟩, ⟨tr, lookupTransition_mem m.transitions arm.branchId tr hLk, hTrGuard, by omega⟩⟩

-- ============================================================================
-- Section 6: Main Production Contract Theorem (`VerifiedSpecDsl`)
-- ============================================================================

/-- **Main Track C4 Theorem:** Production `runtimeSpecDslImpl` (`SimplexLra` + `PdrIc3`) satisfies
    ALL 14 obligations of `VerifiedSpecDsl` with zero `sorry` and zero custom axioms! -/
theorem verified_spec_dsl_runtime : VerifiedSpecDsl runtimeSpecDslImpl where
  lia_matches := fun _ _ => rfl
  lia_sound := fun hyps cert h => checkLiaCutCert_sound cert hyps h
  lrat_cg_matches := fun _ _ => rfl
  lrat_cg_sound := fun cnf cert h => checkLratCgCert_sound cnf cert h
  overflow_matches := fun _ => rfl
  overflow_sound := fun vc h => checkOverflowVc_sound vc h
  law_matches := fun _ => rfl
  law_sound := fun law h => checkSpecLaw_sound law h
  machine_matches := fun _ => rfl
  ic3_exec_sound := fun m init steps finalSt hM hI hE =>
    checkSpecMachine_ic3_exec_sound m init steps finalSt hM hI hE
  no_softlock_sound := fun m ns hM hNs env hInv hNotTgt => by
    change checkSpecMachine m = true at hM
    unfold checkSpecMachine at hM
    simp only [hNs, Bool.and_eq_true] at hM
    exact checkNoSoftlock_sound m ns env hM.2 hInv hNotTgt
  prooflock_matches := fun _ _ _ _ => rfl
  floors_matches := fun _ => rfl
  obs_det := fun law => by
    refine ⟨?_, rfl⟩
    intro _
    rfl

end Wrela.Proof.Epoch3.SpecDsl
