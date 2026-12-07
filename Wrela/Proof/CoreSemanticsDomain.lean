/-
Stage B Pure-Kernel Proof: Soundness & Parametric Completeness of Production
`Wrela.Impl.Frontend.CoreVerify.runtimeCoreVerifierImpl` (`Wrela.Proof.CoreSemantics`).

Pure-Kernel Tier (zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero wildcards on closed enums, verified by BOTH `leanchecker-paranoid` AND `nanoda_bin`).

Proves `verifiedCoreSemanticsWitness : VerifiedCoreSemantics runtimeCoreVerifierImpl`
directly over the production Stage B verifier (`CoreVerify`), LIA Farkas prover (`Lia`),
E-Graph congruence prover (`EGraphInv`), and LRAT-RUP prover (`CdclLrat`).
-/

import Wrela.Spec.CoreSemantics
import Wrela.Impl.Frontend.CoreVerify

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
-- Section 1: Certificate-Emitting Solver Soundness & Parametric Completeness
-- ============================================================================

theorem proveLiaFarkasCert_sound (maxSteps : Nat) (atoms : List LiaAtom) (cert : LiaCert)
    (h : proveLiaFarkasCert maxSteps atoms = some cert) :
    checkLiaFarkasCert atoms cert = true := by
  unfold proveLiaFarkasCert at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

theorem proveLiaFarkasCert_parametric (maxSteps : Nat) (v : Nat) (a b : Int) (hab : a > b) :
    ∃ cert, proveLiaFarkasCert maxSteps
      [{ coeffs := [(v, 1)], rhs := b }, { coeffs := [(v, -1)], rhs := -a }] = some cert := by
  refine ⟨{ multipliers := [1, 1] }, ?_⟩
  have hlt : b + -a < 0 := by omega
  unfold proveLiaFarkasCert
  simp [List.zipIdx, normalizeAtom, dedupNats, simplifyCoeffsAux, coeffOfVar,
    findZeroContradiction, findSingleVarPair, findSingleVarPairAux, mkMultList,
    List.range, List.range.loop,
    checkLiaFarkasCert, combineAtomCoeffs, combineAtomRhs, scaleCoeffs,
    collectAtomVars, hlt]

theorem liaCertLt_sound {a b : Int} (h : liaCertLt a b = true) : a < b := by
  unfold liaCertLt at h
  cases hp : proveLiaFarkasCert 16 [{ coeffs := [(0, 1)], rhs := a }, { coeffs := [(0, -1)], rhs := -b }] with
  | none => rw [hp] at h; cases h
  | some cert =>
    have hchk := proveLiaFarkasCert_sound 16 _ cert hp
    have hunsat := liaFarkasCert_sound hchk (fun _ => a)
    by_cases hlt : a < b
    · exact hlt
    · exfalso
      apply hunsat
      intro atom hatom
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hatom
      rcases hatom with rfl | rfl
      · simp [evalLiaAtom, evalLiaLinear]
      · simp [evalLiaAtom, evalLiaLinear]; omega

theorem liaCertLe_sound {a b : Int} (h : liaCertLe a b = true) : a ≤ b := by
  have hlt := liaCertLt_sound h
  omega

theorem liaCertLt_of_lt {a b : Int} (hab : a < b) : liaCertLt a b = true := by
  unfold liaCertLt
  rcases proveLiaFarkasCert_parametric 16 0 b a (by omega) with ⟨cert, hcert⟩
  rw [hcert]; rfl

theorem liaCertLe_of_le {a b : Int} (hab : a ≤ b) : liaCertLe a b = true :=
  liaCertLt_of_lt (by omega)

theorem proveCoreAlgEq_sound (maxSteps : Nat) (l r : CoreAlgTerm) (cert : EGraphCert)
    (h : proveCoreAlgEq maxSteps l r = some cert) :
    checkEGraphCert l r cert = true := by
  unfold proveCoreAlgEq at h
  dsimp only at h
  by_cases heq : ((saturateCoreWithCert maxSteps l).1 == (saturateCoreWithCert maxSteps r).1) = true
  · simp only [heq, ↓reduceIte] at h
    let c := if (saturateCoreWithCert maxSteps r).1 == r then (saturateCoreWithCert maxSteps l).2
             else EGraphCert.trans (saturateCoreWithCert maxSteps l).2 (EGraphCert.symm (saturateCoreWithCert maxSteps r).2)
    change (if checkEGraphCert l r c then some c else none) = some cert at h
    by_cases hc : checkEGraphCert l r c = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    cases h

theorem proveCoreAlgEq_parametric (v k : Nat) :
    ∃ cert, proveCoreAlgEq 32
      (.xor (.rotl (.rotr (.var v) k) k) (.const 0#32)) (.var v) = some cert := by
  unfold proveCoreAlgEq
  by_cases hk : (k % 32 == 0) = true
  · refine ⟨(saturateCoreWithCert 32 (.xor (.rotl (.rotr (.var v) k) k) (.const 0#32))).2, ?_⟩
    simp [saturateCoreWithCert, simplifyCoreWithCert, simplifyXorWithCert, hk,
      checkEGraphCert, verifyEGraphCert]
  · have hkF : (k % 32 == 0) = false := by cases h : (k % 32 == 0) <;> simp_all
    refine ⟨(saturateCoreWithCert 32 (.xor (.rotl (.rotr (.var v) k) k) (.const 0#32))).2, ?_⟩
    simp [saturateCoreWithCert, simplifyCoreWithCert, simplifyXorWithCert, hkF,
      checkEGraphCert, verifyEGraphCert]

theorem provePropRupCert_sound (maxConflicts : Nat) (cnf : PropCnf) (cert : PropCert)
    (h : provePropRupCert maxConflicts cnf = some cert) :
    checkPropCert cnf cert = true := by
  unfold provePropRupCert at h
  by_cases hwf : (!propCnfWellFormed cnf) = true
  · simp only [hwf, ↓reduceIte] at h; cases h
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hemp : cnf.contains [] = true
    · simp only [hemp, ↓reduceIte] at h
      by_cases hc : checkPropCert cnf { steps := [] } = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h

theorem provePropRupCert_parametric (v : Nat) (hv : v > 0) :
    ∃ cert, provePropRupCert 256 [[Int.ofNat v], [-Int.ofNat v]] = some cert := by
  have hvNe : v ≠ 0 := by omega
  have hvPos : 0 < v := by omega
  have hnotLt : ¬((v : Int) < 0) := by omega
  have hwf : propCnfWellFormed [[(v : Int)], [-(v : Int)]] = true := by
    simp [propCnfWellFormed, hvNe]
  have hnotemp : ([[(v : Int)], [-(v : Int)]] : PropCnf).contains [] = false := rfl
  have hzip : ([[(v : Int)], [-(v : Int)]] : PropCnf).zipIdx =
      [([(v : Int)], 0), ([-(v : Int)], 1)] := rfl
  have hup : unitPropRup [(0, [(v : Int)]), (1, [-(v : Int)])] [] [] 4 = .inl (1, [0, 1]) := by
    simp [unitPropRup, scanClausesRup, clauseUnassigned, evalLitOpt, lookupAssign, hvPos, hnotLt]
  have hchk : checkPropCert [[(v : Int)], [-(v : Int)]] { steps := [{ clause := [], hintIdxs := [0, 1] }] } = true := by
    simp [checkPropCert, propCnfWellFormed, hvNe, checkPropSteps, checkPropStep, checkRupHints, lookupClause]
  refine ⟨{ steps := [{ clause := [], hintIdxs := [0, 1] }] }, ?_⟩
  change provePropRupCert 256 [[(v : Int)], [-(v : Int)]] = _
  unfold provePropRupCert
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotemp, hzip, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil]
  change (match (match unitPropRup [(0, [(v : Int)]), (1, [-(v : Int)])] [] [] 4 with
      | .inl (_, hints) => if (256 == 0) then none else some { steps := [{ clause := [], hintIdxs := hints }] }
      | .inr _ => _) with
    | none => none
    | some cert => if checkPropCert [[(v : Int)], [-(v : Int)]] cert then some cert else none) = _
  rw [hup]
  simp [hchk]

-- ============================================================================
-- Section 2: Abstract Domain Semantics & Lockstep Environment Lemmas
-- ============================================================================

/-- Concrete value `v` satisfies typed abstract value `av`. -/
def valSatisfiesAbs : CoreVal → AbsVal → Prop
  | .vInt n,  .aInt lo hi      => lo ≤ n ∧ n ≤ hi ∧ inI64Range n = true
  | .vF32 _,  .aF32            => True
  | .vBool _, .aBool none      => True
  | .vBool b, .aBool (some b0) => b = b0
  | .vInt _,  .aF32 | .vInt _, .aBool _
  | .vF32 _,  .aInt _ _ | .vF32 _, .aBool _
  | .vBool _, .aInt _ _ | .vBool _, .aF32 => False

/-- Lockstep environment satisfaction: identical variable names in identical order. -/
def envSatisfiesAbs : CoreEnv → AbsEnv → Prop
  | [], [] => True
  | (k, v) :: erest, (ak, av) :: arest =>
    k = ak ∧ valSatisfiesAbs v av ∧ envSatisfiesAbs erest arest
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem valSatisfiesAbs_ty_wf {v : CoreVal} {av : AbsVal} (h : valSatisfiesAbs v av) :
    typeOfVal v = tyOfAbsVal av ∧ valWellFormed v = true := by
  cases v with
  | vInt n =>
    cases av with
    | aInt lo hi => exact ⟨rfl, h.2.2⟩
    | aF32 => cases h
    | aBool _ => cases h
  | vF32 b =>
    cases av with
    | aInt _ _ => cases h
    | aF32 => exact ⟨rfl, rfl⟩
    | aBool _ => cases h
  | vBool b =>
    cases av with
    | aInt _ _ => cases h
    | aF32 => cases h
    | aBool _ => exact ⟨rfl, rfl⟩

theorem valSatisfiesAbs_of_ty {v : CoreVal} {ty : CoreTy}
    (hty : typeOfVal v = ty) (hwf : valWellFormed v = true) :
    valSatisfiesAbs v (absValOfTy ty) := by
  cases v with
  | vInt n =>
    subst hty
    simp only [valWellFormed, inI64Range, decide_eq_true_eq] at hwf
    exact ⟨hwf.1, hwf.2, by unfold inI64Range; rw [decide_eq_true_eq]; exact hwf⟩
  | vF32 b => subst hty; trivial
  | vBool b => subst hty; trivial

theorem valSatisfiesAbs_le {v : CoreVal} {av1 av2 : AbsVal}
    (h1 : valSatisfiesAbs v av1) (hle : absValLe av1 av2 = true) :
    valSatisfiesAbs v av2 := by
  cases v with
  | vInt n =>
    cases av1 with
    | aInt l1 h1' =>
      rcases h1 with ⟨hlo, hhi, hwf⟩
      cases av2 with
      | aInt l2 h2' =>
        simp only [absValLe, decide_eq_true_eq] at hle
        exact ⟨by omega, by omega, hwf⟩
      | aF32 => cases hle
      | aBool _ => cases hle
    | aF32 => cases h1
    | aBool _ => cases h1
  | vF32 b =>
    cases av1 with
    | aF32 =>
      cases av2 with
      | aF32 => trivial
      | aInt _ _ => cases hle
      | aBool _ => cases hle
    | aInt _ _ => cases h1
    | aBool _ => cases h1
  | vBool b =>
    cases av1 with
    | aBool b1 =>
      cases av2 with
      | aBool b2 =>
        cases b2 with
        | none => trivial
        | some b2' =>
          cases b1 with
          | none => cases hle
          | some b1' =>
            simp only [absValLe, beq_iff_eq] at hle
            simp only [valSatisfiesAbs] at h1 ⊢
            rw [h1, hle]
      | aInt _ _ => cases hle
      | aF32 => cases hle
    | aInt _ _ => cases h1
    | aF32 => cases h1

theorem envSatisfiesAbs_length {env : CoreEnv} {aenv : AbsEnv} (h : envSatisfiesAbs env aenv) :
    env.length = aenv.length := by
  induction env generalizing aenv with
  | nil => cases aenv with | nil => rfl | cons _ _ => cases h
  | cons p erest ih =>
    cases aenv with
    | nil => cases h
    | cons ap arest => simp [ih h.2.2]

theorem envSatisfiesAbs_lookup {env : CoreEnv} {aenv : AbsEnv} {nm : String} {av : AbsVal}
    (h : envSatisfiesAbs env aenv) (hlk : absEnvLookup aenv nm = some av) :
    ∃ v, envLookup env nm = some v ∧ valSatisfiesAbs v av := by
  induction env generalizing aenv with
  | nil => cases aenv with | nil => cases hlk | cons _ _ => cases h
  | cons p erest ih =>
    rcases p with ⟨k, v⟩
    cases aenv with
    | nil => cases h
    | cons ap arest =>
      rcases ap with ⟨ak, av'⟩
      rcases h with ⟨rfl, hv, hrest⟩
      simp only [absEnvLookup] at hlk
      simp only [envLookup]
      by_cases hkn : (k == nm) = true
      · simp only [hkn, ↓reduceIte, Option.some.injEq] at hlk ⊢
        subst hlk; exact ⟨v, rfl, hv⟩
      · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hlk ⊢
        exact ih hrest hlk

theorem envSatisfiesAbs_lookup_val {env : CoreEnv} {aenv : AbsEnv} {nm : String} {v : CoreVal} {av : AbsVal}
    (h : envSatisfiesAbs env aenv) (hlkE : envLookup env nm = some v) (hlkA : absEnvLookup aenv nm = some av) :
    valSatisfiesAbs v av := by
  rcases envSatisfiesAbs_lookup h hlkA with ⟨v', hv', hsat⟩
  rw [hlkE] at hv'; cases hv'; exact hsat

theorem envSatisfiesAbs_update {env : CoreEnv} {aenv aenv' : AbsEnv} {nm : String} {v : CoreVal} {av : AbsVal}
    (h : envSatisfiesAbs env aenv) (hv : valSatisfiesAbs v av)
    (hupd : absEnvUpdate aenv nm av = some aenv') :
    ∃ env', envUpdate env nm v = some env' ∧ envSatisfiesAbs env' aenv' := by
  induction env generalizing aenv aenv' with
  | nil => cases aenv with | nil => cases hupd | cons _ _ => cases h
  | cons p erest ih =>
    rcases p with ⟨k, oldV⟩
    cases aenv with
    | nil => cases h
    | cons ap arest =>
      rcases ap with ⟨ak, oldAv⟩
      rcases h with ⟨rfl, hold, hrest⟩
      simp only [absEnvUpdate] at hupd
      simp only [envUpdate]
      by_cases hkn : (k == nm) = true
      · simp only [hkn, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact ⟨(k, v) :: erest, rfl, rfl, hv, hrest⟩
      · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hupd ⊢
        cases hu : absEnvUpdate arest nm av with
        | none => rw [hu] at hupd; cases hupd
        | some arest' =>
          rw [hu] at hupd; simp only [Option.some.injEq] at hupd; subst hupd
          rcases ih hrest hu with ⟨erest', herest, hsat'⟩
          rw [herest]
          exact ⟨(k, oldV) :: erest', rfl, rfl, hold, hsat'⟩

theorem envSatisfiesAbs_update_same_val {env : CoreEnv} {aenv aenv' : AbsEnv} {nm : String} {v : CoreVal} {av : AbsVal}
    (h : envSatisfiesAbs env aenv) (hlk : envLookup env nm = some v)
    (hv : valSatisfiesAbs v av) (hupd : absEnvUpdate aenv nm av = some aenv') :
    envSatisfiesAbs env aenv' := by
  induction env generalizing aenv aenv' with
  | nil => cases aenv with | nil => cases hupd | cons _ _ => cases h
  | cons p erest ih =>
    rcases p with ⟨k, oldV⟩
    cases aenv with
    | nil => cases h
    | cons ap arest =>
      rcases ap with ⟨ak, oldAv⟩
      rcases h with ⟨rfl, hold, hrest⟩
      simp only [absEnvUpdate] at hupd
      simp only [envLookup] at hlk
      by_cases hkn : (k == nm) = true
      · simp only [hkn, ↓reduceIte, Option.some.injEq] at hupd hlk
        subst hupd; subst hlk
        exact ⟨rfl, hv, hrest⟩
      · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hupd hlk
        cases hu : absEnvUpdate arest nm av with
        | none => rw [hu] at hupd; cases hupd
        | some arest' =>
          rw [hu] at hupd; simp only [Option.some.injEq] at hupd; subst hupd
          exact ⟨rfl, hold, ih hrest hlk hu⟩

theorem envSatisfiesAbs_drop {env : CoreEnv} {aenv : AbsEnv} (n : Nat)
    (h : envSatisfiesAbs env aenv) : envSatisfiesAbs (env.drop n) (aenv.drop n) := by
  induction n generalizing env aenv with
  | zero => exact h
  | succ k ih =>
    cases env with
    | nil => cases aenv with | nil => trivial | cons _ _ => cases h
    | cons p erest =>
      cases aenv with
      | nil => cases h
      | cons ap arest => exact ih h.2.2

theorem envSatisfiesAbs_restore {env : CoreEnv} {aenv : AbsEnv} (outerLen : Nat)
    (h : envSatisfiesAbs env aenv) :
    envSatisfiesAbs (restoreScope outerLen env) (absEnvRestore outerLen aenv) := by
  unfold restoreScope absEnvRestore
  rw [envSatisfiesAbs_length h]
  exact envSatisfiesAbs_drop _ h

theorem envSatisfiesAbs_le {env : CoreEnv} {aenv1 aenv2 : AbsEnv}
    (h : envSatisfiesAbs env aenv1) (hle : absEnvLe aenv1 aenv2 = true) :
    envSatisfiesAbs env aenv2 := by
  induction env generalizing aenv1 aenv2 with
  | nil =>
    cases aenv1 with
    | nil => cases aenv2 with | nil => trivial | cons _ _ => cases hle
    | cons _ _ => cases h
  | cons p erest ih =>
    rcases p with ⟨k, v⟩
    cases aenv1 with
    | nil => cases h
    | cons ap1 ar1 =>
      rcases ap1 with ⟨k1, v1⟩
      cases aenv2 with
      | nil => cases hle
      | cons ap2 ar2 =>
        rcases ap2 with ⟨k2, v2⟩
        rcases h with ⟨rfl, hv1, hrest⟩
        simp only [absEnvLe, Bool.and_eq_true, beq_iff_eq] at hle
        rcases hle with ⟨⟨rfl, hvle⟩, hrle⟩
        exact ⟨rfl, valSatisfiesAbs_le hv1 hvle, ih hrest hrle⟩

theorem valSatisfiesAbs_join_left {v : CoreVal} {av1 av2 av : AbsVal}
    (h1 : valSatisfiesAbs v av1) (hj : absValJoin av1 av2 = some av) :
    valSatisfiesAbs v av := by
  cases v with
  | vInt n =>
    cases av1 with
    | aInt l1 h1' =>
      rcases h1 with ⟨hlo, hhi, hwf⟩
      cases av2 with
      | aInt l2 h2' =>
        simp only [absValJoin, Option.some.injEq] at hj; subst hj
        exact ⟨by omega, by omega, hwf⟩
      | aF32 => cases hj
      | aBool _ => cases hj
    | aF32 => cases h1
    | aBool _ => cases h1
  | vF32 b =>
    cases av1 with
    | aF32 =>
      cases av2 with
      | aF32 => simp only [absValJoin, Option.some.injEq] at hj; subst hj; trivial
      | aInt _ _ => cases hj
      | aBool _ => cases hj
    | aInt _ _ => cases h1
    | aBool _ => cases h1
  | vBool b =>
    cases av1 with
    | aBool b1 =>
      cases av2 with
      | aBool b2 =>
        simp only [absValJoin] at hj
        by_cases heq : (b1 == b2) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hj; subst hj; exact h1
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj; subst hj; trivial
      | aInt _ _ => cases hj
      | aF32 => cases hj
    | aInt _ _ => cases h1
    | aF32 => cases h1

theorem valSatisfiesAbs_join_right {v : CoreVal} {av1 av2 av : AbsVal}
    (h2 : valSatisfiesAbs v av2) (hj : absValJoin av1 av2 = some av) :
    valSatisfiesAbs v av := by
  cases v with
  | vInt n =>
    cases av2 with
    | aInt l2 h2' =>
      rcases h2 with ⟨hlo, hhi, hwf⟩
      cases av1 with
      | aInt l1 h1' =>
        simp only [absValJoin, Option.some.injEq] at hj; subst hj
        exact ⟨by omega, by omega, hwf⟩
      | aF32 => cases hj
      | aBool _ => cases hj
    | aF32 => cases h2
    | aBool _ => cases h2
  | vF32 b =>
    cases av2 with
    | aF32 =>
      cases av1 with
      | aF32 => simp only [absValJoin, Option.some.injEq] at hj; subst hj; trivial
      | aInt _ _ => cases hj
      | aBool _ => cases hj
    | aInt _ _ => cases h2
    | aBool _ => cases h2
  | vBool b =>
    cases av2 with
    | aBool b2 =>
      cases av1 with
      | aBool b1 =>
        simp only [absValJoin] at hj
        by_cases heq : (b1 == b2) = true
        · have heq' : b1 = b2 := beq_iff_eq.mp heq
          simp only [heq, ↓reduceIte, Option.some.injEq] at hj; subst hj; rw [heq']; exact h2
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj; subst hj; trivial
      | aInt _ _ => cases hj
      | aF32 => cases hj
    | aInt _ _ => cases h2
    | aF32 => cases h2

theorem envSatisfiesAbs_join_left {env : CoreEnv} {aenv1 aenv2 aenv : AbsEnv}
    (h1 : envSatisfiesAbs env aenv1) (hj : absEnvJoin aenv1 aenv2 = some aenv) :
    envSatisfiesAbs env aenv := by
  induction env generalizing aenv1 aenv2 aenv with
  | nil =>
    cases aenv1 with
    | nil => cases aenv2 with | nil => simp [absEnvJoin] at hj; subst hj; trivial | cons _ _ => cases hj
    | cons _ _ => cases h1
  | cons p erest ih =>
    rcases p with ⟨k, v⟩
    cases aenv1 with
    | nil => cases h1
    | cons ap1 ar1 =>
      rcases ap1 with ⟨k1, v1⟩
      cases aenv2 with
      | nil => cases hj
      | cons ap2 ar2 =>
        rcases ap2 with ⟨k2, v2⟩
        rcases h1 with ⟨rfl, hv1, hrest⟩
        simp only [absEnvJoin] at hj
        by_cases hk : (k == k2) = true
        · simp only [hk, ↓reduceIte] at hj
          cases hjv : absValJoin v1 v2 with
          | none =>
            cases hjr : absEnvJoin ar1 ar2 <;> simp [hjv, hjr] at hj
          | some vj =>
            cases hjr : absEnvJoin ar1 ar2 with
            | none => simp [hjv, hjr] at hj
            | some arj =>
              simp only [hjv, hjr, Option.some.injEq] at hj; subst hj
              exact ⟨rfl, valSatisfiesAbs_join_left hv1 hjv, ih hrest hjr⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj; cases hj

theorem envSatisfiesAbs_join_right {env : CoreEnv} {aenv1 aenv2 aenv : AbsEnv}
    (h2 : envSatisfiesAbs env aenv2) (hj : absEnvJoin aenv1 aenv2 = some aenv) :
    envSatisfiesAbs env aenv := by
  induction env generalizing aenv1 aenv2 aenv with
  | nil =>
    cases aenv1 with
    | nil => cases aenv2 with | nil => simp [absEnvJoin] at hj; subst hj; trivial | cons _ _ => cases hj
    | cons _ _ => cases aenv2 with | nil => cases hj | cons _ _ => cases h2
  | cons p erest ih =>
    rcases p with ⟨k, v⟩
    cases aenv2 with
    | nil => cases h2
    | cons ap2 ar2 =>
      rcases ap2 with ⟨k2, v2⟩
      cases aenv1 with
      | nil => cases hj
      | cons ap1 ar1 =>
        rcases ap1 with ⟨k1, v1⟩
        rcases h2 with ⟨rfl, hv2, hrest⟩
        simp only [absEnvJoin] at hj
        by_cases hk : (k1 == k) = true
        · have hk' : k1 = k := beq_iff_eq.mp hk
          subst hk'
          simp only [hk, ↓reduceIte] at hj
          cases hjv : absValJoin v1 v2 with
          | none =>
            cases hjr : absEnvJoin ar1 ar2 <;> simp [hjv, hjr] at hj
          | some vj =>
            cases hjr : absEnvJoin ar1 ar2 with
            | none => simp [hjv, hjr] at hj
            | some arj =>
              simp only [hjv, hjr, Option.some.injEq] at hj; subst hj
              exact ⟨rfl, valSatisfiesAbs_join_right hv2 hjv, ih hrest hjr⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj; cases hj

theorem bindCoreParams_satisfies_initial {params : List CoreParam} {args : List CoreVal} {env : CoreEnv}
    (h : bindCoreParams params args = some env) :
    envSatisfiesAbs env (params.map (fun p => (p.name, absValOfTy p.ty))) := by
  induction params generalizing args env with
  | nil =>
    cases args with
    | nil => simp [bindCoreParams] at h; subst h; trivial
    | cons _ _ => cases h
  | cons p ps ih =>
    cases args with
    | nil => cases h
    | cons v vs =>
      simp only [bindCoreParams] at h
      by_cases hok : (typeOfVal v == p.ty && valWellFormed v) = true
      · simp only [hok, ↓reduceIte] at h
        cases hb : bindCoreParams ps vs with
        | none => rw [hb] at h; cases h
        | some restEnv =>
          rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨rfl, valSatisfiesAbs_of_ty hok.1 hok.2, ih hb⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem lookupCoreFn_of_mem {prog : WrelaCore} {fn : CoreFnDecl}
    (hnodup : noDupStrings (prog.fns.map (·.name)) = true)
    (hmem : fn ∈ prog.fns) :
    lookupCoreFn prog fn.name = some fn := by
  unfold lookupCoreFn
  suffices ∀ (fs : List CoreFnDecl), noDupStrings (fs.map (·.name)) = true → fn ∈ fs →
      lookupCoreFn.go fn.name fs = some fn from this prog.fns hnodup hmem
  intro fs
  induction fs with
  | nil => intro _ hm; cases hm
  | cons f rest ih =>
    intro hnd hm
    simp only [List.map_cons, noDupStrings, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.mem_cons] at hm
    unfold lookupCoreFn.go
    rcases hm with rfl | hrest
    · simp
    · have hne : (f.name == fn.name) = false := by
        cases hc : (f.name == fn.name) with
        | false => rfl
        | true =>
          exfalso
          have heq : f.name = fn.name := beq_iff_eq.mp hc
          have hmemName : f.name ∈ rest.map (·.name) := by
            rw [heq]; exact List.mem_map_of_mem hrest
          have hcont := List.contains_iff_mem.mpr hmemName
          rw [hnd.1] at hcont; cases hcont
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

-- ============================================================================
-- Section 3: Condition Refinement, Relational Offset, & Loop-Delta Soundness
-- ============================================================================

private theorem tightenIntVar_sound {env : CoreEnv} {aenv : AbsEnv} {nm : String} {n newLo newHi : Int}
    (hEnv : envSatisfiesAbs env aenv)
    (hlk : envLookup env nm = some (.vInt n))
    (hlo : newLo ≤ n) (hhi : n ≤ newHi) :
    match tightenIntVar aenv nm newLo newHi with
    | .reachable aenv' => envSatisfiesAbs env aenv'
    | .unreachable => False := by
  unfold tightenIntVar
  cases ha : absEnvLookup aenv nm with
  | none => exact hEnv
  | some av =>
    cases av with
    | aF32 => exact hEnv
    | aBool _ => exact hEnv
    | aInt lo hi =>
      have hsat := envSatisfiesAbs_lookup_val hEnv hlk ha
      rcases hsat with ⟨h1, h2, hwf⟩
      by_cases hlt : liaCertLt (min hi newHi) (max lo newLo) = true
      · simp only [hlt, ↓reduceIte]
        have hbad := liaCertLt_sound hlt
        omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (inI64Range (max lo newLo) && inI64Range (min hi newHi) && decide (max lo newLo ≤ min hi newHi)) = true
        · simp only [hok, ↓reduceIte]
          cases hu : absEnvUpdate aenv nm (.aInt (max lo newLo) (min hi newHi)) with
          | none => exact hEnv
          | some aenv' =>
            exact envSatisfiesAbs_update_same_val (av := .aInt (max lo newLo) (min hi newHi))
              hEnv hlk ⟨by omega, by omega, hwf⟩ hu
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact hEnv

private theorem tightenNeIntVar_sound {env : CoreEnv} {aenv : AbsEnv} {nm : String} {n c : Int}
    (hEnv : envSatisfiesAbs env aenv)
    (hlk : envLookup env nm = some (.vInt n)) (hne : n ≠ c) :
    match tightenNeIntVar aenv nm c with
    | .reachable aenv' => envSatisfiesAbs env aenv'
    | .unreachable => False := by
  unfold tightenNeIntVar
  cases ha : absEnvLookup aenv nm with
  | none => exact hEnv
  | some av =>
    cases av with
    | aF32 => exact hEnv
    | aBool _ => exact hEnv
    | aInt lo hi =>
      have hsat := envSatisfiesAbs_lookup_val hEnv hlk ha
      rcases hsat with ⟨h1, h2, _⟩
      by_cases hboth : (lo == c && hi == c) = true
      · simp only [hboth, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hboth
        omega
      · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
        by_cases hlo : (lo == c) = true
        · simp only [hlo, ↓reduceIte]
          have hlo' : lo = c := beq_iff_eq.mp hlo
          exact tightenIntVar_sound hEnv hlk (by omega) h2
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
          by_cases hhi : (hi == c) = true
          · simp only [hhi, ↓reduceIte]
            have hhi' : hi = c := beq_iff_eq.mp hhi
            exact tightenIntVar_sound hEnv hlk h1 (by omega)
          · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
            exact hEnv

private theorem evalBinOp_rel_iff {op : CoreBinOp} {a b : Int} {want : Bool}
    (h : evalBinOp op (.vInt a) (.vInt b) = some (.vBool want)) :
    match (if want then op else flipRelOp op) with
    | .eq => a = b
    | .ne => a ≠ b
    | .lt => a < b
    | .le => a ≤ b
    | .gt => a > b
    | .ge => a ≥ b
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
    | .and | .or | .implies => True := by
  cases op <;> cases want <;> simp [evalBinOp, flipRelOp] at h ⊢ <;> omega

private theorem refineVarCmpConst_sound {env : CoreEnv} {aenv : AbsEnv} {nm : String}
    {op : CoreBinOp} {n c : Int}
    (hEnv : envSatisfiesAbs env aenv)
    (hlk : envLookup env nm = some (.vInt n))
    (hrel : match op with
      | .eq => n = c | .ne => n ≠ c | .lt => n < c | .le => n ≤ c | .gt => n > c | .ge => n ≥ c
      | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
      | .and | .or | .implies => True) :
    match refineVarCmpConst aenv nm op c with
    | .reachable aenv' => envSatisfiesAbs env aenv'
    | .unreachable => False := by
  unfold refineVarCmpConst
  by_cases hnot : (!inI64Range c) = true
  · simp only [hnot, ↓reduceIte]; exact hEnv
  · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hsat : inI64Range n = true := by
      cases ha : absEnvLookup aenv nm with
      | none =>
        -- If nm is not in aenv, envLookup couldn't succeed, wait: check via envSatisfiesAbs_lookup?
        -- Actually inI64Range n follows from envSatisfiesAbs_lookup on aenv!
        exfalso
        clear hnot hrel
        induction env generalizing aenv with
        | nil => cases hlk
        | cons p erest ih =>
          rcases p with ⟨k, v⟩
          cases aenv with
          | nil => cases hEnv
          | cons ap arest =>
            rcases ap with ⟨ak, av⟩
            rcases hEnv with ⟨rfl, _, hrest⟩
            simp only [envLookup] at hlk
            simp only [absEnvLookup] at ha
            by_cases hkn : (k == nm) = true
            · simp [hkn] at ha
            · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hlk ha
              exact ih hrest hlk ha
      | some av =>
        have hv := envSatisfiesAbs_lookup_val hEnv hlk ha
        cases av with
        | aInt _ _ => exact hv.2.2
        | aF32 => cases hv
        | aBool _ => cases hv
    simp only [inI64Range, decide_eq_true_eq] at hsat
    cases op with
    | eq => exact tightenIntVar_sound hEnv hlk (by omega) (by omega)
    | ne => exact tightenNeIntVar_sound hEnv hlk hrel
    | lt => exact tightenIntVar_sound hEnv hlk hsat.1 (by omega)
    | le => exact tightenIntVar_sound hEnv hlk hsat.1 hrel
    | gt => exact tightenIntVar_sound hEnv hlk (by omega) hsat.2
    | ge => exact tightenIntVar_sound hEnv hlk hrel hsat.2
    | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | and | or | implies => exact hEnv

private theorem refineVarCmpVar_sound {env : CoreEnv} {aenv : AbsEnv} {nm1 nm2 : String}
    {op : CoreBinOp} {n1 n2 : Int}
    (hEnv : envSatisfiesAbs env aenv)
    (hlk1 : envLookup env nm1 = some (.vInt n1))
    (hlk2 : envLookup env nm2 = some (.vInt n2))
    (hrel : match op with
      | .eq => n1 = n2 | .ne => n1 ≠ n2 | .lt => n1 < n2 | .le => n1 ≤ n2 | .gt => n1 > n2 | .ge => n1 ≥ n2
      | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
      | .and | .or | .implies => True) :
    match refineVarCmpVar aenv nm1 nm2 op with
    | .reachable aenv' => envSatisfiesAbs env aenv'
    | .unreachable => False := by
  unfold refineVarCmpVar
  cases ha1 : absEnvLookup aenv nm1 with
  | none => exact hEnv
  | some av1 =>
    cases ha2 : absEnvLookup aenv nm2 with
    | none =>
      cases av1 <;> exact hEnv
    | some av2 =>
      cases av1 with
      | aF32 => exact hEnv
      | aBool _ => exact hEnv
      | aInt l1 h1 =>
        cases av2 with
        | aF32 => exact hEnv
        | aBool _ => exact hEnv
        | aInt l2 h2 =>
          have hs1 := envSatisfiesAbs_lookup_val hEnv hlk1 ha1
          have hs2 := envSatisfiesAbs_lookup_val hEnv hlk2 ha2
          rcases hs1 with ⟨h1l, h1u, _⟩
          rcases hs2 with ⟨h2l, h2u, _⟩
          cases op with
          | eq =>
            have ht1 := tightenIntVar_sound (newLo := l2) (newHi := h2) hEnv hlk1 (by omega) (by omega)
            dsimp only
            cases h1' : tightenIntVar aenv nm1 l2 h2 with
            | unreachable => rw [h1'] at ht1; exact ht1
            | reachable a1 => rw [h1'] at ht1; exact tightenIntVar_sound (newLo := l1) (newHi := h1) ht1 hlk2 (by omega) (by omega)
          | lt =>
            have ht1 := tightenIntVar_sound (newLo := l1) (newHi := h2 - 1) hEnv hlk1 h1l (by omega)
            dsimp only
            cases h1' : tightenIntVar aenv nm1 l1 (h2 - 1) with
            | unreachable => rw [h1'] at ht1; exact ht1
            | reachable a1 => rw [h1'] at ht1; exact tightenIntVar_sound (newLo := l1 + 1) (newHi := h2) ht1 hlk2 (by omega) h2u
          | le =>
            have ht1 := tightenIntVar_sound (newLo := l1) (newHi := h2) hEnv hlk1 h1l (by omega)
            dsimp only
            cases h1' : tightenIntVar aenv nm1 l1 h2 with
            | unreachable => rw [h1'] at ht1; exact ht1
            | reachable a1 => rw [h1'] at ht1; exact tightenIntVar_sound (newLo := l1) (newHi := h2) ht1 hlk2 (by omega) h2u
          | gt =>
            have ht1 := tightenIntVar_sound (newLo := l2 + 1) (newHi := h1) hEnv hlk1 (by omega) h1u
            dsimp only
            cases h1' : tightenIntVar aenv nm1 (l2 + 1) h1 with
            | unreachable => rw [h1'] at ht1; exact ht1
            | reachable a1 => rw [h1'] at ht1; exact tightenIntVar_sound (newLo := l2) (newHi := h1 - 1) ht1 hlk2 h2l (by omega)
          | ge =>
            have ht1 := tightenIntVar_sound (newLo := l2) (newHi := h1) hEnv hlk1 (by omega) h1u
            dsimp only
            cases h1' : tightenIntVar aenv nm1 l2 h1 with
            | unreachable => rw [h1'] at ht1; exact ht1
            | reachable a1 => rw [h1'] at ht1; exact tightenIntVar_sound (newLo := l2) (newHi := h1) ht1 hlk2 h2l (by omega)
          | ne | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | and | or | implies =>
            exact hEnv

/-- Soundness of `refineEnvBool`: whenever `evalCoreExpr prog fuel env e = .ok (.vBool want)`
    and `envSatisfiesAbs env aenv`, either `refineEnvBool` returns `.reachable aenv'` satisfied
    by `env`, or `.unreachable` yields `False`! -/
theorem refineEnvBool_sound (prog : WrelaCore) :
    ∀ (e : CoreExpr) (fuel : Nat) (env : CoreEnv) (aenv : AbsEnv) (want : Bool),
      envSatisfiesAbs env aenv →
      evalCoreExpr prog fuel env e = .ok (.vBool want) →
      match refineEnvBool aenv e want with
      | .reachable aenv' => envSatisfiesAbs env aenv'
      | .unreachable => False
  | .litBool b, fuel, env, aenv, want, hEnv, heval => by
    cases fuel with
    | zero => cases heval
    | succ f =>
      simp only [evalCoreExpr, EvalRes.ok.injEq, CoreVal.vBool.injEq] at heval
      subst heval
      simp [refineEnvBool, hEnv]
  | .litInt _, _, _, _, _, hEnv, _ => hEnv
  | .var nm, fuel, env, aenv, want, hEnv, heval => by
    cases fuel with
    | zero => cases heval
    | succ f =>
      simp only [evalCoreExpr] at heval
      cases hlk : envLookup env nm with
      | none => rw [hlk] at heval; cases heval
      | some v =>
        rw [hlk] at heval; simp only [EvalRes.ok.injEq] at heval; subst heval
        unfold refineEnvBool
        cases ha : absEnvLookup aenv nm with
        | none => exact hEnv
        | some av =>
          have hsat := envSatisfiesAbs_lookup_val hEnv hlk ha
          cases av with
          | aInt _ _ => cases hsat
          | aF32 => cases hsat
          | aBool b? =>
            cases b? with
            | some b =>
              simp only [valSatisfiesAbs] at hsat; subst hsat
              simp [hEnv]
            | none =>
              cases hu : absEnvUpdate aenv nm (.aBool (some want)) with
              | none => exact hEnv
              | some aenv' =>
                exact envSatisfiesAbs_update_same_val (av := .aBool (some want)) hEnv hlk rfl hu
  | .unOp op arg, fuel, env, aenv, want, hEnv, heval => by
    cases op with
    | neg => exact hEnv
    | not =>
      cases fuel with
      | zero => cases heval
      | succ f =>
        simp only [evalCoreExpr] at heval
        cases ha : evalCoreExpr prog f env arg with
        | trap => rw [ha] at heval; cases heval
        | outOfFuel => rw [ha] at heval; cases heval
        | ok av =>
          rw [ha] at heval
          cases av with
          | vInt _ => simp [evalUnOp] at heval
          | vF32 _ => simp [evalUnOp] at heval
          | vBool b =>
            simp only [evalUnOp, EvalRes.ok.injEq, CoreVal.vBool.injEq] at heval
            have hb : b = !want := by cases b <;> cases want <;> simp_all
            subst hb
            exact refineEnvBool_sound prog arg f env aenv (!want) hEnv ha
  | .binOp op l r, fuel, env, aenv, want, hEnv, heval => by
    cases fuel with
    | zero => cases heval
    | succ f =>
      unfold refineEnvBool
      cases op with
      | and =>
        cases want with
        | false => exact hEnv
        | true =>
          simp only [evalCoreExpr] at heval
          cases hl : evalCoreExpr prog f env l with
          | trap => rw [hl] at heval; cases heval
          | outOfFuel => rw [hl] at heval; cases heval
          | ok lv =>
            rw [hl] at heval
            cases lv with
            | vInt _ => cases heval
            | vF32 _ => cases heval
            | vBool b =>
              cases b with
              | false => cases heval
              | true =>
                cases hr : evalCoreExpr prog f env r with
                | trap => rw [hr] at heval; cases heval
                | outOfFuel => rw [hr] at heval; cases heval
                | ok rv =>
                  rw [hr] at heval
                  cases rv with
                  | vInt _ => cases heval
                  | vF32 _ => cases heval
                  | vBool rb =>
                    simp only [EvalRes.ok.injEq, CoreVal.vBool.injEq] at heval; subst heval
                    have h1 := refineEnvBool_sound prog l f env aenv true hEnv hl
                    cases hr1 : refineEnvBool aenv l true with
                    | unreachable => rw [hr1] at h1; exact h1
                    | reachable a1 =>
                      rw [hr1] at h1
                      exact refineEnvBool_sound prog r f env a1 true h1 hr
      | or =>
        cases want with
        | true => exact hEnv
        | false =>
          simp only [evalCoreExpr] at heval
          cases hl : evalCoreExpr prog f env l with
          | trap => rw [hl] at heval; cases heval
          | outOfFuel => rw [hl] at heval; cases heval
          | ok lv =>
            rw [hl] at heval
            cases lv with
            | vInt _ => cases heval
            | vF32 _ => cases heval
            | vBool b =>
              cases b with
              | true => cases heval
              | false =>
                cases hr : evalCoreExpr prog f env r with
                | trap => rw [hr] at heval; cases heval
                | outOfFuel => rw [hr] at heval; cases heval
                | ok rv =>
                  rw [hr] at heval
                  cases rv with
                  | vInt _ => cases heval
                  | vF32 _ => cases heval
                  | vBool rb =>
                    simp only [EvalRes.ok.injEq, CoreVal.vBool.injEq] at heval; subst heval
                    have h1 := refineEnvBool_sound prog l f env aenv false hEnv hl
                    cases hr1 : refineEnvBool aenv l false with
                    | unreachable => rw [hr1] at h1; exact h1
                    | reachable a1 =>
                      rw [hr1] at h1
                      exact refineEnvBool_sound prog r f env a1 false h1 hr
      | implies =>
        cases want with
        | true => exact hEnv
        | false =>
          simp only [evalCoreExpr] at heval
          cases hl : evalCoreExpr prog f env l with
          | trap => rw [hl] at heval; cases heval
          | outOfFuel => rw [hl] at heval; cases heval
          | ok lv =>
            rw [hl] at heval
            cases lv with
            | vInt _ => cases heval
            | vF32 _ => cases heval
            | vBool b =>
              cases b with
              | false => cases heval
              | true =>
                cases hr : evalCoreExpr prog f env r with
                | trap => rw [hr] at heval; cases heval
                | outOfFuel => rw [hr] at heval; cases heval
                | ok rv =>
                  rw [hr] at heval
                  cases rv with
                  | vInt _ => cases heval
                  | vF32 _ => cases heval
                  | vBool rb =>
                    simp only [EvalRes.ok.injEq, CoreVal.vBool.injEq] at heval; subst heval
                    have h1 := refineEnvBool_sound prog l f env aenv true hEnv hl
                    cases hr1 : refineEnvBool aenv l true with
                    | unreachable => rw [hr1] at h1; exact h1
                    | reachable a1 =>
                      rw [hr1] at h1
                      exact refineEnvBool_sound prog r f env a1 false h1 hr
      | add | sub | mul | div | rem | bitAnd | bitOr | bitXor => exact hEnv
      | eq | ne | lt | le | gt | ge =>
        simp only [evalCoreExpr] at heval
        cases hl : evalCoreExpr prog f env l with
        | trap => rw [hl] at heval; cases heval
        | outOfFuel => rw [hl] at heval; cases heval
        | ok lv =>
          rw [hl] at heval; dsimp only at heval
          cases hr : evalCoreExpr prog f env r with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval; dsimp only at heval
            split at heval
            · rename_i res hbo
              simp only [EvalRes.ok.injEq] at heval; subst heval
              dsimp only
              unfold refineCmpTrue
              cases l with
              | var nm1 =>
                cases r with
                | litInt c =>
                  cases f with
                  | zero => cases hl
                  | succ f' =>
                    simp only [evalCoreExpr] at hl hr
                    cases hlk1 : envLookup env nm1 with
                    | none => rw [hlk1] at hl; cases hl
                    | some v1 =>
                      rw [hlk1] at hl; simp only [EvalRes.ok.injEq] at hl; subst hl
                      cases hchk : checkedI64 c with
                      | none => rw [hchk] at hr; cases hr
                      | some v2 =>
                        rw [hchk] at hr; simp only [EvalRes.ok.injEq] at hr; subst hr
                        unfold checkedI64 at hchk
                        by_cases hcr : inI64Range c = true
                        · simp only [hcr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
                          cases v1 with
                          | vInt n1 =>
                            exact refineVarCmpConst_sound hEnv hlk1 (evalBinOp_rel_iff hbo)
                          | vF32 _ => cases hbo
                          | vBool _ => cases hbo
                        · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
                | var nm2 =>
                  cases f with
                  | zero => cases hl
                  | succ f' =>
                    simp only [evalCoreExpr] at hl hr
                    cases hlk1 : envLookup env nm1 with
                    | none => rw [hlk1] at hl; cases hl
                    | some v1 =>
                      rw [hlk1] at hl; simp only [EvalRes.ok.injEq] at hl; subst hl
                      cases hlk2 : envLookup env nm2 with
                      | none => rw [hlk2] at hr; cases hr
                      | some v2 =>
                        rw [hlk2] at hr; simp only [EvalRes.ok.injEq] at hr; subst hr
                        cases v1 with
                        | vInt n1 =>
                          cases v2 with
                          | vInt n2 =>
                            exact refineVarCmpVar_sound hEnv hlk1 hlk2 (evalBinOp_rel_iff hbo)
                          | vF32 _ => cases hbo
                          | vBool _ => cases hbo
                        | vF32 _ =>
                          dsimp only; unfold refineVarCmpVar
                          cases ha1 : absEnvLookup aenv nm1 with
                          | none => exact hEnv
                          | some av1 =>
                            have hs1 := envSatisfiesAbs_lookup_val hEnv hlk1 ha1
                            cases av1 with
                            | aInt _ _ => cases hs1
                            | aF32 => cases absEnvLookup aenv nm2 <;> exact hEnv
                            | aBool _ => cases hs1
                        | vBool _ =>
                          dsimp only; unfold refineVarCmpVar
                          cases ha1 : absEnvLookup aenv nm1 with
                          | none => exact hEnv
                          | some av1 =>
                            have hs1 := envSatisfiesAbs_lookup_val hEnv hlk1 ha1
                            cases av1 with
                            | aInt _ _ => cases hs1
                            | aF32 => cases hs1
                            | aBool _ => cases absEnvLookup aenv nm2 <;> exact hEnv
                | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => exact hEnv
              | litInt c =>
                cases r with
                | var nm2 =>
                  cases f with
                  | zero => cases hl
                  | succ f' =>
                    simp only [evalCoreExpr] at hl hr
                    cases hchk : checkedI64 c with
                    | none => rw [hchk] at hl; cases hl
                    | some v1 =>
                      rw [hchk] at hl; simp only [EvalRes.ok.injEq] at hl; subst hl
                      unfold checkedI64 at hchk
                      by_cases hcr : inI64Range c = true
                      · simp only [hcr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
                        cases hlk2 : envLookup env nm2 with
                        | none => rw [hlk2] at hr; cases hr
                        | some v2 =>
                          rw [hlk2] at hr; simp only [EvalRes.ok.injEq] at hr; subst hr
                          cases v2 with
                          | vInt n2 =>
                            have hrel := evalBinOp_rel_iff hbo
                            apply refineVarCmpConst_sound hEnv hlk2
                            cases want <;> simp [flipRelOp, swapRelOp] at hrel ⊢ <;> omega
                          | vF32 _ => cases hbo
                          | vBool _ => cases hbo
                      · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
                | litInt _ | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => exact hEnv
              | litBool _ | unOp _ _ | binOp _ _ _ | call _ _ => exact hEnv
            · cases heval
  | .call _ _, _, _, _, _, hEnv, _ => hEnv

/-- Soundness of `exprRelOffset`: if `exprRelOffset base e = some d` and `e` evaluates cleanly
    to `v`, then `v = .vInt (b + d)` where `env[base] = .vInt b`. -/
theorem exprRelOffset_sound (prog : WrelaCore) (base : String) (b : Int) :
    ∀ (e : CoreExpr) (fuel : Nat) (env : CoreEnv) (d : Int) (v : CoreVal),
      envLookup env base = some (.vInt b) →
      exprRelOffset base e = some d →
      evalCoreExpr prog fuel env e = .ok v →
      v = .vInt (b + d)
  | .var nm, fuel, env, d, v, hbase, hrel, heval => by
    cases fuel with
    | zero => cases heval
    | succ f =>
      unfold exprRelOffset at hrel
      by_cases heq : (nm == base) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hrel; subst hrel
        have hnm : nm = base := beq_iff_eq.mp heq; subst hnm
        simp only [evalCoreExpr, hbase, EvalRes.ok.injEq] at heval; subst heval
        simp
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrel; cases hrel
  | .litInt _, _, _, _, _, _, hrel, _ => by cases hrel
  | .litBool _, _, _, _, _, _, hrel, _ => by cases hrel
  | .unOp _ _, _, _, _, _, _, hrel, _ => by cases hrel
  | .call _ _, _, _, _, _, _, hrel, _ => by cases hrel
  | .binOp op l r, fuel, env, d, v, hbase, hrel, heval => by
    cases fuel with
    | zero => cases heval
    | succ f =>
      cases op with
      | add =>
        simp only [evalCoreExpr] at heval
        cases hl : evalCoreExpr prog f env l with
        | trap => rw [hl] at heval; cases heval
        | outOfFuel => rw [hl] at heval; cases heval
        | ok lv =>
          rw [hl] at heval
          cases hr : evalCoreExpr prog f env r with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval
            cases hbo : evalBinOp .add lv rv with
            | none => simp [hbo] at heval
            | some res =>
              simp only [hbo, EvalRes.ok.injEq] at heval; subst heval
              unfold exprRelOffset at hrel
              cases r with
              | litInt c =>
                cases hrl : exprRelOffset base l with
                | none => rw [hrl] at hrel; cases hrel
                | some d1 =>
                  rw [hrl] at hrel; simp only [Option.some.injEq] at hrel; subst hrel
                  have hlv := exprRelOffset_sound prog base b l f env d1 lv hbase hrl hl
                  subst hlv
                  cases f with
                  | zero => cases hr
                  | succ f' =>
                    simp only [evalCoreExpr, checkedI64] at hr
                    by_cases hcr : inI64Range c = true
                    · simp only [hcr, ↓reduceIte, EvalRes.ok.injEq] at hr; subst hr
                      simp only [evalBinOp, checkedI64] at hbo
                      by_cases hsum : inI64Range (b + d1 + c) = true
                      · simp only [hsum, ↓reduceIte, Option.some.injEq] at hbo; subst hbo
                        congr 1; omega
                      · simp only [hsum, Bool.false_eq_true, ↓reduceIte] at hbo; cases hbo
                    · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
              | litBool _ | var _ | unOp _ _ | binOp _ _ _ | call _ _ =>
                cases l with
                | litInt c =>
                  dsimp only at hrel
                  split at hrel
                  · rename_i d1 hrr
                    simp only [Option.some.injEq] at hrel; subst hrel
                    have hrv := exprRelOffset_sound prog base b _ f env d1 rv hbase hrr hr
                    subst hrv
                    cases f with
                    | zero => cases hl
                    | succ f' =>
                      simp only [evalCoreExpr, checkedI64] at hl
                      by_cases hcr : inI64Range c = true
                      · simp only [hcr, ↓reduceIte, EvalRes.ok.injEq] at hl; subst hl
                        simp only [evalBinOp, checkedI64] at hbo
                        by_cases hsum : inI64Range (c + (b + d1)) = true
                        · simp only [hsum, ↓reduceIte, Option.some.injEq] at hbo; subst hbo
                          congr 1; omega
                        · simp only [hsum, Bool.false_eq_true, ↓reduceIte] at hbo; cases hbo
                      · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
                  · cases hrel
                | litBool _ | var _ | unOp _ _ | binOp _ _ _ | call _ _ => cases hrel
      | sub =>
        simp only [evalCoreExpr] at heval
        cases hl : evalCoreExpr prog f env l with
        | trap => rw [hl] at heval; cases heval
        | outOfFuel => rw [hl] at heval; cases heval
        | ok lv =>
          rw [hl] at heval
          cases hr : evalCoreExpr prog f env r with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval
            cases hbo : evalBinOp .sub lv rv with
            | none => simp [hbo] at heval
            | some res =>
              simp only [hbo, EvalRes.ok.injEq] at heval; subst heval
              unfold exprRelOffset at hrel
              cases r with
              | litInt c =>
                cases hrl : exprRelOffset base l with
                | none => rw [hrl] at hrel; cases hrel
                | some d1 =>
                  rw [hrl] at hrel; simp only [Option.some.injEq] at hrel; subst hrel
                  have hlv := exprRelOffset_sound prog base b l f env d1 lv hbase hrl hl
                  subst hlv
                  cases f with
                  | zero => cases hr
                  | succ f' =>
                    simp only [evalCoreExpr, checkedI64] at hr
                    by_cases hcr : inI64Range c = true
                    · simp only [hcr, ↓reduceIte, EvalRes.ok.injEq] at hr; subst hr
                      simp only [evalBinOp, checkedI64] at hbo
                      by_cases hsub : inI64Range (b + d1 - c) = true
                      · simp only [hsub, ↓reduceIte, Option.some.injEq] at hbo; subst hbo
                        congr 1; omega
                      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hbo; cases hbo
                    · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
              | litBool _ | var _ | unOp _ _ | binOp _ _ _ | call _ _ => cases hrel
      | mul | div | rem | bitAnd | bitOr | bitXor
      | eq | ne | lt | le | gt | ge | and | or | implies => cases hrel

private theorem envUpdate_map_fst {env env' : CoreEnv} {nm : String} {v : CoreVal}
    (h : envUpdate env nm v = some env') : env'.map Prod.fst = env.map Prod.fst := by
  induction env generalizing env' with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, oldV⟩
    simp only [envUpdate] at h
    by_cases hkn : (k == nm) = true
    · simp only [hkn, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : envUpdate rest nm v with
      | none => rw [hu] at h; cases h
      | some r' => rw [hu] at h; simp only [Option.some.injEq] at h; subst h; simp [ih hu]

private theorem envUpdate_lookup_same {env env' : CoreEnv} {nm : String} {v : CoreVal}
    (h : envUpdate env nm v = some env') : envLookup env' nm = some v := by
  induction env generalizing env' with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, oldV⟩
    simp only [envUpdate] at h
    by_cases hkn : (k == nm) = true
    · simp only [hkn, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [envLookup, hkn]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : envUpdate rest nm v with
      | none => rw [hu] at h; cases h
      | some r' =>
        rw [hu] at h; simp only [Option.some.injEq] at h; subst h
        simp [envLookup, hkn, ih hu]

private theorem envUpdate_lookup_ne {env env' : CoreEnv} {nm1 nm2 : String} {v : CoreVal}
    (hne : nm1 ≠ nm2) (h : envUpdate env nm1 v = some env') :
    envLookup env' nm2 = envLookup env nm2 := by
  induction env generalizing env' with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, oldV⟩
    simp only [envUpdate] at h
    by_cases hkn : (k == nm1) = true
    · have hk1 : k = nm1 := beq_iff_eq.mp hkn; subst hk1
      simp only [hkn, ↓reduceIte, Option.some.injEq] at h; subst h
      have hk2 : (k == nm2) = false := beq_false_of_ne hne
      simp [envLookup, hk2]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : envUpdate rest nm1 v with
      | none => rw [hu] at h; cases h
      | some r' =>
        rw [hu] at h; simp only [Option.some.injEq] at h; subst h
        simp only [envLookup]
        by_cases hk2 : (k == nm2) = true
        · simp [hk2]
        · simp [hk2, ih hu]

private theorem envLookup_drop_of_keys {env : CoreEnv} {pref suf : List String} {nm : String}
    (hmap : env.map Prod.fst = pref ++ suf) (hno : ∀ k ∈ pref, k ≠ nm) :
    envLookup (env.drop pref.length) nm = envLookup env nm := by
  induction pref generalizing env with
  | nil => rfl
  | cons pk crest ih =>
    cases env with
    | nil => cases hmap
    | cons p erest =>
      rcases p with ⟨k, v⟩
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, hrest⟩
      have hne : k ≠ nm := hno k (List.mem_cons_self ..)
      have hbeq : (k == nm) = false := beq_false_of_ne hne
      simp only [List.length_cons, List.drop_succ_cons, envLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest (fun x hx => hno x (List.mem_cons_of_mem _ hx))

/-- `env'` extends the key list of `env` with a prefix containing no shadowing of `base`. -/
def EnvKeysNoShadow (base : String) (env env' : CoreEnv) : Prop :=
  ∃ pref : List String, env'.map Prod.fst = pref ++ env.map Prod.fst ∧ ∀ k ∈ pref, k ≠ base

private theorem envKeysNoShadow_refl (base : String) (env : CoreEnv) :
    EnvKeysNoShadow base env env :=
  ⟨[], rfl, fun _ h => nomatch h⟩

private theorem envKeysNoShadow_trans {base : String} {e0 e1 e2 : CoreEnv}
    (h1 : EnvKeysNoShadow base e0 e1) (h2 : EnvKeysNoShadow base e1 e2) :
    EnvKeysNoShadow base e0 e2 := by
  rcases h1 with ⟨p1, hm1, hn1⟩
  rcases h2 with ⟨p2, hm2, hn2⟩
  refine ⟨p2 ++ p1, ?_, ?_⟩
  · rw [hm2, hm1, List.append_assoc]
  · intro k hk
    rw [List.mem_append] at hk
    rcases hk with h | h
    · exact hn2 k h
    · exact hn1 k h

theorem envKeysNoShadow_restore_keys {base : String} {env env' : CoreEnv}
    (h : EnvKeysNoShadow base env env') :
    (restoreScope env.length env').map Prod.fst = env.map Prod.fst ∧
    envLookup (restoreScope env.length env') base = envLookup env' base := by
  rcases h with ⟨pref, hmap, hno⟩
  have hlen : env'.length = pref.length + env.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_append] at this
    exact this
  have hdiff : env'.length - env.length = pref.length := by omega
  unfold restoreScope
  rw [hdiff]
  refine ⟨?_, envLookup_drop_of_keys hmap hno⟩
  rw [List.map_drop, hmap, List.drop_left]

/-- Preservation of `envLookup env base` and `EnvKeysNoShadow base env env'`
    when `stmtModifiesVar base s = false`. -/
theorem evalCoreStmt_unmodified_var (prog : WrelaCore) (base : String) :
    ∀ (fuel : Nat),
      (∀ env s env', stmtModifiesVar base s = false → evalCoreStmt prog fuel env s = .cont env' →
        EnvKeysNoShadow base env env' ∧ envLookup env' base = envLookup env base) ∧
      (∀ env ss env', stmtsModifyVar base ss = false → evalCoreStmts prog fuel env ss = .cont env' →
        EnvKeysNoShadow base env env' ∧ envLookup env' base = envLookup env base)
  | 0 => ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | fuel + 1 =>
    let ih := evalCoreStmt_unmodified_var prog base fuel
    let ihS := ih.1; let ihSS := ih.2
    ⟨
      (fun env s env' hmod heval => by
        cases s with
        | letBind nm rhs =>
          simp only [stmtModifiesVar, beq_eq_false_iff_ne] at hmod
          simp only [evalCoreStmt] at heval
          cases hr : evalCoreExpr prog fuel env rhs with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
            have hbeq : (nm == base) = false := beq_false_of_ne hmod
            refine ⟨⟨[nm], rfl, fun k hk => by simp at hk; subst hk; exact hmod⟩,
                    by simp [envBind, envLookup, hbeq]⟩
        | assign nm rhs =>
          simp only [stmtModifiesVar, beq_eq_false_iff_ne] at hmod
          simp only [evalCoreStmt] at heval
          cases hr : evalCoreExpr prog fuel env rhs with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval
            cases hu : envUpdate env nm rv with
            | none => simp [hu] at heval
            | some e' =>
              simp only [hu, StmtRes.cont.injEq] at heval; subst heval
              exact ⟨⟨[], envUpdate_map_fst hu, fun _ h => nomatch h⟩, envUpdate_lookup_ne hmod hu⟩
        | ifStmt cond tb eb =>
          simp only [stmtModifiesVar, Bool.or_eq_false_iff] at hmod
          simp only [evalCoreStmt] at heval
          cases hc : evalCoreExpr prog fuel env cond with
          | trap => rw [hc] at heval; cases heval
          | outOfFuel => rw [hc] at heval; cases heval
          | ok cv =>
            rw [hc] at heval
            cases cv with
            | vInt _ => cases heval
            | vF32 _ => cases heval
            | vBool b =>
              cases b with
              | true =>
                cases hb : evalCoreStmts prog fuel env tb with
                | ret _ => rw [hb] at heval; cases heval
                | trap => rw [hb] at heval; cases heval
                | outOfFuel => rw [hb] at heval; cases heval
                | cont e' =>
                  rw [hb] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
                  rcases ihSS env tb e' hmod.1 hb with ⟨hns, hlk⟩
                  rcases envKeysNoShadow_restore_keys hns with ⟨hmk, hrlk⟩
                  exact ⟨⟨[], hmk, fun _ h => nomatch h⟩, by rw [hrlk, hlk]⟩
              | false =>
                cases hb : evalCoreStmts prog fuel env eb with
                | ret _ => rw [hb] at heval; cases heval
                | trap => rw [hb] at heval; cases heval
                | outOfFuel => rw [hb] at heval; cases heval
                | cont e' =>
                  rw [hb] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
                  rcases ihSS env eb e' hmod.2 hb with ⟨hns, hlk⟩
                  rcases envKeysNoShadow_restore_keys hns with ⟨hmk, hrlk⟩
                  exact ⟨⟨[], hmk, fun _ h => nomatch h⟩, by rw [hrlk, hlk]⟩
        | whileStmt cond inv body =>
          simp only [stmtModifiesVar] at hmod
          simp only [evalCoreStmt] at heval
          cases hi : evalCoreReqOpt prog fuel env inv with
          | trap => rw [hi] at heval; cases heval
          | outOfFuel => rw [hi] at heval; cases heval
          | ok u =>
            cases u; rw [hi] at heval
            cases hc : evalCoreExpr prog fuel env cond with
            | trap => rw [hc] at heval; cases heval
            | outOfFuel => rw [hc] at heval; cases heval
            | ok cv =>
              rw [hc] at heval
              cases cv with
              | vInt _ => cases heval
              | vF32 _ => cases heval
              | vBool b =>
                cases b with
                | false =>
                  simp only [StmtRes.cont.injEq] at heval; subst heval
                  exact ⟨envKeysNoShadow_refl base env, rfl⟩
                | true =>
                  cases hb : evalCoreStmts prog fuel env body with
                  | ret _ => rw [hb] at heval; cases heval
                  | trap => rw [hb] at heval; cases heval
                  | outOfFuel => rw [hb] at heval; cases heval
                  | cont e1 =>
                    rw [hb] at heval
                    rcases ihSS env body e1 hmod hb with ⟨hns1, hlk1⟩
                    rcases envKeysNoShadow_restore_keys hns1 with ⟨hmk1, hrlk1⟩
                    rcases ihS (restoreScope env.length e1) (.whileStmt cond inv body) env' hmod heval with ⟨hns2, hlk2⟩
                    have hns01 : EnvKeysNoShadow base env (restoreScope env.length e1) :=
                      ⟨[], hmk1, fun _ h => nomatch h⟩
                    exact ⟨envKeysNoShadow_trans hns01 hns2, by rw [hlk2, hrlk1, hlk1]⟩
        | ret val =>
          simp only [evalCoreStmt] at heval
          cases hv : evalCoreExpr prog fuel env val with
          | ok _ => rw [hv] at heval; cases heval
          | trap => rw [hv] at heval; cases heval
          | outOfFuel => rw [hv] at heval; cases heval),
      (fun env ss env' hmod heval => by
        cases ss with
        | nil =>
          simp only [evalCoreStmts, StmtRes.cont.injEq] at heval; subst heval
          exact ⟨envKeysNoShadow_refl base env, rfl⟩
        | cons s rest =>
          simp only [stmtsModifyVar, Bool.or_eq_false_iff] at hmod
          simp only [evalCoreStmts] at heval
          cases hs : evalCoreStmt prog fuel env s with
          | ret _ => rw [hs] at heval; cases heval
          | trap => rw [hs] at heval; cases heval
          | outOfFuel => rw [hs] at heval; cases heval
          | cont e1 =>
            rw [hs] at heval
            rcases ihS env s e1 hmod.1 hs with ⟨hns1, hlk1⟩
            rcases ihSS e1 rest env' hmod.2 heval with ⟨hns2, hlk2⟩
            exact ⟨envKeysNoShadow_trans hns1 hns2, by rw [hlk2, hlk1]⟩)
    ⟩

/-- Semantics of `LoopDelta` relative to initial integer value `b0` of `base`. -/
def deltaHolds (base : String) (decr : Bool) (b0 : Int) (env : CoreEnv) : LoopDelta → Prop
  | .dead => False
  | .unknown => True
  | .exact d => ∃ b, envLookup env base = some (.vInt b) ∧ (if decr then b ≤ b0 + d else b ≥ b0 + d)

private theorem deltaHolds_combine_left {base : String} {decr : Bool} {b0 : Int} {env : CoreEnv}
    {d1 d2 : LoopDelta} (h1 : deltaHolds base decr b0 env d1) :
    deltaHolds base decr b0 env (combineBranchDelta decr d1 d2) := by
  cases d1 with
  | dead => cases h1
  | unknown => cases d2 <;> simp [combineBranchDelta, deltaHolds]
  | exact x1 =>
    cases d2 with
    | dead => exact h1
    | unknown => simp [combineBranchDelta, deltaHolds]
    | exact x2 =>
      rcases h1 with ⟨b, hlk, hcmp⟩
      simp only [combineBranchDelta]
      cases decr with
      | true => simp only [↓reduceIte, deltaHolds] at hcmp ⊢; exact ⟨b, hlk, by omega⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte, deltaHolds] at hcmp ⊢; exact ⟨b, hlk, by omega⟩

private theorem deltaHolds_combine_right {base : String} {decr : Bool} {b0 : Int} {env : CoreEnv}
    {d1 d2 : LoopDelta} (h2 : deltaHolds base decr b0 env d2) :
    deltaHolds base decr b0 env (combineBranchDelta decr d1 d2) := by
  cases d2 with
  | dead => cases h2
  | unknown => cases d1 <;> simp [combineBranchDelta, deltaHolds]
  | exact x2 =>
    cases d1 with
    | dead => exact h2
    | unknown => simp [combineBranchDelta, deltaHolds]
    | exact x1 =>
      rcases h2 with ⟨b, hlk, hcmp⟩
      simp only [combineBranchDelta]
      cases decr with
      | true => simp only [↓reduceIte, deltaHolds] at hcmp ⊢; exact ⟨b, hlk, by omega⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte, deltaHolds] at hcmp ⊢; exact ⟨b, hlk, by omega⟩

mutual
private theorem stmtTrackDelta_unknown_ne_exact (base : String) (decr : Bool) :
    ∀ (s : CoreStmt) (d : Int), stmtTrackDelta base decr .unknown s ≠ .exact d
  | .letBind nm _, d, h => by unfold stmtTrackDelta at h; split at h <;> cases h
  | .assign nm _, d, h => by unfold stmtTrackDelta at h; split at h <;> cases h
  | .ifStmt _ tb eb, d, h => by
    unfold stmtTrackDelta at h
    cases ht : stmtsTrackDelta base decr .unknown tb with
    | exact x => exact stmtsTrackDelta_unknown_ne_exact base decr tb x ht
    | dead =>
      rw [ht] at h
      cases he : stmtsTrackDelta base decr .unknown eb with
      | exact y => exact stmtsTrackDelta_unknown_ne_exact base decr eb y he
      | dead => rw [he] at h; cases h
      | unknown => rw [he] at h; cases h
    | unknown =>
      rw [ht] at h
      cases he : stmtsTrackDelta base decr .unknown eb with
      | exact y => exact stmtsTrackDelta_unknown_ne_exact base decr eb y he
      | dead => rw [he] at h; cases h
      | unknown => rw [he] at h; cases h
  | .whileStmt _ _ _, d, h => by unfold stmtTrackDelta at h; split at h <;> cases h
  | .ret _, d, h => by unfold stmtTrackDelta at h; cases h

private theorem stmtsTrackDelta_unknown_ne_exact (base : String) (decr : Bool) :
    ∀ (ss : List CoreStmt) (d : Int), stmtsTrackDelta base decr .unknown ss ≠ .exact d
  | [], _, h => by cases h
  | s :: rest, d, h => by
    unfold stmtsTrackDelta at h
    cases hs : stmtTrackDelta base decr .unknown s with
    | exact x => exact stmtTrackDelta_unknown_ne_exact base decr s x hs
    | dead => rw [hs] at h; cases rest <;> cases h
    | unknown => rw [hs] at h; exact stmtsTrackDelta_unknown_ne_exact base decr rest d h
end

/-- Soundness of `stmtTrackDelta` / `stmtsTrackDelta` for proving strict `while` loop termination. -/
theorem evalCoreStmt_trackDelta (prog : WrelaCore) (base : String) (decr : Bool) (b0 : Int) :
    ∀ (fuel : Nat),
      (∀ env s env' cur,
        deltaHolds base decr b0 env cur →
        evalCoreStmt prog fuel env s = .cont env' →
        (stmtTrackDelta base decr cur s ≠ .unknown → EnvKeysNoShadow base env env') ∧
        deltaHolds base decr b0 env' (stmtTrackDelta base decr cur s)) ∧
      (∀ env ss env' cur,
        deltaHolds base decr b0 env cur →
        evalCoreStmts prog fuel env ss = .cont env' →
        (stmtsTrackDelta base decr cur ss ≠ .unknown → EnvKeysNoShadow base env env') ∧
        deltaHolds base decr b0 env' (stmtsTrackDelta base decr cur ss))
  | 0 => ⟨(fun _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  | fuel + 1 =>
    let ih := evalCoreStmt_trackDelta prog base decr b0 fuel
    let ihS := ih.1; let ihSS := ih.2
    ⟨
      (fun env s env' cur hcur heval => by
        cases s with
        | letBind nm rhs =>
          simp only [evalCoreStmt] at heval
          cases hr : evalCoreExpr prog fuel env rhs with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
            unfold stmtTrackDelta
            by_cases heq : (nm == base) = true
            · simp only [heq, ↓reduceIte]
              exact ⟨fun h => absurd rfl h, trivial⟩
            · simp only [heq, Bool.false_eq_true, ↓reduceIte]
              have hne : nm ≠ base := by
                intro h; subst h; simp at heq
              refine ⟨fun _ => ⟨[nm], rfl, fun k hk => by simp at hk; subst hk; exact hne⟩, ?_⟩
              cases cur with
              | dead => cases hcur
              | unknown => trivial
              | exact d =>
                rcases hcur with ⟨b, hlk, hcmp⟩
                exact ⟨b, by simp [envBind, envLookup, heq, hlk], hcmp⟩
        | assign nm rhs =>
          simp only [evalCoreStmt] at heval
          cases hr : evalCoreExpr prog fuel env rhs with
          | trap => rw [hr] at heval; cases heval
          | outOfFuel => rw [hr] at heval; cases heval
          | ok rv =>
            rw [hr] at heval
            cases hu : envUpdate env nm rv with
            | none => simp [hu] at heval
            | some e' =>
              simp only [hu, StmtRes.cont.injEq] at heval; subst heval
              have hns : EnvKeysNoShadow base env e' := ⟨[], envUpdate_map_fst hu, fun _ h => nomatch h⟩
              unfold stmtTrackDelta
              by_cases hne : (nm != base) = true
              · simp only [hne, ↓reduceIte]
                have hne' : nm ≠ base := bne_iff_ne.mp hne
                refine ⟨fun _ => hns, ?_⟩
                cases cur with
                | dead => cases hcur
                | unknown => trivial
                | exact d =>
                  rcases hcur with ⟨b, hlk, hcmp⟩
                  exact ⟨b, by rw [envUpdate_lookup_ne hne' hu]; exact hlk, hcmp⟩
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]
                have hnm : nm = base := by
                  cases hc : (nm == base) with
                  | true => exact beq_iff_eq.mp hc
                  | false => simp [bne, hc] at hne
                subst hnm
                cases cur with
                | dead => cases hcur
                | unknown => exact ⟨fun h => absurd rfl h, trivial⟩
                | exact d0 =>
                  rcases hcur with ⟨b, hlk, hcmp⟩
                  cases hrel : exprRelOffset nm rhs with
                  | none => exact ⟨fun h => absurd rfl h, trivial⟩
                  | some d1 =>
                    have hrv := exprRelOffset_sound prog nm b rhs fuel env d1 rv hlk hrel hr
                    subst hrv
                    refine ⟨fun _ => hns, ⟨b + d1, envUpdate_lookup_same hu, ?_⟩⟩
                    cases decr with
                    | true => simp only [↓reduceIte] at hcmp ⊢; omega
                    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢; omega
        | ifStmt cond tb eb =>
          simp only [evalCoreStmt] at heval
          cases hc : evalCoreExpr prog fuel env cond with
          | trap => rw [hc] at heval; cases heval
          | outOfFuel => rw [hc] at heval; cases heval
          | ok cv =>
            rw [hc] at heval
            cases cv with
            | vInt _ => cases heval
            | vF32 _ => cases heval
            | vBool b =>
              cases b with
              | true =>
                cases hb : evalCoreStmts prog fuel env tb with
                | ret _ => rw [hb] at heval; cases heval
                | trap => rw [hb] at heval; cases heval
                | outOfFuel => rw [hb] at heval; cases heval
                | cont e' =>
                  rw [hb] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
                  rcases ihSS env tb e' cur hcur hb with ⟨hnsB, hdB⟩
                  unfold stmtTrackDelta
                  refine ⟨?_, ?_⟩
                  · intro hne
                    have hne1 : stmtsTrackDelta base decr cur tb ≠ .unknown := by
                      intro hu; dsimp only at hne; rw [hu] at hne
                      cases h2 : stmtsTrackDelta base decr cur eb <;> rw [h2] at hne <;> exact hne rfl
                    rcases envKeysNoShadow_restore_keys (hnsB hne1) with ⟨hmk, _⟩
                    exact ⟨[], hmk, fun _ h => nomatch h⟩
                  · cases hdt : stmtsTrackDelta base decr cur tb with
                    | dead => rw [hdt] at hdB; cases hdB
                    | unknown =>
                      cases stmtsTrackDelta base decr cur eb <;> simp [combineBranchDelta, deltaHolds]
                    | exact x1 =>
                      have hne1 : stmtsTrackDelta base decr cur tb ≠ .unknown := by rw [hdt]; intro hc'; cases hc'
                      rcases envKeysNoShadow_restore_keys (hnsB hne1) with ⟨_, hrlk⟩
                      rw [hdt] at hdB
                      have hdR : deltaHolds base decr b0 (restoreScope env.length e') (.exact x1) := by
                        rcases hdB with ⟨bv, hlkv, hcmp⟩
                        exact ⟨bv, by rw [hrlk]; exact hlkv, hcmp⟩
                      exact deltaHolds_combine_left hdR
              | false =>
                cases hb : evalCoreStmts prog fuel env eb with
                | ret _ => rw [hb] at heval; cases heval
                | trap => rw [hb] at heval; cases heval
                | outOfFuel => rw [hb] at heval; cases heval
                | cont e' =>
                  rw [hb] at heval; simp only [StmtRes.cont.injEq] at heval; subst heval
                  rcases ihSS env eb e' cur hcur hb with ⟨hnsB, hdB⟩
                  unfold stmtTrackDelta
                  refine ⟨?_, ?_⟩
                  · intro hne
                    have hne2 : stmtsTrackDelta base decr cur eb ≠ .unknown := by
                      intro hu; dsimp only at hne; rw [hu] at hne
                      cases h1 : stmtsTrackDelta base decr cur tb <;> rw [h1] at hne <;> exact hne rfl
                    rcases envKeysNoShadow_restore_keys (hnsB hne2) with ⟨hmk, _⟩
                    exact ⟨[], hmk, fun _ h => nomatch h⟩
                  · cases hde : stmtsTrackDelta base decr cur eb with
                    | dead => rw [hde] at hdB; cases hdB
                    | unknown =>
                      cases stmtsTrackDelta base decr cur tb <;> simp [combineBranchDelta, deltaHolds]
                    | exact x2 =>
                      have hne2 : stmtsTrackDelta base decr cur eb ≠ .unknown := by rw [hde]; intro hc'; cases hc'
                      rcases envKeysNoShadow_restore_keys (hnsB hne2) with ⟨_, hrlk⟩
                      rw [hde] at hdB
                      have hdR : deltaHolds base decr b0 (restoreScope env.length e') (.exact x2) := by
                        rcases hdB with ⟨bv, hlkv, hcmp⟩
                        exact ⟨bv, by rw [hrlk]; exact hlkv, hcmp⟩
                      exact deltaHolds_combine_right hdR
        | whileStmt cond inv body =>
          unfold stmtTrackDelta
          by_cases hmod : stmtsModifyVar base body = true
          · simp only [hmod, ↓reduceIte]
            exact ⟨fun h => absurd rfl h, trivial⟩
          · have hmodF : stmtsModifyVar base body = false := by cases hm : stmtsModifyVar base body <;> simp_all
            simp only [hmodF, Bool.false_eq_true, ↓reduceIte]
            have hun := (evalCoreStmt_unmodified_var prog base (fuel + 1)).1 env (.whileStmt cond inv body) env' hmodF heval
            refine ⟨fun _ => hun.1, ?_⟩
            cases cur with
            | dead => cases hcur
            | unknown => trivial
            | exact d =>
              rcases hcur with ⟨bv, hlkv, hcmp⟩
              exact ⟨bv, by rw [hun.2]; exact hlkv, hcmp⟩
        | ret val =>
          simp only [evalCoreStmt] at heval
          cases hv : evalCoreExpr prog fuel env val with
          | ok _ => rw [hv] at heval; cases heval
          | trap => rw [hv] at heval; cases heval
          | outOfFuel => rw [hv] at heval; cases heval),
      (fun env ss env' cur hcur heval => by
        cases ss with
        | nil =>
          simp only [evalCoreStmts, StmtRes.cont.injEq] at heval; subst heval
          exact ⟨fun _ => envKeysNoShadow_refl base env, hcur⟩
        | cons s rest =>
          cases cur with
          | dead => cases hcur
          | unknown =>
            simp only [stmtsTrackDelta]
            simp only [evalCoreStmts] at heval
            cases hs : evalCoreStmt prog fuel env s with
            | ret _ => rw [hs] at heval; cases heval
            | trap => rw [hs] at heval; cases heval
            | outOfFuel => rw [hs] at heval; cases heval
            | cont e1 =>
              rw [hs] at heval
              rcases ihS env s e1 .unknown trivial hs with ⟨hns1, hd1⟩
              rcases ihSS e1 rest env' (stmtTrackDelta base decr .unknown s) hd1 heval with ⟨hns2, hd2⟩
              refine ⟨?_, hd2⟩
              intro hne
              -- Note: if stmtTrackDelta returned `.unknown`, could rest turn it into `.dead`?
              -- Wait: if rest turns it into `.dead`, then `hd2` is `False` (contradiction)!
              cases hst : stmtTrackDelta base decr .unknown s with
              | dead => rw [hst] at hd1; cases hd1
              | exact _ =>
                have hns1' := hns1 (by rw [hst]; intro hc'; cases hc')
                exact envKeysNoShadow_trans hns1' (hns2 hne)
              | unknown =>
                -- If `stmtTrackDelta ... s = .unknown`, then `stmtsTrackDelta ... rest` can only be `.unknown` or `.dead`.
                -- If `.dead`, `hd2 : deltaHolds ... .dead = False`!
                cases hdr : stmtsTrackDelta base decr .unknown rest with
                | dead => rw [hst, hdr] at hd2; cases hd2
                | unknown => rw [hst, hdr] at hne; exact absurd rfl hne
                | exact x =>
                  exact absurd hdr (stmtsTrackDelta_unknown_ne_exact base decr rest x)
          | exact d =>
            simp only [stmtsTrackDelta]
            simp only [evalCoreStmts] at heval
            cases hs : evalCoreStmt prog fuel env s with
            | ret _ => rw [hs] at heval; cases heval
            | trap => rw [hs] at heval; cases heval
            | outOfFuel => rw [hs] at heval; cases heval
            | cont e1 =>
              rw [hs] at heval
              rcases ihS env s e1 (.exact d) hcur hs with ⟨hns1, hd1⟩
              rcases ihSS e1 rest env' (stmtTrackDelta base decr (.exact d) s) hd1 heval with ⟨hns2, hd2⟩
              refine ⟨?_, hd2⟩
              intro hne
              cases hst : stmtTrackDelta base decr (.exact d) s with
              | dead => rw [hst] at hd1; cases hd1
              | exact _ =>
                have hns1' := hns1 (by rw [hst]; intro hc'; cases hc')
                exact envKeysNoShadow_trans hns1' (hns2 hne)
              | unknown =>
                cases hdr : stmtsTrackDelta base decr .unknown rest with
                | dead => rw [hst, hdr] at hd2; cases hd2
                | unknown => rw [hst, hdr] at hne; exact absurd rfl hne
                | exact x =>
                  exact absurd hdr (stmtsTrackDelta_unknown_ne_exact base decr rest x))
    ⟩

/-- If `findLoopVariant loopAenv body = some (base, decr)`, then `base` is live (unshadowed)
    in `loopAenv` as `.aInt lo hi`, and every continuing execution of `body` strictly progresses `base`! -/
theorem findLoopVariant_sound {loopAenv : AbsEnv} {body : List CoreStmt} {base : String} {decr : Bool}
    (h : findLoopVariant loopAenv body = some (base, decr)) :
    (∃ lo hi, absEnvLookup loopAenv base = some (.aInt lo hi)) ∧
    stmtsStrictlyProgressVar base decr body = true := by
  unfold findLoopVariant at h
  suffices ∀ (xs : AbsEnv), findLoopVariantAux loopAenv body xs = some (base, decr) →
      (∃ lo hi, absEnvLookup loopAenv base = some (.aInt lo hi)) ∧
      stmtsStrictlyProgressVar base decr body = true from this loopAenv h
  intro xs
  induction xs with
  | nil => intro h0; cases h0
  | cons p rest ih =>
    rcases p with ⟨nm, _⟩
    intro hx
    unfold findLoopVariantAux at hx
    cases hlk : absEnvLookup loopAenv nm with
    | none => rw [hlk] at hx; exact ih hx
    | some av =>
      rw [hlk] at hx
      cases av with
      | aF32 => exact ih hx
      | aBool _ => exact ih hx
      | aInt lo hi =>
        by_cases ht : stmtsStrictlyProgressVar nm true body = true
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
          rcases hx with ⟨rfl, rfl⟩
          exact ⟨⟨lo, hi, hlk⟩, ht⟩
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases hf : stmtsStrictlyProgressVar nm false body = true
          · simp only [hf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
            rcases hx with ⟨rfl, rfl⟩
            exact ⟨⟨lo, hi, hlk⟩, hf⟩
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx
            exact ih hx

end Wrela.Proof.CoreSemantics

