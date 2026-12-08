/-
Epoch 3 Track C4 First-Class Wrela Intent Spec DSL & Unified `LratCgCert` Verifier Specification
(`Wrela.Spec.Epoch3.SpecDsl`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, CoreSemantics}` only; zero Mathlib,
zero `Wrela.Impl.*`, zero `Float`, zero `partial`, zero wildcards on closed enums).

Defines:
1. Canonical integer linear arithmetic (`LinExpr`, `LinConstraint`) with exact simultaneous
   substitution (`substLinExpr`) and `LiaCutCert` (`farkasLeaf`, `cgCut`, `splitBranch`) enforcing
   non-negative Farkas multipliers, exact integer divisibility & floor rounding in Chvatal-Gomory
   cuts, and sound integer branch-and-bound splits.
2. Unified Pure-Kernel `checkLratCgCert` combining `CoreSemantics.checkPropCert` (LRAT-RUP) with
   `LiaCutCert` theory lemmas over bijective positive `TheoryAtom` IDs.
3. Overflow-safe fixed-width integer VCs (`IntWidth`, `OverflowVc`, `checkOverflowVc`).
4. Native `.wrela` `spec` DSL (`SpecLaw`, `SpecMachine`, `SpecFieldDecl`, `SpecGrammarDecl`,
   `SpecBudgetDecl`) with closed-variable discipline, anti-vacuity `reqWitness` checking, `100%`
   transition branch coverage (witnessed OR proved unreachable under `I`), `forbid` unreachability,
   `WitnessTraceCert`, `Ic3InvariantCert`, and `NoSoftlockCert` (inductive enclosure `I` +
   piecewise-linear Skolem policy + strictly decreasing bounded ranking function `0 < V(s) <= K`).
5. External Lean proof-lock binding (`ProofLockEntry`, `checkProofLockBinding`) enforcing unique
   `specName` entries and rejecting stale or missing `vcSha256` / `proofFileSha256` entries.
6. Non-vacuous, inhabited `VerifiedSpecDsl` contract with full semantic soundness obligations for
   `LiaCutCert`, `LratCgCert`, `OverflowVc`, `SpecLaw`, `Ic3InvariantCert`, and `NoSoftlockCert`,
   plus all 6 isolated Section 6.2 `witness_reject_*` theorems (#14–#19).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.CoreSemantics

namespace Wrela.Spec.Epoch3.SpecDsl

open Wrela.Spec.Genesis
open Wrela.Spec.CoreSemantics

-- ============================================================================
-- Section 1: Linear Integer Arithmetic (`LinExpr`, `LinConstraint`) & Substitution
-- ============================================================================

/-- Integer linear expression `∑ (coeff * x_varId) + constTerm`. -/
structure LinExpr where
  terms     : List (Nat × Int)
  constTerm : Int
  deriving DecidableEq, BEq

/-- Integer linear inequality `evalLinExpr env expr ≤ rhs`. -/
structure LinConstraint where
  expr : LinExpr
  rhs  : Int
  deriving DecidableEq, BEq

/-- Evaluates a `LinExpr` under integer variable assignment `env : Nat → Int`. -/
def evalLinTerms (env : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (v, c) :: rest => c * env v + evalLinTerms env rest

def evalLinExpr (env : Nat → Int) (e : LinExpr) : Int :=
  evalLinTerms env e.terms + e.constTerm

/-- Evaluates a `LinConstraint` (`expr ≤ rhs`) under `env`. -/
def evalLinConstraint (env : Nat → Int) (c : LinConstraint) : Bool :=
  decide (evalLinExpr env c.expr ≤ c.rhs)

/-- Evaluates a finite variable-value map (`List (Nat × Int)`) into a total `Nat → Int` environment. -/
def lookupVarEnv : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (v, val) :: rest, q => if q == v then val else lookupVarEnv rest q

/-- Exact integer negation of `e ≤ rhs`: `¬(e ≤ rhs) ↔ e ≥ rhs + 1 ↔ (-e) ≤ -(rhs + 1)`. -/
def negateLinExpr (e : LinExpr) : LinExpr :=
  { terms := e.terms.map (fun (v, c) => (v, -c)), constTerm := -e.constTerm }

def negateLinConstraint (c : LinConstraint) : LinConstraint :=
  { expr := negateLinExpr c.expr, rhs := -(c.rhs + 1) }

/-- List distinctness & closed-variable scope helpers. -/
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

def noDupString : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupString xs

def sameNatSet (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

def linExprVarsIn (allowed : List Nat) (e : LinExpr) : Bool :=
  e.terms.all (fun (v, _) => allowed.contains v)

def linConstraintVarsIn (allowed : List Nat) (c : LinConstraint) : Bool :=
  linExprVarsIn allowed c.expr

def linConstraintsVarsIn (allowed : List Nat) (cs : List LinConstraint) : Bool :=
  cs.all (linConstraintVarsIn allowed)

/-- Inserts `(v, c)` into a canonical sorted list of `(varId, nonzeroCoeff)` pairs,
    summing duplicate variable coefficients and dropping zeros! -/
def insertCanonTerm (v : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if c == 0 then [] else [(v, c)]
  | (v0, c0) :: rest =>
    if v < v0 then
      if c == 0 then (v0, c0) :: rest else (v, c) :: (v0, c0) :: rest
    else if v == v0 then
      let s := c0 + c
      if s == 0 then rest else (v0, s) :: rest
    else
      (v0, c0) :: insertCanonTerm v c rest

def canonicalizeTerms : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (v, c) :: rest => insertCanonTerm v c (canonicalizeTerms rest)

def canonicalizeLinExpr (e : LinExpr) : LinExpr :=
  { terms := canonicalizeTerms e.terms, constTerm := e.constTerm }

/-- Adds two `LinExpr`s and canonicalizes terms. -/
def addLinExpr (a b : LinExpr) : LinExpr :=
  canonicalizeLinExpr { terms := a.terms ++ b.terms, constTerm := a.constTerm + b.constTerm }

/-- Scales a `LinExpr` by integer factor `k`. -/
def scaleLinExpr (k : Int) (e : LinExpr) : LinExpr :=
  canonicalizeLinExpr { terms := e.terms.map (fun (v, c) => (v, k * c)), constTerm := k * e.constTerm }

/-- Subtracts `b` from `a`: `a - b`. -/
def subLinExpr (a b : LinExpr) : LinExpr :=
  addLinExpr a (negateLinExpr b)

/-- Looks up the next-state `LinExpr` for variable `v` in simultaneous update list `updates`
    (defaults to identity variable `1 * v + 0` when `v` is unmodified). -/
def lookupUpdate (updates : List (Nat × LinExpr)) (v : Nat) : LinExpr :=
  match updates with
  | [] => { terms := [(v, 1)], constTerm := 0 }
  | (u, e) :: rest => if u == v then e else lookupUpdate rest v

/-- Exact simultaneous substitution `e[x_i ↦ updates(x_i)]`. -/
def substLinTerms (updates : List (Nat × LinExpr)) : List (Nat × Int) → LinExpr
  | [] => { terms := [], constTerm := 0 }
  | (v, c) :: rest =>
    addLinExpr (scaleLinExpr c (lookupUpdate updates v)) (substLinTerms updates rest)

def substLinExpr (updates : List (Nat × LinExpr)) (e : LinExpr) : LinExpr :=
  addLinExpr (substLinTerms updates e.terms) { terms := [], constTerm := e.constTerm }

def substLinConstraint (updates : List (Nat × LinExpr)) (c : LinConstraint) : LinConstraint :=
  { expr := substLinExpr updates c.expr, rhs := c.rhs }

-- ============================================================================
-- Section 2: `LiaCutCert` (Farkas + Chvatal-Gomory + Split) & Unified `LratCgCert`
-- ============================================================================

/-- Non-negative integer linear combination `∑ m_k * c_k` of constraints `hyps`.
    Rejects (`none`) if `mults.length ≠ hyps.length` OR any multiplier `m_k < 0`! -/
def combineLinConstraintsAux : List Int → List LinConstraint → List (Nat × Int) → Int → Int → Option LinConstraint
  | [], [], accTerms, accConst, accRhs =>
    some { expr := { terms := canonicalizeTerms accTerms, constTerm := accConst }, rhs := accRhs }
  | m :: ms, c :: cs, accTerms, accConst, accRhs =>
    if m < 0 then none
    else if m == 0 then
      combineLinConstraintsAux ms cs accTerms accConst accRhs
    else
      let scaled := c.expr.terms.map (fun (v, coeff) => (v, m * coeff))
      combineLinConstraintsAux ms cs (scaled ++ accTerms) (accConst + m * c.expr.constTerm) (accRhs + m * c.rhs)
  | _, _, _, _, _ => none

def combineLinConstraints (mults : List Int) (hyps : List LinConstraint) : Option LinConstraint :=
  combineLinConstraintsAux mults hyps [] 0 0

/-- Inductive LIA unsatisfiability proof certificate:
    - `farkasLeaf mults`: non-negative combination deriving `constTerm > rhs` with all variables cancelled (`0 ≤ neg`).
    - `cgCut mults divPos cont`: Chvatal-Gomory integer rounding cut (`divPos > 0`, `divPos ∣ A_i` for every
      variable coefficient `A_i`, deriving `∑ (A_i / divPos) x_i ≤ floor((rhs - c0) / divPos)`), then `cont`.
    - `splitBranch expr c leCert geCert`: integer dichotomy `expr ≤ c` vs `expr ≥ c + 1`. -/
inductive LiaCutCert where
  | farkasLeaf  (mults : List Int)
  | cgCut       (mults : List Int) (divPos : Int) (cont : LiaCutCert)
  | splitBranch (expr : LinExpr) (c : Int) (leCert geCert : LiaCutCert)
  deriving DecidableEq, BEq

/-- Pure-Kernel `LiaCutCert` checker proving `∀ env : Nat → Int, ¬(∀ h ∈ hyps, evalLinConstraint env h = true)`. -/
def checkLiaCutCert (hyps : List LinConstraint) : LiaCutCert → Bool
  | .farkasLeaf mults =>
    match combineLinConstraints mults hyps with
    | none => false
    | some comb =>
      comb.expr.terms.isEmpty && decide (comb.expr.constTerm > comb.rhs)
  | .cgCut mults divPos cont =>
    if divPos ≤ 0 then false
    else
      match combineLinConstraints mults hyps with
      | none => false
      | some comb =>
        -- Exact integer divisibility required on EVERY canonical variable coefficient!
        let allDiv := comb.expr.terms.all (fun (_, coeff) => decide (Int.emod coeff divPos = 0))
        if !allDiv then false
        else
          let cutTerms := comb.expr.terms.map (fun (v, coeff) => (v, Int.ediv coeff divPos))
          let cutRhs := Int.ediv (comb.rhs - comb.expr.constTerm) divPos
          let cut : LinConstraint := { expr := { terms := cutTerms, constTerm := 0 }, rhs := cutRhs }
          checkLiaCutCert (cut :: hyps) cont
  | .splitBranch expr c leCert geCert =>
    let leHyp : LinConstraint := { expr := expr, rhs := c }
    let geHyp : LinConstraint := negateLinConstraint leHyp
    checkLiaCutCert (leHyp :: hyps) leCert &&
    checkLiaCutCert (geHyp :: hyps) geCert

/-- Positive propositional atom binding a `PropLit` ID (`atomId > 0`) to a `LinConstraint`. -/
structure TheoryAtom where
  atomId     : Nat
  constraint : LinConstraint
  deriving DecidableEq, BEq

def lookupTheoryAtom : List TheoryAtom → Nat → Option LinConstraint
  | [], _ => none
  | a :: rest, q => if a.atomId == q then some a.constraint else lookupTheoryAtom rest q

/-- Checks all `TheoryAtom` IDs are strictly positive and pairwise distinct. -/
def theoryAtomsWellFormed : List TheoryAtom → Bool
  | [] => true
  | a :: rest =>
    decide (a.atomId > 0) &&
    !(rest.any (fun b => b.atomId == a.atomId)) &&
    theoryAtomsWellFormed rest

/-- Converts the negation of a theory lemma clause `C = [l_1, ..., l_k]` into the conjunction
    `¬l_1 ∧ ... ∧ ¬l_k` of `LinConstraint`s. Returns `none` if any literal is `0` or unbound! -/
def negateTheoryClause (atoms : List TheoryAtom) : PropClause → Option (List LinConstraint)
  | [] => some []
  | lit :: rest =>
    if lit == 0 then none
    else
      let atomId := lit.natAbs
      match lookupTheoryAtom atoms atomId, negateTheoryClause atoms rest with
      | some c, some tail =>
        let negC := if lit > 0 then negateLinConstraint c else c
        some (negC :: tail)
      | _, _ => none

/-- Unified Pure-Kernel proof certificate extending `CoreSemantics.PropCert` (LRAT-RUP)
    with `LiaCutCert` theory lemmas! -/
structure LratCgCert where
  atoms        : List TheoryAtom
  theoryLemmas : List (PropClause × LiaCutCert)
  propCert     : PropCert
  deriving DecidableEq, BEq

/-- Verifies every `(clause, liaCert)` theory lemma via `checkLiaCutCert` (discharging
    `¬clause` as LIA-UNSAT), then verifies `cnf ++ theoryLemmas` via `CoreSemantics.checkPropCert`! -/
def checkTheoryLemmas (atoms : List TheoryAtom) : List (PropClause × LiaCutCert) → Bool
  | [] => true
  | (cl, cert) :: rest =>
    match negateTheoryClause atoms cl with
    | none => false
    | some negHyps =>
      checkLiaCutCert negHyps cert && checkTheoryLemmas atoms rest

def checkLratCgCert (cnf : PropCnf) (cert : LratCgCert) : Bool :=
  theoryAtomsWellFormed cert.atoms &&
  checkTheoryLemmas cert.atoms cert.theoryLemmas &&
  let lemmaClauses := cert.theoryLemmas.map Prod.fst
  CoreSemantics.checkPropCert (cnf ++ lemmaClauses) cert.propCert

/-- Evaluates a `PropCnf` over integer environment `env` using `atoms` (`a(id) = evalLinConstraint env c`). -/
def theoryValuation (atoms : List TheoryAtom) (env : Nat → Int) (id : Nat) : Bool :=
  match lookupTheoryAtom atoms id with
  | some c => evalLinConstraint env c
  | none => false

-- ============================================================================
-- Section 3: Overflow-Safe Fixed-Width Integer VCs (`IntWidth`, `OverflowVc`)
-- ============================================================================

/-- Fixed-width integer types in `.wrela` legalized to mathematical `Int` with mandatory overflow VCs. -/
inductive IntWidth where
  | i32
  | u32
  | i64
  | u64
  deriving DecidableEq, BEq

def IntWidth.minVal : IntWidth → Int
  | .i32 => -(Int.ofNat (1 <<< 31))
  | .u32 => 0
  | .i64 => -(Int.ofNat (1 <<< 63))
  | .u64 => 0

def IntWidth.maxVal : IntWidth → Int
  | .i32 => Int.ofNat ((1 <<< 31) - 1)
  | .u32 => Int.ofNat ((1 <<< 32) - 1)
  | .i64 => Int.ofNat ((1 <<< 63) - 1)
  | .u64 => Int.ofNat ((1 <<< 64) - 1)

/-- Bounds constraints `[minVal w, maxVal w]` for variable `varId` of width `w`. -/
def varWidthConstraints (varId : Nat) (w : IntWidth) : List LinConstraint := [
  { expr := { terms := [(varId, -1)], constTerm := 0 }, rhs := -(w.minVal) },
  { expr := { terms := [(varId, 1)],  constTerm := 0 }, rhs := w.maxVal }
]

/-- Mandatory fixed-width non-overflow VC proving `hyps ⇒ width.minVal ≤ expr ≤ width.maxVal`. -/
structure OverflowVc where
  width  : IntWidth
  expr   : LinExpr
  hyps   : List LinConstraint
  loCert : LiaCutCert -- certifies `hyps ∧ expr ≤ minVal - 1` is UNSAT
  hiCert : LiaCutCert -- certifies `hyps ∧ -expr ≤ -(maxVal + 1)` is UNSAT
  deriving DecidableEq, BEq

def checkOverflowVc (vc : OverflowVc) : Bool :=
  let belowMin : LinConstraint := { expr := vc.expr, rhs := vc.width.minVal - 1 }
  let aboveMax : LinConstraint := { expr := negateLinExpr vc.expr, rhs := -(vc.width.maxVal + 1) }
  checkLiaCutCert (belowMin :: vc.hyps) vc.loCert &&
  checkLiaCutCert (aboveMax :: vc.hyps) vc.hiCert

-- ============================================================================
-- Section 4: Native `.wrela` `spec` DSL (`SpecLaw`, `SpecMachine`, & Declarative Specs)
-- ============================================================================

/-- Declarative `spec field`, `spec grammar`, and `spec budget` AST nodes for `.wrela` parser lowering. -/
structure SpecFieldDecl where
  name            : String
  targetFieldFn   : String
  maxLipschitzMil : Nat -- micro-units (`1_000_000 = 1.0`)
  requireFinite   : Bool
  deriving DecidableEq, BEq

structure SpecGrammarDecl where
  name            : String
  targetGrammar   : String
  requireUnambig  : Bool
  requireBiject   : Bool
  deriving DecidableEq, BEq

structure SpecBudgetDecl where
  name         : String
  maxWcetOps   : Nat
  maxM4AirUs   : Nat
  maxRdna2Us   : Nat
  deriving DecidableEq, BEq

/-- `spec law <name> { forall <vars> requires <P> => <Q> }` with closed variable declarations,
    constructive non-vacuity `reqWitness`, mandatory fixed-width `overflowVcs`, and unified `LratCgCert`! -/
structure SpecLaw where
  name             : String
  vars             : List (Nat × IntWidth)
  requires         : List LinConstraint
  ensures          : LinConstraint
  hasFixedWidthOps : Bool
  overflowVcs      : List OverflowVc
  reqWitness       : List (Nat × Int) -- constructive assignment proving `requires` + width bounds are SAT!
  proofCert        : LratCgCert
  deriving DecidableEq, BEq

/-- Builds the CNF asserting `widthBounds ∧ requires ∧ ¬ensures` over sequential atom IDs `1..N`. -/
def buildLawUnsatCnf (law : SpecLaw) : List TheoryAtom × PropCnf :=
  let widthHyps := law.vars.flatMap (fun (v, w) => varWidthConstraints v w)
  let allHyps := widthHyps ++ law.requires ++ [negateLinConstraint law.ensures]
  let rec mkAtoms (nextId : Nat) : List LinConstraint → List TheoryAtom × PropCnf
    | [] => ([], [])
    | c :: rest =>
      let (as, cs) := mkAtoms (nextId + 1) rest
      ({ atomId := nextId, constraint := c } :: as, [Int.ofNat nextId] :: cs)
  mkAtoms 1 allHyps

/-- Verifies a `SpecLaw`:
    1. Non-empty name, non-empty `vars` with strictly distinct `varId`s, and closed variable scope
       across `requires`, `ensures`, `overflowVcs`, and `reqWitness` (no duplicate/undeclared vars!),
    2. Constructive non-vacuity: `reqWitness` satisfies ALL width bounds AND ALL `requires`
       (kills vacuous `requires false` laws — Mutant #14!),
    3. Mandatory overflow safety: if `hasFixedWidthOps = true`, `!overflowVcs.isEmpty` and every
       `OverflowVc` passes `checkOverflowVc` with `vc.hyps` contained in `widthHyps ++ requires`,
    4. Exact atom agreement (`law.proofCert.atoms == expectedAtoms`) and `checkLratCgCert cnf law.proofCert = true`! -/
def checkSpecLaw (law : SpecLaw) : Bool :=
  let varIds := law.vars.map Prod.fst
  let witIds := law.reqWitness.map Prod.fst
  let varsWellFormed :=
    !law.vars.isEmpty &&
    noDupNat varIds &&
    noDupNat witIds &&
    sameNatSet witIds varIds &&
    linConstraintsVarsIn varIds law.requires &&
    linConstraintVarsIn varIds law.ensures &&
    law.overflowVcs.all (fun vc =>
      linExprVarsIn varIds vc.expr && linConstraintsVarsIn varIds vc.hyps)
  let widthHyps := law.vars.flatMap (fun (v, w) => varWidthConstraints v w)
  let reqHyps := widthHyps ++ law.requires
  let wEnv := lookupVarEnv law.reqWitness
  let witnessSat := reqHyps.all (evalLinConstraint wEnv)
  let overflowOk :=
    (!law.hasFixedWidthOps || !law.overflowVcs.isEmpty) &&
    law.overflowVcs.all (fun vc =>
      vc.hyps.all (fun h => reqHyps.contains h) && checkOverflowVc vc)
  let (expectedAtoms, cnf) := buildLawUnsatCnf law
  !law.name.isEmpty &&
  varsWellFormed &&
  witnessSat &&
  overflowOk &&
  decide (law.proofCert.atoms = expectedAtoms) &&
  checkLratCgCert cnf law.proofCert

/-- Transition branch of a `spec machine`: `branchId`, linear `guard`, and simultaneous `updates`. -/
structure TransitionRule where
  branchId : Nat
  guard    : List LinConstraint
  updates  : List (Nat × LinExpr)
  deriving DecidableEq, BEq

def lookupTransition : List TransitionRule → Nat → Option TransitionRule
  | [], _ => none
  | tr :: rest, bid => if tr.branchId == bid then some tr else lookupTransition rest bid

/-- Executes one state transition `(state, tr) -> nextState` over the declared `stateVars`. -/
def applyTransition (stateVars : List Nat) (state : List (Nat × Int)) (tr : TransitionRule) :
    List (Nat × Int) :=
  let env := lookupVarEnv state
  stateVars.map (fun v => (v, evalLinExpr env (lookupUpdate tr.updates v)))

/-- Compact `WitnessTraceCert`: explicit starting state, branch-ID sequence, and non-empty final goal. -/
structure WitnessTraceCert where
  name      : String
  initState : List (Nat × Int)
  steps     : List Nat
  goal      : List LinConstraint
  deriving DecidableEq, BEq

/-- Compact `Ic3InvariantCert`: inductive invariant `I` discharging `Init ⇒ I`, `I ∧ Step ⇒ I'`,
    `I ⇒ Safety`, and `I ∧ Forbid_j ⇒ ⊥` for every declared `forbid` state! -/
structure Ic3InvariantCert where
  inv         : List LinConstraint
  initCerts   : List LiaCutCert
  stepCerts   : List (Nat × List LiaCutCert)
  safetyCerts : List LiaCutCert
  forbidCerts : List LiaCutCert
  deriving DecidableEq, BEq

/-- One arm of a piecewise-linear Skolem progress policy for `NoSoftlockCert`. -/
structure SoftlockPolicyArm where
  branchId     : Nat
  armGuard     : List LinConstraint
  guardCerts   : List LiaCutCert -- proves `I ∧ armGuard ⇒ tr.guard`
  decreaseCert : LiaCutCert      -- proves `I ∧ armGuard ⇒ V(next_tr) ≤ V - 1`
  deriving DecidableEq, BEq

/-- Compact `NoSoftlockCert`: inductive reachable-set enclosure `I` (shared with `Ic3InvariantCert`),
    target predicate, bound `K > 0`, ranking function `V(s)`, piecewise-linear Skolem policy,
    and Pure-Kernel `LratCgCert` / `LiaCutCert` proofs of `0 < V(s) ≤ K`, policy completeness on
    `I ∧ ¬target`, transition enablement, and strict decrease `V(s') < V(s)`! -/
structure NoSoftlockCert where
  target          : List LinConstraint
  boundK          : Int
  rankExpr        : LinExpr
  rankPosCert     : LratCgCert -- certifies `I ∧ ¬target ∧ (V ≤ 0)` is UNSAT
  rankBoundCert   : LratCgCert -- certifies `I ∧ ¬target ∧ (V ≥ K + 1)` is UNSAT
  policyArms      : List SoftlockPolicyArm
  policyCoverCert : LratCgCert -- certifies `I ∧ ¬target ∧ ∧_j ¬armGuard_j` is UNSAT
  deriving DecidableEq, BEq

/-- `spec machine <name> over <fn>(state)` with witness traces, IC3 invariant, and optional `no_softlock`. -/
structure SpecMachine where
  name             : String
  stateVars        : List Nat
  initConstraints  : List LinConstraint
  transitions      : List TransitionRule
  safetyInv        : List LinConstraint
  forbidStates     : List (List LinConstraint)
  witnessTraces    : List WitnessTraceCert
  unreachableCerts : List (Nat × LiaCutCert)
  ic3Cert          : Ic3InvariantCert
  noSoftlock?      : Option NoSoftlockCert
  deriving DecidableEq, BEq

/-- Checks whether a state satisfies ANY `forbid` conjunction (returns `true` if forbidden!). -/
def stateHitsForbid (forbidStates : List (List LinConstraint)) (state : List (Nat × Int)) : Bool :=
  let env := lookupVarEnv state
  forbidStates.any (fun fc => !fc.isEmpty && fc.all (evalLinConstraint env))

/-- Deterministically executes a `WitnessTraceCert` step-by-step on `m`, returning `true` iff
    init holds, every branch guard holds, no intermediate or final state hits `forbid`, and `goal` holds! -/
def execWitnessSteps (m : SpecMachine) (state : List (Nat × Int)) :
    List Nat → Option (List (Nat × Int))
  | [] => if stateHitsForbid m.forbidStates state then none else some state
  | bid :: rest =>
    if stateHitsForbid m.forbidStates state then none
    else
      match lookupTransition m.transitions bid with
      | none => none
      | some tr =>
        let env := lookupVarEnv state
        if !(tr.guard.all (evalLinConstraint env)) then none
        else
          let nextSt := applyTransition m.stateVars state tr
          execWitnessSteps m nextSt rest

/-- Checks a `WitnessTraceCert` with strict non-empty name/goal and exact `stateVars` key coverage! -/
def checkWitnessTrace (m : SpecMachine) (w : WitnessTraceCert) : Bool :=
  let initIds := w.initState.map Prod.fst
  let wf :=
    !w.name.isEmpty &&
    !w.goal.isEmpty &&
    noDupNat initIds &&
    sameNatSet initIds m.stateVars &&
    linConstraintsVarsIn m.stateVars w.goal
  if !wf then false
  else
    let env0 := lookupVarEnv w.initState
    let initOk := m.initConstraints.all (evalLinConstraint env0)
    if !initOk then false
    else
      match execWitnessSteps m w.initState w.steps with
      | none => false
      | some finalSt =>
        let envF := lookupVarEnv finalSt
        w.goal.all (evalLinConstraint envF)

/-- Checks a list of implication proofs `(hyps ⇒ c_i)` for every `c_i ∈ goals`. -/
def checkImplicationList (hyps : List LinConstraint) : List LinConstraint → List LiaCutCert → Bool
  | [], [] => true
  | c :: cs, cert :: certs =>
    checkLiaCutCert (negateLinConstraint c :: hyps) cert &&
    checkImplicationList hyps cs certs
  | _, _ => false

/-- Checks a list of unreachability proofs `(hyps ∧ forbid_j ⇒ ⊥)` for every `forbid_j ∈ forbids`. -/
def checkForbidList (hyps : List LinConstraint) : List (List LinConstraint) → List LiaCutCert → Bool
  | [], [] => true
  | f :: fs, cert :: certs =>
    !f.isEmpty &&
    checkLiaCutCert (f ++ hyps) cert &&
    checkForbidList hyps fs certs
  | _, _ => false

def lookupStepCerts : List (Nat × List LiaCutCert) → Nat → Option (List LiaCutCert)
  | [], _ => none
  | (bid, cs) :: rest, q => if bid == q then some cs else lookupStepCerts rest q

def lookupUnreachCert : List (Nat × LiaCutCert) → Nat → Option LiaCutCert
  | [], _ => none
  | (bid, c) :: rest, q => if bid == q then some c else lookupUnreachCert rest q

/-- Checks `Ic3InvariantCert`:
    1. `Init ⇒ I` (`initCerts`),
    2. For EVERY transition `tr ∈ m.transitions`: `I ∧ tr.guard ⇒ subst(tr.updates, I)` (`stepCerts`),
    3. `I ⇒ safetyInv` (`safetyCerts`),
    4. `I ∧ forbid_j ⇒ ⊥` for every `forbid_j ∈ m.forbidStates` (`forbidCerts`)! -/
def checkIc3Invariant (m : SpecMachine) (ic3 : Ic3InvariantCert) : Bool :=
  let initOk := checkImplicationList m.initConstraints ic3.inv ic3.initCerts
  let stepOk := m.transitions.all (fun tr =>
    match lookupStepCerts ic3.stepCerts tr.branchId with
    | none => false
    | some certs =>
      let nextInv := ic3.inv.map (substLinConstraint tr.updates)
      checkImplicationList (tr.guard ++ ic3.inv) nextInv certs)
  let safetyOk := checkImplicationList ic3.inv m.safetyInv ic3.safetyCerts
  let forbidOk := checkForbidList ic3.inv m.forbidStates ic3.forbidCerts
  !ic3.inv.isEmpty && initOk && stepOk && safetyOk && forbidOk

/-- Builds CNF for `inv ∧ (∨_i ¬target_i) ∧ extraConj` over sequential atom IDs `1..N`. -/
def buildInvNotTargetCnf (inv target extraConj : List LinConstraint) : List TheoryAtom × PropCnf :=
  let rec allocAtoms (nextId : Nat) : List LinConstraint → List TheoryAtom × List Nat × Nat
    | [] => ([], [], nextId)
    | c :: rest =>
      let (as, ids, fin) := allocAtoms (nextId + 1) rest
      ({ atomId := nextId, constraint := c } :: as, nextId :: ids, fin)
  let (invAtoms, invIds, n1) := allocAtoms 1 inv
  let (tgtAtoms, tgtIds, n2) := allocAtoms n1 target
  let (extAtoms, extIds, _)  := allocAtoms n2 extraConj
  let invUnits : PropCnf := invIds.map (fun id => [Int.ofNat id])
  let notTgtClause : PropClause := tgtIds.map (fun id => -(Int.ofNat id))
  let extUnits : PropCnf := extIds.map (fun id => [Int.ofNat id])
  (invAtoms ++ tgtAtoms ++ extAtoms, invUnits ++ [notTgtClause] ++ extUnits)

/-- Builds CNF for `inv ∧ (∨_i ¬target_i) ∧ ∧_j (∨_k ¬armGuard_{j,k})` (policy coverage!). -/
def buildPolicyCoverCnf (inv target : List LinConstraint) (arms : List SoftlockPolicyArm) :
    List TheoryAtom × PropCnf :=
  let rec allocAtoms (nextId : Nat) : List LinConstraint → List TheoryAtom × List Nat × Nat
    | [] => ([], [], nextId)
    | c :: rest =>
      let (as, ids, fin) := allocAtoms (nextId + 1) rest
      ({ atomId := nextId, constraint := c } :: as, nextId :: ids, fin)
  let rec allocArms (nextId : Nat) : List SoftlockPolicyArm → List TheoryAtom × PropCnf × Nat
    | [] => ([], [], nextId)
    | arm :: rest =>
      let (aAtoms, aIds, nA) := allocAtoms nextId arm.armGuard
      let (rAtoms, rCnf, nR) := allocArms nA rest
      let negClause : PropClause := aIds.map (fun id => -(Int.ofNat id))
      (aAtoms ++ rAtoms, negClause :: rCnf, nR)
  let (invAtoms, invIds, n1) := allocAtoms 1 inv
  let (tgtAtoms, tgtIds, n2) := allocAtoms n1 target
  let (armAtoms, armCnf, _)  := allocArms n2 arms
  let invUnits : PropCnf := invIds.map (fun id => [Int.ofNat id])
  let notTgtClause : PropClause := tgtIds.map (fun id => -(Int.ofNat id))
  (invAtoms ++ tgtAtoms ++ armAtoms, invUnits ++ [notTgtClause] ++ armCnf)

/-- Verifies `NoSoftlockCert` over inductive reachable-set enclosure `inv`:
    1. `boundK > 0`, `!target.isEmpty`, `!policyArms.isEmpty`,
    2. `I ∧ ¬target ⇒ V(s) ≥ 1` (`rankPosCert`),
    3. `I ∧ ¬target ⇒ V(s) ≤ boundK` (`rankBoundCert`),
    4. `I ∧ ¬target ⇒ ∨_j armGuard_j` (`policyCoverCert`),
    5. For every `arm ∈ policyArms`: declared transition `tr` exists, `I ∧ armGuard ⇒ tr.guard`,
       AND `I ∧ armGuard ⇒ V(next_tr(s)) ≤ V(s) - 1` (`decreaseCert`)! -/
def checkNoSoftlock (m : SpecMachine) (inv : List LinConstraint) (ns : NoSoftlockCert) : Bool :=
  if ns.boundK ≤ 0 || ns.target.isEmpty || ns.policyArms.isEmpty then false
  else
    let vLeZero : LinConstraint := { expr := ns.rankExpr, rhs := 0 }
    let vGtK : LinConstraint := { expr := negateLinExpr ns.rankExpr, rhs := -(ns.boundK + 1) }
    let (posAtoms, posCnf) := buildInvNotTargetCnf inv ns.target [vLeZero]
    let (bndAtoms, bndCnf) := buildInvNotTargetCnf inv ns.target [vGtK]
    let (covAtoms, covCnf) := buildPolicyCoverCnf inv ns.target ns.policyArms
    let posOk := decide (ns.rankPosCert.atoms = posAtoms) && checkLratCgCert posCnf ns.rankPosCert
    let bndOk := decide (ns.rankBoundCert.atoms = bndAtoms) && checkLratCgCert bndCnf ns.rankBoundCert
    let covOk := decide (ns.policyCoverCert.atoms = covAtoms) && checkLratCgCert covCnf ns.policyCoverCert
    let armsOk := ns.policyArms.all (fun arm =>
      if arm.armGuard.isEmpty then false
      else
        match lookupTransition m.transitions arm.branchId with
        | none => false
        | some tr =>
          let hyps := arm.armGuard ++ inv
          let guardOk := checkImplicationList hyps tr.guard arm.guardCerts
          let nextRank := substLinExpr tr.updates ns.rankExpr
          let decGoal : LinConstraint := { expr := subLinExpr nextRank ns.rankExpr, rhs := -1 }
          let decOk := checkLiaCutCert (negateLinConstraint decGoal :: hyps) arm.decreaseCert
          guardOk && decOk)
    posOk && bndOk && covOk && armsOk

/-- Checks `100%` transition branch coverage on `SpecMachine`:
    - Every witness trace passes `checkWitnessTrace`,
    - Every transition `tr ∈ m.transitions` MUST EITHER be executed by at least one passing witness
      trace OR have a certified `LiaCutCert` proving `I ∧ tr.guard ⇒ ⊥` (genuinely unreachable)! -/
def checkMachineWitnessCoverage (m : SpecMachine) : Bool :=
  let allWitnessesPass := !m.witnessTraces.isEmpty && m.witnessTraces.all (checkWitnessTrace m)
  let coveredBids := m.witnessTraces.flatMap (fun w => w.steps)
  let allBranchesAccounted := !m.transitions.isEmpty && m.transitions.all (fun tr =>
    coveredBids.contains tr.branchId ||
    match lookupUnreachCert m.unreachableCerts tr.branchId with
    | none => false
    | some uCert => checkLiaCutCert (tr.guard ++ m.ic3Cert.inv) uCert)
  allWitnessesPass && allBranchesAccounted

/-- Closed-variable well-formedness for `SpecMachine`: guarantees operational `applyTransition`
    over `m.stateVars` agrees 100% with symbolic `substLinConstraint` (zero ghost-variable split!). -/
def machineVarsWellFormed (m : SpecMachine) : Bool :=
  let sv := m.stateVars
  let transOk := m.transitions.all (fun tr =>
    let updIds := tr.updates.map Prod.fst
    noDupNat updIds &&
    updIds.all (fun u => sv.contains u) &&
    linConstraintsVarsIn sv tr.guard &&
    tr.updates.all (fun (_, rhs) => linExprVarsIn sv rhs))
  let softlockVarsOk := match m.noSoftlock? with
    | none => true
    | some ns =>
      linConstraintsVarsIn sv ns.target &&
      linExprVarsIn sv ns.rankExpr &&
      ns.policyArms.all (fun a => linConstraintsVarsIn sv a.armGuard)
  !sv.isEmpty &&
  noDupNat sv &&
  linConstraintsVarsIn sv m.initConstraints &&
  transOk &&
  linConstraintsVarsIn sv m.safetyInv &&
  m.forbidStates.all (linConstraintsVarsIn sv) &&
  linConstraintsVarsIn sv m.ic3Cert.inv &&
  softlockVarsOk

/-- Full Pure-Kernel `SpecMachine` verifier combining closed-variable well-formedness +
    IC3 safety + forbid unreachability + 100% witness branch coverage + optional `NoSoftlockCert`! -/
def checkSpecMachine (m : SpecMachine) : Bool :=
  let distinctBids := noDupNat (m.transitions.map (fun t => t.branchId))
  let softlockOk := match m.noSoftlock? with
    | none => true
    | some ns => checkNoSoftlock m m.ic3Cert.inv ns
  !m.name.isEmpty &&
  distinctBids &&
  machineVarsWellFormed m &&
  checkIc3Invariant m m.ic3Cert &&
  checkMachineWitnessCoverage m &&
  softlockOk

-- ============================================================================
-- Section 5: External Lean Proof-Lock Interface (`tools/proof-lock.json`)
-- ============================================================================

/-- One ratified external Lean proof entry in `tools/proof-lock.json`. -/
structure ProofLockEntry where
  specName        : String
  vcSha256        : String
  theoremName     : String
  proofFilePath   : String
  proofFileSha256 : String
  deriving DecidableEq, BEq

def isValidSha256Hex (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all (fun c =>
    (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))

/-- Rejects duplicate `specName` lock entries, malformed SHA-256 digests, or any external Lean
    proof whose `(specName, vcSha256, proofFileSha256)` entry in `tools/proof-lock.json` is
    missing or stale after implementation edits! -/
def checkProofLockBinding (specName expectedVcSha256 actualProofFileSha256 : String)
    (entries : List ProofLockEntry) : Bool :=
  !specName.isEmpty &&
  isValidSha256Hex expectedVcSha256 &&
  isValidSha256Hex actualProofFileSha256 &&
  noDupString (entries.map (fun e => e.specName)) &&
  entries.any (fun e =>
    e.specName == specName &&
    !e.theoremName.isEmpty &&
    !e.proofFilePath.isEmpty &&
    e.vcSha256 == expectedVcSha256 &&
    e.proofFileSha256 == actualProofFileSha256)

-- ============================================================================
-- Section 6: Positive Verification Floors & Semantic `VerifiedSpecDsl` Contract
-- ============================================================================

/-- Anti-vacuity spec audit report preventing `0 >= 0` vacuous passes when retiring `@test` suites. -/
structure SpecAuditSummary where
  moduleCount        : Nat
  evaluatedSpecs     : Nat
  specMachineCount   : Nat
  evaluatedWitnesses : Nat
  deriving DecidableEq, BEq

def checkSpecAuditFloors (s : SpecAuditSummary) : Bool :=
  decide (s.moduleCount > 0) &&
  decide (s.evaluatedSpecs ≥ s.moduleCount) &&
  decide (s.evaluatedWitnesses ≥ s.specMachineCount)

/-- Production implementation interface for Epoch 3 Track C4 verifiers. -/
structure SpecDslImpl where
  verifyLiaCut      : List LinConstraint → LiaCutCert → Bool
  verifyLratCg      : PropCnf → LratCgCert → Bool
  verifyOverflowVc  : OverflowVc → Bool
  verifySpecLaw     : SpecLaw → Bool
  verifySpecMachine : SpecMachine → Bool
  verifyProofLock   : String → String → String → List ProofLockEntry → Bool
  verifyAuditFloors : SpecAuditSummary → Bool
  observeSpecLaw    : SpecLaw → GenesisObs

/-- Non-vacuous, inhabited Pure-Kernel contract binding production Track C4 verifiers to FULL
    semantic soundness of `LiaCutCert`, `LratCgCert`, `OverflowVc`, `SpecLaw`, `Ic3InvariantCert`
    (over `execWitnessSteps`!), `NoSoftlockCert` (bounded rank + enabled strictly-decreasing step!),
    and `Genesis.ExactBitDet`! -/
structure VerifiedSpecDsl (impl : SpecDslImpl) : Prop where
  lia_matches       : ∀ hyps cert, impl.verifyLiaCut hyps cert = checkLiaCutCert hyps cert
  lia_sound         : ∀ hyps cert, impl.verifyLiaCut hyps cert = true →
    ∀ env : Nat → Int, hyps.all (evalLinConstraint env) = false
  lrat_cg_matches   : ∀ cnf cert, impl.verifyLratCg cnf cert = checkLratCgCert cnf cert
  lrat_cg_sound     : ∀ cnf cert, impl.verifyLratCg cnf cert = true →
    ∀ env : Nat → Int, evalPropCnf (theoryValuation cert.atoms env) cnf = false
  overflow_matches  : ∀ vc, impl.verifyOverflowVc vc = checkOverflowVc vc
  overflow_sound    : ∀ vc, impl.verifyOverflowVc vc = true →
    ∀ env : Nat → Int, vc.hyps.all (evalLinConstraint env) = true →
      vc.width.minVal ≤ evalLinExpr env vc.expr ∧ evalLinExpr env vc.expr ≤ vc.width.maxVal
  law_matches       : ∀ law, impl.verifySpecLaw law = checkSpecLaw law
  law_sound         : ∀ law, impl.verifySpecLaw law = true →
    let reqHyps := law.vars.flatMap (fun (v, w) => varWidthConstraints v w) ++ law.requires
    (∃ env : Nat → Int, reqHyps.all (evalLinConstraint env) = true) ∧
    (∀ env : Nat → Int, reqHyps.all (evalLinConstraint env) = true → evalLinConstraint env law.ensures = true)
  machine_matches   : ∀ m, impl.verifySpecMachine m = checkSpecMachine m
  ic3_exec_sound    : ∀ m init steps finalSt,
    impl.verifySpecMachine m = true →
    m.initConstraints.all (evalLinConstraint (lookupVarEnv init)) = true →
    execWitnessSteps m init steps = some finalSt →
    m.ic3Cert.inv.all (evalLinConstraint (lookupVarEnv finalSt)) = true ∧
    m.safetyInv.all (evalLinConstraint (lookupVarEnv finalSt)) = true
  no_softlock_sound : ∀ m ns,
    impl.verifySpecMachine m = true →
    m.noSoftlock? = some ns →
    ∀ env : Nat → Int,
      m.ic3Cert.inv.all (evalLinConstraint env) = true →
      ns.target.all (evalLinConstraint env) = false →
      (1 ≤ evalLinExpr env ns.rankExpr ∧ evalLinExpr env ns.rankExpr ≤ ns.boundK) ∧
      ∃ tr, tr ∈ m.transitions ∧
        tr.guard.all (evalLinConstraint env) = true ∧
        evalLinExpr env (substLinExpr tr.updates ns.rankExpr) ≤ evalLinExpr env ns.rankExpr - 1
  prooflock_matches : ∀ s v p es, impl.verifyProofLock s v p es = checkProofLockBinding s v p es
  floors_matches    : ∀ s, impl.verifyAuditFloors s = checkSpecAuditFloors s
  obs_det           : ∀ law,
    let ok := impl.verifySpecLaw law
    ExactBitDet (fun _ : Unit => (impl.observeSpecLaw law).outputWords)
                (fun _ : Unit => [if ok then 1#32 else 0#32]) ∧
    (impl.observeSpecLaw law).enclosureValid = ok

-- ============================================================================
-- Section 7: Positive Controls & All `6` Isolated Section 6.2 Negative Witnesses
-- ============================================================================

private def sha64A : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private def sha64B : String := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
private def sha64C : String := "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"

private def xVar : LinExpr := { terms := [(0, 1)], constTerm := 0 }
private def negXVar : LinExpr := { terms := [(0, -1)], constTerm := 0 }
private def cXGe0 : LinConstraint := { expr := negXVar, rhs := 0 }      -- `-x ≤ 0` (`x ≥ 0`)
private def cXLe1 : LinConstraint := { expr := xVar, rhs := 1 }         -- `x ≤ 1`
private def cXLe2 : LinConstraint := { expr := xVar, rhs := 2 }         -- `x ≤ 2`
private def cXGe1 : LinConstraint := { expr := negXVar, rhs := -1 }     -- `-x ≤ -1` (`x ≥ 1`)
private def cXLe0 : LinConstraint := { expr := xVar, rhs := 0 }         -- `x ≤ 0`
private def cXGe3 : LinConstraint := { expr := negXVar, rhs := -3 }     -- `-x ≤ -3` (`x ≥ 3`, forbid!)
private def cXLeNeg1 : LinConstraint := { expr := xVar, rhs := -1 }     -- `x ≤ -1`

private def trCooldown : TransitionRule :=
  { branchId := 0, guard := [cXGe1], updates := [(0, { terms := [(0, 1)], constTerm := -1 })] }
private def trReset : TransitionRule :=
  { branchId := 1, guard := [cXLe0], updates := [(0, { terms := [], constTerm := 2 })] }

private def validIc3Machine : Ic3InvariantCert := {
  inv := [cXGe0, cXLe2]
  initCerts := [.farkasLeaf [1, 1, 0], .farkasLeaf [1, 0, 1]]
  stepCerts := [
    (0, [.farkasLeaf [1, 1, 0, 0], .farkasLeaf [1, 0, 0, 1]]),
    (1, [.farkasLeaf [1, 0, 0, 0], .farkasLeaf [1, 0, 0, 0]])
  ]
  safetyCerts := [.farkasLeaf [1, 0, 1]]
  forbidCerts := [.farkasLeaf [1, 0, 1]]
}

private def validNoSoftlock : NoSoftlockCert := {
  target := [cXLe0]
  boundK := 2
  rankExpr := xVar
  rankPosCert := {
    atoms := [{ atomId := 1, constraint := cXGe0 }, { atomId := 2, constraint := cXLe2 },
              { atomId := 3, constraint := cXLe0 }, { atomId := 4, constraint := cXLe0 }]
    theoryLemmas := [([3, -4], .farkasLeaf [1, 1])]
    propCert := { steps := [{ clause := [], hintIdxs := [2, 3, 4] }] }
  }
  rankBoundCert := {
    atoms := [{ atomId := 1, constraint := cXGe0 }, { atomId := 2, constraint := cXLe2 },
              { atomId := 3, constraint := cXLe0 }, { atomId := 4, constraint := cXGe3 }]
    theoryLemmas := [([-2, -4], .farkasLeaf [1, 1])]
    propCert := { steps := [{ clause := [], hintIdxs := [1, 3, 4] }] }
  }
  policyArms := [{
    branchId := 0
    armGuard := [cXGe1]
    guardCerts := [.farkasLeaf [1, 1, 0, 0]]
    decreaseCert := .farkasLeaf [1, 0, 0, 0]
  }]
  policyCoverCert := {
    atoms := [{ atomId := 1, constraint := cXGe0 }, { atomId := 2, constraint := cXLe2 },
              { atomId := 3, constraint := cXLe0 }, { atomId := 4, constraint := cXGe1 }]
    theoryLemmas := [([3, 4], .farkasLeaf [1, 1])]
    propCert := { steps := [{ clause := [], hintIdxs := [2, 3, 4] }] }
  }
}

private def validMachine : SpecMachine := {
  name := "parry_cooldown_fsm"
  stateVars := [0]
  initConstraints := [cXGe0, cXLe2]
  transitions := [trCooldown, trReset]
  safetyInv := [cXLe2]
  forbidStates := [[cXGe3]]
  witnessTraces := [
    { name := "reach_zero", initState := [(0, 2)], steps := [0, 0], goal := [cXLe0] },
    { name := "reset_cycle", initState := [(0, 0)], steps := [1], goal := [cXLe2] }
  ]
  unreachableCerts := []
  ic3Cert := validIc3Machine
  noSoftlock? := some validNoSoftlock
}

-- Positive control `OverflowVc` & `SpecLaw` (`forall x: i32, requires 0 <= x <= 2 => x <= 2`):
-- `buildLawUnsatCnf` produces atoms: 1=(x≥-2^31), 2=(x≤2^31-1), 3=(x≥0), 4=(x≤2), 5=(¬(x≤2) = -x≤-3).
-- Lemma `[-4, -5]` has negHyps `[x≤2, -x≤-3]` -> Farkas `[1, 1]` derives `0 ≤ -1`!
private def validOverflowVc : OverflowVc := {
  width := .i32
  expr := xVar
  hyps := [cXGe0, cXLe2]
  loCert := .farkasLeaf [1, 1, 0] -- `(x ≤ -2^31 - 1) + (-x ≤ 0) = 0 ≤ -2^31 - 1`!
  hiCert := .farkasLeaf [1, 0, 1] -- `(-x ≤ -2^31) + (x ≤ 2) = 0 ≤ 2 - 2^31`!
}

private def validSpecLaw : SpecLaw := {
  name := "bounded_x_law"
  vars := [(0, .i32)]
  requires := [cXGe0, cXLe2]
  ensures := cXLe2
  hasFixedWidthOps := true
  overflowVcs := [validOverflowVc]
  reqWitness := [(0, 1)]
  proofCert := {
    atoms := (buildLawUnsatCnf {
      name := "bounded_x_law", vars := [(0, .i32)], requires := [cXGe0, cXLe2], ensures := cXLe2,
      hasFixedWidthOps := true, overflowVcs := [validOverflowVc], reqWitness := [(0, 1)],
      proofCert := { atoms := [], theoryLemmas := [], propCert := { steps := [] } }
    }).1
    theoryLemmas := [([-4, -5], .farkasLeaf [1, 1])]
    propCert := { steps := [{ clause := [], hintIdxs := [3, 4, 5] }] }
  }
}

/-- Positive control: Chvatal-Gomory cut discharges integer-infeasible `2x <= 1 /\ -2x <= -1`,
    valid `OverflowVc`, valid `SpecLaw`, valid `SpecMachine` (`Ic3InvariantCert` + `NoSoftlockCert`
    + 100% branch coverage), valid `ProofLockEntry`, and valid `SpecAuditSummary` all PASS! -/
theorem witness_accept_spec_dsl :
    let h1 : LinConstraint := { expr := { terms := [(0, 2)], constTerm := 0 }, rhs := 1 }
    let h2 : LinConstraint := { expr := { terms := [(0, -2)], constTerm := 0 }, rhs := -1 }
    let cgProof : LiaCutCert :=
      .cgCut [1, 0] 2 (.cgCut [0, 0, 1] 2 (.farkasLeaf [1, 1, 0, 0]))
    let lockEntry : ProofLockEntry := {
      specName := "parry_law", vcSha256 := sha64A, theoremName := "parry_thm",
      proofFilePath := "proofs/Parry.lean", proofFileSha256 := sha64B
    }
    checkLiaCutCert [h1, h2] cgProof = true ∧
    checkOverflowVc validOverflowVc = true ∧
    checkSpecLaw validSpecLaw = true ∧
    checkSpecMachine validMachine = true ∧
    checkProofLockBinding "parry_law" sha64A sha64B [lockEntry] = true ∧
    checkSpecAuditFloors { moduleCount := 5, evaluatedSpecs := 7, specMachineCount := 2, evaluatedWitnesses := 4 } = true := by
  decide

/-- Mutant #14 (isolated!): rejects any `spec law` with an unsatisfiable `requires` clause (`x <= 0 /\ x >= 1`),
    EVEN WHEN `proofCert` IS A VALID PASSING `LratCgCert`! -/
theorem witness_reject_spec_vacuous_precond :
    let baseVac : SpecLaw := {
      name := "vacuous_law"
      vars := [(0, .i32)]
      requires := [cXLe0, cXGe1] -- UNSAT precondition (`x ≤ 0 ∧ x ≥ 1`)!
      ensures := cXLe0
      hasFixedWidthOps := false
      overflowVcs := []
      reqWitness := [(0, 0)]
      proofCert := { atoms := [], theoryLemmas := [], propCert := { steps := [] } }
    }
    let (vAtoms, vCnf) := buildLawUnsatCnf baseVac
    -- Valid LratCgCert discharging `x ≤ 0 ∧ x ≥ 1 ⇒ ⊥` (atoms 3=`x≤0`, 4=`-x≤-1`):
    let validProof : LratCgCert := {
      atoms := vAtoms
      theoryLemmas := [([-3, -4], .farkasLeaf [1, 1])]
      propCert := { steps := [{ clause := [], hintIdxs := [2, 3, 5] }] }
    }
    let vacLaw : SpecLaw := { baseVac with proofCert := validProof }
    checkLratCgCert vCnf validProof = true ∧ -- proof itself is valid!
    checkSpecLaw vacLaw = false ∧            -- rejected strictly by `witnessSat`!
    checkSpecLaw { vacLaw with reqWitness := [(0, 1)] } = false := by
  decide

/-- Mutant #15: rejects any `spec machine` whose `witness` traces omit a reachable transition branch (`branchId = 1`),
    AND rejects empty `stateVars` ghost-variable split! -/
theorem witness_reject_spec_uncovered_transition :
    let missingBranchMachine : SpecMachine := {
      validMachine with
      witnessTraces := [{ name := "only_branch_0", initState := [(0, 2)], steps := [0, 0], goal := [cXLe0] }]
    }
    let ghostVarMachine : SpecMachine := { validMachine with stateVars := [] }
    checkSpecMachine missingBranchMachine = false ∧
    checkSpecMachine ghostVarMachine = false := by
  decide

/-- Mutant #16: rejects any `spec machine` where a `forbid` state (`x <= 0`) is reachable! -/
theorem witness_reject_spec_violated_forbid :
    let badForbidMachine : SpecMachine := {
      validMachine with
      forbidStates := [[cXLe0]]
    }
    checkSpecMachine badForbidMachine = false := by
  decide

/-- Mutant #17 (isolated!): `checkLiaCutCert` & `checkLratCgCert` reject:
    - negative Farkas multiplier `[1, -1]` on SAT `[x ≤ 1, x ≤ 2]` (would yield `0 ≤ -1` if `m < 0` were allowed!),
    - non-divisible CG cut `divPos = 2` on SAT `[x ≤ -1]` (would yield `0 ≤ -1` if `allDiv` were omitted!),
    - negative `divPos = -1` on SAT `[x ≤ 0, x ≤ 1]` (isolates `divPos ≤ 0`!),
    - `checkLratCgCert` with a forged bad-CG theory lemma,
    - `checkSpecLaw` missing mandatory overflow VCs on a law whose `proofCert` IS valid! -/
theorem witness_reject_spec_bad_lia_cut :
    let negFarkasOnSat : LiaCutCert := .farkasLeaf [1, -1]
    let badDivCgOnSat : LiaCutCert := .cgCut [1] 2 (.farkasLeaf [1, 0])
    let negDivCgOnSat : LiaCutCert := .cgCut [0, 1] (-1) (.farkasLeaf [1, 1, 0])
    let badLratCert : LratCgCert := {
      atoms := [{ atomId := 1, constraint := cXLeNeg1 }]
      theoryLemmas := [([-1], badDivCgOnSat)]
      propCert := { steps := [{ clause := [], hintIdxs := [0, 1] }] }
    }
    let missingOvfLaw : SpecLaw := { validSpecLaw with overflowVcs := [] }
    let okWithoutFixedWidth : SpecLaw := { validSpecLaw with hasFixedWidthOps := false, overflowVcs := [] }
    checkLiaCutCert [cXLe1, cXLe2] negFarkasOnSat = false ∧
    checkLiaCutCert [cXLeNeg1] badDivCgOnSat = false ∧
    checkLiaCutCert [cXLe0, cXLe1] negDivCgOnSat = false ∧
    checkLratCgCert [[1]] badLratCert = false ∧
    checkSpecLaw okWithoutFixedWidth = true ∧ -- proves `proofCert` & `witnessSat` pass!
    checkSpecLaw missingOvfLaw = false := by  -- rejected strictly by `overflowOk`!
  decide

/-- Mutant #18 (isolated!): rejects forged `Ic3InvariantCert` (`Init`, `Step`, `Safety`), forged
    `WitnessTraceCert`, AND a non-decreasing `NoSoftlockCert` ranking function (`V(s) = 1`) whose
    `rankPosCert`, `rankBoundCert`, `policyCoverCert`, and `guardCerts` are ALL VALID! -/
theorem witness_reject_spec_bad_ic3_or_rank :
    let badInit : Ic3InvariantCert := { validIc3Machine with initCerts := [.farkasLeaf [1, 0, 0], .farkasLeaf [1, 0, 1]] }
    let badStep : Ic3InvariantCert := { validIc3Machine with stepCerts := [(0, [.farkasLeaf [1, 0, 0, 0], .farkasLeaf [1, 0, 0, 1]]), (1, [.farkasLeaf [1, 0, 0, 0], .farkasLeaf [1, 0, 0, 0]])] }
    let badSafety : Ic3InvariantCert := { validIc3Machine with safetyCerts := [.farkasLeaf [1, 0, 0]] }
    let forgedWitness : WitnessTraceCert :=
      { name := "forged", initState := [(0, 0)], steps := [0], goal := [cXLe0] }
    -- Constant `V(s) = 1` with VALID `rankPosCert` (`1 ≤ 0` UNSAT) and VALID `rankBoundCert` (`-1 ≤ -3` UNSAT)!
    let constOne : LinExpr := { terms := [], constTerm := 1 }
    let cOneLe0 : LinConstraint := { expr := constOne, rhs := 0 }
    let cNegOneLeNeg3 : LinConstraint := { expr := negateLinExpr constOne, rhs := -3 }
    let validPosForOne : LratCgCert := {
      atoms := [{ atomId := 1, constraint := cXGe0 }, { atomId := 2, constraint := cXLe2 },
                { atomId := 3, constraint := cXLe0 }, { atomId := 4, constraint := cOneLe0 }]
      theoryLemmas := [([-4], .farkasLeaf [1])]
      propCert := { steps := [{ clause := [], hintIdxs := [3, 4] }] }
    }
    let validBndForOne : LratCgCert := {
      atoms := [{ atomId := 1, constraint := cXGe0 }, { atomId := 2, constraint := cXLe2 },
                { atomId := 3, constraint := cXLe0 }, { atomId := 4, constraint := cNegOneLeNeg3 }]
      theoryLemmas := [([-4], .farkasLeaf [1])]
      propCert := { steps := [{ clause := [], hintIdxs := [3, 4] }] }
    }
    let constRankSoftlock : NoSoftlockCert := {
      validNoSoftlock with
      rankExpr := constOne
      rankPosCert := validPosForOne
      rankBoundCert := validBndForOne
    }
    checkIc3Invariant validMachine badInit = false ∧
    checkIc3Invariant validMachine badStep = false ∧
    checkIc3Invariant validMachine badSafety = false ∧
    checkWitnessTrace validMachine forgedWitness = false ∧
    -- Verify posCert and bndCert PASS for `V(s) = 1`, isolating rejection strictly to `decreaseCert`!
    checkLratCgCert (buildInvNotTargetCnf validIc3Machine.inv [cXLe0] [cOneLe0]).2 validPosForOne = true ∧
    checkLratCgCert (buildInvNotTargetCnf validIc3Machine.inv [cXLe0] [cNegOneLeNeg3]).2 validBndForOne = true ∧
    checkNoSoftlock validMachine validIc3Machine.inv constRankSoftlock = false := by
  decide

/-- Mutant #19: rejects an external Lean proof whose `vcSha256` or `tools/proof-lock.json` entry
    is missing, duplicated/conflicting, or stale after implementation edits! -/
theorem witness_reject_spec_stale_bound_proof :
    let entry : ProofLockEntry := {
      specName := "parry_law", vcSha256 := sha64A, theoremName := "parry_thm",
      proofFilePath := "proofs/Parry.lean", proofFileSha256 := sha64B
    }
    let dupEntry : ProofLockEntry := { entry with vcSha256 := sha64C }
    checkProofLockBinding "parry_law" sha64C sha64B [entry] = false ∧
    checkProofLockBinding "parry_law" sha64A sha64C [entry] = false ∧
    checkProofLockBinding "parry_law" sha64A sha64B [entry, dupEntry] = false ∧
    checkProofLockBinding "parry_law" sha64A sha64B [] = false := by
  decide

end Wrela.Spec.Epoch3.SpecDsl
