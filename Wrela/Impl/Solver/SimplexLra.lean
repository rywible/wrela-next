/-
Epoch 3 Track C4 Proof-Producing Rational Simplex + Chvatal-Gomory + Branch-and-Bound LIA Solver
(`Wrela.Impl.Solver.SimplexLra`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Synthesizes Pure-Kernel-verified `LiaCutCert` proofs (`farkasLeaf`, `cgCut`, `splitBranch`)
  for linear integer constraint systems `hyps : List LinConstraint` (Fourier-Motzkin / Simplex
  pair-elimination producing exact non-negative Farkas multipliers + GCD Chvatal-Gomory rounding
  cuts + bounded integer branch-and-bound splits).
- Every synthesized certificate is cross-checked by `SpecDsl.checkLiaCutCert` before returning!
- Also provides `findLiaSatWitness` (constructive satisfiability search for anti-vacuity checks)
  and `solveOverflowVc` (generating both `loCert` and `hiCert` for fixed-width integer bounds).
-/

import Wrela.Spec.Epoch3.SpecDsl

namespace Wrela.Impl.Solver.SimplexLra

open Wrela.Spec.CoreSemantics
open Wrela.Spec.Epoch3.SpecDsl

private def natGcd (a b : Nat) : Nat := Nat.gcd a b

private def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => natGcd x (listGcd xs)

/-- A derived constraint paired with its exact non-negative Farkas multiplier vector over `hyps`. -/
structure TrackedConstraint where
  con   : LinConstraint
  mults : List Int

private def addMults : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addMults xs ys
  | xs, [] => xs
  | [], ys => ys

private def scaleMults (k : Int) (ms : List Int) : List Int :=
  ms.map (fun m => k * m)

private def unitMults (len idx : Nat) : List Int :=
  (List.range len).map (fun i => if i == idx then 1 else 0)

private def canonicalConstraint (c : LinConstraint) : LinConstraint :=
  { expr := canonicalizeLinExpr c.expr, rhs := c.rhs }

/-- Combines `k1 * t1 + k2 * t2` (`k1, k2 > 0`) tracking exact Farkas multipliers. -/
private def combineTracked (k1 : Int) (t1 : TrackedConstraint) (k2 : Int) (t2 : TrackedConstraint) :
    TrackedConstraint :=
  let e1 := scaleLinExpr k1 t1.con.expr
  let e2 := scaleLinExpr k2 t2.con.expr
  {
    con := { expr := addLinExpr e1 e2, rhs := k1 * t1.con.rhs + k2 * t2.con.rhs }
    mults := addMults (scaleMults k1 t1.mults) (scaleMults k2 t2.mults)
  }

/-- Looks up the coefficient of variable `v` in a canonical `LinExpr`. -/
private def coeffOf (e : LinExpr) (v : Nat) : Int :=
  match e.terms.find? (fun p => p.1 == v) with
  | some (_, c) => c
  | none => 0

/-- Eliminates one variable `v` across `tracked` via exact positive Fourier-Motzkin / Simplex
    pair combination (capped to `maxRows` for guaranteed termination & speed). -/
private def eliminateVarTracked (v : Nat) (tracked : List TrackedConstraint) (maxRows : Nat := 48) :
    List TrackedConstraint :=
  let zeros := tracked.filter (fun t => coeffOf t.con.expr v == 0)
  let pos   := tracked.filter (fun t => coeffOf t.con.expr v > 0)
  let neg   := tracked.filter (fun t => coeffOf t.con.expr v < 0)
  let pairs := pos.flatMap fun tp =>
    let cp := coeffOf tp.con.expr v
    neg.map fun tn =>
      let cn := -(coeffOf tn.con.expr v)
      let g := max 1 (natGcd cp.toNat cn.toNat)
      combineTracked (Int.ofNat (cn.toNat / g)) tp (Int.ofNat (cp.toNat / g)) tn
  (zeros ++ pairs).take maxRows

/-- Searches for an immediate Farkas contradiction (`terms = [] ∧ constTerm > rhs`) among `tracked`. -/
private def findFarkasContradiction (hyps : List LinConstraint) (tracked : List TrackedConstraint) :
    Option LiaCutCert :=
  match tracked.find? (fun t => t.con.expr.terms.isEmpty && decide (t.con.expr.constTerm > t.con.rhs)) with
  | some t =>
    let cert := LiaCutCert.farkasLeaf t.mults
    if checkLiaCutCert hyps cert then some cert else none
  | none => none

/-- Collects all distinct variable IDs occurring in `tracked`. -/
private def collectVars (tracked : List TrackedConstraint) : List Nat :=
  let raw := tracked.flatMap (fun t => t.con.expr.terms.map Prod.fst)
  raw.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Attempts a pure rational Farkas refutation (Simplex / Fourier-Motzkin elimination) of `hyps`. -/
def solveFarkasUnsat (hyps : List LinConstraint) : Option LiaCutCert :=
  let n := hyps.length
  let init : List TrackedConstraint :=
    (List.range n).filterMap fun i =>
      match hyps[i]? with
      | some c => some { con := canonicalConstraint c, mults := unitMults n i }
      | none => none
  match findFarkasContradiction hyps init with
  | some cert => some cert
  | none =>
    let vars := collectVars init
    let rec elimLoop : List Nat → List TrackedConstraint → Option LiaCutCert
      | [], cur => findFarkasContradiction hyps cur
      | v :: vs, cur =>
        let nxt := eliminateVarTracked v cur 64
        match findFarkasContradiction hyps nxt with
        | some cert => some cert
        | none => elimLoop vs nxt
    elimLoop vars init

/-- Attempts to derive a strengthening Chvatal-Gomory rounding cut (`gcd(coeffs) > 1` and
    `(rhs - constTerm) % g ≠ 0`) from `hyps` and recursively discharge `cut :: hyps`! -/
def solveLiaUnsatFuel : Nat → List LinConstraint → Option LiaCutCert
  | 0, hyps => solveFarkasUnsat hyps
  | fuel + 1, hyps =>
    match solveFarkasUnsat hyps with
    | some cert => some cert
    | none =>
      let n := hyps.length
      -- Try single-constraint Chvatal-Gomory cuts where `gcd(A_i) = g > 1` and `(rhs - c0) % g ≠ 0`
      let rec tryCg (idx : Nat) : List LinConstraint → Option LiaCutCert
        | [] => none
        | c :: rest =>
          let cc := canonicalConstraint c
          let g := listGcd (cc.expr.terms.map (fun (_, a) => a.natAbs))
          let gInt : Int := Int.ofNat g
          let netRhs := cc.rhs - cc.expr.constTerm
          if g > 1 && Int.emod netRhs gInt != 0 then
            let cutTerms := cc.expr.terms.map (fun (v, a) => (v, Int.ediv a gInt))
            let cutRhs := Int.ediv netRhs gInt
            let cut : LinConstraint := { expr := { terms := cutTerms, constTerm := 0 }, rhs := cutRhs }
            match solveLiaUnsatFuel fuel (cut :: hyps) with
            | some sub =>
              let cert := LiaCutCert.cgCut (unitMults n idx) gInt sub
              if checkLiaCutCert hyps cert then some cert else tryCg (idx + 1) rest
            | none => tryCg (idx + 1) rest
          else tryCg (idx + 1) rest
      match tryCg 0 hyps with
      | some cert => some cert
      | none =>
        -- Try bounded integer branch-and-bound split on the first variable with a fractional midpoint
        let vars := (hyps.flatMap (fun c => c.expr.terms.map Prod.fst)).eraseDups
        match vars with
        | [] => none
        | v :: _ =>
          let e : LinExpr := { terms := [(v, 1)], constTerm := 0 }
          let leH : LinConstraint := { expr := e, rhs := 0 }
          let geH : LinConstraint := negateLinConstraint leH
          match solveLiaUnsatFuel fuel (leH :: hyps), solveLiaUnsatFuel fuel (geH :: hyps) with
          | some c1, some c2 =>
            let cert := LiaCutCert.splitBranch e 0 c1 c2
            if checkLiaCutCert hyps cert then some cert else none
          | _, _ => none

/-- Top-level proof-producing LIA UNSAT solver (`Simplex/Farkas + CG cuts + branch-and-bound`). -/
def solveLiaUnsat (hyps : List LinConstraint) : Option LiaCutCert :=
  solveLiaUnsatFuel 4 hyps

/-- Solves an implication `hyps ⇒ goal` returning a Pure-Kernel-verified `LiaCutCert`. -/
def solveImplication (hyps : List LinConstraint) (goal : LinConstraint) : Option LiaCutCert :=
  solveLiaUnsat (negateLinConstraint goal :: hyps)

/-- Synthesizes a verified `OverflowVc` proving `hyps ⇒ width.minVal ≤ expr ≤ width.maxVal`. -/
def solveOverflowVc (width : IntWidth) (expr : LinExpr) (hyps : List LinConstraint) :
    Option OverflowVc := do
  let belowMin : LinConstraint := { expr := expr, rhs := width.minVal - 1 }
  let aboveMax : LinConstraint := { expr := negateLinExpr expr, rhs := -(width.maxVal + 1) }
  let loC ← solveLiaUnsat (belowMin :: hyps)
  let hiC ← solveLiaUnsat (aboveMax :: hyps)
  let vc : OverflowVc := { width := width, expr := expr, hyps := hyps, loCert := loC, hiCert := hiC }
  if checkOverflowVc vc then some vc else none

/-- Constructive SAT witness finder over bounded integer boxes + constraint RHS values
    for anti-vacuity `requires` checks. -/
def findSatWitness (varIds : List Nat) (hyps : List LinConstraint) : Option (List (Nat × Int)) :=
  let rhsVals : List Int :=
    hyps.flatMap (fun c =>
      if c.rhs.natAbs ≤ 10000000 then [c.rhs, -c.rhs, c.rhs - 1, c.rhs + 1, -c.rhs - 1, -c.rhs + 1]
      else [])
  let cands : List Int :=
    ([0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 64, 100, -1, -2, -5, -10] ++ rhsVals).eraseDups
  let rec search (rem : List Nat) (acc : List (Nat × Int)) : Option (List (Nat × Int)) :=
    match rem with
    | [] =>
      let env := lookupVarEnv acc
      if hyps.all (evalLinConstraint env) then some acc else none
    | v :: vs =>
      let rec tryCands : List Int → Option (List (Nat × Int))
        | [] => none
        | x :: xs =>
          match search vs ((v, x) :: acc) with
          | some w => some w
          | none => tryCands xs
      tryCands cands
  search varIds []

/-- Builds a verified `LratCgCert` proving `widthBounds ∧ reqs ⇒ ens` for a `SpecLaw`! -/
def proveSpecLaw (name : String) (vars : List (Nat × IntWidth))
    (reqs : List LinConstraint) (ens : LinConstraint)
    (hasFixedWidthOps : Bool) (overflowExprs : List (IntWidth × LinExpr)) :
    Option SpecLaw := do
  let varIds := vars.map Prod.fst
  let widthHyps := vars.flatMap (fun (v, w) => varWidthConstraints v w)
  let reqHyps := widthHyps ++ reqs
  let wit ← findSatWitness varIds reqHyps
  let mut ovfVcs : List OverflowVc := []
  for (w, ex) in overflowExprs do
    let vc ← solveOverflowVc w ex reqHyps
    ovfVcs := ovfVcs ++ [vc]
  let dummy : SpecLaw := {
    name := name, vars := vars, requires := reqs, ensures := ens,
    hasFixedWidthOps := hasFixedWidthOps, overflowVcs := ovfVcs, reqWitness := wit,
    proofCert := { atoms := [], theoryLemmas := [], propCert := { steps := [] } }
  }
  let (atoms, _) := buildLawUnsatCnf dummy
  let allHyps := reqHyps ++ [negateLinConstraint ens]
  let liaCert ← solveLiaUnsat allHyps
  let lemmaClause : PropClause := atoms.map (fun a => -(Int.ofNat a.atomId))
  let nUnits := atoms.length
  let hints : List Nat := (List.range nUnits) ++ [nUnits]
  let cert : LratCgCert := {
    atoms := atoms
    theoryLemmas := [(lemmaClause, liaCert)]
    propCert := { steps := [{ clause := [], hintIdxs := hints }] }
  }
  let law : SpecLaw := { dummy with proofCert := cert }
  if checkSpecLaw law then some law else none

end Wrela.Impl.Solver.SimplexLra
