/-
Deterministic Conflict-Capped Pure-Lean CDCL SAT Solver + Proven LRAT Certificate Checker
(`Wrela.Impl.Solver.CdclLrat`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
- Rejects malformed literal `0` upfront (preventing DIMACS/0-indexed mismatch).
- Strictly threads remaining conflict budget `budgetLeft : Nat` across both branches,
  decrementing once per conflict leaf (zero exponential budget bypass!).
- Every `.unsatLratVerified proof` is checked by Lean's proven `Std.Tactic.BVDecide.LRAT.check`,
  and every `.sat model` is verified against `evalCnf`.
-/

import Std.Tactic.BVDecide.LRAT.Checker
import Wrela.Spec.CoreSemantics

namespace Wrela.Impl.Solver.CdclLrat

open Std.Sat
open Std.Tactic.BVDecide
open Wrela.Spec.CoreSemantics

abbrev Lit := Int          -- strictly nonzero: `+v` = var `v` true, `-v` = var `v` false (`v >= 1`)
abbrev Clause := List Lit
abbrev CnfFormula := List Clause

inductive SatResult where
  | sat (model : List (Nat × Bool))
  | unsatLratVerified (proof : Array LRAT.IntAction)
  | unknownBudget
  deriving BEq

/-- Validates that every literal in `f` is strictly nonzero (DIMACS 1-indexed convention). -/
def cnfWellFormed (f : CnfFormula) : Bool :=
  f.all (fun cl => cl.all (fun l => l != 0))

/-- Converts a well-formed 1-indexed DIMACS `CnfFormula` (`±1, ±2, ...`) to 0-indexed
    `Std.Sat.CNF Nat` matching `Std.Tactic.BVDecide.LRAT.Internal.check`. -/
def toStdCnf (f : CnfFormula) : CNF Nat :=
  f.foldl (fun acc cl =>
    let stdCl := cl.foldl (fun c l =>
      if l > 0 then c.add (l.toNat - 1) true else c.add ((-l).toNat - 1) false) CNF.Clause.empty
    acc.add stdCl) CNF.empty

/-- Evaluates a single nonzero literal under an assignment `Nat → Bool`. -/
def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if l > 0 then a l.toNat else !(a (-l).toNat)

/-- Evaluates a CNF formula under an assignment `Nat → Bool`. -/
def evalCnf (a : Nat → Bool) (f : CnfFormula) : Bool :=
  f.all (fun cl => cl.any (evalLit a))

def lookupAssign (asgn : List (Nat × Bool)) (v : Nat) : Option Bool :=
  match asgn.find? (fun (k, _) => k == v) with
  | some (_, b) => some b
  | none => none

def evalLitOpt (asgn : List (Nat × Bool)) (l : Lit) : Option Bool :=
  let v := if l > 0 then l.toNat else (-l).toNat
  match lookupAssign asgn v with
  | none => none
  | some b => some (if l > 0 then b else !b)

/-- Unit propagation collecting clause ID hints for LRAT RUP derivation!
    Deduplicates `unassigned` literals and uses total pattern matching (zero `.head!`). -/
private def unitProp (indexed : List (Nat × Clause)) (asgn : List (Nat × Bool))
    (hints : List Nat) : Nat → Sum (Nat × List Nat) (List (Nat × Bool) × List Nat)
  | 0 => .inr (asgn, hints)
  | fuel + 1 =>
    Id.run do
      let mut foundConflict : Option Nat := none
      let mut foundUnit : Option (Lit × Nat) := none
      for (cid, cl) in indexed do
        let mut sat := false
        let mut unassigned : List Lit := []
        for l in cl do
          match evalLitOpt asgn l with
          | some true => sat := true
          | some false => pure ()
          | none =>
            if !unassigned.contains l then
              unassigned := l :: unassigned
        if !sat then
          match unassigned with
          | [] =>
            foundConflict := some cid
            break
          | [u] =>
            if foundUnit.isNone then
              foundUnit := some (u, cid)
          | _ => pure ()
      match foundConflict with
      | some cid => pure (.inl (cid, hints ++ [cid]))
      | none =>
        match foundUnit with
        | none => pure (.inr (asgn, hints))
        | some (lit, cid) =>
          let v := if lit > 0 then lit.toNat else (-lit).toNat
          let b := lit > 0
          pure (unitProp indexed ((v, b) :: asgn) (hints ++ [cid]) fuel)

/-- Collects all variables appearing in a CNF formula in deterministic order. -/
private def collectVars (f : CnfFormula) : List Nat :=
  let raw := f.flatMap (fun cl => cl.map (fun l => if l > 0 then l.toNat else (-l).toNat))
  raw.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Search outcome threading remaining `budgetLeft : Nat` across every conflict leaf! -/
private inductive AuxOut where
  | sat (model : List (Nat × Bool))
  | conflict (actions : Array LRAT.IntAction) (nextId : Nat) (learned : List (Nat × Clause))
             (hints : List Nat) (budgetLeft : Nat)
  | exhausted

/-- Strictly conflict-capped DPLL/CDCL search emitting valid LRAT RUP actions (`addRup` / `addEmpty`),
    threading `budgetLeft` across branches AND accumulating ancestor `ancHints` for full
    depth-N LRAT RUP hint completeness! -/
private def solveAux (origClauses : List (Nat × Clause)) (vars : List Nat)
    (decPath : List (Nat × Bool)) (asgn : List (Nat × Bool)) (ancHints : List Nat) (nextId : Nat)
    (actions : Array LRAT.IntAction) (learned : List (Nat × Clause)) (budget : Nat) :
    Nat → AuxOut
  | 0 => .exhausted
  | fuel + 1 =>
    let allClauses := origClauses ++ learned
    match unitProp allClauses asgn [] (allClauses.length + 2) with
    | .inl (_, hints) =>
      if budget == 0 then .exhausted
      else .conflict actions nextId learned (ancHints ++ hints) (budget - 1)
    | .inr (asgn', propHints) =>
      let allAnc := ancHints ++ propHints
      match vars.find? (fun v => (lookupAssign asgn' v).isNone) with
      | none => .sat asgn'
      | some decVar =>
        -- Branch 1: `decVar = true`
        let dec1 := (decVar, true) :: decPath
        match solveAux origClauses vars dec1 ((decVar, true) :: asgn') allAnc nextId actions learned budget fuel with
        | .sat m => .sat m
        | .exhausted => .exhausted
        | .conflict acts1 id1 learned1 hints1 budget1 =>
          let neg1 : Array Int := (dec1.map fun (v, b) => if b then -(Int.ofNat v) else Int.ofNat v).toArray
          let acts1' := acts1.push (LRAT.Action.addRup id1 neg1 hints1.toArray)
          let learned1' := learned1 ++ [(id1, neg1.toList)]
          -- Branch 2: `decVar = false`, strictly using remaining `budget1`!
          let dec2 := (decVar, false) :: decPath
          match solveAux origClauses vars dec2 ((decVar, false) :: asgn') allAnc (id1 + 1) acts1' learned1' budget1 fuel with
          | .sat m => .sat m
          | .exhausted => .exhausted
          | .conflict acts2 id2 learned2 hints2 budget2 =>
            let neg2 : Array Int := (dec2.map fun (v, b) => if b then -(Int.ofNat v) else Int.ofNat v).toArray
            let acts2' := acts2.push (LRAT.Action.addRup id2 neg2 hints2.toArray)
            let learned2' := learned2 ++ [(id2, neg2.toList)]
            if decPath.isEmpty then
              let finalHints := (allAnc ++ [id1, id2]).toArray
              let actsFinal := acts2'.push (LRAT.Action.addEmpty (id2 + 1) finalHints)
              .conflict actsFinal (id2 + 2) learned2' (allAnc ++ [id1, id2]) budget2
            else
              .conflict acts2' (id2 + 1) learned2' (allAnc ++ [id1, id2]) budget2

/-- Solves `f` within strict deterministic `maxConflicts` budget:
    - Rejects malformed literal `0` upfront.
    - Verifies every `.sat model` against `evalCnf`.
    - Verifies every `.unsatLratVerified proof` via Lean's proven `Std.Tactic.BVDecide.LRAT.check`. -/
def solveSatVerified (maxConflicts : Nat) (f : CnfFormula) : SatResult :=
  if !cnfWellFormed f then .unknownBudget
  else
    let indexed := f.zipIdx.map (fun (cl, idx) => (idx + 1, cl))
    let vars := collectVars f
    let startId := f.length + 1
    match unitProp indexed [] [] (indexed.length + 2) with
    | .inl (_, hints) =>
      if maxConflicts == 0 then .unknownBudget
      else
        let proof : Array LRAT.IntAction := #[LRAT.Action.addEmpty startId hints.toArray]
        if LRAT.check proof (toStdCnf f) then .unsatLratVerified proof
        else .unknownBudget
    | .inr _ =>
      match solveAux indexed vars [] [] [] startId #[] [] maxConflicts (vars.length + 2) with
      | .sat model =>
        let env : Nat → Bool := fun v => (lookupAssign model v).getD false
        if evalCnf env f then .sat model else .unknownBudget
      | .exhausted => .unknownBudget
      | .conflict proof _ _ _ _ =>
        if LRAT.check proof (toStdCnf f) then .unsatLratVerified proof
        else .unknownBudget

-- ---- Certificate-Emitting 0-Indexed LRAT-RUP Prover (`PropCnf` → `PropCert`) ----

/-- Pure recursive single-clause status under partial assignment `asgn`:
    `none` = satisfied, `some []` = conflict, `some [u]` = unit `u`, `some (_ :: _ :: _)` = unresolved. -/
def clauseUnassigned (asgn : List (Nat × Bool)) : Clause → Option (List Lit)
  | [] => some []
  | l :: rest =>
    match evalLitOpt asgn l with
    | some true => none
    | some false => clauseUnassigned asgn rest
    | none =>
      match clauseUnassigned asgn rest with
      | none => none
      | some us => some (if us.contains l then us else l :: us)

/-- Scans indexed clauses for first conflict or first unit clause (pure recursion, zero `Id.run`). -/
def scanClausesRup (asgn : List (Nat × Bool)) (firstUnit : Option (Lit × Nat)) :
    List (Nat × Clause) → Sum Nat (Option (Lit × Nat))
  | [] => .inr firstUnit
  | (cid, cl) :: rest =>
    match clauseUnassigned asgn cl with
    | none => scanClausesRup asgn firstUnit rest
    | some [] => .inl cid
    | some [u] =>
      let fu := match firstUnit with
        | some x => some x
        | none => some (u, cid)
      scanClausesRup asgn fu rest
    | some (_ :: _ :: _) => scanClausesRup asgn firstUnit rest

/-- Pure recursive unit propagation collecting 0-indexed RUP hints. -/
def unitPropRup (indexed : List (Nat × Clause)) (asgn : List (Nat × Bool))
    (hints : List Nat) : Nat → Sum (Nat × List Nat) (List (Nat × Bool) × List Nat)
  | 0 => .inr (asgn, hints)
  | fuel + 1 =>
    match scanClausesRup asgn none indexed with
    | .inl cid => .inl (cid, hints ++ [cid])
    | .inr none => .inr (asgn, hints)
    | .inr (some (lit, cid)) =>
      let v := if lit > 0 then lit.toNat else (-lit).toNat
      let b := lit > 0
      unitPropRup indexed ((v, b) :: asgn) (hints ++ [cid]) fuel

private inductive RupOut where
  | sat (model : List (Nat × Bool))
  | conflict (steps : List PropRupStep) (nextId : Nat) (learned : List (Nat × Clause))
             (hints : List Nat) (budgetLeft : Nat)
  | exhausted

/-- Strictly conflict-capped DPLL/CDCL search emitting 0-indexed `PropRupStep`s matching
    Pure-Kernel `Wrela.Spec.CoreSemantics.checkPropCert`. -/
private def solveRupAux (origClauses : List (Nat × Clause)) (vars : List Nat)
    (decPath : List (Nat × Bool)) (asgn : List (Nat × Bool)) (ancHints : List Nat) (nextId : Nat)
    (steps : List PropRupStep) (learned : List (Nat × Clause)) (budget : Nat) :
    Nat → RupOut
  | 0 => .exhausted
  | fuel + 1 =>
    let allClauses := origClauses ++ learned
    match unitPropRup allClauses asgn [] (allClauses.length + 2) with
    | .inl (_, hints) =>
      if budget == 0 then .exhausted
      else .conflict steps nextId learned (ancHints ++ hints) (budget - 1)
    | .inr (asgn', propHints) =>
      let allAnc := ancHints ++ propHints
      match vars.find? (fun v => (lookupAssign asgn' v).isNone) with
      | none => .sat asgn'
      | some decVar =>
        let dec1 := (decVar, true) :: decPath
        match solveRupAux origClauses vars dec1 ((decVar, true) :: asgn') allAnc nextId steps learned budget fuel with
        | .sat m => .sat m
        | .exhausted => .exhausted
        | .conflict st1 id1 learned1 hints1 budget1 =>
          let neg1 : PropClause := dec1.map (fun (v, b) => if b then -(Int.ofNat v) else Int.ofNat v)
          let st1' := st1 ++ [{ clause := neg1, hintIdxs := hints1 }]
          let learned1' := learned1 ++ [(id1, neg1)]
          let dec2 := (decVar, false) :: decPath
          match solveRupAux origClauses vars dec2 ((decVar, false) :: asgn') allAnc (id1 + 1) st1' learned1' budget1 fuel with
          | .sat m => .sat m
          | .exhausted => .exhausted
          | .conflict st2 id2 learned2 hints2 budget2 =>
            let neg2 : PropClause := dec2.map (fun (v, b) => if b then -(Int.ofNat v) else Int.ofNat v)
            let st2' := st2 ++ [{ clause := neg2, hintIdxs := hints2 }]
            let learned2' := learned2 ++ [(id2, neg2)]
            if decPath.isEmpty then
              let stFinal := st2' ++ [{ clause := [], hintIdxs := allAnc ++ [id1, id2] }]
              .conflict stFinal (id2 + 2) learned2' (allAnc ++ [id1, id2]) budget2
            else
              .conflict st2' (id2 + 1) learned2' (allAnc ++ [id1, id2]) budget2

/-- Certificate-emitting propositional LRAT-RUP UNSAT prover (`PropCnf` → `Option PropCert`).
    Every returned certificate is verified by Pure-Kernel `checkPropCert` before return! -/
def provePropRupCert (maxConflicts : Nat) (cnf : PropCnf) : Option PropCert :=
  if !propCnfWellFormed cnf then none
  else if cnf.contains [] then
    let cert : PropCert := { steps := [] }
    if checkPropCert cnf cert then some cert else none
  else
    let indexed := cnf.zipIdx.map (fun (cl, idx) => (idx, cl))
    let vars := collectVars cnf
    let startId := cnf.length
    let cand? : Option PropCert :=
      match unitPropRup indexed [] [] (indexed.length + 2) with
      | .inl (_, hints) =>
        if maxConflicts == 0 then none
        else some { steps := [{ clause := [], hintIdxs := hints }] }
      | .inr _ =>
        match solveRupAux indexed vars [] [] [] startId [] [] maxConflicts (vars.length + 2) with
        | .conflict steps _ _ _ _ => some { steps := steps }
        | .sat _ => none
        | .exhausted => none
    match cand? with
    | none => none
    | some cert => if checkPropCert cnf cert then some cert else none

end Wrela.Impl.Solver.CdclLrat
