/-
Deterministic Presburger Linear Integer Arithmetic (LIA) & Difference-Constraint Solver
(`Wrela.Impl.Solver.Lia`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Uses sound unbounded `Option Int` bounds (`none = ±∞`, ZERO fabricated clamping!) plus
deterministic Bellman-Ford negative-cycle detection over difference constraints (`u - v <= c`)
and interval bounds (`lo <= x_v <= hi`) over full arbitrary-precision `Int` (`i64`/`Q32.32`).
-/

import Wrela.Spec.CoreSemantics

namespace Wrela.Impl.Solver.Lia

open Wrela.Spec.CoreSemantics

/-- A linear difference/interval constraint:
    - `bound varIdx lo hi`: `lo <= x_var <= hi`
    - `diff u v c`: `x_u - x_v <= c`
    - `sumLe u v c`: `x_u + x_v <= c` -/
inductive LiaConstraint where
  | bound (varIdx : Nat) (lo hi : Int)
  | diff  (u v : Nat) (c : Int)
  | sumLe (u v : Nat) (c : Int)
  deriving DecidableEq, BEq

inductive LiaResult where
  | sat (model : List (Nat × Int))
  | unsat
  | unknownBudget
  deriving DecidableEq, BEq

/-- Evaluates a single `LiaConstraint` against an integer valuation. -/
def evalConstraint (env : Nat → Int) : LiaConstraint → Bool
  | .bound i lo hi => lo <= env i && env i <= hi
  | .diff u v c => env u - env v <= c
  | .sumLe u v c => env u + env v <= c

/-- Evaluates a conjunction of `LiaConstraint`s. -/
def evalConstraints (env : Nat → Int) (cs : List LiaConstraint) : Bool :=
  cs.all (evalConstraint env)

private def collectVars (cs : List LiaConstraint) : List Nat :=
  let raw := cs.flatMap fun c =>
    match c with
    | .bound v _ _ => [v]
    | .diff u v _ => [u, v]
    | .sumLe u v _ => [u, v]
  raw.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Sound unbounded interval `(lo?, hi?)` where `none` represents `±∞` (zero artificial clamping!). -/
private abbrev OptBounds := List (Nat × Option Int × Option Int)

private def getOptBounds (tbl : OptBounds) (v : Nat) : Option Int × Option Int :=
  match tbl.find? (fun (k, _, _) => k == v) with
  | some (_, lo?, hi?) => (lo?, hi?)
  | none => (none, none)

private def setOptBounds (tbl : OptBounds) (v : Nat) (lo? hi? : Option Int) : OptBounds :=
  (v, lo?, hi?) :: tbl.filter (fun (k, _, _) => k != v)

private def tightenLo (cur? : Option Int) (cand : Int) : Option Int :=
  match cur? with
  | none => some cand
  | some c => some (max c cand)

private def tightenHi (cur? : Option Int) (cand : Int) : Option Int :=
  match cur? with
  | none => some cand
  | some c => some (min c cand)

/-- Sound integer floor division by 2 (`x + x <= k` implies `x <= floor(k/2)`). -/
private def floorDiv2 (k : Int) : Int :=
  Int.fdiv k 2

/-- Single sound interval propagation pass (handles `u == v` cleanly without stale overwrites!). -/
private def propagateBoundsOnce (cs : List LiaConstraint) (tbl : OptBounds) : OptBounds × Bool × Bool :=
  cs.foldl (fun (acc, changed, refuted) c =>
    if refuted then (acc, changed, true)
    else
      match c with
      | .bound v lo hi =>
        if lo > hi then (acc, true, true)
        else
          let (cLo?, cHi?) := getOptBounds acc v
          let nLo? := tightenLo cLo? lo
          let nHi? := tightenHi cHi? hi
          let bad := match nLo?, nHi? with
            | some a, some b => a > b
            | _, _ => false
          if nLo? != cLo? || nHi? != cHi? then (setOptBounds acc v nLo? nHi?, true, bad)
          else (acc, changed, bad)
      | .diff u v k =>
        if u == v then
          if k < 0 then (acc, true, true) else (acc, changed, false)
        else
          let (uLo?, uHi?) := getOptBounds acc u
          let (vLo?, vHi?) := getOptBounds acc v
          let uHi'? := match vHi? with | some vh => tightenHi uHi? (vh + k) | none => uHi?
          let vLo'? := match uLo? with | some ul => tightenLo vLo? (ul - k) | none => vLo?
          let t1 := if uHi'? != uHi? then setOptBounds acc u uLo? uHi'? else acc
          let t2 := if vLo'? != vLo? then setOptBounds t1 v vLo'? vHi? else t1
          let badU := match uLo?, uHi'? with | some a, some b => a > b | _, _ => false
          let badV := match vLo'?, vHi? with | some a, some b => a > b | _, _ => false
          (t2, changed || uHi'? != uHi? || vLo'? != vLo?, badU || badV)
      | .sumLe u v k =>
        if u == v then
          let (uLo?, uHi?) := getOptBounds acc u
          let uHi'? := tightenHi uHi? (floorDiv2 k)
          let bad := match uLo?, uHi'? with | some a, some b => a > b | _, _ => false
          if uHi'? != uHi? then (setOptBounds acc u uLo? uHi'?, true, bad)
          else (acc, changed, bad)
        else
          let (uLo?, uHi?) := getOptBounds acc u
          let (vLo?, vHi?) := getOptBounds acc v
          let uHi'? := match vLo? with | some vl => tightenHi uHi? (k - vl) | none => uHi?
          let vHi'? := match uLo? with | some ul => tightenHi vHi? (k - ul) | none => vHi?
          let t1 := if uHi'? != uHi? then setOptBounds acc u uLo? uHi'? else acc
          let t2 := if vHi'? != vHi? then setOptBounds t1 v vLo? vHi'? else t1
          let badU := match uLo?, uHi'? with | some a, some b => a > b | _, _ => false
          let badV := match vLo?, vHi'? with | some a, some b => a > b | _, _ => false
          (t2, changed || uHi'? != uHi? || vHi'? != vHi?, badU || badV)
  ) (tbl, false, false)

private def propagateBoundsFuel (cs : List LiaConstraint) (tbl : OptBounds) : Nat → OptBounds × Bool
  | 0 => (tbl, false)
  | fuel + 1 =>
    let (tbl', changed, refuted) := propagateBoundsOnce cs tbl
    if refuted then (tbl', true)
    else if !changed then (tbl', false)
    else propagateBoundsFuel cs tbl' fuel

/-- Builds difference-logic edges `(src, dst, weight)` for Bellman-Ford:
    Node `0` is the virtual zero reference (`x_0_ref = 0`); user variable `v` is node `v + 1`.
    - `bound v lo hi`: `x_v <= hi` (`0 -> v+1` weight `hi`), `-x_v <= -lo` (`v+1 -> 0` weight `-lo`)
    - `diff u v c`: `x_u - x_v <= c` (`v+1 -> u+1` weight `c`). -/
private def buildDiffEdges (cs : List LiaConstraint) : List (Nat × Nat × Int) :=
  cs.flatMap fun c =>
    match c with
    | .bound v lo hi => [(0, v + 1, hi), (v + 1, 0, -lo)]
    | .diff u v k => [(v + 1, u + 1, k)]
    | .sumLe _ _ _ => []

private def getDist (dists : List (Nat × Int)) (node : Nat) : Int :=
  match dists.find? (fun (k, _) => k == node) with
  | some (_, d) => d
  | none => 0

private def setDist (dists : List (Nat × Int)) (node : Nat) (d : Int) : List (Nat × Int) :=
  (node, d) :: dists.filter (fun (k, _) => k != node)

private def relaxOnce (edges : List (Nat × Nat × Int)) (dists : List (Nat × Int)) :
    List (Nat × Int) × Bool :=
  edges.foldl (fun (acc, changed) (src, dst, w) =>
    let ds := getDist acc src
    let dd := getDist acc dst
    if ds + w < dd then (setDist acc dst (ds + w), true)
    else (acc, changed)) (dists, false)

/-- Sound Bellman-Ford negative-cycle check over unbounded difference constraints (`ℤ`).
    Returns `(hasNegCycle, witnessModel)` within deterministic `maxSteps` budget. -/
private def bellmanFordDiff (maxSteps : Nat) (vars : List Nat) (edges : List (Nat × Nat × Int)) :
    Bool × List (Nat × Int) :=
  let initDists : List (Nat × Int) := (0, 0) :: vars.map (fun v => (v + 1, 0))
  let iters := min maxSteps (vars.length + 1)
  Id.run do
    let mut dists := initDists
    let mut changed := false
    for _ in [:iters] do
      let (d', ch) := relaxOnce edges dists
      dists := d'
      changed := ch
      if !ch then break
    if !changed then
      pure (false, dists)
    else if iters >= vars.length + 1 then
      -- Still relaxing on iteration `|V| + 1` => guaranteed negative cycle => UNSAT!
      let (_, stillRelax) := relaxOnce edges dists
      pure (stillRelax, dists)
    else
      pure (false, dists)

/-- Deterministic LIA solver bounded strictly by `maxSteps` with ZERO fabricated clamping:
    1. Runs sound `Option Int` interval propagation (refuting `lo > hi` or `x - x <= -1`).
    2. Runs sound Bellman-Ford over all difference/bound constraints (refuting any negative cycle
       over unbounded `ℤ`, e.g., `Q32.32` or `i64`).
    3. Extracts a concrete valuation and verifies `evalConstraints env cs == true` before returning `.sat`. -/
def solveLia (maxSteps : Nat) (cs : List LiaConstraint) : LiaResult :=
  let (tbl, refutedInterval) := propagateBoundsFuel cs [] maxSteps
  if refutedInterval then .unsat
  else
    let vars := collectVars cs
    let edges := buildDiffEdges cs
    let (negCycle, dists) := bellmanFordDiff maxSteps vars edges
    if negCycle then .unsat
    else
      -- Shift distances relative to virtual zero node `0` so `x_v = dist(v+1) - dist(0)`
      let d0 := getDist dists 0
      let bfEnv : Nat → Int := fun v => getDist dists (v + 1) - d0
      if evalConstraints bfEnv cs then
        .sat (vars.map (fun v => (v, bfEnv v)))
      else
        let ivEnv : Nat → Int := fun v =>
          match getOptBounds tbl v with
          | (some lo, _) => lo
          | (none, some hi) => hi
          | (none, none) => 0
        if evalConstraints ivEnv cs then
          .sat (vars.map (fun v => (v, ivEnv v)))
        else
          .unknownBudget

/-- Proves validity of `hyps → (u - v <= c)` by refuting `hyps ∧ (v - u <= -c - 1)`. -/
def proveDiffImplication (maxSteps : Nat) (hyps : List LiaConstraint) (u v : Nat) (c : Int) : Bool :=
  match solveLia maxSteps (.diff v u (-c - 1) :: hyps) with
  | .unsat => true
  | _ => false

-- ---- Certificate-Emitting Farkas / Negative-Cycle UNSAT Prover (`LiaAtom` → `LiaCert`) ----

def simplifyCoeffsAux (vars : List Nat) (cs : List (Nat × Int)) : List (Nat × Int) :=
  vars.filterMap (fun v =>
    let c := coeffOfVar v cs
    if c == 0 then none else some (v, c))

def dedupNats (xs : List Nat) : List Nat :=
  xs.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

def normalizeAtom (a : LiaAtom) : List (Nat × Int) × Int :=
  let vs := dedupNats (a.coeffs.map Prod.fst)
  (simplifyCoeffsAux vs a.coeffs, a.rhs)

def mkMultList (len : Nat) (entries : List (Nat × Nat)) : List Nat :=
  (List.range len).map (fun idx =>
    entries.foldl (fun acc (i, m) => if i == idx then acc + m else acc) 0)

/-- Scans normalized atoms for a direct constant contradiction `0 ≤ rhs` with `rhs < 0`. -/
def findZeroContradiction (len : Nat) (indexed : List (Nat × List (Nat × Int) × Int)) :
    Option LiaCert :=
  match indexed with
  | [] => none
  | (idx, cs, rhs) :: rest =>
    if cs.isEmpty && rhs < 0 then
      some { multipliers := mkMultList len [(idx, 1)] }
    else
      findZeroContradiction len rest

/-- Scans pairs of single-variable atoms `c1 * x_v ≤ b1` (`c1 > 0`) and `c2 * x_v ≤ b2` (`c2 < 0`)
    for an immediate 2-atom Farkas contradiction (`(-c2) * b1 + c1 * b2 < 0`). -/
def findSingleVarPairAux (len : Nat) (i : Nat) (v : Nat) (c1 b1 : Int) :
    List (Nat × List (Nat × Int) × Int) → Option LiaCert
  | [] => none
  | (j, cs2, b2) :: rest =>
    match cs2 with
    | [(v2, c2)] =>
      if v2 == v && c2 < 0 then
        let m1 := (-c2).toNat
        let m2 := c1.toNat
        if Int.ofNat m1 * b1 + Int.ofNat m2 * b2 < 0 then
          some { multipliers := mkMultList len [(i, m1), (j, m2)] }
        else
          findSingleVarPairAux len i v c1 b1 rest
      else
        findSingleVarPairAux len i v c1 b1 rest
    | [] | _ :: _ :: _ => findSingleVarPairAux len i v c1 b1 rest

def findSingleVarPair (len : Nat) (all : List (Nat × List (Nat × Int) × Int)) :
    List (Nat × List (Nat × Int) × Int) → Option LiaCert
  | [] => none
  | (i, cs1, b1) :: rest =>
    match cs1 with
    | [(v, c1)] =>
      if c1 > 0 then
        match findSingleVarPairAux len i v c1 b1 all with
        | some cert => some cert
        | none => findSingleVarPair len all rest
      else
        findSingleVarPair len all rest
    | [] | _ :: _ :: _ => findSingleVarPair len all rest

/-- Converts normalized 1-var (`±x_v ≤ c`) and 2-var unit-difference (`x_u - x_v ≤ c`) atoms into
    labeled directed graph edges `(src, dst, weight, atomIdx)` for Bellman-Ford cycle extraction. -/
private def buildAtomDiffEdges (indexed : List (Nat × List (Nat × Int) × Int)) :
    List (Nat × Nat × Int × Nat) :=
  indexed.flatMap fun (idx, cs, rhs) =>
    match cs with
    | [(v, 1)] => [(0, v + 1, rhs, idx)]
    | [(v, -1)] => [(v + 1, 0, rhs, idx)]
    | [(u, 1), (v, -1)] => [(v + 1, u + 1, rhs, idx)]
    | [(v, -1), (u, 1)] => [(v + 1, u + 1, rhs, idx)]
    | _ => []

private def getPred (preds : List (Nat × Nat × Nat)) (node : Nat) : Option (Nat × Nat) :=
  match preds.find? (fun (k, _, _) => k == node) with
  | some (_, src, atomIdx) => some (src, atomIdx)
  | none => none

private def setPred (preds : List (Nat × Nat × Nat)) (node src atomIdx : Nat) :
    List (Nat × Nat × Nat) :=
  (node, src, atomIdx) :: preds.filter (fun (k, _, _) => k != node)

private def relaxLabeledOnce (edges : List (Nat × Nat × Int × Nat))
    (dists : List (Nat × Int)) (preds : List (Nat × Nat × Nat)) :
    List (Nat × Int) × List (Nat × Nat × Nat) × Option Nat :=
  edges.foldl (fun (ds, ps, lastUpd) (src, dst, w, atomIdx) =>
    let dSrc := getDist ds src
    let dDst := getDist ds dst
    if dSrc + w < dDst then
      (setDist ds dst (dSrc + w), setPred ps dst src atomIdx, some dst)
    else
      (ds, ps, lastUpd)) (dists, preds, none)

private def walkPredSteps (preds : List (Nat × Nat × Nat)) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    match getPred preds cur with
    | some (prev, _) => walkPredSteps preds prev fuel
    | none => cur

private def collectCycleEdges (preds : List (Nat × Nat × Nat)) (start cur : Nat)
    (acc : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => acc
  | fuel + 1 =>
    match getPred preds cur with
    | none => acc
    | some (prev, atomIdx) =>
      let acc' := (atomIdx, 1) :: acc
      if prev == start then acc'
      else collectCycleEdges preds start prev acc' fuel

/-- Extracts a Farkas certificate from a negative cycle in difference-logic `LiaAtom`s. -/
private def findDiffNegCycleCert (maxSteps len : Nat) (atoms : List LiaAtom)
    (indexed : List (Nat × List (Nat × Int) × Int)) : Option LiaCert :=
  let edges := buildAtomDiffEdges indexed
  if edges.isEmpty then none
  else
    let vars := dedupNats (collectAtomVars atoms)
    let numNodes := vars.length + 1
    let iters := min maxSteps numNodes
    Id.run do
      let mut dists : List (Nat × Int) := (0, 0) :: vars.map (fun v => (v + 1, 0))
      let mut preds : List (Nat × Nat × Nat) := []
      let mut lastUpd : Option Nat := none
      for _ in [:iters] do
        let (d', p', u) := relaxLabeledOnce edges dists preds
        dists := d'
        preds := p'
        lastUpd := u
        if u.isNone then break
      match lastUpd with
      | none => pure none
      | some _ =>
        let (d2, p2, cycNode?) := relaxLabeledOnce edges dists preds
        let _ := d2
        match cycNode? with
        | none => pure none
        | some startNode =>
          let onCycle := walkPredSteps p2 startNode (numNodes + 1)
          let cycleEntries := collectCycleEdges p2 onCycle onCycle [] (numNodes + 2)
          pure (some { multipliers := mkMultList len cycleEntries })

/-- Certificate-emitting LIA UNSAT prover (`LiaAtom` → `Option LiaCert`).
    Every returned certificate is verified by Pure-Kernel `checkLiaFarkasCert` before return! -/
def proveLiaFarkasCert (maxSteps : Nat) (atoms : List LiaAtom) : Option LiaCert :=
  let len := atoms.length
  let indexed := atoms.zipIdx.map (fun (a, i) =>
    let (cs, rhs) := normalizeAtom a
    (i, cs, rhs))
  let cand? :=
    match findZeroContradiction len indexed with
    | some c => some c
    | none =>
      match findSingleVarPair len indexed indexed with
      | some c => some c
      | none => findDiffNegCycleCert maxSteps len atoms indexed
  match cand? with
  | none => none
  | some cert => if checkLiaFarkasCert atoms cert then some cert else none

end Wrela.Impl.Solver.Lia
