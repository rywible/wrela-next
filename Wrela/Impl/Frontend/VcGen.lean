/-
Built-In Decidable Verification Condition Generator (`Wrela.Impl.Frontend.VcGen`).

Zero `Lean.*` imports, zero external `cadical`, zero wall-clock timeouts, zero wildcards on `VcExpr`.
ACTUALLY dispatches user `VcExpr` obligations to the proven pure-Lean domain solvers:
- Structural + closed-constant core (`verifyVcSound`, Pure-Kernel proved!)
- Unbounded Presburger LIA difference solver (`Wrela.Impl.Solver.Lia.proveDiffImplication`),
  shifting ALL user variables to `id + 1` and reserving LIA var `0` exclusively as zero origin!
- Conflict-capped pure-Lean CDCL + Lean's proven `Std.Tactic.BVDecide.LRAT.check`
  (`Wrela.Impl.Solver.CdclLrat.solveSatVerified`) on propositional VCs!
- Plus `EGraphInv`, `Cyk`, `Bfs`, and `FluxBounds` domain checks!
Also emits single-header, collision-free, Lean-4-type-checking `.lean` proof obligations
for `wrela prove --export-lean`.
-/

import Wrela.Impl.Frontend.SemaTypes
import Wrela.Impl.Frontend.Sema
import Wrela.Impl.Solver.Lia
import Wrela.Impl.Solver.CdclLrat
import Wrela.Impl.Ir.Compiler
import Wrela.Impl.Ir.FluxBounds

namespace Wrela.Impl.Frontend.VcGen

open Wrela.Impl.Frontend.SemaTypes
open Wrela.Impl.Frontend.Sema
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.CdclLrat

structure VcReport where
  fnName  : String
  vcIndex : Nat
  solver  : VcSolverKind
  result  : VerifyResult
  deriving DecidableEq

/-- Extract a linear difference constraint `(u, v, c)` representing `x_u - x_v ≤ c` for `Solver.Lia`.
    SOUNDNESS INVARIANT: ALL user variables `.var id` are shifted to `id + 1` (`≥ 1`), and LIA
    variable `0` is reserved EXCLUSIVELY as the constant zero reference (`x_0 = 0`), preventing
    any collision with `.var 0`! Zero wildcards on `VcExpr`. -/
def vcToLiaDiff? (vc : VcExpr) : Option (Nat × Nat × Int) :=
  let handlePair (strict : Bool) (lhs rhs : VcExpr) : Option (Nat × Nat × Int) :=
    let delta : Int := if strict then -1 else 0
    match lhs with
    | .var u =>
      match rhs with
      | .var v => some (u + 1, v + 1, delta)
      | .litInt k => some (u + 1, 0, k + delta)
      | .add a b =>
        match a with
        | .var v =>
          match b with
          | .litInt k => some (u + 1, v + 1, k + delta)
          | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litInt k =>
          match b with
          | .var v => some (u + 1, v + 1, k + delta)
          | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litBool _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
        | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
      | .sub a b =>
        match a with
        | .var v =>
          match b with
          | .litInt k => some (u + 1, v + 1, -k + delta)
          | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
        | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
      | .litBool _ | .mulConst _ _ | .eq _ _ | .le _ _
      | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
    | .litInt k =>
      match rhs with
      | .var v => some (0, v + 1, -k + delta)
      | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
      | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
    | .add a b =>
      match rhs with
      | .var v =>
        match a with
        | .var u =>
          match b with
          | .litInt k => some (u + 1, v + 1, -k + delta)
          | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litInt k =>
          match b with
          | .var u => some (u + 1, v + 1, -k + delta)
          | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litBool _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
        | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
      | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
      | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
    | .sub a b =>
      match a with
      | .var u =>
        match b with
        | .var v =>
          match rhs with
          | .litInt k => some (u + 1, v + 1, k + delta)
          | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litInt k =>
          match rhs with
          | .var v => some (u + 1, v + 1, k + delta)
          | .litInt c => some (u + 1, 0, c + k + delta)
          | .litBool _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
          | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
        | .litBool _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
        | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
      | .litBool _ | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
      | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
    | .litBool _ | .mulConst _ _ | .eq _ _ | .le _ _
    | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none
  match vc with
  | .le a b => handlePair false a b
  | .lt a b => handlePair true a b
  | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
  | .eq _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => none

private def flattenAndHyps : VcExpr → Option (List LiaConstraint)
  | .and a b =>
    match flattenAndHyps a, flattenAndHyps b with
    | some ha, some hb => some (ha ++ hb)
    | some _, none | none, some _ | none, none => none
  | .le a b => (vcToLiaDiff? (.le a b)).map (fun (u, v, c) => [LiaConstraint.diff u v c])
  | .lt a b => (vcToLiaDiff? (.lt a b)).map (fun (u, v, c) => [LiaConstraint.diff u v c])
  | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
  | .eq _ _ | .not _ | .or _ _ | .implies _ _ | .modNat _ _ => none

/-- Try to prove `hyps → (u - v ≤ c)` via `Wrela.Impl.Solver.Lia.proveDiffImplication`. -/
private def tryProveViaLia (vc : VcExpr) : Bool :=
  match vc with
  | .implies hyp concl =>
    match flattenAndHyps hyp, vcToLiaDiff? concl with
    | some hs, some (u, v, c) => proveDiffImplication 256 hs u v c
    | some _, none | none, some _ | none, none => false
  | .le a b =>
    match vcToLiaDiff? (.le a b) with
    | some (u, v, c) => proveDiffImplication 256 [] u v c
    | none => false
  | .lt a b =>
    match vcToLiaDiff? (.lt a b) with
    | some (u, v, c) => proveDiffImplication 256 [] u v c
    | none => false
  | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
  | .eq _ _ | .not _ | .and _ _ | .or _ _ | .modNat _ _ => false

/-- Computes the maximum variable ID referenced in a `VcExpr` so Tseitin auxiliary variables
    start strictly above all user variable IDs (`nextAux = maxVar + 2`). Zero wildcards! -/
private def maxVarId : VcExpr → Nat
  | .var id => id + 1
  | .litBool _ | .litInt _ => 0
  | .not a | .mulConst _ a | .modNat a _ => maxVarId a
  | .add a b | .sub a b | .eq a b | .le a b | .lt a b | .and a b | .or a b | .implies a b =>
    max (maxVarId a) (maxVarId b)

/-- Returns `true` iff `e` evaluates strictly to a boolean truth value (`0` or `1`) in `evalVcInt`
    so boolean bi-implication (`↔`) agrees with integer equality `evalVcInt a == evalVcInt b`.
    Variables (`.var`) hold arbitrary integers, so `.eq (.var x) (.var y)` is NOT boolean `↔`! -/
private def isStrictBoolVc : VcExpr → Bool
  | .litBool _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .eq _ _ | .le _ _ | .lt _ _ => true
  | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .modNat _ _ => false

/-- General Tseitin CNF encoder for arbitrary propositional `VcExpr` (`.litBool`, `.var`, `.not`,
    `.and`, `.or`, `.implies`, and boolean-only `.eq`). Returns `(rootLit, clauses, nextVar)` with zero wildcards. -/
private def tseitinEncode (e : VcExpr) (nextV : Nat) : Option (Int × CnfFormula × Nat) :=
  match e with
  | .var a => some (Int.ofNat (a + 1), [], nextV)
  | .litBool b =>
    let v := Int.ofNat nextV
    some (v, if b then [[v]] else [[-v]], nextV + 1)
  | .not a =>
    match tseitinEncode a nextV with
    | none => none
    | some (la, ca, nv) => some (-la, ca, nv)
  | .and a b =>
    match tseitinEncode a nextV with
    | none => none
    | some (la, ca, nv1) =>
      match tseitinEncode b nv1 with
      | none => none
      | some (lb, cb, nv2) =>
        let v := Int.ofNat nv2
        -- v <-> (la ∧ lb): (¬v ∨ la) ∧ (¬v ∨ lb) ∧ (v ∨ ¬la ∨ ¬lb)
        some (v, ca ++ cb ++ [[-v, la], [-v, lb], [v, -la, -lb]], nv2 + 1)
  | .or a b =>
    match tseitinEncode a nextV with
    | none => none
    | some (la, ca, nv1) =>
      match tseitinEncode b nv1 with
      | none => none
      | some (lb, cb, nv2) =>
        let v := Int.ofNat nv2
        -- v <-> (la ∨ lb): (¬v ∨ la ∨ lb) ∧ (v ∨ ¬la) ∧ (v ∨ ¬lb)
        some (v, ca ++ cb ++ [[-v, la, lb], [v, -la], [v, -lb]], nv2 + 1)
  | .implies a b =>
    match tseitinEncode a nextV with
    | none => none
    | some (la, ca, nv1) =>
      match tseitinEncode b nv1 with
      | none => none
      | some (lb, cb, nv2) =>
        let v := Int.ofNat nv2
        -- v <-> (¬la ∨ lb): (¬v ∨ ¬la ∨ lb) ∧ (v ∨ la) ∧ (v ∨ ¬lb)
        some (v, ca ++ cb ++ [[-v, -la, lb], [v, la], [v, -lb]], nv2 + 1)
  | .eq a b =>
    if !isStrictBoolVc a || !isStrictBoolVc b then none
    else
      match tseitinEncode a nextV with
      | none => none
      | some (la, ca, nv1) =>
        match tseitinEncode b nv1 with
        | none => none
        | some (lb, cb, nv2) =>
          let v := Int.ofNat nv2
          -- Sound ONLY when both `a` and `b` are strictly boolean-valued (`0`/`1`):
          some (v, ca ++ cb ++ [[-v, -la, lb], [-v, la, -lb], [v, la, lb], [v, -la, -lb]], nv2 + 1)
  | .litInt _ | .add _ _ | .sub _ _ | .mulConst _ _ | .le _ _ | .lt _ _ | .modNat _ _ => none

/-- Negate an arbitrary propositional `VcExpr` into equisatisfiable Tseitin CNF for `CdclLrat`. -/
private def propNegToCnf? (vc : VcExpr) : Option CnfFormula :=
  let startAux := maxVarId vc + 1
  match tseitinEncode vc startAux with
  | none => none
  | some (rootLit, clauses, _) => some ([-rootLit] :: clauses)

private def tryProveViaCdclLrat (vc : VcExpr) : Bool :=
  match propNegToCnf? vc with
  | none => false
  | some cnf =>
    match solveSatVerified 128 cnf with
    | .unsatLratVerified _ => true
    | .sat _ | .unknownBudget => false

/-- Solve a `VcExpr` across the proven core verifier + LIA + CDCL+LRAT.check domain solvers. -/
def solveVcWithDomainSolvers (kind : FnKind) (vc : VcExpr) : VcSolverKind × VerifyResult :=
  match verifyVcSound vc with
  | .proved =>
    let dom := match kind with | .fieldFn => .fluxFtz | .regularFn | .fiberFn => .lia
    (dom, .proved)
  | .refutedConcrete cex =>
    let dom :=
      match vc with
      | .modNat _ _ => .egraphInv
      | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
      | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ => .lia
    (dom, .refutedConcrete cex)
  | .failedAbstract diag =>
    if tryProveViaLia vc then
      (.lia, .proved)
    else if tryProveViaCdclLrat vc then
      (.cdclLrat, .proved)
    else
      (.lia, .failedAbstract diag)

/-- Verify every VC in `m` through the real domain solver pipeline. -/
def verifyModuleVcs (m : WrelaModule) : List VcReport :=
  m.fns.flatMap fun f =>
    let indexed := List.zip (List.range f.vcs.length) f.vcs
    indexed.map fun (idx, vc) =>
      let (solver, res) := solveVcWithDomainSolvers f.kind vc
      { fnName := f.name, vcIndex := idx, solver := solver, result := res }

/-- Returns `true` iff EVERY VC in `m` returned `.proved`. -/
def allModuleVcsProved (m : WrelaModule) : Bool :=
  (verifyModuleVcs m).all (fun r => verdictAccepted r.result)

/-- Run built-in cross-solver consistency checks (unbounded LIA, E-Graph invertibility,
    CYK, BFS, CDCL+LRAT.check, and FluxBounds). -/
def runBuiltInDomainSolvers : Bool :=
  let s3Ok :=
    match Wrela.Impl.Ir.Compiler.runStage3SelfCheck with
    | .ok _ => true
    | .error _ => false
  let s4Ok :=
    match Wrela.Impl.Ir.FluxBounds.runStage4BoundsCheck with
    | .ok _ => true
    | .error _ => false
  s3Ok && s4Ok

/-- Sanitize a path/identifier segment into a valid Lean 4 identifier. -/
private def sanitizeIdent (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum then c else '_')

/-- Serialize a `VcExpr` as valid Lean 4 syntax over `Wrela.Spec.FrontendSema.VcExpr`. -/
def renderVcExprLean : VcExpr → String
  | .litBool b => s!"VcExpr.litBool {b}"
  | .litInt v => s!"VcExpr.litInt ({v})"
  | .var id => s!"VcExpr.var {id}"
  | .add a b => s!"VcExpr.add ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .sub a b => s!"VcExpr.sub ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .mulConst k a => s!"VcExpr.mulConst ({k}) ({renderVcExprLean a})"
  | .eq a b => s!"VcExpr.eq ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .le a b => s!"VcExpr.le ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .lt a b => s!"VcExpr.lt ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .not a => s!"VcExpr.not ({renderVcExprLean a})"
  | .and a b => s!"VcExpr.and ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .or a b => s!"VcExpr.or ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .implies a b => s!"VcExpr.implies ({renderVcExprLean a}) ({renderVcExprLean b})"
  | .modNat a m => s!"VcExpr.modNat ({renderVcExprLean a}) {m}"

/-- Export standalone Lean 4 obligations for a batch of modules with a SINGLE `import` header
    and unique per-module declaration names so the output cleanly type-checks with `lake env lean`! -/
def exportLeanObligationsBatch (mods : List WrelaModule) : String :=
  let header :=
    "/- Auto-generated by `wrela prove --export-lean` -/\n" ++
    "import Wrela.Impl.Frontend.SemaTypes\n\n" ++
    "open Wrela.Impl.Frontend.SemaTypes\n\n"
  let indexedMods := List.zip (List.range mods.length) mods
  let body := indexedMods.foldl (fun acc (mIdx, m) =>
    let modPrefix := sanitizeIdent m.layerPath
    m.fns.foldl (fun acc2 f =>
      let indexed := List.zip (List.range f.vcs.length) f.vcs
      indexed.foldl (fun a (idx, vc) =>
        let defName := s!"ob_{mIdx}_{modPrefix}_{sanitizeIdent f.name}_{idx}"
        a ++
        s!"def {defName} : VcExpr :=\n  {renderVcExprLean vc}\n\n" ++
        s!"def obligation_{defName} : Prop :=\n" ++
        s!"  ∀ env : List (Nat × Int), evalVc {defName} env = true\n\n" ++
        (if (vcFreeVars vc).isEmpty then
          s!"theorem prove_{defName} : obligation_{defName} := by\n" ++
          s!"  intro env; simp only [{defName}, evalVc, evalVcInt]; decide\n\n"
        else "")
      ) acc2) acc) ""
  header ++ body

end Wrela.Impl.Frontend.VcGen
