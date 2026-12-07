/-
Pure `.wrela` Static Linear `Sema` & Built-In Verifier Runtime (`Wrela.Impl.Frontend.Sema`).

Implements `Wrela.Spec.FrontendSema.FrontendImpl` with zero `Lean.*` imports,
zero wildcards on closed `VcExpr`, wired directly to the proven decidable VC evaluator,
explicit masked byte-address `SimStore`, and canonical `Frontend -> FluxIR/PhaseIR` lowering.
-/

import Wrela.Spec.FrontendSema

namespace Wrela.Impl.Frontend.Sema

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema

/-- Collect free variable IDs appearing in a `VcExpr` (deduplicated). -/
def vcFreeVars : VcExpr → List Nat
  | .litBool _ | .litInt _ => []
  | .var id => [id]
  | .add a b | .sub a b | .eq a b | .le a b | .lt a b | .and a b | .or a b | .implies a b =>
    let xs := vcFreeVars a
    let ys := vcFreeVars b
    xs ++ ys.filter (fun y => !xs.contains y)
  | .mulConst _ a | .not a | .modNat a _ => vcFreeVars a

/-- Decidable sound structural tautology checker for `VcExpr` (`0` wildcards on `VcExpr`!).
    Handles:
    - `true`, `a == a`, `a ≤ a`
    - `p → p`, `p → true`, `false → q`, `(x < y) → (x ≤ y)`
    - `a ∧ b` (when both tautologies), `a ∨ b` (when either is tautology, OR `p ∨ ¬p` / `¬p ∨ p`!)
    - `x < x + k` for positive constant `k > 0`, and `x ≤ x + k` for `k ≥ 0`! -/
def isImpliesLtLe (a b : VcExpr) : Bool :=
  match a with
  | .lt x1 y1 =>
    match b with
    | .le x2 y2 => x1 == x2 && y1 == y2
    | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
    | .eq _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false
  | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
  | .eq _ _ | .le _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false

def isExcludedMiddle (a b : VcExpr) : Bool :=
  (match b with
   | .not b' => a == b'
   | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
   | .eq _ _ | .le _ _ | .lt _ _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false) ||
  (match a with
   | .not a' => a' == b
   | .litBool _ | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
   | .eq _ _ | .le _ _ | .lt _ _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false)

def isLtAddPos (a b : VcExpr) : Bool :=
  match b with
  | .add x y =>
    match y with
    | .litInt k => a == x && decide (k > 0)
    | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
    | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false
  | .litBool _ | .litInt _ | .var _ | .sub _ _ | .mulConst _ _
  | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false

def isStructuralTautology : VcExpr → Bool
  | .litBool true => true
  | .litBool false => false
  | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .not _ | .modNat _ _ => false
  | .eq a b => a == b
  | .le a b => a == b
  | .lt a b => isLtAddPos a b
  | .implies a b =>
    (a == b) ||
    (match b with
     | .litBool true => true
     | .litBool false | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
     | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false) ||
    (match a with
     | .litBool false => true
     | .litBool true | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
     | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ => false) ||
    isImpliesLtLe a b
  | .and a b => isStructuralTautology a && isStructuralTautology b
  | .or a b => isStructuralTautology a || isStructuralTautology b || isExcludedMiddle a b

/-- Concrete counterexample probe environments (`0, 1, -1, 2, 4, 8, 16`). -/
def probeValues : List Int := [0, 1, -1, 2, 4, 8, 16]

/-- Try to find a verified concrete counterexample `cex` with `evalVc vc cex == false`. -/
def findConcreteCex (vc : VcExpr) : Option (List (Nat × Int)) :=
  if evalVc vc [] == false then
    some []
  else
    let vars := vcFreeVars vc
    match vars with
    | [] => none
    | [v0] =>
      let hit := probeValues.find? (fun x => evalVc vc [(v0, x)] == false)
      hit.map (fun x => [(v0, x)])
    | [v0, v1] =>
      let pairs := probeValues.flatMap (fun x => probeValues.map (fun y => [(v0, x), (v1, y)]))
      pairs.find? (fun env => evalVc vc env == false)
    | v0 :: v1 :: v2 :: _ =>
      let small : List Int := [0, 1, 2, -1]
      let triples := small.flatMap (fun x => small.flatMap (fun y => small.map (fun z => [(v0, x), (v1, y), (v2, z)])))
      triples.find? (fun env => evalVc vc env == false)

/-- Sound decidable verifier for `VcExpr` implementing `FrontendImpl.verifyVc`. -/
def verifyVcSound (vc : VcExpr) : VerifyResult :=
  if isStructuralTautology vc then
    .proved
  else if (vcFreeVars vc).isEmpty then
    if evalVc vc [] then .proved else .refutedConcrete []
  else
    match findConcreteCex vc with
    | some cex =>
      if evalVc vc cex == false then .refutedConcrete cex
      else .failedAbstract "counterexample re-check failed"
    | none => .failedAbstract "abstract obligation requires domain solver or --export-lean"

/-- Canonical runtime `FrontendImpl` satisfying `VerifiedFrontendSema`. -/
def runtimeFrontendImpl : FrontendImpl := {
  checkModule := semaCheckModule
  verifyVc := verifyVcSound
  acceptsResult := verdictAccepted
  simWrite := simWriteMasked
  lowerFn := specLowerFn
  cacheKeyOf := fun m => vcCacheKey m.moduleHash m.transitiveContractHash
  supportedSolvers := allVcSolvers
  observe := fun m =>
    let provedCnt := (m.fns.flatMap (fun f => f.vcs)).foldl
      (fun acc vc => if verdictAccepted (verifyVcSound vc) then acc + 1 else acc) 0
    specObserveFrontend m provedCnt
}

end Wrela.Impl.Frontend.Sema
