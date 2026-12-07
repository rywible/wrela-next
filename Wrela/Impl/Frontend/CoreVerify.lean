/-
Stage B Production Verifier: Symbolic Abstract Interpreter + Farkas LIA / E-Graph / LRAT-RUP
Certificate Verifier for `WrelaCore` (`Wrela.Impl.Frontend.CoreVerify`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero `panic!`,
zero wildcards on closed enums (`CoreExpr`, `CoreStmt`, `CoreBinOp`, `CoreUnOp`, `CoreTy`, `FnKind`).

Chains directly onto Stage A's `WrelaCore` AST (`Wrela.Spec.Grammar`) and Stage B's formal
operational semantics (`Wrela.Spec.CoreSemantics`):
1. Static Sema + Region/Fiber/Field call-graph safety (`checkCoreProgSema`).
2. Certified Farkas LIA interval comparison & unreachability discharge (`proveLiaFarkasCert`).
3. Lockstep typed interval + boolean-refinement abstract interpretation over `CoreExpr`/`CoreStmt`,
   including short-circuiting `&&`/`||`/`==>`, signed 64-bit overflow & div/rem checking,
   lexical block scoping, inductive `while` loop invariants + integer termination variants,
   and interprocedural / recursive `decreases` verification via stratified call-graph ranks.
4. `runtimeCoreVerifierImpl : CoreVerifierImpl` wired directly to `Wrela.Proof.CoreSemantics`
   and `wrela core-verify <file.wrela>`.
-/

import Wrela.Spec.CoreSemantics
import Wrela.Impl.Solver.Lia
import Wrela.Impl.Solver.EGraphInv
import Wrela.Impl.Solver.CdclLrat

namespace Wrela.Impl.Frontend.CoreVerify

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.EGraphInv
open Wrela.Impl.Solver.CdclLrat

-- ---- 1. Typed Abstract Domain (`AbsVal`, `AbsEnv`) & Certified LIA Comparisons ----

/-- Typed abstract value:
    - `aInt lo hi`: signed 64-bit integer in `[lo, hi]` (`i64Min ≤ lo ≤ hi ≤ i64Max`),
    - `aF32`: IEEE-754 `f32`,
    - `aBool (some b)`: statically known boolean `b`,
    - `aBool none`: arbitrary boolean. -/
inductive AbsVal where
  | aInt  (lo hi : Int)
  | aF32
  | aBool (b? : Option Bool)
  deriving DecidableEq, BEq

abbrev AbsEnv := List (String × AbsVal)

def absValWellFormed : AbsVal → Bool
  | .aInt lo hi => inI64Range lo && inI64Range hi && decide (lo ≤ hi)
  | .aF32       => true
  | .aBool _    => true

def tyOfAbsVal : AbsVal → CoreTy
  | .aInt _ _ => .tyI64
  | .aF32     => .tyF32
  | .aBool _  => .tyBool

def absValOfTy : CoreTy → AbsVal
  | .tyI64  => .aInt i64Min i64Max
  | .tyF32  => .aF32
  | .tyBool => .aBool none

def absEnvLookup : AbsEnv → String → Option AbsVal
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else absEnvLookup rest nm

def absEnvUpdate : AbsEnv → String → AbsVal → Option AbsEnv
  | [], _, _ => none
  | (k, v) :: rest, nm, newV =>
    if k == nm then some ((k, newV) :: rest)
    else
      match absEnvUpdate rest nm newV with
      | some rest' => some ((k, v) :: rest')
      | none => none

def absEnvRestore (outerLen : Nat) (aenv' : AbsEnv) : AbsEnv :=
  aenv'.drop (aenv'.length - outerLen)

def absValLe : AbsVal → AbsVal → Bool
  | .aInt l1 h1, .aInt l2 h2 => decide (l2 ≤ l1 ∧ h1 ≤ h2)
  | .aF32, .aF32 => true
  | .aBool b1, .aBool b2 =>
    match b1, b2 with
    | _, none => true
    | some x, some y => x == y
    | none, some _ => false
  | .aInt _ _, .aF32 | .aInt _ _, .aBool _
  | .aF32, .aInt _ _ | .aF32, .aBool _
  | .aBool _, .aInt _ _ | .aBool _, .aF32 => false

def absEnvLe : AbsEnv → AbsEnv → Bool
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => k1 == k2 && absValLe v1 v2 && absEnvLe r1 r2
  | [], _ :: _ => false
  | _ :: _, [] => false

def absValJoin : AbsVal → AbsVal → Option AbsVal
  | .aInt l1 h1, .aInt l2 h2 => some (.aInt (min l1 l2) (max h1 h2))
  | .aF32, .aF32 => some .aF32
  | .aBool b1, .aBool b2 =>
    if b1 == b2 then some (.aBool b1) else some (.aBool none)
  | .aInt _ _, .aF32 | .aInt _ _, .aBool _
  | .aF32, .aInt _ _ | .aF32, .aBool _
  | .aBool _, .aInt _ _ | .aBool _, .aF32 => none

def absEnvJoin : AbsEnv → AbsEnv → Option AbsEnv
  | [], [] => some []
  | (k1, v1) :: r1, (k2, v2) :: r2 =>
    if k1 == k2 then
      match absValJoin v1 v2, absEnvJoin r1 r2 with
      | some v', some r' => some ((k1, v') :: r')
      | some _, none | none, some _ | none, none => none
    else none
  | [], _ :: _ => none
  | _ :: _, [] => none

/-- Certified strict inequality `a < b` discharged by `proveLiaFarkasCert`
    refuting `x_0 ≤ a ∧ -x_0 ≤ -b` (`a < b ↔ b > a`). -/
def liaCertLt (a b : Int) : Bool :=
  (proveLiaFarkasCert 16
    [{ coeffs := [(0, 1)], rhs := a }, { coeffs := [(0, -1)], rhs := -b }]).isSome

/-- Certified inequality `a ≤ b` discharged by `proveLiaFarkasCert` (`a < b + 1`). -/
def liaCertLe (a b : Int) : Bool :=
  liaCertLt a (b + 1)

-- ---- 2. Symbolic Boolean Condition Refinement (`refineEnvBool`) ----

inductive RefineRes where
  | reachable   (aenv : AbsEnv)
  | unreachable
  deriving DecidableEq

def tightenIntVar (aenv : AbsEnv) (nm : String) (newLo newHi : Int) : RefineRes :=
  match absEnvLookup aenv nm with
  | some (.aInt lo hi) =>
    let lo' := max lo newLo
    let hi' := min hi newHi
    if liaCertLt hi' lo' then .unreachable
    else if inI64Range lo' && inI64Range hi' && decide (lo' ≤ hi') then
      match absEnvUpdate aenv nm (.aInt lo' hi') with
      | some aenv' => .reachable aenv'
      | none => .reachable aenv
    else .reachable aenv
  | some .aF32 | some (.aBool _) | none => .reachable aenv

def tightenNeIntVar (aenv : AbsEnv) (nm : String) (c : Int) : RefineRes :=
  match absEnvLookup aenv nm with
  | some (.aInt lo hi) =>
    if lo == c && hi == c then .unreachable
    else if lo == c then tightenIntVar aenv nm (c + 1) hi
    else if hi == c then tightenIntVar aenv nm lo (c - 1)
    else .reachable aenv
  | some .aF32 | some (.aBool _) | none => .reachable aenv

def flipRelOp : CoreBinOp → CoreBinOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor
  | .and => .and
  | .or => .or
  | .implies => .implies

def swapRelOp : CoreBinOp → CoreBinOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor
  | .and => .and
  | .or => .or
  | .implies => .implies

def refineVarCmpConst (aenv : AbsEnv) (nm : String) (op : CoreBinOp) (c : Int) : RefineRes :=
  if !inI64Range c then .reachable aenv
  else
    match op with
    | .eq => tightenIntVar aenv nm c c
    | .ne => tightenNeIntVar aenv nm c
    | .lt => tightenIntVar aenv nm i64Min (c - 1)
    | .le => tightenIntVar aenv nm i64Min c
    | .gt => tightenIntVar aenv nm (c + 1) i64Max
    | .ge => tightenIntVar aenv nm c i64Max
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
    | .and | .or | .implies => .reachable aenv

def refineVarCmpVar (aenv : AbsEnv) (nm1 nm2 : String) (op : CoreBinOp) : RefineRes :=
  match absEnvLookup aenv nm1 with
  | none => .reachable aenv
  | some .aF32 => .reachable aenv
  | some (.aBool _) => .reachable aenv
  | some (.aInt l1 h1) =>
    match absEnvLookup aenv nm2 with
    | none => .reachable aenv
    | some .aF32 => .reachable aenv
    | some (.aBool _) => .reachable aenv
    | some (.aInt l2 h2) =>
      match op with
      | .eq =>
        match tightenIntVar aenv nm1 l2 h2 with
        | .unreachable => .unreachable
        | .reachable a1 => tightenIntVar a1 nm2 l1 h1
      | .lt =>
        match tightenIntVar aenv nm1 l1 (h2 - 1) with
        | .unreachable => .unreachable
        | .reachable a1 => tightenIntVar a1 nm2 (l1 + 1) h2
      | .le =>
        match tightenIntVar aenv nm1 l1 h2 with
        | .unreachable => .unreachable
        | .reachable a1 => tightenIntVar a1 nm2 l1 h2
      | .gt =>
        match tightenIntVar aenv nm1 (l2 + 1) h1 with
        | .unreachable => .unreachable
        | .reachable a1 => tightenIntVar a1 nm2 l2 (h1 - 1)
      | .ge =>
        match tightenIntVar aenv nm1 l2 h1 with
        | .unreachable => .unreachable
        | .reachable a1 => tightenIntVar a1 nm2 l2 h1
      | .ne | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
      | .and | .or | .implies => .reachable aenv

def refineCmpTrue (aenv : AbsEnv) (op : CoreBinOp) (l r : CoreExpr) : RefineRes :=
  match l with
  | .var nm1 =>
    match r with
    | .litInt c => refineVarCmpConst aenv nm1 op c
    | .var nm2 => refineVarCmpVar aenv nm1 nm2 op
    | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => .reachable aenv
  | .litInt c =>
    match r with
    | .var nm2 => refineVarCmpConst aenv nm2 (swapRelOp op) c
    | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => .reachable aenv
  | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => .reachable aenv

/-- Refines `aenv` assuming `e` evaluates cleanly to `.vBool want` (sound even without checking
    that `e` is non-trapping; returns `.unreachable` only when Farkas LIA refutes feasibility). -/
def refineEnvBool (aenv : AbsEnv) (e : CoreExpr) (want : Bool) : RefineRes :=
  match e with
  | .litBool b => if b == want then .reachable aenv else .unreachable
  | .litInt _ => .reachable aenv
  | .var nm =>
    match absEnvLookup aenv nm with
    | some (.aBool (some b)) => if b == want then .reachable aenv else .unreachable
    | some (.aBool none) =>
      match absEnvUpdate aenv nm (.aBool (some want)) with
      | some aenv' => .reachable aenv'
      | none => .reachable aenv
    | some (.aInt _ _) | some .aF32 | none => .reachable aenv
  | .unOp op arg =>
    match op with
    | .not => refineEnvBool aenv arg (!want)
    | .neg => .reachable aenv
  | .binOp op l r =>
    match op with
    | .and =>
      if want then
        match refineEnvBool aenv l true with
        | .unreachable => .unreachable
        | .reachable a1 => refineEnvBool a1 r true
      else .reachable aenv
    | .or =>
      if !want then
        match refineEnvBool aenv l false with
        | .unreachable => .unreachable
        | .reachable a1 => refineEnvBool a1 r false
      else .reachable aenv
    | .implies =>
      if !want then
        match refineEnvBool aenv l true with
        | .unreachable => .unreachable
        | .reachable a1 => refineEnvBool a1 r false
      else .reachable aenv
    | .eq | .ne | .lt | .le | .gt | .ge =>
      let effOp := if want then op else flipRelOp op
      refineCmpTrue aenv effOp l r
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor =>
      .reachable aenv
  | .call _ _ => .reachable aenv

-- ---- 3. Relational Offset & Variable Modification Analysis (Loops & Recursion) ----

/-- Returns `some d` if `e` evaluates to `env[base] + d` (whenever `e` evaluates cleanly to `.vInt`). -/
def exprRelOffset (base : String) : CoreExpr → Option Int
  | .var nm => if nm == base then some 0 else none
  | .litInt _ => none
  | .litBool _ => none
  | .unOp _ _ => none
  | .call _ _ => none
  | .binOp op l r =>
    match op with
    | .add =>
      match r with
      | .litInt c =>
        match exprRelOffset base l with
        | some d => some (d + c)
        | none => none
      | .litBool _ | .var _ | .unOp _ _ | .binOp _ _ _ | .call _ _ =>
        match l with
        | .litInt c =>
          match exprRelOffset base r with
          | some d => some (c + d)
          | none => none
        | .litBool _ | .var _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none
    | .sub =>
      match r with
      | .litInt c =>
        match exprRelOffset base l with
        | some d => some (d - c)
        | none => none
      | .litBool _ | .var _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none
    | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
    | .eq | .ne | .lt | .le | .gt | .ge | .and | .or | .implies => none

mutual
/-- Returns `true` if `s` contains any `letBind nm` or `assign nm`. -/
def stmtModifiesVar (nm : String) : CoreStmt → Bool
  | .letBind v _ => v == nm
  | .assign v _ => v == nm
  | .ifStmt _ tb eb => stmtsModifyVar nm tb || stmtsModifyVar nm eb
  | .whileStmt _ _ b => stmtsModifyVar nm b
  | .ret _ => false

def stmtsModifyVar (nm : String) : List CoreStmt → Bool
  | [] => false
  | s :: rest => stmtModifiesVar nm s || stmtsModifyVar nm rest
end

/-- Abstract delta of `env[base] - base_entry` for proving strict `while` loop termination.
    - `dead`: control returned (never continues to next iteration),
    - `exact d`: `env[base] = base_entry + d` (and `base` has not been shadowed),
    - `unknown`: cannot establish strict monotonic change. -/
inductive LoopDelta where
  | dead
  | exact (d : Int)
  | unknown
  deriving DecidableEq

def combineBranchDelta (decr : Bool) : LoopDelta → LoopDelta → LoopDelta
  | .dead, x => x
  | x, .dead => x
  | .exact d1, .exact d2 =>
    if decr then .exact (max d1 d2) else .exact (min d1 d2)
  | .exact _, .unknown | .unknown, .exact _ | .unknown, .unknown => .unknown

mutual
/-- Tracks strict monotonic change of `base` across a statement (never shadowing `base`). -/
def stmtTrackDelta (base : String) (decr : Bool) (cur : LoopDelta) : CoreStmt → LoopDelta
  | .letBind nm _ => if nm == base then .unknown else cur
  | .assign nm rhs =>
    if nm != base then cur
    else
      match cur with
      | .dead => .dead
      | .unknown => .unknown
      | .exact d0 =>
        match exprRelOffset base rhs with
        | some d1 => .exact (d0 + d1)
        | none => .unknown
  | .ifStmt _ tb eb =>
    let d1 := stmtsTrackDelta base decr cur tb
    let d2 := stmtsTrackDelta base decr cur eb
    combineBranchDelta decr d1 d2
  | .whileStmt _ _ b =>
    if stmtsModifyVar base b then .unknown else cur
  | .ret _ => .dead

def stmtsTrackDelta (base : String) (decr : Bool) (cur : LoopDelta) : List CoreStmt → LoopDelta
  | [] => cur
  | s :: rest =>
    match cur with
    | .dead => .dead
    | .exact _ | .unknown =>
      let cur' := stmtTrackDelta base decr cur s
      stmtsTrackDelta base decr cur' rest
end

def stmtsStrictlyProgressVar (base : String) (decr : Bool) (body : List CoreStmt) : Bool :=
  match stmtsTrackDelta base decr (.exact 0) body with
  | .dead => true
  | .exact d => if decr then decide (d < 0) else decide (d > 0)
  | .unknown => false

/-- Searches `loopAenv` for a live (unshadowed) integer variable `v` with strict monotonic progress in `body`. -/
def findLoopVariantAux (fullAenv : AbsEnv) (body : List CoreStmt) : AbsEnv → Option (String × Bool)
  | [] => none
  | (nm, _) :: rest =>
    match absEnvLookup fullAenv nm with
    | some (.aInt _ _) =>
      if stmtsStrictlyProgressVar nm true body then some (nm, true)
      else if stmtsStrictlyProgressVar nm false body then some (nm, false)
      else findLoopVariantAux fullAenv body rest
    | some .aF32 | some (.aBool _) | none => findLoopVariantAux fullAenv body rest

def findLoopVariant (loopAenv : AbsEnv) (body : List CoreStmt) : Option (String × Bool) :=
  findLoopVariantAux loopAenv body loopAenv

-- ---- 4. Stratified Call-Graph Ranks & Modular Function Return Summaries ----

def rankOf (ranks : List (String × Nat)) (nm : String) : Nat :=
  match ranks.find? (fun (k, _) => k == nm) with
  | some (_, r) => r
  | none => 0

def setRank (ranks : List (String × Nat)) (nm : String) (r : Nat) : List (String × Nat) :=
  (nm, r) :: ranks.filter (fun (k, _) => k != nm)

def relaxRanksOnce (prog : WrelaCore) (ranks : List (String × Nat)) : List (String × Nat) :=
  prog.fns.foldl (fun acc fn =>
    let curR := rankOf acc fn.name
    let callees := fnAllCalls fn
    let newR := callees.foldl (fun best callee =>
      if !canReachFn prog callee fn.name then
        max best (rankOf acc callee + 1)
      else
        max best (rankOf acc callee)) curR
    if newR > curR then setRank acc fn.name newR else acc) ranks

def relaxRanksFuel (prog : WrelaCore) (ranks : List (String × Nat)) : Nat → List (String × Nat)
  | 0 => ranks
  | fuel + 1 => relaxRanksFuel prog (relaxRanksOnce prog ranks) fuel

/-- Deterministic topological stratification: whenever `f` calls `g` and `g` cannot reach `f`,
    `rank(g) < rank(f)`. Mutually/directly recursive SCCs share a rank and require `decreases`. -/
def computeFnRanks (prog : WrelaCore) : List (String × Nat) :=
  let init := prog.fns.map (fun f => (f.name, 0))
  relaxRanksFuel prog init (prog.fns.length + 1)

def initialParamAenv (fn : CoreFnDecl) : AbsEnv :=
  fn.params.map (fun p => (p.name, absValOfTy p.ty))

/-- Sound abstract return value derived solely from `fn.retTy` and `fn.ensuresClause`. -/
def fnRetAbs (fn : CoreFnDecl) : AbsVal :=
  let base := absValOfTy fn.retTy
  match fn.ensuresClause with
  | none => base
  | some ens =>
    let aenv0 := ("result", base) :: initialParamAenv fn
    match refineEnvBool aenv0 ens true with
    | .unreachable => base
    | .reachable aenv1 =>
      match absEnvLookup aenv1 "result" with
      | some av => if absValWellFormed av && tyOfAbsVal av == fn.retTy then av else base
      | none => base

-- ---- 5. Abstract Expression & Statement Evaluator (Total, Certified, Zero Wildcards) ----

structure VerifyCtx where
  prog         : WrelaCore
  ranks        : List (String × Nat)
  callerRank   : Nat
  callerDec?   : Option CoreExpr
  callerDecVar : Option String
  inClause     : Bool

def absEvalUnOp (op : CoreUnOp) (av : AbsVal) : Option AbsVal :=
  match op with
  | .neg =>
    match av with
    | .aInt lo hi =>
      if inI64Range (-hi) && inI64Range (-lo) && decide (-hi ≤ -lo) then
        some (.aInt (-hi) (-lo))
      else none
    | .aF32 => some .aF32
    | .aBool _ => none
  | .not =>
    match av with
    | .aBool (some b) => some (.aBool (some (!b)))
    | .aBool none     => some (.aBool none)
    | .aInt _ _ | .aF32 => none

def absEvalBinOp (op : CoreBinOp) (lv rv : AbsVal) : Option AbsVal :=
  match op with
  | .add =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      let lo := l1 + l2
      let hi := h1 + h2
      if inI64Range lo && inI64Range hi && decide (lo ≤ hi) then some (.aInt lo hi) else none
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .sub =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      let lo := l1 - h2
      let hi := h1 - l2
      if inI64Range lo && inI64Range hi && decide (lo ≤ hi) then some (.aInt lo hi) else none
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .mul =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      let p1 := l1 * l2
      let p2 := l1 * h2
      let p3 := h1 * l2
      let p4 := h1 * h2
      let lo := min p1 (min p2 (min p3 p4))
      let hi := max p1 (max p2 (max p3 p4))
      if inI64Range lo && inI64Range hi && decide (lo ≤ hi) then some (.aInt lo hi) else none
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .div =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLt 0 l2 then
        let lo := min l1 0
        let hi := max h1 0
        if inI64Range lo && inI64Range hi && decide (lo ≤ hi) then some (.aInt lo hi) else none
      else if liaCertLt h2 0 && decide (i64Min < l1) then
        some (.aInt i64Min i64Max)
      else none
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .rem =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLt 0 l2 || liaCertLt h2 0 then
        let lo := min l1 0
        let hi := max h1 0
        if inI64Range lo && inI64Range hi && decide (lo ≤ hi) then some (.aInt lo hi) else none
      else none
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .bitAnd | .bitOr | .bitXor =>
    match lv, rv with
    | .aInt _ _, .aInt _ _ => some (.aInt i64Min i64Max)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .eq =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if l1 == h1 && l2 == h2 && l1 == l2 then some (.aBool (some true))
      else if liaCertLt h1 l2 || liaCertLt h2 l1 then some (.aBool (some false))
      else some (.aBool none)
    | .aF32, .aF32 => some (.aBool none)
    | .aBool b1, .aBool b2 =>
      match b1, b2 with
      | some x, some y => some (.aBool (some (x == y)))
      | some _, none | none, some _ | none, none => some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 => none
  | .ne =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if l1 == h1 && l2 == h2 && l1 == l2 then some (.aBool (some false))
      else if liaCertLt h1 l2 || liaCertLt h2 l1 then some (.aBool (some true))
      else some (.aBool none)
    | .aF32, .aF32 => some (.aBool none)
    | .aBool b1, .aBool b2 =>
      match b1, b2 with
      | some x, some y => some (.aBool (some (x != y)))
      | some _, none | none, some _ | none, none => some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 => none
  | .lt =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLt h1 l2 then some (.aBool (some true))
      else if liaCertLe h2 l1 then some (.aBool (some false))
      else some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .le =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLe h1 l2 then some (.aBool (some true))
      else if liaCertLt h2 l1 then some (.aBool (some false))
      else some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .gt =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLt h2 l1 then some (.aBool (some true))
      else if liaCertLe h1 l2 then some (.aBool (some false))
      else some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .ge =>
    match lv, rv with
    | .aInt l1 h1, .aInt l2 h2 =>
      if liaCertLe h2 l1 then some (.aBool (some true))
      else if liaCertLt h1 l2 then some (.aBool (some false))
      else some (.aBool none)
    | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 | .aBool _, .aBool _ => none
  | .and =>
    match lv, rv with
    | .aBool b1, .aBool b2 =>
      match b1, b2 with
      | some false, _ => some (.aBool (some false))
      | _, some false => some (.aBool (some false))
      | some true, some true => some (.aBool (some true))
      | some true, none | none, some true | none, none => some (.aBool none)
    | .aInt _ _, .aInt _ _ | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 => none
  | .or =>
    match lv, rv with
    | .aBool b1, .aBool b2 =>
      match b1, b2 with
      | some true, _ => some (.aBool (some true))
      | _, some true => some (.aBool (some true))
      | some false, some false => some (.aBool (some false))
      | some false, none | none, some false | none, none => some (.aBool none)
    | .aInt _ _, .aInt _ _ | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 => none
  | .implies =>
    match lv, rv with
    | .aBool b1, .aBool b2 =>
      match b1, b2 with
      | some false, _ => some (.aBool (some true))
      | _, some true => some (.aBool (some true))
      | some true, some false => some (.aBool (some false))
      | some true, none | none, some false | none, none => some (.aBool none)
    | .aInt _ _, .aInt _ _ | .aInt _ _, .aF32 | .aInt _ _, .aBool _
    | .aF32, .aInt _ _ | .aF32, .aF32 | .aF32, .aBool _
    | .aBool _, .aInt _ _ | .aBool _, .aF32 => none

def bindParamAenv : List CoreParam → List AbsVal → Option AbsEnv
  | [], [] => some []
  | p :: ps, v :: vs =>
    if tyOfAbsVal v == p.ty && absValWellFormed v then
      match bindParamAenv ps vs with
      | some rest => some ((p.name, v) :: rest)
      | none => none
    else none
  | [], _ :: _ => none
  | _ :: _, [] => none

def lookupArgForParam : List CoreParam → List CoreExpr → String → Option CoreExpr
  | [], _, _ => none
  | _, [], _ => none
  | p :: ps, a :: as, nm => if p.name == nm then some a else lookupArgForParam ps as nm

/-- Evaluates a contract/clause expression purely inside a bounded call depth `d`
    (used for checking `callee.requiresClause` at call sites without mutual recursion on `prog`). -/
def absEvalClauseExpr (ctx : VerifyCtx) (aenv : AbsEnv) : Nat → CoreExpr → Option AbsVal
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .litInt n => if inI64Range n then some (.aInt n n) else none
    | .litBool b => some (.aBool (some b))
    | .var nm => absEnvLookup aenv nm
    | .unOp op arg =>
      match absEvalClauseExpr ctx aenv fuel arg with
      | some av => absEvalUnOp op av
      | none => none
    | .binOp op l r =>
      match op with
      | .and =>
        match absEvalClauseExpr ctx aenv fuel l with
        | some (.aBool (some false)) => some (.aBool (some false))
        | some (.aBool (some true)) =>
          match absEvalClauseExpr ctx aenv fuel r with
          | some (.aBool rb) => some (.aBool rb)
          | some (.aInt _ _) | some .aF32 | none => none
        | some (.aBool none) =>
          match refineEnvBool aenv l true with
          | .unreachable => some (.aBool (some false))
          | .reachable aT =>
            match absEvalClauseExpr ctx aT fuel r with
            | some (.aBool (some false)) => some (.aBool (some false))
            | some (.aBool (some true)) | some (.aBool none) => some (.aBool none)
            | some (.aInt _ _) | some .aF32 | none => none
        | some (.aInt _ _) | some .aF32 | none => none
      | .or =>
        match absEvalClauseExpr ctx aenv fuel l with
        | some (.aBool (some true)) => some (.aBool (some true))
        | some (.aBool (some false)) =>
          match absEvalClauseExpr ctx aenv fuel r with
          | some (.aBool rb) => some (.aBool rb)
          | some (.aInt _ _) | some .aF32 | none => none
        | some (.aBool none) =>
          match refineEnvBool aenv l false with
          | .unreachable => some (.aBool (some true))
          | .reachable aF =>
            match absEvalClauseExpr ctx aF fuel r with
            | some (.aBool (some true)) => some (.aBool (some true))
            | some (.aBool (some false)) | some (.aBool none) => some (.aBool none)
            | some (.aInt _ _) | some .aF32 | none => none
        | some (.aInt _ _) | some .aF32 | none => none
      | .implies =>
        match absEvalClauseExpr ctx aenv fuel l with
        | some (.aBool (some false)) => some (.aBool (some true))
        | some (.aBool (some true)) =>
          match absEvalClauseExpr ctx aenv fuel r with
          | some (.aBool rb) => some (.aBool rb)
          | some (.aInt _ _) | some .aF32 | none => none
        | some (.aBool none) =>
          match refineEnvBool aenv l true with
          | .unreachable => some (.aBool (some true))
          | .reachable aT =>
            match absEvalClauseExpr ctx aT fuel r with
            | some (.aBool (some true)) => some (.aBool (some true))
            | some (.aBool (some false)) | some (.aBool none) => some (.aBool none)
            | some (.aInt _ _) | some .aF32 | none => none
        | some (.aInt _ _) | some .aF32 | none => none
      | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
      | .eq | .ne | .lt | .le | .gt | .ge =>
        match absEvalClauseExpr ctx aenv fuel l, absEvalClauseExpr ctx aenv fuel r with
        | some lv, some rv => absEvalBinOp op lv rv
        | some _, none | none, some _ | none, none => none
    | .call calleeName args =>
      let rec evalArgs : List CoreExpr → Option (List AbsVal)
        | [] => some []
        | a :: rest =>
          match absEvalClauseExpr ctx aenv fuel a, evalArgs rest with
          | some av, some avs => some (av :: avs)
          | some _, none | none, some _ | none, none => none
      match evalArgs args, lookupCoreFn ctx.prog calleeName with
      | some argAbs, some callee =>
        let calleeRank := rankOf ctx.ranks calleeName
        if decide (calleeRank < ctx.callerRank) then
          match bindParamAenv callee.params argAbs with
          | none => none
          | some calleeEnv =>
            let reqOk : Bool := match callee.requiresClause with
              | none => true
              | some req =>
                let subCtx : VerifyCtx := { ctx with callerRank := calleeRank, callerDec? := none, callerDecVar := none, inClause := true }
                absEvalClauseExpr subCtx calleeEnv fuel req == some (.aBool (some true))
            if reqOk then some (fnRetAbs callee) else none
        else none
      | some _, none | none, some _ | none, none => none

def clauseFuel : Nat := 32

/-- Checks whether a same-rank recursive call strictly decreases the `decreases` measure. -/
def checkSameRankDecreases (ctx : VerifyCtx) (aenv : AbsEnv) (callee : CoreFnDecl)
    (args : List CoreExpr) (calleeAenv : AbsEnv) : Bool :=
  match ctx.callerDec?, callee.decreasesClause with
  | some dCaller, some dCallee =>
    -- Method 1: Symbolic offset decrease (`dCaller = var base`, `dCallee = var p`, `arg_p = base + d` with `d < 0`, `base` unmodified!)
    let symOk :=
      match ctx.callerDecVar with
      | none => false
      | some base =>
        match dCallee with
        | .var pName =>
          match lookupArgForParam callee.params args pName with
          | some argExpr =>
            match exprRelOffset base argExpr with
            | some d => decide (d < 0)
            | none => false
          | none => false
        | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => false
    if symOk then true
    else
      -- Method 2: Certified interval separation (`hi(dCallee) < lo(dCaller)`) via Farkas LIA
      -- (requires `dCaller` unmodified across body, i.e., constant or pure unmodified var)
      let callerPure :=
        match dCaller with
        | .litInt _ => true
        | .var nm => ctx.callerDecVar == some nm
        | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => false
      if !callerPure then false
      else
        let cCtx : VerifyCtx := { ctx with inClause := true }
        let gCtx : VerifyCtx := { ctx with callerRank := rankOf ctx.ranks callee.name, callerDec? := none, callerDecVar := none, inClause := true }
        match absEvalClauseExpr cCtx aenv clauseFuel dCaller,
              absEvalClauseExpr gCtx calleeAenv clauseFuel dCallee with
        | some (.aInt lCaller _), some (.aInt _ hCallee) => liaCertLt hCallee lCaller
        | some (.aInt _ _), some .aF32 | some (.aInt _ _), some (.aBool _) | some (.aInt _ _), none
        | some .aF32, some (.aInt _ _) | some .aF32, some .aF32 | some .aF32, some (.aBool _) | some .aF32, none
        | some (.aBool _), some (.aInt _ _) | some (.aBool _), some .aF32 | some (.aBool _), some (.aBool _) | some (.aBool _), none
        | none, some (.aInt _ _) | none, some .aF32 | none, some (.aBool _) | none, none => false
  | some _, none | none, some _ | none, none => false

mutual
/-- Sound abstract expression evaluator: `some av` guarantees NO trap for ANY `fuel`,
    termination, and resulting concrete value satisfies `av`! -/
def absEvalExpr (ctx : VerifyCtx) (aenv : AbsEnv) : CoreExpr → Option AbsVal
  | .litInt n => if inI64Range n then some (.aInt n n) else none
  | .litBool b => some (.aBool (some b))
  | .var nm => absEnvLookup aenv nm
  | .unOp op arg =>
    match absEvalExpr ctx aenv arg with
    | some av => absEvalUnOp op av
    | none => none
  | .binOp op l r =>
    match op with
    | .and =>
      match absEvalExpr ctx aenv l with
      | some (.aBool (some false)) => some (.aBool (some false))
      | some (.aBool (some true)) =>
        match absEvalExpr ctx aenv r with
        | some (.aBool rb) => some (.aBool rb)
        | some (.aInt _ _) | some .aF32 | none => none
      | some (.aBool none) =>
        match refineEnvBool aenv l true with
        | .unreachable => some (.aBool (some false))
        | .reachable aT =>
          match absEvalExpr ctx aT r with
          | some (.aBool (some false)) => some (.aBool (some false))
          | some (.aBool (some true)) | some (.aBool none) => some (.aBool none)
          | some (.aInt _ _) | some .aF32 | none => none
      | some (.aInt _ _) | some .aF32 | none => none
    | .or =>
      match absEvalExpr ctx aenv l with
      | some (.aBool (some true)) => some (.aBool (some true))
      | some (.aBool (some false)) =>
        match absEvalExpr ctx aenv r with
        | some (.aBool rb) => some (.aBool rb)
        | some (.aInt _ _) | some .aF32 | none => none
      | some (.aBool none) =>
        match refineEnvBool aenv l false with
        | .unreachable => some (.aBool (some true))
        | .reachable aF =>
          match absEvalExpr ctx aF r with
          | some (.aBool (some true)) => some (.aBool (some true))
          | some (.aBool (some false)) | some (.aBool none) => some (.aBool none)
          | some (.aInt _ _) | some .aF32 | none => none
      | some (.aInt _ _) | some .aF32 | none => none
    | .implies =>
      match absEvalExpr ctx aenv l with
      | some (.aBool (some false)) => some (.aBool (some true))
      | some (.aBool (some true)) =>
        match absEvalExpr ctx aenv r with
        | some (.aBool rb) => some (.aBool rb)
        | some (.aInt _ _) | some .aF32 | none => none
      | some (.aBool none) =>
        match refineEnvBool aenv l true with
        | .unreachable => some (.aBool (some true))
        | .reachable aT =>
          match absEvalExpr ctx aT r with
          | some (.aBool (some true)) => some (.aBool (some true))
          | some (.aBool (some false)) | some (.aBool none) => some (.aBool none)
          | some (.aInt _ _) | some .aF32 | none => none
      | some (.aInt _ _) | some .aF32 | none => none
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
    | .eq | .ne | .lt | .le | .gt | .ge =>
      match absEvalExpr ctx aenv l, absEvalExpr ctx aenv r with
      | some lv, some rv => absEvalBinOp op lv rv
      | some _, none | none, some _ | none, none => none
  | .call calleeName args =>
    match absEvalArgs ctx aenv args, lookupCoreFn ctx.prog calleeName with
    | some argAbs, some callee =>
      match bindParamAenv callee.params argAbs with
      | none => none
      | some calleeAenv =>
        let calleeRank := rankOf ctx.ranks calleeName
        let orderOk :=
          if decide (calleeRank < ctx.callerRank) then true
          else if !ctx.inClause && calleeRank == ctx.callerRank then
            checkSameRankDecreases ctx aenv callee args calleeAenv
          else false
        if !orderOk then none
        else
          let reqOk : Bool := match callee.requiresClause with
            | none => true
            | some req =>
              let subCtx : VerifyCtx := { ctx with callerRank := calleeRank, callerDec? := none, callerDecVar := none, inClause := true }
              absEvalClauseExpr subCtx calleeAenv clauseFuel req == some (.aBool (some true))
          if reqOk then some (fnRetAbs callee) else none
    | some _, none | none, some _ | none, none => none

def absEvalArgs (ctx : VerifyCtx) (aenv : AbsEnv) : List CoreExpr → Option (List AbsVal)
  | [] => some []
  | a :: rest =>
    match absEvalExpr ctx aenv a, absEvalArgs ctx aenv rest with
    | some av, some avs => some (av :: avs)
    | some _, none | none, some _ | none, none => none
end

/-- Abstract outcome of executing a statement or statement list. -/
structure StmtAbsRes where
  contEnv? : Option AbsEnv
  retVal?  : Option AbsVal
  deriving DecidableEq

def joinOptEnv : Option AbsEnv → Option AbsEnv → Option (Option AbsEnv)
  | none, none => some none
  | some e, none => some (some e)
  | none, some e => some (some e)
  | some e1, some e2 =>
    match absEnvJoin e1 e2 with
    | some e' => some (some e')
    | none => none

def joinOptVal : Option AbsVal → Option AbsVal → Option (Option AbsVal)
  | none, none => some none
  | some v, none => some (some v)
  | none, some v => some (some v)
  | some v1, some v2 =>
    match absValJoin v1 v2 with
    | some v' => some (some v')
    | none => none

def combineBranchRes (r1 r2 : Option StmtAbsRes) : Option StmtAbsRes :=
  match r1, r2 with
  | none, none => some { contEnv? := none, retVal? := none }
  | some r, none => some r
  | none, some r => some r
  | some a, some b =>
    match joinOptEnv a.contEnv? b.contEnv?, joinOptVal a.retVal? b.retVal? with
    | some ce, some rv => some { contEnv? := ce, retVal? := rv }
    | some _, none | none, some _ | none, none => none

mutual
/-- Sound abstract statement evaluator checking:
    - zero traps (`i64` overflow, `div`/`rem`, undeclared vars, violated loop `invariant` / callee `requires`),
    - inductive loop invariants + strict monotonic termination variants on `whileStmt`,
    - exact lexical block scoping via `absEnvRestore`. -/
def absEvalStmt (ctx : VerifyCtx) (retTy : CoreTy) (aenv : AbsEnv) : CoreStmt → Option StmtAbsRes
  | .letBind nm rhs =>
    match absEvalExpr ctx aenv rhs with
    | some rv => some { contEnv? := some ((nm, rv) :: aenv), retVal? := none }
    | none => none
  | .assign nm rhs =>
    match absEnvLookup aenv nm, absEvalExpr ctx aenv rhs with
    | some oldV, some rv =>
      if tyOfAbsVal oldV == tyOfAbsVal rv then
        match absEnvUpdate aenv nm rv with
        | some aenv' => some { contEnv? := some aenv', retVal? := none }
        | none => none
      else none
    | some _, none | none, some _ | none, none => none
  | .ret val =>
    match absEvalExpr ctx aenv val with
    | some rv =>
      if tyOfAbsVal rv == retTy && absValWellFormed rv then
        some { contEnv? := none, retVal? := some rv }
      else none
    | none => none
  | .ifStmt cond tb eb =>
    match absEvalExpr ctx aenv cond with
    | some (.aBool cb) =>
      let thenRes? : Option (Option StmtAbsRes) :=
        if cb == some false then some none
        else
          match refineEnvBool aenv cond true with
          | .unreachable => some none
          | .reachable aT =>
            match absEvalStmts ctx retTy aT tb with
            | none => none
            | some rt =>
              some (some {
                contEnv? := rt.contEnv?.map (absEnvRestore aenv.length)
                retVal? := rt.retVal?
              })
      let elseRes? : Option (Option StmtAbsRes) :=
        if cb == some true then some none
        else
          match refineEnvBool aenv cond false with
          | .unreachable => some none
          | .reachable aE =>
            match absEvalStmts ctx retTy aE eb with
            | none => none
            | some re =>
              some (some {
                contEnv? := re.contEnv?.map (absEnvRestore aenv.length)
                retVal? := re.retVal?
              })
      match thenRes?, elseRes? with
      | some rt, some re => combineBranchRes rt re
      | some _, none | none, some _ | none, none => none
    | some (.aInt _ _) | some .aF32 | none => none
  | .whileStmt cond inv? body =>
    -- Use `aenv` as inductive loop invariant (entry subsumption is reflexive!)
    let invOk := match inv? with
      | none => true
      | some ie => absEvalExpr ctx aenv ie == some (.aBool (some true))
    if !invOk then none
    else
      match absEvalExpr ctx aenv cond with
      | some (.aBool cb) =>
        if cb == some false then
          some { contEnv? := some aenv, retVal? := none }
        else
          let bodyCheck : Option (Option AbsVal × Bool) :=
            match refineEnvBool aenv cond true with
            | .unreachable => some (none, false)
            | .reachable bodyIn =>
              match absEvalStmts ctx retTy bodyIn body with
              | none => none
              | some br =>
                match br.contEnv? with
                | none => some (br.retVal?, false)
                | some bOut =>
                  let bRestored := absEnvRestore aenv.length bOut
                  if absEnvLe bRestored aenv && (findLoopVariant aenv body).isSome then
                    some (br.retVal?, true)
                  else none
          match bodyCheck with
          | none => none
          | some (bRet?, bodyCanCont) =>
            if cb == some true then
              if bodyCanCont then none
              else some { contEnv? := none, retVal? := bRet? }
            else
              match refineEnvBool aenv cond false with
              | .unreachable =>
                if bodyCanCont then none
                else some { contEnv? := none, retVal? := bRet? }
              | .reachable exitAenv =>
                some { contEnv? := some exitAenv, retVal? := bRet? }
      | some (.aInt _ _) | some .aF32 | none => none

def absEvalStmts (ctx : VerifyCtx) (retTy : CoreTy) (aenv : AbsEnv) :
    List CoreStmt → Option StmtAbsRes
  | [] => some { contEnv? := some aenv, retVal? := none }
  | s :: rest =>
    match absEvalStmt ctx retTy aenv s with
    | none => none
    | some r1 =>
      match r1.contEnv? with
      | none => some r1
      | some aenv' =>
        match absEvalStmts ctx retTy aenv' rest with
        | none => none
        | some r2 =>
          match joinOptVal r1.retVal? r2.retVal? with
          | some rv => some { contEnv? := r2.contEnv?, retVal? := rv }
          | none => none
end

-- ---- 6. Per-Function & Whole-Program Soundness Verifier (`verifyCoreProg`) ----

def verifyCoreFn (prog : WrelaCore) (ranks : List (String × Nat)) (fn : CoreFnDecl) : Bool :=
  let paramAenv := initialParamAenv fn
  let myRank := rankOf ranks fn.name
  let clauseCtx : VerifyCtx := {
    prog := prog, ranks := ranks, callerRank := myRank,
    callerDec? := none, callerDecVar := none, inClause := true
  }
  -- 1. `requiresClause` must be total & non-trapping on ALL well-typed params
  let reqTotalOk := match fn.requiresClause with
    | none => true
    | some req =>
      match absEvalClauseExpr clauseCtx paramAenv clauseFuel req with
      | some (.aBool _) => true
      | some (.aInt _ _) | some .aF32 | none => false
  if !reqTotalOk then false
  else
    -- 2. Refine `paramAenv` with `requiresClause = true`
    let reqRefined := match fn.requiresClause with
      | none => RefineRes.reachable paramAenv
      | some req => refineEnvBool paramAenv req true
    match reqRefined with
    | .unreachable => true  -- precondition is provably unsatisfiable (and already checked total/non-trapping!)
    | .reachable aenvReq =>
      -- 3. `decreasesClause` must be total, non-trapping, and `>= 0` on `aenvReq`
      let decOk := match fn.decreasesClause with
        | none => true
        | some dec =>
          match absEvalClauseExpr clauseCtx aenvReq clauseFuel dec with
          | some (.aInt lo _) => liaCertLe 0 lo
          | some .aF32 | some (.aBool _) | none => false
      if !decOk then false
      else
        let decVar? : Option String :=
          match fn.decreasesClause with
          | none => none
          | some e =>
            match e with
            | .var nm => if !stmtsModifyVar nm fn.body then some nm else none
            | .litInt _ | .litBool _ | .unOp _ _ | .binOp _ _ _ | .call _ _ => none
        let bodyCtx : VerifyCtx := {
          prog := prog, ranks := ranks, callerRank := myRank,
          callerDec? := fn.decreasesClause, callerDecVar := decVar?, inClause := false
        }
        -- 4. Verify body: no trap, always returns (`contEnv? == none`), well-typed return value
        match absEvalStmts bodyCtx fn.retTy aenvReq fn.body with
        | none => false
        | some bRes =>
          match bRes.contEnv?, bRes.retVal? with
          | none, some retAbs =>
            if !(tyOfAbsVal retAbs == fn.retTy && absValWellFormed retAbs) then false
            else
              -- 5. Verify `ensuresClause` is total, non-trapping, and holds (`some true`) on `("result", retAbs) :: aenvReq`
              match fn.ensuresClause with
              | none => true
              | some ens =>
                let ensEnv := ("result", retAbs) :: aenvReq
                absEvalClauseExpr clauseCtx ensEnv clauseFuel ens == some (.aBool (some true))
          | some _, some _ | some _, none | none, none => false

/-- Production Stage B verifier over Stage A's `WrelaCore` AST:
    checks static Sema + region/fiber/field call-graph safety, computes topological ranks,
    and symbolically verifies every function's `requires`/`decreases`/body/`invariant`/`ensures`. -/
def verifyCoreProg (prog : WrelaCore) : Bool :=
  if !checkCoreProgSema prog then false
  else
    let ranks := computeFnRanks prog
    prog.fns.all (verifyCoreFn prog ranks)

/-- Production Stage B `CoreVerifierImpl` bundle directly bound in `Wrela.Proof.CoreSemantics`
    and invoked by `wrela core-verify`. -/
def runtimeCoreVerifierImpl : CoreVerifierImpl := {
  verifyProg     := verifyCoreProg
  proveLiaUnsat  := proveLiaFarkasCert 64
  proveEGraphEq  := proveCoreAlgEq 32
  provePropUnsat := provePropRupCert 256
  observe        := fun prog => coreVerifierObs (verifyCoreProg prog) prog
}

end Wrela.Impl.Frontend.CoreVerify
