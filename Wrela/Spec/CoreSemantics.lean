/-
Stage B Specification: Formal `WrelaCore` Operational Semantics, Static Sema/Region Safety,
and Certificate-Checked Solver Soundness (`Wrela.Spec.CoreSemantics`).

Pure-Kernel Tier (zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero wildcards on closed enums, `nanoda_bin` + `leanchecker-paranoid` verified).

Establishes:
1. Fuel-indexed deterministic operational semantics `evalCoreExpr` / `evalCoreStmt` /
   `evalCoreStmts` / `evalCoreFn` directly over Stage A's `WrelaCore` AST (`Wrela.Spec.Grammar`),
   with:
   - Signed 64-bit `i64` overflow-trapping arithmetic (`[-2^63, 2^63 - 1]`, `div`/`rem` by 0
     and `INT64_MIN / -1` trapping) consistent with LIA and WASM/PhaseIsa `i64` refinement,
   - IEEE-754 `f32` equality (`-0.0 == +0.0`, `NaN != NaN`),
   - Short-circuiting `&&`, `||`, `==>`,
   - Lexical block-scope restoration (`restoreScope`) on `ifStmt` and `whileStmt`,
   - Operational enforcement of `whileStmt` loop invariants and interprocedural `callee.requiresClause`,
   - Kernel-proved fuel monotonicity (`evalCoreFn_fuel_mono`) and determinism (`evalCoreFn_det`).
2. Decidable static type, scope, return-path, and region/fiber/field call-graph safety
   (`checkCoreProgSema`, scanning body + all contract/invariant clauses with visited-set DFS).
3. Pure-Kernel-verified proof-certificate checkers for all three verification solvers:
   - LIA Farkas / negative-cycle certificates (`checkLiaFarkasCert` + `liaFarkasCert_sound`),
   - E-Graph algebraic congruence certificates (`checkEGraphCert` + `egraphCert_sound`),
   - Propositional LRAT-RUP certificates (`checkPropCert` + `propCert_sound`).
4. Non-vacuous parametric `VerifiedCoreSemantics` contract anchored to `GenesisObs` & `ExactBitDet`,
   defeating finite lookup-table and trivial-certificate stubs via infinite parametric families.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Grammar

namespace Wrela.Spec.CoreSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar

-- ---- 1. Runtime Values, 64-Bit Signed Bounds, IEEE-754 `f32`, Environments ----

def i64Min : Int := -9223372036854775808
def i64Max : Int :=  9223372036854775807

def inI64Range (n : Int) : Bool :=
  decide (i64Min ≤ n ∧ n ≤ i64Max)

def f32IsNaN (b : UInt32) : Bool :=
  (b &&& 0x7F800000) == 0x7F800000 && (b &&& 0x007FFFFF) != 0

def f32IsZero (b : UInt32) : Bool :=
  (b &&& 0x7FFFFFFF) == 0

/-- IEEE-754 `f32` equality: `NaN == _ = false`, `-0.0 == +0.0 = true`. -/
def f32EqBits (a b : UInt32) : Bool :=
  !(f32IsNaN a) && !(f32IsNaN b) && (a == b || (f32IsZero a && f32IsZero b))

/-- Runtime values of `WrelaCore` covering all 3 `CoreTy` primitives. -/
inductive CoreVal where
  | vInt  (n : Int)
  | vF32  (bits : UInt32)
  | vBool (b : Bool)
  deriving DecidableEq

/-- Runtime type tag of a `CoreVal`. -/
def typeOfVal : CoreVal → CoreTy
  | .vInt _  => .tyI64
  | .vF32 _  => .tyF32
  | .vBool _ => .tyBool

/-- Well-formed runtime value (enforces signed 64-bit range on `.vInt`). -/
def valWellFormed : CoreVal → Bool
  | .vInt n  => inI64Range n
  | .vF32 _  => true
  | .vBool _ => true

def checkedI64 (n : Int) : Option CoreVal :=
  if inI64Range n then some (.vInt n) else none

/-- Evaluation outcome distinguishing clean result, runtime trap (overflow, div-by-zero,
    type error, undeclared var, violated callee `requires` or loop `invariant`), and fuel exhaustion. -/
inductive EvalRes (α : Type) where
  | ok        (val : α)
  | trap
  | outOfFuel
  deriving DecidableEq

/-- Variable environment mapping identifier names to `CoreVal`. -/
abbrev CoreEnv := List (String × CoreVal)

/-- Statement execution outcome. -/
inductive StmtRes where
  | cont      (env : CoreEnv)
  | ret       (val : CoreVal)
  | trap
  | outOfFuel
  deriving DecidableEq

def envLookup : CoreEnv → String → Option CoreVal
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else envLookup rest nm

def envBind (env : CoreEnv) (nm : String) (v : CoreVal) : CoreEnv :=
  (nm, v) :: env

/-- Updates an already-declared binding in `env`; returns `none` if `nm` is undeclared. -/
def envUpdate : CoreEnv → String → CoreVal → Option CoreEnv
  | [], _, _ => none
  | (k, v) :: rest, nm, newV =>
    if k == nm then some ((k, newV) :: rest)
    else
      match envUpdate rest nm newV with
      | some rest' => some ((k, v) :: rest')
      | none => none

/-- Restores lexical block scope on exiting `ifStmt`/`whileStmt` blocks: pops inner `letBind`
    entries while preserving any `assign` mutations performed on outer bindings! -/
def restoreScope (outerLen : Nat) (env' : CoreEnv) : CoreEnv :=
  env'.drop (env'.length - outerLen)

def lookupCoreFn (prog : WrelaCore) (nm : String) : Option CoreFnDecl :=
  let rec go : List CoreFnDecl → Option CoreFnDecl
    | [] => none
    | f :: rest => if f.name == nm then some f else go rest
  go prog.fns

def bindCoreParams : List CoreParam → List CoreVal → Option CoreEnv
  | [], [] => some []
  | p :: ps, v :: vs =>
    if typeOfVal v == p.ty && valWellFormed v then
      match bindCoreParams ps vs with
      | some env => some ((p.name, v) :: env)
      | none => none
    else none
  | [], _ :: _ => none
  | _ :: _, [] => none

-- ---- 2. Total Operator & Fuel-Indexed Operational Semantics ----

def evalUnOp (op : CoreUnOp) (v : CoreVal) : Option CoreVal :=
  match op with
  | .neg =>
    match v with
    | .vInt n  => checkedI64 (-n)
    | .vF32 b  => some (.vF32 (b ^^^ 0x80000000))
    | .vBool _ => none
  | .not =>
    match v with
    | .vBool b => some (.vBool (!b))
    | .vInt _  => none
    | .vF32 _  => none

def bitAnd64 (a b : Int) : Int :=
  (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toInt

def bitOr64 (a b : Int) : Int :=
  (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toInt

def bitXor64 (a b : Int) : Int :=
  (BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toInt

def evalBinOp (op : CoreBinOp) (lv rv : CoreVal) : Option CoreVal :=
  match op with
  | .add =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (a + b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .sub =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (a - b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .mul =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (a * b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .div =>
    match lv, rv with
    | .vInt a, .vInt b => if b == 0 then none else checkedI64 (Int.tdiv a b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .rem =>
    match lv, rv with
    | .vInt a, .vInt b => if b == 0 then none else checkedI64 (Int.tmod a b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .bitAnd =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (bitAnd64 a b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .bitOr =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (bitOr64 a b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .bitXor =>
    match lv, rv with
    | .vInt a, .vInt b => checkedI64 (bitXor64 a b)
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .eq =>
    match lv, rv with
    | .vInt a, .vInt b   => some (.vBool (a == b))
    | .vF32 a, .vF32 b   => some (.vBool (f32EqBits a b))
    | .vBool a, .vBool b => some (.vBool (a == b))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ => none
  | .ne =>
    match lv, rv with
    | .vInt a, .vInt b   => some (.vBool (a != b))
    | .vF32 a, .vF32 b   => some (.vBool (!(f32EqBits a b)))
    | .vBool a, .vBool b => some (.vBool (a != b))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ => none
  | .lt =>
    match lv, rv with
    | .vInt a, .vInt b => some (.vBool (decide (a < b)))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .le =>
    match lv, rv with
    | .vInt a, .vInt b => some (.vBool (decide (a ≤ b)))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .gt =>
    match lv, rv with
    | .vInt a, .vInt b => some (.vBool (decide (a > b)))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .ge =>
    match lv, rv with
    | .vInt a, .vInt b => some (.vBool (decide (a ≥ b)))
    | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ | .vBool _, .vBool _ => none
  | .and =>
    match lv, rv with
    | .vBool a, .vBool b => some (.vBool (a && b))
    | .vInt _, .vInt _ | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ => none
  | .or =>
    match lv, rv with
    | .vBool a, .vBool b => some (.vBool (a || b))
    | .vInt _, .vInt _ | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ => none
  | .implies =>
    match lv, rv with
    | .vBool a, .vBool b => some (.vBool ((!a) || b))
    | .vInt _, .vInt _ | .vInt _, .vF32 _ | .vInt _, .vBool _
    | .vF32 _, .vInt _ | .vF32 _, .vF32 _ | .vF32 _, .vBool _
    | .vBool _, .vInt _ | .vBool _, .vF32 _ => none

mutual
/-- Fuel-indexed operational semantics of `CoreExpr` with short-circuiting `&&`/`||`/`==>`,
    signed 64-bit literal bounds, and interprocedural call-site `requiresClause` enforcement. -/
def evalCoreExpr (prog : WrelaCore) : Nat → CoreEnv → CoreExpr → EvalRes CoreVal
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .litInt n =>
      match checkedI64 n with
      | some v => .ok v
      | none => .trap
    | .litBool b => .ok (.vBool b)
    | .var nm =>
      match envLookup env nm with
      | some v => .ok v
      | none => .trap
    | .unOp op arg =>
      match evalCoreExpr prog fuel env arg with
      | .ok v =>
        match evalUnOp op v with
        | some res => .ok res
        | none => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .binOp op lhs rhs =>
      match op with
      | .and =>
        match evalCoreExpr prog fuel env lhs with
        | .ok (.vBool false) => .ok (.vBool false)
        | .ok (.vBool true) =>
          match evalCoreExpr prog fuel env rhs with
          | .ok (.vBool b) => .ok (.vBool b)
          | .ok (.vInt _) | .ok (.vF32 _) => .trap
          | .trap => .trap
          | .outOfFuel => .outOfFuel
        | .ok (.vInt _) | .ok (.vF32 _) => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .or =>
        match evalCoreExpr prog fuel env lhs with
        | .ok (.vBool true) => .ok (.vBool true)
        | .ok (.vBool false) =>
          match evalCoreExpr prog fuel env rhs with
          | .ok (.vBool b) => .ok (.vBool b)
          | .ok (.vInt _) | .ok (.vF32 _) => .trap
          | .trap => .trap
          | .outOfFuel => .outOfFuel
        | .ok (.vInt _) | .ok (.vF32 _) => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .implies =>
        match evalCoreExpr prog fuel env lhs with
        | .ok (.vBool false) => .ok (.vBool true)
        | .ok (.vBool true) =>
          match evalCoreExpr prog fuel env rhs with
          | .ok (.vBool b) => .ok (.vBool b)
          | .ok (.vInt _) | .ok (.vF32 _) => .trap
          | .trap => .trap
          | .outOfFuel => .outOfFuel
        | .ok (.vInt _) | .ok (.vF32 _) => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor
      | .eq | .ne | .lt | .le | .gt | .ge =>
        match evalCoreExpr prog fuel env lhs with
        | .ok lv =>
          match evalCoreExpr prog fuel env rhs with
          | .ok rv =>
            match evalBinOp op lv rv with
            | some res => .ok res
            | none => .trap
          | .trap => .trap
          | .outOfFuel => .outOfFuel
        | .trap => .trap
        | .outOfFuel => .outOfFuel
    | .call fnName args =>
      match evalCoreArgs prog fuel env args with
      | .ok argVals =>
        match lookupCoreFn prog fnName with
        | none => .trap
        | some fn =>
          match bindCoreParams fn.params argVals with
          | none => .trap
          | some fnEnv =>
            match evalCoreReqOpt prog fuel fnEnv fn.requiresClause with
            | .ok () =>
              match evalCoreStmts prog fuel fnEnv fn.body with
              | .ret v => if typeOfVal v == fn.retTy && valWellFormed v then .ok v else .trap
              | .cont _ => .trap
              | .trap => .trap
              | .outOfFuel => .outOfFuel
            | .trap => .trap
            | .outOfFuel => .outOfFuel
      | .trap => .trap
      | .outOfFuel => .outOfFuel

/-- Evaluates an optional `requires`/`invariant` guard, trapping unless it evaluates to `true`. -/
def evalCoreReqOpt (prog : WrelaCore) : Nat → CoreEnv → Option CoreExpr → EvalRes Unit
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, req? =>
    match req? with
    | none => .ok ()
    | some e =>
      match evalCoreExpr prog fuel env e with
      | .ok (.vBool true)  => .ok ()
      | .ok (.vBool false) => .trap
      | .ok (.vInt _)      => .trap
      | .ok (.vF32 _)      => .trap
      | .trap              => .trap
      | .outOfFuel         => .outOfFuel

/-- Fuel-indexed argument-list evaluation (strict left-to-right). -/
def evalCoreArgs (prog : WrelaCore) : Nat → CoreEnv → List CoreExpr → EvalRes (List CoreVal)
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, args =>
    match args with
    | [] => .ok []
    | a :: rest =>
      match evalCoreExpr prog fuel env a with
      | .ok v =>
        match evalCoreArgs prog fuel env rest with
        | .ok vs => .ok (v :: vs)
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .trap => .trap
      | .outOfFuel => .outOfFuel

/-- Fuel-indexed operational semantics of a single `CoreStmt` with lexical block-scope
    restoration (`restoreScope`) and operational loop-invariant enforcement. -/
def evalCoreStmt (prog : WrelaCore) : Nat → CoreEnv → CoreStmt → StmtRes
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, s =>
    match s with
    | .letBind nm rhs =>
      match evalCoreExpr prog fuel env rhs with
      | .ok v => .cont (envBind env nm v)
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .assign nm rhs =>
      match evalCoreExpr prog fuel env rhs with
      | .ok v =>
        match envUpdate env nm v with
        | some env' => .cont env'
        | none => .trap
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ifStmt cond thenBody elseBody =>
      match evalCoreExpr prog fuel env cond with
      | .ok (.vBool true) =>
        match evalCoreStmts prog fuel env thenBody with
        | .cont env' => .cont (restoreScope env.length env')
        | .ret v     => .ret v
        | .trap      => .trap
        | .outOfFuel => .outOfFuel
      | .ok (.vBool false) =>
        match evalCoreStmts prog fuel env elseBody with
        | .cont env' => .cont (restoreScope env.length env')
        | .ret v     => .ret v
        | .trap      => .trap
        | .outOfFuel => .outOfFuel
      | .ok (.vInt _)      => .trap
      | .ok (.vF32 _)      => .trap
      | .trap              => .trap
      | .outOfFuel         => .outOfFuel
    | .whileStmt cond inv body =>
      match evalCoreReqOpt prog fuel env inv with
      | .ok () =>
        match evalCoreExpr prog fuel env cond with
        | .ok (.vBool false) => .cont env
        | .ok (.vBool true)  =>
          match evalCoreStmts prog fuel env body with
          | .cont env' => evalCoreStmt prog fuel (restoreScope env.length env') (.whileStmt cond inv body)
          | .ret v     => .ret v
          | .trap      => .trap
          | .outOfFuel => .outOfFuel
        | .ok (.vInt _)  => .trap
        | .ok (.vF32 _)  => .trap
        | .trap          => .trap
        | .outOfFuel     => .outOfFuel
      | .trap      => .trap
      | .outOfFuel => .outOfFuel
    | .ret val =>
      match evalCoreExpr prog fuel env val with
      | .ok v      => .ret v
      | .trap      => .trap
      | .outOfFuel => .outOfFuel

/-- Fuel-indexed sequential statement-list evaluation. -/
def evalCoreStmts (prog : WrelaCore) : Nat → CoreEnv → List CoreStmt → StmtRes
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, ss =>
    match ss with
    | [] => .cont env
    | s :: rest =>
      match evalCoreStmt prog fuel env s with
      | .cont env' => evalCoreStmts prog fuel env' rest
      | .ret v     => .ret v
      | .trap      => .trap
      | .outOfFuel => .outOfFuel
end

/-- Top-level function invocation semantics for `WrelaCore`. -/
def evalCoreFn (prog : WrelaCore) (fuel : Nat) (fnName : String) (args : List CoreVal) : EvalRes CoreVal :=
  match fuel with
  | 0 => .outOfFuel
  | f + 1 =>
    match lookupCoreFn prog fnName with
    | none => .trap
    | some fn =>
      match bindCoreParams fn.params args with
      | none => .trap
      | some fnEnv =>
        match evalCoreStmts prog f fnEnv fn.body with
        | .ret v => if typeOfVal v == fn.retTy && valWellFormed v then .ok v else .trap
        | .cont _ => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel

/-- Non-`outOfFuel` monotonicity helper for `EvalRes`. -/
def EvalMono {α : Type} (r1 r2 : EvalRes α) : Prop :=
  (∀ v, r1 = .ok v → r2 = .ok v) ∧ (r1 = .trap → r2 = .trap)

/-- Non-`outOfFuel` monotonicity helper for `StmtRes`. -/
def StmtMono (r1 r2 : StmtRes) : Prop :=
  (∀ e, r1 = .cont e → r2 = .cont e) ∧ (∀ v, r1 = .ret v → r2 = .ret v) ∧ (r1 = .trap → r2 = .trap)

private theorem evalMono_refl {α : Type} (r : EvalRes α) : EvalMono r r :=
  ⟨fun _ h => h, fun h => h⟩

private theorem evalMono_oof {α : Type} (r : EvalRes α) : EvalMono .outOfFuel r :=
  And.intro (fun _ h => nomatch h) (fun h => nomatch h)

private theorem stmtMono_refl (r : StmtRes) : StmtMono r r :=
  And.intro (fun _ h => h) (And.intro (fun _ h => h) (fun h => h))

private theorem stmtMono_oof (r : StmtRes) : StmtMono .outOfFuel r :=
  And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) (fun h => nomatch h))

/-- Pure-Kernel fuel monotonicity for all 5 mutual evaluators simultaneously! -/
theorem evalCoreAll_fuel_mono (prog : WrelaCore) : ∀ (fuel : Nat),
    (∀ env e fuel', fuel ≤ fuel' → EvalMono (evalCoreExpr prog fuel env e) (evalCoreExpr prog fuel' env e)) ∧
    (∀ env r? fuel', fuel ≤ fuel' → EvalMono (evalCoreReqOpt prog fuel env r?) (evalCoreReqOpt prog fuel' env r?)) ∧
    (∀ env args fuel', fuel ≤ fuel' → EvalMono (evalCoreArgs prog fuel env args) (evalCoreArgs prog fuel' env args)) ∧
    (∀ env s fuel', fuel ≤ fuel' → StmtMono (evalCoreStmt prog fuel env s) (evalCoreStmt prog fuel' env s)) ∧
    (∀ env ss fuel', fuel ≤ fuel' → StmtMono (evalCoreStmts prog fuel env ss) (evalCoreStmts prog fuel' env ss))
  | 0 => ⟨
      (fun _ _ _ _ => evalMono_oof _),
      (fun _ _ _ _ => evalMono_oof _),
      (fun _ _ _ _ => evalMono_oof _),
      (fun _ _ _ _ => stmtMono_oof _),
      (fun _ _ _ _ => stmtMono_oof _)
    ⟩
  | fuel + 1 =>
    let ih := evalCoreAll_fuel_mono prog fuel
    let ihE := ih.1; let ihR := ih.2.1; let ihA := ih.2.2.1; let ihS := ih.2.2.2.1; let ihSS := ih.2.2.2.2
    ⟨
      -- 1. evalCoreExpr
      (fun env e fuel' hle => by
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hle' : fuel ≤ f' := by omega
          cases e with
          | litInt n => exact evalMono_refl _
          | litBool b => exact evalMono_refl _
          | var nm => exact evalMono_refl _
          | unOp op arg =>
            have hA := ihE env arg f' hle'
            simp only [evalCoreExpr]
            cases ha : evalCoreExpr prog fuel env arg with
            | ok av => simp only [hA.1 av ha]; exact evalMono_refl _
            | trap => simp only [hA.2 ha]; exact evalMono_refl _
            | outOfFuel => exact evalMono_oof _
          | binOp op l r =>
            have hL := ihE env l f' hle'
            have hR := ihE env r f' hle'
            simp only [evalCoreExpr]
            cases op with
            | and =>
              cases hl : evalCoreExpr prog fuel env l with
              | ok lv =>
                simp only [hL.1 lv hl]
                cases lv with
                | vBool b =>
                  cases b with
                  | false => exact evalMono_refl _
                  | true =>
                    cases hr : evalCoreExpr prog fuel env r with
                    | ok rv => simp only [hR.1 rv hr]; exact evalMono_refl _
                    | trap => simp only [hR.2 hr]; exact evalMono_refl _
                    | outOfFuel => exact evalMono_oof _
                | vInt _ | vF32 _ => exact evalMono_refl _
              | trap => simp only [hL.2 hl]; exact evalMono_refl _
              | outOfFuel => exact evalMono_oof _
            | or =>
              cases hl : evalCoreExpr prog fuel env l with
              | ok lv =>
                simp only [hL.1 lv hl]
                cases lv with
                | vBool b =>
                  cases b with
                  | true => exact evalMono_refl _
                  | false =>
                    cases hr : evalCoreExpr prog fuel env r with
                    | ok rv => simp only [hR.1 rv hr]; exact evalMono_refl _
                    | trap => simp only [hR.2 hr]; exact evalMono_refl _
                    | outOfFuel => exact evalMono_oof _
                | vInt _ | vF32 _ => exact evalMono_refl _
              | trap => simp only [hL.2 hl]; exact evalMono_refl _
              | outOfFuel => exact evalMono_oof _
            | implies =>
              cases hl : evalCoreExpr prog fuel env l with
              | ok lv =>
                simp only [hL.1 lv hl]
                cases lv with
                | vBool b =>
                  cases b with
                  | false => exact evalMono_refl _
                  | true =>
                    cases hr : evalCoreExpr prog fuel env r with
                    | ok rv => simp only [hR.1 rv hr]; exact evalMono_refl _
                    | trap => simp only [hR.2 hr]; exact evalMono_refl _
                    | outOfFuel => exact evalMono_oof _
                | vInt _ | vF32 _ => exact evalMono_refl _
              | trap => simp only [hL.2 hl]; exact evalMono_refl _
              | outOfFuel => exact evalMono_oof _
            | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
            | eq | ne | lt | le | gt | ge =>
              cases hl : evalCoreExpr prog fuel env l with
              | ok lv =>
                simp only [hL.1 lv hl]
                cases hr : evalCoreExpr prog fuel env r with
                | ok rv => simp only [hR.1 rv hr]; exact evalMono_refl _
                | trap => simp only [hR.2 hr]; exact evalMono_refl _
                | outOfFuel => exact evalMono_oof _
              | trap => simp only [hL.2 hl]; exact evalMono_refl _
              | outOfFuel => exact evalMono_oof _
          | call fnName args =>
            have hA := ihA env args f' hle'
            simp only [evalCoreExpr]
            cases ha : evalCoreArgs prog fuel env args with
            | ok vs =>
              simp only [hA.1 vs ha]
              cases hfn : lookupCoreFn prog fnName with
              | none => simp only; exact evalMono_refl _
              | some fn =>
                simp only
                cases hbp : bindCoreParams fn.params vs with
                | none => simp only; exact evalMono_refl _
                | some fnEnv =>
                  simp only
                  have hReq := ihR fnEnv fn.requiresClause f' hle'
                  cases hreq : evalCoreReqOpt prog fuel fnEnv fn.requiresClause with
                  | ok u =>
                    cases u; simp only [hReq.1 () hreq]
                    have hB := ihSS fnEnv fn.body f' hle'
                    cases hb : evalCoreStmts prog fuel fnEnv fn.body with
                    | ret rv => simp only [hB.2.1 rv hb]; exact evalMono_refl _
                    | cont e' => simp only [hB.1 e' hb]; exact evalMono_refl _
                    | trap => simp only [hB.2.2 hb]; exact evalMono_refl _
                    | outOfFuel => exact evalMono_oof _
                  | trap => simp only [hReq.2 hreq]; exact evalMono_refl _
                  | outOfFuel => exact evalMono_oof _
            | trap => simp only [hA.2 ha]; exact evalMono_refl _
            | outOfFuel => exact evalMono_oof _),
      -- 2. evalCoreReqOpt
      (fun env r? fuel' hle => by
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hle' : fuel ≤ f' := by omega
          cases r? with
          | none => exact evalMono_refl _
          | some e =>
            have hE := ihE env e f' hle'
            simp only [evalCoreReqOpt]
            cases he : evalCoreExpr prog fuel env e with
            | ok v => simp only [hE.1 v he]; exact evalMono_refl _
            | trap => simp only [hE.2 he]; exact evalMono_refl _
            | outOfFuel => exact evalMono_oof _),
      -- 3. evalCoreArgs
      (fun env args fuel' hle => by
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hle' : fuel ≤ f' := by omega
          cases args with
          | nil => exact evalMono_refl _
          | cons a rest =>
            have hE := ihE env a f' hle'
            have hA := ihA env rest f' hle'
            simp only [evalCoreArgs]
            cases ha : evalCoreExpr prog fuel env a with
            | ok v =>
              simp only [hE.1 v ha]
              cases hr : evalCoreArgs prog fuel env rest with
              | ok vs => simp only [hA.1 vs hr]; exact evalMono_refl _
              | trap => simp only [hA.2 hr]; exact evalMono_refl _
              | outOfFuel => exact evalMono_oof _
            | trap => simp only [hE.2 ha]; exact evalMono_refl _
            | outOfFuel => exact evalMono_oof _),
      -- 4. evalCoreStmt
      (fun env s fuel' hle => by
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hle' : fuel ≤ f' := by omega
          cases s with
          | letBind nm rhs =>
            have hE := ihE env rhs f' hle'
            simp only [evalCoreStmt]
            cases hr : evalCoreExpr prog fuel env rhs with
            | ok rv => simp only [hE.1 rv hr]; exact stmtMono_refl _
            | trap => simp only [hE.2 hr]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _
          | assign nm rhs =>
            have hE := ihE env rhs f' hle'
            simp only [evalCoreStmt]
            cases hr : evalCoreExpr prog fuel env rhs with
            | ok rv => simp only [hE.1 rv hr]; exact stmtMono_refl _
            | trap => simp only [hE.2 hr]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _
          | ifStmt cond tb eb =>
            have hC := ihE env cond f' hle'
            simp only [evalCoreStmt]
            cases hc : evalCoreExpr prog fuel env cond with
            | ok cv =>
              simp only [hC.1 cv hc]
              cases cv with
              | vBool b =>
                cases b with
                | true =>
                  have hB := ihSS env tb f' hle'
                  cases hb : evalCoreStmts prog fuel env tb with
                  | cont e' => simp only [hB.1 e' hb]; exact stmtMono_refl _
                  | ret rv => simp only [hB.2.1 rv hb]; exact stmtMono_refl _
                  | trap => simp only [hB.2.2 hb]; exact stmtMono_refl _
                  | outOfFuel => exact stmtMono_oof _
                | false =>
                  have hB := ihSS env eb f' hle'
                  cases hb : evalCoreStmts prog fuel env eb with
                  | cont e' => simp only [hB.1 e' hb]; exact stmtMono_refl _
                  | ret rv => simp only [hB.2.1 rv hb]; exact stmtMono_refl _
                  | trap => simp only [hB.2.2 hb]; exact stmtMono_refl _
                  | outOfFuel => exact stmtMono_oof _
              | vInt _ | vF32 _ => exact stmtMono_refl _
            | trap => simp only [hC.2 hc]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _
          | whileStmt cond inv body =>
            have hI := ihR env inv f' hle'
            simp only [evalCoreStmt]
            cases hi : evalCoreReqOpt prog fuel env inv with
            | ok u =>
              cases u; simp only [hI.1 () hi]
              have hC := ihE env cond f' hle'
              cases hc : evalCoreExpr prog fuel env cond with
              | ok cv =>
                simp only [hC.1 cv hc]
                cases cv with
                | vBool b =>
                  cases b with
                  | false => exact stmtMono_refl _
                  | true =>
                    have hB := ihSS env body f' hle'
                    cases hb : evalCoreStmts prog fuel env body with
                    | cont e' =>
                      simp only [hB.1 e' hb]
                      exact ihS (restoreScope env.length e') (.whileStmt cond inv body) f' hle'
                    | ret rv => simp only [hB.2.1 rv hb]; exact stmtMono_refl _
                    | trap => simp only [hB.2.2 hb]; exact stmtMono_refl _
                    | outOfFuel => exact stmtMono_oof _
                | vInt _ | vF32 _ => exact stmtMono_refl _
              | trap => simp only [hC.2 hc]; exact stmtMono_refl _
              | outOfFuel => exact stmtMono_oof _
            | trap => simp only [hI.2 hi]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _
          | ret val =>
            have hE := ihE env val f' hle'
            simp only [evalCoreStmt]
            cases hr : evalCoreExpr prog fuel env val with
            | ok rv => simp only [hE.1 rv hr]; exact stmtMono_refl _
            | trap => simp only [hE.2 hr]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _),
      -- 5. evalCoreStmts
      (fun env ss fuel' hle => by
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hle' : fuel ≤ f' := by omega
          cases ss with
          | nil => exact stmtMono_refl _
          | cons s rest =>
            have hS := ihS env s f' hle'
            simp only [evalCoreStmts]
            cases hs : evalCoreStmt prog fuel env s with
            | cont e' =>
              simp only [hS.1 e' hs]
              exact ihSS e' rest f' hle'
            | ret rv => simp only [hS.2.1 rv hs]; exact stmtMono_refl _
            | trap => simp only [hS.2.2 hs]; exact stmtMono_refl _
            | outOfFuel => exact stmtMono_oof _)
    ⟩

theorem evalCoreFn_fuel_mono {prog : WrelaCore} {fuel fuel' : Nat} {fnName : String}
    {args : List CoreVal} {v : CoreVal}
    (h : evalCoreFn prog fuel fnName args = .ok v) (hle : fuel ≤ fuel') :
    evalCoreFn prog fuel' fnName args = .ok v := by
  cases fuel with
  | zero => cases h
  | succ f =>
    cases fuel' with
    | zero => omega
    | succ f' =>
      simp only [evalCoreFn] at h ⊢
      cases hfn : lookupCoreFn prog fnName with
      | none => simp [hfn] at h
      | some fn =>
        simp only [hfn] at h ⊢
        cases hbp : bindCoreParams fn.params args with
        | none => simp [hbp] at h
        | some fnEnv =>
          simp only [hbp] at h ⊢
          cases hb : evalCoreStmts prog f fnEnv fn.body with
          | ret rv =>
            simp only [hb] at h
            simp only [(evalCoreAll_fuel_mono prog f).2.2.2.2 fnEnv fn.body f' (by omega) |>.2.1 rv hb]
            exact h
          | cont _ => simp [hb] at h
          | trap => simp [hb] at h
          | outOfFuel => simp [hb] at h

/-- Determinism of `evalCoreFn`: any two terminating runs produce the identical `CoreVal`. -/
theorem evalCoreFn_det {prog : WrelaCore} {f1 f2 : Nat} {fnName : String}
    {args : List CoreVal} {v1 v2 : CoreVal}
    (h1 : evalCoreFn prog f1 fnName args = .ok v1)
    (h2 : evalCoreFn prog f2 fnName args = .ok v2) : v1 = v2 := by
  have hm1 := evalCoreFn_fuel_mono h1 (Nat.le_max_left f1 f2)
  have hm2 := evalCoreFn_fuel_mono h2 (Nat.le_max_right f1 f2)
  rw [hm1] at hm2
  injection hm2

-- ---- 3. Static Type, Scope, Return-Path & Region/Fiber/Field Safety (`checkCoreProgSema`) ----

abbrev CoreTyEnv := List (String × CoreTy)

def tyEnvLookup : CoreTyEnv → String → Option CoreTy
  | [], _ => none
  | (k, t) :: rest, nm => if k == nm then some t else tyEnvLookup rest nm

def noDupStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupStrings xs

/-- Region/layer call discipline (`Genesis.FiberBounded` / `Genesis.RegionLifetime`):
    - `fieldFn` may only call pure `fieldFn` (never `fiberFn` or `regularFn`).
    - `regularFn` may call `regularFn` or `fieldFn` (never `fiberFn`).
    - `fiberFn` may call any function, subject to global fiber call-graph acyclicity. -/
def fnKindCallAllowed (caller callee : FnKind) : Bool :=
  match caller with
  | .fieldFn =>
    match callee with
    | .fieldFn   => true
    | .regularFn => false
    | .fiberFn   => false
  | .regularFn =>
    match callee with
    | .fieldFn   => true
    | .regularFn => true
    | .fiberFn   => false
  | .fiberFn =>
    match callee with
    | .fieldFn   => true
    | .regularFn => true
    | .fiberFn   => true

def checkUnOpTy (op : CoreUnOp) (t : CoreTy) : Option CoreTy :=
  match op with
  | .neg =>
    match t with
    | .tyI64  => some .tyI64
    | .tyF32  => some .tyF32
    | .tyBool => none
  | .not =>
    match t with
    | .tyBool => some .tyBool
    | .tyI64  => none
    | .tyF32  => none

def checkBinOpTy (op : CoreBinOp) (lt rt : CoreTy) : Option CoreTy :=
  match op with
  | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor =>
    match lt, rt with
    | .tyI64, .tyI64 => some .tyI64
    | .tyI64, .tyF32 | .tyI64, .tyBool
    | .tyF32, .tyI64 | .tyF32, .tyF32 | .tyF32, .tyBool
    | .tyBool, .tyI64 | .tyBool, .tyF32 | .tyBool, .tyBool => none
  | .eq | .ne =>
    if lt == rt then some .tyBool else none
  | .lt | .le | .gt | .ge =>
    match lt, rt with
    | .tyI64, .tyI64 => some .tyBool
    | .tyI64, .tyF32 | .tyI64, .tyBool
    | .tyF32, .tyI64 | .tyF32, .tyF32 | .tyF32, .tyBool
    | .tyBool, .tyI64 | .tyBool, .tyF32 | .tyBool, .tyBool => none
  | .and | .or | .implies =>
    match lt, rt with
    | .tyBool, .tyBool => some .tyBool
    | .tyI64, .tyI64 | .tyI64, .tyF32 | .tyI64, .tyBool
    | .tyF32, .tyI64 | .tyF32, .tyF32 | .tyF32, .tyBool
    | .tyBool, .tyI64 | .tyBool, .tyF32 => none

mutual
def inferCoreExprTy (prog : WrelaCore) (callerKind : FnKind) (tenv : CoreTyEnv) :
    CoreExpr → Option CoreTy
  | .litInt n => if inI64Range n then some .tyI64 else none
  | .litBool _ => some .tyBool
  | .var nm => tyEnvLookup tenv nm
  | .unOp op arg =>
    match inferCoreExprTy prog callerKind tenv arg with
    | some t => checkUnOpTy op t
    | none => none
  | .binOp op lhs rhs =>
    match inferCoreExprTy prog callerKind tenv lhs, inferCoreExprTy prog callerKind tenv rhs with
    | some lt, some rt => checkBinOpTy op lt rt
    | some _, none | none, some _ | none, none => none
  | .call fnName args =>
    match lookupCoreFn prog fnName with
    | none => none
    | some callee =>
      if !fnKindCallAllowed callerKind callee.kind then none
      else if checkCallArgsTy prog callerKind tenv args callee.params then some callee.retTy
      else none

def checkCallArgsTy (prog : WrelaCore) (callerKind : FnKind) (tenv : CoreTyEnv) :
    List CoreExpr → List CoreParam → Bool
  | [], [] => true
  | a :: rest, p :: ps =>
    match inferCoreExprTy prog callerKind tenv a with
    | some t => (t == p.ty) && checkCallArgsTy prog callerKind tenv rest ps
    | none => false
  | [], _ :: _ => false
  | _ :: _, [] => false
end

mutual
def checkCoreStmtTy (prog : WrelaCore) (callerKind : FnKind) (retTy : CoreTy) (tenv : CoreTyEnv) :
    CoreStmt → Option CoreTyEnv
  | .letBind nm rhs =>
    match inferCoreExprTy prog callerKind tenv rhs with
    | some t => some ((nm, t) :: tenv)
    | none => none
  | .assign nm rhs =>
    match tyEnvLookup tenv nm, inferCoreExprTy prog callerKind tenv rhs with
    | some expected, some actual => if expected == actual then some tenv else none
    | some _, none | none, some _ | none, none => none
  | .ifStmt cond thenBody elseBody =>
    match inferCoreExprTy prog callerKind tenv cond with
    | some .tyBool =>
      match checkCoreStmtsTy prog callerKind retTy tenv thenBody,
            checkCoreStmtsTy prog callerKind retTy tenv elseBody with
      | some _, some _ => some tenv
      | some _, none | none, some _ | none, none => none
    | some .tyI64 | some .tyF32 | none => none
  | .whileStmt cond inv body =>
    match inferCoreExprTy prog callerKind tenv cond with
    | some .tyBool =>
      let invOk := match inv with
        | none => true
        | some ie => inferCoreExprTy prog callerKind tenv ie == some .tyBool
      if !invOk then none
      else
        match checkCoreStmtsTy prog callerKind retTy tenv body with
        | some _ => some tenv
        | none => none
    | some .tyI64 | some .tyF32 | none => none
  | .ret val =>
    match inferCoreExprTy prog callerKind tenv val with
    | some t => if t == retTy then some tenv else none
    | none => none

def checkCoreStmtsTy (prog : WrelaCore) (callerKind : FnKind) (retTy : CoreTy) (tenv : CoreTyEnv) :
    List CoreStmt → Option CoreTyEnv
  | [] => some tenv
  | s :: rest =>
    match checkCoreStmtTy prog callerKind retTy tenv s with
    | some tenv' => checkCoreStmtsTy prog callerKind retTy tenv' rest
    | none => none
end

mutual
def stmtAlwaysReturns : CoreStmt → Bool
  | .letBind _ _ => false
  | .assign _ _ => false
  | .ifStmt _ tb eb => stmtsAlwaysReturn tb && stmtsAlwaysReturn eb
  | .whileStmt _ _ _ => false
  | .ret _ => true

def stmtsAlwaysReturn : List CoreStmt → Bool
  | [] => false
  | s :: rest => stmtAlwaysReturns s || stmtsAlwaysReturn rest
end

mutual
def exprCalls : CoreExpr → List String
  | .litInt _ => []
  | .litBool _ => []
  | .var _ => []
  | .unOp _ a => exprCalls a
  | .binOp _ l r => exprCalls l ++ exprCalls r
  | .call nm args => nm :: exprListCalls args

def exprListCalls : List CoreExpr → List String
  | [] => []
  | a :: rest => exprCalls a ++ exprListCalls rest
end

def optExprCalls : Option CoreExpr → List String
  | none => []
  | some e => exprCalls e

mutual
def stmtCalls : CoreStmt → List String
  | .letBind _ rhs => exprCalls rhs
  | .assign _ rhs => exprCalls rhs
  | .ifStmt c tb eb => exprCalls c ++ stmtsCalls tb ++ stmtsCalls eb
  | .whileStmt c inv b => exprCalls c ++ optExprCalls inv ++ stmtsCalls b
  | .ret v => exprCalls v

def stmtsCalls : List CoreStmt → List String
  | [] => []
  | s :: rest => stmtCalls s ++ stmtsCalls rest
end

/-- All function calls referenced anywhere inside `fn` (body + `requires` + `ensures` + `decreases` + loop `invariant`). -/
def fnAllCalls (fn : CoreFnDecl) : List String :=
  optExprCalls fn.requiresClause ++ optExprCalls fn.ensuresClause ++
  optExprCalls fn.decreasesClause ++ stmtsCalls fn.body

/-- Deduplicated worklist BFS reachability in the static call graph (`O(N^2)` worst case):
    enqueues each existing callee at most once across the entire search, so `prog.fns.length + 1`
    steps strictly suffices for EVERY call graph (no duplicate-callee fuel flooding possible!). -/
def canReachFnWorklist (prog : WrelaCore) (target : String) :
    Nat → List String → List String → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | fuel + 1, cur :: queue, visited =>
    match lookupCoreFn prog cur with
    | none => canReachFnWorklist prog target fuel queue visited
    | some fn =>
      let callees := fnAllCalls fn
      if callees.contains target then true
      else
        let visited' := cur :: visited
        let queue' := callees.foldl (fun q c =>
          if visited'.contains c || q.contains c || (lookupCoreFn prog c).isNone then q
          else q ++ [c]) queue
        canReachFnWorklist prog target fuel queue' visited'

def canReachFn (prog : WrelaCore) (start target : String) : Bool :=
  if (lookupCoreFn prog start).isNone then false
  else canReachFnWorklist prog target (prog.fns.length + 1) [start] []

def checkCoreFnSema (prog : WrelaCore) (fn : CoreFnDecl) : Bool :=
  let paramNames := fn.params.map (·.name)
  let paramsOk := noDupStrings paramNames && !(paramNames.contains "result")
  let tenv : CoreTyEnv := fn.params.map (fun p => (p.name, p.ty))
  let reqOk := match fn.requiresClause with
    | none => true
    | some e => inferCoreExprTy prog fn.kind tenv e == some .tyBool
  let ensOk := match fn.ensuresClause with
    | none => true
    | some e => inferCoreExprTy prog fn.kind (("result", fn.retTy) :: tenv) e == some .tyBool
  let decOk := match fn.decreasesClause with
    | none => true
    | some e => inferCoreExprTy prog fn.kind tenv e == some .tyI64
  let bodyOk := (checkCoreStmtsTy prog fn.kind fn.retTy tenv fn.body).isSome
  let retOk := stmtsAlwaysReturn fn.body
  let isRecursive := canReachFn prog fn.name fn.name
  let recOk :=
    match fn.kind with
    | .fiberFn   => !isRecursive -- fiber call graph MUST be strictly acyclic (`Genesis.FiberBounded`)
    | .fieldFn   => !isRecursive -- GPU/WGSL field kernels forbid all recursion (`naga`)
    | .regularFn => (!isRecursive) || fn.decreasesClause.isSome
  paramsOk && reqOk && ensOk && decOk && bodyOk && retOk && recOk

/-- Full static well-typedness, scope, return-path, and region/fiber/field safety check. -/
def checkCoreProgSema (prog : WrelaCore) : Bool :=
  noDupStrings (prog.fns.map (·.name)) &&
  prog.fns.all (checkCoreFnSema prog)

-- ---- 4. Certificate-Checked LIA Farkas / Negative-Cycle Checker (Pure-Kernel Sound!) ----

/-- Linear inequality `∑ (c * x_v) ≤ rhs` over unbounded `Int`. -/
structure LiaAtom where
  coeffs : List (Nat × Int)
  rhs    : Int
  deriving DecidableEq

/-- Nonnegative integer Farkas multipliers `λ_j ≥ 0` certifying UNSAT. -/
structure LiaCert where
  multipliers : List Nat
  deriving DecidableEq

def evalLiaLinear (env : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (v, c) :: rest => c * env v + evalLiaLinear env rest

def evalLiaAtom (env : Nat → Int) (a : LiaAtom) : Bool :=
  decide (evalLiaLinear env a.coeffs ≤ a.rhs)

def coeffOfVar (v : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (u, c) :: rest => (if u == v then c else 0) + coeffOfVar v rest

def scaleCoeffs (m : Nat) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (v, c) :: rest => (v, Int.ofNat m * c) :: scaleCoeffs m rest

def combineAtomCoeffs : List LiaAtom → List Nat → List (Nat × Int)
  | a :: as, m :: ms => scaleCoeffs m a.coeffs ++ combineAtomCoeffs as ms
  | [], _ => []
  | _ :: _, [] => []

def combineAtomRhs : List LiaAtom → List Nat → Int
  | a :: as, m :: ms => Int.ofNat m * a.rhs + combineAtomRhs as ms
  | [], _ => 0
  | _ :: _, [] => 0

def collectAtomVars (atoms : List LiaAtom) : List Nat :=
  atoms.flatMap (fun a => a.coeffs.map Prod.fst)

/-- Pure-Kernel Farkas / negative-cycle certificate checker:
    1. `multipliers.length == atoms.length`
    2. For every variable `v` appearing in `atoms`, the combined linear coefficient is `0`.
    3. The combined right-hand side is strictly negative (`< 0`). -/
def checkLiaFarkasCert (atoms : List LiaAtom) (cert : LiaCert) : Bool :=
  let combined := combineAtomCoeffs atoms cert.multipliers
  let vars := collectAtomVars atoms
  cert.multipliers.length == atoms.length &&
  vars.all (fun v => coeffOfVar v combined == 0) &&
  decide (combineAtomRhs atoms cert.multipliers < 0)

private theorem evalLiaLinear_append (env : Nat → Int) (xs ys : List (Nat × Int)) :
    evalLiaLinear env (xs ++ ys) = evalLiaLinear env xs + evalLiaLinear env ys := by
  induction xs with
  | nil => simp [evalLiaLinear]
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    simp only [List.cons_append, evalLiaLinear, ih]
    omega

private theorem evalLiaLinear_scale (env : Nat → Int) (m : Nat) (cs : List (Nat × Int)) :
    evalLiaLinear env (scaleCoeffs m cs) = Int.ofNat m * evalLiaLinear env cs := by
  induction cs with
  | nil => simp [scaleCoeffs, evalLiaLinear]
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    simp only [scaleCoeffs, evalLiaLinear, ih]
    rw [Int.mul_add, Int.mul_assoc]

private theorem evalLiaLinear_filter_split (env : Nat → Int) (v : Nat) (cs : List (Nat × Int)) :
    evalLiaLinear env cs = coeffOfVar v cs * env v + evalLiaLinear env (cs.filter (fun p => p.1 != v)) := by
  induction cs with
  | nil => simp [evalLiaLinear, coeffOfVar]
  | cons p rest ih =>
    rcases p with ⟨u, c⟩
    by_cases huv : u = v
    · subst huv
      simp only [evalLiaLinear, coeffOfVar, beq_self_eq_true, ↓reduceIte, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true]
      rw [ih, Int.add_mul]
      omega
    · have hbeq : (u == v) = false := beq_false_of_ne huv
      have hbne : (u != v) = true := bne_iff_ne.mpr huv
      simp only [List.filter_cons, hbne, hbeq, Bool.false_eq_true, ↓reduceIte, evalLiaLinear, coeffOfVar, Int.zero_add]
      rw [ih]
      omega

private theorem coeffOfVar_filter_ne (u v : Nat) (hne : u ≠ v) (cs : List (Nat × Int)) :
    coeffOfVar u (cs.filter (fun p => p.1 != v)) = coeffOfVar u cs := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    by_cases hwv : w = v
    · subst hwv
      have huw : (w == u) = false := beq_false_of_ne hne.symm
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        coeffOfVar, huw]
      omega
    · have hbne : (w != v) = true := bne_iff_ne.mpr hwv
      simp only [List.filter_cons, hbne, ↓reduceIte, coeffOfVar, ih]

private theorem evalLiaLinear_zero_of_all_zero (env : Nat → Int) :
    ∀ (n : Nat) (cs : List (Nat × Int)), cs.length ≤ n →
      (∀ p ∈ cs, coeffOfVar p.1 cs = 0) → evalLiaLinear env cs = 0
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], _, _ => rfl
  | n + 1, (v, c) :: rest, hlen, hall => by
    have hv0 : coeffOfVar v ((v, c) :: rest) = 0 := hall (v, c) (List.mem_cons_self ..)
    rw [evalLiaLinear_filter_split env v ((v, c) :: rest), hv0]
    have hfiltLen : (((v, c) :: rest).filter (fun p => p.1 != v)).length ≤ n := by
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h1 := List.length_filter_le (fun p : Nat × Int => p.1 != v) rest
      simp only [List.length_cons] at hlen
      omega
    have hfiltZero : ∀ p ∈ (((v, c) :: rest).filter (fun p => p.1 != v)),
        coeffOfVar p.1 (((v, c) :: rest).filter (fun p => p.1 != v)) = 0 := by
      intro p hp
      rw [List.mem_filter] at hp
      have hne : p.1 ≠ v := bne_iff_ne.mp hp.2
      rw [coeffOfVar_filter_ne p.1 v hne]
      exact hall p hp.1
    rw [evalLiaLinear_zero_of_all_zero env n _ hfiltLen hfiltZero]
    omega

private theorem mem_scaleCoeffs_var {m : Nat} {cs : List (Nat × Int)} {p : Nat × Int}
    (hp : p ∈ scaleCoeffs m cs) : p.1 ∈ cs.map Prod.fst := by
  induction cs with
  | nil => simp [scaleCoeffs] at hp
  | cons q rest ih =>
    rcases q with ⟨v, c⟩
    simp only [scaleCoeffs, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

private theorem mem_combineAtomCoeffs_var : ∀ {atoms : List LiaAtom} {mults : List Nat} {p : Nat × Int},
    p ∈ combineAtomCoeffs atoms mults → p.1 ∈ collectAtomVars atoms
  | [], _, _, hp => by simp [combineAtomCoeffs] at hp
  | _ :: _, [], _, hp => by simp [combineAtomCoeffs] at hp
  | a :: as, m :: ms, p, hp => by
    simp only [combineAtomCoeffs, List.mem_append] at hp
    simp only [collectAtomVars, List.flatMap_cons, List.mem_append]
    rcases hp with h1 | h2
    · exact Or.inl (mem_scaleCoeffs_var h1)
    · exact Or.inr (mem_combineAtomCoeffs_var h2)

private theorem evalLiaLinear_combine_le (env : Nat → Int) :
    ∀ (atoms : List LiaAtom) (mults : List Nat),
      (∀ a ∈ atoms, evalLiaAtom env a = true) →
      evalLiaLinear env (combineAtomCoeffs atoms mults) ≤ combineAtomRhs atoms mults
  | [], _, _ => by simp [combineAtomCoeffs, combineAtomRhs, evalLiaLinear]
  | _ :: _, [], _ => by simp [combineAtomCoeffs, combineAtomRhs, evalLiaLinear]
  | a :: as, m :: ms, hall => by
    simp only [combineAtomCoeffs, combineAtomRhs, evalLiaLinear_append, evalLiaLinear_scale]
    have ha : evalLiaLinear env a.coeffs ≤ a.rhs := by
      have h := hall a (List.mem_cons_self ..)
      unfold evalLiaAtom at h
      exact of_decide_eq_true h
    have hmul : Int.ofNat m * evalLiaLinear env a.coeffs ≤ Int.ofNat m * a.rhs :=
      Int.mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg m)
    have hrest := evalLiaLinear_combine_le env as ms (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    omega

/-- Pure-Kernel Soundness of `checkLiaFarkasCert`:
    Any accepted Farkas / negative-cycle certificate proves the LIA system UNSAT over ALL `env : Nat → Int`! -/
theorem liaFarkasCert_sound {atoms : List LiaAtom} {cert : LiaCert}
    (hcheck : checkLiaFarkasCert atoms cert = true) :
    ∀ env : Nat → Int, ¬ (∀ a ∈ atoms, evalLiaAtom env a = true) := by
  intro env hsat
  unfold checkLiaFarkasCert at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨_, hvars⟩, hrhs⟩
  have hle := evalLiaLinear_combine_le env atoms cert.multipliers hsat
  have hzero : evalLiaLinear env (combineAtomCoeffs atoms cert.multipliers) = 0 := by
    apply evalLiaLinear_zero_of_all_zero env (combineAtomCoeffs atoms cert.multipliers).length _ (Nat.le_refl _)
    intro p hp
    exact hvars p.1 (mem_combineAtomCoeffs_var hp)
  omega

-- ---- 5. Certificate-Checked E-Graph Congruence Checker (Pure-Kernel Sound!) ----

/-- Algebraic term language for bijective cipher/E-Graph proofs. -/
inductive CoreAlgTerm where
  | var   (id : Nat)
  | const (v : BitVec 32)
  | xor   (a b : CoreAlgTerm)
  | add   (a b : CoreAlgTerm)
  | sub   (a b : CoreAlgTerm)
  | rotl  (a : CoreAlgTerm) (k : Nat)
  | rotr  (a : CoreAlgTerm) (k : Nat)
  deriving DecidableEq

def rotl32Spec (x : BitVec 32) (k : Nat) : BitVec 32 :=
  let s := k % 32
  if s == 0 then x else (x <<< s) ||| (x >>> (32 - s))

def rotr32Spec (x : BitVec 32) (k : Nat) : BitVec 32 :=
  let s := k % 32
  if s == 0 then x else (x >>> s) ||| (x <<< (32 - s))

def evalCoreAlg (env : Nat → BitVec 32) : CoreAlgTerm → BitVec 32
  | .var i     => env i
  | .const v   => v
  | .xor a b   => evalCoreAlg env a ^^^ evalCoreAlg env b
  | .add a b   => evalCoreAlg env a + evalCoreAlg env b
  | .sub a b   => evalCoreAlg env a - evalCoreAlg env b
  | .rotl a k  => rotl32Spec (evalCoreAlg env a) k
  | .rotr a k  => rotr32Spec (evalCoreAlg env a) k

/-- Pure-Kernel bit-level proof of `rotl32Spec (rotr32Spec x k) k = x` (zero `bv_decide`!). -/
private theorem rotl_rotr_cancel (x : BitVec 32) (k : Nat) :
    rotl32Spec (rotr32Spec x k) k = x := by
  unfold rotl32Spec rotr32Spec
  by_cases hs : k % 32 = 0
  · simp [hs]
  · have hlt : k % 32 < 32 := Nat.mod_lt k (by omega)
    have hgt : 0 < k % 32 := Nat.pos_of_ne_zero hs
    have hbeq : (k % 32 == 0) = false := beq_false_of_ne hs
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < k % 32
    · have h2 : 32 - k % 32 + i < 32 := by omega
      have h3 : ¬(32 - k % 32 + i < 32 - k % 32) := by omega
      have hidx : 32 - k % 32 + i - (32 - k % 32) = i := by omega
      have hge : x.getLsbD (k % 32 + (32 - k % 32 + i)) = false :=
        BitVec.getLsbD_of_ge x _ (by omega)
      simp [hi, h1, h2, h3, hidx, hge]
    · have h2 : ¬(32 - k % 32 + i < 32) := by omega
      have h3 : k % 32 + (i - k % 32) = i := by omega
      have h4 : i - k % 32 < 32 - k % 32 := by omega
      have hge1 : x.getLsbD (k % 32 + (32 - k % 32 + i)) = false :=
        BitVec.getLsbD_of_ge x _ (by omega)
      simp [hi, h1, h2, h3, h4, hge1]

/-- Pure-Kernel bit-level proof of `rotr32Spec (rotl32Spec x k) k = x` (zero `bv_decide`!). -/
private theorem rotr_rotl_cancel (x : BitVec 32) (k : Nat) :
    rotr32Spec (rotl32Spec x k) k = x := by
  unfold rotl32Spec rotr32Spec
  by_cases hs : k % 32 = 0
  · simp [hs]
  · have hlt : k % 32 < 32 := Nat.mod_lt k (by omega)
    have hgt : 0 < k % 32 := Nat.pos_of_ne_zero hs
    have hbeq : (k % 32 == 0) = false := beq_false_of_ne hs
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < 32 - k % 32
    · have h2 : k % 32 + i < 32 := by omega
      have h3 : ¬(k % 32 + i < k % 32) := by omega
      have hidx : k % 32 + i - k % 32 = i := by omega
      have hge : x.getLsbD (32 - k % 32 + (k % 32 + i)) = false :=
        BitVec.getLsbD_of_ge x _ (by omega)
      simp [hi, h1, h2, h3, hidx, hge]
    · have h2 : ¬(k % 32 + i < 32) := by omega
      have h3 : 32 - k % 32 + (i - (32 - k % 32)) = i := by omega
      have h4 : i - (32 - k % 32) < k % 32 := by omega
      have hge1 : x.getLsbD (32 - k % 32 + (k % 32 + i)) = false :=
        BitVec.getLsbD_of_ge x _ (by omega)
      simp [hi, h1, h2, h3, h4, hge1]

/-- Explicit E-Graph congruence & algebraic proof certificate tree. -/
inductive EGraphCert where
  | refl           (t : CoreAlgTerm)
  | symm           (p : EGraphCert)
  | trans          (p1 p2 : EGraphCert)
  | congXor        (p1 p2 : EGraphCert)
  | congAdd        (p1 p2 : EGraphCert)
  | congSub        (p1 p2 : EGraphCert)
  | congRotl       (p : EGraphCert) (k : Nat)
  | congRotr       (p : EGraphCert) (k : Nat)
  | xorSelf        (a : CoreAlgTerm)
  | xorZeroL       (a : CoreAlgTerm)
  | xorZeroR       (a : CoreAlgTerm)
  | xorCancelL     (a b : CoreAlgTerm)
  | xorCancelR     (a b : CoreAlgTerm)
  | xorCancelInL   (a b : CoreAlgTerm)
  | xorCancelInR   (a b : CoreAlgTerm)
  | addZeroL       (a : CoreAlgTerm)
  | addZeroR       (a : CoreAlgTerm)
  | addSubCancelL  (a b : CoreAlgTerm)
  | addSubCancelR  (a b : CoreAlgTerm)
  | subSelf        (a : CoreAlgTerm)
  | subZeroR       (a : CoreAlgTerm)
  | subAddCancelL  (a b : CoreAlgTerm)
  | subAddCancelR  (a b : CoreAlgTerm)
  | rotlZero       (a : CoreAlgTerm) (k : Nat)
  | rotrZero       (a : CoreAlgTerm) (k : Nat)
  | rotlRotrCancel (a : CoreAlgTerm) (k m : Nat)
  | rotrRotlCancel (a : CoreAlgTerm) (k m : Nat)
  deriving DecidableEq

/-- Computes the certified `(lhs, rhs)` pair of an `EGraphCert`, or `none` if malformed. -/
def verifyEGraphCert : EGraphCert → Option (CoreAlgTerm × CoreAlgTerm)
  | .refl t => some (t, t)
  | .symm p =>
    match verifyEGraphCert p with
    | some (l, r) => some (r, l)
    | none => none
  | .trans p1 p2 =>
    match verifyEGraphCert p1, verifyEGraphCert p2 with
    | some (l1, r1), some (l2, r2) => if r1 == l2 then some (l1, r2) else none
    | some _, none | none, some _ | none, none => none
  | .congXor p1 p2 =>
    match verifyEGraphCert p1, verifyEGraphCert p2 with
    | some (l1, r1), some (l2, r2) => some (.xor l1 l2, .xor r1 r2)
    | some _, none | none, some _ | none, none => none
  | .congAdd p1 p2 =>
    match verifyEGraphCert p1, verifyEGraphCert p2 with
    | some (l1, r1), some (l2, r2) => some (.add l1 l2, .add r1 r2)
    | some _, none | none, some _ | none, none => none
  | .congSub p1 p2 =>
    match verifyEGraphCert p1, verifyEGraphCert p2 with
    | some (l1, r1), some (l2, r2) => some (.sub l1 l2, .sub r1 r2)
    | some _, none | none, some _ | none, none => none
  | .congRotl p k =>
    match verifyEGraphCert p with
    | some (l, r) => some (.rotl l k, .rotl r k)
    | none => none
  | .congRotr p k =>
    match verifyEGraphCert p with
    | some (l, r) => some (.rotr l k, .rotr r k)
    | none => none
  | .xorSelf a         => some (.xor a a, .const 0#32)
  | .xorZeroL a        => some (.xor (.const 0#32) a, a)
  | .xorZeroR a        => some (.xor a (.const 0#32), a)
  | .xorCancelL a b    => some (.xor (.xor a b) b, a)
  | .xorCancelR a b    => some (.xor (.xor b a) b, a)
  | .xorCancelInL a b  => some (.xor a (.xor a b), b)
  | .xorCancelInR a b  => some (.xor a (.xor b a), b)
  | .addZeroL a        => some (.add (.const 0#32) a, a)
  | .addZeroR a        => some (.add a (.const 0#32), a)
  | .addSubCancelL a b => some (.add (.sub a b) b, a)
  | .addSubCancelR a b => some (.add b (.sub a b), a)
  | .subSelf a         => some (.sub a a, .const 0#32)
  | .subZeroR a        => some (.sub a (.const 0#32), a)
  | .subAddCancelL a b => some (.sub (.add a b) b, a)
  | .subAddCancelR a b => some (.sub (.add b a) b, a)
  | .rotlZero a k      => if k % 32 == 0 then some (.rotl a k, a) else none
  | .rotrZero a k      => if k % 32 == 0 then some (.rotr a k, a) else none
  | .rotlRotrCancel a k m => if k % 32 == m % 32 then some (.rotl (.rotr a m) k, a) else none
  | .rotrRotlCancel a k m => if k % 32 == m % 32 then some (.rotr (.rotl a m) k, a) else none

def checkEGraphCert (lhs rhs : CoreAlgTerm) (cert : EGraphCert) : Bool :=
  verifyEGraphCert cert == some (lhs, rhs)

private theorem verifyEGraphCert_sound (cert : EGraphCert) :
    ∀ {l r : CoreAlgTerm}, verifyEGraphCert cert = some (l, r) →
      ∀ env : Nat → BitVec 32, evalCoreAlg env l = evalCoreAlg env r := by
  induction cert with
  | refl t =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | symm p ih =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases hp : verifyEGraphCert p with
    | none => rw [hp] at h; cases h
    | some lr =>
      rw [hp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact (ih hp env).symm
  | trans p1 p2 ih1 ih2 =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases h1 : verifyEGraphCert p1 with
    | none => cases h2 : verifyEGraphCert p2 <;> simp [h1, h2] at h
    | some lr1 =>
      cases h2 : verifyEGraphCert p2 with
      | none => simp [h1, h2] at h
      | some lr2 =>
        rw [h1, h2] at h
        by_cases heq : lr1.2 == lr2.1
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hmid : lr1.2 = lr2.1 := beq_iff_eq.mp heq
          rw [ih1 h1 env, hmid, ih2 h2 env]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | congXor p1 p2 ih1 ih2 =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases h1 : verifyEGraphCert p1 with
    | none => cases h2 : verifyEGraphCert p2 <;> simp [h1, h2] at h
    | some lr1 =>
      cases h2 : verifyEGraphCert p2 with
      | none => simp [h1, h2] at h
      | some lr2 =>
        rw [h1, h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, ih1 h1 env, ih2 h2 env]
  | congAdd p1 p2 ih1 ih2 =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases h1 : verifyEGraphCert p1 with
    | none => cases h2 : verifyEGraphCert p2 <;> simp [h1, h2] at h
    | some lr1 =>
      cases h2 : verifyEGraphCert p2 with
      | none => simp [h1, h2] at h
      | some lr2 =>
        rw [h1, h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, ih1 h1 env, ih2 h2 env]
  | congSub p1 p2 ih1 ih2 =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases h1 : verifyEGraphCert p1 with
    | none => cases h2 : verifyEGraphCert p2 <;> simp [h1, h2] at h
    | some lr1 =>
      cases h2 : verifyEGraphCert p2 with
      | none => simp [h1, h2] at h
      | some lr2 =>
        rw [h1, h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, ih1 h1 env, ih2 h2 env]
  | congRotl p k ih =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases hp : verifyEGraphCert p with
    | none => rw [hp] at h; cases h
    | some lr =>
      rw [hp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, ih hp env]
  | congRotr p k ih =>
    intro l r h env; simp only [verifyEGraphCert] at h
    cases hp : verifyEGraphCert p with
    | none => rw [hp] at h; cases h
    | some lr =>
      rw [hp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, ih hp env]
  | xorSelf a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | xorZeroL a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | xorZeroR a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | xorCancelL a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg, BitVec.xor_assoc]
  | xorCancelR a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [evalCoreAlg]
    rw [BitVec.xor_comm (evalCoreAlg env b) (evalCoreAlg env a), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  | xorCancelInL a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [evalCoreAlg, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  | xorCancelInR a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [evalCoreAlg]
    rw [BitVec.xor_comm (evalCoreAlg env b) (evalCoreAlg env a), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  | addZeroL a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | addZeroR a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | addSubCancelL a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg, BitVec.sub_add_cancel]
  | addSubCancelR a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
  | subSelf a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | subZeroR a =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg]
  | subAddCancelL a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg]; rw [BitVec.add_sub_cancel]
  | subAddCancelR a b =>
    intro l r h env; simp only [verifyEGraphCert, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp only [evalCoreAlg]; rw [BitVec.add_comm (evalCoreAlg env b), BitVec.add_sub_cancel]
  | rotlZero a k =>
    intro l r h env; simp only [verifyEGraphCert] at h
    by_cases hk : k % 32 == 0
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg, rotl32Spec, hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | rotrZero a k =>
    intro l r h env; simp only [verifyEGraphCert] at h
    by_cases hk : k % 32 == 0
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [evalCoreAlg, rotr32Spec, hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | rotlRotrCancel a k m =>
    intro l r h env; simp only [verifyEGraphCert] at h
    by_cases hkm : k % 32 == m % 32
    · simp only [hkm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have heq : k % 32 = m % 32 := beq_iff_eq.mp hkm
      simp only [evalCoreAlg]
      have hsame : rotr32Spec (evalCoreAlg env a) m = rotr32Spec (evalCoreAlg env a) k := by
        unfold rotr32Spec; rw [heq]
      rw [hsame, rotl_rotr_cancel]
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | rotrRotlCancel a k m =>
    intro l r h env; simp only [verifyEGraphCert] at h
    by_cases hkm : k % 32 == m % 32
    · simp only [hkm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have heq : k % 32 = m % 32 := beq_iff_eq.mp hkm
      simp only [evalCoreAlg]
      have hsame : rotl32Spec (evalCoreAlg env a) m = rotl32Spec (evalCoreAlg env a) k := by
        unfold rotl32Spec; rw [heq]
      rw [hsame, rotr_rotl_cancel]
    · simp only [hkm, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Pure-Kernel Soundness of `checkEGraphCert`. -/
theorem egraphCert_sound {lhs rhs : CoreAlgTerm} {cert : EGraphCert}
    (hcheck : checkEGraphCert lhs rhs cert = true) :
    ∀ env : Nat → BitVec 32, evalCoreAlg env lhs = evalCoreAlg env rhs :=
  verifyEGraphCert_sound cert (beq_iff_eq.mp hcheck)

-- ---- 6. Certificate-Checked Propositional LRAT-RUP Checker (Pure-Kernel Sound!) ----

abbrev PropLit := Int
abbrev PropClause := List PropLit
abbrev PropCnf := List PropClause

def evalPropLit (a : Nat → Bool) (l : PropLit) : Bool :=
  if l > 0 then a l.toNat else !(a (-l).toNat)

def evalPropClause (a : Nat → Bool) (cl : PropClause) : Bool :=
  cl.any (evalPropLit a)

def evalPropCnf (a : Nat → Bool) (cnf : PropCnf) : Bool :=
  cnf.all (evalPropClause a)

def propCnfWellFormed (cnf : PropCnf) : Bool :=
  cnf.all (fun cl => cl.all (fun l => l != 0))

structure PropRupStep where
  clause   : PropClause
  hintIdxs : List Nat
  deriving DecidableEq

structure PropCert where
  steps : List PropRupStep
  deriving DecidableEq

def lookupClause : PropCnf → Nat → Option PropClause
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: rest, k + 1 => lookupClause rest k

def checkRupHints (db : PropCnf) (asgn : List PropLit) : List Nat → Bool
  | [] => false
  | idx :: rest =>
    match lookupClause db idx with
    | none => false
    | some cl =>
      let surviving := cl.filter (fun l => !(asgn.contains (-l)))
      match surviving with
      | [] => true
      | [u] => checkRupHints db (u :: asgn) rest
      | _ :: _ :: _ => false

def checkPropStep (db : PropCnf) (st : PropRupStep) : Bool :=
  st.clause.all (fun l => l != 0) &&
  checkRupHints db (st.clause.map (fun l => -l)) st.hintIdxs

def checkPropSteps (db : PropCnf) : List PropRupStep → Option PropCnf
  | [] => some db
  | st :: rest =>
    if checkPropStep db st then checkPropSteps (db ++ [st.clause]) rest
    else none

/-- Pure-Kernel LRAT-RUP UNSAT certificate checker. -/
def checkPropCert (cnf : PropCnf) (cert : PropCert) : Bool :=
  propCnfWellFormed cnf &&
  match checkPropSteps cnf cert.steps with
  | some finalDb => finalDb.contains []
  | none => false

private theorem evalPropLit_neg (a : Nat → Bool) (l : Int) (hne : l ≠ 0) :
    evalPropLit a (-l) = !(evalPropLit a l) := by
  unfold evalPropLit
  by_cases hpos : l > 0
  · have hneg : ¬(-l > 0) := by omega
    simp only [hpos, hneg, ↓reduceIte, Int.neg_neg]
  · have hneg : -l > 0 := by omega
    simp only [hpos, hneg, ↓reduceIte, Bool.not_not]

private theorem lookupClause_mem {db : PropCnf} {idx : Nat} {cl : PropClause}
    (h : lookupClause db idx = some cl) : cl ∈ db := by
  induction db generalizing idx with
  | nil => cases h
  | cons c rest ih =>
    cases idx with
    | zero => simp only [lookupClause, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    | succ k => exact List.mem_cons_of_mem _ (ih h)

private theorem checkRupHints_sound (a : Nat → Bool) (db : PropCnf)
    (hdbWf : propCnfWellFormed db = true)
    (hdbSat : evalPropCnf a db = true) :
    ∀ (hints : List Nat) (asgn : List PropLit),
      (∀ l ∈ asgn, evalPropLit a l = true) →
      checkRupHints db asgn hints = true → False
  | [], _, _, h => by cases h
  | idx :: rest, asgn, hasgn, h => by
    unfold checkRupHints at h
    cases hcl : lookupClause db idx with
    | none => simp [hcl] at h
    | some cl =>
      simp only [hcl] at h
      have hmem := lookupClause_mem hcl
      have hclSat : evalPropClause a cl = true := by
        unfold evalPropCnf at hdbSat; rw [List.all_eq_true] at hdbSat; exact hdbSat cl hmem
      have hclWf : ∀ l ∈ cl, l ≠ 0 := by
        unfold propCnfWellFormed at hdbWf; rw [List.all_eq_true] at hdbWf
        have h1 := hdbWf cl hmem; rw [List.all_eq_true] at h1
        intro l hl; exact bne_iff_ne.mp (h1 l hl)
      unfold evalPropClause at hclSat
      rw [List.any_eq_true] at hclSat
      rcases hclSat with ⟨w, hwMem, hwTrue⟩
      have hwSurv : w ∈ cl.filter (fun l => !(asgn.contains (-l))) := by
        rw [List.mem_filter]
        refine ⟨hwMem, ?_⟩
        cases hc : asgn.contains (-w) with
        | false => rfl
        | true =>
          have hnegTrue := hasgn (-w) (List.contains_iff_mem.mp hc)
          rw [evalPropLit_neg a w (hclWf w hwMem), hwTrue] at hnegTrue
          cases hnegTrue
      cases hsurv : cl.filter (fun l => !(asgn.contains (-l))) with
      | nil => rw [hsurv] at hwSurv; cases hwSurv
      | cons u tail =>
        cases tail with
        | nil =>
          rw [hsurv] at hwSurv h
          simp only [List.mem_singleton] at hwSurv
          subst hwSurv
          apply checkRupHints_sound a db hdbWf hdbSat rest (w :: asgn) _ h
          intro l hl
          simp only [List.mem_cons] at hl
          rcases hl with rfl | hrest
          · exact hwTrue
          · exact hasgn l hrest
        | cons _ _ =>
          rw [hsurv] at h; cases h

private theorem checkPropStep_sound (a : Nat → Bool) (db : PropCnf) (st : PropRupStep)
    (hdbWf : propCnfWellFormed db = true) (hdbSat : evalPropCnf a db = true)
    (hstep : checkPropStep db st = true) :
    propCnfWellFormed (db ++ [st.clause]) = true ∧ evalPropCnf a (db ++ [st.clause]) = true := by
  unfold checkPropStep at hstep
  simp only [Bool.and_eq_true] at hstep
  rcases hstep with ⟨hclWf, hrup⟩
  have hwf' : propCnfWellFormed (db ++ [st.clause]) = true := by
    unfold propCnfWellFormed at hdbWf ⊢
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hdbWf, hclWf]
  refine ⟨hwf', ?_⟩
  unfold evalPropCnf at hdbSat ⊢
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hdbSat, Bool.true_and]
  cases hclSat : evalPropClause a st.clause with
  | true => rfl
  | false =>
    exfalso
    apply checkRupHints_sound a db hdbWf hdbSat st.hintIdxs (st.clause.map (fun l => -l)) _ hrup
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨orig, horigMem, rfl⟩
    have hne : orig ≠ 0 := by
      rw [List.all_eq_true] at hclWf; exact bne_iff_ne.mp (hclWf orig horigMem)
    have hfalse : evalPropLit a orig = false := by
      cases ho : evalPropLit a orig with
      | false => rfl
      | true =>
        have htrue : evalPropClause a st.clause = true := by
          unfold evalPropClause; rw [List.any_eq_true]; exact ⟨orig, horigMem, ho⟩
        rw [htrue] at hclSat; cases hclSat
    rw [evalPropLit_neg a orig hne, hfalse]; rfl

private theorem checkPropSteps_sound (a : Nat → Bool) :
    ∀ (steps : List PropRupStep) (db finalDb : PropCnf),
      propCnfWellFormed db = true → evalPropCnf a db = true →
      checkPropSteps db steps = some finalDb →
      evalPropCnf a finalDb = true
  | [], db, finalDb, _, hsat, h => by
    simp only [checkPropSteps, Option.some.injEq] at h; subst h; exact hsat
  | st :: rest, db, finalDb, hwf, hsat, h => by
    unfold checkPropSteps at h
    cases hst : checkPropStep db st with
    | false => rw [hst] at h; simp at h
    | true =>
      simp only [hst, ↓reduceIte] at h
      rcases checkPropStep_sound a db st hwf hsat hst with ⟨hwf', hsat'⟩
      exact checkPropSteps_sound a rest (db ++ [st.clause]) finalDb hwf' hsat' h

/-- Pure-Kernel Soundness of `checkPropCert`. -/
theorem propCert_sound {cnf : PropCnf} {cert : PropCert}
    (hcheck : checkPropCert cnf cert = true) :
    ∀ a : Nat → Bool, evalPropCnf a cnf = false := by
  intro a
  cases hsat : evalPropCnf a cnf with
  | false => rfl
  | true =>
    exfalso
    unfold checkPropCert at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hwf, hsteps⟩
    cases hres : checkPropSteps cnf cert.steps with
    | none => rw [hres] at hsteps; cases hsteps
    | some finalDb =>
      rw [hres] at hsteps
      have hfinalSat := checkPropSteps_sound a cert.steps cnf finalDb hwf hsat hres
      have hmem : [] ∈ finalDb := List.contains_iff_mem.mp hsteps
      unfold evalPropCnf at hfinalSat
      rw [List.all_eq_true] at hfinalSat
      have hemp := hfinalSat [] hmem
      cases hemp

-- ---- 7. Semantic Contract (`ProgContractsSound`) & Parametric `VerifiedCoreSemantics` ----

/-- Evaluates a contract predicate expression (`requires` / `ensures`) in `env`. -/
def ContractHolds (prog : WrelaCore) (env : CoreEnv) (clause? : Option CoreExpr) : Prop :=
  match clause? with
  | none => True
  | some e => ∃ fuel, evalCoreExpr prog fuel env e = .ok (.vBool true)

/-- Requires that a contract clause is total and non-trapping (evaluates cleanly to a `Bool`). -/
def ClauseTotalNonTrap (prog : WrelaCore) (env : CoreEnv) (clause? : Option CoreExpr) : Prop :=
  match clause? with
  | none => True
  | some e =>
    (∀ fuel, evalCoreExpr prog fuel env e ≠ .trap) ∧
    (∃ fuel b, evalCoreExpr prog fuel env e = .ok (.vBool b))

/-- Requires that a `decreases` measure is total, non-trapping, and evaluates to a non-negative `i64`. -/
def DecreasesTotalNonNeg (prog : WrelaCore) (env : CoreEnv) (clause? : Option CoreExpr) : Prop :=
  match clause? with
  | none => True
  | some e =>
    (∀ fuel, evalCoreExpr prog fuel env e ≠ .trap) ∧
    (∃ fuel n, evalCoreExpr prog fuel env e = .ok (.vInt n) ∧ 0 ≤ n)

/-- Full operational contract soundness for a verified `WrelaCore` program `prog`:
    1. Static well-typedness, scope, return-path, and region/fiber/field safety (`checkCoreProgSema prog = true`).
    2. For EVERY function `fn ∈ prog.fns` and EVERY well-typed, in-range argument tuple `args`:
       a. **Non-Vacuous Total Precondition**: `fn.requiresClause` is total and non-trapping on `paramEnv`.
       b. Whenever `fn.requiresClause` holds on `paramEnv`:
          - **Well-Founded Non-Trapping Measure**: `fn.decreasesClause` is total, non-trapping, and `>= 0`.
          - **No-Trap**: `evalCoreFn prog fuel fn.name args ≠ .trap` for all `fuel` (including
            checked `i64` overflow, `div`/`rem`, loop `invariant`s, and callee `requiresClause`s!).
          - **Termination & Type Preservation**: `∃ fuel v, evalCoreFn prog fuel fn.name args = .ok v ∧ typeOfVal v = fn.retTy ∧ valWellFormed v`.
          - **Postcondition Bound to Actual Body**: whenever `evalCoreFn prog fuel fn.name args = .ok v`,
            `fn.ensuresClause` is non-trapping and holds in `(("result", v) :: paramEnv)`. -/
def ProgContractsSound (prog : WrelaCore) : Prop :=
  checkCoreProgSema prog = true ∧
  ∀ fn ∈ prog.fns, ∀ (args : List CoreVal) (paramEnv : CoreEnv),
    bindCoreParams fn.params args = some paramEnv →
    ClauseTotalNonTrap prog paramEnv fn.requiresClause ∧
    (ContractHolds prog paramEnv fn.requiresClause →
      DecreasesTotalNonNeg prog paramEnv fn.decreasesClause ∧
      (∀ fuel, evalCoreFn prog fuel fn.name args ≠ .trap) ∧
      (∃ fuel v, evalCoreFn prog fuel fn.name args = .ok v ∧ typeOfVal v = fn.retTy ∧ valWellFormed v) ∧
      (∀ fuel v, evalCoreFn prog fuel fn.name args = .ok v →
        ClauseTotalNonTrap prog (envBind paramEnv "result" v) fn.ensuresClause ∧
        ContractHolds prog (envBind paramEnv "result" v) fn.ensuresClause))

/-- Canonical Stage A/B positive program (`clamp_nonneg` from `Wrela.Spec.Grammar`):
    `pub fn clamp_nonneg(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x; }` -/
def canonicalCoreProg : WrelaCore :=
  canonicalCoreAst

/-- Countably infinite parametric `let` + checked arithmetic + `requires`/`ensures` family
    over arbitrary `fnName : String` and `k ∈ [0, 1000000]`. -/
def mkAddConstProg (fnName : String) (k : Int) : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := fnName
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "x")) (.binOp .le (.var "x") (.litInt 1000000)))
    ensuresClause := some (.binOp .le (.litInt 0) (.var "result"))
    decreasesClause := none
    body := [.letBind "y" (.binOp .add (.var "x") (.litInt k)), .ret (.var "y")]
  }]
}

/-- Countably infinite parametric `while` + `invariant` + `assign` family
    over arbitrary `fnName : String` and `k ∈ [0, 1000000]`. -/
def mkWhileCountdownProg (fnName : String) (k : Int) : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := fnName
    params := [{ name := "n", ty := .tyI64 }], retTy := .tyI64
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "n")) (.binOp .le (.var "n") (.litInt k)))
    ensuresClause := some (.binOp .eq (.var "result") (.litInt 0))
    decreasesClause := none
    body := [
      .whileStmt (.binOp .gt (.var "n") (.litInt 0))
        (some (.binOp .ge (.var "n") (.litInt 0)))
        [.assign "n" (.binOp .sub (.var "n") (.litInt 1))],
      .ret (.var "n")
    ]
  }]
}

/-- Countably infinite parametric recursive `decreases` family
    over arbitrary `fnName : String` and `k ∈ [0, 1000000]`. -/
def mkCountdownRecProg (fnName : String) (k : Int) : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := fnName
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "x")) (.binOp .le (.var "x") (.litInt k)))
    ensuresClause := some (.binOp .eq (.var "result") (.litInt 0))
    decreasesClause := some (.var "x")
    body := [
      .ifStmt (.binOp .eq (.var "x") (.litInt 0))
        [.ret (.litInt 0)]
        [.ret (.call fnName [.binOp .sub (.var "x") (.litInt 1)])]
    ]
  }]
}

/-- Canonical `GenesisObs` for a `WrelaCore` program under a verifier decision. -/
def coreVerifierObs (ok : Bool) (prog : WrelaCore) : GenesisObs :=
  let g := specObserveGrammar prog
  { g with
    outputWords := (if ok then 1#32 else 0#32) :: g.outputWords
    enclosureValid := ok }

/-- Implementation bundle for Stage B (`Sema` + `VCGen` + certificate-emitting solvers). -/
structure CoreVerifierImpl where
  verifyProg     : WrelaCore → Bool
  proveLiaUnsat  : List LiaAtom → Option LiaCert
  proveEGraphEq  : CoreAlgTerm → CoreAlgTerm → Option EGraphCert
  provePropUnsat : PropCnf → Option PropCert
  observe        : WrelaCore → GenesisObs

/-- Non-vacuous countably-infinite parametric Stage B verification contract directly binding
    production `CoreVerifierImpl` to `ProgContractsSound`, all 3 Pure-Kernel certificate checkers,
    infinite parametric acceptance families (over `String`, `Nat`, `Int`), and `Genesis.ExactBitDet`. -/
structure VerifiedCoreSemantics (impl : CoreVerifierImpl) : Prop where
  verifySound        : ∀ prog, impl.verifyProg prog = true → ProgContractsSound prog
  verifyAcceptsCanon : impl.verifyProg canonicalCoreProg = true
  verifyAddFamily    : ∀ (fnName : String) (k : Int), 0 ≤ k → k ≤ 1000000 →
                         impl.verifyProg (mkAddConstProg fnName k) = true
  verifyWhileFamily  : ∀ (fnName : String) (k : Int), 0 ≤ k → k ≤ 1000000 →
                         impl.verifyProg (mkWhileCountdownProg fnName k) = true
  verifyRecFamily    : ∀ (fnName : String) (k : Int), 0 ≤ k → k ≤ 1000000 →
                         impl.verifyProg (mkCountdownRecProg fnName k) = true
  liaCertSound       : ∀ atoms cert, impl.proveLiaUnsat atoms = some cert →
                         checkLiaFarkasCert atoms cert = true
  liaParametric      : ∀ (v : Nat) (a b : Int), a > b →
                         ∃ cert, impl.proveLiaUnsat
                           [{ coeffs := [(v, 1)], rhs := b }, { coeffs := [(v, -1)], rhs := -a }] = some cert
  egraphCertSound    : ∀ l r cert, impl.proveEGraphEq l r = some cert →
                         checkEGraphCert l r cert = true
  egraphParametric   : ∀ (v k : Nat),
                         ∃ cert, impl.proveEGraphEq
                           (.xor (.rotl (.rotr (.var v) k) k) (.const 0#32)) (.var v) = some cert
  propCertSound      : ∀ cnf cert, impl.provePropUnsat cnf = some cert →
                         checkPropCert cnf cert = true
  propParametric     : ∀ (v : Nat), v > 0 →
                         ∃ cert, impl.provePropUnsat [[Int.ofNat v], [-Int.ofNat v]] = some cert
  obsExact           : ∀ prog, impl.observe prog = coreVerifierObs (impl.verifyProg prog) prog
  obsDet             : ExactBitDet (fun prog => (impl.observe prog).outputWords)
                                   (fun prog => (coreVerifierObs (impl.verifyProg prog) prog).outputWords)

-- ---- 8. Positive & Negative Witnesses (`witness_accept_*` & `witness_reject_*`) ----

/-- Positive witness: `canonicalCoreProg` (`clamp_nonneg(5)`) evaluates cleanly to `5`. -/
theorem witness_accept_canonical_eval :
    evalCoreFn canonicalCoreProg 16 "clamp_nonneg" [.vInt 5] = .ok (.vInt 5) := by
  decide

/-- Positive witness: `mkCountdownRecProg "countdown_k" 10` (`countdown_k(3)`) terminates cleanly at `0`. -/
theorem witness_accept_countdown_eval :
    evalCoreFn (mkCountdownRecProg "countdown_k" 10) 64 "countdown_k" [.vInt 3] = .ok (.vInt 0) := by
  decide

/-- Positive witness: lexical block scoping prevents `let x = true;` inside `if` from leaking. -/
def scopedShadowProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "scoped_shadow"
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [
      .ifStmt (.litBool true) [.letBind "x" (.litBool true)] [],
      .ret (.binOp .add (.var "x") (.litInt 1))
    ]
  }]
}

theorem witness_accept_lexical_block_scope :
    checkCoreProgSema scopedShadowProg = true ∧
    evalCoreFn scopedShadowProg 16 "scoped_shadow" [.vInt 5] = .ok (.vInt 6) := by
  decide

/-- Positive witness: short-circuiting `&&` and `==>` avoid trapping on guarded `10 / b`. -/
def shortCircuitProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "guarded"
    params := [{ name := "b", ty := .tyI64 }], retTy := .tyBool
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [.ret (.binOp .and (.binOp .ne (.var "b") (.litInt 0)) (.binOp .gt (.binOp .div (.litInt 10) (.var "b")) (.litInt 0)))]
  }]
}

theorem witness_accept_short_circuit_and :
    evalCoreFn shortCircuitProg 16 "guarded" [.vInt 0] = .ok (.vBool false) := by
  decide

/-- Positive witness: Farkas certificate proves `x ≤ 5 ∧ -x ≤ -6` UNSAT. -/
theorem witness_accept_lia_farkas_cert :
    checkLiaFarkasCert
      [{ coeffs := [(0, 1)], rhs := 5 }, { coeffs := [(0, -1)], rhs := -6 }]
      { multipliers := [1, 1] } = true := by
  decide

/-- Positive witness: E-Graph certificate proves `rotl(rotr(x, 7), 7) ^ 0 = x`. -/
theorem witness_accept_egraph_cert :
    checkEGraphCert
      (.xor (.rotl (.rotr (.var 0) 7) 7) (.const 0#32))
      (.var 0)
      (.trans (.xorZeroR (.rotl (.rotr (.var 0) 7) 7)) (.rotlRotrCancel (.var 0) 7 7)) = true := by
  decide

/-- Positive witness: LRAT-RUP certificate proves `(x1) ∧ (¬x1)` UNSAT. -/
theorem witness_accept_prop_rup_cert :
    checkPropCert [[1], [-1]] { steps := [{ clause := [], hintIdxs := [0, 1] }] } = true := by
  decide

/-- Negative witness 1: broken `ensures` (`requires x >= 0 ensures result >= 0 { return -1; }`)
    violates `ProgContractsSound`. -/
def badEnsuresFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "bad_ens"
  params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
  requiresClause := some (.binOp .ge (.var "x") (.litInt 0))
  ensuresClause := some (.binOp .ge (.var "result") (.litInt 0))
  decreasesClause := none
  body := [.ret (.litInt (-1))]
}

def badEnsuresProg : WrelaCore := { fns := [badEnsuresFn] }

theorem witness_reject_core_bad_ensures : ¬ ProgContractsSound badEnsuresProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badEnsuresFn (List.mem_cons_self ..) [.vInt 0] [("x", .vInt 0)] (by decide)).2
    ⟨4, by decide⟩
  rcases hfn with ⟨_, _, _, hens⟩
  have hret : evalCoreFn badEnsuresProg 8 "bad_ens" [.vInt 0] = .ok (.vInt (-1)) := by decide
  have hc := (hens 8 (.vInt (-1)) hret).2
  rcases hc with ⟨fuel, htrue⟩
  have hfalse : evalCoreExpr badEnsuresProg 4 (envBind [("x", .vInt 0)] "result" (.vInt (-1)))
      (.binOp .ge (.var "result") (.litInt 0)) = .ok (.vBool false) := by decide
  have hm1 := (evalCoreAll_fuel_mono badEnsuresProg fuel).1 _ _ (max fuel 4) (Nat.le_max_left ..) |>.1 _ htrue
  have hm2 := (evalCoreAll_fuel_mono badEnsuresProg 4).1 _ _ (max fuel 4) (Nat.le_max_right ..) |>.1 _ hfalse
  rw [hm1] at hm2; cases hm2

/-- Negative witness 2: division by zero traps and violates `ProgContractsSound`. -/
def badDivZeroFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "divz"
  params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
  requiresClause := none, ensuresClause := none, decreasesClause := none
  body := [.ret (.binOp .div (.litInt 1) (.litInt 0))]
}

def badDivZeroProg : WrelaCore := { fns := [badDivZeroFn] }

theorem witness_reject_core_div_by_zero : ¬ ProgContractsSound badDivZeroProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badDivZeroFn (List.mem_cons_self ..) [.vInt 0] [("x", .vInt 0)] (by decide)).2 trivial
  exact hfn.2.1 8 (by decide)

/-- Negative witness 3: trapping `requiresClause` (`requires (1 / 0) == 0`) violates `ProgContractsSound`! -/
def badTrapReqFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "trap_req"
  params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
  requiresClause := some (.binOp .eq (.binOp .div (.litInt 1) (.litInt 0)) (.litInt 0))
  ensuresClause := none, decreasesClause := none
  body := [.ret (.litInt 0)]
}

def badTrapReqProg : WrelaCore := { fns := [badTrapReqFn] }

theorem witness_reject_core_trapping_requires : ¬ ProgContractsSound badTrapReqProg := by
  intro ⟨_, hfns⟩
  have hreq := (hfns badTrapReqFn (List.mem_cons_self ..) [.vInt 0] [("x", .vInt 0)] (by decide)).1
  exact hreq.1 8 (by decide)

/-- Negative witness 4: false `while` loop `invariant` traps operationally and violates `ProgContractsSound`! -/
def badFalseInvFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "bad_inv"
  params := [{ name := "n", ty := .tyI64 }], retTy := .tyI64
  requiresClause := none, ensuresClause := none, decreasesClause := none
  body := [.whileStmt (.litBool false) (some (.litBool false)) [], .ret (.var "n")]
}

def badFalseInvProg : WrelaCore := { fns := [badFalseInvFn] }

theorem witness_reject_core_false_invariant : ¬ ProgContractsSound badFalseInvProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badFalseInvFn (List.mem_cons_self ..) [.vInt 0] [("n", .vInt 0)] (by decide)).2 trivial
  exact hfn.2.1 8 (by decide)

/-- Negative witness 5: interprocedural caller violating callee `requiresClause` traps and violates `ProgContractsSound`! -/
def badCalleeFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "pos_only"
  params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
  requiresClause := some (.binOp .gt (.var "x") (.litInt 0))
  ensuresClause := none, decreasesClause := none
  body := [.ret (.var "x")]
}

def badCallerFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "bad_caller"
  params := [], retTy := .tyI64
  requiresClause := none, ensuresClause := none, decreasesClause := none
  body := [.ret (.call "pos_only" [.litInt (-1)])]
}

def badCalleePrecondProg : WrelaCore := { fns := [badCalleeFn, badCallerFn] }

theorem witness_reject_core_bad_callee_precond : ¬ ProgContractsSound badCalleePrecondProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badCallerFn (List.mem_cons_of_mem _ (List.mem_cons_self ..)) [] [] (by decide)).2 trivial
  exact hfn.2.1 16 (by decide)

/-- Negative witness 6: undeclared variable read rejected by `checkCoreProgSema`. -/
def badUndeclaredProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "undef"
    params := [], retTy := .tyI64
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [.ret (.var "z")]
  }]
}

theorem witness_reject_core_undeclared_var : checkCoreProgSema badUndeclaredProg = false := by
  decide

/-- Negative witness 7: return type mismatch rejected by `checkCoreProgSema`. -/
def badTypeProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "bad_ty"
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyBool
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [.ret (.var "x")]
  }]
}

theorem witness_reject_core_type_mismatch : checkCoreProgSema badTypeProg = false := by
  decide

/-- Negative witness 8: region/layer violation (`field fn` calling `fiber fn`) rejected by `checkCoreProgSema`. -/
def badFieldCallsFiberProg : WrelaCore := {
  fns := [
    { isPub := true, kind := .fiberFn, name := "fib"
      params := [], retTy := .tyI64
      requiresClause := none, ensuresClause := none, decreasesClause := none
      body := [.ret (.litInt 1)] },
    { isPub := true, kind := .fieldFn, name := "fld"
      params := [], retTy := .tyI64
      requiresClause := none, ensuresClause := none, decreasesClause := none
      body := [.ret (.call "fib" [])] }
  ]
}

theorem witness_reject_core_field_calls_fiber : checkCoreProgSema badFieldCallsFiberProg = false := by
  decide

/-- Negative witness 9: fiber recursion hidden inside a `while` loop `invariant` rejected by `checkCoreProgSema`! -/
def badFiberCycleProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .fiberFn, name := "fib_cyc"
    params := [], retTy := .tyI64
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [
      .whileStmt (.litBool false) (some (.binOp .eq (.call "fib_cyc" []) (.litInt 0))) [],
      .ret (.litInt 0)
    ]
  }]
}

theorem witness_reject_core_fiber_cycle : checkCoreProgSema badFiberCycleProg = false := by
  decide

/-- Negative witness 10: recursive `fieldFn` rejected by `checkCoreProgSema` (GPU/WGSL forbids recursion). -/
def badFieldRecProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .fieldFn, name := "fld_rec"
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
    requiresClause := none, ensuresClause := none, decreasesClause := some (.var "x")
    body := [.ifStmt (.binOp .le (.var "x") (.litInt 0)) [.ret (.litInt 0)] [.ret (.call "fld_rec" [.binOp .sub (.var "x") (.litInt 1)])]]
  }]
}

theorem witness_reject_core_field_rec : checkCoreProgSema badFieldRecProg = false := by
  decide

/-- Negative witness 11: missing return path rejected by `checkCoreProgSema`. -/
def badMissingRetProg : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "no_ret"
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
    requiresClause := none, ensuresClause := none, decreasesClause := none
    body := [.ifStmt (.binOp .gt (.var "x") (.litInt 0)) [.ret (.litInt 1)] []]
  }]
}

theorem witness_reject_core_missing_return : checkCoreProgSema badMissingRetProg = false := by
  decide

/-- Negative witness 12: non-terminating recursion (`decreases 1 { return inf(x); }`) violates `ProgContractsSound`. -/
def badNonTermFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "inf"
  params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64
  requiresClause := none, ensuresClause := none, decreasesClause := some (.litInt 1)
  body := [.ret (.call "inf" [.var "x"])]
}

def badNonTermProg : WrelaCore := { fns := [badNonTermFn] }

private theorem lookup_badNonTerm : lookupCoreFn badNonTermProg "inf" = some badNonTermFn := rfl
private theorem bind_badNonTerm (x : Int) (hx : inI64Range x = true) :
    bindCoreParams badNonTermFn.params [.vInt x] = some [("x", .vInt x)] := by
  simp [bindCoreParams, badNonTermFn, typeOfVal, valWellFormed, hx]
private theorem eval_args_badNonTerm (k : Nat) (x : Int) :
    evalCoreArgs badNonTermProg (k + 3) [("x", .vInt x)] [.var "x"] = .ok [.vInt x] := rfl
private theorem eval_req_badNonTerm (k : Nat) (env : CoreEnv) :
    evalCoreReqOpt badNonTermProg (k + 3) env none = .ok () := rfl

private theorem inf_expr_never_ok : ∀ fuel (x : Int), inI64Range x = true → ∀ (v : CoreVal),
    evalCoreExpr badNonTermProg fuel [("x", .vInt x)] (.call "inf" [.var "x"]) ≠ .ok v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro x hx v h
    match n with
    | 0 | 1 | 2 => cases h
    | 3 =>
      simp only [evalCoreExpr, evalCoreArgs, envLookup, lookup_badNonTerm] at h
      dsimp only [badNonTermFn] at h
      simp only [evalCoreReqOpt, evalCoreStmts, evalCoreStmt, evalCoreExpr] at h
      cases hbp : bindCoreParams [{ name := "x", ty := CoreTy.tyI64 }] [CoreVal.vInt x] with
      | none => simp [hbp] at h
      | some _ => simp [hbp] at h
    | k + 4 =>
      simp only [evalCoreExpr, eval_args_badNonTerm, lookup_badNonTerm, bind_badNonTerm x hx] at h
      dsimp only [badNonTermFn] at h
      rw [eval_req_badNonTerm k [("x", .vInt x)]] at h
      simp only [evalCoreStmts, evalCoreStmt] at h
      cases hrec : evalCoreExpr badNonTermProg (k + 1) [("x", .vInt x)] (.call "inf" [.var "x"]) with
      | ok rv => exact ih (k + 1) (by omega) x hx rv hrec
      | trap => simp [hrec] at h
      | outOfFuel => simp [hrec] at h

private theorem inf_never_ok : ∀ fuel (x : Int), inI64Range x = true → ∀ (v : CoreVal),
    evalCoreFn badNonTermProg fuel "inf" [.vInt x] ≠ .ok v := by
  intro fuel x hx v h
  match fuel with
  | 0 => cases h
  | 1 =>
    simp only [evalCoreFn, lookup_badNonTerm, bind_badNonTerm x hx] at h
    dsimp only [badNonTermFn] at h
    simp [evalCoreStmts] at h
  | 2 =>
    simp only [evalCoreFn, lookup_badNonTerm, bind_badNonTerm x hx] at h
    dsimp only [badNonTermFn] at h
    simp [evalCoreStmts, evalCoreStmt] at h
  | k + 3 =>
    simp only [evalCoreFn, lookup_badNonTerm, bind_badNonTerm x hx] at h
    dsimp only [badNonTermFn] at h
    simp only [evalCoreStmts, evalCoreStmt] at h
    cases hrec : evalCoreExpr badNonTermProg k [("x", .vInt x)] (.call "inf" [.var "x"]) with
    | ok rv => exact inf_expr_never_ok k x hx rv hrec
    | trap => simp [hrec] at h
    | outOfFuel => simp [hrec] at h

theorem witness_reject_core_nonterminating_rec : ¬ ProgContractsSound badNonTermProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badNonTermFn (List.mem_cons_self ..) [.vInt 0] [("x", .vInt 0)] (by decide)).2 trivial
  rcases hfn.2.2.1 with ⟨fuel, v, hok, _, _⟩
  exact inf_never_ok fuel 0 (by decide) v hok

/-- Negative witness 13: signed 64-bit integer overflow (`i64Max + 1`) traps and violates `ProgContractsSound`! -/
def badOverflowFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "ovf"
  params := [], retTy := .tyI64
  requiresClause := none, ensuresClause := none, decreasesClause := none
  body := [.ret (.binOp .add (.litInt i64Max) (.litInt 1))]
}

def badOverflowProg : WrelaCore := { fns := [badOverflowFn] }

theorem witness_reject_core_i64_overflow : ¬ ProgContractsSound badOverflowProg := by
  intro ⟨_, hfns⟩
  have hfn := (hfns badOverflowFn (List.mem_cons_self ..) [] [] (by decide)).2 trivial
  exact hfn.2.1 8 (by decide)

/-- Negative witness 14: 3-node multi-call fiber cycle (duplicate callee flooding) rejected by `checkCoreProgSema`! -/
def badFiber3CycleProg : WrelaCore := {
  fns := [
    { isPub := true, kind := .fiberFn, name := "a"
      params := [], retTy := .tyI64
      requiresClause := none, ensuresClause := none, decreasesClause := none
      body := [.ret (.binOp .add (.binOp .add (.call "b" []) (.call "b" [])) (.call "b" []))] },
    { isPub := true, kind := .fiberFn, name := "b"
      params := [], retTy := .tyI64
      requiresClause := none, ensuresClause := none, decreasesClause := none
      body := [.ret (.binOp .add (.binOp .add (.call "c" []) (.call "c" [])) (.call "c" []))] },
    { isPub := true, kind := .fiberFn, name := "c"
      params := [], retTy := .tyI64
      requiresClause := none, ensuresClause := none, decreasesClause := none
      body := [.ret (.binOp .add (.binOp .add (.call "a" []) (.call "a" [])) (.call "a" []))] }
  ]
}

theorem witness_reject_core_fiber_3cycle_multicall : checkCoreProgSema badFiber3CycleProg = false := by
  decide

/-- Negative witness 15: trapping `decreases (1 / 0)` violates `ProgContractsSound`! -/
def badTrapDecFn : CoreFnDecl := {
  isPub := true, kind := .regularFn, name := "trap_dec"
  params := [], retTy := .tyI64
  requiresClause := none, ensuresClause := none
  decreasesClause := some (.binOp .div (.litInt 1) (.litInt 0))
  body := [.ret (.litInt 0)]
}

def badTrapDecProg : WrelaCore := { fns := [badTrapDecFn] }

theorem witness_reject_core_trapping_decreases : ¬ ProgContractsSound badTrapDecProg := by
  intro ⟨_, hfns⟩
  have hdec := ((hfns badTrapDecFn (List.mem_cons_self ..) [] [] (by decide)).2 trivial).1
  exact hdec.1 8 (by decide)

/-- Negative witness 14: forged Farkas certificate on satisfiable `x ≤ 5` rejected. -/
theorem witness_reject_lia_forged_cert :
    ∀ cert : LiaCert, checkLiaFarkasCert [{ coeffs := [(0, 1)], rhs := 5 }] cert = false := by
  intro cert
  cases h : checkLiaFarkasCert [{ coeffs := [(0, 1)], rhs := 5 }] cert with
  | false => rfl
  | true =>
    exfalso
    exact liaFarkasCert_sound h (fun _ => 0) (by intro a ha; simp at ha; subst ha; decide)

/-- Negative witness 15: forged E-Graph certificate claiming `x ^ 1 = x` rejected. -/
theorem witness_reject_egraph_forged_cert :
    ∀ cert : EGraphCert, checkEGraphCert (.xor (.var 0) (.const 1#32)) (.var 0) cert = false := by
  intro cert
  cases h : checkEGraphCert (.xor (.var 0) (.const 1#32)) (.var 0) cert with
  | false => rfl
  | true =>
    exfalso
    have heq := egraphCert_sound h (fun _ => 0#32)
    exact absurd heq (by decide)

/-- Negative witness 16: forged LRAT-RUP certificate on satisfiable `[[1]]` rejected. -/
theorem witness_reject_prop_forged_cert :
    ∀ cert : PropCert, checkPropCert [[1]] cert = false := by
  intro cert
  cases h : checkPropCert [[1]] cert with
  | false => rfl
  | true =>
    exfalso
    have hfalse := propCert_sound h (fun _ => true)
    exact absurd hfalse (by decide)

/-- Negative witness 17: evil rubber-stamp verifier (`fun _ => true`) fails `VerifiedCoreSemantics`. -/
theorem witness_reject_core_evil_always_true :
    ¬ VerifiedCoreSemantics {
        verifyProg := fun _ => true
        proveLiaUnsat := fun _ => none
        proveEGraphEq := fun _ _ => none
        provePropUnsat := fun _ => none
        observe := fun p => coreVerifierObs true p
      } := by
  intro hv
  exact witness_reject_core_bad_ensures (hv.verifySound badEnsuresProg rfl)

/-- Negative witness 18: evil finite lookup-table + trivial-cert stub fails `VerifiedCoreSemantics`! -/
theorem witness_reject_core_evil_allowlist_stub :
    ¬ VerifiedCoreSemantics {
        verifyProg := fun p => p.fns.length == 1 && (p.fns.map (·.name) == ["clamp_nonneg"])
        proveLiaUnsat := fun atoms => if atoms == [{ coeffs := [], rhs := -1 }] then some { multipliers := [1] } else none
        proveEGraphEq := fun l r => if l == .var 0 && r == .var 0 then some (.refl (.var 0)) else none
        provePropUnsat := fun cnf => if cnf == [[]] then some { steps := [] } else none
        observe := fun p => coreVerifierObs (p.fns.length == 1 && (p.fns.map (·.name) == ["clamp_nonneg"])) p
      } := by
  intro hv
  have h := hv.verifyAddFamily "add_k" 0 (by omega) (by omega)
  cases h

end Wrela.Spec.CoreSemantics
