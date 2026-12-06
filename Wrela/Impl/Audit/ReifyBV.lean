/-
Pure Structural Reifier & Direct Re-Evaluator for `bv_decide` SAT Axioms
(`Wrela.Impl.Audit.ReifyBV`).

Implements Rule 3 Verified-SAT Tier checking without `unsafe` or `evalExpr`:
1. Verifies an axiom's type is strictly
   `Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr <e> <c>) Bool.true`.
2. Verifies `<e>` and `<c>` reference zero axioms, `unsafe`, `extern`, `partial`, or `opaque` decls.
3. Structurally reifies `<e> : BVLogicalExpr` and `<c> : String` directly from kernel `Lean.Expr`
   and executes compiled `Std.Tactic.BVDecide.Reflect.verifyBVExpr e c == true`.
-/

import Lean
import Std.Tactic.BVDecide.Reflect

namespace Wrela.Impl.Audit.ReifyBV

open Lean
open Std.Tactic.BVDecide

private def defaultFuel : Nat := 100000

/-- Collects all constant names appearing in a kernel `Expr` (bounded structural walk). -/
private def collectExprConstsAux (fuel : Nat) (e : Expr) (acc : NameSet) : Except String NameSet :=
  match fuel with
  | 0 => .error "expr traversal fuel exhausted"
  | f + 1 =>
    match e with
    | .const n _ => .ok (acc.insert n)
    | .app fn arg => do
      let acc1 ← collectExprConstsAux f fn acc
      collectExprConstsAux f arg acc1
    | .lam _ ty body _ => do
      let acc1 ← collectExprConstsAux f ty acc
      collectExprConstsAux f body acc1
    | .forallE _ ty body _ => do
      let acc1 ← collectExprConstsAux f ty acc
      collectExprConstsAux f body acc1
    | .letE _ ty val body _ => do
      let acc1 ← collectExprConstsAux f ty acc
      let acc2 ← collectExprConstsAux f val acc1
      collectExprConstsAux f body acc2
    | .mdata _ inner => collectExprConstsAux f inner acc
    | .proj _ _ inner => collectExprConstsAux f inner acc
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok acc

/-- Lean prelude pure kernel datatypes whose safe definitions carry `@[extern]` fast paths. -/
private def isPreludePureRoot (r : Name) : Bool :=
  r == `Init || r == `Std || r == `Nat || r == `Int || r == `Bool || r == `BitVec ||
  r == `Fin || r == `String || r == `Char || r == `UInt8 || r == `UInt16 ||
  r == `UInt32 || r == `UInt64 || r == `USize || r == `Array || r == `ByteArray ||
  r == `List || r == `OfNat || r == `HAdd || r == `HMul || r == `HMod || r == `HDiv ||
  r == `HSub || r == `HPow || r == `HAnd || r == `HOr || r == `HXor || r == `HShiftLeft ||
  r == `HShiftRight || r == `BEq || r == `Decidable || r == `Eq

/-- Checks that `e` and its transitive dependencies contain zero forbidden decls. -/
def checkExprPure (env : Environment) (e : Expr) : Except String Unit := do
  let roots ← collectExprConstsAux defaultFuel e {}
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) : Except String Unit :=
    match fuel, work with
    | 0, _ => .error "purity check fuel exhausted"
    | _, [] => .ok ()
    | f + 1, n :: rest =>
      if seen.contains n then
        go f rest seen
      else
        let seen' := seen.insert n
        match env.find? n with
        | none => .error s!"missing constant {n} in verifyBVExpr argument"
        | some info =>
          match info with
          | .axiomInfo _ => .error s!"axiom {n} found inside verifyBVExpr argument"
          | .opaqueInfo _ => .error s!"opaque/partial {n} found inside verifyBVExpr argument"
          | .defnInfo d =>
            if d.safety != .safe then
              .error s!"unsafe/partial def {n} found inside verifyBVExpr argument"
            else if !isPreludePureRoot n.getRoot && (Lean.getExternAttrData? env n).isSome then
              .error s!"extern def {n} found inside verifyBVExpr argument"
            else do
              let next ← collectExprConstsAux defaultFuel d.value {}
              let nextList := next.foldl (fun l x => if seen'.contains x then l else x :: l) rest
              go f nextList seen'
          | .thmInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
            go f rest seen'
  go defaultFuel (roots.foldl (fun l x => x :: l) []) {}

/-- Unwraps `mdata` and transparent `letE` / `const` definitions used by `bv_decide` (e.g. shared `_bv` defs). -/
private def unwrapExpr (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | f + 1, e =>
    match e with
    | .mdata _ inner => unwrapExpr env f inner
    | .const n _ =>
      match env.find? n with
      | some (.defnInfo d) =>
        -- Unfold auxiliary constants defined in user modules (e.g., bv_decide certificate defs),
        -- while keeping constructors/types of `Std.Tactic.BVDecide` and `Nat`/`BitVec`/`String`/`Bool`.
        if n.getRoot == `Std || n.getRoot == `Init || n.getRoot == `Nat || n.getRoot == `Bool ||
           n.getRoot == `BitVec || n.getRoot == `String || n.getRoot == `OfNat then
          e
        else
          unwrapExpr env f d.value
      | _ => e
    | _ => e

/-- Reifies a kernel `Nat` expression (literals, `Nat.zero`, `Nat.succ`, `OfNat.ofNat`, `Nat.add`/`mul`). -/
private def reifyNat (env : Environment) : Nat → Expr → Except String Nat
  | 0, _ => .error "reifyNat fuel exhausted"
  | f + 1, raw =>
    let e := unwrapExpr env 16 raw
    match e with
    | .lit (.natVal n) => .ok n
    | .const ``Nat.zero _ => .ok 0
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .const ``Nat.succ _ =>
        if args.size == 1 then do pure ((← reifyNat env f args[0]!) + 1)
        else .error "bad Nat.succ arity"
      | .const ``OfNat.ofNat _ =>
        if args.size >= 2 then reifyNat env f args[1]!
        else .error "bad OfNat.ofNat arity"
      | .const ``Nat.add _ =>
        if args.size == 2 then do pure ((← reifyNat env f args[0]!) + (← reifyNat env f args[1]!))
        else .error "bad Nat.add arity"
      | .const ``Nat.mul _ =>
        if args.size == 2 then do pure ((← reifyNat env f args[0]!) * (← reifyNat env f args[1]!))
        else .error "bad Nat.mul arity"
      | .const ``HAdd.hAdd _ =>
        if args.size == 6 then do pure ((← reifyNat env f args[4]!) + (← reifyNat env f args[5]!))
        else .error "bad HAdd.hAdd arity"
      | .const ``HMul.hMul _ =>
        if args.size == 6 then do pure ((← reifyNat env f args[4]!) * (← reifyNat env f args[5]!))
        else .error "bad HMul.hMul arity"
      | _ => .error s!"unsupported Nat expr: {e}"

private def reifyBool (env : Environment) (raw : Expr) : Except String Bool :=
  match unwrapExpr env 16 raw with
  | .const ``Bool.true _ => .ok true
  | .const ``Bool.false _ => .ok false
  | e => .error s!"unsupported Bool expr: {e}"

private def reifyString (env : Environment) (raw : Expr) : Except String String :=
  match unwrapExpr env 16 raw with
  | .lit (.strVal s) => .ok s
  | e => .error s!"unsupported String expr: {e}"

private def reifyBitVec (env : Environment) (w : Nat) : Nat → Expr → Except String (BitVec w)
  | 0, _ => .error "reifyBitVec fuel exhausted"
  | f + 1, raw =>
    let e := unwrapExpr env 16 raw
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const ``BitVec.ofNat _ =>
      if args.size == 2 then do
        let v ← reifyNat env f args[1]!
        .ok (BitVec.ofNat w v)
      else .error "bad BitVec.ofNat arity"
    | .const ``OfNat.ofNat _ =>
      if args.size >= 2 then do
        let v ← reifyNat env f args[1]!
        .ok (BitVec.ofNat w v)
      else .error "bad BitVec OfNat.ofNat arity"
    | .const ``BitVec.ofFin _ =>
      if args.size == 2 then do
        let finE := unwrapExpr env 16 args[1]!
        if finE.getAppFn.isConstOf ``Fin.mk && finE.getAppArgs.size >= 2 then do
          let v ← reifyNat env f finE.getAppArgs[1]!
          .ok (BitVec.ofNat w v)
        else .error s!"unsupported BitVec.ofFin payload: {finE}"
      else .error "bad BitVec.ofFin arity"
    | _ => .error s!"unsupported BitVec expr: {e}"

private def reifyGate (env : Environment) (raw : Expr) : Except String Gate :=
  match unwrapExpr env 16 raw with
  | .const ``Gate.and _ => .ok .and
  | .const ``Gate.xor _ => .ok .xor
  | .const ``Gate.beq _ => .ok .beq
  | .const ``Gate.or _ => .ok .or
  | e => .error s!"unsupported Gate expr: {e}"

private def reifyBVBinOp (env : Environment) (raw : Expr) : Except String BVBinOp :=
  match unwrapExpr env 16 raw with
  | .const ``BVBinOp.and _ => .ok .and
  | .const ``BVBinOp.or _ => .ok .or
  | .const ``BVBinOp.xor _ => .ok .xor
  | .const ``BVBinOp.add _ => .ok .add
  | .const ``BVBinOp.mul _ => .ok .mul
  | .const ``BVBinOp.udiv _ => .ok .udiv
  | .const ``BVBinOp.umod _ => .ok .umod
  | e => .error s!"unsupported BVBinOp expr: {e}"

private def reifyBVUnOp (env : Environment) (fuel : Nat) (raw : Expr) : Except String BVUnOp :=
  let e := unwrapExpr env 16 raw
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const ``BVUnOp.not _ => .ok .not
  | .const ``BVUnOp.reverse _ => .ok .reverse
  | .const ``BVUnOp.clz _ => .ok .clz
  | .const ``BVUnOp.cpop _ => .ok .cpop
  | .const ``BVUnOp.rotateLeft _ =>
    if args.size == 1 then do .ok (.rotateLeft (← reifyNat env fuel args[0]!))
    else .error "bad BVUnOp.rotateLeft arity"
  | .const ``BVUnOp.rotateRight _ =>
    if args.size == 1 then do .ok (.rotateRight (← reifyNat env fuel args[0]!))
    else .error "bad BVUnOp.rotateRight arity"
  | .const ``BVUnOp.arithShiftRightConst _ =>
    if args.size == 1 then do .ok (.arithShiftRightConst (← reifyNat env fuel args[0]!))
    else .error "bad BVUnOp.arithShiftRightConst arity"
  | _ => .error s!"unsupported BVUnOp expr: {e}"

private def reifyBVBinPred (env : Environment) (raw : Expr) : Except String BVBinPred :=
  match unwrapExpr env 16 raw with
  | .const ``BVBinPred.eq _ => .ok .eq
  | .const ``BVBinPred.ult _ => .ok .ult
  | e => .error s!"unsupported BVBinPred expr: {e}"

private structure PackedBVExpr where
  w : Nat
  expr : BVExpr w

private def reifyBVExpr (env : Environment) : Nat → Expr → Except String PackedBVExpr
  | 0, _ => .error "reifyBVExpr fuel exhausted"
  | f + 1, raw =>
    let e := unwrapExpr env 16 raw
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const ``BVExpr.var _ =>
      if args.size == 2 then do
        let w ← reifyNat env f args[0]!
        let idx ← reifyNat env f args[1]!
        .ok ⟨w, .var idx⟩
      else .error "bad BVExpr.var arity"
    | .const ``BVExpr.const _ =>
      if args.size == 2 then do
        let w ← reifyNat env f args[0]!
        let bv ← reifyBitVec env w f args[1]!
        .ok ⟨w, .const bv⟩
      else .error "bad BVExpr.const arity"
    | .const ``BVExpr.extract _ =>
      if args.size == 4 then do
        let start ← reifyNat env f args[1]!
        let len ← reifyNat env f args[2]!
        let inner ← reifyBVExpr env f args[3]!
        .ok ⟨len, .extract start len inner.expr⟩
      else .error "bad BVExpr.extract arity"
    | .const ``BVExpr.bin _ =>
      if args.size == 4 then do
        let lhs ← reifyBVExpr env f args[1]!
        let op ← reifyBVBinOp env args[2]!
        let rhs ← reifyBVExpr env f args[3]!
        if h : lhs.w = rhs.w then
          .ok ⟨lhs.w, .bin lhs.expr op (h ▸ rhs.expr)⟩
        else .error s!"BVExpr.bin width mismatch {lhs.w} vs {rhs.w}"
      else .error "bad BVExpr.bin arity"
    | .const ``BVExpr.un _ =>
      if args.size == 3 then do
        let op ← reifyBVUnOp env f args[1]!
        let inner ← reifyBVExpr env f args[2]!
        .ok ⟨inner.w, .un op inner.expr⟩
      else .error "bad BVExpr.un arity"
    | .const ``BVExpr.append _ =>
      if args.size == 6 then do
        let w ← reifyNat env f args[2]!
        let lhs ← reifyBVExpr env f args[3]!
        let rhs ← reifyBVExpr env f args[4]!
        if h : w = lhs.w + rhs.w then
          .ok ⟨w, .append lhs.expr rhs.expr h⟩
        else .error s!"BVExpr.append width mismatch {w} vs {lhs.w}+{rhs.w}"
      else .error "bad BVExpr.append arity"
    | .const ``BVExpr.replicate _ =>
      if args.size == 5 then do
        let w' ← reifyNat env f args[1]!
        let n ← reifyNat env f args[2]!
        let inner ← reifyBVExpr env f args[3]!
        if h : w' = inner.w * n then
          .ok ⟨w', .replicate n inner.expr h⟩
        else .error s!"BVExpr.replicate width mismatch {w'} vs {inner.w}*{n}"
      else .error "bad BVExpr.replicate arity"
    | .const ``BVExpr.shiftLeft _ =>
      if args.size == 4 then do
        let lhs ← reifyBVExpr env f args[2]!
        let rhs ← reifyBVExpr env f args[3]!
        .ok ⟨lhs.w, .shiftLeft lhs.expr rhs.expr⟩
      else .error "bad BVExpr.shiftLeft arity"
    | .const ``BVExpr.shiftRight _ =>
      if args.size == 4 then do
        let lhs ← reifyBVExpr env f args[2]!
        let rhs ← reifyBVExpr env f args[3]!
        .ok ⟨lhs.w, .shiftRight lhs.expr rhs.expr⟩
      else .error "bad BVExpr.shiftRight arity"
    | .const ``BVExpr.arithShiftRight _ =>
      if args.size == 4 then do
        let lhs ← reifyBVExpr env f args[2]!
        let rhs ← reifyBVExpr env f args[3]!
        .ok ⟨lhs.w, .arithShiftRight lhs.expr rhs.expr⟩
      else .error "bad BVExpr.arithShiftRight arity"
    | _ => .error s!"unsupported BVExpr: {fn}"

private def reifyBVPred (env : Environment) (fuel : Nat) (raw : Expr) : Except String BVPred :=
  let e := unwrapExpr env 16 raw
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const ``BVPred.bin _ =>
    if args.size == 4 then do
      let lhs ← reifyBVExpr env fuel args[1]!
      let op ← reifyBVBinPred env args[2]!
      let rhs ← reifyBVExpr env fuel args[3]!
      if h : lhs.w = rhs.w then
        .ok (.bin lhs.expr op (h ▸ rhs.expr))
      else .error s!"BVPred.bin width mismatch {lhs.w} vs {rhs.w}"
    else .error "bad BVPred.bin arity"
  | .const ``BVPred.getLsbD _ =>
    if args.size == 3 then do
      let inner ← reifyBVExpr env fuel args[1]!
      let idx ← reifyNat env fuel args[2]!
      .ok (.getLsbD inner.expr idx)
    else .error "bad BVPred.getLsbD arity"
  | _ => .error s!"unsupported BVPred: {fn}"

private def reifyBVLogicalExpr (env : Environment) : Nat → Expr → Except String BVLogicalExpr
  | 0, _ => .error "reifyBVLogicalExpr fuel exhausted"
  | f + 1, raw =>
    let e := unwrapExpr env 16 raw
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const ``BoolExpr.literal _ =>
      if args.size == 2 then do .ok (.literal (← reifyBVPred env f args[1]!))
      else .error "bad BoolExpr.literal arity"
    | .const ``BoolExpr.const _ =>
      if args.size == 2 then do .ok (.const (← reifyBool env args[1]!))
      else .error "bad BoolExpr.const arity"
    | .const ``BoolExpr.not _ =>
      if args.size == 2 then do .ok (.not (← reifyBVLogicalExpr env f args[1]!))
      else .error "bad BoolExpr.not arity"
    | .const ``BoolExpr.gate _ =>
      if args.size == 4 then do
        let g ← reifyGate env args[1]!
        let l ← reifyBVLogicalExpr env f args[2]!
        let r ← reifyBVLogicalExpr env f args[3]!
        .ok (.gate g l r)
      else .error "bad BoolExpr.gate arity"
    | .const ``BoolExpr.ite _ =>
      if args.size == 4 then do
        let d ← reifyBVLogicalExpr env f args[1]!
        let l ← reifyBVLogicalExpr env f args[2]!
        let r ← reifyBVLogicalExpr env f args[3]!
        .ok (.ite d l r)
      else .error "bad BoolExpr.ite arity"
    | _ => .error s!"unsupported BoolExpr: {fn}"

/-- Audits a single Verified-SAT `.axiomInfo`:
    checks exact type `Eq Bool (Reflect.verifyBVExpr <e> <c>) Bool.true`,
    checks `<e>` and `<c>` purity, structurally reifies `<e>` and `<c>`, and directly
    executes compiled `Std.Tactic.BVDecide.Reflect.verifyBVExpr e c == true`. -/
def auditVerifyBVExprAxiom (env : Environment) (axName : Name) (axType : Expr) : Except String Unit := do
  let ty := unwrapExpr env 16 axType
  if !(ty.getAppFn.isConstOf ``Eq && ty.getAppArgs.size == 3) then
    .error s!"forbidden non-verifyBVExpr axiom {axName}: type is not Eq"
  let eqArgs := ty.getAppArgs
  let eqTy := unwrapExpr env 16 eqArgs[0]!
  let lhs := unwrapExpr env 16 eqArgs[1]!
  let rhs := unwrapExpr env 16 eqArgs[2]!
  if !eqTy.isConstOf ``Bool then
    .error s!"forbidden axiom {axName}: Eq type is not Bool"
  if !rhs.isConstOf ``Bool.true then
    .error s!"forbidden axiom {axName}: RHS is not Bool.true"
  if !(lhs.getAppFn.isConstOf ``Std.Tactic.BVDecide.Reflect.verifyBVExpr && lhs.getAppArgs.size == 2) then
    .error s!"forbidden axiom {axName}: LHS is not Std.Tactic.BVDecide.Reflect.verifyBVExpr"
  let bvArg := lhs.getAppArgs[0]!
  let certArg := lhs.getAppArgs[1]!
  checkExprPure env bvArg
  checkExprPure env certArg
  let bv ← reifyBVLogicalExpr env defaultFuel bvArg
  let cert ← reifyString env certArg
  if Std.Tactic.BVDecide.Reflect.verifyBVExpr bv cert then
    .ok ()
  else
    .error s!"verifyBVExpr re-evaluation returned FALSE for axiom {axName}!"

end Wrela.Impl.Audit.ReifyBV
