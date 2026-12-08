/-
Epoch 2 Unified Real `.wrela` Surface AST & Semantic Verifier Specification
(`Wrela.Spec.Epoch2.FrontendSema`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.SimRollback}` only).
Covers every real `.wrela` game-authoring construct compiled in Track E5 (replacing the legacy
scalar-only subset):
- Types: `i32`, `i64`, `f32`, `vec3`, `vec4`, `bool`, schema-declared flat `struct` records
  (exact field-summed `byteSize` & exact declared `fieldGet` typing), and `SIM`/`PERSIST` regions.
- Strict `m.layer` ↔ `m.name` consistency (`targetModLayer m.name == some m.layer`), blocking
  layer spoofing for Rule 10 and upward imports.
- Strict `w layers` Rule 10: `.rawSdfCall` permitted ONLY inside `.libKitShapes` (`lib.kit.shapes.*`).
- Strict `field fn` discipline: returns `.tF32`/`.tVec4`, takes at least one `.tVec3` spatial arg,
  ZERO CPU side effects, and calls ONLY pure `field fn`s (both intra- and cross-module!).
- Strict downward cross-module dependency discipline (`callee.rank < caller.rank`, verified
  against explicit `imports : List WrelaImportSig` checking purity, param types, and return type)
  plus strict intra-module topological acyclicity (`priorFns`) -> zero self or mutual recursion.
- Transitive call-DAG + multiplicative loop WCET capped by constant `maxFnWcet := 65536`
  (`Genesis.WcetHalts`), and exact multi-byte `SIM` (`256 KiB`) / `PERSIST` (`64 KiB`) bounds
  (`Genesis.SandboxContained`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.SimRollback

namespace Wrela.Spec.Epoch2.FrontendSema

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.SimRollback

def maxLoopTrips : Nat := 1024
def maxCallDepth : Nat := 16
def maxFnWcet : Nat := 65536
def maxStructFields : Nat := 16
def simRegionBytes : Nat := epoch2SimLines * epoch2CacheLineBytes -- 262,144 B (256 KiB)
def persistRegionBytes : Nat := 65536                              --  65,536 B ( 64 KiB)

/-- Closed Epoch 2 `.wrela` source layer classification (`0` wildcards). -/
inductive SourceLayer where
  | libKitShapes
  | libEngine
  | gameWorld
  | gameRules
  deriving DecidableEq, BEq

def SourceLayer.rank : SourceLayer → Nat
  | .libKitShapes => 0
  | .libEngine    => 1
  | .gameWorld    => 2
  | .gameRules    => 3

private def charListStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => c == p && charListStartsWith cs ps

/-- Infers a module's canonical layer from its dotted prefix AND requires a non-empty leaf name
    (without falling through from a longer prefix like `"lib.kit.shapes."` to `"lib."`!). -/
def targetModLayer (modName : String) : Option SourceLayer :=
  let cs := modName.toList
  if charListStartsWith cs "lib.kit.shapes.".toList then
    if cs.length > 15 then some .libKitShapes else none
  else if charListStartsWith cs "lib.".toList then
    if cs.length > 4 then some .libEngine else none
  else if charListStartsWith cs "game.world.".toList then
    if cs.length > 11 then some .gameWorld else none
  else if charListStartsWith cs "game.".toList then
    if cs.length > 5 then some .gameRules else none
  else none

/-- Strict downward cross-module dependency discipline (`callee.rank < caller.rank`):
    guarantees a global acyclic layer DAG (zero cross-module mutual recursion!). -/
def crossModCallAllowed (caller : SourceLayer) (calleeMod : String) : Bool :=
  match targetModLayer calleeMod with
  | none => false
  | some callee => decide (callee.rank < caller.rank)

/-- Closed Epoch 2 `.wrela` type system (`0` wildcards). -/
inductive WrelaTy where
  | tI32
  | tI64
  | tF32
  | tVec3
  | tVec4
  | tBool
  | tStruct (name : String)
  deriving DecidableEq, BEq

def WrelaTy.isPrimitive : WrelaTy → Bool
  | .tI32 | .tI64 | .tF32 | .tVec3 | .tVec4 | .tBool => true
  | .tStruct _ => false

def WrelaTy.primByteSize : WrelaTy → Nat
  | .tI32 | .tF32 | .tBool => 4
  | .tI64 => 8
  | .tVec3 => 12
  | .tVec4 => 16
  | .tStruct _ => 0

def WrelaTy.isNumeric : WrelaTy → Bool
  | .tI32 | .tI64 | .tF32 | .tVec3 | .tVec4 => true
  | .tBool | .tStruct _ => false

/-- Flat, non-recursive struct schema declaration (`1..16` primitive fields with exact byte size). -/
structure WrelaStructDecl where
  name   : String
  fields : List (String × WrelaTy)
  deriving DecidableEq, BEq

/-- Verified cross-module imported function signature (strictly downward layer, exact purity/types,
    and transitive `calleeWcet` so cross-module loops cannot bypass `maxFnWcet := 65536`!). -/
structure WrelaImportSig where
  modName    : String
  fnName     : String
  isFieldFn  : Bool
  params     : List WrelaTy
  retTy      : WrelaTy
  calleeWcet : Nat := 1
  deriving DecidableEq, BEq

/-- Closed memory region tag for sandboxed `ld`/`st` (`0` wildcards). -/
inductive MemRegionTag where
  | sim
  | persist
  deriving DecidableEq, BEq

def regionCapacity : MemRegionTag → Nat
  | .sim     => simRegionBytes
  | .persist => persistRegionBytes

/-- Closed raw SDF primitive tag (permitted STRICTLY inside `.libKitShapes` per Rule 10!). -/
inductive RawSdfPrim where
  | boxDist
  | sphereDist
  | cylinderDist
  | capsuleDist
  | torusDist
  | coneDist
  deriving DecidableEq, BEq

/-- Closed `.wrela` expression AST (`0` wildcards). -/
inductive WrelaExpr where
  | litI32     (v : BitVec 32)
  | litF32     (bits : BitVec 32)
  | var        (name : String)
  | vec3Lit    (x y z : WrelaExpr)
  | add        (a b : WrelaExpr)
  | sub        (a b : WrelaExpr)
  | mul        (a b : WrelaExpr)
  | minExpr    (a b : WrelaExpr)
  | fieldGet   (base : WrelaExpr) (fieldName : String)
  | structLit  (typeName : String) (fields : List (String × WrelaExpr))
  | callFn     (modName fnName : String) (args : List WrelaExpr) (retTy : WrelaTy)
  | rawSdfCall (prim : RawSdfPrim) (args : List WrelaExpr)
  | regionLd   (reg : MemRegionTag) (byteOff : Nat) (ty : WrelaTy)

/-- Closed `.wrela` statement AST (`0` wildcards; strictly bounded `forRange`, zero `while`). -/
inductive WrelaStmt where
  | letBind  (name : String) (ty : WrelaTy) (rhs : WrelaExpr)
  | regionSt (reg : MemRegionTag) (byteOff : Nat) (val : WrelaExpr)
  | forRange (idxVar : String) (trips : Nat) (body : List WrelaStmt)
  | uiCommit (role label : String)
  | retExpr  (val : WrelaExpr)

structure WrelaFnDecl where
  name      : String
  isFieldFn : Bool
  params    : List (String × WrelaTy)
  retTy     : WrelaTy
  body      : List WrelaStmt

structure WrelaModuleAst where
  layer   : SourceLayer
  name    : String
  structs : List WrelaStructDecl := []
  imports : List WrelaImportSig  := []
  fns     : List WrelaFnDecl

/-- Finite IEEE-754 `f32` literal rejecting NaN, ±Inf, AND `-0.0` (`0x80000000`). -/
def isFiniteF32Bits (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) != 0xFF#32 && bits != 0x80000000#32

/-- 4-byte aligned, multi-byte sandboxed access into `SIM` (`256 KiB`) or `PERSIST` (`64 KiB`). -/
def regionAccessValid (reg : MemRegionTag) (byteOff width : Nat) : Bool :=
  decide (0 < width) && byteOff % 4 == 0 && decide (byteOff + width ≤ regionCapacity reg)

private def listNoDup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDup xs

private def lookupVar : List (String × WrelaTy) → String → Option WrelaTy
  | [], _ => none
  | (k, t) :: rest, nm => if k == nm then some t else lookupVar rest nm

private def lookupFn : List WrelaFnDecl → String → Option WrelaFnDecl
  | [], _ => none
  | f :: rest, nm => if f.name == nm then some f else lookupFn rest nm

private def lookupStruct : List WrelaStructDecl → String → Option WrelaStructDecl
  | [], _ => none
  | s :: rest, nm => if s.name == nm then some s else lookupStruct rest nm

private def lookupImport : List WrelaImportSig → String → String → Option WrelaImportSig
  | [], _, _ => none
  | imp :: rest, m, f => if imp.modName == m && imp.fnName == f then some imp else lookupImport rest m f

private def lookupWcet : List (String × Nat) → String → Nat
  | [], _ => 0
  | (nm, w) :: rest, k => if nm == k then w else lookupWcet rest k

private def lookupImportWcet (imports : List WrelaImportSig) (m f : String) : Nat :=
  match lookupImport imports m f with
  | some imp => imp.calleeWcet
  | none => maxFnWcet + 1

def structByteSize (s : WrelaStructDecl) : Nat :=
  s.fields.foldl (fun acc (_, ty) => acc + ty.primByteSize) 0

/-- Exact declared byte width of any valid `WrelaTy` (returns `none` for undeclared structs). -/
def tyByteSize (structs : List WrelaStructDecl) : WrelaTy → Option Nat
  | .tI32 | .tF32 | .tBool => some 4
  | .tI64 => some 8
  | .tVec3 => some 12
  | .tVec4 => some 16
  | .tStruct nm => (lookupStruct structs nm).map structByteSize

def tyValid (structs : List WrelaStructDecl) (ty : WrelaTy) : Bool :=
  (tyByteSize structs ty).isSome

def checkStructDecl (s : WrelaStructDecl) : Bool :=
  !s.name.isEmpty &&
  !s.fields.isEmpty &&
  decide (s.fields.length ≤ maxStructFields) &&
  listNoDup (s.fields.map Prod.fst) &&
  s.fields.all fun (fn, ty) => !fn.isEmpty && ty.isPrimitive

def checkImportSig (layer : SourceLayer) (structs : List WrelaStructDecl) (imp : WrelaImportSig) : Bool :=
  !imp.fnName.isEmpty &&
  crossModCallAllowed layer imp.modName &&
  decide (0 < imp.calleeWcet && imp.calleeWcet ≤ maxFnWcet) &&
  imp.params.all (tyValid structs) &&
  tyValid structs imp.retTy &&
  (if imp.isFieldFn then
     (imp.retTy == .tF32 || imp.retTy == .tVec4) &&
     imp.params.any (fun t => t == .tVec3)
   else true)

-- Scope- and type-checked expression evaluator enforcing Rule 10 (raw SDF strictly in `.libKitShapes`),
-- `-0.0`/NaN/Inf rejection, exact struct schema typing & byte sizes, multi-byte region bounds,
-- strict downward imported cross-module calls (preserving `isFieldFn` purity!), and strict acyclicity.
mutual
def inferExprTy (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (env : List (String × WrelaTy)) (e : WrelaExpr) : Option WrelaTy :=
  match e with
  | .litI32 _ => some .tI32
  | .litF32 bits => if isFiniteF32Bits bits then some .tF32 else none
  | .var nm => if nm.isEmpty then none else lookupVar env nm
  | .vec3Lit x y z =>
    if inferExprTy layer curMod structs imports priorFns isFieldFn env x == some .tF32 &&
       inferExprTy layer curMod structs imports priorFns isFieldFn env y == some .tF32 &&
       inferExprTy layer curMod structs imports priorFns isFieldFn env z == some .tF32 then
      some .tVec3
    else none
  | .add a b | .sub a b | .mul a b | .minExpr a b =>
    match inferExprTy layer curMod structs imports priorFns isFieldFn env a,
          inferExprTy layer curMod structs imports priorFns isFieldFn env b with
    | some ta, some tb => if ta == tb && ta.isNumeric then some ta else none
    | _, _ => none
  | .fieldGet base f =>
    if f.isEmpty then none
    else match inferExprTy layer curMod structs imports priorFns isFieldFn env base with
      | some .tVec3 => if f == "x" || f == "y" || f == "z" then some .tF32 else none
      | some .tVec4 => if f == "x" || f == "y" || f == "z" || f == "w" then some .tF32 else none
      | some (.tStruct nm) =>
        match lookupStruct structs nm with
        | none => none
        | some s => lookupVar s.fields f
      | some .tI32 | some .tI64 | some .tF32 | some .tBool | none => none
  | .structLit tn fs =>
    match lookupStruct structs tn with
    | none => none
    | some s =>
      if checkStructFieldsMatch layer curMod structs imports priorFns isFieldFn env fs s.fields then
        some (.tStruct tn)
      else none
  | .callFn m f args retTy =>
    if m.isEmpty || f.isEmpty || !tyValid structs retTy then none
    else if m == curMod then
      -- Intra-module call MUST target a strictly earlier declaration (`priorFns`) -> acyclic!
      match lookupFn priorFns f with
      | none => none
      | some callee =>
        if callee.retTy == retTy &&
           (!isFieldFn || callee.isFieldFn) &&
           checkCallArgsMatch layer curMod structs imports priorFns isFieldFn env args (callee.params.map Prod.snd) then
          some retTy
        else none
    else
      -- Cross-module call MUST match a verified downward import signature AND preserve `isFieldFn` purity!
      match lookupImport imports m f with
      | none => none
      | some sig =>
        if crossModCallAllowed layer m &&
           sig.retTy == retTy &&
           (!isFieldFn || sig.isFieldFn) &&
           checkCallArgsMatch layer curMod structs imports priorFns isFieldFn env args sig.params then
          some retTy
        else none
  | .rawSdfCall _ args =>
    -- Rule 10: raw SDF primitives are permitted STRICTLY inside `.libKitShapes`!
    match layer with
    | .libKitShapes =>
      if !args.isEmpty && checkExprListTy layer curMod structs imports priorFns isFieldFn env args then some .tF32
      else none
    | .libEngine | .gameWorld | .gameRules => none
  | .regionLd reg byteOff ty =>
    if isFieldFn then none
    else match tyByteSize structs ty with
      | none => none
      | some sz => if regionAccessValid reg byteOff sz then some ty else none

def checkExprListTy (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (env : List (String × WrelaTy)) : List WrelaExpr → Bool
  | [] => true
  | e :: rest =>
    (inferExprTy layer curMod structs imports priorFns isFieldFn env e).isSome &&
    checkExprListTy layer curMod structs imports priorFns isFieldFn env rest

def checkCallArgsMatch (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (env : List (String × WrelaTy)) : List WrelaExpr → List WrelaTy → Bool
  | [], [] => true
  | e :: es, t :: ts =>
    inferExprTy layer curMod structs imports priorFns isFieldFn env e == some t &&
    checkCallArgsMatch layer curMod structs imports priorFns isFieldFn env es ts
  | _, _ => false

def checkStructFieldsMatch (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (env : List (String × WrelaTy)) :
    List (String × WrelaExpr) → List (String × WrelaTy) → Bool
  | [], [] => true
  | (fn, e) :: es, (dn, dt) :: ds =>
    fn == dn &&
    inferExprTy layer curMod structs imports priorFns isFieldFn env e == some dt &&
    checkStructFieldsMatch layer curMod structs imports priorFns isFieldFn env es ds
  | _, _ => false
end

-- Checks statements with live lexical scope (`env`), `isFieldFn` purity, exact multi-byte region bounds,
-- bounded non-empty `forRange` (`0 < trips ≤ 1024`), and exact `retExpr` type matching.
mutual
def checkStmtTy (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (retTy : WrelaTy) (env : List (String × WrelaTy)) :
    WrelaStmt → Option (List (String × WrelaTy))
  | .letBind nm ty rhs =>
    if !nm.isEmpty && tyValid structs ty &&
       inferExprTy layer curMod structs imports priorFns isFieldFn env rhs == some ty then
      some ((nm, ty) :: env)
    else none
  | .regionSt reg byteOff val =>
    if isFieldFn then none
    else match inferExprTy layer curMod structs imports priorFns isFieldFn env val with
      | none => none
      | some vt =>
        match tyByteSize structs vt with
        | none => none
        | some sz => if regionAccessValid reg byteOff sz then some env else none
  | .forRange iv trips body =>
    if !iv.isEmpty && !body.isEmpty &&
       decide (0 < trips && trips ≤ maxLoopTrips) &&
       checkStmtListTy layer curMod structs imports priorFns isFieldFn retTy ((iv, .tI32) :: env) body then
      some env
    else none
  | .uiCommit role label =>
    if !isFieldFn && !role.isEmpty && !label.isEmpty then some env else none
  | .retExpr val =>
    if inferExprTy layer curMod structs imports priorFns isFieldFn env val == some retTy then some env else none

def checkStmtListTy (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl)
    (isFieldFn : Bool) (retTy : WrelaTy) (env : List (String × WrelaTy)) : List WrelaStmt → Bool
  | [] => true
  | s :: rest =>
    match checkStmtTy layer curMod structs imports priorFns isFieldFn retTy env s with
    | none => false
    | some env' => checkStmtListTy layer curMod structs imports priorFns isFieldFn retTy env' rest
end

-- Transitive intra- + cross-module call-DAG + multiplicative loop WCET upper bound (`Genesis.WcetHalts`).
mutual
def exprWcet (curMod : String) (imports : List WrelaImportSig) (priorWcets : List (String × Nat)) : WrelaExpr → Nat
  | .litI32 _ | .litF32 _ | .var _ | .regionLd _ _ _ => 1
  | .vec3Lit x y z =>
    1 + exprWcet curMod imports priorWcets x + exprWcet curMod imports priorWcets y + exprWcet curMod imports priorWcets z
  | .add a b | .sub a b | .mul a b | .minExpr a b =>
    1 + exprWcet curMod imports priorWcets a + exprWcet curMod imports priorWcets b
  | .fieldGet base _ => 1 + exprWcet curMod imports priorWcets base
  | .structLit _ fs => 1 + fieldExprListWcet curMod imports priorWcets fs
  | .callFn m f args _ =>
    let calleeCost := if m == curMod then lookupWcet priorWcets f else lookupImportWcet imports m f
    1 + calleeCost + exprListWcet curMod imports priorWcets args
  | .rawSdfCall _ args => 1 + exprListWcet curMod imports priorWcets args

def exprListWcet (curMod : String) (imports : List WrelaImportSig) (priorWcets : List (String × Nat)) : List WrelaExpr → Nat
  | [] => 0
  | e :: rest => exprWcet curMod imports priorWcets e + exprListWcet curMod imports priorWcets rest

def fieldExprListWcet (curMod : String) (imports : List WrelaImportSig) (priorWcets : List (String × Nat)) : List (String × WrelaExpr) → Nat
  | [] => 0
  | (_, e) :: rest => exprWcet curMod imports priorWcets e + fieldExprListWcet curMod imports priorWcets rest
end

mutual
def stmtWcet (curMod : String) (imports : List WrelaImportSig) (priorWcets : List (String × Nat)) : WrelaStmt → Nat
  | .letBind _ _ rhs => 1 + exprWcet curMod imports priorWcets rhs
  | .regionSt _ _ val => 1 + exprWcet curMod imports priorWcets val
  | .forRange _ trips body => 1 + trips * (1 + stmtListWcet curMod imports priorWcets body)
  | .uiCommit _ _ => 1
  | .retExpr val => 1 + exprWcet curMod imports priorWcets val

def stmtListWcet (curMod : String) (imports : List WrelaImportSig) (priorWcets : List (String × Nat)) : List WrelaStmt → Nat
  | [] => 0
  | s :: rest => stmtWcet curMod imports priorWcets s + stmtListWcet curMod imports priorWcets rest
end

/-- Computes the transitive WCET table `(fnName, wcet)` for all functions in `m` in topological order. -/
def moduleWcetTableAux (curMod : String) (imports : List WrelaImportSig) :
    List (String × Nat) → List WrelaFnDecl → List (String × Nat)
  | acc, [] => acc
  | acc, f :: rest =>
    let w := stmtListWcet curMod imports acc f.body
    moduleWcetTableAux curMod imports ((f.name, w) :: acc) rest

def computeFnWcet (m : WrelaModuleAst) (fnName : String) : Nat :=
  lookupWcet (moduleWcetTableAux m.name m.imports [] m.fns) fnName

private def endsWithRet : List WrelaStmt → Bool
  | [] => false
  | [.retExpr _] => true
  | [_] => false
  | _ :: rest => endsWithRet rest

def checkFnDeclV2 (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl) (priorWcets : List (String × Nat))
    (fn : WrelaFnDecl) : Bool :=
  !fn.name.isEmpty &&
  !fn.body.isEmpty &&
  endsWithRet fn.body &&
  tyValid structs fn.retTy &&
  fn.params.all (fun p => !p.1.isEmpty && tyValid structs p.2) &&
  listNoDup (fn.params.map Prod.fst) &&
  (if fn.isFieldFn then
     (fn.retTy == .tF32 || fn.retTy == .tVec4) &&
     fn.params.any (fun p => p.2 == .tVec3)
   else true) &&
  decide (stmtListWcet curMod imports priorWcets fn.body ≤ maxFnWcet) &&
  checkStmtListTy layer curMod structs imports priorFns fn.isFieldFn fn.retTy fn.params fn.body

private def checkModuleFnsAux (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) :
    List WrelaFnDecl → List (String × Nat) → List WrelaFnDecl → Bool
  | _, _, [] => true
  | prior, priorWcets, f :: rest =>
    let w := stmtListWcet curMod imports priorWcets f.body
    checkFnDeclV2 layer curMod structs imports prior priorWcets f &&
    checkModuleFnsAux layer curMod structs imports (f :: prior) ((f.name, w) :: priorWcets) rest

def checkModuleV2 (m : WrelaModuleAst) : Bool :=
  !m.name.isEmpty &&
  (targetModLayer m.name == some m.layer) &&
  !m.fns.isEmpty &&
  decide (m.fns.length ≤ maxCallDepth) &&
  listNoDup (m.structs.map fun s => s.name) &&
  m.structs.all checkStructDecl &&
  listNoDup (m.imports.map fun i => (i.modName, i.fnName)) &&
  m.imports.all (checkImportSig m.layer m.structs) &&
  listNoDup (m.fns.map fun f => f.name) &&
  checkModuleFnsAux m.layer m.name m.structs m.imports [] [] m.fns

structure FrontendSemaV2Impl where
  checkModule   : WrelaModuleAst → Bool
  checkRegionOp : MemRegionTag → Nat → Nat → Bool
  fnWcet        : WrelaModuleAst → String → Nat
  stepFuel      : WrelaFnDecl → Nat → Option Nat
  observe       : WrelaModuleAst → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedFrontendSemaV2` contract anchored to
    `Genesis.SandboxContained`, hard constant-ceiling `Genesis.WcetHalts` (`maxFnWcet`),
    and strict Rule 10 / layer-consistency enforcement. -/
structure VerifiedFrontendSemaV2 (impl : FrontendSemaV2Impl) : Prop where
  checkMatches    : ∀ m, impl.checkModule m = checkModuleV2 m
  regionMatches   : ∀ reg off w, impl.checkRegionOp reg off w = regionAccessValid reg off w
  regionContained : ∀ reg off w, impl.checkRegionOp reg off w = true →
    SandboxContained (regionCapacity reg) off w
  fnWcetMatches   : ∀ m nm, impl.fnWcet m nm = computeFnWcet m nm
  wcetBounded     : ∀ m fn, checkModuleV2 m = true → fn ∈ m.fns →
    impl.fnWcet m fn.name ≤ maxFnWcet
  fuelProgress    : ∀ fn k, impl.stepFuel fn k = match k with | 0 => none | n + 1 => some n
  wcetHalts       : ∀ m fn, checkModuleV2 m = true → fn ∈ m.fns →
    WcetHalts (impl.stepFuel fn) maxFnWcet (impl.fnWcet m fn.name)
  obsMatches      : ∀ m, (impl.observe m).enclosureValid = checkModuleV2 m

-- ---- Concrete Positive & Negative Witnesses ----

private def sampleGoodWorldMod : WrelaModuleAst := {
  layer := .gameWorld, name := "game.world.scene21",
  structs := [{ name := "HitInfo", fields := [("dist", .tF32), ("mat", .tI32)] }],
  imports := [{ modName := "lib.kit.shapes.masonry", fnName := "stone_plinth",
                isFieldFn := true, params := [.tVec3], retTy := .tF32 }],
  fns := [
    { name := "scene_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
      body := [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p"] .tF32)] },
    { name := "tick_sim", isFieldFn := false, params := [("dt", .tI32)], retTy := .tI32,
      body := [
        .forRange "i" 4 [.regionSt .sim 64 (.add (.regionLd .sim 64 .tI32) (.var "dt"))],
        .uiCommit "status" "Scene 21 Ready",
        .retExpr (.regionLd .sim 64 .tI32)
      ] }
  ]
}

theorem witness_accept_frontend_sema_v2 :
    checkModuleV2 sampleGoodWorldMod = true := by
  decide

theorem witness_reject_frontend_sema_v2_violations :
    -- (a) Rule 10 & layer spoofing: raw SDF in `game.world.*`, `game.rules.*`, or spoofed `layer := .libKitShapes` rejected!
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
                body := [.retExpr (.rawSdfCall .boxDist [.var "p"])] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      layer := .libKitShapes, name := "game.world.spoof",
      imports := [],
      fns := [{ name := "bad_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
                body := [.retExpr (.rawSdfCall .boxDist [.var "p"])] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      layer := .gameRules, name := "lib.kit.shapes.spoof",
      imports := [{ modName := "game.world.scene21", fnName := "scene_sdf",
                    isFieldFn := true, params := [.tVec3], retTy := .tF32 }],
      fns := [{ name := "upward", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
                body := [.retExpr (.callFn "game.world.scene21" "scene_sdf" [.var "p"] .tF32)] }] } = false ∧
    -- (b) Impure cross-module call from `field fn` & same-layer cross-module call rejected!
    checkModuleV2 { sampleGoodWorldMod with
      imports := [{ modName := "lib.engine.sim", fnName := "mutate_sim",
                    isFieldFn := false, params := [], retTy := .tF32 }],
      fns := [{ name := "impure_call", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
                body := [.retExpr (.callFn "lib.engine.sim" "mutate_sim" [] .tF32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      imports := [{ modName := "game.world.other", fnName := "cycle",
                    isFieldFn := true, params := [.tVec3], retTy := .tF32 }],
      fns := [{ name := "same_layer", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
                body := [.retExpr (.callFn "game.world.other" "cycle" [.var "p"] .tF32)] }] } = false ∧
    -- (c) Nested-loop OR cross-module transitive WCET blowup (> 65536), trailing-dot layer, & bad `isFieldFn` import rejected!
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "blowup", isFieldFn := false, params := [], retTy := .tI32,
                body := [.forRange "i" 300 [.forRange "j" 300 [.uiCommit "r" "x"]], .retExpr (.litI32 0#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      imports := [{ modName := "lib.kit.shapes.heavy", fnName := "heavy_sdf",
                    isFieldFn := true, params := [.tVec3], retTy := .tF32, calleeWcet := 100 }],
      fns := [{ name := "cross_blowup", isFieldFn := false, params := [("p", .tVec3)], retTy := .tI32,
                body := [.forRange "k" 1024 [.letBind "d" .tF32 (.callFn "lib.kit.shapes.heavy" "heavy_sdf" [.var "p"] .tF32)],
                         .retExpr (.litI32 0#32)] }] } = false ∧
    targetModLayer "lib.kit.shapes." = none ∧
    targetModLayer "game.world." = none ∧
    checkModuleV2 { sampleGoodWorldMod with
      imports := [{ modName := "lib.kit.shapes.bad", fnName := "bad_field_sig",
                    isFieldFn := true, params := [], retTy := .tI32, calleeWcet := 1 }],
      fns := [{ name := "tick_sim", isFieldFn := false, params := [], retTy := .tI32,
                body := [.retExpr (.litI32 0#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_loop0", isFieldFn := false, params := [], retTy := .tI32,
                body := [.forRange "i" 0 [.uiCommit "r" "x"], .retExpr (.litI32 0#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_loop_big", isFieldFn := false, params := [], retTy := .tI32,
                body := [.forRange "i" 1025 [.uiCommit "r" "x"], .retExpr (.litI32 0#32)] }] } = false ∧
    -- (d) Multi-byte OOB struct (`Big` = 32 B at `simRegionBytes - 16`) & nonexistent/wrong-type `fieldGet` rejected!
    checkModuleV2 { sampleGoodWorldMod with
      structs := [{ name := "Big", fields := [("a", .tVec4), ("b", .tVec4)] }],
      fns := [{ name := "oob_struct", isFieldFn := false, params := [("v", .tVec4)], retTy := .tI32,
                body := [.regionSt .sim (simRegionBytes - 16) (.structLit "Big" [("a", .var "v"), ("b", .var "v")]),
                         .retExpr (.litI32 0#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_field", isFieldFn := false, params := [], retTy := .tF32,
                body := [.retExpr (.fieldGet (.structLit "HitInfo" [("dist", .litF32 0x3F800000#32), ("mat", .litI32 1#32)]) "ghost")] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "pun_field", isFieldFn := false, params := [], retTy := .tF32,
                body := [.retExpr (.fieldGet (.structLit "HitInfo" [("dist", .litF32 0x3F800000#32), ("mat", .litI32 0x7FC00000#32)]) "mat")] }] } = false ∧
    -- (e) PERSIST OOB, `-0.0` literal, NaN literal, self-recursion, & empty `UI_COMMIT` rejected!
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_persist_oob", isFieldFn := false, params := [], retTy := .tI32,
                body := [.regionSt .persist persistRegionBytes (.litI32 1#32), .retExpr (.litI32 0#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_negzero", isFieldFn := false, params := [], retTy := .tF32,
                body := [.retExpr (.litF32 0x80000000#32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "self_rec", isFieldFn := false, params := [], retTy := .tI32,
                body := [.retExpr (.callFn "game.world.scene21" "self_rec" [] .tI32)] }] } = false ∧
    checkModuleV2 { sampleGoodWorldMod with
      fns := [{ name := "bad_ui", isFieldFn := false, params := [], retTy := .tI32,
                body := [.uiCommit "button" "", .retExpr (.litI32 0#32)] }] } = false := by
  decide

end Wrela.Spec.Epoch2.FrontendSema
