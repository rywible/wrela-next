/-
Pure `.wrela` CLI Frontend AST, Linear Sema, Masked `SimStore`, and Decidable `VcExpr` Types
(`Wrela.Impl.Frontend.SemaTypes`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `specLowerFn`, zero wildcards on closed AST/enum types.
Used by `Lexer`, `Parser`, `Sema`, `VcGen`, `WrelaMain`, and `Daemon.Main` for standalone pure-`.wrela`
game repository builds, tests, and VC verification.
-/

namespace Wrela.Impl.Frontend.SemaTypes

/-- Physical SI units carried by `.wrela` quantities. Closed enum (`0` wildcards). -/
inductive UnitKind where
  | dimless
  | meter
  | cm
  | mm
  | second
  | ms
  | rad
  | kg
  | kelvin
  deriving DecidableEq

/-- Architectural layer classification of a Pure `.wrela` module (`0` wildcards). -/
inductive LayerKind where
  | layerGameWorld
  | layerGameOther
  | layerLib
  deriving DecidableEq

/-- Target layer of a `use` import (`0` wildcards). -/
inductive ImportTarget where
  | impStdGpu
  | impStdCore
  | impKit
  | impEngine
  | impGame
  deriving DecidableEq

/-- Masked byte-address descriptor for `SimRef<T>` (`(base + off) & (sim_mask & !(W - 1))`). -/
structure SimRefDesc where
  base    : Nat
  off     : Nat
  width   : Nat
  mutable : Bool
  deriving DecidableEq

/-- `.wrela` type universe including linear tokens, `SCRATCH`, masked `SimRef`, and UI nodes. -/
inductive WrelaTy where
  | tyI64
  | tyU32
  | tyBool
  | tyQ32_32
  | tyF32
  | tyUnit (u : UnitKind)
  | tyMemToken
  | tyTileToken
  | tyScratch (id : Nat)
  | tySimRef (desc : SimRefDesc)
  | tyField
  | tyUiNode
  deriving DecidableEq

/-- Function classification in Pure `.wrela`. -/
inductive FnKind where
  | regularFn
  | fieldFn
  | fiberFn
  deriving DecidableEq

/-- Raw SDF primitives forbidden inside `game/world/` (`AGENTS.md` Rule 10). -/
inductive RawSdfPrim where
  | boxDistance
  | sphereDistance
  | cylinderDistance
  | capsuleDistance
  | torusDistance
  | coneDistance
  deriving DecidableEq

/-- Built-in decidable solver domains (`0` external `cadical`, `0` `Lean.*`). -/
inductive VcSolverKind where
  | lia
  | egraphInv
  | cyk
  | bfs
  | cdclLrat
  | fluxFtz
  deriving DecidableEq

/-- Built-in verifier verdict: `.failedAbstract` is a hard error (never silent pass). -/
inductive VerifyResult where
  | proved
  | refutedConcrete (cex : List (Nat × Int))
  | failedAbstract (diag : String)
  deriving DecidableEq

/-- Closed Verification Condition (VC) expression language over integer/boolean variables
    (raw `f32` is statically excluded from BitVec/LIA VCs). -/
inductive VcExpr where
  | litBool (b : Bool)
  | litInt (v : Int)
  | var (id : Nat)
  | add (a b : VcExpr)
  | sub (a b : VcExpr)
  | mulConst (k : Int) (a : VcExpr)
  | eq (a b : VcExpr)
  | le (a b : VcExpr)
  | lt (a b : VcExpr)
  | not (a : VcExpr)
  | and (a b : VcExpr)
  | or (a b : VcExpr)
  | implies (a b : VcExpr)
  | modNat (a : VcExpr) (m : Nat)
  deriving DecidableEq

/-- Lookup an integer variable in a counterexample / evaluation environment (defaults to `0`). -/
def lookupEnv (env : List (Nat × Int)) (id : Nat) : Int :=
  match env with
  | [] => 0
  | (k, v) :: rest => if k == id then v else lookupEnv rest id

/-- Exact integer evaluator for `VcExpr` arithmetic terms. -/
def evalVcInt (env : List (Nat × Int)) : VcExpr → Int
  | .litBool b => if b then 1 else 0
  | .litInt v => v
  | .var id => lookupEnv env id
  | .add a b => evalVcInt env a + evalVcInt env b
  | .sub a b => evalVcInt env a - evalVcInt env b
  | .mulConst k a => k * evalVcInt env a
  | .eq a b => if evalVcInt env a == evalVcInt env b then 1 else 0
  | .le a b => if evalVcInt env a ≤ evalVcInt env b then 1 else 0
  | .lt a b => if evalVcInt env a < evalVcInt env b then 1 else 0
  | .not a => if evalVcInt env a == 0 then 1 else 0
  | .and a b => if evalVcInt env a != 0 && evalVcInt env b != 0 then 1 else 0
  | .or a b => if evalVcInt env a != 0 || evalVcInt env b != 0 then 1 else 0
  | .implies a b => if evalVcInt env a == 0 || evalVcInt env b != 0 then 1 else 0
  | .modNat a m =>
    if m == 0 then 0 else Int.emod (evalVcInt env a) (Int.ofNat m)

/-- Exact boolean evaluator for `VcExpr` verification conditions. -/
def evalVc (vc : VcExpr) (env : List (Nat × Int)) : Bool :=
  match vc with
  | .litBool b => b
  | .litInt v => v != 0
  | .var id => lookupEnv env id != 0
  | .add a b => evalVcInt env a + evalVcInt env b != 0
  | .sub a b => evalVcInt env a - evalVcInt env b != 0
  | .mulConst k a => k * evalVcInt env a != 0
  | .eq a b => evalVcInt env a == evalVcInt env b
  | .le a b => decide (evalVcInt env a ≤ evalVcInt env b)
  | .lt a b => decide (evalVcInt env a < evalVcInt env b)
  | .not a => !evalVc a env
  | .and a b => evalVc a env && evalVc b env
  | .or a b => evalVc a env || evalVc b env
  | .implies a b => !evalVc a env || evalVc b env
  | .modNat a m =>
    if m == 0 then false else Int.emod (evalVcInt env a) (Int.ofNat m) != 0

/-- Masked aligned byte address `(base + off) & (sim_mask & !(W - 1))` (32-bit masked wrap). -/
def simMaskedAddr (base off simMask width : Nat) : Nat :=
  let w := if width == 0 then 1 else width
  let alignMask := 0xFFFFFFFF - (w - 1)
  (base + off) &&& (simMask &&& alignMask)

/-- Explicit masked `Sim` store array (`maskedByteAddr ↦ value`) guarded by `modifies` mask. -/
structure SimStore where
  simMask : Nat
  cells   : List (Nat × Int)
  deriving DecidableEq

def simReadMasked (st : SimStore) (base off width : Nat) : Int :=
  lookupEnv st.cells (simMaskedAddr base off st.simMask width)

def simWriteMasked (st : SimStore) (modifiesAddrs : List Nat)
    (base off width : Nat) (val : Int) : Option SimStore :=
  let addr := simMaskedAddr base off st.simMask width
  if modifiesAddrs.contains addr then
    some { st with cells := (addr, val) :: st.cells }
  else
    none

def simRefByteOverlap (simMask : Nat) (r1 r2 : SimRefDesc) : Bool :=
  let a1 := simMaskedAddr r1.base r1.off simMask r1.width
  let a2 := simMaskedAddr r2.base r2.off simMask r2.width
  let w1 := if r1.width == 0 then 1 else r1.width
  let w2 := if r2.width == 0 then 1 else r2.width
  (a1 < a2 + w2) && (a2 < a1 + w1)

def simRefsHaveAliasConflict (simMask : Nat) (params : List WrelaTy) : Bool :=
  let rec go : List WrelaTy → Bool
    | [] => false
    | ty :: rest =>
      let hit :=
        match ty with
        | .tySimRef r1 =>
          rest.any fun ty2 =>
            match ty2 with
            | .tySimRef r2 => (r1.mutable || r2.mutable) && simRefByteOverlap simMask r1 r2
            | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
            | .tyMemToken | .tyTileToken | .tyScratch _ | .tyField | .tyUiNode => false
        | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
        | .tyMemToken | .tyTileToken | .tyScratch _ | .tyField | .tyUiNode => false
      hit || go rest
  go params

/-- Closed flat statement IR (`deriving DecidableEq`, `0` wildcards). -/
inductive Stmt where
  | nop
  | useToken (tokenId : Nat)
  | bindScratch (scratchId : Nat)
  | releaseScratch (scratchId : Nat)
  | yieldPoint
  | callFiber (callee : String)
  | callRawSdf (prim : RawSdfPrim)
  | simWrite (base off width : Nat)
  | unitAdd (u1 u2 : UnitKind)
  | loopHeader (tripBound : Nat) (hasInvariant : Bool)
  | loopEnd
  | vcUseTy (ty : WrelaTy)
  deriving DecidableEq

/-- Function declaration in Pure `.wrela`. -/
structure WrelaFn where
  name            : String
  kind            : FnKind
  params          : List WrelaTy
  linearTokenIds  : List Nat
  hasRequires     : Bool
  hasEnsures      : Bool
  hasProve        : Bool
  hasDecreases    : Bool
  modifiesAddrs   : List Nat
  body            : List Stmt
  vcs             : List VcExpr
  deriving DecidableEq

/-- Parsed `.wrela` module header + declarations. -/
structure WrelaModule where
  layerPath              : String
  layerKind              : LayerKind
  simMask                : Nat
  imports                : List ImportTarget
  fns                    : List WrelaFn
  moduleHash             : UInt64
  transitiveContractHash : UInt64
  deriving DecidableEq

def countLinearParams : List WrelaTy → Nat
  | [] => 0
  | ty :: rest =>
    let cur :=
      match ty with
      | .tyMemToken | .tyTileToken => 1
      | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
      | .tyScratch _ | .tySimRef _ | .tyField | .tyUiNode => 0
    cur + countLinearParams rest

def initialScratchIds : List WrelaTy → List Nat
  | [] => []
  | ty :: rest =>
    match ty with
    | .tyScratch sid => sid :: initialScratchIds rest
    | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
    | .tyMemToken | .tyTileToken | .tySimRef _ | .tyField | .tyUiNode =>
      initialScratchIds rest

def checkLinearTokens (f : WrelaFn) : Bool :=
  let rec countAndValidate (loopDepth : Nat) : List Stmt → Bool × List Nat
    | [] => (true, [])
    | s :: rest =>
      match s with
      | .loopHeader _ _ => countAndValidate (loopDepth + 1) rest
      | .loopEnd => countAndValidate (loopDepth - 1) rest
      | .useToken tid =>
        if loopDepth > 0 || !f.linearTokenIds.contains tid then (false, [])
        else
          let (ok, used) := countAndValidate loopDepth rest
          (ok, tid :: used)
      | .nop | .bindScratch _ | .releaseScratch _ | .yieldPoint
      | .callFiber _ | .callRawSdf _ | .simWrite _ _ _ | .unitAdd _ _ | .vcUseTy _ =>
        countAndValidate loopDepth rest
  if f.linearTokenIds.length != countLinearParams f.params then false
  else
    let (ok, used) := countAndValidate 0 f.body
    ok && used.length == f.linearTokenIds.length &&
      f.linearTokenIds.all (fun tid => (used.filter (fun u => u == tid)).length == 1)

def removeOneNat (sid : Nat) : List Nat → List Nat
  | [] => []
  | x :: rest => if x == sid then rest else x :: removeOneNat sid rest

def checkScratchNoYieldAux (live : List Nat) : List Stmt → Bool
  | [] => true
  | s :: rest =>
    match s with
    | .bindScratch sid => checkScratchNoYieldAux (sid :: live) rest
    | .releaseScratch sid => checkScratchNoYieldAux (removeOneNat sid live) rest
    | .yieldPoint | .callFiber _ =>
      if live.isEmpty then checkScratchNoYieldAux live rest else false
    | .nop | .useToken _ | .callRawSdf _ | .simWrite _ _ _
    | .unitAdd _ _ | .loopHeader _ _ | .loopEnd | .vcUseTy _ =>
      checkScratchNoYieldAux live rest

def checkScratchNoYield (f : WrelaFn) : Bool :=
  checkScratchNoYieldAux (initialScratchIds f.params) f.body

def collectFiberCallees : List Stmt → List String
  | [] => []
  | s :: rest =>
    let cur :=
      match s with
      | .callFiber callee => [callee]
      | .nop | .useToken _ | .bindScratch _ | .releaseScratch _ | .yieldPoint
      | .callRawSdf _ | .simWrite _ _ _ | .unitAdd _ _ | .loopHeader _ _ | .loopEnd | .vcUseTy _ => []
    cur ++ collectFiberCallees rest

def lookupAllCallees (adj : List (String × List String)) (node : String) : List String :=
  adj.foldl (fun acc p => if p.1 == node then acc ++ p.2 else acc) []

def fiberReaches (adj : List (String × List String)) (target : String) :
    Nat → List String → List String → Bool
  | 0, _, _ => false
  | fuel + 1, visited, frontier =>
    if frontier.isEmpty then false
    else if frontier.contains target then true
    else
      let visited' := visited ++ frontier
      let next := frontier.foldl (fun acc node =>
        let nbrs := lookupAllCallees adj node
        nbrs.foldl (fun a v => if visited'.contains v || a.contains v then a else v :: a) acc) []
      fiberReaches adj target fuel visited' next

def checkFiberGraphAcyclic (fns : List WrelaFn) : Bool :=
  let adj := fns.map (fun f => (f.name, collectFiberCallees f.body))
  let fuel := fns.length + 1
  fns.all fun f =>
    match f.kind with
    | .fiberFn =>
      let direct := lookupAllCallees adj f.name
      !fiberReaches adj f.name fuel [] direct
    | .regularFn | .fieldFn => true

def checkStmts (simMask : Nat) (modifiesAddrs : List Nat) (forbidRawSdf : Bool) (isVerified : Bool) :
    List Stmt → Bool
  | [] => true
  | s :: rest =>
    let okCur :=
      match s with
      | .nop | .useToken _ | .bindScratch _ | .releaseScratch _
      | .yieldPoint | .callFiber _ | .loopEnd => true
      | .callRawSdf _ => !forbidRawSdf
      | .simWrite base off w => modifiesAddrs.contains (simMaskedAddr base off simMask w)
      | .unitAdd u1 u2 => u1 == u2
      | .loopHeader tripBound hasInv => !isVerified || tripBound ≤ 64 || hasInv
      | .vcUseTy ty =>
        match ty with
        | .tyF32 => false
        | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyUnit _
        | .tyMemToken | .tyTileToken | .tyScratch _ | .tySimRef _ | .tyField | .tyUiNode => true
    okCur && checkStmts simMask modifiesAddrs forbidRawSdf isVerified rest

def checkVerifiedClauses (f : WrelaFn) : Bool :=
  let isVerified := f.hasRequires || f.hasEnsures || f.hasProve || !f.vcs.isEmpty
  !isVerified || f.hasDecreases

def checkLayerBoundary (m : WrelaModule) : Bool :=
  match m.layerKind with
  | .layerGameWorld | .layerGameOther =>
    m.imports.all fun imp =>
      match imp with
      | .impStdGpu => false
      | .impStdCore | .impKit | .impEngine | .impGame => true
  | .layerLib =>
    m.imports.all fun imp =>
      match imp with
      | .impGame => false
      | .impStdGpu | .impStdCore | .impKit | .impEngine => true

def semaCheckModule (m : WrelaModule) : Bool :=
  let forbidRawSdf :=
    match m.layerKind with
    | .layerGameWorld => true
    | .layerGameOther | .layerLib => false
  checkLayerBoundary m &&
  checkFiberGraphAcyclic m.fns &&
  m.fns.all fun f =>
    let isVerified := f.hasRequires || f.hasEnsures || f.hasProve || !f.vcs.isEmpty
    !simRefsHaveAliasConflict m.simMask f.params &&
    checkLinearTokens f &&
    checkScratchNoYield f &&
    checkVerifiedClauses f &&
    checkStmts m.simMask f.modifiesAddrs forbidRawSdf isVerified f.body

def vcCacheKey (moduleHash transitiveContractHash : UInt64) : UInt64 × UInt64 :=
  (moduleHash, transitiveContractHash)

def verdictAccepted : VerifyResult → Bool
  | .proved => true
  | .refutedConcrete _ => false
  | .failedAbstract _ => false

def allVcSolvers : List VcSolverKind :=
  [.lia, .egraphInv, .cyk, .bfs, .cdclLrat, .fluxFtz]

end Wrela.Impl.Frontend.SemaTypes
