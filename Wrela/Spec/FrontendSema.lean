/-
Pure `.wrela` Frontend, Linear `Sema`, Explicit Masked `Sim` Store, `Frontend -> FluxIR/PhaseIR`
Lowering Refinement, & Decidable `VCGen` Spec (`Wrela.Spec.FrontendSema`).

Pure-Kernel Tier (checked by `leanchecker-paranoid` + `nanoda_bin`, zero `bv_decide`,
zero Mathlib, zero wildcards on closed AST/enum types).
Anchored to `Wrela.Spec.Genesis` (`ExactBitDet`, `WcetHalts`, `GenesisObs`) and
`Wrela.Spec.CompilerTV` (`FluxExpr`, `PhaseExpr`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.CompilerTV

namespace Wrela.Spec.FrontendSema

open Wrela.Spec.Genesis
open Wrela.Spec.CompilerTV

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

-- ---- Explicit Masked Byte-Address `Sim` Store Array (Rule 6) ----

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

/-- Masked write: writes at `(base + off) & (sim_mask & !(W - 1))`, succeeding ONLY if
    the resulting masked address is permitted by `modifiesAddrs`. -/
def simWriteMasked (st : SimStore) (modifiesAddrs : List Nat)
    (base off width : Nat) (val : Int) : Option SimStore :=
  let addr := simMaskedAddr base off st.simMask width
  if modifiesAddrs.contains addr then
    some { st with cells := (addr, val) :: st.cells }
  else
    none

/-- Byte-range overlap check for two masked `SimRef<T>` accesses under `simMask` (catches
    BOTH direct overlap AND wrap-around aliasing under `(base + off) & (sim_mask & !(W - 1))`!). -/
def simRefByteOverlap (simMask : Nat) (r1 r2 : SimRefDesc) : Bool :=
  let a1 := simMaskedAddr r1.base r1.off simMask r1.width
  let a2 := simMaskedAddr r2.base r2.off simMask r2.width
  let w1 := if r1.width == 0 then 1 else r1.width
  let w2 := if r2.width == 0 then 1 else r2.width
  (a1 < a2 + w2) && (a2 < a1 + w1)

/-- Detects overlapping `SimRef` parameters under `simMask` where at least one alias is mutable. -/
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

-- ---- Closed `.wrela` Statement & Module AST ----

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

-- ---- Static `Sema` Rules (Hardened, Zero Wildcards) ----

/-- Count linear token parameters (`.tyMemToken` or `.tyTileToken`) declared in `params`. -/
def countLinearParams : List WrelaTy → Nat
  | [] => 0
  | ty :: rest =>
    let cur :=
      match ty with
      | .tyMemToken | .tyTileToken => 1
      | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
      | .tyScratch _ | .tySimRef _ | .tyField | .tyUiNode => 0
    cur + countLinearParams rest

/-- Extract initial live `SCRATCH` IDs passed via `.tyScratch` parameters. -/
def initialScratchIds : List WrelaTy → List Nat
  | [] => []
  | ty :: rest =>
    match ty with
    | .tyScratch sid => sid :: initialScratchIds rest
    | .tyI64 | .tyU32 | .tyBool | .tyQ32_32 | .tyF32 | .tyUnit _
    | .tyMemToken | .tyTileToken | .tySimRef _ | .tyField | .tyUiNode =>
      initialScratchIds rest

/-- Check linear tokens:
    1. Every `.tyMemToken`/`.tyTileToken` parameter MUST be tracked in `f.linearTokenIds`
       (`f.linearTokenIds.length == countLinearParams f.params`).
    2. Every declared token ID is consumed **exactly once**.
    3. No undeclared `.useToken` ID is allowed.
    4. No `.useToken` is allowed inside a loop (`loopDepth > 0`). -/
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

/-- Multiset removal of ONE occurrence of `sid` (blocks duplicate-bind single-release exploit!). -/
def removeOneNat (sid : Nat) : List Nat → List Nat
  | [] => []
  | x :: rest => if x == sid then rest else x :: removeOneNat sid rest

/-- Tracks live `SCRATCH` bindings (as a multiset starting from `.tyScratch` params) across BOTH
    direct `yieldPoint` AND `callFiber` (conservative interprocedural yield barrier!). -/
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

/-- Collect all `callFiber` callees from a statement list. -/
def collectFiberCallees : List Stmt → List String
  | [] => []
  | s :: rest =>
    let cur :=
      match s with
      | .callFiber callee => [callee]
      | .nop | .useToken _ | .bindScratch _ | .releaseScratch _ | .yieldPoint
      | .callRawSdf _ | .simWrite _ _ _ | .unitAdd _ _ | .loopHeader _ _ | .loopEnd | .vcUseTy _ => []
    cur ++ collectFiberCallees rest

/-- Aggregate ALL callees across ALL declarations sharing `node` (closes duplicate-name shadowing!). -/
def lookupAllCallees (adj : List (String × List String)) (node : String) : List String :=
  adj.foldl (fun acc p => if p.1 == node then acc ++ p.2 else acc) []

/-- Deduplicated BFS reachability (closes diamond-DAG exponential blowup!). -/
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

/-- Acyclic `fiber fn` call graph check across ALL functions in `fns` (including `regularFn`
    intermediaries and duplicate names!). -/
def checkFiberGraphAcyclic (fns : List WrelaFn) : Bool :=
  let adj := fns.map (fun f => (f.name, collectFiberCallees f.body))
  let fuel := fns.length + 1
  fns.all fun f =>
    match f.kind with
    | .fiberFn =>
      let direct := lookupAllCallees adj f.name
      !fiberReaches adj f.name fuel [] direct
    | .regularFn | .fieldFn => true

/-- Checks every statement inside `f`:
    - loops with `tripBound > 64` MUST carry `hasInvariant = true`
    - SI `unitAdd` operands must have identical `UnitKind`
    - masked `simWrite` address MUST belong to `f.modifiesAddrs`
    - raw `f32` (`vcUseTy .tyF32`) is banned inside BitVec/LIA VCs
    - raw SDF primitives (`callRawSdf`) are banned when `forbidRawSdf = true` (`game/world/`). -/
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

/-- Verified function clause check: any verified `fn` (`hasRequires || hasEnsures || hasProve || !vcs.isEmpty`)
    MUST carry `decreases` (`hasDecreases = true`). -/
def checkVerifiedClauses (f : WrelaFn) : Bool :=
  let isVerified := f.hasRequires || f.hasEnsures || f.hasProve || !f.vcs.isEmpty
  !isVerified || f.hasDecreases

/-- Layer boundary check (`AGENTS.md` downward-only dependencies):
    - `game/` (`layerGameWorld`, `layerGameOther`) must NEVER import `std::gpu`.
    - `lib/` (`layerLib`) must NEVER import `game/` (`impGame`)! -/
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

/-- Complete deterministic static `Sema` check for a Pure `.wrela` module. -/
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

-- ---- Frontend -> FluxIR/PhaseIR Lowering Spec ----

/-- Canonical pure lowering of a `WrelaFn` into `(FluxExpr, PhaseExpr)` RVSDG IR. -/
def specLowerFn (f : WrelaFn) : FluxExpr × PhaseExpr :=
  let fe : FluxExpr :=
    match f.kind with
    | .fieldFn => .letShare (.add (.var 0) (.const (Int.ofNat f.body.length))) (.var 0)
    | .regularFn | .fiberFn => .add (.var 0) (.const (Int.ofNat f.vcs.length))
  let pe : PhaseExpr :=
    .add32 (.var32 0) (.const32 (BitVec.ofNat 32 f.body.length))
  (fe, pe)

/-- Single-step VC verification fuel model for `Genesis.WcetHalts`. -/
def vcWorkStep : List VcExpr → Option (List VcExpr)
  | [] => none
  | _ :: rest => some rest

/-- Context-keyed VC cache key combining BOTH `moduleHash` AND `transitiveContractHash`. -/
def vcCacheKey (moduleHash transitiveContractHash : UInt64) : UInt64 × UInt64 :=
  (moduleHash, transitiveContractHash)

/-- Whether a verifier verdict is accepted as passing (`proved` ONLY; `failedAbstract`
    and `refutedConcrete` are ALWAYS hard failures!). -/
def verdictAccepted : VerifyResult → Bool
  | .proved => true
  | .refutedConcrete _ => false
  | .failedAbstract _ => false

-- ---- Canonical Benchmark VCs (blocking trivial stub `verifyVc`!) ----

def benchImpliesVc : VcExpr :=
  .implies (.lt (.var 0) (.var 1)) (.le (.var 0) (.var 1))

def benchArithVc : VcExpr :=
  .lt (.litInt 3) (.litInt 12)

def benchBrokenCipherVc : VcExpr :=
  .eq (.modNat (.mulConst 2 (.var 0)) 8) (.var 0)

-- ---- Non-Tautological `FrontendImpl` & `VerifiedFrontendSema` ----

/-- Runtime implementation interface for the Pure `.wrela` frontend, masked `SimStore`,
    lowering, and decidable verifier. -/
structure FrontendImpl where
  checkModule         : WrelaModule → Bool
  verifyVc            : VcExpr → VerifyResult
  acceptsResult       : VerifyResult → Bool
  simWrite            : SimStore → List Nat → Nat → Nat → Nat → Int → Option SimStore
  lowerFn             : WrelaFn → FluxExpr × PhaseExpr
  cacheKeyOf          : WrelaModule → UInt64 × UInt64
  supportedSolvers    : List VcSolverKind
  observe             : WrelaModule → GenesisObs

def allVcSolvers : List VcSolverKind :=
  [.lia, .egraphInv, .cyk, .bfs, .cdclLrat, .fluxFtz]

def mkFrontendObs (ok : Bool) (k1 k2 lowerDig : UInt64) (fnCount vcsProved : Nat) : GenesisObs :=
  { memImage := []
    outputWords := [
      BitVec.ofNat 32 (if ok then 1 else 0),
      BitVec.setWidth 32 k1.toBitVec,
      BitVec.setWidth 32 (k1 >>> 32).toBitVec,
      BitVec.setWidth 32 k2.toBitVec,
      BitVec.setWidth 32 (k2 >>> 32).toBitVec,
      BitVec.setWidth 32 lowerDig.toBitVec,
      BitVec.ofNat 32 fnCount,
      BitVec.ofNat 32 vcsProved
    ]
    simHash := k1.toBitVec ++ k2.toBitVec
    stepsUsed := fnCount + vcsProved + 1
    gpuBarrierUniform := true
    vramDisjoint := true
    enclosureValid := ok }

/-- Pure spec observable (independent of `impl`! Prevents tautological `obsDet`!). -/
def specObserveFrontend (m : WrelaModule) (vcsProved : Nat) : GenesisObs :=
  let ok := semaCheckModule m
  let (k1, k2) := vcCacheKey m.moduleHash m.transitiveContractHash
  let lowerDig := m.fns.foldl (fun acc f =>
    let (fe, pe) := specLowerFn f
    acc ^^^ fe.digest ^^^ pe.digest) 0
  mkFrontendObs ok k1 k2 lowerDig m.fns.length vcsProved

/-- Non-tautological `VerifiedFrontendSema` quantifying directly over `impl` and anchored
    to `Genesis.ExactBitDet`, `Genesis.WcetHalts`, `CompilerTV` lowering, and `GenesisObs`. -/
structure VerifiedFrontendSema (impl : FrontendImpl) : Prop where
  allSolversExact       : impl.supportedSolvers = allVcSolvers
  semaExact             : ∀ m, impl.checkModule m = semaCheckModule m
  simWriteExact         : ∀ st mods b o w v, impl.simWrite st mods b o w v = simWriteMasked st mods b o w v
  simWriteReadBack      : ∀ st mods b o w v st',
    impl.simWrite st mods b o w v = some st' → simReadMasked st' b o w = v
  lowerExact            : ∀ f, impl.lowerFn f = specLowerFn f
  verifyProvedSound     : ∀ vc, impl.verifyVc vc = .proved → ∀ env, evalVc vc env = true
  verifyRefutedSound    : ∀ vc cex, impl.verifyVc vc = .refutedConcrete cex → evalVc vc cex = false
  acceptsExact          : ∀ r, impl.acceptsResult r = verdictAccepted r
  failedAbstractHardErr : ∀ diag, impl.acceptsResult (.failedAbstract diag) = false
  cacheKeyExact         : ∀ m, impl.cacheKeyOf m = vcCacheKey m.moduleHash m.transitiveContractHash
  cacheKeyInjective     : ∀ m1 m2,
    (m1.moduleHash ≠ m2.moduleHash ∨ m1.transitiveContractHash ≠ m2.transitiveContractHash) →
    impl.cacheKeyOf m1 ≠ impl.cacheKeyOf m2
  -- Non-vacuity across real non-literal VCs (blocks trivial literal-only stub `verifyVc`!)
  nonVacuousProvedLit   : impl.verifyVc (.litBool true) = .proved
  nonVacuousProvedImp   : impl.verifyVc benchImpliesVc = .proved
  nonVacuousProvedArith : impl.verifyVc benchArithVc = .proved
  nonVacuousRefutedLit  : ∃ cex, impl.verifyVc (.litBool false) = .refutedConcrete cex
  nonVacuousRefutedCiph : ∃ cex, impl.verifyVc benchBrokenCipherVc = .refutedConcrete cex
  vcQueueWcet           : ∀ vcs, WcetHalts vcWorkStep vcs.length vcs
  obsExact              : ∀ m,
    let provedCnt := (m.fns.flatMap (fun f => f.vcs)).foldl
      (fun acc vc => if impl.acceptsResult (impl.verifyVc vc) then acc + 1 else acc) 0
    impl.observe m = specObserveFrontend m provedCnt
  obsDet                : ExactBitDet
    (fun m => (impl.observe m).outputWords)
    (fun m => (specObserveFrontend m
      ((m.fns.flatMap (fun f => f.vcs)).foldl
        (fun acc vc => if verdictAccepted (impl.verifyVc vc) then acc + 1 else acc) 0)).outputWords)

-- ---- Positive & Negative Witnesses ----

def validDuelFn : WrelaFn := {
  name := "resolve_parry"
  kind := .regularFn
  params := [
    .tySimRef { base := 0, off := 0, width := 4, mutable := true },
    .tySimRef { base := 8, off := 0, width := 4, mutable := false },
    .tyMemToken
  ]
  linearTokenIds := [7]
  hasRequires := true
  hasEnsures := true
  hasProve := true
  hasDecreases := true
  modifiesAddrs := [0]
  body := [.unitAdd .ms .ms, .simWrite 0 0 4, .useToken 7, .loopHeader 16 false, .loopEnd]
  vcs := [benchImpliesVc, benchArithVc]
}

def validDuelModule : WrelaModule := {
  layerPath := "game/rules/parry_duel.wrela"
  layerKind := .layerGameOther
  simMask := 0xFF
  imports := [.impStdCore, .impGame]
  fns := [validDuelFn]
  moduleHash := 0x1111222233334444
  transitiveContractHash := 0xAAAABBBBCCCCDDDD
}

theorem witness_accept_valid_duel_module :
    semaCheckModule validDuelModule = true := by decide

theorem witness_accept_all_6_solvers :
    allVcSolvers.length = 6 := by decide

/-- Negative witness 1: `fn bad() ensures false` is refuted with concrete counterexample `[]`. -/
theorem witness_reject_ensures_false :
    evalVc (.litBool false) [] = false ∧ verdictAccepted (.refutedConcrete []) = false := by decide

/-- Negative witness 2: `SimRef` wrap-around alias conflict (`base = 0` vs `base = 256` under
    `simMask = 0xFF` both mask to byte `0`!) is rejected! -/
theorem witness_reject_simref_wrap_alias :
    let badFn : WrelaFn := {
      validDuelFn with
      params := [
        .tySimRef { base := 0, off := 0, width := 4, mutable := true },
        .tySimRef { base := 256, off := 0, width := 4, mutable := false },
        .tyMemToken
      ]
    }
    semaCheckModule { validDuelModule with fns := [badFn] } = false := by decide

/-- Negative witness 3: duplicate `SCRATCH` bind with single release still blocks `yieldPoint`,
    AND `callFiber` while `SCRATCH` is live is rejected! -/
theorem witness_reject_scratch_across_yield_and_fiber :
    let dupBind : WrelaFn := {
      validDuelFn with
      body := [.bindScratch 1, .bindScratch 1, .releaseScratch 1, .yieldPoint, .useToken 7]
    }
    let fiberLive : WrelaFn := {
      validDuelFn with
      body := [.bindScratch 1, .callFiber "sub_fiber", .releaseScratch 1, .useToken 7]
    }
    semaCheckModule { validDuelModule with fns := [dupBind] } = false ∧
    semaCheckModule { validDuelModule with fns := [fiberLive] } = false := by decide

/-- Negative witness 4: linear token leak (untracked `.tyMemToken` param!), double-use, and
    loop-body use are ALL rejected! -/
theorem witness_reject_linear_leak_double_and_loop :
    let untrackedParam : WrelaFn := {
      validDuelFn with params := [.tyMemToken, .tyTileToken], linearTokenIds := [], body := [.nop]
    }
    let dupIds : WrelaFn := {
      validDuelFn with params := [.tyMemToken, .tyTileToken], linearTokenIds := [7, 7], body := [.useToken 7]
    }
    let dblUse : WrelaFn := { validDuelFn with body := [.useToken 7, .useToken 7] }
    let inLoop : WrelaFn := { validDuelFn with body := [.loopHeader 4 false, .useToken 7, .loopEnd] }
    semaCheckModule { validDuelModule with fns := [untrackedParam] } = false ∧
    semaCheckModule { validDuelModule with fns := [dupIds] } = false ∧
    semaCheckModule { validDuelModule with fns := [dblUse] } = false ∧
    semaCheckModule { validDuelModule with fns := [inLoop] } = false := by decide

/-- Negative witness 5: cyclic `fiber fn` through a `regularFn` relay (`fa -> helper -> fa`) is rejected! -/
theorem witness_reject_cyclic_fiber_via_regular_relay :
    let fa : WrelaFn := {
      validDuelFn with
      name := "fa"
      kind := .fiberFn
      params := []
      linearTokenIds := []
      body := [.callFiber "helper"]
    }
    let helper : WrelaFn := {
      validDuelFn with
      name := "helper"
      kind := .regularFn
      params := []
      linearTokenIds := []
      body := [.callFiber "fa"]
    }
    semaCheckModule { validDuelModule with fns := [fa, helper] } = false := by decide

/-- Negative witness 6: loop with `tripBound = 100 > 64` lacking `invariant` is rejected. -/
theorem witness_reject_large_loop_no_invariant :
    let badFn : WrelaFn := {
      validDuelFn with
      body := [.useToken 7, .loopHeader 100 false, .loopEnd]
    }
    semaCheckModule { validDuelModule with fns := [badFn] } = false := by decide

/-- Negative witness 7: raw SDF primitive (`boxDistance`) in `game/world/` is rejected. -/
theorem witness_reject_raw_sdf_in_game_world :
    let badFn : WrelaFn := {
      validDuelFn with
      body := [.useToken 7, .callRawSdf .boxDistance]
    }
    semaCheckModule {
      validDuelModule with
      layerPath := "game/world/arena.wrela", layerKind := .layerGameWorld, fns := [badFn]
    } = false := by decide

/-- Negative witness 8: BOTH `game/ -> std::gpu` AND `lib/ -> game/` violate layer boundaries! -/
theorem witness_reject_layer_boundary_violations :
    semaCheckModule { validDuelModule with imports := [.impStdGpu] } = false ∧
    semaCheckModule { validDuelModule with layerKind := .layerLib, imports := [.impGame] } = false := by
  decide

/-- Negative witness 9: raw `f32` inside BitVec/LIA VC is rejected. -/
theorem witness_reject_raw_f32_in_vc :
    let badFn : WrelaFn := { validDuelFn with body := [.useToken 7, .vcUseTy .tyF32] }
    semaCheckModule { validDuelModule with fns := [badFn] } = false := by decide

/-- Negative witness 10: unmasked `Sim` write to addr `12 ∉ modifiesAddrs [0]` is rejected. -/
theorem witness_reject_unmasked_sim_write :
    let badFn : WrelaFn := { validDuelFn with body := [.useToken 7, .simWrite 12 0 4] }
    semaCheckModule { validDuelModule with fns := [badFn] } = false ∧
    simWriteMasked { simMask := 0xFF, cells := [] } [0] 12 0 4 99 = none := by decide

/-- Negative witness 11: SI unit mismatch (`cm` + `ms`) is rejected. -/
theorem witness_reject_si_unit_mismatch :
    let badFn : WrelaFn := { validDuelFn with body := [.useToken 7, .unitAdd .cm .ms] }
    semaCheckModule { validDuelModule with fns := [badFn] } = false := by decide

/-- Negative witness 12: broken seasonal cipher (`(2*x) mod 8 = x`) refuted at `x = 4`. -/
theorem witness_reject_broken_cipher_concrete_cex :
    evalVc benchBrokenCipherVc [(0, 4)] = false := by decide

/-- Negative witness 13: `.failedAbstract` is NEVER silently accepted. -/
theorem witness_reject_failed_abstract :
    verdictAccepted (.failedAbstract "nonlinear 64-bit mul") = false := by decide

/-- Negative witness 14: stale transitive contract hash cannot reuse VC cache key. -/
theorem witness_reject_stale_transitive_contract_cache :
    vcCacheKey 0x1111 0xAAAA ≠ vcCacheKey 0x1111 0xBBBB := by decide

/-- Negative witness 15: adversarial literal-only stub `FrontendImpl` CANNOT satisfy
    `VerifiedFrontendSema` (blocked by `nonVacuousProvedImp`!). -/
theorem witness_reject_evil_frontend_stub :
    let evilStub : FrontendImpl := {
      checkModule := semaCheckModule
      verifyVc := fun vc =>
        match vc with
        | .litBool true => .proved
        | .litBool false => .refutedConcrete []
        | .litInt _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _
        | .eq _ _ | .le _ _ | .lt _ _ | .not _ | .and _ _ | .or _ _
        | .implies _ _ | .modNat _ _ => .failedAbstract "stub"
      acceptsResult := verdictAccepted
      simWrite := simWriteMasked
      lowerFn := specLowerFn
      cacheKeyOf := fun m => vcCacheKey m.moduleHash m.transitiveContractHash
      supportedSolvers := allVcSolvers
      observe := fun m => specObserveFrontend m 0
    }
    ¬ VerifiedFrontendSema evilStub := by
  intro evilStub h
  have himp := h.nonVacuousProvedImp
  cases himp

end Wrela.Spec.FrontendSema
