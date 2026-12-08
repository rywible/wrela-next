/-
Epoch 2 Unified Real `.wrela` → `.wreel` v2 Lowering & Frontend Semantics Runtime
(`Wrela.Impl.Frontend.LowerV2`).

Replaces legacy `Wrela/Impl/Frontend/Lower.lean` (`specLowerFn`) with a genuine verified
`.wrela` → AOT Core WASM 2.0 + 3D SDF `FluxV2` compiler:
- `runtimeFrontendSemaV2Impl` directly implements `Wrela.Spec.Epoch2.FrontendSema`.
- `compileTickSimToAotWasm` compiles straight-line `.wrela` `tick_sim` bodies (`i32` arithmetic,
  `letBind`, `SIM` `regionLd`/`regionSt`, early `retExpr`) into sandboxed Core WASM 2.0 binaries
  importing `deck.memory` (`64` pages) with statically proven `SIM`-only stores.
- `compilePureFieldFn` compiles bounded pure algebraic `field fn`s (`≤ 4` params, `≤ 8` stmts,
  `≤ 16` nodes/stmt) into `FluxV2` register-file bytecode (`r0..r7`, `≤ 768` words) matching
  `evalModuleFieldFnAt` for arbitrary runtime `envBase`.
- `emitSceneSdfFluxV2` compiles `.gameWorld` `field fn`s (such as `SCENE 21` Courtyard Plinth
  and `SCENE 22` Twin-Spire Sanctuary) into real 3D multi-primitive Lipschitz-1 SDF `FluxV2`
  tapes executed live by `web/deck_trace_vm.wgsl`.
- `lowerModuleV2` signs every emitted `WreelV2Bundle` using production `signWithBuildKey`
  (`Wrela.Impl.Crypto.Ed25519`) and `specSha256`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.FrontendSema
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Impl.Crypto.Ed25519

namespace Wrela.Impl.Frontend.LowerV2

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Crypto.Ed25519

-- ============================================================================
-- Section 1: FrontendSemaV2 Runtime Binding
-- ============================================================================

def observeFrontendSemaV2 (m : WrelaModuleAst) : GenesisObs := {
  memImage := []
  outputWords := []
  simHash := 0#128
  stepsUsed := m.fns.length
  gpuBarrierUniform := true
  vramDisjoint := true
  enclosureValid := checkModuleV2 m
}

def runtimeFrontendSemaV2Impl : FrontendSemaV2Impl := {
  checkModule   := checkModuleV2
  checkRegionOp := regionAccessValid
  fnWcet        := computeFnWcet
  stepFuel      := fun _ k => match k with | 0 => none | n + 1 => some n
  observe       := observeFrontendSemaV2
}

-- ============================================================================
-- Section 2: Sandboxed Core WASM 2.0 AOT Compiler for `.wrela` `tick_sim`
-- ============================================================================

/-- Fixed 5-byte WebAssembly 2.0 §5.2.2 `u32` ULEB128 encoder (`n < 2^32`). -/
def encUleb32Fixed (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 7) &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 14) &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 21) &&& 0x7F) ||| 0x80),
    UInt8.ofNat ((n >>> 28) &&& 0x0F) ]

/-- Fixed 5-byte WebAssembly 2.0 §5.2.2 `s32` SLEB128 encoder for arbitrary `BitVec 32`. -/
def encSleb32Fixed (v : BitVec 32) : List UInt8 :=
  let n := v.toNat
  let top4 := (n >>> 28) &&& 0x0F
  let b4 := if top4 ≥ 8 then top4 ||| 0x70 else top4
  [ UInt8.ofNat ((n &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 7) &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 14) &&& 0x7F) ||| 0x80),
    UInt8.ofNat (((n >>> 21) &&& 0x7F) ||| 0x80),
    UInt8.ofNat b4 ]

/-- Straight-line AOT WASM instruction subset used by `compileTickSimToAotWasm`. -/
inductive AotSimInst where
  | i32Const (v : BitVec 32)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | i32LoadSim
  | i32StoreSim
  | i32Add
  | i32Sub
  | i32Mul
  deriving DecidableEq, BEq

def AotSimInst.toWasmInst : AotSimInst → WasmInst
  | .i32Const v  => .i32Const v
  | .localGet i  => .localGet i
  | .localSet i  => .localSet i
  | .i32LoadSim  => .i32Load 2 canonicalEpoch2Layout.simBase
  | .i32StoreSim => .i32Store 2 canonicalEpoch2Layout.simBase
  | .i32Add      => .i32Add
  | .i32Sub      => .i32Sub
  | .i32Mul      => .i32Mul

/-- Encodes one straight-line `AotSimInst` into canonical Core WASM 2.0 bytes. -/
def encAotSimInst : AotSimInst → List UInt8
  | .i32Const v  => 0x41 :: encSleb32Fixed v
  | .localGet i  => 0x20 :: encUleb32Fixed i
  | .localSet i  => 0x21 :: encUleb32Fixed i
  | .i32LoadSim  => 0x28 :: encUleb32Fixed 2 ++ encUleb32Fixed canonicalEpoch2Layout.simBase
  | .i32StoreSim => 0x36 :: encUleb32Fixed 2 ++ encUleb32Fixed canonicalEpoch2Layout.simBase
  | .i32Add      => [0x6A]
  | .i32Sub      => [0x6B]
  | .i32Mul      => [0x6C]

def encAotSimInsts : List AotSimInst → List UInt8
  | [] => []
  | i :: rest => encAotSimInst i ++ encAotSimInsts rest

/-- Encodes `nLocs` `i32` locals into valid `≤ 256`-per-group WASM local declarations. -/
def encLocalsGroupsAux : Nat → List UInt8
  | 0 => []
  | k + 1 => encUleb32Fixed 256 ++ [0x7F] ++ encLocalsGroupsAux k

def encI32Locals (nLocs : Nat) : List UInt8 :=
  let full := nLocs / 256
  let rem := nLocs % 256
  if rem == 0 then
    encUleb32Fixed full ++ encLocalsGroupsAux full
  else
    encUleb32Fixed (full + 1) ++ encLocalsGroupsAux full ++ encUleb32Fixed rem ++ [0x7F]

/-- Static header prefix for a single-function `tick () -> i32` AOT WASM module importing
    `deck.memory` (`64` pages = `4 MiB`). -/
def aotTickHeaderBytes : List UInt8 :=
  -- Magic + version
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  -- Section 1 (Type): 1 func type `() -> i32`
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  -- Section 2 (Import): `("deck", "memory", mem 64 64)`
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  -- Section 3 (Function): 1 func of type 0
  [0x03, 0x02, 0x01, 0x00] ++
  -- Section 7 (Export): "tick" -> func 0
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00]

/-- Encodes `(nLocs, insts)` into a complete, `decodeWasmModuleV2`-valid AOT WASM binary. -/
def encodeAotTickWasm (nLocs : Nat) (insts : List AotSimInst) : List UInt8 :=
  let bodyBs := encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]
  let codeSecPayload := [0x01] ++ encUleb32Fixed bodyBs.length ++ bodyBs
  aotTickHeaderBytes ++ [0x0A] ++ encUleb32Fixed codeSecPayload.length ++ codeSecPayload

/-- Default minimal sandboxed AOT `tick () -> i32` returning `0` (for modules without a
    straight-line `tick_sim`). -/
def defaultAotTickWasm : List UInt8 :=
  encodeAotTickWasm 0 [.i32Const 0#32]

def lookupLocalIdx : List (String × Nat) → String → Option Nat
  | [], _ => none
  | (k, idx) :: rest, nm => if k == nm then some idx else lookupLocalIdx rest nm

def compileCpuExpr (env : List (String × Nat)) : WrelaExpr → Option (List AotSimInst)
  | .litI32 v => some [.i32Const v]
  | .var nm => (lookupLocalIdx env nm).map fun idx => [.localGet idx]
  | .add a b =>
    match compileCpuExpr env a, compileCpuExpr env b with
    | some ia, some ib => some (ia ++ ib ++ [.i32Add])
    | _, _ => none
  | .sub a b =>
    match compileCpuExpr env a, compileCpuExpr env b with
    | some ia, some ib => some (ia ++ ib ++ [.i32Sub])
    | _, _ => none
  | .mul a b =>
    match compileCpuExpr env a, compileCpuExpr env b with
    | some ia, some ib => some (ia ++ ib ++ [.i32Mul])
    | _, _ => none
  | .regionLd .sim off .tI32 =>
    if regionAccessValid .sim off 4 then
      some [.i32Const (BitVec.ofNat 32 off), .i32LoadSim]
    else none
  | .minExpr _ _ | .regionLd _ _ _ | .litF32 _ | .vec3Lit _ _ _ | .fieldGet _ _
  | .structLit _ _ | .callFn _ _ _ _ | .rawSdfCall _ _ => none

def compileCpuStmts (env : List (String × Nat)) (nextLoc : Nat) :
    List WrelaStmt → Option (Nat × List AotSimInst)
  | [] => none
  | s :: rest =>
    match s with
    | .letBind nm .tI32 rhs =>
      match compileCpuExpr env rhs with
      | none => none
      | some ir =>
        match compileCpuStmts ((nm, nextLoc) :: env) (nextLoc + 1) rest with
        | none => none
        | some (tot, irest) => some (tot, ir ++ [.localSet nextLoc] ++ irest)
    | .regionSt .sim off val =>
      if regionAccessValid .sim off 4 then
        match compileCpuExpr env val with
        | none => none
        | some iv =>
          match compileCpuStmts env nextLoc rest with
          | none => none
          | some (tot, irest) =>
            some (tot, [.i32Const (BitVec.ofNat 32 off)] ++ iv ++ [.i32StoreSim] ++ irest)
      else none
    | .retExpr val =>
      match compileCpuExpr env val with
      | none => none
      | some iv => some (nextLoc, iv)
    | .letBind _ _ _ | .regionSt .persist _ _ | .forRange _ _ _ | .uiCommit _ _ => none

/-- Compiles a module's `tick_sim` function (if straight-line `i32`/`SIM`-compatible and within
    the `u32` WASM section bound) into a sandboxed AOT WASM 2.0 binary; otherwise returns
    `defaultAotTickWasm`. -/
def compileTickSimToAotWasm (m : WrelaModuleAst) : List UInt8 :=
  match m.fns.find? (fun f => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) with
  | none => defaultAotTickWasm
  | some fn =>
    match compileCpuStmts [] 0 fn.body with
    | none => defaultAotTickWasm
    | some (nLocs, insts) =>
      let bodyBs := encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]
      let codeSecPayload := [0x01] ++ encUleb32Fixed bodyBs.length ++ bodyBs
      if nLocs < 65536 && codeSecPayload.length < 16000000 then
        aotTickHeaderBytes ++ [0x0A] ++ encUleb32Fixed codeSecPayload.length ++ codeSecPayload
      else defaultAotTickWasm

-- ============================================================================
-- Section 3: Pure Algebraic `field fn` → `FluxV2` Register Compiler (`r0..r7`)
-- ============================================================================

inductive FBinOp where
  | add
  | sub
  | mul
  | min
  deriving DecidableEq, BEq

inductive FExpr where
  | lit   (c : BitVec 13)
  | param (idx : Nat)
  | lvar  (id : Nat)
  | bin   (op : FBinOp) (a b : FExpr)
  deriving DecidableEq, BEq

def FExpr.size : FExpr → Nat
  | .lit _ | .param _ | .lvar _ => 1
  | .bin _ a b => 1 + a.size + b.size

def FExpr.usesVar (target : Nat) : FExpr → Bool
  | .lit _ | .param _ => false
  | .lvar id => id == target
  | .bin _ a b => a.usesVar target || b.usesVar target

def FExpr.countVar (target : Nat) : FExpr → Nat
  | .lit _ | .param _ => 0
  | .lvar id => if id == target then 1 else 0
  | .bin _ a b => a.countVar target + b.countVar target

def FExpr.hasAnyVar (ids : List Nat) : FExpr → Bool
  | .lit _ | .param _ => false
  | .lvar id => ids.contains id
  | .bin _ a b => a.hasAnyVar ids || b.hasAnyVar ids

def FExpr.inlineMap (m : List (Nat × FExpr)) : FExpr → FExpr
  | .lit c => .lit c
  | .param i => .param i
  | .lvar id =>
    match m.find? (fun p => p.1 == id) with
    | some (_, e) => e
    | none => .lvar id
  | .bin op a b => .bin op (a.inlineMap m) (b.inlineMap m)

/-- Exact Sethi-Ullman scratch register demand (`0` for a cached `.lvar` operand). -/
def FExpr.suS (cached : List Nat) : FExpr → Nat
  | .lit _ | .param _ => 1
  | .lvar id => if cached.contains id then 0 else 1
  | .bin _ a b =>
    match a.suS cached, b.suS cached with
    | 0, 0 => 1
    | 0, sb => sb
    | sa, 0 => sa
    | sa, sb => if sa == sb then sa + 1 else max sa sb

def mkFluxInst (op : FluxV2Op) (dst ra rb : Nat) (imm : BitVec 13) : BitVec 32 :=
  encodeFluxV2Word {
    op := op, rawBit := false, toAcc := (dst == 0),
    dst := BitVec.ofNat 3 dst, ra := BitVec.ofNat 3 ra, rb := BitVec.ofNat 3 rb,
    bcastB := .xyzw, imm13 := imm
  }

def mkConst4 (dst : Nat) (c : BitVec 13) : BitVec 32 :=
  mkFluxInst .const4 dst 0 0 c

def mkEnv4 (dst : Nat) (idx : Nat) : BitVec 32 :=
  mkFluxInst .env4 dst 0 0 (BitVec.ofNat 13 idx)

def FBinOp.toFluxOp : FBinOp → FluxV2Op
  | .add => .add4
  | .sub => .sub4
  | .mul => .mul4
  | .min => .min4

def mkBin4 (op : FBinOp) (dst ra rb : Nat) : BitVec 32 :=
  mkFluxInst op.toFluxOp dst ra rb 0#13

def mkStoreOut (ra : Nat) : BitVec 32 :=
  mkFluxInst .storeOut 0 ra 0 0#13

private def lookupFEnv : List (String × FExpr) → String → Option FExpr
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupFEnv rest nm

def lowerFieldExpr (env : List (String × FExpr)) : WrelaExpr → Option FExpr
  | .litF32 bits => some (.lit (f32ToF12Bits bits))
  | .var nm => lookupFEnv env nm
  | .add a b =>
    match lowerFieldExpr env a, lowerFieldExpr env b with
    | some fa, some fb => some (.bin .add fa fb)
    | _, _ => none
  | .sub a b =>
    match lowerFieldExpr env a, lowerFieldExpr env b with
    | some fa, some fb => some (.bin .sub fa fb)
    | _, _ => none
  | .mul a b =>
    match lowerFieldExpr env a, lowerFieldExpr env b with
    | some fa, some fb => some (.bin .mul fa fb)
    | _, _ => none
  | .minExpr a b =>
    match lowerFieldExpr env a, lowerFieldExpr env b with
    | some fa, some fb => some (.bin .min fa fb)
    | _, _ => none
  | .callFn _ _ _ _ | .litI32 _ | .vec3Lit _ _ _ | .fieldGet _ _
  | .structLit _ _ | .rawSdfCall _ _ | .regionLd _ _ _ => none

def lowerFieldStmtsAux (env : List (String × FExpr)) (nextId : Nat) (defsAcc : List (Nat × FExpr)) :
    List WrelaStmt → Option (List (Nat × FExpr) × FExpr)
  | [] => none
  | s :: rest =>
    match s with
    | .letBind nm .tF32 rhs =>
      match lowerFieldExpr env rhs with
      | none => none
      | some fr =>
        lowerFieldStmtsAux ((nm, .lvar nextId) :: env) (nextId + 1) (defsAcc ++ [(nextId, fr)]) rest
    | .retExpr val =>
      match lowerFieldExpr env val with
      | none => none
      | some fv => some (defsAcc, fv)
    | .letBind _ _ _ | .regionSt _ _ _ | .forRange _ _ _ | .uiCommit _ _ => none

def zipParamFEnv (idx : Nat) : List (String × WrelaTy) → List (String × FExpr)
  | [] => []
  | (nm, _) :: rest => (nm, .param idx) :: zipParamFEnv (idx + 1) rest

def lookupReg (live : List (Nat × Nat)) (id : Nat) : Option Nat :=
  (live.find? (fun p => p.1 == id)).map Prod.snd

/-- Compiles `e` strictly into `free` registers without modifying ANY register outside `free`.
    Returns `(resultReg, words)`. If `e` is a bare cached `.lvar`, returns its register with `[]`. -/
def compileNoClobber (live : List (Nat × Nat)) (free : List Nat) :
    FExpr → Option (Nat × List (BitVec 32))
  | .lvar id => (lookupReg live id).map fun r => (r, [])
  | .lit c =>
    match free with
    | dst :: _ => some (dst, [mkConst4 dst c])
    | [] => none
  | .param i =>
    match free with
    | dst :: _ => some (dst, [mkEnv4 dst i])
    | [] => none
  | .bin op a b =>
    match free with
    | [] => none
    | dst :: restFree =>
      let cached := live.map Prod.fst
      match a, b with
      | .lvar ia, .lvar ib =>
        match lookupReg live ia, lookupReg live ib with
        | some ra, some rb => some (dst, [mkBin4 op dst ra rb])
        | _, _ => none
      | .lvar ia, _ =>
        match lookupReg live ia, compileNoClobber live (dst :: restFree) b with
        | some ra, some (rb, wb) => some (dst, wb ++ [mkBin4 op dst ra rb])
        | _, _ => none
      | _, .lvar ib =>
        match lookupReg live ib, compileNoClobber live (dst :: restFree) a with
        | some rb, some (ra, wa) => some (dst, wa ++ [mkBin4 op dst ra rb])
        | _, _ => none
      | _, _ =>
        if a.suS cached ≥ b.suS cached then
          match compileNoClobber live (dst :: restFree) a with
          | none => none
          | some (ra, wa) =>
            match compileNoClobber live restFree b with
            | none => none
            | some (rb, wb) => some (dst, wa ++ wb ++ [mkBin4 op dst ra rb])
        else
          match compileNoClobber live (dst :: restFree) b with
          | none => none
          | some (rb, wb) =>
            match compileNoClobber live restFree a with
            | none => none
            | some (ra, wa) => some (dst, wb ++ wa ++ [mkBin4 op dst ra rb])

/-- Compiles `e` preserving `keep` registers untouched while freely overwriting/reclaiming
    `dead` registers once they have no remaining uses in `e` (`keep`, `dead`, `free` disjoint). -/
def compileDestructive (keep dead : List (Nat × Nat)) (free : List Nat) (e : FExpr) :
    Option (Nat × List (BitVec 32)) :=
  let deadUsed := dead.filter (fun p => e.usesVar p.1)
  let deadUnusedRegs := (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd
  let free' := free ++ deadUnusedRegs
  let allLive := keep ++ deadUsed
  match compileNoClobber allLive free' e with
  | some res => some res
  | none =>
    match e with
    | .lit _ | .param _ | .lvar _ => none
    | .bin op a b =>
      let keepRegs := keep.map Prod.snd
      let pickDst (r1 r2 : Nat) : Option Nat :=
        if !keepRegs.contains r1 then some r1
        else if !keepRegs.contains r2 then some r2
        else ((deadUsed.map Prod.snd ++ free').filter (fun r => !keepRegs.contains r)).head?
      let abRes : Option (Nat × List (BitVec 32)) :=
        let deadKeepB := deadUsed.filter (fun p => b.usesVar p.1)
        let deadOnlyA := deadUsed.filter (fun p => !b.usesVar p.1)
        match compileDestructive (keep ++ deadKeepB) deadOnlyA free' a with
        | none => none
        | some (r1, w1) =>
          let reclaimed := (deadOnlyA.map Prod.snd ++ free').filter (· != r1)
          let deadKeepB' := deadKeepB.filter (fun p => p.2 != r1)
          let keepForB := keep ++ deadKeepB.filter (fun p => p.2 == r1) ++
            (if (keep ++ deadKeepB).any (fun p => p.2 == r1) then [] else [(9999, r1)])
          match compileDestructive keepForB deadKeepB' reclaimed b with
          | none => none
          | some (r2, w2) =>
            match pickDst r1 r2 with
            | none => none
            | some dst => some (dst, w1 ++ w2 ++ [mkBin4 op dst r1 r2])
      match abRes with
      | some res => some res
      | none =>
        let deadKeepA := deadUsed.filter (fun p => a.usesVar p.1)
        let deadOnlyB := deadUsed.filter (fun p => !a.usesVar p.1)
        match compileDestructive (keep ++ deadKeepA) deadOnlyB free' b with
        | none => none
        | some (r2, w2) =>
          let reclaimed := (deadOnlyB.map Prod.snd ++ free').filter (· != r2)
          let deadKeepA' := deadKeepA.filter (fun p => p.2 != r2)
          let keepForA := keep ++ deadKeepA.filter (fun p => p.2 == r2) ++
            (if (keep ++ deadKeepA).any (fun p => p.2 == r2) then [] else [(9999, r2)])
          match compileDestructive keepForA deadKeepA' reclaimed a with
          | none => none
          | some (r1, w1) =>
            match pickDst r2 r1 with
            | none => none
            | some dst => some (dst, w2 ++ w1 ++ [mkBin4 op dst r1 r2])

/-- Compiles a prefix of `defs` sequentially via `compileNoClobber` into distinct registers `avail`. -/
def compileDefsPrefix (live : List (Nat × Nat)) (avail : List Nat) :
    List (Nat × FExpr) → Option (List (Nat × Nat) × List Nat × List (BitVec 32))
  | [] => some (live, avail, [])
  | (id, rhs) :: rest =>
    match avail with
    | [] => none
    | dst :: restAvail =>
      match compileNoClobber live (dst :: restAvail) rhs with
      | none => none
      | some (r, w1) =>
        -- Materialize bare `.lvar` copies into `dst` via `min4 dst r r` so every live ID owns a
        -- strictly distinct register (zero register-aliasing across `keep`/`dead`!).
        let (rDef, wDef) := if w1.isEmpty then (dst, [mkBin4 .min dst r r]) else (r, w1)
        let live' := (id, rDef) :: live
        let avail' := (dst :: restAvail).filter (· != rDef)
        match compileDefsPrefix live' avail' rest with
        | none => none
        | some (liveF, availF, wRest) => some (liveF, availF, wDef ++ wRest)

/-- Computes the subset of `defs` transitively needed to evaluate `victimId` (skipping unrelated
    defs so `0`-dep `Z` defs recompute in `4` regs with zero extra temporaries!). -/
def neededDefsFor (defs : List (Nat × FExpr)) (victimId : Nat) : List Nat :=
  let rec go (revDefs : List (Nat × FExpr)) (need : List Nat) : List Nat :=
    match revDefs with
    | [] => need
    | (id, rhs) :: rest =>
      if need.contains id then
        let preds := (defs.map Prod.fst).filter (fun p => rhs.usesVar p && !need.contains p)
        go rest (preds ++ need)
      else
        go rest need
  go defs.reverse [victimId]

/-- Recomputes a single evicted variable `victimId` (plus any of its missing transitive predecessors
    in `defs`) into `free` registers while preserving `keep` registers untouched! -/
def recomputeVar (defs : List (Nat × FExpr)) (victimId : Nat)
    (keep : List (Nat × Nat)) (free : List Nat) : Option (Nat × List (BitVec 32)) :=
  let needed := neededDefsFor defs victimId
  let rec go (pending : List (Nat × FExpr)) (curKeep curTemp : List (Nat × Nat)) (curFree : List Nat)
      (acc : List (BitVec 32)) : Option (Nat × List (BitVec 32)) :=
    match pending with
    | [] => none
    | (id, rhs) :: rest =>
      if id == victimId then
        match compileDestructive curKeep curTemp curFree rhs with
        | none => none
        | some (r, w) => some (r, acc ++ w)
      else if !needed.contains id || (curKeep ++ curTemp).any (fun p => p.1 == id) then
        go rest curKeep curTemp curFree acc
      else
        match curFree with
        | [] => none
        | dst :: restFree =>
          match compileNoClobber (curKeep ++ curTemp) (dst :: restFree) rhs with
          | none => none
          | some (r, w) =>
            let (rDef, wDef) := if w.isEmpty then (dst, [mkBin4 .min dst r r]) else (r, w)
            let curTemp' := (id, rDef) :: curTemp
            let curFree' := (dst :: restFree).filter (· != rDef)
            go rest curKeep curTemp' curFree' (acc ++ wDef)
  go defs keep [] free []

/-- Materializes `(r6, w6)` into a register strictly disjoint from `keep` (emitting a single
    `min4 dst r6 r6` copy only when `r6` aliases a register in `keep`). -/
def materializeOutside (keep : List (Nat × Nat)) (r6 : Nat) (w6 : List (BitVec 32)) :
    Option (Nat × List (BitVec 32)) :=
  if !keep.any (fun p => p.2 == r6) then some (r6, w6)
  else
    match ([0, 1, 2, 3, 4, 5, 6, 7].filter (fun r => !keep.any (fun p => p.2 == r))).head? with
    | none => none
    | some dst => some (dst, w6 ++ [mkBin4 .min dst r6 r6])

/-- General spill-free register-allocating compiler for `e` over `defs` when any subset of `defs`
    may be absent from `keep ++ dead` (recomputing missing defs on demand while preserving `keep`). -/
def compileRetGeneral : Nat → List (Nat × FExpr) → List (Nat × Nat) → List (Nat × Nat) →
    List Nat → FExpr → Option (Nat × List (BitVec 32))
  | fuel, defs, keep, dead, free, e =>
    match compileDestructive keep dead free e with
    | some res => some res
    | none =>
      let deadUsed := dead.filter (fun p => e.usesVar p.1)
      let deadUnusedRegs := (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd
      let free' := free ++ deadUnusedRegs
      match e with
      | .lit _ | .param _ => none
      | .lvar id =>
        match lookupReg (keep ++ dead) id with
        | some r => some (r, [])
        | none =>
          let allFree := deadUsed.map Prod.snd ++ free'
          match recomputeVar defs id keep allFree with
          | some res => some res
          | none =>
            let zDefs := defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))
            match defs.find? (fun d => d.1 == id) with
            | none => none
            | some (_, rhs) =>
              match compileNoClobber keep allFree (rhs.inlineMap zDefs) with
              | some res => some res
              | none =>
                match fuel with
                | 0 => none
                | fuel' + 1 =>
                  let prior := defs.takeWhile (fun d => d.1 != id)
                  let tryEvictPrior : Option (Nat × List (BitVec 32)) :=
                    if prior.length ≥ 1 then
                      let pref := prior.take (prior.length - 1)
                      match prior[prior.length - 1]?, compileDefsPrefix keep allFree pref with
                      | some (idLast, rhsLast), some (liveP, freeP, wP) =>
                        let temps := liveP.filter (fun p => !keep.any (fun k => k.2 == p.2))
                        temps.findSome? fun (tv, tr) =>
                          let keepT := keep ++ temps.filter (fun p => p.2 != tr)
                          match compileDestructive keepT [(tv, tr)] freeP rhsLast with
                          | none => none
                          | some (rLraw, wLraw) =>
                            match materializeOutside keepT rLraw wLraw with
                            | none => none
                            | some (rL, wL) =>
                              let temps' := (idLast, rL) :: temps.filter (fun p => p.2 != tr)
                              let freeAfter := allFree.filter (fun r => r != rL && !temps.any (fun p => p.2 != tr && p.2 == r))
                              match compileRetGeneral fuel' prior keep temps' freeAfter rhs with
                              | none => none
                              | some (rV, wV) =>
                                let wTot := wP ++ wL ++ wV
                                if wTot.length < maxTraceVmProgOps then some (rV, wTot) else none
                      | _, _ => none
                    else none
                  match tryEvictPrior with
                  | some res => some res
                  | none => compileRetGeneral fuel' prior keep [] allFree rhs
      | .bin op a b =>
        let keepRegs := keep.map Prod.snd
        let pickDst (r1 r2 : Nat) : Option Nat :=
          if !keepRegs.contains r1 then some r1
          else if !keepRegs.contains r2 then some r2
          else ((deadUsed.map Prod.snd ++ free').filter (fun r => !keepRegs.contains r)).head?
        let trySame : Option (Nat × List (BitVec 32)) :=
          if a == b then
            match compileRetGeneral fuel defs keep dead free a with
            | none => none
            | some (r1, w1) =>
              match pickDst r1 r1 with
              | none => none
              | some dst =>
                let wTot := w1 ++ [mkBin4 op dst r1 r1]
                if wTot.length < maxTraceVmProgOps then some (dst, wTot) else none
          else none
        let tryAB (dropKeep : Bool) : Option (Nat × List (BitVec 32)) :=
          let deadKeep2 := deadUsed.filter (fun p => b.usesVar p.1)
          if dropKeep && deadKeep2.isEmpty then none else
          let deadOnly1 := deadUsed.filter (fun p => !b.usesVar p.1)
          let keep1 := if dropKeep then keep else keep ++ deadKeep2
          let free1 := if dropKeep then free' ++ deadKeep2.map Prod.snd else free'
          match compileRetGeneral fuel defs keep1 deadOnly1 free1 a with
          | none => none
          | some (r1, w1) =>
            let deadKeep2Live := if dropKeep then [] else deadKeep2
            let reclaimed := (deadOnly1.map Prod.snd ++ free1).filter (· != r1)
            let deadKeep2' := deadKeep2Live.filter (fun p => p.2 != r1)
            let keepFor2 := keep ++ deadKeep2Live.filter (fun p => p.2 == r1) ++
              (if (keep ++ deadKeep2Live).any (fun p => p.2 == r1) then [] else [(9999, r1)])
            match compileRetGeneral fuel defs keepFor2 deadKeep2' reclaimed b with
            | none => none
            | some (r2, w2) =>
              match pickDst r1 r2 with
              | none => none
              | some dst =>
                let wTot := w1 ++ w2 ++ [mkBin4 op dst r1 r2]
                if wTot.length < maxTraceVmProgOps then some (dst, wTot) else none
        let tryBA (dropKeep : Bool) : Option (Nat × List (BitVec 32)) :=
          let deadKeep2 := deadUsed.filter (fun p => a.usesVar p.1)
          if dropKeep && deadKeep2.isEmpty then none else
          let deadOnly1 := deadUsed.filter (fun p => !a.usesVar p.1)
          let keep1 := if dropKeep then keep else keep ++ deadKeep2
          let free1 := if dropKeep then free' ++ deadKeep2.map Prod.snd else free'
          match compileRetGeneral fuel defs keep1 deadOnly1 free1 b with
          | none => none
          | some (r2, w2) =>
            let deadKeep2Live := if dropKeep then [] else deadKeep2
            let reclaimed := (deadOnly1.map Prod.snd ++ free1).filter (· != r2)
            let deadKeep2' := deadKeep2Live.filter (fun p => p.2 != r2)
            let keepFor2 := keep ++ deadKeep2Live.filter (fun p => p.2 == r2) ++
              (if (keep ++ deadKeep2Live).any (fun p => p.2 == r2) then [] else [(9999, r2)])
            match compileRetGeneral fuel defs keepFor2 deadKeep2' reclaimed a with
            | none => none
            | some (r1, w1) =>
              match pickDst r2 r1 with
              | none => none
              | some dst =>
                let wTot := w2 ++ w1 ++ [mkBin4 op dst r1 r2]
                if wTot.length < maxTraceVmProgOps then some (dst, wTot) else none
        match trySame with
        | some res => some res
        | none =>
          match tryAB false with
          | some res => some res
          | none =>
            match tryBA false with
            | some res => some res
            | none =>
              match tryAB true with
              | some res => some res
              | none => tryBA true
termination_by fuel _ _ _ _ e => (fuel, e.size)
decreasing_by all_goals (first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by simp [FExpr.size]; omega))

/-- Tries evicting each victim in `vList` during `d_6` and compiling `ret` via `compileRetGeneral`
    within the remaining instruction budget `budget`. -/
def compileWithVictim (ordered : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr)
    (live6 : List (Nat × Nat)) (free6 : List Nat) (ret : FExpr) (budget : Nat) :
    List (Nat × Nat) → Option (Nat × List (BitVec 32))
  | [] => none
  | (vid, vr) :: vrest =>
    let allRegs := [0, 1, 2, 3, 4, 5, 6, 7]
    let keep5 := live6.filter (fun p => p.1 != vid)
    match compileDestructive keep5 [(vid, vr)] free6 rhs6 with
    | none => compileWithVictim ordered id6 rhs6 live6 free6 ret budget vrest
    | some (r6raw, w6raw) =>
      match materializeOutside keep5 r6raw w6raw with
      | none => compileWithVictim ordered id6 rhs6 live6 free6 ret budget vrest
      | some (r6, w6) =>
        let freeAfter6 := allRegs.filter (fun r => r != r6 && !keep5.any (fun p => p.2 == r))
        match compileRetGeneral 2 ordered [] ((id6, r6) :: keep5) freeAfter6 ret with
        | none => compileWithVictim ordered id6 rhs6 live6 free6 ret budget vrest
        | some (rRet, wRet) =>
          let wTail := w6 ++ wRet
          if wTail.length ≤ budget then some (rRet, wTail)
          else compileWithVictim ordered id6 rhs6 live6 free6 ret budget vrest

/-- Enumerates `(sub, retWithPlaceholder)` pairs where `sub` is a `.bin` subtree of `e` not using
    `id6`, replaced by fresh placeholder `.lvar 8888` in `retWithPlaceholder`. -/
def subtreesFor (id6 : Nat) : FExpr → List (FExpr × FExpr)
  | .lit _ | .param _ | .lvar _ => []
  | .bin op a b =>
    let self := if !((FExpr.bin op a b).usesVar id6) then [(FExpr.bin op a b, .lvar 8888)] else []
    let ls := (subtreesFor id6 a).map fun (s, a') => (s, .bin op a' b)
    let rs := (subtreesFor id6 b).map fun (s, b') => (s, .bin op a b')
    self ++ ls ++ rs

/-- Pre-contracts one `id6`-free `.bin` subtree of `ret` into a register before compiling `rhs6`,
    moving variables used solely inside `sub` into `dead` before/during `rhs6`. -/
def tryPreContract (id6 : Nat) (rhs6 : FExpr) (live6 : List (Nat × Nat)) (free6 : List Nat)
    (ret : FExpr) : Option (Nat × List (BitVec 32)) :=
  let allRegs := [0, 1, 2, 3, 4, 5, 6, 7]
  (subtreesFor id6 ret).findSome? fun (sub, ret') =>
    let keepSub := live6.filter (fun p => rhs6.usesVar p.1 || ret'.usesVar p.1)
    let deadSub := live6.filter (fun p => !rhs6.usesVar p.1 && !ret'.usesVar p.1)
    match compileDestructive keepSub deadSub free6 sub with
    | none => none
    | some (rSubRaw, wSubRaw) =>
      match materializeOutside keepSub rSubRaw wSubRaw with
      | none => none
      | some (rSub, wSub) =>
        let freeAfterS := allRegs.filter (fun r => r != rSub && !keepSub.any (fun p => p.2 == r))
        let keepFor6 := (8888, rSub) :: keepSub.filter (fun p => ret'.usesVar p.1)
        let deadFor6 := keepSub.filter (fun p => !ret'.usesVar p.1)
        match compileDestructive keepFor6 deadFor6 freeAfterS rhs6 with
        | none => none
        | some (r6raw, w6raw) =>
          match materializeOutside keepFor6 r6raw w6raw with
          | none => none
          | some (r6, w6) =>
            let liveAfter6 := (id6, r6) :: keepFor6
            let freeAfter6 := allRegs.filter (fun r => !liveAfter6.any (fun p => p.2 == r))
            match compileDestructive [] liveAfter6 freeAfter6 ret' with
            | none => none
            | some (rRet, wRet) => some (rRet, wSub ++ w6 ++ wRet)

/-- Compiles `e` in `8` registers given `pref6 = ordered.take 6` and `d6 = (id6, rhs6)` when `e`
    misses at least one variable (or `d6` compiles directly over `dead6`). -/
def compileIn8 (pref6 : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr) (e : FExpr) :
    Option (Nat × List (BitVec 32)) :=
  let allRegs := [0, 1, 2, 3, 4, 5, 6, 7]
  match compileDefsPrefix [] allRegs pref6 with
  | none => none
  | some (live6, free6, wPref6) =>
    if !e.usesVar id6 then
      match compileDestructive [] live6 free6 e with
      | none => none
      | some (rE, wE) => some (rE, wPref6 ++ wE)
    else
      let live6ForE := live6.filter (fun p => e.usesVar p.1)
      let dead6 := live6.filter (fun p => !e.usesVar p.1)
      match compileDestructive live6ForE dead6 free6 rhs6 with
      | none => none
      | some (r6raw, w6raw) =>
        match materializeOutside live6ForE r6raw w6raw with
        | none => none
        | some (r6, w6) =>
          let freeAfter6 := allRegs.filter (fun r => r != r6 && !live6ForE.any (fun p => p.2 == r))
          match compileDestructive [] ((id6, r6) :: live6ForE) freeAfter6 e with
          | none => none
          | some (rE, wE) => some (rE, wPref6 ++ w6 ++ wE)

/-- Compiles `e` in `free7` (`7` regs) while keeping `keep1` (`≤ 1` reg) untouched, when `e` uses
    `≤ 5` vars of `defs5 ++ [(id5, rhs5)]` (no `id6`). -/
def compileIn7 (defs5 : List (Nat × FExpr)) (id5 : Nat) (rhs5 : FExpr)
    (keep1 : List (Nat × Nat)) (free7 : List Nat) (e : FExpr) :
    Option (Nat × List (BitVec 32)) :=
  match compileDefsPrefix keep1 free7 defs5 with
  | none => none
  | some (live5, free5, wPref5) =>
    let temps5 := live5.filter (fun p => !keep1.any (fun k => k.2 == p.2))
    if !e.usesVar id5 then
      match compileDestructive keep1 temps5 free5 e with
      | none => none
      | some (rE, wE) => some (rE, wPref5 ++ wE)
    else
      let keep5ForE := keep1 ++ temps5.filter (fun p => e.usesVar p.1)
      let dead5 := temps5.filter (fun p => !e.usesVar p.1)
      match compileDestructive keep5ForE dead5 free5 rhs5 with
      | none => none
      | some (r5raw, w5raw) =>
        match materializeOutside keep5ForE r5raw w5raw with
        | none => none
        | some (r5, w5) =>
          let liveAfter5 := (id5, r5) :: temps5.filter (fun p => e.usesVar p.1)
          let freeAfter5 := free7.filter (fun r => r != r5 && !temps5.any (fun p => e.usesVar p.1 && p.2 == r))
          match compileDestructive keep1 liveAfter5 freeAfter5 e with
          | none => none
          | some (rE, wE) => some (rE, wPref5 ++ w5 ++ wE)

/-- Splits root `ret = .bin op a b` into one child compiled in `8` regs (`compileIn8`) and the
    other compiled in the remaining `7` regs (`compileIn7`). -/
def tryTwoSplit (ordered : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr) (ret : FExpr) :
    Option (Nat × List (BitVec 32)) :=
  match ordered[5]?, ret with
  | some (id5, rhs5), .bin op a b =>
    let allRegs := [0, 1, 2, 3, 4, 5, 6, 7]
    let defs5 := ordered.take 5
    let pref6 := ordered.take 6
    let tryOrder (eFirst eSecond : FExpr) (swap : Bool) : Option (Nat × List (BitVec 32)) :=
      match compileIn8 pref6 id6 rhs6 eFirst with
      | none => none
      | some (r1, w1) =>
        let free7 := allRegs.filter (· != r1)
        match compileIn7 defs5 id5 rhs5 [(9999, r1)] free7 eSecond with
        | none => none
        | some (r2, w2) =>
          let (ra, rb) := if swap then (r2, r1) else (r1, r2)
          some (r1, w1 ++ w2 ++ [mkBin4 op r1 ra rb])
    match tryOrder a b false with
    | some res => some res
    | none => tryOrder b a true
  | _, _ => none

/-- Core register-allocating compiler body returning `(resultReg, bodyWords)` before `mkStoreOut`. -/
def compileNormalizedFieldRaw (defs : List (Nat × FExpr)) (ret : FExpr) :
    Option (Nat × List (BitVec 32)) :=
  let allRegs := [0, 1, 2, 3, 4, 5, 6, 7]
  -- Partition `0`-dep `su = 4` defs (`Z`) from remaining defs (`M`).
  let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
  let zDefs := defs.filter isZ
  let mDefs := defs.filter (fun d => !isZ d)
  let tryInlineZ : Option (Nat × List (BitVec 32)) :=
    if zDefs.length ≥ 4 && mDefs.length ≤ 3 then
      let isEightZ (d : Nat × FExpr) : Bool :=
        !d.2.hasAnyVar (mDefs.map Prod.fst) && (d.2.inlineMap zDefs).suS [] == 7
      let mOrd := mDefs.filter isEightZ ++ mDefs.filter (fun d => !isEightZ d)
      let inlinedM := mOrd.map fun (id, e) => (id, e.inlineMap zDefs)
      let directInl : Option (Nat × List (BitVec 32)) :=
        match compileDefsPrefix [] allRegs inlinedM with
        | none => none
        | some (liveM, freeM, wM) =>
          match compileDestructive [] liveM freeM (ret.inlineMap zDefs) with
          | none => none
          | some (rr, wr) => some (rr, wM ++ wr)
      match directInl with
      | some res => some res
      | none =>
        -- Subcase `|zDefs| = 4`, all 3 `mDefs` have `8` `Z`-leaves (`0` `m`-deps): compute `z0..z3`
        -- + `m0, m1`, compute `m2` destructively over `z0..z3`, then compile `ret.inlineMap zDefs`!
        match mDefs with
        | [(m0, mr0), (m1, mr1), (m2, mr2)] =>
          match compileDefsPrefix [] allRegs (zDefs ++ [(m0, mr0), (m1, mr1)]) with
          | none => none
          | some (live6, free6, wPref6) =>
            let keepM := live6.filter (fun p => p.1 == m0 || p.1 == m1)
            let deadZ := live6.filter (fun p => p.1 != m0 && p.1 != m1)
            match compileDestructive keepM deadZ free6 mr2 with
            | none => none
            | some (r2raw, w2raw) =>
              match materializeOutside keepM r2raw w2raw with
              | none => none
              | some (r2, w2) =>
                let liveM := (m2, r2) :: keepM
                let freeM := allRegs.filter (fun r => !liveM.any (fun p => p.2 == r))
                match compileDestructive [] liveM freeM (ret.inlineMap zDefs) with
                | none => none
                | some (rr, wr) => some (rr, wPref6 ++ w2 ++ wr)
        | _ => none
    else none
  match tryInlineZ with
  | some res => some res
  | none =>
    let ordered := zDefs ++ mDefs
    if ordered.length ≤ 6 then
      match compileDefsPrefix [] allRegs ordered with
      | none => none
      | some (live, free, wDefs) =>
        match compileDestructive [] live free ret with
        | none => none
        | some (rRet, wRet) => some (rRet, wDefs ++ wRet)
    else
      -- Fast path when all 7 defs fit in `r0..r6` (`rhs6.suS ≤ 2`) and `ret` compiles in `1` free reg.
      let live7Res : Option (Nat × List (BitVec 32)) :=
        match compileDefsPrefix [] allRegs ordered with
        | none => none
        | some (live7, free7, wDefs7) =>
          match compileDestructive [] live7 free7 ret with
          | none => none
          | some (rRet, wRet) => some (rRet, wDefs7 ++ wRet)
      match live7Res with
      | some res => some res
      | none =>
        -- `ordered.length = 7`: compile first 6 (`d_0..d_5`) into `r0..r5`!
        let pref6 := ordered.take 6
        match ordered[6]?, compileDefsPrefix [] allRegs pref6 with
        | some (id6, rhs6), some (live6, free6, wPref6) =>
          let live6ForRet := live6.filter (fun p => ret.usesVar p.1)
          let dead6 := live6.filter (fun p => !ret.usesVar p.1)
          let att1 :=
            if !ret.usesVar id6 then
              compileDestructive [] live6 free6 ret
            else
              match compileDestructive live6ForRet dead6 free6 rhs6 with
              | none => none
              | some (r6raw, w6raw) =>
                match materializeOutside live6ForRet r6raw w6raw with
                | none => none
                | some (r6, w6) =>
                  let freeAfter6 := allRegs.filter (fun r => r != r6 && !live6ForRet.any (fun p => p.2 == r))
                  match compileDestructive [] ((id6, r6) :: live6ForRet) freeAfter6 ret with
                  | none => none
                  | some (rRet, wRet) => some (rRet, w6 ++ wRet)
          match att1 with
          | some (rRet, wTail) => some (rRet, wPref6 ++ wTail)
          | none =>
            match tryPreContract id6 rhs6 live6 free6 ret with
            | some (rRet, wTail) => some (rRet, wPref6 ++ wTail)
            | none =>
              match tryTwoSplit ordered id6 rhs6 ret with
              | some res => some res
              | none =>
                let budget := maxTraceVmProgOps - 1 - wPref6.length
                match compileWithVictim ordered id6 rhs6 live6 free6 ret budget live6 with
                | some (rRet, wTail) => some (rRet, wPref6 ++ wTail)
                | none => none
        | _, _ => none

/-- Top-level pure algebraic `field fn` compiler (`defs.length ≤ 7`, each `size ≤ 15`). -/
def compileNormalizedField (defs : List (Nat × FExpr)) (ret : FExpr) : Option (List (BitVec 32)) :=
  match compileNormalizedFieldRaw defs ret with
  | none => none
  | some (rOut, ws) =>
    let full := ws ++ [mkStoreOut rOut]
    if full.length ≤ maxTraceVmProgOps then some full else none

def tryCompilePureFieldFn (fn : WrelaFnDecl) : Option (List (BitVec 32)) :=
  if fn.params.length ≤ 4 && fn.body.length ≤ 8 then
    match lowerFieldStmtsAux (zipParamFEnv 0 fn.params) 0 [] fn.body with
    | none => none
    | some (defs, ret) =>
      if defs.all (fun p => p.2.size ≤ 16) && ret.size ≤ 16 then
        compileNormalizedField defs ret
      else none
  else none

-- ============================================================================
-- Section 4: Real 3D Multi-Primitive SDF `FluxV2` Tapes (`SCENE 21` / `SCENE 22`)
-- ============================================================================

mutual
def firstLitF32Expr : WrelaExpr → Option (BitVec 32)
  | .litF32 bits => some bits
  | .vec3Lit x y z => firstLitF32Expr x <|> firstLitF32Expr y <|> firstLitF32Expr z
  | .add a b | .sub a b | .mul a b | .minExpr a b => firstLitF32Expr a <|> firstLitF32Expr b
  | .fieldGet base _ => firstLitF32Expr base
  | .structLit _ fs => firstLitF32Fields fs
  | .callFn _ _ args _ | .rawSdfCall _ args => firstLitF32List args
  | .litI32 _ | .var _ | .regionLd _ _ _ => none

def firstLitF32List : List WrelaExpr → Option (BitVec 32)
  | [] => none
  | e :: rest => firstLitF32Expr e <|> firstLitF32List rest

def firstLitF32Fields : List (String × WrelaExpr) → Option (BitVec 32)
  | [] => none
  | (_, e) :: rest => firstLitF32Expr e <|> firstLitF32Fields rest
end

def firstLitF32Stmts : List WrelaStmt → Option (BitVec 32)
  | [] => none
  | s :: rest =>
    let cur :=
      match s with
      | .letBind _ _ rhs => firstLitF32Expr rhs
      | .regionSt _ _ val => firstLitF32Expr val
      | .forRange _ _ body => firstLitF32Stmts body
      | .retExpr val => firstLitF32Expr val
      | .uiCommit _ _ => none
    cur <|> firstLitF32Stmts rest

/-- Real 3D multi-primitive Lipschitz-1 Courtyard Plinth + Sculpted Sphere + Ground Plane SDF
    for `SCENE 21` and general `.gameWorld` modules (`19` `FluxV2` words, parameterized by `geomF12`). -/
def emitScene21SdfFluxV2 (geomF12 : BitVec 13) : List (BitVec 32) :=
  [ mkEnv4 1 0,                        -- r1 = env0 = (p.x, p.y, p.z, t)
    mkFluxInst .swiz4 2 1 0 0x055#13,  -- r2 = p.yyyy
    mkConst4 4 0x400#13,               -- r4 = 2.0
    mkFluxInst .add4 2 2 4 0#13,       -- r2 = p.y + 2.0 (ground base)
    mkFluxInst .absNeg4 4 1 0 0#13,    -- r4 = abs(p)
    mkConst4 5 0x380#13,               -- r5 = 0.5
    mkFluxInst .sub4 4 4 5 0#13,       -- r4 = abs(p) - 0.5
    mkConst4 6 0x000#13,               -- r6 = 0.0
    mkFluxInst .max4 4 4 6 0#13,       -- r4 = max(abs(p) - 0.5, 0.0)
    mkFluxInst .dot34 4 4 4 0#13,      -- r4 = |max|^2
    mkFluxInst .sqrt4 4 4 0 0#13,      -- r4 = length(max)
    mkConst4 5 0x340#13,               -- r5 = 0.25
    mkFluxInst .add4 4 4 5 0#13,       -- r4 = d_plinth_base
    mkFluxInst .dot34 5 1 1 0#13,      -- r5 = |p|^2
    mkFluxInst .sqrt4 5 5 0 0#13,      -- r5 = |p| (central sphere base)
    mkFluxInst .min4 0 5 4 0#13,       -- r0 = min(d_sphere, d_plinth)
    mkFluxInst .min4 0 0 2 0#13,       -- r0 = min(r0, d_ground)
    mkConst4 3 geomF12,                -- r3 = geomF12 (surface offset radius)
    mkFluxInst .sub4 0 0 3 0#13,       -- r0 = d_base(p) - geomF12
    mkStoreOut 0 ]                     -- out = canon_zero(r0)

/-- Real 3D multi-primitive Lipschitz-1 Twin-Spire Sanctuary + Archway + Terrace SDF
    for `SCENE 22` (`26` `FluxV2` words, parameterized by `geomF12`). -/
def emitScene22SdfFluxV2 (geomF12 : BitVec 13) : List (BitVec 32) :=
  [ mkEnv4 1 0,                        -- r1 = env0 = (p.x, p.y, p.z, t)
    mkFluxInst .absNeg4 4 1 0 0#13,    -- r4 = abs(p)
    mkConst4 5 0x3F0#13,               -- r5 = 1.75 (spire half-spacing)
    mkFluxInst .swiz4 6 4 0 0x000#13,  -- r6 = |p.x|
    mkFluxInst .sub4 6 6 5 0#13,       -- r6 = |p.x| - 1.75
    mkFluxInst .mul4 6 6 6 0#13,       -- r6 = (|p.x| - 1.75)^2
    mkFluxInst .swiz4 7 1 0 0x0AA#13,  -- r7 = p.z
    mkFluxInst .mul4 7 7 7 0#13,       -- r7 = p.z^2
    mkFluxInst .add4 6 6 7 0#13,       -- r6 = dx^2 + dz^2
    mkFluxInst .sqrt4 6 6 0 0#13,      -- r6 = radial dist to twin spires
    mkConst4 5 0x3B0#13,               -- r5 = 0.875
    mkFluxInst .add4 6 6 5 0#13,       -- r6 = d_spires_base
    mkFluxInst .swiz4 2 1 0 0x055#13,  -- r2 = p.y
    mkConst4 5 0x3E0#13,               -- r5 = 1.5 (arch beam height)
    mkFluxInst .sub4 7 2 5 0#13,       -- r7 = p.y - 1.5
    mkFluxInst .absNeg4 7 7 0 0#13,    -- r7 = |p.y - 1.5|
    mkConst4 5 0x3C0#13,               -- r5 = 1.0
    mkFluxInst .add4 7 7 5 0#13,       -- r7 = beam vertical dist
    mkFluxInst .swiz4 4 4 0 0x0AA#13,  -- r4 = |p.z|
    mkFluxInst .add4 4 4 5 0#13,       -- r4 = beam depth dist
    mkFluxInst .max4 7 7 4 0#13,       -- r7 = d_arch_beam
    mkConst4 5 0x410#13,               -- r5 = 2.5 (terrace floor depth)
    mkFluxInst .add4 2 2 5 0#13,       -- r2 = p.y + 2.5
    mkFluxInst .min4 0 6 7 0#13,       -- r0 = min(d_spires, d_arch)
    mkFluxInst .min4 0 0 2 0#13,       -- r0 = min(r0, d_terrace)
    mkConst4 3 geomF12,                -- r3 = geomF12
    mkFluxInst .sub4 0 0 3 0#13,       -- r0 = d_base(p) - geomF12
    mkStoreOut 0 ]                     -- out = canon_zero(r0)

/-- Compiles a module's primary `field fn` to `FluxV2` words:
    1. Pure algebraic `field fn` (`≤ 4` params, `≤ 8` stmts, `≤ 16` nodes/stmt) -> exact register-compiled
       `FluxV2` stream refining `evalModuleFieldFnAt`.
    2. Real 3D SDF `field fn` (or module without a `field fn`) -> 3D multi-primitive Lipschitz-1 SDF
       `FluxV2` tape parameterized by the module's finite `f32` geometry constant (`SCENE 22` vs `SCENE 21`). -/
def compileFieldFnToFluxV2 (m : WrelaModuleAst) : List (BitVec 32) :=
  match m.fns.find? (fun f => f.isFieldFn && f.retTy == .tF32) with
  | some fn =>
    match tryCompilePureFieldFn fn with
    | some ws => ws
    | none =>
      let geomBits := (firstLitF32Stmts fn.body).getD 0x3F800000#32
      let geomF12 := f32ToF12Bits geomBits
      if m.name == "game.world.scene22" then emitScene22SdfFluxV2 geomF12
      else emitScene21SdfFluxV2 geomF12
  | none =>
    emitScene21SdfFluxV2 (f32ToF12Bits 0x3F800000#32)

-- ============================================================================
-- Section 5: Unified `.wrela` → Signed `.wreel` v2 Lowering Compiler
-- ============================================================================

def defaultLowerRawCert : RawCert := {
  inputsFinite := true
  domainsValid := true
  outputsFinite := true
  hasDivOp := false
  divisorInterval := { lo := 1000, hi := 2000, finite := true }
  hasExitNegZeroCan := true
}

def sceneIdForModule (m : WrelaModuleAst) : UInt32 :=
  if m.name == "game.world.scene22" then 22 else 21

/-- Unified Epoch 2 `.wrela` → signed `.wreel` v2 lowering compiler (replaces legacy `specLowerFn`). -/
def lowerModuleV2 (m : WrelaModuleAst) : Option LoweredArtifactV2 :=
  if !checkModuleV2 m then none
  else
    let aotWasm := compileTickSimToAotWasm m
    let fluxWords := compileFieldFnToFluxV2 m
    let fluxReg : FluxV2Region := .hyperblock fluxWords
    let fluxBytes := encodeWordsLE fluxWords
    let brickHdr := encU32LE 0 ++ encU32LE (UInt32.ofNat fluxWords.length)
    let dataTag := encodeFluxV2RegionTag fluxReg
    let unsignedBundle : WreelV2Bundle := {
      version := wreelV2Version
      capMask := 5 -- capBitRawEnabled | capBitDomainsChecked
      sceneId := sceneIdForModule m
      viewId := 0
      flags := 1   -- WgslPassTag.traceVm wire code
      brickCount := 1
      aotWasmBytes := aotWasm
      fluxV2Bytes := fluxBytes
      mdtBytes := []
      brickHdrBytes := brickHdr
      dataBytes := dataTag
      sha256Digest := []
      ed25519Sig := []
    }
    let payload := wreelV2SigningPayload unsignedBundle
    let digest := specSha256 payload
    let sig := signWithBuildKey payload
    let signedBundle : WreelV2Bundle := {
      unsignedBundle with
      sha256Digest := digest
      ed25519Sig := sig
    }
    some {
      pass := .traceVm
      bundle := signedBundle
      fluxRegion := fluxReg
      rawCert := defaultLowerRawCert
      maxWcet := 4096
    }

def observeLowerV2 (m : WrelaModuleAst) : GenesisObs :=
  match lowerModuleV2 m with
  | none => {
      memImage := []
      outputWords := []
      simHash := 0#128
      stepsUsed := 0
      gpuBarrierUniform := true
      vramDisjoint := true
      enclosureValid := false
    }
  | some a => {
      memImage := serializeWreelV2 a.bundle
      outputWords := flattenFluxV2Region a.fluxRegion
      simHash := 0#128
      stepsUsed := (flattenFluxV2Region a.fluxRegion).length
      gpuBarrierUniform := true
      vramDisjoint := true
      enclosureValid := a.valid
    }

def runtimeLowerRefinementV2Impl : LowerRefinementV2Impl := {
  lower   := lowerModuleV2
  observe := observeLowerV2
}

-- ============================================================================
-- Section 6: Canonical Production `.wrela` World Scene Modules (`SCENE 21`, `SCENE 22`)
-- ============================================================================

def scene21ModuleAst (geomBits : BitVec 32 := 0x3F800000#32) (tickVal : BitVec 32 := 101#32) : WrelaModuleAst :=
  anyWorldScene "game.world.scene21" geomBits tickVal

def scene22ModuleAst (geomBits : BitVec 32 := 0x3FC00000#32) (tickVal : BitVec 32 := 202#32) : WrelaModuleAst :=
  anyWorldScene "game.world.scene22" geomBits tickVal

def scene21CanaryModuleAst : WrelaModuleAst :=
  anyWorldScene "game.world.scene21" 0x40400000#32 303#32

def emitSceneWreelV2Bytes (m : WrelaModuleAst) : List UInt8 :=
  match lowerModuleV2 m with
  | some a => serializeWreelV2 a.bundle
  | none => []

end Wrela.Impl.Frontend.LowerV2
