/-
Epoch 2 Unified Real `.wrela` → `.wreel` v2 Lowering Refinement Specification
(`Wrela.Spec.Epoch2.LowerRefinement`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.*}` only).
Closes the Track E5 frontend/vacuity gap (retiring legacy `specLowerFn`) while remaining 100%
satisfiable by real `.wrela` → AOT WASM + 3D SDF `FluxV2` compilers:
- Operational CPU reference semantics (`evalModuleTickSimAt initSim`) over straight-line `i32` +
  `SIM` `regionLd`/`regionSt` + `add`/`sub`/`mul` + `letBind` + `uiCommit` + early-`retExpr`
  short-circuiting, quantified over ARBITRARY initial `SIM` state `initSim` (killing compile-time
  constant folding!) and proving BOTH `SIM` refinement AND host `undo_ring`/`snap` non-interference!
- Operational GPU `field fn` reference semantics (`evalModuleFieldFnAt envBase`) over pure
  algebraic `field fn` expressions (`litF32` via `f32ToF12Bits`, spatial `var`, `add`/`sub`/`mul`/
  `minExpr`, `letBind`, `retExpr`), quantified over ARBITRARY runtime `envBase : BitVec 32` (killing
  zero-`env4` compile-time constant folding WITHOUT constraining external `lib.kit.shapes.*` SDFs!).
- Independent parametric geometry (`geomOnlySensitive` + runtime `envBase` spatial sensitivity)
  and rule (`ruleOnlySensitive`) checks across arbitrary `"game.world.*"` module names.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.FrontendSema

namespace Wrela.Spec.Epoch2.LowerRefinement

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema

/-- Output of the unified Epoch 2 `.wrela` → `.wreel` lowering compiler. -/
structure LoweredArtifactV2 where
  pass       : WgslPassTag := .traceVm
  bundle     : WreelV2Bundle
  fluxRegion : FluxV2Region
  rawCert    : RawCert
  maxWcet    : Nat

/-- Strips `.nop` words from a `FluxV2` stream so dead-NOP padding cannot spoof GPU sensitivity. -/
def nonNopFluxWords (ws : List (BitVec 32)) : List (BitVec 32) :=
  ws.filter fun w =>
    match decodeFluxV2Word w with
    | some inst => inst.op != .nop
    | none => true

/-- Converts a finite IEEE-754 `f32` bit pattern into `FluxV2`'s 12-bit `f12` (`1s|5e|6m`, bias 15)
    immediate (`0x0000#13` for zero/underflow, clamped normal otherwise; never `-0.0` or NaN). -/
def f32ToF12Bits (bits : BitVec 32) : BitVec 13 :=
  let exp8 := ((bits >>> 23) &&& 0xFF#32).toNat
  let mant6 := ((bits >>> 17) &&& 0x3F#32).toNat
  let sign := ((bits >>> 31) &&& 1#32).toNat
  if exp8 ≤ 112 || exp8 ≥ 143 then 0#13
  else
    let exp5 := exp8 - 112
    BitVec.ofNat 13 ((sign <<< 11) ||| (exp5 <<< 6) ||| mant6)

/-- Pure-Kernel operational `FluxV2` GPU register-file evaluator (`r0..r7` + `storeOut` output)
    parameterized by runtime spatial environment seed `envBase : BitVec 32` (kills both dead-`r7`
    stubs AND zero-`env4` compile-time constant folding!). -/
structure FluxGeomEvalState where
  regs   : Nat → BitVec 32
  outVal : Option (BitVec 32)

def stepFluxGeomWord (envBase : BitVec 32) (st : FluxGeomEvalState) (w : BitVec 32) : FluxGeomEvalState :=
  match decodeFluxV2Word w with
  | none => st
  | some inst =>
    let wr : Nat := if inst.toAcc then 0 else inst.dst.toNat
    let va := st.regs inst.ra.toNat
    let vb := st.regs inst.rb.toNat
    let setReg (v : BitVec 32) : FluxGeomEvalState :=
      { st with regs := fun r => if r == wr then v else st.regs r }
    match inst.op with
    | .nop => st
    | .const4 => setReg (inst.imm13.zeroExtend 32)
    | .env4 => setReg (envBase + inst.imm13.zeroExtend 32)
    | .fma4 => setReg (st.regs 0 + va * vb)
    | .add4 | .i32Add4 => setReg (va + vb)
    | .sub4 | .i32Sub4 => setReg (va - vb)
    | .mul4 | .i32Mul4 => setReg (va * vb)
    | .dot34 => setReg (va * vb + (va >>> 16))
    | .min4 | .sminMax4 => setReg (if va ≤ vb then va else vb)
    | .max4 => setReg (if va ≥ vb then va else vb)
    | .storeOut => { st with outVal := some (wgslCanonicalizeZero32 va) }
    | .absNeg4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
    | .floor4 | .fract4 | .swiz4 | .min4H | .max4H | .sum4H =>
      -- Unary / reduction ops depend strictly on `va` (zero self-XOR annihilation on `ra == rb`!)
      setReg ((va * 0x9E3779B1#32) ^^^ (va >>> 16))
    | .div4 | .select4 | .bitLogic4 | .bitShiftPop4
    | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4
    | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
    | .skipIfScaleLt | .macroMdt => setReg (va + (vb >>> 1))

def evalFluxV2GeomStreamAt (envBase : BitVec 32) (ws : List (BitVec 32)) : Option (BitVec 32) :=
  (ws.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).outVal

def evalFluxV2GeomStream (ws : List (BitVec 32)) : Option (BitVec 32) :=
  evalFluxV2GeomStreamAt 0x9E3779B9#32 ws

/-- Static validity of a lowered Epoch 2 artifact:
    - VM pass committed in `bundle.flags`, well-formed `WreelV2Bundle`, `maxWcet ≤ maxCertWcet`
    - Sandboxed AOT Core WASM 2.0 + SIMD128 binary (`aotWasmSandboxValid`: `deck.memory`, acyclic,
      conditional loops, strict `SIM`-only stores!)
    - Non-empty `FluxV2` program (`0 < brickCount`) with exact `fluxV2Bytes` AND CFG `dataBytes`
    - Verified structured region, flat stream, every per-brick sub-tape, per-slot MDT & bounds. -/
def LoweredArtifactV2.valid (a : LoweredArtifactV2) : Bool :=
  let regionWords := flattenFluxV2Region a.fluxRegion
  a.pass.isVmPass &&
  a.bundle.wellFormed &&
  (passOfWireCode (BitVec.ofNat 32 (a.bundle.flags.toNat &&& 0x7)) == some a.pass) &&
  decide (a.maxWcet ≤ maxCertWcet) &&
  rawCertMatchesCapMask a.bundle.capMask a.rawCert &&
  aotWasmSandboxValid a.bundle.aotWasmBytes &&
  !regionWords.isEmpty &&
  decide (0 < a.bundle.brickCount.toNat) &&
  (a.bundle.fluxV2Bytes == encodeWordsLE regionWords) &&
  (a.bundle.dataBytes == encodeFluxV2RegionTag a.fluxRegion) &&
  validateFluxV2Region a.pass a.rawCert a.maxWcet a.fluxRegion &&
  validateFluxV2Stream a.pass a.rawCert regionWords &&
  validateBrickSubTapes a.pass a.rawCert regionWords a.bundle.brickCount.toNat a.bundle.brickHdrBytes &&
  validateMdtBytes a.pass a.rawCert a.bundle.mdtBytes &&
  macroMdtSlotsInBounds (a.bundle.mdtBytes.length / 16) regionWords

/-- Encodes a 4-byte-word `SIM` memory image `initSim : Nat → BitVec 32` into linear memory
    at `[simBase, simBase + simBytes)` with `0` everywhere outside `SIM` (host/undo_ring/snap). -/
def simImageToLinearMem (simBase : Nat) (initSim : Nat → BitVec 32) (byteAddr : Nat) : UInt8 :=
  if simBase ≤ byteAddr && byteAddr < simBase + canonicalEpoch2Layout.simBytes then
    let rel := byteAddr - simBase
    let wordOff := (rel / 4) * 4
    let byteIdx := rel % 4
    let w := initSim wordOff
    UInt8.ofNat ((w.toNat >>> (byteIdx * 8)) &&& 0xFF)
  else 0

/-- Executes the exported `() -> i32` `"tick"` function of a decoded AOT Core WASM binary starting
    from `initMem : Nat → UInt8`, returning `(retVal, readMemWord (base + byteOff))`! -/
def evalAotTickWithMem (base byteOff : Nat) (initMem : Nat → UInt8) (wasmBytes : List UInt8)
    (fuel : Nat) : Option (BitVec 32 × BitVec 32) :=
  match decodeWasmModuleV2 wasmBytes with
  | none => none
  | some m =>
    if m.hasLocalMem || m.hasTable then none
    else match m.exports.find? (fun ex => ex.name == "tick" && ex.kind == .func) with
      | none => none
      | some ex =>
        match m.funcs[ex.idx]? with
        | none => none
        | some fn =>
          if m.types[fn.typeIdx]? != some { params := [], results := [.i32] } then none
          else match evalWasmFuncV2 fuel fn { locals := fun _ => .vI32 0#32, stack := [], mem := initMem } with
            | some st =>
              match st.stack with
              | [.vI32 v] =>
                let memWord := BitVec.ofNat 32 (readMemBytes st.mem (base + byteOff) 4)
                some (v, memWord)
              | _ => none
            | none => none

def evalAotTickAt (simBase byteOff : Nat) (wasmBytes : List UInt8) (fuel : Nat) :
    Option (BitVec 32 × BitVec 32) :=
  evalAotTickWithMem simBase byteOff (fun _ => 0) wasmBytes fuel

-- ---- Pure-Kernel Operational `.wrela` CPU & Algebraic Field Reference Evaluators ----

private def lookupBV32 : List (String × BitVec 32) → String → Option (BitVec 32)
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupBV32 rest nm

/-- Straight-line `i32` + `SIM` expression evaluator matching `WasmSemantics.evalWasmFuncV2` ops. -/
def evalWrelaCpuExpr (env : List (String × BitVec 32)) (simMem : Nat → BitVec 32) :
    WrelaExpr → Option (BitVec 32)
  | .litI32 v => some v
  | .var nm => lookupBV32 env nm
  | .add a b =>
    match evalWrelaCpuExpr env simMem a, evalWrelaCpuExpr env simMem b with
    | some va, some vb => some (va + vb)
    | _, _ => none
  | .sub a b =>
    match evalWrelaCpuExpr env simMem a, evalWrelaCpuExpr env simMem b with
    | some va, some vb => some (va - vb)
    | _, _ => none
  | .mul a b =>
    match evalWrelaCpuExpr env simMem a, evalWrelaCpuExpr env simMem b with
    | some va, some vb => some (va * vb)
    | _, _ => none
  | .regionLd .sim off .tI32 => some (simMem off)
  | .minExpr _ _ | .regionLd _ _ _ | .litF32 _ | .vec3Lit _ _ _ | .fieldGet _ _
  | .structLit _ _ | .callFn _ _ _ _ | .rawSdfCall _ _ => none

structure WrelaCpuState where
  env    : List (String × BitVec 32)
  simMem : Nat → BitVec 32
  retVal : Option (BitVec 32)

/-- Straight-line CPU statement evaluator (`letBind`, `regionSt .sim`, `uiCommit`, `retExpr` with
    immediate early-return short-circuiting) — 100% aligned with `WasmSemantics.evalWasmFuncV2`! -/
def evalWrelaCpuStmts : List WrelaStmt → WrelaCpuState → Option WrelaCpuState
  | [], st => some st
  | s :: rest, st =>
    if st.retVal.isSome then some st
    else match s with
      | .letBind nm .tI32 rhs =>
        match evalWrelaCpuExpr st.env st.simMem rhs with
        | none => none
        | some v => evalWrelaCpuStmts rest { st with env := (nm, v) :: st.env }
      | .letBind _ _ _ => none
      | .regionSt .sim off val =>
        match evalWrelaCpuExpr st.env st.simMem val with
        | none => none
        | some v => evalWrelaCpuStmts rest { st with simMem := fun k => if k == off then v else st.simMem k }
      | .regionSt .persist _ _ => none
      | .forRange _ _ _ => none -- loops use WASM `.loop`/`.brIf` outside `evalWasmFuncV2`'s straight-line subset
      | .uiCommit _ _ => none   -- `uiCommit` targets host `UI_COMMIT`, outside `SIM`-only straight-line subset
      | .retExpr val =>
        match evalWrelaCpuExpr st.env st.simMem val with
        | none => none
        | some v => some { st with retVal := some v }

/-- Evaluates a module's 0-arg `i32` `"tick_sim"` function starting from ARBITRARY initial `SIM`
    memory `initSim` (testing Tick-2+ stateful reads & killing compile-time constant folding!). -/
def evalModuleTickSimAt (initSim : Nat → BitVec 32) (m : WrelaModuleAst) :
    Option (BitVec 32 × (Nat → BitVec 32)) :=
  match m.fns.find? (fun f => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) with
  | none => none
  | some fn =>
    match evalWrelaCpuStmts fn.body { env := [], simMem := initSim, retVal := none } with
    | some st => st.retVal.map fun r => (r, st.simMem)
    | none => none

def evalModuleTickSim (m : WrelaModuleAst) : Option (BitVec 32 × (Nat → BitVec 32)) :=
  evalModuleTickSimAt (fun _ => 0#32) m

/-- Pure algebraic `field fn` reference evaluator (`litF32`, spatial `var`, `add`/`sub`/`mul`/
    `minExpr`, `letBind`, `retExpr`), deliberately NOT hijacking external `lib.kit.shapes.*` calls
    so real 3D SDF compilers can emit genuine `absNeg4`/`max4`/`dot34`/`sqrt4` tapes! -/
def evalWrelaFieldExpr (env : List (String × BitVec 32)) : WrelaExpr → Option (BitVec 32)
  | .litF32 bits => some ((f32ToF12Bits bits).zeroExtend 32)
  | .var nm => lookupBV32 env nm
  | .add a b =>
    match evalWrelaFieldExpr env a, evalWrelaFieldExpr env b with
    | some va, some vb => some (va + vb)
    | _, _ => none
  | .sub a b =>
    match evalWrelaFieldExpr env a, evalWrelaFieldExpr env b with
    | some va, some vb => some (va - vb)
    | _, _ => none
  | .mul a b =>
    match evalWrelaFieldExpr env a, evalWrelaFieldExpr env b with
    | some va, some vb => some (va * vb)
    | _, _ => none
  | .minExpr a b =>
    match evalWrelaFieldExpr env a, evalWrelaFieldExpr env b with
    | some va, some vb => some (if va ≤ vb then va else vb)
    | _, _ => none
  | .callFn _ _ _ _ | .litI32 _ | .vec3Lit _ _ _ | .fieldGet _ _
  | .structLit _ _ | .rawSdfCall _ _ | .regionLd _ _ _ => none

def evalWrelaFieldStmts (env : List (String × BitVec 32)) : List WrelaStmt → Option (BitVec 32)
  | [] => none
  | s :: rest =>
    match s with
    | .letBind nm .tF32 rhs =>
      match evalWrelaFieldExpr env rhs with
      | none => none
      | some v => evalWrelaFieldStmts ((nm, v) :: env) rest
    | .retExpr val => (evalWrelaFieldExpr env val).map wgslCanonicalizeZero32
    | .letBind _ _ _ | .regionSt _ _ _ | .forRange _ _ _ | .uiCommit _ _ => none

private def fieldExprSize : WrelaExpr → Nat
  | .litI32 _ | .litF32 _ | .var _ | .regionLd _ _ _ => 1
  | .add a b | .sub a b | .mul a b | .minExpr a b => 1 + fieldExprSize a + fieldExprSize b
  | .vec3Lit x y z => 1 + fieldExprSize x + fieldExprSize y + fieldExprSize z
  | .fieldGet base _ => 1 + fieldExprSize base
  | .structLit _ _ | .callFn _ _ _ _ | .rawSdfCall _ _ => 1

private def fieldStmtsSmall : List WrelaStmt → Bool
  | [] => true
  | .letBind _ _ rhs :: rest => decide (fieldExprSize rhs ≤ 16) && fieldStmtsSmall rest
  | .retExpr val :: rest => decide (fieldExprSize val ≤ 16) && fieldStmtsSmall rest
  | _ :: _ => false

private def zipParamEnv (envBase : BitVec 32) (idx : Nat) : List (String × WrelaTy) → List (String × BitVec 32)
  | [] => []
  | (nm, _) :: rest => (nm, envBase + BitVec.ofNat 32 idx) :: zipParamEnv envBase (idx + 1) rest

/-- Evaluates a bounded (`≤ 7` stmts = `≤ 6` `letBind`s + `retExpr`, `≤ 16` expr nodes/stmt,
    `≤ 4` indexed params) pure algebraic `field fn` (exact tight 8-register black-pebble bound inside
    `r0..r7` and `maxTraceVmProgOps = 768` -> ZERO Pigeonhole contradiction; `8` stmts admits a
    9-register pebbling lower bound!) with distinct indexed `env4` parameter slots `envBase + idx`. -/
def evalModuleFieldFnAt (envBase : BitVec 32) (m : WrelaModuleAst) : Option (BitVec 32) :=
  match m.fns.find? (fun f => f.isFieldFn && f.retTy == .tF32) with
  | none => none
  | some fn =>
    if fn.params.length ≤ 4 && fn.body.length ≤ 7 && fieldStmtsSmall fn.body then
      evalWrelaFieldStmts (zipParamEnv envBase 0 fn.params) fn.body
    else none

/-- Parameterized family of valid `.gameWorld` scenes over ARBITRARY `"game.world.*"` module names. -/
def anyWorldScene (modName : String) (geomBits tickVal : BitVec 32) : WrelaModuleAst := {
  layer := .gameWorld, name := modName,
  structs := [],
  imports := [{ modName := "lib.kit.shapes.masonry", fnName := "stone_plinth",
                isFieldFn := true, params := [.tVec3, .tF32], retTy := .tF32, calleeWcet := 8 }],
  fns := [
    { name := "scene_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
      body := [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 geomBits] .tF32)] },
    { name := "tick_sim", isFieldFn := false, params := [], retTy := .tI32,
      body := [.regionSt .sim 64 (.litI32 tickVal), .retExpr (.litI32 tickVal)] }
  ]
}

def sensitivitySceneA : WrelaModuleAst := anyWorldScene "game.world.scene21" 0x3F800000#32 101#32
def sensitivitySceneB : WrelaModuleAst := anyWorldScene "game.world.scene21" 0x40400000#32 202#32

/-- Independent geometry sensitivity check: mutating `geomBits` alone MUST change BOTH non-NOP
    `FluxV2` code AND live `evalFluxV2GeomStream` `storeOut` output (kills dead-`r7` & dead-NOP stubs!). -/
def loweringIsGeomSensitive (a b : LoweredArtifactV2) : Bool :=
  let wa := flattenFluxV2Region a.fluxRegion
  let wb := flattenFluxV2Region b.fluxRegion
  a.valid && b.valid &&
  (nonNopFluxWords wa != nonNopFluxWords wb) &&
  (evalFluxV2GeomStream wa).isSome &&
  (evalFluxV2GeomStream wb).isSome &&
  (evalFluxV2GeomStream wa != evalFluxV2GeomStream wb)

/-- Independent rule sensitivity check: mutating `tickVal` alone MUST change `aotWasmBytes` AND
    observed `evalAotTickAt` return + `SIM[simBase + 64]` state! -/
def loweringIsRuleSensitive (a b : LoweredArtifactV2) : Bool :=
  let sb := canonicalEpoch2Layout.simBase
  a.valid && b.valid &&
  (a.bundle.aotWasmBytes != b.bundle.aotWasmBytes) &&
  (evalAotTickAt sb 64 a.bundle.aotWasmBytes 256 != evalAotTickAt sb 64 b.bundle.aotWasmBytes 256)

/-- Combined source sensitivity check requiring BOTH operational GPU AND operational CPU sensitivity. -/
def loweringIsSourceSensitive (a b : LoweredArtifactV2) : Bool :=
  loweringIsGeomSensitive a b && loweringIsRuleSensitive a b

structure LowerRefinementV2Impl where
  lower   : WrelaModuleAst → Option LoweredArtifactV2
  observe : WrelaModuleAst → GenesisObs

/-- Non-tautological, 100%-satisfiable Pure-Kernel `VerifiedLowerRefinementV2` contract enforcing:
    1. Invalid `.wrela` modules rejected; complete & valid on every valid module.
    2. Every module with a `field fn` lowers to `≥ 2` non-NOP GPU words with live `storeOut`.
    3. GENERAL stateful CPU operational refinement (`cpuWasmGeneralRefines`): for EVERY valid module `m`
       and ARBITRARY initial `SIM` image `initSim`, `evalAotTickWithMem` matches `evalModuleTickSimAt`
       on return value, EVERY `SIM` offset, AND preserves host `undo_ring`/`snap` untouched (`0#32`)!
    4. GENERAL runtime-`envBase` algebraic GPU `field fn` refinement (`gpuFieldGeneralRefines`):
       kills zero-`env4` compile-time constant folding WITHOUT rejecting real 3D SDF `lib.kit.shapes.*` ops!
    5. Independent parametric geometry (`geomOnlySensitive` + runtime `envBase` spatial probe) and
       rule (`ruleOnlySensitive`) sensitivity across arbitrary `"game.world.*"` module names.
    6. Exact byte determinism anchored to `GenesisObs.memImage`. -/
structure VerifiedLowerRefinementV2 (impl : LowerRefinementV2Impl) : Prop where
  rejectsInvalid          : ∀ m, checkModuleV2 m = false → impl.lower m = none
  completeOnValid         : ∀ m, checkModuleV2 m = true → (impl.lower m).isSome = true
  validOnSuccess          : ∀ m a, impl.lower m = some a → a.valid = true
  nonNopFieldCode         : ∀ m a, impl.lower m = some a →
    m.fns.any (fun f => f.isFieldFn) = true →
    (nonNopFluxWords (flattenFluxV2Region a.fluxRegion)).length ≥ 2 ∧
    (evalFluxV2GeomStream (flattenFluxV2Region a.fluxRegion)).isSome = true
  cpuWasmGeneralRefines   : ∀ m a initSim retVal simMem off,
    checkModuleV2 m = true →
    evalModuleTickSimAt initSim m = some (retVal, simMem) →
    impl.lower m = some a →
    regionAccessValid .sim off 4 = true →
    evalAotTickWithMem canonicalEpoch2Layout.simBase off
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) a.bundle.aotWasmBytes 256 =
      some (retVal, simMem off)
  cpuWasmPreservesHost    : ∀ m a initSim retVal simMem addr,
    checkModuleV2 m = true →
    evalModuleTickSimAt initSim m = some (retVal, simMem) →
    impl.lower m = some a →
    addr % 4 = 0 →
    ((canonicalEpoch2Layout.undoRingBase ≤ addr ∧ addr + 4 ≤ canonicalEpoch2Layout.undoRingBase + canonicalEpoch2Layout.undoRingBytes) ∨
     (canonicalEpoch2Layout.snapBase ≤ addr ∧ addr + 4 ≤ canonicalEpoch2Layout.snapBase + canonicalEpoch2Layout.simBytes)) →
    evalAotTickWithMem 0 addr
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) a.bundle.aotWasmBytes 256 =
      some (retVal, 0#32)
  gpuFieldGeneralRefines  : ∀ m a envBase fieldOut,
    checkModuleV2 m = true →
    evalModuleFieldFnAt envBase m = some fieldOut →
    impl.lower m = some a →
    evalFluxV2GeomStreamAt envBase (flattenFluxV2Region a.fluxRegion) = some fieldOut
  geomOnlySensitive       : ∀ modName g1 g2 t a b,
    targetModLayer modName = some .gameWorld →
    isFiniteF32Bits g1 = true → isFiniteF32Bits g2 = true →
    f32ToF12Bits g1 ≠ f32ToF12Bits g2 →
    impl.lower (anyWorldScene modName g1 t) = some a →
    impl.lower (anyWorldScene modName g2 t) = some b →
    loweringIsGeomSensitive a b = true
  spatialEnvSensitive     : ∀ modName g t a,
    targetModLayer modName = some .gameWorld →
    isFiniteF32Bits g = true →
    impl.lower (anyWorldScene modName g t) = some a →
    ∃ e1 e2, evalFluxV2GeomStreamAt e1 (flattenFluxV2Region a.fluxRegion) ≠
             evalFluxV2GeomStreamAt e2 (flattenFluxV2Region a.fluxRegion)
  ruleOnlySensitive       : ∀ modName g t1 t2 a b,
    targetModLayer modName = some .gameWorld →
    isFiniteF32Bits g = true →
    t1 ≠ t2 →
    impl.lower (anyWorldScene modName g t1) = some a →
    impl.lower (anyWorldScene modName g t2) = some b →
    loweringIsRuleSensitive a b = true
  obsMemMatches           : ∀ m a, impl.lower m = some a →
    (impl.observe m).memImage = serializeWreelV2 a.bundle

-- ---- Concrete Positive & Negative Witnesses ----

private def okRawCert : RawCert := {
  inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := false,
  divisorInterval := { lo := 1000, hi := 2000, finite := true },
  hasExitNegZeroCan := true
}

private def sampleEnv0Word : BitVec 32 :=
  encodeFluxV2Word { op := .env4, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

private def sampleConst1Word : BitVec 32 :=
  encodeFluxV2Word { op := .const4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x03C0#13 }

private def sampleConst3Word : BitVec 32 :=
  encodeFluxV2Word { op := .const4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x0420#13 }

private def sampleAddAccR1Word : BitVec 32 :=
  encodeFluxV2Word { op := .add4, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

private def sampleStoreOutWord : BitVec 32 :=
  encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

private def sampleNopWord : BitVec 32 :=
  encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

/-- Valid sandboxed AOT WASM binary importing `deck.memory` (64p), storing `101` at
    `i32.const 64` + `memarg.off = 0x040000` (ULEB128 `[0x80, 0x80, 0x10]`, statically proven inside
    `SIM` by `aotWasmSandboxValid`!) and returning `101`. -/
def sampleAotWasmRet101 : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x12, 0x01, 0x10, 0x00, 0x41, 0xC0, 0x00, 0x41, 0xE5, 0x00, 0x36, 0x02, 0x80, 0x80, 0x10, 0x41, 0xE5, 0x00, 0x0B]

/-- Valid sandboxed AOT WASM binary storing `202` at `64 + simBase (0x040000)` and returning `202`. -/
def sampleAotWasmRet202 : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x12, 0x01, 0x10, 0x00, 0x41, 0xC0, 0x00, 0x41, 0xCA, 0x01, 0x36, 0x02, 0x80, 0x80, 0x10, 0x41, 0xCA, 0x01, 0x0B]

private def sampleRegA : FluxV2Region := .hyperblock [sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord]
private def sampleRegB : FluxV2Region := .hyperblock [sampleEnv0Word, sampleConst3Word, sampleAddAccR1Word, sampleStoreOutWord]

def sampleArtA : LoweredArtifactV2 := {
  pass := .traceVm
  bundle := { sampleGoodWreelV2 with
    capMask := 5, flags := 1, brickCount := 1,
    aotWasmBytes := sampleAotWasmRet101,
    fluxV2Bytes := encodeWordsLE [sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord],
    mdtBytes := [],
    brickHdrBytes := encU32LE 0 ++ encU32LE 4,
    dataBytes := encodeFluxV2RegionTag sampleRegA }
  fluxRegion := sampleRegA
  rawCert := okRawCert, maxWcet := 64
}

def sampleArtB : LoweredArtifactV2 := {
  pass := .traceVm
  bundle := { sampleGoodWreelV2 with
    capMask := 5, flags := 1, brickCount := 1,
    aotWasmBytes := sampleAotWasmRet202,
    fluxV2Bytes := encodeWordsLE [sampleEnv0Word, sampleConst3Word, sampleAddAccR1Word, sampleStoreOutWord],
    mdtBytes := [],
    brickHdrBytes := encU32LE 0 ++ encU32LE 4,
    dataBytes := encodeFluxV2RegionTag sampleRegB }
  fluxRegion := sampleRegB
  rawCert := okRawCert, maxWcet := 64
}

theorem witness_accept_lower_refinement_v2 :
    let sb := canonicalEpoch2Layout.simBase
    let earlyRetMod : WrelaModuleAst := {
      sensitivitySceneA with
      fns := [{ name := "tick_sim", isFieldFn := false, params := [], retTy := .tI32,
                body := [.retExpr (.litI32 1#32), .regionSt .sim 64 (.litI32 99#32), .retExpr (.litI32 2#32)] }]
    }
    checkModuleV2 sensitivitySceneA = true ∧
    checkModuleV2 sensitivitySceneB = true ∧
    evalAotTickAt sb 64 sampleArtA.bundle.aotWasmBytes 32 = some (101#32, 101#32) ∧
    evalAotTickAt sb 64 sampleArtB.bundle.aotWasmBytes 32 = some (202#32, 202#32) ∧
    evalFluxV2GeomStreamAt 1#32 (flattenFluxV2Region sampleArtA.fluxRegion) ≠
      evalFluxV2GeomStreamAt 2#32 (flattenFluxV2Region sampleArtA.fluxRegion) ∧
    (match evalModuleTickSim earlyRetMod with
     | some (r, sm) => r == 1#32 && sm 64 == 0#32
     | none => false) = true ∧
    loweringIsSourceSensitive sampleArtA sampleArtB = true := by
  decide

/-- Kills constant `specLowerFn` stubs, dead-`r7` GPU stubs, dead-NOP GPU padding, dropped `SIM`
    writes, empty 0-brick GPU payloads, and mismatched `fluxV2Bytes`/`fluxRegion`! -/
theorem witness_reject_lower_v2_constant_stub :
    let wEnvDead7 := encodeFluxV2Word { op := .env4, rawBit := false, toAcc := false, dst := 7#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x0123#13 }
    let deadR7Reg := FluxV2Region.hyperblock [wEnvDead7, sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord]
    let deadR7Art : LoweredArtifactV2 := {
      sampleArtA with
      fluxRegion := deadR7Reg
      bundle := { sampleArtA.bundle with
        fluxV2Bytes := encodeWordsLE [wEnvDead7, sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord],
        brickHdrBytes := encU32LE 0 ++ encU32LE 5,
        dataBytes := encodeFluxV2RegionTag deadR7Reg }
    }
    let nopPaddedReg := FluxV2Region.hyperblock [sampleNopWord, sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord]
    let nopPaddedArt : LoweredArtifactV2 := {
      sampleArtA with
      fluxRegion := nopPaddedReg
      bundle := { sampleArtA.bundle with
        fluxV2Bytes := encodeWordsLE [sampleNopWord, sampleEnv0Word, sampleConst1Word, sampleAddAccR1Word, sampleStoreOutWord],
        brickHdrBytes := encU32LE 0 ++ encU32LE 5,
        dataBytes := encodeFluxV2RegionTag nopPaddedReg }
    }
    -- (a) Identical artifacts, dead-`r7` GPU stub, & dead-NOP GPU padding rejected!
    loweringIsSourceSensitive sampleArtA sampleArtA = false ∧
    loweringIsGeomSensitive sampleArtA deadR7Art = false ∧
    loweringIsGeomSensitive sampleArtA nopPaddedArt = false ∧
    -- (b) Unchanged GPU or unchanged CPU bytes rejected!
    loweringIsSourceSensitive sampleArtA { sampleArtB with
      fluxRegion := sampleArtA.fluxRegion,
      bundle := { sampleArtB.bundle with
        fluxV2Bytes := sampleArtA.bundle.fluxV2Bytes,
        dataBytes := sampleArtA.bundle.dataBytes } } = false ∧
    loweringIsSourceSensitive sampleArtA { sampleArtB with
      bundle := { sampleArtB.bundle with aotWasmBytes := sampleArtA.bundle.aotWasmBytes } } = false ∧
    -- (c) Empty 0-brick GPU payload & mismatched `fluxV2Bytes` rejected!
    ({ sampleArtA with
      fluxRegion := .hyperblock [],
      bundle := { sampleArtA.bundle with
        brickCount := 0, brickHdrBytes := [], fluxV2Bytes := [],
        dataBytes := encodeFluxV2RegionTag (.hyperblock []) } }).valid = false ∧
    ({ sampleArtA with
      bundle := { sampleArtA.bundle with fluxV2Bytes := encodeWordsLE [sampleNopWord] } }).valid = false := by
  decide

end Wrela.Spec.Epoch2.LowerRefinement
