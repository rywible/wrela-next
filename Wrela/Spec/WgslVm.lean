/-
Core WebGPU 1.0 `WgslIR` & Fixed `<= 8` Shader Shell Specification (`Wrela.Spec.WgslVm`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, FluxIsa}` only).
Closes every Stage 1 Red-Team finding:
1. Requires full unique coverage of ALL `8` `WgslModuleId`s (`impl.modules.map id = allWgslModules`).
2. Checks every `.storageWrite slabId` in `m.body` targets `m.writeSlabs` (closing the VRAM alias bypass!).
3. Propagates sequential divergence across divergent early-`returnStmt` (closing the early-return barrier deadlock!).
4. Verifies `hasWorkgroupLoad m.body` on `deckTile`/`deckWide` and anchors `VerifiedWgslVm` to
   `Genesis.UniformBarrier`, `Genesis.NoVramAlias`, `GenesisObs.vramDisjoint`, and `FluxIsa.FtzRel`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.FluxIsa

namespace Wrela.Spec.WgslVm

open Wrela.Spec.Genesis
open Wrela.Spec.FluxIsa

def maxWorkgroupSramBytes : Nat := 16384
def maxStorageBuffersPerStage : Nat := 4
def maxFilteredTextures : Nat := 3
def maxFixedWgslModules : Nat := 8

/-- Closed enum of all `8` fixed Core WebGPU 1.0 `DECK` WGSL shader modules (`0` wildcards). -/
inductive WgslModuleId where
  | deckMicro12
  | deckFast32
  | deckTile
  | deckWide
  | deckAdmin
  | deckTrace
  | deckVisbuf
  | deckPresent
  deriving DecidableEq, BEq

def allWgslModules : List WgslModuleId := [
  .deckMicro12, .deckFast32, .deckTile, .deckWide,
  .deckAdmin, .deckTrace, .deckVisbuf, .deckPresent
]

def WgslModuleId.filename : WgslModuleId → String
  | .deckMicro12 => "web/deck_micro12.wgsl"
  | .deckFast32  => "web/deck_fast32.wgsl"
  | .deckTile    => "web/deck_tile.wgsl"
  | .deckWide    => "web/deck_wide.wgsl"
  | .deckAdmin   => "web/deck_admin.wgsl"
  | .deckTrace   => "web/deck_trace.wgsl"
  | .deckVisbuf  => "web/deck_visbuf.wgsl"
  | .deckPresent => "web/deck_present.wgsl"

/-- Closed `WgslIR` typed statement enum (`0` wildcards permitted). -/
inductive WgslIR where
  | noop
  | assignVar (dst : String) (expr : String)
  | workgroupLoad (dst : String) (src : String)
  | workgroupBarrier
  | uniformIf (cond : String) (thenBody elseBody : List WgslIR)
  | divergentIf (cond : String) (thenBody elseBody : List WgslIR)
  | uniformLoop (bound : Nat) (body : List WgslIR)
  | divergentLoop (bound : Nat) (body : List WgslIR)
  | storageWrite (slabId : Nat) (idxExpr valExpr : String)
  | returnStmt (expr : String)

structure WgslModuleSpec where
  id : WgslModuleId
  bindGroupCount : Nat
  storageBufferCount : Nat
  filteredTextureCount : Nat
  unfilterableR32FloatCount : Nat
  storageTextureCount : Nat
  workgroupSramBytes : Nat
  regFileVec4Count : Nat
  usesShProgUniformLoad : Bool
  readSlabs : List Nat
  writeSlabs : List Nat
  body : List WgslIR

mutual
/-- Returns true iff a statement may execute a `returnStmt` (used to propagate post-divergence). -/
def mayReturnStmt : WgslIR → Bool
  | .noop | .assignVar _ _ | .workgroupLoad _ _ | .workgroupBarrier | .storageWrite _ _ _ => false
  | .returnStmt _ => true
  | .uniformIf _ tb eb => mayReturnList tb || mayReturnList eb
  | .divergentIf _ tb eb => mayReturnList tb || mayReturnList eb
  | .uniformLoop _ b => mayReturnList b
  | .divergentLoop _ b => mayReturnList b

def mayReturnList : List WgslIR → Bool
  | [] => false
  | s :: rest => mayReturnStmt s || mayReturnList rest
end

mutual
/-- Static uniform-control-flow barrier verifier (`0` wildcards on `WgslIR`):
    forbids ANY `workgroupBarrier` or `workgroupLoad` inside `divergentIf`/`divergentLoop`
    AND propagates divergence after any divergent early `returnStmt`! -/
def checkUniformBarriersStmt (inDiv : Bool) : WgslIR → Bool
  | .noop | .assignVar _ _ | .storageWrite _ _ _ | .returnStmt _ => true
  | .workgroupLoad _ _ => !inDiv
  | .workgroupBarrier => !inDiv
  | .uniformIf _ tb eb =>
    checkUniformBarriersList inDiv tb && checkUniformBarriersList inDiv eb
  | .divergentIf _ tb eb =>
    checkUniformBarriersList true tb && checkUniformBarriersList true eb
  | .uniformLoop _ b => checkUniformBarriersList inDiv b
  | .divergentLoop _ b => checkUniformBarriersList true b

def checkUniformBarriersList (inDiv : Bool) : List WgslIR → Bool
  | [] => true
  | s :: rest =>
    let curOk := checkUniformBarriersStmt inDiv s
    let postDiv :=
      match s with
      | .divergentIf _ tb eb => inDiv || mayReturnList tb || mayReturnList eb
      | .divergentLoop _ b => inDiv || mayReturnList b
      | .noop | .assignVar _ _ | .workgroupLoad _ _ | .workgroupBarrier
      | .uniformIf _ _ _ | .uniformLoop _ _ | .storageWrite _ _ _ | .returnStmt _ => inDiv
    curOk && checkUniformBarriersList postDiv rest
end

def checkUniformBarriers (stmts : List WgslIR) : Bool :=
  checkUniformBarriersList false stmts

mutual
/-- Verifies EVERY `.storageWrite slabId` inside `body` targets a declared `writeSlabs` entry
    (preventing writes to read-only slabs that would violate `Genesis.NoVramAlias`). -/
def checkStorageWritesStmt (writeSlabs : List Nat) : WgslIR → Bool
  | .noop | .assignVar _ _ | .workgroupLoad _ _ | .workgroupBarrier | .returnStmt _ => true
  | .storageWrite slabId _ _ => writeSlabs.contains slabId
  | .uniformIf _ tb eb => checkStorageWritesList writeSlabs tb && checkStorageWritesList writeSlabs eb
  | .divergentIf _ tb eb => checkStorageWritesList writeSlabs tb && checkStorageWritesList writeSlabs eb
  | .uniformLoop _ b => checkStorageWritesList writeSlabs b
  | .divergentLoop _ b => checkStorageWritesList writeSlabs b

def checkStorageWritesList (writeSlabs : List Nat) : List WgslIR → Bool
  | [] => true
  | s :: rest => checkStorageWritesStmt writeSlabs s && checkStorageWritesList writeSlabs rest
end

mutual
/-- Verifies a shader body actually contains a `.workgroupLoad` (for `deckTile`/`deckWide` `sh_prog`). -/
def hasWorkgroupLoadStmt : WgslIR → Bool
  | .workgroupLoad _ _ => true
  | .noop | .assignVar _ _ | .workgroupBarrier | .storageWrite _ _ _ | .returnStmt _ => false
  | .uniformIf _ tb eb => hasWorkgroupLoadList tb || hasWorkgroupLoadList eb
  | .divergentIf _ tb eb => hasWorkgroupLoadList tb || hasWorkgroupLoadList eb
  | .uniformLoop _ b => hasWorkgroupLoadList b
  | .divergentLoop _ b => hasWorkgroupLoadList b

def hasWorkgroupLoadList : List WgslIR → Bool
  | [] => false
  | s :: rest => hasWorkgroupLoadStmt s || hasWorkgroupLoadList rest
end

/-- Checks Core WebGPU 1.0 strict limits, SRAM `<= 16,384 B`, `9 x vec4u` + `sh_prog` `workgroupLoad`
    on `deckTile`/`deckWide`, disjoint VRAM slabs verified against every `.storageWrite`, and
    uniform control-flow barriers including early-return divergence propagation. -/
def WgslModuleSpec.valid (m : WgslModuleSpec) : Bool :=
  let layoutOk :=
    m.bindGroupCount ≤ 2 &&
    m.storageBufferCount ≤ maxStorageBuffersPerStage &&
    m.filteredTextureCount ≤ maxFilteredTextures &&
    m.unfilterableR32FloatCount == 0 &&
    m.storageTextureCount == 0 &&
    m.workgroupSramBytes ≤ maxWorkgroupSramBytes
  let tierRegsOk :=
    match m.id with
    | .deckTile | .deckWide =>
      m.regFileVec4Count == 9 && m.usesShProgUniformLoad && hasWorkgroupLoadList m.body
    | .deckMicro12 | .deckFast32 | .deckAdmin | .deckTrace | .deckVisbuf | .deckPresent =>
      m.regFileVec4Count > 0 && m.regFileVec4Count ≤ 9
  let disjointOk := m.readSlabs.all (fun r => !m.writeSlabs.contains r)
  let writesOk := checkStorageWritesList m.writeSlabs m.body
  layoutOk && tierRegsOk && disjointOk && writesOk && checkUniformBarriers m.body

mutual
/-- Simulates workgroup barrier participation for `nLanes` threads including divergent early-return
    propagation, linking `checkUniformBarriers` directly to `Genesis.UniformBarrier`. -/
def simBarrierLanes (nLanes : Nat) (inDiv : Bool) : WgslIR → List (List Bool)
  | .noop | .assignVar _ _ | .storageWrite _ _ _ | .returnStmt _ => []
  | .workgroupLoad _ _ => [if inDiv then [true, false] else List.replicate nLanes true]
  | .workgroupBarrier => [if inDiv then [true, false] else List.replicate nLanes true]
  | .uniformIf _ tb eb =>
    simBarrierLanesList nLanes inDiv tb ++ simBarrierLanesList nLanes inDiv eb
  | .divergentIf _ tb eb =>
    simBarrierLanesList nLanes true tb ++ simBarrierLanesList nLanes true eb
  | .uniformLoop _ b => simBarrierLanesList nLanes inDiv b
  | .divergentLoop _ b => simBarrierLanesList nLanes true b

def simBarrierLanesList (nLanes : Nat) (inDiv : Bool) : List WgslIR → List (List Bool)
  | [] => []
  | s :: rest =>
    let postDiv :=
      match s with
      | .divergentIf _ tb eb => inDiv || mayReturnList tb || mayReturnList eb
      | .divergentLoop _ b => inDiv || mayReturnList b
      | .noop | .assignVar _ _ | .workgroupLoad _ _ | .workgroupBarrier
      | .uniformIf _ _ _ | .uniformLoop _ _ | .storageWrite _ _ _ | .returnStmt _ => inDiv
    simBarrierLanes nLanes inDiv s ++ simBarrierLanesList nLanes postDiv rest
end

/-- `FtzRel` sanitizer matching WGSL `flux_safe_f32` (flushes NaN/Inf and `-0.0` to `+0.0`). -/
def wgslFluxSafeF32 (bits : BitVec 32) : BitVec 32 :=
  if ((bits >>> 23) &&& 0xFF#32) == 0xFF#32 then 0#32
  else if bits == 0x80000000#32 then 0#32
  else bits

/-- Executable WGSL shell emitter implementation interface anchored to `GenesisObs`. -/
structure WgslShellImpl where
  modules : List WgslModuleSpec
  emitSource : WgslModuleSpec → String
  fluxSanitize : BitVec 32 → BitVec 32
  observe : WgslModuleSpec → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedWgslVm` contract anchored to all 8 modules,
    `Genesis.UniformBarrier`, `Genesis.NoVramAlias`, `GenesisObs`, and `FluxIsa.FtzRel`. -/
structure VerifiedWgslVm (impl : WgslShellImpl) : Prop where
  exactEightModules : impl.modules.map WgslModuleSpec.id = allWgslModules
  allModulesValid : ∀ m, m ∈ impl.modules → m.valid = true
  allBarriersUniform : ∀ m, m ∈ impl.modules →
    ∀ lanes, lanes ∈ simBarrierLanesList 64 false m.body → UniformBarrier lanes
  allSlabsDisjoint : ∀ m, m ∈ impl.modules →
    NoVramAlias m.readSlabs m.writeSlabs ∧ checkStorageWritesList m.writeSlabs m.body = true
  fluxFtzRefines : ∀ x, isF32Finite x = true → FtzRel (impl.fluxSanitize x) x
  generatedHeader : ∀ m, m ∈ impl.modules →
    ∃ rest, impl.emitSource m = "// @generated by wrela-lean" ++ rest
  obsConsistent : ∀ m, m ∈ impl.modules →
    (impl.observe m).gpuBarrierUniform = checkUniformBarriers m.body ∧
    (impl.observe m).vramDisjoint = (m.readSlabs.all (fun r => !m.writeSlabs.contains r))

-- Concrete positive & comprehensive negative witnesses (Pure-Kernel)

private def goodTileMod : WgslModuleSpec := {
  id := .deckTile, bindGroupCount := 2, storageBufferCount := 4,
  filteredTextureCount := 3, unfilterableR32FloatCount := 0, storageTextureCount := 0,
  workgroupSramBytes := 16384, regFileVec4Count := 9, usesShProgUniformLoad := true,
  readSlabs := [0, 1], writeSlabs := [2],
  body := [
    .workgroupLoad "prog" "sh_prog[pc]",
    .workgroupBarrier,
    .divergentIf "active" [.assignVar "acc" "acc + v", .storageWrite 2 "pix" "v"] []
  ]
}

theorem witness_accept_wgsl_vm :
    goodTileMod.valid = true ∧ allWgslModules.length = 8 := by
  decide

theorem witness_reject_wgsl_divergent_barrier :
    WgslModuleSpec.valid { goodTileMod with body := [.divergentIf "tid < 16u" [.workgroupBarrier] []] } = false ∧
    WgslModuleSpec.valid { goodTileMod with body := [.divergentLoop 4 [.workgroupBarrier]] } = false ∧
    WgslModuleSpec.valid { goodTileMod with body := [.divergentIf "tid < 16u" [.workgroupLoad "x" "sh"] []] } = false := by
  decide

theorem witness_reject_wgsl_divergent_early_return :
    -- Divergent early return BEFORE a barrier deadlocks in Core WebGPU 1.0 and MUST be rejected!
    let bad := { goodTileMod with body := [.divergentIf "tid < 16u" [.returnStmt ""] [], .workgroupBarrier] }
    bad.valid = false ∧ checkUniformBarriers bad.body = false := by
  decide

theorem witness_reject_wgsl_vram_write_alias :
    -- Writing to read-only slab `0` inside `body` MUST fail `valid` even when metadata lists `writeSlabs = [2]`
    WgslModuleSpec.valid { goodTileMod with body := [.workgroupLoad "p" "sh", .storageWrite 0 "i" "v"] } = false ∧
    WgslModuleSpec.valid { goodTileMod with readSlabs := [0, 2], writeSlabs := [2] } = false := by
  decide

theorem witness_reject_wgsl_sram_overflow :
    WgslModuleSpec.valid { goodTileMod with workgroupSramBytes := 20480 } = false := by
  decide

theorem witness_reject_wgsl_storage_texture :
    WgslModuleSpec.valid { goodTileMod with storageTextureCount := 1 } = false ∧
    WgslModuleSpec.valid { goodTileMod with unfilterableR32FloatCount := 1 } = false ∧
    WgslModuleSpec.valid { goodTileMod with bindGroupCount := 3 } = false ∧
    WgslModuleSpec.valid { goodTileMod with storageBufferCount := 5 } = false ∧
    WgslModuleSpec.valid { goodTileMod with filteredTextureCount := 4 } = false := by
  decide

theorem witness_reject_wgsl_bad_tile_regs :
    WgslModuleSpec.valid { goodTileMod with regFileVec4Count := 8 } = false ∧
    WgslModuleSpec.valid { goodTileMod with id := .deckWide, regFileVec4Count := 8 } = false ∧
    WgslModuleSpec.valid { goodTileMod with id := .deckWide, usesShProgUniformLoad := false } = false ∧
    WgslModuleSpec.valid { goodTileMod with id := .deckTile, body := [.workgroupBarrier] } = false := by
  decide

end Wrela.Spec.WgslVm
