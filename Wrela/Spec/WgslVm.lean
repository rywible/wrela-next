/-
Core WebGPU 1.0 `WgslIR` & Fixed `<= 8` Shader Shell Specification (`Wrela.Spec.WgslVm`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, FluxIsa}` only).
Defines:
1. Closed `WgslModuleId` enum (`8` fixed Core WebGPU 1.0 modules: `deck_micro12..admin`,
   `deck_trace`, `deck_visbuf`, `deck_present`) and closed `WgslIR` statement enum (`0` wildcards).
2. Core WebGPU 1.0 layout limits (`2` bind groups, `<= 4` storage buffers, `<= 3` filtered
   textures, `0` unfilterable `R32Float` textures, `0` storage textures, `<= 16,384 B` SRAM,
   `9 x vec4u` register file including `acc` + `sh_prog` `workgroupUniformLoad`).
3. Static uniform-barrier checker (`checkUniformBarriers`) anchored to `Genesis.UniformBarrier`
   and `Genesis.NoVramAlias`.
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

/-- Core WebGPU 1.0 binding & workgroup SRAM budget descriptor for a shader module. -/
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
/-- Static uniform-control-flow barrier verifier (`0` wildcards on `WgslIR`):
    forbids ANY `workgroupBarrier` inside `divergentIf` or `divergentLoop`! -/
def checkUniformBarriersStmt (inDivergent : Bool) : WgslIR → Bool
  | .noop => true
  | .assignVar _ _ => true
  | .workgroupLoad _ _ => !inDivergent
  | .workgroupBarrier => !inDivergent
  | .uniformIf _ tb eb =>
    checkUniformBarriersList inDivergent tb && checkUniformBarriersList inDivergent eb
  | .divergentIf _ tb eb =>
    checkUniformBarriersList true tb && checkUniformBarriersList true eb
  | .uniformLoop _ b => checkUniformBarriersList inDivergent b
  | .divergentLoop _ b => checkUniformBarriersList true b
  | .storageWrite _ _ _ => true
  | .returnStmt _ => true

def checkUniformBarriersList (inDivergent : Bool) : List WgslIR → Bool
  | [] => true
  | s :: rest => checkUniformBarriersStmt inDivergent s && checkUniformBarriersList inDivergent rest
end

def checkUniformBarriers (stmts : List WgslIR) : Bool :=
  checkUniformBarriersList false stmts

/-- Checks Core WebGPU 1.0 strict layout limits, SRAM `<= 16,384 B`, `9 x vec4u` for tile/wide,
    disjoint VRAM slabs, and zero divergent `workgroupBarrier()`. -/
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
    | .deckTile | .deckWide => m.regFileVec4Count == 9 && m.usesShProgUniformLoad
    | .deckMicro12 | .deckFast32 | .deckAdmin | .deckTrace | .deckVisbuf | .deckPresent => true
  let disjointOk := m.readSlabs.all (fun r => !m.writeSlabs.contains r)
  layoutOk && tierRegsOk && disjointOk && checkUniformBarriers m.body

mutual
/-- Simulates workgroup barrier participation for `nLanes` threads on a statement list,
    linking `checkUniformBarriers` directly to `Genesis.UniformBarrier`. -/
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
  | s :: rest => simBarrierLanes nLanes inDiv s ++ simBarrierLanesList nLanes inDiv rest
end

/-- Executable WGSL shell emitter implementation interface anchored to `GenesisObs`. -/
structure WgslShellImpl where
  modules : List WgslModuleSpec
  emitSource : WgslModuleSpec → String
  observe : WgslModuleSpec → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedWgslVm` contract anchored to `Genesis.UniformBarrier`
    and `Genesis.NoVramAlias`. -/
structure VerifiedWgslVm (impl : WgslShellImpl) : Prop where
  moduleCountBound : impl.modules.length ≤ maxFixedWgslModules
  allModulesValid : ∀ m, m ∈ impl.modules → m.valid = true
  allBarriersUniform : ∀ m, m ∈ impl.modules → ∀ s, s ∈ m.body →
    ∀ lanes, lanes ∈ simBarrierLanes 64 false s → UniformBarrier lanes
  allSlabsDisjoint : ∀ m, m ∈ impl.modules → NoVramAlias m.readSlabs m.writeSlabs
  generatedHeader : ∀ m, m ∈ impl.modules →
    ∃ rest, impl.emitSource m = "// @generated by wrela-lean" ++ rest
  obsMatchesBarrier : ∀ m, m ∈ impl.modules → (impl.observe m).gpuBarrierUniform = checkUniformBarriers m.body

-- Concrete positive & negative witnesses (Pure-Kernel)

private def goodTileMod : WgslModuleSpec := {
  id := .deckTile, bindGroupCount := 2, storageBufferCount := 4,
  filteredTextureCount := 3, unfilterableR32FloatCount := 0, storageTextureCount := 0,
  workgroupSramBytes := 16384, regFileVec4Count := 9, usesShProgUniformLoad := true,
  readSlabs := [0, 1], writeSlabs := [2],
  body := [
    .workgroupLoad "prog" "sh_prog[pc]",
    .workgroupBarrier,
    .divergentIf "active" [.assignVar "acc" "acc + v"] []
  ]
}

theorem witness_accept_wgsl_vm :
    goodTileMod.valid = true ∧ allWgslModules.length = 8 := by
  decide

theorem witness_reject_wgsl_divergent_barrier :
    let bad := { goodTileMod with body := [.divergentIf "tid < 16u" [.workgroupBarrier] []] }
    bad.valid = false ∧ checkUniformBarriers bad.body = false := by
  decide

theorem witness_reject_wgsl_sram_overflow :
    WgslModuleSpec.valid { goodTileMod with workgroupSramBytes := 20480 } = false := by
  decide

theorem witness_reject_wgsl_storage_texture :
    WgslModuleSpec.valid { goodTileMod with storageTextureCount := 1 } = false ∧
    WgslModuleSpec.valid { goodTileMod with unfilterableR32FloatCount := 1 } = false := by
  decide

theorem witness_reject_wgsl_bad_tile_regs :
    WgslModuleSpec.valid { goodTileMod with regFileVec4Count := 8 } = false := by
  decide

end Wrela.Spec.WgslVm
