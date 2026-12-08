/-
Epoch 2 ISA-Derived Optimal Fixed WGSL Tape-VM Passes & Core WebGPU 1.0 Limits Specification
(`Wrela.Spec.Epoch2.WgslVm`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.FluxV2Isa}` only).
Replaces Epoch 1's arbitrary 8-shader split with the ISA-derived fixed pass architecture
(`visbuf`, `trace_vm`, `continuum_vm`, `lighting_vm`, `present` — `O(1)` pipelines, `0` per-scene
WGSL compiles!):
- Enforces Core WebGPU 1.0 ironclad limits: `requiredFeatures == []`, `<= 4` storage buffers
  (`<= 128 MiB` each), `<= 3` filtered textures, `0` storage textures.
- Enforces per-pass workgroup SRAM ceilings (`visbuf`/`present` = `0 B`, `trace_vm` <= `4,096 B`,
  `continuum_vm`/`lighting_vm` <= `12,288 B`, all strictly `< 16,384 B`).
- Enforces hardware VGPR register-file bounds (`8 ≤ regFileVec4Count ≤ 9` on VM passes for
  3-bit `r0..r7` + `r8` scratch, `0` on raster passes, `kept == 0` — zero dynamic array spilling!).
- Enforces exact single-source-of-truth pruned `switch (op)` matching `FluxV2Op.allowedInPass`.
- Enforces `Genesis.NoVramAlias` (both read-write disjointness and write-write uniqueness!) and
  `Genesis.UniformBarrier`.
- Section 7.2 Mandatory Negative Witness #9 (`witness_reject_reg_or_sram_overflow`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FluxV2Isa

namespace Wrela.Spec.Epoch2.WgslVm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa

def maxStorageBuffersPerPass : Nat := 4
def maxStorageBufferBytes : Nat := 134217728 -- 128 MiB
def maxFilteredTexturesPerPass : Nat := 3
def maxStorageTexturesPerPass : Nat := 0
def webgpuHardSramLimitBytes : Nat := 16384
def maxTraceVmSramBytes : Nat := 4096
def maxComputeVmSramBytes : Nat := 12288
def minVmRegFileVec4 : Nat := 8 -- `r0..r7` addressable by 3-bit `ra`/`rb`/`dst`

/-- Per-pass workgroup SRAM ceiling derived from `WgslPassTag` (`0` wildcards). -/
def passMaxSramBytes : WgslPassTag → Nat
  | .visbuf      => 0
  | .traceVm     => maxTraceVmSramBytes
  | .continuumVm => maxComputeVmSramBytes
  | .lightingVm  => maxComputeVmSramBytes
  | .present     => 0

/-- Expected pruned opcode switch set derived directly from `FluxV2Isa.lean`. -/
def expectedPassSwitchOps (pass : WgslPassTag) : List FluxV2Op :=
  allFluxV2Ops.filter (fun op => op.allowedInPass pass)

private def listNoDup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDup xs

/-- Structural hardware & resource descriptor for an ISA-derived fixed WGSL pass. -/
structure WgslPassDesc where
  pass               : WgslPassTag
  requiredFeatures   : List String
  storageBuffers     : Nat
  maxBufBytes        : Nat
  filteredTextures   : Nat
  storageTextures    : Nat
  workgroupSramBytes : Nat
  regFileVec4Count   : Nat
  keptSpillRegs      : Nat
  readSlabs          : List Nat
  writeSlabs         : List Nat
  switchOps          : List FluxV2Op
  barriersUniform    : Bool
  deriving DecidableEq, BEq

def slabsDisjoint (reads writes : List Nat) : Bool :=
  listNoDup reads &&
  listNoDup writes &&
  reads.all fun r => writes.all fun w => r != w

/-- Exact Core WebGPU 1.0 + VGPR + SRAM + pruned-switch + VRAM-disjointness predicate. -/
def WgslPassDesc.valid (d : WgslPassDesc) : Bool :=
  let expected := expectedPassSwitchOps d.pass
  let switchExact :=
    listNoDup d.switchOps &&
    d.switchOps.length == expected.length &&
    d.switchOps.all (fun op => op.allowedInPass d.pass) &&
    expected.all (fun op => d.switchOps.contains op)
  let regOk :=
    if d.pass.isVmPass then
      decide (minVmRegFileVec4 ≤ d.regFileVec4Count && d.regFileVec4Count ≤ maxRegFileVec4)
    else
      d.regFileVec4Count == 0
  d.requiredFeatures.isEmpty &&
  decide (d.storageBuffers ≤ maxStorageBuffersPerPass) &&
  decide (d.maxBufBytes ≤ maxStorageBufferBytes) &&
  decide (d.filteredTextures ≤ maxFilteredTexturesPerPass) &&
  d.storageTextures == maxStorageTexturesPerPass &&
  !d.readSlabs.isEmpty &&
  !d.writeSlabs.isEmpty &&
  decide (d.readSlabs.length + d.writeSlabs.length ≤ d.storageBuffers + d.filteredTextures) &&
  (!d.pass.isVmPass || (decide (0 < d.maxBufBytes) && decide (d.writeSlabs.length ≤ d.storageBuffers))) &&
  decide (d.workgroupSramBytes ≤ passMaxSramBytes d.pass) &&
  decide (d.workgroupSramBytes ≤ webgpuHardSramLimitBytes) &&
  regOk &&
  d.keptSpillRegs == 0 &&
  slabsDisjoint d.readSlabs d.writeSlabs &&
  switchExact &&
  d.barriersUniform

/-- Complete fixed pipeline suite covering every `WgslPassTag` exactly once (`O(1)` pipelines). -/
def passSuiteValid (passes : List WgslPassDesc) : Bool :=
  passes.length == allWgslPassTags.length &&
  listNoDup (passes.map fun p => p.pass) &&
  allWgslPassTags.all (fun tag => passes.any fun d => d.pass == tag) &&
  passes.all WgslPassDesc.valid

/-- Canonical Epoch 2 `5`-pass descriptor suite derived from `FluxV2Isa.lean`. -/
def canonicalEpoch2PassSuite : List WgslPassDesc := [
  { pass := .visbuf, requiredFeatures := [], storageBuffers := 2, maxBufBytes := 67108864,
    filteredTextures := 0, storageTextures := 0, workgroupSramBytes := 0,
    regFileVec4Count := 0, keptSpillRegs := 0, readSlabs := [0], writeSlabs := [1],
    switchOps := [], barriersUniform := true },
  { pass := .traceVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
    filteredTextures := 1, storageTextures := 0, workgroupSramBytes := 4096,
    regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0, 1], writeSlabs := [2],
    switchOps := expectedPassSwitchOps .traceVm, barriersUniform := true },
  { pass := .continuumVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
    filteredTextures := 0, storageTextures := 0, workgroupSramBytes := 12288,
    regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0], writeSlabs := [3],
    switchOps := expectedPassSwitchOps .continuumVm, barriersUniform := true },
  { pass := .lightingVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
    filteredTextures := 2, storageTextures := 0, workgroupSramBytes := 12288,
    regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0, 2, 3], writeSlabs := [4],
    switchOps := expectedPassSwitchOps .lightingVm, barriersUniform := true },
  { pass := .present, requiredFeatures := [], storageBuffers := 1, maxBufBytes := 67108864,
    filteredTextures := 1, storageTextures := 0, workgroupSramBytes := 0,
    regFileVec4Count := 0, keptSpillRegs := 0, readSlabs := [4], writeSlabs := [5],
    switchOps := [], barriersUniform := true }
]

structure WgslVmV2Impl where
  passes       : List WgslPassDesc
  validatePass : WgslPassDesc → Bool
  laneBarriers : WgslPassDesc → Nat → List Bool
  observe      : WgslPassDesc → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedWgslVmV2` contract anchored to `Genesis.NoVramAlias`,
    `Genesis.UniformBarrier`, and universally quantified non-constant `GenesisObs`. -/
structure VerifiedWgslVmV2 (impl : WgslVmV2Impl) : Prop where
  validateMatches : ∀ d, impl.validatePass d = d.valid
  suiteValid      : passSuiteValid impl.passes = true
  noVramAlias     : ∀ d, d ∈ impl.passes → NoVramAlias d.readSlabs d.writeSlabs
  uniformBarriers : ∀ d lanes,
    (impl.laneBarriers d lanes).length = lanes ∧
    (d.barriersUniform = true → UniformBarrier (impl.laneBarriers d lanes)) ∧
    (d.barriersUniform = false → lanes ≥ 2 → ¬ UniformBarrier (impl.laneBarriers d lanes))
  obsMatches      : ∀ d,
    (impl.observe d).vramDisjoint = slabsDisjoint d.readSlabs d.writeSlabs ∧
    (impl.observe d).gpuBarrierUniform = d.barriersUniform ∧
    (impl.observe d).enclosureValid = d.valid

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

private def sampleTracePass : WgslPassDesc := {
  pass := .traceVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
  filteredTextures := 1, storageTextures := 0, workgroupSramBytes := 4096,
  regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0, 1], writeSlabs := [2],
  switchOps := expectedPassSwitchOps .traceVm, barriersUniform := true
}

private def sampleContinuumPass : WgslPassDesc := {
  pass := .continuumVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
  filteredTextures := 0, storageTextures := 0, workgroupSramBytes := 12288,
  regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0], writeSlabs := [3],
  switchOps := expectedPassSwitchOps .continuumVm, barriersUniform := true
}

theorem witness_accept_wgsl_vm_v2 :
    passSuiteValid canonicalEpoch2PassSuite = true := by
  decide

/-- Section 7.2 Mutant #9: emitting an ISA-derived WGSL pass exceeding `regFileVec4Count == 9`,
    undersizing `regFileVec4Count < 8` on VM passes, `keptSpillRegs > 0`, exceeding SRAM caps
    (`4,096 B` `trace_vm` / `12,288 B` compute / `16,384 B` hard cap), Core WebGPU 1.0 resource
    limits, VRAM read-write or write-write aliasing, non-uniform barriers, or unpruned switch arms
    MUST fail! -/
theorem witness_reject_reg_or_sram_overflow :
    ({ sampleTracePass with regFileVec4Count := 10 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with regFileVec4Count := 4 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with keptSpillRegs := 1 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with workgroupSramBytes := 4097 } : WgslPassDesc).valid = false ∧
    ({ sampleContinuumPass with workgroupSramBytes := 12289 } : WgslPassDesc).valid = false ∧
    ({ sampleContinuumPass with workgroupSramBytes := 16385 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with storageBuffers := 5 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with storageBuffers := 0, writeSlabs := [2] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with writeSlabs := [2, 3, 4, 5, 6] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with readSlabs := [], writeSlabs := [] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with maxBufBytes := 0 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with storageTextures := 1 } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with requiredFeatures := ["shader-f16"] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with writeSlabs := [1] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with writeSlabs := [2, 2] } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with barriersUniform := false } : WgslPassDesc).valid = false ∧
    ({ sampleTracePass with switchOps := .swarWaveQ312 :: sampleTracePass.switchOps } : WgslPassDesc).valid = false := by
  decide

end Wrela.Spec.Epoch2.WgslVm
