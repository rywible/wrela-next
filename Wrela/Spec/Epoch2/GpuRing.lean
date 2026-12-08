/-
Epoch 2 GPU Command Ring & Dedicated `64 KiB` `indirect_buf` Specification
(`Wrela.Spec.Epoch2.GpuRing`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.FluxV2Isa, Epoch2.WgslVm}` only).
- Dedicated `64 KiB` (`65,536 B`) `indirect_buf` for `RingOp.dispatchIndirect` (`12 B` = 3 × `u32`
  workgroup counts, 4-byte aligned, strictly `SandboxContained 65536 off 12`).
- Strict `Genesis.SandboxContained` (`offset + byteSize ≤ maxStorageBufferBytes` in `Nat`, zero
  32-bit wraparound) and `Genesis.NoVramAlias` (`srcSlab != dstSlab`) on ALL copy/upload/dispatch ops.
- Exact `32 B` (`8 × u32`) canonical wire codec (`encodeRingCmd` / `decodeRingCmd`) with zero
  closed-enum wildcards (`SyntaxAudit` CST clean).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.WgslVm

namespace Wrela.Spec.Epoch2.GpuRing

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm

def maxIndirectBufBytes : Nat := 65536       -- Dedicated 64 KiB `indirect_buf`
def indirectDispatchArgBytes : Nat := 12     -- 3 × u32 (x, y, z)
def maxGpuRingCmdsPerFrame : Nat := 256
def maxWorkgroupsPerDim : Nat := 65535       -- WebGPU 1.0 `maxComputeWorkgroupsPerDimension`
def maxTex3dDim : Nat := 256
def maxTex2dArrayLayers : Nat := 256
def texCopyBytesPerTexel : Nat := 4

/-- Closed Epoch 2 GPU command ring opcode enum (`8` ops; `0` wildcards). -/
inductive RingOp where
  | dispatchPass
  | dispatchIndirect
  | copySlabToTex3d
  | copySlabToTex2dArray
  | uploadFluxV2Tape
  | uploadMdtTable
  | uploadBrickHeaders
  | presentFrame
  deriving DecidableEq, BEq

def RingOp.code : RingOp → BitVec 32
  | .dispatchPass         => 1#32
  | .dispatchIndirect     => 2#32
  | .copySlabToTex3d      => 3#32
  | .copySlabToTex2dArray => 4#32
  | .uploadFluxV2Tape     => 5#32
  | .uploadMdtTable       => 6#32
  | .uploadBrickHeaders   => 7#32
  | .presentFrame         => 8#32

def RingOp.ofCode (c : BitVec 32) : Option RingOp :=
  if c == 1#32 then some .dispatchPass
  else if c == 2#32 then some .dispatchIndirect
  else if c == 3#32 then some .copySlabToTex3d
  else if c == 4#32 then some .copySlabToTex2dArray
  else if c == 5#32 then some .uploadFluxV2Tape
  else if c == 6#32 then some .uploadMdtTable
  else if c == 7#32 then some .uploadBrickHeaders
  else if c == 8#32 then some .presentFrame
  else none

def passWireCode : WgslPassTag → BitVec 32
  | .visbuf      => 0#32
  | .traceVm     => 1#32
  | .continuumVm => 2#32
  | .lightingVm  => 3#32
  | .present     => 4#32

def passOfWireCode (c : BitVec 32) : Option WgslPassTag :=
  if c == 0#32 then some .visbuf
  else if c == 1#32 then some .traceVm
  else if c == 2#32 then some .continuumVm
  else if c == 3#32 then some .lightingVm
  else if c == 4#32 then some .present
  else none

/-- Fixed `32 B` (`8 × u32`) GPU ring command record. -/
structure RingCmd where
  op       : RingOp
  pass     : WgslPassTag
  srcSlab  : BitVec 32
  dstSlab  : BitVec 32
  offset   : BitVec 32
  sizeOrX  : BitVec 32
  dimY     : BitVec 32
  dimZ     : BitVec 32
  deriving DecidableEq, BEq

def encodeRingCmd (c : RingCmd) : List (BitVec 32) :=
  [c.op.code, passWireCode c.pass, c.srcSlab, c.dstSlab, c.offset, c.sizeOrX, c.dimY, c.dimZ]

/-- Zero-wildcard `Option` builder for `decodeRingCmd` (`SyntaxAudit` CST clean). -/
def decodeRingCmd8 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) : Option RingCmd :=
  match RingOp.ofCode w0 with
  | none => none
  | some op =>
    match passOfWireCode w1 with
    | none => none
    | some pass =>
      some { op := op, pass := pass, srcSlab := w2, dstSlab := w3,
             offset := w4, sizeOrX := w5, dimY := w6, dimZ := w7 }

def decodeRingCmd (ws : List (BitVec 32)) : Option RingCmd :=
  if ws.length == 8 then
    decodeRingCmd8 (ws.getD 0 0#32) (ws.getD 1 0#32) (ws.getD 2 0#32) (ws.getD 3 0#32)
                   (ws.getD 4 0#32) (ws.getD 5 0#32) (ws.getD 6 0#32) (ws.getD 7 0#32)
  else none

/-- Byte width accessed in the target storage slab by a copy or upload command. -/
def RingCmd.slabAccessBytes (c : RingCmd) : Nat :=
  match c.op with
  | .copySlabToTex3d | .copySlabToTex2dArray =>
    c.sizeOrX.toNat * c.dimY.toNat * c.dimZ.toNat * texCopyBytesPerTexel
  | .uploadFluxV2Tape | .uploadMdtTable | .uploadBrickHeaders =>
    c.sizeOrX.toNat
  | .dispatchIndirect => indirectDispatchArgBytes
  | .dispatchPass | .presentFrame => 0

/-- Command-level validity enforcing:
    - `64 KiB` `indirect_buf` containment for `.dispatchIndirect` (VM passes only)
    - `128 MiB` `maxStorageBufferBytes` containment (`offset + slabAccessBytes ≤ 128 MiB` in `Nat`!)
      for ALL copy/upload commands (zero `u32` wraparound, zero OOB texel/buffer copies!)
    - `srcSlab != dstSlab` (`Genesis.NoVramAlias`) on EVERY command
    - Non-`present` pass on `.dispatchPass` (`.present` uses `.presentFrame`). -/
def RingCmd.valid (c : RingCmd) : Bool :=
  match c.op with
  | .dispatchPass =>
    c.pass != .present &&
    c.srcSlab != c.dstSlab &&
    decide (0 < c.sizeOrX.toNat && c.sizeOrX.toNat ≤ maxWorkgroupsPerDim) &&
    decide (0 < c.dimY.toNat && c.dimY.toNat ≤ maxWorkgroupsPerDim) &&
    decide (0 < c.dimZ.toNat && c.dimZ.toNat ≤ maxWorkgroupsPerDim)
  | .dispatchIndirect =>
    c.pass.isVmPass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    decide (c.offset.toNat + indirectDispatchArgBytes ≤ maxIndirectBufBytes)
  | .copySlabToTex3d =>
    let bytes := c.slabAccessBytes
    c.pass.isVmPass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    (c.sizeOrX.toNat * texCopyBytesPerTexel) % 256 == 0 &&
    decide (0 < c.sizeOrX.toNat && c.sizeOrX.toNat ≤ maxTex3dDim) &&
    decide (0 < c.dimY.toNat && c.dimY.toNat ≤ maxTex3dDim) &&
    decide (0 < c.dimZ.toNat && c.dimZ.toNat ≤ maxTex3dDim) &&
    decide (0 < bytes && c.offset.toNat + bytes ≤ maxStorageBufferBytes)
  | .copySlabToTex2dArray =>
    let bytes := c.slabAccessBytes
    c.pass.isVmPass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    (c.sizeOrX.toNat * texCopyBytesPerTexel) % 256 == 0 &&
    decide (0 < c.sizeOrX.toNat && c.sizeOrX.toNat ≤ 2048) &&
    decide (0 < c.dimY.toNat && c.dimY.toNat ≤ 2048) &&
    decide (0 < c.dimZ.toNat && c.dimZ.toNat ≤ maxTex2dArrayLayers) &&
    decide (0 < bytes && c.offset.toNat + bytes ≤ maxStorageBufferBytes)
  | .uploadFluxV2Tape =>
    c.pass.isVmPass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    c.sizeOrX.toNat % 4 == 0 &&
    decide (0 < c.sizeOrX.toNat && c.sizeOrX.toNat ≤ c.pass.maxProgOps * 4) &&
    decide (c.offset.toNat + c.sizeOrX.toNat ≤ maxStorageBufferBytes)
  | .uploadMdtTable =>
    FluxV2Op.macroMdt.allowedInPass c.pass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    c.sizeOrX.toNat % 16 == 0 &&
    decide (0 < c.sizeOrX.toNat && c.sizeOrX.toNat ≤ maxRing2MdtSlots * 16) &&
    decide (c.offset.toNat + c.sizeOrX.toNat ≤ maxStorageBufferBytes)
  | .uploadBrickHeaders =>
    c.pass.isVmPass &&
    c.srcSlab != c.dstSlab &&
    c.offset.toNat % 4 == 0 &&
    c.sizeOrX.toNat % 8 == 0 &&
    decide (0 < c.sizeOrX.toNat && c.offset.toNat + c.sizeOrX.toNat ≤ maxStorageBufferBytes)
  | .presentFrame =>
    c.pass == .present && c.srcSlab != c.dstSlab

def ringStreamValid (cmds : List RingCmd) : Bool :=
  decide (0 < cmds.length && cmds.length ≤ maxGpuRingCmdsPerFrame) &&
  cmds.all RingCmd.valid

structure GpuRingV2Impl where
  encode      : RingCmd → List (BitVec 32)
  decode      : List (BitVec 32) → Option RingCmd
  validateCmd : RingCmd → Bool
  observe     : List RingCmd → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedGpuRingV2` contract anchored to `Genesis.SandboxContained`
    (for `indirect_buf` AND all copy/upload slab accesses!), `Genesis.NoVramAlias`, and `32 B` round-trip. -/
structure VerifiedGpuRingV2 (impl : GpuRingV2Impl) : Prop where
  encodeMatches     : ∀ c, impl.encode c = encodeRingCmd c
  decodeMatches     : ∀ ws, impl.decode ws = decodeRingCmd ws
  roundTrip         : ∀ c, impl.decode (impl.encode c) = some c
  validateMatches   : ∀ c, impl.validateCmd c = c.valid
  indirectContained : ∀ c, c.op = .dispatchIndirect → impl.validateCmd c = true →
    SandboxContained maxIndirectBufBytes c.offset.toNat indirectDispatchArgBytes
  slabCopyContained : ∀ c,
    (c.op = .copySlabToTex3d ∨ c.op = .copySlabToTex2dArray ∨
     c.op = .uploadFluxV2Tape ∨ c.op = .uploadMdtTable ∨ c.op = .uploadBrickHeaders) →
    impl.validateCmd c = true →
    SandboxContained maxStorageBufferBytes c.offset.toNat c.slabAccessBytes
  noVramAlias       : ∀ c, impl.validateCmd c = true →
    NoVramAlias [c.srcSlab.toNat] [c.dstSlab.toNat]
  obsMatches        : ∀ cs, (impl.observe cs).vramDisjoint = ringStreamValid cs

-- ---- Concrete Positive & Negative Witnesses ----

private def sampleIndirectCmd : RingCmd := {
  op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
  offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32
}

private def sampleTex3dCmd : RingCmd := {
  op := .copySlabToTex3d, pass := .continuumVm, srcSlab := 3#32, dstSlab := 4#32,
  offset := 0#32, sizeOrX := 64#32, dimY := 64#32, dimZ := 64#32
}

theorem witness_accept_gpu_ring_v2 :
    ringStreamValid [sampleIndirectCmd, sampleTex3dCmd] = true ∧
    decodeRingCmd (encodeRingCmd sampleIndirectCmd) = some sampleIndirectCmd := by
  decide

theorem witness_reject_gpu_ring_v2_indirect_oob_or_alias :
    -- (a) `indirect_buf` OOB & misalignment & non-VM pass rejected
    ({ sampleIndirectCmd with offset := 65528#32 }).valid = false ∧
    ({ sampleIndirectCmd with offset := 2#32 }).valid = false ∧
    ({ sampleIndirectCmd with pass := .present }).valid = false ∧
    -- (b) `.dispatchPass` on `.present` rejected
    ({ op := .dispatchPass, pass := .present, srcSlab := 4#32, dstSlab := 5#32,
       offset := 0#32, sizeOrX := 1#32, dimY := 1#32, dimZ := 1#32 } : RingCmd).valid = false ∧
    -- (c) Slab copy & upload OOB, 256B `bytesPerRow` misalignment, pass SRAM cap, & 32-bit wraparound rejected
    ({ sampleTex3dCmd with offset := 0xFFFFFFFC#32 }).valid = false ∧
    ({ sampleTex3dCmd with sizeOrX := 1#32, dimY := 256#32, dimZ := 256#32, offset := 133955584#32 }).valid = false ∧
    ({ op := .copySlabToTex2dArray, pass := .lightingVm, srcSlab := 3#32, dstSlab := 4#32,
       offset := 0#32, sizeOrX := 2048#32, dimY := 2048#32, dimZ := 256#32 } : RingCmd).valid = false ∧
    ({ op := .copySlabToTex2dArray, pass := .lightingVm, srcSlab := 3#32, dstSlab := 4#32,
       offset := 132120576#32, sizeOrX := 1#32, dimY := 2048#32, dimZ := 256#32 } : RingCmd).valid = false ∧
    ({ op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0#32, sizeOrX := 4096#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadFluxV2Tape, pass := .visbuf, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0xFFFFFFFC#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadMdtTable, pass := .continuumVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0#32, sizeOrX := 16#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadMdtTable, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadMdtTable, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadMdtTable, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0xFFFFFFFC#32, sizeOrX := 480#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    ({ op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 0#32, dstSlab := 1#32,
       offset := 0xFFFFFFFC#32, sizeOrX := 8#32, dimY := 0#32, dimZ := 0#32 } : RingCmd).valid = false ∧
    -- (d) VRAM slab aliasing & unknown wire opcode rejected
    ({ sampleIndirectCmd with dstSlab := 0#32 }).valid = false ∧
    ({ sampleTex3dCmd with dstSlab := 3#32 }).valid = false ∧
    decodeRingCmd [99#32, 0#32, 0#32, 1#32, 0#32, 1#32, 1#32, 1#32] = none := by
  decide

end Wrela.Spec.Epoch2.GpuRing
