/-
Pure-Kernel Fixed GPU Command Ring & Core WebGPU 1.0 Host Specification
(`Wrela.Spec.GpuRing`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Models:
- The closed `15`-op GPU Command Ring (`RingOp`, `32 B` wire `RingCmd` + `64 B` `DispatchUbo`)
  with total injective `RingOp.code` / `RingOp.ofCode?`, `32 B` `encodeWireRingCmd`/`decodeWireRingCmd`,
  and wire-to-semantics bridge `wireToRingCmd` / `stepWireRingCmd`.
- Zero-stall `upload_belt` with monotonic `4 B`-aligned per-encoder cursor
  (`beltOffset + alignedBytes <= beltCapacity`, zero mid-encoder wrap-around, zero direct
  `queue.writeBuffer` inside any ring op) and `256 B`-aligned bounded dynamic UBO
  (`uboOffset + dispatchUboBytes <= uboCapacity`), anchored to `Genesis.SandboxContained`.
- Strict `bytesPerRow > 0 ∧ bytesPerRow % 256 == 0 ∧ uploadBytes >= bytesPerRow ∧ uploadBytes % 4 == 0`
  on `.copyBufToTex3d`.
- Explicit `encoderOpen` and `PassState` discipline plus write-read (`Genesis.NoVramAlias`) and
  write-write slab uniqueness.
- Full double-buffered `MAP_READ` staging pool lifecycle:
  `idle -> pendingSubmit -> submitted -> mapping -> mapped -> idle` with `stagingSlot < 2`,
  `beginMapAsync` blocked while `encoderOpen = true`, `completeMap`, `readMapped`, `unmapSlot`.
- Core WebGPU 1.0 shipping boot contract (`requiredFeatures: []` in shipping, optional
  `timestamp-query` only in `?perf=1`, Core WebGPU 1.0 limits, async `WebAssembly.instantiate`,
  power-of-2 COI `64 KiB` SAB `128 <= cap` & `8 + 4*cap <= 65536` + non-COI `MessagePort`).
- Non-tautological `VerifiedGpuRing` anchored to `Genesis.NoVramAlias`, `Genesis.SandboxContained`,
  `Genesis.WcetHalts`, `Genesis.ExactBitDet`, `GenesisObs`, and emitted JS `@generated` headers.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.GpuRing

open Wrela.Spec.Genesis

def minUniformOffsetAlign : Nat := 256
def copyBytesPerRowAlign  : Nat := 256
def copyBufferAlign       : Nat := 4
def ringCmdBytes          : Nat := 32
def dispatchUboBytes      : Nat := 64
def maxSyncWasmBytes      : Nat := 4096
def maxDeckWasmBytes      : Nat := 81920
def defaultUploadBeltCap  : Nat := 16384
def defaultUboRingCap     : Nat := 4096
def defaultSlabCapBytes   : Nat := 134217728 -- 128 MiB Core WebGPU 1.0 `maxStorageBufferBindingSize`
def indirectDispatchBytes : Nat := 12        -- 3 × u32 (`workgroups_x/y/z`)
def maxStagingSlots       : Nat := 2
def coiSabTotalBytes      : Nat := 65536
def coiSabHeaderBytes     : Nat := 8
def minAudioQuantumSamples : Nat := 128

-- Core WebGPU 1.0 hard ceiling limits
def maxCoreBindGroups     : Nat := 2
def maxCoreStorageBufs    : Nat := 4
def maxCoreFilteredTex    : Nat := 3
def maxCoreWorkgroupSram  : Nat := 16384

/-- Closed `15`-opcode GPU Command Ring written by `deck.wasm` and executed by `host.gen.js`.
    Includes GPU-local `.copySlabToTex3d` (`0` CPU `upload_belt` debit for `8x8x8` `r16float`
    bricks) and `.dispatchIndirect` (GPU-driven indirect compute dispatch). -/
inductive RingOp where
  | nop
  | setFrameUbo
  | uploadSlab
  | dispatchMicro12
  | dispatchFast32
  | dispatchTile
  | dispatchWide
  | dispatchAdmin
  | dispatchTrace
  | renderVisbuf
  | copyBufToTex3d
  | readbackAsync
  | present
  | copySlabToTex3d
  | dispatchIndirect
  deriving DecidableEq, BEq

def allRingOps : List RingOp := [
  .nop, .setFrameUbo, .uploadSlab,
  .dispatchMicro12, .dispatchFast32, .dispatchTile, .dispatchWide, .dispatchAdmin, .dispatchTrace,
  .renderVisbuf, .copyBufToTex3d, .readbackAsync, .present, .copySlabToTex3d, .dispatchIndirect
]

def RingOp.code : RingOp → UInt8
  | .nop              => 0
  | .setFrameUbo      => 1
  | .uploadSlab       => 2
  | .dispatchMicro12  => 3
  | .dispatchFast32   => 4
  | .dispatchTile     => 5
  | .dispatchWide     => 6
  | .dispatchAdmin    => 7
  | .dispatchTrace    => 8
  | .renderVisbuf     => 9
  | .copyBufToTex3d   => 10
  | .readbackAsync    => 11
  | .present          => 12
  | .copySlabToTex3d  => 13
  | .dispatchIndirect => 14

def RingOp.ofCode? (b : UInt8) : Option RingOp :=
  if b == 0 then some .nop
  else if b == 1 then some .setFrameUbo
  else if b == 2 then some .uploadSlab
  else if b == 3 then some .dispatchMicro12
  else if b == 4 then some .dispatchFast32
  else if b == 5 then some .dispatchTile
  else if b == 6 then some .dispatchWide
  else if b == 7 then some .dispatchAdmin
  else if b == 8 then some .dispatchTrace
  else if b == 9 then some .renderVisbuf
  else if b == 10 then some .copyBufToTex3d
  else if b == 11 then some .readbackAsync
  else if b == 12 then some .present
  else if b == 13 then some .copySlabToTex3d
  else if b == 14 then some .dispatchIndirect
  else none

/-- Wire-level `32 B` `RingCmd` descriptor (`8 × u32`). -/
structure WireRingCmd where
  opByte      : UInt8
  stagingSlot : UInt8
  flags       : UInt16
  uboOffset   : UInt32
  uploadBytes : UInt32
  bytesPerRow : UInt32
  readMask    : UInt32
  writeMask   : UInt32
  arg0        : UInt32
  arg1        : UInt32
  deriving DecidableEq, BEq

private def pushLe32 (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

private def readLe32 (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def encodeWireRingCmd (w : WireRingCmd) : List UInt8 :=
  let w0 : UInt32 :=
    w.opByte.toUInt32 ||| (w.stagingSlot.toUInt32 <<< 8) ||| (w.flags.toUInt32 <<< 16)
  pushLe32 w0 ++ pushLe32 w.uboOffset ++ pushLe32 w.uploadBytes ++ pushLe32 w.bytesPerRow ++
  pushLe32 w.readMask ++ pushLe32 w.writeMask ++ pushLe32 w.arg0 ++ pushLe32 w.arg1

/-- Decodes an exact `32 B` command slot, rejecting non-32-byte inputs, unknown opcodes (`>= 15`),
    or non-zero upper 24 bits in `readMask`/`writeMask` (preventing silent slab 8+ aliasing!). -/
def decodeWireRingCmd (bs : List UInt8) : Option (RingOp × WireRingCmd) :=
  if bs.length != ringCmdBytes then none
  else
    let w0 := readLe32 bs 0
    let opByte := (w0 &&& 0xFF).toUInt8
    match RingOp.ofCode? opByte with
    | none => none
    | some op =>
      let stagingSlot := ((w0 >>> 8) &&& 0xFF).toUInt8
      let flags := ((w0 >>> 16) &&& 0xFFFF).toUInt16
      let readM := readLe32 bs 16
      let writeM := readLe32 bs 20
      if (readM >>> 8) != 0 || (writeM >>> 8) != 0 then none
      else
        some (op, {
          opByte := opByte
          stagingSlot := stagingSlot
          flags := flags
          uboOffset := readLe32 bs 4
          uploadBytes := readLe32 bs 8
          bytesPerRow := readLe32 bs 12
          readMask := readM
          writeMask := writeM
          arg0 := readLe32 bs 24
          arg1 := readLe32 bs 28
        })

/-- Wire-level `64 B` `DispatchUbo` (`16 × u32`). -/
structure DispatchUbo where
  words : List UInt32
  deriving DecidableEq, BEq

def DispatchUbo.validSize (u : DispatchUbo) : Bool :=
  u.words.length * 4 == dispatchUboBytes

/-- Command-encoder pass state. -/
inductive PassState where
  | idle
  | inCompute
  | inRender
  deriving DecidableEq, BEq

/-- Full double-buffered `MAP_READ` staging slot lifecycle. -/
inductive MapReadState where
  | idle
  | pendingSubmit
  | submitted
  | mapping
  | mapped
  deriving DecidableEq, BEq

/-- Semantic GPU command ring entry. -/
structure RingCmd where
  op                    : RingOp
  readSlabs             : List Nat
  writeSlabs            : List Nat
  uboOffset             : Nat
  uploadBytes           : Nat
  bytesPerRow           : Nat
  usesDirectWriteBuffer : Bool
  stagingSlot           : Nat
  srcOffset             : Nat := 0
  deriving DecidableEq, BEq

/-- Expands an 8-bit slab bitmask into slab indices `0..7`. -/
def maskToSlabs (m : UInt32) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7].filter (fun i => ((m >>> i.toUInt32) &&& 1) != 0)

/-- Converts a decoded `32 B` `WireRingCmd` directly into a semantic `RingCmd`. -/
def wireToRingCmd (op : RingOp) (w : WireRingCmd) : RingCmd := {
  op := op
  readSlabs := maskToSlabs w.readMask
  writeSlabs := maskToSlabs w.writeMask
  uboOffset := w.uboOffset.toNat
  uploadBytes := w.uploadBytes.toNat
  bytesPerRow := w.bytesPerRow.toNat
  usesDirectWriteBuffer := (w.flags &&& 1) != 0
  stagingSlot := w.stagingSlot.toNat
  srcOffset := w.arg0.toNat
}

def isPow2 (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

/-- Core WebGPU 1.0 device & browser boot configuration. -/
structure GpuDeviceBoot where
  devloopPerfMode                : Bool
  requestsTimestampQuery         : Bool
  requiredExtraFeatures          : List String
  wasmBytesLen                   : Nat
  usesAsyncWasmInstantiate       : Bool
  supportsCoiSabAudio            : Bool
  coiSabSampleCap                : Nat
  supportsNonCoiMessagePortAudio : Bool
  bindGroups                     : Nat
  storageBuffers                 : Nat
  filteredTextures               : Nat
  unfilterableR32Float           : Nat
  storageTextures                : Nat
  workgroupSramBytes             : Nat
  uploadBeltCapacity             : Nat
  uboRingCapacity                : Nat
  deriving DecidableEq, BEq

/-- Enforces Core WebGPU 1.0 zero-optional-feature shipping, limits, async WASM, and dual audio
    including exact `64 KiB` COI SAB capacity fit (`128 <= cap ∧ 8 + 4 * cap <= 65536`). -/
def GpuDeviceBoot.valid (cfg : GpuDeviceBoot) : Bool :=
  let tsOk := if cfg.devloopPerfMode then true else !cfg.requestsTimestampQuery
  let extraOk := cfg.requiredExtraFeatures.isEmpty
  let wasmBoundsOk := cfg.wasmBytesLen > 0 && cfg.wasmBytesLen <= maxDeckWasmBytes
  let wasmAsyncOk := if cfg.wasmBytesLen > maxSyncWasmBytes then cfg.usesAsyncWasmInstantiate else true
  let sabFits := cfg.coiSabSampleCap >= minAudioQuantumSamples &&
                 coiSabHeaderBytes + cfg.coiSabSampleCap * 4 <= coiSabTotalBytes
  let audioOk := cfg.supportsCoiSabAudio && isPow2 cfg.coiSabSampleCap && sabFits &&
                 cfg.supportsNonCoiMessagePortAudio
  let limitsOk :=
    cfg.bindGroups <= maxCoreBindGroups &&
    cfg.storageBuffers <= maxCoreStorageBufs &&
    cfg.filteredTextures <= maxCoreFilteredTex &&
    cfg.unfilterableR32Float == 0 &&
    cfg.storageTextures == 0 &&
    cfg.workgroupSramBytes <= maxCoreWorkgroupSram
  let ringBufsOk :=
    cfg.uploadBeltCapacity >= 256 && cfg.uploadBeltCapacity % 256 == 0 &&
    cfg.uboRingCapacity >= dispatchUboBytes && cfg.uboRingCapacity % minUniformOffsetAlign == 0
  tsOk && extraOk && wasmBoundsOk && wasmAsyncOk && audioOk && limitsOk && ringBufsOk

/-- State of the WebGPU encoder, `upload_belt`, UBO ring, and double-buffered `MAP_READ` pool. -/
structure GpuRingState where
  encoderOpen   : Bool
  passState     : PassState
  beltOffset    : Nat
  beltCapacity  : Nat
  uboCapacity   : Nat
  slabCapacity  : Nat := defaultSlabCapBytes
  slot0         : MapReadState
  slot1         : MapReadState
  deriving DecidableEq, BEq

def initRingState : GpuRingState := {
  encoderOpen := false
  passState := .idle
  beltOffset := 0
  beltCapacity := defaultUploadBeltCap
  uboCapacity := defaultUboRingCap
  slabCapacity := defaultSlabCapBytes
  slot0 := .idle
  slot1 := .idle
}

def GpuRingState.slotState? (s : GpuRingState) (idx : Nat) : Option MapReadState :=
  match idx with
  | 0 => some s.slot0
  | 1 => some s.slot1
  | _ => none

def GpuRingState.setSlotState? (s : GpuRingState) (idx : Nat) (st : MapReadState) : Option GpuRingState :=
  match idx with
  | 0 => some { s with slot0 := st }
  | 1 => some { s with slot1 := st }
  | _ => none

/-- Aligns an upload byte count up to a multiple of `256` bytes (zero mid-encoder overlap). -/
def alignUpload256 (n : Nat) : Nat :=
  if n == 0 then 0 else ((n + 255) / 256) * 256

/-- Checks write-write slab uniqueness (no duplicate writable slab bindings in one command). -/
def hasUniqueNats : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasUniqueNats xs

/-- Checks read-write disjointness (`NoVramAlias`) and write-write uniqueness. -/
def slabsSafe (cmd : RingCmd) : Bool :=
  cmd.readSlabs.all (fun r => !cmd.writeSlabs.contains r) && hasUniqueNats cmd.writeSlabs

/-- Transitions any `.pendingSubmit` staging slots to `.submitted` on `queue.submit` (`0` wildcards!). -/
private def promotePending (st : MapReadState) : MapReadState :=
  match st with
  | .idle => .idle
  | .pendingSubmit => .submitted
  | .submitted => .submitted
  | .mapping => .mapping
  | .mapped => .mapped

/-- Steps a single `RingCmd` on `GpuRingState`, returning `none` on any safety violation. -/
def stepRingCmd (s : GpuRingState) (cmd : RingCmd) : Option GpuRingState :=
  let uboAligned := cmd.uboOffset % minUniformOffsetAlign == 0
  let uboInBounds := cmd.uboOffset + dispatchUboBytes <= s.uboCapacity
  let beltValid := s.beltOffset <= s.beltCapacity && s.beltOffset % copyBufferAlign == 0
  let noDirectWrite := !cmd.usesDirectWriteBuffer
  if !slabsSafe cmd || !uboAligned || !uboInBounds || !beltValid || !noDirectWrite then
    none
  else
    match cmd.op with
    | .nop => some s
    | .setFrameUbo | .uploadSlab =>
      let aligned := alignUpload256 cmd.uploadBytes
      let copyAlignOk := cmd.uploadBytes > 0 && cmd.uploadBytes % copyBufferAlign == 0
      let beltFits := s.beltOffset + aligned <= s.beltCapacity
      if !copyAlignOk || !beltFits then none
      else some { s with encoderOpen := true, passState := .idle, beltOffset := s.beltOffset + aligned }
    | .dispatchMicro12 | .dispatchFast32 | .dispatchTile | .dispatchWide | .dispatchAdmin | .dispatchTrace =>
      some { s with encoderOpen := true, passState := .inCompute }
    | .dispatchIndirect =>
      -- WebGPU §19.2: indirect-args slab MUST be declared in `readSlabs` (disjoint from `writeSlabs`)
      -- and `srcOffset` must be 4-byte aligned with `srcOffset + 12 <= slabCapacity` (`SandboxContained`)!
      let hasIndirectSlab := !cmd.readSlabs.isEmpty
      let offAligned := cmd.srcOffset % copyBufferAlign == 0
      let offFits := cmd.srcOffset + indirectDispatchBytes <= s.slabCapacity
      if !hasIndirectSlab || !offAligned || !offFits then none
      else some { s with encoderOpen := true, passState := .inCompute }
    | .renderVisbuf =>
      some { s with encoderOpen := true, passState := .inRender }
    | .copyBufToTex3d =>
      let bprOk := cmd.bytesPerRow > 0 && cmd.bytesPerRow % copyBytesPerRowAlign == 0
      let copyBytesOk := cmd.uploadBytes > 0 && cmd.uploadBytes % copyBufferAlign == 0 && cmd.uploadBytes >= cmd.bytesPerRow
      let aligned := alignUpload256 cmd.uploadBytes
      let beltFits := s.beltOffset + aligned <= s.beltCapacity
      if !bprOk || !copyBytesOk || !beltFits then none
      else some { s with encoderOpen := true, passState := .idle, beltOffset := s.beltOffset + aligned }
    | .copySlabToTex3d =>
      -- GPU-local storage slab -> 3D atlas copy: zero CPU `upload_belt` debit, strictly bounded by
      -- `SandboxContained s.slabCapacity cmd.srcOffset cmd.uploadBytes` and declared `readSlabs`!
      let hasSrcSlab := !cmd.readSlabs.isEmpty
      let bprOk := cmd.bytesPerRow > 0 && cmd.bytesPerRow % copyBytesPerRowAlign == 0
      let copyBytesOk := cmd.uploadBytes > 0 && cmd.uploadBytes % copyBufferAlign == 0 && cmd.uploadBytes >= cmd.bytesPerRow
      let srcAligned := cmd.srcOffset % copyBufferAlign == 0
      let slabFits := cmd.srcOffset + cmd.uploadBytes <= s.slabCapacity
      if !hasSrcSlab || !bprOk || !copyBytesOk || !srcAligned || !slabFits then none
      else some { s with encoderOpen := true, passState := .idle }
    | .readbackAsync =>
      match s.slotState? cmd.stagingSlot with
      | some .idle =>
        match s.setSlotState? cmd.stagingSlot .pendingSubmit with
        | some s' => some { s' with encoderOpen := true, passState := .idle }
        | none => none
      | some .pendingSubmit | some .submitted | some .mapping | some .mapped | none => none
    | .present =>
      if !s.encoderOpen then none
      else some {
        s with
          encoderOpen := false
          passState := .idle
          beltOffset := 0
          slot0 := promotePending s.slot0
          slot1 := promotePending s.slot1
      }

/-- Decodes `32 B` wire bytes and executes them directly through `stepRingCmd`. -/
def stepWireRingCmd (s : GpuRingState) (bs : List UInt8) : Option GpuRingState :=
  match decodeWireRingCmd bs with
  | none => none
  | some (op, w) => stepRingCmd s (wireToRingCmd op w)

/-- Post-submit `MAP_READ` host lifecycle operations. -/
inductive MapReadOp where
  | beginMapAsync (slot : Nat)
  | completeMap   (slot : Nat)
  | readMapped    (slot : Nat)
  | unmapSlot     (slot : Nat)
  deriving DecidableEq, BEq

/-- Steps a post-submit `MAP_READ` lifecycle operation (`0` wildcards on `MapReadState`!). -/
def stepMapRead (s : GpuRingState) (op : MapReadOp) : Option GpuRingState :=
  match op with
  | .beginMapAsync slot =>
    if s.encoderOpen then none
    else match s.slotState? slot with
      | some .submitted => s.setSlotState? slot .mapping
      | some .idle | some .pendingSubmit | some .mapping | some .mapped | none => none
  | .completeMap slot =>
    match s.slotState? slot with
    | some .mapping => s.setSlotState? slot .mapped
    | some .idle | some .pendingSubmit | some .submitted | some .mapped | none => none
  | .readMapped slot =>
    match s.slotState? slot with
    | some .mapped => some s
    | some .idle | some .pendingSubmit | some .submitted | some .mapping | none => none
  | .unmapSlot slot =>
    match s.slotState? slot with
    | some .mapped => s.setSlotState? slot .idle
    | some .idle | some .pendingSubmit | some .submitted | some .mapping | none => none

/-- Executes a bounded command ring sequence. -/
def runRing (s : GpuRingState) : List RingCmd → Option GpuRingState
  | [] => some s
  | c :: cs =>
    match stepRingCmd s c with
    | none => none
    | some s' => runRing s' cs

/-- Single-step machine state for `Genesis.WcetHalts` termination anchoring. -/
structure RingExecState where
  ring : GpuRingState
  rem  : List RingCmd
  ok   : Bool
  deriving DecidableEq, BEq

def ringExecStep (st : RingExecState) : Option RingExecState :=
  if !st.ok then none
  else
    match st.rem with
    | [] => none
    | c :: cs =>
      match stepRingCmd st.ring c with
      | none => some { st with rem := [], ok := false }
      | some r' => some { ring := r', rem := cs, ok := true }

/-- Observable projection tied directly to command opcodes and slab safety (non-trivial). -/
def specObserveRing (cmds : List RingCmd) : GenesisObs := {
  memImage := []
  outputWords := cmds.map (fun c => BitVec.ofNat 32 c.op.code.toNat)
  simHash := 0#128
  stepsUsed := cmds.length
  gpuBarrierUniform := true
  vramDisjoint := cmds.all slabsSafe
  enclosureValid := true
}

/-- Implementation interface bound directly to `JsEmit` (`emitHostJs`, `emitAudioWorkletJs`, `hostBootCfg`). -/
structure GpuRingImpl where
  bootCfg        : GpuDeviceBoot
  hostJsHeader   : String
  audioJsHeader  : String
  step           : GpuRingState → RingCmd → Option GpuRingState
  stepWire       : GpuRingState → List UInt8 → Option GpuRingState
  stepMap        : GpuRingState → MapReadOp → Option GpuRingState
  decodeWire     : List UInt8 → Option (RingOp × WireRingCmd)
  coveredOps     : List RingOp
  observe        : GpuRingState → List RingCmd → GenesisObs

/-- Non-tautological `VerifiedGpuRing` anchored to `Genesis.NoVramAlias`,
    `Genesis.SandboxContained`, `Genesis.WcetHalts`, `Genesis.ExactBitDet`, `GenesisObs`,
    and the emitted `@generated by wrela-lean` JS headers. -/
structure VerifiedGpuRing (impl : GpuRingImpl) : Prop where
  bootValid           : impl.bootCfg.valid = true
  hostHeaderGenerated : ∃ rest, impl.hostJsHeader = "// @generated by wrela-lean" ++ rest
  audioHeaderGenerated : ∃ rest, impl.audioJsHeader = "// @generated by wrela-lean" ++ rest
  allOpsExact         : impl.coveredOps = allRingOps
  allOpsComplete      : ∀ op : RingOp, op ∈ impl.coveredOps
  stepMatchesSpec     : ∀ s cmd, impl.step s cmd = stepRingCmd s cmd
  wireMatchesSpec     : ∀ s bs, impl.stepWire s bs = stepWireRingCmd s bs
  mapMatchesSpec      : ∀ s op, impl.stepMap s op = stepMapRead s op
  decodeMatchesSpec   : ∀ bs, impl.decodeWire bs = decodeWireRingCmd bs
  acceptedNoVramAlias : ∀ s cmd s', impl.step s cmd = some s' → NoVramAlias cmd.readSlabs cmd.writeSlabs
  acceptedUboSandbox  : ∀ s cmd s', impl.step s cmd = some s' →
    SandboxContained s.uboCapacity cmd.uboOffset dispatchUboBytes
  acceptedBeltSandbox : ∀ s cmd s', impl.step s cmd = some s' → s.beltOffset < s'.beltOffset →
    SandboxContained s.beltCapacity s.beltOffset (s'.beltOffset - s.beltOffset)
  acceptedSlabSandbox : ∀ s cmd s', impl.step s cmd = some s' → cmd.op = .copySlabToTex3d →
    SandboxContained s.slabCapacity cmd.srcOffset cmd.uploadBytes
  acceptedIndSandbox  : ∀ s cmd s', impl.step s cmd = some s' → cmd.op = .dispatchIndirect →
    SandboxContained s.slabCapacity cmd.srcOffset indirectDispatchBytes
  execHalts           : ∀ s cmds, WcetHalts ringExecStep (cmds.length + 1) { ring := s, rem := cmds, ok := true }
  obsExact            : ∀ s cmds, impl.observe s cmds = specObserveRing cmds
  obsDet              : ∀ s, ExactBitDet (fun cmds => (impl.observe s cmds).outputWords) (fun cmds => (specObserveRing cmds).outputWords)

-- ---- Positive & Negative Witnesses ----

theorem witness_accept_ring_all_15_ops : allRingOps.length = 15 := by decide

theorem witness_accept_ring_code_roundtrip :
    allRingOps.all (fun op => RingOp.ofCode? op.code == some op) = true := by decide

theorem witness_accept_wire_roundtrip :
    let w : WireRingCmd := {
      opByte := RingOp.dispatchTile.code, stagingSlot := 0, flags := 0,
      uboOffset := 256, uploadBytes := 256, bytesPerRow := 256,
      readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45
    }
    decodeWireRingCmd (encodeWireRingCmd w) = some (.dispatchTile, w) := by decide

theorem witness_accept_wire_step :
    let w : WireRingCmd := {
      opByte := RingOp.dispatchTile.code, stagingSlot := 0, flags := 0,
      uboOffset := 256, uploadBytes := 0, bytesPerRow := 256,
      readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45
    }
    (stepWireRingCmd initRingState (encodeWireRingCmd w)).isSome = true := by decide

theorem witness_accept_ring_frame_and_mapread_cycle :
    let c0 : RingCmd := { op := .setFrameUbo, readSlabs := [], writeSlabs := [0], uboOffset := 0, uploadBytes := 64, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    let c1 : RingCmd := { op := .dispatchTrace, readSlabs := [0], writeSlabs := [1], uboOffset := 256, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    let c2 : RingCmd := { op := .readbackAsync, readSlabs := [1], writeSlabs := [], uboOffset := 256, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    let c3 : RingCmd := { op := .present, readSlabs := [1], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    (do
      let s1 ← runRing initRingState [c0, c1, c2, c3]
      let s2 ← stepMapRead s1 (.beginMapAsync 0)
      let s3 ← stepMapRead s2 (.completeMap 0)
      let s4 ← stepMapRead s3 (.readMapped 0)
      stepMapRead s4 (.unmapSlot 0)) = some initRingState := by decide

theorem witness_reject_ring_mid_encoder_write_buffer :
    let c : RingCmd := { op := .uploadSlab, readSlabs := [], writeSlabs := [1], uboOffset := 0, uploadBytes := 256, bytesPerRow := 256, usesDirectWriteBuffer := true, stagingSlot := 0 }
    stepRingCmd { initRingState with encoderOpen := true } c = none := by decide

theorem witness_reject_ring_cmd0_write_buffer :
    let c : RingCmd := { op := .uploadSlab, readSlabs := [], writeSlabs := [1], uboOffset := 0, uploadBytes := 256, bytesPerRow := 256, usesDirectWriteBuffer := true, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_double_map_staging :
    let s : GpuRingState := { initRingState with slot0 := .submitted }
    let c : RingCmd := { op := .readbackAsync, readSlabs := [1], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd s c = none := by decide

theorem witness_reject_ring_reuse_while_mapping :
    let s : GpuRingState := { initRingState with slot0 := .mapping }
    let c : RingCmd := { op := .readbackAsync, readSlabs := [1], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd s c = none := by decide

theorem witness_reject_ring_reuse_while_mapped :
    let s : GpuRingState := { initRingState with slot0 := .mapped }
    let c : RingCmd := { op := .readbackAsync, readSlabs := [1], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd s c = none := by decide

theorem witness_reject_ring_map_before_submit :
    let s : GpuRingState := { initRingState with encoderOpen := true, slot0 := .pendingSubmit }
    stepMapRead s (.beginMapAsync 0) = none := by decide

theorem witness_reject_ring_read_before_mapped :
    let s : GpuRingState := { initRingState with slot0 := .mapping }
    stepMapRead s (.readMapped 0) = none := by decide

theorem witness_reject_ring_unmap_idle :
    stepMapRead initRingState (.unmapSlot 0) = none := by decide

theorem witness_reject_ring_oob_staging_slot :
    let c : RingCmd := { op := .readbackAsync, readSlabs := [1], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 2 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_unaligned_ubo :
    let c : RingCmd := { op := .dispatchTile, readSlabs := [0], writeSlabs := [1], uboOffset := 128, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_ubo_oob :
    let c : RingCmd := { op := .dispatchTile, readSlabs := [0], writeSlabs := [1], uboOffset := 4096, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_belt_overflow :
    let s : GpuRingState := { initRingState with encoderOpen := true, beltOffset := 16384 }
    let c : RingCmd := { op := .uploadSlab, readSlabs := [], writeSlabs := [0], uboOffset := 0, uploadBytes := 256, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd s c = none := by decide

theorem witness_reject_ring_unaligned_upload_bytes :
    let c : RingCmd := { op := .uploadSlab, readSlabs := [], writeSlabs := [0], uboOffset := 0, uploadBytes := 3, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_unaligned_bpr :
    let c : RingCmd := { op := .copyBufToTex3d, readSlabs := [0], writeSlabs := [1], uboOffset := 0, uploadBytes := 256, bytesPerRow := 300, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_zero_bpr :
    let c : RingCmd := { op := .copyBufToTex3d, readSlabs := [0], writeSlabs := [1], uboOffset := 0, uploadBytes := 256, bytesPerRow := 0, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_zero_copy_tex3d :
    let c : RingCmd := { op := .copyBufToTex3d, readSlabs := [0], writeSlabs := [1], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_unaligned_copy_bytes :
    let c : RingCmd := { op := .copyBufToTex3d, readSlabs := [0], writeSlabs := [1], uboOffset := 0, uploadBytes := 3, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_vram_alias :
    let c : RingCmd := { op := .dispatchWide, readSlabs := [1], writeSlabs := [1], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_ww_alias :
    let c : RingCmd := { op := .dispatchWide, readSlabs := [0], writeSlabs := [1, 1], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_present_closed_encoder :
    let c : RingCmd := { op := .present, readSlabs := [], writeSlabs := [], uboOffset := 0, uploadBytes := 0, bytesPerRow := 256, usesDirectWriteBuffer := false, stagingSlot := 0 }
    stepRingCmd initRingState c = none := by decide

theorem witness_reject_ring_unknown_wire_opcode :
    let w : WireRingCmd := {
      opByte := 15, stagingSlot := 0, flags := 0,
      uboOffset := 0, uploadBytes := 0, bytesPerRow := 0,
      readMask := 0, writeMask := 0, arg0 := 0, arg1 := 0
    }
    decodeWireRingCmd (encodeWireRingCmd w) = none := by decide

/-- Positive witness (Epoch P1): 4× GPU-local `8x8x8 r16float` (`16,384 B`) `.copySlabToTex3d`
    copies + `.dispatchIndirect` execute with `beltOffset = 0` (zero CPU `upload_belt` exhaustion!). -/
theorem witness_accept_ring_slab_to_tex3d_no_belt_exhaustion :
    let brick : RingCmd := {
      op := .copySlabToTex3d, readSlabs := [0], writeSlabs := [1],
      uboOffset := 0, uploadBytes := 16384, bytesPerRow := 256,
      usesDirectWriteBuffer := false, stagingSlot := 0
    }
    let ind : RingCmd := {
      op := .dispatchIndirect, readSlabs := [1], writeSlabs := [2],
      uboOffset := 256, uploadBytes := 0, bytesPerRow := 256,
      usesDirectWriteBuffer := false, stagingSlot := 0
    }
    (match runRing initRingState [brick, brick, brick, brick, ind] with
     | some sf => sf.beltOffset == 0 && sf.passState == .inCompute
     | none => false) = true := by decide

/-- Negative witness (Epoch P1): `.copySlabToTex3d` with unaligned `bytesPerRow = 128`,
    empty `readSlabs`, or OOB `uploadBytes > slabCapacity`, `.dispatchIndirect` with unaligned
    `srcOffset` or empty `readSlabs`, and wire `readMask` with upper-24-bit slab 8 are ALL rejected! -/
theorem witness_reject_ring_slab_to_tex3d_bad_bpr :
    let badBpr : RingCmd := {
      op := .copySlabToTex3d, readSlabs := [0], writeSlabs := [1],
      uboOffset := 0, uploadBytes := 16384, bytesPerRow := 128,
      usesDirectWriteBuffer := false, stagingSlot := 0
    }
    let badNoSrc : RingCmd := { badBpr with readSlabs := [], bytesPerRow := 256 }
    let badOob : RingCmd := { badBpr with bytesPerRow := 256, uploadBytes := defaultSlabCapBytes + 256 }
    let badIndOff : RingCmd := {
      op := .dispatchIndirect, readSlabs := [1], writeSlabs := [2],
      uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
      usesDirectWriteBuffer := false, stagingSlot := 0, srcOffset := 2
    }
    let badIndNoSrc : RingCmd := { badIndOff with readSlabs := [], srcOffset := 0 }
    let badHighMask : WireRingCmd := {
      opByte := RingOp.dispatchIndirect.code, stagingSlot := 0, flags := 0,
      uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
      readMask := 0x100, writeMask := 0x100, arg0 := 0, arg1 := 0
    }
    stepRingCmd initRingState badBpr = none ∧
    stepRingCmd initRingState badNoSrc = none ∧
    stepRingCmd initRingState badOob = none ∧
    stepRingCmd initRingState badIndOff = none ∧
    stepRingCmd initRingState badIndNoSrc = none ∧
    decodeWireRingCmd (encodeWireRingCmd badHighMask) = none := by decide

theorem witness_reject_ring_truncated_wire_cmd :
    decodeWireRingCmd [0, 0, 0, 0] = none := by decide

private def goodBootCfg : GpuDeviceBoot := {
  devloopPerfMode := false, requestsTimestampQuery := false, requiredExtraFeatures := [],
  wasmBytesLen := 1273, usesAsyncWasmInstantiate := true,
  supportsCoiSabAudio := true, coiSabSampleCap := 8192, supportsNonCoiMessagePortAudio := true,
  bindGroups := 2, storageBuffers := 4, filteredTextures := 3,
  unfilterableR32Float := 0, storageTextures := 0, workgroupSramBytes := 6212,
  uploadBeltCapacity := 16384, uboRingCapacity := 4096
}

theorem witness_reject_ring_shipping_timestamp_query :
    GpuDeviceBoot.valid { goodBootCfg with requestsTimestampQuery := true } = false := by decide

theorem witness_reject_ring_extra_feature :
    GpuDeviceBoot.valid { goodBootCfg with requiredExtraFeatures := ["shader-f16"] } = false := by decide

theorem witness_reject_ring_sync_wasm_large :
    GpuDeviceBoot.valid { goodBootCfg with wasmBytesLen := 8192, usesAsyncWasmInstantiate := false } = false := by decide

theorem witness_reject_ring_non_pow2_sab :
    GpuDeviceBoot.valid { goodBootCfg with coiSabSampleCap := 16382 } = false := by decide

theorem witness_reject_ring_sab_overflow_64kib :
    GpuDeviceBoot.valid { goodBootCfg with coiSabSampleCap := 16384 } = false := by decide

theorem witness_reject_ring_no_messageport_fallback :
    GpuDeviceBoot.valid { goodBootCfg with supportsNonCoiMessagePortAudio := false } = false := by decide

theorem witness_reject_ring_core_limits :
    (GpuDeviceBoot.valid { goodBootCfg with storageBuffers := 5 } ||
     GpuDeviceBoot.valid { goodBootCfg with storageTextures := 1 } ||
     GpuDeviceBoot.valid { goodBootCfg with unfilterableR32Float := 1 } ||
     GpuDeviceBoot.valid { goodBootCfg with workgroupSramBytes := 16385 }) = false := by decide

end Wrela.Spec.GpuRing
