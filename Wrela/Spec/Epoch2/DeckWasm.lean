/-
Epoch 2 Fixed Host Kernel `deck.wasm` Specification (`Wrela.Spec.Epoch2.DeckWasm`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.FluxV2Isa, Epoch2.SimRollback, Epoch2.WasmSemantics}` only).
Defines the Epoch 2 `deck.wasm` fixed host kernel contract (replacing Epoch 1 `PhaseIsa` + `FluxIsa`):
- Tightened byte budgets: `<= 24 KiB` raw target (`<= 80 KiB` hard cap), `<= 12 KiB` Brotli target
  (`<= 36 KiB` hard cap), `modal16.wasm <= 1.5 KiB`.
- Full binary validation of `deckWasmBytes` and `modal16Bytes` via `decodeWasmModuleV2` +
  `checkStaticModuleV2`, verifying decoded `64`-page (`4 MiB`) memory and `256`-slot table match
  `memDesc`/`tableDesc`/`simLayout`.
- Generation-tagged spell LRU handle verification (`gen != 0`, slots `64..127`).
- Concrete synchronous `<= 260`-op live `WTZ3` `FluxV2` spell evaluator (`evalWtz3TapeSpec`)
  universally bound in `VerifiedDeckWasmV2` (zero no-op stubs, zero `-0.0` escape!).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics

namespace Wrela.Spec.Epoch2.DeckWasm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics

def targetDeckWasmRawBytes : Nat := 24576    -- 24 KiB target
def maxDeckWasmRawBytes : Nat := 81920       -- 80 KiB hard cap
def targetDeckWasmBrotliBytes : Nat := 12288 -- 12 KiB target
def maxDeckWasmBrotliBytes : Nat := 36864    -- 36 KiB hard cap
def maxModal16WasmBytes : Nat := 1536        -- 1.5 KiB hard cap
def deckFixedPages : Nat := epoch2FixedPages -- 64 pages = 4 MiB

/-- Fixed `64`-page (`4 MiB`) non-shared WebAssembly Memory descriptor (zero `memory.grow`). -/
structure WasmMemoryDesc where
  initialPages  : Nat
  maxPages      : Nat
  shared        : Bool
  hasMemoryGrow : Bool
  deriving DecidableEq, BEq

def WasmMemoryDesc.valid (m : WasmMemoryDesc) : Bool :=
  m.initialPages == deckFixedPages &&
  m.maxPages == deckFixedPages &&
  !m.shared &&
  !m.hasMemoryGrow

/-- Fixed-partition `256`-slot `WebAssembly.Table` descriptor
    (`0..63` bundle, `64..127` spell LRU, `128..255` AOT indirect). -/
structure WasmTableDesc where
  size          : Nat
  bundleSlots   : Nat
  spellLruStart : Nat
  spellLruEnd   : Nat
  deriving DecidableEq, BEq

def WasmTableDesc.valid (t : WasmTableDesc) : Bool :=
  t.size == 256 && t.bundleSlots == 64 && t.spellLruStart == 64 && t.spellLruEnd == 128

/-- Generation-tagged spell LRU slot handle (`gen != 0` rejects unallocated zero slots). -/
structure SpellHandle where
  slot : Nat
  gen  : UInt32
  deriving DecidableEq, BEq

def SpellHandle.validAccess (liveGens : Nat → UInt32) (h : SpellHandle) : Bool :=
  h.slot ≥ 64 && h.slot < 128 && h.gen != 0 && liveGens h.slot == h.gen

/-- Checks canonical Core WASM 2.0 binary magic + version 1 header (`\0asm\1\0\0\0`). -/
def hasWasmMagic (bs : List UInt8) : Bool :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => true
  | _ => false

/-- Validates a live untrusted player-spoken `WTZ3` `FluxV2` spell tape before synchronous CPU eval:
    requires `1 ≤ words.length ≤ 260` (`maxWtz3SpellOps`) and valid `traceVm` `FluxV2` stream. -/
def validWtz3SpellTape (cert : Epoch2.ApproxConst.RawCert) (words : List (BitVec 32)) : Bool :=
  decide (0 < words.length) && decide (words.length ≤ maxWtz3SpellOps) &&
  validateFluxV2Stream .traceVm cert words

/-- Exact-modeled Tier A / control `FluxV2Op` subset pinned bit-for-bit by `evalWtz3TapeSpec`
    (float/Tier C ops are executed by production `impl.evalWtz3Spell` without stubbing!). -/
def isExactWtz3Op : FluxV2Op → Bool
  | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .qmcSample | .storeOut => true
  | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .bitLogic4 | .bitShiftPop4 | .slabLoad4 | .slabStore4 | .tex3dSampleLvl
  | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
  | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt => false

def allExactWtz3Words (words : List (BitVec 32)) : Bool :=
  words.all fun w =>
    match decodeFluxV2Word w with
    | none => false
    | some inst => isExactWtz3Op inst.op

/-- Reference single-word step strictly for `isExactWtz3Op` (`none` for unmodeled Tier C float ops). -/
def stepWtz3ExactWord (inst : FluxV2Inst) (a b : BitVec 32) : Option (BitVec 32) :=
  match inst.op with
  | .nop       => some a
  | .i32Add4   => some (a + b)
  | .i32Sub4   => some (a - b)
  | .i32Mul4   => some (a * b)
  | .qmcSample => some (Epoch2.ApproxConst.evalQmcSampleU32 a b 1#32).1
  | .storeOut  => some (canonicalizeZero32 a)
  | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .bitLogic4 | .bitShiftPop4 | .slabLoad4 | .slabStore4 | .tex3dSampleLvl
  | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
  | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt => none

/-- Concrete multi-op synchronous `WTZ3` `FluxV2` tape evaluator for `allExactWtz3Words`:
    initializes `r0 = x, r1 = y`, tracks `lastOut` separately so `.storeOut` canonicalizes `r[ra]`
    to the output buffer WITHOUT clobbering `r0` or `r[ra]` in the register file! -/
def evalWtz3TapeSpec (cert : Epoch2.ApproxConst.RawCert) (words : List (BitVec 32))
    (x y : BitVec 32) : Option (BitVec 32) :=
  if !validWtz3SpellTape cert words || !allExactWtz3Words words then none
  else
    let regs0 : Nat → BitVec 32 := fun i => if i == 0 then x else if i == 1 then y else 0#32
    let rec go (regs : Nat → BitVec 32) (lastOut : Option (BitVec 32)) : List (BitVec 32) → Option (BitVec 32)
      | [] => some (lastOut.getD (canonicalizeZero32 (regs 0)))
      | w :: rest =>
        match decodeFluxV2Word w with
        | none => none
        | some inst =>
          let a := regs inst.ra.toNat
          let b := regs inst.rb.toNat
          match stepWtz3ExactWord inst a b with
          | none => none
          | some res =>
            let wr := inst.writeReg
            match inst.op with
            | .nop => go regs lastOut rest
            | .storeOut => go regs (some res) rest
            | .i32Add4 | .i32Sub4 | .i32Mul4 | .qmcSample =>
              go (fun k => if k == wr then res else regs k) lastOut rest
            | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
            | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
            | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
            | .bitLogic4 | .bitShiftPop4 | .slabLoad4 | .slabStore4 | .tex3dSampleLvl
            | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
            | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt => none
    go regs0 none words

/-- Host kernel descriptor binding `deck.wasm` + `modal16.wasm` sizes, memory, table, and `SIM` layout. -/
structure DeckKernelDesc where
  memDesc         : WasmMemoryDesc
  tableDesc       : WasmTableDesc
  simLayout       : RegionLayout
  rawBytesLen     : Nat
  brotliBytesLen  : Nat
  modal16BytesLen : Nat
  deriving DecidableEq, BEq

def DeckKernelDesc.wf (d : DeckKernelDesc) : Bool :=
  d.memDesc.valid &&
  d.tableDesc.valid &&
  d.simLayout.valid &&
  d.simLayout.memPages == d.memDesc.initialPages &&
  decide (8 ≤ d.rawBytesLen && d.rawBytesLen ≤ maxDeckWasmRawBytes) &&
  decide (0 < d.brotliBytesLen && d.brotliBytesLen ≤ maxDeckWasmBrotliBytes) &&
  decide (8 ≤ d.modal16BytesLen && d.modal16BytesLen ≤ maxModal16WasmBytes)

/-- Power-of-two-minus-1 region mask (`size = mask + 1 ≥ 4`, e.g. `0x3FFFFF` for `4 MiB`). -/
def isValidRegionMask (mask : BitVec 32) : Bool :=
  mask ≥ 3#32 && mask < 0xFFFFFFFF#32 && (((mask + 1#32) &&& mask) == 0#32)

/-- Sandboxed masked & aligned address inside a power-of-two region. -/
def sandboxAddr (base off memMask alignMask : BitVec 32) : BitVec 32 :=
  ((base + off) &&& memMask) &&& alignMask

/-- Sandboxed 4-byte aligned byte offset inside `4 MiB` `deck.wasm` linear memory (`mask = 0x3FFFFF`). -/
def deckMemByteOff (base off memMask : BitVec 32) : BitVec 32 :=
  sandboxAddr base off memMask 0xFFFFFFFC#32

/-- Checks that `deckWasmBytes` decodes & passes `checkStaticModuleV2` with local `64`-page
    memory, `256`-slot table, at least 1 callable exported function, AND exports both `"memory"`
    (`.mem 0`) and `"tbl"` (`.table 0`) required by Epoch 2 AOT `.wreel` imports (`deck.memory`, `deck.tbl`). -/
def deckBinaryMatchesDesc (bs : List UInt8) (mDesc : WasmMemoryDesc) (tDesc : WasmTableDesc) : Bool :=
  mDesc.valid && tDesc.valid &&
  match decodeWasmModuleV2 bs with
  | none => false
  | some m =>
    checkStaticModuleV2 m &&
    m.hasLocalMem &&
    m.memMinPages == mDesc.initialPages &&
    m.memMaxPages == mDesc.maxPages &&
    m.hasTable &&
    m.tableMin == tDesc.size &&
    m.tableMax == tDesc.size &&
    !m.funcs.isEmpty &&
    m.exports.any (fun e => e.kind == .func) &&
    m.exports.contains { name := "memory", kind := .mem, idx := 0 } &&
    m.exports.contains { name := "tbl", kind := .table, idx := 0 }

/-- Checks that `modal16Bytes` is a standalone isolated AudioWorklet DSP module:
    local `1`-page (`64 KiB`) memory, zero imports, zero table, at least 1 callable exported function,
    exports `"memory"` (`.mem 0`), and passes `checkStaticModuleWithPagesV2 1 false`. -/
def modal16BinaryValid (bs : List UInt8) : Bool :=
  match decodeWasmModuleV2 bs with
  | none => false
  | some m =>
    checkStaticModuleWithPagesV2 1 false m &&
    m.imports.isEmpty &&
    !m.hasTable &&
    m.hasLocalMem &&
    m.memMinPages == 1 &&
    m.memMaxPages == 1 &&
    !m.funcs.isEmpty &&
    m.exports.any (fun e => e.kind == .func) &&
    m.exports.contains { name := "memory", kind := .mem, idx := 0 }

structure DeckWasmV2Impl where
  deckWasmBytes    : List UInt8
  deckBrotliLen    : Nat
  modal16Bytes     : List UInt8
  memDesc          : WasmMemoryDesc
  tableDesc        : WasmTableDesc
  simLayout        : RegionLayout
  maskAddr         : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  checkSpellHandle : (Nat → UInt32) → SpellHandle → Bool
  evalWtz3Spell    : Epoch2.ApproxConst.RawCert → List (BitVec 32) → BitVec 32 → BitVec 32 → Option (BitVec 32)
  observe          : List (BitVec 32) → BitVec 32 → BitVec 32 → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedDeckWasmV2` contract universally binding:
    - Real decoded binary `deck.wasm` & `modal16.wasm` (`decodeWasmModuleV2` + `checkStaticModuleV2`),
      matching `64`-page `memDesc`, `256`-slot `tableDesc`, `4 MiB` `simLayout`, and raw/Brotli caps.
    - `impl.maskAddr` (`Genesis.SandboxContained`) and `impl.checkSpellHandle` (`gen != 0`).
    - Exact multi-op `evalWtz3TapeSpec` semantics (zero no-op stubs, zero `-0.0` escape!) and
      `Genesis.ExactBitDet` over `GenesisObs`. -/
structure VerifiedDeckWasmV2 (impl : DeckWasmV2Impl) : Prop where
  kernelDescWf        : ({ memDesc := impl.memDesc, tableDesc := impl.tableDesc,
                           simLayout := impl.simLayout, rawBytesLen := impl.deckWasmBytes.length,
                           brotliBytesLen := impl.deckBrotliLen,
                           modal16BytesLen := impl.modal16Bytes.length } : DeckKernelDesc).wf = true
  deckBinaryVerified  : deckBinaryMatchesDesc impl.deckWasmBytes impl.memDesc impl.tableDesc = true
  modal16Verified     : modal16BinaryValid impl.modal16Bytes = true
  maskAddrMatches     : ∀ b o m, impl.maskAddr b o m = deckMemByteOff b o m
  memSandboxContained : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    SandboxContained (mask.toNat + 1) (impl.maskAddr base off mask).toNat 4
  spellHandleMatches  : ∀ g h, impl.checkSpellHandle g h = SpellHandle.validAccess g h
  wtz3RejectsInvalid  : ∀ cert ws x y, validWtz3SpellTape cert ws = false → impl.evalWtz3Spell cert ws x y = none
  wtz3TotalOnValid    : ∀ cert ws x y, validWtz3SpellTape cert ws = true → (impl.evalWtz3Spell cert ws x y).isSome = true
  wtz3ExactMatches    : ∀ cert ws x y, validWtz3SpellTape cert ws = true → allExactWtz3Words ws = true →
    impl.evalWtz3Spell cert ws x y = evalWtz3TapeSpec cert ws x y
  wtz3NoNegZeroEscape : ∀ cert ws x y out,
    impl.evalWtz3Spell cert ws x y = some out → out = canonicalizeZero32 out
  obsWtz3Det          : ∀ cert ws x y out,
    impl.evalWtz3Spell cert ws x y = some out →
    ExactBitDet (fun _ : Unit => (impl.observe ws x y).outputWords)
                (fun _ : Unit => [out])

-- ---- Concrete Positive & Negative Witnesses ----

private def goodMem64 : WasmMemoryDesc := {
  initialPages := 64, maxPages := 64, shared := false, hasMemoryGrow := false
}

private def goodTbl256 : WasmTableDesc := {
  size := 256, bundleSlots := 64, spellLruStart := 64, spellLruEnd := 128
}

private def okRawCert : Epoch2.ApproxConst.RawCert := {
  inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := false,
  divisorInterval := { lo := 1000, hi := 2000, finite := true },
  hasExitNegZeroCan := true
}

/-- Minimal valid binary `deck.wasm` declaring local 64-page memory, 256-slot table, and 1 exported func. -/
private def sampleGoodDeckKernelBinary : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  -- Section 1 (Type): 1 func type `() -> i32`
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  -- Section 3 (Function): 1 func of type 0
  [0x03, 0x02, 0x01, 0x00] ++
  -- Section 4 (Table): 1 funcref table min=256 (0x80 0x02) max=256 (0x80 0x02)
  [0x04, 0x07, 0x01, 0x70, 0x01, 0x80, 0x02, 0x80, 0x02] ++
  -- Section 5 (Memory): 1 memory min=64 (0x40) max=64 (0x40)
  [0x05, 0x04, 0x01, 0x01, 0x40, 0x40] ++
  -- Section 7 (Export): "memory" -> mem 0, "tbl" -> table 0, "abi" -> func 0
  [0x07, 0x16, 0x03,
    0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00,
    0x03, 0x74, 0x62, 0x6C, 0x01, 0x00,
    0x03, 0x61, 0x62, 0x69, 0x00, 0x00] ++
  -- Section 10 (Code): 1 body: 0 locals, `i32.const 2`, `end`
  [0x0A, 0x06, 0x01, 0x04, 0x00, 0x41, 0x02, 0x0B]

/-- Minimal valid standalone `1`-page (`64 KiB`) AudioWorklet `modal16.wasm` binary. -/
private def sampleGoodModal16Binary : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  -- Section 1 (Type): 1 func type `() -> i32`
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  -- Section 3 (Function): 1 func of type 0
  [0x03, 0x02, 0x01, 0x00] ++
  -- Section 5 (Memory): local 1-page (64 KiB) fixed memory
  [0x05, 0x04, 0x01, 0x01, 0x01, 0x01] ++
  -- Section 7 (Export): "memory" -> mem 0, "render" -> func 0
  [0x07, 0x13, 0x02,
    0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00,
    0x06, 0x72, 0x65, 0x6E, 0x64, 0x65, 0x72, 0x00, 0x00] ++
  -- Section 10 (Code): 1 body: 0 locals, `i32.const 0`, `end`
  [0x0A, 0x06, 0x01, 0x04, 0x00, 0x41, 0x00, 0x0B]

theorem witness_accept_deck_wasm_v2 :
    let d : DeckKernelDesc := {
      memDesc := goodMem64, tableDesc := goodTbl256, simLayout := canonicalEpoch2Layout,
      rawBytesLen := 16384, brotliBytesLen := 8192, modal16BytesLen := 512
    }
    let wAdd0 := encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wAdd1 := encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut0 := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut1 := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    d.wf = true ∧
    deckBinaryMatchesDesc sampleGoodDeckKernelBinary goodMem64 goodTbl256 = true ∧
    modal16BinaryValid sampleGoodModal16Binary = true ∧
    evalWtz3TapeSpec okRawCert [wAdd0, wOut0] 10#32 32#32 = some 42#32 ∧
    -- Verify `.storeOut ra=1` preserves `r0 = 10` (does NOT clobber `r0`!): 10 + 42 = 52
    evalWtz3TapeSpec okRawCert [wAdd1, wOut1, wAdd0, wOut0] 10#32 32#32 = some 52#32 ∧
    evalWtz3TapeSpec okRawCert [wOut0] 0x80000000#32 0#32 = some 0#32 := by
  decide

theorem witness_reject_deck_v2_bad_memory_or_table :
    let noExportsDeck :=
      [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
      [0x04, 0x07, 0x01, 0x70, 0x01, 0x80, 0x02, 0x80, 0x02] ++
      [0x05, 0x04, 0x01, 0x01, 0x40, 0x40]
    let zeroFuncDeckShell :=
      noExportsDeck ++
      [0x07, 0x10, 0x02,
        0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00,
        0x03, 0x74, 0x62, 0x6C, 0x01, 0x00]
    let noFuncExportModal16 :=
      [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
      [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
      [0x03, 0x02, 0x01, 0x00] ++
      [0x05, 0x04, 0x01, 0x01, 0x01, 0x01] ++
      [0x07, 0x0A, 0x01, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00] ++
      [0x0A, 0x06, 0x01, 0x04, 0x00, 0x41, 0x00, 0x0B]
    WasmMemoryDesc.valid { goodMem64 with initialPages := 16, maxPages := 16 } = false ∧
    WasmMemoryDesc.valid { goodMem64 with maxPages := 128 } = false ∧
    WasmMemoryDesc.valid { goodMem64 with shared := true } = false ∧
    WasmMemoryDesc.valid { goodMem64 with hasMemoryGrow := true } = false ∧
    WasmTableDesc.valid { goodTbl256 with size := 128 } = false ∧
    WasmTableDesc.valid { goodTbl256 with spellLruStart := 32 } = false ∧
    -- Empty 8-byte WASM header, export-stripped `deck.wasm`, & zero-func shell rejected!
    deckBinaryMatchesDesc [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] goodMem64 goodTbl256 = false ∧
    deckBinaryMatchesDesc noExportsDeck goodMem64 goodTbl256 = false ∧
    deckBinaryMatchesDesc zeroFuncDeckShell goodMem64 goodTbl256 = false ∧
    -- `deck.memory`-importing AOT module, 64-page `deck.wasm`, & unexported-func `modal16` rejected!
    modal16BinaryValid sampleGoodAotWasmBinary = false ∧
    modal16BinaryValid sampleGoodDeckKernelBinary = false ∧
    modal16BinaryValid noFuncExportModal16 = false := by
  decide

theorem witness_reject_deck_v2_stale_lru_or_oversize_wtz3 :
    let gens : Nat → UInt32 := fun s => if s == 64 then 2 else 0
    let wNop := encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    SpellHandle.validAccess gens { slot := 64, gen := 1 } = false ∧
    SpellHandle.validAccess gens { slot := 65, gen := 0 } = false ∧
    SpellHandle.validAccess gens { slot := 63, gen := 1 } = false ∧
    SpellHandle.validAccess gens { slot := 128, gen := 1 } = false ∧
    validWtz3SpellTape okRawCert [] = false ∧
    validWtz3SpellTape okRawCert (List.replicate 261 wNop) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold validWtz3SpellTape
  rw [List.length_replicate]
  have h : decide (261 ≤ maxWtz3SpellOps) = false := by decide
  rw [h]
  simp only [Bool.and_false, Bool.false_and]

theorem witness_reject_deck_v2_oversize_kernel :
    let base : DeckKernelDesc := {
      memDesc := goodMem64, tableDesc := goodTbl256, simLayout := canonicalEpoch2Layout,
      rawBytesLen := 16384, brotliBytesLen := 8192, modal16BytesLen := 512
    }
    DeckKernelDesc.wf { base with rawBytesLen := 81921 } = false ∧
    DeckKernelDesc.wf { base with brotliBytesLen := 36865 } = false ∧
    DeckKernelDesc.wf { base with modal16BytesLen := 1537 } = false := by
  decide

end Wrela.Spec.Epoch2.DeckWasm
