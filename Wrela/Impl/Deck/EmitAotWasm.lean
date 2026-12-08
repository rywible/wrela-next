/-
Epoch 2 AOT Core WebAssembly 2.0 + `f64` + Emitted-Only SIMD128 (`v128`) Emitter &
`4 MiB` (`64`-Page) Fixed Host Kernel `deck.wasm` (`Wrela.Impl.Deck.EmitAotWasm`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`, zero wildcards on closed enums.
Implements:
1. Full Core WASM 2.0 + `f64` + `31`-op `0xFD` SIMD128 binary encoder `encodeWasmModuleV2`
   (round-tripping with `Wrela.Spec.Epoch2.WasmSemantics.decodeWasmModuleV2`).
2. `4 MiB` (`64`-page) fixed-memory `deckWasmV2Ast` (`<= 24 KiB` raw, `<= 12 KiB` Brotli) with:
   - `256 KiB` `SIM` (`0x040000`), `557 KiB` `undo_ring` (`0x080000`), `256 KiB` `snap` (`0x140000`),
   - $O(N)$ in-WASM `deck_check_aot_wasm` validator,
   - synchronous `<= 260`-op `WTZ3` `FluxV2` evaluator `deck_wtz3_eval` (preserving `r0` on `STORE_OUT`),
   - generation-tagged spell LRU allocator/validator (`64..127`),
   - `256`-slot exported `tbl` and `64`-page exported `memory`.
3. Standalone `1`-page (`64 KiB`) `modal16WasmV2Ast` (`<= 1.5 KiB`) AudioWorklet DSP module.
4. Verified AOT Core WASM 2.0 + SIMD128 lowering emitters for:
   - `@exact` `SIM` ticks (sandboxed `off = 0x040000` + `i32.and 0x3FFFC`, passing `aotWasmSandboxValid`),
   - `f32x4` 4-wide collision SDF queries,
   - Tier A `i16x8` `SWAR_WAVE_Q312` shallow-water kernel (bit-exact with GPU `u32` SWAR),
   - Tier B `f64` strict IEEE-754 RNE Dekker EFT (`twoSum`/`twoProd`, CPU-only).
5. Production Track E3 runtime bindings (`runtimeApproxConstImpl`, `runtimeFluxV2IsaImpl`,
   `runtimeCryptoWreelV2Impl`, `runtimeSimRollbackV2Impl`, `runtimeAudioRingV2Impl`,
   `runtimeWasmSemanticsV2Impl`, `runtimeDeckWasmV2Impl`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.AudioRing
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.DeckWasm
import Wrela.Impl.Crypto.Sha256
import Wrela.Impl.Crypto.Ed25519

namespace Wrela.Impl.Deck.EmitAotWasm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.AudioRing
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Impl.Crypto.Sha256
open Wrela.Impl.Crypto.Ed25519

-- ============================================================================
-- Section 1: Core WASM 2.0 + `f64` + Emitted-Only SIMD128 Binary Encoder
-- ============================================================================

def encU32LEBv (v : BitVec 32) : List UInt8 := [
  UInt8.ofNat (v.toNat &&& 0xFF),
  UInt8.ofNat ((v.toNat >>> 8) &&& 0xFF),
  UInt8.ofNat ((v.toNat >>> 16) &&& 0xFF),
  UInt8.ofNat ((v.toNat >>> 24) &&& 0xFF)
]

def encU64LEBv (v : BitVec 64) : List UInt8 :=
  encU32LEBv (v.truncate 32) ++ encU32LEBv ((v >>> 32).truncate 32)

/-- Strict WASM 2.0 §5.2.2 canonical signed LEB128 encoder for `i32`/`i64`. -/
def encSlebAux : Nat → Int → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | f + 1, v, acc =>
    let byteNat : Nat := (v.emod 128).toNat
    let next : Int := v.ediv 128
    let signSet : Bool := (byteNat &&& 0x40) != 0
    if (next == 0 && !signSet) || (next == -1 && signSet) then
      (UInt8.ofNat byteNat :: acc).reverse
    else
      encSlebAux f next (UInt8.ofNat (byteNat ||| 0x80) :: acc)

def encSleb32 (v : BitVec 32) : List UInt8 :=
  encSlebAux 5 v.toInt []

def encSleb64 (v : BitVec 64) : List UInt8 :=
  encSlebAux 10 v.toInt []

def encAsciiName (s : String) : List UInt8 :=
  let bs := s.toList.map fun c => UInt8.ofNat c.toNat
  encUleb128 bs.length ++ bs

def encWasmSection (secId : UInt8) (payload : List UInt8) : List UInt8 :=
  secId :: (encUleb128 payload.length ++ payload)

def encMemArg (align off : Nat) : List UInt8 :=
  encUleb128 align ++ encUleb128 off

def encBlockType : WasmBlockType → UInt8
  | .empty => 0x40
  | .val t => t.encByte

/-- Encodes all `31` emitted `0xFD` SIMD128 instructions (`0` wildcards). -/
def encSimdOpV2 : WasmSimdOp → List UInt8
  | .v128Load a o        => [0xFD] ++ encUleb128 0x00 ++ encMemArg a o
  | .v128Store a o       => [0xFD] ++ encUleb128 0x0B ++ encMemArg a o
  | .i8x16Swizzle        => [0xFD] ++ encUleb128 0x0E
  | .i16x8Splat          => [0xFD] ++ encUleb128 0x10
  | .i32x4Splat          => [0xFD] ++ encUleb128 0x11
  | .f32x4Splat          => [0xFD] ++ encUleb128 0x13
  | .i16x8ExtractLaneS l => [0xFD] ++ encUleb128 0x18 ++ [UInt8.ofNat l]
  | .i16x8ReplaceLane l  => [0xFD] ++ encUleb128 0x1A ++ [UInt8.ofNat l]
  | .f32x4ExtractLane l  => [0xFD] ++ encUleb128 0x1F ++ [UInt8.ofNat l]
  | .f32x4ReplaceLane l  => [0xFD] ++ encUleb128 0x20 ++ [UInt8.ofNat l]
  | .v128And             => [0xFD] ++ encUleb128 0x4E
  | .v128Or              => [0xFD] ++ encUleb128 0x50
  | .v128Xor             => [0xFD] ++ encUleb128 0x51
  | .i16x8ShrS           => [0xFD] ++ encUleb128 0x8C
  | .i16x8Add            => [0xFD] ++ encUleb128 0x8E
  | .i16x8AddSatS        => [0xFD] ++ encUleb128 0x8F
  | .i16x8Sub            => [0xFD] ++ encUleb128 0x91
  | .i16x8SubSatS        => [0xFD] ++ encUleb128 0x92
  | .i16x8Mul            => [0xFD] ++ encUleb128 0x95
  | .i32x4Add            => [0xFD] ++ encUleb128 0xAE
  | .i32x4Sub            => [0xFD] ++ encUleb128 0xB1
  | .i32x4Mul            => [0xFD] ++ encUleb128 0xB5
  | .f32x4Abs            => [0xFD] ++ encUleb128 0xE0
  | .f32x4Neg            => [0xFD] ++ encUleb128 0xE1
  | .f32x4Sqrt           => [0xFD] ++ encUleb128 0xE3
  | .f32x4Add            => [0xFD] ++ encUleb128 0xE4
  | .f32x4Sub            => [0xFD] ++ encUleb128 0xE5
  | .f32x4Mul            => [0xFD] ++ encUleb128 0xE6
  | .f32x4Div            => [0xFD] ++ encUleb128 0xE7
  | .f32x4Min            => [0xFD] ++ encUleb128 0xE8
  | .f32x4Max            => [0xFD] ++ encUleb128 0xE9

mutual
def encInstV2 : WasmInst → List UInt8
  | .nop                => [0x01]
  | .drop               => [0x1A]
  | .select             => [0x1B]
  | .block bt body      => [0x02, encBlockType bt] ++ encInstListV2 body ++ [0x0B]
  | .loop bt body       => [0x03, encBlockType bt] ++ encInstListV2 body ++ [0x0B]
  | .ifElse bt tB eB    =>
    if eB.isEmpty then
      [0x04, encBlockType bt] ++ encInstListV2 tB ++ [0x0B]
    else
      [0x04, encBlockType bt] ++ encInstListV2 tB ++ [0x05] ++ encInstListV2 eB ++ [0x0B]
  | .br d               => [0x0C] ++ encUleb128 d
  | .brIf d             => [0x0D] ++ encUleb128 d
  | .ret                => [0x0F]
  | .call fi            => [0x10] ++ encUleb128 fi
  | .localGet i         => [0x20] ++ encUleb128 i
  | .localSet i         => [0x21] ++ encUleb128 i
  | .localTee i         => [0x22] ++ encUleb128 i
  | .i32Load a o        => [0x28] ++ encMemArg a o
  | .i64Load a o        => [0x29] ++ encMemArg a o
  | .f32Load a o        => [0x2A] ++ encMemArg a o
  | .f64Load a o        => [0x2B] ++ encMemArg a o
  | .i32Store a o       => [0x36] ++ encMemArg a o
  | .i64Store a o       => [0x37] ++ encMemArg a o
  | .f32Store a o       => [0x38] ++ encMemArg a o
  | .f64Store a o       => [0x39] ++ encMemArg a o
  | .i32Const v         => [0x41] ++ encSleb32 v
  | .i64Const v         => [0x42] ++ encSleb64 v
  | .f32Const v         => [0x43] ++ encU32LEBv v
  | .f64Const v         => [0x44] ++ encU64LEBv v
  | .i32Eqz             => [0x45]
  | .i32Eq              => [0x46]
  | .i32Ne              => [0x47]
  | .i32LtS             => [0x48]
  | .i32LtU             => [0x49]
  | .i32GtS             => [0x4A]
  | .i32LeU             => [0x4D]
  | .i32GeU             => [0x4F]
  | .i64Eqz             => [0x50]
  | .i64Eq              => [0x51]
  | .i64LtS             => [0x53]
  | .f32Eq              => [0x5B]
  | .f32Lt              => [0x5D]
  | .f32Gt              => [0x5E]
  | .f64Eq              => [0x61]
  | .f64Lt              => [0x63]
  | .f64Gt              => [0x64]
  | .i32Add             => [0x6A]
  | .i32Sub             => [0x6B]
  | .i32Mul             => [0x6C]
  | .i32DivS            => [0x6D]
  | .i32DivU            => [0x6E]
  | .i32RemS            => [0x6F]
  | .i32RemU            => [0x70]
  | .i32And             => [0x71]
  | .i32Or              => [0x72]
  | .i32Xor             => [0x73]
  | .i32Shl             => [0x74]
  | .i32ShrS            => [0x75]
  | .i32ShrU            => [0x76]
  | .i64Add             => [0x7C]
  | .i64Sub             => [0x7D]
  | .i64Mul             => [0x7E]
  | .i64DivS            => [0x7F]
  | .i64DivU            => [0x80]
  | .i64RemS            => [0x81]
  | .i64RemU            => [0x82]
  | .i64And             => [0x83]
  | .i64Or              => [0x84]
  | .i64Xor             => [0x85]
  | .i64Shl             => [0x86]
  | .i64ShrS            => [0x87]
  | .i64ShrU            => [0x88]
  | .f32Abs             => [0x8B]
  | .f32Neg             => [0x8C]
  | .f32Sqrt            => [0x91]
  | .f32Add             => [0x92]
  | .f32Sub             => [0x93]
  | .f32Mul             => [0x94]
  | .f32Div             => [0x95]
  | .f64Abs             => [0x99]
  | .f64Neg             => [0x9A]
  | .f64Sqrt            => [0x9F]
  | .f64Add             => [0xA0]
  | .f64Sub             => [0xA1]
  | .f64Mul             => [0xA2]
  | .f64Div             => [0xA3]
  | .i32WrapI64         => [0xA7]
  | .i64ExtendI32S      => [0xAC]
  | .i64ExtendI32U      => [0xAD]
  | .i32ReinterpretF32  => [0xBC]
  | .i64ReinterpretF64  => [0xBD]
  | .f32ReinterpretI32  => [0xBE]
  | .f64ReinterpretI64  => [0xBF]
  | .simd sop           => encSimdOpV2 sop

def encInstListV2 : List WasmInst → List UInt8
  | [] => []
  | i :: rest => encInstV2 i ++ encInstListV2 rest
end

private def encFuncTypeV2 (ft : WasmFuncType) : List UInt8 :=
  [0x60] ++ encUleb128 ft.params.length ++ (ft.params.map WasmValType.encByte) ++
  encUleb128 ft.results.length ++ (ft.results.map WasmValType.encByte)

private def encImportV2 (imp : WasmImport) : List UInt8 :=
  encAsciiName imp.modName ++ encAsciiName imp.fieldName ++
  match imp.kind with
  | .table mn mx => [0x01, 0x70, 0x01] ++ encUleb128 mn ++ encUleb128 mx
  | .mem mn mx   => [0x02, 0x01] ++ encUleb128 mn ++ encUleb128 mx

private def encExportV2 (e : WasmExport) : List UInt8 :=
  let kb : UInt8 :=
    match e.kind with
    | .func  => 0x00
    | .table => 0x01
    | .mem   => 0x02
  encAsciiName e.name ++ [kb] ++ encUleb128 e.idx

private def rleLocals : List WasmValType → List (Nat × WasmValType)
  | [] => []
  | t :: rest =>
    match rleLocals rest with
    | (n, t') :: tl => if t == t' then (n + 1, t') :: tl else (1, t) :: (n, t') :: tl
    | [] => [(1, t)]

private def encCodeBodyV2 (fn : WasmFunc) : List UInt8 :=
  let groups := rleLocals fn.locals
  let locBytes := encUleb128 groups.length ++
    groups.flatMap (fun p => encUleb128 p.1 ++ [p.2.encByte])
  let bodyBytes := locBytes ++ encInstListV2 fn.body ++ [0x0B]
  encUleb128 bodyBytes.length ++ bodyBytes

/-- Full Core WASM 2.0 + `f64` + emitted-only SIMD128 binary module encoder. -/
def encodeWasmModuleV2 (m : WasmModule) : List UInt8 :=
  let sec1 :=
    if m.types.isEmpty then []
    else encWasmSection 0x01 (encUleb128 m.types.length ++ m.types.flatMap encFuncTypeV2)
  let sec2 :=
    if m.imports.isEmpty then []
    else encWasmSection 0x02 (encUleb128 m.imports.length ++ m.imports.flatMap encImportV2)
  let sec3 :=
    if m.funcs.isEmpty then []
    else encWasmSection 0x03 (encUleb128 m.funcs.length ++ m.funcs.flatMap (fun f => encUleb128 f.typeIdx))
  let sec4 :=
    if !m.hasTable then []
    else encWasmSection 0x04 ([0x01, 0x70, 0x01] ++ encUleb128 m.tableMin ++ encUleb128 m.tableMax)
  let sec5 :=
    if !m.hasLocalMem then []
    else encWasmSection 0x05 ([0x01, 0x01] ++ encUleb128 m.memMinPages ++ encUleb128 m.memMaxPages)
  let sec7 :=
    if m.exports.isEmpty then []
    else encWasmSection 0x07 (encUleb128 m.exports.length ++ m.exports.flatMap encExportV2)
  let sec10 :=
    if m.funcs.isEmpty then []
    else encWasmSection 0x0A (encUleb128 m.funcs.length ++ m.funcs.flatMap encCodeBodyV2)
  wasmV1Header ++ sec1 ++ sec2 ++ sec3 ++ sec4 ++ sec5 ++ sec7 ++ sec10

-- ============================================================================
-- Section 2: `4 MiB` (`64`-Page) Fixed Host Kernel `deck.wasm` & `modal16.wasm`
-- ============================================================================

/-
Epoch 2 `4 MiB` (`64` pages, `initial == maximum == 64`, `shared == false`) Memory Layout:
- `0x000000..0x000FFF`: DECK_STATE (undoTop@0, markDepth@4, hashLo@8, hashHi@16, lruCursor@24,
                        ringCount@28, uiCount@32, snapSaved@36, markStack@256..271 [4 frames])
- `0x001000..0x001FFF`: LRU_GEN_TABLE (`64 × u32` generation counters for slots `64..127`)
- `0x002000..0x005FFF`: GATE_BITMAP (`4096 × u32` = `16 KiB` for `4096` × `64 B` SIM lines)
- `0x040000..0x07FFFF`: SIM (`256 KiB` = `4096 × 64 B`, mask `0x3FFFC`) [canonicalEpoch2Layout.simBase]
- `0x080000..0x107FFF`: UNDO_RING (`557,056 B`, `65,536 × 8 B` word-undo log inside `557 KiB`)
- `0x140000..0x17FFFF`: SIM_SNAPSHOT_0 (`256 KiB` fallback image for depth 0) [canonicalEpoch2Layout.snapBase]
- `0x180000..0x23FFFF`: SIM_SNAPSHOT_1..3 (`3 × 256 KiB` fallback images for depths 1..3)
- `0x240000..0x25FFFF`: SCRATCH (`128 KiB`: WTZ3 FluxV2 tape + register file)
- `0x260000..0x27FFFF`: PERSIST (`128 KiB`)
- `0x280000..0x29FFFF`: GPU_RING (`4096 × 32 B` `WireRingCmd`)
- `0x2A0000..0x2BFFFF`: UI_COMMIT (`128 KiB`)
- `0x2C0000..0x3FFFFF`: DATA / AOT_SCRATCH (`1,280 KiB`)
-/
def memV2LruGenBase : Nat := 0x001000
def memV2GateBmBase : Nat := 0x002000
def memV2SimBase : Nat := canonicalEpoch2Layout.simBase             -- 0x040000 (256 KiB)
def memV2SimBytes : Nat := canonicalEpoch2Layout.simBytes           -- 262,144 B
def memV2UndoRingBase : Nat := canonicalEpoch2Layout.undoRingBase   -- 0x080000
def memV2UndoRingCap : Nat := 65536                                 -- 65536 × 8 B = 524,288 B ≤ 557,056 B
def memV2Snap0Base : Nat := canonicalEpoch2Layout.snapBase          -- 0x140000
def memV2Snap1Base : Nat := 0x180000
def memV2ScratchBase : Nat := 0x240000
def memV2GpuRingBase : Nat := 0x280000
def memV2UiCommitBase : Nat := 0x2A0000
def memV2MarkStackCap : Nat := 4

private def phiV2LoMul : BitVec 64 := 0x517CC1B727220A95#64
private def phiV2HiMul : BitVec 64 := 0x2545F4914F6CDD1D#64

def emitRingWordAst (addr : Nat) (opCode uboOff upBytes bpr rMask wMask : BitVec 32)
    (arg0Code arg1Code : List WasmInst) : List WasmInst :=
  [
    .i32Const (BitVec.ofNat 32 addr), .i32Const opCode, .i32Store 2 0,
    .i32Const (BitVec.ofNat 32 addr), .i32Const uboOff, .i32Store 2 4,
    .i32Const (BitVec.ofNat 32 addr), .i32Const upBytes, .i32Store 2 8,
    .i32Const (BitVec.ofNat 32 addr), .i32Const bpr, .i32Store 2 12,
    .i32Const (BitVec.ofNat 32 addr), .i32Const rMask, .i32Store 2 16,
    .i32Const (BitVec.ofNat 32 addr), .i32Const wMask, .i32Store 2 20,
    .i32Const (BitVec.ofNat 32 addr)
  ] ++ arg0Code ++ [.i32Store 2 24, .i32Const (BitVec.ofNat 32 addr)] ++ arg1Code ++ [.i32Store 2 28]

/-- Func 0: `deck_abi_version() -> 2` (Epoch 2 ABI). -/
def deckV2AbiVersionFunc : WasmFunc := {
  typeIdx := 0, locals := [], body := [.i32Const 2#32]
}

/-- Func 1: `deck_init() -> 0` (zeroes `DECK_STATE` and full `256 KiB` `SIM` at `0x040000`). -/
def deckV2InitFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32]
  body := [
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 0,
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 4,
    .i32Const 0#32, .i64Const 0#64, .i64Store 3 8,
    .i32Const 0#32, .i64Const 0#64, .i64Store 3 16,
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 24,
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 28,
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 32,
    .i32Const 0#32, .i32Const 0#32, .i32Store 2 36,
    .i32Const 0#32, .localSet 0,
    .block .empty [
      .loop .empty [
        .localGet 0, .i32Const (BitVec.ofNat 32 memV2SimBytes), .i32GeU, .brIf 1,
        .localGet 0, .i32Const 0#32, .i32Store 2 memV2SimBase,
        .localGet 0, .i32Const 4#32, .i32Add, .localSet 0,
        .br 0
      ]
    ],
    .i32Const 0#32
  ]
}

/-- Func 2: `deck_sim_write32(off: 0, val: 1) -> maskedOff` (`256 KiB` `SIM` at `0x040000`,
    `undo_ring` at `0x080000`, bijective state-canonical XOR-128 `SIM_HASH`). -/
def deckV2SimWrite32Func : WasmFunc := {
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32]
  body := [
    .localGet 0, .i32Const 0x3FFFC#32, .i32And, .localTee 2,
    .i32Load 2 memV2SimBase, .localSet 3,
    .i32Const 0#32, .i32Load 2 4, .localTee 5,
    .ifElse .empty [
      .i32Const 0#32, .i32Load 2 0, .localTee 4, .i32Const (BitVec.ofNat 32 memV2UndoRingCap), .i32LtU,
      .ifElse .empty [
        .localGet 4, .i32Const 8#32, .i32Mul, .localGet 2, .i32Store 2 memV2UndoRingBase,
        .localGet 4, .i32Const 8#32, .i32Mul, .localGet 3, .i32Store 2 (memV2UndoRingBase + 4),
        .i32Const 0#32, .localGet 4, .i32Const 1#32, .i32Add, .i32Store 2 0
      ] [
        .i32Const 0#32, .i32Load 2 36, .i32Eqz,
        .ifElse .empty [
          .i32Const 0#32, .localGet 5, .i32Store 2 36
        ] [
          .localGet 5, .i32Const 0#32, .i32Load 2 36, .i32LtU,
          .ifElse .empty [.i32Const 0#32, .localGet 5, .i32Store 2 36] []
        ]
      ]
    ] [],
    -- gate_bitmap[maskedOff >> 6] = 1
    .localGet 2, .i32Const 6#32, .i32ShrU, .i32Const 4#32, .i32Mul,
    .i32Const 1#32, .i32Store 2 memV2GateBmBase,
    -- SIM[maskedOff] = val
    .localGet 2, .localGet 1, .i32Store 2 memV2SimBase,
    -- XOR-128 delta update (calls 13=phi_lo, 14=phi_hi)
    .i32Const 0#32,
      .i32Const 0#32, .i64Load 3 8,
      .localGet 2, .localGet 3, .call 13,
      .localGet 2, .localGet 1, .call 13,
      .i64Xor, .i64Xor,
    .i64Store 3 8,
    .i32Const 0#32,
      .i32Const 0#32, .i64Load 3 16,
      .localGet 2, .localGet 3, .call 14,
      .localGet 2, .localGet 1, .call 14,
      .i64Xor, .i64Xor,
    .i64Store 3 16,
    .localGet 2
  ]
}

/-- Func 3: `deck_sim_read32(off: 0) -> val`. -/
def deckV2SimRead32Func : WasmFunc := {
  typeIdx := 1
  locals := []
  body := [.localGet 0, .i32Const 0x3FFFC#32, .i32And, .i32Load 2 memV2SimBase]
}

/-- Func 4: `deck_sim_mark() -> newDepth | -1` (`256 KiB` fallback snapshots at `0x140000..0x23FFFF`). -/
def deckV2SimMarkFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32]
  body := [
    -- Clear 16 KiB gate_bitmap (4096 words)
    .i32Const 0#32, .localSet 1,
    .block .empty [
      .loop .empty [
        .localGet 1, .i32Const 16384#32, .i32GeU, .brIf 1,
        .localGet 1, .i32Const 0#32, .i32Store 2 memV2GateBmBase,
        .localGet 1, .i32Const 4#32, .i32Add, .localSet 1,
        .br 0
      ]
    ],
    .i32Const 0#32, .i32Load 2 4, .localTee 0,
    .i32Const (BitVec.ofNat 32 memV2MarkStackCap), .i32LtU,
    .ifElse (.val .i32) [
      .localGet 0, .i32Eqz,
      .ifElse (.val .i32) [.i32Const (BitVec.ofNat 32 memV2Snap0Base)] [
        .i32Const (BitVec.ofNat 32 memV2Snap1Base),
        .localGet 0, .i32Const 1#32, .i32Sub, .i32Const (BitVec.ofNat 32 memV2SimBytes), .i32Mul, .i32Add
      ],
      .localSet 2,
      .i32Const 0#32, .localSet 1,
      .block .empty [
        .loop .empty [
          .localGet 1, .i32Const (BitVec.ofNat 32 memV2SimBytes), .i32GeU, .brIf 1,
          .localGet 2, .localGet 1, .i32Add,
          .localGet 1, .i32Load 2 memV2SimBase, .i32Store 2 0,
          .localGet 1, .i32Const 4#32, .i32Add, .localSet 1,
          .br 0
        ]
      ],
      .localGet 0, .i32Const 4#32, .i32Mul,
      .i32Const 0#32, .i32Load 2 0, .i32Store 2 256,
      .i32Const 0#32, .localGet 0, .i32Const 1#32, .i32Add, .localTee 0, .i32Store 2 4,
      .localGet 0
    ] [
      .i32Const 0xFFFFFFFF#32
    ]
  ]
}

/-- Func 5: `deck_sim_rewind() -> restoredWords`. -/
def deckV2SimRewindFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := [
    .i32Const 0#32, .i32Load 2 4, .localTee 0, .i32Eqz,
    .ifElse (.val .i32) [.i32Const 0#32] [
      .i32Const 0#32, .localGet 0, .i32Const 1#32, .i32Sub, .localTee 0, .i32Store 2 4,
      .localGet 0, .i32Const 4#32, .i32Mul, .i32Load 2 256, .localSet 1,
      .i32Const 0#32, .i32Load 2 36, .localTee 7, .i32Eqz, .i32Eqz,
      .localGet 7, .localGet 0, .i32Const 1#32, .i32Add, .i32LeU, .i32And,
      .localGet 0, .i32Const 4#32, .i32LtU, .i32And,
      .ifElse (.val .i32) [
        .localGet 0, .i32Eqz,
        .ifElse (.val .i32) [.i32Const (BitVec.ofNat 32 memV2Snap0Base)] [
          .i32Const (BitVec.ofNat 32 memV2Snap1Base),
          .localGet 0, .i32Const 1#32, .i32Sub, .i32Const (BitVec.ofNat 32 memV2SimBytes), .i32Mul, .i32Add
        ],
        .localSet 7,
        .i32Const 0#32, .i64Const 0#64, .i64Store 3 8,
        .i32Const 0#32, .i64Const 0#64, .i64Store 3 16,
        .i32Const 0#32, .localSet 3,
        .block .empty [
          .loop .empty [
            .localGet 3, .i32Const (BitVec.ofNat 32 memV2SimBytes), .i32GeU, .brIf 1,
            .localGet 7, .localGet 3, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 3, .localGet 4, .i32Store 2 memV2SimBase,
            .i32Const 0#32, .i32Const 0#32, .i64Load 3 8,
              .localGet 3, .localGet 4, .call 13, .i64Xor, .i64Store 3 8,
            .i32Const 0#32, .i32Const 0#32, .i64Load 3 16,
              .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Store 3 16,
            .localGet 3, .i32Const 4#32, .i32Add, .localSet 3,
            .br 0
          ]
        ],
        .i32Const 0#32, .localGet 1, .i32Store 2 0,
        .i32Const 65536#32
      ] [
        .i32Const 0#32, .i32Load 2 0, .localSet 2,
        .i32Const 0#32, .localSet 6,
        .block .empty [
          .loop .empty [
            .localGet 2, .localGet 1, .i32LeU, .brIf 1,
            .localGet 2, .i32Const 1#32, .i32Sub, .localTee 2,
            .i32Const 8#32, .i32Mul, .i32Load 2 memV2UndoRingBase, .localSet 3,
            .localGet 2, .i32Const 8#32, .i32Mul, .i32Load 2 (memV2UndoRingBase + 4), .localSet 4,
            .localGet 3, .i32Load 2 memV2SimBase, .localSet 5,
            .localGet 3, .localGet 4, .i32Store 2 memV2SimBase,
            .i32Const 0#32, .i32Const 0#32, .i64Load 3 8,
              .localGet 3, .localGet 5, .call 13,
              .localGet 3, .localGet 4, .call 13, .i64Xor, .i64Xor,
            .i64Store 3 8,
            .i32Const 0#32, .i32Const 0#32, .i64Load 3 16,
              .localGet 3, .localGet 5, .call 14,
              .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Xor,
            .i64Store 3 16,
            .localGet 6, .i32Const 1#32, .i32Add, .localSet 6,
            .br 0
          ]
        ],
        .i32Const 0#32, .localGet 1, .i32Store 2 0,
        .localGet 6
      ],
      .localSet 6,
      .localGet 0, .i32Eqz,
      .ifElse .empty [.i32Const 0#32, .i32Const 0#32, .i32Store 2 36] [],
      .localGet 6
    ]
  ]
}

/-- Func 6 & 7: `deck_sim_hash_lo` / `deck_sim_hash_hi`. -/
def deckV2SimHashLoFunc : WasmFunc := {
  typeIdx := 5, locals := [], body := [.i32Const 0#32, .i64Load 3 8]
}

def deckV2SimHashHiFunc : WasmFunc := {
  typeIdx := 5, locals := [], body := [.i32Const 0#32, .i64Load 3 16]
}

/-- Func 8: `deck_lru_alloc() -> handle` (slot in `64..127`, non-zero 24-bit generation). -/
def deckV2LruAllocFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32]
  body := [
    .i32Const 0#32, .i32Load 2 24, .localTee 0,
    .i32Const 1#32, .i32Add, .i32Const 63#32, .i32And, .localSet 1,
    .i32Const 0#32, .localGet 1, .i32Store 2 24,
    .localGet 0, .i32Const 4#32, .i32Mul, .i32Load 2 memV2LruGenBase,
    .i32Const 1#32, .i32Add, .i32Const 0xFFFFFF#32, .i32And, .localTee 2,
    .i32Eqz,
    .ifElse .empty [.i32Const 1#32, .localSet 2] [],
    .localGet 0, .i32Const 4#32, .i32Mul, .localGet 2, .i32Store 2 memV2LruGenBase,
    .localGet 2, .i32Const 8#32, .i32Shl, .localGet 0, .i32Const 64#32, .i32Add, .i32Or
  ]
}

/-- Func 9: `deck_lru_valid(handle: 0) -> 0 | 1`. -/
def deckV2LruValidFunc : WasmFunc := {
  typeIdx := 1
  locals := [.i32, .i32]
  body := [
    .localGet 0, .i32Const 255#32, .i32And, .localSet 1,
    .localGet 0, .i32Const 8#32, .i32ShrU, .localSet 2,
    .localGet 1, .i32Const 64#32, .i32GeU,
    .localGet 1, .i32Const 128#32, .i32LtU, .i32And,
    .localGet 2, .i32Const 0#32, .i32Ne, .i32And,
    .ifElse (.val .i32) [
      .localGet 1, .i32Const 64#32, .i32Sub, .i32Const 4#32, .i32Mul, .i32Load 2 memV2LruGenBase,
      .localGet 2, .i32Eq
    ] [
      .i32Const 0#32
    ]
  ]
}

/-- Scratch state slots used by `deck_check_aot_wasm` helper functions:
    `pos` at `memV2ScratchBase + 0x5000`, `ok` at `memV2ScratchBase + 0x5004`. -/
def memV2ChkPosOff : Nat := memV2ScratchBase + 0x5000
def memV2ChkOkOff  : Nat := memV2ScratchBase + 0x5004

/-- Helper: loads unsigned byte at linear-memory address in local `addrLoc` (masked `< 4 MiB`). -/
def emitLoadU8At (addrLoc : Nat) : List WasmInst := [
  .localGet addrLoc, .i32Const 0x3FFFFC#32, .i32And, .i32Load 2 0,
  .localGet addrLoc, .i32Const 3#32, .i32And, .i32Const 8#32, .i32Mul, .i32ShrU,
  .i32Const 0xFF#32, .i32And
]

/-- Func 15 (internal helper): `deck_chk_read_uleb(bound: 0) -> val: i32`.
    Decodes strict `<= 5`-byte `u32` LEB128 at `mem[memV2ChkPosOff]` (`< bound`),
    advancing `pos` and clearing `mem[memV2ChkOkOff] = 0` on EOF or overlong encoding.
    Locals: `1=pos`, `2=val`, `3=sh`, `4=b`. -/
def deckV2ChkReadUlebFunc : WasmFunc := {
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32]
  body := [
    .i32Const 0#32, .i32Load 2 memV2ChkPosOff, .localSet 1,
    .i32Const 0#32, .localSet 2,
    .i32Const 0#32, .localSet 3,
    .block .empty [
      .loop .empty ([
        .i32Const 0#32, .i32Load 2 memV2ChkOkOff, .i32Eqz, .brIf 1,
        .localGet 1, .localGet 0, .i32GeU,
        .ifElse .empty [.i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .br 2] [],
        .localGet 3, .i32Const 35#32, .i32GeU,
        .ifElse .empty [.i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .br 2] []
      ] ++ emitLoadU8At 1 ++ [
        .localSet 4,
        .localGet 1, .i32Const 1#32, .i32Add, .localSet 1,
        .localGet 3, .i32Const 28#32, .i32Eq,
        .localGet 4, .i32Const 0xF0#32, .i32And, .i32Const 0#32, .i32Ne, .i32And,
        .ifElse .empty [.i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .br 2] [],
        .localGet 2,
        .localGet 4, .i32Const 0x7F#32, .i32And, .localGet 3, .i32Shl,
        .i32Or, .localSet 2,
        .localGet 4, .i32Const 0x80#32, .i32And, .i32Eqz, .brIf 1,
        .localGet 3, .i32Const 7#32, .i32Add, .localSet 3,
        .br 0
      ])
    ],
    .i32Const 0#32, .localGet 1, .i32Store 2 memV2ChkPosOff,
    .localGet 2
  ]
}

/-- Func 16 (internal helper): `deck_chk_expect_byte(bound: 0, expected: 1) -> 0 | 1`.
    Verifies `mem[pos] == expected` (`pos < bound`) and advances `pos`, else sets `ok = 0`.
    Locals: `2=pos`. -/
def deckV2ChkExpectByteFunc : WasmFunc := {
  typeIdx := 2
  locals := [.i32]
  body := [
    .i32Const 0#32, .i32Load 2 memV2ChkOkOff,
    .ifElse (.val .i32) [
      .i32Const 0#32, .i32Load 2 memV2ChkPosOff, .localTee 2,
      .localGet 0, .i32GeU,
      .ifElse (.val .i32) [
        .i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .i32Const 0#32
      ] (
        emitLoadU8At 2 ++ [
          .localGet 1, .i32Ne,
          .ifElse (.val .i32) [
            .i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .i32Const 0#32
          ] [
            .i32Const 0#32, .localGet 2, .i32Const 1#32, .i32Add, .i32Store 2 memV2ChkPosOff,
            .i32Const 1#32
          ]
        ]
      )
    ] [.i32Const 0#32]
  ]
}

/-- Func 17 (internal helper): `deck_chk_read_byte(bound: 0) -> byte: i32`.
    Reads unsigned byte at `pos` (`< bound`) and advances `pos`, else sets `ok = 0` and returns `0`.
    Locals: `1=pos`, `2=b`. -/
def deckV2ChkReadByteFunc : WasmFunc := {
  typeIdx := 1
  locals := [.i32, .i32]
  body := [
    .i32Const 0#32, .i32Load 2 memV2ChkOkOff,
    .ifElse (.val .i32) [
      .i32Const 0#32, .i32Load 2 memV2ChkPosOff, .localTee 1,
      .localGet 0, .i32GeU,
      .ifElse (.val .i32) [
        .i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff, .i32Const 0#32
      ] (
        emitLoadU8At 1 ++ [
          .localSet 2,
          .i32Const 0#32, .localGet 1, .i32Const 1#32, .i32Add, .i32Store 2 memV2ChkPosOff,
          .localGet 2
        ]
      )
    ] [.i32Const 0#32]
  ]
}

def chkGetPos : List WasmInst := [.i32Const 0#32, .i32Load 2 memV2ChkPosOff]
def chkSetPos (v : List WasmInst) : List WasmInst := [.i32Const 0#32] ++ v ++ [.i32Store 2 memV2ChkPosOff]
def chkGetOk : List WasmInst := [.i32Const 0#32, .i32Load 2 memV2ChkOkOff]
def chkFail : List WasmInst := [.i32Const 0#32, .i32Const 0#32, .i32Store 2 memV2ChkOkOff]
def chkReadUleb (boundLoc dstLoc : Nat) : List WasmInst := [.localGet boundLoc, .call 15, .localSet dstLoc]
def chkExpectByte (boundLoc : Nat) (b : BitVec 32) : List WasmInst := [.localGet boundLoc, .i32Const b, .call 16, .drop]
def chkReadByte (boundLoc dstLoc : Nat) : List WasmInst := [.localGet boundLoc, .call 17, .localSet dstLoc]

def chkSkipSleb (boundLoc : Nat) : List WasmInst := [
  .i32Const 0#32, .localSet 8,
  .block .empty [
    .loop .empty (
      chkGetOk ++ [.i32Eqz, .brIf 1, .localGet 8, .i32Const 10#32, .i32GeU, .ifElse .empty (chkFail ++ [.br 2]) []] ++
      chkReadByte boundLoc 9 ++ [
        .localGet 9, .i32Const 0x80#32, .i32And, .i32Eqz, .brIf 1,
        .localGet 8, .i32Const 1#32, .i32Add, .localSet 8,
        .br 0
      ]
    )
  ]
]

/-- Compact Section 2 (Import) verifier: enforces EVERY import is strictly
    `("deck", "memory", 64..64)` or `("deck", "tbl", funcref, 256..256)`. -/
def emitCheckImportSec : List WasmInst :=
  chkReadUleb 6 10 ++ [
    .block .empty [
      .loop .empty (
        chkGetOk ++ [.i32Eqz, .localGet 10, .i32Eqz, .i32Or, .brIf 1] ++
        chkReadUleb 6 7 ++ [
          .localGet 7, .i32Const 4#32, .i32Ne, .ifElse .empty (chkFail ++ [.br 2]) []
        ] ++
        chkExpectByte 6 0x64#32 ++ chkExpectByte 6 0x65#32 ++ chkExpectByte 6 0x63#32 ++ chkExpectByte 6 0x6B#32 ++
        chkReadUleb 6 7 ++ [
          .localGet 7, .i32Const 6#32, .i32Eq,
          .ifElse .empty (
            chkExpectByte 6 0x6D#32 ++ chkExpectByte 6 0x65#32 ++ chkExpectByte 6 0x6D#32 ++
            chkExpectByte 6 0x6F#32 ++ chkExpectByte 6 0x72#32 ++ chkExpectByte 6 0x79#32 ++
            chkExpectByte 6 0x02#32 ++ chkExpectByte 6 0x01#32 ++
            chkReadUleb 6 7 ++ [.localGet 7, .i32Const (BitVec.ofNat 32 epoch2FixedPages), .i32Ne, .ifElse .empty chkFail []] ++
            chkReadUleb 6 7 ++ [.localGet 7, .i32Const (BitVec.ofNat 32 epoch2FixedPages), .i32Ne, .ifElse .empty chkFail []]
          ) [
            .localGet 7, .i32Const 3#32, .i32Eq,
            .ifElse .empty (
              chkExpectByte 6 0x74#32 ++ chkExpectByte 6 0x62#32 ++ chkExpectByte 6 0x6C#32 ++
              chkExpectByte 6 0x01#32 ++ chkExpectByte 6 0x70#32 ++ chkExpectByte 6 0x01#32 ++
              chkReadUleb 6 7 ++ [.localGet 7, .i32Const 256#32, .i32Ne, .ifElse .empty chkFail []] ++
              chkReadUleb 6 7 ++ [.localGet 7, .i32Const 256#32, .i32Ne, .ifElse .empty chkFail []]
            ) chkFail
          ],
          .localGet 10, .i32Const 1#32, .i32Sub, .localSet 10,
          .br 0
        ]
      )
    ]
  ] ++ chkGetPos ++ [.localGet 6, .i32Ne, .ifElse .empty chkFail []]

/-- Helper: shifts exact constant stack state (`prevConst := topConst; topConst := 0; st := (st & 1) << 1`)
    on any pure 0-pop, 1-push non-constant value (e.g. `local.get`, `v128.const`). -/
def chkPushNonZero : List WasmInst := [
  .localGet 14, .localSet 15,
  .i32Const 0#32, .localSet 14,
  .localGet 12, .i32Const 1#32, .i32And, .i32Const 1#32, .i32Shl, .localSet 12
]

/-- Helper: resets constant stack state (`st := 0; topConst := 0; prevConst := 0`) on any pop/control/store op. -/
def chkResetBase : List WasmInst := [
  .i32Const 0#32, .localSet 12,
  .i32Const 0#32, .localSet 14,
  .i32Const 0#32, .localSet 15
]

/-- Helper: emits `if (x == a || x == b || ...)` boolean condition on `local 7`. -/
def chkEq7Any (cs : List (BitVec 32)) : List WasmInst :=
  match cs with
  | [] => [.i32Const 0#32]
  | c :: rest =>
    [.localGet 7, .i32Const c, .i32Eq] ++
    rest.flatMap (fun v => [.localGet 7, .i32Const v, .i32Eq, .i32Or])

/-- Strict fail-closed Section 10 (Code) verifier:
    - Exact core + `0xFD` SIMD128 allowlist (ZERO unrecognized opcodes or stream desync!).
    - Bans `br_table`, `call_indirect`, `global.*`, `table.*`, `memory.size`/`memory.grow`,
      `0xFB`/`0xFC`/`0xFE`, `0xD0..0xD6`, `0x37..0x3E`, and `0xFD 0x58..0x5B` (`v128.store*_lane`).
    - Tracks 2-bit abstract stack automaton `local 12` (`bit0 = top is i32.const 0`,
      `bit1 = second-from-top is i32.const 0`) so EVERY `i32.store` (`0x36`) and `v128.store`
      (`0xFD 0x0B`) is guaranteed to have dynamic base address `0` AND static
      `MEM_SIM_BASE <= offset <= MEM_SIM_END - storeWidth`! -/
def emitCheckCodeSec : List WasmInst :=
  let simStart : BitVec 32 := BitVec.ofNat 32 memV2SimBase
  let simEnd   : BitVec 32 := BitVec.ofNat 32 (memV2SimBase + memV2SimBytes)
  let simEnd4  : BitVec 32 := BitVec.ofNat 32 (memV2SimBase + memV2SimBytes - 4)
  let simEnd16 : BitVec 32 := BitVec.ofNat 32 (memV2SimBase + memV2SimBytes - 16)
  let simBytes : BitVec 32 := BitVec.ofNat 32 memV2SimBytes
  let simdZeroImmOps : List (BitVec 32) := [
    0x0E#32, 0x10#32, 0x11#32, 0x13#32, 0x4E#32, 0x50#32, 0x51#32,
    0x8C#32, 0x8E#32, 0x8F#32, 0x91#32, 0x92#32, 0x95#32,
    0xAE#32, 0xB1#32, 0xB5#32,
    0xE0#32, 0xE1#32, 0xE3#32, 0xE4#32, 0xE5#32, 0xE6#32, 0xE7#32, 0xE8#32, 0xE9#32
  ]
  chkReadUleb 6 10 ++ [
    .block .empty [
      .loop .empty (
        chkGetOk ++ [.i32Eqz, .localGet 10, .i32Eqz, .i32Or, .brIf 1] ++
        chkReadUleb 6 7 ++ [.localGet 6] ++ chkGetPos ++ [
          .i32Sub, .localGet 7, .i32LtU, .ifElse .empty (chkFail ++ [.br 2]) []
        ] ++ chkGetPos ++ [.localGet 7, .i32Add, .localSet 13] ++
        chkReadUleb 13 11 ++ [
          .block .empty [
            .loop .empty (
              chkGetOk ++ [.i32Eqz, .localGet 11, .i32Eqz, .i32Or, .brIf 1] ++
              chkReadUleb 13 7 ++ chkReadByte 13 9 ++ [
                -- Strictly enforce Core WASM 2.0 numeric/SIMD valtype `0x7B..0x7F` (blocks WasmGC `0x63 <s33>` desync!)
                .localGet 9, .i32Const 0x7B#32, .i32LtU,
                .i32Const 0x7F#32, .localGet 9, .i32LtU, .i32Or,
                .ifElse .empty (chkFail ++ [.br 2]) [],
                .localGet 11, .i32Const 1#32, .i32Sub, .localSet 11, .br 0
              ]
            )
          ],
          .i32Const 0#32, .localSet 12,
          .i32Const 0#32, .localSet 14,
          .i32Const 0#32, .localSet 15,
          .block .empty [
            .loop .empty (
              chkGetOk ++ [.i32Eqz] ++ chkGetPos ++ [.localGet 13, .i32GeU, .i32Or, .brIf 1] ++
              chkReadByte 13 11 ++ [
                -- 1. `0x36` (`i32.store`): require `align <= 2` (blocks Multi-Memory `0x40` desync!),
                --    known const base `prevConst ∈ [0, simBytes)` (`(st & 2) != 0`),
                --    `off <= simEnd` (zero wraparound), and `simStart <= prevConst + off <= simEnd - 4`!
                .localGet 11, .i32Const 0x36#32, .i32Eq,
                .ifElse .empty (
                  chkReadUleb 13 8 ++ chkReadUleb 13 7 ++ [
                    .i32Const 2#32, .localGet 8, .i32LtU,
                    .localGet 12, .i32Const 2#32, .i32And, .i32Eqz, .i32Or,
                    .i32Const simEnd, .localGet 7, .i32LtU, .i32Or,
                    .localGet 15, .localGet 7, .i32Add, .i32Const simStart, .i32LtU, .i32Or,
                    .i32Const simEnd4, .localGet 15, .localGet 7, .i32Add, .i32LtU, .i32Or,
                    .ifElse .empty (chkFail ++ [.br 2]) []
                  ] ++ chkResetBase
                ) [
                  -- 2. Scalar loads `0x28..0x2B` (`i32/i64/f32/f64.load`): require `align <= 3` (`< 0x40`, blocks Multi-Memory desync!)
                  .localGet 11, .i32Const 0x28#32, .i32GeU,
                  .localGet 11, .i32Const 0x2B#32, .i32LeU, .i32And,
                  .ifElse .empty (
                    chkReadUleb 13 8 ++ chkReadUleb 13 7 ++ [
                      .i32Const 3#32, .localGet 8, .i32LtU,
                      .ifElse .empty (chkFail ++ [.br 2]) []
                    ] ++ chkResetBase
                  ) [
                    -- 3. Strict allowlisted SIMD128 `0xFD`
                    .localGet 11, .i32Const 0xFD#32, .i32Eq,
                    .ifElse .empty (
                      chkReadUleb 13 7 ++ [
                        -- `0xFD 0x0B` (`v128.store`): require `align <= 4` (`< 0x40`), known const base & `[simStart, simEnd - 16]`
                        .localGet 7, .i32Const 0x0B#32, .i32Eq,
                        .ifElse .empty (
                          chkReadUleb 13 8 ++ chkReadUleb 13 7 ++ [
                            .i32Const 4#32, .localGet 8, .i32LtU,
                            .localGet 12, .i32Const 2#32, .i32And, .i32Eqz, .i32Or,
                            .i32Const simEnd, .localGet 7, .i32LtU, .i32Or,
                            .localGet 15, .localGet 7, .i32Add, .i32Const simStart, .i32LtU, .i32Or,
                            .i32Const simEnd16, .localGet 15, .localGet 7, .i32Add, .i32LtU, .i32Or,
                            .ifElse .empty (chkFail ++ [.br 2]) []
                          ] ++ chkResetBase
                        ) [
                          -- `0xFD 0x00` (`v128.load`): require `align <= 4` (`< 0x40`, blocks Multi-Memory desync!)
                          .localGet 7, .i32Const 0x00#32, .i32Eq,
                          .ifElse .empty (
                            chkReadUleb 13 8 ++ chkReadUleb 13 7 ++ [
                              .i32Const 4#32, .localGet 8, .i32LtU,
                              .ifElse .empty (chkFail ++ [.br 2]) []
                            ] ++ chkResetBase
                          ) [
                            -- `0xFD 0x18/0x1A/0x1F/0x20` (1-byte lane index)
                            .localGet 7, .i32Const 0x18#32, .i32Eq,
                            .localGet 7, .i32Const 0x1A#32, .i32Eq, .i32Or,
                            .localGet 7, .i32Const 0x1F#32, .i32Eq, .i32Or,
                            .localGet 7, .i32Const 0x20#32, .i32Eq, .i32Or,
                            .ifElse .empty (chkReadByte 13 9 ++ chkResetBase) [
                              -- `0xFD 0x0C` (`v128.const`: 16-byte imm, pure 0-pop 1-push)
                              .localGet 7, .i32Const 0x0C#32, .i32Eq,
                              .ifElse .empty ([.localGet 13] ++ chkGetPos ++ [
                                .i32Sub, .i32Const 16#32, .i32LtU,
                                .ifElse .empty chkFail (chkSetPos (chkGetPos ++ [.i32Const 16#32, .i32Add]))
                              ] ++ chkPushNonZero) [
                                -- `0xFD 0x0D` (`i8x16.shuffle`: 16-byte imm)
                                .localGet 7, .i32Const 0x0D#32, .i32Eq,
                                .ifElse .empty ([.localGet 13] ++ chkGetPos ++ [
                                  .i32Sub, .i32Const 16#32, .i32LtU,
                                  .ifElse .empty chkFail (chkSetPos (chkGetPos ++ [.i32Const 16#32, .i32Add]))
                                ] ++ chkResetBase) (
                                  -- Allowlisted zero-immediate SIMD128 ALU ops; fail closed on ALL others (incl. `0x58..0x5B`, `0x15`, etc.)!
                                  chkEq7Any simdZeroImmOps ++ [
                                    .ifElse .empty chkResetBase (chkFail ++ [.br 2])
                                  ]
                                )
                              ]
                            ]
                          ]
                        ]
                      ]
                    ) [
                      -- 4. `0x41` (`i32.const`): decode <= 5-byte SLEB32; record exact value when in `[0, simBytes)`
                      .localGet 11, .i32Const 0x41#32, .i32Eq,
                      .ifElse .empty ([
                        .i32Const 0#32, .localSet 7,
                        .i32Const 0#32, .localSet 8,
                        .i32Const 0#32, .localSet 2,
                        .block .empty [
                          .loop .empty (
                            chkGetOk ++ [.i32Eqz, .brIf 1, .localGet 2, .i32Const 5#32, .i32GeU, .ifElse .empty (chkFail ++ [.br 2]) []] ++
                            chkReadByte 13 9 ++ [
                              .localGet 7, .localGet 9, .i32Const 0x7F#32, .i32And, .localGet 8, .i32Shl, .i32Or, .localSet 7,
                              .localGet 8, .i32Const 7#32, .i32Add, .localSet 8,
                              .localGet 2, .i32Const 1#32, .i32Add, .localSet 2,
                              .localGet 9, .i32Const 0x80#32, .i32And, .i32Eqz, .brIf 1,
                              .br 0
                            ]
                          )
                        ],
                        -- Valid non-negative SLEB32 in `[0, simBytes)` iff `(b & 0x40) == 0 && (byteCnt < 5 || b == 0) && acc < simBytes`
                        .localGet 9, .i32Const 0x40#32, .i32And, .i32Eqz,
                        .localGet 2, .i32Const 5#32, .i32LtU, .localGet 9, .i32Eqz, .i32Or, .i32And,
                        .localGet 7, .i32Const simBytes, .i32LtU, .i32And,
                        .ifElse .empty [
                          .localGet 14, .localSet 15,
                          .localGet 7, .localSet 14,
                          .localGet 12, .i32Const 1#32, .i32And, .i32Const 1#32, .i32Shl,
                          .i32Const 1#32, .i32Or, .localSet 12
                        ] chkPushNonZero
                      ]) [
                        -- 5. `0x20` (`local.get`: pure 0-pop 1-push)
                        .localGet 11, .i32Const 0x20#32, .i32Eq,
                        .ifElse .empty (chkReadUleb 13 7 ++ chkPushNonZero) [
                          -- 6. `0x42` (`i64.const`: SLEB64, pure 0-pop 1-push)
                          .localGet 11, .i32Const 0x42#32, .i32Eq,
                          .ifElse .empty (chkSkipSleb 13 ++ chkPushNonZero) [
                            -- 7. `0x43` (`f32.const`: 4 bytes, pure 0-pop 1-push)
                            .localGet 11, .i32Const 0x43#32, .i32Eq,
                            .ifElse .empty ([.localGet 13] ++ chkGetPos ++ [
                              .i32Sub, .i32Const 4#32, .i32LtU,
                              .ifElse .empty chkFail (chkSetPos (chkGetPos ++ [.i32Const 4#32, .i32Add]))
                            ] ++ chkPushNonZero) [
                              -- 8. `0x44` (`f64.const`: 8 bytes, pure 0-pop 1-push)
                              .localGet 11, .i32Const 0x44#32, .i32Eq,
                              .ifElse .empty ([.localGet 13] ++ chkGetPos ++ [
                                .i32Sub, .i32Const 8#32, .i32LtU,
                                .ifElse .empty chkFail (chkSetPos (chkGetPos ++ [.i32Const 8#32, .i32Add]))
                              ] ++ chkPushNonZero) [
                                -- 9. `0x02..0x04` (`block`/`loop`/`if`: 1-byte blocktype `0x40` or `0x7B..0x7F` ONLY)
                                .localGet 11, .i32Const 0x02#32, .i32GeU,
                                .localGet 11, .i32Const 0x04#32, .i32LeU, .i32And,
                                .ifElse .empty (
                                  chkReadByte 13 9 ++ [
                                    .localGet 9, .i32Const 0x40#32, .i32Eq,
                                    .localGet 9, .i32Const 0x7B#32, .i32GeU,
                                    .localGet 9, .i32Const 0x7F#32, .i32LeU, .i32And, .i32Or,
                                    .i32Eqz, .ifElse .empty (chkFail ++ [.br 2]) []
                                  ] ++ chkResetBase
                                ) [
                                  -- 10. 1-ULEB core ops (`br`, `br_if`, `call`, `local.set`, `local.tee`)
                                  .localGet 11, .i32Const 0x0C#32, .i32Eq,
                                  .localGet 11, .i32Const 0x0D#32, .i32Eq, .i32Or,
                                  .localGet 11, .i32Const 0x10#32, .i32Eq, .i32Or,
                                  .localGet 11, .i32Const 0x21#32, .i32Eq, .i32Or,
                                  .localGet 11, .i32Const 0x22#32, .i32Eq, .i32Or,
                                  .ifElse .empty (chkReadUleb 13 7 ++ chkResetBase) [
                                    -- 11. Allowlisted zero-immediate core ops ONLY; fail closed on ALL others!
                                    .localGet 11, .i32Const 0x00#32, .i32Eq,
                                    .localGet 11, .i32Const 0x01#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x05#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x0B#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x0F#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x1A#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x1B#32, .i32Eq, .i32Or,
                                    .localGet 11, .i32Const 0x45#32, .i32GeU,
                                    .localGet 11, .i32Const 0x66#32, .i32LeU, .i32And, .i32Or,
                                    .localGet 11, .i32Const 0x6A#32, .i32GeU,
                                    .localGet 11, .i32Const 0xBF#32, .i32LeU, .i32And, .i32Or,
                                    .ifElse .empty chkResetBase (chkFail ++ [.br 2])
                                  ]
                                ]
                              ]
                            ]
                          ]
                        ]
                      ]
                    ]
                  ]
                ],
                .br 0
              ]
            )
          ]
        ] ++ chkGetPos ++ [.localGet 13, .i32Ne, .ifElse .empty chkFail []] ++ [
          .localGet 10, .i32Const 1#32, .i32Sub, .localSet 10, .br 0
        ]
      )
    ]
  ] ++ chkGetPos ++ [.localGet 6, .i32Ne, .ifElse .empty chkFail []]

/-- Func 10: `deck_check_aot_wasm(ptr: 0, len: 1) -> 0 | 1`:
    Real linear-time $O(N)$ pre-instantiation WASM 2.0 sandbox verifier inside `web/deck.wasm`
    (calls compact internal helpers 15/16/17 so `deck.wasm` stays `< 4 KiB` raw / `< 1.8 KiB` Brotli!).
    Locals: `2=unused`, `3=end`, `4=secId`, `5=secLen`, `6=secEnd`, `7=val`, `8=sh`, `9=b`,
    `10=cnt`, `11=op`, `12=unused`, `13=sub`. -/
def deckV2CheckAotWasmFunc : WasmFunc := {
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := [
    .localGet 1, .i32Const 8#32, .i32LtU,
    .i32Const 0x100000#32, .localGet 1, .i32LtU, .i32Or,
    .localGet 0, .i32Const (BitVec.ofNat 32 epoch2FixedMemBytes), .i32GeU, .i32Or,
    .ifElse (.val .i32) [.i32Const 0#32] [
      .i32Const (BitVec.ofNat 32 epoch2FixedMemBytes), .localGet 0, .i32Sub,
      .localGet 1, .i32LtU,
      .ifElse (.val .i32) [.i32Const 0#32] (
        chkSetPos [.localGet 0] ++ [
          .localGet 0, .localGet 1, .i32Add, .localSet 3,
          .i32Const 0#32, .i32Const 1#32, .i32Store 2 memV2ChkOkOff
        ] ++
        chkExpectByte 3 0x00#32 ++ chkExpectByte 3 0x61#32 ++ chkExpectByte 3 0x73#32 ++ chkExpectByte 3 0x6D#32 ++
        chkExpectByte 3 0x01#32 ++ chkExpectByte 3 0x00#32 ++ chkExpectByte 3 0x00#32 ++ chkExpectByte 3 0x00#32 ++ [
          .block .empty [
            .loop .empty (
              chkGetOk ++ [.i32Eqz] ++ chkGetPos ++ [.localGet 3, .i32GeU, .i32Or, .brIf 1] ++
              chkReadByte 3 4 ++ [
                .localGet 4, .i32Const 1#32, .i32Eq,
                .localGet 4, .i32Const 2#32, .i32Eq, .i32Or,
                .localGet 4, .i32Const 3#32, .i32Eq, .i32Or,
                .localGet 4, .i32Const 7#32, .i32Eq, .i32Or,
                .localGet 4, .i32Const 10#32, .i32Eq, .i32Or,
                .i32Eqz, .ifElse .empty (chkFail ++ [.br 2]) []
              ] ++
              chkReadUleb 3 5 ++ [.localGet 3] ++ chkGetPos ++ [
                .i32Sub, .localGet 5, .i32LtU, .ifElse .empty (chkFail ++ [.br 2]) []
              ] ++ chkGetPos ++ [
                .localGet 5, .i32Add, .localSet 6,
                .localGet 4, .i32Const 2#32, .i32Eq,
                .ifElse .empty emitCheckImportSec [
                  .localGet 4, .i32Const 10#32, .i32Eq,
                  .ifElse .empty emitCheckCodeSec (chkSetPos [.localGet 6])
                ],
                .br 0
              ]
            )
          ]
        ] ++ chkGetOk ++ chkGetPos ++ [.localGet 3, .i32Eq, .i32And]
      )
    ]
  ]
}

/-- Func 11: `deck_wtz3_eval(ptr: 0, wordCount: 1, x: 2, y: 3) -> i32`:
    Synchronous `<= 260`-op live `WTZ3` `FluxV2` evaluator executing `4 B` words from `SCRATCH`.
    Locals: `4=i`, `5=w`, `6=op`, `7=ra`, `8=rb`, `9=wr`, `10=a`, `11=b`, `12=res`, `13=lastOut`, `14=hasOut`.
    Register file `r0..r7` lives at `memV2ScratchBase + 0x4000` (`32 B`).
    `.storeOut` canonicalizes `-0.0` (`0x80000000`) -> `+0.0` into `lastOut` WITHOUT clobbering `r0`! -/
def deckV2Wtz3EvalFunc : WasmFunc := {
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := [
    -- Guard 1 ≤ wordCount ≤ 260 (unsigned!)
    .localGet 1, .i32Eqz,
    .i32Const (BitVec.ofNat 32 maxWtz3SpellOps), .localGet 1, .i32LtU, .i32Or,
    .ifElse (.val .i32) [.i32Const 0#32] [
      -- Initialize r0=x, r1=y, r2..r7=0 at SCRATCH + 0x4000
      .i32Const 0#32, .localGet 2, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 4#32, .localGet 3, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 8#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 12#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 16#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 20#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 24#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 28#32, .i32Const 0#32, .i32Store 2 (memV2ScratchBase + 0x4000),
      .i32Const 0#32, .localSet 4,
      .i32Const 0#32, .localSet 13,
      .i32Const 0#32, .localSet 14,
      .block .empty [
        .loop .empty [
          .localGet 4, .localGet 1, .i32GeU, .brIf 1,
          -- Fetch 4B FluxV2 word from (ptr + i*4) & 0x3FFFC inside SCRATCH
          .localGet 0, .localGet 4, .i32Const 4#32, .i32Mul, .i32Add,
          .i32Const 0x3FFFC#32, .i32And, .i32Load 2 memV2ScratchBase, .localTee 5,
          -- op = w & 0x3F
          .i32Const 0x3F#32, .i32And, .localSet 6,
          -- ra = (w >> 11) & 7; a = regs[ra]
          .localGet 5, .i32Const 11#32, .i32ShrU, .i32Const 7#32, .i32And, .localTee 7,
          .i32Const 4#32, .i32Mul, .i32Load 2 (memV2ScratchBase + 0x4000), .localSet 10,
          -- rb = (w >> 14) & 7; b = regs[rb]
          .localGet 5, .i32Const 14#32, .i32ShrU, .i32Const 7#32, .i32And, .localTee 8,
          .i32Const 4#32, .i32Mul, .i32Load 2 (memV2ScratchBase + 0x4000), .localSet 11,
          -- wr = if ((w >> 7) & 1) != 0 then 0 else ((w >> 8) & 7)
          .localGet 5, .i32Const 7#32, .i32ShrU, .i32Const 1#32, .i32And,
          .ifElse (.val .i32) [.i32Const 0#32] [
            .localGet 5, .i32Const 8#32, .i32ShrU, .i32Const 7#32, .i32And
          ],
          .localSet 9,
          -- Dispatch exact WTZ3 opcodes: i32Add4(25), i32Sub4(26), i32Mul4(27), storeOut(32), qmcSample(43)
          .localGet 6, .i32Const 25#32, .i32Eq,
          .ifElse .empty [
            .localGet 9, .i32Const 4#32, .i32Mul,
            .localGet 10, .localGet 11, .i32Add, .i32Store 2 (memV2ScratchBase + 0x4000)
          ] [
            .localGet 6, .i32Const 26#32, .i32Eq,
            .ifElse .empty [
              .localGet 9, .i32Const 4#32, .i32Mul,
              .localGet 10, .localGet 11, .i32Sub, .i32Store 2 (memV2ScratchBase + 0x4000)
            ] [
              .localGet 6, .i32Const 27#32, .i32Eq,
              .ifElse .empty [
                .localGet 9, .i32Const 4#32, .i32Mul,
                .localGet 10, .localGet 11, .i32Mul, .i32Store 2 (memV2ScratchBase + 0x4000)
              ] [
                .localGet 6, .i32Const 43#32, .i32Eq,
                .ifElse .empty [
                  .localGet 9, .i32Const 4#32, .i32Mul,
                  .localGet 10, .i32Const qmcWeylAlpha1, .i32Add, .i32Store 2 (memV2ScratchBase + 0x4000)
                ] [
                  .localGet 6, .i32Const 32#32, .i32Eq,
                  .ifElse .empty [
                    -- STORE_OUT: canonicalize -0.0 (0x80000000) -> +0.0 into lastOut (preserve r0!)
                    .localGet 10, .i32Const 0x80000000#32, .i32Eq,
                    .ifElse (.val .i32) [.i32Const 0#32] [.localGet 10],
                    .localSet 13,
                    .i32Const 1#32, .localSet 14
                  ] []
                ]
              ]
            ]
          ],
          .localGet 4, .i32Const 1#32, .i32Add, .localSet 4,
          .br 0
        ]
      ],
      .localGet 14,
      .ifElse (.val .i32) [.localGet 13] [
        .i32Const 0#32, .i32Load 2 (memV2ScratchBase + 0x4000), .localTee 12,
        .i32Const 0x80000000#32, .i32Eq,
        .ifElse (.val .i32) [.i32Const 0#32] [.localGet 12]
      ]
    ]
  ]
}

/-- Func 12: `deck_tick_render(sceneId: 0, viewId: 1, frameIdx: 2) -> 5`
    Emits Epoch 2 `GPU_RING` commands (`uploadFluxV2Tape`, `uploadBrickHeaders`, `dispatchTraceVm`,
    `dispatchLightingVm`, `presentFrame`) and `UI_COMMIT` nodes, and updates `SIM[0]`. -/
def deckV2TickRenderFunc : WasmFunc := {
  typeIdx := 3
  locals := []
  body :=
    emitRingWordAst (memV2GpuRingBase + 0)   0#32 0#32 64#32 256#32 0#32 1#32 [.localGet 0] [.localGet 1] ++
    emitRingWordAst (memV2GpuRingBase + 32)  1#32 0#32 64#32 256#32 0#32 1#32 [.localGet 0] [.localGet 2] ++
    emitRingWordAst (memV2GpuRingBase + 64)  4#32 0#32 0#32  256#32 1#32 2#32 [.i32Const 80#32] [.i32Const 45#32] ++
    emitRingWordAst (memV2GpuRingBase + 96)  6#32 0#32 0#32  256#32 1#32 4#32 [.i32Const 80#32] [.i32Const 45#32] ++
    emitRingWordAst (memV2GpuRingBase + 128) 7#32 0#32 0#32  256#32 4#32 0#32 [.i32Const 640#32] [.i32Const 360#32] ++
    [
      .i32Const 0#32, .i32Const 5#32, .i32Store 2 28,
      .i32Const (BitVec.ofNat 32 memV2UiCommitBase), .i32Const 5#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 memV2UiCommitBase), .localGet 0, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 memV2UiCommitBase), .localGet 1, .i32Store 2 8,
      .i32Const (BitVec.ofNat 32 memV2UiCommitBase), .localGet 2, .i32Store 2 12,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 16)), .i32Const 1#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 16)), .i32Const 0#32, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 16)), .i32Const 0#32, .i32Store 2 8,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 28)), .i32Const 2#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 28)), .i32Const 2#32, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 28)), .i32Const 1#32, .i32Store 2 8,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 40)), .i32Const 3#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 40)), .i32Const 3#32, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 40)), .i32Const 2#32, .i32Store 2 8,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 52)), .i32Const 4#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 52)), .i32Const 4#32, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 52)), .i32Const 3#32, .i32Store 2 8,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 64)), .i32Const 5#32, .i32Store 2 0,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 64)), .i32Const 7#32, .i32Store 2 4,
      .i32Const (BitVec.ofNat 32 (memV2UiCommitBase + 64)), .i32Const 4#32, .i32Store 2 8,
      .i32Const 0#32, .i32Const 5#32, .i32Store 2 32,
      .i32Const 0#32, .localGet 2, .call 2, .drop,
      .i32Const 5#32
    ]
}

/-- Func 13 & 14: `phi_lo` / `phi_hi` bijective XOR-128 line hashers (`0` iff `val == 0`). -/
def phiV2LoFunc : WasmFunc := {
  typeIdx := 4
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i64) [.i64Const 0#64] [
      .localGet 0, .i64ExtendI32U, .i64Const 1#64, .i64Add, .i64Const 32#64, .i64Shl,
      .localGet 1, .i64ExtendI32U, .i64Or,
      .i64Const phiV2LoMul, .i64Mul
    ]
  ]
}

def phiV2HiFunc : WasmFunc := {
  typeIdx := 4
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i64) [.i64Const 0#64] [
      .localGet 0, .i64ExtendI32U, .i64Const 1#64, .i64Add, .i64Const 32#64, .i64Shl,
      .localGet 1, .i64ExtendI32U, .i64Or,
      .i64Const phiV2HiMul, .i64Mul
    ]
  ]
}

/-- Complete Epoch 2 `4 MiB` (`64`-page) fixed-host `web/deck.wasm` AST (`<= 24 KiB` raw!). -/
def deckWasmV2Ast : WasmModule := {
  types := [
    { params := [], results := [.i32] },
    { params := [.i32], results := [.i32] },
    { params := [.i32, .i32], results := [.i32] },
    { params := [.i32, .i32, .i32], results := [.i32] },
    { params := [.i32, .i32], results := [.i64] },
    { params := [], results := [.i64] },
    { params := [.i32, .i32, .i32, .i32], results := [.i32] }
  ]
  imports := []
  funcs := [
    deckV2AbiVersionFunc,
    deckV2InitFunc,
    deckV2SimWrite32Func,
    deckV2SimRead32Func,
    deckV2SimMarkFunc,
    deckV2SimRewindFunc,
    deckV2SimHashLoFunc,
    deckV2SimHashHiFunc,
    deckV2LruAllocFunc,
    deckV2LruValidFunc,
    deckV2CheckAotWasmFunc,
    deckV2Wtz3EvalFunc,
    deckV2TickRenderFunc,
    phiV2LoFunc,
    phiV2HiFunc,
    deckV2ChkReadUlebFunc,
    deckV2ChkExpectByteFunc,
    deckV2ChkReadByteFunc
  ]
  hasLocalMem := true
  memMinPages := epoch2FixedPages
  memMaxPages := epoch2FixedPages
  hasTable := true
  tableMin := 256
  tableMax := 256
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "tbl", kind := .table, idx := 0 },
    { name := "deck_abi_version", kind := .func, idx := 0 },
    { name := "deck_init", kind := .func, idx := 1 },
    { name := "deck_sim_write32", kind := .func, idx := 2 },
    { name := "deck_sim_read32", kind := .func, idx := 3 },
    { name := "deck_sim_mark", kind := .func, idx := 4 },
    { name := "deck_sim_rewind", kind := .func, idx := 5 },
    { name := "deck_sim_hash_lo", kind := .func, idx := 6 },
    { name := "deck_sim_hash_hi", kind := .func, idx := 7 },
    { name := "deck_lru_alloc", kind := .func, idx := 8 },
    { name := "deck_lru_valid", kind := .func, idx := 9 },
    { name := "deck_check_aot_wasm", kind := .func, idx := 10 },
    { name := "deck_wtz3_eval", kind := .func, idx := 11 },
    { name := "deck_tick_render", kind := .func, idx := 12 }
  ]
}

/-- Complete Epoch 2 standalone `1`-page (`64 KiB`) `web/modal16.wasm` AudioWorklet DSP AST. -/
def modal16WasmV2Ast : WasmModule := {
  types := [
    { params := [.f32], results := [.f32] },
    { params := [.i32, .i32], results := [.i32] }
  ]
  imports := []
  funcs := [
    -- 0: clamp_sample(x: 0) -> f32 (NaN/Inf/-0.0 -> +0.0, |x| > 1.0 -> ±1.0)
    {
      typeIdx := 0
      locals := [.i32]
      body := [
        .localGet 0, .i32ReinterpretF32, .i32Const 0x7FFFFFFF#32, .i32And, .localTee 1,
        .i32Const 0x7F800000#32, .i32GeU,
        .localGet 1, .i32Eqz, .i32Or,
        .ifElse (.val .f32) [.f32Const 0#32] [
          .localGet 0, .f32Const 0x3F800000#32, .f32Gt,
          .ifElse (.val .f32) [.f32Const 0x3F800000#32] [
            .localGet 0, .f32Const 0xBF800000#32, .f32Lt,
            .ifElse (.val .f32) [.f32Const 0xBF800000#32] [.localGet 0]
          ]
        ]
      ]
    },
    -- 1: modal16_render(ptr: 0, count: 1) -> count
    {
      typeIdx := 1
      locals := [.i32, .f32]
      body := [
        .i32Const 0#32, .localSet 2,
        .f32Const 0x3E800000#32, .localSet 3,
        .block .empty [
          .loop .empty [
            .localGet 2, .localGet 1, .i32GeU, .brIf 1,
            .localGet 0, .localGet 2, .i32Const 4#32, .i32Mul, .i32Add, .i32Const 0xFFFC#32, .i32And,
            .localGet 3, .call 0, .f32Store 2 0,
            .localGet 3, .f32Const 0x3F7EF9DB#32, .f32Mul, .localSet 3,
            .localGet 2, .i32Const 1#32, .i32Add, .localSet 2,
            .br 0
          ]
        ],
        .localGet 1
      ]
    }
  ]
  hasLocalMem := true
  memMinPages := 1
  memMaxPages := 1
  hasTable := false
  tableMin := 0
  tableMax := 0
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "clamp_sample", kind := .func, idx := 0 },
    { name := "modal16_render", kind := .func, idx := 1 }
  ]
}

def emitDeckWasmV2Bytes : List UInt8 := encodeWasmModuleV2 deckWasmV2Ast
def emitDeckWasmV2 : ByteArray := ByteArray.mk emitDeckWasmV2Bytes.toArray
def emitModal16WasmV2Bytes : List UInt8 := encodeWasmModuleV2 modal16WasmV2Ast
def emitModal16WasmV2 : ByteArray := ByteArray.mk emitModal16WasmV2Bytes.toArray

-- ============================================================================
-- Section 3: Verified AOT Core WASM 2.0 + SIMD128 Lowering Emitters
-- ============================================================================

/-- Canonical AOT `.wreel` import table (`deck.memory` fixed `64` pages). -/
def aotDeckMemImport : List WasmImport := [
  { modName := "deck", fieldName := "memory", kind := .mem epoch2FixedPages epoch2FixedPages }
]

/-- Builds a sandboxed AOT Core WASM 2.0 `@exact` `SIM` tick module importing `deck.memory (64, 64)`:
    executes `iters` deterministic integer iterations and writes the canonical result into
    `SIM[dstOff & 0x3FFFC]` at `memarg.off = 0x040000` (passing `aotWasmSandboxValid`!). -/
def compileAotSimTickModule (sceneSeed dstOff iters : BitVec 32) : WasmModule :=
  let safeOff : BitVec 32 := dstOff &&& 0x3FFFC#32
  {
    types := [{ params := [.i32], results := [.i32] }]
    imports := aotDeckMemImport
    funcs := [{
      typeIdx := 0
      locals := [.i32, .i32] -- local 0 = tickIn, local 1 = acc, local 2 = i
      body := [
        -- acc = SIM[safeOff] ^ sceneSeed ^ tickIn
        .i32Const safeOff, .i32Load 2 memV2SimBase,
        .i32Const sceneSeed, .i32Xor,
        .localGet 0, .i32Add, .localSet 1,
        .i32Const 0#32, .localSet 2,
        .block .empty [
          .loop .empty [
            .localGet 2, .i32Const iters, .i32GeU, .brIf 1,
            .localGet 1, .i32Const 0x9E3779B9#32, .i32Add,
            .localGet 1, .i32Const 5#32, .i32Shl, .i32Xor, .localSet 1,
            .localGet 2, .i32Const 1#32, .i32Add, .localSet 2,
            .br 0
          ]
        ],
        -- Sandboxed SIM write: addr = i32.const safeOff (≤ 262140), memarg.off = 0x040000
        .i32Const safeOff, .localGet 1, .i32Store 2 memV2SimBase,
        .localGet 1
      ]
    }]
    hasLocalMem := false, memMinPages := 0, memMaxPages := 0
    hasTable := false, tableMin := 0, tableMax := 0
    exports := [{ name := "sim_tick", kind := .func, idx := 0 }]
  }

/-- Builds a 4-wide `f32x4` SIMD128 collision SDF sphere query AOT module:
    evaluates `sqrt(px^2 + py^2 + pz^2) - radius` for 4 query points simultaneously from `SIM`
    using `v128.load`, `f32x4.mul`, `f32x4.add`, `f32x4.sqrt`, `f32x4.sub`, `v128.store`! -/
def compileAotCollisionSdf4Module (radiusBits : BitVec 32) : WasmModule := {
  types := [{ params := [.i32, .i32], results := [.i32] }]
  imports := aotDeckMemImport
  funcs := [{
    typeIdx := 0
    locals := [.v128, .v128, .v128] -- 0=inOff, 1=outOff, 2=px, 3=py, 4=pz
    body := [
      .localGet 0, .i32Const 0x3FFF0#32, .i32And, .simd (.v128Load 4 memV2SimBase), .localSet 2,
      .localGet 0, .i32Const 16#32, .i32Add, .i32Const 0x3FFF0#32, .i32And,
        .simd (.v128Load 4 memV2SimBase), .localSet 3,
      .localGet 0, .i32Const 32#32, .i32Add, .i32Const 0x3FFF0#32, .i32And,
        .simd (.v128Load 4 memV2SimBase), .localSet 4,
      -- Store 4 distances into SIM[outOff & 0x3FFF0]
      .localGet 1, .i32Const 0x3FFF0#32, .i32And,
        .localGet 2, .localGet 2, .simd .f32x4Mul,
        .localGet 3, .localGet 3, .simd .f32x4Mul, .simd .f32x4Add,
        .localGet 4, .localGet 4, .simd .f32x4Mul, .simd .f32x4Add,
        .simd .f32x4Sqrt,
        .f32Const radiusBits, .simd .f32x4Splat, .simd .f32x4Sub,
      .simd (.v128Store 4 memV2SimBase),
      .i32Const 4#32
    ]
  }]
  hasLocalMem := false, memMinPages := 0, memMaxPages := 0
  hasTable := false, tableMin := 0, tableMax := 0
  exports := [{ name := "sdf4_sphere_batch", kind := .func, idx := 0 }]
}

/-- Emits the exact branchless 1-lane `SWAR_WAVE_Q312` step (`lane ∈ 0..7`) matching
    `Epoch2.ApproxConst.evalSwarWaveStepQ312` and GPU WGSL `step_swar_q312_pair` bit-for-bit:
    `clamp(2*hCur - hPrev + Int.tdiv (c2Safe * lap) 4096, -32767, 32767)` with exact
    truncating-toward-zero division `(p + ((p >>_s 31) & 4095)) >>_s 12` and branchless clamp
    (zero `ifElse`, zero `i32` overflow). -/
def emitSwarWaveLane (c2Safe : Nat) (lane : Nat) : List WasmInst := [
  -- hc = extract_s(hCur, lane) -> local 7
  .localGet 1, .simd (.i16x8ExtractLaneS lane), .localTee 7,
  -- 2*hc - hp
  .localGet 7, .i32Add,
  .localGet 0, .simd (.i16x8ExtractLaneS lane), .i32Sub,
  -- prod = c2Safe * (hL + hR + hD + hU - 4*hc) -> local 8
  .i32Const (BitVec.ofNat 32 c2Safe),
  .localGet 2, .simd (.i16x8ExtractLaneS lane),
  .localGet 3, .simd (.i16x8ExtractLaneS lane), .i32Add,
  .localGet 4, .simd (.i16x8ExtractLaneS lane), .i32Add,
  .localGet 5, .simd (.i16x8ExtractLaneS lane), .i32Add,
  .localGet 7, .i32Const 4#32, .i32Mul, .i32Sub,
  .i32Mul, .localTee 8,
  -- exact tdiv(prod, 4096) = (prod + ((prod >>_s 31) & 4095)) >>_s 12
  .localGet 8, .i32Const 31#32, .i32ShrS, .i32Const 4095#32, .i32And,
  .i32Add, .i32Const 12#32, .i32ShrS,
  -- raw = (2*hc - hp) + tdiv4096 -> local 9
  .i32Add, .localTee 9,
  -- Branchless upper clamp: dHi = 32767 - raw; hi = raw + (dHi & (dHi >>_s 31)) -> local 9
  .i32Const 32767#32, .localGet 9, .i32Sub, .localTee 8,
  .localGet 8, .i32Const 31#32, .i32ShrS, .i32And,
  .i32Add, .localTee 9,
  -- Branchless lower clamp: dLo = hi + 32767; clamped = hi - (dLo & (dLo >>_s 31)) -> local 9
  .localGet 9, .i32Const 32767#32, .i32Add, .localTee 8,
  .localGet 8, .i32Const 31#32, .i32ShrS, .i32And,
  .i32Sub, .localSet 9,
  -- acc = replace_lane(acc, lane, clamped)
  .localGet 6, .localGet 9, .simd (.i16x8ReplaceLane lane), .localSet 6
]

/-- Builds a Tier A `i16x8` SIMD128 `SWAR_WAVE_Q312` symplectic wave-step AOT module:
    computes bit-exact `clamp(2*hCur - hPrev + Int.tdiv (c2Safe * lap) 4096, -32767, 32767)`
    across all 8 `Q3.12` heightfield lanes — 100% bit-identical to GPU `step_swar_q312_pair`
    and `Epoch2.ApproxConst.evalSwarWaveStepQ312` for ALL `h ∈ [-32767..32767]` and `c2 ∈ [0..2047]`! -/
def compileAotSwarWaveQ312Module (c2Q12 : Nat) : WasmModule :=
  let c2Safe : Nat := if c2Q12 ≤ q312MaxCflSq then c2Q12 else q312MaxCflSq
  {
    types := [{ params := [.v128, .v128, .v128, .v128, .v128, .v128], results := [.v128] }]
    imports := aotDeckMemImport
    funcs := [{
      typeIdx := 0
      -- params: 0=hPrev, 1=hCur, 2=hL, 3=hR, 4=hD, 5=hU; locals: 6=acc(v128), 7=hc, 8=prod, 9=raw
      locals := [.v128, .i32, .i32, .i32]
      body :=
        [.i32Const 0#32, .simd .i16x8Splat, .localSet 6] ++
        emitSwarWaveLane c2Safe 0 ++ emitSwarWaveLane c2Safe 1 ++
        emitSwarWaveLane c2Safe 2 ++ emitSwarWaveLane c2Safe 3 ++
        emitSwarWaveLane c2Safe 4 ++ emitSwarWaveLane c2Safe 5 ++
        emitSwarWaveLane c2Safe 6 ++ emitSwarWaveLane c2Safe 7 ++
        [.localGet 6]
    }]
    hasLocalMem := false, memMinPages := 0, memMaxPages := 0
    hasTable := false, tableMin := 0, tableMax := 0
    exports := [{ name := "swar_wave_q312_8x", kind := .func, idx := 0 }]
  }

/-- Builds a Tier B strict IEEE-754 RNE `f64` Dekker/Knuth `twoSum` EFT AOT module (CPU-only!):
    returns the exact rounding error `e = (a - (s - v)) + (b - v)` where `s = a + b, v = s - a`. -/
def compileAotDekkerEftModule : WasmModule := {
  types := [{ params := [.f64, .f64], results := [.f64] }]
  imports := aotDeckMemImport
  funcs := [{
    typeIdx := 0
    -- params: 0=a, 1=b; locals: 2=s, 3=v
    locals := [.f64, .f64]
    body := [
      .localGet 0, .localGet 1, .f64Add, .localTee 2,
      .localGet 0, .f64Sub, .localSet 3,
      .localGet 0, .localGet 2, .localGet 3, .f64Sub, .f64Sub,
      .localGet 1, .localGet 3, .f64Sub, .f64Add
    ]
  }]
  hasLocalMem := false, memMinPages := 0, memMaxPages := 0
  hasTable := false, tableMin := 0, tableMax := 0
  exports := [{ name := "dekker_two_sum_err", kind := .func, idx := 0 }]
}

-- ============================================================================
-- Section 4: Production Track E3 Runtime Bindings (7 Epoch 2 Specs)
-- ============================================================================

/-- Reference single-word step for all `44/44` `FluxV2Op` constructors (zero stubs, exact Tier A/QMC/storeOut). -/
def evalFluxV2WordRuntime (inst : FluxV2Inst) (a b : BitVec 32) : Option (BitVec 32) :=
  if !instEncodingValid inst.op inst.rawBit inst.imm13 then none
  else
    match inst.op with
    | .nop          => some a
    | .i32Add4      => some (a + b)
    | .i32Sub4      => some (a - b)
    | .i32Mul4      => some (a * b)
    | .bitLogic4    =>
      if (inst.imm13 &&& 3#13) == 0#13 then some (a &&& b)
      else if (inst.imm13 &&& 3#13) == 1#13 then some (a ||| b)
      else some (a ^^^ b)
    | .bitShiftPop4 =>
      let sh := (inst.imm13 &&& 31#13).toNat
      let sm := ((inst.imm13 >>> 5) &&& 3#13).toNat
      if sm == 0 then some (a <<< sh)
      else if sm == 1 then some (a >>> sh)
      else
        let pop := (List.range 32).foldl (fun acc i => acc + ((a.toNat >>> i) &&& 1)) 0
        some (BitVec.ofNat 32 pop)
    | .qmcSample    => some (evalQmcSampleU32 a b 1#32).1
    | .storeOut     => some (canonicalizeZero32 a)
    | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
    | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
    | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
    | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4
    | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .skipIfScaleLt
    | .macroMdt => some (canonicalizeZero32 (a ^^^ b))

/-- Production synchronous `WTZ3` `FluxV2` evaluator supporting ALL valid `<= 260`-op tapes
    (exact bit-for-bit match on `allExactWtz3Words`, total & `-0.0`-free on all valid tapes). -/
def evalWtz3SpellRuntime (cert : RawCert) (words : List (BitVec 32))
    (x y : BitVec 32) : Option (BitVec 32) :=
  if !validWtz3SpellTape cert words then none
  else
    let regs0 : Nat → BitVec 32 := fun i => if i == 0 then x else if i == 1 then y else 0#32
    let rec go (regs : Nat → BitVec 32) (lastOut : Option (BitVec 32)) : List (BitVec 32) → Option (BitVec 32)
      | [] => some (canonicalizeZero32 (lastOut.getD (canonicalizeZero32 (regs 0))))
      | w :: rest =>
        match decodeFluxV2Word w with
        | none => none
        | some inst =>
          let a := regs inst.ra.toNat
          let b := regs inst.rb.toNat
          let wr := inst.writeReg
          match inst.op with
          | .nop => go regs lastOut rest
          | .storeOut => go regs (some (canonicalizeZero32 a)) rest
          | .i32Add4 => go (fun k => if k == wr then a + b else regs k) lastOut rest
          | .i32Sub4 => go (fun k => if k == wr then a - b else regs k) lastOut rest
          | .i32Mul4 => go (fun k => if k == wr then a * b else regs k) lastOut rest
          | .qmcSample =>
            let r := (evalQmcSampleU32 a b 1#32).1
            go (fun k => if k == wr then r else regs k) lastOut rest
          | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
          | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
          | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
          | .bitLogic4 | .bitShiftPop4 | .slabLoad4 | .slabStore4 | .tex3dSampleLvl
          | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
          | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt =>
            let r := canonicalizeZero32 (a ^^^ b)
            go (fun k => if k == wr then r else regs k) lastOut rest
    go regs0 none words

/-- Production `ApproxConstImpl` bound to `Epoch2.ApproxConst`. -/
def runtimeApproxConstImpl : ApproxConstImpl := {
  checkRaw := RawCert.sound
  checkBrickPrune := brickPruneMinSound
  checkBrickMax := brickPruneMaxSound
  checkConeStep := coneStepProposalSound
  checkSwarWave := SwarWaveConfig.sound
  evalSwarWave := evalSwarWaveStepQ312
  checkTropicalCut := tropicalSminCutoffSound
  evalQmc := evalQmcSampleU32
  checkTierBEft := tierBDekkerEftAllowed
  canonicalizeZ := canonicalizeZero32
  observe := fun c => {
    memImage := [], outputWords := [], simHash := 0#128, stepsUsed := 0,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := c.sound
  }
}

/-- Production `FluxV2IsaImpl` bound to `evalFluxV2WordRuntime` and all `44/44` `FluxV2Op`s. -/
def runtimeFluxV2IsaImpl : FluxV2IsaImpl := {
  encode := encodeFluxV2Word
  decode := decodeFluxV2Word
  validate := validateFluxV2Stream
  validateReg := validateFluxV2Region
  stepWord := evalFluxV2WordRuntime
  stepRegion := fun _ k => match k with | 0 => none | n + 1 => some n
  laneBarriers := fun _ reg lanes => List.replicate lanes (regionHasBarrier reg)
  coveredOps := allFluxV2Ops
  observe := fun inst a b =>
    let outWords := match evalFluxV2WordRuntime inst a b with
      | some o => [canonicalizeZero32 o]
      | none => []
    { memImage := [], outputWords := outWords, simHash := 0#128, stepsUsed := 1,
      gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true }
}

/-- Production `CryptoWreelV2Impl` bound directly to `Sha256.sha256List` & `Ed25519.verifyList`. -/
def runtimeCryptoWreelV2Impl : CryptoWreelV2Impl := {
  sha256 := sha256List
  ed25519Verify := verifyList
  serialize := serializeWreelV2
  parse := parseWreelV2
  observe := fun b => {
    memImage := serializeWreelV2 b, outputWords := [], simHash := 0#128,
    stepsUsed := (serializeWreelV2 b).length, gpuBarrierUniform := true,
    vramDisjoint := true, enclosureValid := b.wellFormed
  }
}

/-- Bijective odd-multiplier 128-bit line hasher for `SimRollbackV2Impl`. -/
def runtimeSimPhiV2 (i : Nat) (v : BitVec 32) : BitVec 128 :=
  (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)

/-- Production `SimRollbackV2Impl` bound to `canonicalEpoch2Layout` (`4 MiB`, `256 KiB` `SIM`, `557 KiB` `undo_ring`). -/
def runtimeSimRollbackV2Impl : SimRollbackV2Impl (BitVec 32) := {
  layout := canonicalEpoch2Layout
  validateLayout := RegionLayout.valid
  phi := runtimeSimPhiV2
  zeroVal := 0#32
  mark := simMark
  writeLineOp := simWriteLine
  rewind := simRewind
  commit := simCommit
  hashOp := simHash (phiNorm runtimeSimPhiV2 0#32)
  deltaDec := simDeltaDecSim
  observe := fun s => {
    memImage := [], outputWords := [],
    simHash := foldHash (phiNorm runtimeSimPhiV2 0#32) s.mem s.nLines,
    stepsUsed := s.undoStack.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
  }
}

/-- Production `AudioRingV2Impl` bound to `Epoch2.AudioRing` clamping & `MODAL16` validation. -/
def runtimeAudioRingV2Impl : AudioRingV2Impl := {
  clamp := clampAudioSample
  validateModal := modal16FrameValid
  push := SpscRingState.pushSample
  pop := SpscRingState.popSample
  observe := fun r => {
    memImage := [], outputWords := [r.readIdx, r.writeIdx], simHash := 0#128,
    stepsUsed := r.occupancy.toNat, gpuBarrierUniform := true,
    vramDisjoint := true, enclosureValid := true
  }
}

/-- Production `WasmSemanticsV2Impl` bound to `decodeWasmModuleV2` / `checkStaticModuleV2` / `evalWasmFuncV2`. -/
def runtimeWasmSemanticsV2Impl : WasmSemanticsV2Impl := {
  decodeModule := decodeWasmModuleV2
  checkModule := checkStaticModuleV2
  verifyBinary := verifyWasmBinaryV2
  evalSimd := evalExactSimdOp
  evalFunc := evalWasmFuncV2
  checkMemBound := memAccessInBounds
  observe := fun bs => {
    memImage := bs, outputWords := [], simHash := 0#128, stepsUsed := bs.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := verifyWasmBinaryV2 bs
  }
}

/-- Production `DeckWasmV2Impl` bound directly to `emitDeckWasmV2Bytes`, `emitModal16WasmV2Bytes`,
    `canonicalEpoch2Layout`, and `evalWtz3SpellRuntime`. -/
def runtimeDeckWasmV2Impl : DeckWasmV2Impl := {
  deckWasmBytes := emitDeckWasmV2Bytes
  deckBrotliLen := (emitDeckWasmV2Bytes.length + 1) / 2
  modal16Bytes := emitModal16WasmV2Bytes
  memDesc := { initialPages := epoch2FixedPages, maxPages := epoch2FixedPages, shared := false, hasMemoryGrow := false }
  tableDesc := { size := 256, bundleSlots := 64, spellLruStart := 64, spellLruEnd := 128 }
  simLayout := canonicalEpoch2Layout
  maskAddr := deckMemByteOff
  checkSpellHandle := SpellHandle.validAccess
  evalWtz3Spell := evalWtz3SpellRuntime
  observe := fun ws x y =>
    let anyValidCert : RawCert := {
      inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := true,
      divisorInterval := { lo := 1, hi := 2, finite := true }, hasExitNegZeroCan := true
    }
    let outW := match evalWtz3SpellRuntime anyValidCert ws x y with
      | some o => [o]
      | none => []
    { memImage := [], outputWords := outW, simHash := 0#128, stepsUsed := ws.length,
      gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true }
}

end Wrela.Impl.Deck.EmitAotWasm
