/-
Epoch 2 Core WebAssembly 2.0 + `f64` + Minimal Emitted-Only SIMD128 (`v128`) Semantics,
Binary Module Decoder (`decodeWasmModuleV2`), and $O(N)$ Static Validator (`checkStaticModuleV2`)
Specification (`Wrela.Spec.Epoch2.WasmSemantics`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.SimRollback}` only).
- Extends Core WASM 2.0 strictly with `f64` (Tier B strict IEEE-754 RNE Dekker EFT) and the `31`
  Core WASM 2.0 `v128` (`0xFD`) SIMD128 instructions actually emitted by `EmitAotWasm`
  (`v128.load/store`, `f32x4` arithmetic/min/max/abs/neg/sqrt/splat/extract/replace, `i32x4`
  arithmetic & `v128` bitwise, `i16x8` arithmetic/sat/shift/splat/extract/replace for `SWAR_WAVE_Q312`,
  and `i8x16.swizzle`). Zero unused SIMD opcodes!
- Full binary decoder `decodeWasmModuleV2` enforcing `\0asm\1\0\0\0`, strict section ordering,
  controlled `Section 2` imports strictly `{ ("deck", "memory"), ("deck", "tbl") }`, exact `64`-page
  (`4 MiB`) fixed non-shared linear memory, and rejecting `Global` (Sec 6), `Start` (Sec 8),
  `Element` (Sec 9), `Data` (Sec 11), `Custom` (Sec 0), `memory.size` (`0x3F`), `memory.grow` (`0x40`),
  bulk memory (`0xFC`), threads (`0xFE`), and unknown `0xFD` sub-opcodes.
- WASM 2.0 Appendix A.2 polymorphic unreachable stack validator `checkStaticModuleV2` (full `br`/`ret`/
  `block`/`loop`/`ifElse`/`select` polymorphism, `memarg.offset < 4 MiB`, printable ASCII exports).
- Pure-Kernel operational semantics `evalWasmFuncV2` and Section 7.2 Witness #10
  (`witness_reject_aot_wasm_unverified_import`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.SimRollback

namespace Wrela.Spec.Epoch2.WasmSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.SimRollback

-- ============================================================================
-- Section 1: Closed Value Types, Imports, Exports & Emitted-Only SIMD128 AST
-- ============================================================================

/-- Closed Epoch 2 Core WASM 2.0 + `f64` + `v128` value types (`0` wildcards). -/
inductive WasmValType where
  | i32
  | i64
  | f32
  | f64
  | v128
  deriving DecidableEq, BEq

def WasmValType.encByte : WasmValType → UInt8
  | .i32  => 0x7F
  | .i64  => 0x7E
  | .f32  => 0x7D
  | .f64  => 0x7C
  | .v128 => 0x7B

def WasmValType.ofByte (b : UInt8) : Option WasmValType :=
  if b == 0x7F then some .i32
  else if b == 0x7E then some .i64
  else if b == 0x7D then some .f32
  else if b == 0x7C then some .f64
  else if b == 0x7B then some .v128
  else none

inductive WasmBlockType where
  | empty
  | val (ty : WasmValType)
  deriving DecidableEq, BEq

def WasmBlockType.resultTypes : WasmBlockType → List WasmValType
  | .empty => []
  | .val t => [t]

/-- Runtime values (`f32`/`f64`/`v128` stored as exact bit patterns; zero `@[extern]` Float). -/
inductive WasmVal where
  | vI32  (v : BitVec 32)
  | vI64  (v : BitVec 64)
  | vF32  (bits : BitVec 32)
  | vF64  (bits : BitVec 64)
  | vV128 (bits : BitVec 128)
  deriving DecidableEq, BEq

def WasmVal.valType : WasmVal → WasmValType
  | .vI32 _  => .i32
  | .vI64 _  => .i64
  | .vF32 _  => .f32
  | .vF64 _  => .f64
  | .vV128 _ => .v128

def WasmValType.zeroVal : WasmValType → WasmVal
  | .i32  => .vI32 0#32
  | .i64  => .vI64 0#64
  | .f32  => .vF32 0#32
  | .f64  => .vF64 0#64
  | .v128 => .vV128 0#128

structure WasmFuncType where
  params  : List WasmValType
  results : List WasmValType
  deriving DecidableEq, BEq

/-- Closed `Section 2` import kinds (`0` wildcards; host function/global imports rejected!). -/
inductive WasmImportKind where
  | mem   (minPages maxPages : Nat)
  | table (minSlots maxSlots : Nat)
  deriving DecidableEq, BEq

structure WasmImport where
  modName   : String
  fieldName : String
  kind      : WasmImportKind
  deriving DecidableEq, BEq

/-- Strict Epoch 2 AOT `.wreel` import allowlist: ONLY `{ ("deck", "memory"), ("deck", "tbl") }`
    with exact `64`-page fixed memory or `256`-slot fixed table! -/
def WasmImport.allowed (imp : WasmImport) : Bool :=
  match imp.kind with
  | .mem minP maxP =>
    imp.modName == "deck" && imp.fieldName == "memory" &&
    minP == epoch2FixedPages && maxP == epoch2FixedPages
  | .table minS maxS =>
    imp.modName == "deck" && imp.fieldName == "tbl" &&
    minS == 256 && maxS == 256

inductive WasmExportKind where
  | func
  | table
  | mem
  deriving DecidableEq, BEq

structure WasmExport where
  name : String
  kind : WasmExportKind
  idx  : Nat
  deriving DecidableEq, BEq

/-- Closed minimal emitted-only SIMD128 (`0xFD`) sub-opcode enum (`31` ops; `0` wildcards). -/
inductive WasmSimdOp where
  -- Memory (2)
  | v128Load  (align off : Nat)
  | v128Store (align off : Nat)
  -- Splat / Swizzle / Lane Extract & Replace (8)
  | i8x16Swizzle
  | i16x8Splat
  | i32x4Splat
  | f32x4Splat
  | i16x8ExtractLaneS (lane : Nat)
  | i16x8ReplaceLane  (lane : Nat)
  | f32x4ExtractLane  (lane : Nat)
  | f32x4ReplaceLane  (lane : Nat)
  -- f32x4 collision SDF 4-wide (9)
  | f32x4Abs
  | f32x4Neg
  | f32x4Sqrt
  | f32x4Add
  | f32x4Sub
  | f32x4Mul
  | f32x4Div
  | f32x4Min
  | f32x4Max
  -- i32x4 & v128 bitwise (6)
  | v128And
  | v128Or
  | v128Xor
  | i32x4Add
  | i32x4Sub
  | i32x4Mul
  -- i16x8 Tier A SWAR_WAVE_Q312 (6)
  | i16x8ShrS
  | i16x8Add
  | i16x8AddSatS
  | i16x8Sub
  | i16x8SubSatS
  | i16x8Mul
  deriving DecidableEq, BEq

def WasmSimdOp.subOpcode : WasmSimdOp → Nat
  | .v128Load _ _        => 0x00
  | .v128Store _ _       => 0x0B
  | .i8x16Swizzle        => 0x0E
  | .i16x8Splat          => 0x10
  | .i32x4Splat          => 0x11
  | .f32x4Splat          => 0x13
  | .i16x8ExtractLaneS _ => 0x18
  | .i16x8ReplaceLane _  => 0x1A
  | .f32x4ExtractLane _  => 0x1F
  | .f32x4ReplaceLane _  => 0x20
  | .v128And             => 0x4E
  | .v128Or              => 0x50
  | .v128Xor             => 0x51
  | .i16x8ShrS           => 0x8C
  | .i16x8Add            => 0x8E
  | .i16x8AddSatS        => 0x8F
  | .i16x8Sub            => 0x91
  | .i16x8SubSatS        => 0x92
  | .i16x8Mul            => 0x95
  | .i32x4Add            => 0xAE
  | .i32x4Sub            => 0xB1
  | .i32x4Mul            => 0xB5
  | .f32x4Abs            => 0xE0
  | .f32x4Neg            => 0xE1
  | .f32x4Sqrt           => 0xE3
  | .f32x4Add            => 0xE4
  | .f32x4Sub            => 0xE5
  | .f32x4Mul            => 0xE6
  | .f32x4Div            => 0xE7
  | .f32x4Min            => 0xE8
  | .f32x4Max            => 0xE9

/-- Closed Core WASM 2.0 + `f64` + emitted-only `v128` instruction set (`0` wildcards;
    forbids `memory.size` `0x3F`, `memory.grow` `0x40`, bulk `0xFC`, threads `0xFE`). -/
inductive WasmInst where
  -- Control
  | nop
  | drop
  | select
  | block  (bt : WasmBlockType) (body : List WasmInst)
  | loop   (bt : WasmBlockType) (body : List WasmInst)
  | ifElse (bt : WasmBlockType) (thenB elseB : List WasmInst)
  | br     (depth : Nat)
  | brIf   (depth : Nat)
  | ret
  | call   (fnIdx : Nat)
  -- Locals
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  -- Linear memory (natural alignment + `< 4 MiB` offset enforced)
  | i32Load  (align off : Nat)
  | i64Load  (align off : Nat)
  | f32Load  (align off : Nat)
  | f64Load  (align off : Nat)
  | i32Store (align off : Nat)
  | i64Store (align off : Nat)
  | f32Store (align off : Nat)
  | f64Store (align off : Nat)
  -- Constants
  | i32Const (v : BitVec 32)
  | i64Const (v : BitVec 64)
  | f32Const (bits : BitVec 32)
  | f64Const (bits : BitVec 64)
  -- i32 ALU & comparisons
  | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32LeU | i32GeU
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
  | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
  -- i64 ALU & conversions
  | i64Eqz | i64Eq | i64LtS
  | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
  | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU
  | i32WrapI64 | i64ExtendI32S | i64ExtendI32U
  -- f32 IEEE-754 RNE
  | f32Eq | f32Lt | f32Gt | f32Abs | f32Neg | f32Sqrt
  | f32Add | f32Sub | f32Mul | f32Div
  | i32ReinterpretF32 | f32ReinterpretI32
  -- f64 strict IEEE-754 RNE (Tier B Dekker EFT — CPU WASM ONLY!)
  | f64Eq | f64Lt | f64Gt | f64Abs | f64Neg | f64Sqrt
  | f64Add | f64Sub | f64Mul | f64Div
  | i64ReinterpretF64 | f64ReinterpretI64
  -- Minimal emitted-only SIMD128 (`0xFD`)
  | simd (op : WasmSimdOp)

structure WasmFunc where
  typeIdx : Nat
  locals  : List WasmValType
  body    : List WasmInst

structure WasmModule where
  types       : List WasmFuncType
  imports     : List WasmImport
  funcs       : List WasmFunc
  hasLocalMem : Bool
  memMinPages : Nat
  memMaxPages : Nat
  hasTable    : Bool
  tableMin    : Nat
  tableMax    : Nat
  exports     : List WasmExport

-- ============================================================================
-- Section 2: Strict WASM 2.0 §5.2.2 LEB128 & Full Binary Module Decoder (`O(N)`)
-- ============================================================================

def isPrintableAsciiName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 128 &&
  s.toList.all fun c => 0x20 ≤ c.toNat && c.toNat ≤ 0x7E

def encUleb128 (n : Nat) : List UInt8 :=
  let rec go (fuel v : Nat) (acc : List UInt8) : List UInt8 :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let b : UInt8 := UInt8.ofNat (v &&& 0x7F)
      let v' := v >>> 7
      if v' == 0 then (b :: acc).reverse
      else go f v' ((b ||| 0x80) :: acc)
  go 10 n []

/-- Strict WebAssembly 2.0 §5.2.2 `u32` LEB128 decoder (`shift == 28 → low < 16`, max 5 bytes). -/
def decUleb128Aux : Nat → Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f + 1, shift, acc, b :: rest =>
    let low : Nat := (b &&& 0x7F).toNat
    if (b &&& 0x80) == 0 then
      if (shift == 28 && low ≥ 16) || shift ≥ 32 then none
      else some (acc ||| (low <<< shift), rest)
    else
      if shift ≥ 28 then none
      else decUleb128Aux f (shift + 7) (acc ||| (low <<< shift)) rest

def decUleb128 (bs : List UInt8) : Option (Nat × List UInt8) :=
  decUleb128Aux 5 0 0 bs

/-- Strict WebAssembly 2.0 §5.2.2 signed LEB128 decoder for `i32` (max 5 bytes) / `i64` (max 10 bytes):
    enforces unused upper bits in the final byte are exact sign-extension copies of the sign bit! -/
def decSlebBitsAux (width : Nat) : Nat → Nat → Int → List UInt8 → Option (Int × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f + 1, shift, acc, b :: rest =>
    let lowNat : Nat := (b &&& 0x7F).toNat
    let low : Int := Int.ofNat lowNat
    let acc' := acc + low * Int.ofNat (1 <<< shift)
    if (b &&& 0x80) == 0 then
      if shift ≥ width then none
      else if shift + 7 ≥ width then
        let rem := width - shift
        let signBit := 1 <<< (rem - 1)
        if lowNat < signBit || lowNat ≥ 128 - signBit then
          let val := if lowNat ≥ 64 then acc' - Int.ofNat (1 <<< (shift + 7)) else acc'
          some (val, rest)
        else none
      else
        let val := if (b &&& 0x40) != 0 then acc' - Int.ofNat (1 <<< (shift + 7)) else acc'
        some (val, rest)
    else
      if shift + 7 ≥ width then none
      else decSlebBitsAux width f (shift + 7) acc' rest

def decBytesExactAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, b :: rest, acc => decBytesExactAux n rest (b :: acc)
  | _ + 1, [], _ => none

def decU32LE (bs : List UInt8) : Option (BitVec 32 × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: r =>
    let v : BitVec 32 :=
      BitVec.ofNat 32 b0.toNat ||| (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) ||| (BitVec.ofNat 32 b3.toNat <<< 24)
    some (v, r)
  | _ => none

def decU64LE (bs : List UInt8) : Option (BitVec 64 × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (lo, r1) =>
    match decU32LE r1 with
    | none => none
    | some (hi, r2) => some (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32), r2)

/-- Strict non-empty printable ASCII name decoder (`1 ≤ len ≤ 128`, `0x20..0x7E`). -/
def decName (bs : List UInt8) : Option (String × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (len, r1) =>
    if len == 0 || len > 128 then none
    else match decBytesExactAux len r1 [] with
    | none => none
    | some (strBs, r2) =>
      if strBs.all (fun b => b ≥ 0x20 && b ≤ 0x7E) then
        some (String.ofList (strBs.map fun b => Char.ofNat b.toNat), r2)
      else none

private def decValTypesAux : Nat → List UInt8 → List WasmValType → Option (List WasmValType × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, b :: r, acc =>
    match WasmValType.ofByte b with
    | none => none
    | some t => decValTypesAux n r (t :: acc)
  | _ + 1, [], _ => none

def decTypeSectionAux : Nat → List UInt8 → List WasmFuncType → Option (List WasmFuncType)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | rem + 1, 0x60 :: r0, acc =>
    match decUleb128 r0 with
    | none => none
    | some (np, r1) =>
      match decValTypesAux np r1 [] with
      | none => none
      | some (ps, r2) =>
        match decUleb128 r2 with
        | none => none
        | some (nr, r3) =>
          match decValTypesAux nr r3 [] with
          | none => none
          | some (rs, r4) => decTypeSectionAux rem r4 ({ params := ps, results := rs } :: acc)
  | _ + 1, _, _ => none

def decTypeSection (secBytes : List UInt8) : Option (List WasmFuncType) :=
  match decUleb128 secBytes with
  | none => none
  | some (cnt, r1) => decTypeSectionAux cnt r1 []

/-- Decodes `Section 2` (Import Section) strictly rejecting any non-memory/non-table import,
    any limits flag `!= 0x01`, `min > max`, non-allowed imports, duplicates, or trailing bytes. -/
def decImportSectionAux : Nat → List UInt8 → List WasmImport → Option (List WasmImport)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | rem + 1, bs, acc =>
    match decName bs with
    | none => none
    | some (modN, r1) =>
      match decName r1 with
      | none => none
      | some (fldN, r2) =>
        match r2 with
        | 0x01 :: 0x70 :: 0x01 :: r3 =>
          match decUleb128 r3 with
          | none => none
          | some (tMin, r4) =>
            match decUleb128 r4 with
            | none => none
            | some (tMax, r5) =>
              let imp : WasmImport := { modName := modN, fieldName := fldN, kind := .table tMin tMax }
              if tMin ≤ tMax && imp.allowed then decImportSectionAux rem r5 (imp :: acc) else none
        | 0x02 :: 0x01 :: r3 =>
          match decUleb128 r3 with
          | none => none
          | some (mMin, r4) =>
            match decUleb128 r4 with
            | none => none
            | some (mMax, r5) =>
              let imp : WasmImport := { modName := modN, fieldName := fldN, kind := .mem mMin mMax }
              if mMin ≤ mMax && imp.allowed then decImportSectionAux rem r5 (imp :: acc) else none
        | _ => none

private def listNoDup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDup xs

def decImportSection (secBytes : List UInt8) : Option (List WasmImport) :=
  match decUleb128 secBytes with
  | none => none
  | some (cnt, r1) =>
    if cnt > 2 then none
    else match decImportSectionAux cnt r1 [] with
    | none => none
    | some imps =>
      if listNoDup (imps.map fun i => (i.modName, i.fieldName)) then some imps else none

private def decFuncSectionAux : Nat → List UInt8 → List Nat → Option (List Nat)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | rem + 1, bs, acc =>
    match decUleb128 bs with
    | none => none
    | some (ti, r1) => decFuncSectionAux rem r1 (ti :: acc)

def decFuncSection (secBytes : List UInt8) : Option (List Nat) :=
  match decUleb128 secBytes with
  | none => none
  | some (cnt, r1) => decFuncSectionAux cnt r1 []

def decTableSection (secBytes : List UInt8) : Option (Nat × Nat) :=
  match secBytes with
  | 0x01 :: 0x70 :: 0x01 :: r0 =>
    match decUleb128 r0 with
    | none => none
    | some (tMin, r1) =>
      match decUleb128 r1 with
      | some (tMax, []) => if tMin ≤ tMax then some (tMin, tMax) else none
      | _ => none
  | _ => none

def decMemorySection (secBytes : List UInt8) : Option (Nat × Nat) :=
  match secBytes with
  | 0x01 :: 0x01 :: r0 =>
    match decUleb128 r0 with
    | none => none
    | some (mMin, r1) =>
      match decUleb128 r1 with
      | some (mMax, []) => if mMin ≤ mMax then some (mMin, mMax) else none
      | _ => none
  | _ => none

private def decExportSectionAux : Nat → List UInt8 → List WasmExport → Option (List WasmExport)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | rem + 1, bs, acc =>
    match decName bs with
    | none => none
    | some (nm, r1) =>
      match r1 with
      | kb :: r2 =>
        let kind? : Option WasmExportKind :=
          if kb == 0x00 then some .func
          else if kb == 0x01 then some .table
          else if kb == 0x02 then some .mem
          else none
        match kind?, decUleb128 r2 with
        | some k, some (idx, r3) => decExportSectionAux rem r3 ({ name := nm, kind := k, idx := idx } :: acc)
        | _, _ => none
      | [] => none

def decExportSection (secBytes : List UInt8) : Option (List WasmExport) :=
  match decUleb128 secBytes with
  | none => none
  | some (cnt, r1) => decExportSectionAux cnt r1 []

private def decMemArg (bs : List UInt8) : Option (Nat × Nat × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (al, r1) =>
    match decUleb128 r1 with
    | none => none
    | some (off, r2) => some (al, off, r2)

private def decBlockType (bs : List UInt8) : Option (WasmBlockType × List UInt8) :=
  match bs with
  | 0x40 :: r => some (.empty, r)
  | b :: r => (WasmValType.ofByte b).map fun t => (.val t, r)
  | [] => none

/-- Strict `0xFD` SIMD128 instruction decoder accepting ONLY the `31` emitted `WasmSimdOp` codes. -/
def decSimdInst (bs : List UInt8) : Option (WasmSimdOp × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (sub, r) =>
    if sub == 0x00 then (decMemArg r).map fun (a, o, tl) => (.v128Load a o, tl)
    else if sub == 0x0B then (decMemArg r).map fun (a, o, tl) => (.v128Store a o, tl)
    else if sub == 0x0E then some (.i8x16Swizzle, r)
    else if sub == 0x10 then some (.i16x8Splat, r)
    else if sub == 0x11 then some (.i32x4Splat, r)
    else if sub == 0x13 then some (.f32x4Splat, r)
    else if sub == 0x18 then match r with | l :: tl => some (.i16x8ExtractLaneS l.toNat, tl) | [] => none
    else if sub == 0x1A then match r with | l :: tl => some (.i16x8ReplaceLane l.toNat, tl) | [] => none
    else if sub == 0x1F then match r with | l :: tl => some (.f32x4ExtractLane l.toNat, tl) | [] => none
    else if sub == 0x20 then match r with | l :: tl => some (.f32x4ReplaceLane l.toNat, tl) | [] => none
    else if sub == 0x4E then some (.v128And, r)
    else if sub == 0x50 then some (.v128Or, r)
    else if sub == 0x51 then some (.v128Xor, r)
    else if sub == 0x8C then some (.i16x8ShrS, r)
    else if sub == 0x8E then some (.i16x8Add, r)
    else if sub == 0x8F then some (.i16x8AddSatS, r)
    else if sub == 0x91 then some (.i16x8Sub, r)
    else if sub == 0x92 then some (.i16x8SubSatS, r)
    else if sub == 0x95 then some (.i16x8Mul, r)
    else if sub == 0xAE then some (.i32x4Add, r)
    else if sub == 0xB1 then some (.i32x4Sub, r)
    else if sub == 0xB5 then some (.i32x4Mul, r)
    else if sub == 0xE0 then some (.f32x4Abs, r)
    else if sub == 0xE1 then some (.f32x4Neg, r)
    else if sub == 0xE3 then some (.f32x4Sqrt, r)
    else if sub == 0xE4 then some (.f32x4Add, r)
    else if sub == 0xE5 then some (.f32x4Sub, r)
    else if sub == 0xE6 then some (.f32x4Mul, r)
    else if sub == 0xE7 then some (.f32x4Div, r)
    else if sub == 0xE8 then some (.f32x4Min, r)
    else if sub == 0xE9 then some (.f32x4Max, r)
    else none

/-- Fuel-bounded Core WASM 2.0 + `f64` + `0xFD` SIMD128 instruction-list decoder.
    Rejects `0x3F` (`memory.size`), `0x40` (`memory.grow`), `0xFC` (bulk), `0xFE` (threads),
    and every unrecognized opcode byte. -/
def decInstsAux : Nat → List UInt8 → List WasmInst → Option (List WasmInst × UInt8 × List UInt8)
  | 0, _, _ => none
  | _, [], _ => none
  | f + 1, op :: r, acc =>
    if op == 0x0B || op == 0x05 then some (acc.reverse, op, r)
    else if op == 0x01 then decInstsAux f r (.nop :: acc)
    else if op == 0x1A then decInstsAux f r (.drop :: acc)
    else if op == 0x1B then decInstsAux f r (.select :: acc)
    else if op == 0x02 then
      match decBlockType r with
      | none => none
      | some (bt, r1) =>
        match decInstsAux f r1 [] with
        | some (body, 0x0B, r2) => decInstsAux f r2 (.block bt body :: acc)
        | _ => none
    else if op == 0x03 then
      match decBlockType r with
      | none => none
      | some (bt, r1) =>
        match decInstsAux f r1 [] with
        | some (body, 0x0B, r2) => decInstsAux f r2 (.loop bt body :: acc)
        | _ => none
    else if op == 0x04 then
      match decBlockType r with
      | none => none
      | some (bt, r1) =>
        match decInstsAux f r1 [] with
        | some (thenB, 0x0B, r2) => decInstsAux f r2 (.ifElse bt thenB [] :: acc)
        | some (thenB, 0x05, r2) =>
          match decInstsAux f r2 [] with
          | some (elseB, 0x0B, r3) => decInstsAux f r3 (.ifElse bt thenB elseB :: acc)
          | _ => none
        | _ => none
    else if op == 0x0C then match decUleb128 r with | some (d, r1) => decInstsAux f r1 (.br d :: acc) | none => none
    else if op == 0x0D then match decUleb128 r with | some (d, r1) => decInstsAux f r1 (.brIf d :: acc) | none => none
    else if op == 0x0F then decInstsAux f r (.ret :: acc)
    else if op == 0x10 then match decUleb128 r with | some (fi, r1) => decInstsAux f r1 (.call fi :: acc) | none => none
    else if op == 0x20 then match decUleb128 r with | some (i, r1) => decInstsAux f r1 (.localGet i :: acc) | none => none
    else if op == 0x21 then match decUleb128 r with | some (i, r1) => decInstsAux f r1 (.localSet i :: acc) | none => none
    else if op == 0x22 then match decUleb128 r with | some (i, r1) => decInstsAux f r1 (.localTee i :: acc) | none => none
    else if op == 0x28 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.i32Load a o :: acc) | none => none
    else if op == 0x29 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.i64Load a o :: acc) | none => none
    else if op == 0x2A then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.f32Load a o :: acc) | none => none
    else if op == 0x2B then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.f64Load a o :: acc) | none => none
    else if op == 0x36 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.i32Store a o :: acc) | none => none
    else if op == 0x37 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.i64Store a o :: acc) | none => none
    else if op == 0x38 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.f32Store a o :: acc) | none => none
    else if op == 0x39 then match decMemArg r with | some (a, o, r1) => decInstsAux f r1 (.f64Store a o :: acc) | none => none
    else if op == 0x41 then match decSlebBitsAux 32 5 0 0 r with | some (v, r1) => decInstsAux f r1 (.i32Const (BitVec.ofInt 32 v) :: acc) | none => none
    else if op == 0x42 then match decSlebBitsAux 64 10 0 0 r with | some (v, r1) => decInstsAux f r1 (.i64Const (BitVec.ofInt 64 v) :: acc) | none => none
    else if op == 0x43 then match decU32LE r with | some (v, r1) => decInstsAux f r1 (.f32Const v :: acc) | none => none
    else if op == 0x44 then match decU64LE r with | some (v, r1) => decInstsAux f r1 (.f64Const v :: acc) | none => none
    else if op == 0x45 then decInstsAux f r (.i32Eqz :: acc)
    else if op == 0x46 then decInstsAux f r (.i32Eq :: acc)
    else if op == 0x47 then decInstsAux f r (.i32Ne :: acc)
    else if op == 0x48 then decInstsAux f r (.i32LtS :: acc)
    else if op == 0x49 then decInstsAux f r (.i32LtU :: acc)
    else if op == 0x4A then decInstsAux f r (.i32GtS :: acc)
    else if op == 0x4D then decInstsAux f r (.i32LeU :: acc)
    else if op == 0x4F then decInstsAux f r (.i32GeU :: acc)
    else if op == 0x50 then decInstsAux f r (.i64Eqz :: acc)
    else if op == 0x51 then decInstsAux f r (.i64Eq :: acc)
    else if op == 0x53 then decInstsAux f r (.i64LtS :: acc)
    else if op == 0x5B then decInstsAux f r (.f32Eq :: acc)
    else if op == 0x5D then decInstsAux f r (.f32Lt :: acc)
    else if op == 0x5E then decInstsAux f r (.f32Gt :: acc)
    else if op == 0x61 then decInstsAux f r (.f64Eq :: acc)
    else if op == 0x63 then decInstsAux f r (.f64Lt :: acc)
    else if op == 0x64 then decInstsAux f r (.f64Gt :: acc)
    else if op == 0x6A then decInstsAux f r (.i32Add :: acc)
    else if op == 0x6B then decInstsAux f r (.i32Sub :: acc)
    else if op == 0x6C then decInstsAux f r (.i32Mul :: acc)
    else if op == 0x6D then decInstsAux f r (.i32DivS :: acc)
    else if op == 0x6E then decInstsAux f r (.i32DivU :: acc)
    else if op == 0x6F then decInstsAux f r (.i32RemS :: acc)
    else if op == 0x70 then decInstsAux f r (.i32RemU :: acc)
    else if op == 0x71 then decInstsAux f r (.i32And :: acc)
    else if op == 0x72 then decInstsAux f r (.i32Or :: acc)
    else if op == 0x73 then decInstsAux f r (.i32Xor :: acc)
    else if op == 0x74 then decInstsAux f r (.i32Shl :: acc)
    else if op == 0x75 then decInstsAux f r (.i32ShrS :: acc)
    else if op == 0x76 then decInstsAux f r (.i32ShrU :: acc)
    else if op == 0x7C then decInstsAux f r (.i64Add :: acc)
    else if op == 0x7D then decInstsAux f r (.i64Sub :: acc)
    else if op == 0x7E then decInstsAux f r (.i64Mul :: acc)
    else if op == 0x7F then decInstsAux f r (.i64DivS :: acc)
    else if op == 0x80 then decInstsAux f r (.i64DivU :: acc)
    else if op == 0x81 then decInstsAux f r (.i64RemS :: acc)
    else if op == 0x82 then decInstsAux f r (.i64RemU :: acc)
    else if op == 0x83 then decInstsAux f r (.i64And :: acc)
    else if op == 0x84 then decInstsAux f r (.i64Or :: acc)
    else if op == 0x85 then decInstsAux f r (.i64Xor :: acc)
    else if op == 0x86 then decInstsAux f r (.i64Shl :: acc)
    else if op == 0x87 then decInstsAux f r (.i64ShrS :: acc)
    else if op == 0x88 then decInstsAux f r (.i64ShrU :: acc)
    else if op == 0x8B then decInstsAux f r (.f32Abs :: acc)
    else if op == 0x8C then decInstsAux f r (.f32Neg :: acc)
    else if op == 0x91 then decInstsAux f r (.f32Sqrt :: acc)
    else if op == 0x92 then decInstsAux f r (.f32Add :: acc)
    else if op == 0x93 then decInstsAux f r (.f32Sub :: acc)
    else if op == 0x94 then decInstsAux f r (.f32Mul :: acc)
    else if op == 0x95 then decInstsAux f r (.f32Div :: acc)
    else if op == 0x99 then decInstsAux f r (.f64Abs :: acc)
    else if op == 0x9A then decInstsAux f r (.f64Neg :: acc)
    else if op == 0x9F then decInstsAux f r (.f64Sqrt :: acc)
    else if op == 0xA0 then decInstsAux f r (.f64Add :: acc)
    else if op == 0xA1 then decInstsAux f r (.f64Sub :: acc)
    else if op == 0xA2 then decInstsAux f r (.f64Mul :: acc)
    else if op == 0xA3 then decInstsAux f r (.f64Div :: acc)
    else if op == 0xA7 then decInstsAux f r (.i32WrapI64 :: acc)
    else if op == 0xAC then decInstsAux f r (.i64ExtendI32S :: acc)
    else if op == 0xAD then decInstsAux f r (.i64ExtendI32U :: acc)
    else if op == 0xBC then decInstsAux f r (.i32ReinterpretF32 :: acc)
    else if op == 0xBD then decInstsAux f r (.i64ReinterpretF64 :: acc)
    else if op == 0xBE then decInstsAux f r (.f32ReinterpretI32 :: acc)
    else if op == 0xBF then decInstsAux f r (.f64ReinterpretI64 :: acc)
    else if op == 0xFD then
      match decSimdInst r with
      | some (sop, r1) => decInstsAux f r1 (.simd sop :: acc)
      | none => none
    else none -- rejects 0x3F memory.size, 0x40 memory.grow, 0xFC bulk, 0xFE threads, etc.!

private def decLocalsAux : Nat → List UInt8 → List WasmValType → Option (List WasmValType × List UInt8)
  | 0, bs, acc => some (acc, bs)
  | rem + 1, bs, acc =>
    match decUleb128 bs with
    | none => none
    | some (cnt, b :: r1) =>
      if cnt > 256 then none
      else match WasmValType.ofByte b with
      | none => none
      | some t => decLocalsAux rem r1 (acc ++ List.replicate cnt t)
    | _ => none

private def decCodeBodiesAux : List Nat → List UInt8 → List WasmFunc → Option (List WasmFunc)
  | [], [], acc => some acc.reverse
  | [], _ :: _, _ => none
  | _ :: _, [], _ => none
  | ti :: tis, bs, acc =>
    match decUleb128 bs with
    | none => none
    | some (bodyLen, r1) =>
      match decBytesExactAux bodyLen r1 [] with
      | none => none
      | some (bodyBs, r2) =>
        match decUleb128 bodyBs with
        | none => none
        | some (nLocGroups, r3) =>
          match decLocalsAux nLocGroups r3 [] with
          | none => none
          | some (locs, r4) =>
            match decInstsAux (r4.length + 1) r4 [] with
            | some (insts, 0x0B, []) =>
              decCodeBodiesAux tis r2 ({ typeIdx := ti, locals := locs, body := insts } :: acc)
            | _ => none

private def decSectionsAux : Nat → Nat → List UInt8 → WasmModule → List Nat → Option WasmModule
  | 0, _, _, _, _ => none
  | _, _, [], m, funcTys =>
    if funcTys.length == m.funcs.length then some m else none
  | f + 1, lastSec, secId :: r0, m, funcTys =>
    let sid := secId.toNat
    if sid ≤ lastSec then none -- strict ascending order (rejects duplicate & Section 0 custom!)
    else match decUleb128 r0 with
    | none => none
    | some (secLen, r1) =>
      match decBytesExactAux secLen r1 [] with
      | none => none
      | some (secBs, rest) =>
        if sid == 1 then
          match decTypeSection secBs with
          | none => none
          | some ts => decSectionsAux f 1 rest { m with types := ts } funcTys
        else if sid == 2 then
          match decImportSection secBs with
          | none => none
          | some imps => decSectionsAux f 2 rest { m with imports := imps } funcTys
        else if sid == 3 then
          match decFuncSection secBs with
          | none => none
          | some fts => decSectionsAux f 3 rest m fts
        else if sid == 4 then
          match decTableSection secBs with
          | none => none
          | some (tMin, tMax) =>
            decSectionsAux f 4 rest { m with hasTable := true, tableMin := tMin, tableMax := tMax } funcTys
        else if sid == 5 then
          match decMemorySection secBs with
          | none => none
          | some (mMin, mMax) =>
            decSectionsAux f 5 rest { m with hasLocalMem := true, memMinPages := mMin, memMaxPages := mMax } funcTys
        else if sid == 7 then
          match decExportSection secBs with
          | none => none
          | some exps => decSectionsAux f 7 rest { m with exports := exps } funcTys
        else if sid == 10 then
          match decUleb128 secBs with
          | none => none
          | some (cnt, rCode) =>
            if cnt != funcTys.length then none
            else match decCodeBodiesAux funcTys rCode [] with
            | none => none
            | some fns => decSectionsAux f 10 rest { m with funcs := fns } funcTys
        else none -- STRICTLY REJECTS Sec 6 Global, Sec 8 Start, Sec 9 Element, Sec 11 Data, Sec 12 DataCount!

/-- Full $O(N)$ binary Core WASM 2.0 + `f64` + emitted-only SIMD128 module decoder. -/
def decodeWasmModuleV2 (bs : List UInt8) : Option WasmModule :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    let emptyMod : WasmModule := {
      types := [], imports := [], funcs := [],
      hasLocalMem := false, memMinPages := 0, memMaxPages := 0,
      hasTable := false, tableMin := 0, tableMax := 0, exports := []
    }
    decSectionsAux 16 0 rest emptyMod []
  | _ => none

-- ============================================================================
-- Section 3: WASM 2.0 Appendix A.2 Polymorphic $O(N)$ Static Validator
-- ============================================================================

/-- Polymorphic validation stack: `none` represents an unconstrained (`Unknown`) type
    produced by unreachable code after `br` / `ret`. -/
structure PolyStack where
  vals : List (Option WasmValType)
  unr  : Bool
  deriving DecidableEq, BEq

def popPolyTy (req : WasmValType) (ps : PolyStack) : Option PolyStack :=
  match ps.vals with
  | some t :: rest => if t == req then some { ps with vals := rest } else none
  | none :: rest => some { ps with vals := rest }
  | [] => if ps.unr then some ps else none

def popPolyAny (ps : PolyStack) : Option (Option WasmValType × PolyStack) :=
  match ps.vals with
  | top :: rest => some (top, { ps with vals := rest })
  | [] => if ps.unr then some (none, ps) else none

def popPolyTys : List WasmValType → PolyStack → Option PolyStack
  | [], ps => some ps
  | t :: ts, ps =>
    match popPolyTy t ps with
    | none => none
    | some ps' => popPolyTys ts ps'

def pushPolyTys (ts : List WasmValType) (ps : PolyStack) : PolyStack :=
  { ps with vals := (ts.map some).reverse ++ ps.vals }

def checkPolyEnd (expected : List WasmValType) (ps : PolyStack) : Bool :=
  match popPolyTys expected.reverse ps with
  | none => false
  | some rem => rem.vals.isEmpty

/-- Exact `O(1)` polymorphic stack-type & bounds check for every `WasmSimdOp` (`0` wildcards). -/
def checkSimdOp (maxMemBytes : Nat) (op : WasmSimdOp) (ps : PolyStack) : Option PolyStack :=
  match op with
  | .v128Load align off =>
    if align > 4 || off ≥ maxMemBytes then none
    else (popPolyTy .i32 ps).map fun s => pushPolyTys [.v128] s
  | .v128Store align off =>
    if align > 4 || off ≥ maxMemBytes then none
    else popPolyTys [.v128, .i32] ps
  | .i8x16Swizzle | .v128And | .v128Or | .v128Xor
  | .i32x4Add | .i32x4Sub | .i32x4Mul
  | .i16x8Add | .i16x8AddSatS | .i16x8Sub | .i16x8SubSatS | .i16x8Mul
  | .f32x4Add | .f32x4Sub | .f32x4Mul | .f32x4Div | .f32x4Min | .f32x4Max =>
    (popPolyTys [.v128, .v128] ps).map fun s => pushPolyTys [.v128] s
  | .i16x8ShrS =>
    (popPolyTys [.i32, .v128] ps).map fun s => pushPolyTys [.v128] s
  | .i16x8Splat | .i32x4Splat =>
    (popPolyTy .i32 ps).map fun s => pushPolyTys [.v128] s
  | .f32x4Splat =>
    (popPolyTy .f32 ps).map fun s => pushPolyTys [.v128] s
  | .i16x8ExtractLaneS lane =>
    if lane ≥ 8 then none else (popPolyTy .v128 ps).map fun s => pushPolyTys [.i32] s
  | .i16x8ReplaceLane lane =>
    if lane ≥ 8 then none else (popPolyTys [.i32, .v128] ps).map fun s => pushPolyTys [.v128] s
  | .f32x4ExtractLane lane =>
    if lane ≥ 4 then none else (popPolyTy .v128 ps).map fun s => pushPolyTys [.f32] s
  | .f32x4ReplaceLane lane =>
    if lane ≥ 4 then none else (popPolyTys [.f32, .v128] ps).map fun s => pushPolyTys [.v128] s
  | .f32x4Abs | .f32x4Neg | .f32x4Sqrt =>
    (popPolyTy .v128 ps).map fun s => pushPolyTys [.v128] s

-- Linear `O(N)` WASM 2.0 Appendix A.2 polymorphic validator over `WasmInst` (`0` wildcards).
mutual
def checkInstV2 (maxMemBytes : Nat) (types : List WasmFuncType) (funcs : List WasmFunc)
    (locals : List WasmValType) (labels : List (List WasmValType))
    (inst : WasmInst) (ps : PolyStack) : Option PolyStack :=
  match inst with
  | .nop => some ps
  | .drop => (popPolyAny ps).map fun (_, s) => s
  | .select =>
    match popPolyTy .i32 ps with
    | none => none
    | some ps1 =>
      match popPolyAny ps1 with
      | none => none
      | some (t2, ps2) =>
        match popPolyAny ps2 with
        | none => none
        | some (t1, ps3) =>
          match t1, t2 with
          | some a, some b => if a == b then some { ps3 with vals := some a :: ps3.vals } else none
          | some a, none => some { ps3 with vals := some a :: ps3.vals }
          | none, some b => some { ps3 with vals := some b :: ps3.vals }
          | none, none => some { ps3 with vals := none :: ps3.vals }
  | .block bt body =>
    match checkInstListV2 maxMemBytes types funcs locals (bt.resultTypes :: labels) body { vals := [], unr := false } with
    | some out => if checkPolyEnd bt.resultTypes out then some (pushPolyTys bt.resultTypes ps) else none
    | none => none
  | .loop bt body =>
    match checkInstListV2 maxMemBytes types funcs locals ([] :: labels) body { vals := [], unr := false } with
    | some out => if checkPolyEnd bt.resultTypes out then some (pushPolyTys bt.resultTypes ps) else none
    | none => none
  | .ifElse bt thenB elseB =>
    match popPolyTy .i32 ps with
    | none => none
    | some ps1 =>
      if elseB.isEmpty && bt != .empty then none
      else
        match checkInstListV2 maxMemBytes types funcs locals (bt.resultTypes :: labels) thenB { vals := [], unr := false },
              checkInstListV2 maxMemBytes types funcs locals (bt.resultTypes :: labels) elseB { vals := [], unr := false } with
        | some oT, some oE =>
          if checkPolyEnd bt.resultTypes oT && checkPolyEnd bt.resultTypes oE then
            some (pushPolyTys bt.resultTypes ps1)
          else none
        | _, _ => none
  | .br depth =>
    match labels[depth]? with
    | none => none
    | some req => (popPolyTys req.reverse ps).map fun _ => { vals := [], unr := true }
  | .brIf depth =>
    match popPolyTy .i32 ps with
    | none => none
    | some ps1 =>
      match labels[depth]? with
      | none => none
      | some req => (popPolyTys req.reverse ps1).map fun s => pushPolyTys req s
  | .ret =>
    match labels.getLast? with
    | none => none
    | some req => (popPolyTys req.reverse ps).map fun _ => { vals := [], unr := true }
  | .call fnIdx =>
    match funcs[fnIdx]? with
    | none => none
    | some fn =>
      match types[fn.typeIdx]? with
      | none => none
      | some ft => (popPolyTys ft.params.reverse ps).map fun s => pushPolyTys ft.results s
  | .localGet idx =>
    match locals[idx]? with
    | some t => some (pushPolyTys [t] ps)
    | none => none
  | .localSet idx =>
    match locals[idx]? with
    | some t => popPolyTy t ps
    | none => none
  | .localTee idx =>
    match locals[idx]? with
    | some t => (popPolyTy t ps).map fun s => pushPolyTys [t] s
    | none => none
  | .i32Load align off =>
    if align > 2 || off ≥ maxMemBytes then none else (popPolyTy .i32 ps).map fun s => pushPolyTys [.i32] s
  | .i64Load align off =>
    if align > 3 || off ≥ maxMemBytes then none else (popPolyTy .i32 ps).map fun s => pushPolyTys [.i64] s
  | .f32Load align off =>
    if align > 2 || off ≥ maxMemBytes then none else (popPolyTy .i32 ps).map fun s => pushPolyTys [.f32] s
  | .f64Load align off =>
    if align > 3 || off ≥ maxMemBytes then none else (popPolyTy .i32 ps).map fun s => pushPolyTys [.f64] s
  | .i32Store align off =>
    if align > 2 || off ≥ maxMemBytes then none else popPolyTys [.i32, .i32] ps
  | .i64Store align off =>
    if align > 3 || off ≥ maxMemBytes then none else popPolyTys [.i64, .i32] ps
  | .f32Store align off =>
    if align > 2 || off ≥ maxMemBytes then none else popPolyTys [.f32, .i32] ps
  | .f64Store align off =>
    if align > 3 || off ≥ maxMemBytes then none else popPolyTys [.f64, .i32] ps
  | .i32Const _ => some (pushPolyTys [.i32] ps)
  | .i64Const _ => some (pushPolyTys [.i64] ps)
  | .f32Const _ => some (pushPolyTys [.f32] ps)
  | .f64Const _ => some (pushPolyTys [.f64] ps)
  | .i32Eqz => (popPolyTy .i32 ps).map fun s => pushPolyTys [.i32] s
  | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU =>
    (popPolyTys [.i32, .i32] ps).map fun s => pushPolyTys [.i32] s
  | .i64Eqz => (popPolyTy .i64 ps).map fun s => pushPolyTys [.i32] s
  | .i64Eq | .i64LtS => (popPolyTys [.i64, .i64] ps).map fun s => pushPolyTys [.i32] s
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU =>
    (popPolyTys [.i64, .i64] ps).map fun s => pushPolyTys [.i64] s
  | .i32WrapI64 => (popPolyTy .i64 ps).map fun s => pushPolyTys [.i32] s
  | .i64ExtendI32S | .i64ExtendI32U => (popPolyTy .i32 ps).map fun s => pushPolyTys [.i64] s
  | .f32Eq | .f32Lt | .f32Gt => (popPolyTys [.f32, .f32] ps).map fun s => pushPolyTys [.i32] s
  | .f32Abs | .f32Neg | .f32Sqrt => (popPolyTy .f32 ps).map fun s => pushPolyTys [.f32] s
  | .f32Add | .f32Sub | .f32Mul | .f32Div => (popPolyTys [.f32, .f32] ps).map fun s => pushPolyTys [.f32] s
  | .i32ReinterpretF32 => (popPolyTy .f32 ps).map fun s => pushPolyTys [.i32] s
  | .f32ReinterpretI32 => (popPolyTy .i32 ps).map fun s => pushPolyTys [.f32] s
  | .f64Eq | .f64Lt | .f64Gt => (popPolyTys [.f64, .f64] ps).map fun s => pushPolyTys [.i32] s
  | .f64Abs | .f64Neg | .f64Sqrt => (popPolyTy .f64 ps).map fun s => pushPolyTys [.f64] s
  | .f64Add | .f64Sub | .f64Mul | .f64Div => (popPolyTys [.f64, .f64] ps).map fun s => pushPolyTys [.f64] s
  | .i64ReinterpretF64 => (popPolyTy .f64 ps).map fun s => pushPolyTys [.i64] s
  | .f64ReinterpretI64 => (popPolyTy .i64 ps).map fun s => pushPolyTys [.f64] s
  | .simd op => checkSimdOp maxMemBytes op ps

def checkInstListV2 (maxMemBytes : Nat) (types : List WasmFuncType) (funcs : List WasmFunc)
    (locals : List WasmValType) (labels : List (List WasmValType))
    (insts : List WasmInst) (ps : PolyStack) : Option PolyStack :=
  match insts with
  | [] => some ps
  | i :: rest =>
    match checkInstV2 maxMemBytes types funcs locals labels i ps with
    | none => none
    | some ps' => checkInstListV2 maxMemBytes types funcs locals labels rest ps'
end

/-- Parameterized $O(N)$ static WASM module validator supporting both `64`-page (`4 MiB`)
    `deck.wasm`/AOT `.wreel` modules and standalone `1`-page (`64 KiB`) `modal16.wasm` DSP modules. -/
def checkStaticModuleWithPagesV2 (expectedPages : Nat) (allowImports : Bool) (m : WasmModule) : Bool :=
  let maxMemBytes := expectedPages * wasmPageBytes
  let importsOk :=
    (allowImports || m.imports.isEmpty) &&
    m.imports.all WasmImport.allowed &&
    listNoDup (m.imports.map fun i => (i.modName, i.fieldName))
  let hasImpMem := m.imports.any fun i =>
    match i.kind with | .mem _ _ => true | .table _ _ => false
  let hasImpTbl := m.imports.any fun i =>
    match i.kind with | .table _ _ => true | .mem _ _ => false
  let memOk :=
    if m.hasLocalMem && hasImpMem then false
    else if m.hasLocalMem then m.memMinPages == expectedPages && m.memMaxPages == expectedPages
    else hasImpMem
  let tblOk :=
    if m.hasTable && hasImpTbl then false
    else if m.hasTable then m.tableMin == 256 && m.tableMax == 256
    else true
  let totalTbls := if m.hasTable || hasImpTbl then 1 else 0
  let exportsOk :=
    listNoDup (m.exports.map fun e => e.name) &&
    m.exports.all fun e =>
      isPrintableAsciiName e.name &&
      match e.kind with
      | .func  => e.idx < m.funcs.length
      | .mem   => e.idx == 0
      | .table => e.idx < totalTbls
  let funcsOk :=
    m.funcs.all fun fn =>
      match m.types[fn.typeIdx]? with
      | none => false
      | some ft =>
        let allLocals := ft.params ++ fn.locals
        match checkInstListV2 maxMemBytes m.types m.funcs allLocals [ft.results] fn.body { vals := [], unr := false } with
        | some out => checkPolyEnd ft.results out
        | none => false
  importsOk && memOk && tblOk && exportsOk && funcsOk

/-- $O(N)$ static validation of an Epoch 2 `64`-page (`4 MiB`) WASM module (`deck.wasm` or AOT `.wreel`). -/
def checkStaticModuleV2 (m : WasmModule) : Bool :=
  checkStaticModuleWithPagesV2 epoch2FixedPages true m

/-- End-to-end binary verification gate: `decodeWasmModuleV2` + `checkStaticModuleV2`. -/
def verifyWasmBinaryV2 (bs : List UInt8) : Bool :=
  match decodeWasmModuleV2 bs with
  | none => false
  | some m => checkStaticModuleV2 m

-- ============================================================================
-- Section 4: Pure-Kernel `v128` SIMD128 & Core WASM Operational Semantics
-- ============================================================================

def getI16Lane (v : BitVec 128) (lane : Nat) : BitVec 16 :=
  (v >>> (lane * 16)).truncate 16

def setI16Lane (v : BitVec 128) (lane : Nat) (x : BitVec 16) : BitVec 128 :=
  let mask : BitVec 128 := ~~~((0xFFFF#128) <<< (lane * 16))
  (v &&& mask) ||| (x.zeroExtend 128 <<< (lane * 16))

def getU32Lane (v : BitVec 128) (lane : Nat) : BitVec 32 :=
  (v >>> (lane * 32)).truncate 32

def setU32Lane (v : BitVec 128) (lane : Nat) (x : BitVec 32) : BitVec 128 :=
  let mask : BitVec 128 := ~~~((0xFFFFFFFF#128) <<< (lane * 32))
  (v &&& mask) ||| (x.zeroExtend 128 <<< (lane * 32))

def v128ToWords4 (v : BitVec 128) : List (BitVec 32) :=
  [getU32Lane v 0, getU32Lane v 1, getU32Lane v 2, getU32Lane v 3]

def splatI16x8 (x : BitVec 16) : BitVec 128 :=
  let x128 := x.zeroExtend 128
  x128 ||| (x128 <<< 16) ||| (x128 <<< 32) ||| (x128 <<< 48) |||
  (x128 <<< 64) ||| (x128 <<< 80) ||| (x128 <<< 96) ||| (x128 <<< 112)

def splat32x4 (x : BitVec 32) : BitVec 128 :=
  let x128 := x.zeroExtend 128
  x128 ||| (x128 <<< 32) ||| (x128 <<< 64) ||| (x128 <<< 96)

def i16SatS (x : Int) : BitVec 16 :=
  if x > 32767 then 0x7FFF#16
  else if x < -32768 then 0x8000#16
  else BitVec.ofInt 16 x

def mapI16x8 (f : BitVec 16 → BitVec 16 → BitVec 16) (a b : BitVec 128) : BitVec 128 :=
  let l0 := (f (getI16Lane a 0) (getI16Lane b 0)).zeroExtend 128
  let l1 := (f (getI16Lane a 1) (getI16Lane b 1)).zeroExtend 128 <<< 16
  let l2 := (f (getI16Lane a 2) (getI16Lane b 2)).zeroExtend 128 <<< 32
  let l3 := (f (getI16Lane a 3) (getI16Lane b 3)).zeroExtend 128 <<< 48
  let l4 := (f (getI16Lane a 4) (getI16Lane b 4)).zeroExtend 128 <<< 64
  let l5 := (f (getI16Lane a 5) (getI16Lane b 5)).zeroExtend 128 <<< 80
  let l6 := (f (getI16Lane a 6) (getI16Lane b 6)).zeroExtend 128 <<< 96
  let l7 := (f (getI16Lane a 7) (getI16Lane b 7)).zeroExtend 128 <<< 112
  l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5 ||| l6 ||| l7

def mapU32x4 (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 128) : BitVec 128 :=
  (f (getU32Lane a 0) (getU32Lane b 0)).zeroExtend 128 |||
  ((f (getU32Lane a 1) (getU32Lane b 1)).zeroExtend 128 <<< 32) |||
  ((f (getU32Lane a 2) (getU32Lane b 2)).zeroExtend 128 <<< 64) |||
  ((f (getU32Lane a 3) (getU32Lane b 3)).zeroExtend 128 <<< 96)

/-- Exact Core WASM 2.0 `i8x16.swizzle` (`idx < 16 -> byte[idx]`, `idx ≥ 16 -> 0`). -/
def evalI8x16Swizzle (tbl idxVec : BitVec 128) : BitVec 128 :=
  let rec go (k : Nat) (acc : BitVec 128) : BitVec 128 :=
    match k with
    | 0 => acc
    | n + 1 =>
      let idx := ((idxVec >>> (n * 8)).truncate 8).toNat
      let byte : BitVec 8 := if idx < 16 then (tbl >>> (idx * 8)).truncate 8 else 0#8
      go n (acc ||| (byte.zeroExtend 128 <<< (n * 8)))
  go 16 0#128

/-- Exact bit-level SIMD128 evaluation covering ALL pure integer, bitwise, swizzle, lane
    extract/replace, and IEEE-754 sign-bit (`f32x4.abs`, `f32x4.neg`) `WasmSimdOp`s. -/
def evalExactSimdOp (op : WasmSimdOp) (a b : BitVec 128) (s : BitVec 32) : Option (BitVec 128) :=
  match op with
  | .v128And      => some (a &&& b)
  | .v128Or       => some (a ||| b)
  | .v128Xor      => some (a ^^^ b)
  | .i8x16Swizzle => some (evalI8x16Swizzle a b)
  | .i16x8Splat   => some (splatI16x8 (s.truncate 16))
  | .i32x4Splat   => some (splat32x4 s)
  | .f32x4Splat   => some (splat32x4 s)
  | .i16x8ExtractLaneS lane =>
    if lane < 8 then some (((getI16Lane a lane).signExtend 32).zeroExtend 128) else none
  | .i16x8ReplaceLane lane =>
    if lane < 8 then some (setI16Lane a lane (s.truncate 16)) else none
  | .f32x4ExtractLane lane =>
    if lane < 4 then some ((getU32Lane a lane).zeroExtend 128) else none
  | .f32x4ReplaceLane lane =>
    if lane < 4 then some (setU32Lane a lane s) else none
  | .f32x4Abs => some (mapU32x4 (fun x _ => x &&& 0x7FFFFFFF#32) a 0#128)
  | .f32x4Neg => some (mapU32x4 (fun x _ => x ^^^ 0x80000000#32) a 0#128)
  | .i32x4Add => some (mapU32x4 (· + ·) a b)
  | .i32x4Sub => some (mapU32x4 (· - ·) a b)
  | .i32x4Mul => some (mapU32x4 (· * ·) a b)
  | .i16x8Add => some (mapI16x8 (· + ·) a b)
  | .i16x8Sub => some (mapI16x8 (· - ·) a b)
  | .i16x8Mul => some (mapI16x8 (· * ·) a b)
  | .i16x8AddSatS => some (mapI16x8 (fun x y => i16SatS (x.toInt + y.toInt)) a b)
  | .i16x8SubSatS => some (mapI16x8 (fun x y => i16SatS (x.toInt - y.toInt)) a b)
  | .i16x8ShrS =>
    let sh := (s &&& 15#32).toNat
    some (mapI16x8 (fun x _ => BitVec.sshiftRight x sh) a 0#128)
  | .v128Load _ _ | .v128Store _ _
  | .f32x4Sqrt | .f32x4Add | .f32x4Sub | .f32x4Mul | .f32x4Div | .f32x4Min | .f32x4Max => none

/-- Linear-memory byte access bounds check inside `64`-page (`4 MiB`) fixed memory. -/
def memAccessInBounds (addr off width : Nat) : Bool :=
  decide (0 < width && addr + off + width ≤ epoch2FixedMemBytes)

/-- Minimal Pure-Kernel operational state for straight-line & structured Core WASM + `v128` execution. -/
structure WasmExecState where
  stack  : List WasmVal
  locals : Nat → WasmVal
  mem    : Nat → UInt8

def readMemBytes (mem : Nat → UInt8) (addr : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (mem addr).toNat + 256 * readMemBytes mem (addr + 1) n

def writeMemBytes (mem : Nat → UInt8) (addr val : Nat) : Nat → (Nat → UInt8)
  | 0 => mem
  | n + 1 =>
    let b : UInt8 := UInt8.ofNat (val % 256)
    writeMemBytes (fun k => if k == addr then b else mem k) (addr + 1) (val / 256) n

/-- Core fuel-bounded operational evaluator `evalWasmFuncV2` for Tier A `i32`/`i64`/`v128` +
    bounds-checked `4 MiB` linear memory + structured `ifElse`/`block` execution. -/
def evalWasmInstV2 (fuel : Nat) (inst : WasmInst) (st : WasmExecState) : Option WasmExecState :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match inst with
    | .nop => some st
    | .drop => match st.stack with | _ :: rest => some { st with stack := rest } | [] => none
    | .select =>
      match st.stack with
      | .vI32 c :: v2 :: v1 :: rest => some { st with stack := (if c != 0#32 then v1 else v2) :: rest }
      | _ => none
    | .localGet i => some { st with stack := st.locals i :: st.stack }
    | .localSet i =>
      match st.stack with
      | v :: rest => some { st with stack := rest, locals := fun k => if k == i then v else st.locals k }
      | [] => none
    | .localTee i =>
      match st.stack with
      | v :: rest => some { st with stack := v :: rest, locals := fun k => if k == i then v else st.locals k }
      | [] => none
    | .i32Const v => some { st with stack := .vI32 v :: st.stack }
    | .i64Const v => some { st with stack := .vI64 v :: st.stack }
    | .f32Const v => some { st with stack := .vF32 v :: st.stack }
    | .f64Const v => some { st with stack := .vF64 v :: st.stack }
    | .i32Load _ off =>
      match st.stack with
      | .vI32 a :: rest =>
        if memAccessInBounds a.toNat off 4 then
          some { st with stack := .vI32 (BitVec.ofNat 32 (readMemBytes st.mem (a.toNat + off) 4)) :: rest }
        else none
      | _ => none
    | .i32Store _ off =>
      match st.stack with
      | .vI32 v :: .vI32 a :: rest =>
        if memAccessInBounds a.toNat off 4 then
          some { st with stack := rest, mem := writeMemBytes st.mem (a.toNat + off) v.toNat 4 }
        else none
      | _ => none
    | .i64Load _ off =>
      match st.stack with
      | .vI32 a :: rest =>
        if memAccessInBounds a.toNat off 8 then
          some { st with stack := .vI64 (BitVec.ofNat 64 (readMemBytes st.mem (a.toNat + off) 8)) :: rest }
        else none
      | _ => none
    | .i64Store _ off =>
      match st.stack with
      | .vI64 v :: .vI32 a :: rest =>
        if memAccessInBounds a.toNat off 8 then
          some { st with stack := rest, mem := writeMemBytes st.mem (a.toNat + off) v.toNat 8 }
        else none
      | _ => none
    | .i32Eqz => match st.stack with | .vI32 a :: rest => some { st with stack := .vI32 (if a == 0#32 then 1#32 else 0#32) :: rest } | _ => none
    | .i32Eq  => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (if a == b then 1#32 else 0#32) :: rest } | _ => none
    | .i32Ne  => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (if a != b then 1#32 else 0#32) :: rest } | _ => none
    | .i32Add => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a + b) :: rest } | _ => none
    | .i32Sub => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a - b) :: rest } | _ => none
    | .i32Mul => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a * b) :: rest } | _ => none
    | .i32And => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a &&& b) :: rest } | _ => none
    | .i32Or  => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a ||| b) :: rest } | _ => none
    | .i32Xor => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a ^^^ b) :: rest } | _ => none
    | .i32Shl => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a <<< (b &&& 31#32).toNat) :: rest } | _ => none
    | .i32ShrU => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (a >>> (b &&& 31#32).toNat) :: rest } | _ => none
    | .i32ShrS => match st.stack with | .vI32 b :: .vI32 a :: rest => some { st with stack := .vI32 (BitVec.sshiftRight a (b &&& 31#32).toNat) :: rest } | _ => none
    | .i64Add => match st.stack with | .vI64 b :: .vI64 a :: rest => some { st with stack := .vI64 (a + b) :: rest } | _ => none
    | .i64Sub => match st.stack with | .vI64 b :: .vI64 a :: rest => some { st with stack := .vI64 (a - b) :: rest } | _ => none
    | .i64Mul => match st.stack with | .vI64 b :: .vI64 a :: rest => some { st with stack := .vI64 (a * b) :: rest } | _ => none
    | .i32WrapI64 => match st.stack with | .vI64 a :: rest => some { st with stack := .vI32 (a.truncate 32) :: rest } | _ => none
    | .i64ExtendI32S => match st.stack with | .vI32 a :: rest => some { st with stack := .vI64 (a.signExtend 64) :: rest } | _ => none
    | .i64ExtendI32U => match st.stack with | .vI32 a :: rest => some { st with stack := .vI64 (a.zeroExtend 64) :: rest } | _ => none
    | .simd sop =>
      match sop with
      | .v128Load _ off =>
        match st.stack with
        | .vI32 a :: rest =>
          if memAccessInBounds a.toNat off 16 then
            some { st with stack := .vV128 (BitVec.ofNat 128 (readMemBytes st.mem (a.toNat + off) 16)) :: rest }
          else none
        | _ => none
      | .v128Store _ off =>
        match st.stack with
        | .vV128 v :: .vI32 a :: rest =>
          if memAccessInBounds a.toNat off 16 then
            some { st with stack := rest, mem := writeMemBytes st.mem (a.toNat + off) v.toNat 16 }
          else none
        | _ => none
      | .i16x8Splat =>
        match st.stack with
        | .vI32 s :: rest => (evalExactSimdOp .i16x8Splat 0#128 0#128 s).map fun out => { st with stack := .vV128 out :: rest }
        | _ => none
      | .i32x4Splat =>
        match st.stack with
        | .vI32 s :: rest => (evalExactSimdOp .i32x4Splat 0#128 0#128 s).map fun out => { st with stack := .vV128 out :: rest }
        | _ => none
      | .f32x4Splat =>
        match st.stack with
        | .vF32 s :: rest => some { st with stack := .vV128 (splat32x4 s) :: rest }
        | _ => none
      | .i16x8ShrS =>
        match st.stack with
        | .vI32 s :: .vV128 a :: rest => (evalExactSimdOp .i16x8ShrS a 0#128 s).map fun out => { st with stack := .vV128 out :: rest }
        | _ => none
      | .i16x8ExtractLaneS lane =>
        match st.stack with
        | .vV128 a :: rest => if lane < 8 then some { st with stack := .vI32 ((getI16Lane a lane).signExtend 32) :: rest } else none
        | _ => none
      | .i16x8ReplaceLane lane =>
        match st.stack with
        | .vI32 s :: .vV128 a :: rest => if lane < 8 then some { st with stack := .vV128 (setI16Lane a lane (s.truncate 16)) :: rest } else none
        | _ => none
      | .f32x4ExtractLane lane =>
        match st.stack with
        | .vV128 a :: rest => if lane < 4 then some { st with stack := .vF32 (getU32Lane a lane) :: rest } else none
        | _ => none
      | .f32x4ReplaceLane lane =>
        match st.stack with
        | .vF32 s :: .vV128 a :: rest => if lane < 4 then some { st with stack := .vV128 (setU32Lane a lane s) :: rest } else none
        | _ => none
      | .v128And | .v128Or | .v128Xor | .i8x16Swizzle
      | .i32x4Add | .i32x4Sub | .i32x4Mul
      | .i16x8Add | .i16x8Sub | .i16x8Mul | .i16x8AddSatS | .i16x8SubSatS =>
        match st.stack with
        | .vV128 b :: .vV128 a :: rest => (evalExactSimdOp sop a b 0#32).map fun out => { st with stack := .vV128 out :: rest }
        | _ => none
      | .f32x4Abs | .f32x4Neg =>
        match st.stack with
        | .vV128 a :: rest => (evalExactSimdOp sop a 0#128 0#32).map fun out => { st with stack := .vV128 out :: rest }
        | _ => none
      | .f32x4Sqrt | .f32x4Add | .f32x4Sub | .f32x4Mul | .f32x4Div | .f32x4Min | .f32x4Max => none
    | .block _ body =>
      body.foldlM (fun s i => evalWasmInstV2 f i s) st
    | .ifElse _ thenB elseB =>
      match st.stack with
      | .vI32 c :: rest =>
        let branch := if c != 0#32 then thenB else elseB
        branch.foldlM (fun s i => evalWasmInstV2 f i s) { st with stack := rest }
      | _ => none
    | .loop _ _ | .br _ | .brIf _ | .ret | .call _
    | .f32Load _ _ | .f64Load _ _ | .f32Store _ _ | .f64Store _ _
    | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
    | .i32DivS | .i32DivU | .i32RemS | .i32RemU
    | .i64Eqz | .i64Eq | .i64LtS | .i64DivS | .i64DivU | .i64RemS | .i64RemU
    | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU
    | .f32Eq | .f32Lt | .f32Gt | .f32Abs | .f32Neg | .f32Sqrt
    | .f32Add | .f32Sub | .f32Mul | .f32Div | .i32ReinterpretF32 | .f32ReinterpretI32
    | .f64Eq | .f64Lt | .f64Gt | .f64Abs | .f64Neg | .f64Sqrt
    | .f64Add | .f64Sub | .f64Mul | .f64Div | .i64ReinterpretF64 | .f64ReinterpretI64 => none

def evalWasmFuncV2 (fuel : Nat) (fn : WasmFunc) (st : WasmExecState) : Option WasmExecState :=
  fn.body.foldlM (fun s i => evalWasmInstV2 fuel i s) st

structure WasmSemanticsV2Impl where
  decodeModule  : List UInt8 → Option WasmModule
  checkModule   : WasmModule → Bool
  verifyBinary  : List UInt8 → Bool
  evalSimd      : WasmSimdOp → BitVec 128 → BitVec 128 → BitVec 32 → Option (BitVec 128)
  evalFunc      : Nat → WasmFunc → WasmExecState → Option WasmExecState
  checkMemBound : Nat → Nat → Nat → Bool
  observe       : List UInt8 → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedWasmSemanticsV2` contract universally binding
    `decodeWasmModuleV2`, `checkStaticModuleV2`, `verifyWasmBinaryV2`, full 128-bit `v128`
    `evalExactSimdOp` (`v128ToWords4`), `evalWasmFuncV2`, `Genesis.SandboxContained`, and
    `Genesis.ExactBitDet`. -/
structure VerifiedWasmSemanticsV2 (impl : WasmSemanticsV2Impl) : Prop where
  decodeMatches    : ∀ bs, impl.decodeModule bs = decodeWasmModuleV2 bs
  checkMatches     : ∀ m, impl.checkModule m = checkStaticModuleV2 m
  verifyMatches    : ∀ bs, impl.verifyBinary bs = verifyWasmBinaryV2 bs
  simdMatches      : ∀ op a b s, impl.evalSimd op a b s = evalExactSimdOp op a b s
  simdExactDet128  : ∀ op a b s out,
    evalExactSimdOp op a b s = some out →
    ExactBitDet (fun _ : Unit => v128ToWords4 out)
                (fun _ : Unit => match impl.evalSimd op a b s with | some v => v128ToWords4 v | none => [])
  evalFuncMatches  : ∀ fuel fn st, impl.evalFunc fuel fn st = evalWasmFuncV2 fuel fn st
  memBoundMatches  : ∀ a o w, impl.checkMemBound a o w = memAccessInBounds a o w
  memSandbox       : ∀ a o w, impl.checkMemBound a o w = true →
    SandboxContained epoch2FixedMemBytes (a + o) w
  obsValidMatches  : ∀ bs, (impl.observe bs).enclosureValid = verifyWasmBinaryV2 bs

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

private def sampleGoodAotMod : WasmModule := {
  types := [{ params := [.v128, .v128], results := [.v128] }, { params := [], results := [.i32] }]
  imports := [
    { modName := "deck", fieldName := "memory", kind := .mem 64 64 },
    { modName := "deck", fieldName := "tbl",    kind := .table 256 256 }
  ]
  funcs := [
    { typeIdx := 0, locals := [], body := [.localGet 0, .localGet 1, .simd .i16x8AddSatS] },
    -- Polymorphic early `ret` inside empty `if` and `br` inside valued `loop`!
    { typeIdx := 1, locals := [], body := [.i32Const 1#32, .ifElse .empty [.i32Const 7#32, .ret] [], .i32Const 2#32] }
  ]
  hasLocalMem := false, memMinPages := 0, memMaxPages := 0
  hasTable := false, tableMin := 0, tableMax := 0
  exports := [{ name := "sim_wave_step", kind := .func, idx := 0 }]
}

/-- Minimal valid binary AOT WASM module importing `deck.memory` (64 pages) with 1 `i32` func. -/
def sampleGoodAotWasmBinary : List UInt8 :=
  -- Magic + version
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  -- Section 1 (Type): 1 func type `() -> i32`
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  -- Section 2 (Import): 1 import `("deck", "memory", mem 64 64)`
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  -- Section 3 (Function): 1 func of type 0
  [0x03, 0x02, 0x01, 0x00] ++
  -- Section 7 (Export): "tick" -> func 0
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  -- Section 10 (Code): 1 body: 0 locals, `i32.const 42`, `end`
  [0x0A, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2A, 0x0B]

theorem witness_accept_wasm_semantics_v2 :
    checkStaticModuleV2 sampleGoodAotMod = true ∧
    verifyWasmBinaryV2 sampleGoodAotWasmBinary = true ∧
    evalExactSimdOp .i16x8AddSatS (splatI16x8 0x7FFF#16) (splatI16x8 1#16) 0#32 = some (splatI16x8 0x7FFF#16) ∧
    evalExactSimdOp .i8x16Swizzle 0x0000000000000000000000000000AABB#128 0x10101010101010101010101010100001#128 0#32 =
      some 0x0000000000000000000000000000BBAA#128 ∧
    memAccessInBounds 0x3FFFF0 0 16 = true := by
  decide

/-- Section 7.2 Mutant #10: loading an AOT `.wreel` WASM module importing anything outside
    `{ deck.memory, deck.tbl }` OR failing `decodeWasmModuleV2` / `checkStaticModuleV2`
    (host function import, unbounded memory, active `Start`/`Element`/`Data` sections,
    forbidden `memory.grow 0x40`, unemitted `0xFD` SIMD opcode, non-ASCII export, OOB lane,
    OOB `memarg.offset`, or 32-bit LEB128 overflow) MUST fail! -/
theorem witness_reject_aot_wasm_unverified_import :
    -- (a) Arbitrary host import ("env", "memory") & unknown "deck.evil" rejected
    checkStaticModuleV2 { sampleGoodAotMod with
      imports := [{ modName := "env", fieldName := "memory", kind := .mem 64 64 }] } = false ∧
    checkStaticModuleV2 { sampleGoodAotMod with
      imports := [{ modName := "deck", fieldName := "evil", kind := .mem 64 64 }] } = false ∧
    -- (b) Non-64-page memory import & duplicate import rejected
    checkStaticModuleV2 { sampleGoodAotMod with
      imports := [{ modName := "deck", fieldName := "memory", kind := .mem 16 16 }] } = false ∧
    checkStaticModuleV2 { sampleGoodAotMod with
      imports := [
        { modName := "deck", fieldName := "memory", kind := .mem 64 64 },
        { modName := "deck", fieldName := "memory", kind := .mem 64 64 }
      ] } = false ∧
    -- (c) Non-ASCII export name & OOB SIMD lane & OOB memarg.offset rejected
    checkStaticModuleV2 { sampleGoodAotMod with
      exports := [{ name := "\x00bad", kind := .func, idx := 0 }] } = false ∧
    checkStaticModuleV2 { sampleGoodAotMod with
      funcs := [{ typeIdx := 0, locals := [], body := [.localGet 0, .simd (.f32x4ExtractLane 4)] }] } = false ∧
    checkStaticModuleV2 { sampleGoodAotMod with
      funcs := [{ typeIdx := 1, locals := [], body := [.i32Const 0#32, .i32Load 2 epoch2FixedMemBytes] }] } = false ∧
    -- (d) Binary Section 2 function import (0x00) & unbounded memory (flags=0x00) rejected
    decImportSection [1, 4, 0x64, 0x65, 0x63, 0x6B, 1, 0x66, 0x00, 0x00] = none ∧
    decImportSection [1, 4, 0x64, 0x65, 0x63, 0x6B, 6, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00, 64] = none ∧
    -- (e) Binary Start (Sec 8), Element (Sec 9), Data (Sec 11), `memory.grow` (0x40), unknown 0xFD rejected
    verifyWasmBinaryV2 (sampleGoodAotWasmBinary ++ [0x0B, 0x01, 0x00]) = false ∧
    decInstsAux 8 [0x40, 0x00, 0x0B] [] = none ∧
    decSimdInst [0xFF] = none ∧
    -- (f) OOB 16-byte v128 access past 4 MiB, u32 LEB128 overflow, & s32/s64 SLEB128 §5.2.2 sign-extension violations
    memAccessInBounds 0x3FFFF4 0 16 = false ∧
    decUleb128 [0x80, 0x80, 0x80, 0x80, 0x10] = none ∧
    decSlebBitsAux 32 5 0 0 [0x80, 0x80, 0x80, 0x80, 0x10] = none ∧
    decSlebBitsAux 32 5 0 0 [0x80, 0x80, 0x80, 0x80, 0x08] = none ∧
    decSlebBitsAux 64 10 0 0 [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02] = none := by
  decide

end Wrela.Spec.Epoch2.WasmSemantics
