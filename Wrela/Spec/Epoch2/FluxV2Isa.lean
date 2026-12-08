/-
Epoch 2 Compact `4 B` Accumulator-First `vec4` `FluxV2` Bytecode ISA Specification
(`Wrela.Spec.Epoch2.FluxV2Isa`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.ApproxConst}` only).
Single source of truth driving `Wrela/Impl/Wgsl/EmitFluxVm.lean` (ISA-generated optimal fixed
WGSL Tape-VM passes), `DeckOracle`, and `deck.wasm`'s synchronous `<= 260`-op `WTZ3` evaluator:
- Hot word (`32 b`): `6b op (0..63) | 1b raw_bit | 1b to_acc | 3b dst | 3b a | 3b b | 2b bcast_b | 13b imm13_or_ext`
- Ring 0 (`0..29`): exactly `30` core `vec4<f32>` / `vec4<u32>` ops (`<= 30` budget, including `SWIZ4`,
  `MIN4_H`/`MAX4_H`/`SUM4_H`, and `imm13`-selected `absNeg4` / `sminMax4`).
- Ring 1 (`32..44`): strictly the `13` Epoch 2 active & 100% parity-tested ops (zero deferred Stage 8 stubs!),
  each carrying its exact `WgslPassTag` set so `EmitFluxVm.lean` prunes every pass's `switch`.
- Ring 2 Escape (`63`): `30` per-`.wreel` PGO fused macro slots (`sub_op 0..29`).
- 3-Tier Hardware-Immunity tags (`tierAExact`, `tierBStrictRne`, `tierCOutwardWgsl`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst

namespace Wrela.Spec.Epoch2.FluxV2Isa

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst

/-- 2-bit hardware broadcast mode on operand `b` (`0` 36-select runtime swizzle tax on ALU ops). -/
inductive BcastMode where
  | xyzw
  | xxxx
  | yyyy
  | zzzz
  deriving DecidableEq, BEq

def BcastMode.code : BcastMode → BitVec 2
  | .xyzw => 0#2
  | .xxxx => 1#2
  | .yyyy => 2#2
  | .zzzz => 3#2

def BcastMode.ofCode (c : BitVec 2) : BcastMode :=
  if c == 0#2 then .xyzw
  else if c == 1#2 then .xxxx
  else if c == 2#2 then .yyyy
  else .zzzz

/-- 3-Tier Hardware-Immunity contract (Section 4.1). -/
inductive HardwareTier where
  | tierAExact       -- Exact integer & bitwise (CPU WASM + GPU WGSL)
  | tierBStrictRne   -- Strict IEEE-754 RNE (CPU WASM ONLY; banned in GPU WGSL!)
  | tierCOutwardWgsl -- Outward-rounded WGSL §14.6 envelope (GPU WGSL + continuous CPU)
  deriving DecidableEq, BEq

/-- Optimal minimal fixed WGSL pass tags generated directly from `FluxV2Isa.lean`. -/
inductive WgslPassTag where
  | visbuf
  | traceVm
  | continuumVm
  | lightingVm
  | present
  deriving DecidableEq, BEq

def allWgslPassTags : List WgslPassTag :=
  [.visbuf, .traceVm, .continuumVm, .lightingVm, .present]

def WgslPassTag.filename : WgslPassTag → String
  | .visbuf      => "web/deck_visbuf.wgsl"
  | .traceVm     => "web/deck_trace_vm.wgsl"
  | .continuumVm => "web/deck_continuum_vm.wgsl"
  | .lightingVm  => "web/deck_lighting_vm.wgsl"
  | .present     => "web/deck_present.wgsl"

def WgslPassTag.isVmPass : WgslPassTag → Bool
  | .visbuf      => false
  | .traceVm     => true
  | .continuumVm => true
  | .lightingVm  => true
  | .present     => false

def maxRing0Ops : Nat := 30
def maxRing2MdtSlots : Nat := 30
def maxWtz3SpellOps : Nat := 260
def maxTraceVmProgOps : Nat := 768    -- 3,072 B `sh_prog` = 768 × 4 B ops
def maxVmProgOps : Nat := 1024        -- 4,096 B `sh_prog` = 1,024 × 4 B ops
def maxRegFileVec4 : Nat := 9         -- `r0=acc, r1..r7 GP, r8 pool/scratch`

def WgslPassTag.maxProgOps : WgslPassTag → Nat
  | .visbuf      => 0
  | .traceVm     => maxTraceVmProgOps
  | .continuumVm => maxVmProgOps
  | .lightingVm  => maxVmProgOps
  | .present     => 0

/-- Closed Epoch 2 `FluxV2Op` enum (`0` wildcards, `0` deferred Stage 8 stubs):
    - `30` Ring 0 ops (`0..29`, strictly `<= 30`)
    - `13` Epoch 2 Ring 1 ops (`32..44`)
    - `1` Ring 2 PGO MDT escape (`63`, slots `0..29`)
    Total: `44` active & parity-tested constructors. -/
inductive FluxV2Op where
  -- Ring 0: Frozen Core `vec4<f32>` + `vec4<u32>` basis (`0..29`, 30 ops)
  | nop
  | fma4
  | add4
  | sub4
  | mul4
  | div4
  | min4
  | max4
  | absNeg4      -- imm13[0] = 0 -> abs4, 1 -> neg4
  | select4
  | sqrt4
  | rsqrt4
  | sinCos4
  | exp24
  | log24
  | floor4
  | fract4
  | dot34
  | sminMax4     -- imm13[0] = 0 -> smin4, 1 -> smax4
  | swiz4
  | min4H
  | max4H
  | sum4H
  | const4
  | env4
  | i32Add4
  | i32Sub4
  | i32Mul4
  | bitLogic4
  | bitShiftPop4
  -- Ring 1: Stage-Scoped Epoch 2 Domain & Boundary Extensions (`32..44`, 13 ops)
  | storeOut
  | slabLoad4
  | slabStore4
  | tex3dSampleLvl
  | tex2dSampleLvl
  | wgLd4
  | wgSt4
  | coneStep4D
  | swarWaveQ312
  | hintWitness
  | certifyWitness
  | qmcSample
  | skipIfScaleLt
  -- Ring 2: PGO Fused Macro Escape (`63`, `imm13` slot `0..29`)
  | macroMdt
  deriving DecidableEq, BEq

def allFluxV2Ops : List FluxV2Op := [
  .nop, .fma4, .add4, .sub4, .mul4, .div4, .min4, .max4,
  .absNeg4, .select4, .sqrt4, .rsqrt4, .sinCos4, .exp24, .log24, .floor4,
  .fract4, .dot34, .sminMax4, .swiz4, .min4H, .max4H, .sum4H, .const4,
  .env4, .i32Add4, .i32Sub4, .i32Mul4, .bitLogic4, .bitShiftPop4,
  .storeOut, .slabLoad4, .slabStore4, .tex3dSampleLvl, .tex2dSampleLvl, .wgLd4,
  .wgSt4, .coneStep4D, .swarWaveQ312, .hintWitness, .certifyWitness, .qmcSample,
  .skipIfScaleLt, .macroMdt
]

def FluxV2Op.code : FluxV2Op → BitVec 6
  | .nop            => 0#6
  | .fma4           => 1#6
  | .add4           => 2#6
  | .sub4           => 3#6
  | .mul4           => 4#6
  | .div4           => 5#6
  | .min4           => 6#6
  | .max4           => 7#6
  | .absNeg4        => 8#6
  | .select4        => 9#6
  | .sqrt4          => 10#6
  | .rsqrt4         => 11#6
  | .sinCos4        => 12#6
  | .exp24          => 13#6
  | .log24          => 14#6
  | .floor4         => 15#6
  | .fract4         => 16#6
  | .dot34          => 17#6
  | .sminMax4       => 18#6
  | .swiz4          => 19#6
  | .min4H          => 20#6
  | .max4H          => 21#6
  | .sum4H          => 22#6
  | .const4         => 23#6
  | .env4           => 24#6
  | .i32Add4        => 25#6
  | .i32Sub4        => 26#6
  | .i32Mul4        => 27#6
  | .bitLogic4      => 28#6
  | .bitShiftPop4   => 29#6
  | .storeOut       => 32#6
  | .slabLoad4      => 33#6
  | .slabStore4     => 34#6
  | .tex3dSampleLvl => 35#6
  | .tex2dSampleLvl => 36#6
  | .wgLd4          => 37#6
  | .wgSt4          => 38#6
  | .coneStep4D     => 39#6
  | .swarWaveQ312   => 40#6
  | .hintWitness    => 41#6
  | .certifyWitness => 42#6
  | .qmcSample      => 43#6
  | .skipIfScaleLt  => 44#6
  | .macroMdt       => 63#6

def FluxV2Op.ofCode (c : BitVec 6) : Option FluxV2Op :=
  if c == 0#6 then some .nop
  else if c == 1#6 then some .fma4
  else if c == 2#6 then some .add4
  else if c == 3#6 then some .sub4
  else if c == 4#6 then some .mul4
  else if c == 5#6 then some .div4
  else if c == 6#6 then some .min4
  else if c == 7#6 then some .max4
  else if c == 8#6 then some .absNeg4
  else if c == 9#6 then some .select4
  else if c == 10#6 then some .sqrt4
  else if c == 11#6 then some .rsqrt4
  else if c == 12#6 then some .sinCos4
  else if c == 13#6 then some .exp24
  else if c == 14#6 then some .log24
  else if c == 15#6 then some .floor4
  else if c == 16#6 then some .fract4
  else if c == 17#6 then some .dot34
  else if c == 18#6 then some .sminMax4
  else if c == 19#6 then some .swiz4
  else if c == 20#6 then some .min4H
  else if c == 21#6 then some .max4H
  else if c == 22#6 then some .sum4H
  else if c == 23#6 then some .const4
  else if c == 24#6 then some .env4
  else if c == 25#6 then some .i32Add4
  else if c == 26#6 then some .i32Sub4
  else if c == 27#6 then some .i32Mul4
  else if c == 28#6 then some .bitLogic4
  else if c == 29#6 then some .bitShiftPop4
  else if c == 32#6 then some .storeOut
  else if c == 33#6 then some .slabLoad4
  else if c == 34#6 then some .slabStore4
  else if c == 35#6 then some .tex3dSampleLvl
  else if c == 36#6 then some .tex2dSampleLvl
  else if c == 37#6 then some .wgLd4
  else if c == 38#6 then some .wgSt4
  else if c == 39#6 then some .coneStep4D
  else if c == 40#6 then some .swarWaveQ312
  else if c == 41#6 then some .hintWitness
  else if c == 42#6 then some .certifyWitness
  else if c == 43#6 then some .qmcSample
  else if c == 44#6 then some .skipIfScaleLt
  else if c == 63#6 then some .macroMdt
  else none

/-- Hardware-immunity tier classification for every `FluxV2Op` (`0` wildcards). -/
def FluxV2Op.tier : FluxV2Op → HardwareTier
  | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .slabLoad4 | .slabStore4 | .wgLd4 | .wgSt4 | .swarWaveQ312 | .qmcSample => .tierAExact
  | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .storeOut | .tex3dSampleLvl | .tex2dSampleLvl | .coneStep4D | .hintWitness
  | .certifyWitness | .skipIfScaleLt | .macroMdt => .tierCOutwardWgsl

/-- True iff `op` invokes a `workgroupBarrier()` or shared workgroup halo exchange (forbidden
    inside non-uniform `GAMMA` branches by `Genesis.UniformBarrier`). -/
def FluxV2Op.usesWorkgroupBarrier : FluxV2Op → Bool
  | .wgLd4 | .wgSt4 | .swarWaveQ312 | .coneStep4D => true
  | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
  | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
  | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
  | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl
  | .hintWitness | .certifyWitness | .qmcSample | .skipIfScaleLt | .macroMdt => false

/-- True iff `op` has a restricted real domain (`sqrt`/`rsqrt`/`log2`/`exp2`/`div`/`sminMax`)
    requiring explicit `RawCert.domainsValid` when executed with `rawBit = true`. -/
def FluxV2Op.needsDomainCert : FluxV2Op → Bool
  | .div4 | .sqrt4 | .rsqrt4 | .log24 | .exp24 | .sminMax4 => true
  | .nop | .fma4 | .add4 | .sub4 | .mul4 | .min4 | .max4 | .absNeg4
  | .select4 | .sinCos4 | .floor4 | .fract4 | .dot34 | .swiz4 | .min4H | .max4H
  | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
  | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
  | .skipIfScaleLt | .macroMdt => false

/-- True iff `op` implicitly reads accumulator `r0` (ternary accumulator-first ops). -/
def FluxV2Op.readsAcc : FluxV2Op → Bool
  | .fma4 | .select4 | .sminMax4 | .coneStep4D | .swarWaveQ312 => true
  | .nop | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
  | .wgSt4 | .hintWitness | .certifyWitness | .qmcSample | .skipIfScaleLt | .macroMdt => false

/-- True iff `op` is a pure Tier C float ALU op permitted to set `rawBit = true`. -/
def FluxV2Op.allowsRawBit : FluxV2Op → Bool
  | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .tex3dSampleLvl | .tex2dSampleLvl | .coneStep4D => true
  | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .storeOut | .slabLoad4 | .slabStore4 | .wgLd4 | .wgSt4 | .swarWaveQ312 | .qmcSample
  | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt => false

/-- Single-source-of-truth stage-opcode partitioning driving `Wrela/Impl/Wgsl/EmitFluxVm.lean`:
    returns true iff `op` is legal in `pass`'s generated pruned `switch (op)`. -/
def FluxV2Op.allowedInPass (op : FluxV2Op) (pass : WgslPassTag) : Bool :=
  if op.tier == .tierBStrictRne then false
  else
    match pass with
    | .visbuf | .present => false -- raster/display-only passes (zero VM loop!)
    | .traceVm =>
      match op with
      | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
      | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
      | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
      | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
      | .storeOut | .tex3dSampleLvl | .coneStep4D | .hintWitness | .certifyWitness
      | .qmcSample | .skipIfScaleLt | .macroMdt => true
      | .slabLoad4 | .slabStore4 | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .swarWaveQ312 => false
    | .continuumVm =>
      match op with
      | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
      | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
      | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
      | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
      | .storeOut | .slabLoad4 | .slabStore4 | .wgLd4 | .wgSt4 | .swarWaveQ312 => true
      | .tex3dSampleLvl | .tex2dSampleLvl | .coneStep4D | .hintWitness | .certifyWitness
      | .qmcSample | .skipIfScaleLt | .macroMdt => false
    | .lightingVm =>
      match op with
      | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
      | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
      | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
      | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
      | .storeOut | .slabLoad4 | .slabStore4 | .tex2dSampleLvl | .qmcSample | .macroMdt => true
      | .tex3dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
      | .hintWitness | .certifyWitness | .skipIfScaleLt => false

/-- Inline `f12` constant check in `imm13` (`[11] sign | [10:6] exp5 | [5:0] frac6`):
    rejects `exp5 == 0x1F` (NaN / ±Inf) AND `-0.0` (`0x0800`) so `const4` can never inject
    non-finite floats or negative zero! -/
def isValidF12Imm13 (imm13 : BitVec 13) : Bool :=
  ((imm13 >>> 6) &&& 0x1F#13) != 0x1F#13 &&
  (imm13 &&& 0x0FFF#13) != 0x0800#13

/-- Exact `4 B` (`u32`) compact accumulator-first `vec4` `FluxV2` instruction fields. -/
structure FluxV2Inst where
  op     : FluxV2Op
  rawBit : Bool
  toAcc  : Bool
  dst    : BitVec 3
  ra     : BitVec 3
  rb     : BitVec 3
  bcastB : BcastMode
  imm13  : BitVec 13
  deriving DecidableEq, BEq

def FluxV2Inst.writeReg (inst : FluxV2Inst) : Nat :=
  if inst.toAcc then 0 else inst.dst.toNat

/-- Bit-packs a `FluxV2Inst` into `4` bytes (`BitVec 32`):
    `[5:0] op | [6] raw | [7] to_acc | [10:8] dst | [13:11] ra | [16:14] rb | [18:17] bcast | [31:19] imm13`. -/
def encodeFluxV2Word (inst : FluxV2Inst) : BitVec 32 :=
  let o : BitVec 32 := inst.op.code.zeroExtend 32
  let r : BitVec 32 := if inst.rawBit then (1#32 <<< 6) else 0#32
  let t : BitVec 32 := if inst.toAcc then (1#32 <<< 7) else 0#32
  let d : BitVec 32 := inst.dst.zeroExtend 32 <<< 8
  let a : BitVec 32 := inst.ra.zeroExtend 32 <<< 11
  let b : BitVec 32 := inst.rb.zeroExtend 32 <<< 14
  let bc : BitVec 32 := inst.bcastB.code.zeroExtend 32 <<< 17
  let im : BitVec 32 := inst.imm13.zeroExtend 32 <<< 19
  o ||| r ||| t ||| d ||| a ||| b ||| bc ||| im

/-- Valid `(op, rawBit, imm13)` encoding check for `decodeFluxV2Word`:
    - `rawBit = true` is allowed ONLY on `op.allowsRawBit = true` (banned on `nop`, `storeOut`,
      `macroMdt`, `skipIfScaleLt`, `hintWitness`, `certifyWitness`, and ALL `tierAExact` ops!)
    - `macroMdt` requires `imm13 < 30`
    - `const4` requires finite `f12` (`isValidF12Imm13`)
    - `absNeg4` / `sminMax4` require `imm13 < 2`. -/
def instEncodingValid (op : FluxV2Op) (rawBit : Bool) (imm13 : BitVec 13) : Bool :=
  (!rawBit || op.allowsRawBit) &&
  match op with
  | .macroMdt => decide (imm13.toNat < maxRing2MdtSlots)
  | .const4 => isValidF12Imm13 imm13
  | .absNeg4 | .sminMax4 => decide (imm13.toNat < 2)
  | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
  | .floor4 | .fract4 | .dot34 | .swiz4 | .min4H | .max4H
  | .sum4H | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
  | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
  | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
  | .skipIfScaleLt => true

/-- Decodes a `4 B` `BitVec 32` word into `Option FluxV2Inst`. -/
def decodeFluxV2Word (w : BitVec 32) : Option FluxV2Inst :=
  match FluxV2Op.ofCode (w.truncate 6) with
  | none => none
  | some op =>
    let rawBit := ((w >>> 6) &&& 1#32) != 0#32
    let imm13 : BitVec 13 := (w >>> 19).truncate 13
    if !instEncodingValid op rawBit imm13 then none
    else
      some {
        op := op
        rawBit := rawBit
        toAcc := ((w >>> 7) &&& 1#32) != 0#32
        dst := (w >>> 8).truncate 3
        ra := (w >>> 11).truncate 3
        rb := (w >>> 14).truncate 3
        bcastB := BcastMode.ofCode ((w >>> 17).truncate 2)
        imm13 := imm13
      }

/-- Structured control regions ONLY (zero raw `PC` jumps) with Lean-proved multiplicative WCET
    and sequential composition `seq`. -/
inductive FluxV2Region where
  | hyperblock (words : List (BitVec 32))
  | seq        (first second : FluxV2Region)
  | gamma      (uniform : Bool) (thenReg elseReg : FluxV2Region)
  | theta      (trips : Nat) (body : FluxV2Region)
  deriving DecidableEq, BEq

def FluxV2Region.wcet : FluxV2Region → Nat
  | .hyperblock ws => ws.length
  | .seq a b => a.wcet + b.wcet
  | .gamma _ t e => 1 + max t.wcet e.wcet
  | .theta trips b => 1 + trips * (1 + b.wcet)

/-- Total static `4 B` instruction count across ALL branches (for `sh_prog` SRAM budget). -/
def FluxV2Region.staticOps : FluxV2Region → Nat
  | .hyperblock ws => ws.length
  | .seq a b => a.staticOps + b.staticOps
  | .gamma _ t e => 1 + t.staticOps + e.staticOps
  | .theta _ b => 1 + b.staticOps

/-- Helper: 1-bit mask for register `r ∈ 0..7`. -/
def regBit (r : Nat) : BitVec 8 := 1#8 <<< r

/-- Helper: checks none of the `n` skipped words contain `certifyWitness`, `storeOut`, `hintWitness`,
    `skipIfScaleLt`, or any workgroup-barrier op. -/
def skipWindowSafe (n : Nat) (ws : List (BitVec 32)) : Bool :=
  if n > ws.length then false
  else
    (ws.take n).all fun w =>
      match decodeFluxV2Word w with
      | none => false
      | some inst =>
        !inst.op.usesWorkgroupBarrier &&
        match inst.op with
        | .certifyWitness | .storeOut | .hintWitness | .skipIfScaleLt => false
        | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
        | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
        | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
        | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
        | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
        | .wgSt4 | .coneStep4D | .swarWaveQ312 | .qmcSample | .macroMdt => true

/-- Per-hyperblock stream validation enforcing ALL Epoch 2 safety invariants with per-register
    `hintMask : BitVec 8`, `rawDirty : BitVec 8` (registers still holding raw `-0.0` in the
    register file, cleared ONLY by clean register overwrites, never by `STORE_OUT`), and
    `rawUnflushed : BitVec 8` (raw outputs awaiting `STORE_OUT` exit canonicalization).
    Returns `some outRawDirty` on success so `validateFluxV2RegionAux` threads `rawDirty`
    soundly across `.seq`, `.gamma`, and `.theta`. -/
def validateFluxV2StreamState (pass : WgslPassTag) (rawCert : RawCert) (inDivergent : Bool)
    (inRawDirty : BitVec 8) (ws : List (BitVec 32)) : Option (BitVec 8) :=
  if !pass.isVmPass || ws.length > pass.maxProgOps then none
  else
    let rec go (hintMask rawDirty rawUnflushed : BitVec 8) : List (BitVec 32) → Option (BitVec 8)
      | [] => if hintMask == 0#8 && rawUnflushed == 0#8 then some rawDirty else none
      | w :: rest =>
        match decodeFluxV2Word w with
        | none => none
        | some inst =>
          if !inst.op.allowedInPass pass then none
          else if inDivergent && inst.op.usesWorkgroupBarrier then none
          else
            let rawOk :=
              if !inst.rawBit then true
              else
                rawCert.sound &&
                (!inst.op.needsDomainCert || rawCert.domainsValid) &&
                (match inst.op with
                 | .div4 => rawCert.hasDivOp
                 | .nop | .fma4 | .add4 | .sub4 | .mul4 | .min4 | .max4
                 | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
                 | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
                 | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
                 | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
                 | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
                 | .skipIfScaleLt | .macroMdt => true)
            if !rawOk then none
            else
              let raMask := regBit inst.ra.toNat
              let rbMask := regBit inst.rb.toNat
              let wMask := regBit inst.writeReg
              let inMask := raMask ||| rbMask ||| (if inst.op.readsAcc then regBit 0 else 0#8)
              match inst.op with
              | .nop =>
                go hintMask rawDirty rawUnflushed rest
              | .hintWitness =>
                if (hintMask &&& (inMask ||| wMask)) != 0#8 then none
                else if (rawDirty &&& inMask) != 0#8 then none
                else go (hintMask ||| wMask) (rawDirty &&& (~~~wMask)) (rawUnflushed &&& (~~~wMask)) rest
              | .certifyWitness =>
                -- In-place certification (`writeReg == ra`) overwrites the sole uncertified copy!
                if inst.writeReg != inst.ra.toNat then none
                else if (hintMask &&& raMask) == 0#8 then none
                else if (hintMask &&& (rbMask &&& (~~~raMask))) != 0#8 then none
                else if (rawDirty &&& inMask) != 0#8 then none
                else go (hintMask &&& (~~~raMask)) rawDirty rawUnflushed rest
              | .storeOut =>
                -- `STORE_OUT` canonicalizes `r[ra]` to output buffer (clears `ra` in `rawUnflushed`,
                -- but leaves `rawDirty` intact because `r[ra]` is NOT overwritten in-place!).
                if hintMask != 0#8 then none
                else go 0#8 rawDirty (rawUnflushed &&& (~~~raMask)) rest
              | .slabStore4 | .wgSt4 =>
                if hintMask != 0#8 || rawDirty != 0#8 || rawUnflushed != 0#8 then none
                else go 0#8 0#8 0#8 rest
              | .skipIfScaleLt =>
                if hintMask != 0#8 || rawDirty != 0#8 || rawUnflushed != 0#8 ||
                   !skipWindowSafe inst.imm13.toNat rest then none
                else go 0#8 0#8 0#8 rest
              | .macroMdt =>
                if hintMask != 0#8 || rawDirty != 0#8 || rawUnflushed != 0#8 then none
                else go 0#8 0#8 0#8 rest
              | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
              | .slabLoad4 | .wgLd4 | .swarWaveQ312 | .qmcSample =>
                if (hintMask &&& (inMask ||| wMask)) != 0#8 then none
                else if (rawDirty &&& inMask) != 0#8 then none
                else go hintMask (rawDirty &&& (~~~wMask)) (rawUnflushed &&& (~~~wMask)) rest
              | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
              | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
              | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
              | .sum4H | .const4 | .env4 | .tex3dSampleLvl | .tex2dSampleLvl
              | .coneStep4D =>
                if (hintMask &&& (inMask ||| wMask)) != 0#8 then none
                else
                  let outRaw := inst.rawBit || ((rawDirty &&& inMask) != 0#8)
                  let nextDirty := if outRaw then (rawDirty ||| wMask) else (rawDirty &&& (~~~wMask))
                  let nextUnflushed := if outRaw then (rawUnflushed ||| wMask) else (rawUnflushed &&& (~~~wMask))
                  go hintMask nextDirty nextUnflushed rest
    go 0#8 inRawDirty 0#8 ws

def validateFluxV2StreamAux (pass : WgslPassTag) (rawCert : RawCert) (inDivergent : Bool)
    (ws : List (BitVec 32)) : Bool :=
  (validateFluxV2StreamState pass rawCert inDivergent 0#8 ws).isSome

def validateFluxV2Stream (pass : WgslPassTag) (rawCert : RawCert) (ws : List (BitVec 32)) : Bool :=
  validateFluxV2StreamAux pass rawCert false ws

/-- Checks `Genesis.UniformBarrier` on a stream: no workgroup-barrier op under `inDivergent`,
    and no `skipIfScaleLt` non-uniform skip window covering a barrier op. -/
def streamBarrierUniform (inDivergent : Bool) : List (BitVec 32) → Bool
  | [] => true
  | w :: rest =>
    match decodeFluxV2Word w with
    | none => false
    | some inst =>
      if inDivergent && inst.op.usesWorkgroupBarrier then false
      else
        let skipOk :=
          match inst.op with
          | .skipIfScaleLt => skipWindowSafe inst.imm13.toNat rest
          | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4
          | .absNeg4 | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24
          | .floor4 | .fract4 | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H
          | .sum4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
          | .storeOut | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4
          | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
          | .macroMdt => true
        skipOk && streamBarrierUniform inDivergent rest

/-- Checks `Genesis.UniformBarrier` recursively across a `FluxV2Region`. -/
def regionBarrierUniform (inDivergent : Bool) : FluxV2Region → Bool
  | .hyperblock ws => streamBarrierUniform inDivergent ws
  | .seq a b => regionBarrierUniform inDivergent a && regionBarrierUniform inDivergent b
  | .gamma uniform t e =>
    let div' := inDivergent || !uniform
    regionBarrierUniform div' t && regionBarrierUniform div' e
  | .theta _ b => regionBarrierUniform inDivergent b

/-- True iff `reg` contains at least one workgroup-barrier op (`wgLd4`/`wgSt4`/`swarWaveQ312`/`coneStep4D`). -/
def regionHasBarrier : FluxV2Region → Bool
  | .hyperblock ws =>
    ws.any fun w =>
      match decodeFluxV2Word w with
      | none => false
      | some inst => inst.op.usesWorkgroupBarrier
  | .seq a b => regionHasBarrier a || regionHasBarrier b
  | .gamma _ t e => regionHasBarrier t || regionHasBarrier e
  | .theta _ b => regionHasBarrier b

/-- Height-8 Kleene fixed-point iterator over `BitVec 8` (at most 8 strict growths -> fuel 9). -/
def kleeneFix8 (step : BitVec 8 → Option (BitVec 8)) : Nat → BitVec 8 → Option (BitVec 8)
  | 0, _ => none
  | fuel + 1, cur =>
    match step cur with
    | none => none
    | some d =>
      let next := cur ||| d
      if next == cur then some cur
      else kleeneFix8 step fuel next

/-- Validates a structured `FluxV2Region` recursively, threading `rawDirty : BitVec 8` across
    `.seq`, `.gamma` (joining branches), and `.theta` (full height-8 Kleene fixed point over
    `BitVec 8` with fuel `9`, sound for arbitrary `trips ≥ 1`) so raw `-0.0` can never leak
    across loop iterations or region boundaries. -/
def validateFluxV2RegionState (pass : WgslPassTag) (rawCert : RawCert) (inDivergent : Bool)
    (inRawDirty : BitVec 8) : FluxV2Region → Option (BitVec 8)
  | .hyperblock ws => validateFluxV2StreamState pass rawCert inDivergent inRawDirty ws
  | .seq a b =>
    match validateFluxV2RegionState pass rawCert inDivergent inRawDirty a with
    | none => none
    | some d1 => validateFluxV2RegionState pass rawCert inDivergent d1 b
  | .gamma uniform t e =>
    let div' := inDivergent || !uniform
    match validateFluxV2RegionState pass rawCert div' inRawDirty t,
          validateFluxV2RegionState pass rawCert div' inRawDirty e with
    | some dt, some de => some (dt ||| de)
    | _, _ => none
  | .theta trips b =>
    if trips == 0 then none
    else if trips == 1 then
      validateFluxV2RegionState pass rawCert inDivergent inRawDirty b
    else
      kleeneFix8 (fun cur => validateFluxV2RegionState pass rawCert inDivergent cur b) 9 inRawDirty

def validateFluxV2Region (pass : WgslPassTag) (rawCert : RawCert) (maxWcet : Nat)
    (reg : FluxV2Region) : Bool :=
  pass.isVmPass &&
  decide (reg.staticOps ≤ pass.maxProgOps) &&
  decide (reg.wcet ≤ maxWcet) &&
  (validateFluxV2RegionState pass rawCert false 0#8 reg).isSome

/-- Checks `100%` (`N/N`) 3-oracle parity coverage across every constructor in `allFluxV2Ops`
    (blocks missing Ring 1 stubs!). -/
def allOpsParityCovered (covered : List FluxV2Op) : Bool :=
  allFluxV2Ops.all (fun op => covered.contains op)

/-- Executable `FluxV2` ISA implementation interface anchored to `GenesisObs`. -/
structure FluxV2IsaImpl where
  encode       : FluxV2Inst → BitVec 32
  decode       : BitVec 32 → Option FluxV2Inst
  validate     : WgslPassTag → RawCert → List (BitVec 32) → Bool
  validateReg  : WgslPassTag → RawCert → Nat → FluxV2Region → Bool
  stepWord     : FluxV2Inst → BitVec 32 → BitVec 32 → Option (BitVec 32)
  stepRegion   : FluxV2Region → Nat → Option Nat
  laneBarriers : WgslPassTag → FluxV2Region → Nat → List Bool
  coveredOps   : List FluxV2Op
  observe      : FluxV2Inst → BitVec 32 → BitVec 32 → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedFluxV2Isa` contract anchored directly to `impl`'s
    `stepWord`, `stepRegion` (`Genesis.WcetHalts`), `laneBarriers` (`Genesis.UniformBarrier`),
    `observe` (`Genesis.ExactBitDet`), and exact Tier A/QMC/exit-canonicalizer semantics. -/
structure VerifiedFluxV2Isa (impl : FluxV2IsaImpl) : Prop where
  encodeMatches    : ∀ i, impl.encode i = encodeFluxV2Word i
  decodeMatches    : ∀ w, impl.decode w = decodeFluxV2Word w
  roundtrip        : ∀ i, instEncodingValid i.op i.rawBit i.imm13 = true →
    impl.decode (impl.encode i) = some i
  validateMatches  : ∀ p c ws, impl.validate p c ws = validateFluxV2Stream p c ws
  regMatches       : ∀ p c m r, impl.validateReg p c m r = validateFluxV2Region p c m r
  fullCoverage     : allOpsParityCovered impl.coveredOps = true
  allOpsExecutable : ∀ inst, instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    ∀ a b, (impl.stepWord inst a b).isSome = true
  nopExact         : ∀ inst a b, inst.op = .nop → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some a
  i32AddExact      : ∀ inst a b, inst.op = .i32Add4 → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some (a + b)
  i32SubExact      : ∀ inst a b, inst.op = .i32Sub4 → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some (a - b)
  i32MulExact      : ∀ inst a b, inst.op = .i32Mul4 → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some (a * b)
  qmcExact         : ∀ inst a b, inst.op = .qmcSample → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some (evalQmcSampleU32 a b 1#32).1
  storeOutCanon    : ∀ inst a b, inst.op = .storeOut → instEncodingValid inst.op inst.rawBit inst.imm13 = true →
    impl.stepWord inst a b = some (canonicalizeZero32 a)
  wcetProgress     : ∀ (reg : FluxV2Region) k,
    impl.stepRegion reg k = match k with | 0 => none | n + 1 => some n
  wcetHalts        : ∀ (reg : FluxV2Region), WcetHalts (impl.stepRegion reg) reg.wcet reg.wcet
  uniformBarrier   : ∀ pass cert maxWcet reg lanes,
    impl.validateReg pass cert maxWcet reg = true →
    regionBarrierUniform false reg = true ∧
    impl.laneBarriers pass reg lanes = List.replicate lanes (regionHasBarrier reg) ∧
    UniformBarrier (impl.laneBarriers pass reg lanes)
  obsStepDet       : ∀ inst a b out,
    impl.stepWord inst a b = some out →
    ExactBitDet (fun _ : Unit => (impl.observe inst a b).outputWords)
                (fun _ : Unit => [canonicalizeZero32 out]) ∧
    (impl.observe inst a b).gpuBarrierUniform = true

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

private def okRawCert : RawCert := {
  inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := false,
  divisorInterval := { lo := 1000, hi := 2000, finite := true },
  hasExitNegZeroCan := true
}

private def okDivRawCert : RawCert := { okRawCert with hasDivOp := true }

theorem witness_accept_fluxv2_isa :
    let wHint := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCert := encodeFluxV2Word { op := .certifyWitness, rawBit := false, toAcc := false, dst := 1#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wAdd  := encodeFluxV2Word { op := .add4, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut  := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    validateFluxV2Stream .traceVm okRawCert [wHint, wCert, wAdd, wOut] = true ∧
    validateFluxV2Region .traceVm okRawCert 64 (.seq (.hyperblock [wHint, wCert]) (.hyperblock [wAdd, wOut])) = true ∧
    allOpsParityCovered allFluxV2Ops = true ∧
    (allFluxV2Ops.filter (fun op => op.code.toNat < 32)).length ≤ maxRing0Ops := by
  decide

/-- Section 7.2 Mutant #6: accepting a `HINT_WITNESS` result without executing in-place
    `CERTIFY_WITNESS` on the exact tainted register (including multi-hint collapse, wrong-register
    certify, out-of-place certify leaving tainted `r[ra]`, pre-certify read, `nop` taint-laundering,
    ternary `fma4`/`select4` accumulator reads, `macroMdt`, and `skipIfScaleLt` jump-over) MUST fail! -/
theorem witness_reject_unverified_hint_bypass :
    let wHint0 := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wHint1 := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wHint2 := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := false, dst := 2#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCert1 := encodeFluxV2Word { op := .certifyWitness, rawBit := false, toAcc := false, dst := 1#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCert1Oop := encodeFluxV2Word { op := .certifyWitness, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCert7 := encodeFluxV2Word { op := .certifyWitness, rawBit := false, toAcc := false, dst := 7#3, ra := 7#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wNop0  := encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wFma0  := encodeFluxV2Word { op := .fma4, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wMacro := encodeFluxV2Word { op := .macroMdt, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
    let wRead1 := encodeFluxV2Word { op := .add4, rawBit := false, toAcc := false, dst := 3#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wSkip1 := encodeFluxV2Word { op := .skipIfScaleLt, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 1#13 }
    let wOut   := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut1  := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    validateFluxV2Stream .traceVm okRawCert [wHint1, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint1, wHint2, wCert1, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint1, wCert1Oop, wOut1] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint1, wCert7, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint1, wRead1, wCert1, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint1, wSkip1, wCert1, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint0, wNop0, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint0, wFma0, wOut] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wHint0, wMacro, wOut] = false := by
  decide

/-- Section 7.2 Mutant #12: omitting ANY Ring 1 opcode from 3-oracle parity coverage MUST fail! -/
theorem witness_reject_unimplemented_ring1_stub :
    allOpsParityCovered (allFluxV2Ops.filter (fun op => op != .coneStep4D)) = false ∧
    allOpsParityCovered (allFluxV2Ops.filter (fun op => op != .swarWaveQ312)) = false := by
  decide

/-- Anti-bypass witness: `rawBit = true` after `STORE_OUT`, mid-stream & cross-hyperblock `.seq`
    `-0.0` laundering into `bitShiftPop4`/`slabStore4`/`qmcSample`, `.theta 3` multi-iteration
    shift-chain laundering, uncertified `div4`/`rsqrt4`/`macroMdt`, illegal `rawBit` on
    `skipIfScaleLt`/`storeOut`/`qmcSample`, non-finite/`-0.0` `const4`, divergent barrier,
    non-uniform skip over barrier, and raster-pass VM execution ALL MUST fail! -/
theorem witness_reject_fluxv2_security_bypasses :
    let wAddRaw0  := encodeFluxV2Word { op := .add4, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wAddRaw1  := encodeFluxV2Word { op := .add4, rawBit := true, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCopy12   := encodeFluxV2Word { op := .add4, rawBit := false, toAcc := false, dst := 2#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wBitPop1  := encodeFluxV2Word { op := .bitShiftPop4, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wBitPop2  := encodeFluxV2Word { op := .bitShiftPop4, rawBit := false, toAcc := true, dst := 0#3, ra := 2#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wQmc1     := encodeFluxV2Word { op := .qmcSample, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wQmcRaw   := encodeFluxV2Word { op := .qmcSample, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wDivRaw   := encodeFluxV2Word { op := .div4, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wRsqrtRaw := encodeFluxV2Word { op := .rsqrt4, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wMacroRaw := encodeFluxV2Word { op := .macroMdt, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wSkip1    := encodeFluxV2Word { op := .skipIfScaleLt, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 1#13 }
    let wSkipRaw  := encodeFluxV2Word { op := .skipIfScaleLt, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wConstNan := encodeFluxV2Word { op := .const4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x07C1#13 }
    let wConstNZ  := encodeFluxV2Word { op := .const4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x0800#13 }
    let wSlabSt1  := encodeFluxV2Word { op := .slabStore4, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wWave     := encodeFluxV2Word { op := .swarWaveQ312, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCone     := encodeFluxV2Word { op := .coneStep4D, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wNop      := encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut0     := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut1     := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut2     := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 2#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOutRaw   := encodeFluxV2Word { op := .storeOut, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    validateFluxV2Stream .traceVm okRawCert [wOut0, wAddRaw0] = false ∧
    validateFluxV2Stream .continuumVm okRawCert [wAddRaw1, wOut0, wSlabSt1] = false ∧
    validateFluxV2Stream .continuumVm okRawCert [wAddRaw1, wOut1, wSlabSt1] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wAddRaw1, wBitPop1, wOut0] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wAddRaw1, wOut1, wBitPop1] = false ∧
    validateFluxV2Stream .traceVm okRawCert [wAddRaw1, wQmc1, wOut1, wOut0] = false ∧
    validateFluxV2Region .traceVm okRawCert 64 (.seq (.hyperblock [wAddRaw1, wOut1]) (.hyperblock [wBitPop1])) = false ∧
    validateFluxV2Region .traceVm okRawCert 100 (.theta 3 (.hyperblock [wBitPop2, wCopy12, wOut2, wAddRaw1, wOut1])) = false ∧
    validateFluxV2Stream .traceVm okRawCert [wDivRaw, wOut0] = false ∧
    validateFluxV2Stream .traceVm { okDivRawCert with domainsValid := false } [wRsqrtRaw, wOut0] = false ∧
    decodeFluxV2Word wMacroRaw = none ∧
    decodeFluxV2Word wSkipRaw = none ∧
    decodeFluxV2Word wQmcRaw = none ∧
    decodeFluxV2Word wOutRaw = none ∧
    decodeFluxV2Word wConstNan = none ∧
    decodeFluxV2Word wConstNZ = none ∧
    regionBarrierUniform false (.hyperblock [wSkip1, wCone]) = false ∧
    validateFluxV2Region .continuumVm okRawCert 100 (.gamma false (.hyperblock [wWave]) (.hyperblock [wNop])) = false ∧
    validateFluxV2Region .visbuf okRawCert 100 (.theta 2 (.hyperblock [])) = false := by
  decide

end Wrela.Spec.Epoch2.FluxV2Isa
