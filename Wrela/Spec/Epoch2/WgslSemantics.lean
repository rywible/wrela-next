/-
Epoch 2 Algebraic Structural WGSL Tape-VM Semantics & Tier B GPU Ban Specification
(`Wrela.Spec.Epoch2.WgslSemantics`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.ApproxConst, Epoch2.FluxV2Isa, Epoch2.WgslVm}` only).
Replaces Epoch 1's slow string-based `by decide` witnesses with fast algebraic structural checks
(`< 2 s` in `leanchecker-paranoid` + `nanoda_bin`) over the ISA-derived fixed WGSL Tape-VM passes:
- Verifies each generated WGSL pass AST strictly matches its `WgslPassDesc`, pruned `switch (op)`
  arms, and Core WebGPU 1.0 limits (`0` per-scene WGSL compiles).
- Statically bans Tier B strict-RNE float ops (Dekker `EFT` / `f64`) on GPU WGSL!
- Enforces Tier A FTZ-immune integer bit-level `STORE_OUT` `-0.0 -> +0.0` canonicalization
  (`let u = bitcast<vec4<u32>>(v); select(u, vec4<u32>(0u), (u & vec4<u32>(0x7FFFFFFFu)) == vec4<u32>(0u))`)
  on every VM pass, preserving subnormals & Tier A integers across all `2^32` patterns!
- Section 7.2 Mandatory Negative Witness #8 (`witness_reject_wgsl_tier_b_fp`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.WgslVm

namespace Wrela.Spec.Epoch2.WgslSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm

/-- Algebraic model of a single generated `case <op>:` arm inside a WGSL Tape-VM `switch (op)`. -/
structure WgslSwitchArm where
  op               : FluxV2Op
  tier             : HardwareTier
  usesRawFastPath  : Bool
  canonicalizesOut : Bool
  hasBarrier       : Bool
  barrierUniform   : Bool
  deriving DecidableEq, BEq

/-- Validates a generated WGSL switch arm against `FluxV2Isa.lean`:
    1. Strictly bans `HardwareTier.tierBStrictRne` (Dekker `EFT` / strict RNE float) in GPU WGSL!
    2. `arm.tier` must match `arm.op.tier` and `arm.op.allowedInPass pass` must be `true`.
    3. `usesRawFastPath` is permitted ONLY when `arm.op.allowsRawBit = true`.
    4. `.storeOut` MUST set `canonicalizesOut = true` (FTZ-immune bit-level `-0.0 -> +0.0`).
    5. Any barrier op MUST declare `hasBarrier = true` AND `barrierUniform = true` (`UniformBarrier`). -/
def WgslSwitchArm.valid (pass : WgslPassTag) (arm : WgslSwitchArm) : Bool :=
  arm.tier != .tierBStrictRne &&
  arm.tier == arm.op.tier &&
  arm.op.allowedInPass pass &&
  (!arm.usesRawFastPath || arm.op.allowsRawBit) &&
  (match arm.op with
   | .storeOut => arm.canonicalizesOut
   | .nop | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
   | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
   | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
   | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
   | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4
   | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness | .qmcSample
   | .skipIfScaleLt | .macroMdt => true) &&
  (arm.hasBarrier == arm.op.usesWorkgroupBarrier) &&
  (!arm.hasBarrier || arm.barrierUniform)

/-- Algebraic AST of an ISA-derived fixed WGSL pass emitted by `EmitFluxVm.lean`. -/
structure WgslModuleAst where
  desc             : WgslPassDesc
  arms             : List WgslSwitchArm
  hasTierBFpHelper : Bool   -- true iff WGSL emits Tier B Dekker EFT / f64 RNE helper (FORBIDDEN!)
  hasStoreOutCanon : Bool   -- true iff `STORE_OUT` emits bit-level `u32` `-0.0 -> +0.0` canonicalizer
  hasF12Decode     : Bool
  deriving DecidableEq, BEq

def WgslModuleAst.valid (m : WgslModuleAst) : Bool :=
  m.desc.valid &&
  !m.hasTierBFpHelper &&
  (!m.desc.pass.isVmPass || (m.hasStoreOutCanon && m.hasF12Decode)) &&
  m.arms.map (fun a => a.op) == m.desc.switchOps &&
  m.arms.all (WgslSwitchArm.valid m.desc.pass)

/-- Canonical `WgslSwitchArm` builder derived straight from `FluxV2Op`. -/
def canonicalArm (op : FluxV2Op) : WgslSwitchArm := {
  op := op
  tier := op.tier
  usesRawFastPath := op.allowsRawBit
  canonicalizesOut := op == .storeOut
  hasBarrier := op.usesWorkgroupBarrier
  barrierUniform := true
}

def canonicalWgslAst (d : WgslPassDesc) : WgslModuleAst := {
  desc := d
  arms := d.switchOps.map canonicalArm
  hasTierBFpHelper := false
  hasStoreOutCanon := d.pass.isVmPass
  hasF12Decode := d.pass.isVmPass
}

/-- Exact Tier A FTZ-immune WGSL `STORE_OUT` canonicalizer:
    `let u = bitcast<vec4<u32>>(v); select(u, vec4<u32>(0u), (u & vec4<u32>(0x7FFFFFFFu)) == vec4<u32>(0u))`
    Bit-identical to `Genesis.canonicalizeZero32` across all `2^32` patterns (zero subnormal FTZ loss!). -/
def wgslCanonicalizeZero32 (bits : BitVec 32) : BitVec 32 :=
  if (bits &&& 0x7FFFFFFF#32) == 0#32 then 0x00000000#32 else bits

/-- Exact GPU WGSL Tier A / QMC / `storeOut` single-word evaluator for CPU↔GPU parity checks. -/
def evalWgslExactWord (inst : FluxV2Inst) (a b : BitVec 32) : Option (BitVec 32) :=
  match inst.op with
  | .nop       => some a
  | .i32Add4   => some (a + b)
  | .i32Sub4   => some (a - b)
  | .i32Mul4   => some (a * b)
  | .qmcSample => some (evalQmcSampleU32 a b 1#32).1
  | .storeOut  => some (wgslCanonicalizeZero32 a)
  | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
  | .select4 | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
  | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
  | .bitLogic4 | .bitShiftPop4 | .slabLoad4 | .slabStore4 | .tex3dSampleLvl
  | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312
  | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt => none

structure WgslSemanticsV2Impl where
  modules     : List WgslModuleAst
  validateAst : WgslModuleAst → Bool
  evalExact   : FluxV2Inst → BitVec 32 → BitVec 32 → Option (BitVec 32)
  canonZero   : BitVec 32 → BitVec 32
  observe     : WgslModuleAst → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedWgslSemanticsV2` contract anchored to `Genesis.ExactBitDet`,
    `Genesis.NoVramAlias`, `Genesis.UniformBarrier`, and universally quantified non-constant `GenesisObs`. -/
structure VerifiedWgslSemanticsV2 (impl : WgslSemanticsV2Impl) : Prop where
  validateMatches  : ∀ m, impl.validateAst m = m.valid
  suiteValid       : passSuiteValid (impl.modules.map fun m => m.desc) = true
  allModulesValid  : ∀ m, m ∈ impl.modules → m.valid = true
  noTierBOnGpu     : ∀ m, m ∈ impl.modules →
    m.hasTierBFpHelper = false ∧ ∀ a, a ∈ m.arms → a.tier ≠ .tierBStrictRne
  canonZeroExact   : ExactBitDet (fun x => [impl.canonZero x]) (fun x => [canonicalizeZero32 x])
  evalExactMatches : ∀ inst a b, impl.evalExact inst a b = evalWgslExactWord inst a b
  obsMatches       : ∀ m,
    (impl.observe m).vramDisjoint = slabsDisjoint m.desc.readSlabs m.desc.writeSlabs ∧
    (impl.observe m).gpuBarrierUniform = (m.desc.barriersUniform && m.arms.all fun a => !a.hasBarrier || a.barrierUniform) ∧
    (impl.observe m).enclosureValid = m.valid

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

theorem witness_accept_wgsl_semantics_v2 :
    let mods := canonicalEpoch2PassSuite.map canonicalWgslAst
    passSuiteValid (mods.map fun m => m.desc) = true ∧
    mods.all WgslModuleAst.valid = true ∧
    wgslCanonicalizeZero32 0x80000000#32 = 0x00000000#32 ∧
    wgslCanonicalizeZero32 0x3F800000#32 = 0x3F800000#32 ∧
    -- Verify FTZ-immune preservation of subnormals & NaN
    wgslCanonicalizeZero32 0x00000001#32 = 0x00000001#32 ∧
    wgslCanonicalizeZero32 0x80000001#32 = 0x80000001#32 ∧
    wgslCanonicalizeZero32 0x7FC00000#32 = 0x7FC00000#32 := by
  decide

/-- Section 7.2 Mutant #8: emitting Tier B RNE-fragile float ops (Dekker `EFT`) into GPU WGSL,
    omitting `STORE_OUT` `-0.0` canonicalization, or placing a non-uniform barrier MUST fail! -/
theorem witness_reject_wgsl_tier_b_fp :
    let traceDesc := {
      pass := .traceVm, requiredFeatures := [], storageBuffers := 4, maxBufBytes := 134217728,
      filteredTextures := 1, storageTextures := 0, workgroupSramBytes := 4096,
      regFileVec4Count := 9, keptSpillRegs := 0, readSlabs := [0, 1], writeSlabs := [2],
      switchOps := expectedPassSwitchOps .traceVm, barriersUniform := true
    }
    let goodTraceAst := canonicalWgslAst traceDesc
    let tierBArm : WgslSwitchArm := {
      op := .fma4, tier := .tierBStrictRne, usesRawFastPath := false,
      canonicalizesOut := false, hasBarrier := false, barrierUniform := true
    }
    let badStoreOutArm : WgslSwitchArm := {
      op := .storeOut, tier := .tierCOutwardWgsl, usesRawFastPath := false,
      canonicalizesOut := false, hasBarrier := false, barrierUniform := true
    }
    let nonUniformBarrierArm : WgslSwitchArm := {
      op := .coneStep4D, tier := .tierCOutwardWgsl, usesRawFastPath := false,
      canonicalizesOut := false, hasBarrier := true, barrierUniform := false
    }
    let rogueBarrierOnAluArm : WgslSwitchArm := {
      op := .add4, tier := .tierCOutwardWgsl, usesRawFastPath := false,
      canonicalizesOut := false, hasBarrier := true, barrierUniform := true
    }
    ({ goodTraceAst with hasTierBFpHelper := true }).valid = false ∧
    WgslSwitchArm.valid .traceVm tierBArm = false ∧
    ({ goodTraceAst with hasStoreOutCanon := false }).valid = false ∧
    WgslSwitchArm.valid .traceVm badStoreOutArm = false ∧
    WgslSwitchArm.valid .traceVm nonUniformBarrierArm = false ∧
    WgslSwitchArm.valid .traceVm rogueBarrierOnAluArm = false ∧
    tierBDekkerEftAllowed true true = false := by
  decide

end Wrela.Spec.Epoch2.WgslSemantics
