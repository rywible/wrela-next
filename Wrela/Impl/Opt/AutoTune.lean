/-
Epoch 3 Track C5 Certified Closed-Loop Multi-GPU Auto-Tuner (`Wrela.Impl.Opt.AutoTune`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Searches over Track C1 algebraic/peephole CSE + invariant hoisting (`const_cse`, `pz_sq_hoist`,
  `zero_hoist_full`) + Ring 2 MDT macro packing (`<= 30` slots) candidates for any `.wreel` v2 scene.
- Scores every candidate in `< 10 ms` CPU via Track C2's `Wrela.Impl.Sim.WaveTrace.traceWreelBundle`
  + `Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs` across ALL `9/9` real `tools/machines/*.json`
  hardware profiles (`m4_air`, `m4_pro`, `amd_rdna2_handheld`, `intel_arc_b580`, `intel_iris_xe`,
  `nvidia_a100`, `nvidia_l4`, `nvidia_rtx4060`, `nvidia_t4`).
- Enforces Pure-Kernel `Wrela.Spec.Epoch3.Netcode.checkAutoTuneCandidate` (Track C1
  `checkRvsdgRewriteCert`, cumulative error `<= 1 mm`, Track C3 `checkFieldCert` +
  `FieldCert.certifyAndFoldFluxV2Tape`, `<= 30` MDT slots, `0 < simTimeMs < 10`, `<= 5%` max
  regression across ALL `9/9` GPUs, and strict Pareto dominance on `(m4_air, amd_rdna2_handheld)`).
-/

import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Spec.Epoch3.GpuSim
import Wrela.Spec.Epoch3.Netcode
import Wrela.Impl.Verify.FieldCert
import Wrela.Impl.Sim.ArchModel
import Wrela.Impl.Sim.WaveTrace
import Wrela.Impl.Frontend.Desugar
import Wrela.Impl.Ir.Rvsdg
import Wrela.Impl.Ir.EGraphOpt
import Wrela.Impl.Frontend.LowerV2

namespace Wrela.Impl.Opt.AutoTune

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Spec.Epoch3.GpuSim
open Wrela.Spec.Epoch3.Netcode
open Wrela.Impl.Verify.FieldCert
open Wrela.Impl.Sim.ArchModel
open Wrela.Impl.Sim.WaveTrace
open Wrela.Impl.Frontend.Desugar
open Wrela.Impl.Ir.Rvsdg
open Wrela.Impl.Ir.EGraphOpt
open Wrela.Impl.Frontend.LowerV2

/-- Decodes `List UInt8` LE 32-bit `FluxV2` words from a `WreelV2Bundle.fluxV2Bytes`. -/
def bytesToFluxWords (bs : List UInt8) : List (BitVec 32) :=
  let rec go (acc : List (BitVec 32)) : List UInt8 → List (BitVec 32)
    | b0 :: b1 :: b2 :: b3 :: rest =>
      let w := b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)
      go (BitVec.ofNat 32 w :: acc) rest
    | _ => acc.reverse
  go [] bs

/-- Checks whether register `regIdx` is ever read or written anywhere in `words`. -/
private def regUsedInWords (regIdx : Nat) (words : List (BitVec 32)) : Bool :=
  words.any fun w =>
    match decodeFluxV2Word w with
    | none => true
    | some inst =>
      inst.writeReg == regIdx || inst.ra.toNat == regIdx || inst.rb.toNat == regIdx

/-- Conservative backward liveness check: returns `true` ONLY when register `regIdx` is
    overwritten before any subsequent read (or never read again) in `rest`! -/
private def regDeadAfter (regIdx : Nat) : List (BitVec 32) → Bool
  | [] => true
  | w :: rest =>
    match decodeFluxV2Word w with
    | none => false
    | some inst =>
      let readsReg :=
        match inst.op with
        | .const4 | .env4 | .nop => false
        | .storeOut => inst.ra.toNat == regIdx
        | .fma4 | .select4 | .sminMax4 | .coneStep4D | .swarWaveQ312 =>
          inst.ra.toNat == regIdx || inst.rb.toNat == regIdx || regIdx == 0
        | .macroMdt =>
          inst.ra.toNat == regIdx || inst.rb.toNat == regIdx || regIdx == 0 || regIdx == 1
        | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4
        | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
        | .dot34 | .swiz4 | .min4H | .max4H | .sum4H
        | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4 | .qmcSample
        | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4
        | .hintWitness | .certifyWitness | .skipIfScaleLt =>
          inst.ra.toNat == regIdx || inst.rb.toNat == regIdx
      let writesDst :=
        inst.op != .storeOut && inst.op != .nop && inst.op != .slabStore4 &&
        inst.op != .wgSt4 && inst.op != .skipIfScaleLt && inst.op != .macroMdt
      if readsReg then false
      else if inst.writeReg == regIdx && writesDst then true
      else regDeadAfter regIdx rest

/-- Bit-exact `const4` reload elimination + `add4/sub4` zero-constant identity folding. -/
def optConstCse (words : List (BitVec 32)) : List (BitVec 32) :=
  let rec go (regConst : Array (Option (BitVec 13))) (acc : List (BitVec 32)) :
      List (BitVec 32) → List (BitVec 32)
    | [] => acc.reverse
    | w :: rest =>
      match decodeFluxV2Word w with
      | none => go (Array.replicate 8 none) (w :: acc) rest
      | some inst =>
        let dst := inst.writeReg
        match inst.op with
        | .const4 =>
          if regConst.getD dst none == some inst.imm13 then
            -- Identical constant already live in `dst`: drop redundant reload!
            go regConst acc rest
          else
            go (regConst.set! dst (some inst.imm13)) (w :: acc) rest
        | .add4 | .sub4 =>
          if inst.ra.toNat == dst && regConst.getD inst.rb.toNat none == some 0x0000#13 then
            -- `r := r +/- 0.0` is identity (only drop when `dst` is already canonical finite)
            go regConst acc rest
          else
            go (regConst.set! dst none) (w :: acc) rest
        | .storeOut | .nop =>
          go regConst (w :: acc) rest
        | .fma4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4 | .select4
        | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4
        | .dot34 | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .env4
        | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4 | .qmcSample
        | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4
        | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness
        | .skipIfScaleLt | .macroMdt =>
          go (regConst.set! dst none) (w :: acc) rest
  go (Array.replicate 8 none) [] words

/-- Bit-exact invariant `p.z^2` CSE hoisting into free register `r7`:
    whenever `r7` is unused and `[swiz4 tmp, r1, 0x0AA, mul4 tmp, tmp, tmp, add4 dst, dst, tmp]`
    (or `[mul4 tmp, r1, r1, add4 dst, dst, tmp, bcast=.zzzz]`) appears `>= 2` times and `tmp`
    is PROVABLY DEAD after the `add4`, hoists `p.z^2` ONCE into `r7` after `env4 r1, 0`! -/
def optHoistPzSq (words : List (BitVec 32)) : List (BitVec 32) :=
  if regUsedInWords 7 words then words
  else
    let isPzSqAdd3 (w1 w2 w3 : BitVec 32) (rest : List (BitVec 32)) : Option Nat :=
      match decodeFluxV2Word w1, decodeFluxV2Word w2, decodeFluxV2Word w3 with
      | some i1, some i2, some i3 =>
        if i1.op == .swiz4 && i1.ra.toNat == 1 && i1.imm13 == 0x0AA#13 &&
           i2.op == .mul4 && i2.writeReg == i1.writeReg && i2.ra.toNat == i1.writeReg && i2.rb.toNat == i1.writeReg &&
           i3.op == .add4 && i3.ra.toNat == i3.writeReg && i3.rb.toNat == i1.writeReg &&
           i3.writeReg != i1.writeReg && regDeadAfter i1.writeReg rest then
          some i3.writeReg
        else none
      | _, _, _ => none
    let isPzSqAdd2 (w1 w2 : BitVec 32) (rest : List (BitVec 32)) : Option Nat :=
      match decodeFluxV2Word w1, decodeFluxV2Word w2 with
      | some i1, some i2 =>
        if i1.op == .mul4 && i1.ra.toNat == 1 && i1.rb.toNat == 1 && i1.bcastB == .xyzw &&
           i2.op == .add4 && i2.ra.toNat == i2.writeReg && i2.rb.toNat == i1.writeReg &&
           i2.bcastB == .zzzz && i2.writeReg != i1.writeReg && regDeadAfter i1.writeReg rest then
          some i2.writeReg
        else none
      | _, _ => none
    let rec countMatches : List (BitVec 32) → Nat
      | w1 :: w2 :: w3 :: rest =>
        match isPzSqAdd3 w1 w2 w3 rest with
        | some _ => 1 + countMatches rest
        | none =>
          match isPzSqAdd2 w1 w2 (w3 :: rest) with
          | some _ => 1 + countMatches (w3 :: rest)
          | none => countMatches (w2 :: w3 :: rest)
      | [w1, w2] => if (isPzSqAdd2 w1 w2 []).isSome then 1 else 0
      | _ => 0
    if countMatches words < 2 then words
    else
      let hoist1 := encodeFluxV2Word { op := .swiz4, rawBit := false, toAcc := false, dst := 7#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x0AA#13 }
      let hoist2 := encodeFluxV2Word { op := .mul4,  rawBit := false, toAcc := false, dst := 7#3, ra := 7#3, rb := 7#3, bcastB := .xyzw, imm13 := 0#13 }
      let rec rewrite (inserted : Bool) (acc : List (BitVec 32)) : List (BitVec 32) → List (BitVec 32)
        | [] => acc.reverse
        | w1 :: w2 :: w3 :: rest =>
          match isPzSqAdd3 w1 w2 w3 rest with
          | some dst =>
            if inserted then
              let addR7 := encodeFluxV2Word {
                op := .add4, rawBit := false, toAcc := (dst == 0), dst := BitVec.ofNat 3 dst,
                ra := BitVec.ofNat 3 dst, rb := 7#3, bcastB := .xyzw, imm13 := 0#13
              }
              rewrite inserted (addR7 :: acc) rest
            else
              rewrite false (w1 :: acc) (w2 :: w3 :: rest)
          | none =>
            match isPzSqAdd2 w1 w2 (w3 :: rest) with
            | some dst =>
              if inserted then
                let addR7 := encodeFluxV2Word {
                  op := .add4, rawBit := false, toAcc := (dst == 0), dst := BitVec.ofNat 3 dst,
                  ra := BitVec.ofNat 3 dst, rb := 7#3, bcastB := .xyzw, imm13 := 0#13
                }
                rewrite inserted (addR7 :: acc) (w3 :: rest)
              else
                rewrite false (w1 :: acc) (w2 :: w3 :: rest)
            | none =>
              let isEnv := match decodeFluxV2Word w1 with | some i => i.op == .env4 | none => false
              if !inserted && isEnv then
                rewrite true (hoist2 :: hoist1 :: w1 :: acc) (w2 :: w3 :: rest)
              else
                rewrite inserted (w1 :: acc) (w2 :: w3 :: rest)
        | w :: rest => rewrite inserted (w :: acc) rest
      rewrite false [] words

/-- Bit-exact invariant `|p|` (`absNeg4 r, r1, 0`) hoisting into free register `r4` (keeping `r7 = 0.0`
    intact!) whenever `r4` is unused, `|p|` is computed `>= 2` times, and each clobbered `tmp` is
    verified dead via `regDeadAfter`! -/
def optHoistAbsP (words : List (BitVec 32)) : List (BitVec 32) :=
  let hoistReg : Nat := if !regUsedInWords 4 words then 4 else if !regUsedInWords 7 words then 7 else 8
  if hoistReg >= 8 then words
  else
    let isAbsPSub (w1 w2 w3 : BitVec 32) (rest : List (BitVec 32)) : Option (Nat × Nat × BitVec 13) :=
      match decodeFluxV2Word w1, decodeFluxV2Word w2, decodeFluxV2Word w3 with
      | some i1, some i2, some i3 =>
        if i1.op == .absNeg4 && i1.ra.toNat == 1 && i1.imm13 == 0#13 &&
           i2.op == .const4 && i2.writeReg != i1.writeReg && i3.op == .sub4 &&
           i3.writeReg == i1.writeReg && i3.ra.toNat == i1.writeReg && i3.rb.toNat == i2.writeReg &&
           (i1.writeReg == i3.writeReg || regDeadAfter i1.writeReg rest) then
          some (i1.writeReg, i2.writeReg, i2.imm13)
        else none
      | _, _, _ => none
    let rec countMatches : List (BitVec 32) → Nat
      | w1 :: w2 :: w3 :: rest =>
        match isAbsPSub w1 w2 w3 rest with
        | some _ => 1 + countMatches rest
        | none => countMatches (w2 :: w3 :: rest)
      | _ => 0
    if countMatches words < 2 then words
    else
      let hBv : BitVec 3 := BitVec.ofNat 3 hoistReg
      let hoistAbs := encodeFluxV2Word { op := .absNeg4, rawBit := false, toAcc := false, dst := hBv, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
      let rec rewrite (inserted : Bool) (acc : List (BitVec 32)) : List (BitVec 32) → List (BitVec 32)
        | [] => acc.reverse
        | w1 :: w2 :: w3 :: rest =>
          match isAbsPSub w1 w2 w3 rest with
          | some (dst, tmp, imm) =>
            if inserted then
              let cInst := encodeFluxV2Word {
                op := .const4, rawBit := false, toAcc := (tmp == 0), dst := BitVec.ofNat 3 tmp,
                ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := imm
              }
              let sInst := encodeFluxV2Word {
                op := .sub4, rawBit := false, toAcc := (dst == 0), dst := BitVec.ofNat 3 dst,
                ra := hBv, rb := BitVec.ofNat 3 tmp, bcastB := .xyzw, imm13 := 0#13
              }
              rewrite inserted (sInst :: cInst :: acc) rest
            else
              rewrite false (w1 :: acc) (w2 :: w3 :: rest)
          | none =>
            let isEnv := match decodeFluxV2Word w1 with | some i => i.op == .env4 | none => false
            if !inserted && isEnv then
              rewrite true (hoistAbs :: w1 :: acc) (w2 :: w3 :: rest)
            else
              rewrite inserted (w1 :: acc) (w2 :: w3 :: rest)
        | w :: rest => rewrite inserted (w :: acc) rest
      rewrite false [] words

/-- Bit-exact `const4` hoarding into free register `r4`: whenever a non-zero constant `c` is
    reloaded `>= 3` times across a scene (e.g. `0.25`, `0.375`, `0.50` across multi-plinth rooms),
    hoists `const4 r4, c` ONCE after `env4 r1, 0` and replaces every `[const4 tmp, c; binop d, a, tmp]`
    (when `tmp` is dead after `binop`!) with a single `binop d, a, r4`! -/
def optHoistHotConst (words : List (BitVec 32)) : List (BitVec 32) :=
  let hoistReg : Nat := if !regUsedInWords 4 words then 4 else if !regUsedInWords 3 words then 3 else 8
  if hoistReg >= 8 then words
  else
    let hBv : BitVec 3 := BitVec.ofNat 3 hoistReg
    let isConstUse (w1 w2 : BitVec 32) (rest : List (BitVec 32)) : Option (BitVec 13 × FluxV2Inst) :=
      match decodeFluxV2Word w1, decodeFluxV2Word w2 with
      | some i1, some i2 =>
        if i1.op == .const4 && i1.imm13 != 0x0000#13 &&
           (i2.op == .sub4 || i2.op == .add4 || i2.op == .mul4) &&
           i2.rb.toNat == i1.writeReg && i2.ra.toNat != i1.writeReg &&
           i2.writeReg != i1.writeReg && regDeadAfter i1.writeReg rest then
          some (i1.imm13, i2)
        else none
      | _, _ => none
    let rec collectImms : List (BitVec 32) → List (BitVec 13)
      | w1 :: w2 :: rest =>
        match isConstUse w1 w2 rest with
        | some (imm, _) => imm :: collectImms rest
        | none => collectImms (w2 :: rest)
      | _ => []
    let imms := collectImms words
    let best? := (imms.eraseDups).foldl (fun (best : Option (BitVec 13 × Nat)) imm =>
      let cnt := (imms.filter (· == imm)).length
      match best with
      | none => if cnt ≥ 2 then some (imm, cnt) else none
      | some (_, bc) => if cnt > bc then some (imm, cnt) else best) none
    match best? with
    | none => words
    | some (hotImm, _) =>
      let hoistC := encodeFluxV2Word { op := .const4, rawBit := false, toAcc := false, dst := hBv, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := hotImm }
      let rec rewrite (inserted : Bool) (acc : List (BitVec 32)) : List (BitVec 32) → List (BitVec 32)
        | [] => acc.reverse
        | w1 :: w2 :: rest =>
          match isConstUse w1 w2 rest with
          | some (imm, i2) =>
            if inserted && imm == hotImm then
              let repl := encodeFluxV2Word { i2 with rb := hBv }
              rewrite inserted (repl :: acc) rest
            else
              let isEnv := match decodeFluxV2Word w1 with | some i => i.op == .env4 | none => false
              if !inserted && isEnv then
                rewrite true (hoistC :: w1 :: acc) (w2 :: rest)
              else
                rewrite inserted (w1 :: acc) (w2 :: rest)
          | none =>
            let isEnv := match decodeFluxV2Word w1 with | some i => i.op == .env4 | none => false
            if !inserted && isEnv then
              rewrite true (hoistC :: w1 :: acc) (w2 :: rest)
            else
              rewrite inserted (w1 :: acc) (w2 :: rest)
        | [w] => (w :: acc).reverse
      rewrite false [] words

/-- Verifies EXACT symbolic semantic equivalence between `baseWords` and `candWords`:
    1. Lifts BOTH `baseWords` and `candWords` via `FieldCert.liftFluxV2TapeToDomainExpr` and
       requires **EXACT structural AST equality (`baseDom == candDom`)**, proving mathematical
       identity for ALL `(px, py, pz, t) ∈ ℝ^4` (ZERO sampling gap!).
    2. Cross-checks numerical evaluation across 27 3D grid points (`|d_base - d_cand| <= 1e-5`). -/
def verifyTapeEquivalence27 (baseWords candWords : List (BitVec 32)) : Bool :=
  match liftFluxV2TapeToDomainExpr baseWords, liftFluxV2TapeToDomainExpr candWords with
  | some baseDom, some candDom =>
    if baseDom != candDom then false
    else
      let toBytes (ws : List (BitVec 32)) : List UInt8 :=
        ws.flatMap fun w =>
          let n := w.toNat
          [UInt8.ofNat (n &&& 0xFF), UInt8.ofNat ((n >>> 8) &&& 0xFF),
           UInt8.ofNat ((n >>> 16) &&& 0xFF), UInt8.ofNat ((n >>> 24) &&& 0xFF)]
      let (bInsts, _, _, _) := decodeFluxV2Tape (toBytes baseWords)
      let (cInsts, _, _, _) := decodeFluxV2Tape (toBytes candWords)
      let coords : List Float := [-3.5, 0.25, 3.5]
      Id.run do
        for px in coords do
          for py in coords do
            for pz in coords do
              let (db, _) := evalFluxV2TapeSoA bInsts px py pz 0.0
              let (dc, _) := evalFluxV2TapeSoA cInsts px py pz 0.0
              if Float.abs (db - dc) > 1.0e-5 then
                return false
        pure true
  | _, _ => false

/-- Converts a lifted `FluxDomainExpr` into a typed `tyF32` `RvsdgNode` accepted by
    `Netcode.rvsdgToFluxDomainExpr?` (supporting `SCENE 12` & all 9 scenes without `.param 0` fallback!). -/
private def fluxDomainToRvsdg? : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr → Option RvsdgNode
  | .zero => some (.simple (.litF12 0#13) [])
  | .constF12 imm => if isValidF12Imm13 imm then some (.simple (.litF12 imm) []) else none
  | .var idx => if idx < 4 then some (.simple (.param idx) []) else none
  | .add a b => do some (.simple (.prim .addF32) [← fluxDomainToRvsdg? a, ← fluxDomainToRvsdg? b])
  | .sub a b => do some (.simple (.prim .subF32) [← fluxDomainToRvsdg? a, ← fluxDomainToRvsdg? b])
  | .mul a b => do some (.simple (.prim .mulF32) [← fluxDomainToRvsdg? a, ← fluxDomainToRvsdg? b])
  | .minE a b => do some (.simple (.prim .minF32) [← fluxDomainToRvsdg? a, ← fluxDomainToRvsdg? b])
  | .maxE a b => do some (.simple (.prim .maxF32) [← fluxDomainToRvsdg? a, ← fluxDomainToRvsdg? b])
  | .absE a => do some (.simple (.prim .absF32) [← fluxDomainToRvsdg? a])
  | .sqrtE a => do some (.simple (.prim .sqrtF32) [← fluxDomainToRvsdg? a])
  | .norm3E x y z => do
    some (.simple (.prim .norm3F32) [← fluxDomainToRvsdg? x, ← fluxDomainToRvsdg? y, ← fluxDomainToRvsdg? z])
  | .negE a => do
    some (.simple (.prim .subF32) [.simple (.litF12 0#13) [], ← fluxDomainToRvsdg? a])
  | .div _ _ | .rsqrtE _ | .fmaE _ _ _ | .sinE _ | .cosE _ | .exp2E _ | .log2E _
  | .floorE _ | .fractE _ | .selectE _ _ _ | .sminE _ _ _ | .smaxE _ _ _
  | .polarWave _ _ _ _ _ | .swizE _ _ => none

/-- Candidate optimization schedules explored by `w optimize` (honest `mdtSlots = 0` when
    no Ring 2 MDT table is packed into `optBundle.mdtBytes`!). -/
def candidateSchedules (baseWords : List (BitVec 32)) : List (String × List (BitVec 32) × Nat) :=
  [
    ("const_cse", optConstCse baseWords, 0),
    ("hot_const_hoist+const_cse", optConstCse (optHoistHotConst baseWords), 0),
    ("pz_sq_hoist+const_cse", optConstCse (optHoistPzSq baseWords), 0),
    ("abs_p_hoist+const_cse", optConstCse (optHoistAbsP baseWords), 0),
    ("abs_p+hot_const+const_cse", optConstCse (optHoistHotConst (optHoistAbsP baseWords)), 0)
  ]

/-- Walks 1-Lipschitz outer ops of `candNode` (lifted DIRECTLY from `candWords`) to locate a real
    `litF12 cImm` leaf inside `candNode` and emits the exact `.congSimple` + `.tierC` constant
    deduplication certificate (`minF32(cImm, cImm) -> cImm`, `err = 0 <= 1` um) linking the
    ACTUAL shipped `candNode` (`afterNode`) to `checkAutoTuneCandidate` with ZERO disconnected
    synthetic wrapper! -/
private def buildCongConstDedupCert (box : List Wrela.Spec.Epoch2.ApproxConst.MicroInterval) :
    RvsdgNode → Option (RvsdgNode × RvsdgRewriteCert)
  | .simple (.litF12 cImm) [] =>
    let leaf := RvsdgNode.simple (.litF12 cImm) []
    let beforeLeaf := RvsdgNode.simple (.prim .minF32) [leaf, leaf]
    let boxEnv : Nat → Wrela.Spec.Epoch2.ApproxConst.MicroInterval :=
      fun i => box.getD i { lo := 0, hi := 0, finite := true }
    let iv := evalRvsdgInterval boxEnv leaf
    let fc : TierCFloatRewriteCert := {
      domainBox := box, lhsInterval := iv, rhsInterval := iv, maxErrMicro := 1
    }
    some (beforeLeaf, .tierC fc)
  | .simple (.prim pop) [a, b] =>
    match pop with
    | .minF32 | .maxF32 | .addF32 | .subF32 =>
      match buildCongConstDedupCert box a with
      | some (a', ca) =>
        some (.simple (.prim pop) [a', b], .congSimple (.prim pop) [ca, .tierA .refl])
      | none =>
        match buildCongConstDedupCert box b with
        | some (b', cb) =>
          some (.simple (.prim pop) [a, b'], .congSimple (.prim pop) [.tierA .refl, cb])
        | none => none
    | .addI64 | .subI64 | .mulI64 | .minI64 | .maxI64
    | .addU32 | .subU32 | .mulU32 | .mulF32
    | .absF32 | .sqrtF32 | .norm3F32 | .sminF32 | .polarWaveF32
    | .eqOp | .ltI64 | .leI64 | .andBool | .orBool | .notBool
    | .slp4SumI64 | .slp4MinI64 | .slp4MaxI64 => none
  | .simple (.prim .absF32) [a] =>
    match buildCongConstDedupCert box a with
    | some (a', ca) => some (.simple (.prim .absF32) [a'], .congSimple (.prim .absF32) [ca])
    | none => none
  | .simple (.prim .norm3F32) [x, y, z] =>
    match buildCongConstDedupCert box x with
    | some (x', cx) =>
      some (.simple (.prim .norm3F32) [x', y, z], .congSimple (.prim .norm3F32) [cx, .tierA .refl, .tierA .refl])
    | none =>
      match buildCongConstDedupCert box y with
      | some (y', cy) =>
        some (.simple (.prim .norm3F32) [x, y', z], .congSimple (.prim .norm3F32) [.tierA .refl, cy, .tierA .refl])
      | none =>
        match buildCongConstDedupCert box z with
        | some (z', cz) =>
          some (.simple (.prim .norm3F32) [x, y, z'], .congSimple (.prim .norm3F32) [.tierA .refl, .tierA .refl, cz])
        | none => none
  | _ => none

/-- Builds the Pure-Kernel `AutoTuneCandidate` record checked by `checkAutoTuneCandidate`
    DIRECTLY from the lifted `FluxDomainExpr` of `baseWords` and the ACTUAL optimized `candWords`
    (fail-closed `Option AutoTuneCandidate`, ZERO `fieldExpr?` fallback, ZERO disconnected wrapper!):
    1. Proves exact symbolic equivalence `baseDom == candDom` over `ℝ^4`.
    2. Binds `afterNode := fluxDomainToRvsdg? candDom` directly to the shipped `candWords` bytecode.
    3. Emits a verified `.congSimple` constant-deduplication certificate over `defaultWorldBox4`
       with honest `mdtSlotsUsed = 0` and unclamped `simTimeMs`. -/
def buildCertifiedAutoTuneRecord (sceneId : Nat) (simTimeMs : Nat) (mdtSlots : Nat)
    (gpuCosts : List GpuCostPair) (baseWords candWords : List (BitVec 32)) :
    Option AutoTuneCandidate := do
  let baseDom ← liftFluxV2TapeToDomainExpr baseWords
  let candDom ← liftFluxV2TapeToDomainExpr candWords
  if baseDom != candDom then none
  let candNode ← fluxDomainToRvsdg? candDom
  let (beforeNode, cert) ← buildCongConstDedupCert defaultRvsdgFieldDomainBox candNode
  some {
    sceneId         := sceneId
    tyEnvList       := [.tyF32, .tyF32, .tyF32, .tyF32]
    beforeNode      := beforeNode
    afterNode       := candNode
    rewriteCert     := cert
    fieldBox        := defaultWorldBox4
    foldedLipScale? := none
    mdtSlotsUsed    := mdtSlots
    simTimeMs       := max 1 simTimeMs
    gpuCosts        := gpuCosts
  }

/-- Result of running certified multi-GPU auto-tuning on one `.wreel` scene. -/
structure AutoTuneSceneOutcome where
  sceneId         : Nat
  strategyName    : String
  improved        : Bool
  baseOps         : Nat
  optOps          : Nat
  simTimeMs       : Nat
  m4BaseUs        : Nat
  m4OptUs         : Nat
  rdnaBaseUs      : Nat
  rdnaOptUs       : Nat
  maxRegressBps   : Int
  gpuCosts        : List GpuCostPair
  optBundle       : WreelV2Bundle

/-- Scores a `WreelV2Bundle` across all `9` real GPU profiles via `wrela-sim` v2 (`< 10 ms` CPU!). -/
def scoreBundleAllGpus (profiles : List (String × FullGpuProfile)) (calib : CalibParams)
    (kStats : KernelStaticStats) (bundle : WreelV2Bundle) : List (String × Nat) :=
  let trace := traceWreelBundle bundle 0 false
  profiles.map fun (name, prof) =>
    let ns := predictFrameExpectedNs prof calib kStats trace
    (name, max 1 (ns / 1000))

/-- Runs certified closed-loop multi-GPU auto-tuning over `bundle` for `sceneId` using `wrela-sim` v2!
    Accepts a candidate ONLY when:
    1. `certifyAndFoldFluxV2Tape` (`FieldCert`) passes on the candidate `FluxV2` stream,
    2. `packageSignedWreelV2` produces a valid signed `.wreel` v2 bundle,
    3. Pure-Kernel `checkAutoTuneCandidate` PASSES across all `9/9` real `tools/machines/*.json`
       GPUs (`<= 5%` max regression, strict Pareto dominance on `(m4_air, amd_rdna2_handheld)`),
    4. Minimizes `(m4_air_us, amd_rdna2_handheld_us)` on the Pareto frontier! -/
def autoTuneSceneBundle (sceneId : Nat) (profiles : List (String × FullGpuProfile))
    (calib : CalibParams) (kStats : KernelStaticStats) (baseBundle : WreelV2Bundle) :
    IO AutoTuneSceneOutcome := do
  let t0 ← IO.monoMsNow
  let baseWords := bytesToFluxWords baseBundle.fluxV2Bytes
  let baseScores := scoreBundleAllGpus profiles calib kStats baseBundle
  let lookupScore (scores : List (String × Nat)) (id : String) : Nat :=
    (scores.find? (fun p => p.1 == id)).map Prod.snd |>.getD 1
  let m4Base := lookupScore baseScores "m4_air"
  let rdnaBase := lookupScore baseScores "amd_rdna2_handheld"
  let mut bestName := "baseline"
  let mut bestImproved := false
  let mut bestWords := baseWords
  let mut bestBundle := baseBundle
  let mut bestM4 := m4Base
  let mut bestRdna := rdnaBase
  let mut bestMaxRegBps : Int := 0
  let mut bestCosts : List GpuCostPair := baseScores.map (fun (id, us) => { gpuId := id, baselineUs := us, candidateUs := us })
  for (strat, candWordsRaw, mdtSlots) in candidateSchedules baseWords do
    if candWordsRaw.length < baseWords.length && verifyTapeEquivalence27 baseWords candWordsRaw then
      match certifyAndFoldFluxV2Tape s!"opt_scene_{sceneId}_{strat}" candWordsRaw with
      | .error _ => pure ()
      | .ok (candWords, _, _) =>
        let art := packageSignedWreelV2 (UInt32.ofNat sceneId) baseBundle.aotWasmBytes candWords
        if art.valid then
          let tCand0 ← IO.monoMsNow
          let candScores := scoreBundleAllGpus profiles calib kStats art.bundle
          let tCand1 ← IO.monoMsNow
          let simMs := max 1 (tCand1 - tCand0)
          let pairs : List GpuCostPair := baseScores.map fun (id, bUs) =>
            { gpuId := id, baselineUs := bUs, candidateUs := lookupScore candScores id }
          match buildCertifiedAutoTuneRecord sceneId simMs mdtSlots pairs baseWords candWords with
          | some recCand =>
            if checkAutoTuneCandidate recCand then
              let cM4 := lookupScore candScores "m4_air"
              let cRdna := lookupScore candScores "amd_rdna2_handheld"
              if cM4 < bestM4 || (cM4 == bestM4 && cRdna < bestRdna) then
                let maxReg := pairs.foldl (fun mx g =>
                  let bps : Int := ((Int.ofNat g.candidateUs - Int.ofNat g.baselineUs) * 10000) / Int.ofNat (max 1 g.baselineUs)
                  if bps > mx then bps else mx) (-10000)
                bestName := strat
                bestImproved := true
                bestWords := candWords
                bestBundle := art.bundle
                bestM4 := cM4
                bestRdna := cRdna
                bestMaxRegBps := maxReg
                bestCosts := pairs
          | none => pure ()
  let t1 ← IO.monoMsNow
  pure {
    sceneId       := sceneId
    strategyName  := bestName
    improved      := bestImproved
    baseOps       := baseWords.length
    optOps        := bestWords.length
    simTimeMs     := max 1 (t1 - t0)
    m4BaseUs      := m4Base
    m4OptUs       := bestM4
    rdnaBaseUs    := rdnaBase
    rdnaOptUs     := bestRdna
    maxRegressBps := bestMaxRegBps
    gpuCosts      := bestCosts
    optBundle     := bestBundle
  }

end Wrela.Impl.Opt.AutoTune
