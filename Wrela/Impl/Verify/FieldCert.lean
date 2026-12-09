/-
Epoch 3 Track C3 Build-Time Nonsmooth Clarke-Lipschitz Field Certifier (`FieldCert`)
(`Wrela.Impl.Verify.FieldCert`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Lifts compiled `FluxV2` tapes into `FluxDomainExpr` (fusing `dot34(v,v) + sqrt4` into `norm3E`
  so `norm3(p)` containing `p = 0` certifies cleanly with `L = 1.0`!).
- Evaluates `ClarkeAffineJet4` over 4D domain boxes (`DomainBox4`).
- Folds `const4 r7, floor_f12(1 / L_b); mul4 r0, r0, r7` before `storeOut` whenever `1 < L_b <= 16384`.
- Aborts build with exact failing `(x, y, z, t)` box and AST diagnostic if `L_b` is unbounded,
  `L_b > 16384`, or any NaN/Inf path exists.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.VisualCert

namespace Wrela.Impl.Verify.FieldCert

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.VisualCert

/-- Symbolic 4-lane (`x, y, z, w`) register value tracked during `FluxV2` tape lifting.
    Tracks `sqTerms` (sum-of-squares components) so `sqrt(dot3(u,u))` and `sqrt(u*u + v*v)`
    fuse cleanly into nonsmooth Clarke-Lipschitz `norm3E` with zero `[-M^2, M^2]` interval wrapping! -/
structure SymVec4 where
  x : FluxDomainExpr
  y : FluxDomainExpr
  z : FluxDomainExpr
  w : FluxDomainExpr
  sqTerms  : List FluxDomainExpr := []
  sqTermsY : List FluxDomainExpr := []
  sqTermsZ : List FluxDomainExpr := []
  sqConst? : Option (BitVec 13) := none
  posConst? : Option (BitVec 13) := none

private def symZero : SymVec4 := { x := .zero, y := .zero, z := .zero, w := .zero }
private def symEnv0 : SymVec4 := { x := .var 0, y := .var 1, z := .var 2, w := .var 3 }

private def symBroadcast (e : FluxDomainExpr) (sqTerms : List FluxDomainExpr := [])
    (posConst? : Option (BitVec 13) := none) : SymVec4 :=
  { x := e, y := e, z := e, w := e, sqTerms := sqTerms, sqTermsY := sqTerms, sqTermsZ := sqTerms, posConst? := posConst? }

private def applySymBcast (v : SymVec4) (m : BcastMode) : SymVec4 :=
  match m with
  | .xyzw => v
  | .xxxx => { x := v.x, y := v.x, z := v.x, w := v.x, sqTerms := v.sqTerms, sqTermsY := v.sqTerms, sqTermsZ := v.sqTerms, sqConst? := v.sqConst?, posConst? := v.posConst? }
  | .yyyy => { x := v.y, y := v.y, z := v.y, w := v.y, sqTerms := v.sqTermsY, sqTermsY := v.sqTermsY, sqTermsZ := v.sqTermsY, sqConst? := v.sqConst?, posConst? := v.posConst? }
  | .zzzz => { x := v.z, y := v.z, z := v.z, w := v.z, sqTerms := v.sqTermsZ, sqTermsY := v.sqTermsZ, sqTermsZ := v.sqTermsZ, sqConst? := v.sqConst?, posConst? := v.posConst? }

private def symLane (v : SymVec4) (sel : Nat) : FluxDomainExpr :=
  match sel &&& 3 with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z
  | _ => v.w

private def mapSym1 (f : FluxDomainExpr → FluxDomainExpr) (v : SymVec4) : SymVec4 :=
  { x := f v.x, y := f v.y, z := f v.z, w := f v.w }

private def mapSym2 (f : FluxDomainExpr → FluxDomainExpr → FluxDomainExpr) (a b : SymVec4) : SymVec4 :=
  { x := f a.x b.x, y := f a.y b.y, z := f a.z b.z, w := f a.w b.w }

/-- Lifts a compiled `FluxV2` word stream into a scalar `FluxDomainExpr` (channel `x` of `storeOut`),
    fusing `dot34(v, v)` followed by `sqrt4` into `FluxDomainExpr.norm3E` so `norm3(p)` containing
    `p = 0` certifies with `L = 1.0` and zero `1 / sqrt(0)` blowup! -/
def liftFluxV2TapeToDomainExpr (words : List (BitVec 32)) : Option FluxDomainExpr :=
  Id.run do
    -- Exact match with `EmitFluxVm.lean:328-335`: `r0 = env0`, `r1 = env0`, `r2..r7 = 0.0`!
    let mut regs : Array SymVec4 := #[symEnv0, symEnv0, symZero, symZero, symZero, symZero, symZero, symZero]
    let symEnv1 : SymVec4 := { x := .var 0, y := .var 1, z := .var 2, w := .constF12 0x03C0#13 }
    let mut outExpr : Option FluxDomainExpr := none
    for w in words do
      match decodeFluxV2Word w with
      | none => return none
      | some di =>
        let va := regs[di.ra.toNat]?.getD symZero
        let vb := applySymBcast (regs[di.rb.toNat]?.getD symZero) di.bcastB
        let r0Acc := regs[0]?.getD symZero
        let imm := di.imm13
        let immN := imm.toNat
        let mut res : SymVec4 := symZero
        let mut writeDst : Bool := true
        match di.op with
        | .env4 =>
          if immN == 0 then res := symEnv0
          else if immN == 1 then res := symEnv1
          else return none
        | .const4 =>
          let pc := if isFiniteF12 imm && decodeF12Micro imm > 0 then some imm else none
          res := symBroadcast (.constF12 imm) [] pc
        | .add4 =>
          let base := mapSym2 FluxDomainExpr.add va vb
          let combSq (a b : List FluxDomainExpr) : List FluxDomainExpr :=
            if !a.isEmpty && !b.isEmpty then a ++ b else []
          let sqX := combSq va.sqTerms vb.sqTerms
          let sqY := combSq va.sqTermsY vb.sqTermsY
          let sqZ := combSq va.sqTermsZ vb.sqTermsZ
          if !sqX.isEmpty || !sqY.isEmpty || !sqZ.isEmpty then
            match va.sqConst?, vb.sqConst? with
            | none, none =>
              res := { base with sqTerms := sqX, sqTermsY := sqY, sqTermsZ := sqZ, sqConst? := none }
            | some c, none =>
              res := { base with sqTerms := sqX, sqTermsY := sqY, sqTermsZ := sqZ, sqConst? := some c }
            | none, some c =>
              res := { base with sqTerms := sqX, sqTermsY := sqY, sqTermsZ := sqZ, sqConst? := some c }
            | some _, some _ =>
              -- Never drop positive constants when both operands carry `sqConst?`: fall back to exact `base`!
              res := base
          else if !va.sqTerms.isEmpty && vb.posConst?.isSome && va.sqConst?.isNone then
            res := { base with sqTerms := va.sqTerms, sqConst? := vb.posConst? }
          else if !vb.sqTerms.isEmpty && va.posConst?.isSome && vb.sqConst?.isNone then
            res := { base with sqTerms := vb.sqTerms, sqConst? := va.posConst? }
          else
            res := base
        | .sub4 =>
          res := mapSym2 FluxDomainExpr.sub va vb
        | .mul4 =>
          let base := mapSym2 FluxDomainExpr.mul va vb
          if di.ra == di.rb && di.bcastB == .xyzw then
            res := { base with sqTerms := [va.x], sqTermsY := [va.y], sqTermsZ := [va.z] }
          else
            res := base
        | .div4 =>
          res := mapSym2 FluxDomainExpr.div va vb
        | .min4 =>
          res := mapSym2 FluxDomainExpr.minE va vb
        | .max4 =>
          res := mapSym2 FluxDomainExpr.maxE va vb
        | .absNeg4 =>
          res := if (immN &&& 1) != 0 then mapSym1 FluxDomainExpr.negE va else mapSym1 FluxDomainExpr.absE va
        | .select4 =>
          let r0 := regs[0]?.getD symZero
          res := {
            x := .selectE r0.x va.x vb.x
            y := .selectE r0.y va.y vb.y
            z := .selectE r0.z va.z vb.z
            w := .selectE r0.w va.w vb.w
          }
        | .sqrt4 =>
          let normBase? : Option FluxDomainExpr :=
            match va.sqTerms with
            | [u] => some (.absE u)
            | [u, v] => some (.norm3E u .zero v)
            | [u, v, w] => some (.norm3E u v w)
            | _ => none
          -- Preserve exact per-lane `.sqrtE` on lanes `y, z, w` (never clobber lanes `y/z/w` with lane `x`!)
          match normBase?, va.sqConst? with
          | some nb, none =>
            res := { x := nb, y := .sqrtE va.y, z := .sqrtE va.z, w := .sqrtE va.w }
          | some nb, some cImm =>
            res := { x := .norm3E nb (.sqrtE (.constF12 cImm)) .zero,
                     y := .sqrtE va.y, z := .sqrtE va.z, w := .sqrtE va.w }
          | none, _ =>
            res := mapSym1 FluxDomainExpr.sqrtE va
        | .rsqrt4 =>
          res := mapSym1 FluxDomainExpr.rsqrtE va
        | .fma4 =>
          -- Exact match with `EmitFluxVm.lean:157` & `FluxV2Op.readsAcc`: `fma(va, vb, r0)`!
          res := {
            x := .fmaE va.x vb.x r0Acc.x
            y := .fmaE va.y vb.y r0Acc.y
            z := .fmaE va.z vb.z r0Acc.z
            w := .fmaE va.w vb.w r0Acc.w
          }
        | .sinCos4 =>
          res := if (immN &&& 1) != 0 then mapSym1 FluxDomainExpr.cosE va else mapSym1 FluxDomainExpr.sinE va
        | .exp24 =>
          res := mapSym1 FluxDomainExpr.exp2E va
        | .log24 =>
          res := mapSym1 FluxDomainExpr.log2E va
        | .floor4 =>
          res := mapSym1 FluxDomainExpr.floorE va
        | .fract4 =>
          res := mapSym1 FluxDomainExpr.fractE va
        | .dot34 =>
          let d3 := FluxDomainExpr.add (FluxDomainExpr.add (.mul va.x vb.x) (.mul va.y vb.y)) (.mul va.z vb.z)
          let d := if (immN &&& 1) != 0 then .add d3 (.mul va.w vb.w) else d3
          let sqs := if di.ra == di.rb && di.bcastB == .xyzw && (immN &&& 1) == 0 then [va.x, va.y, va.z] else []
          res := symBroadcast d sqs
        | .sminMax4 =>
          -- Locked `FluxV2Isa.instEncodingValid` requires `imm13 < 2` (`0` = smin, `1` = smax);
          -- `EmitFluxVm`/`WaveTrace`/`FluxV2Oracle` all clamp `k = max(decode_f12(imm13 >> 1), 0.02)` (`0x0264#13`).
          let kImm : BitVec 13 := 0x0264#13
          res := if (immN &&& 1) != 0 then mapSym2 (fun a b => .smaxE a b kImm) va vb
                 else mapSym2 (fun a b => .sminE a b kImm) va vb
        | .swiz4 =>
          res := {
            x := symLane va (immN &&& 3)
            y := symLane va ((immN >>> 2) &&& 3)
            z := symLane va ((immN >>> 4) &&& 3)
            w := symLane va ((immN >>> 6) &&& 3)
          }
        | .min4H =>
          res := symBroadcast (.minE (.minE va.x va.y) (.minE va.z va.w))
        | .max4H =>
          res := symBroadcast (.maxE (.maxE va.x va.y) (.maxE va.z va.w))
        | .sum4H =>
          res := symBroadcast (.add (.add va.x va.y) (.add va.z va.w))
        | .storeOut =>
          -- Exact match with `EmitFluxVm.lean:242-243`: stop immediately on FIRST `storeOut`!
          outExpr := some va.x
          break
        | .nop =>
          writeDst := false
        | .hintWitness | .certifyWitness | .skipIfScaleLt
        | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
        | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl
        | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312 | .qmcSample | .macroMdt =>
          -- Fail closed on discontinuous/control-flow/state-mutating/unmodeled opcodes!
          return none
        if writeDst && di.writeReg < regs.size then
          regs := regs.set! di.writeReg res
    pure outExpr

/-- Canonical world verification bounding box `[-8, 8]^3 × [0, 1]` (meters in micro-units). -/
def defaultWorldBox4 : DomainBox4 := {
  xLo := -8000000, xHi := 8000000
  yLo := -8000000, yHi := 8000000
  zLo := -8000000, zHi := 8000000
  tLo := 0, tHi := 1000000
}

private def insertLipScaleBeforeStoreOut (scaleImm : BitVec 13) : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | w :: rest =>
    match decodeFluxV2Word w with
    | some di =>
      if di.op == .storeOut then
        let outReg := di.ra.toNat
        let tmpReg := if outReg == 7 then 6 else 7
        let constWord := encodeFluxV2Word {
          op := .const4, rawBit := false, toAcc := false,
          dst := BitVec.ofNat 3 tmpReg, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := scaleImm
        }
        let mulWord := encodeFluxV2Word {
          op := .mul4, rawBit := false, toAcc := false,
          dst := BitVec.ofNat 3 outReg, ra := BitVec.ofNat 3 outReg, rb := BitVec.ofNat 3 tmpReg,
          bcastB := .xyzw, imm13 := 0#13
        }
        constWord :: mulWord :: w :: rest
      else w :: insertLipScaleBeforeStoreOut scaleImm rest
    | none => w :: insertLipScaleBeforeStoreOut scaleImm rest

/-- Build-time `FieldCert` pass on a compiled `FluxV2` tape:
    1. Lifts tape to `FluxDomainExpr` (with fused `norm3E`) and evaluates `ClarkeAffineJet4` on `box`.
    2. Aborts with exact failing box if NaN/Inf or unbounded Lipschitz (`floor`/`fract`/straddling `select`).
    3. If `L_b > 1.0`, computes exact dyadic downward `floor_f12(1 / L_b)` and folds `MUL4 r0, floor_f12(1/L_b)`
       immediately before `storeOut` (aborting fail-closed if `L_b > 16384`). -/
def certifyAndFoldFluxV2Tape (label : String) (words : List (BitVec 32))
    (box : DomainBox4 := defaultWorldBox4) : Except String (List (BitVec 32) × ClarkeAffineJet4 × Option (BitVec 13)) :=
  match liftFluxV2TapeToDomainExpr words with
  | none =>
    .error s!"FAIL FieldCert ({label}): unable to lift FluxV2 tape to FluxDomainExpr (missing storeOut or invalid word)"
  | some expr =>
    let jet := @evalFluxDomainExpr ClarkeAffineJet4 instFluxDomainClarkeJet (domainBoxEnv box) expr
    if !jet.finite || !jet.val.valid then
      .error s!"FAIL FieldCert ({label}): NaN/Inf evaluation path detected on box x=[{box.xLo},{box.xHi}] y=[{box.yLo},{box.yHi}] z=[{box.zLo},{box.zHi}] t=[{box.tLo},{box.tHi}]"
    else if !jet.lipBounded then
      .error s!"FAIL FieldCert ({label}): unbounded Clarke-Lipschitz discontinuity detected on box x=[{box.xLo},{box.xHi}] y=[{box.yLo},{box.yHi}] z=[{box.zLo},{box.zHi}]"
    else if jet.lipSpace ≤ microScale then
      .ok (words, jet, none)
    else
      match floorF12InvLip jet.lipSpace with
      | none =>
        .error s!"FAIL FieldCert ({label}): Clarke-Lipschitz constant L={jet.lipSpace} micro-units exceeds representable f12 inverse bound (16384.0)"
      | some scaleImm =>
        if checkFieldCert expr box (some scaleImm) then
          .ok (insertLipScaleBeforeStoreOut scaleImm words, jet, some scaleImm)
        else
          .error s!"FAIL FieldCert ({label}): folded scale {scaleImm} failed Pure-Kernel checkFieldCert"

/-- Production `certifyField` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyFieldRuntime (e : FluxDomainExpr) (box : DomainBox4) (sc : Option (BitVec 13)) : Bool :=
  checkFieldCert e box sc

/-- Production `computeInvLip` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def computeInvLipRuntime (lipMicro : Nat) : Option (BitVec 13) :=
  floorF12InvLip lipMicro

/-- Production `wgslOpErr` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def wgslOpErrRuntime (op : FluxV2Op) : WgslOpErrorSpec :=
  wgslOpErrorSpec op

/-- Production `GenesisObs` observer bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def observeFieldCertRuntime (e : FluxDomainExpr) (box : DomainBox4) (sc : Option (BitVec 13)) : GenesisObs :=
  let ok := checkFieldCert e box sc
  {
    memImage := []
    outputWords := [if ok then 1#32 else 0#32]
    simHash := 0#128
    stepsUsed := 1
    gpuBarrierUniform := true
    vramDisjoint := true
    enclosureValid := ok
  }

end Wrela.Impl.Verify.FieldCert
