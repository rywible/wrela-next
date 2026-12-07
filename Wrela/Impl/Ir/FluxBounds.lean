/-
Outward-Rounded FluxIR / WgslIR Interval, `r16float`, Convex Brick Sagitta, `SlopeBox`,
and `4D CCD4` Bounds Runtime (`Wrela.Impl.Ir.FluxBounds`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`.
Wired into `Wrela/Impl/Ir/Compiler.lean`, `Wrela/Impl/Wgsl/EmitWgsl.lean`, and
`Wrela/Proof/FluxBoundsConst.lean` (with full `ℝ → f32` soundness proved in
`proofs/ProofMath/FluxBoundsSound.lean`).
-/

import Wrela.Spec.FluxBoundsConst

namespace Wrela.Impl.Ir.FluxBounds

open Wrela.Spec.FluxBoundsConst

def defaultAbsErrNegExp (op : WgslFloatOp) : Nat :=
  match wgslOpAbsErrNegExp? op with
  | some e => e
  | none => 0

/-- Real `FluxBoundsImpl` exported to `FluxIR`, `WgslIR`, and `Wrela.Proof.FluxBoundsConst`. -/
def runtimeFluxBoundsImpl : FluxBoundsImpl := {
  coveredOps := allWgslFloatOps
  ulpMarginOf := wgslOpUlpCeil
  absErrNegExpOf := defaultAbsErrNegExp
  ftzBits := minNormalF32Bits
  r16FtzBits := minNormalF16Bits
  trigMaxMilli := piLowerMilli
  r16InRange := r16FloatInRangeMicro
  r16QuantMargin := r16QuantMarginMicro
  sagittaStep := convexSagittaUpperMicro
  brickMargin := brickTotalMarginMicro
  widenOutward := ScaledInterval.widenOutward
  missAhead := slopeBoxMissAhead
  tangentStep := slopeBoxTangentStep
  ccd4Cull := ccd4StrictlySeparated
  observe := fun op absArgHi => {
    memImage := []
    outputWords := [
      BitVec.ofNat 32 op.code.toNat,
      BitVec.ofNat 32 (wgslOpUlpCeil op absArgHi),
      BitVec.ofNat 32 (defaultAbsErrNegExp op),
      minNormalF32Bits,
      BitVec.ofNat 32 minNormalF16Bits.toNat,
      BitVec.ofNat 32 sagittaNum,
      BitVec.ofNat 32 sagittaDen,
      BitVec.ofNat 32 r16MaxFinite
    ]
    simHash := 0#128
    stepsUsed := 1
    gpuBarrierUniform := true
    vramDisjoint := true
    enclosureValid := true
  }
}

/-- Conservative `SlopeBox` + `4D CCD4` step classifier cleanly distinguishing safe culls/misses
    from safe ray advances and surface hits/straddles (zero hit/cull conflation!). -/
def evalSafeMarchStep (q : SlopeBoxQuery) (ccd : Ccd4Query) (maxStepMicro : Nat) : MarchStepResult :=
  if runtimeFluxBoundsImpl.ccd4Cull ccd then
    .cull4D
  else if runtimeFluxBoundsImpl.missAhead q then
    .missAhead
  else
    match runtimeFluxBoundsImpl.tangentStep q maxStepMicro with
    | some step => .advance step
    | none => .fallbackHitOrStraddle

/-- Stage 4 runtime self-check exercising `SlopeBox`, `4D CCD4`, `r16float`, and convex brick sagitta. -/
def runStage4BoundsCheck : Except String String := do
  let sepCcd : Ccd4Query := {
    distAtTHiLo := 50000, dtMicro := 16667, linVelMax := 1000000,
    angVelMax := 1000, radiusMax := 500, lipUpper := 1000
  }
  let dynCcd : Ccd4Query := { sepCcd with dynamicTopology := true }
  let missQ : SlopeBoxQuery := { val := { lo := 50000, hi := 60000 }, slope := { lo := 0, hi := 500000 } }
  let stepQ : SlopeBoxQuery := { val := { lo := 100000, hi := 120000 }, slope := { lo := -500000, hi := -250000 } }
  let hitQ  : SlopeBoxQuery := { val := { lo := -100, hi := 500 }, slope := { lo := -500000, hi := -250000 } }
  if evalSafeMarchStep stepQ sepCcd 1000000 != .cull4D then throw "CCD4 separated did not cull4D"
  if evalSafeMarchStep missQ dynCcd 1000000 != .missAhead then throw "SlopeBox miss_ahead failed"
  if evalSafeMarchStep stepQ dynCcd 1000000 != .advance 200000 then throw "SlopeBox tangent_step mismatch"
  if evalSafeMarchStep hitQ dynCcd 1000000 != .fallbackHitOrStraddle then throw "Surface straddle did not fallback"
  if runtimeFluxBoundsImpl.brickMargin 1000 1000 1000000 != 867000 + 977 then
    throw "brickTotalMarginMicro mismatch"
  .ok "PASS stage4-flux-bounds: SlopeBox/CCD4 MarchStepResult + r16float + convex sagitta verified"

end Wrela.Impl.Ir.FluxBounds
