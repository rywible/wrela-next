/-
Pure-Kernel Concrete WGSL §14.6 Outward-Rounding, FTZ, `r16float`, Convex Brick Sagitta,
`SlopeBox`, and `t_hi`-Centered `4D CCD4` Bounds Specification (`Wrela.Spec.FluxBoundsConst`).

Pure-Kernel Tier (zero Mathlib, zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Full real-analysis soundness over `ℝ` (`toReal : BitVec 32 → Option ℝ`, `toReal16 : BitVec 16 → Option ℝ`)
is proved in the isolated leaf Mathlib package `proofs/ProofMath/FluxBoundsSound.lean`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.FluxBoundsConst

open Wrela.Spec.Genesis

-- ---- Exact IEEE-754 binary32 & binary16 (`r16float`) constants ----

/-- Minimum positive normal IEEE-754 `f32`: `2^-126` (`0x0080_0000`). -/
def minNormalF32Bits : BitVec 32 := 0x00800000#32

/-- Maximum finite positive normal IEEE-754 `f32` (`0x7F7F_FFFF`). -/
def maxNormalF32Bits : BitVec 32 := 0x7F7FFFFF#32

/-- Minimum positive subnormal IEEE-754 `f32`: `2^-149` (`0x0000_0001`, UNSOUND for FTZ!). -/
def minSubnormalF32Bits : BitVec 32 := 0x00000001#32

/-- Exact positive finite normal IEEE-754 `f32` range check (`sign = 0`, `1 ≤ exp ≤ 254`):
    accepts strictly `[2^-126, FLT_MAX]`, rejecting `0`, `-0.0`, subnormals, negatives, `±Inf`, `NaN`. -/
def isPositiveNormalF32 (bits : BitVec 32) : Bool :=
  minNormalF32Bits.toNat <= bits.toNat && bits.toNat <= maxNormalF32Bits.toNat

/-- Minimum positive normal IEEE-754 binary16 (`r16float`): `2^-14` (`0x0400`). -/
def minNormalF16Bits : BitVec 16 := 0x0400#16

/-- Maximum finite positive normal IEEE-754 binary16 (`r16float`): `65504` (`0x7BFF`). -/
def maxNormalF16Bits : BitVec 16 := 0x7BFF#16

/-- Exact positive finite normal IEEE-754 `r16float` range check (`[2^-14, 65504]`). -/
def isPositiveNormalF16 (bits : BitVec 16) : Bool :=
  minNormalF16Bits.toNat <= bits.toNat && bits.toNat <= maxNormalF16Bits.toNat

/-- Maximum finite binary16 value `65504` and micro-unit ceiling `ceil(10^6 / 2^14) = 62`. -/
def r16MaxFinite : Nat := 65504
def r16MinNormalMicroCeil : Nat := 62 -- ceil(1_000_000 / 16384) = 62 (62 * 16384 = 1015808 >= 10^6)

/-- Conservative rational upper bound on `√3 / 2 = 0.8660254...`:
    `sagittaNum / sagittaDen = 867 / 1000`, satisfying `4 * 867^2 > 3 * 1000^2`. -/
def sagittaNum : Nat := 867
def sagittaDen : Nat := 1000

/-- Conservative rational lower bound on `π` in milli-units (`3141 / 1000 < π = 3.14159265...`)
    for strict `[-π, π]` WGSL §14.6 trig domain reduction checks. -/
def piLowerMilli : Int := 3141

/-- Closed `11`-op WGSL §14.6 floating-point operation table (`0` wildcards). -/
inductive WgslFloatOp where
  | fAdd
  | fSub
  | fMul
  | fFma
  | fDiv
  | fSqrt
  | fSin
  | fCos
  | fExp2
  | fLog2
  | fPow
  deriving DecidableEq

def allWgslFloatOps : List WgslFloatOp := [
  .fAdd, .fSub, .fMul, .fFma, .fDiv, .fSqrt, .fSin, .fCos, .fExp2, .fLog2, .fPow
]

def WgslFloatOp.code : WgslFloatOp → UInt8
  | .fAdd  => 0
  | .fSub  => 1
  | .fMul  => 2
  | .fFma  => 3
  | .fDiv  => 4
  | .fSqrt => 5
  | .fSin  => 6
  | .fCos  => 7
  | .fExp2 => 8
  | .fLog2 => 9
  | .fPow  => 10

/-- Per-op WGSL §14.6 conservative ULP ceiling (`>= 1`, NEVER `0`).
    For `fExp2`, `absArgHi` bounds `|x|`; for `fPow(x, y)`, `absArgHi` bounds `|y * log2(x)|`.
    For `fFma`, interval evaluation widens both `mul` and `add` stages conservatively. -/
def wgslOpUlpCeil (op : WgslFloatOp) (absArgHi : Nat) : Nat :=
  match op with
  | .fAdd  => 1
  | .fSub  => 1
  | .fMul  => 1
  | .fFma  => 2 -- conservative for unfused `a * b + c` or fused FMA
  | .fDiv  => 3 -- WGSL §14.6: 2.5 ULP -> ceiling 3 ULP
  | .fSqrt => 3 -- WGSL §14.6: 3 ULP
  | .fSin  => 4096 -- paired with mandatory `2^-11` absolute error envelope via `wgslOpAbsErrNegExp?`
  | .fCos  => 4096 -- paired with mandatory `2^-11` absolute error envelope via `wgslOpAbsErrNegExp?`
  | .fExp2 => 3 + 2 * absArgHi -- WGSL §14.6: `3 + 2 * |x|` ULP
  | .fLog2 => 4 -- paired with mandatory `2^-21` absolute error envelope on `[0.5, 2.0]`
  | .fPow  => 8 + 2 * absArgHi -- `exp2(y * log2(x))` with `absArgHi >= |y * log2(x)|`

/-- Required WGSL §14.6 negative-power-of-two absolute error exponent (`some e` means error
    envelope MUST be `>= 2^-e`, i.e., proposed `absErrNegExp <= e`!).
    - `fSin`, `fCos` on `[-π, π]`: `2^-11` (`some 11`)
    - `fLog2` on `[0.5, 2.0]`: `2^-21` (`some 21`). -/
def wgslOpAbsErrNegExp? : WgslFloatOp → Option Nat
  | .fAdd  => none
  | .fSub  => none
  | .fMul  => none
  | .fFma  => none
  | .fDiv  => none
  | .fSqrt => none
  | .fSin  => some 11
  | .fCos  => some 11
  | .fExp2 => none
  | .fLog2 => some 21
  | .fPow  => none

/-- Checks whether a proposed `(ulpMargin, absErrNegExp, ftzBits, trigMaxAbsMilli)` rounding
    policy is sound under WGSL §14.6 + `±2^-126` FTZ:
    - `ulpMargin >= wgslOpUlpCeil op absArgHi && ulpMargin >= 1`
    - When `wgslOpAbsErrNegExp? op = some reqE`: `absErrNegExp <= reqE` (`2^-absErrNegExp >= 2^-reqE`)
    - `isPositiveNormalF32 ftzBits` (strictly `[2^-126, FLT_MAX]`, zero NaN/Inf/neg/subnormal)
    - For `fSin`/`fCos`: `0 <= trigMaxAbsMilli <= piLowerMilli` (strictly inside `[-π, π]`). -/
def roundingPolicySound (op : WgslFloatOp) (absArgHi : Nat) (ulpMargin : Nat)
    (absErrNegExp : Nat) (ftzBits : BitVec 32) (trigMaxAbsMilli : Int) : Bool :=
  let ulpOk := ulpMargin >= wgslOpUlpCeil op absArgHi && ulpMargin >= 1
  let absOk :=
    match wgslOpAbsErrNegExp? op with
    | none => true
    | some reqE => absErrNegExp <= reqE
  let ftzOk := isPositiveNormalF32 ftzBits
  let trigOk :=
    match op with
    | .fSin | .fCos => 0 <= trigMaxAbsMilli && trigMaxAbsMilli <= piLowerMilli
    | .fAdd | .fSub | .fMul | .fFma | .fDiv | .fSqrt | .fExp2 | .fLog2 | .fPow => true
  ulpOk && absOk && ftzOk && trigOk

/-- Checks whether a micro-scaled scalar `|val|` (`10^-6` units) fits safely in finite `r16float`
    (`<= 65504.0 = 65504000000` micro-units, catching fractional overflow like `65504.000001`). -/
def r16FloatInRangeMicro (absValMicro : Nat) : Bool :=
  absValMicro <= r16MaxFinite * 1000000

/-- Conservative `r16float` quantization + FTZ margin in micro-units:
    `max(ceil(10^6 / 2^14), ceil(|x|_micro / 2^10))` = `max 62 ((absValMicro + 1023) / 1024)`. -/
def r16QuantMarginMicro (absValMicro : Nat) : Nat :=
  max r16MinNormalMicroCeil ((absValMicro + 1023) / 1024)

/-- Conservative convex brick sagitta upper bound in **micro-units (`10^-6` m)** for cell edge
    `hMilli` (`10^-3` m) and Lipschitz `lipMilli` (`10^-3` units):
    `(867 * hMilli * lipMilli + 999) / 1000` micro-meters `>= (√3 / 2) * h * L`. -/
def convexSagittaUpperMicro (hMilli lipMilli : Nat) : Nat :=
  (sagittaNum * hMilli * lipMilli + (sagittaDen - 1)) / sagittaDen

/-- Total conservative convex brick margin in micro-units combining sagitta + `r16float` quantization. -/
def brickTotalMarginMicro (hMilli lipMilli absValMicro : Nat) : Nat :=
  convexSagittaUpperMicro hMilli lipMilli + r16QuantMarginMicro absValMicro

/-- Scaled integer interval `[lo, hi]` (`lo <= hi`, in `10^-6` micro-units). -/
structure ScaledInterval where
  lo : Int
  hi : Int
  deriving DecidableEq

def ScaledInterval.valid (iv : ScaledInterval) : Bool :=
  iv.lo <= iv.hi

/-- Widens an interval outward by `margin >= 0` (preserving `Genesis.EnclosureSound`). -/
def ScaledInterval.widenOutward (iv : ScaledInterval) (margin : Nat) : ScaledInterval :=
  { lo := iv.lo - Int.ofNat margin, hi := iv.hi + Int.ofNat margin }

/-- Outward-rounded `SlopeBox` state along a ray at parameter `t` (in micro-units). -/
structure SlopeBoxQuery where
  val   : ScaledInterval
  slope : ScaledInterval
  deriving DecidableEq

/-- `miss_ahead`: along a convex field ray, `gLo > 0 ∧ mLo >= 0` proves ZERO surface exists ahead. -/
def slopeBoxMissAhead (q : SlopeBoxQuery) : Bool :=
  q.val.valid && q.slope.valid && q.val.lo > 0 && q.slope.lo >= 0

/-- Outward-rounded conservative `tangent_step` (in micro-units):
    Requires `gLo > 0` and `mHi < 0`, returning `min (floor(gLo * 10^6 / (-mLo))) maxStepMicro`. -/
def slopeBoxTangentStep (q : SlopeBoxQuery) (maxStepMicro : Nat) : Option Nat :=
  if !q.val.valid || !q.slope.valid || q.val.lo <= 0 || q.slope.hi >= 0 then none
  else
    let denom := (-q.slope.lo).toNat
    if denom == 0 then none
    else
      let rawStep := (q.val.lo.toNat * 1000000) / denom
      some (min rawStep maxStepMicro)

/-- `t_hi`-centered `4D CCD4` conservative separation query over `[tLo, tHi]`.
    `dynamicTopology = true` enforces `∞` margin (never culls topology-changing shapes!). -/
structure Ccd4Query where
  distAtTHiLo     : Int
  dtMicro         : Nat
  linVelMax       : Nat
  angVelMax       : Nat
  radiusMax       : Nat
  lipUpper        : Nat
  dynamicTopology : Bool := false
  deriving DecidableEq

/-- Conservative `4D CCD4` motion margin `L * (‖v‖ + ‖ω‖ * R_max) * dt` (rounded UP in micro-meters). -/
def ccd4MotionMarginMicro (q : Ccd4Query) : Nat :=
  let angLinearMicro := q.angVelMax * q.radiusMax
  let totalVelMicro := q.linVelMax + angLinearMicro
  let num := q.lipUpper * totalVelMicro * q.dtMicro
  (num + 999999999) / 1000000000

/-- Conservative `4D CCD4` cull predicate: returns `true` ONLY when `!q.dynamicTopology`,
    `lipUpper >= 1000`, and `distAtTHiLo > ccd4MotionMarginMicro q`. -/
def ccd4StrictlySeparated (q : Ccd4Query) : Bool :=
  !q.dynamicTopology && q.lipUpper >= 1000 && q.distAtTHiLo > Int.ofNat (ccd4MotionMarginMicro q)

/-- Closed `MarchStepResult` enum cleanly separating safe culls/misses from surface hits/straddles. -/
inductive MarchStepResult where
  | cull4D
  | missAhead
  | advance (stepMicro : Nat)
  | fallbackHitOrStraddle
  deriving DecidableEq

/-- Implementation interface bound directly to `Wrela.Impl.Ir.FluxBounds`. -/
structure FluxBoundsImpl where
  coveredOps     : List WgslFloatOp
  ulpMarginOf    : WgslFloatOp → Nat → Nat
  absErrNegExpOf : WgslFloatOp → Nat
  ftzBits        : BitVec 32
  r16FtzBits     : BitVec 16
  trigMaxMilli   : Int
  r16InRange     : Nat → Bool
  r16QuantMargin : Nat → Nat
  sagittaStep    : Nat → Nat → Nat
  brickMargin    : Nat → Nat → Nat → Nat
  widenOutward   : ScaledInterval → Nat → ScaledInterval
  missAhead      : SlopeBoxQuery → Bool
  tangentStep    : SlopeBoxQuery → Nat → Option Nat
  ccd4Cull       : Ccd4Query → Bool
  observe        : WgslFloatOp → Nat → GenesisObs

/-- Observable projection parameterized directly by `impl`'s actual policy values (non-forgeable!). -/
def specObserveImpl (impl : FluxBoundsImpl) (op : WgslFloatOp) (absArgHi : Nat) : GenesisObs := {
  memImage := []
  outputWords := [
    BitVec.ofNat 32 op.code.toNat,
    BitVec.ofNat 32 (impl.ulpMarginOf op absArgHi),
    BitVec.ofNat 32 (impl.absErrNegExpOf op),
    impl.ftzBits,
    BitVec.ofNat 32 impl.r16FtzBits.toNat,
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

/-- Non-tautological `VerifiedFluxBoundsConst` anchored to `Genesis.EnclosureSound`,
    `Genesis.ExactBitDet`, and `GenesisObs`, quantifying EVERY field over `impl` itself. -/
structure VerifiedFluxBoundsConst (impl : FluxBoundsImpl) : Prop where
  allOpsExact         : impl.coveredOps = allWgslFloatOps
  allOpsComplete      : ∀ op : WgslFloatOp, op ∈ impl.coveredOps
  policySound         : ∀ op absArgHi,
    roundingPolicySound op absArgHi (impl.ulpMarginOf op absArgHi)
      (impl.absErrNegExpOf op) impl.ftzBits impl.trigMaxMilli = true
  r16FtzSound         : isPositiveNormalF16 impl.r16FtzBits = true
  r16InRangeMatches   : ∀ x, impl.r16InRange x = r16FloatInRangeMicro x
  r16QuantMatches     : ∀ x, impl.r16QuantMargin x = r16QuantMarginMicro x
  sagittaExact        : ∀ h L, impl.sagittaStep h L = convexSagittaUpperMicro h L
  brickMarginExact    : ∀ h L v, impl.brickMargin h L v = brickTotalMarginMicro h L v
  missAheadMatches    : ∀ q, impl.missAhead q = slopeBoxMissAhead q
  tangentStepMatches  : ∀ q m, impl.tangentStep q m = slopeBoxTangentStep q m
  ccd4Matches         : ∀ q, impl.ccd4Cull q = ccd4StrictlySeparated q
  widenPreservesEnc   : ∀ (iv : ScaledInterval) (x xHw : Int) (m : Nat),
    EnclosureSound iv.lo iv.hi x →
    x - Int.ofNat m ≤ xHw → xHw ≤ x + Int.ofNat m →
    EnclosureSound (impl.widenOutward iv m).lo (impl.widenOutward iv m).hi xHw
  obsExact            : ∀ op absArgHi, impl.observe op absArgHi = specObserveImpl impl op absArgHi
  obsDet              : ∀ absArgHi, ExactBitDet
    (fun op => (impl.observe op absArgHi).outputWords)
    (fun op => (specObserveImpl impl op absArgHi).outputWords)

-- ---- Positive & Negative Witnesses ----

theorem witness_accept_bounds_all_11_ops : allWgslFloatOps.length = 11 := by decide

theorem witness_accept_sagitta_rational_upper :
    4 * sagittaNum * sagittaNum > 3 * sagittaDen * sagittaDen := by decide

theorem witness_accept_bounds_sound_sin :
    roundingPolicySound .fSin 1 4096 11 minNormalF32Bits piLowerMilli = true := by decide

theorem witness_accept_bounds_sound_log2 :
    roundingPolicySound .fLog2 1 4 21 minNormalF32Bits piLowerMilli = true := by decide

theorem witness_accept_bounds_sound_exp2 :
    roundingPolicySound .fExp2 10 23 0 minNormalF32Bits piLowerMilli = true := by decide

theorem witness_accept_bounds_r16_normal_and_quant :
    isPositiveNormalF16 minNormalF16Bits = true ∧
    isPositiveNormalF16 maxNormalF16Bits = true ∧
    r16FloatInRangeMicro 65504000000 = true ∧
    convexSagittaUpperMicro 1000 1000 = 867000 := by decide

theorem witness_accept_bounds_slopebox_miss_ahead :
    let q : SlopeBoxQuery := { val := { lo := 50000, hi := 60000 }, slope := { lo := 0, hi := 500000 } }
    slopeBoxMissAhead q = true := by decide

theorem witness_accept_bounds_slopebox_tangent_step :
    let q : SlopeBoxQuery := { val := { lo := 100000, hi := 120000 }, slope := { lo := -500000, hi := -250000 } }
    slopeBoxTangentStep q 1000000 = some 200000 := by decide

theorem witness_accept_bounds_ccd4_separated :
    let q : Ccd4Query := {
      distAtTHiLo := 50000, dtMicro := 16667, linVelMax := 1000000,
      angVelMax := 1000, radiusMax := 500, lipUpper := 1000
    }
    ccd4StrictlySeparated q = true := by decide

theorem witness_reject_bounds_zero_ulp :
    roundingPolicySound .fAdd 1 0 0 minNormalF32Bits piLowerMilli = false := by decide

/-- Negative witness: a no-op `widenOutward := fun iv _ => iv` violates `widenPreservesEnc`
    at `iv = [0, 0]`, `x = 0`, `m = 1`, `xHw = 1`. -/
theorem witness_reject_bounds_noop_widen :
    ¬ (∀ (iv : ScaledInterval) (x xHw : Int) (m : Nat),
        EnclosureSound iv.lo iv.hi x →
        x - Int.ofNat m ≤ xHw → xHw ≤ x + Int.ofNat m →
        EnclosureSound iv.lo iv.hi xHw) := by
  intro h
  have hbad := h { lo := 0, hi := 0 } 0 1 1 (by unfold EnclosureSound; decide) (by decide) (by decide)
  unfold EnclosureSound at hbad
  dsimp only at hbad
  omega

theorem witness_reject_bounds_subnormal_ftz :
    roundingPolicySound .fAdd 1 1 0 minSubnormalF32Bits piLowerMilli = false := by decide

theorem witness_reject_bounds_nan_ftz :
    roundingPolicySound .fAdd 1 1 0 0x7FC00000#32 piLowerMilli = false := by decide

theorem witness_reject_bounds_inf_ftz :
    roundingPolicySound .fAdd 1 1 0 0x7F800000#32 piLowerMilli = false := by decide

theorem witness_reject_bounds_negzero_ftz :
    roundingPolicySound .fAdd 1 1 0 0x80000000#32 piLowerMilli = false := by decide

theorem witness_reject_bounds_neg_normal_ftz :
    roundingPolicySound .fAdd 1 1 0 0xBF800000#32 piLowerMilli = false := by decide

theorem witness_reject_bounds_unreduced_sin :
    roundingPolicySound .fSin 1 4096 11 minNormalF32Bits 4000 = false := by decide

theorem witness_reject_bounds_neg_trig_bound :
    roundingPolicySound .fSin 1 4096 11 minNormalF32Bits (-1) = false := by decide

theorem witness_reject_bounds_trig_abs_err_too_small :
    -- 2^-12 < 2^-11 required by WGSL §14.6 for sin/cos!
    roundingPolicySound .fSin 1 4096 12 minNormalF32Bits piLowerMilli = false := by decide

theorem witness_reject_bounds_log2_abs_err_too_small :
    -- 2^-22 < 2^-21 required by WGSL §14.6 for log2 near 1!
    roundingPolicySound .fLog2 1 4 22 minNormalF32Bits piLowerMilli = false := by decide

theorem witness_reject_bounds_exp2_under_ulp :
    roundingPolicySound .fExp2 10 10 0 minNormalF32Bits piLowerMilli = false := by decide

theorem witness_reject_bounds_r16float_fractional_overflow :
    -- 65504.000001 overflows finite r16float (65504.0)!
    r16FloatInRangeMicro 65504000001 = false := by decide

theorem witness_reject_bounds_r16_subnormal_and_nan :
    isPositiveNormalF16 0x0001#16 = false ∧
    isPositiveNormalF16 0x7C00#16 = false ∧
    isPositiveNormalF16 0x7E00#16 = false ∧
    isPositiveNormalF16 0x8000#16 = false := by decide

theorem witness_reject_bounds_slopebox_negative_slope_miss :
    let q : SlopeBoxQuery := { val := { lo := 50000, hi := 60000 }, slope := { lo := -1, hi := 500000 } }
    slopeBoxMissAhead q = false := by decide

theorem witness_reject_bounds_slopebox_inverted_interval :
    let q : SlopeBoxQuery := { val := { lo := 60000, hi := 50000 }, slope := { lo := 0, hi := 500000 } }
    slopeBoxMissAhead q = false ∧ slopeBoxTangentStep q 1000000 = none := by decide

theorem witness_reject_bounds_slopebox_pos_slope_tangent :
    let q : SlopeBoxQuery := { val := { lo := 50000, hi := 60000 }, slope := { lo := -500000, hi := 10 } }
    slopeBoxTangentStep q 1000000 = none := by decide

theorem witness_reject_bounds_ccd4_omega_collision :
    let q : Ccd4Query := {
      distAtTHiLo := 50000, dtMicro := 16667, linVelMax := 0,
      angVelMax := 10000, radiusMax := 500, lipUpper := 1000
    }
    ccd4StrictlySeparated q = false := by decide

theorem witness_reject_bounds_ccd4_dynamic_topology :
    let q : Ccd4Query := {
      distAtTHiLo := 500000, dtMicro := 16667, linVelMax := 0,
      angVelMax := 0, radiusMax := 0, lipUpper := 1000, dynamicTopology := true
    }
    ccd4StrictlySeparated q = false := by decide

theorem witness_reject_bounds_ccd4_zero_lipschitz :
    let q : Ccd4Query := {
      distAtTHiLo := 500000, dtMicro := 16667, linVelMax := 0,
      angVelMax := 0, radiusMax := 0, lipUpper := 0
    }
    ccd4StrictlySeparated q = false := by decide

end Wrela.Spec.FluxBoundsConst
