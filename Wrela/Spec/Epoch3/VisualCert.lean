/-
Epoch 3 Track C3 Build-Time Zero-Visual-Artifact Certifier & CPU Reference Oracle Specification
(`Wrela.Spec.Epoch3.VisualCert`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.ApproxConst, Epoch2.FluxV2Isa,
Epoch3.FluxDomain}` only; zero Mathlib, zero `Wrela.Impl.*`, zero `Float`, zero `partial`,
zero wildcards on closed enums).

Defines:
1. `ClarkeAffineJet4` as a `FluxDomain` instance with fused nonsmooth Clarke-Lipschitz combinators
   (`norm3`, `abs`, `min`/`max`/`sminMax4`, `polar_wave` bounded across `r_xz = 0`, discontinuous
   `floor`/`fract`/straddling `select` yielding `lipBounded = false`), outward-rounded real
   `exp2D`/`log2D` enclosures, unbounded `Nat.sqrt`-based `ceilIsqrt`, and exact dyadic downward
   `floorF12InvLip : Nat → Option (BitVec 13)` (`real(f12) * L_b <= 1`).
2. Exhaustive per-opcode WGSL §14.6 outward-rounded `f32` error model (`wgslOpErrorSpec`).
3. Closed compositional BSDF combinator algebra (`Lambert`, `GGX`, `OrenNayar`, `SGGX`,
   `FresnelLayer`, `ConvexMix`, `DielectricInterface`) over valid hyperbox `S_valid` enforcing
   non-negativity, `eta^2`-reciprocity, and `rho_hd + tau_hd <= 1`.
4. Witness-driven spatial predicates (`restingOn`, `disjoint`, `navigable`, opt-in `nyquistWidth`)
   with fail-closed unit-Lipschitz octree subdivision, 3-axis finite-difference upward normal
   verification, Minkowski-inflated 3D capsule AABB checking, and `L_b * (r_caps + halfLen)`
   Lipschitz corridor covering.
5. Offline CPU reference oracle two-part Dawn parity contract (`>= 44 dB` interior / `>= 42 dB`
   `1 px` envelope, `< 1.5%` boundary pixels, positive scan floors) and strict web-bundle import
   isolation (`CpuRefImage` / `Wrela.Impl.Sim` never imported by `Wrela.Impl.Deck` or `JsEmit`).
6. Non-vacuous, inhabited `VerifiedVisualCert` contract anchored to `Genesis.ExactBitDet` and all
   7 Section 6.2 `witness_reject_*` theorems.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch3.FluxDomain

namespace Wrela.Spec.Epoch3.VisualCert

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch3.FluxDomain

-- ============================================================================
-- Section 1: Exact Unbounded `Nat` Rounding & Exact Dyadic `floor_f12(1 / L_b)`
-- ============================================================================

/-- Exact arbitrary-precision floor integer square root: largest `s` with `s * s ≤ n`.
    Uses structurally-recursive `isqrtAux` with dynamic bit-width `Nat.log2 n / 2 + 1`
    (zero 64-bit saturation AND fast Pure-Kernel `decide`!). -/
def floorIsqrt (n : Nat) : Nat :=
  isqrtAux n (Nat.log2 n / 2 + 1) 0

/-- Exact arbitrary-precision ceiling integer square root: smallest `s` with `s * s ≥ n`. -/
def ceilIsqrt (n : Nat) : Nat :=
  let s := floorIsqrt n
  if s * s < n then s + 1 else s

/-- Outward-rounded real micro-unit interval enclosing `real_f12(imm)` (exact `[v, v]` on exact
    dyadics like `0.5`, `1.0`, `2.5`; widened by `±1` micro-unit whenever `decodeF12Micro`
    truncates a nonzero remainder!). -/
def decodeF12Interval (imm : BitVec 13) : MicroInterval :=
  let sign := ((imm >>> 11) &&& 1#13).toNat
  let exp5 := ((imm >>> 6) &&& 0x1F#13).toNat
  let frac6 := (imm &&& 0x3F#13).toNat
  if exp5 == 31 then invalidBox
  else if exp5 == 0 then { lo := 0, hi := 0, finite := true }
  else
    let sig : Nat := 64 + frac6
    if exp5 ≥ 21 then
      let mag : Nat := sig * microScale * (1 <<< (exp5 - 21))
      let v : Int := if sign == 1 then -(Int.ofNat mag) else Int.ofNat mag
      { lo := v, hi := v, finite := true }
    else
      let denom : Nat := 1 <<< (21 - exp5)
      let num : Nat := sig * microScale
      let q : Nat := num / denom
      let rem : Nat := num % denom
      if sign == 1 then
        let hi : Int := -(Int.ofNat q)
        let lo : Int := if rem == 0 then hi else hi - 1
        { lo := lo, hi := hi, finite := true }
      else
        let lo : Int := Int.ofNat q
        let hi : Int := if rem == 0 then lo else lo + 1
        { lo := lo, hi := hi, finite := true }

/-- Ceiling integer division (`0` when `b == 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

/-- Upper bound on `|x|` over a valid `MicroInterval`. -/
def ivMaxAbs (iv : MicroInterval) : Nat :=
  max iv.lo.natAbs iv.hi.natAbs

/-- Lower bound on `|x|` over a valid `MicroInterval` (`0` if `0 ∈ [lo, hi]`). -/
def ivMinAbs (iv : MicroInterval) : Nat :=
  if iv.lo > 0 then iv.lo.toNat
  else if iv.hi < 0 then (-iv.hi).toNat
  else 0

/-- Exact dyadic rational check that a positive normal finite `f12` immediate `imm`
    satisfies `real_f12(imm) * (lipMicro / microScale) ≤ 1.0` with ZERO downward-truncation error!
    For `sign = 0`, `1 ≤ exp5 ≤ 30`, `sig = 64 + frac6`: `real_f12(imm) = sig * 2^(exp5 - 21)`. -/
def f12ProdLeOne (imm : BitVec 13) (lipMicro : Nat) : Bool :=
  let sign := ((imm >>> 11) &&& 1#13).toNat
  let exp5 := ((imm >>> 6) &&& 0x1F#13).toNat
  let frac6 := (imm &&& 0x3F#13).toNat
  if sign != 0 || exp5 == 0 || exp5 == 31 then false
  else
    let sig : Nat := 64 + frac6
    if exp5 ≥ 21 then
      decide (sig * (1 <<< (exp5 - 21)) * lipMicro ≤ microScale)
    else
      decide (sig * lipMicro ≤ microScale * (1 <<< (21 - exp5)))

/-- Binary search over strictly-monotonic positive normal `f12` encodings `[lo .. hi]`
    (`0x0040 .. 0x03C0`, 10 steps total — instant in Pure-Kernel `decide`!) returning the
    largest `imm` satisfying `f12ProdLeOne imm lipMicro = true`, or `none` if even `0x0040#13`
    fails (`lipMicro > 16384 * microScale`). -/
def floorF12InvLipSearch (lipMicro : Nat) : Nat → Nat → Nat → Option (BitVec 13)
  | 0, lo, _ =>
    let imm : BitVec 13 := BitVec.ofNat 13 lo
    if f12ProdLeOne imm lipMicro then some imm else none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then
      let imm : BitVec 13 := BitVec.ofNat 13 lo
      if f12ProdLeOne imm lipMicro then some imm else none
    else
      let mid := (lo + hi + 1) / 2
      let imm : BitVec 13 := BitVec.ofNat 13 mid
      if f12ProdLeOne imm lipMicro then
        floorF12InvLipSearch lipMicro fuel mid hi
      else
        floorF12InvLipSearch lipMicro fuel lo (mid - 1)

/-- Outward-rounded downward `floor_f12(1 / L_b)` for `L_b` in micro-units.
    Returns `some 0x03C0#13` (`1.0`) when `lipMicro ≤ microScale`, `some imm` with exact
    `real_f12(imm) * L_b ≤ 1.0` when `microScale < lipMicro ≤ 16384 * microScale`, and `none`
    when `L_b > 16384` (causing `FieldCert` to abort fail-closed!). -/
def floorF12InvLip (lipMicro : Nat) : Option (BitVec 13) :=
  if lipMicro ≤ microScale then some 0x03C0#13
  else floorF12InvLipSearch lipMicro 11 0x0040 0x03C0

/-- Checks that `scaleImm` is a sound downward-rounded Lipschitz step factor for `lipMicro`:
    when `lipMicro > microScale`, `scaleImm = some imm` is mandatory with exact `f12ProdLeOne imm lipMicro`. -/
def validLipScaleFolding (lipMicro : Nat) (scaleImm : Option (BitVec 13)) : Bool :=
  if lipMicro ≤ microScale then
    match scaleImm with
    | none => true
    | some imm => f12ProdLeOne imm lipMicro
  else
    match scaleImm with
    | none => false
    | some imm => f12ProdLeOne imm lipMicro

-- ============================================================================
-- Section 2: `ClarkeAffineJet4` Nonsmooth `FluxDomain` Instance
-- ============================================================================

/-- Nonsmooth Clarke-Lipschitz 4D jet enclosing value range, per-axis Clarke partial bounds
    `(gx, gy, gz)`, Euclidean Clarke-Lipschitz semi-norm `lipSpace` (`1_000_000 = 1.0`),
    temporal Lipschitz bound `lipTime`, bounded-Lipschitz flag `lipBounded`, and finiteness. -/
structure ClarkeAffineJet4 where
  val        : MicroInterval
  gx         : Nat
  gy         : Nat
  gz         : Nat
  lipSpace   : Nat
  lipTime    : Nat
  lipBounded : Bool
  finite     : Bool
  deriving DecidableEq, BEq

def invalidJet : ClarkeAffineJet4 := {
  val := invalidBox, gx := 0, gy := 0, gz := 0,
  lipSpace := 0, lipTime := 0, lipBounded := false, finite := false
}

def constJet (iv : MicroInterval) : ClarkeAffineJet4 :=
  if iv.valid then
    { val := iv, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := true, finite := true }
  else invalidJet

/-- Coordinate input jet for spatial/temporal axes (`axis = 0 -> x`, `1 -> y`, `2 -> z`, `3 -> t`). -/
def coordJet (axis : Nat) (lo hi : Int) : ClarkeAffineJet4 :=
  if lo ≤ hi then
    let iv : MicroInterval := { lo := lo, hi := hi, finite := true }
    if axis == 0 then
      { val := iv, gx := microScale, gy := 0, gz := 0, lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
    else if axis == 1 then
      { val := iv, gx := 0, gy := microScale, gz := 0, lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
    else if axis == 2 then
      { val := iv, gx := 0, gy := 0, gz := microScale, lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
    else
      { val := iv, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := microScale, lipBounded := true, finite := true }
  else invalidJet

/-- Schur spectral-norm upper bound `sqrt(||J||_1 * ||J||_∞)` on the `3x3` Clarke Jacobian
    of `(u, v, w)`. Exact `1.0` (`1_000_000`) on `norm3(px, py, pz)` with ZERO `sqrt(3)`
    inflation AND sound for arbitrary coupled non-diagonal expressions! -/
def schurLip3 (u v w : ClarkeAffineJet4) : Nat :=
  let r1 := u.gx + u.gy + u.gz
  let r2 := v.gx + v.gy + v.gz
  let r3 := w.gx + w.gy + w.gz
  let c1 := u.gx + v.gx + w.gx
  let c2 := u.gy + v.gy + w.gy
  let c3 := u.gz + v.gz + w.gz
  ceilIsqrt (max r1 (max r2 r3) * max c1 (max c2 c3))

/-- Schur spectral-norm upper bound on a `2x3` Clarke Jacobian `(u, v)` (for `polar_wave`). -/
def schurLip2 (u v : ClarkeAffineJet4) : Nat :=
  let r1 := u.gx + u.gy + u.gz
  let r2 := v.gx + v.gy + v.gz
  let c1 := u.gx + v.gx
  let c2 := u.gy + v.gy
  let c3 := u.gz + v.gz
  ceilIsqrt (max r1 r2 * max c1 (max c2 c3))

/-- WGSL §14.6 boundary safety margin in micro-units (`10` = `1e-5`) keeping `floor`/`fract`
    and `select` strictly away from jump discontinuities under `f32` rounding. -/
def branchBoundaryMarginMicro : Int := 10

/-- Checks whether a `MicroInterval` lies strictly inside the interior of a single unit integer
    cell `(k + margin, k + 1 - margin)` so `floor`/`fract` has zero jump discontinuity on the box! -/
def ivSingleFloorCell (iv : MicroInterval) : Bool :=
  if !iv.valid then false
  else
    let qLo := Int.ediv iv.lo (Int.ofNat microScale)
    let qHi := Int.ediv iv.hi (Int.ofNat microScale)
    decide (qLo = qHi) &&
    decide (iv.lo > qLo * Int.ofNat microScale + branchBoundaryMarginMicro) &&
    decide (iv.hi + branchBoundaryMarginMicro < (qLo + 1) * Int.ofNat microScale)

/-- Helper `add` for `ClarkeAffineJet4` (shared by `add` and `fmaD` with zero self-recursion). -/
def clarkeJetAdd (a b : ClarkeAffineJet4) : ClarkeAffineJet4 :=
  let v := @FluxDomain.add MicroInterval instFluxDomainMicroInterval a.val b.val
  if !a.finite || !b.finite || !v.valid then invalidJet
  else {
    val := v
    gx := a.gx + b.gx
    gy := a.gy + b.gy
    gz := a.gz + b.gz
    lipSpace := a.lipSpace + b.lipSpace
    lipTime := a.lipTime + b.lipTime
    lipBounded := a.lipBounded && b.lipBounded
    finite := true
  }

/-- Helper `mul` for `ClarkeAffineJet4` (shared by `mul` and `fmaD` with zero self-recursion). -/
def clarkeJetMul (a b : ClarkeAffineJet4) : ClarkeAffineJet4 :=
  let v := @FluxDomain.mul MicroInterval instFluxDomainMicroInterval a.val b.val
  if !a.finite || !b.finite || !v.valid then invalidJet
  else
    let ma := ivMaxAbs a.val
    let mb := ivMaxAbs b.val
    {
      val := v
      gx := ceilDiv (ma * b.gx + mb * a.gx) microScale
      gy := ceilDiv (ma * b.gy + mb * a.gy) microScale
      gz := ceilDiv (ma * b.gz + mb * a.gz) microScale
      lipSpace := ceilDiv (ma * b.lipSpace + mb * a.lipSpace) microScale
      lipTime := ceilDiv (ma * b.lipTime + mb * a.lipTime) microScale
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }

/-- Fused nonsmooth `FluxDomain ClarkeAffineJet4` instance!
    - `norm3D`: preserves `lipSpace = schurLip3(x,y,z)` across `v = 0` (`0` `1/sqrt(0)` blowup).
    - `absD` / `negD`: preserves `(gx, gy, gz, lipSpace, lipTime)` identically.
    - `minD` / `maxD` / `sminD` / `smaxD`: `max` of Clarke norms (`0` `sqrt(3)` inflation); rejects NaN `kImm`.
    - `polarWaveD`: analytical bounded Clarke-Lipschitz across `r_xz = 0`; rejects NaN immediates.
    - `exp2D` / `log2D`: true real-valued outward-rounded enclosures (never under-enclosing `2^x` or `log2(x)`!).
    - `floorD` / `fractD` / straddling `selectD`: `lipBounded = false` unless provably interior-constant.
    - `div` by interval containing `0` or `sqrt` of negative interval: `finite = false, lipBounded = false`. -/
instance instFluxDomainClarkeJet : FluxDomain ClarkeAffineJet4 where
  constF12 imm := constJet (decodeF12Interval imm)
  zero := constJet (@FluxDomain.zero MicroInterval instFluxDomainMicroInterval)
  add a b := clarkeJetAdd a b
  sub a b :=
    let v := @FluxDomain.sub MicroInterval instFluxDomainMicroInterval a.val b.val
    if !a.finite || !b.finite || !v.valid then invalidJet
    else {
      val := v
      gx := a.gx + b.gx
      gy := a.gy + b.gy
      gz := a.gz + b.gz
      lipSpace := a.lipSpace + b.lipSpace
      lipTime := a.lipTime + b.lipTime
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }
  mul a b := clarkeJetMul a b
  div a b :=
    let v := @FluxDomain.div MicroInterval instFluxDomainMicroInterval a.val b.val
    let minB := ivMinAbs b.val
    if !a.finite || !b.finite || !v.valid || minB == 0 then invalidJet
    else
      let ma := ivMaxAbs a.val
      let mb := ivMaxAbs b.val
      let den := minB * minB
      let scaleLip (la lb : Nat) : Nat := ceilDiv ((mb * la + ma * lb) * microScale) den
      {
        val := v
        gx := scaleLip a.gx b.gx
        gy := scaleLip a.gy b.gy
        gz := scaleLip a.gz b.gz
        lipSpace := scaleLip a.lipSpace b.lipSpace
        lipTime := scaleLip a.lipTime b.lipTime
        lipBounded := a.lipBounded && b.lipBounded
        finite := true
      }
  minD a b :=
    let v := @FluxDomain.minD MicroInterval instFluxDomainMicroInterval a.val b.val
    if !a.finite || !b.finite || !v.valid then invalidJet
    else {
      val := v
      gx := max a.gx b.gx
      gy := max a.gy b.gy
      gz := max a.gz b.gz
      lipSpace := max a.lipSpace b.lipSpace
      lipTime := max a.lipTime b.lipTime
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }
  maxD a b :=
    let v := @FluxDomain.maxD MicroInterval instFluxDomainMicroInterval a.val b.val
    if !a.finite || !b.finite || !v.valid then invalidJet
    else {
      val := v
      gx := max a.gx b.gx
      gy := max a.gy b.gy
      gz := max a.gz b.gz
      lipSpace := max a.lipSpace b.lipSpace
      lipTime := max a.lipTime b.lipTime
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }
  absD a :=
    let v := @FluxDomain.absD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else { a with val := v }
  negD a :=
    let v := @FluxDomain.negD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else { a with val := v }
  sqrtD a :=
    if !a.finite || !a.val.valid || a.val.lo < 0 then invalidJet
    else
      let v : MicroInterval := {
        lo := Int.ofNat (floorIsqrt (a.val.lo.toNat * microScale))
        hi := Int.ofNat (ceilIsqrt (a.val.hi.toNat * microScale))
        finite := true
      }
      if a.lipSpace == 0 && a.lipTime == 0 && a.lipBounded then
        { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := true, finite := true }
      else if a.val.lo ≤ 0 then
        -- Raw `sqrt(x)` touching 0 has unbounded `1/(2*sqrt(0))` derivative (use fused `norm3D` instead!)
        { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := false, finite := true }
      else
        let sLo := floorIsqrt (a.val.lo.toNat * microScale)
        if sLo == 0 then
          { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := false, finite := true }
        else
          let denom := 2 * sLo
          {
            val := v
            gx := ceilDiv (a.gx * microScale) denom
            gy := ceilDiv (a.gy * microScale) denom
            gz := ceilDiv (a.gz * microScale) denom
            lipSpace := ceilDiv (a.lipSpace * microScale) denom
            lipTime := ceilDiv (a.lipTime * microScale) denom
            lipBounded := a.lipBounded
            finite := true
          }
  rsqrtD a :=
    if !a.finite || !a.val.valid || a.val.lo ≤ 0 then invalidJet
    else
      let sLo := floorIsqrt (a.val.lo.toNat * microScale)
      let sHi := ceilIsqrt (a.val.hi.toNat * microScale)
      if sLo == 0 || sHi == 0 then invalidJet
      else
        let rLo : Int := Int.ofNat ((microScale * microScale) / sHi)
        let rHi : Int := Int.ofNat (ceilDiv (microScale * microScale) sLo)
        let v : MicroInterval := { lo := rLo, hi := rHi, finite := true }
        let denom := 2 * sLo * a.val.lo.toNat
        let scaleR (l : Nat) : Nat := ceilDiv (l * microScale * microScale) denom
        {
          val := v
          gx := scaleR a.gx
          gy := scaleR a.gy
          gz := scaleR a.gz
          lipSpace := scaleR a.lipSpace
          lipTime := scaleR a.lipTime
          lipBounded := a.lipBounded
          finite := true
        }
  norm3D x y z :=
    if !x.finite || !y.finite || !z.finite || !x.val.valid || !y.val.valid || !z.val.valid then invalidJet
    else
      let ax := ivAbs x.val
      let ay := ivAbs y.val
      let az := ivAbs z.val
      let sqLo := ax.lo.toNat * ax.lo.toNat + ay.lo.toNat * ay.lo.toNat + az.lo.toNat * az.lo.toNat
      let sqHi := ax.hi.toNat * ax.hi.toNat + ay.hi.toNat * ay.hi.toNat + az.hi.toNat * az.hi.toNat
      let v : MicroInterval := {
        lo := Int.ofNat (floorIsqrt sqLo)
        hi := Int.ofNat (ceilIsqrt sqHi)
        finite := true
      }
      let lipS := schurLip3 x y z
      let lipT := ceilIsqrt (x.lipTime * x.lipTime + y.lipTime * y.lipTime + z.lipTime * z.lipTime)
      {
        val := v
        gx := ceilIsqrt (x.gx * x.gx + y.gx * y.gx + z.gx * z.gx)
        gy := ceilIsqrt (x.gy * x.gy + y.gy * y.gy + z.gy * z.gy)
        gz := ceilIsqrt (x.gz * x.gz + y.gz * y.gz + z.gz * z.gz)
        lipSpace := lipS
        lipTime := lipT
        lipBounded := x.lipBounded && y.lipBounded && z.lipBounded
        finite := true
      }
  sminD a b kImm :=
    let v := @FluxDomain.sminD MicroInterval instFluxDomainMicroInterval a.val b.val kImm
    if !isFiniteF12 kImm || !a.finite || !b.finite || !v.valid then invalidJet
    else {
      val := v
      gx := max a.gx b.gx
      gy := max a.gy b.gy
      gz := max a.gz b.gz
      lipSpace := max a.lipSpace b.lipSpace
      lipTime := max a.lipTime b.lipTime
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }
  smaxD a b kImm :=
    let v := @FluxDomain.smaxD MicroInterval instFluxDomainMicroInterval a.val b.val kImm
    if !isFiniteF12 kImm || !a.finite || !b.finite || !v.valid then invalidJet
    else {
      val := v
      gx := max a.gx b.gx
      gy := max a.gy b.gy
      gz := max a.gz b.gz
      lipSpace := max a.lipSpace b.lipSpace
      lipTime := max a.lipTime b.lipTime
      lipBounded := a.lipBounded && b.lipBounded
      finite := true
    }
  polarWaveD px pz rIn rOut freq :=
    let v := @FluxDomain.polarWaveD MicroInterval instFluxDomainMicroInterval px.val pz.val rIn rOut freq
    if !isFiniteF12 rIn || !isFiniteF12 rOut || !isFiniteF12 freq ||
       !px.finite || !pz.finite || !v.valid then invalidJet
    else
      -- Outward-rounded band width (`hi - lo - 1`, min `1`) & `fAbs + 1`; `3 * invBand / 8 = (1.5 / span) / 4`
      -- soundly bounds BOTH linear-ramp AND cubic-Hermite smoothstep (`u^2*(3 - 2u)`) in `masonry.wrela`!
      let lo := microMax 0 (decodeF12Micro rIn)
      let hi := microMax (lo + 1000) (decodeF12Micro rOut)
      let bandMin := max 1 ((hi - lo).toNat - 1)
      let invBand := ceilDiv (microScale * microScale) bandMin
      let fAbs := max microScale ((decodeF12Micro freq).natAbs + 1)
      let dWdr := ceilDiv (3 * invBand + 2 * fAbs) 8
      let lipR := schurLip2 px pz
      let lipS := ceilDiv (dWdr * lipR) microScale
      let lipTR := ceilIsqrt (px.lipTime * px.lipTime + pz.lipTime * pz.lipTime)
      let gxR := ceilIsqrt (px.gx * px.gx + pz.gx * pz.gx)
      let gyR := ceilIsqrt (px.gy * px.gy + pz.gy * pz.gy)
      let gzR := ceilIsqrt (px.gz * px.gz + pz.gz * pz.gz)
      {
        val := v
        gx := ceilDiv (dWdr * gxR) microScale
        gy := ceilDiv (dWdr * gyR) microScale
        gz := ceilDiv (dWdr * gzR) microScale
        lipSpace := lipS
        lipTime := ceilDiv (dWdr * lipTR) microScale
        lipBounded := px.lipBounded && pz.lipBounded
        finite := true
      }
  floorD a :=
    let v := @FluxDomain.floorD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else if ivSingleFloorCell a.val then
      { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := a.lipBounded, finite := true }
    else
      { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := false, finite := true }
  fractD a :=
    let v := @FluxDomain.fractD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else if ivSingleFloorCell a.val then
      { a with val := v }
    else
      { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := false, finite := true }
  selectD c t e :=
    if !c.finite || !c.val.valid then invalidJet
    else if c.val.lo ≥ branchBoundaryMarginMicro then t
    else if c.val.hi ≤ -branchBoundaryMarginMicro then e
    else
      -- Condition straddles `0` (within WGSL ULP margin): jump discontinuity -> `lipBounded = false`!
      let v := @FluxDomain.selectD MicroInterval instFluxDomainMicroInterval c.val t.val e.val
      if !t.finite || !e.finite || !v.valid then invalidJet
      else { val := v, gx := 0, gy := 0, gz := 0, lipSpace := 0, lipTime := 0, lipBounded := false, finite := true }
  sinD a :=
    let v := @FluxDomain.sinD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else { a with val := v } -- `|cos(x)| <= 1` on real `sin`
  cosD a :=
    let v := @FluxDomain.cosD MicroInterval instFluxDomainMicroInterval a.val
    if !a.finite || !v.valid then invalidJet
    else { a with val := v } -- `|-sin(x)| <= 1` on real `cos`
  exp2D a :=
    if !a.finite || !a.val.valid || a.val.hi > 20000000 || a.val.lo < -20000000 then invalidJet
    else
      -- True real enclosure of `2^x`: `microExp2(x) = 2^k * (1 + f)` satisfies
      -- `0.94 * microExp2(x) < 0.9428 * microExp2(x) <= 2^x <= microExp2(x)` for all `x`!
      let rawLo := microExp2 a.val.lo
      let rawHi := microExp2 a.val.hi
      let safeLo := microMax 0 (Int.tdiv (rawLo * 94) 100 - 1)
      let safeHi := rawHi + 2
      let v : MicroInterval := { lo := safeLo, hi := safeHi, finite := true }
      let m := ivMaxAbs v
      {
        val := v
        gx := ceilDiv (m * a.gx) microScale
        gy := ceilDiv (m * a.gy) microScale
        gz := ceilDiv (m * a.gz) microScale
        lipSpace := ceilDiv (m * a.lipSpace) microScale
        lipTime := ceilDiv (m * a.lipTime) microScale
        lipBounded := a.lipBounded
        finite := true
      }
  log2D a :=
    if !a.finite || !a.val.valid || a.val.lo ≤ 0 then invalidJet
    else
      -- True real enclosure of `log2(x/10^6)`: since `Nat.log2 x <= log2 x < Nat.log2 x + 1`
      -- and `log2(10^6) ≈ 19.9316`, `microLog2 x = (Nat.log2 x - 20) * 10^6` satisfies
      -- `microLog2(x) - 10^6 <= log2(x/10^6) <= microLog2(x) + 2*10^6` for every `x > 0`!
      let v : MicroInterval := {
        lo := microLog2 a.val.lo - Int.ofNat microScale - 1
        hi := microLog2 a.val.hi + 2 * Int.ofNat microScale + 1
        finite := true
      }
      let minA := max 1 a.val.lo.toNat
      let scaleL (l : Nat) : Nat := ceilDiv (2 * l * microScale) minA
      {
        val := v
        gx := scaleL a.gx
        gy := scaleL a.gy
        gz := scaleL a.gz
        lipSpace := scaleL a.lipSpace
        lipTime := scaleL a.lipTime
        lipBounded := a.lipBounded
        finite := true
      }
  fmaD a b c := clarkeJetAdd (clarkeJetMul a b) c
  swizD a _ := a

-- ============================================================================
-- Section 3: WGSL §14.6 Outward-Rounded `f32` Error Model & `FieldCert`
-- ============================================================================

/-- WGSL §14.6 per-opcode error envelope:
    - `ulpBound`: base ULP error bound (`0` for exact bit/min/max/abs/neg/const/select)
    - `absErrMicro`: absolute error bound in micro-units (e.g. `489` for `2^-11` on `sin`/`cos`)
    - `expLinearSlope`: additional ULP per unit input magnitude (e.g. `2` for `3 + 2*|x|` on `exp2`). -/
structure WgslOpErrorSpec where
  ulpBound       : Nat
  absErrMicro    : Nat
  expLinearSlope : Nat
  deriving DecidableEq, BEq

/-- Exhaustive WGSL §14.6 error specification for every `FluxV2Op` (0 wildcards). -/
def wgslOpErrorSpec : FluxV2Op → WgslOpErrorSpec
  | .nop | .min4 | .max4 | .absNeg4 | .select4 | .floor4 | .fract4 | .swiz4
  | .min4H | .max4H | .const4 | .env4 | .i32Add4 | .i32Sub4 | .i32Mul4
  | .bitLogic4 | .bitShiftPop4 | .storeOut | .slabLoad4 | .slabStore4
  | .wgLd4 | .wgSt4 | .swarWaveQ312 | .hintWitness | .certifyWitness
  | .qmcSample | .skipIfScaleLt => { ulpBound := 0, absErrMicro := 0, expLinearSlope := 0 }
  | .fma4 | .add4 | .sub4 | .mul4 => { ulpBound := 1, absErrMicro := 0, expLinearSlope := 0 }
  | .div4 | .sqrt4 | .rsqrt4 | .coneStep4D => { ulpBound := 3, absErrMicro := 0, expLinearSlope := 0 }
  | .dot34 | .sum4H => { ulpBound := 4, absErrMicro := 0, expLinearSlope := 0 }
  | .sinCos4 => { ulpBound := 0, absErrMicro := 489, expLinearSlope := 0 }  -- `<= 2^-11` on `[-π, π]`
  | .exp24 => { ulpBound := 3, absErrMicro := 0, expLinearSlope := 2 }      -- `3 + 2*|x|` ULP
  | .log24 => { ulpBound := 3, absErrMicro := 1, expLinearSlope := 0 }      -- `<= 2^-21` on `[0.5, 2.0]`
  | .sminMax4 | .tex3dSampleLvl | .tex2dSampleLvl | .macroMdt =>
    { ulpBound := 8, absErrMicro := 1, expLinearSlope := 0 }

/-- 4D domain box for `FieldCert` verification (micro-units). -/
structure DomainBox4 where
  xLo : Int
  xHi : Int
  yLo : Int
  yHi : Int
  zLo : Int
  zHi : Int
  tLo : Int
  tHi : Int
  deriving DecidableEq, BEq

def DomainBox4.valid (b : DomainBox4) : Bool :=
  decide (b.xLo ≤ b.xHi) && decide (b.yLo ≤ b.yHi) &&
  decide (b.zLo ≤ b.zHi) && decide (b.tLo ≤ b.tHi)

/-- Builds the canonical 4D coordinate jet environment `(0 -> x, 1 -> y, 2 -> z, 3 -> t)` over `box`. -/
def domainBoxEnv (box : DomainBox4) : Nat → ClarkeAffineJet4
  | 0 => coordJet 0 box.xLo box.xHi
  | 1 => coordJet 1 box.yLo box.yHi
  | 2 => coordJet 2 box.zLo box.zHi
  | 3 => coordJet 3 box.tLo box.tHi
  | _ => invalidJet

/-- Pure-Kernel `FieldCert` checker: verifies finiteness (zero NaN/Inf paths), bounded
    Clarke-Lipschitz semi-norm, and mandatory exact dyadic `floor_f12(1 / L_b)` tape folding
    whenever `L_b > 1.0`. -/
def checkFieldCert (e : FluxDomainExpr) (box : DomainBox4) (foldedScale : Option (BitVec 13)) : Bool :=
  if !box.valid then false
  else
    let jet := @evalFluxDomainExpr ClarkeAffineJet4 instFluxDomainClarkeJet (domainBoxEnv box) e
    jet.finite && jet.val.valid && jet.lipBounded && validLipScaleFolding jet.lipSpace foldedScale

-- ============================================================================
-- Section 4: Closed Compositional Energy-Conserving BSDF Algebra (`OpticalCert`)
-- ============================================================================

/-- Physical material parameter vector in micro-units (`1_000_000 = 1.0`). -/
structure MaterialParams where
  albedoR   : Int
  albedoG   : Int
  albedoB   : Int
  roughness : Int
  metallic  : Int
  ior       : Int
  deriving DecidableEq, BEq

/-- Valid physical parameter hyperbox `S_valid`:
    `albedo ∈ [0, 1]^3`, `roughness ∈ [0.045, 1]`, `metallic ∈ [0, 1]`, `ior ∈ [1.0, 3.0]`. -/
def MaterialParams.inValidBox (m : MaterialParams) : Bool :=
  decide (0 ≤ m.albedoR) && decide (m.albedoR ≤ Int.ofNat microScale) &&
  decide (0 ≤ m.albedoG) && decide (m.albedoG ≤ Int.ofNat microScale) &&
  decide (0 ≤ m.albedoB) && decide (m.albedoB ≤ Int.ofNat microScale) &&
  decide (45000 ≤ m.roughness) && decide (m.roughness ≤ Int.ofNat microScale) &&
  decide (0 ≤ m.metallic) && decide (m.metallic ≤ Int.ofNat microScale) &&
  decide (Int.ofNat microScale ≤ m.ior) && decide (m.ior ≤ 3 * Int.ofNat microScale)

/-- Interval enclosure of a `MaterialParams` field into `S_valid` (from `ClarkeAffineJet4` ranges). -/
structure MaterialBox where
  albedoR   : MicroInterval
  albedoG   : MicroInterval
  albedoB   : MicroInterval
  roughness : MicroInterval
  metallic  : MicroInterval
  ior       : MicroInterval
  deriving DecidableEq, BEq

def ivInRange (iv : MicroInterval) (lo hi : Int) : Bool :=
  iv.valid && decide (lo ≤ iv.lo) && decide (iv.hi ≤ hi)

def MaterialBox.inValidBox (mb : MaterialBox) : Bool :=
  ivInRange mb.albedoR 0 (Int.ofNat microScale) &&
  ivInRange mb.albedoG 0 (Int.ofNat microScale) &&
  ivInRange mb.albedoB 0 (Int.ofNat microScale) &&
  ivInRange mb.roughness 45000 (Int.ofNat microScale) &&
  ivInRange mb.metallic 0 (Int.ofNat microScale) &&
  ivInRange mb.ior (Int.ofNat microScale) (3 * Int.ofNat microScale)

/-- Closed compositional BSDF combinator algebra (plus explicit `uncertifiedAdditive`
    so `checkBsdfCert` non-vacuously rejects uncertified additive lobes!). -/
inductive BsdfExpr where
  | lambert             (albedoMicro : Int)
  | ggx                 (f0Micro roughnessMicro : Int)
  | orenNayar           (albedoMicro roughnessMicro : Int)
  | sggx                (albedoMicro roughnessMicro : Int)
  | fresnelLayer        (iorMicro : Int) (coat base : BsdfExpr)
  | convexMix           (weightMicro : Int) (a b : BsdfExpr)
  | dielectricInterface (etaMicro rhoMicro tauMicro adjointScaleMicro : Int)
  | uncertifiedAdditive (a b : BsdfExpr)
  deriving DecidableEq, BEq

/-- Directional-hemispherical energy (`totalEnergyMaxMicro = sup(rho_hd + tau_hd)`),
    non-negativity, and `eta^2`-scaled Helmholtz reciprocity summary. -/
structure BsdfCertSummary where
  nonNeg              : Bool
  etaRecipOk          : Bool
  closedAlgebra       : Bool
  rhoMaxMicro         : Nat
  tauMaxMicro         : Nat
  totalEnergyMaxMicro : Nat
  deriving DecidableEq, BEq

/-- Evaluates exact directional-hemispherical reflectance/transmittance/total-energy upper bounds,
    non-negativity, and `eta^2`-scaled Helmholtz reciprocity over `BsdfExpr`.
    - `.ggx`: conservatively bounds grazing Fresnel reflectance at `rhoMaxMicro = microScale` (`1.0`).
    - `.dielectricInterface`: accepts `eta ∈ [1/3, 3.0]` (`[333333, 3000000]`), enforces `rho + tau <= 1`
      locally so energy-gaining lobes can never hide inside `convexMix`!
    - `.fresnelLayer`: tracks convex combination of total energy `max(E_coat, E_base) <= 1` so a
      pure reflector coat over a pure transmitter base is soundly certified! -/
def analyzeBsdf : BsdfExpr → BsdfCertSummary
  | .lambert a =>
    let ok := decide (0 ≤ a) && decide (a ≤ Int.ofNat microScale)
    let r := if a ≥ 0 then a.toNat else microScale + 1
    { nonNeg := ok, etaRecipOk := true, closedAlgebra := true,
      rhoMaxMicro := r, tauMaxMicro := 0, totalEnergyMaxMicro := r }
  | .ggx f0 r =>
    let ok := decide (0 ≤ f0) && decide (f0 ≤ Int.ofNat microScale) &&
              decide (45000 ≤ r) && decide (r ≤ Int.ofNat microScale)
    -- Grazing Fresnel reflectance of GGX approaches `1.0`, never `f0`!
    let rho := if ok then microScale else microScale + 1
    { nonNeg := ok, etaRecipOk := true, closedAlgebra := true,
      rhoMaxMicro := rho, tauMaxMicro := 0, totalEnergyMaxMicro := rho }
  | .orenNayar a r =>
    let ok := decide (0 ≤ a) && decide (a ≤ Int.ofNat microScale) &&
              decide (45000 ≤ r) && decide (r ≤ Int.ofNat microScale)
    let rho := if a ≥ 0 then a.toNat else microScale + 1
    { nonNeg := ok, etaRecipOk := true, closedAlgebra := true,
      rhoMaxMicro := rho, tauMaxMicro := 0, totalEnergyMaxMicro := rho }
  | .sggx a r =>
    let ok := decide (0 ≤ a) && decide (a ≤ Int.ofNat microScale) &&
              decide (45000 ≤ r) && decide (r ≤ Int.ofNat microScale)
    let rho := if a ≥ 0 then a.toNat else microScale + 1
    { nonNeg := ok, etaRecipOk := true, closedAlgebra := true,
      rhoMaxMicro := rho, tauMaxMicro := 0, totalEnergyMaxMicro := rho }
  | .fresnelLayer ior coat base =>
    let c := analyzeBsdf coat
    let b := analyzeBsdf base
    let iorOk := decide (Int.ofNat microScale ≤ ior) && decide (ior ≤ 3 * Int.ofNat microScale)
    let branchEnergyOk := decide (c.totalEnergyMaxMicro ≤ microScale) && decide (b.totalEnergyMaxMicro ≤ microScale)
    -- Energy-conserving symmetric Fresnel layer (`F * coat + (1 - F) * base`, `F ∈ [0, 1]`):
    -- total directional-hemispherical energy `<= max(E_coat, E_base)`!
    { nonNeg := iorOk && branchEnergyOk && c.nonNeg && b.nonNeg
      etaRecipOk := c.etaRecipOk && b.etaRecipOk
      closedAlgebra := c.closedAlgebra && b.closedAlgebra
      rhoMaxMicro := max c.rhoMaxMicro b.rhoMaxMicro
      tauMaxMicro := max c.tauMaxMicro b.tauMaxMicro
      totalEnergyMaxMicro := max c.totalEnergyMaxMicro b.totalEnergyMaxMicro }
  | .convexMix w a b =>
    let sa := analyzeBsdf a
    let sb := analyzeBsdf b
    let wOk := decide (0 ≤ w) && decide (w ≤ Int.ofNat microScale)
    let branchEnergyOk := decide (sa.totalEnergyMaxMicro ≤ microScale) && decide (sb.totalEnergyMaxMicro ≤ microScale)
    let wn := if w ≥ 0 then min w.toNat microScale else 0
    let invW := microScale - wn
    { nonNeg := wOk && branchEnergyOk && sa.nonNeg && sb.nonNeg
      etaRecipOk := sa.etaRecipOk && sb.etaRecipOk
      closedAlgebra := sa.closedAlgebra && sb.closedAlgebra
      rhoMaxMicro := ceilDiv (wn * sa.rhoMaxMicro + invW * sb.rhoMaxMicro) microScale
      tauMaxMicro := ceilDiv (wn * sa.tauMaxMicro + invW * sb.tauMaxMicro) microScale
      totalEnergyMaxMicro := ceilDiv (wn * sa.totalEnergyMaxMicro + invW * sb.totalEnergyMaxMicro) microScale }
  | .dielectricInterface eta rho tau adjScale =>
    -- Supports both air->medium and medium->air (`eta ∈ [1/3, 3.0]`); enforces `rho + tau <= 1` locally
    -- and exact `eta^2`-scaled reciprocity (`adjointScaleMicro == (eta * eta) / microScale`)!
    let etaOk := decide (333333 ≤ eta) && decide (eta ≤ 3 * Int.ofNat microScale)
    let expectedAdj : Int := Int.tdiv (eta * eta) (Int.ofNat microScale)
    let recipOk := etaOk && decide (adjScale = expectedAdj)
    let localEnergyOk := decide (0 ≤ rho) && decide (0 ≤ tau) && decide (rho + tau ≤ Int.ofNat microScale)
    let rn := if rho ≥ 0 then rho.toNat else microScale + 1
    let tn := if tau ≥ 0 then tau.toNat else microScale + 1
    { nonNeg := etaOk && localEnergyOk
      etaRecipOk := recipOk
      closedAlgebra := true
      rhoMaxMicro := rn
      tauMaxMicro := tn
      totalEnergyMaxMicro := rn + tn }
  | .uncertifiedAdditive a b =>
    let sa := analyzeBsdf a
    let sb := analyzeBsdf b
    { nonNeg := sa.nonNeg && sb.nonNeg
      etaRecipOk := sa.etaRecipOk && sb.etaRecipOk
      closedAlgebra := false
      rhoMaxMicro := sa.rhoMaxMicro + sb.rhoMaxMicro
      tauMaxMicro := sa.tauMaxMicro + sb.tauMaxMicro
      totalEnergyMaxMicro := sa.totalEnergyMaxMicro + sb.totalEnergyMaxMicro }

/-- Pure-Kernel BSDF certifier: enforces closed combinator algebra, non-negativity,
    `eta^2`-reciprocity, and directional-hemispherical energy conservation `rho_hd + tau_hd <= 1`. -/
def checkBsdfCert (e : BsdfExpr) : Bool :=
  let s := analyzeBsdf e
  s.closedAlgebra && s.nonNeg && s.etaRecipOk &&
  decide (s.rhoMaxMicro ≤ microScale) &&
  decide (s.tauMaxMicro ≤ microScale) &&
  decide (s.totalEnergyMaxMicro ≤ microScale)

-- ============================================================================
-- Section 5: Witness-Driven Spatial Predicates (`SpatialCert`)
-- ============================================================================

/-- 3D axis-aligned bounding box in micro-units (`1_000_000 = 1.0 m`, `1_000 = 1 mm`). -/
structure Box3Micro where
  minX : Int
  maxX : Int
  minY : Int
  maxY : Int
  minZ : Int
  maxZ : Int
  deriving DecidableEq, BEq

def Box3Micro.valid (b : Box3Micro) : Bool :=
  decide (b.minX ≤ b.maxX) && decide (b.minY ≤ b.maxY) && decide (b.minZ ≤ b.maxZ)

/-- 3D point or normal vector in micro-units. -/
structure Vec3Micro where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, BEq

/-- `cos(35 deg) ≈ 0.819152` in micro-units for upward-supported resting contact normals. -/
def cos35DegMicro : Int := 819152

/-- Fail-closed maximum octree subdivision depth (`2^8 = 256` per axis). -/
def maxSpatialOctreeDepth : Nat := 8

/-- Static octree proof witness partitioning a 3D overlap box into verified disjoint/non-interpenetrating leaves. -/
inductive OctreeCertTree where
  | leaf   (box : Box3Micro)
  | branch (box : Box3Micro) (children : List OctreeCertTree)

/-- Evaluates a spatial SDF expression over a `Box3Micro` (`t = 0`) using `ClarkeAffineJet4`. -/
def evalFieldBox3 (f : FluxDomainExpr) (b : Box3Micro) : ClarkeAffineJet4 :=
  @evalFluxDomainExpr ClarkeAffineJet4 instFluxDomainClarkeJet
    (domainBoxEnv { xLo := b.minX, xHi := b.maxX, yLo := b.minY, yHi := b.maxY, zLo := b.minZ, zHi := b.maxZ, tLo := 0, tHi := 0 }) f

/-- Degenerate point `Box3Micro` enclosing a single exact 3D point `p`. -/
def pointBox3 (p : Vec3Micro) : Box3Micro :=
  { minX := p.x, maxX := p.x, minY := p.y, maxY := p.y, minZ := p.z, maxZ := p.z }

/-- Evaluates a spatial SDF expression at point `p` (`t = 0`) using sound outward-rounded
    `ClarkeAffineJet4` (`evalFieldBox3 f (pointBox3 p)`) — NEVER approximate `MicroScalar`! -/
def evalFieldPointJet3 (f : FluxDomainExpr) (p : Vec3Micro) : ClarkeAffineJet4 :=
  evalFieldBox3 f (pointBox3 p)

def pointInBox3 (p : Vec3Micro) (b : Box3Micro) : Bool :=
  decide (b.minX ≤ p.x) && decide (p.x ≤ b.maxX) &&
  decide (b.minY ≤ p.y) && decide (p.y ≤ b.maxY) &&
  decide (b.minZ ≤ p.z) && decide (p.z ≤ b.maxZ)

/-- Checks that `children` form an exact 8-octant partition of `parent` at midpoint `(mx, my, mz)`. -/
def isExactOctantSplit (parent : Box3Micro) (children : List Box3Micro) : Bool :=
  let mx := Int.ediv (parent.minX + parent.maxX) 2
  let my := Int.ediv (parent.minY + parent.maxY) 2
  let mz := Int.ediv (parent.minZ + parent.maxZ) 2
  let expected : List Box3Micro := [
    { minX := parent.minX, maxX := mx, minY := parent.minY, maxY := my, minZ := parent.minZ, maxZ := mz },
    { minX := mx, maxX := parent.maxX, minY := parent.minY, maxY := my, minZ := parent.minZ, maxZ := mz },
    { minX := parent.minX, maxX := mx, minY := my, maxY := parent.maxY, minZ := parent.minZ, maxZ := mz },
    { minX := mx, maxX := parent.maxX, minY := my, maxY := parent.maxY, minZ := parent.minZ, maxZ := mz },
    { minX := parent.minX, maxX := mx, minY := parent.minY, maxY := my, minZ := mz, maxZ := parent.maxZ },
    { minX := mx, maxX := parent.maxX, minY := parent.minY, maxY := my, minZ := mz, maxZ := parent.maxZ },
    { minX := parent.minX, maxX := mx, minY := my, maxY := parent.maxY, minZ := mz, maxZ := parent.maxZ },
    { minX := mx, maxX := parent.maxX, minY := my, maxY := parent.maxY, minZ := mz, maxZ := parent.maxZ }
  ]
  decide (children = expected)

def OctreeCertTree.rootBox : OctreeCertTree → Box3Micro
  | .leaf b => b
  | .branch b _ => b

/-- Verifies a fail-closed octree certificate over unit-Lipschitz (`lipBounded && lipSpace <= 1.0`)
    fields `fA, fB` that every point in `rootBox` satisfies `dA(p) + dB(p) ≥ minSumMicro` OR
    `dA(p) ≥ max 0 minSumMicro` OR `dB(p) ≥ max 0 minSumMicro`.
    Fails closed immediately on depth exhaustion, non-Lipschitz/discontinuous fields, or `L > 1`. -/
def checkOctreeSeparation (fA fB : FluxDomainExpr) (minSumMicro : Int) : Nat → Box3Micro → OctreeCertTree → Bool
  | 0, _, _ => false
  | _ + 1, expectedBox, .leaf b =>
    if b != expectedBox || !b.valid then false
    else
      let jA := evalFieldBox3 fA b
      let jB := evalFieldBox3 fB b
      let lipOk := jA.lipBounded && jB.lipBounded &&
        decide (jA.lipSpace ≤ microScale) && decide (jB.lipSpace ≤ microScale)
      jA.finite && jB.finite && jA.val.valid && jB.val.valid && lipOk &&
      (decide (jA.val.lo + jB.val.lo ≥ minSumMicro) ||
       decide (jA.val.lo ≥ max 0 minSumMicro) ||
       decide (jB.val.lo ≥ max 0 minSumMicro))
  | depth + 1, expectedBox, .branch b children =>
    if b != expectedBox || !b.valid then false
    else if !isExactOctantSplit b (children.map OctreeCertTree.rootBox) then false
    else checkOctreeChildren fA fB minSumMicro depth children
where
  checkOctreeChildren (fA fB : FluxDomainExpr) (minSumMicro : Int) (depth : Nat) : List OctreeCertTree → Bool
    | [] => true
    | c :: rest =>
      checkOctreeSeparation fA fB minSumMicro depth c.rootBox c &&
      checkOctreeChildren fA fB minSumMicro depth rest

/-- Contact witness for `restingOn A B tolMicro contactPt`. -/
structure ContactWitness where
  contactPt : Vec3Micro
  normalB   : Vec3Micro -- outward unit normal of support `B` at `contactPt` (micro-units)
  octree    : OctreeCertTree

/-- Outward-rounded 3-axis central finite-difference gradient interval `(gx, gy, gz)` of `f`
    at `pt` over step `±h` (`h = 1000` = `1 mm`), computed via `evalFieldPointJet3`! -/
structure GradBox3 where
  gx : MicroInterval
  gy : MicroInterval
  gz : MicroInterval
  deriving DecidableEq, BEq

def centralGradBox3 (f : FluxDomainExpr) (pt : Vec3Micro) (h : Int := 1000) : Option GradBox3 :=
  if h ≤ 0 then none
  else
    -- Certify continuity & unit-Lipschitzness across the entire `[pt - h, pt + h]^3` stencil cube
    -- (prevents boundary-escape `select` jumps outside `overlapBox` from forging central differences!)
    let stencil : Box3Micro := {
      minX := pt.x - h, maxX := pt.x + h
      minY := pt.y - h, maxY := pt.y + h
      minZ := pt.z - h, maxZ := pt.z + h
    }
    let jBox := evalFieldBox3 f stencil
    if !jBox.finite || !jBox.val.valid || !jBox.lipBounded || !(decide (jBox.lipSpace ≤ microScale)) then none
    else
      let xp := evalFieldPointJet3 f { pt with x := pt.x + h }
      let xm := evalFieldPointJet3 f { pt with x := pt.x - h }
      let yp := evalFieldPointJet3 f { pt with y := pt.y + h }
      let ym := evalFieldPointJet3 f { pt with y := pt.y - h }
      let zp := evalFieldPointJet3 f { pt with z := pt.z + h }
      let zm := evalFieldPointJet3 f { pt with z := pt.z - h }
      if xp.finite && xm.finite && yp.finite && ym.finite && zp.finite && zm.finite &&
         xp.val.valid && xm.val.valid && yp.val.valid && ym.val.valid && zp.val.valid && zm.val.valid then
        some {
          gx := { lo := xp.val.lo - xm.val.hi, hi := xp.val.hi - xm.val.lo, finite := true }
          gy := { lo := yp.val.lo - ym.val.hi, hi := yp.val.hi - ym.val.lo, finite := true }
          gz := { lo := zp.val.lo - zm.val.hi, hi := zp.val.hi - zm.val.lo, finite := true }
        }
      else none

/-- Exact interval dot product `[lo, hi]` between two `MicroInterval` scalars (zero scaling). -/
private def rawIvMul (a b : MicroInterval) : Int × Int :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  (microMin (microMin p1 p2) (microMin p3 p4), microMax (microMax p1 p2) (microMax p3 p4))

/-- Verifies true 3-axis outward-rounded finite-difference upward normal of support `fB` AND
    opposing non-degenerate SDF gradient of prop `fA` at `contactPt` across worst-case intervals:
    1. Every vector in `gB` has unit-SDF magnitude (`minLenSq >= 1800^2`, `maxLenSq <= 2200^2`),
    2. Every vector in `gB` is upward (`gy.lo > 0` and `gy.lo^2 * 10^12 >= cos35DegMicro^2 * maxLenSq`),
    3. Witness `nB` is unit-length, upward, and aligned with EVERY vector in `gB` (`dotLo > 0`, `cos >= 0.98`),
    4. Every pair `(gA, gB)` has opposing outward normals (`dotAB.hi < 0`) and `gA` unit-SDF magnitude! -/
def checkUpwardContactNormals (fA fB : FluxDomainExpr) (pt nB : Vec3Micro) : Bool :=
  match centralGradBox3 fA pt 1000, centralGradBox3 fB pt 1000 with
  | some gA, some gB =>
    let gBMinLenSq : Nat := ivMinAbs gB.gx * ivMinAbs gB.gx + ivMinAbs gB.gy * ivMinAbs gB.gy + ivMinAbs gB.gz * ivMinAbs gB.gz
    let gBMaxLenSq : Nat := ivMaxAbs gB.gx * ivMaxAbs gB.gx + ivMaxAbs gB.gy * ivMaxAbs gB.gy + ivMaxAbs gB.gz * ivMaxAbs gB.gz
    let gAMinLenSq : Nat := ivMinAbs gA.gx * ivMinAbs gA.gx + ivMinAbs gA.gy * ivMinAbs gA.gy + ivMinAbs gA.gz * ivMinAbs gA.gz
    let gAMaxLenSq : Nat := ivMaxAbs gA.gx * ivMaxAbs gA.gx + ivMaxAbs gA.gy * ivMaxAbs gA.gy + ivMaxAbs gA.gz * ivMaxAbs gA.gz
    let nLenSq : Nat := nB.x.natAbs * nB.x.natAbs + nB.y.natAbs * nB.y.natAbs + nB.z.natAbs * nB.z.natAbs
    let cosSq : Nat := cos35DegMicro.toNat * cos35DegMicro.toNat
    let scaleSq : Nat := microScale * microScale
    let gBMagOk := decide (3240000 ≤ gBMinLenSq) && decide (gBMaxLenSq ≤ 4840000)
    let gAMagOk := decide (3240000 ≤ gAMinLenSq) && decide (gAMaxLenSq ≤ 4840000)
    let gBUpOk  := decide (gB.gy.lo > 0) && decide (gB.gy.lo.toNat * gB.gy.lo.toNat * scaleSq ≥ cosSq * gBMaxLenSq)
    let nUnitOk := decide (960000000000 ≤ nLenSq) && decide (nLenSq ≤ 1040000000000)
    let nUpOk   := decide (nB.y > 0) && decide (nB.y.natAbs * nB.y.natAbs * scaleSq ≥ cosSq * nLenSq)
    let nIx : MicroInterval := { lo := nB.x, hi := nB.x, finite := true }
    let nIy : MicroInterval := { lo := nB.y, hi := nB.y, finite := true }
    let nIz : MicroInterval := { lo := nB.z, hi := nB.z, finite := true }
    let (gnXLo, _) := rawIvMul gB.gx nIx
    let (gnYLo, _) := rawIvMul gB.gy nIy
    let (gnZLo, _) := rawIvMul gB.gz nIz
    let dotGNLo : Int := gnXLo + gnYLo + gnZLo
    let alignOk := decide (dotGNLo > 0) && decide (dotGNLo.toNat * dotGNLo.toNat * 100 ≥ 96 * gBMaxLenSq * nLenSq)
    let (_, abXHi) := rawIvMul gA.gx gB.gx
    let (_, abYHi) := rawIvMul gA.gy gB.gy
    let (_, abZHi) := rawIvMul gA.gz gB.gz
    let dotABHi : Int := abXHi + abYHi + abZHi
    let opposeOk := decide (dotABHi < 0)
    gBMagOk && gAMagOk && gBUpOk && nUnitOk && nUpOk && alignOk && opposeOk
  | _, _ => false

/-- Witness-driven `restingOn A B tolMicro` checker:
    1. Universal non-interpenetration over `overlapBox` (`dA + dB >= -tolMicro`, fail-closed unit-Lipschitz octree),
    2. `contactPt ∈ overlapBox` (prevents out-of-box contact spoofing!),
    3. Outward-rounded existential contact at `contactPt` (`ivMaxAbs dA <= tolMicro`, `ivMaxAbs dB <= tolMicro`,
       worst-case 3-axis upward normal `n_B · y_hat >= cos(35°)` and opposing prop normal `gA · gB < 0`). -/
def checkRestingOn (fA fB : FluxDomainExpr) (overlapBox : Box3Micro) (tolMicro : Nat)
    (w : ContactWitness) : Bool :=
  let nonInter := checkOctreeSeparation fA fB (-(Int.ofNat tolMicro)) (maxSpatialOctreeDepth + 1) overlapBox w.octree
  let dA := evalFieldPointJet3 fA w.contactPt
  let dB := evalFieldPointJet3 fB w.contactPt
  let contactOk :=
    pointInBox3 w.contactPt overlapBox &&
    dA.finite && dB.finite && dA.val.valid && dB.val.valid &&
    decide (ivMaxAbs dA.val ≤ tolMicro) &&
    decide (ivMaxAbs dB.val ≤ tolMicro) &&
    checkUpwardContactNormals fA fB w.contactPt w.normalB
  nonInter && contactOk

/-- Witness-driven `disjoint A B clearanceMicro` checker over fail-closed unit-Lipschitz octree subdivision. -/
def checkDisjoint (fA fB : FluxDomainExpr) (overlapBox : Box3Micro) (clearanceMicro : Nat)
    (octree : OctreeCertTree) : Bool :=
  checkOctreeSeparation fA fB (Int.ofNat clearanceMicro) (maxSpatialOctreeDepth + 1) overlapBox octree

/-- Euclidean distance upper bound (`ceil`) between two `Vec3Micro` points (unbounded `Nat.sqrt`). -/
def dist3CeilMicro (a b : Vec3Micro) : Nat :=
  let dx := (a.x - b.x).natAbs
  let dy := (a.y - b.y).natAbs
  let dz := (a.z - b.z).natAbs
  ceilIsqrt (dx * dx + dy * dy + dz * dz)

/-- One verified Lipschitz sphere covering a sub-segment `[p0, p1]` of a navigable capsule corridor. -/
structure CorridorSegmentCert where
  p0        : Vec3Micro
  p1        : Vec3Micro
  sampleBox : Box3Micro -- MUST enclose Minkowski-inflated `[min(p0,p1) - r_caps, max(p0,p1) + r_caps]`!
  deriving DecidableEq, BEq

/-- Verifies `b` encloses the Minkowski-inflated 3D AABB of swept capsule `[p0, p1]` with radius `r`. -/
def capsuleInBox3 (p0 p1 : Vec3Micro) (r : Nat) (b : Box3Micro) : Bool :=
  let ri : Int := Int.ofNat r
  b.valid &&
  decide (b.minX ≤ min p0.x p1.x - ri) && decide (max p0.x p1.x + ri ≤ b.maxX) &&
  decide (b.minY ≤ min p0.y p1.y - ri) && decide (max p0.y p1.y + ri ≤ b.maxY) &&
  decide (b.minZ ≤ min p0.z p1.z - ri) && decide (max p0.z p1.z + ri ≤ b.maxZ)

/-- Verifies one corridor segment `[p0, p1]` by 1D Lipschitz sphere covering around midpoint `q`:
    1. `sampleBox` encloses the full Minkowski-inflated 3D capsule AABB `[min - r, max + r]`,
    2. `d_world(q) > 0` AND `d_world(q) >= ceil(L_b * (r_caps + halfLen))` (scaling BOTH `r_caps`
       and `halfLen` by the certified `L_b` over the entire swept capsule volume!). -/
def checkCorridorSegment (world : FluxDomainExpr) (capsuleRadiusMicro : Nat)
    (seg : CorridorSegmentCert) : Bool :=
  if !capsuleInBox3 seg.p0 seg.p1 capsuleRadiusMicro seg.sampleBox then
    false
  else
    let jet := evalFieldBox3 world seg.sampleBox
    if !jet.finite || !jet.val.valid || !jet.lipBounded then false
    else
      let mid : Vec3Micro := {
        x := Int.ediv (seg.p0.x + seg.p1.x) 2
        y := Int.ediv (seg.p0.y + seg.p1.y) 2
        z := Int.ediv (seg.p0.z + seg.p1.z) 2
      }
      let dMid := evalFieldPointJet3 world mid
      let halfLen := max (dist3CeilMicro mid seg.p0) (dist3CeilMicro mid seg.p1)
      let reqDist := ceilDiv (jet.lipSpace * (capsuleRadiusMicro + halfLen)) microScale
      dMid.finite && dMid.val.valid && decide (dMid.val.lo > 0) && decide (dMid.val.lo ≥ Int.ofNat reqDist)

/-- Checks continuity of chained corridor segments from `start` to `goal`. -/
def checkCorridorChain (world : FluxDomainExpr) (capsuleRadiusMicro : Nat)
    (cur : Vec3Micro) (goal : Vec3Micro) : List CorridorSegmentCert → Bool
  | [] => cur == goal
  | seg :: rest =>
    seg.p0 == cur &&
    checkCorridorSegment world capsuleRadiusMicro seg &&
    checkCorridorChain world capsuleRadiusMicro seg.p1 goal rest

/-- Witness-driven `navigable world start goal capsuleRadiusMicro` corridor verifier (`0` holes). -/
def checkNavigable (world : FluxDomainExpr) (start goal : Vec3Micro) (capsuleRadiusMicro : Nat)
    (segs : List CorridorSegmentCert) : Bool :=
  !segs.isEmpty && checkCorridorChain world capsuleRadiusMicro start goal segs

/-- Opt-in `nyquistWidth` spatial aliasing predicate: checks projected pixel width
    `>= minPixelsMicro` at camera distance `distMicro` (`640x360`, focal `1.6 * 180 = 288 px`). -/
def checkNyquistWidth (featureWidthMicro distMicro minPixelsMicro : Nat) : Bool :=
  if distMicro == 0 then false
  else
    let projPxMicro := (featureWidthMicro * 288 * microScale) / distMicro
    decide (projPxMicro ≥ minPixelsMicro)

-- ============================================================================
-- Section 6: CPU Reference Oracle Parity & Web-Bundle Isolation Contract
-- ============================================================================

/-- Two-part ULP-aware CPU-oracle vs Dawn parity & web-import isolation report
    with positive scan-count floors (kills empty-scanner vacuity!). -/
structure CpuRefParityReport where
  checkedPixels       : Nat  -- must be `>= 640 * 360` (`230400`)
  interiorPsnrCentiDb : Nat  -- `4400 = 44.00 dB`
  envelopePsnrCentiDb : Nat  -- `4200 = 42.00 dB`
  boundaryPxBps       : Nat  -- `150 = 1.50%`
  deckImports         : List String
  jsEmitImports       : List String
  deriving DecidableEq, BEq

private def charsStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && charsStartsWith xs ys

private def charsContains : List Char → List Char → Bool
  | [], needle => needle.isEmpty
  | xs@(_ :: tail), needle => charsStartsWith xs needle || charsContains tail needle

private def stripSpaces : List Char → List Char
  | [] => []
  | c :: cs => if c == ' ' || c == '\t' || c == '\r' || c == '\n' then stripSpaces cs else c :: stripSpaces cs

/-- True iff an import string references `CpuRefImage` (exact or submodule) or the `Wrela.Impl.Sim` umbrella. -/
def isCpuRefImport (imp : String) : Bool :=
  let cs := stripSpaces imp.toList
  cs == "Wrela.Impl.Sim".toList ||
  charsStartsWith cs "Wrela.Impl.Sim.".toList ||
  charsContains cs "CpuRefImage".toList

def isNonEmptyImport (imp : String) : Bool :=
  !(stripSpaces imp.toList).isEmpty

/-- Enforces positive scan floors, `>= 44 dB` smooth interior, `>= 42 dB` `1 px` envelope,
    `< 1.5%` boundary pixels, non-empty module names, and strictly ZERO `CpuRefImage`/`Wrela.Impl.Sim`
    imports inside `Wrela.Impl.Deck` or `Wrela.Impl.JsEmit`! -/
def checkCpuRefParityAndIsolation (r : CpuRefParityReport) : Bool :=
  decide (r.checkedPixels ≥ 230400) &&
  decide (r.interiorPsnrCentiDb ≥ 4400) &&
  decide (r.envelopePsnrCentiDb ≥ 4200) &&
  decide (r.boundaryPxBps < 150) &&
  !r.deckImports.isEmpty &&
  !r.jsEmitImports.isEmpty &&
  r.deckImports.all isNonEmptyImport &&
  r.jsEmitImports.all isNonEmptyImport &&
  !(r.deckImports.any isCpuRefImport) &&
  !(r.jsEmitImports.any isCpuRefImport)

-- ============================================================================
-- Section 7: Non-Vacuous, Inhabited `VerifiedVisualCert` Contract
-- ============================================================================

/-- Production implementation interface for Epoch 3 Track C3 certifiers. -/
structure VisualCertImpl where
  certifyField       : FluxDomainExpr → DomainBox4 → Option (BitVec 13) → Bool
  computeInvLip      : Nat → Option (BitVec 13)
  wgslOpErr          : FluxV2Op → WgslOpErrorSpec
  certifyBsdf        : BsdfExpr → Bool
  certifyMaterialBox : MaterialBox → Bool
  certifyRestingOn   : FluxDomainExpr → FluxDomainExpr → Box3Micro → Nat → ContactWitness → Bool
  certifyDisjoint    : FluxDomainExpr → FluxDomainExpr → Box3Micro → Nat → OctreeCertTree → Bool
  certifyNavigable   : FluxDomainExpr → Vec3Micro → Vec3Micro → Nat → List CorridorSegmentCert → Bool
  certifyNyquist     : Nat → Nat → Nat → Bool
  certifyCpuOracle   : CpuRefParityReport → Bool
  observeFieldCert   : FluxDomainExpr → DomainBox4 → Option (BitVec 13) → GenesisObs

/-- Non-vacuous, inhabited Pure-Kernel contract binding production Track C3 certifiers to exact
    specifications, `Genesis.ExactBitDet`, and the leaf Mathlib theorems in `proofs/Theory/Visual/`. -/
structure VerifiedVisualCert (impl : VisualCertImpl) : Prop where
  field_matches      : ∀ e box sc, impl.certifyField e box sc = checkFieldCert e box sc
  inv_lip_matches    : ∀ lip, impl.computeInvLip lip = floorF12InvLip lip
  inv_lip_sound      : ∀ lip imm, impl.computeInvLip lip = some imm → f12ProdLeOne imm lip = true
  inv_lip_complete   : ∀ lip, microScale < lip → lip ≤ 16384 * microScale →
    (impl.computeInvLip lip).isSome = true
  norm3_origin_ok    : ∀ b : DomainBox4, b.valid = true →
    impl.certifyField (.norm3E (.var 0) (.var 1) (.var 2)) b none = true
  wgsl_err_matches   : ∀ op, impl.wgslOpErr op = wgslOpErrorSpec op
  bsdf_matches       : ∀ e, impl.certifyBsdf e = checkBsdfCert e
  bsdf_sound_energy  : ∀ e, impl.certifyBsdf e = true →
    let s := analyzeBsdf e
    s.closedAlgebra = true ∧ s.nonNeg = true ∧ s.etaRecipOk = true ∧
    s.totalEnergyMaxMicro ≤ microScale
  mat_box_matches    : ∀ mb, impl.certifyMaterialBox mb = mb.inValidBox
  resting_matches    : ∀ fA fB box tol w, impl.certifyRestingOn fA fB box tol w = checkRestingOn fA fB box tol w
  disjoint_matches   : ∀ fA fB box cl o, impl.certifyDisjoint fA fB box cl o = checkDisjoint fA fB box cl o
  navigable_matches  : ∀ w s g r segs, impl.certifyNavigable w s g r segs = checkNavigable w s g r segs
  nyquist_matches    : ∀ fw d mp, impl.certifyNyquist fw d mp = checkNyquistWidth fw d mp
  cpu_oracle_matches : ∀ r, impl.certifyCpuOracle r = checkCpuRefParityAndIsolation r
  obs_det            : ∀ e box sc,
    let ok := impl.certifyField e box sc
    ExactBitDet (fun _ : Unit => (impl.observeFieldCert e box sc).outputWords)
                (fun _ : Unit => [if ok then 1#32 else 0#32]) ∧
    (impl.observeFieldCert e box sc).enclosureValid = ok

-- ============================================================================
-- Section 8: Positive Controls & All `7` Mandatory Section 6.2 Negative Witnesses
-- ============================================================================

private def originBox : DomainBox4 :=
  { xLo := -1000000, xHi := 1000000, yLo := -1000000, yHi := 1000000,
    zLo := -1000000, zHi := 1000000, tLo := 0, tHi := 0 }

private def unitBox3 : Box3Micro :=
  { minX := -1000000, maxX := 1000000, minY := -1000000, maxY := 1000000,
    minZ := -1000000, maxZ := 1000000 }

private def oct8UnitBox3 : OctreeCertTree :=
  .branch unitBox3 [
    .leaf { minX := -1000000, maxX := 0, minY := -1000000, maxY := 0, minZ := -1000000, maxZ := 0 },
    .leaf { minX := 0, maxX := 1000000, minY := -1000000, maxY := 0, minZ := -1000000, maxZ := 0 },
    .leaf { minX := -1000000, maxX := 0, minY := 0, maxY := 1000000, minZ := -1000000, maxZ := 0 },
    .leaf { minX := 0, maxX := 1000000, minY := 0, maxY := 1000000, minZ := -1000000, maxZ := 0 },
    .leaf { minX := -1000000, maxX := 0, minY := -1000000, maxY := 0, minZ := 0, maxZ := 1000000 },
    .leaf { minX := 0, maxX := 1000000, minY := -1000000, maxY := 0, minZ := 0, maxZ := 1000000 },
    .leaf { minX := -1000000, maxX := 0, minY := 0, maxY := 1000000, minZ := 0, maxZ := 1000000 },
    .leaf { minX := 0, maxX := 1000000, minY := 0, maxY := 1000000, minZ := 0, maxZ := 1000000 }
  ]

/-- Positive control: `norm3(p)` containing `p = 0` certifies with `L = 1.0`, scaled `2.5*x` certifies
    with exact dyadic `floor_f12(1/2.5)`, `FresnelLayer(GGX, Lambert)` and reflector-over-transmitter
    certify, `restingOn` with `oct8UnitBox3` passes, and Minkowski-inflated `navigable` passes! -/
theorem witness_accept_visual_cert :
    let norm3Expr : FluxDomainExpr := .norm3E (.var 0) (.var 1) (.var 2)
    let jetN := @evalFluxDomainExpr ClarkeAffineJet4 instFluxDomainClarkeJet (domainBoxEnv originBox) norm3Expr
    let scaledExpr : FluxDomainExpr := .mul (.constF12 0x0410#13) (.var 0) -- `2.5 * x`
    let invScale := floorF12InvLip 2500000
    let fA : FluxDomainExpr := .negE (.var 1)
    let fB : FluxDomainExpr := .var 1
    let wRest : ContactWitness := {
      contactPt := { x := 0, y := 0, z := 0 }
      normalB := { x := 0, y := 1000000, z := 0 }
      octree := oct8UnitBox3
    }
    -- Open corridor above `y = 0`: `world = var 1`, segment at `y = 2.0 m`, `r = 0.3 m`, Minkowski-inflated box!
    let p0 : Vec3Micro := { x := 0, y := 2000000, z := 0 }
    let p1 : Vec3Micro := { x := 1000000, y := 2000000, z := 0 }
    let segBox : Box3Micro := {
      minX := -300000, maxX := 1300000,
      minY := 1700000, maxY := 2300000,
      minZ := -300000, maxZ := 300000
    }
    jetN.lipSpace = microScale ∧
    jetN.lipBounded = true ∧
    checkFieldCert norm3Expr originBox none = true ∧
    invScale.isSome = true ∧
    checkFieldCert scaledExpr originBox invScale = true ∧
    floorF12InvLip 20000000000 = none ∧
    checkBsdfCert (.fresnelLayer 1500000 (.ggx 40000 300000) (.lambert 800000)) = true ∧
    checkBsdfCert (.fresnelLayer 1500000 (.lambert 1000000) (.dielectricInterface 1500000 0 1000000 2250000)) = true ∧
    checkRestingOn fA fB unitBox3 1000 wRest = true ∧
    checkNavigable fB p0 p1 300000 [{ p0 := p0, p1 := p1, sampleBox := segBox }] = true ∧
    checkNyquistWidth 20000 2000000 2000000 = true ∧
    checkCpuRefParityAndIsolation {
      checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 80,
      deckImports := ["Wrela.Spec.Epoch2.DeckWasm"], jsEmitImports := ["Wrela.Impl.Wgsl.EmitFluxVm"]
    } = true := by
  decide

/-- Mutant #7: rejects `||d_C f|| = 2.5` without `floor_f12(1 / L_b)` tape scaling, rejects
    inward-rounded `f12` scale (`0x0366#13 * 2.509806 > 1.0`), rejects discontinuous `fract`/`floor`
    (`L = unbounded`), while accepting positive control `norm3(p)` at `p = 0`. -/
theorem witness_reject_field_lipschitz_overstep :
    let scaledExpr : FluxDomainExpr := .mul (.constF12 0x0410#13) (.var 0) -- `2.5 * x`, `L = 2.5`
    let fractExpr  : FluxDomainExpr := .fractE (.var 0)
    let floorExpr  : FluxDomainExpr := .floorE (.var 0)
    let norm3Expr  : FluxDomainExpr := .norm3E (.var 0) (.var 1) (.var 2)
    checkFieldCert scaledExpr originBox none = false ∧
    checkFieldCert scaledExpr originBox (some 0x03C0#13) = false ∧
    f12ProdLeOne 0x0366#13 2509806 = false ∧ -- exact dyadic check rejects `102/256 * 2.509806 > 1.0`!
    checkFieldCert fractExpr originBox none = false ∧
    checkFieldCert floorExpr originBox none = false ∧
    checkFieldCert norm3Expr originBox none = true := by
  decide

/-- Mutant #8: rejects unguarded `0 / 0` normal division, `sqrt(neg)` radiance paths,
    real-under-enclosed `sqrt(exp2(0.5) - 1.453125)` / `sqrt(-log2(67/64))`, NaN `smin` `kImm`,
    exact-dyadic `f12` `0/0` & `sqrt(-2^-20)`, AND huge `2^65` `1/(x - norm3(x,0,0))`! -/
theorem witness_reject_field_nan_radiance :
    let divZeroExpr  : FluxDomainExpr := .div (.var 0) (.var 0)
    let sqrtNegExpr  : FluxDomainExpr := .sqrtE (.var 0)
    let exp2NanExpr  : FluxDomainExpr := .sqrtE (.sub (.exp2E (.constF12 0x0380#13)) (.constF12 0x03DD#13))
    let log2NanExpr  : FluxDomainExpr := .sqrtE (.negE (.log2E (.constF12 0x03C3#13)))
    let sminNanKExpr : FluxDomainExpr := .sminE (.var 0) (.var 1) 0x07C1#13
    let f12ExactZero : FluxDomainExpr := .sub (.constF12 0x0081#13) (.add (.constF12 0x0041#13) (.constF12 0x0041#13))
    let f12SqrtNeg   : FluxDomainExpr := .sqrtE (.sub (.constF12 0x0040#13) (.constF12 0x0041#13))
    let hugeX : Int := Int.ofNat (1 <<< 65)
    let hugeBox : DomainBox4 := { xLo := hugeX, xHi := hugeX, yLo := 0, yHi := 0, zLo := 0, zHi := 0, tLo := 0, tHi := 0 }
    let hugeDivZero  : FluxDomainExpr := .div (.constF12 0x03C0#13) (.sub (.var 0) (.norm3E (.var 0) .zero .zero))
    checkFieldCert divZeroExpr originBox none = false ∧
    checkFieldCert sqrtNegExpr originBox none = false ∧
    checkFieldCert exp2NanExpr originBox none = false ∧
    checkFieldCert log2NanExpr originBox none = false ∧
    checkFieldCert sminNanKExpr originBox none = false ∧
    checkFieldCert (.div .zero f12ExactZero) originBox none = false ∧
    checkFieldCert f12SqrtNeg originBox none = false ∧
    checkFieldCert hugeDivZero hugeBox none = false := by
  decide

/-- Mutant #9: rejects uncertified additive BSDF lobe, `convexMix` hiding an over-unity dielectric
    lobe, material violating `rho_hd + tau_hd <= 1`, and dielectric interface violating `eta^2`-reciprocity. -/
theorem witness_reject_brdf_energy_gain :
    let addGain := BsdfExpr.uncertifiedAdditive (.lambert 700000) (.ggx 500000 200000)
    let addQuiet := BsdfExpr.uncertifiedAdditive (.lambert 300000) (.ggx 200000 200000)
    let hiddenGain := BsdfExpr.convexMix 500000 (.ggx 40000 50000) (.dielectricInterface 1500000 1800000 0 2250000)
    let overEnergy := BsdfExpr.dielectricInterface 1500000 600000 500000 2250000
    let badRecip := BsdfExpr.dielectricInterface 1500000 400000 400000 1000000
    let badMat : MaterialParams := { albedoR := 1200000, albedoG := 500000, albedoB := 500000, roughness := 200000, metallic := 0, ior := 1500000 }
    checkBsdfCert addGain = false ∧
    checkBsdfCert addQuiet = false ∧
    checkBsdfCert hiddenGain = false ∧
    checkBsdfCert overEnergy = false ∧
    checkBsdfCert badRecip = false ∧
    badMat.inValidBox = false := by
  decide

/-- Mutant #10: rejects two props overlapping by `5 mm` (`0x01D2#13` ≈ `5.005 mm`) under
    `restingOn(A, B, 1mm)` WITH `oct8UnitBox3`, rejects forged upward normal on a `90°` vertical wall,
    AND rejects boundary-escape `select` spoofing of an upside-down ceiling! -/
theorem witness_reject_spatial_interpenetration :
    let fA : FluxDomainExpr := .sub (.negE (.var 1)) (.constF12 0x01D2#13) -- penetrates 5 mm below `y = 0`!
    let fB : FluxDomainExpr := .var 1
    let wBad : ContactWitness := {
      contactPt := { x := 0, y := 0, z := 0 }
      normalB := { x := 0, y := 1000000, z := 0 }
      octree := oct8UnitBox3
    }
    -- 90° vertical wall `fWall = var 0` with forged `35°` witness normal `(573576, 819152, 0)`!
    let fWall : FluxDomainExpr := .var 0
    -- Boundary-escape upside-down ceiling (`select` jump just outside `y >= 0` box!)
    let bBox : Box3Micro := { minX := 0, maxX := 1000000, minY := 0, maxY := 1000000, minZ := 0, maxZ := 1000000 }
    let bCond : FluxDomainExpr := .add (.var 1) (.constF12 0x0100#13)
    let bCeil : FluxDomainExpr := .selectE bCond (.negE (.var 1)) (.constF12 0x09A0#13)
    let bProp : FluxDomainExpr := .selectE bCond (.var 1) (.constF12 0x01A0#13)
    let wEsc : ContactWitness := { contactPt := { x := 0, y := 0, z := 0 }, normalB := { x := 0, y := 1000000, z := 0 }, octree := .leaf bBox }
    checkOctreeSeparation fA fB (-1000) (maxSpatialOctreeDepth + 1) unitBox3 oct8UnitBox3 = false ∧
    checkRestingOn fA fB unitBox3 1000 wBad = false ∧
    checkUpwardContactNormals (.negE fWall) fWall { x := 0, y := 0, z := 0 } { x := 573576, y := 819152, z := 0 } = false ∧
    checkRestingOn bProp bCeil bBox 1000 wEsc = false := by
  decide

/-- Mutant #11: rejects a prop floating `15.6 mm` (`0x0240#13`) AND an `exp2`-disguised `86.3 mm`
    floating prop under `restingOn(A, B, 1mm)` even when `checkOctreeSeparation` PASSES! -/
theorem witness_reject_spatial_floating_gap :
    let fA : FluxDomainExpr := .sub (.constF12 0x0240#13) (.var 1) -- floats `15.625 mm` above `y = 0`!
    let fAExp2 : FluxDomainExpr :=
      .sub (.sub (.add (.constF12 0x03E0#13) (.constF12 0x0100#13)) (.exp2E (.constF12 0x0380#13))) (.var 1)
    let fB : FluxDomainExpr := .var 1
    let wFloat0 : ContactWitness := {
      contactPt := { x := 0, y := 0, z := 0 }
      normalB := { x := 0, y := 1000000, z := 0 }
      octree := oct8UnitBox3
    }
    let wFloatMid : ContactWitness := {
      contactPt := { x := 0, y := 8000, z := 0 }
      normalB := { x := 0, y := 1000000, z := 0 }
      octree := oct8UnitBox3
    }
    -- Non-vacuity proof: octree non-interpenetration PASSES, so rejection is genuinely from the floating gap!
    checkOctreeSeparation fA fB (-1000) (maxSpatialOctreeDepth + 1) unitBox3 oct8UnitBox3 = true ∧
    checkRestingOn fA fB unitBox3 1000 wFloat0 = false ∧
    checkRestingOn fA fB unitBox3 1000 wFloatMid = false ∧
    checkRestingOn fAExp2 fB unitBox3 1000 wFloat0 = false := by
  decide

/-- Mutant #12: rejects a wall-blocked waypoint corridor, uninflated 1D `sampleBox`, unscaled `L=10`
    floor-penetrating capsule, AND `exp2`/`log2` solid-rock corridors under `navigable`. -/
theorem witness_reject_spatial_blocked_corridor :
    let wallWorld : FluxDomainExpr := .sub (.absE (.sub (.var 0) (.constF12 0x0380#13))) (.constF12 0x02F3#13)
    let solidRockExp2 : FluxDomainExpr := .sub (.exp2E (.constF12 0x0380#13)) (.constF12 0x03DD#13)
    let solidRockLog2 : FluxDomainExpr := .negE (.log2E (.constF12 0x03C3#13))
    let p0 : Vec3Micro := { x := 0, y := 1000000, z := 0 }
    let p1 : Vec3Micro := { x := 1000000, y := 1000000, z := 0 }
    let inflatedBox : Box3Micro := {
      minX := -300000, maxX := 1300000, minY := 700000, maxY := 1300000, minZ := -300000, maxZ := 300000
    }
    let flatBox : Box3Micro := {
      minX := 0, maxX := 1000000, minY := 1000000, maxY := 1000000, minZ := 0, maxZ := 0
    }
    -- `10 * y` (`L = 10`) floor at `y = 0`, capsule `r = 0.30 m` at `y = 0.05 m` (penetrates floor by 25 cm!)
    let steepFloor : FluxDomainExpr := .mul (.constF12 0x0490#13) (.var 1)
    let q0 : Vec3Micro := { x := 0, y := 50000, z := 0 }
    let q1 : Vec3Micro := { x := 20000, y := 50000, z := 0 }
    let qBox : Box3Micro := {
      minX := -300000, maxX := 320000, minY := -250000, maxY := 350000, minZ := -300000, maxZ := 300000
    }
    checkNavigable wallWorld p0 p1 300000 [{ p0 := p0, p1 := p1, sampleBox := inflatedBox }] = false ∧
    checkNavigable solidRockExp2 p0 p1 300000 [{ p0 := p0, p1 := p1, sampleBox := inflatedBox }] = false ∧
    checkNavigable solidRockLog2 p0 p1 300000 [{ p0 := p0, p1 := p1, sampleBox := inflatedBox }] = false ∧
    checkNavigable (.var 1) p0 p1 300000 [{ p0 := p0, p1 := p1, sampleBox := flatBox }] = false ∧
    checkNavigable steepFloor q0 q1 300000 [{ p0 := q0, p1 := q1, sampleBox := qBox }] = false := by
  decide

/-- Mutant #13: rejects any import of `CpuRefImage` (exact, submodule, or `Wrela.Impl.Sim` umbrella)
    inside `Wrela.Impl.Deck` or `Wrela.Impl.JsEmit`, empty import lists, and degraded CPU-vs-Dawn parity. -/
theorem witness_reject_cpu_ref_web_leak :
    let leakDeck : CpuRefParityReport := {
      checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
      deckImports := ["Wrela.Impl.Sim.CpuRefImage"], jsEmitImports := ["Wrela.Impl.Wgsl.EmitFluxVm"]
    }
    let leakSubmod : CpuRefParityReport := {
      checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
      deckImports := ["Wrela.Spec.Epoch2.DeckWasm"], jsEmitImports := ["Wrela.Impl.Sim.CpuRefImage.Core"]
    }
    let leakUmbrella : CpuRefParityReport := {
      checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
      deckImports := ["Wrela.Impl.Sim"], jsEmitImports := ["Wrela.Impl.Wgsl.EmitFluxVm"]
    }
    let emptyScan : CpuRefParityReport := {
      checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
      deckImports := [], jsEmitImports := []
    }
    let badPsnr : CpuRefParityReport := {
      checkedPixels := 230400, interiorPsnrCentiDb := 4100, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
      deckImports := ["Wrela.Spec.Epoch2.DeckWasm"], jsEmitImports := ["Wrela.Impl.Wgsl.EmitFluxVm"]
    }
    checkCpuRefParityAndIsolation leakDeck = false ∧
    checkCpuRefParityAndIsolation leakSubmod = false ∧
    checkCpuRefParityAndIsolation leakUmbrella = false ∧
    checkCpuRefParityAndIsolation emptyScan = false ∧
    checkCpuRefParityAndIsolation badPsnr = false := by
  decide

end Wrela.Spec.Epoch3.VisualCert
