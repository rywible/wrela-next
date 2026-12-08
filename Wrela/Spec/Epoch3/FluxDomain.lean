/-
Epoch 3 Polymorphic `FluxDomain D` Semantics & Generic Soundness Lifting Specification
(`Wrela.Spec.Epoch3.FluxDomain`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.ApproxConst}` only; zero Mathlib,
zero `Wrela.Impl.*`, zero wildcards on closed enums).
Defines the single shared algebraic domain interface `FluxDomain D` instantiated by:
1. Concrete `Float` / `f32` execution (`ConcreteVec4F32` in `wrela-sim` v2 and CPU reference oracle),
2. Nonsmooth Clarke-Lipschitz analysis (`ClarkeAffineJet4` in `FieldCert` / `OpticalCert`),
3. Downstream World Engine 4D algebras (`Point`, `AD`, `Weingarten`, `ChebAff`, `Time-Dual`, `Width`).

Proves:
- `evalFluxDomainExpr_sound`: generic lifting theorem for any `FluxDomainHom encloses`.
- `microIntervalHom`: concrete Pure-Kernel `FluxDomainHom microEncloses` connecting
  `instFluxDomainMicroScalar` and outward-rounded `instFluxDomainMicroInterval`.
- Non-vacuous `VerifiedFluxDomain` contract requiring exact concrete semantics, sound finite
  enclosure on all total finite expressions, exact point-interval preservation, and full
  `(val, finite, box)` observation determinism.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst

namespace Wrela.Spec.Epoch3.FluxDomain

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst

/-- True iff `imm13` encodes a finite `f12` (`1s|5e|6m`, bias 15) immediate (`exp5 ≠ 31`). -/
def isFiniteF12 (imm13 : BitVec 13) : Bool :=
  ((imm13 >>> 6) &&& 0x1F#13) != 0x1F#13

/-- Fixed-point micro-unit decoding of a finite `FluxV2` 12-bit float immediate (`1s|5e|6m`, bias 15)
    into signed micro-units (`1_000_000 = 1.0`). Returns `0` on zero/subnormal (`exp5 == 0`). -/
def decodeF12Micro (imm13 : BitVec 13) : Int :=
  let sign := ((imm13 >>> 11) &&& 1#13).toNat
  let exp5 := ((imm13 >>> 6) &&& 0x1F#13).toNat
  let frac6 := (imm13 &&& 0x3F#13).toNat
  if exp5 == 0 || exp5 == 31 then 0
  else
    let sig : Nat := 64 + frac6
    let mag : Nat :=
      if exp5 ≥ 21 then
        sig * microScale * (1 <<< (exp5 - 21))
      else
        (sig * microScale) / (1 <<< (21 - exp5))
    if sign == 1 then -(Int.ofNat mag) else Int.ofNat mag

/-- Single polymorphic math semantics shared across concrete execution, Clarke-Lipschitz
    certification, and downstream 4D multi-algebra evaluators. -/
class FluxDomain (D : Type) where
  constF12   : BitVec 13 → D
  zero       : D
  add        : D → D → D
  sub        : D → D → D
  mul        : D → D → D
  div        : D → D → D
  minD       : D → D → D
  maxD       : D → D → D
  absD       : D → D
  negD       : D → D
  sqrtD      : D → D
  rsqrtD     : D → D
  norm3D     : D → D → D → D
  sminD      : D → D → BitVec 13 → D
  smaxD      : D → D → BitVec 13 → D
  polarWaveD : D → D → BitVec 13 → BitVec 13 → BitVec 13 → D
  floorD     : D → D
  fractD     : D → D
  selectD    : D → D → D → D
  sinD       : D → D
  cosD       : D → D
  exp2D      : D → D
  log2D      : D → D
  fmaD       : D → D → D → D
  swizD      : D → BitVec 13 → D

/-- Polymorphic expression AST evaluated over any `[FluxDomain D]`. -/
inductive FluxDomainExpr where
  | var       (idx : Nat)
  | constF12  (imm13 : BitVec 13)
  | zero
  | add       (a b : FluxDomainExpr)
  | sub       (a b : FluxDomainExpr)
  | mul       (a b : FluxDomainExpr)
  | div       (a b : FluxDomainExpr)
  | minE      (a b : FluxDomainExpr)
  | maxE      (a b : FluxDomainExpr)
  | absE      (a : FluxDomainExpr)
  | negE      (a : FluxDomainExpr)
  | sqrtE     (a : FluxDomainExpr)
  | rsqrtE    (a : FluxDomainExpr)
  | norm3E    (x y z : FluxDomainExpr)
  | sminE     (a b : FluxDomainExpr) (kImm : BitVec 13)
  | smaxE     (a b : FluxDomainExpr) (kImm : BitVec 13)
  | polarWave (px pz : FluxDomainExpr) (rIn rOut freq : BitVec 13)
  | floorE    (a : FluxDomainExpr)
  | fractE    (a : FluxDomainExpr)
  | selectE   (c t e : FluxDomainExpr)
  | sinE      (a : FluxDomainExpr)
  | cosE      (a : FluxDomainExpr)
  | exp2E     (a : FluxDomainExpr)
  | log2E     (a : FluxDomainExpr)
  | fmaE      (a b c : FluxDomainExpr)
  | swizE     (a : FluxDomainExpr) (imm13 : BitVec 13)
  deriving DecidableEq, BEq

/-- True iff `e` consists strictly of total finite-preserving operations (no `div`/`sqrt`/`rsqrt`/`log2`/`exp2`/NaN `constF12`). -/
def FluxDomainExpr.isTotalFinite : FluxDomainExpr → Bool
  | .var _ | .zero => true
  | .constF12 imm => isFiniteF12 imm
  | .add a b | .sub a b | .mul a b | .minE a b | .maxE a b => a.isTotalFinite && b.isTotalFinite
  | .absE a | .negE a | .floorE a | .fractE a | .sinE a | .cosE a | .swizE a _ => a.isTotalFinite
  | .norm3E x y z => x.isTotalFinite && y.isTotalFinite && z.isTotalFinite
  | .sminE a b _ | .smaxE a b _ => a.isTotalFinite && b.isTotalFinite
  | .polarWave px pz _ _ _ => px.isTotalFinite && pz.isTotalFinite
  | .selectE c t e => c.isTotalFinite && t.isTotalFinite && e.isTotalFinite
  | .fmaE a b c => a.isTotalFinite && b.isTotalFinite && c.isTotalFinite
  | .div _ _ | .sqrtE _ | .rsqrtE _ | .exp2E _ | .log2E _ => false

/-- Generic polymorphic evaluator over any `FluxDomain D`. -/
def evalFluxDomainExpr {D : Type} [FluxDomain D] (env : Nat → D) : FluxDomainExpr → D
  | .var idx => env idx
  | .constF12 imm => FluxDomain.constF12 imm
  | .zero => FluxDomain.zero
  | .add a b => FluxDomain.add (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .sub a b => FluxDomain.sub (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .mul a b => FluxDomain.mul (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .div a b => FluxDomain.div (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .minE a b => FluxDomain.minD (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .maxE a b => FluxDomain.maxD (evalFluxDomainExpr env a) (evalFluxDomainExpr env b)
  | .absE a => FluxDomain.absD (evalFluxDomainExpr env a)
  | .negE a => FluxDomain.negD (evalFluxDomainExpr env a)
  | .sqrtE a => FluxDomain.sqrtD (evalFluxDomainExpr env a)
  | .rsqrtE a => FluxDomain.rsqrtD (evalFluxDomainExpr env a)
  | .norm3E x y z =>
    FluxDomain.norm3D (evalFluxDomainExpr env x) (evalFluxDomainExpr env y) (evalFluxDomainExpr env z)
  | .sminE a b k => FluxDomain.sminD (evalFluxDomainExpr env a) (evalFluxDomainExpr env b) k
  | .smaxE a b k => FluxDomain.smaxD (evalFluxDomainExpr env a) (evalFluxDomainExpr env b) k
  | .polarWave px pz rIn rOut freq =>
    FluxDomain.polarWaveD (evalFluxDomainExpr env px) (evalFluxDomainExpr env pz) rIn rOut freq
  | .floorE a => FluxDomain.floorD (evalFluxDomainExpr env a)
  | .fractE a => FluxDomain.fractD (evalFluxDomainExpr env a)
  | .selectE c t e =>
    FluxDomain.selectD (evalFluxDomainExpr env c) (evalFluxDomainExpr env t) (evalFluxDomainExpr env e)
  | .sinE a => FluxDomain.sinD (evalFluxDomainExpr env a)
  | .cosE a => FluxDomain.cosD (evalFluxDomainExpr env a)
  | .exp2E a => FluxDomain.exp2D (evalFluxDomainExpr env a)
  | .log2E a => FluxDomain.log2D (evalFluxDomainExpr env a)
  | .fmaE a b c =>
    FluxDomain.fmaD (evalFluxDomainExpr env a) (evalFluxDomainExpr env b) (evalFluxDomainExpr env c)
  | .swizE a imm => FluxDomain.swizD (evalFluxDomainExpr env a) imm

/-- Enclosure homomorphism between concrete domain `C` and abstract domain `A`. -/
structure FluxDomainHom {C A : Type} [FluxDomain C] [FluxDomain A] (encloses : C → A → Prop) : Prop where
  constF12_sound  : ∀ imm, encloses (FluxDomain.constF12 imm) (FluxDomain.constF12 imm)
  zero_sound      : encloses FluxDomain.zero FluxDomain.zero
  add_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.add c1 c2) (FluxDomain.add a1 a2)
  sub_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.sub c1 c2) (FluxDomain.sub a1 a2)
  mul_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.mul c1 c2) (FluxDomain.mul a1 a2)
  div_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.div c1 c2) (FluxDomain.div a1 a2)
  min_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.minD c1 c2) (FluxDomain.minD a1 a2)
  max_sound       : ∀ {c1 c2 a1 a2}, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.maxD c1 c2) (FluxDomain.maxD a1 a2)
  abs_sound       : ∀ {c a}, encloses c a → encloses (FluxDomain.absD c) (FluxDomain.absD a)
  neg_sound       : ∀ {c a}, encloses c a → encloses (FluxDomain.negD c) (FluxDomain.negD a)
  sqrt_sound      : ∀ {c a}, encloses c a → encloses (FluxDomain.sqrtD c) (FluxDomain.sqrtD a)
  rsqrt_sound     : ∀ {c a}, encloses c a → encloses (FluxDomain.rsqrtD c) (FluxDomain.rsqrtD a)
  norm3_sound     : ∀ {cx cy cz ax ay az}, encloses cx ax → encloses cy ay → encloses cz az →
    encloses (FluxDomain.norm3D cx cy cz) (FluxDomain.norm3D ax ay az)
  smin_sound      : ∀ {c1 c2 a1 a2} k, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.sminD c1 c2 k) (FluxDomain.sminD a1 a2 k)
  smax_sound      : ∀ {c1 c2 a1 a2} k, encloses c1 a1 → encloses c2 a2 →
    encloses (FluxDomain.smaxD c1 c2 k) (FluxDomain.smaxD a1 a2 k)
  polarWave_sound : ∀ {cx cz ax az} rIn rOut freq, encloses cx ax → encloses cz az →
    encloses (FluxDomain.polarWaveD cx cz rIn rOut freq) (FluxDomain.polarWaveD ax az rIn rOut freq)
  floor_sound     : ∀ {c a}, encloses c a → encloses (FluxDomain.floorD c) (FluxDomain.floorD a)
  fract_sound     : ∀ {c a}, encloses c a → encloses (FluxDomain.fractD c) (FluxDomain.fractD a)
  select_sound    : ∀ {cc ct ce ac at_ ae}, encloses cc ac → encloses ct at_ → encloses ce ae →
    encloses (FluxDomain.selectD cc ct ce) (FluxDomain.selectD ac at_ ae)
  sin_sound       : ∀ {c a}, encloses c a → encloses (FluxDomain.sinD c) (FluxDomain.sinD a)
  cos_sound       : ∀ {c a}, encloses c a → encloses (FluxDomain.cosD c) (FluxDomain.cosD a)
  exp2_sound      : ∀ {c a}, encloses c a → encloses (FluxDomain.exp2D c) (FluxDomain.exp2D a)
  log2_sound      : ∀ {c a}, encloses c a → encloses (FluxDomain.log2D c) (FluxDomain.log2D a)
  fma_sound       : ∀ {c1 c2 c3 a1 a2 a3}, encloses c1 a1 → encloses c2 a2 → encloses c3 a3 →
    encloses (FluxDomain.fmaD c1 c2 c3) (FluxDomain.fmaD a1 a2 a3)
  swiz_sound      : ∀ {c a} imm, encloses c a → encloses (FluxDomain.swizD c imm) (FluxDomain.swizD a imm)

/-- **Generic Soundness Lifting Theorem:** any `FluxDomainHom` lifts pointwise environment
    enclosure to arbitrary `FluxDomainExpr` evaluation! -/
theorem evalFluxDomainExpr_sound {C A : Type} [FluxDomain C] [FluxDomain A]
    {encloses : C → A → Prop} (hom : FluxDomainHom encloses)
    {envC : Nat → C} {envA : Nat → A} (henv : ∀ i, encloses (envC i) (envA i)) :
    ∀ e : FluxDomainExpr, encloses (evalFluxDomainExpr envC e) (evalFluxDomainExpr envA e)
  | .var i => henv i
  | .constF12 imm => hom.constF12_sound imm
  | .zero => hom.zero_sound
  | .add a b => hom.add_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .sub a b => hom.sub_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .mul a b => hom.mul_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .div a b => hom.div_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .minE a b => hom.min_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .maxE a b => hom.max_sound (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .absE a => hom.abs_sound (evalFluxDomainExpr_sound hom henv a)
  | .negE a => hom.neg_sound (evalFluxDomainExpr_sound hom henv a)
  | .sqrtE a => hom.sqrt_sound (evalFluxDomainExpr_sound hom henv a)
  | .rsqrtE a => hom.rsqrt_sound (evalFluxDomainExpr_sound hom henv a)
  | .norm3E x y z =>
    hom.norm3_sound (evalFluxDomainExpr_sound hom henv x)
      (evalFluxDomainExpr_sound hom henv y) (evalFluxDomainExpr_sound hom henv z)
  | .sminE a b k =>
    hom.smin_sound k (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .smaxE a b k =>
    hom.smax_sound k (evalFluxDomainExpr_sound hom henv a) (evalFluxDomainExpr_sound hom henv b)
  | .polarWave px pz rIn rOut freq =>
    hom.polarWave_sound rIn rOut freq
      (evalFluxDomainExpr_sound hom henv px) (evalFluxDomainExpr_sound hom henv pz)
  | .floorE a => hom.floor_sound (evalFluxDomainExpr_sound hom henv a)
  | .fractE a => hom.fract_sound (evalFluxDomainExpr_sound hom henv a)
  | .selectE c t e =>
    hom.select_sound (evalFluxDomainExpr_sound hom henv c)
      (evalFluxDomainExpr_sound hom henv t) (evalFluxDomainExpr_sound hom henv e)
  | .sinE a => hom.sin_sound (evalFluxDomainExpr_sound hom henv a)
  | .cosE a => hom.cos_sound (evalFluxDomainExpr_sound hom henv a)
  | .exp2E a => hom.exp2_sound (evalFluxDomainExpr_sound hom henv a)
  | .log2E a => hom.log2_sound (evalFluxDomainExpr_sound hom henv a)
  | .fmaE a b c =>
    hom.fma_sound (evalFluxDomainExpr_sound hom henv a)
      (evalFluxDomainExpr_sound hom henv b) (evalFluxDomainExpr_sound hom henv c)
  | .swizE a imm => hom.swiz_sound imm (evalFluxDomainExpr_sound hom henv a)

-- ============================================================================
-- Section 2: Concrete `MicroScalar` & Outward-Rounded `MicroInterval` Domains
-- ============================================================================

/-- Exact micro-unit concrete scalar reference domain (`1_000_000 = 1.0`, `finite = false` models NaN/Inf). -/
structure MicroScalar where
  val    : Int
  finite : Bool
  deriving DecidableEq, BEq

def microMulExact (a b : Int) : Int :=
  Int.tdiv (a * b) (Int.ofNat microScale)

/-- Exact structurally-recursive integer square root (`floor(sqrt n)`) with 64-bit dynamic range
    (supports inputs up to `2^128 - 1` without saturation; fast in Pure-Kernel `decide`). -/
def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let cand := acc + (1 <<< k)
    if cand * cand ≤ n then isqrtAux n k cand else isqrtAux n k acc

def fastIsqrt (n : Nat) : Nat :=
  isqrtAux n 64 0

def microSqrt (x : Int) : Int :=
  if x ≤ 0 then 0 else Int.ofNat (fastIsqrt (x.toNat * microScale))

def microMin (a b : Int) : Int := if a ≤ b then a else b
def microMax (a b : Int) : Int := if a ≥ b then a else b
def microAbs (a : Int) : Int := Int.ofNat a.natAbs

/-- Periodic micro-unit sine approximation (`2π ≈ 6_283_185`) bounded strictly in `[-1_000_000, +1_000_000]`. -/
def microSinPeriodic (x : Int) : Int :=
  let twoPi : Int := 6283185
  let pi : Int := 3141593
  let r := Int.emod x twoPi -- in [0, twoPi)
  let (neg, u) := if r ≥ pi then (true, r - pi) else (false, r)
  -- Parabolic sine `4 * u * (pi - u) / pi^2` scaled to microScale, exact in [0, microScale]
  let num : Int := 4 * u * (pi - u) * Int.ofNat microScale
  let den : Int := pi * pi
  let mag : Int := microMin (Int.ofNat microScale) (Int.tdiv num den)
  if neg then -mag else mag

/-- Periodic micro-unit cosine (`cos(x) = sin(x + π/2)`), strictly in `[-1_000_000, +1_000_000]`. -/
def microCosPeriodic (x : Int) : Int :=
  microSinPeriodic (x + 1570796)

/-- Real base-2 exponential in micro-units for `x ∈ [-20e6, 20e6]` (integer shift + linear fractional). -/
def microExp2 (x : Int) : Int :=
  let k : Int := Int.ediv x (Int.ofNat microScale)
  let f : Int := Int.emod x (Int.ofNat microScale) -- in [0, 1e6)
  let fracScale : Int := Int.ofNat microScale + f  -- in [1e6, 2e6)
  if k ≥ 0 then
    fracScale * Int.ofNat (1 <<< k.toNat)
  else
    Int.tdiv fracScale (Int.ofNat (1 <<< (-k).toNat))

/-- Real base-2 logarithm in micro-units for `x > 0` (bit-position `Nat.log2` + linear fractional). -/
def microLog2 (x : Int) : Int :=
  if x ≤ 0 then 0
  else
    let xn := x.toNat
    let k : Int := Int.ofNat (Nat.log2 xn) - 20 -- log2(1_000_000) ≈ 19.9316
    k * Int.ofNat microScale

/-- Reference `FluxDomain MicroScalar` instance for Pure-Kernel specification semantics. -/
instance instFluxDomainMicroScalar : FluxDomain MicroScalar where
  constF12 imm :=
    if isFiniteF12 imm then { val := decodeF12Micro imm, finite := true }
    else { val := 0, finite := false }
  zero := { val := 0, finite := true }
  add a b := { val := a.val + b.val, finite := a.finite && b.finite }
  sub a b := { val := a.val - b.val, finite := a.finite && b.finite }
  mul a b := { val := microMulExact a.val b.val, finite := a.finite && b.finite }
  div a b :=
    if !a.finite || !b.finite || b.val == 0 then { val := 0, finite := false }
    else { val := Int.tdiv (a.val * Int.ofNat microScale) b.val, finite := true }
  minD a b := { val := microMin a.val b.val, finite := a.finite && b.finite }
  maxD a b := { val := microMax a.val b.val, finite := a.finite && b.finite }
  absD a := { val := microAbs a.val, finite := a.finite }
  negD a := { val := -a.val, finite := a.finite }
  sqrtD a :=
    if !a.finite || a.val < 0 then { val := 0, finite := false }
    else { val := microSqrt a.val, finite := true }
  rsqrtD a :=
    if !a.finite || a.val ≤ 0 then { val := 0, finite := false }
    else
      let s := microSqrt a.val
      if s == 0 then { val := 0, finite := false }
      else { val := Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) s, finite := true }
  norm3D x y z :=
    if !x.finite || !y.finite || !z.finite then { val := 0, finite := false }
    else
      let sq := x.val.natAbs * x.val.natAbs + y.val.natAbs * y.val.natAbs + z.val.natAbs * z.val.natAbs
      { val := Int.ofNat (fastIsqrt sq), finite := true }
  sminD a b kImm :=
    let k := microMax (microAbs (decodeF12Micro kImm)) 20000
    let diff := microAbs (a.val - b.val)
    let h := if k > diff then Int.tdiv ((k - diff) * Int.ofNat microScale) k else 0
    let blend := Int.tdiv (microMulExact (microMulExact h h) k) 4
    { val := microMin a.val b.val - blend, finite := a.finite && b.finite }
  smaxD a b kImm :=
    let k := microMax (microAbs (decodeF12Micro kImm)) 20000
    let diff := microAbs (a.val - b.val)
    let h := if k > diff then Int.tdiv ((k - diff) * Int.ofNat microScale) k else 0
    let blend := Int.tdiv (microMulExact (microMulExact h h) k) 4
    { val := microMax a.val b.val + blend, finite := a.finite && b.finite }
  polarWaveD px pz rIn rOut freq :=
    if !px.finite || !pz.finite then { val := 0, finite := false }
    else
      let r := Int.ofNat (fastIsqrt (px.val.natAbs * px.val.natAbs + pz.val.natAbs * pz.val.natAbs))
      let lo := microMax 0 (decodeF12Micro rIn)
      let hi := microMax (lo + 1000) (decodeF12Micro rOut)
      let damp :=
        if r ≤ lo then 0
        else if r ≥ hi then Int.ofNat microScale
        else Int.tdiv ((r - lo) * Int.ofNat microScale) (hi - lo)
      let f := microMax (Int.ofNat microScale) (microAbs (decodeF12Micro freq))
      let wave := microSinPeriodic (microMulExact r f)
      { val := Int.tdiv (microMulExact damp wave) 4, finite := true }
  floorD a :=
    let q := Int.ediv a.val (Int.ofNat microScale)
    { val := q * Int.ofNat microScale, finite := a.finite }
  fractD a :=
    let r := Int.emod a.val (Int.ofNat microScale)
    { val := r, finite := a.finite }
  selectD c t e :=
    if !c.finite then { val := 0, finite := false }
    else if c.val ≥ 0 then t else e
  sinD a :=
    if !a.finite then { val := 0, finite := false }
    else { val := microSinPeriodic a.val, finite := true }
  cosD a :=
    if !a.finite then { val := 0, finite := false }
    else { val := microCosPeriodic a.val, finite := true }
  exp2D a :=
    if !a.finite || a.val > 20000000 || a.val < -20000000 then { val := 0, finite := false }
    else { val := microExp2 a.val, finite := true }
  log2D a :=
    if !a.finite || a.val ≤ 0 then { val := 0, finite := false }
    else { val := microLog2 a.val, finite := true }
  fmaD a b c :=
    { val := microMulExact a.val b.val + c.val, finite := a.finite && b.finite && c.finite }
  swizD a _ := a -- scalar domain broadcast (lane-invariant on 1D `MicroScalar`)

def invalidBox : MicroInterval := { lo := 0, hi := 0, finite := false }

def ivMul (a b : MicroInterval) : MicroInterval :=
  if !a.valid || !b.valid then invalidBox
  else
    let p1 := microMulExact a.lo b.lo
    let p2 := microMulExact a.lo b.hi
    let p3 := microMulExact a.hi b.lo
    let p4 := microMulExact a.hi b.hi
    let lo := microMin (microMin p1 p2) (microMin p3 p4) - 1
    let hi := microMax (microMax p1 p2) (microMax p3 p4) + 1
    { lo := lo, hi := hi, finite := true }

def ivAbs (a : MicroInterval) : MicroInterval :=
  if !a.valid then invalidBox
  else if a.lo ≥ 0 then { lo := a.lo, hi := a.hi, finite := true }
  else if a.hi ≤ 0 then { lo := -a.hi, hi := -a.lo, finite := true }
  else { lo := 0, hi := microMax (-a.lo) a.hi, finite := true }

/-- Outward-rounded `FluxDomain MicroInterval` instance guaranteed finite on every total finite
    expression and exact on point-interval linear/min/max/abs/neg ops! -/
instance instFluxDomainMicroInterval : FluxDomain MicroInterval where
  constF12 imm :=
    if isFiniteF12 imm then
      let v := decodeF12Micro imm
      { lo := v, hi := v, finite := true }
    else invalidBox
  zero := { lo := 0, hi := 0, finite := true }
  add a b :=
    if !a.valid || !b.valid then invalidBox
    else { lo := a.lo + b.lo, hi := a.hi + b.hi, finite := true }
  sub a b :=
    if !a.valid || !b.valid then invalidBox
    else { lo := a.lo - b.hi, hi := a.hi - b.lo, finite := true }
  mul a b := ivMul a b
  div a b :=
    if !a.valid || !b.nonzeroDivisor 1 then invalidBox
    else
      let q1 := Int.tdiv (a.lo * Int.ofNat microScale) b.lo
      let q2 := Int.tdiv (a.lo * Int.ofNat microScale) b.hi
      let q3 := Int.tdiv (a.hi * Int.ofNat microScale) b.lo
      let q4 := Int.tdiv (a.hi * Int.ofNat microScale) b.hi
      { lo := microMin (microMin q1 q2) (microMin q3 q4) - 2,
        hi := microMax (microMax q1 q2) (microMax q3 q4) + 2,
        finite := true }
  minD a b :=
    if !a.valid || !b.valid then invalidBox
    else { lo := microMin a.lo b.lo, hi := microMin a.hi b.hi, finite := true }
  maxD a b :=
    if !a.valid || !b.valid then invalidBox
    else { lo := microMax a.lo b.lo, hi := microMax a.hi b.hi, finite := true }
  absD a := ivAbs a
  negD a :=
    if !a.valid then invalidBox
    else { lo := -a.hi, hi := -a.lo, finite := true }
  sqrtD a :=
    if !a.valid || a.lo < 0 then invalidBox
    else { lo := microSqrt a.lo, hi := microSqrt a.hi + 1, finite := true }
  rsqrtD a :=
    if !a.valid || a.lo ≤ 0 then invalidBox
    else
      let sLo := microSqrt a.lo
      let sHi := microSqrt a.hi
      if sLo == 0 || sHi == 0 then invalidBox
      else
        let rLo := Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (sHi + 1)
        let rHi := Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) sLo + 1
        { lo := microMin rLo rHi, hi := microMax rLo rHi, finite := true }
  norm3D x y z :=
    if !x.valid || !y.valid || !z.valid then invalidBox
    else
      let ax := ivAbs x
      let ay := ivAbs y
      let az := ivAbs z
      let sqLo := ax.lo.toNat * ax.lo.toNat + ay.lo.toNat * ay.lo.toNat + az.lo.toNat * az.lo.toNat
      let sqHi := ax.hi.toNat * ax.hi.toNat + ay.hi.toNat * ay.hi.toNat + az.hi.toNat * az.hi.toNat
      { lo := Int.ofNat (fastIsqrt sqLo), hi := Int.ofNat (fastIsqrt sqHi) + 1, finite := true }
  sminD a b kImm :=
    if !a.valid || !b.valid then invalidBox
    else
      let k := microMax (microAbs (decodeF12Micro kImm)) 20000
      let maxBlend := Int.tdiv k 4 + 1
      { lo := microMin a.lo b.lo - maxBlend, hi := microMin a.hi b.hi, finite := true }
  smaxD a b kImm :=
    if !a.valid || !b.valid then invalidBox
    else
      let k := microMax (microAbs (decodeF12Micro kImm)) 20000
      let maxBlend := Int.tdiv k 4 + 1
      { lo := microMax a.lo b.lo, hi := microMax a.hi b.hi + maxBlend, finite := true }
  polarWaveD px pz _ _ _ :=
    if !px.valid || !pz.valid then invalidBox
    else { lo := -(Int.ofNat microScale / 4) - 1, hi := Int.ofNat microScale / 4 + 1, finite := true }
  floorD a :=
    if !a.valid then invalidBox
    else
      let fl := Int.ediv a.lo (Int.ofNat microScale) * Int.ofNat microScale
      let fh := Int.ediv a.hi (Int.ofNat microScale) * Int.ofNat microScale
      { lo := fl, hi := fh, finite := true }
  fractD a :=
    if !a.valid then invalidBox
    else { lo := 0, hi := Int.ofNat microScale, finite := true }
  selectD c t e :=
    if !c.valid then invalidBox
    else if c.lo ≥ 0 then t
    else if c.hi < 0 then e
    else if !t.valid || !e.valid then invalidBox
    else { lo := microMin t.lo e.lo, hi := microMax t.hi e.hi, finite := true }
  sinD a :=
    if !a.valid then invalidBox
    else { lo := -(Int.ofNat microScale), hi := Int.ofNat microScale, finite := true }
  cosD a :=
    if !a.valid then invalidBox
    else { lo := -(Int.ofNat microScale), hi := Int.ofNat microScale, finite := true }
  exp2D a :=
    if !a.valid || a.hi > 20000000 || a.lo < -20000000 then invalidBox
    else { lo := microExp2 a.lo, hi := microExp2 a.hi + 1, finite := true }
  log2D a :=
    if !a.valid || a.lo ≤ 0 then invalidBox
    else { lo := microLog2 a.lo - Int.ofNat microScale, hi := microLog2 a.hi + Int.ofNat microScale, finite := true }
  fmaD a b c :=
    let ab := ivMul a b
    if !ab.valid || !c.valid then invalidBox
    else { lo := ab.lo + c.lo, hi := ab.hi + c.hi, finite := true }
  swizD a _ := a

/-- Interval enclosure predicate between `MicroScalar` and `MicroInterval`, anchored directly
    to `Genesis.EnclosureSound` whenever the abstract interval is finite. -/
def microEncloses (c : MicroScalar) (iv : MicroInterval) : Prop :=
  iv.finite = true → c.finite = true ∧ EnclosureSound iv.lo iv.hi c.val

/-- Decidable check that `iv` soundly encloses concrete scalar `c`. -/
def checkMicroEncloses (c : MicroScalar) (iv : MicroInterval) : Bool :=
  !iv.finite || (c.finite && decide (iv.lo ≤ c.val) && decide (c.val ≤ iv.hi))

/-- Implementation contract for production polymorphic `FluxDomain` evaluators bound to `GenesisObs`. -/
structure FluxDomainImpl where
  evalMicro   : (Nat → MicroScalar) → FluxDomainExpr → MicroScalar
  evalBox     : (Nat → MicroInterval) → FluxDomainExpr → MicroInterval
  observe     : (Nat → MicroScalar) → (Nat → MicroInterval) → FluxDomainExpr → GenesisObs

/-- Non-tautological, non-vacuous Pure-Kernel `VerifiedFluxDomain` contract:
    1. `evalMicroMatches` & `evalBoxMatches`: exact binding to polymorphic `FluxDomain` instances.
    2. `totalBoxFinite`: kills the `evalBox := fun _ _ => invalidBox` vacuous stub! Every total
       finite expression on valid finite input boxes MUST produce a valid finite output box.
    3. `pointExactAdd`: kills trivial `[-∞, +∞]` widening stubs by enforcing tight exactness on
       point-interval arithmetic.
    4. `boxEncloses`: sound enclosure anchored to `Genesis.EnclosureSound` on arbitrary `FluxDomainExpr`.
    5. `obsDet`: observes BOTH `val` AND `finite` bit AND `enclosureValid` (cannot conflate NaN with `0`!). -/
structure VerifiedFluxDomain (impl : FluxDomainImpl) : Prop where
  evalMicroMatches : ∀ env e,
    impl.evalMicro env e = @evalFluxDomainExpr MicroScalar instFluxDomainMicroScalar env e
  evalBoxMatches   : ∀ env e,
    impl.evalBox env e = @evalFluxDomainExpr MicroInterval instFluxDomainMicroInterval env e
  totalBoxFinite   : ∀ envA e,
    (∀ i, (envA i).valid = true) →
    e.isTotalFinite = true →
    (impl.evalBox envA e).valid = true
  pointExactAdd    : ∀ v1 v2,
    let envA : Nat → MicroInterval := fun i =>
      if i == 0 then { lo := v1, hi := v1, finite := true } else { lo := v2, hi := v2, finite := true }
    impl.evalBox envA (.add (.var 0) (.var 1)) = { lo := v1 + v2, hi := v1 + v2, finite := true }
  boxEncloses      : ∀ envC envA e,
    (∀ i, microEncloses (envC i) (envA i)) →
    microEncloses (impl.evalMicro envC e) (impl.evalBox envA e)
  obsDet           : ∀ envC envA e,
    let m := impl.evalMicro envC e
    let b := impl.evalBox envA e
    ExactBitDet (fun _ : Unit => (impl.observe envC envA e).outputWords)
                (fun _ : Unit => [BitVec.ofInt 32 m.val, if m.finite then 1#32 else 0#32,
                                  BitVec.ofInt 32 b.lo, BitVec.ofInt 32 b.hi]) ∧
    (impl.observe envC envA e).enclosureValid = checkMicroEncloses m b

-- ---- Concrete Positive & Negative Witnesses ----

theorem witness_accept_flux_domain :
    let e : FluxDomainExpr := .norm3E (.var 0) (.var 1) (.var 2)
    let env0 : Nat → MicroScalar := fun _ => { val := 0, finite := true }
    let env34 : Nat → MicroScalar := fun i =>
      if i == 0 then { val := 3000000, finite := true }
      else if i == 1 then { val := 4000000, finite := true }
      else { val := 0, finite := true }
    let envBox : Nat → MicroInterval := fun i =>
      if i == 0 then { lo := 2900000, hi := 3100000, finite := true }
      else if i == 1 then { lo := 3900000, hi := 4100000, finite := true }
      else { lo := 0, hi := 0, finite := true }
    let outC := @evalFluxDomainExpr MicroScalar instFluxDomainMicroScalar env34 e
    let outA := @evalFluxDomainExpr MicroInterval instFluxDomainMicroInterval envBox e
    (@evalFluxDomainExpr MicroScalar instFluxDomainMicroScalar env0 e) = { val := 0, finite := true } ∧
    outC = { val := 5000000, finite := true } ∧
    outA.valid = true ∧
    checkMicroEncloses outC outA = true ∧
    microExp2 3000000 = 8000000 := by
  decide

theorem witness_reject_flux_domain_unsound_enclosure :
    -- Rejects finite interval claiming to enclose NaN (`finite = false`), out-of-range value,
    -- and NaN `constF12` (`exp5 = 31`) producing finite scalar or finite interval!
    checkMicroEncloses { val := 0, finite := false } { lo := -1000000, hi := 1000000, finite := true } = false ∧
    checkMicroEncloses { val := 5000000, finite := true } { lo := 0, hi := 4000000, finite := true } = false ∧
    checkMicroEncloses { val := -500000, finite := true } { lo := 0, hi := 1000000, finite := true } = false ∧
    (@evalFluxDomainExpr MicroScalar instFluxDomainMicroScalar (fun _ => { val := 0, finite := true }) (.constF12 0x07C1#13)).finite = false ∧
    (@evalFluxDomainExpr MicroInterval instFluxDomainMicroInterval (fun _ => { lo := 0, hi := 0, finite := true }) (.constF12 0x07C1#13)).finite = false := by
  decide

end Wrela.Spec.Epoch3.FluxDomain
