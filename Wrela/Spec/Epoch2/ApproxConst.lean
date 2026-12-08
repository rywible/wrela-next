/-
Epoch 2 Zero-Mathlib Numerical & Approximation Bounds Specification
(`Wrela.Spec.Epoch2.ApproxConst`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only; zero Mathlib, zero `Wrela.Impl.*`).
Exports concrete integer/rational/fixed-point predicates anchored to `proofs/Theory/Approx/`:
1. Proof-Erased `Raw` finite closure + domain validity + finite output closure + nonzero divisor
   + exit `-0.0 -> +0.0` canonicalization.
2. Per-brick outward-rounded affine-interval pruning exactness (`min`/`max`/`GAMMA`, `‖f_pruned - f‖_∞ = 0`).
3. 4D conservative cone-step (`CONE_STEP_4D`) with coupled Pythagorean `sin`/`cos` bracket,
   Lipschitz `L`, `CCD4` shutter margin, WGSL rounding margin, `1/(1 + sin θ_diag)` divisor,
   and `cos θ_diag` fine-ray back-off.
4. Tier A `Q3.12` (`i16`) symplectic shallow-water strict CFL bound (`c2Q12 ≤ 2047` ⇔ `μ < 1/√2`,
   eliminating checkerboard resonance), 1-cell halo synchronization, symmetric zero-truncation
   step, and bounded signed `i16` saturation safety.
5. Tropical `smin` outward-rounded cutoff, Diophantine Kronecker 2D Weyl QMC constants,
   and Tier B Dekker EFT CPU-only gate.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.Epoch2.ApproxConst

open Wrela.Spec.Genesis

/-- Fixed-point micro-unit scale (`1_000_000 = 1.0`). -/
def microScale : Nat := 1000000

/-- Fixed-point `Q3.12` scale (`4096 = 1.0`), strict CFL ceiling (`2047 < 2048 = (1/√2)²`),
    and signed `i16` saturation limit (`32767`). -/
def q312Scale : Nat := 4096
def q312MaxCflSq : Nat := 2047
def q312MaxHeightAbs : Nat := 4095
def i16MaxAbs : Nat := 32767

/-- Outward-rounded closed micro-interval `[lo, hi]` with explicit finiteness flag. -/
structure MicroInterval where
  lo     : Int
  hi     : Int
  finite : Bool
  deriving DecidableEq, BEq

def MicroInterval.valid (iv : MicroInterval) : Bool :=
  iv.finite && decide (iv.lo ≤ iv.hi)

/-- Strict nonzero-divisor check: `minAbsMicro > 0` AND `0 ∉ [lo, hi]` with margin `minAbsMicro`. -/
def MicroInterval.nonzeroDivisor (iv : MicroInterval) (minAbsMicro : Nat := 1) : Bool :=
  decide (0 < minAbsMicro) &&
  iv.valid &&
  (decide (Int.ofNat minAbsMicro ≤ iv.lo) || decide (iv.hi ≤ -(Int.ofNat minAbsMicro)))

/-- Proof-erased `Raw` subgraph certificate (`raw_bit = 1` legality):
    requires finite input closure, valid partial-op domains (`sqrt4`/`rsqrt4`/`log24`/`exp24`),
    finite output/overflow closure, nonzero divisor interval on any `DIV4`, and mandatory
    `-0.0 -> +0.0` exit canonicalization on `@exact` `STORE_OUT`. -/
structure RawCert where
  inputsFinite      : Bool
  domainsValid      : Bool
  outputsFinite     : Bool
  hasDivOp          : Bool
  divisorInterval   : MicroInterval
  hasExitNegZeroCan : Bool
  deriving DecidableEq, BEq

def RawCert.sound (c : RawCert) : Bool :=
  c.inputsFinite &&
  c.domainsValid &&
  c.outputsFinite &&
  (!c.hasDivOp || c.divisorInterval.nonzeroDivisor 1) &&
  c.hasExitNegZeroCan

/-- Per-brick affine-interval pruning decision (`min`): dropping branch `b` in favor of `a`
    is sound strictly when `wgslErrMicro > 0` and `a.hi + wgslErrMicro ≤ b.lo - wgslErrMicro`. -/
def brickPruneMinSound (ia ib : MicroInterval) (wgslErrMicro : Nat) : Bool :=
  decide (0 < wgslErrMicro) &&
  ia.valid && ib.valid &&
  decide (ia.hi + Int.ofNat wgslErrMicro ≤ ib.lo - Int.ofNat wgslErrMicro)

/-- Per-brick affine-interval pruning decision (`max`): dropping branch `b` in favor of `a`
    is sound strictly when `wgslErrMicro > 0` and `b.hi + wgslErrMicro ≤ a.lo - wgslErrMicro`. -/
def brickPruneMaxSound (ia ib : MicroInterval) (wgslErrMicro : Nat) : Bool :=
  decide (0 < wgslErrMicro) &&
  ia.valid && ib.valid &&
  decide (ib.hi + Int.ofNat wgslErrMicro ≤ ia.lo - Int.ofNat wgslErrMicro)

/-- Per-brick `GAMMA` condition interval pruning (`cond > 0` -> take then; `cond < 0` -> take else). -/
def brickPruneGammaTrueSound (ic : MicroInterval) (wgslErrMicro : Nat) : Bool :=
  decide (0 < wgslErrMicro) && ic.valid && decide (Int.ofNat wgslErrMicro ≤ ic.lo)

def brickPruneGammaFalseSound (ic : MicroInterval) (wgslErrMicro : Nat) : Bool :=
  decide (0 < wgslErrMicro) && ic.valid && decide (ic.hi ≤ -(Int.ofNat wgslErrMicro))

/-- Coupled Pythagorean bracket for `(sinThetaMicro, cosThetaMicro)`:
    - `sin² + cos² ≤ 1e12` caps `cos_lo ≤ √(1 - sin_hi²)` (prevents bypassing `cos θ` back-off!)
    - `(sin + 1)² + (cos + 1)² ≥ 1e12` prevents under-reporting `sin θ` (prevents bypassing `1 + sin θ`!). -/
def coneTrigConsistent (sinThetaMicro cosThetaMicro : Nat) : Bool :=
  decide (sinThetaMicro ≤ microScale) &&
  decide (cosThetaMicro ≤ microScale) &&
  decide (sinThetaMicro * sinThetaMicro + cosThetaMicro * cosThetaMicro ≤ microScale * microScale) &&
  decide ((sinThetaMicro + 1) * (sinThetaMicro + 1) + (cosThetaMicro + 1) * (cosThetaMicro + 1) ≥
    microScale * microScale)

/-- 4D conservative cone-step query in micro-units (`lipMilli > 0`, coupled `sin`/`cos`). -/
structure ConeStep4DQuery where
  distMicro     : Int
  ccd4Margin    : Nat
  wgslMargin    : Nat
  lipMilli      : Nat
  tMicro        : Nat
  sinThetaMicro : Nat
  cosThetaMicro : Nat
  deriving DecidableEq, BEq

/-- Conservative integer lower bound for `CONE_STEP_4D`:
    `Δt_safe = max(0, (⌊(d - M_ccd4 - ε_wgsl) * 1000 / L_milli⌋ - ⌈t * sinθ / 1e6⌉) * 1e6 / (1e6 + sinθ))`.
    Requires `coneTrigConsistent q.sinThetaMicro q.cosThetaMicro`. -/
def safeConeStep4DMicro (q : ConeStep4DQuery) : Nat :=
  if q.lipMilli == 0 || q.wgslMargin == 0 || !coneTrigConsistent q.sinThetaMicro q.cosThetaMicro then 0
  else
    let effD : Int := q.distMicro - Int.ofNat q.ccd4Margin - Int.ofNat q.wgslMargin
    if effD ≤ 0 then 0
    else
      let dOverL : Int := (effD * 1000) / Int.ofNat q.lipMilli
      let coneRadCeil : Int :=
        Int.ofNat ((q.tMicro * q.sinThetaMicro + microScale - 1) / microScale)
      let num : Int := dOverL - coneRadCeil
      if num ≤ 0 then 0
      else ((num.toNat * microScale) / (microScale + q.sinThetaMicro))

/-- Exact fine-ray cosine back-off `t_start = ⌊t_stop * cos θ_diag / 1e6⌋`. -/
def safeConeBackoffMicro (tStopMicro cosThetaMicro : Nat) : Nat :=
  if cosThetaMicro > microScale then 0
  else (tStopMicro * cosThetaMicro) / microScale

/-- Verifies a proposed `(stepMicro, fineStartMicro)` respects positive `wgslMargin`,
    coupled `coneTrigConsistent`, `safeConeStep4DMicro`, AND `safeConeBackoffMicro`. -/
def coneStepProposalSound (q : ConeStep4DQuery) (proposedStepMicro proposedFineStartMicro : Nat) : Bool :=
  q.lipMilli > 0 &&
  q.wgslMargin > 0 &&
  coneTrigConsistent q.sinThetaMicro q.cosThetaMicro &&
  decide (proposedStepMicro ≤ safeConeStep4DMicro q) &&
  decide (proposedFineStartMicro ≤ safeConeBackoffMicro (q.tMicro + proposedStepMicro) q.cosThetaMicro)

/-- Tier A `Q3.12` (`i16`) symplectic shallow-water wave step descriptor.
    Strict stability `c2Q12 ≤ 2047` (`μ < 1/√2`) eliminates 2D checkerboard secular blowup. -/
structure SwarWaveConfig where
  c2Q12       : Nat   -- `⌊μ² * 4096⌋ ≤ 2047` (strict `< 2048`)
  maxAbsH     : Nat   -- max `|h|` in `Q3.12` units (`≤ 4095`)
  hasHaloSync : Bool  -- 1-cell `18×18` workgroup halo barrier present
  deriving DecidableEq, BEq

def SwarWaveConfig.sound (cfg : SwarWaveConfig) : Bool :=
  cfg.hasHaloSync &&
  decide (cfg.c2Q12 ≤ q312MaxCflSq) &&
  decide (cfg.maxAbsH ≤ q312MaxHeightAbs)

/-- Signed `i16` saturation clamp `[-32767, +32767]`. -/
def clampI16 (x : Int) : Int :=
  if x > Int.ofNat i16MaxAbs then Int.ofNat i16MaxAbs
  else if x < -(Int.ofNat i16MaxAbs) then -(Int.ofNat i16MaxAbs)
  else x

/-- Concrete `Q3.12` symplectic leapfrog kernel (bit-exact across CPU `i16x8` & GPU `u32` SWAR):
    uses non-negative `c2Q12 : Nat`, sign-symmetric truncation toward zero (`Int.tdiv`, never
    injecting energy on negative Laplacians), and signed `i16` saturation `clampI16`. -/
def evalSwarWaveStepQ312 (c2Q12 : Nat) (hPrev hCur hL hR hD hU : Int) : Int :=
  let lap := hL + hR + hD + hU - 4 * hCur
  let scaled := Int.tdiv (Int.ofNat c2Q12 * lap) (Int.ofNat q312Scale)
  clampI16 (2 * hCur - hPrev + scaled)

/-- Tropical `smin` exact cutoff check with outward WGSL §14.6 rounding margin `wgslErrMicro`:
    requires `kMicro > 0`, `wgslErrMicro > 0`, and `|a - b| ≥ kMicro + 2 * wgslErrMicro`. -/
def tropicalSminCutoffSound (aMicro bMicro kMicro : Int) (wgslErrMicro : Nat) : Bool :=
  decide (0 < kMicro) &&
  decide (0 < wgslErrMicro) &&
  decide (kMicro + 2 * Int.ofNat wgslErrMicro ≤ Int.ofNat (aMicro - bMicro).natAbs)

/-- Diophantine Kronecker 2D Weyl sequence constants (`frac(φ⁻¹)` and `frac(√3)` in `u32`). -/
def qmcWeylAlpha1 : BitVec 32 := 0x9E3779B9#32
def qmcWeylAlpha2 : BitVec 32 := 0xBB67AE85#32

def evalQmcSampleU32 (seed1 seed2 step : BitVec 32) : BitVec 32 × BitVec 32 :=
  (seed1 + step * qmcWeylAlpha1, seed2 + step * qmcWeylAlpha2)

/-- Tier B strict IEEE-754 RNE Dekker EFT gate (CPU Core WASM 2.0 ONLY; banned on GPU WGSL!). -/
def tierBDekkerEftAllowed (isGpuTarget isStrictRne : Bool) : Bool :=
  !isGpuTarget && isStrictRne

/-- Executable Epoch 2 approximation-bounds implementation interface anchored to `GenesisObs`. -/
structure ApproxConstImpl where
  checkRaw         : RawCert → Bool
  checkBrickPrune  : MicroInterval → MicroInterval → Nat → Bool
  checkBrickMax    : MicroInterval → MicroInterval → Nat → Bool
  checkConeStep    : ConeStep4DQuery → Nat → Nat → Bool
  checkSwarWave    : SwarWaveConfig → Bool
  evalSwarWave     : Nat → Int → Int → Int → Int → Int → Int → Int
  checkTropicalCut : Int → Int → Int → Nat → Bool
  evalQmc          : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 × BitVec 32
  checkTierBEft    : Bool → Bool → Bool
  canonicalizeZ    : BitVec 32 → BitVec 32
  observe          : RawCert → GenesisObs

/-- Non-tautological Pure-Kernel contract binding `ApproxConstImpl` to `Genesis.ExactBitDet`
    and `Genesis.EnclosureSound`, plus signed `i16` range safety for `evalSwarWave`. -/
structure VerifiedApproxConst (impl : ApproxConstImpl) : Prop where
  rawMatches        : ∀ c, impl.checkRaw c = c.sound
  brickPruneMatches : ∀ a b e, impl.checkBrickPrune a b e = brickPruneMinSound a b e
  brickMaxMatches   : ∀ a b e, impl.checkBrickMax a b e = brickPruneMaxSound a b e
  pruneEncloses     : ∀ ia ib e va vb,
    impl.checkBrickPrune ia ib e = true →
    EnclosureSound ia.lo ia.hi va →
    EnclosureSound ib.lo ib.hi vb →
    va + Int.ofNat e ≤ vb - Int.ofNat e
  coneStepMatches   : ∀ q s f, impl.checkConeStep q s f = coneStepProposalSound q s f
  swarMatches       : ∀ cfg, impl.checkSwarWave cfg = cfg.sound
  swarEvalMatches   : ∀ c hp hc hl hr hd hu,
    impl.evalSwarWave c hp hc hl hr hd hu = evalSwarWaveStepQ312 c hp hc hl hr hd hu
  swarBoundedI16    : ∀ c hp hc hl hr hd hu,
    (impl.evalSwarWave c hp hc hl hr hd hu).natAbs ≤ i16MaxAbs
  tropicalMatches   : ∀ a b k e, impl.checkTropicalCut a b k e = tropicalSminCutoffSound a b k e
  qmcMatches        : ∀ s1 s2 n, impl.evalQmc s1 s2 n = evalQmcSampleU32 s1 s2 n
  tierBEftMatches   : ∀ isGpu isRne, impl.checkTierBEft isGpu isRne = tierBDekkerEftAllowed isGpu isRne
  exitCanonExactDet : ExactBitDet (fun x => [impl.canonicalizeZ x]) (fun x => [canonicalizeZero32 x])
  obsMatches        : ∀ c, (impl.observe c).enclosureValid = c.sound

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

theorem witness_accept_approx_const :
    let q : ConeStep4DQuery := {
      distMicro := 1000000, ccd4Margin := 200000, wgslMargin := 10000,
      lipMilli := 2000, tMicro := 1000000, sinThetaMicro := 100000, cosThetaMicro := 994987
    }
    let step := safeConeStep4DMicro q
    let fineStart := safeConeBackoffMicro (q.tMicro + step) q.cosThetaMicro
    ({ inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := true,
       divisorInterval := { lo := 500000, hi := 2000000, finite := true },
       hasExitNegZeroCan := true } : RawCert).sound = true ∧
    brickPruneMinSound { lo := 0, hi := 100000, finite := true }
                       { lo := 200000, hi := 500000, finite := true } 1000 = true ∧
    brickPruneMaxSound { lo := 200000, hi := 500000, finite := true }
                       { lo := 0, hi := 100000, finite := true } 1000 = true ∧
    brickPruneGammaTrueSound { lo := 5000, hi := 10000, finite := true } 1000 = true ∧
    coneStepProposalSound q step fineStart = true ∧
    ({ c2Q12 := 2047, maxAbsH := 4095, hasHaloSync := true } : SwarWaveConfig).sound = true ∧
    evalSwarWaveStepQ312 2047 0 0 0 0 0 0 = 0 ∧
    evalSwarWaveStepQ312 1 0 0 (-1) 0 0 0 = 0 ∧
    tropicalSminCutoffSound 500000 100000 200000 1000 = true ∧
    tierBDekkerEftAllowed false true = true ∧
    tierBDekkerEftAllowed true true = false := by
  decide

/-- Section 7.2 Mutant #1: emitting `raw_bit = 1` on `DIV4` when divisor interval contains `0`
    (or `minAbsMicro = 0`) MUST fail. -/
theorem witness_reject_raw_div_zero :
    ({ inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := true,
       divisorInterval := { lo := -100, hi := 100, finite := true },
       hasExitNegZeroCan := true } : RawCert).sound = false ∧
    ({ lo := 0, hi := 100, finite := true } : MicroInterval).nonzeroDivisor 0 = false := by
  decide

/-- Section 7.2 Mutant #2: emitting `raw_bit = 1` without finite input closure, domain validity,
    or finite output/overflow closure MUST fail. -/
theorem witness_reject_raw_nan_input :
    ({ inputsFinite := false, domainsValid := true, outputsFinite := true, hasDivOp := false,
       divisorInterval := { lo := 1000, hi := 2000, finite := true },
       hasExitNegZeroCan := true } : RawCert).sound = false ∧
    ({ inputsFinite := true, domainsValid := false, outputsFinite := true, hasDivOp := false,
       divisorInterval := { lo := 1000, hi := 2000, finite := true },
       hasExitNegZeroCan := true } : RawCert).sound = false ∧
    ({ inputsFinite := true, domainsValid := true, outputsFinite := false, hasDivOp := true,
       divisorInterval := { lo := 1, hi := 1, finite := true },
       hasExitNegZeroCan := true } : RawCert).sound = false := by
  decide

/-- Section 7.2 Mutant #3: omitting `STORE_OUT` `-0.0 -> +0.0` canonicalizer on a `Raw` output MUST fail. -/
theorem witness_reject_raw_neg_zero_escape :
    ({ inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := false,
       divisorInterval := { lo := 1000, hi := 2000, finite := true },
       hasExitNegZeroCan := false } : RawCert).sound = false := by
  decide

/-- Section 7.2 Mutant #4: dropping a `min`/`max` branch whose interval overlaps sibling on brick `Ω_b`
    (or using `wgslErrMicro = 0`) MUST fail. -/
theorem witness_reject_unsound_brick_prune :
    brickPruneMinSound { lo := 0, hi := 250000, finite := true }
                       { lo := 200000, hi := 500000, finite := true } 1000 = false ∧
    brickPruneMaxSound { lo := 200000, hi := 500000, finite := true }
                       { lo := 0, hi := 250000, finite := true } 1000 = false ∧
    brickPruneMinSound { lo := 0, hi := 100000, finite := true }
                       { lo := 100000, hi := 200000, finite := true } 0 = false := by
  decide

/-- Section 7.2 Mutant #5: advancing `CONE_STEP_4D` without dividing by `L * (1 + sin θ)`,
    without `CCD4` shutter margin, without `cos θ` fine-ray back-off, or with inconsistent
    `(sin, cos)` trig claims MUST fail. -/
theorem witness_reject_cone_step_overstep :
    let q : ConeStep4DQuery := {
      distMicro := 1000000, ccd4Margin := 200000, wgslMargin := 10000,
      lipMilli := 2000, tMicro := 1000000, sinThetaMicro := 100000, cosThetaMicro := 994987
    }
    -- (a) Unscaled raw step (forgets L*(1+sinθ)), (b) un-backed-off fine start,
    -- (c) forgetting ONLY (1 + sinθ) divisor (`d/L - t*sinθ = 295000` vs safe `268181`),
    -- (d) inconsistent fake `cos = 1.0` with `sin = 0.5`, (e) inconsistent fake `sin = 0` with `cos = 0.866`,
    -- (f) omitting WGSL rounding margin (`wgslMargin = 0`)
    coneStepProposalSound q 1000000 1000000 = false ∧
    coneStepProposalSound q (safeConeStep4DMicro q) (q.tMicro + safeConeStep4DMicro q) = false ∧
    coneStepProposalSound q 295000 0 = false ∧
    coneStepProposalSound { q with sinThetaMicro := 500000, cosThetaMicro := 1000000 } 0 0 = false ∧
    coneStepProposalSound { q with sinThetaMicro := 0, cosThetaMicro := 866025 } 0 0 = false ∧
    coneStepProposalSound { q with wgslMargin := 0 } 0 0 = false := by
  decide

/-- Section 7.2 Mutant #7: running `SWAR_WAVE_Q312` at/above checkerboard resonance (`c2Q12 ≥ 2048`),
    without 1-cell halo sync, or with `maxAbsH > 4095` MUST fail. -/
theorem witness_reject_swar_wave_cfl_overflow :
    ({ c2Q12 := 2048, maxAbsH := 4095, hasHaloSync := true } : SwarWaveConfig).sound = false ∧
    ({ c2Q12 := 2049, maxAbsH := 4095, hasHaloSync := true } : SwarWaveConfig).sound = false ∧
    ({ c2Q12 := 2047, maxAbsH := 4095, hasHaloSync := false } : SwarWaveConfig).sound = false ∧
    ({ c2Q12 := 2047, maxAbsH := 4096, hasHaloSync := true } : SwarWaveConfig).sound = false := by
  decide

end Wrela.Spec.Epoch2.ApproxConst
