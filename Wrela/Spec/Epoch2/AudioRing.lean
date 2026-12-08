/-
Epoch 2 Lock-Free 32-Bit Wrapping SPSC Audio Ring & Normalized `[-1.0, 1.0]` `MODAL16`
Modal-Tuple Specification (`Wrela.Spec.Epoch2.AudioRing`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
- 32-bit wrapping SPSC audio ring (`sab64KiB` / `messagePortPcm`) with power-of-2 capacity
  `2 ≤ cap ≤ 16384` (`64 KiB` `f32` samples) and exact bitmask slot lookup.
- Finite `[-1.0, 1.0]` IEEE-754 `f32` sample clamping (`clampAudioSample`: NaN/Inf/`-0.0` -> `+0.0`,
  `|x| > 1.0` -> `±1.0`, identity on valid in-range non-`-0.0` samples).
- Normalized `[-1.0, 1.0]` `MODAL16` modal-synthesis voice tuples (`≤ 16` modes, `0 < freqHz ≤ 22050`,
  `0 < decayMilli ≤ 1000000`, `ampBits` & `phaseBits` strictly `isF32UnitClamped` and non-`-0.0`).
- Non-vacuous `VerifiedAudioRingV2` anchored to `Genesis.SandboxContained` and `Genesis.ExactBitDet`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.Epoch2.AudioRing

open Wrela.Spec.Genesis

def f32PosZero : BitVec 32 := 0x00000000#32
def f32NegZero : BitVec 32 := 0x80000000#32
def f32PosOne  : BitVec 32 := 0x3F800000#32
def f32NegOne  : BitVec 32 := 0xBF800000#32
def maxModal16Modes : Nat := 16
def maxModalFreqHz : Nat := 22050
def maxModalDecayMicro : Nat := 1000000

inductive AudioTransport where
  | sab64KiB
  | messagePortPcm
  deriving DecidableEq, BEq

def isF32NaNOrInf (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) == 0xFF#32

def isF32UnitClamped (bits : BitVec 32) : Bool :=
  let mag := bits &&& 0x7FFFFFFF#32
  !isF32NaNOrInf bits && (mag ≤ f32PosOne)

def clampAudioSample (bits : BitVec 32) : BitVec 32 :=
  if isF32NaNOrInf bits then f32PosZero
  else
    let sign := bits &&& 0x80000000#32
    let mag := bits &&& 0x7FFFFFFF#32
    if mag == 0#32 then f32PosZero
    else if mag > f32PosOne then sign ||| f32PosOne
    else bits

/-- Normalized `MODAL16` modal-resonator tuple (`ampBits` and `phaseBits` normalized in `[-1.0, 1.0]`,
    `-0.0`-free, Nyquist-bounded `freqHz ∈ [1, 22050]`, passive `decayMicro ∈ [1, 1_000_000]`). -/
structure Modal16Tuple where
  freqHz     : Nat
  decayMicro : Nat
  ampBits    : BitVec 32
  phaseBits  : BitVec 32
  deriving DecidableEq, BEq

def Modal16Tuple.valid (t : Modal16Tuple) : Bool :=
  decide (0 < t.freqHz && t.freqHz ≤ maxModalFreqHz) &&
  decide (0 < t.decayMicro && t.decayMicro ≤ maxModalDecayMicro) &&
  isF32UnitClamped t.ampBits && t.ampBits != f32NegZero &&
  isF32UnitClamped t.phaseBits && t.phaseBits != f32NegZero

def modal16FrameValid (modes : List Modal16Tuple) : Bool :=
  decide (modes.length ≤ maxModal16Modes) && modes.all Modal16Tuple.valid

def isValidAudioCap (cap : BitVec 32) : Bool :=
  (cap ≥ 2#32) && (cap ≤ 16384#32) && ((cap &&& (cap - 1#32)) == 0#32)

structure SpscRingState where
  transport : AudioTransport
  cap       : BitVec 32
  readIdx   : BitVec 32
  writeIdx  : BitVec 32
  buf       : Nat → BitVec 32

def SpscRingState.occupancy (r : SpscRingState) : BitVec 32 :=
  r.writeIdx - r.readIdx

def SpscRingState.slot (r : SpscRingState) (idx : BitVec 32) : Nat :=
  (idx &&& (r.cap - 1#32)).toNat

def SpscRingState.wf (r : SpscRingState) : Prop :=
  isValidAudioCap r.cap = true ∧ r.occupancy ≤ r.cap

def SpscRingState.pushSample (r : SpscRingState) (rawSample : BitVec 32) : Option SpscRingState :=
  if r.occupancy < r.cap then
    let clamped := clampAudioSample rawSample
    let s := r.slot r.writeIdx
    some { r with
      writeIdx := r.writeIdx + 1#32
      buf := fun i => if i == s then clamped else r.buf i }
  else none

def SpscRingState.popSample (r : SpscRingState) : Option (BitVec 32 × SpscRingState) :=
  if r.occupancy > 0#32 then
    let sample := r.buf (r.slot r.readIdx)
    some (sample, { r with readIdx := r.readIdx + 1#32 })
  else none

structure AudioRingV2Impl where
  clamp          : BitVec 32 → BitVec 32
  validateModal  : List Modal16Tuple → Bool
  push           : SpscRingState → BitVec 32 → Option SpscRingState
  pop            : SpscRingState → Option (BitVec 32 × SpscRingState)
  observe        : SpscRingState → GenesisObs

structure VerifiedAudioRingV2 (impl : AudioRingV2Impl) : Prop where
  clampMatches       : ∀ bits, impl.clamp bits = clampAudioSample bits
  clampExactDet      : ExactBitDet (fun bits => [impl.clamp bits]) (fun bits => [clampAudioSample bits])
  clampFinite        : ∀ bits, isF32UnitClamped (impl.clamp bits) = true ∧ impl.clamp bits ≠ f32NegZero
  modalMatches       : ∀ ms, impl.validateModal ms = modal16FrameValid ms
  pushMatches        : ∀ r raw, impl.push r raw = r.pushSample raw
  popMatches         : ∀ r, impl.pop r = r.popSample
  pushPreservesWf    : ∀ r raw r', r.wf → impl.push r raw = some r' →
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.writeIdx) 1
  popPreservesWf     : ∀ r sample r', r.wf → impl.pop r = some (sample, r') →
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.readIdx) 1
  pushLive           : ∀ r raw, r.wf → r.occupancy < r.cap → ∃ r', impl.push r raw = some r'
  popLive            : ∀ r, r.wf → r.occupancy > 0#32 → ∃ sample r', impl.pop r = some (sample, r')
  obsMatchesOccupancy : ∀ r, (impl.observe r).stepsUsed = r.occupancy.toNat

-- ---- Concrete Positive & Negative Witnesses ----

private def goodModalTuple : Modal16Tuple := {
  freqHz := 440, decayMicro := 995000, ampBits := 0x3F000000#32, phaseBits := f32PosZero
}

theorem witness_accept_audio_ring_v2 :
    let rWrap : SpscRingState := {
      transport := .sab64KiB, cap := 16384#32,
      readIdx := 0xFFFFFFFF#32, writeIdx := 0xFFFFFFFF#32, buf := fun _ => 0#32
    }
    let rMp : SpscRingState := {
      transport := .messagePortPcm, cap := 256#32,
      readIdx := 0#32, writeIdx := 0#32, buf := fun _ => 0#32
    }
    (match rWrap.pushSample 0x3F000000#32 with
     | some r1 =>
       r1.writeIdx == 0#32 &&
       match r1.popSample with
       | some (v, r2) => v == 0x3F000000#32 && r2.readIdx == 0#32
       | none => false
     | none => false) = true ∧
    (match rMp.pushSample 0x40400000#32 with
     | some r1 => match r1.popSample with | some (v, _) => v == f32PosOne | none => false
     | none => false) = true ∧
    clampAudioSample 0xC0400000#32 = f32NegOne ∧
    clampAudioSample 0x7FC00000#32 = f32PosZero ∧
    clampAudioSample f32NegZero = f32PosZero ∧
    modal16FrameValid [goodModalTuple] = true := by
  decide

theorem witness_reject_audio_v2_wrap_or_empty :
    let rFull : SpscRingState := {
      transport := .sab64KiB, cap := 4#32,
      readIdx := 0xFFFFFFFE#32, writeIdx := 0x00000002#32, buf := fun _ => 0#32
    }
    let rEmpty : SpscRingState := {
      transport := .sab64KiB, cap := 4#32,
      readIdx := 7#32, writeIdx := 7#32, buf := fun _ => 0#32
    }
    (rFull.pushSample 0x3F000000#32).isNone = true ∧
    rEmpty.popSample.isNone = true ∧
    isValidAudioCap 12#32 = false ∧ isValidAudioCap 0#32 = false ∧ isValidAudioCap 32768#32 = false := by
  decide

theorem witness_reject_audio_v2_unnormalized_sample_or_modal :
    isF32UnitClamped 0x7FC00000#32 = false ∧
    isF32UnitClamped 0x7F800000#32 = false ∧
    isF32UnitClamped 0x3F800001#32 = false ∧
    isF32UnitClamped 0xBF800001#32 = false ∧
    modal16FrameValid [{ goodModalTuple with ampBits := 0x3F800001#32 }] = false ∧
    modal16FrameValid [{ goodModalTuple with ampBits := f32NegZero }] = false ∧
    modal16FrameValid [{ goodModalTuple with phaseBits := 0x7FC00000#32 }] = false ∧
    modal16FrameValid [{ goodModalTuple with freqHz := 0 }] = false ∧
    modal16FrameValid [{ goodModalTuple with freqHz := 22051 }] = false ∧
    modal16FrameValid [{ goodModalTuple with decayMicro := 0 }] = false ∧
    modal16FrameValid (List.replicate 17 goodModalTuple) = false := by
  decide

end Wrela.Spec.Epoch2.AudioRing
