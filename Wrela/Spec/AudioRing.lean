/-
Lock-Free 32-Bit Wrapping SPSC Audio Ring & Finite Sample Clamping Specification
(`Wrela.Spec.AudioRing`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Closes every Red-Team finding:
1. Models 32-bit wrapping `BitVec 32` atomic indices (`readIdx`, `writeIdx : BitVec 32`) over
   power-of-2 capacity `cap` (`cap ≤ 16384` for `64 KiB` SAB `f32` samples) using exact bitmask
   slot lookup `idx &&& (cap - 1)` AND sample payload buffer `buf : Nat → BitVec 32`.
2. Explicitly models both COI `sab64KiB` and non-COI `messagePortPcm` ring transports.
3. Non-vacuous `clampAudioSample` contract: finite `[-1.0, 1.0]` output, identity on valid
   in-range non-`-0.0` samples, exact saturation to `±1.0` for `|x| > 1.0`, and `+0.0` for NaN/Inf/`-0.0`.
4. Defines `VerifiedAudioRing` anchored to `Genesis.SandboxContained` and `GenesisObs`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.AudioRing

open Wrela.Spec.Genesis

def f32PosZero : BitVec 32 := 0x00000000#32
def f32NegZero : BitVec 32 := 0x80000000#32
def f32PosOne  : BitVec 32 := 0x3F800000#32
def f32NegOne  : BitVec 32 := 0xBF800000#32

/-- Audio transport mode: COI `64 KiB` SharedArrayBuffer or non-COI `MessagePort` PCM ring. -/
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

/-- Valid power-of-2 capacity for a `<= 64 KiB` `f32` audio ring (`2 ≤ cap ≤ 16384`). -/
def isValidAudioCap (cap : BitVec 32) : Bool :=
  (cap >= 2#32) && (cap <= 16384#32) && ((cap &&& (cap - 1#32)) == 0#32)

/-- Complete 32-bit wrapping SPSC audio ring with actual clamped `f32` sample storage. -/
structure SpscRingState where
  transport : AudioTransport
  cap : BitVec 32
  readIdx : BitVec 32
  writeIdx : BitVec 32
  buf : Nat → BitVec 32

/-- Modular 32-bit occupancy `(writeIdx - readIdx)` handles `0xFFFF_FFFF → 0` wrap seamlessly! -/
def SpscRingState.occupancy (r : SpscRingState) : BitVec 32 :=
  r.writeIdx - r.readIdx

def SpscRingState.slot (r : SpscRingState) (idx : BitVec 32) : Nat :=
  (idx &&& (r.cap - 1#32)).toNat

def SpscRingState.wf (r : SpscRingState) : Prop :=
  isValidAudioCap r.cap = true ∧ r.occupancy ≤ r.cap

/-- Producer push: clamps sample via `clampAudioSample`, rejects when full (`occupancy == cap`),
    writes at bitmask slot `writeIdx &&& (cap - 1)`, and increments `writeIdx` mod `2^32`. -/
def SpscRingState.pushSample (r : SpscRingState) (rawSample : BitVec 32) : Option SpscRingState :=
  if r.occupancy < r.cap then
    let clamped := clampAudioSample rawSample
    let s := r.slot r.writeIdx
    some { r with
      writeIdx := r.writeIdx + 1#32
      buf := fun i => if i == s then clamped else r.buf i }
  else none

/-- Consumer pop: rejects when empty (`occupancy == 0`), reads bitmask slot `readIdx &&& (cap - 1)`,
    and increments `readIdx` mod `2^32`. -/
def SpscRingState.popSample (r : SpscRingState) : Option (BitVec 32 × SpscRingState) :=
  if r.occupancy > 0#32 then
    let sample := r.buf (r.slot r.readIdx)
    some (sample, { r with readIdx := r.readIdx + 1#32 })
  else none

/-- Executable AudioRing implementation interface anchored to `GenesisObs`. -/
structure AudioRingImpl where
  clamp : BitVec 32 → BitVec 32
  push : SpscRingState → BitVec 32 → Option SpscRingState
  pop : SpscRingState → Option (BitVec 32 × SpscRingState)
  observe : SpscRingState → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedAudioRing` contract enforcing finite clamping,
    identity on valid in-range samples, exact saturation, and 32-bit wrap safety. -/
structure VerifiedAudioRing (impl : AudioRingImpl) : Prop where
  clampFinite : ∀ bits, isF32UnitClamped (impl.clamp bits) = true
  clampIdInRange : ∀ bits, isF32UnitClamped bits = true → bits ≠ f32NegZero → impl.clamp bits = bits
  clampPosSat : ∀ bits, isF32NaNOrInf bits = false → (bits &&& 0x80000000#32) = 0#32 →
    (bits &&& 0x7FFFFFFF#32) > f32PosOne → impl.clamp bits = f32PosOne
  clampNegSat : ∀ bits, isF32NaNOrInf bits = false → (bits &&& 0x80000000#32) = 0x80000000#32 →
    (bits &&& 0x7FFFFFFF#32) > f32PosOne → impl.clamp bits = f32NegOne
  pushPreservesWf : ∀ r raw r', r.wf → impl.push r raw = some r' →
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.writeIdx) 1
  popPreservesWf : ∀ r sample r', r.wf → impl.pop r = some (sample, r') →
    r'.wf ∧ SandboxContained r.cap.toNat (r.slot r.readIdx) 1
  pushLive : ∀ r raw, r.wf → r.occupancy < r.cap → ∃ r', impl.push r raw = some r'
  popLive : ∀ r, r.wf → r.occupancy > 0#32 → ∃ sample r', impl.pop r = some (sample, r')
  obsMatchesOccupancy : ∀ r, (impl.observe r).stepsUsed = r.occupancy.toNat

-- Concrete positive & negative witnesses (Pure-Kernel)

theorem witness_accept_audio_ring :
    -- Push & pop right across 32-bit wrap boundary `0xFFFF_FFFF#32 -> 0x0000_0000#32`!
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
    clampAudioSample 0x7FC00000#32 = f32PosZero := by
  decide

theorem witness_reject_audio_wrap_race :
    -- Full ring at 32-bit wrap boundary refuses push (cannot overwrite unread sample)
    let rFull : SpscRingState := {
      transport := .sab64KiB, cap := 4#32,
      readIdx := 0xFFFFFFFE#32, writeIdx := 0x00000002#32, buf := fun _ => 0#32
    }
    (rFull.pushSample 0x3F000000#32).isNone = true := by
  decide

theorem witness_reject_audio_empty_pop :
    let rEmpty : SpscRingState := {
      transport := .sab64KiB, cap := 4#32,
      readIdx := 7#32, writeIdx := 7#32, buf := fun _ => 0#32
    }
    rEmpty.popSample.isNone = true := by
  decide

theorem witness_reject_audio_non_pow2_cap :
    isValidAudioCap 12#32 = false ∧ isValidAudioCap 0#32 = false ∧ isValidAudioCap 32768#32 = false := by
  decide

theorem witness_reject_audio_nan_escape :
    isF32UnitClamped 0x7FC00000#32 = false ∧ -- qNaN
    isF32UnitClamped 0x7F800001#32 = false ∧ -- sNaN
    isF32UnitClamped 0x7F800000#32 = false ∧ -- +Inf
    isF32UnitClamped 0xFF800000#32 = false ∧ -- -Inf
    isF32UnitClamped 0x3F800001#32 = false ∧ -- > +1.0
    isF32UnitClamped 0xBF800001#32 = false   -- < -1.0
    := by
  decide

end Wrela.Spec.AudioRing
