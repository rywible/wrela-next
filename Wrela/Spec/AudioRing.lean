/-
Lock-Free SPSC Audio Ring & Finite Sample Clamping Specification (`Wrela.Spec.AudioRing`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Specifies both `64 KiB` SAB and non-COI `MessagePort` PCM ring index wrap safety
and finite `[-1.0, 1.0]` sample clamping (`0` NaN/Inf spikes).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.AudioRing

open Wrela.Spec.Genesis

/-- IEEE-754 `f32` bit pattern constants for `±1.0` and `+0.0`. -/
def f32PosZero : BitVec 32 := 0x00000000#32
def f32PosOne  : BitVec 32 := 0x3F800000#32
def f32NegOne  : BitVec 32 := 0xBF800000#32

/-- Returns true iff IEEE-754 `f32` bits represent a NaN or Inf (`exp == 0xFF`). -/
def isF32NaNOrInf (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) == 0xFF#32

/-- Returns true iff `f32` bits are finite AND satisfy `|x| ≤ 1.0` (magnitude bits `≤ 0x3F80_0000`). -/
def isF32UnitClamped (bits : BitVec 32) : Bool :=
  let mag := bits &&& 0x7FFFFFFF#32
  !isF32NaNOrInf bits && (mag ≤ f32PosOne)

/-- Sanitizes any raw `f32` audio sample into finite `[-1.0, 1.0]`:
    NaN/Inf -> `+0.0`; `|x| > 1.0` -> `±1.0` preserving sign; `-0.0` -> `+0.0`. -/
def clampAudioSample (bits : BitVec 32) : BitVec 32 :=
  if isF32NaNOrInf bits then f32PosZero
  else
    let sign := bits &&& 0x80000000#32
    let mag := bits &&& 0x7FFFFFFF#32
    if mag == 0#32 then f32PosZero
    else if mag > f32PosOne then sign ||| f32PosOne
    else bits

/-- Lock-free SPSC ring buffer indices over power-of-2 capacity `cap`.
    Uses monotonically advancing `writeIdx` / `readIdx` masked by `cap - 1` on slot lookup. -/
structure SpscRingState where
  cap : Nat
  readIdx : Nat
  writeIdx : Nat
  deriving DecidableEq, BEq

def SpscRingState.wf (r : SpscRingState) : Prop :=
  0 < r.cap ∧ r.readIdx ≤ r.writeIdx ∧ r.writeIdx - r.readIdx ≤ r.cap

def SpscRingState.occupancy (r : SpscRingState) : Nat :=
  r.writeIdx - r.readIdx

def SpscRingState.slot (r : SpscRingState) (idx : Nat) : Nat :=
  idx % r.cap

def SpscRingState.push (r : SpscRingState) : Option SpscRingState :=
  if r.writeIdx - r.readIdx < r.cap then
    some { r with writeIdx := r.writeIdx + 1 }
  else none

def SpscRingState.pop (r : SpscRingState) : Option SpscRingState :=
  if r.readIdx < r.writeIdx then
    some { r with readIdx := r.readIdx + 1 }
  else none

/-- Pure-Kernel theorem: `push` preserves SPSC ring well-formedness (zero wrap overrun). -/
theorem spsc_push_wf (r r' : SpscRingState) (hwf : r.wf) (h : r.push = some r') :
    r'.wf ∧ r'.slot r.writeIdx < r.cap := by
  unfold SpscRingState.push at h
  split at h
  · injection h with heq
    subst heq
    rcases hwf with ⟨hcap, hle, hdiff⟩
    refine ⟨⟨hcap, by dsimp; omega, by dsimp; omega⟩, Nat.mod_lt r.writeIdx hcap⟩
  · cases h

/-- Pure-Kernel theorem: `pop` preserves SPSC ring well-formedness (zero underflow). -/
theorem spsc_pop_wf (r r' : SpscRingState) (hwf : r.wf) (h : r.pop = some r') :
    r'.wf ∧ r'.slot r.readIdx < r.cap := by
  unfold SpscRingState.pop at h
  split at h
  · injection h with heq
    subst heq
    rcases hwf with ⟨hcap, hle, hdiff⟩
    refine ⟨⟨hcap, by dsimp; omega, by dsimp; omega⟩, Nat.mod_lt r.readIdx hcap⟩
  · cases h

-- Concrete positive & negative witnesses (Pure-Kernel)

theorem witness_accept_audio_ring :
    let r0 : SpscRingState := { cap := 16384, readIdx := 0, writeIdx := 0 }
    r0.push.bind SpscRingState.pop = some { cap := 16384, readIdx := 1, writeIdx := 1 } ∧
    isF32UnitClamped (clampAudioSample 0x40400000#32) = true ∧ -- +3.0 -> +1.0
    isF32UnitClamped (clampAudioSample 0x7FC00000#32) = true   -- qNaN -> +0.0
    := by
  decide

theorem witness_reject_audio_wrap_race :
    -- Full ring refuses push (cannot overwrite unread sample)
    let rFull : SpscRingState := { cap := 4, readIdx := 10, writeIdx := 14 }
    rFull.push = none := by
  decide

theorem witness_reject_audio_nan_escape :
    -- Unclamped qNaN and +Inf are rejected by `isF32UnitClamped`
    isF32UnitClamped 0x7FC00000#32 = false ∧
    isF32UnitClamped 0x7F800000#32 = false := by
  decide

end Wrela.Spec.AudioRing
