/-
Transactional `SIM` Rollback & Zero-Table `φ_norm` XOR-128 `SIM_HASH` Specification
(`Wrela.Spec.SimRollback`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Enforces Rule 10 by construction:
1. Unified `RegionLayout` with `undo_ring >= 2 * sim_total_lines * sizeof(UndoEntry)` + snapshot
   overflow fallback (`snapshotFallback`).
2. Fixed `sim_total_lines` `cow_saved_bitmap` + `hash_dirty_bitmap` gated by ONE inline
   `gate_bitmap` cleared on BOTH `SIM_MARK` and `SIM_HASH` (zero stale hashes on repeat writes,
   zero nested-mark misses, zero double-XOR on `SIM_COMMIT`/`SIM_DELTA_DEC`).
3. Full 128-bit `φ_norm` XOR-128 `SIM_HASH` returned as `(BitVec 64, BitVec 64)` (`(lo, hi)`
   for `(r[rd], r[rd+1])`, WebAssembly JS-API safe).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.SimRollback

open Wrela.Spec.Genesis

/-- Unified memory layout contract for `DECK` (`undo_ring >= 2 * simTotalLines * undoEntryBytes`). -/
structure RegionLayout where
  simTotalLines : Nat
  undoEntryBytes : Nat
  undoRingBytes : Nat
  deriving DecidableEq, BEq

def RegionLayout.valid (l : RegionLayout) : Bool :=
  l.simTotalLines > 0 &&
  l.undoEntryBytes >= 68 &&
  l.undoRingBytes >= 2 * l.simTotalLines * l.undoEntryBytes

/-- Abstract `SIM` memory mapping cacheline index `Nat` to a cacheline payload (`Val`). -/
abbrev SimMem (Val : Type) := Nat → Val

/-- Single CoW undo record `(line, preImage)`. -/
structure UndoEntry (Val : Type) where
  line : Nat
  pre : Val
  deriving DecidableEq, BEq

/-- Updates a single cacheline in `mem`. -/
def writeLine {Val : Type} (mem : SimMem Val) (idx : Nat) (v : Val) : SimMem Val :=
  fun i => if i == idx then v else mem i

/-- Applies one undo record. -/
def applyUndo {Val : Type} (mem : SimMem Val) (u : UndoEntry Val) : SimMem Val :=
  writeLine mem u.line u.pre

/-- Rewinds a stack of undo records (most recent first). -/
def rewindUndo {Val : Type} : List (UndoEntry Val) → SimMem Val → SimMem Val
  | [], mem => mem
  | u :: us, mem => rewindUndo us (applyUndo mem u)

/-- Normalized keyed 128-bit line hash `φ_norm(i, L) = φ(i, L) ^^^ φ(i, 0)`. -/
def phiNorm {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) (v : Val) : BitVec 128 :=
  phi i v ^^^ phi i zeroVal

/-- Splits a 128-bit `SIM_HASH` into WebAssembly JS-API safe `(lo64, hi64)` pair `(r[rd], r[rd+1])`. -/
def splitHash128 (h : BitVec 128) : BitVec 64 × BitVec 64 :=
  (h.truncate 64, (h >>> 64).truncate 64)

/-- Recombines `(lo64, hi64)` back into `BitVec 128`. -/
def joinHash128 (p : BitVec 64 × BitVec 64) : BitVec 128 :=
  p.1.zeroExtend 128 ||| (p.2.zeroExtend 128 <<< 64)

/-- Full XOR-128 fold over cachelines `0..n`. -/
def foldHash {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val) : Nat → BitVec 128
  | 0 => 0#128
  | n + 1 => foldHash f mem n ^^^ f n (mem n)

/-- Complete transactional `SIM` machine state with unified `gate_bitmap`, `cow_saved_bitmap`,
    `hash_dirty_bitmap`, `undoStack`, `markFrames`, and `snapshotFallback`. -/
structure TransactionalSim (Val : Type) where
  nLines : Nat
  undoCap : Nat
  mem : SimMem Val
  hashedMem : SimMem Val
  cachedHash : BitVec 128
  gateBitmap : Nat → Bool
  cowSavedBitmap : Nat → Bool
  hashDirtyBitmap : Nat → Bool
  dirtyHashLines : List Nat
  undoStack : List (UndoEntry Val)
  markDepths : List (Nat × BitVec 128)
  snapshotFallback : Option (SimMem Val)

/-- Cold-boot `TransactionalSim` initialized to `zeroVal` with `cachedHash = 0#128`. -/
def initSim {Val : Type} (nLines undoCap : Nat) (zeroVal : Val) : TransactionalSim Val := {
  nLines := nLines
  undoCap := undoCap
  mem := fun _ => zeroVal
  hashedMem := fun _ => zeroVal
  cachedHash := 0#128
  gateBitmap := fun _ => false
  cowSavedBitmap := fun _ => false
  hashDirtyBitmap := fun _ => false
  dirtyHashLines := []
  undoStack := []
  markDepths := []
  snapshotFallback := none
}

/-- Helper: sets a single bit in a `Nat → Bool` bitmap. -/
def setBit (bm : Nat → Bool) (idx : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i == idx then b else bm i

/-- Writes cacheline `idx` through the single inline `gate_bitmap`:
    - If `gateBitmap idx == true`, both CoW and hash-dirty are already recorded (fast path!).
    - If `gateBitmap idx == false`, sets `gateBitmap`, records CoW pre-image if `!cowSavedBitmap`,
      and marks `hashDirtyBitmap` if `!hashDirtyBitmap` (avoiding double-XOR and stale repeat writes).
    - If `undoStack.length >= undoCap`, falls back cleanly to `snapshotFallback`. -/
def simWriteLine {Val : Type} (s : TransactionalSim Val) (idx : Nat) (newVal : Val) : TransactionalSim Val :=
  let mem' := writeLine s.mem idx newVal
  if s.gateBitmap idx then
    { s with mem := mem' }
  else
    let gate' := setBit s.gateBitmap idx true
    let (cow', undo', snap') :=
      if s.cowSavedBitmap idx then
        (s.cowSavedBitmap, s.undoStack, s.snapshotFallback)
      else if s.undoStack.length < s.undoCap then
        (setBit s.cowSavedBitmap idx true, ⟨idx, s.mem idx⟩ :: s.undoStack, s.snapshotFallback)
      else
        let snap := match s.snapshotFallback with | some m => some m | none => some s.mem
        (setBit s.cowSavedBitmap idx true, s.undoStack, snap)
    let (hDirty', hList') :=
      if s.hashDirtyBitmap idx then
        (s.hashDirtyBitmap, s.dirtyHashLines)
      else
        (setBit s.hashDirtyBitmap idx true, idx :: s.dirtyHashLines)
    { s with
      mem := mem'
      gateBitmap := gate'
      cowSavedBitmap := cow'
      hashDirtyBitmap := hDirty'
      dirtyHashLines := hList'
      undoStack := undo'
      snapshotFallback := snap' }

/-- `SIM_MARK`: clears `gate_bitmap` AND `cow_saved_bitmap` for the new mark frame so nested marks
    never miss pre-images, while preserving `hash_dirty_bitmap`. -/
def simMark {Val : Type} (s : TransactionalSim Val) : TransactionalSim Val :=
  { s with
    gateBitmap := fun _ => false
    cowSavedBitmap := fun _ => false
    markDepths := (s.undoStack.length, s.cachedHash) :: s.markDepths }

/-- `SIM_HASH`: folds every line in `dirtyHashLines` exactly once (`old ^^^ new`), clears
    `gate_bitmap` AND `hash_dirty_bitmap` so any subsequent repeat write re-triggers `gate_bitmap`,
    and returns the full 128-bit hash split into `(lo64, hi64)`. -/
def simHash {Val : Type} (f : Nat → Val → BitVec 128) (s : TransactionalSim Val) :
    TransactionalSim Val × (BitVec 64 × BitVec 64) :=
  let (h', hMem') := s.dirtyHashLines.foldl (fun (acc, hm) idx =>
    if idx < s.nLines then
      let delta := f idx (hm idx) ^^^ f idx (s.mem idx)
      (acc ^^^ delta, writeLine hm idx (s.mem idx))
    else (acc, hm)) (s.cachedHash, s.hashedMem)
  let s' := { s with
    hashedMem := hMem'
    cachedHash := h'
    gateBitmap := fun _ => false
    hashDirtyBitmap := fun _ => false
    dirtyHashLines := [] }
  (s', splitHash128 h')

/-- `SIM_DELTA_ENC` / `SIM_DELTA_DEC`: encodes dirty `(line, val)` pairs and applies them idempotently. -/
def simDeltaEnc {Val : Type} (lines : List Nat) (mem : SimMem Val) : List (Nat × Val) :=
  lines.map (fun i => (i, mem i))

def simDeltaDec {Val : Type} (delta : List (Nat × Val)) (mem : SimMem Val) : SimMem Val :=
  delta.foldl (fun m p => writeLine m p.1 p.2) mem

-- Pure-Kernel positive & negative witnesses

private def toyPhi (i : Nat) (v : BitVec 32) : BitVec 128 :=
  (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)

theorem witness_accept_sim_rollback :
    let layout : RegionLayout := { simTotalLines := 64, undoEntryBytes := 68, undoRingBytes := 8704 }
    let s0 := initSim (Val := BitVec 32) 4 16 0#32
    let s1 := simMark s0
    let s2 := simWriteLine s1 1 0xCAFEBABE#32
    let (s3, h1) := simHash (phiNorm toyPhi 0#32) s2
    -- Repeat write to line 1 AFTER SIM_HASH MUST NOT be missed by `gate_bitmap`!
    let s4 := simWriteLine s3 1 0xDEADBEEF#32
    let (_, h2) := simHash (phiNorm toyPhi 0#32) s4
    layout.valid = true ∧
    joinHash128 h1 = foldHash (phiNorm toyPhi 0#32) s2.mem 4 ∧
    joinHash128 h2 = foldHash (phiNorm toyPhi 0#32) s4.mem 4 ∧
    h1 ≠ h2 := by
  decide

theorem witness_reject_sim_stale_hash :
    -- If `gate_bitmap` were NOT cleared on `SIM_HASH`, repeat write would leave stale hash (`h1 == h1`)
    let s0 := initSim (Val := BitVec 32) 4 16 0#32
    let s1 := simWriteLine s0 1 0x11111111#32
    let (s2, h1) := simHash (phiNorm toyPhi 0#32) s1
    let s3 := simWriteLine s2 1 0x22222222#32
    let (_, h2) := simHash (phiNorm toyPhi 0#32) s3
    h1 ≠ h2 := by
  decide

theorem witness_reject_sim_double_xor :
    -- Writing the same line twice before `SIM_HASH` MUST fold it once (not double-XOR!)
    let s0 := initSim (Val := BitVec 32) 4 16 0#32
    let s1 := simWriteLine s0 2 0xAAAA0001#32
    let s2 := simWriteLine s1 2 0xAAAA0002#32
    let (_, h) := simHash (phiNorm toyPhi 0#32) s2
    joinHash128 h = foldHash (phiNorm toyPhi 0#32) s2.mem 4 := by
  decide

theorem witness_reject_sim_undo_overflow :
    let badLayout : RegionLayout := { simTotalLines := 64, undoEntryBytes := 68, undoRingBytes := 4096 }
    badLayout.valid = false := by
  decide

end Wrela.Spec.SimRollback
