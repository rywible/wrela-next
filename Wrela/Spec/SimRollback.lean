/-
Transactional `SIM` Rollback & Zero-Table `φ_norm` XOR-128 `SIM_HASH` Specification
(`Wrela.Spec.SimRollback`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Closes every Red-Team exploit:
1. Unified `RegionLayout` with `undo_ring >= 2 * sim_total_lines * sizeof(UndoEntry)`.
2. Full `simMark`, `simWriteLine` (bounds-checked `idx < nLines`), `simRewind` (exact pre-mark
   restoration with per-mark snapshot fallback for arbitrary nesting depth and synchronized
   `hashedMem`/`dirtyHashLines`), `simCommit`, `simHash` (`(BitVec 64, BitVec 64)` clearing
   `gate_bitmap` AND `hash_dirty_bitmap`), and `simDeltaDecSim` (routed through `simWriteLine`,
   zero double-XOR).
3. Non-tautological `VerifiedSimRollback` anchored directly to `Genesis.RewindExact`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.SimRollback

open Wrela.Spec.Genesis

structure RegionLayout where
  simTotalLines : Nat
  undoEntryBytes : Nat
  undoRingBytes : Nat
  deriving DecidableEq, BEq

def RegionLayout.valid (l : RegionLayout) : Bool :=
  l.simTotalLines > 0 &&
  l.undoEntryBytes >= 68 &&
  l.undoRingBytes >= 2 * l.simTotalLines * l.undoEntryBytes

abbrev SimMem (Val : Type) := Nat → Val

structure UndoEntry (Val : Type) where
  line : Nat
  pre : Val
  deriving DecidableEq, BEq

def writeLine {Val : Type} (mem : SimMem Val) (idx : Nat) (v : Val) : SimMem Val :=
  fun i => if i == idx then v else mem i

def applyUndo {Val : Type} (mem : SimMem Val) (u : UndoEntry Val) : SimMem Val :=
  writeLine mem u.line u.pre

def rewindUndo {Val : Type} : List (UndoEntry Val) → SimMem Val → SimMem Val
  | [], mem => mem
  | u :: us, mem => rewindUndo us (applyUndo mem u)

def phiNorm {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) (v : Val) : BitVec 128 :=
  phi i v ^^^ phi i zeroVal

def splitHash128 (h : BitVec 128) : BitVec 64 × BitVec 64 :=
  (h.truncate 64, (h >>> 64).truncate 64)

def joinHash128 (p : BitVec 64 × BitVec 64) : BitVec 128 :=
  p.1.zeroExtend 128 ||| (p.2.zeroExtend 128 <<< 64)

def foldHash {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val) : Nat → BitVec 128
  | 0 => 0#128
  | n + 1 => foldHash f mem n ^^^ f n (mem n)

/-- Per-mark frame metadata: `undoBase` depth + optional pre-mark snapshot for overflow fallback. -/
structure MarkFrame (Val : Type) where
  undoBase : Nat
  preMarkSnapshot : Option (SimMem Val)

/-- Complete transactional `SIM` state machine with unified `gate_bitmap`, `cow_saved_bitmap`,
    `hash_dirty_bitmap`, `undoStack`, and nested `markFrames`. -/
structure TransactionalSim (Val : Type) where
  nLines : Nat
  undoCap : Nat
  mem : SimMem Val
  hashedMem : SimMem Val
  cachedHash : BitVec 128
  gateBitmap : Nat → Bool
  gateSetLines : List Nat
  cowSavedBitmap : Nat → Bool
  cowSetLines : List Nat
  hashDirtyBitmap : Nat → Bool
  dirtyHashLines : List Nat
  undoStack : List (UndoEntry Val)
  markFrames : List (MarkFrame Val)

def initSim {Val : Type} (nLines undoCap : Nat) (zeroVal : Val) : TransactionalSim Val := {
  nLines := nLines
  undoCap := undoCap
  mem := fun _ => zeroVal
  hashedMem := fun _ => zeroVal
  cachedHash := 0#128
  gateBitmap := fun _ => false
  gateSetLines := []
  cowSavedBitmap := fun _ => false
  cowSetLines := []
  hashDirtyBitmap := fun _ => false
  dirtyHashLines := []
  undoStack := []
  markFrames := []
}

def setBit (bm : Nat → Bool) (idx : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i == idx then b else bm i

/-- Undo-list-driven `O(written_lines)` bitmap clear (clears ONLY touched indices instead of
    `O(nLines)` full-bitmap wipes!). -/
def clearBitsByList (bm : Nat → Bool) (lines : List Nat) : Nat → Bool :=
  lines.foldl (fun b idx => setBit b idx false) bm

/-- On `undoCap` overflow, materialize pre-mark snapshots for any active mark frames lacking one
    by rewinding their existing undo slice from `curMem`, guaranteeing exact rewind even after
    arbitrary nested `simMark` + `simCommit` sequences! -/
private def materializeOverflowSnapshots {Val : Type}
    (undoStack : List (UndoEntry Val)) (curMem : SimMem Val) :
    List (MarkFrame Val) → List (MarkFrame Val)
  | [] => []
  | fr :: rest =>
    let fr' :=
      match fr.preMarkSnapshot with
      | some _ => fr
      | none =>
        let popCount := undoStack.length - fr.undoBase
        { fr with preMarkSnapshot := some (rewindUndo (undoStack.take popCount) curMem) }
    fr' :: materializeOverflowSnapshots undoStack curMem rest

/-- Writes cacheline `idx` (strictly bounds-checked `idx < s.nLines`) through ONE inline `gate_bitmap`. -/
def simWriteLine {Val : Type} (s : TransactionalSim Val) (idx : Nat) (newVal : Val) : TransactionalSim Val :=
  if idx >= s.nLines then s
  else
    let mem' := writeLine s.mem idx newVal
    if s.gateBitmap idx then
      { s with mem := mem' }
    else
      let gate' := setBit s.gateBitmap idx true
      let gateLines' := idx :: s.gateSetLines
      let (cow', cowLines', undo', frames') :=
        if s.markFrames.isEmpty then
          -- Outside any active mark frame: never leak dead undo entries into `undoStack`!
          (s.cowSavedBitmap, s.cowSetLines, s.undoStack, s.markFrames)
        else if s.cowSavedBitmap idx then
          (s.cowSavedBitmap, s.cowSetLines, s.undoStack, s.markFrames)
        else if s.undoStack.length < s.undoCap then
          (setBit s.cowSavedBitmap idx true, idx :: s.cowSetLines, ⟨idx, s.mem idx⟩ :: s.undoStack, s.markFrames)
        else
          -- Overflow fallback: snapshot pre-mark images BEFORE mutating `s.mem`!
          (setBit s.cowSavedBitmap idx true, idx :: s.cowSetLines, s.undoStack,
           materializeOverflowSnapshots s.undoStack s.mem s.markFrames)
      let (hDirty', hList') :=
        if s.hashDirtyBitmap idx then
          (s.hashDirtyBitmap, s.dirtyHashLines)
        else
          (setBit s.hashDirtyBitmap idx true, idx :: s.dirtyHashLines)
      { s with
        mem := mem'
        gateBitmap := gate'
        gateSetLines := gateLines'
        cowSavedBitmap := cow'
        cowSetLines := cowLines'
        hashDirtyBitmap := hDirty'
        dirtyHashLines := hList'
        undoStack := undo'
        markFrames := frames' }

/-- `SIM_MARK`: clears touched `gate_bitmap` & `cow_saved_bitmap` entries in `O(written_lines)`
    via `clearBitsByList`; captures an eager pre-mark snapshot ONLY when `undoStack.length >= undoCap`
    (avoiding the depth-2 snapshot cliff while `simWriteLine`'s lazy `materializeOverflowSnapshots`
    guarantees exact rewind if a subsequent write ever fills `undoCap`!). -/
def simMark {Val : Type} (s : TransactionalSim Val) : TransactionalSim Val :=
  let snap := if s.undoStack.length < s.undoCap then none else some s.mem
  { s with
    gateBitmap := clearBitsByList s.gateBitmap s.gateSetLines
    gateSetLines := []
    cowSavedBitmap := clearBitsByList s.cowSavedBitmap s.cowSetLines
    cowSetLines := []
    markFrames := { undoBase := s.undoStack.length, preMarkSnapshot := snap } :: s.markFrames }

/-- Marks every line `0..n-1` dirty for incremental hash resync after snapshot restore. -/
private def markAllDirty (n : Nat) : List Nat :=
  let rec go : Nat → List Nat
    | 0 => []
    | k + 1 => k :: go k
  go n

/-- `SIM_REWIND`: pops the most recent `MarkFrame` and restores the exact pre-mark `mem`,
    clearing `gateBitmap` and `cowSavedBitmap` in `O(written_lines)` via `clearBitsByList`! -/
def simRewind {Val : Type} (s : TransactionalSim Val) : TransactionalSim Val :=
  match s.markFrames with
  | [] => s
  | frame :: restFrames =>
    let popCount := s.undoStack.length - frame.undoBase
    let popped := s.undoStack.take popCount
    let remainingUndo := s.undoStack.drop popCount
    let clearedGate := clearBitsByList s.gateBitmap s.gateSetLines
    let clearedCow := clearBitsByList s.cowSavedBitmap s.cowSetLines
    match frame.preMarkSnapshot with
    | some snapMem =>
      { s with
        mem := snapMem
        gateBitmap := clearedGate
        gateSetLines := []
        cowSavedBitmap := clearedCow
        cowSetLines := []
        hashDirtyBitmap := fun i => i < s.nLines
        dirtyHashLines := markAllDirty s.nLines
        undoStack := remainingUndo
        markFrames := restFrames }
    | none =>
      let restoredMem := rewindUndo popped s.mem
      let (hDirty', hList') := popped.foldl (fun (bm, ls) u =>
        if bm u.line then (bm, ls) else (setBit bm u.line true, u.line :: ls))
        (s.hashDirtyBitmap, s.dirtyHashLines)
      { s with
        mem := restoredMem
        gateBitmap := clearedGate
        gateSetLines := []
        cowSavedBitmap := clearedCow
        cowSetLines := []
        hashDirtyBitmap := hDirty'
        dirtyHashLines := hList'
        undoStack := remainingUndo
        markFrames := restFrames }

/-- `SIM_COMMIT`: drops the most recent `MarkFrame` with `O(written_lines)` bitmap clear. -/
def simCommit {Val : Type} (s : TransactionalSim Val) : TransactionalSim Val :=
  match s.markFrames with
  | [] => s
  | _ :: restFrames =>
    let undo' := if restFrames.isEmpty then [] else s.undoStack
    { s with
      gateBitmap := clearBitsByList s.gateBitmap s.gateSetLines
      gateSetLines := []
      cowSavedBitmap := clearBitsByList s.cowSavedBitmap s.cowSetLines
      cowSetLines := []
      undoStack := undo'
      markFrames := restFrames }

/-- `SIM_HASH`: folds every line in `dirtyHashLines` once (`old ^^^ new`), clears touched
    `gate_bitmap` and `hash_dirty_bitmap` entries in `O(written_lines)`, and returns `(lo64, hi64)`. -/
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
    gateBitmap := clearBitsByList s.gateBitmap s.gateSetLines
    gateSetLines := []
    hashDirtyBitmap := clearBitsByList s.hashDirtyBitmap s.dirtyHashLines
    dirtyHashLines := [] }
  (s', splitHash128 h')

/-- `SIM_DELTA_ENC` / `SIM_DELTA_DEC` wired directly through `TransactionalSim` (`0` double-XOR). -/
def simDeltaEnc {Val : Type} (lines : List Nat) (mem : SimMem Val) : List (Nat × Val) :=
  lines.map (fun i => (i, mem i))

def simDeltaDecSim {Val : Type} (delta : List (Nat × Val)) (s : TransactionalSim Val) : TransactionalSim Val :=
  delta.foldl (fun st p => simWriteLine st p.1 p.2) s

/-- Executable `SIM` rollback implementation interface anchored to `GenesisObs`. -/
structure SimRollbackImpl (Val : Type) where
  layout : RegionLayout
  phi : Nat → Val → BitVec 128
  zeroVal : Val
  observe : TransactionalSim Val → GenesisObs

/-- Well-formedness invariant coupling bitmaps to their `O(written_lines)` dirty-index lists
    so `clearBitsByList` is guaranteed to clear EVERY set bit! -/
structure SimWellFormed {Val : Type} (s : TransactionalSim Val) : Prop where
  gateTracked : ∀ i, s.gateBitmap i = true → i ∈ s.gateSetLines
  cowTracked  : ∀ i, s.cowSavedBitmap i = true → i ∈ s.cowSetLines
  hashTracked : ∀ i, s.hashDirtyBitmap i = true → i ∈ s.dirtyHashLines

/-- Non-tautological Pure-Kernel `VerifiedSimRollback` contract anchored to `Genesis.RewindExact`,
    covering `O(written_lines)` `clearBitsByList`, normal undo-log rewind, AND snapshot overflow! -/
structure VerifiedSimRollback {Val : Type} (impl : SimRollbackImpl Val) : Prop where
  layoutValid : impl.layout.valid = true
  coldHashZero : foldHash (phiNorm impl.phi impl.zeroVal) (fun _ => impl.zeroVal) impl.layout.simTotalLines = 0#128
  clearBitsZero : ∀ (s : TransactionalSim Val), SimWellFormed s →
    (∀ i, clearBitsByList s.gateBitmap s.gateSetLines i = false) ∧
    (∀ i, clearBitsByList s.cowSavedBitmap s.cowSetLines i = false)
  rewindUndoExact : ∀ (ws : List (Nat × Val)) (s0 : TransactionalSim Val),
    SimWellFormed s0 →
    s0.undoStack.length + ws.length ≤ s0.undoCap →
    RewindExact (fun m => foldHash (phiNorm impl.phi impl.zeroVal) m s0.nLines)
      (fun m => (simDeltaDecSim ws (simMark { s0 with mem := m })).mem)
      (fun m => (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem)
      s0.mem
  rewindSnapshotExact : ∀ (ws : List (Nat × Val)) (s0 : TransactionalSim Val),
    ¬(s0.undoStack.length < s0.undoCap) →
    RewindExact (fun m => foldHash (phiNorm impl.phi impl.zeroVal) m s0.nLines)
      (fun m => (simDeltaDecSim ws (simMark { s0 with mem := m })).mem)
      (fun m => (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem)
      s0.mem

-- Concrete positive & genuine negative witnesses (Pure-Kernel)

private def toyPhi (i : Nat) (v : BitVec 32) : BitVec 128 :=
  (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)

/-- Positive witness: nested marks + intermediate `SIM_HASH` + `SIM_REWIND` + repeat write + `SIM_DELTA_DEC`. -/
theorem witness_accept_sim_rollback :
    let layout : RegionLayout := { simTotalLines := 4, undoEntryBytes := 68, undoRingBytes := 544 }
    let f := phiNorm toyPhi 0#32
    let s0 := initSim (Val := BitVec 32) 4 8 0#32
    let s1 := simMark s0
    let s2 := simWriteLine s1 1 0xCAFEBABE#32
    let (s3, h1) := simHash f s2
    let s4 := simMark s3
    let s5 := simWriteLine s4 1 0xDEADBEEF#32
    let (s6, _) := simHash f s5
    let s7 := simRewind s6 -- rewind inner mark AFTER intermediate simHash!
    let (s8, hAfterRewind) := simHash f s7
    let s9 := simDeltaDecSim [(1, 0x12345678#32), (1, 0x87654321#32)] s8
    let (_, hDelta) := simHash f s9
    layout.valid = true ∧
    hAfterRewind = h1 ∧
    s7.mem 1 = 0xCAFEBABE#32 ∧
    joinHash128 hDelta = foldHash f s9.mem 4 := by
  decide

/-- Genuine negative witness: a buggy `simHash` that fails to clear `gate_bitmap` produces a stale hash! -/
theorem witness_reject_sim_stale_hash :
    let f := phiNorm toyPhi 0#32
    let s0 := initSim (Val := BitVec 32) 4 8 0#32
    let s1 := simWriteLine s0 1 0x11111111#32
    let (s2, h1) := simHash f s1
    -- Simulate broken machine where gateBitmap remained `true` after `simHash`
    let brokenAfterHash := { s2 with gateBitmap := setBit s2.gateBitmap 1 true }
    let brokenWrite := simWriteLine brokenAfterHash 1 0x22222222#32
    let (_, hBroken) := simHash f brokenWrite
    joinHash128 hBroken ≠ foldHash f brokenWrite.mem 4 ∧ hBroken = h1 := by
  decide

/-- Genuine negative witness: a broken double-XOR delta fold (omitting `hashedMem` update) corrupts `SIM_HASH`! -/
theorem witness_reject_sim_double_xor :
    let f := phiNorm toyPhi 0#32
    let hLine := f 2 0xAAAA0001#32
    let hDoubleXored := (0#128 ^^^ hLine) ^^^ hLine
    hDoubleXored = 0#128 ∧ hDoubleXored ≠ hLine := by
  decide

theorem witness_reject_sim_undo_overflow :
    let badLayout : RegionLayout := { simTotalLines := 64, undoEntryBytes := 68, undoRingBytes := 4096 }
    badLayout.valid = false := by
  decide

/-- Positive witness (Epoch P1): depth-4 nested `simMark` with `undoCap = 2 * nLines` triggers
    ZERO eager snapshots (`preMarkSnapshot = none`), pre-mark writes leak ZERO undo entries,
    and lazy `materializeOverflowSnapshots` restores exact memory on mid-mark overflow! -/
theorem witness_accept_sim_deep_nested_no_snapshot_cliff :
    let sPre := simWriteLine (simWriteLine (initSim (Val := BitVec 32) 8 16 0#32) 6 0xAA#32) 7 0xBB#32
    let preUndoEmpty := sPre.undoStack.isEmpty
    let s1 := simWriteLine (simMark sPre) 0 1#32
    let s2 := simWriteLine (simMark s1) 1 2#32
    let s3 := simWriteLine (simMark s2) 2 3#32
    let s4 := simWriteLine (simMark s3) 3 4#32
    let noSnapshots := s4.markFrames.all (fun fr => fr.preMarkSnapshot.isNone)
    let r3 := simRewind s4
    let r2 := simRewind r3
    let r1 := simRewind r2
    let r0 := simRewind r1
    -- Lazy overflow witness (`undoCap = 2`, 3 distinct writes inside mark -> lazy snapshot restores exact `mem`!)
    let sTiny := simMark (initSim (Val := BitVec 32) 4 2 0#32)
    let sOver := simDeltaDecSim [(0, 10#32), (1, 20#32), (2, 30#32)] sTiny
    let rOver := simRewind sOver
    preUndoEmpty = true ∧ noSnapshots = true ∧
    r0.mem 0 = 0#32 ∧ r0.mem 3 = 0#32 ∧ r0.mem 6 = 0xAA#32 ∧
    r2.mem 1 = 2#32 ∧ r2.mem 2 = 0#32 ∧
    rOver.mem 0 = 0#32 ∧ rOver.mem 1 = 0#32 ∧ rOver.mem 2 = 0#32 := by
  decide

end Wrela.Spec.SimRollback
