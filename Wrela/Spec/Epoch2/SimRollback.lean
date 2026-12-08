/-
Epoch 2 Transactional `SIM` Rollback (`256 KiB` `SIM` + `557 KiB` `undo_ring` inside `4 MiB`
`64`-Page Fixed Linear Memory) & Zero-Table `φ_norm` XOR-128 `SIM_HASH` Specification
(`Wrela.Spec.Epoch2.SimRollback`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
- Enforces `64`-page (`4 MiB` = `4,194,304 B`) fixed `WasmMemoryDesc` containment for the full
  Epoch 2 layout: `256 KiB` `SIM` (`4,096 × 64 B` cachelines) + `557,056 B` `undo_ring`
  (`2 × 4,096 × 68 B`, 4-byte aligned entry size & base) + `256 KiB` `snap`,
  with strict disjointness (`Genesis.SandboxContained`).
- Full `O(written_lines)` CoW/XOR transactional rollback (`simMark`, `simWriteLine`, `simRewind`,
  `simCommit`, `simHash`, `simDeltaDecSim`, lazy `materializeOverflowSnapshots`), universally bound
  in `VerifiedSimRollbackV2` and anchored to `Genesis.RewindExact`.
- Section 7.2 Mandatory Negative Witness #11 (`witness_reject_sim_memory_oob`).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.Epoch2.SimRollback

open Wrela.Spec.Genesis

def wasmPageBytes : Nat := 65536
def epoch2FixedPages : Nat := 64
def epoch2FixedMemBytes : Nat := epoch2FixedPages * wasmPageBytes -- 4,194,304 B (4 MiB)
def epoch2SimLines : Nat := 4096                                  -- 4096 × 64 B = 262,144 B (256 KiB)
def epoch2CacheLineBytes : Nat := 64
def epoch2UndoEntryBytes : Nat := 68                              -- 4 B lineIdx + 64 B pre-image
def epoch2MinUndoRingBytes : Nat := 2 * epoch2SimLines * epoch2UndoEntryBytes -- 557,056 B

/-- Concrete linear-memory byte partition for `SIM`, `undo_ring`, and `snap` inside `memPages`. -/
structure RegionLayout where
  memPages       : Nat
  simTotalLines  : Nat
  undoEntryBytes : Nat
  simBase        : Nat
  undoRingBase   : Nat
  undoRingBytes  : Nat
  snapBase       : Nat
  deriving DecidableEq, BEq

def RegionLayout.memBytes (l : RegionLayout) : Nat :=
  l.memPages * wasmPageBytes

def RegionLayout.simBytes (l : RegionLayout) : Nat :=
  l.simTotalLines * epoch2CacheLineBytes

/-- Disjoint non-empty byte-range check `[aOff, aOff + aLen) ∩ [bOff, bOff + bLen) = ∅`. -/
def rangesDisjoint (aOff aLen bOff bLen : Nat) : Bool :=
  decide (aOff + aLen ≤ bOff) || decide (bOff + bLen ≤ aOff)

/-- Valid Epoch 2 `RegionLayout`:
    - `memPages == 64` (`4 MiB` fixed non-shared linear memory)
    - `simTotalLines ≥ 4096` (`≥ 256 KiB` `SIM`)
    - `undoEntryBytes ≥ 68` AND `undoEntryBytes % 4 == 0` (4-byte aligned `lineIdx` words!)
    - `undoRingBytes ≥ 2 * simTotalLines * undoEntryBytes` (`≥ 557,056 B`)
    - `simBase` & `snapBase` are 64-byte aligned, `undoRingBase` is 4-byte aligned,
      all three regions stay strictly inside `[0, memPages * 65536)`, and are pairwise disjoint! -/
def RegionLayout.valid (l : RegionLayout) : Bool :=
  let total := l.memBytes
  let simB := l.simBytes
  l.memPages == epoch2FixedPages &&
  decide (l.simTotalLines ≥ epoch2SimLines) &&
  decide (l.undoEntryBytes ≥ epoch2UndoEntryBytes) &&
  l.undoEntryBytes % 4 == 0 &&
  decide (l.undoRingBytes ≥ 2 * l.simTotalLines * l.undoEntryBytes) &&
  l.simBase % epoch2CacheLineBytes == 0 &&
  l.undoRingBase % 4 == 0 &&
  l.snapBase % epoch2CacheLineBytes == 0 &&
  decide (0 < simB && l.simBase + simB ≤ total) &&
  decide (0 < l.undoRingBytes && l.undoRingBase + l.undoRingBytes ≤ total) &&
  decide (0 < simB && l.snapBase + simB ≤ total) &&
  rangesDisjoint l.simBase simB l.undoRingBase l.undoRingBytes &&
  rangesDisjoint l.simBase simB l.snapBase simB &&
  rangesDisjoint l.undoRingBase l.undoRingBytes l.snapBase simB

/-- Canonical Epoch 2 `4 MiB` (`64`-page) `SIM` + `undo_ring` + `snap` partition. -/
def canonicalEpoch2Layout : RegionLayout := {
  memPages := epoch2FixedPages
  simTotalLines := epoch2SimLines
  undoEntryBytes := epoch2UndoEntryBytes
  simBase := 0x040000          -- 256 KiB .. 512 KiB (256 KiB SIM)
  undoRingBase := 0x080000     -- 512 KiB .. ~1,069 KiB (557,056 B undo_ring)
  undoRingBytes := epoch2MinUndoRingBytes
  snapBase := 0x140000         -- 1,280 KiB .. 1,536 KiB (256 KiB snap)
}

abbrev SimMem (Val : Type) := Nat → Val

structure UndoEntry (Val : Type) where
  line : Nat
  pre  : Val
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

structure MarkFrame (Val : Type) where
  undoBase        : Nat
  preMarkSnapshot : Option (SimMem Val)

structure TransactionalSim (Val : Type) where
  nLines          : Nat
  undoCap         : Nat
  mem             : SimMem Val
  hashedMem       : SimMem Val
  cachedHash      : BitVec 128
  gateBitmap      : Nat → Bool
  gateSetLines    : List Nat
  cowSavedBitmap  : Nat → Bool
  cowSetLines     : List Nat
  hashDirtyBitmap : Nat → Bool
  dirtyHashLines  : List Nat
  undoStack       : List (UndoEntry Val)
  markFrames      : List (MarkFrame Val)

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

def clearBitsByList (bm : Nat → Bool) (lines : List Nat) : Nat → Bool :=
  lines.foldl (fun b idx => setBit b idx false) bm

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

def simWriteLine {Val : Type} (s : TransactionalSim Val) (idx : Nat) (newVal : Val) : TransactionalSim Val :=
  if idx ≥ s.nLines then s
  else
    let mem' := writeLine s.mem idx newVal
    if s.gateBitmap idx then
      { s with mem := mem' }
    else
      let gate' := setBit s.gateBitmap idx true
      let gateLines' := idx :: s.gateSetLines
      let (cow', cowLines', undo', frames') :=
        if s.markFrames.isEmpty then
          (s.cowSavedBitmap, s.cowSetLines, s.undoStack, s.markFrames)
        else if s.cowSavedBitmap idx then
          (s.cowSavedBitmap, s.cowSetLines, s.undoStack, s.markFrames)
        else if s.undoStack.length < s.undoCap then
          (setBit s.cowSavedBitmap idx true, idx :: s.cowSetLines, ⟨idx, s.mem idx⟩ :: s.undoStack, s.markFrames)
        else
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

def simMark {Val : Type} (s : TransactionalSim Val) : TransactionalSim Val :=
  let snap := if s.undoStack.length < s.undoCap then none else some s.mem
  { s with
    gateBitmap := clearBitsByList s.gateBitmap s.gateSetLines
    gateSetLines := []
    cowSavedBitmap := clearBitsByList s.cowSavedBitmap s.cowSetLines
    cowSetLines := []
    markFrames := { undoBase := s.undoStack.length, preMarkSnapshot := snap } :: s.markFrames }

private def markAllDirty (n : Nat) : List Nat :=
  let rec go : Nat → List Nat
    | 0 => []
    | k + 1 => k :: go k
  go n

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

def simDeltaEnc {Val : Type} (lines : List Nat) (mem : SimMem Val) : List (Nat × Val) :=
  lines.map (fun i => (i, mem i))

def simDeltaDecSim {Val : Type} (delta : List (Nat × Val)) (s : TransactionalSim Val) : TransactionalSim Val :=
  delta.foldl (fun st p => simWriteLine st p.1 p.2) s

/-- Executable `SIM` rollback implementation interface exposing ALL transactional ops and
    layout validator, anchored to `GenesisObs`. -/
structure SimRollbackV2Impl (Val : Type) where
  layout         : RegionLayout
  validateLayout : RegionLayout → Bool
  phi            : Nat → Val → BitVec 128
  zeroVal        : Val
  mark           : TransactionalSim Val → TransactionalSim Val
  writeLineOp    : TransactionalSim Val → Nat → Val → TransactionalSim Val
  rewind         : TransactionalSim Val → TransactionalSim Val
  commit         : TransactionalSim Val → TransactionalSim Val
  hashOp         : TransactionalSim Val → TransactionalSim Val × (BitVec 64 × BitVec 64)
  deltaDec       : List (Nat × Val) → TransactionalSim Val → TransactionalSim Val
  observe        : TransactionalSim Val → GenesisObs

structure SimWellFormed {Val : Type} (s : TransactionalSim Val) : Prop where
  gateTracked : ∀ i, s.gateBitmap i = true → i ∈ s.gateSetLines
  cowTracked  : ∀ i, s.cowSavedBitmap i = true → i ∈ s.cowSetLines
  hashTracked : ∀ i, s.hashDirtyBitmap i = true → i ∈ s.dirtyHashLines

/-- Non-tautological Pure-Kernel `VerifiedSimRollbackV2` contract universally binding every
    production rollback/hash operation, non-degenerate `phi`, `Genesis.SandboxContained`,
    and `Genesis.RewindExact` across normal undo, eager snapshot, AND lazy mid-transaction
    overflow (`materializeOverflowSnapshots`). -/
structure VerifiedSimRollbackV2 {Val : Type} (impl : SimRollbackV2Impl Val) : Prop where
  validateMatches      : ∀ l, impl.validateLayout l = l.valid
  layoutValid          : impl.layout.valid = true
  markMatches          : ∀ s, impl.mark s = simMark s
  writeMatches         : ∀ s i v, impl.writeLineOp s i v = simWriteLine s i v
  rewindMatches        : ∀ s, impl.rewind s = simRewind s
  commitMatches        : ∀ s, impl.commit s = simCommit s
  hashMatches          : ∀ s, impl.hashOp s = simHash (phiNorm impl.phi impl.zeroVal) s
  deltaDecMatches      : ∀ d s, impl.deltaDec d s = simDeltaDecSim d s
  phiNonDegenerate     : ∀ i, i < impl.layout.simTotalLines → ∃ v, phiNorm impl.phi impl.zeroVal i v ≠ 0#128
  simSandboxContained  : SandboxContained impl.layout.memBytes impl.layout.simBase impl.layout.simBytes
  undoSandboxContained : SandboxContained impl.layout.memBytes impl.layout.undoRingBase impl.layout.undoRingBytes
  snapSandboxContained : SandboxContained impl.layout.memBytes impl.layout.snapBase impl.layout.simBytes
  coldHashZero         : foldHash (phiNorm impl.phi impl.zeroVal) (fun _ => impl.zeroVal) impl.layout.simTotalLines = 0#128
  clearBitsZero        : ∀ (s : TransactionalSim Val), SimWellFormed s →
    (∀ i, clearBitsByList s.gateBitmap s.gateSetLines i = false) ∧
    (∀ i, clearBitsByList s.cowSavedBitmap s.cowSetLines i = false)
  rewindExactAllRegimes : ∀ (ws : List (Nat × Val)) (s0 : TransactionalSim Val),
    SimWellFormed s0 →
    RewindExact (fun m => foldHash (phiNorm impl.phi impl.zeroVal) m s0.nLines)
      (fun m => (impl.deltaDec ws (impl.mark { s0 with mem := m })).mem)
      (fun m => (impl.rewind { impl.deltaDec ws (impl.mark s0) with mem := m }).mem)
      s0.mem
  obsHashMatches       : ∀ s, (impl.observe s).simHash = foldHash (phiNorm impl.phi impl.zeroVal) s.mem s.nLines

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witnesses ----

private def toyPhi (i : Nat) (v : BitVec 32) : BitVec 128 :=
  (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)

/-- Positive witness exercising nested marks, intermediate `SIM_HASH`, `SIM_REWIND`, `SIM_COMMIT`,
    `SIM_DELTA_DEC`, AND lazy mid-transaction `materializeOverflowSnapshots` overflow! -/
theorem witness_accept_sim_rollback_v2 :
    let f := phiNorm toyPhi 0#32
    let s0 := initSim (Val := BitVec 32) 4 8 0#32
    let s1 := simMark s0
    let s2 := simWriteLine s1 1 0xCAFEBABE#32
    let (s3, h1) := simHash f s2
    let s4 := simMark s3
    let s5 := simWriteLine s4 1 0xDEADBEEF#32
    let (s6, _) := simHash f s5
    let s7 := simRewind s6
    let (s8, hAfterRewind) := simHash f s7
    let s9 := simDeltaDecSim [(1, 0x12345678#32), (1, 0x87654321#32)] s8
    let (_, hDelta) := simHash f s9
    -- Lazy mid-transaction overflow (`undoCap = 2`, 3 distinct writes inside mark!)
    let sLazy := simMark (initSim (Val := BitVec 32) 4 2 0#32)
    let sLazyOver := simDeltaDecSim [(0, 10#32), (1, 20#32), (2, 30#32)] sLazy
    let rLazy := simRewind sLazyOver
    let (_, hLazy) := simHash f rLazy
    canonicalEpoch2Layout.valid = true ∧
    hAfterRewind = h1 ∧
    s7.mem 1 = 0xCAFEBABE#32 ∧
    joinHash128 hDelta = foldHash f s9.mem 4 ∧
    rLazy.mem 0 = 0#32 ∧ rLazy.mem 1 = 0#32 ∧ rLazy.mem 2 = 0#32 ∧
    joinHash128 hLazy = 0#128 := by
  decide

/-- Section 7.2 Mutant #11: `256 KiB` `SIM` + `557 KiB` `undo_ring` exceeding `64`-page (`4 MiB`)
    fixed `WasmMemoryDesc` bounds, undersized `memPages < 64`, overlapping `SIM`/`undo_ring`/`snap`,
    misaligned `undoEntryBytes`, or undersized `undo_ring < 2 * simTotalLines * 68` MUST fail! -/
theorem witness_reject_sim_memory_oob :
    -- (a) undo_ring spills past 4 MiB (0x3A0000 + 557056 > 0x400000)
    ({ canonicalEpoch2Layout with undoRingBase := 0x3A0000 } : RegionLayout).valid = false ∧
    -- (b) SIM spills past 4 MiB (0x3D0000 + 262144 > 0x400000)
    ({ canonicalEpoch2Layout with simBase := 0x3D0000 } : RegionLayout).valid = false ∧
    -- (c) Legacy 16-page (1 MiB) memory rejected for Epoch 2 4 MiB layout
    ({ canonicalEpoch2Layout with memPages := 16 } : RegionLayout).valid = false ∧
    -- (d) Overlapping SIM & undo_ring rejected
    ({ canonicalEpoch2Layout with undoRingBase := 0x050000 } : RegionLayout).valid = false ∧
    -- (e) Undersized undo_ring (< 557,056 B) rejected
    ({ canonicalEpoch2Layout with undoRingBytes := 557052 } : RegionLayout).valid = false ∧
    -- (f) Undersized SIM (< 4096 lines = 256 KiB) rejected
    ({ canonicalEpoch2Layout with simTotalLines := 1024 } : RegionLayout).valid = false ∧
    -- (g) Misaligned undoEntryBytes (69 % 4 != 0) rejected
    ({ canonicalEpoch2Layout with undoEntryBytes := 69, undoRingBytes := 2 * 4096 * 69 } : RegionLayout).valid = false := by
  decide

theorem witness_reject_sim_v2_stale_hash_or_double_xor :
    let f := phiNorm toyPhi 0#32
    let s0 := initSim (Val := BitVec 32) 4 8 0#32
    let s1 := simWriteLine s0 1 0x11111111#32
    let (s2, h1) := simHash f s1
    let brokenAfterHash := { s2 with gateBitmap := setBit s2.gateBitmap 1 true }
    let brokenWrite := simWriteLine brokenAfterHash 1 0x22222222#32
    let (_, hBroken) := simHash f brokenWrite
    let hLine := f 2 0xAAAA0001#32
    joinHash128 hBroken ≠ foldHash f brokenWrite.mem 4 ∧
    hBroken = h1 ∧
    ((0#128 ^^^ hLine) ^^^ hLine) ≠ hLine := by
  decide

end Wrela.Spec.Epoch2.SimRollback
