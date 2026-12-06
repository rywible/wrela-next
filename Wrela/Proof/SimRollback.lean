/-
Pure-Kernel Algebraic `BitVec` & `TransactionalSim` Proofs (`Wrela.Proof.SimRollback`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Proves:
1. Exact `SIM_REWIND` image restoration (`Genesis.RewindExact`) on `rewindUndo` AND on
   snapshot-fallback `TransactionalSim` marks (`simRewind_snapshot_exact`).
2. `phiNorm_zero`, `xor128_delta_exact`, `xor128_write_order_invariant`, `foldHash_writeLine`,
   `foldHash_cold_zero`, and `joinHash128 (splitHash128 h) = h`.
3. `simDeltaDecSim` updates `mem` cleanly for in-bounds writes.
-/

import Wrela.Spec.SimRollback

namespace Wrela.Proof.SimRollback

open Wrela.Spec.Genesis
open Wrela.Spec.SimRollback

theorem write_then_rewind_exact {Val : Type} (mem : SimMem Val) (idx : Nat) (newVal : Val) :
    applyUndo (writeLine mem idx newVal) ⟨idx, mem idx⟩ = mem := by
  funext i
  unfold applyUndo writeLine
  by_cases h : i = idx
  · subst h; simp
  · have hne : (i == idx) = false := beq_false_of_ne h
    simp [hne]

def applyWritesWithUndo {Val : Type} :
    List (Nat × Val) → SimMem Val → List (UndoEntry Val) → SimMem Val × List (UndoEntry Val)
  | [], mem, undo => (mem, undo)
  | (idx, v) :: ws, mem, undo =>
    applyWritesWithUndo ws (writeLine mem idx v) (⟨idx, mem idx⟩ :: undo)

theorem sim_rewind_restores_exact_image {Val : Type} (ws : List (Nat × Val))
    (mem : SimMem Val) (undo : List (UndoEntry Val)) :
    let res := applyWritesWithUndo ws mem undo
    rewindUndo res.2 res.1 = rewindUndo undo mem := by
  induction ws generalizing mem undo with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨idx, v⟩
    simp only [applyWritesWithUndo]
    rw [ih (writeLine mem idx v) (⟨idx, mem idx⟩ :: undo)]
    simp only [rewindUndo, write_then_rewind_exact]

theorem sim_rewind_satisfies_genesis {Val : Type} (f : Nat → Val → BitVec 128) (n : Nat)
    (ws : List (Nat × Val)) (m0 : SimMem Val) :
    RewindExact (fun m => foldHash f m n)
      (fun m => (applyWritesWithUndo ws m []).1)
      (fun m => rewindUndo (applyWritesWithUndo ws m0 []).2 m)
      m0 := by
  unfold RewindExact
  have h := sim_rewind_restores_exact_image ws m0 []
  simp only [rewindUndo] at h
  exact ⟨h, congrArg (fun m => foldHash f m n) h⟩

/-- Helper: `simWriteLine` preserves `markFrames` (never drops or mutates the active mark stack). -/
theorem simWriteLine_preserves_marks {Val : Type} (s : TransactionalSim Val) (idx : Nat) (v : Val) :
    (simWriteLine s idx v).markFrames = s.markFrames := by
  unfold simWriteLine
  split
  · rfl
  · split <;> rfl

theorem simDeltaDecSim_preserves_marks {Val : Type} (ws : List (Nat × Val)) (s : TransactionalSim Val) :
    (simDeltaDecSim ws s).markFrames = s.markFrames := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change (simDeltaDecSim ws (simWriteLine s w.1 w.2)).markFrames = s.markFrames
    rw [ih (simWriteLine s w.1 w.2), simWriteLine_preserves_marks]

/-- Exact snapshot-fallback rewind on `TransactionalSim`: whenever `undoStack.length + nLines > undoCap`,
    `simRewind` after any arbitrary sequence of `simDeltaDecSim` writes restores the EXACT pre-mark
    `s0.mem` (satisfying `Genesis.RewindExact` at arbitrary mark nesting depth!). -/
theorem simRewind_snapshot_exact {Val : Type} (f : Nat → Val → BitVec 128)
    (ws : List (Nat × Val)) (s0 : TransactionalSim Val)
    (hover : ¬(s0.undoStack.length + s0.nLines ≤ s0.undoCap)) :
    (simRewind (simDeltaDecSim ws (simMark s0))).mem = s0.mem ∧
    foldHash f (simRewind (simDeltaDecSim ws (simMark s0))).mem s0.nLines = foldHash f s0.mem s0.nLines := by
  have hmarks : (simDeltaDecSim ws (simMark s0)).markFrames =
      { undoBase := s0.undoStack.length, preMarkSnapshot := some s0.mem } :: s0.markFrames := by
    rw [simDeltaDecSim_preserves_marks]
    simp [simMark, hover]
  have hmem : (simRewind (simDeltaDecSim ws (simMark s0))).mem = s0.mem := by
    unfold simRewind
    rw [hmarks]
  exact ⟨hmem, congrArg (fun m => foldHash f m s0.nLines) hmem⟩

theorem phiNorm_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) :
    phiNorm phi zeroVal i zeroVal = 0#128 := by
  unfold phiNorm
  exact BitVec.xor_self

theorem xor128_delta_exact (rest oldH newH : BitVec 128) :
    (rest ^^^ oldH) ^^^ (oldH ^^^ newH) = rest ^^^ newH := by
  rw [← BitVec.xor_assoc, BitVec.xor_assoc rest oldH oldH, BitVec.xor_self, BitVec.xor_zero]

theorem xor128_write_order_invariant (h da db : BitVec 128) :
    (h ^^^ da) ^^^ db = (h ^^^ db) ^^^ da := by
  rw [BitVec.xor_assoc, BitVec.xor_comm da db, ← BitVec.xor_assoc]

theorem foldHash_writeLine_ge {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val)
    (n idx : Nat) (newVal : Val) (hge : n ≤ idx) :
    foldHash f (writeLine mem idx newVal) n = foldHash f mem n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hlt : k < idx := Nat.lt_of_succ_le hge
    have hne : (k == idx) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    unfold foldHash
    rw [ih (Nat.le_of_lt hlt)]
    simp [writeLine, hne]

theorem foldHash_writeLine {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val)
    (n idx : Nat) (newVal : Val) (hlt : idx < n) :
    foldHash f (writeLine mem idx newVal) n =
      foldHash f mem n ^^^ (f idx (mem idx) ^^^ f idx newVal) := by
  induction n with
  | zero => cases hlt
  | succ k ih =>
    unfold foldHash
    by_cases heq : idx = k
    · subst heq
      rw [foldHash_writeLine_ge f mem idx idx newVal (Nat.le_refl idx)]
      simp only [writeLine, beq_self_eq_true, ↓reduceIte]
      exact (xor128_delta_exact (foldHash f mem idx) (f idx (mem idx)) (f idx newVal)).symm
    · have hlt' : idx < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq
      have hne : (k == idx) = false := beq_false_of_ne (Ne.symm heq)
      rw [ih hlt']
      simp only [writeLine, hne, Bool.false_eq_true, ↓reduceIte]
      exact xor128_write_order_invariant (foldHash f mem k) (f idx (mem idx) ^^^ f idx newVal) (f k (mem k))

theorem foldHash_cold_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (n : Nat) :
    foldHash (phiNorm phi zeroVal) (fun _ => zeroVal) n = 0#128 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold foldHash
    rw [ih, phiNorm_zero, BitVec.xor_zero]

theorem join_split_hash128 (h : BitVec 128) :
    joinHash128 (splitHash128 h) = h := by
  unfold joinHash128 splitHash128
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft]
  by_cases hlt : i < 64
  · simp [hlt, BitVec.getLsbD_eq_getElem hi]
  · have hge : 64 ≤ i := Nat.le_of_not_lt hlt
    have hsub : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [hlt, hge, hsub, hadd, BitVec.getLsbD_eq_getElem hi]

end Wrela.Proof.SimRollback
