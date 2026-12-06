/-
PHASE `SIM` Rollback & Zero-Table `φ_norm` XOR-128 `SIM_HASH` Proofs (`Theory.TapeISA.SimRollback`).

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` §5.2.1 & §5.4).
Proves:
1. `SIM_REWIND` over any sequence of `64 B` CoW undo entries restores the exact pre-mark memory image.
2. `φ_norm(i, 0) = 0` so cold-boot all-zero `SIM` has `H(SIM) = 0`.
3. `φ_norm` XOR-128 `SIM_HASH` is strictly write-order-invariant and matches full recomputation
   after incremental `SIM_DELTA_DEC` updates.
-/
module

public import Std.Tactic.BVDecide

@[expose] public section

namespace Theory.TapeISA.SimRollback

/-- Abstract `SIM` memory mapping cacheline index `Nat` to a 64-byte line payload (`Val`). -/
abbrev SimMem (Val : Type) := Nat → Val

/-- Single CoW undo record `(line_idx, pre_image)`. -/
structure UndoRec (Val : Type) where
  line : Nat
  pre : Val

/-- Updates a single cacheline in `mem`. -/
def writeLine {Val : Type} (mem : SimMem Val) (idx : Nat) (v : Val) : SimMem Val :=
  fun i => if i == idx then v else mem i

/-- Applies one undo record (`mem[u.line] := u.pre`). -/
def applyUndo {Val : Type} (mem : SimMem Val) (u : UndoRec Val) : SimMem Val :=
  writeLine mem u.line u.pre

/-- Rewinds a stack of undo records (most recent first, matching `while undo.pop()`). -/
def rewindStack {Val : Type} : List (UndoRec Val) → SimMem Val → SimMem Val
  | [], mem => mem
  | u :: us, mem => rewindStack us (applyUndo mem u)

/-- Writing a line and immediately recording its pre-image into the undo stack restores the exact
    prior `SimMem` upon rewind. -/
theorem write_then_rewind_exact {Val : Type} (mem : SimMem Val) (idx : Nat) (newVal : Val) :
    applyUndo (writeLine mem idx newVal) ⟨idx, mem idx⟩ = mem := by
  funext i
  unfold applyUndo writeLine
  by_cases h : i = idx
  · subst h; simp
  · have hne : (i == idx) = false := beq_false_of_ne h
    simp [hne]

/-- Any finite sequence of recorded writes (pushing each pre-image onto the undo stack) rewinds
    to the exact initial `SimMem` image. -/
def applyWritesWithUndo {Val : Type} :
    List (Nat × Val) → SimMem Val → List (UndoRec Val) → SimMem Val × List (UndoRec Val)
  | [], mem, undo => (mem, undo)
  | (idx, v) :: ws, mem, undo =>
    applyWritesWithUndo ws (writeLine mem idx v) (⟨idx, mem idx⟩ :: undo)

theorem sim_rewind_restores_exact_image {Val : Type} (ws : List (Nat × Val))
    (mem : SimMem Val) (undo : List (UndoRec Val)) :
    let res := applyWritesWithUndo ws mem undo
    rewindStack res.2 res.1 = rewindStack undo mem := by
  induction ws generalizing mem undo with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨idx, v⟩
    simp only [applyWritesWithUndo]
    rw [ih (writeLine mem idx v) (⟨idx, mem idx⟩ :: undo)]
    simp only [rewindStack, write_then_rewind_exact]

-- ---- Zero-table `φ_norm` XOR-128 algebraic laws (`BitVec 128`) ----

/-- Normalized cacheline hash `φ_norm(i, L) = φ(i, L) ^^^ φ(i, 0)` over `BitVec 128`. -/
def phiNorm {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) (v : Val) : BitVec 128 :=
  phi i v ^^^ phi i zeroVal

/-- Cold-boot zero invariant: `φ_norm(i, 0) = 0` for every cacheline `i`. -/
theorem phiNorm_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) :
    phiNorm phi zeroVal i zeroVal = 0#128 := by
  unfold phiNorm
  bv_decide

/-- XOR-128 incremental delta update equals replacing `oldH` with `newH` in the XOR fold. -/
theorem xor128_delta_exact (rest oldH newH : BitVec 128) :
    (rest ^^^ oldH) ^^^ (oldH ^^^ newH) = rest ^^^ newH := by
  bv_decide

/-- XOR-128 write-order invariance: applying updates `(a_old -> a_new)` and `(b_old -> b_new)` in
    either order produces bit-identical 128-bit `SIM_HASH`. -/
theorem xor128_write_order_invariant (h da db : BitVec 128) :
    (h ^^^ da) ^^^ db = (h ^^^ db) ^^^ da := by
  bv_decide

/-- Full XOR fold over cachelines `0..n`. -/
def foldHash {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val) : Nat → BitVec 128
  | 0 => 0#128
  | n + 1 => foldHash f mem n ^^^ f n (mem n)

/-- Writing to a cacheline `idx ≥ n` leaves the XOR fold over `0..n` unchanged. -/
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

/-- Replacing cacheline `idx < n` with `newVal` updates `foldHash` by exactly `f idx old ^^^ f idx new`. -/
theorem foldHash_writeLine {Val : Type} (f : Nat → Val → BitVec 128) (mem : SimMem Val)
    (n idx : Nat) (newVal : Val) (hlt : idx < n) :
    foldHash f (writeLine mem idx newVal) n =
      foldHash f mem n ^^^ f idx (mem idx) ^^^ f idx newVal := by
  induction n with
  | zero => cases hlt
  | succ k ih =>
    unfold foldHash
    by_cases heq : idx = k
    · subst heq
      rw [foldHash_writeLine_ge f mem idx idx newVal (Nat.le_refl idx)]
      simp only [writeLine, beq_self_eq_true, ↓reduceIte]
      generalize foldHash f mem idx = rest
      generalize f idx (mem idx) = oldH
      generalize f idx newVal = newH
      bv_decide
    · have hlt' : idx < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq
      have hne : (k == idx) = false := beq_false_of_ne (Ne.symm heq)
      rw [ih hlt']
      simp only [writeLine, hne, Bool.false_eq_true, ↓reduceIte]
      generalize foldHash f mem k = rest
      generalize f k (mem k) = tailH
      generalize f idx (mem idx) = oldH
      generalize f idx newVal = newH
      bv_decide

/-- Cold-boot all-zero `SIM` memory hashes to `0#128` for any number of lines `n`. -/
theorem foldHash_cold_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (n : Nat) :
    foldHash (phiNorm phi zeroVal) (fun _ => zeroVal) n = 0#128 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold foldHash
    rw [ih, phiNorm_zero]
    bv_decide

end Theory.TapeISA.SimRollback
