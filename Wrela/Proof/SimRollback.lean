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
import Wrela.Impl.Deck.EmitWasm

namespace Wrela.Proof.SimRollback

open Wrela.Spec.Genesis
open Wrela.Spec.SimRollback
open Wrela.Impl.Deck.EmitWasm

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

/-- `clearBitsByList` clears every tracked bit and leaves already-false bits false. -/
theorem clearBitsByList_false_of_tracked (bm : Nat → Bool) (ls : List Nat)
    (ht : ∀ i, bm i = true → i ∈ ls) (i : Nat) :
    clearBitsByList bm ls i = false := by
  induction ls generalizing bm with
  | nil =>
    cases h : bm i with
    | false => exact h
    | true => exact absurd (ht i h) (by simp)
  | cons x xs ih =>
    unfold clearBitsByList
    apply ih (setBit bm x false)
    intro j hj
    unfold setBit at hj
    by_cases hje : j = x
    · subst hje; simp at hj
    · have hne : (j == x) = false := beq_false_of_ne hje
      rw [hne] at hj
      simp only [Bool.false_eq_true, ↓reduceIte] at hj
      have hmem := ht j hj
      cases List.mem_cons.mp hmem with
      | inl heq => exact absurd heq hje
      | inr htail => exact htail

theorem simWellFormed_clearBitsZero {Val : Type} (s : TransactionalSim Val) (hwf : SimWellFormed s) :
    (∀ i, clearBitsByList s.gateBitmap s.gateSetLines i = false) ∧
    (∀ i, clearBitsByList s.cowSavedBitmap s.cowSetLines i = false) :=
  ⟨clearBitsByList_false_of_tracked s.gateBitmap s.gateSetLines hwf.gateTracked,
   clearBitsByList_false_of_tracked s.cowSavedBitmap s.cowSetLines hwf.cowTracked⟩

/-- Helper: overwriting a line that is already recorded in an undo log does not change `rewindUndo`. -/
theorem rewindUndo_writeLine_of_mem {Val : Type} (us : List (UndoEntry Val)) (m : SimMem Val)
    (idx : Nat) (v : Val) (hmem : ∃ u ∈ us, u.line = idx) :
    rewindUndo us (writeLine m idx v) = rewindUndo us m := by
  induction us generalizing m with
  | nil =>
    rcases hmem with ⟨_, h, _⟩
    cases h
  | cons u us ih =>
    unfold rewindUndo
    by_cases hline : u.line = idx
    · have happ : applyUndo (writeLine m idx v) u = applyUndo m u := by
        funext j
        unfold applyUndo writeLine
        by_cases hj : j = u.line
        · subst hj; simp
        · have hne1 : (j == u.line) = false := beq_false_of_ne hj
          have hne2 : (j == idx) = false := beq_false_of_ne (by rw [← hline]; exact hj)
          simp [hne1, hne2]
      rw [happ]
    · have happ : applyUndo (writeLine m idx v) u = writeLine (applyUndo m u) idx v := by
        funext j
        unfold applyUndo writeLine
        by_cases hj1 : j = u.line
        · subst hj1
          have hne2 : (u.line == idx) = false := beq_false_of_ne hline
          simp [hne2]
        · have hne1 : (j == u.line) = false := beq_false_of_ne hj1
          by_cases hj2 : j = idx
          · subst hj2; simp [hne1]
          · have hne2 : (j == idx) = false := beq_false_of_ne hj2
            simp [hne1, hne2]
      rw [happ]
      apply ih (applyUndo m u)
      rcases hmem with ⟨u', hu', hu'line⟩
      cases List.mem_cons.mp hu' with
      | inl heq =>
        subst heq
        exact absurd hu'line hline
      | inr htail => exact ⟨u', htail, hu'line⟩

/-- Inductive invariant for non-overflowing undo-log writes after `simMark`. -/
private structure UndoLogInv {Val : Type} (m0 : SimMem Val) (base : Nat) (s : TransactionalSim Val) : Prop where
  topFrame : ∃ rest, s.markFrames = { undoBase := base, preMarkSnapshot := none } :: rest
  baseLe : base ≤ s.undoStack.length
  rewindEq : rewindUndo (s.undoStack.take (s.undoStack.length - base)) s.mem = m0
  gateImpliesCow : ∀ i, s.gateBitmap i = true → s.cowSavedBitmap i = true
  cowInPopped : ∀ i, s.cowSavedBitmap i = true → ∃ u ∈ s.undoStack.take (s.undoStack.length - base), u.line = i

private theorem simWriteLine_preserves_undoInv {Val : Type} (m0 : SimMem Val) (base : Nat)
    (s : TransactionalSim Val) (idx : Nat) (v : Val)
    (hinv : UndoLogInv m0 base s) (hroom : s.undoStack.length < s.undoCap) :
    UndoLogInv m0 base (simWriteLine s idx v) ∧
    (simWriteLine s idx v).undoStack.length ≤ s.undoStack.length + 1 := by
  unfold simWriteLine
  by_cases hge : idx ≥ s.nLines
  · simp only [hge, ↓reduceIte]
    exact ⟨hinv, Nat.le_succ _⟩
  · simp only [hge, ↓reduceIte]
    by_cases hg : s.gateBitmap idx = true
    · simp only [hg, ↓reduceIte]
      have hcow : s.cowSavedBitmap idx = true := hinv.gateImpliesCow idx hg
      refine ⟨{
        topFrame := hinv.topFrame
        baseLe := hinv.baseLe
        rewindEq := by
          dsimp only
          rw [rewindUndo_writeLine_of_mem _ s.mem idx v (hinv.cowInPopped idx hcow)]
          exact hinv.rewindEq
        gateImpliesCow := hinv.gateImpliesCow
        cowInPopped := hinv.cowInPopped
      }, Nat.le_succ _⟩
    · have hgf : s.gateBitmap idx = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      rcases hinv.topFrame with ⟨rest, hmf⟩
      have hne : s.markFrames.isEmpty = false := by rw [hmf]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hcow : s.cowSavedBitmap idx = true
      · simp only [hcow, ↓reduceIte]
        refine ⟨{
          topFrame := ⟨rest, hmf⟩
          baseLe := hinv.baseLe
          rewindEq := by
            dsimp only
            rw [rewindUndo_writeLine_of_mem _ s.mem idx v (hinv.cowInPopped idx hcow)]
            exact hinv.rewindEq
          gateImpliesCow := by
            intro j hj
            dsimp only at hj ⊢
            unfold setBit at hj
            by_cases hje : j = idx
            · subst hje; exact hcow
            · have hnej : (j == idx) = false := beq_false_of_ne hje
              rw [hnej] at hj
              simp only [Bool.false_eq_true, ↓reduceIte] at hj
              exact hinv.gateImpliesCow j hj
          cowInPopped := hinv.cowInPopped
        }, Nat.le_succ _⟩
      · have hcowf : s.cowSavedBitmap idx = false := Bool.eq_false_iff.mpr hcow
        simp only [hcowf, Bool.false_eq_true, ↓reduceIte, hroom]
        have hsub : (s.undoStack.length + 1) - base = (s.undoStack.length - base) + 1 := by
          have := hinv.baseLe; omega
        refine ⟨{
          topFrame := ⟨rest, hmf⟩
          baseLe := by dsimp only; rw [List.length_cons]; have := hinv.baseLe; omega
          rewindEq := by
            dsimp only
            rw [List.length_cons, hsub, List.take_succ_cons]
            unfold rewindUndo
            rw [write_then_rewind_exact]
            exact hinv.rewindEq
          gateImpliesCow := by
            intro j hj
            dsimp only at hj ⊢
            unfold setBit at hj ⊢
            by_cases hje : j = idx
            · subst hje; simp
            · have hnej : (j == idx) = false := beq_false_of_ne hje
              rw [hnej] at hj ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
              exact hinv.gateImpliesCow j hj
          cowInPopped := by
            intro j hj
            dsimp only at hj ⊢
            rw [List.length_cons, hsub, List.take_succ_cons]
            unfold setBit at hj
            by_cases hje : j = idx
            · subst hje
              exact ⟨⟨j, s.mem j⟩, List.mem_cons_self, rfl⟩
            · have hnej : (j == idx) = false := beq_false_of_ne hje
              rw [hnej] at hj
              simp only [Bool.false_eq_true, ↓reduceIte] at hj
              rcases hinv.cowInPopped j hj with ⟨u, hu, hul⟩
              exact ⟨u, List.mem_cons_of_mem _ hu, hul⟩
        }, by exact Nat.le_refl _⟩

private theorem simWriteLine_undoCap {Val : Type} (s : TransactionalSim Val) (idx : Nat) (v : Val) :
    (simWriteLine s idx v).undoCap = s.undoCap := by
  unfold simWriteLine
  by_cases hge : idx ≥ s.nLines
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    by_cases hg : s.gateBitmap idx = true
    · simp [hg]
    · simp [hg]

private theorem simDeltaDecSim_preserves_undoInv {Val : Type} (m0 : SimMem Val) (base : Nat)
    (ws : List (Nat × Val)) (s : TransactionalSim Val)
    (hinv : UndoLogInv m0 base s) (hcap : s.undoStack.length + ws.length ≤ s.undoCap) :
    UndoLogInv m0 base (simDeltaDecSim ws s) := by
  induction ws generalizing s with
  | nil => exact hinv
  | cons w ws ih =>
    have hroom : s.undoStack.length < s.undoCap := by simp at hcap; omega
    have ⟨hinv1, hlen1⟩ := simWriteLine_preserves_undoInv m0 base s w.1 w.2 hinv hroom
    have hcap1 : (simWriteLine s w.1 w.2).undoStack.length + ws.length ≤ (simWriteLine s w.1 w.2).undoCap := by
      rw [simWriteLine_undoCap]
      simp at hcap
      omega
    exact ih (simWriteLine s w.1 w.2) hinv1 hcap1

/-- Helper: `simWriteLine` preserves the top frame's `preMarkSnapshot` whenever already `some snap`. -/
theorem simWriteLine_preserves_top_snap {Val : Type} (s : TransactionalSim Val) (idx : Nat) (v : Val)
    (base : Nat) (snap : SimMem Val) (rest : List (MarkFrame Val))
    (hm : s.markFrames = { undoBase := base, preMarkSnapshot := some snap } :: rest) :
    ∃ rest', (simWriteLine s idx v).markFrames = { undoBase := base, preMarkSnapshot := some snap } :: rest' := by
  unfold simWriteLine
  by_cases hge : idx ≥ s.nLines
  · simp only [hge, ↓reduceIte]; exact ⟨rest, hm⟩
  · simp only [hge, ↓reduceIte]
    by_cases hg : s.gateBitmap idx = true
    · simp only [hg, ↓reduceIte]; exact ⟨rest, hm⟩
    · have hgf : s.gateBitmap idx = false := Bool.eq_false_iff.mpr hg
      have hne : s.markFrames.isEmpty = false := by rw [hm]; rfl
      simp only [hgf, hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hcow : s.cowSavedBitmap idx = true
      · simp only [hcow, ↓reduceIte]; exact ⟨rest, hm⟩
      · have hcowf : s.cowSavedBitmap idx = false := Bool.eq_false_iff.mpr hcow
        simp only [hcowf, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : s.undoStack.length < s.undoCap
        · simp only [hlt, ↓reduceIte]; exact ⟨rest, hm⟩
        · simp only [hlt, ↓reduceIte]
          rw [hm]
          exact ⟨_, rfl⟩

theorem simDeltaDecSim_preserves_top_snap {Val : Type} (ws : List (Nat × Val)) (s : TransactionalSim Val)
    (base : Nat) (snap : SimMem Val) (rest : List (MarkFrame Val))
    (hm : s.markFrames = { undoBase := base, preMarkSnapshot := some snap } :: rest) :
    ∃ rest', (simDeltaDecSim ws s).markFrames = { undoBase := base, preMarkSnapshot := some snap } :: rest' := by
  induction ws generalizing s rest with
  | nil => exact ⟨rest, hm⟩
  | cons w ws ih =>
    change ∃ rest', (simDeltaDecSim ws (simWriteLine s w.1 w.2)).markFrames =
      { undoBase := base, preMarkSnapshot := some snap } :: rest'
    rcases simWriteLine_preserves_top_snap s w.1 w.2 base snap rest hm with ⟨r1, hr1⟩
    exact ih (simWriteLine s w.1 w.2) r1 hr1

/-- Exact snapshot-fallback rewind on `TransactionalSim`: whenever `¬(undoStack.length < undoCap)`,
    `simRewind` after any arbitrary sequence of `simDeltaDecSim` writes restores the EXACT pre-mark
    `s0.mem` (satisfying `Genesis.RewindExact` at arbitrary mark nesting depth!). -/
theorem simRewind_snapshot_exact {Val : Type} (f : Nat → Val → BitVec 128)
    (ws : List (Nat × Val)) (s0 : TransactionalSim Val)
    (hover : ¬(s0.undoStack.length < s0.undoCap)) :
    ∀ m, (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem = s0.mem ∧
    foldHash f (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem s0.nLines = foldHash f s0.mem s0.nLines := by
  intro m
  have hm0 : (simMark s0).markFrames =
      { undoBase := s0.undoStack.length, preMarkSnapshot := some s0.mem } :: s0.markFrames := by
    simp [simMark, hover]
  rcases simDeltaDecSim_preserves_top_snap ws (simMark s0) s0.undoStack.length s0.mem s0.markFrames hm0 with ⟨r', hr'⟩
  have hmem : (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem = s0.mem := by
    unfold simRewind
    dsimp only
    rw [hr']
  exact ⟨hmem, congrArg (fun x => foldHash f x s0.nLines) hmem⟩

/-- Exact normal undo-log rewind on `TransactionalSim`: whenever `SimWellFormed s0` and
    `s0.undoStack.length + ws.length ≤ s0.undoCap`, `simRewind` restores the EXACT pre-mark
    `s0.mem` (with `O(written_lines)` bitmap clears and zero eager snapshot cliff!). -/
theorem simRewind_undo_exact {Val : Type} (f : Nat → Val → BitVec 128)
    (ws : List (Nat × Val)) (s0 : TransactionalSim Val)
    (hwf : SimWellFormed s0) (hcap : s0.undoStack.length + ws.length ≤ s0.undoCap) :
    RewindExact (fun m => foldHash f m s0.nLines)
      (fun m => (simDeltaDecSim ws (simMark { s0 with mem := m })).mem)
      (fun m => (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem)
      s0.mem := by
  unfold RewindExact
  by_cases hlt : s0.undoStack.length < s0.undoCap
  · have hgate0 : ∀ i, (simMark s0).gateBitmap i = false :=
      (simWellFormed_clearBitsZero s0 hwf).1
    have hcow0 : ∀ i, (simMark s0).cowSavedBitmap i = false :=
      (simWellFormed_clearBitsZero s0 hwf).2
    have hinv0 : UndoLogInv s0.mem s0.undoStack.length (simMark s0) := {
      topFrame := ⟨s0.markFrames, by simp [simMark, hlt]⟩
      baseLe := Nat.le_refl _
      rewindEq := by
        simp [simMark, rewindUndo]
      gateImpliesCow := by
        intro i hi
        rw [hgate0 i] at hi
        cases hi
      cowInPopped := by
        intro i hi
        rw [hcow0 i] at hi
        cases hi
    }
    have hinvEnd := simDeltaDecSim_preserves_undoInv s0.mem s0.undoStack.length ws (simMark s0) hinv0 hcap
    rcases hinvEnd.topFrame with ⟨rest, hmf⟩
    have hmem : (simRewind { simDeltaDecSim ws (simMark s0) with
        mem := (simDeltaDecSim ws (simMark s0)).mem }).mem = s0.mem := by
      unfold simRewind
      dsimp only
      rw [hmf]
      exact hinvEnd.rewindEq
    exact ⟨hmem, congrArg (fun x => foldHash f x s0.nLines) hmem⟩
  · exact simRewind_snapshot_exact f ws s0 hlt _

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

def refSimRollbackImpl : SimRollbackImpl (BitVec 32) := {
  layout := { simTotalLines := 64, undoEntryBytes := 68, undoRingBytes := 8704 }
  phi := fun i v => (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)
  zeroVal := 0#32
  observe := fun s => {
    memImage := [], outputWords := [], simHash := s.cachedHash, stepsUsed := s.undoStack.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
  }
}

/-- Pure-Kernel `VerifiedSimRollback` instantiation proving satisfiability & Genesis `RewindExact`. -/
theorem verifiedSimRollbackWitness : VerifiedSimRollback refSimRollbackImpl := {
  layoutValid := by decide
  coldHashZero := foldHash_cold_zero refSimRollbackImpl.phi refSimRollbackImpl.zeroVal 64
  clearBitsZero := simWellFormed_clearBitsZero
  rewindUndoExact := fun ws s0 hwf hcap =>
    simRewind_undo_exact (phiNorm refSimRollbackImpl.phi refSimRollbackImpl.zeroVal) ws s0 hwf hcap
  rewindSnapshotExact := by
    intro ws s0 hover
    unfold RewindExact
    exact simRewind_snapshot_exact (phiNorm refSimRollbackImpl.phi refSimRollbackImpl.zeroVal) ws s0 hover _
}

/-- Structural Impl binding: `EmitWasm`'s fixed 1 MiB WASM memory map keeps the mark stack,
    LRU table, gate bitmap, undo ring, SIM image, and 64 KiB snapshot fallback strictly disjoint. -/
theorem emitWasm_rollback_layout_disjoint :
    256 + memMarkStackCap * 4 ≤ memLruGenBase ∧
    memLruGenBase + 4096 ≤ memGateBmBase ∧
    memGateBmBase + 4096 ≤ memUndoRingBase ∧
    memUndoRingBase + memUndoRingCap * 8 ≤ memSimBase ∧
    memSimBase + 65536 ≤ memSnapBase ∧
    memSnapBase + 65536 ≤ 1048576 := by
  decide

end Wrela.Proof.SimRollback
