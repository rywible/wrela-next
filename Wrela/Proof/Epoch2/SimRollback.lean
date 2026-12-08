/-
Epoch 2 Transactional `SIM` Rollback (`4 MiB` Layout, Normal + Eager + Lazy Overflow) Proofs
(`Wrela.Proof.Epoch2.SimRollback`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Instantiates `VerifiedSimRollbackV2` directly over production
`EmitAotWasm.runtimeSimRollbackV2Impl`.
-/

import Wrela.Spec.Epoch2.SimRollback
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.SimRollback

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Impl.Deck.EmitAotWasm

private theorem write_then_rewind_exact {Val : Type} (mem : SimMem Val) (idx : Nat) (newVal : Val) :
    applyUndo (writeLine mem idx newVal) ⟨idx, mem idx⟩ = mem := by
  funext i
  unfold applyUndo writeLine
  by_cases h : i = idx
  · subst h; simp
  · have hne : (i == idx) = false := beq_false_of_ne h
    simp [hne]

private theorem clearBitsByList_false_of_tracked (bm : Nat → Bool) (ls : List Nat)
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
      cases List.mem_cons.mp (ht j hj) with
      | inl heq => exact absurd heq hje
      | inr htail => exact htail

theorem simWellFormed_clearBitsZero {Val : Type} (s : TransactionalSim Val) (hwf : SimWellFormed s) :
    (∀ i, clearBitsByList s.gateBitmap s.gateSetLines i = false) ∧
    (∀ i, clearBitsByList s.cowSavedBitmap s.cowSetLines i = false) :=
  ⟨clearBitsByList_false_of_tracked s.gateBitmap s.gateSetLines hwf.gateTracked,
   clearBitsByList_false_of_tracked s.cowSavedBitmap s.cowSetLines hwf.cowTracked⟩

private theorem rewindUndo_writeLine_of_mem {Val : Type} (us : List (UndoEntry Val)) (m : SimMem Val)
    (idx : Nat) (v : Val) (hmem : ∃ u ∈ us, u.line = idx) :
    rewindUndo us (writeLine m idx v) = rewindUndo us m := by
  induction us generalizing m with
  | nil => rcases hmem with ⟨_, h, _⟩; cases h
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
      | inl heq => subst heq; exact absurd hu'line hline
      | inr htail => exact ⟨u', htail, hu'line⟩

/-- Unified inductive invariant covering ALL 3 rollback regimes:
    normal undo log, eager pre-mark snapshot, AND lazy mid-transaction overflow! -/
private structure UndoLogInv {Val : Type} (m0 : SimMem Val) (base : Nat) (s : TransactionalSim Val) : Prop where
  topFrame       : ∃ rest, s.markFrames = { undoBase := base, preMarkSnapshot := none } :: rest
  baseLe         : base ≤ s.undoStack.length
  rewindEq       : rewindUndo (s.undoStack.take (s.undoStack.length - base)) s.mem = m0
  gateImpliesCow : ∀ i, s.gateBitmap i = true → s.cowSavedBitmap i = true
  cowInPopped    : ∀ i, s.cowSavedBitmap i = true → ∃ u ∈ s.undoStack.take (s.undoStack.length - base), u.line = i

private def TxInv {Val : Type} (m0 : SimMem Val) (base : Nat) (s : TransactionalSim Val) : Prop :=
  (∃ rest, s.markFrames = { undoBase := base, preMarkSnapshot := some m0 } :: rest) ∨
  UndoLogInv m0 base s

private theorem simWriteLine_preserves_top_snap {Val : Type} (s : TransactionalSim Val) (idx : Nat) (v : Val)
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

private theorem simWriteLine_preserves_txInv {Val : Type} (m0 : SimMem Val) (base : Nat)
    (s : TransactionalSim Val) (idx : Nat) (v : Val) (hinv : TxInv m0 base s) :
    TxInv m0 base (simWriteLine s idx v) := by
  rcases hinv with ⟨rest, hsnap⟩ | hu
  · left
    exact simWriteLine_preserves_top_snap s idx v base m0 rest hsnap
  · unfold simWriteLine
    by_cases hge : idx ≥ s.nLines
    · simp only [hge, ↓reduceIte]; exact Or.inr hu
    · simp only [hge, ↓reduceIte]
      by_cases hg : s.gateBitmap idx = true
      · simp only [hg, ↓reduceIte]
        right
        have hcow := hu.gateImpliesCow idx hg
        exact {
          topFrame := hu.topFrame
          baseLe := hu.baseLe
          rewindEq := by
            dsimp only
            rw [rewindUndo_writeLine_of_mem _ s.mem idx v (hu.cowInPopped idx hcow)]
            exact hu.rewindEq
          gateImpliesCow := hu.gateImpliesCow
          cowInPopped := hu.cowInPopped
        }
      · have hgf : s.gateBitmap idx = false := Bool.eq_false_iff.mpr hg
        rcases hu.topFrame with ⟨rest, hmf⟩
        have hne : s.markFrames.isEmpty = false := by rw [hmf]; rfl
        simp only [hgf, hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hcow : s.cowSavedBitmap idx = true
        · simp only [hcow, ↓reduceIte]
          right
          exact {
            topFrame := ⟨rest, hmf⟩
            baseLe := hu.baseLe
            rewindEq := by
              dsimp only
              rw [rewindUndo_writeLine_of_mem _ s.mem idx v (hu.cowInPopped idx hcow)]
              exact hu.rewindEq
            gateImpliesCow := by
              intro j hj
              dsimp only at hj ⊢
              unfold setBit at hj
              by_cases hje : j = idx
              · subst hje; exact hcow
              · have hnej : (j == idx) = false := beq_false_of_ne hje
                rw [hnej] at hj
                simp only [Bool.false_eq_true, ↓reduceIte] at hj
                exact hu.gateImpliesCow j hj
            cowInPopped := hu.cowInPopped
          }
        · have hcowf : s.cowSavedBitmap idx = false := Bool.eq_false_iff.mpr hcow
          simp only [hcowf, Bool.false_eq_true, ↓reduceIte]
          by_cases hroom : s.undoStack.length < s.undoCap
          · simp only [hroom, ↓reduceIte]
            right
            have hsub : (s.undoStack.length + 1) - base = (s.undoStack.length - base) + 1 := by
              have := hu.baseLe; omega
            exact {
              topFrame := ⟨rest, hmf⟩
              baseLe := by dsimp only; rw [List.length_cons]; have := hu.baseLe; omega
              rewindEq := by
                dsimp only
                rw [List.length_cons, hsub, List.take_succ_cons]
                unfold rewindUndo
                rw [write_then_rewind_exact]
                exact hu.rewindEq
              gateImpliesCow := by
                intro j hj
                dsimp only at hj ⊢
                unfold setBit at hj ⊢
                by_cases hje : j = idx
                · subst hje; simp
                · have hnej : (j == idx) = false := beq_false_of_ne hje
                  rw [hnej] at hj ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
                  exact hu.gateImpliesCow j hj
              cowInPopped := by
                intro j hj
                dsimp only at hj ⊢
                rw [List.length_cons, hsub, List.take_succ_cons]
                unfold setBit at hj
                by_cases hje : j = idx
                · subst hje; exact ⟨⟨j, s.mem j⟩, List.mem_cons_self, rfl⟩
                · have hnej : (j == idx) = false := beq_false_of_ne hje
                  rw [hnej] at hj
                  simp only [Bool.false_eq_true, ↓reduceIte] at hj
                  rcases hu.cowInPopped j hj with ⟨u, hmem, hul⟩
                  exact ⟨u, List.mem_cons_of_mem _ hmem, hul⟩
            }
          · -- Lazy mid-transaction overflow: materializeOverflowSnapshots materializes `some m0`!
            simp only [hroom, ↓reduceIte]
            left
            dsimp only
            rw [hmf]
            have hstep :
              (match ({ undoBase := base, preMarkSnapshot := none } : MarkFrame Val).preMarkSnapshot with
               | some _ => ({ undoBase := base, preMarkSnapshot := none } : MarkFrame Val)
               | none => ({ undoBase := base, preMarkSnapshot := some (rewindUndo (s.undoStack.take (s.undoStack.length - base)) s.mem) } : MarkFrame Val)) =
              ({ undoBase := base, preMarkSnapshot := some m0 } : MarkFrame Val) := by
              dsimp only; rw [hu.rewindEq]
            exact ⟨_, congrArg (· :: _) hstep⟩

private theorem simDeltaDecSim_preserves_txInv {Val : Type} (m0 : SimMem Val) (base : Nat)
    (ws : List (Nat × Val)) (s : TransactionalSim Val) (hinv : TxInv m0 base s) :
    TxInv m0 base (simDeltaDecSim ws s) := by
  induction ws generalizing s with
  | nil => exact hinv
  | cons w ws ih =>
    exact ih (simWriteLine s w.1 w.2) (simWriteLine_preserves_txInv m0 base s w.1 w.2 hinv)

theorem simRewind_exact_all_regimes {Val : Type} (f : Nat → Val → BitVec 128)
    (ws : List (Nat × Val)) (s0 : TransactionalSim Val) (hwf : SimWellFormed s0) :
    RewindExact (fun m => foldHash f m s0.nLines)
      (fun m => (simDeltaDecSim ws (simMark { s0 with mem := m })).mem)
      (fun m => (simRewind { simDeltaDecSim ws (simMark s0) with mem := m }).mem)
      s0.mem := by
  unfold RewindExact
  have hinv0 : TxInv s0.mem s0.undoStack.length (simMark s0) := by
    by_cases hlt : s0.undoStack.length < s0.undoCap
    · right
      have hgate0 : ∀ i, (simMark s0).gateBitmap i = false :=
        (simWellFormed_clearBitsZero s0 hwf).1
      have hcow0 : ∀ i, (simMark s0).cowSavedBitmap i = false :=
        (simWellFormed_clearBitsZero s0 hwf).2
      exact {
        topFrame := ⟨s0.markFrames, by simp [simMark, hlt]⟩
        baseLe := Nat.le_refl _
        rewindEq := by simp [simMark, rewindUndo]
        gateImpliesCow := fun i hi => by rw [hgate0 i] at hi; cases hi
        cowInPopped := fun i hi => by rw [hcow0 i] at hi; cases hi
      }
    · left
      exact ⟨s0.markFrames, by simp [simMark, hlt]⟩
  have hinvEnd := simDeltaDecSim_preserves_txInv s0.mem s0.undoStack.length ws (simMark s0) hinv0
  have hmem : (simRewind { simDeltaDecSim ws (simMark s0) with
      mem := (simDeltaDecSim ws (simMark s0)).mem }).mem = s0.mem := by
    rcases hinvEnd with ⟨rest, hsnap⟩ | hu
    · unfold simRewind; dsimp only; rw [hsnap]
    · rcases hu.topFrame with ⟨rest, hmf⟩
      unfold simRewind; dsimp only; rw [hmf]
      exact hu.rewindEq
  exact ⟨hmem, congrArg (fun m => foldHash f m s0.nLines) hmem⟩

private theorem phiNorm_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (i : Nat) :
    phiNorm phi zeroVal i zeroVal = 0#128 := by
  unfold phiNorm; exact BitVec.xor_self

private theorem foldHash_cold_zero {Val : Type} (phi : Nat → Val → BitVec 128) (zeroVal : Val) (n : Nat) :
    foldHash (phiNorm phi zeroVal) (fun _ => zeroVal) n = 0#128 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold foldHash; rw [ih, phiNorm_zero, BitVec.xor_zero]

private theorem runtimeSimPhiV2_nonDegenerate (i : Nat) (_ : i < canonicalEpoch2Layout.simTotalLines) :
    ∃ v : BitVec 32, phiNorm runtimeSimPhiV2 0#32 i v ≠ 0#128 := by
  refine ⟨1#32, ?_⟩
  unfold phiNorm runtimeSimPhiV2
  have h0 : ((0#32 : BitVec 32).zeroExtend 128 * 0xBF58476D1CE4E5B9#128) = 0#128 := by decide
  have h1 : ((1#32 : BitVec 32).zeroExtend 128 * 0xBF58476D1CE4E5B9#128) = 0xBF58476D1CE4E5B9#128 := by decide
  rw [h0, h1, BitVec.xor_zero]
  rw [BitVec.xor_comm (BitVec.ofNat 128 (i * 0x9E3779B9)) 0xBF58476D1CE4E5B9#128]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  decide

theorem verifiedSimRollbackV2Witness : VerifiedSimRollbackV2 runtimeSimRollbackV2Impl := {
  validateMatches      := fun _ => rfl
  layoutValid          := by decide
  markMatches          := fun _ => rfl
  writeMatches         := fun _ _ _ => rfl
  rewindMatches        := fun _ => rfl
  commitMatches        := fun _ => rfl
  hashMatches          := fun _ => rfl
  deltaDecMatches      := fun _ _ => rfl
  phiNonDegenerate     := runtimeSimPhiV2_nonDegenerate
  simSandboxContained  := by unfold SandboxContained; decide
  undoSandboxContained := by unfold SandboxContained; decide
  snapSandboxContained := by unfold SandboxContained; decide
  coldHashZero         := foldHash_cold_zero runtimeSimPhiV2 0#32 canonicalEpoch2Layout.simTotalLines
  clearBitsZero        := simWellFormed_clearBitsZero
  rewindExactAllRegimes := fun ws s0 hwf =>
    simRewind_exact_all_regimes (phiNorm runtimeSimPhiV2 0#32) ws s0 hwf
  obsHashMatches       := fun _ => rfl
}

end Wrela.Proof.Epoch2.SimRollback
