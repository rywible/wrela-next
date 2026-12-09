/-
Epoch 3 Track C5 Pure-Kernel Proofs (`Wrela.Proof.Epoch3.Netcode`).

Pure-Kernel Tier (zero Mathlib, zero `bv_decide`, zero `Lean.*`, zero `sorry`, zero custom axioms,
checked by `leanchecker-paranoid` + `nanoda_bin`).

Proves ALL obligations of `VerifiedNetcode runtimeNetcodeImpl` over production
`Wrela.Impl.Opt.Netcode.runtimeNetcodeImpl`:
1. Production memory & `tick_sim` WASM validity + `SCRATCH` sandbox disjointness,
2. Exact operational invariant preservation across `deliverPacket`, `stepPeerHead`,
   `advanceConfirmedHorizon`, and `runPeerSchedule` (`RollbackStateConsistent`),
3. Exact duplicate-packet idempotence (`deliver_dup_idemp`),
4. **Universal Online Schedule-Order Rollback Convergence (`online_rollback_converges`)**:
   any two non-equivocating packet-arrival / speculative-rollback schedules reaching confirmed
   `targetTick` produce bit-identical `snap_confirmed` (`confirmedMem`), bit-identical `SIM`
   (`headMem`), and bit-identical 128-bit `SIM_HASH`,
5. Real CYK/BFS/energy/`WTZ3` spell soundness, real 9-GPU + linked `FieldCert` auto-tune
   soundness, and `GenesisObs` determinism!
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch3.Netcode
import Wrela.Impl.Opt.Netcode

namespace Wrela.Proof.Epoch3.Netcode

open Wrela.Spec.Genesis
open Wrela.Spec.GameInvariants
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Spec.Epoch3.Netcode
open Wrela.Impl.Opt.Netcode

-- ============================================================================
-- Section 1: Pure `replayTicks` Splitting & Order-Invariance Lemmas
-- ============================================================================

private theorem replayTicks_split (peerCount : Nat) (log : List PeerInput) :
    ∀ (k1 k2 startTick : Nat) (baseMem : List (BitVec 32)),
      replayTicks baseMem peerCount startTick (k1 + k2) log =
      replayTicks (replayTicks baseMem peerCount startTick k1 log) peerCount (startTick + k1) k2 log
  | 0, k2, startTick, baseMem => by
    simp [replayTicks]
  | k1 + 1, k2, startTick, baseMem => by
    have hAdd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hAdd]
    change replayTicks (canonicalTickSimStep baseMem startTick (canonicalTickInputs peerCount startTick log))
        peerCount (startTick + 1) (k1 + k2) log =
      replayTicks (replayTicks (canonicalTickSimStep baseMem startTick (canonicalTickInputs peerCount startTick log))
        peerCount (startTick + 1) k1 log) peerCount (startTick + (k1 + 1)) k2 log
    have ih := replayTicks_split peerCount log k1 k2 (startTick + 1)
      (canonicalTickSimStep baseMem startTick (canonicalTickInputs peerCount startTick log))
    have hSt : startTick + 1 + k1 = startTick + (k1 + 1) := by omega
    rw [hSt] at ih
    exact ih

private theorem find_eq_some_of_any {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.any p = true → ∃ a, xs.find? p = some a ∧ a ∈ xs ∧ p a = true
  | [], h => by simp at h
  | x :: rest, h => by
    cases hx : p x with
    | true =>
      exact ⟨x, by simp [List.find?, hx], List.mem_cons_self .., hx⟩
    | false =>
      simp only [List.any_cons, hx, Bool.false_or] at h
      rcases find_eq_some_of_any p rest h with ⟨a, hF, hMem, hPa⟩
      exact ⟨a, by simp [List.find?, hx, hF], List.mem_cons_of_mem _ hMem, hPa⟩

private theorem find_some_mem_and_pred {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), xs.find? p = some a → a ∈ xs ∧ p a = true
  | [], _, h => by simp [List.find?] at h
  | x :: rest, a, h => by
    unfold List.find? at h
    cases hx : p x with
    | true =>
      simp only [hx] at h
      cases h
      exact ⟨List.mem_cons_self .., hx⟩
    | false =>
      simp only [hx] at h
      have ⟨hMem, hPa⟩ := find_some_mem_and_pred p rest a h
      exact ⟨List.mem_cons_of_mem _ hMem, hPa⟩

private theorem nonEquivocating_eq {log : List PeerInput} (hNE : nonEquivocating log = true)
    {p1 p2 : PeerInput} (h1 : p1 ∈ log) (h2 : p2 ∈ log)
    (hTick : p1.tick = p2.tick) (hPeer : p1.peerId = p2.peerId) :
    p1.actionWord = p2.actionWord ∧ p1.authTag = p2.authTag := by
  unfold nonEquivocating at hNE
  rw [List.all_eq_true] at hNE
  have hOuter := hNE p1 h1
  rw [List.all_eq_true] at hOuter
  have hInner := hOuter p2 h2
  simp only [hTick, hPeer, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
             Bool.and_eq_true, beq_iff_eq] at hInner
  exact hInner

private theorem lookupPeerAction_congr {logA logB : List PeerInput}
    (hNE : nonEquivocating (logA ++ logB) = true) (tick peerId : Nat)
    (hA : hasPeerPacket logA tick peerId = true)
    (hB : hasPeerPacket logB tick peerId = true) :
    lookupPeerAction logA tick peerId = lookupPeerAction logB tick peerId := by
  unfold hasPeerPacket at hA hB
  rcases find_eq_some_of_any _ logA hA with ⟨p1, hF1, hMem1, hPred1⟩
  rcases find_eq_some_of_any _ logB hB with ⟨p2, hF2, hMem2, hPred2⟩
  unfold lookupPeerAction
  rw [hF1, hF2]
  simp only [Bool.and_eq_true, beq_iff_eq] at hPred1 hPred2
  have hEq := nonEquivocating_eq hNE (List.mem_append_left logB hMem1) (List.mem_append_right logA hMem2)
    (by omega) (by omega)
  exact hEq.1

private theorem canonicalTickInputs_congr {logA logB : List PeerInput}
    (hNE : nonEquivocating (logA ++ logB) = true) (peerCount tick : Nat)
    (hA : tickAllPeersConfirmed peerCount tick logA = true)
    (hB : tickAllPeersConfirmed peerCount tick logB = true) :
    canonicalTickInputs peerCount tick logA = canonicalTickInputs peerCount tick logB := by
  unfold tickAllPeersConfirmed at hA hB
  simp only [Bool.and_eq_true, List.all_eq_true] at hA hB
  unfold canonicalTickInputs
  apply List.map_congr_left
  intro p hp
  exact lookupPeerAction_congr hNE tick p (hA.2 p hp) (hB.2 p hp)

private theorem replayTicks_congr_confirmed {logA logB : List PeerInput}
    (hNE : nonEquivocating (logA ++ logB) = true) (peerCount : Nat) :
    ∀ (k startTick : Nat) (baseMem : List (BitVec 32)),
      (∀ t, startTick ≤ t → t < startTick + k →
        tickAllPeersConfirmed peerCount t logA = true ∧ tickAllPeersConfirmed peerCount t logB = true) →
      replayTicks baseMem peerCount startTick k logA =
      replayTicks baseMem peerCount startTick k logB
  | 0, _, _, _ => rfl
  | k + 1, startTick, baseMem, hConf => by
    unfold replayTicks
    have ⟨hCA, hCB⟩ := hConf startTick (Nat.le_refl _) (by omega)
    rw [canonicalTickInputs_congr hNE peerCount startTick hCA hCB]
    apply replayTicks_congr_confirmed hNE peerCount k (startTick + 1)
    intro t hLo hHi
    exact hConf t (by omega) (by omega)

private theorem lookupPeerAction_cons_of_ne_tick (pkt : PeerInput) (log : List PeerInput)
    (tick peerId : Nat) (hNe : pkt.tick ≠ tick) :
    lookupPeerAction (pkt :: log) tick peerId = lookupPeerAction log tick peerId := by
  unfold lookupPeerAction
  have hb : (pkt.tick == tick) = false := beq_false_of_ne hNe
  simp only [List.find?, hb, Bool.false_and]

private theorem canonicalTickInputs_cons_of_ne_tick (pkt : PeerInput) (log : List PeerInput)
    (peerCount tick : Nat) (hNe : pkt.tick ≠ tick) :
    canonicalTickInputs peerCount tick (pkt :: log) = canonicalTickInputs peerCount tick log := by
  unfold canonicalTickInputs
  apply List.map_congr_left
  intro p _
  exact lookupPeerAction_cons_of_ne_tick pkt log tick p hNe

private theorem replayTicks_cons_of_ge (pkt : PeerInput) (log : List PeerInput) (peerCount : Nat) :
    ∀ (k startTick : Nat) (baseMem : List (BitVec 32)),
      startTick + k ≤ pkt.tick →
      replayTicks baseMem peerCount startTick k (pkt :: log) =
      replayTicks baseMem peerCount startTick k log
  | 0, _, _, _ => rfl
  | k + 1, startTick, baseMem, hLe => by
    unfold replayTicks
    rw [canonicalTickInputs_cons_of_ne_tick pkt log peerCount startTick (by omega)]
    exact replayTicks_cons_of_ge pkt log peerCount k (startTick + 1) _ (by omega)

private theorem allTicksConfirmedThrough_cons (peerCount k : Nat) (pkt : PeerInput) (log : List PeerInput)
    (h : allTicksConfirmedThrough peerCount k log = true) :
    allTicksConfirmedThrough peerCount k (pkt :: log) = true := by
  unfold allTicksConfirmedThrough tickAllPeersConfirmed hasPeerPacket at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro t ht
  have hT := h t ht
  simp only [Bool.and_eq_true, List.all_eq_true] at hT ⊢
  refine ⟨hT.1, fun p hp => ?_⟩
  simp only [List.any_cons, hT.2 p hp, Bool.or_true]

private theorem allTicksConfirmedThrough_succ (peerCount k : Nat) (log : List PeerInput)
    (hPrev : allTicksConfirmedThrough peerCount k log = true)
    (hNow : tickAllPeersConfirmed peerCount k log = true) :
    allTicksConfirmedThrough peerCount (k + 1) log = true := by
  unfold allTicksConfirmedThrough at hPrev ⊢
  rw [List.range_succ, List.all_append, hPrev, List.all_cons, hNow, List.all_nil]
  rfl

-- ============================================================================
-- Section 2: Operational Invariant Preservation (`advance`, `deliver`, `stepHead`, `runPeerSchedule`)
-- ============================================================================

private theorem canonicalTickSimStep_length (mem : List (BitVec 32)) (tick : Nat) (inputs : List (BitVec 32)) :
    (canonicalTickSimStep mem tick inputs).length = mem.length := by
  unfold canonicalTickSimStep
  simp

private theorem replayTicks_length (peerCount : Nat) (log : List PeerInput) :
    ∀ (k startTick : Nat) (baseMem : List (BitVec 32)),
      (replayTicks baseMem peerCount startTick k log).length = baseMem.length
  | 0, _, _ => rfl
  | k + 1, startTick, baseMem => by
    unfold replayTicks
    rw [replayTicks_length peerCount log k (startTick + 1), canonicalTickSimStep_length]

private theorem advanceConfirmedHorizon_preserves (initMem : List (BitVec 32)) :
    ∀ (fuel : Nat) (st : RollbackPeerState),
      RollbackStateConsistent initMem st →
      RollbackStateConsistent initMem (advanceConfirmedHorizon fuel st)
  | 0, _, h => h
  | fuel + 1, st, h => by
    unfold advanceConfirmedHorizon
    by_cases hCond : (decide (st.confirmedTick < st.headTick) && tickAllPeersConfirmed st.peerCount st.confirmedTick st.inputLog) = true
    · simp only [hCond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      rcases hCond with ⟨hLt, hAllConf⟩
      rcases h with ⟨hWf, hConfAll, hConfMem, hHeadMem⟩
      apply advanceConfirmedHorizon_preserves initMem fuel
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `wf` preserved when incrementing `confirmedTick` by 1 (`confirmedTick < headTick`)
        unfold RollbackPeerState.wf at hWf ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hWf ⊢
        rcases hWf with ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hLe⟩, hDiff⟩, hNe⟩, hLen⟩, hNE⟩, hPkts⟩
        have hNewLen : (canonicalTickSimStep st.confirmedMem st.confirmedTick
            (canonicalTickInputs st.peerCount st.confirmedTick st.inputLog)).length = st.confirmedMem.length :=
          canonicalTickSimStep_length _ _ _
        refine ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, by omega⟩, by omega⟩, ?_⟩, ?_⟩, hNE⟩, ?_⟩
        · cases hCm : canonicalTickSimStep st.confirmedMem st.confirmedTick
              (canonicalTickInputs st.peerCount st.confirmedTick st.inputLog) with
          | nil =>
            rw [hCm] at hNewLen
            cases hOld : st.confirmedMem with
            | nil => rw [hOld] at hNe; cases hNe
            | cons _ _ => rw [hOld] at hNewLen; cases hNewLen
          | cons _ _ => rfl
        · rw [hNewLen]; exact hLen
        · intro p hp
          have hP := hPkts p hp
          exact ⟨⟨hP.1.1, hP.1.2⟩, by omega⟩
      · exact allTicksConfirmedThrough_succ st.peerCount st.confirmedTick st.inputLog hConfAll hAllConf
      · dsimp only
        rw [hConfMem]
        have hSp := replayTicks_split st.peerCount st.inputLog st.confirmedTick 1 0 initMem
        simp only [Nat.zero_add] at hSp
        rw [hSp]
        rfl
      · exact hHeadMem
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact h

private theorem nonEquivocating_cons_of_no_conflict {log : List PeerInput} {pkt : PeerInput}
    (hNE : nonEquivocating log = true)
    (hNone : log.find? (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) = none) :
    nonEquivocating (pkt :: log) = true := by
  have hNotSame : ∀ q ∈ log, (q.tick == pkt.tick && q.peerId == pkt.peerId) = false := by
    intro q hq
    cases hEq : (q.tick == pkt.tick && q.peerId == pkt.peerId) with
    | false => rfl
    | true =>
      have hAny : log.any (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) = true :=
        List.any_eq_true.mpr ⟨q, hq, hEq⟩
      rcases find_eq_some_of_any _ log hAny with ⟨a, hF, _, _⟩
      rw [hF] at hNone; cases hNone
  unfold nonEquivocating at hNE ⊢
  rw [List.all_eq_true] at hNE ⊢
  intro p1 hp1
  rw [List.all_eq_true]
  intro p2 hp2
  simp only [List.mem_cons] at hp1 hp2
  rcases hp1 with rfl | h1 <;> rcases hp2 with rfl | h2
  · simp
  · have hF := hNotSame p2 h2
    by_cases hT : p1.tick = p2.tick ∧ p1.peerId = p2.peerId
    · simp only [hT.1, hT.2, beq_self_eq_true, Bool.and_self] at hF; cases hF
    · cases hEq : (p1.tick == p2.tick && p1.peerId == p2.peerId) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
        exact absurd hEq hT
  · have hF := hNotSame p1 h1
    simp only [hF, Bool.not_false, Bool.true_or]
  · have hO := hNE p1 h1
    rw [List.all_eq_true] at hO
    exact hO p2 h2

private theorem deliverPacket_preserves (initMem : List (BitVec 32)) (st : RollbackPeerState)
    (pkt : PeerInput) (st' : RollbackPeerState)
    (hCons : RollbackStateConsistent initMem st)
    (hDel : deliverPacket st pkt = some st') :
    RollbackStateConsistent initMem st' := by
  unfold deliverPacket at hDel
  split at hDel
  · cases hDel
  · rename_i hGuardFalse
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hGuardFalse
    rcases hGuardFalse with ⟨⟨⟨hWf, hPeerLt⟩, hAuthNe⟩, hTickRing⟩
    cases hFind : st.inputLog.find? (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) with
    | some old =>
      simp only [hFind] at hDel
      split at hDel
      · cases hDel; exact hCons
      · cases hDel
    | none =>
      simp only [hFind] at hDel
      split at hDel
      · cases hDel
      · rename_i hNotOld
        cases hDel
        apply advanceConfirmedHorizon_preserves initMem
        rcases hCons with ⟨_, hConfAll, hConfMem, hHeadMem⟩
        have hPktGeConf : st.confirmedTick ≤ pkt.tick := by omega
        have hNE' : nonEquivocating (pkt :: st.inputLog) = true := by
          unfold RollbackPeerState.wf at hWf
          simp only [Bool.and_eq_true] at hWf
          exact nonEquivocating_cons_of_no_conflict hWf.1.2 hFind
        have hConfMem' : st.confirmedMem = replayTicks initMem st.peerCount 0 st.confirmedTick (pkt :: st.inputLog) := by
          rw [hConfMem]
          exact (replayTicks_cons_of_ge pkt st.inputLog st.peerCount st.confirmedTick 0 initMem (by omega)).symm
        have hHeadMem' : (if pkt.tick < st.headTick then
            replayTicks st.confirmedMem st.peerCount st.confirmedTick (st.headTick - st.confirmedTick) (pkt :: st.inputLog)
          else st.headMem) = replayTicks initMem st.peerCount 0 st.headTick (pkt :: st.inputLog) := by
          by_cases hLtH : pkt.tick < st.headTick
          · simp only [hLtH, ↓reduceIte]
            rw [hConfMem']
            have hAdd : st.confirmedTick + (st.headTick - st.confirmedTick) = st.headTick := by
              unfold RollbackPeerState.wf at hWf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hWf
              omega
            have hSp := replayTicks_split st.peerCount (pkt :: st.inputLog) st.confirmedTick (st.headTick - st.confirmedTick) 0 initMem
            simp only [Nat.zero_add, hAdd] at hSp
            exact hSp.symm
          · simp only [hLtH, ↓reduceIte]
            rw [hHeadMem]
            exact (replayTicks_cons_of_ge pkt st.inputLog st.peerCount st.headTick 0 initMem (by omega)).symm
        refine ⟨?_, allTicksConfirmedThrough_cons _ _ _ _ hConfAll, hConfMem', hHeadMem'⟩
        · unfold RollbackPeerState.wf at hWf ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hWf ⊢
          rcases hWf with ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hLe⟩, hDiff⟩, hNe⟩, hLen⟩, _⟩, hPkts⟩
          refine ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hLe⟩, hDiff⟩, hNe⟩, ?_⟩, hNE'⟩, ?_⟩
          · by_cases hLtH : pkt.tick < st.headTick
            · simp only [hLtH, ↓reduceIte]
              rw [replayTicks_length]
            · simp only [hLtH, ↓reduceIte]; exact hLen
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hOld
            · refine ⟨⟨by omega, ?_⟩, by omega⟩
              cases hA : (p.authTag != 0#64) with
              | true => rfl
              | false =>
                have hEqZ : p.authTag = 0#64 := by
                  unfold bne at hA
                  simp only [Bool.not_eq_false', beq_iff_eq] at hA
                  exact hA
                exact absurd (beq_iff_eq.mpr hEqZ) hAuthNe
            · exact hPkts p hOld

private theorem stepPeerHead_preserves (initMem : List (BitVec 32)) (st st' : RollbackPeerState)
    (hCons : RollbackStateConsistent initMem st)
    (hStep : stepPeerHead st = some st') :
    RollbackStateConsistent initMem st' := by
  unfold stepPeerHead at hStep
  split at hStep
  · cases hStep
  · dsimp only at hStep
    generalize hAdvDef : advanceConfirmedHorizon (st.headTick - st.confirmedTick + 1) st = stAdv at hStep
    have hAdvCons : RollbackStateConsistent initMem stAdv := by
      rw [← hAdvDef]
      exact advanceConfirmedHorizon_preserves initMem _ st hCons
    split at hStep
    · cases hStep
    · rename_i _ hDepthLt
      cases hStep
      apply advanceConfirmedHorizon_preserves initMem
      rcases hAdvCons with ⟨hWf, hConfAll, hConfMem, hHeadMem⟩
      refine ⟨?_, hConfAll, hConfMem, ?_⟩
      · unfold RollbackPeerState.wf at hWf ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hWf ⊢
        rcases hWf with ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hLe⟩, _⟩, hNe⟩, hLen⟩, hNE⟩, hPkts⟩
        refine ⟨⟨⟨⟨⟨⟨⟨hP1, hP2⟩, by omega⟩, by omega⟩, hNe⟩, ?_⟩, hNE⟩, hPkts⟩
        rw [canonicalTickSimStep_length]; exact hLen
      · dsimp only
        rw [hHeadMem]
        have hSp := replayTicks_split stAdv.peerCount stAdv.inputLog stAdv.headTick 1 0 initMem
        simp only [Nat.zero_add] at hSp
        rw [hSp]
        rfl

private theorem deliverPacket_dup_idempotent (st : RollbackPeerState) (pkt : PeerInput)
    (hWf : st.wf = true) (hMem : pkt ∈ st.inputLog) :
    deliverPacket st pkt = some st := by
  have hWfCopy := hWf
  unfold RollbackPeerState.wf at hWfCopy
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hWfCopy
  rcases hWfCopy with ⟨⟨_, hNE⟩, hPkts⟩
  have hP := hPkts pkt hMem
  simp only [bne_iff_ne] at hP
  rcases hP with ⟨⟨hPeerLt, hAuthNe⟩, hTickLt⟩
  have hAny : st.inputLog.any (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) = true :=
    List.any_eq_true.mpr ⟨pkt, hMem, by simp⟩
  rcases find_eq_some_of_any _ st.inputLog hAny with ⟨old, hFind, hOldMem, hOldPred⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hOldPred
  have hEq := nonEquivocating_eq hNE hOldMem hMem hOldPred.1 hOldPred.2
  unfold deliverPacket
  have hNotBad : (!st.wf || decide (pkt.peerId ≥ st.peerCount) || (pkt.authTag == 0#64) ||
      decide (pkt.tick ≥ st.confirmedTick + netcodeMaxInputRingTicks)) = false := by
    have hAuthEq : (pkt.authTag == 0#64) = false := beq_false_of_ne hAuthNe
    have hG1 : decide (pkt.peerId ≥ st.peerCount) = false := decide_eq_false (by omega)
    have hG2 : decide (pkt.tick ≥ st.confirmedTick + netcodeMaxInputRingTicks) = false := decide_eq_false (by omega)
    simp [hWf, hG1, hAuthEq, hG2]
  simp only [hNotBad, Bool.false_eq_true, ↓reduceIte, hFind, hEq.1, hEq.2, beq_self_eq_true, Bool.and_self]

private theorem runPeerSchedule_finish_consistent (initMem : List (BitVec 32)) (targetTick : Nat) :
    ∀ (rem : Nat) (cur res : RollbackPeerState),
      RollbackStateConsistent initMem cur →
      runPeerSchedule.go.finish targetTick rem cur = some res →
      RollbackStateConsistent initMem res
  | 0, cur, res, hCons, hFin => by
    unfold runPeerSchedule.go.finish at hFin
    cases hFin
    exact advanceConfirmedHorizon_preserves initMem _ cur hCons
  | k + 1, cur, res, hCons, hFin => by
    unfold runPeerSchedule.go.finish at hFin
    split at hFin
    · cases hSt : stepPeerHead cur with
      | none => simp [hSt] at hFin
      | some nxt =>
        simp only [hSt] at hFin
        exact runPeerSchedule_finish_consistent initMem targetTick k nxt res
          (stepPeerHead_preserves initMem cur nxt hCons hSt) hFin
    · cases hFin
      exact advanceConfirmedHorizon_preserves initMem _ cur hCons

private theorem runPeerSchedule_go_consistent (initMem : List (BitVec 32)) (targetTick : Nat) :
    ∀ (sched : List (Option PeerInput)) (cur res : RollbackPeerState),
      RollbackStateConsistent initMem cur →
      runPeerSchedule.go targetTick cur sched = some res →
      RollbackStateConsistent initMem res
  | [], cur, res, hCons, hGo => by
    unfold runPeerSchedule.go at hGo
    exact runPeerSchedule_finish_consistent initMem targetTick (targetTick + 1) cur res hCons hGo
  | some pkt :: rest, cur, res, hCons, hGo => by
    unfold runPeerSchedule.go at hGo
    cases hD : deliverPacket cur pkt with
    | none => simp [hD] at hGo
    | some nxt =>
      simp only [hD] at hGo
      exact runPeerSchedule_go_consistent initMem targetTick rest nxt res
        (deliverPacket_preserves initMem cur pkt nxt hCons hD) hGo
  | none :: rest, cur, res, hCons, hGo => by
    unfold runPeerSchedule.go at hGo
    split at hGo
    · cases hS : stepPeerHead cur with
      | none => simp [hS] at hGo
      | some nxt =>
        simp only [hS] at hGo
        exact runPeerSchedule_go_consistent initMem targetTick rest nxt res
          (stepPeerHead_preserves initMem cur nxt hCons hS) hGo
    · exact runPeerSchedule_go_consistent initMem targetTick rest cur res hCons hGo

private theorem runPeerSchedule_peerCount_eq (targetTick : Nat) :
    ∀ (sched : List (Option PeerInput)) (cur res : RollbackPeerState),
      runPeerSchedule.go targetTick cur sched = some res →
      res.peerCount = cur.peerCount := by
  have hAdvPc : ∀ fuel (s : RollbackPeerState), (advanceConfirmedHorizon fuel s).peerCount = s.peerCount := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ f ih =>
      intro s
      unfold advanceConfirmedHorizon
      split
      · exact ih _
      · rfl
  have hDelPc : ∀ s pkt nxt, deliverPacket s pkt = some nxt → nxt.peerCount = s.peerCount := by
    intro s pkt nxt hD
    unfold deliverPacket at hD
    split at hD
    · cases hD
    · cases hF : s.inputLog.find? (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) with
      | some _ =>
        simp only [hF] at hD
        split at hD
        · cases hD; rfl
        · cases hD
      | none =>
        simp only [hF] at hD
        split at hD
        · cases hD
        · cases hD; exact hAdvPc _ _
  have hStepPc : ∀ s nxt, stepPeerHead s = some nxt → nxt.peerCount = s.peerCount := by
    intro s nxt hS
    unfold stepPeerHead at hS
    split at hS
    · cases hS
    · dsimp only at hS
      split at hS
      · cases hS
      · cases hS; rw [hAdvPc]; exact hAdvPc _ _
  have hFinPc : ∀ rem cur res, runPeerSchedule.go.finish targetTick rem cur = some res → res.peerCount = cur.peerCount := by
    intro rem
    induction rem with
    | zero =>
      intro cur res hF
      unfold runPeerSchedule.go.finish at hF
      cases hF; exact hAdvPc _ _
    | succ k ih =>
      intro cur res hF
      unfold runPeerSchedule.go.finish at hF
      split at hF
      · cases hS : stepPeerHead cur with
        | none => simp [hS] at hF
        | some nxt =>
          simp only [hS] at hF
          rw [ih nxt res hF, hStepPc cur nxt hS]
      · cases hF; exact hAdvPc _ _
  intro sched
  induction sched with
  | nil =>
    intro cur res hG
    unfold runPeerSchedule.go at hG
    exact hFinPc _ cur res hG
  | cons ev rest ih =>
    intro cur res hG
    cases ev with
    | some pkt =>
      unfold runPeerSchedule.go at hG
      cases hD : deliverPacket cur pkt with
      | none => simp [hD] at hG
      | some nxt =>
        simp only [hD] at hG
        rw [ih nxt res hG, hDelPc cur pkt nxt hD]
    | none =>
      unfold runPeerSchedule.go at hG
      split at hG
      · cases hS : stepPeerHead cur with
        | none => simp [hS] at hG
        | some nxt =>
          simp only [hS] at hG
          rw [ih nxt res hG, hStepPc cur nxt hS]
      · exact ih cur res hG

private theorem runPeerSchedule_consistent (peerCount targetTick : Nat) (initMem : List (BitVec 32))
    (sched : List (Option PeerInput)) (st : RollbackPeerState)
    (hRun : runPeerSchedule peerCount targetTick initMem sched = some st) :
    RollbackStateConsistent initMem st ∧ st.peerCount = peerCount := by
  unfold runPeerSchedule at hRun
  split at hRun
  · cases hRun
  · rename_i hBad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBad
    rcases hBad with ⟨⟨⟨hNe0, hLeMax⟩, hMemNe⟩, _⟩
    have hInitCons : RollbackStateConsistent initMem (initRollbackPeer peerCount initMem) := by
      refine ⟨?_, rfl, rfl, rfl⟩
      unfold RollbackPeerState.wf initRollbackPeer
      have hNotEmpty : (!initMem.isEmpty) = true := by
        cases hM : initMem with
        | nil => simp [hM] at hMemNe
        | cons _ _ => rfl
      simp [nonEquivocating, hNotEmpty]
      omega
    exact ⟨runPeerSchedule_go_consistent initMem targetTick sched _ st hInitCons hRun,
           runPeerSchedule_peerCount_eq targetTick sched _ st hRun⟩

/-- **Universal Online Schedule-Order Rollback Convergence Theorem:**
    Proves that ANY two arrival/speculation schedules `schedA`, `schedB` whose `runPeerSchedule`
    reaches confirmed `targetTick` with non-equivocating combined logs produce bit-identical
    `snap_confirmed` (`confirmedMem`), bit-identical `SIM` (`headMem`), and bit-identical 128-bit
    `SIM_HASH`! -/
theorem online_rollback_converges_sound (peerCount targetTick : Nat) (initMem : List (BitVec 32))
    (schedA schedB : List (Option PeerInput)) (stA stB : RollbackPeerState)
    (hA : runPeerSchedule peerCount targetTick initMem schedA = some stA)
    (hB : runPeerSchedule peerCount targetTick initMem schedB = some stB)
    (hNE : nonEquivocating (stA.inputLog ++ stB.inputLog) = true)
    (hCA : stA.confirmedTick = targetTick) (hCB : stB.confirmedTick = targetTick)
    (hHA : stA.headTick = targetTick) (hHB : stB.headTick = targetTick) :
    stA.confirmedMem = stB.confirmedMem ∧
    stA.headMem = stB.headMem ∧
    computeSimImageHash stA.headMem = computeSimImageHash stB.headMem := by
  rcases runPeerSchedule_consistent peerCount targetTick initMem schedA stA hA with ⟨⟨_, hAllA, hCmA, hHmA⟩, hPcA⟩
  rcases runPeerSchedule_consistent peerCount targetTick initMem schedB stB hB with ⟨⟨_, hAllB, hCmB, hHmB⟩, hPcB⟩
  rw [hPcA, hCA] at hAllA hCmA
  rw [hPcB, hCB] at hAllB hCmB
  rw [hPcA, hHA] at hHmA
  rw [hPcB, hHB] at hHmB
  unfold allTicksConfirmedThrough at hAllA hAllB
  rw [List.all_eq_true] at hAllA hAllB
  have hRepEq : replayTicks initMem peerCount 0 targetTick stA.inputLog =
                replayTicks initMem peerCount 0 targetTick stB.inputLog := by
    apply replayTicks_congr_confirmed hNE peerCount targetTick 0 initMem
    intro t _ hLt
    have hMem : t ∈ List.range targetTick := List.mem_range.mpr (by omega)
    exact ⟨hAllA t hMem, hAllB t hMem⟩
  rw [hCmA, hCmB, hHmA, hHmB, hRepEq]
  exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Main Production Contract Theorem (`VerifiedNetcode`)
-- ============================================================================

/-- **Main Track C5 Theorem:** Production `runtimeNetcodeImpl` satisfies ALL obligations of
    `VerifiedNetcode` with zero `sorry` and zero custom axioms! -/
theorem verified_netcode_runtime : VerifiedNetcode runtimeNetcodeImpl where
  mem_cfg_matches := fun _ => rfl
  prod_mem_valid := by decide
  mem_sandbox_disjoint := fun cfg h => by
    unfold runtimeNetcodeImpl NetcodeMemoryConfig.valid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLay, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hLo⟩, hHi⟩, hSnap⟩, _⟩
    refine ⟨hLo, hHi, hSnap, ?_⟩
    cases hL : cfg.layout with
    | mk mp stl ueb sb urb urby snb =>
      rw [hL] at hLay
      change (mp == 64 && (stl == 4096 && (ueb == 68 && (sb == 0x040000 && (urb == 0x080000 && (urby == 557056 && snb == 0x140000)))))) = true at hLay
      simp only [Bool.and_eq_true, beq_iff_eq] at hLay
      rcases hLay with ⟨_, hStl, _, hSb, hUrb, _, _⟩
      unfold Wrela.Spec.Epoch2.SimRollback.RegionLayout.simBytes
      dsimp only
      rw [hStl, hSb, hUrb]
      decide
  tick_wasm_matches := fun _ => rfl
  prod_wasm_valid := by decide
  deliver_matches := fun _ _ => rfl
  step_head_matches := fun _ => rfl
  conv_matches := fun _ _ _ _ _ => rfl
  deliver_preserves := fun initMem st pkt st' hC hD =>
    deliverPacket_preserves initMem st pkt st' hC hD
  step_head_preserves := fun initMem st st' hC hS =>
    stepPeerHead_preserves initMem st st' hC hS
  deliver_dup_idemp := fun st pkt hW hM =>
    deliverPacket_dup_idempotent st pkt hW hM
  online_rollback_converges := online_rollback_converges_sound
  spell_matches := fun _ => rfl
  spell_sound := fun sub h => by
    unfold runtimeNetcodeImpl checkWtz3SpellPolicy at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL1, hL2⟩, _⟩, hCyk⟩, hEPos⟩, hELe⟩, hECap⟩, hH1⟩, hH2⟩, hStrike⟩, hCnt⟩, hTape⟩, hKeys⟩, hComp⟩, hT1⟩, hT2⟩
    exact ⟨hL1, hL2, hCyk, hEPos, hELe, hECap, hH1, hH2, hStrike, hCnt, hTape, hKeys, hComp, hT1, hT2⟩
  autotune_matches := fun _ => rfl
  autotune_sound := fun cand h => by
    unfold runtimeNetcodeImpl checkAutoTuneCandidate at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hNon, ⟨hRw, hCov⟩⟩, hFld⟩, ⟨⟨hMdt, hT1⟩, hT2⟩⟩, ⟨⟨⟨hLen, hNoDup⟩, hAllReq⟩, hAllGpu⟩⟩, hPar⟩
    simp only [Bool.not_eq_true'] at hNon
    rcases hNon with ⟨⟨⟨⟨⟨hSid, _⟩, hNe⟩, _⟩, _⟩, _⟩
    refine ⟨hSid, hNe, hRw, hCov, ?_, hMdt, hT1, hT2, ?_, hNoDup, ?_, ?_, ?_⟩
    · cases hEx : rvsdgToFluxDomainExpr? cand.afterNode with
      | none => rw [hEx] at hFld; cases hFld
      | some fe => rw [hEx] at hFld; exact ⟨fe, rfl, hFld⟩
    · simp only [List.length_map] at hLen; exact hLen
    · rw [List.all_eq_true] at hAllReq; exact hAllReq
    · rw [List.all_eq_true] at hAllGpu
      intro g hg
      have hG := hAllGpu g hg
      unfold checkGpuNoRegression at hG
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
      exact ⟨hG.1.1.2, hG.1.2, hG.2⟩
    · cases hM4 : cand.gpuCosts.find? (fun g => g.gpuId == "m4_air") with
      | none => simp [hM4] at hPar
      | some m4 =>
        cases hRd : cand.gpuCosts.find? (fun g => g.gpuId == "amd_rdna2_handheld") with
        | none => simp [hM4, hRd] at hPar
        | some rdna =>
          simp only [hM4, hRd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hPar
          exact ⟨m4, rdna, rfl, rfl, hPar.1.1, hPar.1.2, hPar.2⟩
  obs_det := fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

end Wrela.Proof.Epoch3.Netcode
