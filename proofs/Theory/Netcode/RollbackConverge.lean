/-
Leaf Mathlib Rollback Convergence Theory (`Theory.Netcode.RollbackConverge`).

Proves with zero `sorry` and zero custom axioms:
1. `confirmed_horizon_abstract_convergence`: for any deterministic state transition
   `step : S → Nat → (Fin N → A) → S`, any hash `H : S → K`, identical initial states
   `s0`, and any two non-equivocating packet histories delivering identical confirmed inputs
   for all `(t, p) ∈ [0..T) × Fin N`, both peers compute identical state `S` and identical hash `K`.
2. `spec_lookupPeerAction_perm`: under `List.Perm logA logB` and `nonEquivocating logA = true`,
   `Wrela.Spec.Epoch3.Netcode.lookupPeerAction logA t p = lookupPeerAction logB t p` for ALL `(t, p)`.
3. `spec_replayTicks_perm_converges`: for ANY `List.Perm logA logB` of a non-equivocating log,
   `replayTicks initMem N t0 k logA = replayTicks initMem N t0 k logB` AND bit-identical 128-bit
   `computeSimImageHash` regardless of packet arrival permutation!
4. `spec_confirmed_horizon_rewind_exact`: rolling back to `snap_confirmed` at `tConf ≤ tHead` and
   replaying `tHead - tConf` ticks equals full canonical replay from tick `0` to `tHead` AND
   produces bit-identical 128-bit `SIM_HASH`!
-/

import Wrela.Spec.Epoch3.Netcode

namespace Theory.Netcode.RollbackConverge

open Wrela.Spec.Epoch3.Netcode

/-- Abstract deterministic `T`-tick replay over arbitrary state `S` and canonical `Fin N → A` inputs. -/
def abstractReplay {S A : Type} {N : Nat} (step : S → Nat → (Fin N → A) → S) (s0 : S)
    (t0 : Nat) : Nat → (Nat → Fin N → A) → S
  | 0, _ => s0
  | k + 1, inputs =>
    abstractReplay step (step s0 t0 (inputs t0)) (t0 + 1) k inputs

/-- **Abstract Confirmed-Horizon Rollback Convergence:**
    Identical initial state + identical confirmed canonical inputs over `[t0 .. t0 + k)` implies
    identical final state AND identical hash `H` for any deterministic `step` and `H`! -/
theorem confirmed_horizon_abstract_convergence {S A K : Type} {N : Nat}
    (step : S → Nat → (Fin N → A) → S) (H : S → K)
    (s0 : S) (inA inB : Nat → Fin N → A) :
    ∀ (k t0 : Nat),
      (∀ t, t0 ≤ t → t < t0 + k → ∀ p : Fin N, inA t p = inB t p) →
      abstractReplay step s0 t0 k inA = abstractReplay step s0 t0 k inB ∧
      H (abstractReplay step s0 t0 k inA) = H (abstractReplay step s0 t0 k inB)
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, t0, hAgree => by
    have hTick : inA t0 = inB t0 := funext fun p => hAgree t0 (Nat.le_refl _) (by omega) p
    unfold abstractReplay
    rw [hTick]
    exact confirmed_horizon_abstract_convergence step H (step s0 t0 (inB t0)) inA inB k (t0 + 1)
      (fun t hLo hHi p => hAgree t (by omega) (by omega) p)

private theorem find_eq_some_of_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ xs → p x = true →
      ∃ a, xs.find? p = some a ∧ a ∈ xs ∧ p a = true
  | [], _, hMem, _ => by cases hMem
  | y :: rest, x, hMem, hPx => by
    cases hy : p y with
    | true => exact ⟨y, by simp [List.find?, hy], List.mem_cons_self .., hy⟩
    | false =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hRest
      · rw [hPx] at hy; cases hy
      · rcases find_eq_some_of_mem p rest hRest hPx with ⟨a, hF, hM, hPa⟩
        exact ⟨a, by simp [List.find?, hy, hF], List.mem_cons_of_mem _ hM, hPa⟩

private theorem find_some_spec {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {a : α}, xs.find? p = some a → a ∈ xs ∧ p a = true
  | [], _, h => by simp [List.find?] at h
  | y :: rest, a, h => by
    unfold List.find? at h
    cases hy : p y with
    | true =>
      simp only [hy] at h
      cases h
      exact ⟨List.mem_cons_self .., hy⟩
    | false =>
      simp only [hy] at h
      have ⟨hM, hP⟩ := find_some_spec p rest h
      exact ⟨List.mem_cons_of_mem _ hM, hP⟩

/-- **Permutation Invariance of `Wrela.Spec.Epoch3.Netcode.lookupPeerAction`:**
    Under ANY packet arrival permutation `List.Perm logA logB` of a non-equivocating packet log,
    every `(tick, peerId)` resolves to the exact same bit-exact `actionWord`! -/
theorem spec_lookupPeerAction_perm {logA logB : List PeerInput}
    (hPerm : List.Perm logA logB) (hNE : nonEquivocating logA = true) (tick peerId : Nat) :
    lookupPeerAction logA tick peerId = lookupPeerAction logB tick peerId := by
  unfold lookupPeerAction
  cases hFA : logA.find? (fun p => p.tick == tick && p.peerId == peerId) with
  | none =>
    cases hFB : logB.find? (fun p => p.tick == tick && p.peerId == peerId) with
    | none => rfl
    | some pB =>
      have ⟨hMemB, hPredB⟩ := find_some_spec (fun p => p.tick == tick && p.peerId == peerId) logB hFB
      have hMemA : pB ∈ logA := hPerm.mem_iff.mpr hMemB
      rcases find_eq_some_of_mem (fun p => p.tick == tick && p.peerId == peerId) logA hMemA hPredB with ⟨a, hF, _, _⟩
      rw [hF] at hFA; cases hFA
  | some pA =>
    have ⟨hMemA, hPredA⟩ := find_some_spec (fun p => p.tick == tick && p.peerId == peerId) logA hFA
    have hMemB : pA ∈ logB := hPerm.mem_iff.mp hMemA
    rcases find_eq_some_of_mem (fun p => p.tick == tick && p.peerId == peerId) logB hMemB hPredA with ⟨pB, hFB, hMemB', hPredB⟩
    rw [hFB]
    have hMemA' : pB ∈ logA := hPerm.mem_iff.mpr hMemB'
    unfold nonEquivocating at hNE
    rw [List.all_eq_true] at hNE
    have hO := hNE pA hMemA
    rw [List.all_eq_true] at hO
    have hI := hO pB hMemA'
    simp only [Bool.and_eq_true, beq_iff_eq] at hPredA hPredB
    simp only [hPredA.1, hPredA.2, hPredB.1, hPredB.2, beq_self_eq_true, Bool.and_self,
               Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hI
    exact hI.1

/-- **Bit-Exact `SIM` Memory & `SIM_HASH` Permutation Convergence:**
    Replaying `Wrela.Spec.Epoch3.Netcode.replayTicks` over ANY arrival-order permutation
    `List.Perm logA logB` of a non-equivocating input log produces bit-identical `SIM` memory
    AND bit-identical 128-bit `computeSimImageHash`! -/
theorem spec_replayTicks_perm_converges {logA logB : List PeerInput}
    (hPerm : List.Perm logA logB) (hNE : nonEquivocating logA = true)
    (peerCount : Nat) :
    ∀ (k startTick : Nat) (initMem : List (BitVec 32)),
      replayTicks initMem peerCount startTick k logA =
        replayTicks initMem peerCount startTick k logB ∧
      computeSimImageHash (replayTicks initMem peerCount startTick k logA) =
        computeSimImageHash (replayTicks initMem peerCount startTick k logB)
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, startTick, initMem => by
    have hIn : canonicalTickInputs peerCount startTick logA =
               canonicalTickInputs peerCount startTick logB := by
      unfold canonicalTickInputs
      apply List.map_congr_left
      intro p _
      exact spec_lookupPeerAction_perm hPerm hNE startTick p
    unfold replayTicks
    rw [hIn]
    exact spec_replayTicks_perm_converges hPerm hNE peerCount k (startTick + 1) _

private theorem replayTicks_split_math (peerCount : Nat) (log : List PeerInput) :
    ∀ (k1 k2 t0 : Nat) (baseMem : List (BitVec 32)),
      replayTicks baseMem peerCount t0 (k1 + k2) log =
      replayTicks (replayTicks baseMem peerCount t0 k1 log) peerCount (t0 + k1) k2 log
  | 0, _, _, _ => by simp [replayTicks]
  | k1 + 1, k2, t0, baseMem => by
    have hAdd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hAdd]
    change replayTicks (canonicalTickSimStep baseMem t0 (canonicalTickInputs peerCount t0 log))
        peerCount (t0 + 1) (k1 + k2) log =
      replayTicks (replayTicks (canonicalTickSimStep baseMem t0 (canonicalTickInputs peerCount t0 log))
        peerCount (t0 + 1) k1 log) peerCount (t0 + (k1 + 1)) k2 log
    have ih := replayTicks_split_math peerCount log k1 k2 (t0 + 1)
      (canonicalTickSimStep baseMem t0 (canonicalTickInputs peerCount t0 log))
    have hSt : t0 + 1 + k1 = t0 + (k1 + 1) := by omega
    rw [hSt] at ih
    exact ih

/-- **Confirmed-Horizon `snap_confirmed` Rewind Exactness:**
    Rewinding to `snap_confirmed = replayTicks initMem N 0 tConf log` and replaying `tHead - tConf`
    ticks yields bit-identical `SIM` memory and 128-bit `SIM_HASH` to full replay from tick `0`! -/
theorem spec_confirmed_horizon_rewind_exact (initMem : List (BitVec 32))
    (peerCount tConf tHead : Nat) (log : List PeerInput) (hLe : tConf ≤ tHead) :
    let snapConfirmed := replayTicks initMem peerCount 0 tConf log
    let afterRewind := replayTicks snapConfirmed peerCount tConf (tHead - tConf) log
    let fullReplay := replayTicks initMem peerCount 0 tHead log
    afterRewind = fullReplay ∧
    computeSimImageHash afterRewind = computeSimImageHash fullReplay := by
  have hSp := replayTicks_split_math peerCount log tConf (tHead - tConf) 0 initMem
  have hSum : tConf + (tHead - tConf) = tHead := by omega
  simp only [Nat.zero_add, hSum] at hSp
  exact ⟨hSp.symm, congrArg computeSimImageHash hSp.symm⟩

end Theory.Netcode.RollbackConverge
