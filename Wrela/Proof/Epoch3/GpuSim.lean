/-
Epoch 3 Track C2 Production Proof of `VerifiedGpuSim` (`Wrela.Proof.Epoch3.GpuSim`).

Binds directly to production `Wrela.Impl.Sim.ArchModel.runtimeGpuSimImpl` (`0` sorry, `0` custom
axioms, `0` warnings) and proves ALL `25` laws of `Wrela.Spec.Epoch3.GpuSim.VerifiedGpuSim`:
- WCET safety (`wcet_ge_expected`), `expected_indep_of_wcet_steps`,
  `wcet_matches_expected_at_uniform_max`, `wcet_steps_elastic`
- Full Expected & WCET monotonicity across workload (`traceWorkloadLe`), kernel (`kernelDemandLe`),
  calibration (`calibDemandLe`), and all `24` signed directional profile fields (`profileCapacityLe`)
- Exhaustive `29/29` `GpuProfileField` elasticity, `4/4` `CalibField` elasticity, `4/4`
  `KernelDemandField` elasticity, `cache_reuse_tier_elastic`, `needs_refine_elastic`,
  `simt_wave_divergence` (`32` vs `64`), `arch_distinguishes_tbdr_imr`, and all `4` decoupling laws!
-/

import Wrela.Spec.Epoch3.GpuSim
import Wrela.Impl.Sim.ArchModel

namespace Wrela.Proof.Epoch3.GpuSim

open Wrela.Spec.Epoch3.GpuSim
open Wrela.Impl.Sim.ArchModel

-- ============================================================================
-- Section 1: Arithmetic Monotonicity Helpers
-- ============================================================================

private theorem nat_div_le_div_left {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d :=
  Nat.div_le_div_right h

private theorem nat_div_le_div_right {a d1 d2 : Nat} (hd1 : 0 < d1) (h : d1 ≤ d2) :
    a / d2 ≤ a / d1 :=
  Nat.div_le_div_left h hd1

private theorem nat_div_mono {a b d1 d2 : Nat} (hd1 : 0 < d1) (hab : a ≤ b) (hd : d1 ≤ d2) :
    a / d2 ≤ b / d1 :=
  Nat.le_trans (nat_div_le_div_left hab) (nat_div_le_div_right hd1 hd)

private theorem nat_mul_le_mul {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 :=
  Nat.mul_le_mul ha hb

private theorem nat_max_le_max {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    max a1 b1 ≤ max a2 b2 := by
  simp only [Nat.max_def]
  split <;> split <;> omega

private theorem nat_min_le_min {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    min a1 b1 ≤ min a2 b2 := by
  simp only [Nat.min_def]
  split <;> split <;> omega

-- ============================================================================
-- Section 2: `maxNatList`, `sumWaveMax`, and `effectiveWaveStepsX100` Lemmas
-- ============================================================================

private theorem foldl_max_mono :
    ∀ (xs ys : List Nat) (a b : Nat),
      listNatLe xs ys = true → a ≤ b →
      xs.foldl max a ≤ ys.foldl max b
  | [], [], _, _, _, hab => hab
  | _ :: _, [], _, _, h, _ => by simp [listNatLe] at h
  | [], _ :: _, _, _, h, _ => by simp [listNatLe] at h
  | x :: xs, y :: ys, a, b, h, hab => by
    simp only [listNatLe, Bool.and_eq_true, decide_eq_true_eq] at h
    exact foldl_max_mono xs ys (max a x) (max b y) h.2 (nat_max_le_max hab h.1)

private theorem listNatLe_length :
    ∀ {xs ys : List Nat}, listNatLe xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listNatLe] at h
  | [], _ :: _, h => by simp [listNatLe] at h
  | _ :: xs, _ :: ys, h => by
    simp only [listNatLe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [listNatLe_length h.2]

private theorem listNatLe_take :
    ∀ (n : Nat) {xs ys : List Nat}, listNatLe xs ys = true →
      listNatLe (xs.take n) (ys.take n) = true
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, _ :: _, [], h => by simp [listNatLe] at h
  | _ + 1, [], _ :: _, h => by simp [listNatLe] at h
  | n + 1, x :: xs, y :: ys, h => by
    simp only [listNatLe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.take_succ_cons, listNatLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, listNatLe_take n h.2⟩

private theorem listNatLe_drop :
    ∀ (n : Nat) {xs ys : List Nat}, listNatLe xs ys = true →
      listNatLe (xs.drop n) (ys.drop n) = true
  | 0, _, _, h => h
  | _ + 1, [], [], _ => rfl
  | _ + 1, _ :: _, [], h => by simp [listNatLe] at h
  | _ + 1, [], _ :: _, h => by simp [listNatLe] at h
  | n + 1, _ :: xs, _ :: ys, h => by
    simp only [listNatLe, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [List.drop_succ_cons] using listNatLe_drop n h.2

private theorem sumWaveMaxAux_mono (fuel : Nat) :
    ∀ (w : Nat) {xs ys : List Nat}, listNatLe xs ys = true →
      sumWaveMaxAux fuel w xs ≤ sumWaveMaxAux fuel w ys := by
  induction fuel with
  | zero => intro _ _ _ _; exact Nat.le_refl 0
  | succ f ih =>
    intro w xs ys hle
    cases xs with
    | nil =>
      cases ys with
      | nil => exact Nat.le_refl 0
      | cons _ _ => simp [listNatLe] at hle
    | cons x xs' =>
      cases ys with
      | nil => simp [listNatLe] at hle
      | cons y ys' =>
        simp only [sumWaveMaxAux]
        have hHead : maxNatList ((x :: xs').take (max 1 w)) ≤ maxNatList ((y :: ys').take (max 1 w)) :=
          foldl_max_mono _ _ 0 0 (listNatLe_take (max 1 w) hle) (Nat.le_refl 0)
        have hTail := ih (max 1 w) (listNatLe_drop (max 1 w) hle)
        omega

private theorem effectiveWaveStepsX100_mono {xs ys : List Nat} (w : Nat)
    (hle : listNatLe xs ys = true) :
    effectiveWaveStepsX100 xs w ≤ effectiveWaveStepsX100 ys w := by
  unfold effectiveWaveStepsX100 sumWaveMax
  have hLen := listNatLe_length hle
  rw [hLen]
  apply nat_div_le_div_left
  apply nat_mul_le_mul _ (Nat.le_refl _)
  apply nat_mul_le_mul _ (Nat.le_refl _)
  exact sumWaveMaxAux_mono ys.length (max 1 (max 1 w)) hle

private theorem foldl_max_le_bound :
    ∀ (xs : List Nat) (a B : Nat), a ≤ B → (∀ x ∈ xs, x ≤ B) → xs.foldl max a ≤ B
  | [], _, _, ha, _ => ha
  | x :: xs, a, B, ha, hall => by
    apply foldl_max_le_bound xs (max a x) B
    · have hx : x ≤ B := hall x (List.mem_cons_self ..)
      simp only [Nat.max_def]; split <;> omega
    · intro y hy; exact hall y (List.mem_cons_of_mem x hy)

private theorem foldl_max_ge_init :
    ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl max a
  | [], _ => Nat.le_refl _
  | x :: xs, a => by
    have h1 : a ≤ max a x := Nat.le_max_left a x
    exact Nat.le_trans h1 (foldl_max_ge_init xs (max a x))

private theorem mem_le_foldl_max :
    ∀ (xs : List Nat) (a x : Nat), x ∈ xs → x ≤ xs.foldl max a
  | [], _, _, h => nomatch h
  | y :: ys, a, x, h => by
    cases h with
    | head _ =>
      exact Nat.le_trans (Nat.le_max_right a y) (foldl_max_ge_init ys (max a y))
    | tail _ hmem =>
      exact mem_le_foldl_max ys (max a y) x hmem

private theorem mem_le_maxNatList {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ maxNatList xs :=
  mem_le_foldl_max xs 0 x h

private theorem foldl_max_const :
    ∀ (xs : List Nat) (c : Nat), (∀ x ∈ xs, x = c) → xs.foldl max c = c
  | [], _, _ => rfl
  | x :: xs, c, hall => by
    have hx : x = c := hall x (List.mem_cons_self ..)
    subst hx
    simp only [List.foldl_cons, Nat.max_self]
    exact foldl_max_const xs x (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem maxNatList_const {xs : List Nat} {c : Nat} (hne : xs ≠ [])
    (hall : ∀ x ∈ xs, x = c) : maxNatList xs = c := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have ha : a = c := hall a (List.mem_cons_self ..)
    subst ha
    unfold maxNatList
    simp only [List.foldl_cons, Nat.zero_max]
    exact foldl_max_const rest a (fun y hy => hall y (List.mem_cons_of_mem a hy))

private theorem sumWaveMaxAux_le_mul (fuel w B : Nat) :
    ∀ (xs : List Nat), 0 < w → xs.length % w = 0 → xs.length ≤ fuel * w →
      (∀ x ∈ xs, x ≤ B) →
      sumWaveMaxAux fuel w xs * w ≤ xs.length * B := by
  induction fuel with
  | zero =>
    intro xs hw _ hlen _
    have h0 : xs.length = 0 := by omega
    cases xs with
    | nil => simp [sumWaveMaxAux]
    | cons _ _ => simp at h0
  | succ f ih =>
    intro xs hw hmod hlen hall
    cases xs with
    | nil => simp [sumWaveMaxAux]
    | cons x rest =>
      simp only [sumWaveMaxAux]
      have hw1 : max 1 w = w := by simp only [Nat.max_def]; split <;> omega
      rw [hw1]
      have hgeW : w ≤ (x :: rest).length := by
        have hpos : 0 < (x :: rest).length := by simp
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have : w * 1 ≤ w * (k' + 1) := Nat.mul_le_mul_left w (Nat.succ_pos k')
          omega
      have hHead : maxNatList ((x :: rest).take w) ≤ B := by
        apply foldl_max_le_bound _ 0 B (Nat.zero_le B)
        intro y hy
        exact hall y (List.mem_of_mem_take hy)
      have hDropLen : ((x :: rest).drop w).length = (x :: rest).length - w := List.length_drop
      have hDropMod : ((x :: rest).drop w).length % w = 0 := by
        rw [hDropLen]
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have hsub : w * (k' + 1) - w = w * k' := by rw [Nat.mul_succ]; omega
          rw [hk, hsub]; exact Nat.mul_mod_right w k'
      have hDropLe : ((x :: rest).drop w).length ≤ f * w := by
        rw [hDropLen]; have : (f + 1) * w = f * w + w := Nat.succ_mul f w; omega
      have hTail := ih ((x :: rest).drop w) hw hDropMod hDropLe
        (fun y hy => hall y (List.mem_of_mem_drop hy))
      have hDist : (maxNatList ((x :: rest).take w) + sumWaveMaxAux f w ((x :: rest).drop w)) * w =
          maxNatList ((x :: rest).take w) * w + sumWaveMaxAux f w ((x :: rest).drop w) * w :=
        Nat.add_mul _ _ _
      rw [hDist]
      have h1 : maxNatList ((x :: rest).take w) * w ≤ w * B := by
        calc maxNatList ((x :: rest).take w) * w ≤ B * w := Nat.mul_le_mul_right w hHead
        _ = w * B := Nat.mul_comm B w
      have h2 : w * B + ((x :: rest).drop w).length * B = (x :: rest).length * B := by
        rw [hDropLen, ← Nat.add_mul]
        have : w + ((x :: rest).length - w) = (x :: rest).length := by omega
        rw [this]
      omega

private theorem sumWaveMaxAux_const_eq (fuel w c : Nat) :
    ∀ (xs : List Nat), 0 < w → xs.length % w = 0 → xs.length ≤ fuel * w →
      (∀ x ∈ xs, x = c) →
      sumWaveMaxAux fuel w xs * w = xs.length * c := by
  induction fuel with
  | zero =>
    intro xs _ _ hlen _
    have h0 : xs.length = 0 := by omega
    cases xs with
    | nil => simp [sumWaveMaxAux]
    | cons _ _ => simp at h0
  | succ f ih =>
    intro xs hw hmod hlen hall
    cases xs with
    | nil => simp [sumWaveMaxAux]
    | cons x rest =>
      simp only [sumWaveMaxAux]
      have hw1 : max 1 w = w := by simp only [Nat.max_def]; split <;> omega
      rw [hw1]
      have hgeW : w ≤ (x :: rest).length := by
        have hpos : 0 < (x :: rest).length := by simp
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have : w * 1 ≤ w * (k' + 1) := Nat.mul_le_mul_left w (Nat.succ_pos k')
          omega
      have hTakeNe : (x :: rest).take w ≠ [] := by
        intro hnil
        have hlen0 : ((x :: rest).take w).length = 0 := by rw [hnil]; rfl
        rw [List.length_take] at hlen0
        omega
      have hHead : maxNatList ((x :: rest).take w) = c :=
        maxNatList_const hTakeNe (fun y hy => hall y (List.mem_of_mem_take hy))
      have hDropLen : ((x :: rest).drop w).length = (x :: rest).length - w := List.length_drop
      have hDropMod : ((x :: rest).drop w).length % w = 0 := by
        rw [hDropLen]
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have hsub : w * (k' + 1) - w = w * k' := by rw [Nat.mul_succ]; omega
          rw [hk, hsub]; exact Nat.mul_mod_right w k'
      have hDropLe : ((x :: rest).drop w).length ≤ f * w := by
        rw [hDropLen]; have : (f + 1) * w = f * w + w := Nat.succ_mul f w; omega
      have hTail := ih ((x :: rest).drop w) hw hDropMod hDropLe
        (fun y hy => hall y (List.mem_of_mem_drop hy))
      rw [hHead, Nat.add_mul, hTail, hDropLen, Nat.mul_comm c w, ← Nat.add_mul]
      have : w + ((x :: rest).length - w) = (x :: rest).length := by omega
      rw [this]

private theorem wave_divides_len {w n : Nat}
    (hw : (w == 16 || w == 32 || w == 64) = true) (h64 : n % 64 = 0) :
    0 < w ∧ n % w = 0 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with (rfl | rfl) | rfl
  · refine ⟨by decide, ?_⟩; omega
  · refine ⟨by decide, ?_⟩; omega
  · refine ⟨by decide, ?_⟩; omega

private theorem effectiveWaveStepsX100_le_bound {xs : List Nat} {w B : Nat}
    (hpos : 0 < xs.length) (hw : 0 < w) (hmod : xs.length % w = 0)
    (hB : maxNatList xs ≤ B) :
    effectiveWaveStepsX100 xs w ≤ B * 100 := by
  unfold effectiveWaveStepsX100 sumWaveMax
  dsimp only
  have hw1 : max 1 w = w := by simp only [Nat.max_def]; split <;> omega
  have hn1 : max 1 xs.length = xs.length := by simp only [Nat.max_def]; split <;> omega
  rw [hw1, hw1, hn1]
  have hLeFuel : xs.length ≤ xs.length * w := Nat.le_mul_of_pos_right xs.length hw
  have hSum : sumWaveMaxAux xs.length w xs * w ≤ xs.length * B :=
    sumWaveMaxAux_le_mul xs.length w B xs hw hmod hLeFuel (fun x hx => Nat.le_trans (mem_le_maxNatList hx) hB)
  have hMul : sumWaveMaxAux xs.length w xs * w * 100 ≤ xs.length * (B * 100) := by
    calc sumWaveMaxAux xs.length w xs * w * 100 ≤ xs.length * B * 100 := Nat.mul_le_mul_right 100 hSum
    _ = xs.length * (B * 100) := Nat.mul_assoc _ _ _
  calc (sumWaveMaxAux xs.length w xs * w * 100) / xs.length
      ≤ (xs.length * (B * 100)) / xs.length := nat_div_le_div_left hMul
    _ = B * 100 := Nat.mul_div_cancel_left (B * 100) hpos

private theorem effectiveWaveStepsX100_const {xs : List Nat} {w c : Nat}
    (hpos : 0 < xs.length) (hw : 0 < w) (hmod : xs.length % w = 0)
    (hall : ∀ x ∈ xs, x = c) :
    effectiveWaveStepsX100 xs w = c * 100 := by
  unfold effectiveWaveStepsX100 sumWaveMax
  dsimp only
  have hw1 : max 1 w = w := by simp only [Nat.max_def]; split <;> omega
  have hn1 : max 1 xs.length = xs.length := by simp only [Nat.max_def]; split <;> omega
  rw [hw1, hw1, hn1]
  have hLeFuel : xs.length ≤ xs.length * w := Nat.le_mul_of_pos_right xs.length hw
  have hEq : sumWaveMaxAux xs.length w xs * w = xs.length * c :=
    sumWaveMaxAux_const_eq xs.length w c xs hw hmod hLeFuel hall
  rw [hEq, Nat.mul_assoc, Nat.mul_div_cancel_left (c * 100) hpos]

-- ============================================================================
-- Section 3: Occupancy & Cache Monotonicity Lemmas
-- ============================================================================

private theorem ways_ratio_mono {T w1 w2 : Nat} (hw : w1 ≤ w2) :
    (T * w1) / (w1 + 1) ≤ (T * w2) / (w2 + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos w2)]
  have h1 : (T * w1) / (w1 + 1) * (w1 + 1) ≤ T * w1 := Nat.div_mul_le_self (T * w1) (w1 + 1)
  have h2 : (T * w1) / (w1 + 1) ≤ T := by
    have hLe : T * w1 ≤ (w1 + 1) * T := by
      calc T * w1 ≤ T * (w1 + 1) := Nat.mul_le_mul_left T (Nat.le_succ w1)
      _ = (w1 + 1) * T := Nat.mul_comm T (w1 + 1)
    exact Nat.div_le_of_le_mul hLe
  have hDiff : w2.succ = (w1 + 1) + (w2 - w1) := by omega
  rw [hDiff, Nat.mul_add]
  have h3 : (T * w1) / (w1 + 1) * (w2 - w1) ≤ T * (w2 - w1) := Nat.mul_le_mul_right (w2 - w1) h2
  have h4 : T * w1 + T * (w2 - w1) = T * w2 := by rw [← Nat.mul_add]; congr 1; omega
  omega

private theorem effectiveL1Lines_mono {p1 p2 : FullGpuProfile}
    (hKb : p1.l1KbPerCu ≤ p2.l1KbPerCu) (hLine : p1.l1LineBytes = p2.l1LineBytes)
    (hWays : p1.l1Ways ≤ p2.l1Ways) :
    effectiveL1Lines p1 ≤ effectiveL1Lines p2 := by
  unfold effectiveL1Lines
  rw [hLine]
  have hTot : (p1.l1KbPerCu * 1024) / max 1 p2.l1LineBytes ≤ (p2.l1KbPerCu * 1024) / max 1 p2.l1LineBytes :=
    nat_div_le_div_left (Nat.mul_le_mul_right 1024 hKb)
  calc ((p1.l1KbPerCu * 1024) / max 1 p2.l1LineBytes * p1.l1Ways) / (p1.l1Ways + 1)
      ≤ ((p2.l1KbPerCu * 1024) / max 1 p2.l1LineBytes * p1.l1Ways) / (p1.l1Ways + 1) :=
        nat_div_le_div_left (Nat.mul_le_mul_right p1.l1Ways hTot)
    _ ≤ ((p2.l1KbPerCu * 1024) / max 1 p2.l1LineBytes * p2.l1Ways) / (p2.l1Ways + 1) :=
        ways_ratio_mono hWays

private theorem effectiveL2Lines_mono {p1 p2 : FullGpuProfile}
    (hKb : p1.l2Kb ≤ p2.l2Kb) (hLine : p1.l2LineBytes = p2.l2LineBytes)
    (hWays : p1.l2Ways ≤ p2.l2Ways) :
    effectiveL2Lines p1 ≤ effectiveL2Lines p2 := by
  unfold effectiveL2Lines
  rw [hLine]
  have hTot : (p1.l2Kb * 1024) / max 1 p2.l2LineBytes ≤ (p2.l2Kb * 1024) / max 1 p2.l2LineBytes :=
    nat_div_le_div_left (Nat.mul_le_mul_right 1024 hKb)
  calc ((p1.l2Kb * 1024) / max 1 p2.l2LineBytes * p1.l2Ways) / (p1.l2Ways + 1)
      ≤ ((p2.l2Kb * 1024) / max 1 p2.l2LineBytes * p1.l2Ways) / (p1.l2Ways + 1) :=
        nat_div_le_div_left (Nat.mul_le_mul_right p1.l2Ways hTot)
    _ ≤ ((p2.l2Kb * 1024) / max 1 p2.l2LineBytes * p2.l2Ways) / (p2.l2Ways + 1) :=
        ways_ratio_mono hWays

private theorem activeWavesPerCu_mono_hw {p1 p2 : FullGpuProfile} {c : CalibParams} {k : KernelStaticStats}
    (hW : p1.waveWidth = p2.waveWidth)
    (hMax : p1.maxWavesPerCu ≤ p2.maxWavesPerCu)
    (hReg : p1.regFileKbPerCu ≤ p2.regFileKbPerCu)
    (hSram : p1.maxWorkgroupSramKbPerCu ≤ p2.maxWorkgroupSramKbPerCu) :
    activeWavesPerCu p1 c k ≤ activeWavesPerCu p2 c k := by
  unfold activeWavesPerCu
  rw [hW]
  have hRegCap : max 1 (p1.regFileKbPerCu * 1024 / max 1 (k.liveScalarRegs * c.regPackFactorBps * 4 * p2.waveWidth / 10000)) ≤
      max 1 (p2.regFileKbPerCu * 1024 / max 1 (k.liveScalarRegs * c.regPackFactorBps * 4 * p2.waveWidth / 10000)) :=
    nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_left (Nat.mul_le_mul_right 1024 hReg))
  have hSramCap :
      (if k.workgroupSramBytes == 0 then p1.maxWavesPerCu
       else max 1 ((p1.maxWorkgroupSramKbPerCu * 1024 / k.workgroupSramBytes) *
                   max 1 ((k.workgroupThreads + p2.waveWidth - 1) / max 1 p2.waveWidth))) ≤
      (if k.workgroupSramBytes == 0 then p2.maxWavesPerCu
       else max 1 ((p2.maxWorkgroupSramKbPerCu * 1024 / k.workgroupSramBytes) *
                   max 1 ((k.workgroupThreads + p2.waveWidth - 1) / max 1 p2.waveWidth))) := by
    split
    · exact hMax
    · apply nat_max_le_max (Nat.le_refl 1)
      exact Nat.mul_le_mul_right _ (nat_div_le_div_left (Nat.mul_le_mul_right 1024 hSram))
  exact nat_max_le_max (Nat.le_refl 1) (nat_min_le_min hMax (nat_min_le_min hRegCap hSramCap))

private theorem activeWavesPerCu_anti_kernel' {p : FullGpuProfile} {c : CalibParams} {k1 k2 : KernelStaticStats}
    (hk : kernelDemandLe k1 k2) :
    activeWavesPerCu p c k2 ≤ activeWavesPerCu p c k1 := by
  rcases hk with ⟨hRegs, hSram, hThr, _, _⟩
  unfold activeWavesPerCu
  rw [hThr]
  have hWr : max 1 (k1.liveScalarRegs * c.regPackFactorBps * 4 * p.waveWidth / 10000) ≤
             max 1 (k2.liveScalarRegs * c.regPackFactorBps * 4 * p.waveWidth / 10000) :=
    nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRegs))))
  have hRegCap : max 1 (p.regFileKbPerCu * 1024 / max 1 (k2.liveScalarRegs * c.regPackFactorBps * 4 * p.waveWidth / 10000)) ≤
                 max 1 (p.regFileKbPerCu * 1024 / max 1 (k1.liveScalarRegs * c.regPackFactorBps * 4 * p.waveWidth / 10000)) :=
    nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_right (by omega) hWr)
  by_cases h1 : k1.workgroupSramBytes == 0
  · simp only [h1, ↓reduceIte]
    have hMin1 : ∀ a b : Nat, min a (min b a) = min a b := by intro a b; omega
    rw [hMin1]
    apply nat_max_le_max (Nat.le_refl 1)
    apply nat_min_le_min (Nat.le_refl _)
    exact Nat.le_trans (Nat.min_le_left _ _) hRegCap
  · have h1pos : 0 < k1.workgroupSramBytes := by
      have hne : k1.workgroupSramBytes ≠ 0 := by intro heq; simp [heq] at h1
      omega
    have h2ne : (k2.workgroupSramBytes == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    have h1f : (k1.workgroupSramBytes == 0) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, h2ne, Bool.false_eq_true, ↓reduceIte]
    apply nat_max_le_max (Nat.le_refl 1)
    apply nat_min_le_min (Nat.le_refl _)
    apply nat_min_le_min hRegCap
    apply nat_max_le_max (Nat.le_refl 1)
    exact Nat.mul_le_mul_right _ (nat_div_le_div_right h1pos hSram)

private theorem activeWavesPerCu_anti_calib {p : FullGpuProfile} {c1 c2 : CalibParams} {k : KernelStaticStats}
    (hc : calibDemandLe c1 c2) :
    activeWavesPerCu p c2 k ≤ activeWavesPerCu p c1 k := by
  unfold activeWavesPerCu
  have hWr : max 1 (k.liveScalarRegs * c1.regPackFactorBps * 4 * p.waveWidth / 10000) ≤
             max 1 (k.liveScalarRegs * c2.regPackFactorBps * 4 * p.waveWidth / 10000) :=
    nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc.2.1))))
  have hRegCap := nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_right (a := p.regFileKbPerCu * 1024) (by omega) hWr)
  exact nat_max_le_max (Nat.le_refl 1) (nat_min_le_min (Nat.le_refl _) (nat_min_le_min hRegCap (Nat.le_refl _)))

private theorem evalReuseHist_mono_hist (l1Eff l2Eff tileScale : Nat) :
    ∀ {h1 h2 : List ReuseBucket}, reuseHistLe h1 h2 = true →
      let r1 := evalReuseHist l1Eff l2Eff tileScale h1
      let r2 := evalReuseHist l1Eff l2Eff tileScale h2
      r1.1 ≤ r2.1 ∧ r1.2.1 ≤ r2.2.1 ∧ r1.2.2 ≤ r2.2.2
  | [], _, _ => by simp [evalReuseHist]
  | _ :: _, [], h => by simp [reuseHistLe] at h
  | a :: xs, b :: ys, h => by
    simp only [reuseHistLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases evalReuseHist_mono_hist l1Eff l2Eff tileScale h.2 with ⟨ih1, ih2, ih3⟩
    have hDistLe : a.distanceLines ≤ b.distanceLines := h.1.1
    have hCntLe : a.accessCount ≤ b.accessCount := h.1.2
    simp only [evalReuseHist]
    refine ⟨Nat.add_le_add hCntLe ih1, ?_, ?_⟩
    · apply Nat.add_le_add _ ih2
      by_cases h1 : a.distanceLines > l1Eff
      · have h2 : b.distanceLines > l1Eff := by omega
        simp only [h1, h2, ↓reduceIte]; exact hCntLe
      · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
    · apply Nat.add_le_add _ ih3
      by_cases hA : (decide (a.distanceLines > l1Eff) && decide (a.distanceLines * tileScale > l2Eff)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
        have hB1 : b.distanceLines > l1Eff := by omega
        have hB2 : b.distanceLines * tileScale > l2Eff := by
          have := Nat.mul_le_mul_right tileScale hDistLe; omega
        have hB : (decide (b.distanceLines > l1Eff) && decide (b.distanceLines * tileScale > l2Eff)) = true := by
          simp [hB1, hB2]
        simp only [hA, hB, ↓reduceIte]; exact hCntLe
      · have hAF : (decide (a.distanceLines > l1Eff) && decide (a.distanceLines * tileScale > l2Eff)) = false :=
          Bool.eq_false_iff.mpr hA
        simp only [hAF, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _

private theorem evalReuseHist_anti_cap {l1a l1b l2a l2b : Nat} (tileScale : Nat)
    (hL1 : l1a ≤ l1b) (hL2 : l2a ≤ l2b) :
    ∀ hs : List ReuseBucket,
      let rB := evalReuseHist l1b l2b tileScale hs
      let rA := evalReuseHist l1a l2a tileScale hs
      rB.1 = rA.1 ∧ rB.2.1 ≤ rA.2.1 ∧ rB.2.2 ≤ rA.2.2
  | [] => ⟨rfl, Nat.le_refl 0, Nat.le_refl 0⟩
  | b :: rest => by
    rcases evalReuseHist_anti_cap tileScale hL1 hL2 rest with ⟨ih1, ih2, ih3⟩
    simp only [evalReuseHist]
    refine ⟨by rw [ih1], ?_, ?_⟩
    · apply Nat.add_le_add _ ih2
      by_cases hB1 : b.distanceLines > l1b
      · have hA1 : b.distanceLines > l1a := by omega
        simp only [hB1, hA1, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hB1, ↓reduceIte]; exact Nat.zero_le _
    · apply Nat.add_le_add _ ih3
      by_cases hB : (decide (b.distanceLines > l1b) && decide (b.distanceLines * tileScale > l2b)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        have hA : (decide (b.distanceLines > l1a) && decide (b.distanceLines * tileScale > l2a)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hB, hA, ↓reduceIte]; exact Nat.le_refl _
      · have hBF : (decide (b.distanceLines > l1b) && decide (b.distanceLines * tileScale > l2b)) = false :=
          Bool.eq_false_iff.mpr hB
        simp only [hBF, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _

-- ============================================================================
-- Section 4: Master Monotonicity Theorems on `predictCoreNs`
-- ============================================================================

private theorem predictCoreNs_mono_steps_refine (p : FullGpuProfile) (c : CalibParams)
    (k : KernelStaticStats) (t : TileTraceSummary)
    {s1 s2 r1 r2 : Nat} (hs : s1 ≤ s2) (hr : r1 ≤ r2) :
    predictCoreNs p c k t s1 r1 ≤ predictCoreNs p c k t s2 r2 := by
  unfold predictCoreNs
  have hEffPx : (t.totalPixels * r1) / 10000 ≤ (t.totalPixels * r2) / 10000 :=
    nat_div_le_div_left (Nat.mul_le_mul_left _ hr)
  have hAluOps : ((t.totalPixels * r1) / 10000 * s1 * t.aluF32OpsPerStep * c.vmLoopCpiBps) / 1000000 ≤
                 ((t.totalPixels * r2) / 10000 * s2 * t.aluF32OpsPerStep * c.vmLoopCpiBps) / 1000000 :=
    nat_div_le_div_left (nat_mul_le_mul (nat_mul_le_mul (nat_mul_le_mul hEffPx hs) (Nat.le_refl _)) (Nat.le_refl _))
  have hAluNs := nat_div_le_div_left (d := max 1 (p.computeUnits * p.aluF32PerCuCycle * p.clockMhz))
    (Nat.mul_le_mul_right 1000 hAluOps)
  have hSfuNs := nat_div_le_div_left (d := max 1 (p.computeUnits * p.sfuPerCuCycle * p.clockMhz))
    (Nat.mul_le_mul_right 10 (Nat.mul_le_mul_right t.sfuOpsPerStep (nat_mul_le_mul hEffPx hs)))
  have hTex3Ns := nat_div_le_div_left (d := max 1 (p.computeUnits * p.tex3dPerCuCycleX100 * p.clockMhz))
    (Nat.mul_le_mul_right 1000 (Nat.mul_le_mul_right t.tex3dOpsPerStep (nat_mul_le_mul hEffPx hs)))
  apply nat_div_le_div_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply nat_max_le_max _ (Nat.le_refl _)
  omega

private theorem predictCoreNs_mono_trace (p : FullGpuProfile) (c : CalibParams)
    (k : KernelStaticStats) {t1 t2 : TileTraceSummary} {s1 s2 r1 r2 : Nat}
    (ht : traceWorkloadLe t1 t2) (hs : s1 ≤ s2) (hr : r1 ≤ r2) :
    predictCoreNs p c k t1 s1 r1 ≤ predictCoreNs p c k t2 s2 r2 := by
  rcases ht with ⟨hTT, hST, hPx, _, _, _, hAlu32, hAlu16, hSfu, hT2, hT3, hRop, hL1U, hRH, hDramB, hTileB⟩
  unfold predictCoreNs
  have hEffPx : (t1.totalPixels * r1) / 10000 ≤ (t2.totalPixels * r2) / 10000 :=
    nat_div_le_div_left (nat_mul_le_mul hPx hr)
  have hAluOps : ((t1.totalPixels * r1) / 10000 * s1 * t1.aluF32OpsPerStep * c.vmLoopCpiBps) / 1000000 ≤
                 ((t2.totalPixels * r2) / 10000 * s2 * t2.aluF32OpsPerStep * c.vmLoopCpiBps) / 1000000 :=
    nat_div_le_div_left (nat_mul_le_mul (nat_mul_le_mul (nat_mul_le_mul hEffPx hs) hAlu32) (Nat.le_refl _))
  have hAlu32Ns := nat_div_le_div_left (d := max 1 (p.computeUnits * p.aluF32PerCuCycle * p.clockMhz))
    (Nat.mul_le_mul_right 1000 hAluOps)
  have hAlu16Ns := nat_div_le_div_left (d := max 1 (p.computeUnits * p.aluF16PerCuCycle * p.clockMhz))
    (Nat.mul_le_mul_right 1000 (nat_mul_le_mul hPx hAlu16))
  have hSfuNs := nat_div_le_div_left (d := max 1 (p.computeUnits * p.sfuPerCuCycle * p.clockMhz))
    (Nat.mul_le_mul_right 10 (nat_mul_le_mul (nat_mul_le_mul hEffPx hs) hSfu))
  have hT2Ns := nat_div_le_div_left (d := max 1 (p.computeUnits * p.tex2dPerCuCycleX100 * p.clockMhz))
    (Nat.mul_le_mul_right 100000 (nat_mul_le_mul hPx hT2))
  have hT3Ns := nat_div_le_div_left (d := max 1 (p.computeUnits * p.tex3dPerCuCycleX100 * p.clockMhz))
    (Nat.mul_le_mul_right 1000 (nat_mul_le_mul (nat_mul_le_mul hEffPx hs) hT3))
  have hRopNs := nat_div_le_div_left (d := max 1 (p.ropPixelsPerCycle * p.clockMhz))
    (Nat.mul_le_mul_right 1000 hRop)
  have hComp :
      (t1.totalPixels * r1 / 10000 * s1 * t1.aluF32OpsPerStep * c.vmLoopCpiBps / 1000000 * 1000 /
        max 1 (p.computeUnits * p.aluF32PerCuCycle * p.clockMhz) +
       t1.totalPixels * t1.aluF16OpsPerPixel * 1000 / max 1 (p.computeUnits * p.aluF16PerCuCycle * p.clockMhz) +
       t1.totalPixels * r1 / 10000 * s1 * t1.sfuOpsPerStep * 10 / max 1 (p.computeUnits * p.sfuPerCuCycle * p.clockMhz) +
       t1.totalPixels * t1.tex2dOpsPerPixel * 100000 / max 1 (p.computeUnits * p.tex2dPerCuCycleX100 * p.clockMhz) +
       t1.totalPixels * r1 / 10000 * s1 * t1.tex3dOpsPerStep * 1000 / max 1 (p.computeUnits * p.tex3dPerCuCycleX100 * p.clockMhz) +
       t1.ropPixels * 1000 / max 1 (p.ropPixelsPerCycle * p.clockMhz)) ≤
      (t2.totalPixels * r2 / 10000 * s2 * t2.aluF32OpsPerStep * c.vmLoopCpiBps / 1000000 * 1000 /
        max 1 (p.computeUnits * p.aluF32PerCuCycle * p.clockMhz) +
       t2.totalPixels * t2.aluF16OpsPerPixel * 1000 / max 1 (p.computeUnits * p.aluF16PerCuCycle * p.clockMhz) +
       t2.totalPixels * r2 / 10000 * s2 * t2.sfuOpsPerStep * 10 / max 1 (p.computeUnits * p.sfuPerCuCycle * p.clockMhz) +
       t2.totalPixels * t2.tex2dOpsPerPixel * 100000 / max 1 (p.computeUnits * p.tex2dPerCuCycleX100 * p.clockMhz) +
       t2.totalPixels * r2 / 10000 * s2 * t2.tex3dOpsPerStep * 1000 / max 1 (p.computeUnits * p.tex3dPerCuCycleX100 * p.clockMhz) +
       t2.ropPixels * 1000 / max 1 (p.ropPixelsPerCycle * p.clockMhz)) := by omega
  rw [hTT, hST]
  have hHist := evalReuseHist_mono_hist (effectiveL1Lines p) (effectiveL2Lines p)
    (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) hRH
  have hWaveCnt : max 1 (t1.totalPixels / 64) ≤ max 1 (t2.totalPixels / 64) :=
    nat_max_le_max (Nat.le_refl 1) (nat_div_le_div_left hPx)
  have hL1Ex : t1.l1UniqueLinesPerWave - effectiveL1Lines p ≤ t2.l1UniqueLinesPerWave - effectiveL1Lines p := by omega
  have hWsL2 : (t1.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t1.totalPixels / 64) ≤
               (t2.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t2.totalPixels / 64) :=
    nat_mul_le_mul hL1Ex hWaveCnt
  have hL1Tot : (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
      (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t1.reuseHist).1 +
      t1.l1UniqueLinesPerWave * max 1 (t1.totalPixels / 64) ≤
      (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
      (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t2.reuseHist).1 +
      t2.l1UniqueLinesPerWave * max 1 (t2.totalPixels / 64) :=
    Nat.add_le_add hHist.1 (nat_mul_le_mul hL1U hWaveCnt)
  have hL2Tot : (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
      (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t1.reuseHist).2.1 +
      (t1.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t1.totalPixels / 64) ≤
      (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
      (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t2.reuseHist).2.1 +
      (t2.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t2.totalPixels / 64) :=
    Nat.add_le_add hHist.2.1 hWsL2
  have hStallCycles :
      ((evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t1.reuseHist).1 +
        t1.l1UniqueLinesPerWave * max 1 (t1.totalPixels / 64)) * p.l1LatencyCycles +
      ((evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t1.reuseHist).2.1 +
        (t1.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t1.totalPixels / 64)) * p.l2LatencyCycles +
      (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t1.reuseHist).2.2 * p.dramLatencyCycles ≤
      ((evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t2.reuseHist).1 +
        t2.l1UniqueLinesPerWave * max 1 (t2.totalPixels / 64)) * p.l1LatencyCycles +
      ((evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t2.reuseHist).2.1 +
        (t2.l1UniqueLinesPerWave - effectiveL1Lines p) * max 1 (t2.totalPixels / 64)) * p.l2LatencyCycles +
      (evalReuseHist (effectiveL1Lines p) (effectiveL2Lines p)
        (max 1 (t2.totalTiles / max 1 t2.sampledTiles)) t2.reuseHist).2.2 * p.dramLatencyCycles := by
    have a1 := Nat.mul_le_mul_right p.l1LatencyCycles hL1Tot
    have a2 := Nat.mul_le_mul_right p.l2LatencyCycles hL2Tot
    have a3 := Nat.mul_le_mul_right p.dramLatencyCycles hHist.2.2
    omega
  have hStallNs := nat_div_le_div_left (d := max 1 (activeWavesPerCu p c k * max 1 (p.computeUnits * p.clockMhz)))
    (Nat.mul_le_mul_right 1000 hStallCycles)
  have hBaseBytes :
      t1.totalPixels * (t1.dramBaseBytesPerPx + (match p.arch with | .imr => (t1.tilePassBytesPerPx, 0) | .tbdr => (t1.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t1.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).1) ≤
      t2.totalPixels * (t2.dramBaseBytesPerPx + (match p.arch with | .imr => (t2.tilePassBytesPerPx, 0) | .tbdr => (t2.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t2.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).1) := by
    apply nat_mul_le_mul hPx
    have hSp : (match p.arch with | .imr => (t1.tilePassBytesPerPx, 0) | .tbdr => (t1.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t1.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).1 ≤
               (match p.arch with | .imr => (t2.tilePassBytesPerPx, 0) | .tbdr => (t2.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t2.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).1 := by
      cases p.arch <;> dsimp only <;> omega
    omega
  have hSetup :
      (match p.arch with | .imr => (t1.tilePassBytesPerPx, 0) | .tbdr => (t1.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t1.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).2 ≤
      (match p.arch with | .imr => (t2.tilePassBytesPerPx, 0) | .tbdr => (t2.tilePassBytesPerPx - p.tileMemBytesPerPixel, (t2.totalPixels + max 1 (p.tileWidth * p.tileHeight) - 1) / max 1 (p.tileWidth * p.tileHeight) * 250000 / max 1 (p.computeUnits * p.clockMhz))).2 := by
    cases p.arch with
    | imr => exact Nat.le_refl 0
    | tbdr =>
      dsimp only
      apply nat_div_le_div_left
      apply Nat.mul_le_mul_right
      apply nat_div_le_div_left
      omega
  have hL2Bw := nat_div_le_div_left (d := max 1 p.l2BwMbps)
    (Nat.mul_le_mul_right 1000 (Nat.add_le_add (Nat.mul_le_mul_right p.l1LineBytes hL2Tot) hBaseBytes))
  have hDramBw := nat_div_le_div_left (d := max 1 p.dramBwMbps)
    (Nat.mul_le_mul_right 1000 (Nat.add_le_add (Nat.mul_le_mul_right p.l2LineBytes hHist.2.2) hBaseBytes))
  apply nat_div_le_div_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply nat_max_le_max hComp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hL2Bw hDramBw) hStallNs) hSetup

private theorem predictCoreNs_mono_kernel (p : FullGpuProfile) (c : CalibParams)
    {k1 k2 : KernelStaticStats} (t : TileTraceSummary) (effS refB : Nat)
    (hk : kernelDemandLe k1 k2) :
    predictCoreNs p c k1 t effS refB ≤ predictCoreNs p c k2 t effS refB := by
  have hAW : activeWavesPerCu p c k2 ≤ activeWavesPerCu p c k1 := activeWavesPerCu_anti_kernel' hk
  have hPos : 0 < max 1 (activeWavesPerCu p c k2 * max 1 (p.computeUnits * p.clockMhz)) := by omega
  have hDen : max 1 (activeWavesPerCu p c k2 * max 1 (p.computeUnits * p.clockMhz)) ≤
              max 1 (activeWavesPerCu p c k1 * max 1 (p.computeUnits * p.clockMhz)) :=
    nat_max_le_max (Nat.le_refl 1) (Nat.mul_le_mul_right _ hAW)
  unfold predictCoreNs
  dsimp only
  apply nat_div_le_div_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply nat_max_le_max (Nat.le_refl _)
      apply Nat.add_le_add_right
      apply Nat.add_le_add_left
      exact nat_div_le_div_right hPos hDen
    · exact nat_div_le_div_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk.2.2.2.1))
  · exact nat_div_le_div_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk.2.2.2.2))

private theorem predictCoreNs_mono_calib (p : FullGpuProfile) {c1 c2 : CalibParams}
    (k : KernelStaticStats) (t : TileTraceSummary) (effS refB : Nat)
    (hc : calibDemandLe c1 c2) :
    predictCoreNs p c1 k t effS refB ≤ predictCoreNs p c2 k t effS refB := by
  have hAW : activeWavesPerCu p c2 k ≤ activeWavesPerCu p c1 k := activeWavesPerCu_anti_calib hc
  have hPos : 0 < max 1 (activeWavesPerCu p c2 k * max 1 (p.computeUnits * p.clockMhz)) := by omega
  have hDen : max 1 (activeWavesPerCu p c2 k * max 1 (p.computeUnits * p.clockMhz)) ≤
              max 1 (activeWavesPerCu p c1 k * max 1 (p.computeUnits * p.clockMhz)) :=
    nat_max_le_max (Nat.le_refl 1) (Nat.mul_le_mul_right _ hAW)
  unfold predictCoreNs
  dsimp only
  apply nat_div_le_div_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply nat_max_le_max
      · apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply nat_div_le_div_left
        apply Nat.mul_le_mul_right
        apply nat_div_le_div_left
        exact Nat.mul_le_mul_left _ hc.1
      · apply Nat.add_le_add_right
        apply Nat.add_le_add_left
        exact nat_div_le_div_right hPos hDen
    · exact nat_div_le_div_left (Nat.mul_le_mul_left _ hc.2.2.1)
  · exact nat_div_le_div_left (Nat.mul_le_mul_left _ hc.2.2.2)

private theorem predictCoreNs_anti_hw {p1 p2 : FullGpuProfile} (c : CalibParams)
    (k : KernelStaticStats) (t : TileTraceSummary) (effS refB : Nat)
    (hp : profileCapacityLe p1 p2) :
    predictCoreNs p2 c k t effS refB ≤ predictCoreNs p1 c k t effS refB := by
  rcases hp with ⟨hArch, hCu, hClk, hWave, hMaxW, hReg, hSram, hA32, hA16, hSfu, hT2, hT3, hRop,
    hL1Kb, hL1Ln, hL1W, hL1Lat, hL2Kb, hL2Ln, hL2W, hL2Bw, hL2Lat, hDrBw, hDrLat,
    hTW, hTH, hTM, hLch, hBar, hCal⟩
  have hCuClk : max 1 (p1.computeUnits * p1.clockMhz) ≤ max 1 (p2.computeUnits * p2.clockMhz) :=
    nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul hCu hClk)
  have hAW : activeWavesPerCu p1 c k ≤ activeWavesPerCu p2 c k :=
    activeWavesPerCu_mono_hw hWave hMaxW hReg hSram
  have hL1Eff : effectiveL1Lines p1 ≤ effectiveL1Lines p2 := effectiveL1Lines_mono hL1Kb hL1Ln hL1W
  have hL2Eff : effectiveL2Lines p1 ≤ effectiveL2Lines p2 := effectiveL2Lines_mono hL2Kb hL2Ln hL2W
  have hHist := evalReuseHist_anti_cap (max 1 (t.totalTiles / max 1 t.sampledTiles)) hL1Eff hL2Eff t.reuseHist
  unfold predictCoreNs
  have hAlu32 := nat_div_le_div_right (a := (t.totalPixels * refB / 10000 * effS * t.aluF32OpsPerStep * c.vmLoopCpiBps / 1000000) * 1000)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul (nat_mul_le_mul hCu hA32) hClk))
  have hAlu16 := nat_div_le_div_right (a := t.totalPixels * t.aluF16OpsPerPixel * 1000)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul (nat_mul_le_mul hCu hA16) hClk))
  have hSfuN := nat_div_le_div_right (a := t.totalPixels * refB / 10000 * effS * t.sfuOpsPerStep * 10)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul (nat_mul_le_mul hCu hSfu) hClk))
  have hT2N := nat_div_le_div_right (a := t.totalPixels * t.tex2dOpsPerPixel * 100000)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul (nat_mul_le_mul hCu hT2) hClk))
  have hT3N := nat_div_le_div_right (a := t.totalPixels * refB / 10000 * effS * t.tex3dOpsPerStep * 1000)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul (nat_mul_le_mul hCu hT3) hClk))
  have hRopN := nat_div_le_div_right (a := t.ropPixels * 1000)
    (by omega) (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul hRop hClk))
  have hL1Ex : t.l1UniqueLinesPerWave - effectiveL1Lines p2 ≤ t.l1UniqueLinesPerWave - effectiveL1Lines p1 := by omega
  have hL2Acc :
      (evalReuseHist (effectiveL1Lines p2) (effectiveL2Lines p2) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.1 +
        (t.l1UniqueLinesPerWave - effectiveL1Lines p2) * max 1 (t.totalPixels / 64) ≤
      (evalReuseHist (effectiveL1Lines p1) (effectiveL2Lines p1) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.1 +
        (t.l1UniqueLinesPerWave - effectiveL1Lines p1) * max 1 (t.totalPixels / 64) :=
    Nat.add_le_add hHist.2.1 (Nat.mul_le_mul_right _ hL1Ex)
  have hStallNum :
      ((evalReuseHist (effectiveL1Lines p2) (effectiveL2Lines p2) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).1 +
        t.l1UniqueLinesPerWave * max 1 (t.totalPixels / 64)) * p2.l1LatencyCycles +
      ((evalReuseHist (effectiveL1Lines p2) (effectiveL2Lines p2) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.1 +
        (t.l1UniqueLinesPerWave - effectiveL1Lines p2) * max 1 (t.totalPixels / 64)) * p2.l2LatencyCycles +
      (evalReuseHist (effectiveL1Lines p2) (effectiveL2Lines p2) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.2 * p2.dramLatencyCycles ≤
      ((evalReuseHist (effectiveL1Lines p1) (effectiveL2Lines p1) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).1 +
        t.l1UniqueLinesPerWave * max 1 (t.totalPixels / 64)) * p1.l1LatencyCycles +
      ((evalReuseHist (effectiveL1Lines p1) (effectiveL2Lines p1) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.1 +
        (t.l1UniqueLinesPerWave - effectiveL1Lines p1) * max 1 (t.totalPixels / 64)) * p1.l2LatencyCycles +
      (evalReuseHist (effectiveL1Lines p1) (effectiveL2Lines p1) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).2.2 * p1.dramLatencyCycles := by
    have s1 : ((evalReuseHist (effectiveL1Lines p2) (effectiveL2Lines p2) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).1 +
        t.l1UniqueLinesPerWave * max 1 (t.totalPixels / 64)) * p2.l1LatencyCycles ≤
      ((evalReuseHist (effectiveL1Lines p1) (effectiveL2Lines p1) (max 1 (t.totalTiles / max 1 t.sampledTiles)) t.reuseHist).1 +
        t.l1UniqueLinesPerWave * max 1 (t.totalPixels / 64)) * p1.l1LatencyCycles := by
      rw [hHist.1]; exact Nat.mul_le_mul_left _ hL1Lat
    have s2 := nat_mul_le_mul hL2Acc hL2Lat
    have s3 := nat_mul_le_mul hHist.2.2 hDrLat
    omega
  have hStall := nat_div_mono (by omega : 0 < max 1 (activeWavesPerCu p1 c k * max 1 (p1.computeUnits * p1.clockMhz)))
    (Nat.mul_le_mul_right 1000 hStallNum)
    (nat_max_le_max (Nat.le_refl 1) (nat_mul_le_mul hAW hCuClk))
  have hLaunch := nat_div_le_div_left (d := 10000) (Nat.mul_le_mul_right c.launchScaleBps (Nat.mul_le_mul_left k.passCount hLch))
  have hBarr := nat_div_le_div_left (d := 10000) (Nat.mul_le_mul_right c.barrierScaleBps (Nat.mul_le_mul_left k.barrierCount hBar))
  rw [← hArch, ← hL1Ln, ← hL2Ln, ← hTW, ← hTH]
  cases hA : p1.arch with
  | imr =>
    dsimp only
    have hL2Bw := nat_div_mono (by omega : 0 < max 1 p1.l2BwMbps)
      (Nat.mul_le_mul_right 1000 (Nat.add_le_add_right (Nat.mul_le_mul_right p1.l1LineBytes hL2Acc)
        (t.totalPixels * (t.dramBaseBytesPerPx + t.tilePassBytesPerPx))))
      (nat_max_le_max (Nat.le_refl 1) hL2Bw)
    have hDrBw := nat_div_mono (by omega : 0 < max 1 p1.dramBwMbps)
      (Nat.mul_le_mul_right 1000 (Nat.add_le_add_right (Nat.mul_le_mul_right p1.l2LineBytes hHist.2.2)
        (t.totalPixels * (t.dramBaseBytesPerPx + t.tilePassBytesPerPx))))
      (nat_max_le_max (Nat.le_refl 1) hDrBw)
    apply nat_div_le_div_left
    apply nat_mul_le_mul _ hCal
    apply Nat.add_le_add _ hBarr
    apply Nat.add_le_add _ hLaunch
    apply nat_max_le_max
    · omega
    · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hL2Bw hDrBw) hStall) 0
  | tbdr =>
    dsimp only
    have hSpill : t.tilePassBytesPerPx - p2.tileMemBytesPerPixel ≤ t.tilePassBytesPerPx - p1.tileMemBytesPerPixel := by omega
    have hBaseB : t.totalPixels * (t.dramBaseBytesPerPx + (t.tilePassBytesPerPx - p2.tileMemBytesPerPixel)) ≤
                  t.totalPixels * (t.dramBaseBytesPerPx + (t.tilePassBytesPerPx - p1.tileMemBytesPerPixel)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hSpill _)
    have hL2Bw := nat_div_mono (by omega : 0 < max 1 p1.l2BwMbps)
      (Nat.mul_le_mul_right 1000 (Nat.add_le_add (Nat.mul_le_mul_right p1.l1LineBytes hL2Acc) hBaseB))
      (nat_max_le_max (Nat.le_refl 1) hL2Bw)
    have hDrBw := nat_div_mono (by omega : 0 < max 1 p1.dramBwMbps)
      (Nat.mul_le_mul_right 1000 (Nat.add_le_add (Nat.mul_le_mul_right p1.l2LineBytes hHist.2.2) hBaseB))
      (nat_max_le_max (Nat.le_refl 1) hDrBw)
    have hSetup := nat_div_le_div_right (a := (t.totalPixels + max 1 (p1.tileWidth * p1.tileHeight) - 1) / max 1 (p1.tileWidth * p1.tileHeight) * 250000)
      (by omega) hCuClk
    apply nat_div_le_div_left
    apply nat_mul_le_mul _ hCal
    apply Nat.add_le_add _ hBarr
    apply Nat.add_le_add _ hLaunch
    apply nat_max_le_max
    · omega
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hL2Bw hDrBw) hStall) hSetup

-- ============================================================================
-- Section 5: Concrete `isRealisticRegime` Bottleneck Witnesses (29 + 4 + 4 + Physics)
-- ============================================================================

/-- Minimal zero-op trace in `isRealisticRegime` for isolating single-pipeline bottlenecks. -/
private def zeroTrace : TileTraceSummary := {
  totalTiles := 900
  sampledTiles := 16
  totalPixels := 230400
  needsRefineBps := 10000
  laneSteps := List.replicate 64 16
  wcetStepsPerLane := 32
  aluF32OpsPerStep := 0
  aluF16OpsPerPixel := 0
  sfuOpsPerStep := 0
  tex2dOpsPerPixel := 0
  tex3dOpsPerStep := 0
  ropPixels := 0
  l1UniqueLinesPerWave := 0
  reuseHist := []
  dramBaseBytesPerPx := 0
  tilePassBytesPerPx := 0
}

private def lightKernel : KernelStaticStats := {
  liveScalarRegs := 16
  workgroupSramBytes := 0
  workgroupThreads := 64
  passCount := 1
  barrierCount := 0
}

private theorem realistic_mk (k : KernelStaticStats) (t : TileTraceSummary)
    (hk1 : k.workgroupThreads = 64) (hk2 : k.liveScalarRegs ≤ 512)
    (hk3 : k.passCount ≤ 32) (hk4 : k.barrierCount ≤ 64)
    (ht1 : t.totalTiles = 900) (ht2 : t.sampledTiles = 16) (ht3 : t.totalPixels = 230400)
    (ht4 : t.laneSteps.length = 64) (ht5 : t.wcetStepsPerLane ≤ 512)
    (ht6 : t.aluF32OpsPerStep ≤ 4096) (ht7 : t.aluF16OpsPerPixel ≤ 4096)
    (ht8 : t.sfuOpsPerStep ≤ 512) (ht9 : t.tex2dOpsPerPixel ≤ 256)
    (ht10 : t.tex3dOpsPerStep ≤ 256) (ht11 : t.ropPixels ≤ t.totalPixels * 8)
    (ht12 : t.l1UniqueLinesPerWave ≤ 4096) (ht13 : t.dramBaseBytesPerPx ≤ 1024)
    (ht14 : t.tilePassBytesPerPx ≤ 512) (ht15 : t.reuseHist.length ≤ 16)
    (ht16 : reuseHistInBounds t.reuseHist = true) :
    isRealisticRegime k t :=
  ⟨hk1, hk2, hk3, hk4, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10,
   ht11, ht12, ht13, ht14, ht15, ht16⟩

local macro "prove_realistic" : tactic =>
  `(tactic| exact realistic_mk _ _ rfl (by decide) (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem all_fields_elastic_proof (f : GpuProfileField) :
    ∃ k t, k.valid = true ∧ t.valid = true ∧ isRealisticRegime k t ∧
      shiftedAtLeast5Pct
        (runtimeGpuSimImpl.predictFrameExpectedNs refProfile refCalib k t)
        (runtimeGpuSimImpl.predictFrameExpectedNs (perturbProfileField refProfile f) refCalib k t) := by
  cases f with
  | computeUnits =>
    refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | clockMhz =>
    refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | waveWidth =>
    refine ⟨lightKernel, splitHalfWaveTrace, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | maxWavesPerCu =>
    refine ⟨{ lightKernel with liveScalarRegs := 8, workgroupSramBytes := 0 },
            { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | regFileKbPerCu =>
    refine ⟨{ lightKernel with liveScalarRegs := 256, workgroupSramBytes := 0 },
            { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | maxWorkgroupSramKbPerCu =>
    refine ⟨{ lightKernel with liveScalarRegs := 8, workgroupSramBytes := 8192 },
            { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | aluF32PerCuCycle =>
    refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | aluF16PerCuCycle =>
    refine ⟨lightKernel, { zeroTrace with aluF16OpsPerPixel := 4096 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | sfuPerCuCycle =>
    refine ⟨lightKernel, { zeroTrace with sfuOpsPerStep := 256 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | tex2dPerCuCycleX100 =>
    refine ⟨lightKernel, { zeroTrace with tex2dOpsPerPixel := 256 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | tex3dPerCuCycleX100 =>
    refine ⟨lightKernel, { zeroTrace with tex3dOpsPerStep := 128 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | ropPixelsPerCycle =>
    refine ⟨lightKernel, { zeroTrace with ropPixels := 230400 * 8 }, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l1KbPerCu =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 300, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l1LineBytes =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 300, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l1Ways =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 380, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l1LatencyCycles =>
    refine ⟨{ lightKernel with liveScalarRegs := 256 },
            { zeroTrace with reuseHist := [{ distanceLines := 32, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l2Kb =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 2500, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l2LineBytes =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 2500, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l2Ways =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 3200, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l2BwMbps =>
    refine ⟨lightKernel, { zeroTrace with reuseHist := [{ distanceLines := 500, accessCount := 10000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | l2LatencyCycles =>
    refine ⟨{ lightKernel with liveScalarRegs := 256 },
            { zeroTrace with reuseHist := [{ distanceLines := 500, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | dramBwMbps =>
    refine ⟨lightKernel, { zeroTrace with dramBaseBytesPerPx := 1024 },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | dramLatencyCycles =>
    refine ⟨{ lightKernel with liveScalarRegs := 256 },
            { zeroTrace with reuseHist := [{ distanceLines := 5000, accessCount := 5000000 }] },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | tileWidth =>
    refine ⟨lightKernel, zeroTrace, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | tileHeight =>
    refine ⟨lightKernel, zeroTrace, by decide, by decide, by prove_realistic, by decide, by decide⟩
  | tileMemBytesPerPixel =>
    refine ⟨lightKernel, { zeroTrace with tilePassBytesPerPx := 32 },
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | launchOverheadNs =>
    refine ⟨{ lightKernel with passCount := 32, barrierCount := 0 }, zeroTrace,
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | barrierOverheadNs =>
    refine ⟨{ lightKernel with passCount := 1, barrierCount := 64 }, zeroTrace,
            by decide, by decide, by prove_realistic, by decide, by decide⟩
  | calibrationScaleBps =>
    refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 },
            by decide, by decide, by prove_realistic, by decide, by decide⟩

-- ============================================================================
-- Section 6: Assembly of `verifiedGpuSimRuntime : VerifiedGpuSim runtimeGpuSimImpl`
-- ============================================================================

/-- Complete Pure-Kernel soundness proof binding production `Wrela.Impl.Sim.ArchModel.runtimeGpuSimImpl`
    to ALL `25` laws of `Wrela.Spec.Epoch3.GpuSim.VerifiedGpuSim`. -/
theorem verifiedGpuSimRuntime : VerifiedGpuSim runtimeGpuSimImpl where
  wcet_ge_expected := by
    intro p c k t hp _ _ ht
    simp only [FullGpuProfile.valid, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [TileTraceSummary.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hWave := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hLenPos : 0 < t.laneSteps.length := ht.1.1.2
    have hLenMod : t.laneSteps.length % 64 = 0 := beq_iff_eq.mp ht.1.2
    have ⟨hWPos, hWMod⟩ := wave_divides_len hWave hLenMod
    have hSteps : effectiveWaveStepsX100 t.laneSteps p.waveWidth ≤ t.wcetStepsPerLane * 100 :=
      effectiveWaveStepsX100_le_bound hLenPos hWPos hWMod ht.2
    have hRef : t.needsRefineBps ≤ 10000 := ht.1.1.1.2
    exact predictCoreNs_mono_steps_refine p c k t hSteps hRef
  expected_indep_of_wcet_steps := by
    intro p c k t w _ _ _ _ _; rfl
  wcet_matches_expected_at_uniform_max := by
    intro p c k t hp _ _ ht hRef hall
    simp only [FullGpuProfile.valid, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [TileTraceSummary.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hWave := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have ⟨hWPos, hWMod⟩ := wave_divides_len hWave (beq_iff_eq.mp ht.1.2)
    have hEq := effectiveWaveStepsX100_const ht.1.1.2 hWPos hWMod hall
    change predictCoreNs p c k t (t.wcetStepsPerLane * 100) 10000 =
           predictCoreNs p c k t (effectiveWaveStepsX100 t.laneSteps p.waveWidth) t.needsRefineBps
    rw [hEq, hRef]
  wcet_steps_elastic := by
    refine ⟨by decide, by decide, by decide⟩
  mono_ops_expected := by
    intro p c k t1 t2 _ _ _ _ _ ht
    exact predictCoreNs_mono_trace p c k ht
      (effectiveWaveStepsX100_mono p.waveWidth ht.2.2.2.2.1) ht.2.2.2.1
  mono_ops_wcet := by
    intro p c k t1 t2 _ _ _ _ _ ht
    exact predictCoreNs_mono_trace p c k ht (Nat.mul_le_mul_right 100 ht.2.2.2.2.2.1) (Nat.le_refl 10000)
  mono_kernel_expected := by
    intro p c k1 k2 t _ _ _ _ _ hk
    exact predictCoreNs_mono_kernel p c t _ _ hk
  mono_kernel_wcet := by
    intro p c k1 k2 t _ _ _ _ _ hk
    exact predictCoreNs_mono_kernel p c t _ _ hk
  mono_calib_expected := by
    intro p c1 c2 k t _ _ _ _ _ hc
    exact predictCoreNs_mono_calib p k t _ _ hc
  mono_calib_wcet := by
    intro p c1 c2 k t _ _ _ _ _ hc
    exact predictCoreNs_mono_calib p k t _ _ hc
  anti_mono_hw_expected := by
    intro p1 p2 c k t _ _ _ _ _ hp
    change predictCoreNs p2 c k t (effectiveWaveStepsX100 t.laneSteps p2.waveWidth) t.needsRefineBps ≤
           predictCoreNs p1 c k t (effectiveWaveStepsX100 t.laneSteps p1.waveWidth) t.needsRefineBps
    rw [← hp.2.2.2.1]
    exact predictCoreNs_anti_hw c k t _ _ hp
  anti_mono_hw_wcet := by
    intro p1 p2 c k t _ _ _ _ _ hp
    exact predictCoreNs_anti_hw c k t _ _ hp
  all_fields_elastic := all_fields_elastic_proof
  simt_wave_divergence := by
    refine ⟨by decide, ⟨by decide, by decide, by decide⟩⟩
  sram_occupancy_decoupled := by
    intro p c k t sramKb _ _ _ _ _ hSram0
    change predictCoreNs { p with maxWorkgroupSramKbPerCu := sramKb } c k t _ _ = predictCoreNs p c k t _ _
    have hAW : activeWavesPerCu { p with maxWorkgroupSramKbPerCu := sramKb } c k = activeWavesPerCu p c k := by
      unfold activeWavesPerCu; simp [hSram0]
    unfold predictCoreNs
    dsimp only
    rw [hAW]; rfl
  imr_ignores_tile_params := by
    intro p c k t tw th tm _ _ _ _ hImr
    change predictCoreNs { p with tileWidth := tw, tileHeight := th, tileMemBytesPerPixel := tm } c k t _ _ =
           predictCoreNs p c k t _ _
    unfold predictCoreNs
    simp only [hImr]; rfl
  tbdr_zero_tile_traffic_ignores_tile_mem := by
    intro p c k t tm _ _ _ _ hTbdr _ hZero
    change predictCoreNs { p with tileMemBytesPerPixel := tm } c k t _ _ = predictCoreNs p c k t _ _
    unfold predictCoreNs
    simp only [hTbdr, hZero, Nat.zero_sub]; rfl
  barrier_overhead_decoupled := by
    intro p c k t bNs bScale _ _ _ _ _ _ hBar0
    change predictCoreNs { p with barrierOverheadNs := bNs } { c with barrierScaleBps := bScale } k t _ _ =
           predictCoreNs p c k t _ _
    have hAW : activeWavesPerCu { p with barrierOverheadNs := bNs } { c with barrierScaleBps := bScale } k =
        activeWavesPerCu p c k := rfl
    unfold predictCoreNs
    simp only [hBar0, Nat.zero_mul, Nat.zero_div]
    rw [hAW]; rfl
  cache_reuse_tier_elastic := by
    refine ⟨lightKernel, zeroTrace, 32, 5000, 5000000,
      by decide, by decide, by decide, by prove_realistic, by prove_realistic, by decide,
      ⟨by decide, by decide, by decide⟩⟩
  needs_refine_elastic := by
    refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 },
      by decide, by decide, by decide, by prove_realistic, by prove_realistic,
      ⟨by decide, by decide, by decide⟩⟩
  all_calib_fields_elastic := by
    intro cf; cases cf with
    | vmLoopCpiBps =>
      refine ⟨lightKernel, { zeroTrace with aluF32OpsPerStep := 512 },
        by decide, by decide, by prove_realistic, ⟨by decide, by decide, by decide⟩⟩
    | regPackFactorBps =>
      refine ⟨{ lightKernel with liveScalarRegs := 256, workgroupSramBytes := 0 },
        { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
        by decide, by decide, by prove_realistic, ⟨by decide, by decide, by decide⟩⟩
    | launchScaleBps =>
      refine ⟨{ lightKernel with passCount := 32, barrierCount := 0 }, zeroTrace,
        by decide, by decide, by prove_realistic, ⟨by decide, by decide, by decide⟩⟩
    | barrierScaleBps =>
      refine ⟨{ lightKernel with passCount := 1, barrierCount := 64 }, zeroTrace,
        by decide, by decide, by prove_realistic, ⟨by decide, by decide, by decide⟩⟩
  all_kernel_fields_elastic := by
    intro kf; cases kf with
    | liveScalarRegs =>
      refine ⟨{ lightKernel with liveScalarRegs := 256, workgroupSramBytes := 0 },
        { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
        by decide, by decide, by decide, by prove_realistic, by prove_realistic,
        ⟨by decide, by decide, by decide⟩⟩
    | workgroupSramBytes =>
      refine ⟨{ lightKernel with liveScalarRegs := 8, workgroupSramBytes := 6144 },
        { zeroTrace with reuseHist := [{ distanceLines := 100, accessCount := 5000000 }] },
        by decide, by decide, by decide, by prove_realistic, by prove_realistic,
        ⟨by decide, by decide, by decide⟩⟩
    | passCount =>
      refine ⟨{ lightKernel with passCount := 16, barrierCount := 0 }, zeroTrace,
        by decide, by decide, by decide, by prove_realistic, by prove_realistic,
        ⟨by decide, by decide, by decide⟩⟩
    | barrierCount =>
      refine ⟨{ lightKernel with passCount := 1, barrierCount := 32 }, zeroTrace,
        by decide, by decide, by decide, by prove_realistic, by prove_realistic,
        ⟨by decide, by decide, by decide⟩⟩
  baseline_workload_elastic := ⟨by decide, by decide, by decide⟩
  baseline_calib_elastic := ⟨by decide, by decide, by decide⟩
  arch_distinguishes_tbdr_imr := by
    refine ⟨lightKernel, { zeroTrace with tilePassBytesPerPx := 32 },
      by decide, by decide, by prove_realistic, by decide, ⟨by decide, by decide, by decide⟩⟩

/-- Parametric scene-ID invariance theorem for production `runtimeGpuSimImpl`. -/
theorem runtimeGpuSim_sceneIdInvariant :
    sceneIdInvariant (fun _ p c k t => runtimeGpuSimImpl.predictFrameExpectedNs p c k t) :=
  fun _ _ _ _ _ _ => rfl

end Wrela.Proof.Epoch3.GpuSim
