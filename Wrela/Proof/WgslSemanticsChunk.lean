/-
Compositional Scanner-Splitting Lemmas for Fast Pure-Kernel WGSL Verification
(`Wrela.Proof.WgslSemanticsChunk`).

Pure-Kernel Tier (zero `bv_decide`, zero `Lean.*`, zero `Mathlib.*`, zero `sorry`, zero wildcards).
Proves exact append-composition laws over `List Nat` for every pass in
`Wrela.Spec.WgslSemantics.checkEmittedWgslNats`, allowing `Wrela.Proof.WgslSemantics` to verify
shared chunks (`computeBindingsHeader`, `fluxAluHelper`, `fluxExecProgHelper`) ONCE in short
`<= 300`-char slices so `lean`, `leanchecker-paranoid`, and `nanoda_bin` all finish in seconds.
-/

import Wrela.Spec.WgslSemantics
import Wrela.Impl.Wgsl.EmitWgsl

namespace Wrela.Proof.WgslSemanticsChunk

open Wrela.Spec.WgslSemantics

-- ============================================================================
-- Section 1: Boundary Non-Crossing Lemma for `natListStartsWith`
-- ============================================================================

theorem natListStartsWith_append_of_mem_not_mem (a b pat : List Nat) (t : Nat)
    (hMem : t ∈ a) (hNotMem : t ∉ pat) :
    natListStartsWith (a ++ b) pat = natListStartsWith a pat := by
  induction a generalizing pat with
  | nil => cases hMem
  | cons x xs ih =>
    cases pat with
    | nil => simp [natListStartsWith]
    | cons y ys =>
      simp only [List.cons_append]
      conv => lhs; rw [natListStartsWith]
      conv => rhs; rw [natListStartsWith]
      rcases List.mem_cons.mp hMem with rfl | hInXs
      · have hNe : t ≠ y := fun h => hNotMem (h ▸ List.mem_cons_self)
        have hBeq : Nat.beq t y = false := beq_false_of_ne hNe
        simp only [hBeq, Bool.false_and]
      · have hNotYs : t ∉ ys := fun h => hNotMem (List.mem_cons_of_mem y h)
        rw [ih ys hInXs hNotYs]

theorem natListStartsWith_len_lt (l p : List Nat) (t : Nat)
    (hp : natListStartsWith l p = true) (hMem : t ∈ l) (hNotMem : t ∉ p) :
    p.length < l.length := by
  induction l generalizing p with
  | nil => cases hMem
  | cons u us ih =>
    cases p with
    | nil => simp
    | cons v vs =>
      unfold natListStartsWith at hp
      simp only [Bool.and_eq_true] at hp
      rcases List.mem_cons.mp hMem with rfl | hInUs
      · have hEq : t = v := beq_iff_eq.mp hp.1
        exact absurd (hEq ▸ List.mem_cons_self) hNotMem
      · have h := ih vs hp.2 hInUs (fun h => hNotMem (List.mem_cons_of_mem v h))
        simp at h ⊢
        omega

theorem natListStartsWith_append_true (a b pat : List Nat)
    (h : natListStartsWith a pat = true) :
    natListStartsWith (a ++ b) pat = true := by
  induction a generalizing pat with
  | nil =>
    cases pat with
    | nil => simp [natListStartsWith]
    | cons _ _ => simp [natListStartsWith] at h
  | cons x xs ih =>
    cases pat with
    | nil => simp [natListStartsWith]
    | cons y ys =>
      unfold natListStartsWith at h ⊢
      simp only [List.cons_append, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih ys h.2⟩

/-- When `a` ends with terminator `t` (`;` = 59 or `}` = 125) and `t ∉ pat`,
    every non-empty suffix of `a` contains `t`, so `pat` cannot cross the `a ++ b` boundary. -/
theorem natListContainsSub_append_term (a b pat : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotMem : t ∉ pat) (hNe : pat ≠ []) :
    natListContainsSub (a ++ b) pat = (natListContainsSub a pat || natListContainsSub b pat) := by
  induction a with
  | nil => simp at hLast
  | cons x xs ih =>
    cases pat with
    | nil => exact absurd rfl hNe
    | cons y ys =>
      have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
      have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b (y :: ys) t hTIn hNotMem
      unfold natListStartsWith at hSw
      simp only [List.cons_append] at hSw ⊢
      conv => lhs; rw [natListContainsSub]
      conv => rhs; lhs; rw [natListContainsSub]
      rw [hSw]
      cases xs with
      | nil =>
        simp only [List.nil_append, List.getLast?_singleton, Option.some.injEq] at hLast ⊢
        subst hLast
        have hNeXY : x ≠ y := fun h => hNotMem (h ▸ List.mem_cons_self)
        have hBeq : Nat.beq x y = false := beq_false_of_ne hNeXY
        simp only [hBeq, Bool.false_and, Bool.false_or]
        rfl
      | cons x2 xs2 =>
        have hLast' : (x2 :: xs2).getLast? = some t := by
          simpa [List.getLast?_cons_cons] using hLast
        rw [ih hLast']
        cases (Nat.beq x y && natListStartsWith (x2 :: xs2) ys) <;> simp

theorem natListContainsSub_append_right (a b pat : List Nat)
    (h : natListContainsSub b pat = true) :
    natListContainsSub (a ++ b) pat = true := by
  induction a with
  | nil => exact h
  | cons x xs ih =>
    cases pat with
    | nil => simp [natListContainsSub]
    | cons y ys =>
      simp only [List.cons_append]
      conv => lhs; rw [natListContainsSub]
      simp only [Bool.or_eq_true]
      right
      exact ih

theorem natListContainsSub_append_left (a b pat : List Nat)
    (h : natListContainsSub a pat = true) :
    natListContainsSub (a ++ b) pat = true := by
  induction a with
  | nil =>
    cases pat with
    | nil => simp [natListContainsSub]
    | cons _ _ => simp [natListContainsSub] at h
  | cons x xs ih =>
    cases pat with
    | nil => simp [natListContainsSub]
    | cons y ys =>
      simp only [List.cons_append]
      unfold natListContainsSub at h
      conv => lhs; rw [natListContainsSub]
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with hHit | hTail
      · left
        exact natListStartsWith_append_true (x :: xs) b (y :: ys) hHit
      · right
        exact ih hTail

-- ============================================================================
-- Section 2: `stripWgslCommentsNat` & `normalizeWgslWsNat` Append Laws
-- ============================================================================

private theorem stripWgslCommentsNat_acc (st : WgslCommentState) (acc xs : List Nat) :
    stripWgslCommentsNat st acc xs = (stripWgslCommentsNat st [] xs).map (acc.reverse ++ ·) := by
  induction xs generalizing st acc with
  | nil =>
    cases st <;> simp [stripWgslCommentsNat, List.reverse_cons]
  | cons c rest ih =>
    conv => lhs; rw [stripWgslCommentsNat.eq_def]
    conv => rhs; arg 2; rw [stripWgslCommentsNat.eq_def]
    cases st with
    | normal =>
      dsimp only
      split
      · exact ih .seenSlash acc
      · rw [ih .normal (c :: acc), ih .normal [c]]
        cases stripWgslCommentsNat .normal [] rest <;> simp [List.reverse_cons, List.append_assoc]
    | seenSlash =>
      dsimp only
      split
      · exact ih .inLine acc
      · split
        · exact ih (.inBlock 1) acc
        · rw [ih .normal (c :: 47 :: acc), ih .normal [c, 47]]
          cases stripWgslCommentsNat .normal [] rest <;> simp [List.reverse_cons, List.append_assoc]
    | inLine =>
      dsimp only
      split
      · rw [ih .normal (32 :: acc), ih .normal [32]]
        cases stripWgslCommentsNat .normal [] rest <;> simp [List.reverse_cons, List.append_assoc]
      · exact ih .inLine acc
    | inBlock d =>
      dsimp only
      split
      · exact ih (.inBlockSlash d) acc
      · split
        · exact ih (.inBlockStar d) acc
        · exact ih (.inBlock d) acc
    | inBlockSlash d =>
      dsimp only
      split
      · exact ih (.inBlock (d + 1)) acc
      · split
        · exact ih (.inBlockSlash d) acc
        · exact ih (.inBlock d) acc
    | inBlockStar d =>
      dsimp only
      split
      · split
        · rw [ih .normal (32 :: acc), ih .normal [32]]
          cases stripWgslCommentsNat .normal [] rest <;> simp [List.reverse_cons, List.append_assoc]
        · exact ih (.inBlock (d - 1)) acc
      · split
        · exact ih (.inBlockStar d) acc
        · exact ih (.inBlock d) acc

private theorem stripWgslCommentsNat_append_nl_aux (a b : List Nat) :
    a.getLast? = some 10 →
    ∀ (st : WgslCommentState) (a' : List Nat),
      stripWgslCommentsNat st [] a = some a' →
      stripWgslCommentsNat st [] (a ++ b) = (stripWgslCommentsNat .normal [] b).map (a' ++ ·) := by
  induction a with
  | nil => intro h; simp at h
  | cons c rest ih =>
    intro hLast st a' hA
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp only [List.singleton_append]
      cases st with
      | normal =>
        unfold stripWgslCommentsNat at hA
        conv => lhs; rw [stripWgslCommentsNat]
        simp only [show Nat.beq 10 47 = false by rfl, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        simp only [stripWgslCommentsNat, List.reverse_cons, List.reverse_nil, List.nil_append,
          Option.some.injEq] at hA
        subst hA
        rw [stripWgslCommentsNat_acc]
        simp
      | seenSlash =>
        unfold stripWgslCommentsNat at hA
        conv => lhs; rw [stripWgslCommentsNat]
        simp only [show Nat.beq 10 47 = false by rfl, show Nat.beq 10 42 = false by rfl,
          Bool.false_eq_true, ↓reduceIte] at hA ⊢
        simp only [stripWgslCommentsNat, List.reverse_cons, List.reverse_nil, List.nil_append,
          Option.some.injEq] at hA
        subst hA
        rw [stripWgslCommentsNat_acc]
        simp
      | inLine =>
        unfold stripWgslCommentsNat at hA
        conv => lhs; rw [stripWgslCommentsNat]
        simp only [show Nat.beq 10 10 = true by rfl, Bool.true_or, ↓reduceIte] at hA ⊢
        simp only [stripWgslCommentsNat, List.reverse_cons, List.reverse_nil, List.nil_append,
          Option.some.injEq] at hA
        subst hA
        rw [stripWgslCommentsNat_acc]
        simp
      | inBlock d => simp [stripWgslCommentsNat] at hA
      | inBlockSlash d => simp [stripWgslCommentsNat] at hA
      | inBlockStar d => simp [stripWgslCommentsNat] at hA
    | cons c2 rest2 =>
      have hLast' : (c2 :: rest2).getLast? = some 10 := by
        simpa [List.getLast?_cons_cons] using hLast
      simp only [List.cons_append]
      unfold stripWgslCommentsNat at hA
      conv => lhs; rw [stripWgslCommentsNat.eq_def]
      cases st with
      | normal =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]
          exact ih hLast' .seenSlash a' hA
        · rename_i hNe; simp only [hNe]
          rw [stripWgslCommentsNat_acc .normal [c] (c2 :: rest2)] at hA
          cases hSub : stripWgslCommentsNat .normal [] (c2 :: rest2) with
          | none => simp [hSub] at hA
          | some sub =>
            simp only [hSub, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, Option.some.injEq] at hA
            subst hA
            rw [stripWgslCommentsNat_acc .normal [c] (c2 :: (rest2 ++ b))]
            have hIh := ih hLast' .normal sub hSub
            simp only [List.cons_append] at hIh
            rw [hIh]
            cases stripWgslCommentsNat .normal [] b <;> simp
      | seenSlash =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]
          exact ih hLast' .inLine a' hA
        · rename_i hNe; simp only [hNe]
          split at hA
          · rename_i hEq2; simp only [hEq2, ↓reduceIte]
            exact ih hLast' (.inBlock 1) a' hA
          · rename_i hNe2; simp only [hNe2]
            rw [stripWgslCommentsNat_acc .normal [c, 47] (c2 :: rest2)] at hA
            cases hSub : stripWgslCommentsNat .normal [] (c2 :: rest2) with
            | none => simp [hSub] at hA
            | some sub =>
              simp only [hSub, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, Option.some.injEq] at hA
              subst hA
              rw [stripWgslCommentsNat_acc .normal [c, 47] (c2 :: (rest2 ++ b))]
              have hIh := ih hLast' .normal sub hSub
              simp only [List.cons_append] at hIh
              rw [hIh]
              cases stripWgslCommentsNat .normal [] b <;> simp
      | inLine =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]
          rw [stripWgslCommentsNat_acc .normal [32] (c2 :: rest2)] at hA
          cases hSub : stripWgslCommentsNat .normal [] (c2 :: rest2) with
          | none => simp [hSub] at hA
          | some sub =>
            simp only [hSub, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, Option.some.injEq] at hA
            subst hA
            rw [stripWgslCommentsNat_acc .normal [32] (c2 :: (rest2 ++ b))]
            have hIh := ih hLast' .normal sub hSub
            simp only [List.cons_append] at hIh
            rw [hIh]
            cases stripWgslCommentsNat .normal [] b <;> simp
        · rename_i hNe; simp only [hNe]
          exact ih hLast' .inLine a' hA
      | inBlock d =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]; exact ih hLast' (.inBlockSlash d) a' hA
        · rename_i hNe; simp only [hNe]
          split at hA
          · rename_i hEq2; simp only [hEq2, ↓reduceIte]; exact ih hLast' (.inBlockStar d) a' hA
          · rename_i hNe2; simp only [hNe2]; exact ih hLast' (.inBlock d) a' hA
      | inBlockSlash d =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]; exact ih hLast' (.inBlock (d + 1)) a' hA
        · rename_i hNe; simp only [hNe]
          split at hA
          · rename_i hEq2; simp only [hEq2, ↓reduceIte]; exact ih hLast' (.inBlockSlash d) a' hA
          · rename_i hNe2; simp only [hNe2]; exact ih hLast' (.inBlock d) a' hA
      | inBlockStar d =>
        dsimp only at hA ⊢
        split at hA
        · rename_i hEq; simp only [hEq, ↓reduceIte]
          split at hA
          · rename_i hLe; simp only [hLe, ↓reduceIte]
            rw [stripWgslCommentsNat_acc .normal [32] (c2 :: rest2)] at hA
            cases hSub : stripWgslCommentsNat .normal [] (c2 :: rest2) with
            | none => simp [hSub] at hA
            | some sub =>
              simp only [hSub, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append, Option.some.injEq] at hA
              subst hA
              rw [stripWgslCommentsNat_acc .normal [32] (c2 :: (rest2 ++ b))]
              have hIh := ih hLast' .normal sub hSub
              simp only [List.cons_append] at hIh
              rw [hIh]
              cases stripWgslCommentsNat .normal [] b <;> simp
          · rename_i hGt; simp only [hGt]
            exact ih hLast' (.inBlock (d - 1)) a' hA
        · rename_i hNe; simp only [hNe]
          split at hA
          · rename_i hEq2; simp only [hEq2, ↓reduceIte]; exact ih hLast' (.inBlockStar d) a' hA
          · rename_i hNe2; simp only [hNe2]; exact ih hLast' (.inBlock d) a' hA

theorem stripWgslCommentsNat_append_nl (a b a' : List Nat)
    (hLast : a.getLast? = some 10) (hA : stripWgslCommentsNat .normal [] a = some a') :
    stripWgslCommentsNat .normal [] (a ++ b) = (stripWgslCommentsNat .normal [] b).map (a' ++ ·) :=
  stripWgslCommentsNat_append_nl_aux a b hLast .normal a' hA

private theorem normalizeWgslWsNat_acc (ps pw : Bool) (acc xs : List Nat) :
    normalizeWgslWsNat ps pw acc xs = acc.reverse ++ normalizeWgslWsNat ps pw [] xs := by
  induction xs generalizing ps pw acc with
  | nil => simp [normalizeWgslWsNat]
  | cons c rest ih =>
    conv => lhs; rw [normalizeWgslWsNat]
    conv => rhs; rhs; rw [normalizeWgslWsNat]
    dsimp only
    split
    · exact ih true pw acc
    · split
      · rw [ih false (isWgslWordNat c) (c :: 32 :: acc), ih false (isWgslWordNat c) [c, 32]]
        simp [List.reverse_cons, List.append_assoc]
      · rw [ih false (isWgslWordNat c) (c :: acc), ih false (isWgslWordNat c) [c]]
        simp [List.reverse_cons, List.append_assoc]

/-- Appending after a chunk `a` whose last non-whitespace char is non-word (`;` = 59 or `}` = 125)
    splits `normalizeWgslWsNat` cleanly! -/
theorem normalizeWgslWsNat_append_of_ends_nonword_ws (a b : List Nat) (t : Nat)
    (hT : isWgslWsNat t = false ∧ isWgslWordNat t = false)
    (hSplit : ∃ pre ws, a = pre ++ t :: ws ∧ ws.all isWgslWsNat = true) :
    ∀ ps pw,
      normalizeWgslWsNat ps pw [] (a ++ b) =
        normalizeWgslWsNat ps pw [] a ++ normalizeWgslWsNat false false [] b := by
  rcases hSplit with ⟨pre, ws, rfl, hWs⟩
  have hWsNil : ∀ (l : List Nat), l.all isWgslWsNat = true → ∀ ps,
      normalizeWgslWsNat ps false [] (l ++ b) = normalizeWgslWsNat false false [] b ∧
      normalizeWgslWsNat ps false [] l = [] := by
    intro l hl
    induction l with
    | nil =>
      intro ps
      have hPs : normalizeWgslWsNat ps false [] b = normalizeWgslWsNat false false [] b := by
        induction b generalizing ps with
        | nil => rfl
        | cons x xs ihb =>
          conv => lhs; rw [normalizeWgslWsNat]
          conv => rhs; rw [normalizeWgslWsNat]
          dsimp only
          split
          · rfl
          · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hPs, rfl⟩
    | cons x xs ih =>
      intro ps
      simp only [List.all_cons, Bool.and_eq_true] at hl
      simp only [List.cons_append]
      constructor
      · conv => lhs; rw [normalizeWgslWsNat]
        simp only [hl.1, ↓reduceIte]
        exact (ih hl.2 true).1
      · conv => lhs; rw [normalizeWgslWsNat]
        simp only [hl.1, ↓reduceIte]
        exact (ih hl.2 true).2
  induction pre with
  | nil =>
    intro ps pw
    simp only [List.nil_append, List.cons_append]
    conv => lhs; rw [normalizeWgslWsNat]
    conv => rhs; lhs; rw [normalizeWgslWsNat]
    simp only [hT.1, hT.2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [normalizeWgslWsNat_acc false false [t] (ws ++ b), normalizeWgslWsNat_acc false false [t] ws]
    rcases hWsNil ws hWs false with ⟨h1, h2⟩
    rw [h1, h2]
    simp
  | cons c rest ih =>
    intro ps pw
    simp only [List.cons_append]
    conv => lhs; rw [normalizeWgslWsNat]
    conv => rhs; lhs; rw [normalizeWgslWsNat]
    dsimp only
    split
    · exact ih true pw
    · split
      · rw [normalizeWgslWsNat_acc false (isWgslWordNat c) [c, 32] ((rest ++ t :: ws) ++ b),
            normalizeWgslWsNat_acc false (isWgslWordNat c) [c, 32] (rest ++ t :: ws), ih]
        simp
      · rw [normalizeWgslWsNat_acc false (isWgslWordNat c) [c] ((rest ++ t :: ws) ++ b),
            normalizeWgslWsNat_acc false (isWgslWordNat c) [c] (rest ++ t :: ws), ih]
        simp

-- ============================================================================
-- Section 3: Scanner Append Laws (`countSubNatAux`, `hasWordPrefixNat`, `checkBindingsSinglePass`,
--            `checkUniformNoShadowSinglePass`, `sumWorkgroupSramBytesNat`, `hasIndexedAssignNat`,
--            `extractComputeMainBodyNat`)
-- ============================================================================

private theorem countSubNatAux_append_term_aux (pat : List Nat) (t : Nat)
    (hNotMem : t ∉ pat) (hNe : pat ≠ []) :
    ∀ (a b : List Nat) (skip : Nat),
      a.getLast? = some t →
      skip < a.length →
      countSubNatAux pat skip (a ++ b) = countSubNatAux pat skip a + countSubNatAux pat 0 b
  | [], _, _, hLast, _ => by simp at hLast
  | x :: xs, b, skip + 1, hLast, hSk => by
    cases xs with
    | nil => simp at hSk
    | cons x2 xs2 =>
      have hLast' : (x2 :: xs2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      simp only [List.cons_append]
      conv => lhs; rw [countSubNatAux]
      conv => rhs; lhs; rw [countSubNatAux]
      exact countSubNatAux_append_term_aux pat t hNotMem hNe (x2 :: xs2) b skip hLast' (by simp at hSk ⊢; omega)
  | x :: xs, b, 0, hLast, _ => by
    cases pat with
    | nil => exact absurd rfl hNe
    | cons y ys =>
      have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
      have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b (y :: ys) t hTIn hNotMem
      unfold natListStartsWith at hSw
      simp only [List.cons_append] at hSw ⊢
      conv => lhs; rw [countSubNatAux]
      conv => rhs; lhs; rw [countSubNatAux]
      rw [hSw]
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hLast
        subst hLast
        have hNeXY : x ≠ y := fun h => hNotMem (h ▸ List.mem_cons_self)
        have hBeq : Nat.beq x y = false := beq_false_of_ne hNeXY
        simp only [hBeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have hZero : countSubNatAux (y :: ys) 0 [] = 0 := rfl
        rw [hZero, Nat.zero_add]
      | cons x2 xs2 =>
        have hLast' : (x2 :: xs2).getLast? = some t := by
          simpa [List.getLast?_cons_cons] using hLast
        by_cases hHit : (Nat.beq x y && natListStartsWith (x2 :: xs2) ys) = true
        · simp only [hHit, ↓reduceIte]
          have hLenLt : ys.length < (x2 :: xs2).length := by
            simp only [Bool.and_eq_true] at hHit
            exact natListStartsWith_len_lt (x2 :: xs2) ys t hHit.2
              (List.mem_of_getLast? hLast') (fun h => hNotMem (List.mem_cons_of_mem y h))
          have hRec := countSubNatAux_append_term_aux (y :: ys) t hNotMem hNe (x2 :: xs2) b ys.length hLast' hLenLt
          rw [hRec]
          omega
        · simp only [hHit]
          exact countSubNatAux_append_term_aux (y :: ys) t hNotMem hNe (x2 :: xs2) b 0 hLast' (by simp)

theorem countSubNatAux_append_term (pat a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotMem : t ∉ pat) (hNe : pat ≠ []) :
    countSubNatAux pat 0 (a ++ b) = countSubNatAux pat 0 a + countSubNatAux pat 0 b := by
  have hPos : 0 < a.length := by cases a <;> simp at hLast ⊢
  exact countSubNatAux_append_term_aux pat t hNotMem hNe a b 0 hLast hPos

theorem hasWordPrefixNat_append_term (pat a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotWord : isWgslWordNat t = false) (hNotMem : t ∉ pat) :
    ∀ prevWord,
      hasWordPrefixNat pat prevWord (a ++ b) =
        (hasWordPrefixNat pat prevWord a || hasWordPrefixNat pat false b) := by
  induction a with
  | nil => simp at hLast
  | cons x xs ih =>
    intro prevWord
    have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
    have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b pat t hTIn hNotMem
    simp only [List.cons_append] at hSw ⊢
    conv => lhs; rw [hasWordPrefixNat]
    conv => rhs; lhs; rw [hasWordPrefixNat]
    rw [hSw]
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp only [List.nil_append, hNotWord]
      have hNil : hasWordPrefixNat pat false [] = false := rfl
      rw [hNil]
      cases (!prevWord && natListStartsWith [x] pat) <;> simp
    | cons x2 xs2 =>
      have hLast' : (x2 :: xs2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      have hRec := ih hLast' (isWgslWordNat x)
      rw [hRec]
      cases (!prevWord && natListStartsWith (x :: x2 :: xs2) pat) <;> simp

theorem checkBindingsSinglePass_append_noAt (maxGroups seenMask : Nat) (a b : List Nat)
    (hNoAt : a.all (fun c => !Nat.beq c 64) = true) :
    checkBindingsSinglePass maxGroups seenMask 0 (a ++ b) =
      checkBindingsSinglePass maxGroups seenMask 0 b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hNoAt
    simp only [List.cons_append]
    conv => lhs; rw [checkBindingsSinglePass]
    simp only [hNoAt.1, Bool.false_eq_true, ↓reduceIte]
    exact ih hNoAt.2

private theorem natListContainsSub_cons_false (x : Nat) (xs pat : List Nat) (hNe : pat ≠ [])
    (hFalse : natListContainsSub (x :: xs) pat = false) :
    natListStartsWith (x :: xs) pat = false ∧ natListContainsSub xs pat = false := by
  cases pat with
  | nil => exact absurd rfl hNe
  | cons y ys =>
    unfold natListContainsSub at hFalse
    simp only [Bool.or_eq_false_iff] at hFalse
    exact hFalse

theorem sumWorkgroupSramBytesNat_append_none (a b : List Nat) (acc : Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotV : t ∉ strToNats "var<workgroup")
    (hNoWg : natListContainsSub a (strToNats "var<workgroup") = false) :
    sumWorkgroupSramBytesNat acc (a ++ b) = sumWorkgroupSramBytesNat acc b := by
  induction a with
  | nil => simp at hLast
  | cons x xs ih =>
    have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
    have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b (strToNats "var<workgroup") t hTIn hNotV
    have ⟨hNoHead, hNoTail⟩ := natListContainsSub_cons_false x xs (strToNats "var<workgroup") (by decide) hNoWg
    simp only [List.cons_append] at hSw ⊢
    conv => lhs; rw [sumWorkgroupSramBytesNat]
    rw [hSw, hNoHead]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases xs with
    | nil => rfl
    | cons x2 xs2 =>
      have hLast' : (x2 :: xs2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      exact ih hLast' hNoTail

theorem extractComputeMainBodyNat_append_skip (a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t)
    (hNotC : t ∉ strToNats "@compute@workgroup_size(")
    (hNoComp : natListContainsSub a (strToNats "@compute@workgroup_size(") = false) :
    extractComputeMainBodyNat (a ++ b) = extractComputeMainBodyNat b := by
  induction a with
  | nil => simp at hLast
  | cons x xs ih =>
    have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
    have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b (strToNats "@compute@workgroup_size(") t hTIn hNotC
    have ⟨hNoHead, hNoTail⟩ := natListContainsSub_cons_false x xs (strToNats "@compute@workgroup_size(") (by decide) hNoComp
    simp only [List.cons_append] at hSw ⊢
    conv => lhs; rw [extractComputeMainBodyNat]
    dsimp only
    rw [hSw, hNoHead]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases xs with
    | nil => rfl
    | cons x2 xs2 =>
      have hLast' : (x2 :: xs2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      exact ih hLast' hNoTail

theorem hasIndexedAssignNat_append_noPrefix (pat a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotWord : isWgslWordNat t = false)
    (hNotMem : t ∉ pat) (hNe : pat ≠ []) (hNoPat : natListContainsSub a pat = false) :
    ∀ prevWord,
      hasIndexedAssignNat pat prevWord (a ++ b) = hasIndexedAssignNat pat false b := by
  induction a with
  | nil => simp at hLast
  | cons x xs ih =>
    intro prevWord
    have hTIn : t ∈ x :: xs := List.mem_of_getLast? hLast
    have hSw := natListStartsWith_append_of_mem_not_mem (x :: xs) b pat t hTIn hNotMem
    have ⟨hNoHead, hNoTail⟩ := natListContainsSub_cons_false x xs pat hNe hNoPat
    simp only [List.cons_append] at hSw ⊢
    conv => lhs; rw [hasIndexedAssignNat]
    rw [hSw, hNoHead]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp only [List.nil_append, hNotWord]
    | cons x2 xs2 =>
      have hLast' : (x2 :: xs2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      exact ih hLast' hNoTail (isWgslWordNat x)

-- ============================================================================
-- Section 4: `checkUniformNoShadowSinglePass` Append Laws
-- ============================================================================

private theorem mem_drop_of_getLast?_of_lt (l : List Nat) (n t : Nat)
    (hL : l.getLast? = some t) (hLt : n < l.length) : t ∈ l.drop n := by
  have hDrop : (l.drop n).getLast? = some t := by
    rw [List.getLast?_drop]
    have hNotLe : ¬ (l.length ≤ n) := by omega
    simp only [hNotLe, ↓reduceIte]
    exact hL
  exact List.mem_of_getLast? hDrop

private def checkProtectedArm (ns : List Nat) (kw : String) (kind : Nat) : Option (Nat × List Nat) :=
  let kwNs := strToNats kw
  if natListStartsWith ns kwNs then
    let tail := ns.drop kwNs.length
    match tail with
    | next :: _ => if isWgslWordNat next then none else some (kind, tail)
    | [] => some (kind, [])
  else none

private theorem checkProtectedArm_append_term (a b : List Nat) (t : Nat) (kw : String) (kind : Nat)
    (hMem : t ∈ a) (hNotWord : isWgslWordNat t = false)
    (hKwWord : (strToNats kw).all isWgslWordNat = true) :
    checkProtectedArm (a ++ b) kw kind =
      (checkProtectedArm a kw kind).map fun (k, tail) => (k, tail ++ b) := by
  unfold checkProtectedArm
  dsimp only
  have hNotIn : t ∉ strToNats kw := by
    intro hIn
    have hW := List.all_eq_true.mp hKwWord t hIn
    rw [hNotWord] at hW; cases hW
  rw [natListStartsWith_append_of_mem_not_mem a b (strToNats kw) t hMem hNotIn]
  by_cases hSw : natListStartsWith a (strToNats kw) = true
  · simp only [hSw, ↓reduceIte]
    have hLt := natListStartsWith_len_lt a (strToNats kw) t hSw hMem hNotIn
    cases hD : a.drop (strToNats kw).length with
    | nil =>
      have hLen := congrArg List.length hD
      simp only [List.length_drop, List.length_nil] at hLen; omega
    | cons d ds =>
      have hDropApp : (a ++ b).drop (strToNats kw).length = d :: (ds ++ b) := by
        rw [List.drop_append_of_le_length (by omega), hD, List.cons_append]
      rw [hDropApp]
      dsimp only
      split <;> rfl
  · simp only [hSw, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private theorem matchProtectedNameNat_eq_arms (ns : List Nat) :
    matchProtectedNameNat ns =
      (checkProtectedArm ns "dispatch_ubo" 0 <|>
       checkProtectedArm ns "frame_uni" 0 <|>
       checkProtectedArm ns "present_uni" 0 <|>
       checkProtectedArm ns "prog_n" 1 <|>
       checkProtectedArm ns "min" 2 <|>
       checkProtectedArm ns "max" 2 <|>
       checkProtectedArm ns "abs" 2 <|>
       checkProtectedArm ns "u32" 2 <|>
       checkProtectedArm ns "i32" 2 <|>
       checkProtectedArm ns "f32" 2) := rfl

private theorem option_orElse_map {α β : Type} (f : α → β) (x y : Option α) :
    (x.map f <|> y.map f) = (x <|> y).map f := by
  cases x <;> rfl

private theorem matchProtectedNameNat_append_term (a b : List Nat) (t : Nat)
    (hMem : t ∈ a) (hNotWord : isWgslWordNat t = false) :
    matchProtectedNameNat (a ++ b) =
      (matchProtectedNameNat a).map fun (k, tail) => (k, tail ++ b) := by
  rw [matchProtectedNameNat_eq_arms (a ++ b), matchProtectedNameNat_eq_arms a]
  simp only [
    checkProtectedArm_append_term a b t "dispatch_ubo" 0 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "frame_uni" 0 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "present_uni" 0 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "prog_n" 1 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "min" 2 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "max" 2 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "abs" 2 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "u32" 2 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "i32" 2 hMem hNotWord (by decide),
    checkProtectedArm_append_term a b t "f32" 2 hMem hNotWord (by decide),
    option_orElse_map]

private theorem isProtectedBuiltinFnNat_append_term (a b : List Nat) (t : Nat)
    (hMem : t ∈ a) (hNotWord : isWgslWordNat t = false) :
    isProtectedBuiltinFnNat (a ++ b) = isProtectedBuiltinFnNat a := by
  have hOne : ∀ (kw : String), (strToNats kw).all isWgslWordNat = true →
      (natListStartsWith (a ++ b) (strToNats kw) &&
       match (a ++ b).drop (strToNats kw).length with
       | next :: _ => !isWgslWordNat next
       | [] => true) =
      (natListStartsWith a (strToNats kw) &&
       match a.drop (strToNats kw).length with
       | next :: _ => !isWgslWordNat next
       | [] => true) := by
    intro kw hKwWord
    have hNotIn : t ∉ strToNats kw := by
      intro hIn; have hW := List.all_eq_true.mp hKwWord t hIn; rw [hNotWord] at hW; cases hW
    rw [natListStartsWith_append_of_mem_not_mem a b (strToNats kw) t hMem hNotIn]
    by_cases hSw : natListStartsWith a (strToNats kw) = true
    · simp only [hSw, Bool.true_and]
      have hLt := natListStartsWith_len_lt a (strToNats kw) t hSw hMem hNotIn
      cases hD : a.drop (strToNats kw).length with
      | nil =>
        have hLen := congrArg List.length hD; simp at hLen; omega
      | cons d ds =>
        rw [List.drop_append_of_le_length (by omega), hD, List.cons_append]
    · simp only [hSw, Bool.false_and]
  have hAny : ∀ (kws : List String),
      (kws.all fun kw => (strToNats kw).all isWgslWordNat) = true →
      kws.any (fun kw =>
        let kwNs := strToNats kw
        natListStartsWith (a ++ b) kwNs &&
        match (a ++ b).drop kwNs.length with
        | next :: _ => !isWgslWordNat next
        | [] => true) =
      kws.any (fun kw =>
        let kwNs := strToNats kw
        natListStartsWith a kwNs &&
        match a.drop kwNs.length with
        | next :: _ => !isWgslWordNat next
        | [] => true) := by
    intro kws hKws
    induction kws with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hKws
      simp only [List.any_cons]
      rw [hOne k hKws.1, ih hKws.2]
  unfold isProtectedBuiltinFnNat
  exact hAny _ (by decide)

private theorem skipBalancedAnglesNat_append_some (d : Nat) (a b res : List Nat)
    (h : skipBalancedAnglesNat d a = some res) :
    skipBalancedAnglesNat d (a ++ b) = some (res ++ b) := by
  induction a generalizing d with
  | nil => simp [skipBalancedAnglesNat] at h
  | cons c rest ih =>
    unfold skipBalancedAnglesNat at h
    simp only [List.cons_append]
    conv => lhs; rw [skipBalancedAnglesNat]
    split at h
    · rename_i h60; simp only [h60, ↓reduceIte]; exact ih (d + 1) h
    · rename_i hN60; simp only [hN60]
      split at h
      · rename_i h62; simp only [h62, ↓reduceIte]
        split at h
        · rename_i hD1; simp only [hD1, ↓reduceIte]
          injection h with hEq; subst hEq; rfl
        · rename_i hND1; simp only [hND1]; exact ih (d - 1) h
      · rename_i hN62; simp only [hN62]; exact ih d h

private theorem skipBalancedAnglesNat_getLast (t : Nat) (hNe60 : t ≠ 60) (hNe62 : t ≠ 62) :
    ∀ (d : Nat) (xs res : List Nat),
      xs.getLast? = some t → skipBalancedAnglesNat d xs = some res → res.getLast? = some t := by
  intro d xs
  induction xs generalizing d with
  | nil => intro _ hL; simp at hL
  | cons u us ih =>
    intro res hL hS
    unfold skipBalancedAnglesNat at hS
    cases us with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hL
      have h60 : Nat.beq u 60 = false := beq_false_of_ne (hL ▸ hNe60)
      have h62 : Nat.beq u 62 = false := beq_false_of_ne (hL ▸ hNe62)
      simp only [h60, h62, Bool.false_eq_true, ↓reduceIte] at hS
      simp [skipBalancedAnglesNat] at hS
    | cons u2 us2 =>
      have hL' : (u2 :: us2).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hL
      split at hS
      · exact ih (d + 1) res hL' hS
      · split at hS
        · split at hS
          · injection hS with hEq; subst hEq; exact hL'
          · exact ih (d - 1) res hL' hS
        · exact ih d res hL' hS

private theorem checkProtectedArm_tail_ne_nil (l : List Nat) (t k : Nat) (kw : String) (kd : Nat)
    (hMem : t ∈ l) (hNotWord : isWgslWordNat t = false)
    (hKwW : (strToNats kw).all isWgslWordNat = true)
    (hEq : checkProtectedArm l kw kd = some (k, [])) : False := by
  unfold checkProtectedArm at hEq
  dsimp only at hEq
  split at hEq
  · rename_i hSw
    have hNotIn : t ∉ strToNats kw := fun h => by
      have := List.all_eq_true.mp hKwW t h; rw [hNotWord] at this; cases this
    have hLt := natListStartsWith_len_lt l (strToNats kw) t hSw hMem hNotIn
    cases hDr : l.drop (strToNats kw).length with
    | nil => have hLen := congrArg List.length hDr; simp at hLen; omega
    | cons d ds =>
      rw [hDr] at hEq
      dsimp only at hEq
      split at hEq
      · cases hEq
      · simp at hEq
  · cases hEq

private theorem matchProtectedNameNat_tail_ne_nil (l : List Nat) (t k : Nat)
    (hMem : t ∈ l) (hNotWord : isWgslWordNat t = false)
    (hEq : matchProtectedNameNat l = some (k, [])) : False := by
  have hOr : ∀ (x y : Option (Nat × List Nat)),
      (x = some (k, []) → False) → (y = some (k, []) → False) →
      (x <|> y) = some (k, []) → False := by
    intro x y hx hy heq; cases x with | none => exact hy heq | some _ => exact hx heq
  rw [matchProtectedNameNat_eq_arms] at hEq
  exact hOr _ _ (checkProtectedArm_tail_ne_nil l t k "dispatch_ubo" 0 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "frame_uni" 0 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "present_uni" 0 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "prog_n" 1 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "min" 2 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "max" 2 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "abs" 2 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "u32" 2 hMem hNotWord (by decide))
    (hOr _ _ (checkProtectedArm_tail_ne_nil l t k "i32" 2 hMem hNotWord (by decide))
      (checkProtectedArm_tail_ne_nil l t k "f32" 2 hMem hNotWord (by decide)))))))))) hEq

private theorem checkProtectedArm_kind_ne (l : List Nat) (kw : String) (kd : Nat) (hkd : kd ≠ 1)
    (a : Nat) (tl' : List Nat) (heq : checkProtectedArm l kw kd = some (a, tl')) : a ≠ 1 := by
  unfold checkProtectedArm at heq
  dsimp only at heq
  split at heq
  · cases hD : l.drop (strToNats kw).length with
    | nil =>
      rw [hD] at heq; dsimp only at heq
      injection heq with hp; injection hp with ha _; subst ha; exact hkd
    | cons d ds =>
      rw [hD] at heq; dsimp only at heq
      split at heq
      · cases heq
      · injection heq with hp; injection hp with ha _; subst ha; exact hkd
  · cases heq

private theorem matchProtectedNameNat_kind_one_implies_prog_n (l tl : List Nat)
    (hM : matchProtectedNameNat l = some (1, tl)) :
    natListStartsWith l (strToNats "prog_n") = true := by
  cases hPN : natListStartsWith l (strToNats "prog_n") with
  | true => rfl
  | false =>
    exfalso
    rw [matchProtectedNameNat_eq_arms] at hM
    have hArmPN : checkProtectedArm l "prog_n" 1 = none := by
      unfold checkProtectedArm; simp only [hPN, Bool.false_eq_true, ↓reduceIte]
    rw [hArmPN] at hM
    have hOr : ∀ (x y : Option (Nat × List Nat)),
        (∀ a b, x = some (a, b) → a ≠ 1) →
        (∀ a b, y = some (a, b) → a ≠ 1) →
        ∀ a b, (x <|> y) = some (a, b) → a ≠ 1 := by
      intro x y hx hy a b heq
      cases x with | none => exact hy a b heq | some _ => exact hx a b heq
    exact hOr _ _ (checkProtectedArm_kind_ne l "dispatch_ubo" 0 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "frame_uni" 0 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "present_uni" 0 (by omega))
      (hOr _ _ (fun _ _ h => by cases h)
      (hOr _ _ (checkProtectedArm_kind_ne l "min" 2 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "max" 2 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "abs" 2 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "u32" 2 (by omega))
      (hOr _ _ (checkProtectedArm_kind_ne l "i32" 2 (by omega))
        (checkProtectedArm_kind_ne l "f32" 2 (by omega)))))))))) 1 tl hM rfl

private theorem natListContainsSub_of_drop_startsWith (l pat : List Nat) (n : Nat) (hNe : pat ≠ [])
    (h : natListStartsWith (l.drop n) pat = true) :
    natListContainsSub l pat = true := by
  cases pat with
  | nil => exact absurd rfl hNe
  | cons y ys =>
    induction l generalizing n with
    | nil => simp [natListStartsWith] at h
    | cons u us ih =>
      cases n with
      | zero =>
        unfold natListContainsSub
        simp only [Bool.or_eq_true]
        left; exact h
      | succ k =>
        unfold natListContainsSub
        simp only [Bool.or_eq_true]
        right; exact ih k h

/-- Checks that every `var<` occurrence in `l` closes its `<...>` inside `l`. -/
def allVarAnglesBalanced : List Nat → Bool
  | [] => true
  | c :: rest =>
    (if natListStartsWith (c :: rest) (strToNats "var<") then
       (skipBalancedAnglesNat 1 ((c :: rest).drop 4)).isSome
     else true) &&
    allVarAnglesBalanced rest


private theorem checkUniformNoShadow_step_let (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (hTNotLet : t ∉ strToNats "let ") (c c2 : Nat) (rest2 b : List Nat) (p : Nat)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hNoPN : natListContainsSub (c :: c2 :: rest2) (strToNats "prog_n") = false)
    (hSwL : natListStartsWith (c :: c2 :: rest2) (strToNats "let ") = true)
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (match matchProtectedNameNat ((c :: c2 :: rest2).drop 4) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      | some (1, tail) =>
        if isExactWgUniformLoadRhs tail then checkUniformNoShadowSinglePass (isWgslWordNat c) (p + 1) (c2 :: rest2)
        else false
      | some (0, _) => false
      | some (2, _) => false
      | some (_ + 3, _) => false) = true) :
    (match matchProtectedNameNat ((c :: c2 :: (rest2 ++ b)).drop 4) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      | some (1, tail) =>
        if isExactWgUniformLoadRhs tail then checkUniformNoShadowSinglePass (isWgslWordNat c) (p + 1) (c2 :: (rest2 ++ b))
        else false
      | some (0, _) => false
      | some (2, _) => false
      | some (_ + 3, _) => false) = checkUniformNoShadowSinglePass false p b := by
  have hTIn : t ∈ c :: c2 :: rest2 := List.mem_of_getLast? hLastL
  have hGt4 : 4 < (c :: c2 :: rest2).length :=
    natListStartsWith_len_lt (c :: c2 :: rest2) (strToNats "let ") t hSwL hTIn hTNotLet
  have hDrop4 : t ∈ (c :: c2 :: rest2).drop 4 :=
    mem_drop_of_getLast?_of_lt (c :: c2 :: rest2) 4 t hLastL hGt4
  have hDrop4Eq : (c :: c2 :: (rest2 ++ b)).drop 4 = (c :: c2 :: rest2).drop 4 ++ b := by
    have := List.drop_append_of_le_length (l₁ := c :: c2 :: rest2) (l₂ := b) (i := 4) (by omega)
    simpa only [List.cons_append] using this
  rw [hDrop4Eq, matchProtectedNameNat_append_term _ b t hDrop4 hTNotWord]
  cases hM : matchProtectedNameNat ((c :: c2 :: rest2).drop 4) with
  | none => simp only [hM, Option.map_none] at hOk ⊢; exact hStep hOk
  | some pair =>
    rcases pair with ⟨k, tl⟩
    simp only [hM] at hOk
    cases k with
    | zero => cases hOk
    | succ k1 =>
      cases k1 with
      | zero =>
        exfalso
        have hPN := matchProtectedNameNat_kind_one_implies_prog_n _ tl hM
        have hTrue := natListContainsSub_of_drop_startsWith (c :: c2 :: rest2) (strToNats "prog_n") 4 (by decide) hPN
        rw [hNoPN] at hTrue; cases hTrue
      | succ k2 =>
        cases k2 with
        | zero => cases hOk
        | succ _ => cases hOk

private theorem checkUniformNoShadow_step_var (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (hTNe32 : t ≠ 32) (hTNe60 : t ≠ 60) (hTNe62 : t ≠ 62)
    (hTNotVar : t ∉ strToNats "var") (hTNotUni : t ∉ strToNats "uniform>")
    (c c2 : Nat) (rest2 b : List Nat) (p : Nat)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hBalHead : (if natListStartsWith (c :: c2 :: rest2) (strToNats "var<") then
        (skipBalancedAnglesNat 1 ((c :: c2 :: rest2).drop 4)).isSome else true) = true)
    (hSwV : natListStartsWith (c :: c2 :: rest2) (strToNats "var") = true)
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (match (c :: c2 :: rest2).drop 3 with
      | [] => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      | d :: afterD =>
        if Nat.beq d 32 then
          match matchProtectedNameNat afterD with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
          | some _ => false
        else if Nat.beq d 60 then
          let isUniformSpace := natListStartsWith afterD (strToNats "uniform>")
          match skipBalancedAnglesNat 1 afterD with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
          | some afterGt =>
            match matchProtectedNameNat afterGt with
            | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
            | some (0, _) =>
              if isUniformSpace then checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) else false
            | some (1, _) => false
            | some (2, _) => false
            | some (_ + 3, _) => false
        else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)) = true) :
    (match (c :: c2 :: (rest2 ++ b)).drop 3 with
      | [] => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      | d :: afterD =>
        if Nat.beq d 32 then
          match matchProtectedNameNat afterD with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
          | some _ => false
        else if Nat.beq d 60 then
          let isUniformSpace := natListStartsWith afterD (strToNats "uniform>")
          match skipBalancedAnglesNat 1 afterD with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
          | some afterGt =>
            match matchProtectedNameNat afterGt with
            | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
            | some (0, _) =>
              if isUniformSpace then checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) else false
            | some (1, _) => false
            | some (2, _) => false
            | some (_ + 3, _) => false
        else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))) =
      checkUniformNoShadowSinglePass false p b := by
  have hTIn : t ∈ c :: c2 :: rest2 := List.mem_of_getLast? hLastL
  have hGt3 : 3 < (c :: c2 :: rest2).length :=
    natListStartsWith_len_lt (c :: c2 :: rest2) (strToNats "var") t hSwV hTIn hTNotVar
  have hDrop3Eq : (c :: c2 :: (rest2 ++ b)).drop 3 = (c :: c2 :: rest2).drop 3 ++ b := by
    have := List.drop_append_of_le_length (l₁ := c :: c2 :: rest2) (l₂ := b) (i := 3) (by omega)
    simpa only [List.cons_append] using this
  rw [hDrop3Eq]
  cases hD3 : (c :: c2 :: rest2).drop 3 with
  | nil =>
    have hLen := congrArg List.length hD3
    simp only [List.length_drop, List.length_nil] at hLen; omega
  | cons d afterD =>
    simp only [hD3, List.cons_append] at hOk ⊢
    have hLastD : (d :: afterD).getLast? = some t := by
      rw [← hD3, List.getLast?_drop]
      have hNotLe : ¬ ((c :: c2 :: rest2).length ≤ 3) := by omega
      simp only [hNotLe, ↓reduceIte]; exact hLastL
    by_cases hd32 : Nat.beq d 32 = true
    · simp only [hd32, ↓reduceIte] at hOk ⊢
      have hTInAfter : t ∈ afterD := by
        have hdEq : d = 32 := beq_iff_eq.mp hd32
        rcases List.mem_cons.mp (List.mem_of_getLast? hLastD) with hEq | hIn
        · exact absurd (hEq.trans hdEq) hTNe32
        · exact hIn
      rw [matchProtectedNameNat_append_term afterD b t hTInAfter hTNotWord]
      cases hM : matchProtectedNameNat afterD with
      | none => simp only [hM, Option.map_none] at hOk ⊢; exact hStep hOk
      | some _ => simp only [hM] at hOk; cases hOk
    · simp only [hd32, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hd60 : Nat.beq d 60 = true
      · simp only [hd60, ↓reduceIte] at hOk ⊢
        cases hSk : skipBalancedAnglesNat 1 afterD with
        | none =>
          exfalso
          have hdEq : d = 60 := beq_iff_eq.mp hd60
          have hVarLt : natListStartsWith (c :: c2 :: rest2) (strToNats "var<") = true ∧
              (c :: c2 :: rest2).drop 4 = afterD := by
            cases rest2 with
            | nil => simp [show strToNats "var" = [118, 97, 114] by decide, natListStartsWith] at hSwV
            | cons c3 rest3 =>
              cases rest3 with
              | nil => simp [List.drop] at hD3
              | cons c4 rest4 =>
                simp only [List.drop, List.cons.injEq] at hD3
                rcases hD3 with ⟨hC4, hR4⟩
                subst hC4; subst hR4; subst hdEq
                simp only [show strToNats "var" = [118, 97, 114] by decide,
                  show strToNats "var<" = [118, 97, 114, 60] by decide,
                  natListStartsWith, Bool.and_eq_true, List.drop] at hSwV ⊢
                exact ⟨⟨hSwV.1, hSwV.2.1, hSwV.2.2.1, rfl, trivial⟩, trivial⟩
          rw [hVarLt.1, hVarLt.2, hSk] at hBalHead
          simp at hBalHead
        | some afterAngle =>
          rw [skipBalancedAnglesNat_append_some 1 afterD b afterAngle hSk]
          simp only [hSk] at hOk ⊢
          have hLastAfterD : afterD.getLast? = some t := by
            have hdEq : d = 60 := beq_iff_eq.mp hd60
            cases afterD with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hLastD
              exact absurd (hLastD.symm.trans hdEq) hTNe60
            | cons _ _ => simpa [List.getLast?_cons_cons] using hLastD
          have hLastAA := skipBalancedAnglesNat_getLast t hTNe60 hTNe62 1 afterD afterAngle hLastAfterD hSk
          have hTInAA : t ∈ afterAngle := List.mem_of_getLast? hLastAA
          rw [matchProtectedNameNat_append_term afterAngle b t hTInAA hTNotWord]
          cases hM : matchProtectedNameNat afterAngle with
          | none => simp only [hM, Option.map_none] at hOk ⊢; exact hStep hOk
          | some pair =>
            rcases pair with ⟨k, _⟩
            simp only [hM, Option.map_some] at hOk ⊢
            cases k with
            | zero =>
              have hSwU := natListStartsWith_append_of_mem_not_mem afterD b (strToNats "uniform>") t
                (List.mem_of_getLast? hLastAfterD) hTNotUni
              rw [hSwU]
              cases hU : natListStartsWith afterD (strToNats "uniform>") with
              | true => simp only [hU, ↓reduceIte] at hOk ⊢; exact hStep hOk
              | false => simp only [hU, Bool.false_eq_true, ↓reduceIte] at hOk
            | succ k1 =>
              cases k1 with
              | zero => cases hOk
              | succ k2 =>
                cases k2 with
                | zero => cases hOk
                | succ _ => cases hOk
      · simp only [hd60, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        exact hStep hOk

private theorem checkUniformNoShadow_step_decl (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (kw : String) (hTNotKw : t ∉ strToNats kw)
    (c c2 : Nat) (rest2 b : List Nat) (p n : Nat) (hLenN : n = (strToNats kw).length)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hSw : natListStartsWith (c :: c2 :: rest2) (strToNats kw) = true)
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (match matchProtectedNameNat ((c :: c2 :: rest2).drop n) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      | some _ => false) = true) :
    (match matchProtectedNameNat ((c :: c2 :: (rest2 ++ b)).drop n) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      | some _ => false) = checkUniformNoShadowSinglePass false p b := by
  have hTIn : t ∈ c :: c2 :: rest2 := List.mem_of_getLast? hLastL
  have hGtN : n < (c :: c2 :: rest2).length := by
    rw [hLenN]; exact natListStartsWith_len_lt (c :: c2 :: rest2) (strToNats kw) t hSw hTIn hTNotKw
  have hTInDN : t ∈ (c :: c2 :: rest2).drop n :=
    mem_drop_of_getLast?_of_lt (c :: c2 :: rest2) n t hLastL hGtN
  have hDropNEq : (c :: c2 :: (rest2 ++ b)).drop n = (c :: c2 :: rest2).drop n ++ b := by
    have := List.drop_append_of_le_length (l₁ := c :: c2 :: rest2) (l₂ := b) (i := n) (by omega)
    simpa only [List.cons_append] using this
  rw [hDropNEq, matchProtectedNameNat_append_term _ b t hTInDN hTNotWord]
  cases hM : matchProtectedNameNat ((c :: c2 :: rest2).drop n) with
  | none => simp only [hM, Option.map_none] at hOk ⊢; exact hStep hOk
  | some _ => simp only [hM] at hOk; cases hOk

private theorem strToNats_fn_len : 3 = (strToNats "fn ").length := by
  have h : "fn ".toList = ['f', 'n', ' '] := by decide
  simp [strToNats, h]

private theorem strToNats_const_len : 6 = (strToNats "const ").length := by
  have h : "const ".toList = ['c', 'o', 'n', 's', 't', ' '] := by decide
  simp [strToNats, h]

private theorem strToNats_override_len : 9 = (strToNats "override ").length := by
  have h : "override ".toList = ['o', 'v', 'e', 'r', 'r', 'i', 'd', 'e', ' '] := by decide
  simp [strToNats, h]

private theorem checkUniformNoShadow_step_fn (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (hTNotFn : t ∉ strToNats "fn ") (c c2 : Nat) (rest2 b : List Nat) (p : Nat)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hSwF : natListStartsWith (c :: c2 :: rest2) (strToNats "fn ") = true)
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (let fnRest := (c :: c2 :: rest2).drop 3
      if isProtectedBuiltinFnNat fnRest then false
      else match matchProtectedNameNat fnRest with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
        | some _ => false) = true) :
    (let fnRest := (c :: c2 :: (rest2 ++ b)).drop 3
      if isProtectedBuiltinFnNat fnRest then false
      else match matchProtectedNameNat fnRest with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
        | some _ => false) = checkUniformNoShadowSinglePass false p b := by
  have hTIn : t ∈ c :: c2 :: rest2 := List.mem_of_getLast? hLastL
  have hGt3 : 3 < (c :: c2 :: rest2).length :=
    natListStartsWith_len_lt (c :: c2 :: rest2) (strToNats "fn ") t hSwF hTIn hTNotFn
  have hTInD3 : t ∈ (c :: c2 :: rest2).drop 3 :=
    mem_drop_of_getLast?_of_lt (c :: c2 :: rest2) 3 t hLastL hGt3
  have hDrop3Eq : (c :: c2 :: (rest2 ++ b)).drop 3 = (c :: c2 :: rest2).drop 3 ++ b := by
    have := List.drop_append_of_le_length (l₁ := c :: c2 :: rest2) (l₂ := b) (i := 3) (by omega)
    simpa only [List.cons_append] using this
  dsimp only at hOk ⊢
  rw [hDrop3Eq, isProtectedBuiltinFnNat_append_term _ b t hTInD3 hTNotWord]
  cases hB : isProtectedBuiltinFnNat ((c :: c2 :: rest2).drop 3) with
  | true => simp only [hB, ↓reduceIte] at hOk; cases hOk
  | false =>
    simp only [hB, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    rw [← hDrop3Eq]
    exact checkUniformNoShadow_step_decl t hTNotWord "fn " hTNotFn c c2 rest2 b p 3 strToNats_fn_len hLastL hSwF hStep hOk

private theorem checkUniformNoShadow_step_param (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (c c2 : Nat) (rest2 b : List Nat) (p : Nat)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (match matchProtectedNameNat (c2 :: rest2) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      | some (_, []) => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      | some (_, next :: _) => if Nat.beq next 58 then false else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)) = true) :
    (match matchProtectedNameNat (c2 :: (rest2 ++ b)) with
      | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      | some (_, []) => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      | some (_, next :: _) => if Nat.beq next 58 then false else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))) =
      checkUniformNoShadowSinglePass false p b := by
  have hLast' : (c2 :: rest2).getLast? = some t := by simpa [List.getLast?_cons_cons] using hLastL
  have hTInRest : t ∈ c2 :: rest2 := List.mem_of_getLast? hLast'
  have hAppM := matchProtectedNameNat_append_term (c2 :: rest2) b t hTInRest hTNotWord
  simp only [List.cons_append] at hAppM
  rw [hAppM]
  cases hM : matchProtectedNameNat (c2 :: rest2) with
  | none => simp only [hM, Option.map_none] at hOk ⊢; exact hStep hOk
  | some pair =>
    rcases pair with ⟨k, tl⟩
    cases tl with
    | nil =>
      exact absurd hM (matchProtectedNameNat_tail_ne_nil (c2 :: rest2) t k hTInRest hTNotWord)
    | cons n ns =>
      simp only [hM, Option.map_some, List.cons_append] at hOk ⊢
      cases hn58 : Nat.beq n 58 with
      | true => simp only [hn58, ↓reduceIte] at hOk; cases hOk
      | false => simp only [hn58, Bool.false_eq_true, ↓reduceIte] at hOk ⊢; exact hStep hOk

private theorem checkUniformNoShadow_step_fn_tail (t : Nat) (hTNotWord : isWgslWordNat t = false)
    (hTNotFn : t ∉ strToNats "fn ") (hTNotConst : t ∉ strToNats "const ")
    (hTNotOvr : t ∉ strToNats "override ")
    (c c2 : Nat) (rest2 b : List Nat) (prevWord : Bool) (p : Nat)
    (hLastL : (c :: c2 :: rest2).getLast? = some t)
    (hSwFn : natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "fn ") = natListStartsWith (c :: c2 :: rest2) (strToNats "fn "))
    (hSwConst : natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "const ") = natListStartsWith (c :: c2 :: rest2) (strToNats "const "))
    (hSwOvr : natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "override ") = natListStartsWith (c :: c2 :: rest2) (strToNats "override "))
    (hStep : checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2) = true →
      checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b)) =
        checkUniformNoShadowSinglePass false p b)
    (hOk : (if (!prevWord && Nat.beq c 102 && natListStartsWith (c :: c2 :: rest2) (strToNats "fn ")) then
        let fnRest := (c :: c2 :: rest2).drop 3
        if isProtectedBuiltinFnNat fnRest then false
        else match matchProtectedNameNat fnRest with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
          | some _ => false
      else if (!prevWord && Nat.beq c 99 && natListStartsWith (c :: c2 :: rest2) (strToNats "const ")) then
        match matchProtectedNameNat ((c :: c2 :: rest2).drop 6) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
        | some _ => false
      else if (!prevWord && Nat.beq c 111 && natListStartsWith (c :: c2 :: rest2) (strToNats "override ")) then
        match matchProtectedNameNat ((c :: c2 :: rest2).drop 9) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
        | some _ => false
      else if Nat.beq c 40 || Nat.beq c 44 || Nat.beq c 41 || Nat.beq c 32 then
        match matchProtectedNameNat (c2 :: rest2) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
        | some (_, []) => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
        | some (_, next :: _) => if Nat.beq next 58 then false else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)
      else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: rest2)) = true) :
    (if (!prevWord && Nat.beq c 102 && natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "fn ")) then
        let fnRest := (c :: c2 :: (rest2 ++ b)).drop 3
        if isProtectedBuiltinFnNat fnRest then false
        else match matchProtectedNameNat fnRest with
          | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
          | some _ => false
      else if (!prevWord && Nat.beq c 99 && natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "const ")) then
        match matchProtectedNameNat ((c :: c2 :: (rest2 ++ b)).drop 6) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
        | some _ => false
      else if (!prevWord && Nat.beq c 111 && natListStartsWith (c :: c2 :: (rest2 ++ b)) (strToNats "override ")) then
        match matchProtectedNameNat ((c :: c2 :: (rest2 ++ b)).drop 9) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
        | some _ => false
      else if Nat.beq c 40 || Nat.beq c 44 || Nat.beq c 41 || Nat.beq c 32 then
        match matchProtectedNameNat (c2 :: (rest2 ++ b)) with
        | none => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
        | some (_, []) => checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
        | some (_, next :: _) => if Nat.beq next 58 then false else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))
      else checkUniformNoShadowSinglePass (isWgslWordNat c) p (c2 :: (rest2 ++ b))) =
      checkUniformNoShadowSinglePass false p b := by
  rw [hSwFn, hSwConst, hSwOvr]
  cases h3 : (!prevWord && Nat.beq c 102 && natListStartsWith (c :: c2 :: rest2) (strToNats "fn ")) with
  | true =>
    simp only [h3, ↓reduceIte] at hOk ⊢
    have hSwF : natListStartsWith (c :: c2 :: rest2) (strToNats "fn ") = true := (Bool.and_eq_true _ _ |>.mp h3).2
    exact checkUniformNoShadow_step_fn t hTNotWord hTNotFn c c2 rest2 b p hLastL hSwF hStep hOk
  | false =>
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    cases h4 : (!prevWord && Nat.beq c 99 && natListStartsWith (c :: c2 :: rest2) (strToNats "const ")) with
    | true =>
      simp only [h4, ↓reduceIte] at hOk ⊢
      have hSwC : natListStartsWith (c :: c2 :: rest2) (strToNats "const ") = true := (Bool.and_eq_true _ _ |>.mp h4).2
      exact checkUniformNoShadow_step_decl t hTNotWord "const " hTNotConst c c2 rest2 b p 6 strToNats_const_len hLastL hSwC hStep hOk
    | false =>
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases h5 : (!prevWord && Nat.beq c 111 && natListStartsWith (c :: c2 :: rest2) (strToNats "override ")) with
      | true =>
        simp only [h5, ↓reduceIte] at hOk ⊢
        have hSwO : natListStartsWith (c :: c2 :: rest2) (strToNats "override ") = true := (Bool.and_eq_true _ _ |>.mp h5).2
        exact checkUniformNoShadow_step_decl t hTNotWord "override " hTNotOvr c c2 rest2 b p 9 strToNats_override_len hLastL hSwO hStep hOk
      | false =>
        simp only [h5, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases h6 : (Nat.beq c 40 || Nat.beq c 44 || Nat.beq c 41 || Nat.beq c 32) with
        | true =>
          simp only [h6, ↓reduceIte] at hOk ⊢
          exact checkUniformNoShadow_step_param t hTNotWord c c2 rest2 b p hLastL hStep hOk
        | false =>
          simp only [h6, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          exact hStep hOk

/-- Unified compositional split of `checkUniformNoShadowSinglePass` across `a ++ b` when chunk `a`
    ends with `t ∈ {59, 125}` (`;` or `}`), has zero `prog_n`, and closes every `var<...>` inside `a`. -/
theorem checkUniformNoShadow_append_term (t : Nat) (hT : t = 59 ∨ t = 125)
    (a b : List Nat) (hLast : a.getLast? = some t)
    (hNoProgN : natListContainsSub a (strToNats "prog_n") = false)
    (hBal : allVarAnglesBalanced a = true)
    (hOkA : checkUniformNoShadowSinglePass false 0 a = true) :
    checkUniformNoShadowSinglePass false 0 (a ++ b) =
      checkUniformNoShadowSinglePass false 0 b := by
  have hTNotWord : isWgslWordNat t = false := by rcases hT with rfl | rfl <;> rfl
  have hTNe32 : t ≠ 32 := by rcases hT with rfl | rfl <;> omega
  have hTNe60 : t ≠ 60 := by rcases hT with rfl | rfl <;> omega
  have hTNe62 : t ≠ 62 := by rcases hT with rfl | rfl <;> omega
  have hTNotLet : t ∉ strToNats "let " := by rcases hT with rfl | rfl <;> decide
  have hTNotVar : t ∉ strToNats "var" := by rcases hT with rfl | rfl <;> decide
  have hTNotFn : t ∉ strToNats "fn " := by rcases hT with rfl | rfl <;> decide
  have hTNotConst : t ∉ strToNats "const " := by rcases hT with rfl | rfl <;> decide
  have hTNotOvr : t ∉ strToNats "override " := by rcases hT with rfl | rfl <;> decide
  have hTNotUni : t ∉ strToNats "uniform>" := by rcases hT with rfl | rfl <;> decide
  have hAux : ∀ (l : List Nat), l.getLast? = some t →
      natListContainsSub l (strToNats "prog_n") = false →
      allVarAnglesBalanced l = true →
      ∀ prevWord p,
        checkUniformNoShadowSinglePass prevWord p l = true →
        checkUniformNoShadowSinglePass prevWord p (l ++ b) =
          checkUniformNoShadowSinglePass false p b := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons c rest ih =>
      intro hLastL hNoPN hBalL prevWord p hOk
      unfold allVarAnglesBalanced at hBalL
      simp only [Bool.and_eq_true] at hBalL
      rcases hBalL with ⟨hBalHead, hBalTail⟩
      have hTIn : t ∈ c :: rest := List.mem_of_getLast? hLastL
      have hSwLet := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "let ") t hTIn hTNotLet
      have hSwVar := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "var") t hTIn hTNotVar
      have hSwFn := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "fn ") t hTIn hTNotFn
      have hSwConst := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "const ") t hTIn hTNotConst
      have hSwOvr := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "override ") t hTIn hTNotOvr
      have hNoPNTail := (natListContainsSub_cons_false c rest (strToNats "prog_n") (by decide) hNoPN).2
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hLastL
        subst hLastL
        simp only [List.singleton_append]
        conv => lhs; rw [checkUniformNoShadowSinglePass]
        rcases hT with rfl | rfl
        · simp only [show Nat.beq 59 108 = false by rfl, show Nat.beq 59 118 = false by rfl,
            show Nat.beq 59 102 = false by rfl, show Nat.beq 59 99 = false by rfl,
            show Nat.beq 59 111 = false by rfl, show Nat.beq 59 40 = false by rfl,
            show Nat.beq 59 44 = false by rfl, show Nat.beq 59 41 = false by rfl,
            show Nat.beq 59 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hTNotWord]
        · simp only [show Nat.beq 125 108 = false by rfl, show Nat.beq 125 118 = false by rfl,
            show Nat.beq 125 102 = false by rfl, show Nat.beq 125 99 = false by rfl,
            show Nat.beq 125 111 = false by rfl, show Nat.beq 125 40 = false by rfl,
            show Nat.beq 125 44 = false by rfl, show Nat.beq 125 41 = false by rfl,
            show Nat.beq 125 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hTNotWord]
      | cons c2 rest2 =>
        have hLast' : (c2 :: rest2).getLast? = some t := by
          simpa [List.getLast?_cons_cons] using hLastL
        have hStep := ih hLast' hNoPNTail hBalTail (isWgslWordNat c) p
        simp only [List.cons_append] at hSwLet hSwVar hSwFn hSwConst hSwOvr hStep ⊢
        unfold checkUniformNoShadowSinglePass at hOk
        conv => lhs; rw [checkUniformNoShadowSinglePass]
        dsimp only at hOk ⊢
        rw [hSwLet, hSwVar]
        by_cases h1 : (!prevWord && Nat.beq c 108 && natListStartsWith (c :: c2 :: rest2) (strToNats "let ")) = true
        · simp only [h1, ↓reduceIte] at hOk ⊢
          have hSwL : natListStartsWith (c :: c2 :: rest2) (strToNats "let ") = true := (Bool.and_eq_true _ _ |>.mp h1).2
          exact checkUniformNoShadow_step_let t hTNotWord hTNotLet c c2 rest2 b p hLastL hNoPN hSwL hStep hOk
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          by_cases h2 : (!prevWord && Nat.beq c 118 && natListStartsWith (c :: c2 :: rest2) (strToNats "var")) = true
          · simp only [h2, ↓reduceIte] at hOk ⊢
            have hSwV : natListStartsWith (c :: c2 :: rest2) (strToNats "var") = true := (Bool.and_eq_true _ _ |>.mp h2).2
            exact checkUniformNoShadow_step_var t hTNotWord hTNe32 hTNe60 hTNe62 hTNotVar hTNotUni c c2 rest2 b p hLastL hBalHead hSwV hStep hOk
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
            exact checkUniformNoShadow_step_fn_tail t hTNotWord hTNotFn hTNotConst hTNotOvr
              c c2 rest2 b prevWord p hLastL hSwFn hSwConst hSwOvr hStep hOk
  exact hAux a hLast hNoProgN hBal false 0 hOkA

theorem checkUniformNoShadow_append_brace (a b : List Nat)
    (hLast : a.getLast? = some 125)
    (hNoProgN : natListContainsSub a (strToNats "prog_n") = false)
    (hBal : allVarAnglesBalanced a = true)
    (hOkA : checkUniformNoShadowSinglePass false 0 a = true) :
    checkUniformNoShadowSinglePass false 0 (a ++ b) =
      checkUniformNoShadowSinglePass false 0 b :=
  checkUniformNoShadow_append_term 125 (Or.inr rfl) a b hLast hNoProgN hBal hOkA

theorem checkUniformNoShadow_append_semi (a b : List Nat)
    (hLast : a.getLast? = some 59)
    (hNoProgN : natListContainsSub a (strToNats "prog_n") = false)
    (hBal : allVarAnglesBalanced a = true)
    (hOkA : checkUniformNoShadowSinglePass false 0 a = true) :
    checkUniformNoShadowSinglePass false 0 (a ++ b) =
      checkUniformNoShadowSinglePass false 0 b :=
  checkUniformNoShadow_append_term 59 (Or.inl rfl) a b hLast hNoProgN hBal hOkA

theorem normalizeWgslWsNat_append_ws_prefix (ws b : List Nat)
    (hWs : ws.all isWgslWsNat = true) :
    ∀ ps, normalizeWgslWsNat ps false [] (ws ++ b) = normalizeWgslWsNat false false [] b := by
  induction ws with
  | nil =>
    intro ps
    simp only [List.nil_append]
    induction b generalizing ps with
    | nil => rfl
    | cons x xs _ =>
      conv => lhs; rw [normalizeWgslWsNat]
      conv => rhs; rw [normalizeWgslWsNat]
      dsimp only
      split
      · rfl
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | cons x xs ih =>
    intro ps
    simp only [List.all_cons, Bool.and_eq_true] at hWs
    simp only [List.cons_append]
    conv => lhs; rw [normalizeWgslWsNat]
    simp only [hWs.1, ↓reduceIte]
    exact ih hWs.2 true

theorem checkBindingsSinglePass_noGroupOrBinding (maxGroups : Nat) (b : List Nat)
    (hNoG : natListContainsSub b (strToNats "@group(") = false)
    (hNoB : natListContainsSub b (strToNats "@binding(") = false) :
    ∀ seenMask skip, checkBindingsSinglePass maxGroups seenMask skip b = true := by
  induction b with
  | nil => intro _ _; rfl
  | cons c rest ih =>
    intro seenMask skip
    have ⟨hNoGH, hNoGT⟩ := natListContainsSub_cons_false c rest (strToNats "@group(") (by decide) hNoG
    have ⟨hNoBH, hNoBT⟩ := natListContainsSub_cons_false c rest (strToNats "@binding(") (by decide) hNoB
    cases skip with
    | succ k => exact ih hNoGT hNoBT seenMask k
    | zero =>
      conv => lhs; rw [checkBindingsSinglePass]
      by_cases h64 : Nat.beq c 64 = true
      · simp only [h64, hNoBH, hNoGH, Bool.false_eq_true, ↓reduceIte]
        exact ih hNoGT hNoBT seenMask 0
      · simp only [h64]
        exact ih hNoGT hNoBT seenMask 0

theorem checkBindingsSinglePass_append_semi_noGroupBinding (maxGroups : Nat) (a b : List Nat)
    (hLast : a.getLast? = some 59)
    (hNoG : natListContainsSub b (strToNats "@group(") = false)
    (hNoB : natListContainsSub b (strToNats "@binding(") = false) :
    ∀ seenMask skip,
      skip < a.length →
      checkBindingsSinglePass maxGroups seenMask skip a = true →
      checkBindingsSinglePass maxGroups seenMask skip (a ++ b) = true := by
  have hAux : ∀ (l : List Nat) (seenMask skip : Nat),
      l.getLast? = some 59 →
      skip < l.length →
      checkBindingsSinglePass maxGroups seenMask skip l = true →
      checkBindingsSinglePass maxGroups seenMask skip (l ++ b) = true := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons c rest ih =>
      intro seenMask skip hLastL hSk hOk
      cases skip with
      | succ k =>
        cases rest with
        | nil => simp at hSk
        | cons c2 rest2 =>
          have hLast' : (c2 :: rest2).getLast? = some 59 := by
            simpa [List.getLast?_cons_cons] using hLastL
          simp only [List.cons_append]
          conv => lhs; rw [checkBindingsSinglePass]
          unfold checkBindingsSinglePass at hOk
          exact ih seenMask k hLast' (by simp at hSk ⊢; omega) hOk
      | zero =>
        have h59 : 59 ∈ c :: rest := List.mem_of_getLast? hLastL
        have hSwB := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "@binding(") 59 h59 (by decide)
        have hSwG := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "@group(") 59 h59 (by decide)
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hLastL
          subst hLastL
          simp only [List.singleton_append]
          conv => lhs; rw [checkBindingsSinglePass]
          simp only [show Nat.beq 59 64 = false by rfl, Bool.false_eq_true, ↓reduceIte]
          exact checkBindingsSinglePass_noGroupOrBinding maxGroups b hNoG hNoB seenMask 0
        | cons c2 rest2 =>
          have hLast' : (c2 :: rest2).getLast? = some 59 := by
            simpa [List.getLast?_cons_cons] using hLastL
          simp only [List.cons_append] at hSwB hSwG ⊢
          unfold checkBindingsSinglePass at hOk
          conv => lhs; rw [checkBindingsSinglePass]
          by_cases h64 : Nat.beq c 64 = true
          · simp only [h64, ↓reduceIte, hSwB, hSwG] at hOk ⊢
            by_cases hB : natListStartsWith (c :: c2 :: rest2) (strToNats "@binding(") = true
            · simp only [hB, ↓reduceIte] at hOk; cases hOk
            · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              by_cases hG : natListStartsWith (c :: c2 :: rest2) (strToNats "@group(") = true
              · simp only [hG, ↓reduceIte] at hOk ⊢
                have hGt7 : 7 < (c :: c2 :: rest2).length :=
                  natListStartsWith_len_lt (c :: c2 :: rest2) (strToNats "@group(") 59 hG h59 (by decide)
                have hDrop7Eq : (c :: c2 :: (rest2 ++ b)).drop 7 = (c :: c2 :: rest2).drop 7 ++ b := by
                  have := List.drop_append_of_le_length (l₁ := c :: c2 :: rest2) (l₂ := b) (i := 7) (by omega)
                  simpa only [List.cons_append] using this
                rw [hDrop7Eq]
                split at hOk
                · rename_i gC bC r13 hD7
                  rw [hD7]
                  simp only [List.cons_append]
                  have hLenGe20 : 19 < (c2 :: rest2).length := by
                    have hR13Ne : r13 ≠ [] := by
                      intro hNil; subst hNil
                      have hLastD7 : ((c :: c2 :: rest2).drop 7).getLast? = some 59 := by
                        rw [List.getLast?_drop]
                        have hN : ¬ ((c :: c2 :: rest2).length ≤ 7) := by omega
                        simp only [hN, ↓reduceIte]; exact hLastL
                      rw [hD7] at hLastD7; simp at hLastD7
                    have hR13Pos : 0 < r13.length := by cases r13 with | nil => exact absurd rfl hR13Ne | cons _ _ => simp
                    have hL := congrArg List.length hD7
                    simp only [List.length_drop, List.length_cons] at hL ⊢
                    omega
                  split at hOk
                  · rename_i hRng; simp only [hRng, ↓reduceIte]
                    split at hOk
                    · rename_i hUniq; simp only [hUniq, ↓reduceIte]
                      exact ih (seenMask ||| (1 <<< ((gC - 48) * 6 + (bC - 48)))) 19
                        hLast' hLenGe20 hOk
                    · cases hOk
                  · cases hOk
                · cases hOk
              · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                exact ih seenMask 0 hLast' (by simp) hOk
          · simp only [h64] at hOk ⊢
            exact ih seenMask 0 hLast' (by simp) hOk
  intro seenMask skip hSk hOk
  exact hAux a seenMask skip hLast hSk hOk

/-- Direct production-emitter header prefix binding (`Wrela.Impl.Wgsl.EmitWgsl.emitWgslSource`). -/
theorem emitWgslSource_header_prefix (m : Wrela.Spec.WgslVm.WgslModuleSpec) :
    Wrela.Impl.Wgsl.EmitWgsl.emitWgslSource m =
      "// @generated by wrela-lean" ++ Wrela.Impl.Wgsl.EmitWgsl.emitWgslBody m := rfl

end Wrela.Proof.WgslSemanticsChunk
