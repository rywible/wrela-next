/-
Chunk-Compositional Entrypoint & Main-Body Lemmas for `Wrela.Proof.WgslSemantics`
(`Wrela.Proof.WgslSemanticsMain`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
Splits `collectBracedBodyNat`, `findAtBraceDepthZeroNat`, `hasWordReturnNat`, and all
`checkEmittedWgslNats` scans across `<= 320`-byte chunks so BOTH `leanchecker-paranoid`
AND `nanoda_bin` verify every emitted shader cleanly with shallow recursion depth.
-/

import Wrela.Spec.WgslSemantics
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Proof.WgslSemanticsChunk
import Wrela.Proof.WgslSemanticsParts

set_option maxRecDepth 8192

namespace Wrela.Proof.WgslSemanticsMain

open Wrela.Spec.WgslSemantics
open Wrela.Proof.WgslSemanticsChunk
open Wrela.Proof.WgslSemanticsParts

-- ============================================================================
-- Section 1: Chunk-Compositional `collectBracedBodyNat`, `findAtBraceDepthZeroNat`,
--            `hasWordReturnNat`, and Entrypoint Extraction
-- ============================================================================

/-- Tracks brace depth (`d ≥ 1`) across a chunk `a` inside `collectBracedBodyNat`,
    returning `some d'` iff `a` never closes the outer brace (`d = 1` + `'}'`). -/
def braceBalanceOk (d : Nat) : List Nat → Option Nat
  | [] => some d
  | c :: rest =>
    if Nat.beq c 123 then braceBalanceOk (d + 1) rest
    else if Nat.beq c 125 then
      if Nat.beq d 1 then none else braceBalanceOk (d - 1) rest
    else braceBalanceOk d rest

theorem collectBracedBodyNat_append (d : Nat) (acc a b : List Nat) (d' : Nat)
    (hBal : braceBalanceOk d a = some d') :
    collectBracedBodyNat d acc (a ++ b) = collectBracedBodyNat d' (a.reverse ++ acc) b := by
  induction a generalizing d acc with
  | nil =>
    simp only [braceBalanceOk] at hBal
    injection hBal with hd; subst hd
    simp only [List.nil_append, List.reverse_nil]
  | cons c rest ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc]
    unfold braceBalanceOk at hBal
    conv => lhs; rw [collectBracedBodyNat]
    cases h123 : Nat.beq c 123 with
    | true =>
      simp only [h123, ↓reduceIte] at hBal ⊢
      exact ih (d + 1) (c :: acc) hBal
    | false =>
      simp only [h123, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
      cases h125 : Nat.beq c 125 with
      | true =>
        simp only [h125, ↓reduceIte] at hBal ⊢
        cases hd1 : Nat.beq d 1 with
        | true => simp only [hd1, ↓reduceIte] at hBal; cases hBal
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
          exact ih (d - 1) (c :: acc) hBal
      | false =>
        simp only [h125, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
        exact ih d (c :: acc) hBal

theorem collectBracedBodyNat_acc (d : Nat) (acc1 acc2 a : List Nat) (out : List Nat)
    (h : collectBracedBodyNat d acc1 a = some out) :
    collectBracedBodyNat d (acc1 ++ acc2) a = some (acc2.reverse ++ out) := by
  induction a generalizing d acc1 out with
  | nil => simp [collectBracedBodyNat] at h
  | cons c rest ih =>
    unfold collectBracedBodyNat at h ⊢
    cases h123 : Nat.beq c 123 with
    | true =>
      simp only [h123, ↓reduceIte] at h ⊢
      exact ih (d + 1) (c :: acc1) out h
    | false =>
      simp only [h123, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h125 : Nat.beq c 125 with
      | true =>
        simp only [h125, ↓reduceIte] at h ⊢
        cases hd1 : Nat.beq d 1 with
        | true =>
          simp only [hd1, ↓reduceIte] at h ⊢
          injection h with hOut; subst hOut
          rw [List.reverse_append]
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (d - 1) (c :: acc1) out h
      | false =>
        simp only [h125, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih d (c :: acc1) out h

theorem collectBracedBodyNat_finish (d : Nat) (acc a inner : List Nat)
    (hFin : collectBracedBodyNat d [] a = some inner) :
    collectBracedBodyNat d acc a = some (acc.reverse ++ inner) :=
  collectBracedBodyNat_acc d [] acc a inner hFin

/-- Steps `skipBalancedParensNat` across `a ++ b` when `a` closes the balanced parens completely. -/
theorem skipBalancedParensNat_append (d : Nat) (a b rem : List Nat)
    (h : skipBalancedParensNat d a = some rem) :
    skipBalancedParensNat d (a ++ b) = some (rem ++ b) := by
  induction a generalizing d rem with
  | nil => simp [skipBalancedParensNat] at h
  | cons c rest ih =>
    simp only [List.cons_append]
    unfold skipBalancedParensNat at h ⊢
    cases h40 : Nat.beq c 40 with
    | true =>
      simp only [h40, ↓reduceIte] at h ⊢
      exact ih (d + 1) rem h
    | false =>
      simp only [h40, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h41 : Nat.beq c 41 with
      | true =>
        simp only [h41, ↓reduceIte] at h ⊢
        cases hd1 : Nat.beq d 1 with
        | true =>
          simp only [hd1, ↓reduceIte] at h ⊢
          injection h with hr; subst hr; rfl
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (d - 1) rem h
      | false =>
        simp only [h41, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih d rem h

theorem skipToOpenBraceNat_append (a b rem : List Nat)
    (h : skipToOpenBraceNat a = some rem) :
    skipToOpenBraceNat (a ++ b) = some (rem ++ b) := by
  induction a generalizing rem with
  | nil => simp [skipToOpenBraceNat] at h
  | cons c rest ih =>
    simp only [List.cons_append]
    unfold skipToOpenBraceNat at h ⊢
    cases h123 : Nat.beq c 123 with
    | true =>
      simp only [h123, ↓reduceIte] at h ⊢
      injection h with hr; subst hr; rfl
    | false =>
      simp only [h123, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih rem h

/-- Extracts `@compute@workgroup_size(...)fn main(...){` header in 1 step, leaving `collectBracedBodyNat 1 [] (afterOpen ++ tail)`. -/
theorem extractComputeMainBodyNat_of_hdr (hdr tail afterWg afterOpen : List Nat)
    (hNe : hdr ≠ [])
    (hPfx : natListStartsWith hdr (strToNats "@compute@workgroup_size(") = true)
    (hLen1 : (strToNats "@compute@workgroup_size(").length ≤ hdr.length)
    (hPar : skipBalancedParensNat 1 (hdr.drop (strToNats "@compute@workgroup_size(").length) = some afterWg)
    (hFnPfx : natListStartsWith afterWg (strToNats "fn main(") = true)
    (hLen2 : (strToNats "fn main(").length ≤ afterWg.length)
    (hBrace : skipToOpenBraceNat (afterWg.drop (strToNats "fn main(").length) = some afterOpen) :
    extractComputeMainBodyNat (hdr ++ tail) = collectBracedBodyNat 1 [] (afterOpen ++ tail) := by
  cases hdr with
  | nil => exact absurd rfl hNe
  | cons c rest =>
    simp only [List.cons_append]
    unfold extractComputeMainBodyNat
    have hS1 : natListStartsWith (c :: (rest ++ tail)) (strToNats "@compute@workgroup_size(") = true := by
      simpa [List.cons_append] using natListStartsWith_append_true (c :: rest) tail _ hPfx
    simp only [hS1, ↓reduceIte]
    have hD1 : (c :: (rest ++ tail)).drop (strToNats "@compute@workgroup_size(").length =
        (c :: rest).drop (strToNats "@compute@workgroup_size(").length ++ tail := by
      simpa [List.cons_append] using List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := tail) hLen1
    rw [hD1, skipBalancedParensNat_append 1 _ tail afterWg hPar]
    dsimp only
    have hS2 : natListStartsWith (afterWg ++ tail) (strToNats "fn main(") = true :=
      natListStartsWith_append_true afterWg tail _ hFnPfx
    simp only [hS2, ↓reduceIte]
    rw [List.drop_append_of_le_length hLen2, skipToOpenBraceNat_append _ tail afterOpen hBrace]

private theorem natListStartsWith_false_of_contains_false {c : Nat} {rs pat : List Nat}
    (h : natListContainsSub (c :: rs) pat = false) :
    natListStartsWith (c :: rs) pat = false := by
  cases pat with
  | nil => simp [natListContainsSub] at h
  | cons p ps =>
    simp only [natListContainsSub, Bool.or_eq_false_iff] at h
    simpa [natListStartsWith] using h.1

private theorem natListContainsSub_tail_of_false {c : Nat} {rs pat : List Nat}
    (h : natListContainsSub (c :: rs) pat = false) :
    natListContainsSub rs pat = false := by
  cases pat with
  | nil => simp [natListContainsSub] at h
  | cons p ps =>
    simp only [natListContainsSub, Bool.or_eq_false_iff] at h
    exact h.2

/-- Skips a prefix `a` in `extractEntrypointBodyNat entryPrefix (a ++ b)` when `a` ends in `t` (`59` or `125`)
    not occurring in `entryPrefix`, and `entryPrefix` does not occur in `a`. -/
theorem extractEntrypointBodyNat_append_skip (entryPrefix a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNotIn : t ∉ entryPrefix)
    (hNo : natListContainsSub a entryPrefix = false) :
    extractEntrypointBodyNat entryPrefix (a ++ b) = extractEntrypointBodyNat entryPrefix b := by
  induction a with
  | nil => simp at hLast
  | cons c rest ih =>
    simp only [List.cons_append]
    conv => lhs; rw [extractEntrypointBodyNat]
    have hNoStartA : natListStartsWith (c :: rest) entryPrefix = false :=
      natListStartsWith_false_of_contains_false hNo
    have hNoStart : natListStartsWith (c :: (rest ++ b)) entryPrefix = false := by
      have hCross := natListStartsWith_append_of_mem_not_mem (c :: rest) b entryPrefix t
        (List.mem_of_getLast? hLast) hNotIn
      simpa [List.cons_append, hNoStartA] using hCross
    simp only [hNoStart, Bool.false_eq_true, ↓reduceIte]
    cases rest with
    | nil => simp only [List.nil_append]
    | cons c2 r2 =>
      have hLast2 : (c2 :: r2).getLast? = some t := by simpa using hLast
      have hNo2 : natListContainsSub (c2 :: r2) entryPrefix = false :=
        natListContainsSub_tail_of_false hNo
      exact ih hLast2 hNo2

/-- Extracts `entryPrefix` at the head of `hdr ++ tail`. -/
theorem extractEntrypointBodyNat_of_hdr (entryPrefix hdr tail afterOpen : List Nat)
    (hNe : hdr ≠ [])
    (hPfx : natListStartsWith hdr entryPrefix = true)
    (hLen : entryPrefix.length ≤ hdr.length)
    (hBrace : skipToOpenBraceNat (hdr.drop entryPrefix.length) = some afterOpen) :
    extractEntrypointBodyNat entryPrefix (hdr ++ tail) = collectBracedBodyNat 1 [] (afterOpen ++ tail) := by
  cases hdr with
  | nil => exact absurd rfl hNe
  | cons c rest =>
    simp only [List.cons_append]
    unfold extractEntrypointBodyNat
    have hS : natListStartsWith (c :: (rest ++ tail)) entryPrefix = true := by
      simpa [List.cons_append] using natListStartsWith_append_true (c :: rest) tail _ hPfx
    simp only [hS, ↓reduceIte]
    have hD : (c :: (rest ++ tail)).drop entryPrefix.length = (c :: rest).drop entryPrefix.length ++ tail := by
      simpa [List.cons_append] using List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := tail) hLen
    rw [hD, skipToOpenBraceNat_append _ tail afterOpen hBrace]

/-- Tracks brace depth (`d ≥ 0`) across a chunk `a` inside `findAtBraceDepthZeroNat`,
    returning `some d'` iff `a` never drops below `d = 0`. -/
def braceBalanceZeroOk (d : Nat) : List Nat → Option Nat
  | [] => some d
  | c :: rest =>
    if Nat.beq c 123 then braceBalanceZeroOk (d + 1) rest
    else if Nat.beq c 125 then
      if Nat.beq d 0 then none else braceBalanceZeroOk (d - 1) rest
    else braceBalanceZeroOk d rest

private theorem natListStartsWith_trans : ∀ (l1 l2 l3 : List Nat),
    natListStartsWith l1 l2 = true → natListStartsWith l2 l3 = true →
    natListStartsWith l1 l3 = true := by
  intro l1 l2 l3 h12 h23
  induction l3 generalizing l1 l2 with
  | nil => cases l1 <;> rfl
  | cons u ru ih3 =>
    cases l2 with
    | nil => simp [natListStartsWith] at h23
    | cons v rv =>
      cases l1 with
      | nil => simp [natListStartsWith] at h12
      | cons w rw' =>
        simp only [natListStartsWith, Bool.and_eq_true] at h12 h23 ⊢
        refine ⟨?_, ih3 rw' rv h12.2 h23.2⟩
        rw [Nat.eq_of_beq_eq_true h12.1, Nat.eq_of_beq_eq_true h23.1]
        exact Nat.beq_refl u

/-- If `a` ends with `t` (`59` or `125`) and `a` does not contain a non-empty prefix `np` of `needle`
    (with `t ∉ np`), and `braceBalanceZeroOk d a = some d'`, then `findAtBraceDepthZeroNat` skips `a` cleanly! -/
theorem findAtBraceDepthZeroNat_append_skip (needle np : List Nat) (d : Nat) (acc a b : List Nat)
    (d' t : Nat)
    (hPfx : natListStartsWith needle np = true)
    (hLast : a.getLast? = some t)
    (hNotIn : t ∉ np)
    (hNoNp : natListContainsSub a np = false)
    (hBal : braceBalanceZeroOk d a = some d') :
    findAtBraceDepthZeroNat needle d acc (a ++ b) = findAtBraceDepthZeroNat needle d' (a.reverse ++ acc) b := by
  have hStartFalse : ∀ (xs : List Nat), xs.getLast? = some t → natListContainsSub xs np = false →
      natListStartsWith (xs ++ b) needle = false := by
    intro xs hL hNo
    cases hS : natListStartsWith (xs ++ b) needle with
    | false => rfl
    | true =>
      have hNpS : natListStartsWith (xs ++ b) np = true :=
        natListStartsWith_trans (xs ++ b) needle np hS hPfx
      rw [natListStartsWith_append_of_mem_not_mem xs b np t (List.mem_of_getLast? hL) hNotIn] at hNpS
      cases xs with
      | nil => simp at hL
      | cons c rs =>
        have hF := natListStartsWith_false_of_contains_false hNo
        rw [hF] at hNpS
        cases hNpS
  induction a generalizing d acc with
  | nil => simp at hLast
  | cons c rest ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc]
    unfold braceBalanceZeroOk at hBal
    conv => lhs; rw [findAtBraceDepthZeroNat.eq_def]
    dsimp only
    have hNS : natListStartsWith (c :: (rest ++ b)) needle = false := by
      simpa [List.cons_append] using hStartFalse (c :: rest) hLast hNoNp
    simp only [hNS, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases rest with
    | nil =>
      simp only [List.nil_append, List.reverse_nil]
      cases h123 : Nat.beq c 123 with
      | true =>
        simp only [h123, ↓reduceIte] at hBal ⊢
        simp only [braceBalanceZeroOk] at hBal
        injection hBal with hd; subst hd; rfl
      | false =>
        simp only [h123, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
        cases h125 : Nat.beq c 125 with
        | true =>
          simp only [h125, ↓reduceIte] at hBal ⊢
          cases hd0 : Nat.beq d 0 with
          | true => simp only [hd0, ↓reduceIte] at hBal; cases hBal
          | false =>
            simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
            simp only [braceBalanceZeroOk] at hBal
            injection hBal with hd; subst hd; rfl
        | false =>
          simp only [h125, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
          simp only [braceBalanceZeroOk] at hBal
          injection hBal with hd; subst hd; rfl
    | cons c2 r2 =>
      have hLast2 : (c2 :: r2).getLast? = some t := by simpa using hLast
      have hNo2 : natListContainsSub (c2 :: r2) np = false :=
        natListContainsSub_tail_of_false hNoNp
      cases h123 : Nat.beq c 123 with
      | true =>
        simp only [h123, ↓reduceIte] at hBal ⊢
        exact ih (d + 1) (c :: acc) hLast2 hNo2 hBal
      | false =>
        simp only [h123, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
        cases h125 : Nat.beq c 125 with
        | true =>
          simp only [h125, ↓reduceIte] at hBal ⊢
          cases hd0 : Nat.beq d 0 with
          | true => simp only [hd0, ↓reduceIte] at hBal; cases hBal
          | false =>
            simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
            exact ih (d - 1) (c :: acc) hLast2 hNo2 hBal
        | false =>
          simp only [h125, Bool.false_eq_true, ↓reduceIte] at hBal ⊢
          exact ih d (c :: acc) hLast2 hNo2 hBal

theorem findAtBraceDepthZeroNat_acc (needle : List Nat) (d : Nat) (acc1 acc2 a out : List Nat)
    (hBnd : acc2 = [] ∨ acc2.head? = some 59 ∨ acc2.head? = some 125)
    (h : findAtBraceDepthZeroNat needle d acc1 a = some out) :
    findAtBraceDepthZeroNat needle d (acc1 ++ acc2) a = some (acc2.reverse ++ out) := by
  induction a generalizing d acc1 out with
  | nil => simp [findAtBraceDepthZeroNat] at h
  | cons c rest ih =>
    unfold findAtBraceDepthZeroNat at h ⊢
    dsimp only at h ⊢
    have hStep : ∀ (b1 : Bool),
        (if (Nat.beq d 0 && b1 && natListStartsWith (c :: rest) needle) = true then some acc1.reverse
         else if Nat.beq c 123 then findAtBraceDepthZeroNat needle (d + 1) (c :: acc1) rest
         else if Nat.beq c 125 then if Nat.beq d 0 then none else findAtBraceDepthZeroNat needle (d - 1) (c :: acc1) rest
         else findAtBraceDepthZeroNat needle d (c :: acc1) rest) = some out →
        (if (Nat.beq d 0 && b1 && natListStartsWith (c :: rest) needle) = true then some (acc1 ++ acc2).reverse
         else if Nat.beq c 123 then findAtBraceDepthZeroNat needle (d + 1) (c :: (acc1 ++ acc2)) rest
         else if Nat.beq c 125 then if Nat.beq d 0 then none else findAtBraceDepthZeroNat needle (d - 1) (c :: (acc1 ++ acc2)) rest
         else findAtBraceDepthZeroNat needle d (c :: (acc1 ++ acc2)) rest) = some (acc2.reverse ++ out) := by
      intro b1 hb
      cases hHit : (Nat.beq d 0 && b1 && natListStartsWith (c :: rest) needle) with
      | true =>
        simp only [hHit, ↓reduceIte] at hb ⊢
        injection hb with hOut; subst hOut
        rw [List.reverse_append]
      | false =>
        simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        cases h123 : Nat.beq c 123 with
        | true =>
          simp only [h123, ↓reduceIte] at hb ⊢
          exact ih (d + 1) (c :: acc1) out hb
        | false =>
          simp only [h123, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          cases h125 : Nat.beq c 125 with
          | true =>
            simp only [h125, ↓reduceIte] at hb ⊢
            cases hd0 : Nat.beq d 0 with
            | true => simp only [hd0, ↓reduceIte] at hb; cases hb
            | false =>
              simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hb ⊢
              exact ih (d - 1) (c :: acc1) out hb
          | false =>
            simp only [h125, Bool.false_eq_true, ↓reduceIte] at hb ⊢
            exact ih d (c :: acc1) out hb
    cases acc1 with
    | nil =>
      simp only [List.nil_append] at hStep ⊢
      rcases hBnd with rfl | h59 | h125
      · exact hStep true h
      · cases acc2 with
        | nil => cases h59
        | cons p ps =>
          injection h59 with hp; subst hp
          exact hStep true h
      · cases acc2 with
        | nil => cases h125
        | cons p ps =>
          injection h125 with hp; subst hp
          exact hStep true h
    | cons p ps =>
      exact hStep (Nat.beq p 59 || Nat.beq p 125) h

theorem hasWordReturnNat_append_term (a b : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNonWord : isWgslWordNat t = false)
    (hNotIn : t ∉ strToNats "return") (pw : Bool) :
    hasWordReturnNat pw (a ++ b) = (hasWordReturnNat pw a || hasWordReturnNat false b) := by
  induction a generalizing pw with
  | nil => simp at hLast
  | cons c rest ih =>
    simp only [List.cons_append]
    conv => lhs; rw [hasWordReturnNat]
    conv => rhs; arg 1; rw [hasWordReturnNat]
    have hS' : natListStartsWith (c :: (rest ++ b)) (strToNats "return") =
        natListStartsWith (c :: rest) (strToNats "return") := by
      simpa [List.cons_append] using natListStartsWith_append_of_mem_not_mem (c :: rest) b
        (strToNats "return") t (List.mem_of_getLast? hLast) hNotIn
    have hTail : hasWordReturnNat (isWgslWordNat c) (rest ++ b) =
        (hasWordReturnNat (isWgslWordNat c) rest || hasWordReturnNat false b) := by
      cases rest with
      | nil =>
        have hc : c = t := by simpa using hLast
        subst hc
        simp [hNonWord, hasWordReturnNat]
      | cons c2 r2 =>
        exact ih (by simpa using hLast) (isWgslWordNat c)
    rw [hS', hTail]
    cases hM : natListStartsWith (c :: rest) (strToNats "return") with
    | false => simp
    | true =>
      have hRetLen : (strToNats "return").length = 6 := by decide
      have hLt : 6 < (c :: rest).length := by
        have h := natListStartsWith_len_lt (c :: rest) (strToNats "return") t hM
          (List.mem_of_getLast? hLast) hNotIn
        omega
      have hDrop : (c :: (rest ++ b)).drop 6 = (c :: rest).drop 6 ++ b := by
        simpa [List.cons_append] using List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := b) (i := 6) (by omega)
      rw [hDrop]
      cases hD : (c :: rest).drop 6 with
      | cons x xs => simp [Bool.or_assoc]
      | nil =>
        have hLe : (c :: rest).length ≤ 6 := List.drop_eq_nil_iff.mp hD
        omega

-- ============================================================================
-- Section 2: `MainChunkOk` — Compositional Scanner for `<= 320`-Byte Main Chunks
-- ============================================================================

/-- Bundles all `checkEmittedWgslNats` scan invariants for a normalized chunk `c` ending in `;` or `}`
    (allowing arbitrary counts of barriers, wgLoads, entrypoints, storage/texture decls, and bind groups). -/
structure MainChunkOk (c : List Nat) (t : Nat)
    (nSt nStR nStRW nTex nBar nWgL nComp nVert nFrag nMain nG0 nG1 : Nat) : Prop where
  termOk   : t = 59 ∨ t = 125
  lastTerm : c.getLast? = some t
  noShadow : checkUniformNoShadowSinglePass false 0 c = true
  noWg     : natListContainsSub c (strToNats "var<workgroup") = false
  noPriv   : natListContainsSub c (strToNats "var<private") = false
  noPtr    : natListContainsSub c (strToNats "ptr<") = false
  noEnable : hasWordPrefixNat (strToNats "enable ") false c = false
  noReq    : hasWordPrefixNat (strToNats "requires ") false c = false
  noAlias  : hasWordPrefixNat (strToNats "alias ") false c = false
  noStBar  : natListContainsSub c (strToNats "storageBarrier") = false
  noTxBar  : natListContainsSub c (strToNats "textureBarrier") = false
  noTxStor : natListContainsSub c (strToNats "texture_storage_") = false
  noR32f   : natListContainsSub c (strToNats "r32float") = false
  cntSt    : countSubNatAux (strToNats "var<storage") 0 c = nSt
  cntStR   : countSubNatAux (strToNats "var<storage,read>") 0 c = nStR
  cntStRW  : countSubNatAux (strToNats "var<storage,read_write>") 0 c = nStRW
  cntTex   : countSubNatAux (strToNats "texture_") 0 c = nTex
  cntBar   : countSubNatAux (strToNats "workgroupBarrier()") 0 c = nBar
  cntWgL   : countSubNatAux (strToNats "workgroupUniformLoad(") 0 c = nWgL
  cntComp  : countSubNatAux (strToNats "@compute") 0 c = nComp
  cntVert  : countSubNatAux (strToNats "@vertex") 0 c = nVert
  cntFrag  : countSubNatAux (strToNats "@fragment") 0 c = nFrag
  cntMain  : countSubNatAux (strToNats "fn main(") 0 c = nMain
  cntG0    : countSubNatAux (strToNats "@group(0)@binding(0)") 0 c = nG0
  cntG1    : countSubNatAux (strToNats "@group(1)@binding(0)") 0 c = nG1
  noRoAsg  : hasIndexedAssignNat (strToNats "ro_slab[") false c = false
  noPiAsg  : hasIndexedAssignNat (strToNats "ping_in_slab[") false c = false

def mainChunkDec (c : List Nat) (t : Nat)
    (nSt nStR nStRW nTex nBar nWgL nComp nVert nFrag nMain nG0 nG1 : Nat) : Bool :=
  (t == 59 || t == 125) &&
  (c.getLast? == some t) &&
  checkUniformNoShadowSinglePass false 0 c &&
  !natListContainsSub c (fastNats "var<workgroup") &&
  !natListContainsSub c (fastNats "var<private") &&
  !natListContainsSub c (fastNats "ptr<") &&
  !hasWordPrefixNat (fastNats "enable ") false c &&
  !hasWordPrefixNat (fastNats "requires ") false c &&
  !hasWordPrefixNat (fastNats "alias ") false c &&
  !natListContainsSub c (fastNats "storageBarrier") &&
  !natListContainsSub c (fastNats "textureBarrier") &&
  !natListContainsSub c (fastNats "texture_storage_") &&
  !natListContainsSub c (fastNats "r32float") &&
  (countSubNatAux (fastNats "var<storage") 0 c == nSt) &&
  (countSubNatAux (fastNats "var<storage,read>") 0 c == nStR) &&
  (countSubNatAux (fastNats "var<storage,read_write>") 0 c == nStRW) &&
  (countSubNatAux (fastNats "texture_") 0 c == nTex) &&
  (countSubNatAux (fastNats "workgroupBarrier()") 0 c == nBar) &&
  (countSubNatAux (fastNats "workgroupUniformLoad(") 0 c == nWgL) &&
  (countSubNatAux (fastNats "@compute") 0 c == nComp) &&
  (countSubNatAux (fastNats "@vertex") 0 c == nVert) &&
  (countSubNatAux (fastNats "@fragment") 0 c == nFrag) &&
  (countSubNatAux (fastNats "fn main(") 0 c == nMain) &&
  (countSubNatAux (fastNats "@group(0)@binding(0)") 0 c == nG0) &&
  (countSubNatAux (fastNats "@group(1)@binding(0)") 0 c == nG1) &&
  !hasIndexedAssignNat (fastNats "ro_slab[") false c &&
  !hasIndexedAssignNat (fastNats "ping_in_slab[") false c

theorem mainChunkOk_of_dec {c : List Nat} {t nSt nStR nStRW nTex nBar nWgL nComp nVert nFrag nMain nG0 nG1 : Nat}
    (h : mainChunkDec c t nSt nStR nStRW nTex nBar nWgL nComp nVert nFrag nMain nG0 nG1 = true) :
    MainChunkOk c t nSt nStR nStRW nTex nBar nWgL nComp nVert nFrag nMain nG0 nG1 := by
  unfold mainChunkDec at h
  have hF : ∀ s : String, s.toByteArray.data.toList.all (fun b => b.toNat < 128) = true →
      fastNats s = strToNats s := fun s hs => (strToNats_eq_fastNats s hs).symm
  rw [hF "var<workgroup" (by decide), hF "var<private" (by decide), hF "ptr<" (by decide),
      hF "enable " (by decide), hF "requires " (by decide), hF "alias " (by decide),
      hF "storageBarrier" (by decide), hF "textureBarrier" (by decide),
      hF "texture_storage_" (by decide), hF "r32float" (by decide),
      hF "var<storage" (by decide), hF "var<storage,read>" (by decide),
      hF "var<storage,read_write>" (by decide), hF "texture_" (by decide),
      hF "workgroupBarrier()" (by decide), hF "workgroupUniformLoad(" (by decide),
      hF "@compute" (by decide), hF "@vertex" (by decide), hF "@fragment" (by decide),
      hF "fn main(" (by decide), hF "@group(0)@binding(0)" (by decide),
      hF "@group(1)@binding(0)" (by decide), hF "ro_slab[" (by decide),
      hF "ping_in_slab[" (by decide)] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

private theorem skipBalancedBracketsNat_append (d : Nat) (a b rem : List Nat)
    (h : skipBalancedBracketsNat d a = some rem) :
    skipBalancedBracketsNat d (a ++ b) = some (rem ++ b) := by
  induction a generalizing d rem with
  | nil => simp [skipBalancedBracketsNat] at h
  | cons c rest ih =>
    simp only [List.cons_append]
    unfold skipBalancedBracketsNat at h ⊢
    cases h91 : Nat.beq c 91 with
    | true =>
      simp only [h91, ↓reduceIte] at h ⊢
      exact ih (d + 1) rem h
    | false =>
      simp only [h91, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h93 : Nat.beq c 93 with
      | true =>
        simp only [h93, ↓reduceIte] at h ⊢
        cases hd1 : Nat.beq d 1 with
        | true =>
          simp only [hd1, ↓reduceIte] at h ⊢
          injection h with hr; subst hr; rfl
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (d - 1) rem h
      | false =>
        simp only [h93, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih d rem h

private theorem skipBalancedBracketsNat_getLast (d : Nat) (a rem : List Nat) (t : Nat)
    (hLast : a.getLast? = some t) (hNe : t ≠ 93)
    (h : skipBalancedBracketsNat d a = some rem) :
    rem.getLast? = some t := by
  induction a generalizing d rem with
  | nil => simp at hLast
  | cons c rest ih =>
    unfold skipBalancedBracketsNat at h
    cases rest with
    | nil =>
      have hc : c = t := by simpa using hLast
      subst hc
      have h93 : Nat.beq c 93 = false := beq_false_of_ne hNe
      cases h91 : Nat.beq c 91 with
      | true => simp only [h91, ↓reduceIte, skipBalancedBracketsNat] at h; cases h
      | false => simp only [h91, h93, Bool.false_eq_true, ↓reduceIte, skipBalancedBracketsNat] at h; cases h
    | cons c2 r2 =>
      have hLast2 : (c2 :: r2).getLast? = some t := by simpa using hLast
      cases h91 : Nat.beq c 91 with
      | true => simp only [h91, ↓reduceIte] at h; exact ih (d + 1) rem hLast2 h
      | false =>
        simp only [h91, Bool.false_eq_true, ↓reduceIte] at h
        cases h93 : Nat.beq c 93 with
        | true =>
          simp only [h93, ↓reduceIte] at h
          cases hd1 : Nat.beq d 1 with
          | true =>
            simp only [hd1, ↓reduceIte] at h
            injection h with hr; subst hr; exact hLast2
          | false => simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h; exact ih (d - 1) rem hLast2 h
        | false => simp only [h93, Bool.false_eq_true, ↓reduceIte] at h; exact ih d rem hLast2 h

private theorem startsAssignOpNat_append_of_last (rem b : List Nat) (t : Nat)
    (hT : t = 59 ∨ t = 125) (hLast : rem.getLast? = some t) :
    startsAssignOpNat (rem ++ b) = startsAssignOpNat rem := by
  cases rem with
  | nil => simp at hLast
  | cons a1 r1 =>
    cases r1 with
    | nil =>
      have ha1 : a1 = t := by simpa using hLast
      subst ha1
      rcases hT with rfl | rfl <;> rfl
    | cons a2 r2 =>
      cases r2 with
      | nil =>
        have ha2 : a2 = t := by simpa using hLast
        subst ha2
        rcases hT with rfl | rfl <;> (
          by_cases h61 : a1 = 61
          · subst h61; rfl
          · simp [startsAssignOpNat, h61])
      | cons a3 r3 =>
        have hEq3 : ∀ (l : List Nat), startsAssignOpNat (a1 :: a2 :: a3 :: l) =
            (if a1 == 61 then !(a2 == 61)
             else if (a1 == 43 || a1 == 45 || a1 == 42 || a1 == 47 || a1 == 37 || a1 == 38 || a1 == 124 || a1 == 94) && a2 == 61 then true
             else if (a1 == 60 && a2 == 60 && a3 == 61) || (a1 == 62 && a2 == 62 && a3 == 61) then true
             else if (a1 == 43 && a2 == 43) || (a1 == 45 && a2 == 45) then true
             else false) := by
          intro l
          unfold startsAssignOpNat
          split <;> simp_all
          · rename_i hNot61 heq
            intro h2; subst h2; exact hNot61 (a3 :: l) heq.2.symm
          · rename_i hNot61 h43 h45 h42 h47 h37 h38 h124 h94 h60 h62 h43p h45p
            refine ⟨?_, fun h1 h2 h3 => h60 l h1 h2 h3 rfl, fun h1 h2 h3 => h62 l h1 h2 h3 rfl⟩
            rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> simp_all
        simp only [List.cons_append]
        rw [hEq3 (r3 ++ b), hEq3 r3]

def allIndexedBracketsClosed (pat : List Nat) : List Nat → Bool
  | [] => true
  | c :: rest =>
    (if natListStartsWith (c :: rest) pat then
      (skipBalancedBracketsNat 1 ((c :: rest).drop pat.length)).isSome
    else true) && allIndexedBracketsClosed pat rest

theorem hasIndexedAssignNat_append_term (pat a b : List Nat) (t : Nat)
    (hT : t = 59 ∨ t = 125) (hLast : a.getLast? = some t)
    (hNotIn : t ∉ pat) (hClosed : allIndexedBracketsClosed pat a = true) (pw : Bool) :
    hasIndexedAssignNat pat pw (a ++ b) = (hasIndexedAssignNat pat pw a || hasIndexedAssignNat pat false b) := by
  have hNonW : isWgslWordNat t = false := by rcases hT with rfl | rfl <;> rfl
  have hNe93 : t ≠ 93 := by rcases hT with rfl | rfl <;> omega
  induction a generalizing pw with
  | nil => simp at hLast
  | cons c rest ih =>
    simp only [List.cons_append]
    conv => lhs; rw [hasIndexedAssignNat]
    conv => rhs; arg 1; rw [hasIndexedAssignNat]
    unfold allIndexedBracketsClosed at hClosed
    simp only [Bool.and_eq_true] at hClosed
    have hS' : natListStartsWith (c :: (rest ++ b)) pat = natListStartsWith (c :: rest) pat := by
      simpa [List.cons_append] using natListStartsWith_append_of_mem_not_mem (c :: rest) b pat t
        (List.mem_of_getLast? hLast) hNotIn
    have hTail : hasIndexedAssignNat pat (isWgslWordNat c) (rest ++ b) =
        (hasIndexedAssignNat pat (isWgslWordNat c) rest || hasIndexedAssignNat pat false b) := by
      cases rest with
      | nil =>
        have hc : c = t := by simpa using hLast
        subst hc
        simp [hNonW, hasIndexedAssignNat]
      | cons c2 r2 =>
        exact ih (by simpa using hLast) hClosed.2 (isWgslWordNat c)
    rw [hS', hTail]
    cases hM : natListStartsWith (c :: rest) pat with
    | false => simp
    | true =>
      have hIsSome := hClosed.1
      simp only [hM, ↓reduceIte] at hIsSome
      cases hSk : skipBalancedBracketsNat 1 ((c :: rest).drop pat.length) with
      | none => rw [hSk] at hIsSome; cases hIsSome
      | some rem =>
        have hLt : pat.length < (c :: rest).length :=
          natListStartsWith_len_lt (c :: rest) pat t hM (List.mem_of_getLast? hLast) hNotIn
        have hDrop : (c :: (rest ++ b)).drop pat.length = (c :: rest).drop pat.length ++ b := by
          simpa [List.cons_append] using List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := b) (by omega)
        have hDropLast : ((c :: rest).drop pat.length).getLast? = some t := by
          have hSplit := List.take_append_drop pat.length (c :: rest)
          have hNeNil : (c :: rest).drop pat.length ≠ [] := by
            intro hE; have := List.drop_eq_nil_iff.mp hE; omega
          have hG := getLast?_append_ne_nil ((c :: rest).take pat.length) ((c :: rest).drop pat.length) hNeNil
          rw [hSplit] at hG
          rw [← hG]; exact hLast
        have hRemLast : rem.getLast? = some t :=
          skipBalancedBracketsNat_getLast 1 _ rem t hDropLast hNe93 hSk
        rw [hDrop, skipBalancedBracketsNat_append 1 _ b rem hSk]
        dsimp only
        rw [startsAssignOpNat_append_of_last rem b t hT hRemLast]
        cases pw <;> simp [Bool.or_assoc]

/-- Composes ANY two `MainChunkOk` chunks `a ++ b` when `a` has closed `ro_slab[`/`ping_in_slab[` brackets,
    no `prog_n`, and balanced `var<...>` angles! -/
theorem mainChunkOk_append {a b : List Nat} {ta tb : Nat}
    {s1 r1 rw1 tx1 br1 wl1 c1 v1 f1 m1 g01 g11 s2 r2 rw2 tx2 br2 wl2 c2 v2 f2 m2 g02 g12 : Nat}
    (ha : MainChunkOk a ta s1 r1 rw1 tx1 br1 wl1 c1 v1 f1 m1 g01 g11)
    (hb : MainChunkOk b tb s2 r2 rw2 tx2 br2 wl2 c2 v2 f2 m2 g02 g12)
    (hRoClA : allIndexedBracketsClosed (strToNats "ro_slab[") a = true)
    (hPiClA : allIndexedBracketsClosed (strToNats "ping_in_slab[") a = true)
    (hNoProgNA : natListContainsSub a (strToNats "prog_n") = false)
    (hVarBalA : allVarAnglesBalanced a = true) :
    MainChunkOk (a ++ b) tb
      (s1 + s2) (r1 + r2) (rw1 + rw2) (tx1 + tx2) (br1 + br2) (wl1 + wl2)
      (c1 + c2) (v1 + v2) (f1 + f2) (m1 + m2) (g01 + g02) (g11 + g12) := by
  have hNonW : isWgslWordNat ta = false := by rcases ha.termOk with rfl | rfl <;> rfl
  have hLastB := hb.lastTerm
  have hBne : b ≠ [] := fun h => by subst h; simp at hLastB
  have hNot : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → ta ∉ strToNats s :=
    fun s hs => by rcases ha.termOk with rfl | rfl; exact hs.1; exact hs.2
  have hCont : ∀ (s : String), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      natListContainsSub a (strToNats s) = false → natListContainsSub b (strToNats s) = false →
      natListContainsSub (a ++ b) (strToNats s) = false := fun s h59 h125 hne h1 h2 => by
    rw [natListContainsSub_append_term a b _ ta ha.lastTerm (hNot s ⟨h59, h125⟩) hne, h1, h2]; rfl
  have hWord : ∀ (s : String), 59 ∉ strToNats s → 125 ∉ strToNats s →
      hasWordPrefixNat (strToNats s) false a = false → hasWordPrefixNat (strToNats s) false b = false →
      hasWordPrefixNat (strToNats s) false (a ++ b) = false := fun s h59 h125 h1 h2 => by
    rw [hasWordPrefixNat_append_term _ a b ta ha.lastTerm hNonW (hNot s ⟨h59, h125⟩) false, h1, h2]; rfl
  have hCnt : ∀ (s : String) (k1 k2 : Nat), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 a = k1 → countSubNatAux (strToNats s) 0 b = k2 →
      countSubNatAux (strToNats s) 0 (a ++ b) = k1 + k2 := fun s k1 k2 h59 h125 hne h1 h2 => by
    rw [countSubNatAux_append_term _ a b ta ha.lastTerm (hNot s ⟨h59, h125⟩) hne, h1, h2]
  have hNoSh : checkUniformNoShadowSinglePass false 0 (a ++ b) = true := by
    rw [checkUniformNoShadow_append_term ta ha.termOk a b ha.lastTerm hNoProgNA hVarBalA ha.noShadow, hb.noShadow]
  exact {
    termOk   := hb.termOk
    lastTerm := by rw [getLast?_append_ne_nil a b hBne]; exact hb.lastTerm
    noShadow := hNoSh
    noWg     := hCont _ (by decide) (by decide) (by decide) ha.noWg hb.noWg
    noPriv   := hCont _ (by decide) (by decide) (by decide) ha.noPriv hb.noPriv
    noPtr    := hCont _ (by decide) (by decide) (by decide) ha.noPtr hb.noPtr
    noEnable := hWord _ (by decide) (by decide) ha.noEnable hb.noEnable
    noReq    := hWord _ (by decide) (by decide) ha.noReq hb.noReq
    noAlias  := hWord _ (by decide) (by decide) ha.noAlias hb.noAlias
    noStBar  := hCont _ (by decide) (by decide) (by decide) ha.noStBar hb.noStBar
    noTxBar  := hCont _ (by decide) (by decide) (by decide) ha.noTxBar hb.noTxBar
    noTxStor := hCont _ (by decide) (by decide) (by decide) ha.noTxStor hb.noTxStor
    noR32f   := hCont _ (by decide) (by decide) (by decide) ha.noR32f hb.noR32f
    cntSt    := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntSt hb.cntSt
    cntStR   := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntStR hb.cntStR
    cntStRW  := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntStRW hb.cntStRW
    cntTex   := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntTex hb.cntTex
    cntBar   := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntBar hb.cntBar
    cntWgL   := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntWgL hb.cntWgL
    cntComp  := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntComp hb.cntComp
    cntVert  := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntVert hb.cntVert
    cntFrag  := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntFrag hb.cntFrag
    cntMain  := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntMain hb.cntMain
    cntG0    := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntG0 hb.cntG0
    cntG1    := hCnt _ _ _ (by decide) (by decide) (by decide) ha.cntG1 hb.cntG1
    noRoAsg  := by
      rw [hasIndexedAssignNat_append_term _ a b ta ha.termOk ha.lastTerm (hNot _ ⟨by decide, by decide⟩) hRoClA false,
          ha.noRoAsg, hb.noRoAsg]; rfl
    noPiAsg  := by
      rw [hasIndexedAssignNat_append_term _ a b ta ha.termOk ha.lastTerm (hNot _ ⟨by decide, by decide⟩) hPiClA false,
          ha.noPiAsg, hb.noPiAsg]; rfl
  }

def stepBindingsPass (maxGroups seenMask : Nat) : Nat → List Nat → Option (Nat × Nat)
  | skip, [] => some (seenMask, skip)
  | skip + 1, _ :: rest => stepBindingsPass maxGroups seenMask skip rest
  | 0, c :: rest =>
    if Nat.beq c 64 then
      if natListStartsWith (c :: rest) (strToNats "@binding(") then none
      else if natListStartsWith (c :: rest) (strToNats "@group(") then
        match (c :: rest).drop 7 with
        | gC :: 41 :: 64 :: 98 :: 105 :: 110 :: 100 :: 105 :: 110 :: 103 :: 40 :: bC :: 41 :: _ =>
          if Nat.ble 48 gC && Nat.ble gC 57 && Nat.ble 48 bC && Nat.ble bC 53 then
            let g := gC - 48
            let b := bC - 48
            let bit := 1 <<< (g * 6 + b)
            if g < maxGroups && Nat.beq (seenMask &&& bit) 0 then
              stepBindingsPass maxGroups (seenMask ||| bit) 19 rest
            else none
          else none
        | _ => none
      else stepBindingsPass maxGroups seenMask 0 rest
    else stepBindingsPass maxGroups seenMask 0 rest

theorem checkBindingsSinglePass_append_step (maxGroups : Nat) (a b : List Nat) (t : Nat)
    (hT : t = 59 ∨ t = 125) (hLast : a.getLast? = some t)
    (seenMask sm' : Nat) (skip : Nat)
    (hStep : stepBindingsPass maxGroups seenMask skip a = some (sm', 0)) :
    checkBindingsSinglePass maxGroups seenMask skip (a ++ b) =
      checkBindingsSinglePass maxGroups sm' 0 b := by
  have hNotB : t ∉ strToNats "@binding(" := by rcases hT with rfl | rfl <;> decide
  have hNotG : t ∉ strToNats "@group(" := by rcases hT with rfl | rfl <;> decide
  induction a generalizing seenMask skip with
  | nil => simp at hLast
  | cons c rest ih =>
    simp only [List.cons_append]
    cases skip with
    | succ sk =>
      unfold stepBindingsPass at hStep
      conv => lhs; rw [checkBindingsSinglePass]
      cases rest with
      | nil =>
        unfold stepBindingsPass at hStep
        injection hStep with hP
        have hSk0 : sk = 0 := (Prod.mk.inj hP).2
        have hSm : seenMask = sm' := (Prod.mk.inj hP).1
        subst hSk0; subst hSm; rfl
      | cons c2 r2 =>
        exact ih (by simpa using hLast) seenMask sk hStep
    | zero =>
      unfold stepBindingsPass at hStep
      conv => lhs; rw [checkBindingsSinglePass]
      cases h64 : Nat.beq c 64 with
      | false =>
        simp only [h64, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
        cases rest with
        | nil =>
          unfold stepBindingsPass at hStep
          injection hStep with hP
          rw [(Prod.mk.inj hP).1]; rfl
        | cons c2 r2 =>
          exact ih (by simpa using hLast) seenMask 0 hStep
      | true =>
        simp only [h64, ↓reduceIte] at hStep ⊢
        have hSwB : natListStartsWith (c :: (rest ++ b)) (strToNats "@binding(") =
            natListStartsWith (c :: rest) (strToNats "@binding(") := by
          simpa [List.cons_append] using natListStartsWith_append_of_mem_not_mem (c :: rest) b
            (strToNats "@binding(") t (List.mem_of_getLast? hLast) hNotB
        have hSwG : natListStartsWith (c :: (rest ++ b)) (strToNats "@group(") =
            natListStartsWith (c :: rest) (strToNats "@group(") := by
          simpa [List.cons_append] using natListStartsWith_append_of_mem_not_mem (c :: rest) b
            (strToNats "@group(") t (List.mem_of_getLast? hLast) hNotG
        rw [hSwB]
        cases hB : natListStartsWith (c :: rest) (strToNats "@binding(") with
        | true => simp [hB] at hStep
        | false =>
          simp only [hB, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          rw [hSwG]
          cases hG : natListStartsWith (c :: rest) (strToNats "@group(") with
          | false =>
            simp only [hG, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
            cases rest with
            | nil =>
              unfold stepBindingsPass at hStep
              injection hStep with hP
              rw [(Prod.mk.inj hP).1]; rfl
            | cons c2 r2 =>
              exact ih (by simpa using hLast) seenMask 0 hStep
          | true =>
            simp only [hG, ↓reduceIte] at hStep ⊢
            have hGt7 : 7 < (c :: rest).length := by
              have h := natListStartsWith_len_lt (c :: rest) (strToNats "@group(") t hG
                (List.mem_of_getLast? hLast) hNotG
              have hL : (strToNats "@group(").length = 7 := by decide
              omega
            have hDrop : (c :: (rest ++ b)).drop 7 = (c :: rest).drop 7 ++ b := by
              simpa [List.cons_append] using List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := b) (i := 7) (by omega)
            rw [hDrop]
            split at hStep
            · rename_i gC bC tail hEq
              rw [hEq]
              simp only [List.cons_append]
              cases hDig : (Nat.ble 48 gC && Nat.ble gC 57 && Nat.ble 48 bC && Nat.ble bC 53) with
              | false => simp [hDig] at hStep
              | true =>
                simp only [hDig, ↓reduceIte] at hStep ⊢
                cases hBit : (decide (gC - 48 < maxGroups) && Nat.beq (seenMask &&& 1 <<< ((gC - 48) * 6 + (bC - 48))) 0) with
                | false => simp [hBit] at hStep
                | true =>
                  simp only [hBit, ↓reduceIte] at hStep ⊢
                  cases rest with
                  | nil => simp at hGt7
                  | cons c2 r2 => exact ih (by simpa using hLast) _ 19 hStep
            · cases hStep

/-- Helper to split `strip + norm` across 2 raw chunks `a ++ b` (where `a` has no comments and ends with `';\n'` or `'}\n'`). -/
theorem strip_norm_2 (a b : String) (t : Nat) (hT : t = 59 ∨ t = 125)
    (hAF : strToNats a = fastNats a) (hBF : strToNats b = fastNats b)
    (hLastA : (fastNats a).getLast? = some 10)
    (hStripA : stripWgslCommentsNat .normal [] (fastNats a) = some (fastNats a))
    (hStripB : stripWgslCommentsNat .normal [] (fastNats b) = some (fastNats b))
    (hSplitA : ∃ pre ws, fastNats a = pre ++ t :: ws ∧ ws.all isWgslWsNat = true) :
    stripWgslCommentsNat .normal [] (strToNats (a ++ b)) = some (strToNats a ++ strToNats b) ∧
    normalizeWgslWsNat false false [] (strToNats a ++ strToNats b) =
      normalizeWgslWsNat false false [] (fastNats a) ++ normalizeWgslWsNat false false [] (fastNats b) := by
  have hS : stripWgslCommentsNat .normal [] (strToNats (a ++ b)) = some (strToNats a ++ strToNats b) ∧
      normalizeWgslWsNat false false [] (strToNats a ++ strToNats b) =
        normalizeWgslWsNat false false [] (strToNats a) ++ normalizeWgslWsNat false false [] (strToNats b) := by
    rcases hT with rfl | rfl
    · exact strip_norm_append_semi_nl a b a (by rw [hAF]; exact hLastA) (by rw [hAF]; exact hStripA)
        (by rw [hAF]; exact hSplitA) (strToNats b) (by rw [hBF]; exact hStripB)
    · exact strip_norm_append_brace_nl a b a (by rw [hAF]; exact hLastA) (by rw [hAF]; exact hStripA)
        (by rw [hAF]; exact hSplitA) (strToNats b) (by rw [hBF]; exact hStripB)
  exact ⟨hS.1, by rw [hS.2, hAF, hBF]⟩

/-- Steps `checkUniformNoShadowSinglePass` (for ANY `p : Nat`) past a chunk `a` ending in `t ∈ {59, 125}`
    that contains ZERO declaration keywords (`let `, `var`, `fn `, `const `, `override `) and ZERO colons (`:`). -/
theorem checkUniformNoShadow_append_noDecl (t : Nat) (hT : t = 59 ∨ t = 125) (p : Nat)
    (a b : List Nat) (hLast : a.getLast? = some t)
    (hNoLet : natListContainsSub a (strToNats "let ") = false)
    (hNoVar : natListContainsSub a (strToNats "var") = false)
    (hNoFn : natListContainsSub a (strToNats "fn ") = false)
    (hNoConst : natListContainsSub a (strToNats "const ") = false)
    (hNoOvr : natListContainsSub a (strToNats "override ") = false)
    (hNoCol : a.all (fun x => !Nat.beq x 58) = true) :
    checkUniformNoShadowSinglePass false p (a ++ b) = checkUniformNoShadowSinglePass false p b := by
  have hTNotWord : isWgslWordNat t = false := by rcases hT with rfl | rfl <;> rfl
  have hTNotLet : t ∉ strToNats "let " := by rcases hT with rfl | rfl <;> decide
  have hTNotVar : t ∉ strToNats "var" := by rcases hT with rfl | rfl <;> decide
  have hTNotFn : t ∉ strToNats "fn " := by rcases hT with rfl | rfl <;> decide
  have hTNotConst : t ∉ strToNats "const " := by rcases hT with rfl | rfl <;> decide
  have hTNotOvr : t ∉ strToNats "override " := by rcases hT with rfl | rfl <;> decide
  have hProtNo58 : ∀ (xs : List Nat), xs.getLast? = some t → xs.all (fun x => !Nat.beq x 58) = true →
      ∀ k tail, matchProtectedNameNat (xs ++ b) = some (k, 58 :: tail) → False := by
    intro xs hL hNC k tail hM
    have hCheckOne : ∀ (kw : String) (kd : Nat),
        (if natListStartsWith (xs ++ b) (strToNats kw) then
          match (xs ++ b).drop (strToNats kw).length with
          | next :: _ => if isWgslWordNat next then none else some (kd, (xs ++ b).drop (strToNats kw).length)
          | [] => some (kd, [])
         else none) = some (k, 58 :: tail) → t ∉ strToNats kw → False := by
      intro kw kd hEq hNotKw
      cases hSw : natListStartsWith (xs ++ b) (strToNats kw) with
      | false => simp [hSw] at hEq
      | true =>
        rw [natListStartsWith_append_of_mem_not_mem xs b _ t (List.mem_of_getLast? hL) hNotKw] at hSw
        have hLt : (strToNats kw).length < xs.length :=
          natListStartsWith_len_lt xs _ t hSw (List.mem_of_getLast? hL) hNotKw
        have hDrop : (xs ++ b).drop (strToNats kw).length = xs.drop (strToNats kw).length ++ b :=
          List.drop_append_of_le_length (by omega)
        cases hD : xs.drop (strToNats kw).length with
        | nil => have := List.drop_eq_nil_iff.mp hD; omega
        | cons nx nxs =>
          have hNxIn : nx ∈ xs := by
            have hSp := List.take_append_drop (strToNats kw).length xs
            rw [← hSp, hD]; exact List.mem_append_right _ List.mem_cons_self
          have hNxNe58 : nx ≠ 58 := by
            have hA := List.all_eq_true.mp hNC nx hNxIn
            intro hE; subst hE; simp at hA
          simp only [natListStartsWith_append_of_mem_not_mem xs b _ t (List.mem_of_getLast? hL) hNotKw,
            hSw, ↓reduceIte, hDrop, hD, List.cons_append] at hEq
          cases hw : isWgslWordNat nx with
          | true => simp [hw] at hEq
          | false =>
            simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEq
            have := List.cons.inj hEq.2
            exact hNxNe58 this.1
    unfold matchProtectedNameNat at hM
    simp only [Option.orElse_eq_orElse, Option.orElse] at hM
    have hTNot : ∀ s ∈ ["dispatch_ubo", "frame_uni", "present_uni", "prog_n", "min", "max", "abs", "u32", "i32", "f32"],
        t ∉ strToNats s := by
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases hT with rfl | rfl <;> decide)
    split at hM
    · exact hCheckOne "dispatch_ubo" 0 (by rw [← hM]; assumption) (hTNot _ (by decide))
    · split at hM
      · exact hCheckOne "frame_uni" 0 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
      · split at hM
        · exact hCheckOne "present_uni" 0 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
        · split at hM
          · exact hCheckOne "prog_n" 1 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
          · split at hM
            · exact hCheckOne "min" 2 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
            · split at hM
              · exact hCheckOne "max" 2 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
              · split at hM
                · exact hCheckOne "abs" 2 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
                · split at hM
                  · exact hCheckOne "u32" 2 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
                  · split at hM
                    · exact hCheckOne "i32" 2 (by dsimp only at hM; rw [← hM]; assumption) (hTNot _ (by decide))
                    · exact hCheckOne "f32" 2 (by dsimp only at hM; exact hM) (hTNot _ (by decide))
  have hAux : ∀ (l : List Nat), l.getLast? = some t →
      natListContainsSub l (strToNats "let ") = false →
      natListContainsSub l (strToNats "var") = false →
      natListContainsSub l (strToNats "fn ") = false →
      natListContainsSub l (strToNats "const ") = false →
      natListContainsSub l (strToNats "override ") = false →
      l.all (fun x => !Nat.beq x 58) = true →
      ∀ prevWord, checkUniformNoShadowSinglePass prevWord p (l ++ b) =
        checkUniformNoShadowSinglePass false p b := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons c rest ih =>
      intro hL hL1 hL2 hL3 hL4 hL5 hNC prevWord
      simp only [List.cons_append]
      conv => lhs; rw [checkUniformNoShadowSinglePass]
      have hTIn : t ∈ c :: rest := List.mem_of_getLast? hL
      have hSwL : natListStartsWith (c :: (rest ++ b)) (strToNats "let ") = false := by
        simpa [List.cons_append, natListStartsWith_false_of_contains_false hL1] using
          natListStartsWith_append_of_mem_not_mem (c :: rest) b _ t hTIn hTNotLet
      have hSwV : natListStartsWith (c :: (rest ++ b)) (strToNats "var") = false := by
        simpa [List.cons_append, natListStartsWith_false_of_contains_false hL2] using
          natListStartsWith_append_of_mem_not_mem (c :: rest) b _ t hTIn hTNotVar
      have hSwF : natListStartsWith (c :: (rest ++ b)) (strToNats "fn ") = false := by
        simpa [List.cons_append, natListStartsWith_false_of_contains_false hL3] using
          natListStartsWith_append_of_mem_not_mem (c :: rest) b _ t hTIn hTNotFn
      have hSwC : natListStartsWith (c :: (rest ++ b)) (strToNats "const ") = false := by
        simpa [List.cons_append, natListStartsWith_false_of_contains_false hL4] using
          natListStartsWith_append_of_mem_not_mem (c :: rest) b _ t hTIn hTNotConst
      have hSwO : natListStartsWith (c :: (rest ++ b)) (strToNats "override ") = false := by
        simpa [List.cons_append, natListStartsWith_false_of_contains_false hL5] using
          natListStartsWith_append_of_mem_not_mem (c :: rest) b _ t hTIn hTNotOvr
      simp only [hSwL, hSwV, hSwF, hSwC, hSwO, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hNC2 : rest.all (fun x => !Nat.beq x 58) = true := (Bool.and_eq_true _ _ |>.mp hNC).2
      cases rest with
      | nil =>
        have hc : c = t := by simpa using hL
        subst hc
        rcases hT with rfl | rfl <;>
          simp [hTNotWord, show Nat.beq 59 40 = false by rfl, show Nat.beq 59 44 = false by rfl,
            show Nat.beq 59 41 = false by rfl, show Nat.beq 59 32 = false by rfl,
            show Nat.beq 125 40 = false by rfl, show Nat.beq 125 44 = false by rfl,
            show Nat.beq 125 41 = false by rfl, show Nat.beq 125 32 = false by rfl]
      | cons c2 r2 =>
        have hLast2 : (c2 :: r2).getLast? = some t := by simpa using hL
        have hStep := ih hLast2 (natListContainsSub_tail_of_false hL1) (natListContainsSub_tail_of_false hL2)
          (natListContainsSub_tail_of_false hL3) (natListContainsSub_tail_of_false hL4)
          (natListContainsSub_tail_of_false hL5) hNC2 (isWgslWordNat c)
        cases hBnd : (Nat.beq c 40 || Nat.beq c 44 || Nat.beq c 41 || Nat.beq c 32) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hStep
        | true =>
          simp only [↓reduceIte]
          cases hM : matchProtectedNameNat (c2 :: r2 ++ b) with
          | none => exact hStep
          | some pr =>
            rcases pr with ⟨kd, tl⟩
            cases tl with
            | nil => exact hStep
            | cons n ns =>
              by_cases h58 : n = 58
              · subst h58
                exfalso
                exact hProtNo58 (c2 :: r2) hLast2 hNC2 kd ns hM
              · have hNeB : Nat.beq n 58 = false := beq_false_of_ne h58
                simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
                exact hStep
  exact hAux a hLast hNoLet hNoVar hNoFn hNoConst hNoOvr hNoCol false

/-- Steps `checkUniformNoShadowSinglePass` past the concrete 46-byte `let prog_n=workgroupUniformLoad(&sh_prog_len);`,
    incrementing `progNCount` from `0` to `1`. -/
theorem checkUniformNoShadow_prepend_progN (rest : List Nat) :
    checkUniformNoShadowSinglePass false 0 (fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest) =
      checkUniformNoShadowSinglePass false 1 rest := by
  have h1 : fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);" =
      108 :: fastNats "et prog_n=workgroupUniformLoad(&sh_prog_len);" := by decide
  rw [h1, List.cons_append]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  have hSwLet : natListStartsWith (108 :: (fastNats "et prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest)) (strToNats "let ") = true := by
    have := natListStartsWith_append_true (fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);") rest (strToNats "let ") (by decide)
    simpa [h1, List.cons_append] using this
  have hDrop4 : (108 :: (fastNats "et prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest)).drop 4 =
      fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest := by
    have hD := List.drop_append_of_le_length (l₁ := fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);") (l₂ := rest) (i := 4) (by decide)
    have hLit : (fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);").drop 4 =
        fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" := by decide
    rw [hLit] at hD
    simpa [h1, List.cons_append] using hD
  have hProt : matchProtectedNameNat (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest) =
      some (1, fastNats "=workgroupUniformLoad(&sh_prog_len);" ++ rest) := by
    unfold matchProtectedNameNat
    have hL : (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);").length ≥ 12 := by decide
    have hSw : ∀ p : String, (strToNats p).length ≤ 12 →
        natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest) (strToNats p) =
        natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") (strToNats p) :=
      fun p hp => natListStartsWith_append_of_len_le _ _ _ (by omega)
    simp only [hSw "dispatch_ubo" (by decide), hSw "frame_uni" (by decide), hSw "present_uni" (by decide),
      hSw "prog_n" (by decide)]
    have hF1 : natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") (strToNats "dispatch_ubo") = false := by decide
    have hF2 : natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") (strToNats "frame_uni") = false := by decide
    have hF3 : natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") (strToNats "present_uni") = false := by decide
    have hT4 : natListStartsWith (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") (strToNats "prog_n") = true := by decide
    simp only [hF1, hF2, hF3, hT4, Bool.false_eq_true, ↓reduceIte]
    have hD6 : (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" ++ rest).drop (strToNats "prog_n").length =
        fastNats "=workgroupUniformLoad(&sh_prog_len);" ++ rest := by
      rw [List.drop_append_of_le_length (by decide)]
      have hLit : (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);").drop (strToNats "prog_n").length =
          fastNats "=workgroupUniformLoad(&sh_prog_len);" := by decide
      rw [hLit]
    rw [hD6]
    have hEqHead : fastNats "=workgroupUniformLoad(&sh_prog_len);" = 61 :: (fastNats "workgroupUniformLoad(&sh_prog_len);") := by decide
    rw [hEqHead]; rfl
  have hExact : isExactWgUniformLoadRhs (fastNats "=workgroupUniformLoad(&sh_prog_len);" ++ rest) = true := by
    unfold isExactWgUniformLoadRhs
    have hSw := natListStartsWith_append_true (fastNats "=workgroupUniformLoad(&sh_prog_len);") rest
      (strToNats "=workgroupUniformLoad(&") (by decide)
    simp only [hSw, ↓reduceIte]
    rw [List.drop_append_of_le_length (by decide)]
    have hD : (fastNats "=workgroupUniformLoad(&sh_prog_len);").drop (strToNats "=workgroupUniformLoad(&").length =
        fastNats "sh_prog_len);" := by decide
    rw [hD]
    have hLits : fastNats "sh_prog_len);" = [115, 104, 95, 112, 114, 111, 103, 95, 108, 101, 110, 41, 59] := by decide
    rw [hLits]; simp only [List.cons_append, List.nil_append]; rfl
  simp only [show Nat.beq 108 108 = true by rfl, Bool.not_false, Bool.true_and, hSwLet, ↓reduceIte,
    hDrop4, hProt, hExact]
  have hSplit : fastNats "et prog_n=workgroupUniformLoad(&sh_prog_len);" =
      101 :: 116 :: 32 :: fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);" := by decide
  rw [hSplit, List.cons_append, List.cons_append, List.cons_append]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 101 108 = false by rfl, show Nat.beq 101 118 = false by rfl,
    show Nat.beq 101 102 = false by rfl, show Nat.beq 101 99 = false by rfl,
    show Nat.beq 101 111 = false by rfl, show Nat.beq 101 40 = false by rfl,
    show Nat.beq 101 44 = false by rfl, show Nat.beq 101 41 = false by rfl,
    show Nat.beq 101 32 = false by rfl,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 116 108 = false by rfl, show Nat.beq 116 118 = false by rfl,
    show Nat.beq 116 102 = false by rfl, show Nat.beq 116 99 = false by rfl,
    show Nat.beq 116 111 = false by rfl, show Nat.beq 116 40 = false by rfl,
    show Nat.beq 116 44 = false by rfl, show Nat.beq 116 41 = false by rfl,
    show Nat.beq 116 32 = false by rfl,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 32 108 = false by rfl, show Nat.beq 32 118 = false by rfl,
    show Nat.beq 32 102 = false by rfl, show Nat.beq 32 99 = false by rfl,
    show Nat.beq 32 111 = false by rfl, show Nat.beq 32 40 = false by rfl,
    show Nat.beq 32 44 = false by rfl, show Nat.beq 32 41 = false by rfl,
    show Nat.beq 32 32 = true by rfl, show isWgslWordNat 32 = false by rfl,
    Bool.and_false, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  rw [hProt]
  have hEqHead2 : fastNats "=workgroupUniformLoad(&sh_prog_len);" = 61 :: (fastNats "workgroupUniformLoad(&sh_prog_len);") := by decide
  simp only [hEqHead2, List.cons_append, show Nat.beq 61 58 = false by rfl, Bool.false_eq_true, ↓reduceIte]
  exact checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 1
    (fastNats "prog_n=workgroupUniformLoad(&sh_prog_len);") rest
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Steps `checkUniformNoShadowSinglePass` past `"let _u="` (7 bytes), keeping `p` unchanged. -/
theorem checkUniformNoShadow_prepend_let_u (p : Nat) (rest : List Nat) :
    checkUniformNoShadowSinglePass false p (fastNats "let _u=" ++ rest) =
      checkUniformNoShadowSinglePass false p rest := by
  have h1 : fastNats "let _u=" = [108, 101, 116, 32, 95, 117, 61] := by decide
  rw [h1]
  simp only [List.cons_append, List.nil_append]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  have hProtNone : matchProtectedNameNat (95 :: 117 :: 61 :: rest) = none := by
    unfold matchProtectedNameNat; rfl
  simp only [show Nat.beq 108 108 = true by rfl, Bool.not_false, Bool.true_and,
    show natListStartsWith (108 :: 101 :: 116 :: 32 :: 95 :: 117 :: 61 :: rest) (strToNats "let ") = true by rfl,
    ↓reduceIte, List.drop_succ_cons, List.drop_zero, hProtNone]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 101 108 = false by rfl, show Nat.beq 101 118 = false by rfl,
    show Nat.beq 101 102 = false by rfl, show Nat.beq 101 99 = false by rfl,
    show Nat.beq 101 111 = false by rfl, show Nat.beq 101 40 = false by rfl,
    show Nat.beq 101 44 = false by rfl, show Nat.beq 101 41 = false by rfl,
    show Nat.beq 101 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 116 108 = false by rfl, show Nat.beq 116 118 = false by rfl,
    show Nat.beq 116 102 = false by rfl, show Nat.beq 116 99 = false by rfl,
    show Nat.beq 116 111 = false by rfl, show Nat.beq 116 40 = false by rfl,
    show Nat.beq 116 44 = false by rfl, show Nat.beq 116 41 = false by rfl,
    show Nat.beq 116 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 32 108 = false by rfl, show Nat.beq 32 118 = false by rfl,
    show Nat.beq 32 102 = false by rfl, show Nat.beq 32 99 = false by rfl,
    show Nat.beq 32 111 = false by rfl, show Nat.beq 32 40 = false by rfl,
    show Nat.beq 32 44 = false by rfl, show Nat.beq 32 41 = false by rfl,
    show Nat.beq 32 32 = true by rfl, Bool.and_false, Bool.false_and, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte, hProtNone]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 95 108 = false by rfl, show Nat.beq 95 118 = false by rfl,
    show Nat.beq 95 102 = false by rfl, show Nat.beq 95 99 = false by rfl,
    show Nat.beq 95 111 = false by rfl, show Nat.beq 95 40 = false by rfl,
    show Nat.beq 95 44 = false by rfl, show Nat.beq 95 41 = false by rfl,
    show Nat.beq 95 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 117 108 = false by rfl, show Nat.beq 117 118 = false by rfl,
    show Nat.beq 117 102 = false by rfl, show Nat.beq 117 99 = false by rfl,
    show Nat.beq 117 111 = false by rfl, show Nat.beq 117 40 = false by rfl,
    show Nat.beq 117 44 = false by rfl, show Nat.beq 117 41 = false by rfl,
    show Nat.beq 117 32 = false by rfl, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  conv => lhs; rw [checkUniformNoShadowSinglePass]
  simp only [show Nat.beq 61 108 = false by rfl, show Nat.beq 61 118 = false by rfl,
    show Nat.beq 61 102 = false by rfl, show Nat.beq 61 99 = false by rfl,
    show Nat.beq 61 111 = false by rfl, show Nat.beq 61 40 = false by rfl,
    show Nat.beq 61 44 = false by rfl, show Nat.beq 61 41 = false by rfl,
    show Nat.beq 61 32 = false by rfl, show isWgslWordNat 61 = false by rfl,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- Reusable chunked proof for `deckTile` / `deckWide` main body (`c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))`),
    keeping EVERY `decide` call strictly `<= 300` bytes! -/
theorem tile_or_wide_main_ok
    (c1a c1b c2a c2b c2c1 c2c2 : List Nat) (sramBytes : Nat)
    (h1a : MainChunkOk c1a 125 0 0 0 0 0 0 1 0 0 1 0 0)
    (h1b : MainChunkOk c1b 59 0 0 0 0 0 0 0 0 0 0 0 0)
    (h2a : MainChunkOk c2a 59 0 0 0 0 0 0 0 0 0 0 0 0)
    (h2b : MainChunkOk c2b 125 0 0 0 0 2 1 0 0 0 0 0 0)
    (h2c1 : MainChunkOk c2c1 59 0 0 0 0 0 0 0 0 0 0 0 0)
    (h2c2 : MainChunkOk c2c2 125 0 0 0 0 0 0 0 0 0 0 0 0)
    (hRoCl : allIndexedBracketsClosed (strToNats "ro_slab[") c1a = true ∧
             allIndexedBracketsClosed (strToNats "ro_slab[") c1b = true ∧
             allIndexedBracketsClosed (strToNats "ro_slab[") c2a = true ∧
             allIndexedBracketsClosed (strToNats "ro_slab[") c2b = true ∧
             allIndexedBracketsClosed (strToNats "ro_slab[") c2c1 = true)
    (hPiCl : allIndexedBracketsClosed (strToNats "ping_in_slab[") c1a = true ∧
             allIndexedBracketsClosed (strToNats "ping_in_slab[") c1b = true ∧
             allIndexedBracketsClosed (strToNats "ping_in_slab[") c2a = true ∧
             allIndexedBracketsClosed (strToNats "ping_in_slab[") c2b = true ∧
             allIndexedBracketsClosed (strToNats "ping_in_slab[") c2c1 = true)
    (hNoPN : natListContainsSub c1a (strToNats "prog_n") = false ∧
             natListContainsSub c1b (strToNats "prog_n") = false ∧
             natListContainsSub c2a (strToNats "prog_n") = false ∧
             natListContainsSub c2c1 (strToNats "prog_n") = false)
    (hVBal : allVarAnglesBalanced c1a = true ∧ allVarAnglesBalanced c1b = true ∧
             allVarAnglesBalanced c2a = true ∧ allVarAnglesBalanced c2c1 = true)
    (hNoSh2b : checkUniformNoShadowSinglePass false 0 (c2b ++ (c2c1 ++ c2c2)) = true)
    (hNoG : natListContainsSub c1a (strToNats "@group(") = false ∧
            natListContainsSub c1b (strToNats "@group(") = false ∧
            natListContainsSub c2a (strToNats "@group(") = false ∧
            natListContainsSub c2b (strToNats "@group(") = false ∧
            natListContainsSub c2c1 (strToNats "@group(") = false ∧
            natListContainsSub c2c2 (strToNats "@group(") = false)
    (hNoB : natListContainsSub c1a (strToNats "@binding(") = false ∧
            natListContainsSub c1b (strToNats "@binding(") = false ∧
            natListContainsSub c2a (strToNats "@binding(") = false ∧
            natListContainsSub c2b (strToNats "@binding(") = false ∧
            natListContainsSub c2c1 (strToNats "@binding(") = false ∧
            natListContainsSub c2c2 (strToNats "@binding(") = false)
    (hNoFn : ∀ s ∈ ["fn flux_safe_f32(", "fn flux_wrap_pi(", "fn flux_step_alu(", "fn flux_exec_prog("],
      countSubNatAux (strToNats s) 0 c1a = 0 ∧ countSubNatAux (strToNats s) 0 c1b = 0 ∧
      countSubNatAux (strToNats s) 0 c2a = 0 ∧ countSubNatAux (strToNats s) 0 c2b = 0 ∧
      countSubNatAux (strToNats s) 0 c2c1 = 0 ∧ countSubNatAux (strToNats s) 0 c2c2 = 0)
    (hWgLoadHas : natListContainsSub c2b (strToNats "workgroupUniformLoad(&sh_prog_len)") = true) :
    let m := c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))
    sumWorkgroupSramBytesNat sramBytes m = some sramBytes ∧
    checkUniformNoShadowSinglePass false 0 m = true ∧
    natListContainsSub m (strToNats "@group(") = false ∧
    natListContainsSub m (strToNats "@binding(") = false ∧
    natListContainsSub m (strToNats "var<private") = false ∧
    natListContainsSub m (strToNats "ptr<") = false ∧
    hasWordPrefixNat (strToNats "enable ") false m = false ∧
    hasWordPrefixNat (strToNats "requires ") false m = false ∧
    hasWordPrefixNat (strToNats "alias ") false m = false ∧
    natListContainsSub m (strToNats "storageBarrier") = false ∧
    natListContainsSub m (strToNats "textureBarrier") = false ∧
    natListContainsSub m (strToNats "texture_storage_") = false ∧
    natListContainsSub m (strToNats "r32float") = false ∧
    countSubNatAux (strToNats "var<storage") 0 m = 0 ∧
    countSubNatAux (strToNats "var<storage,read>") 0 m = 0 ∧
    countSubNatAux (strToNats "var<storage,read_write>") 0 m = 0 ∧
    countSubNatAux (strToNats "texture_") 0 m = 0 ∧
    countSubNatAux (strToNats "workgroupBarrier()") 0 m = 2 ∧
    countSubNatAux (strToNats "workgroupUniformLoad(") 0 m = 1 ∧
    countSubNatAux (strToNats "@compute") 0 m = 1 ∧
    countSubNatAux (strToNats "@vertex") 0 m = 0 ∧
    countSubNatAux (strToNats "@fragment") 0 m = 0 ∧
    countSubNatAux (strToNats "fn main(") 0 m = 1 ∧
    countSubNatAux (strToNats "@group(0)@binding(0)") 0 m = 0 ∧
    countSubNatAux (strToNats "@group(1)@binding(0)") 0 m = 0 ∧
    countSubNatAux (strToNats "fn flux_safe_f32(") 0 m = 0 ∧
    countSubNatAux (strToNats "fn flux_wrap_pi(") 0 m = 0 ∧
    countSubNatAux (strToNats "fn flux_step_alu(") 0 m = 0 ∧
    countSubNatAux (strToNats "fn flux_exec_prog(") 0 m = 0 ∧
    natListContainsSub m (strToNats "workgroupUniformLoad(&sh_prog_len)") = true ∧
    hasIndexedAssignNat (strToNats "ro_slab[") false m = false ∧
    hasIndexedAssignNat (strToNats "ping_in_slab[") false m = false := by
  dsimp only
  have h2c := mainChunkOk_append h2c1 h2c2 hRoCl.2.2.2.2 hPiCl.2.2.2.2 hNoPN.2.2.2 hVBal.2.2.2
  have h2bc : MainChunkOk (c2b ++ (c2c1 ++ c2c2)) 125 0 0 0 0 2 1 0 0 0 0 0 0 := by
    have hLastC := h2c.lastTerm
    have hCne : c2c1 ++ c2c2 ≠ [] := fun h => by rw [h] at hLastC; simp at hLastC
    have hCont : ∀ s : String, 125 ∉ strToNats s → strToNats s ≠ [] →
        natListContainsSub c2b (strToNats s) = false → natListContainsSub (c2c1 ++ c2c2) (strToNats s) = false →
        natListContainsSub (c2b ++ (c2c1 ++ c2c2)) (strToNats s) = false := fun s h125 hne h1 h2 => by
      rw [natListContainsSub_append_term c2b _ _ 125 h2b.lastTerm h125 hne, h1, h2]; rfl
    have hWord : ∀ s : String, 125 ∉ strToNats s →
        hasWordPrefixNat (strToNats s) false c2b = false → hasWordPrefixNat (strToNats s) false (c2c1 ++ c2c2) = false →
        hasWordPrefixNat (strToNats s) false (c2b ++ (c2c1 ++ c2c2)) = false := fun s h125 h1 h2 => by
      rw [hasWordPrefixNat_append_term _ c2b _ 125 h2b.lastTerm rfl h125 false, h1, h2]; rfl
    have hCnt : ∀ (s : String) (k1 k2 : Nat), 125 ∉ strToNats s → strToNats s ≠ [] →
        countSubNatAux (strToNats s) 0 c2b = k1 → countSubNatAux (strToNats s) 0 (c2c1 ++ c2c2) = k2 →
        countSubNatAux (strToNats s) 0 (c2b ++ (c2c1 ++ c2c2)) = k1 + k2 := fun s k1 k2 h125 hne h1 h2 => by
      rw [countSubNatAux_append_term _ c2b _ 125 h2b.lastTerm h125 hne, h1, h2]
    exact {
      termOk   := h2c.termOk
      lastTerm := by rw [getLast?_append_ne_nil c2b _ hCne]; exact h2c.lastTerm
      noShadow := hNoSh2b
      noWg     := hCont _ (by decide) (by decide) h2b.noWg h2c.noWg
      noPriv   := hCont _ (by decide) (by decide) h2b.noPriv h2c.noPriv
      noPtr    := hCont _ (by decide) (by decide) h2b.noPtr h2c.noPtr
      noEnable := hWord _ (by decide) h2b.noEnable h2c.noEnable
      noReq    := hWord _ (by decide) h2b.noReq h2c.noReq
      noAlias  := hWord _ (by decide) h2b.noAlias h2c.noAlias
      noStBar  := hCont _ (by decide) (by decide) h2b.noStBar h2c.noStBar
      noTxBar  := hCont _ (by decide) (by decide) h2b.noTxBar h2c.noTxBar
      noTxStor := hCont _ (by decide) (by decide) h2b.noTxStor h2c.noTxStor
      noR32f   := hCont _ (by decide) (by decide) h2b.noR32f h2c.noR32f
      cntSt    := hCnt _ _ _ (by decide) (by decide) h2b.cntSt h2c.cntSt
      cntStR   := hCnt _ _ _ (by decide) (by decide) h2b.cntStR h2c.cntStR
      cntStRW  := hCnt _ _ _ (by decide) (by decide) h2b.cntStRW h2c.cntStRW
      cntTex   := hCnt _ _ _ (by decide) (by decide) h2b.cntTex h2c.cntTex
      cntBar   := hCnt _ _ _ (by decide) (by decide) h2b.cntBar h2c.cntBar
      cntWgL   := hCnt _ _ _ (by decide) (by decide) h2b.cntWgL h2c.cntWgL
      cntComp  := hCnt _ _ _ (by decide) (by decide) h2b.cntComp h2c.cntComp
      cntVert  := hCnt _ _ _ (by decide) (by decide) h2b.cntVert h2c.cntVert
      cntFrag  := hCnt _ _ _ (by decide) (by decide) h2b.cntFrag h2c.cntFrag
      cntMain  := hCnt _ _ _ (by decide) (by decide) h2b.cntMain h2c.cntMain
      cntG0    := hCnt _ _ _ (by decide) (by decide) h2b.cntG0 h2c.cntG0
      cntG1    := hCnt _ _ _ (by decide) (by decide) h2b.cntG1 h2c.cntG1
      noRoAsg  := by
        rw [hasIndexedAssignNat_append_term _ c2b _ 125 (Or.inr rfl) h2b.lastTerm (by decide) hRoCl.2.2.2.1 false,
            h2b.noRoAsg, h2c.noRoAsg]; rfl
      noPiAsg  := by
        rw [hasIndexedAssignNat_append_term _ c2b _ 125 (Or.inr rfl) h2b.lastTerm (by decide) hPiCl.2.2.2.1 false,
            h2b.noPiAsg, h2c.noPiAsg]; rfl
    }
  have h2abc := mainChunkOk_append h2a h2bc hRoCl.2.2.1 hPiCl.2.2.1 hNoPN.2.2.1 hVBal.2.2.1
  have h1b2 := mainChunkOk_append h1b h2abc hRoCl.2.1 hPiCl.2.1 hNoPN.2.1 hVBal.2.1
  have hAll := mainChunkOk_append h1a h1b2 hRoCl.1 hPiCl.1 hNoPN.1 hVBal.1
  have hSram : sumWorkgroupSramBytesNat sramBytes (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) = some sramBytes := by
    rw [sumWorkgroupSramBytesNat_append_none c1a _ sramBytes 125 h1a.lastTerm (by decide) h1a.noWg,
        sumWorkgroupSramBytesNat_append_none c1b _ sramBytes 59 h1b.lastTerm (by decide) h1b.noWg,
        sumWorkgroupSramBytesNat_append_none c2a _ sramBytes 59 h2a.lastTerm (by decide) h2a.noWg,
        sumWorkgroupSramBytesNat_append_none c2b _ sramBytes 125 h2b.lastTerm (by decide) h2b.noWg,
        sumWorkgroupSramBytesNat_append_none c2c1 _ sramBytes 59 h2c1.lastTerm (by decide) h2c1.noWg]
    have hNil : sumWorkgroupSramBytesNat sramBytes (c2c2 ++ []) = sumWorkgroupSramBytesNat sramBytes [] :=
      sumWorkgroupSramBytesNat_append_none c2c2 [] sramBytes 125 h2c2.lastTerm (by decide) h2c2.noWg
    simpa only [List.append_nil, sumWorkgroupSramBytesNat] using hNil
  have hNoGAll : natListContainsSub (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) (strToNats "@group(") = false := by
    rw [natListContainsSub_append_term c1a _ _ 125 h1a.lastTerm (by decide) (by decide), hNoG.1,
        natListContainsSub_append_term c1b _ _ 59 h1b.lastTerm (by decide) (by decide), hNoG.2.1,
        natListContainsSub_append_term c2a _ _ 59 h2a.lastTerm (by decide) (by decide), hNoG.2.2.1,
        natListContainsSub_append_term c2b _ _ 125 h2b.lastTerm (by decide) (by decide), hNoG.2.2.2.1,
        natListContainsSub_append_term c2c1 _ _ 59 h2c1.lastTerm (by decide) (by decide), hNoG.2.2.2.2.1,
        hNoG.2.2.2.2.2]; rfl
  have hNoBAll : natListContainsSub (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) (strToNats "@binding(") = false := by
    rw [natListContainsSub_append_term c1a _ _ 125 h1a.lastTerm (by decide) (by decide), hNoB.1,
        natListContainsSub_append_term c1b _ _ 59 h1b.lastTerm (by decide) (by decide), hNoB.2.1,
        natListContainsSub_append_term c2a _ _ 59 h2a.lastTerm (by decide) (by decide), hNoB.2.2.1,
        natListContainsSub_append_term c2b _ _ 125 h2b.lastTerm (by decide) (by decide), hNoB.2.2.2.1,
        natListContainsSub_append_term c2c1 _ _ 59 h2c1.lastTerm (by decide) (by decide), hNoB.2.2.2.2.1,
        hNoB.2.2.2.2.2]; rfl
  have hFn0 : ∀ s : String, s ∈ ["fn flux_safe_f32(", "fn flux_wrap_pi(", "fn flux_step_alu(", "fn flux_exec_prog("] →
      59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) = 0 := by
    intro s hs h59 h125 hne
    rcases hNoFn s hs with ⟨k1, k2, k3, k4, k5, k6⟩
    rw [countSubNatAux_append_term _ c1a _ 125 h1a.lastTerm h125 hne, k1, Nat.zero_add,
        countSubNatAux_append_term _ c1b _ 59 h1b.lastTerm h59 hne, k2, Nat.zero_add,
        countSubNatAux_append_term _ c2a _ 59 h2a.lastTerm h59 hne, k3, Nat.zero_add,
        countSubNatAux_append_term _ c2b _ 125 h2b.lastTerm h125 hne, k4, Nat.zero_add,
        countSubNatAux_append_term _ c2c1 _ 59 h2c1.lastTerm h59 hne, k5, k6]
  have hHasWgl : natListContainsSub (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2)))))
      (strToNats "workgroupUniformLoad(&sh_prog_len)") = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_right _ _ _
      (natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ hWgLoadHas)))
  exact ⟨hSram, hAll.noShadow, hNoGAll, hNoBAll, hAll.noPriv, hAll.noPtr,
    hAll.noEnable, hAll.noReq, hAll.noAlias, hAll.noStBar, hAll.noTxBar, hAll.noTxStor, hAll.noR32f,
    hAll.cntSt, hAll.cntStR, hAll.cntStRW, hAll.cntTex, hAll.cntBar, hAll.cntWgL,
    hAll.cntComp, hAll.cntVert, hAll.cntFrag, hAll.cntMain, hAll.cntG0, hAll.cntG1,
    hFn0 "fn flux_safe_f32(" (by decide) (by decide) (by decide) (by decide),
    hFn0 "fn flux_wrap_pi(" (by decide) (by decide) (by decide) (by decide),
    hFn0 "fn flux_step_alu(" (by decide) (by decide) (by decide) (by decide),
    hFn0 "fn flux_exec_prog(" (by decide) (by decide) (by decide) (by decide),
    hHasWgl, hAll.noRoAsg, hAll.noPiAsg⟩

/-- Direct production-emitter module count binding (`Wrela.Impl.Wgsl.EmitWgsl.allDeckModuleSpecs`). -/
theorem allDeckModuleSpecs_length : Wrela.Impl.Wgsl.EmitWgsl.allDeckModuleSpecs.length = 8 := rfl

end Wrela.Proof.WgslSemanticsMain
