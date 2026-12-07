/-
Stage A Pure-Kernel Biconditional Soundness & Completeness Proofs (`Wrela.Proof.Grammar`).

Pure-Kernel Tier (0 `bv_decide`, 0 `sorry`, 0 custom axioms, 0 wildcards on closed enums).
Proves `VerifiedGrammar CoreParser.runtimeGrammarImpl` directly over the production certified
lexer and LL(3) recursive-descent parser in `Wrela.Impl.Frontend.CoreParser`:
- `lexCore_sound` & `lexCore_complete`: `lexCore src = .ok toks ↔ LexRel src.toList toks`
- `parseCoreToks_sound` & `parseCoreToks_complete`: `parseCoreToks toks = .ok ast ↔ ParseRel toks ast`
- `parseCoreSource_iff`: `parseCoreSource src = .ok ast ↔ ∃ toks, LexRel src.toList toks ∧ ParseRel toks ast`
-/

import Wrela.Spec.Grammar
import Wrela.Impl.Frontend.CoreParser

namespace Wrela.Proof.Grammar

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Impl.Frontend.CoreParser

-- ---- 1. Lexer Helper Lemmas (Soundness, Completeness, Length Monotonicity) ----

private theorem takeWhileChars_sound (p : Char → Bool) :
    ∀ (cs : List Char), TakeWhileRel p cs (takeWhileChars p cs).1 (takeWhileChars p cs).2
  | [] => TakeWhileRel.nil trivial
  | c :: cs => by
    unfold takeWhileChars
    cases hpc : p c with
    | true =>
      simp only [↓reduceIte]
      exact TakeWhileRel.cons hpc (takeWhileChars_sound p cs)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact TakeWhileRel.nil hpc

private theorem takeWhileChars_complete {p : Char → Bool} {cs tail rem : List Char}
    (h : TakeWhileRel p cs tail rem) : takeWhileChars p cs = (tail, rem) := by
  induction h with
  | @nil cs' hn =>
    cases cs' with
    | nil => rfl
    | cons c' rest' =>
      simp only [NextNot] at hn
      simp [takeWhileChars, hn]
  | cons hpc _ ih =>
    simp [takeWhileChars, hpc, ih]

private theorem takeWhileRel_len_le {p : Char → Bool} {cs tail rem : List Char}
    (h : TakeWhileRel p cs tail rem) : rem.length ≤ cs.length := by
  induction h with
  | nil _ => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.length_cons]; omega

private theorem skipLineComment_sound : ∀ (cs : List Char), LineCommentRest cs (skipLineComment cs)
  | [] => LineCommentRest.eof
  | c :: cs => by
    unfold skipLineComment
    by_cases hnl : c = '\n'
    · subst hnl; simp only [beq_self_eq_true, ↓reduceIte]; exact LineCommentRest.nl cs
    · simp only [beq_iff_eq, hnl, ↓reduceIte]; exact LineCommentRest.step hnl (skipLineComment_sound cs)

private theorem skipLineComment_complete {cs rem : List Char}
    (h : LineCommentRest cs rem) : skipLineComment cs = rem := by
  induction h with
  | eof => rfl
  | nl _ => rfl
  | step hne _ ih =>
    simp only [skipLineComment, beq_iff_eq, hne, ↓reduceIte, ih]

private theorem lineCommentRest_len_le {cs rem : List Char}
    (h : LineCommentRest cs rem) : rem.length ≤ cs.length := by
  induction h with
  | eof => exact Nat.le_refl _
  | nl _ => simp only [List.length_cons]; omega
  | step _ _ ih => simp only [List.length_cons]; omega

private theorem skipBlockComment_sound :
    ∀ (cs rem : List Char), skipBlockComment cs = .ok rem → BlockCommentRest cs rem
  | [], _, h => by cases h
  | c :: cs, rem, h => by
    unfold skipBlockComment at h
    by_cases hst : c = '*'
    · subst hst
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases cs with
      | nil => cases h
      | cons c2 r2 =>
        by_cases hsl : c2 = '/'
        · subst hsl
          simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact BlockCommentRest.close r2
        · simp only [beq_iff_eq, hsl, ↓reduceIte] at h
          exact BlockCommentRest.stepStar hsl (skipBlockComment_sound (c2 :: r2) rem h)
    · simp only [beq_iff_eq, hst, ↓reduceIte] at h
      exact BlockCommentRest.stepOther hst (skipBlockComment_sound cs rem h)
termination_by cs => cs.length

private theorem skipBlockComment_complete {cs rem : List Char}
    (h : BlockCommentRest cs rem) : skipBlockComment cs = .ok rem := by
  induction h with
  | close _ => rfl
  | stepStar hne _ ih =>
    unfold skipBlockComment
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne]
    exact ih
  | stepOther hne _ ih =>
    unfold skipBlockComment
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact ih

private theorem blockCommentRest_len_le {cs rem : List Char}
    (h : BlockCommentRest cs rem) : rem.length ≤ cs.length := by
  induction h with
  | close _ => simp only [List.length_cons]; omega
  | stepStar _ _ ih => simp only [List.length_cons] at ih ⊢; omega
  | stepOther _ _ ih => simp only [List.length_cons]; omega

-- ---- 2. Lexer Soundness & Completeness (`lexCore_sound` & `lexCore_complete`) ----

theorem lexCoreFuel_sound : ∀ (fuel : Nat) (cs : List Char) (toks : List CoreTok),
    lexCoreFuel fuel cs = .ok toks → LexRel cs toks
  | _, [], toks, h => by
    unfold lexCoreFuel at h; injection h with ht; subst ht; exact LexRel.nil
  | 0, _ :: _, _, h => by cases h
  | fuel + 1, c :: cs, toks, h => by
    unfold lexCoreFuel at h
    cases hws : isWsChar c with
    | true =>
      simp only [hws, ↓reduceIte] at h
      exact LexRel.ws hws (lexCoreFuel_sound fuel cs toks h)
    | false =>
      simp only [hws, Bool.false_eq_true, ↓reduceIte] at h
      cases halpha : isAlphaChar c with
      | true =>
        simp only [halpha, ↓reduceIte] at h
        cases hlex : lexCoreFuel fuel (takeWhileChars isIdentContChar cs).2 with
        | error e => simp [hlex] at h
        | ok ts =>
          simp only [hlex, Except.ok.injEq] at h
          subst h
          exact LexRel.word halpha (takeWhileChars_sound isIdentContChar cs)
            (lexCoreFuel_sound fuel _ ts hlex)
      | false =>
        simp only [halpha, Bool.false_eq_true, ↓reduceIte] at h
        cases hdig : isDigitChar c with
        | true =>
          simp only [hdig, ↓reduceIte] at h
          have htw := takeWhileChars_sound isDigitChar cs
          cases hrem : (takeWhileChars isDigitChar cs).2 with
          | nil =>
            simp only [hrem] at h htw
            cases hlex : lexCoreFuel fuel [] with
            | error e => simp [hlex] at h
            | ok ts =>
              simp only [hlex, Except.ok.injEq] at h
              subst h
              exact LexRel.intTok hdig htw trivial (lexCoreFuel_sound fuel [] ts hlex)
          | cons next r2 =>
            simp only [hrem] at h htw
            cases hna : isAlphaChar next with
            | true => simp [hna] at h
            | false =>
              simp only [hna, Bool.false_eq_true, ↓reduceIte] at h
              cases hlex : lexCoreFuel fuel (next :: r2) with
              | error e => simp [hlex] at h
              | ok ts =>
                simp only [hlex, Except.ok.injEq] at h
                subst h
                exact LexRel.intTok hdig htw hna (lexCoreFuel_sound fuel _ ts hlex)
        | false =>
          simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
          cases hsym : singleUnambigSym? c with
          | some tok =>
            simp only [hsym] at h
            cases hlex : lexCoreFuel fuel cs with
            | error e => simp [hlex] at h
            | ok ts =>
              simp only [hlex, Except.ok.injEq] at h
              subst h
              exact LexRel.symUnambig hsym (lexCoreFuel_sound fuel cs ts hlex)
          | none =>
            simp only [hsym] at h
            by_cases hcSl : c = '/'
            · subst hcSl; simp only [beq_self_eq_true, ↓reduceIte] at h
              cases cs with
              | nil =>
                cases hlex : lexCoreFuel fuel [] with
                | error e => simp [hlex] at h
                | ok ts =>
                  simp only [hlex, Except.ok.injEq] at h; subst h
                  exact LexRel.symSlash (by intro _ h'; cases h') (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
              | cons c2 r2 =>
                by_cases hc2Sl : c2 = '/'
                · subst hc2Sl; simp only [beq_self_eq_true, ↓reduceIte] at h
                  exact LexRel.lineComment (skipLineComment_sound r2) (lexCoreFuel_sound fuel _ toks h)
                · simp only [beq_iff_eq, hc2Sl, ↓reduceIte] at h
                  by_cases hc2St : c2 = '*'
                  · subst hc2St; simp only [↓reduceIte] at h
                    cases hbc : skipBlockComment r2 with
                    | error e => simp [hbc] at h
                    | ok rem =>
                      simp only [hbc] at h
                      exact LexRel.blockComment (skipBlockComment_sound r2 rem hbc) (lexCoreFuel_sound fuel rem toks h)
                  · simp only [hc2St, ↓reduceIte] at h
                    cases hlex : lexCoreFuel fuel (c2 :: r2) with
                    | error e => simp [hlex] at h
                    | ok ts =>
                      simp only [hlex, Except.ok.injEq] at h; subst h
                      exact LexRel.symSlash (by intro _ he; injection he with h'; exact hc2Sl h')
                        (by intro _ he; injection he with h'; exact hc2St h')
                        (lexCoreFuel_sound fuel _ ts hlex)
            · simp only [beq_iff_eq, hcSl, ↓reduceIte] at h
              by_cases hcEq : c = '='
              · subst hcEq; simp only [↓reduceIte] at h
                cases cs with
                | nil =>
                  cases hlex : lexCoreFuel fuel [] with
                  | error e => simp [hlex] at h
                  | ok ts =>
                    simp only [hlex, Except.ok.injEq] at h; subst h
                    exact LexRel.symEq (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                | cons c2 r2 =>
                  by_cases hc2Eq : c2 = '='
                  · subst hc2Eq; simp only [↓reduceIte] at h
                    cases r2 with
                    | nil =>
                      cases hlex : lexCoreFuel fuel [] with
                      | error e => simp [hlex] at h
                      | ok ts =>
                        simp only [hlex, Except.ok.injEq] at h; subst h
                        exact LexRel.symEqEq (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                    | cons c3 r3 =>
                      by_cases hc3Gt : c3 = '>'
                      · subst hc3Gt; simp only [↓reduceIte] at h
                        cases hlex : lexCoreFuel fuel r3 with
                        | error e => simp [hlex] at h
                        | ok ts =>
                          simp only [hlex, Except.ok.injEq] at h; subst h
                          exact LexRel.symImplies (lexCoreFuel_sound fuel r3 ts hlex)
                      · simp only [hc3Gt, ↓reduceIte] at h
                        cases hlex : lexCoreFuel fuel (c3 :: r3) with
                        | error e => simp [hlex] at h
                        | ok ts =>
                          simp only [hlex, Except.ok.injEq] at h; subst h
                          exact LexRel.symEqEq (by intro _ he; injection he with h'; exact hc3Gt h') (lexCoreFuel_sound fuel _ ts hlex)
                  · simp only [hc2Eq, ↓reduceIte] at h
                    cases hlex : lexCoreFuel fuel (c2 :: r2) with
                    | error e => simp [hlex] at h
                    | ok ts =>
                      simp only [hlex, Except.ok.injEq] at h; subst h
                      exact LexRel.symEq (by intro _ he; injection he with h'; exact hc2Eq h') (lexCoreFuel_sound fuel _ ts hlex)
              · simp only [hcEq, ↓reduceIte] at h
                by_cases hcMin : c = '-'
                · subst hcMin; simp only [↓reduceIte] at h
                  cases cs with
                  | nil =>
                    cases hlex : lexCoreFuel fuel [] with
                    | error e => simp [hlex] at h
                    | ok ts =>
                      simp only [hlex, Except.ok.injEq] at h; subst h
                      exact LexRel.symMinus (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                  | cons c2 r2 =>
                    by_cases hc2Gt : c2 = '>'
                    · subst hc2Gt; simp only [↓reduceIte] at h
                      cases hlex : lexCoreFuel fuel r2 with
                      | error e => simp [hlex] at h
                      | ok ts =>
                        simp only [hlex, Except.ok.injEq] at h; subst h
                        exact LexRel.symArrow (lexCoreFuel_sound fuel r2 ts hlex)
                    · simp only [hc2Gt, ↓reduceIte] at h
                      cases hlex : lexCoreFuel fuel (c2 :: r2) with
                      | error e => simp [hlex] at h
                      | ok ts =>
                        simp only [hlex, Except.ok.injEq] at h; subst h
                        exact LexRel.symMinus (by intro _ he; injection he with h'; exact hc2Gt h') (lexCoreFuel_sound fuel _ ts hlex)
                · simp only [hcMin, ↓reduceIte] at h
                  by_cases hcBang : c = '!'
                  · subst hcBang; simp only [↓reduceIte] at h
                    cases cs with
                    | nil =>
                      cases hlex : lexCoreFuel fuel [] with
                      | error e => simp [hlex] at h
                      | ok ts =>
                        simp only [hlex, Except.ok.injEq] at h; subst h
                        exact LexRel.symBang (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                    | cons c2 r2 =>
                      by_cases hc2Eq : c2 = '='
                      · subst hc2Eq; simp only [↓reduceIte] at h
                        cases hlex : lexCoreFuel fuel r2 with
                        | error e => simp [hlex] at h
                        | ok ts =>
                          simp only [hlex, Except.ok.injEq] at h; subst h
                          exact LexRel.symBangEq (lexCoreFuel_sound fuel r2 ts hlex)
                      · simp only [hc2Eq, ↓reduceIte] at h
                        cases hlex : lexCoreFuel fuel (c2 :: r2) with
                        | error e => simp [hlex] at h
                        | ok ts =>
                          simp only [hlex, Except.ok.injEq] at h; subst h
                          exact LexRel.symBang (by intro _ he; injection he with h'; exact hc2Eq h') (lexCoreFuel_sound fuel _ ts hlex)
                  · simp only [hcBang, ↓reduceIte] at h
                    by_cases hcLt : c = '<'
                    · subst hcLt; simp only [↓reduceIte] at h
                      cases cs with
                      | nil =>
                        cases hlex : lexCoreFuel fuel [] with
                        | error e => simp [hlex] at h
                        | ok ts =>
                          simp only [hlex, Except.ok.injEq] at h; subst h
                          exact LexRel.symLt (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                      | cons c2 r2 =>
                        by_cases hc2Eq : c2 = '='
                        · subst hc2Eq; simp only [↓reduceIte] at h
                          cases hlex : lexCoreFuel fuel r2 with
                          | error e => simp [hlex] at h
                          | ok ts =>
                            simp only [hlex, Except.ok.injEq] at h; subst h
                            exact LexRel.symLtEq (lexCoreFuel_sound fuel r2 ts hlex)
                        · simp only [hc2Eq, ↓reduceIte] at h
                          cases hlex : lexCoreFuel fuel (c2 :: r2) with
                          | error e => simp [hlex] at h
                          | ok ts =>
                            simp only [hlex, Except.ok.injEq] at h; subst h
                            exact LexRel.symLt (by intro _ he; injection he with h'; exact hc2Eq h') (lexCoreFuel_sound fuel _ ts hlex)
                    · simp only [hcLt, ↓reduceIte] at h
                      by_cases hcGt : c = '>'
                      · subst hcGt; simp only [↓reduceIte] at h
                        cases cs with
                        | nil =>
                          cases hlex : lexCoreFuel fuel [] with
                          | error e => simp [hlex] at h
                          | ok ts =>
                            simp only [hlex, Except.ok.injEq] at h; subst h
                            exact LexRel.symGt (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                        | cons c2 r2 =>
                          by_cases hc2Eq : c2 = '='
                          · subst hc2Eq; simp only [↓reduceIte] at h
                            cases hlex : lexCoreFuel fuel r2 with
                            | error e => simp [hlex] at h
                            | ok ts =>
                              simp only [hlex, Except.ok.injEq] at h; subst h
                              exact LexRel.symGtEq (lexCoreFuel_sound fuel r2 ts hlex)
                          · simp only [hc2Eq, ↓reduceIte] at h
                            cases hlex : lexCoreFuel fuel (c2 :: r2) with
                            | error e => simp [hlex] at h
                            | ok ts =>
                              simp only [hlex, Except.ok.injEq] at h; subst h
                              exact LexRel.symGt (by intro _ he; injection he with h'; exact hc2Eq h') (lexCoreFuel_sound fuel _ ts hlex)
                      · simp only [hcGt, ↓reduceIte] at h
                        by_cases hcAmp : c = '&'
                        · subst hcAmp; simp only [↓reduceIte] at h
                          cases cs with
                          | nil =>
                            cases hlex : lexCoreFuel fuel [] with
                            | error e => simp [hlex] at h
                            | ok ts =>
                              simp only [hlex, Except.ok.injEq] at h; subst h
                              exact LexRel.symAmp (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                          | cons c2 r2 =>
                            by_cases hc2Amp : c2 = '&'
                            · subst hc2Amp; simp only [↓reduceIte] at h
                              cases hlex : lexCoreFuel fuel r2 with
                              | error e => simp [hlex] at h
                              | ok ts =>
                                simp only [hlex, Except.ok.injEq] at h; subst h
                                exact LexRel.symAndAnd (lexCoreFuel_sound fuel r2 ts hlex)
                            · simp only [hc2Amp, ↓reduceIte] at h
                              cases hlex : lexCoreFuel fuel (c2 :: r2) with
                              | error e => simp [hlex] at h
                              | ok ts =>
                                simp only [hlex, Except.ok.injEq] at h; subst h
                                exact LexRel.symAmp (by intro _ he; injection he with h'; exact hc2Amp h') (lexCoreFuel_sound fuel _ ts hlex)
                        · simp only [hcAmp, ↓reduceIte] at h
                          by_cases hcPipe : c = '|'
                          · subst hcPipe; simp only [↓reduceIte] at h
                            cases cs with
                            | nil =>
                              cases hlex : lexCoreFuel fuel [] with
                              | error e => simp [hlex] at h
                              | ok ts =>
                                simp only [hlex, Except.ok.injEq] at h; subst h
                                exact LexRel.symPipe (by intro _ h'; cases h') (lexCoreFuel_sound fuel [] ts hlex)
                            | cons c2 r2 =>
                              by_cases hc2Pipe : c2 = '|'
                              · subst hc2Pipe; simp only [↓reduceIte] at h
                                cases hlex : lexCoreFuel fuel r2 with
                                | error e => simp [hlex] at h
                                | ok ts =>
                                  simp only [hlex, Except.ok.injEq] at h; subst h
                                  exact LexRel.symOrOr (lexCoreFuel_sound fuel r2 ts hlex)
                              · simp only [hc2Pipe, ↓reduceIte] at h
                                cases hlex : lexCoreFuel fuel (c2 :: r2) with
                                | error e => simp [hlex] at h
                                | ok ts =>
                                  simp only [hlex, Except.ok.injEq] at h; subst h
                                  exact LexRel.symPipe (by intro _ he; injection he with h'; exact hc2Pipe h') (lexCoreFuel_sound fuel _ ts hlex)
                          · simp only [hcPipe, ↓reduceIte] at h; cases h

private theorem not_ws_of_alpha {c : Char} (h : isAlphaChar c = true) : isWsChar c = false := by
  cases hw : isWsChar c with
  | false => rfl
  | true =>
    unfold isWsChar at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> exact absurd h (by decide)

private theorem not_ws_of_digit {c : Char} (h : isDigitChar c = true) : isWsChar c = false := by
  cases hw : isWsChar c with
  | false => rfl
  | true =>
    unfold isWsChar at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> exact absurd h (by decide)

private theorem not_alpha_of_digit {c : Char} (h : isDigitChar c = true) : isAlphaChar c = false := by
  cases ha : isAlphaChar c with
  | false => rfl
  | true =>
    unfold isAlphaChar at ha; unfold isDigitChar at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha h
    have h1 : (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ c.toNat = 95 := by
      rcases ha with (⟨a, b⟩ | ⟨a, b⟩) | rfl
      · left; exact ⟨a, b⟩
      · right; left; exact ⟨a, b⟩
      · right; right; rfl
    have h2 : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h
    omega

private theorem not_ws_alpha_digit_of_sym {c : Char} {t : CoreTok}
    (hs : singleUnambigSym? c = some t) :
    isWsChar c = false ∧ isAlphaChar c = false ∧ isDigitChar c = false := by
  unfold singleUnambigSym? at hs
  repeat (split at hs <;> try (rename_i hc; simp only [beq_iff_eq] at hc; subst hc; decide))
  cases hs

theorem lexCoreFuel_complete {cs : List Char} {toks : List CoreTok}
    (h : LexRel cs toks) : ∀ fuel, cs.length < fuel → lexCoreFuel fuel cs = .ok toks := by
  induction h with
  | nil => intro fuel _; cases fuel <;> rfl
  | ws hws _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, hws, ↓reduceIte]
      exact ih f (by omega)
  | lineComment hl _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := lineCommentRest_len_le hl
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '/' = false by decide, show isAlphaChar '/' = false by decide,
        show isDigitChar '/' = false by decide, show singleUnambigSym? '/' = none by decide,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, skipLineComment_complete hl]
      exact ih f (by omega)
  | blockComment hb _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := blockCommentRest_len_le hb
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '/' = false by decide, show isAlphaChar '/' = false by decide,
        show isDigitChar '/' = false by decide, show singleUnambigSym? '/' = none by decide,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, skipBlockComment_complete hb]
      exact ih f (by omega)
  | word ha htw _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := takeWhileRel_len_le htw
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, not_ws_of_alpha ha, ha, ↓reduceIte, Bool.false_eq_true,
        takeWhileChars_complete htw, ih f (by omega)]
  | @intTok c cs tail rem ts hd htw hna hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := takeWhileRel_len_le htw
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, not_ws_of_digit hd, not_alpha_of_digit hd, hd, ↓reduceIte,
        Bool.false_eq_true, takeWhileChars_complete htw]
      cases rem with
      | nil =>
        cases hrest
        rfl
      | cons next r2 =>
        simp only [NextNot] at hna
        simp only [hna, Bool.false_eq_true, ↓reduceIte]
        rw [ih f (by omega)]
  | symUnambig hs _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      rcases not_ws_alpha_digit_of_sym hs with ⟨h1, h2, h3⟩
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, h1, h2, h3, hs, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | symImplies _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '=' = false by decide, show isAlphaChar '=' = false by decide,
        show isDigitChar '=' = false by decide, show singleUnambigSym? '=' = none by decide,
        show ('=' == '/') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symEqEq cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '=' = false by decide, show isAlphaChar '=' = false by decide,
        show isDigitChar '=' = false by decide, show singleUnambigSym? '=' = none by decide,
        show ('=' == '/') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c3 r3 =>
        have h3 : c3 ≠ '>' := fun he => hne r3 (he ▸ rfl)
        simp only [beq_iff_eq, h3, ↓reduceIte]
        rw [ih f (by omega)]
  | @symEq cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '=' = false by decide, show isAlphaChar '=' = false by decide,
        show isDigitChar '=' = false by decide, show singleUnambigSym? '=' = none by decide,
        show ('=' == '/') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '=' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symArrow _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '-' = false by decide, show isAlphaChar '-' = false by decide,
        show isDigitChar '-' = false by decide, show singleUnambigSym? '-' = none by decide,
        show ('-' == '/') = false by decide, show ('-' == '=') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symMinus cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '-' = false by decide, show isAlphaChar '-' = false by decide,
        show isDigitChar '-' = false by decide, show singleUnambigSym? '-' = none by decide,
        show ('-' == '/') = false by decide, show ('-' == '=') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '>' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symBangEq _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '!' = false by decide, show isAlphaChar '!' = false by decide,
        show isDigitChar '!' = false by decide, show singleUnambigSym? '!' = none by decide,
        show ('!' == '/') = false by decide, show ('!' == '=') = false by decide,
        show ('!' == '-') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symBang cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '!' = false by decide, show isAlphaChar '!' = false by decide,
        show isDigitChar '!' = false by decide, show singleUnambigSym? '!' = none by decide,
        show ('!' == '/') = false by decide, show ('!' == '=') = false by decide,
        show ('!' == '-') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '=' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symLtEq _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '<' = false by decide, show isAlphaChar '<' = false by decide,
        show isDigitChar '<' = false by decide, show singleUnambigSym? '<' = none by decide,
        show ('<' == '/') = false by decide, show ('<' == '=') = false by decide,
        show ('<' == '-') = false by decide, show ('<' == '!') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symLt cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '<' = false by decide, show isAlphaChar '<' = false by decide,
        show isDigitChar '<' = false by decide, show singleUnambigSym? '<' = none by decide,
        show ('<' == '/') = false by decide, show ('<' == '=') = false by decide,
        show ('<' == '-') = false by decide, show ('<' == '!') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '=' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symGtEq _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '>' = false by decide, show isAlphaChar '>' = false by decide,
        show isDigitChar '>' = false by decide, show singleUnambigSym? '>' = none by decide,
        show ('>' == '/') = false by decide, show ('>' == '=') = false by decide,
        show ('>' == '-') = false by decide, show ('>' == '!') = false by decide,
        show ('>' == '<') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symGt cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '>' = false by decide, show isAlphaChar '>' = false by decide,
        show isDigitChar '>' = false by decide, show singleUnambigSym? '>' = none by decide,
        show ('>' == '/') = false by decide, show ('>' == '=') = false by decide,
        show ('>' == '-') = false by decide, show ('>' == '!') = false by decide,
        show ('>' == '<') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '=' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symAndAnd _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '&' = false by decide, show isAlphaChar '&' = false by decide,
        show isDigitChar '&' = false by decide, show singleUnambigSym? '&' = none by decide,
        show ('&' == '/') = false by decide, show ('&' == '=') = false by decide,
        show ('&' == '-') = false by decide, show ('&' == '!') = false by decide,
        show ('&' == '<') = false by decide, show ('&' == '>') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symAmp cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '&' = false by decide, show isAlphaChar '&' = false by decide,
        show isDigitChar '&' = false by decide, show singleUnambigSym? '&' = none by decide,
        show ('&' == '/') = false by decide, show ('&' == '=') = false by decide,
        show ('&' == '-') = false by decide, show ('&' == '!') = false by decide,
        show ('&' == '<') = false by decide, show ('&' == '>') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '&' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | symOrOr _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '|' = false by decide, show isAlphaChar '|' = false by decide,
        show isDigitChar '|' = false by decide, show singleUnambigSym? '|' = none by decide,
        show ('|' == '/') = false by decide, show ('|' == '=') = false by decide,
        show ('|' == '-') = false by decide, show ('|' == '!') = false by decide,
        show ('|' == '<') = false by decide, show ('|' == '>') = false by decide,
        show ('|' == '&') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih f (by omega)]
  | @symPipe cs ts hne hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '|' = false by decide, show isAlphaChar '|' = false by decide,
        show isDigitChar '|' = false by decide, show singleUnambigSym? '|' = none by decide,
        show ('|' == '/') = false by decide, show ('|' == '=') = false by decide,
        show ('|' == '-') = false by decide, show ('|' == '!') = false by decide,
        show ('|' == '<') = false by decide, show ('|' == '>') = false by decide,
        show ('|' == '&') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h2 : c2 ≠ '|' := fun he => hne r2 (he ▸ rfl)
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rw [ih f (by omega)]
  | @symSlash cs ts hn1 hn2 hrest ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hlt
      simp only [lexCoreFuel, show isWsChar '/' = false by decide, show isAlphaChar '/' = false by decide,
        show isDigitChar '/' = false by decide, show singleUnambigSym? '/' = none by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      cases cs with
      | nil => cases hrest; rfl
      | cons c2 r2 =>
        have h1 : c2 ≠ '/' := fun he => hn1 r2 (he ▸ rfl)
        have h2 : c2 ≠ '*' := fun he => hn2 r2 (he ▸ rfl)
        simp only [beq_iff_eq, h1, h2, ↓reduceIte]
        rw [ih f (by omega)]

theorem lexCore_sound (src : String) (toks : List CoreTok) (h : lexCore src = .ok toks) :
    LexRel src.toList toks :=
  lexCoreFuel_sound _ _ _ h

theorem lexCore_complete (src : String) (toks : List CoreTok) (h : LexRel src.toList toks) :
    lexCore src = .ok toks :=
  lexCoreFuel_complete h _ (Nat.lt_succ_self _)

-- ---- 3. Strict Token-Consumption Bounds on `ParseRel` ----

mutual
private theorem parseExpr_len_lt : ∀ {ts e rem}, ParseExpr ts e rem → rem.length < ts.length
  | _, _, _, .mk ho ht => Nat.lt_of_le_of_lt (parseImpliesTail_len_le ht) (parseOr_len_lt ho)

private theorem parseImpliesTail_len_le : ∀ {ts l e rem}, ParseImpliesTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons he => Nat.le_trans (Nat.le_of_lt (parseExpr_len_lt he)) (Nat.le_succ _)
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseOr_len_lt : ∀ {ts e rem}, ParseOr ts e rem → rem.length < ts.length
  | _, _, _, .mk ha ht => Nat.lt_of_le_of_lt (parseOrTail_len_le ht) (parseAnd_len_lt ha)

private theorem parseOrTail_len_le : ∀ {ts l e rem}, ParseOrTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons ha ht =>
    Nat.le_trans (parseOrTail_len_le ht) (Nat.le_trans (Nat.le_of_lt (parseAnd_len_lt ha)) (Nat.le_succ _))
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseAnd_len_lt : ∀ {ts e rem}, ParseAnd ts e rem → rem.length < ts.length
  | _, _, _, .mk hc ht => Nat.lt_of_le_of_lt (parseAndTail_len_le ht) (parseCmp_len_lt hc)

private theorem parseAndTail_len_le : ∀ {ts l e rem}, ParseAndTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons hc ht =>
    Nat.le_trans (parseAndTail_len_le ht) (Nat.le_trans (Nat.le_of_lt (parseCmp_len_lt hc)) (Nat.le_succ _))
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseCmp_len_lt : ∀ {ts e rem}, ParseCmp ts e rem → rem.length < ts.length
  | _, _, _, .mk ha ht => Nat.lt_of_le_of_lt (parseCmpTail_len_le ht) (parseAdd_len_lt ha)

private theorem parseCmpTail_len_le : ∀ {ts l e rem}, ParseCmpTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons _ ha => Nat.le_trans (Nat.le_of_lt (parseAdd_len_lt ha)) (Nat.le_succ _)
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseAdd_len_lt : ∀ {ts e rem}, ParseAdd ts e rem → rem.length < ts.length
  | _, _, _, .mk hm ht => Nat.lt_of_le_of_lt (parseAddTail_len_le ht) (parseMul_len_lt hm)

private theorem parseAddTail_len_le : ∀ {ts l e rem}, ParseAddTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons _ hm ht =>
    Nat.le_trans (parseAddTail_len_le ht) (Nat.le_trans (Nat.le_of_lt (parseMul_len_lt hm)) (Nat.le_succ _))
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseMul_len_lt : ∀ {ts e rem}, ParseMul ts e rem → rem.length < ts.length
  | _, _, _, .mk hu ht => Nat.lt_of_le_of_lt (parseMulTail_len_le ht) (parseUnary_len_lt hu)

private theorem parseMulTail_len_le : ∀ {ts l e rem}, ParseMulTail ts l e rem → rem.length ≤ ts.length
  | _, _, _, _, .cons _ hu ht =>
    Nat.le_trans (parseMulTail_len_le ht) (Nat.le_trans (Nat.le_of_lt (parseUnary_len_lt hu)) (Nat.le_succ _))
  | _, _, _, _, .nil _ => Nat.le_refl _

private theorem parseUnary_len_lt : ∀ {ts e rem}, ParseUnary ts e rem → rem.length < ts.length
  | _, _, _, .neg hu => Nat.lt_trans (parseUnary_len_lt hu) (Nat.lt_succ_self _)
  | _, _, _, .not hu => Nat.lt_trans (parseUnary_len_lt hu) (Nat.lt_succ_self _)
  | _, _, _, .atom _ _ ha => parseAtom_len_lt ha

private theorem parseAtom_len_lt : ∀ {ts e rem}, ParseAtom ts e rem → rem.length < ts.length
  | _, _, _, .intLit => Nat.lt_succ_self _
  | _, _, _, .litTrue => Nat.lt_succ_self _
  | _, _, _, .litFalse => Nat.lt_succ_self _
  | _, _, _, .paren he =>
    have h := parseExpr_len_lt he
    by simp only [List.length_cons] at h ⊢; omega
  | _, _, _, .call ha =>
    have h := parseArgList_len_lt ha
    by simp only [List.length_cons] at h ⊢; omega
  | _, _, _, .var _ => Nat.lt_succ_self _

private theorem parseArgList_len_lt : ∀ {ts a rem}, ParseArgList ts a rem → rem.length < ts.length
  | _, _, _, .empty => Nat.lt_succ_self _
  | _, _, _, .nonEmpty _ he ht => Nat.lt_trans (parseArgTail_len_lt ht) (parseExpr_len_lt he)

private theorem parseArgTail_len_lt : ∀ {ts a rem}, ParseArgTail ts a rem → rem.length < ts.length
  | _, _, _, .close => Nat.lt_succ_self _
  | _, _, _, .more he ht =>
    have h1 := parseExpr_len_lt he
    have h2 := parseArgTail_len_lt ht
    by simp only [List.length_cons]; omega
end

mutual
private theorem parseStmt_len_lt : ∀ {ts s rem}, ParseStmt ts s rem → rem.length < ts.length
  | _, _, _, .letBind he => have h := parseExpr_len_lt he; by simp only [List.length_cons] at h ⊢; omega
  | _, _, _, .assign he => have h := parseExpr_len_lt he; by simp only [List.length_cons] at h ⊢; omega
  | _, _, _, .ret he => have h := parseExpr_len_lt he; by simp only [List.length_cons] at h ⊢; omega
  | _, _, _, .ifElse hc ht he =>
    have h1 := parseExpr_len_lt hc
    have h2 := parseStmts_len_le ht
    have h3 := parseStmts_len_le he
    by simp only [List.length_cons] at h1 h2 h3 ⊢; omega
  | _, _, _, .ifOnly hc ht _ =>
    have h1 := parseExpr_len_lt hc
    have h2 := parseStmts_len_le ht
    by simp only [List.length_cons] at h1 h2 ⊢; omega
  | _, _, _, .whileInv hc hi hb =>
    have h1 := parseExpr_len_lt hc
    have h2 := parseExpr_len_lt hi
    have h3 := parseStmts_len_le hb
    by simp only [List.length_cons] at h1 h2 h3 ⊢; omega
  | _, _, _, .whilePlain hc hb =>
    have h1 := parseExpr_len_lt hc
    have h2 := parseStmts_len_le hb
    by simp only [List.length_cons] at h1 h2 ⊢; omega

private theorem parseStmts_len_le : ∀ {ts ss rem}, ParseStmts ts ss rem → rem.length ≤ ts.length
  | _, _, _, .nil => Nat.le_refl _
  | _, _, _, .cons _ hs hss => Nat.le_trans (parseStmts_len_le hss) (Nat.le_of_lt (parseStmt_len_lt hs))
end

private theorem parseParamTail_len_lt {ts ps rem} (h : ParseParamTail ts ps rem) : rem.length < ts.length := by
  induction h with
  | close => exact Nat.lt_succ_self _
  | more _ _ ih => simp only [List.length_cons]; omega

private theorem parseParams_len_lt {ts ps rem} (h : ParseParams ts ps rem) : rem.length < ts.length := by
  cases h with
  | empty => exact Nat.lt_succ_self _
  | nonEmpty _ ht => have h' := parseParamTail_len_lt ht; simp only [List.length_cons]; omega

private theorem parseOptReq_len_le {ts o rem} (h : ParseOptReq ts o rem) : rem.length ≤ ts.length := by
  cases h with
  | some he => have h' := parseExpr_len_lt he; simp only [List.length_cons]; omega
  | none _ => exact Nat.le_refl _

private theorem parseOptEns_len_le {ts o rem} (h : ParseOptEns ts o rem) : rem.length ≤ ts.length := by
  cases h with
  | some he => have h' := parseExpr_len_lt he; simp only [List.length_cons]; omega
  | none _ => exact Nat.le_refl _

private theorem parseOptDec_len_le {ts o rem} (h : ParseOptDec ts o rem) : rem.length ≤ ts.length := by
  cases h with
  | some he => have h' := parseExpr_len_lt he; simp only [List.length_cons]; omega
  | none _ => exact Nat.le_refl _

private theorem parseFnPrefix_len_lt {ts p k rem} (h : ParseFnPrefix ts p k rem) : rem.length < ts.length := by
  cases h <;> simp only [List.length_cons] <;> omega

private theorem parseFn_len_lt {ts f rem} (h : ParseFn ts f rem) : rem.length < ts.length := by
  cases h with
  | mk hp hpa _ hreq hens hdec hb =>
    have h1 := parseFnPrefix_len_lt hp
    have h2 := parseParams_len_lt hpa
    have h3 := parseOptReq_len_le hreq
    have h4 := parseOptEns_len_le hens
    have h5 := parseOptDec_len_le hdec
    have h6 := parseStmts_len_le hb
    simp only [List.length_cons] at h1 h2 h3 h4 h5 h6
    omega

-- ---- 4. Token-Predicate Helper Lemmas ----

private theorem isTokImplies_iff (t : CoreTok) : isTokImplies t = true ↔ t = .implies := by
  cases t <;> simp [isTokImplies]
private theorem isTokOr_iff (t : CoreTok) : isTokOr t = true ↔ t = .orOr := by
  cases t <;> simp [isTokOr]
private theorem isTokAnd_iff (t : CoreTok) : isTokAnd t = true ↔ t = .andAnd := by
  cases t <;> simp [isTokAnd]
private theorem isTokRparen_iff (t : CoreTok) : isTokRparen t = true ↔ t = .rparen := by
  cases t <;> simp [isTokRparen]
private theorem isTokLparen_iff (t : CoreTok) : isTokLparen t = true ↔ t = .lparen := by
  cases t <;> simp [isTokLparen]
private theorem isTokRbrace_iff (t : CoreTok) : isTokRbrace t = true ↔ t = .rbrace := by
  cases t <;> simp [isTokRbrace]
private theorem isTokLbrace_iff (t : CoreTok) : isTokLbrace t = true ↔ t = .lbrace := by
  cases t <;> simp [isTokLbrace]
private theorem isTokSemi_iff (t : CoreTok) : isTokSemi t = true ↔ t = .semi := by
  cases t <;> simp [isTokSemi]
private theorem isTokComma_iff (t : CoreTok) : isTokComma t = true ↔ t = .comma := by
  cases t <;> simp [isTokComma]
private theorem isTokElse_iff (t : CoreTok) : isTokElse t = true ↔ t = .kwElse := by
  cases t <;> simp [isTokElse]
private theorem isTokInvariant_iff (t : CoreTok) : isTokInvariant t = true ↔ t = .kwInvariant := by
  cases t <;> simp [isTokInvariant]
private theorem isTokEq_iff (t : CoreTok) : isTokEq t = true ↔ t = .eq := by
  cases t <;> simp [isTokEq]
private theorem isTokArrow_iff (t : CoreTok) : isTokArrow t = true ↔ t = .arrow := by
  cases t <;> simp [isTokArrow]
private theorem isTokColon_iff (t : CoreTok) : isTokColon t = true ↔ t = .colon := by
  cases t <;> simp [isTokColon]
private theorem isTokRequires_iff (t : CoreTok) : isTokRequires t = true ↔ t = .kwRequires := by
  cases t <;> simp [isTokRequires]
private theorem isTokEnsures_iff (t : CoreTok) : isTokEnsures t = true ↔ t = .kwEnsures := by
  cases t <;> simp [isTokEnsures]
private theorem isTokDecreases_iff (t : CoreTok) : isTokDecreases t = true ↔ t = .kwDecreases := by
  cases t <;> simp [isTokDecreases]

-- Helper: prove soundness of ALL 16 expression parsers simultaneously by induction on `fuel`!
theorem parseExprAll_sound : ∀ (fuel : Nat),
    (∀ ts e rem, parseExprFuel fuel ts = .ok (e, rem) → ParseExpr ts e rem) ∧
    (∀ ts l e rem, parseImpliesTailFuel fuel ts l = .ok (e, rem) → ParseImpliesTail ts l e rem) ∧
    (∀ ts e rem, parseOrFuel fuel ts = .ok (e, rem) → ParseOr ts e rem) ∧
    (∀ ts l e rem, parseOrTailFuel fuel ts l = .ok (e, rem) → ParseOrTail ts l e rem) ∧
    (∀ ts e rem, parseAndFuel fuel ts = .ok (e, rem) → ParseAnd ts e rem) ∧
    (∀ ts l e rem, parseAndTailFuel fuel ts l = .ok (e, rem) → ParseAndTail ts l e rem) ∧
    (∀ ts e rem, parseCmpFuel fuel ts = .ok (e, rem) → ParseCmp ts e rem) ∧
    (∀ ts l e rem, parseCmpTailFuel fuel ts l = .ok (e, rem) → ParseCmpTail ts l e rem) ∧
    (∀ ts e rem, parseAddFuel fuel ts = .ok (e, rem) → ParseAdd ts e rem) ∧
    (∀ ts l e rem, parseAddTailFuel fuel ts l = .ok (e, rem) → ParseAddTail ts l e rem) ∧
    (∀ ts e rem, parseMulFuel fuel ts = .ok (e, rem) → ParseMul ts e rem) ∧
    (∀ ts l e rem, parseMulTailFuel fuel ts l = .ok (e, rem) → ParseMulTail ts l e rem) ∧
    (∀ ts e rem, parseUnaryFuel fuel ts = .ok (e, rem) → ParseUnary ts e rem) ∧
    (∀ ts e rem, parseAtomFuel fuel ts = .ok (e, rem) → ParseAtom ts e rem) ∧
    (∀ ts a rem, parseArgListFuel fuel ts = .ok (a, rem) → ParseArgList ts a rem) ∧
    (∀ ts a rem, parseArgTailFuel fuel ts = .ok (a, rem) → ParseArgTail ts a rem)
  | 0 => ⟨
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ h => by exact nomatch h),
      (fun _ _ _ h => by exact nomatch h), (fun _ _ _ h => by exact nomatch h)
    ⟩
  | fuel + 1 =>
    let ih := parseExprAll_sound fuel
    let ihExpr := ih.1; let ihImp := ih.2.1; let ihOr := ih.2.2.1; let ihOrT := ih.2.2.2.1
    let ihAnd := ih.2.2.2.2.1; let ihAndT := ih.2.2.2.2.2.1
    let ihCmp := ih.2.2.2.2.2.2.1; let ihCmpT := ih.2.2.2.2.2.2.2.1
    let ihAdd := ih.2.2.2.2.2.2.2.2.1; let ihAddT := ih.2.2.2.2.2.2.2.2.2.1
    let ihMul := ih.2.2.2.2.2.2.2.2.2.2.1; let ihMulT := ih.2.2.2.2.2.2.2.2.2.2.2.1
    let ihUn := ih.2.2.2.2.2.2.2.2.2.2.2.2.1; let ihAt := ih.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let ihAL := ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let ihAT := ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨
      -- 1. parseExprFuel
      fun ts e rem h => by
        unfold parseExprFuel at h
        cases h1 : parseOrFuel fuel ts with
        | error err => simp [h1] at h
        | ok p =>
          simp only [h1] at h
          exact ParseExpr.mk (ihOr ts p.1 p.2 h1) (ihImp p.2 p.1 e rem h),
      -- 2. parseImpliesTailFuel
      fun ts l e rem h => by
        unfold parseImpliesTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseImpliesTail.nil (by intro _ h'; cases h')
        | cons t rest =>
          cases htok : isTokImplies t with
          | true =>
            have ht := (isTokImplies_iff t).mp htok; subst ht
            simp only [htok, ↓reduceIte] at h
            cases h1 : parseExprFuel fuel rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ParseImpliesTail.cons (ihExpr rest p.1 p.2 h1)
          | false =>
            simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseImpliesTail.nil (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokImplies_iff _).mpr rfl) (by simp [htok]))
      ,
      -- 3. parseOrFuel
      fun ts e rem h => by
        unfold parseOrFuel at h
        cases h1 : parseAndFuel fuel ts with
        | error err => simp [h1] at h
        | ok p => simp only [h1] at h; exact ParseOr.mk (ihAnd ts p.1 p.2 h1) (ihOrT p.2 p.1 e rem h),
      -- 4. parseOrTailFuel
      fun ts l e rem h => by
        unfold parseOrTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseOrTail.nil (by intro _ h'; cases h')
        | cons t rest =>
          cases htok : isTokOr t with
          | true =>
            have ht := (isTokOr_iff t).mp htok; subst ht
            simp only [htok, ↓reduceIte] at h
            cases h1 : parseAndFuel fuel rest with
            | error err => simp [h1] at h
            | ok p => simp only [h1] at h; exact ParseOrTail.cons (ihAnd rest p.1 p.2 h1) (ihOrT p.2 _ e rem h)
          | false =>
            simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseOrTail.nil (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokOr_iff _).mpr rfl) (by simp [htok]))
      ,
      -- 5. parseAndFuel
      fun ts e rem h => by
        unfold parseAndFuel at h
        cases h1 : parseCmpFuel fuel ts with
        | error err => simp [h1] at h
        | ok p => simp only [h1] at h; exact ParseAnd.mk (ihCmp ts p.1 p.2 h1) (ihAndT p.2 p.1 e rem h),
      -- 6. parseAndTailFuel
      fun ts l e rem h => by
        unfold parseAndTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseAndTail.nil (by intro _ h'; cases h')
        | cons t rest =>
          cases htok : isTokAnd t with
          | true =>
            have ht := (isTokAnd_iff t).mp htok; subst ht
            simp only [htok, ↓reduceIte] at h
            cases h1 : parseCmpFuel fuel rest with
            | error err => simp [h1] at h
            | ok p => simp only [h1] at h; exact ParseAndTail.cons (ihCmp rest p.1 p.2 h1) (ihAndT p.2 _ e rem h)
          | false =>
            simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseAndTail.nil (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokAnd_iff _).mpr rfl) (by simp [htok]))
      ,
      -- 7. parseCmpFuel
      fun ts e rem h => by
        unfold parseCmpFuel at h
        cases h1 : parseAddFuel fuel ts with
        | error err => simp [h1] at h
        | ok p => simp only [h1] at h; exact ParseCmp.mk (ihAdd ts p.1 p.2 h1) (ihCmpT p.2 p.1 e rem h),
      -- 8. parseCmpTailFuel
      fun ts l e rem h => by
        unfold parseCmpTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseCmpTail.nil (by intro _ _ h'; cases h')
        | cons t rest =>
          cases hop : cmpOpOfTok? t with
          | none =>
            simp only [hop, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseCmpTail.nil (by intro tk _ heq; injection heq with ht; subst ht; exact hop)
          | some op =>
            simp only [hop] at h
            cases h1 : parseAddFuel fuel rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ParseCmpTail.cons hop (ihAdd rest p.1 p.2 h1),
      -- 9. parseAddFuel
      fun ts e rem h => by
        unfold parseAddFuel at h
        cases h1 : parseMulFuel fuel ts with
        | error err => simp [h1] at h
        | ok p => simp only [h1] at h; exact ParseAdd.mk (ihMul ts p.1 p.2 h1) (ihAddT p.2 p.1 e rem h),
      -- 10. parseAddTailFuel
      fun ts l e rem h => by
        unfold parseAddTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseAddTail.nil (by intro _ _ h'; cases h')
        | cons t rest =>
          cases hop : addOpOfTok? t with
          | none =>
            simp only [hop, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseAddTail.nil (by intro tk _ heq; injection heq with ht; subst ht; exact hop)
          | some op =>
            simp only [hop] at h
            cases h1 : parseMulFuel fuel rest with
            | error err => simp [h1] at h
            | ok p => simp only [h1] at h; exact ParseAddTail.cons hop (ihMul rest p.1 p.2 h1) (ihAddT p.2 _ e rem h),
      -- 11. parseMulFuel
      fun ts e rem h => by
        unfold parseMulFuel at h
        cases h1 : parseUnaryFuel fuel ts with
        | error err => simp [h1] at h
        | ok p => simp only [h1] at h; exact ParseMul.mk (ihUn ts p.1 p.2 h1) (ihMulT p.2 p.1 e rem h),
      -- 12. parseMulTailFuel
      fun ts l e rem h => by
        unfold parseMulTailFuel at h
        cases ts with
        | nil =>
          injection h with hp; injection hp with he hr; subst he; subst hr
          exact ParseMulTail.nil (by intro _ _ h'; cases h')
        | cons t rest =>
          cases hop : mulOpOfTok? t with
          | none =>
            simp only [hop, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ParseMulTail.nil (by intro tk _ heq; injection heq with ht; subst ht; exact hop)
          | some op =>
            simp only [hop] at h
            cases h1 : parseUnaryFuel fuel rest with
            | error err => simp [h1] at h
            | ok p => simp only [h1] at h; exact ParseMulTail.cons hop (ihUn rest p.1 p.2 h1) (ihMulT p.2 _ e rem h),
      -- 13. parseUnaryFuel
      fun ts e rem h => by
        unfold parseUnaryFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases t with
          | minus =>
            cases h1 : parseUnaryFuel fuel rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ParseUnary.neg (ihUn rest p.1 p.2 h1)
          | bang =>
            cases h1 : parseUnaryFuel fuel rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ParseUnary.not (ihUn rest p.1 p.2 h1)
          | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
          | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
          | kwFalse | kwI64 | kwF32 | kwBool | ident _ | intLit _ | lparen | rparen
          | lbrace | rbrace | comma | colon | semi | arrow | implies | eqEq | bangEq
          | ltEq | gtEq | lt | gt | eq | andAnd | orOr | plus | star | slash
          | percent | amp | pipe | caret =>
            exact ParseUnary.atom (by intro _ h'; cases h') (by intro _ h'; cases h') (ihAt _ e rem h),
      -- 14. parseAtomFuel
      fun ts e rem h => by
        unfold parseAtomFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases t with
          | intLit n =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseAtom.intLit
          | kwTrue =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseAtom.litTrue
          | kwFalse =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseAtom.litFalse
          | lparen =>
            cases h1 : parseExprFuel fuel rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1] at h
              cases hp2 : p.2 with
              | nil => simp [hp2] at h
              | cons t2 ts1 =>
                simp only [hp2] at h
                cases htok : isTokRparen t2 with
                | false => simp [htok] at h
                | true =>
                  have ht := (isTokRparen_iff t2).mp htok; subst ht
                  simp only [htok, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ParseAtom.paren (hp2 ▸ ihExpr rest p.1 p.2 h1)
          | ident nm =>
            cases rest with
            | nil =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ParseAtom.var (by intro _ h'; cases h')
            | cons t2 rest2 =>
              cases htok : isTokLparen t2 with
              | true =>
                have ht := (isTokLparen_iff t2).mp htok; subst ht
                simp only [htok, ↓reduceIte] at h
                cases h1 : parseArgListFuel fuel rest2 with
                | error err => simp [h1] at h
                | ok p =>
                  simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  exact ParseAtom.call (ihAL rest2 p.1 p.2 h1)
              | false =>
                simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ParseAtom.var (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokLparen_iff _).mpr rfl) (by simp [htok]))
          | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
          | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwI64
          | kwF32 | kwBool | rparen | lbrace | rbrace | comma | colon | semi
          | arrow | implies | eqEq | bangEq | ltEq | gtEq | lt | gt | eq
          | andAnd | orOr | bang | plus | minus | star | slash | percent
          | amp | pipe | caret => (dsimp only at h; exact nomatch h)
      ,
      -- 15. parseArgListFuel
      fun ts a rem h => by
        unfold parseArgListFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases htok : isTokRparen t with
          | true =>
            have ht := (isTokRparen_iff t).mp htok; subst ht
            simp only [htok, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ParseArgList.empty
          | false =>
            simp only [htok, Bool.false_eq_true, ↓reduceIte] at h
            cases h1 : parseExprFuel fuel (t :: rest) with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1] at h
              cases h2 : parseArgTailFuel fuel p.2 with
              | error err => simp [h2] at h
              | ok q =>
                simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ParseArgList.nonEmpty
                  (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokRparen_iff _).mpr rfl) (by simp [htok]))
                  (ihExpr _ p.1 p.2 h1) (ihAT p.2 q.1 q.2 h2),
      -- 16. parseArgTailFuel
      fun ts a rem h => by
        unfold parseArgTailFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases htok : isTokRparen t with
          | true =>
            have ht := (isTokRparen_iff t).mp htok; subst ht
            simp only [htok, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ParseArgTail.close
          | false =>
            simp only [htok, Bool.false_eq_true, ↓reduceIte] at h
            cases htok2 : isTokComma t with
            | false => simp [htok2] at h
            | true =>
              have ht := (isTokComma_iff t).mp htok2; subst ht
              simp only [htok2, ↓reduceIte] at h
              cases h1 : parseExprFuel fuel rest with
              | error err => simp [h1] at h
              | ok p =>
                simp only [h1] at h
                cases h2 : parseArgTailFuel fuel p.2 with
                | error err => simp [h2] at h
                | ok q =>
                  simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ParseArgTail.more (ihExpr rest p.1 p.2 h1) (ihAT p.2 q.1 q.2 h2)
    ⟩

theorem parseExpr_sound (ts : List CoreTok) (e : CoreExpr) (rem : List CoreTok)
    (h : parseExpr ts = .ok (e, rem)) : ParseExpr ts e rem :=
  (parseExprAll_sound _).1 ts e rem h

-- ---- 5. Expression Completeness (Mutual Structural Induction on `ParseExpr`..`ParseArgTail`) ----

mutual
theorem parseExprFuel_complete : ∀ {ts e rem}, ParseExpr ts e rem →
    ∀ fuel, 16 * ts.length + 14 ≤ fuel → parseExprFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk ho ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseOr_len_lt ho
      simp only [parseExprFuel, parseOrFuel_complete ho f (by omega)]
      exact parseImpliesTailFuel_complete ht f (by omega)

theorem parseImpliesTailFuel_complete : ∀ {ts l e rem}, ParseImpliesTail ts l e rem →
    ∀ fuel, 16 * ts.length + 13 ≤ fuel → parseImpliesTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons he => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseImpliesTailFuel, parseExprFuel_complete he f (by omega)]
      rfl
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        cases t <;> first | exact absurd rfl (hne rest) | rfl

theorem parseOrFuel_complete : ∀ {ts e rem}, ParseOr ts e rem →
    ∀ fuel, 16 * ts.length + 12 ≤ fuel → parseOrFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk ha ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseAnd_len_lt ha
      simp only [parseOrFuel, parseAndFuel_complete ha f (by omega)]
      exact parseOrTailFuel_complete ht f (by omega)

theorem parseOrTailFuel_complete : ∀ {ts l e rem}, ParseOrTail ts l e rem →
    ∀ fuel, 16 * ts.length + 11 ≤ fuel → parseOrTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons ha ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseAnd_len_lt ha
      simp only [List.length_cons] at hf
      simp only [parseOrTailFuel, parseAndFuel_complete ha f (by omega)]
      exact parseOrTailFuel_complete ht f (by omega)
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        cases t <;> first | exact absurd rfl (hne rest) | rfl

theorem parseAndFuel_complete : ∀ {ts e rem}, ParseAnd ts e rem →
    ∀ fuel, 16 * ts.length + 10 ≤ fuel → parseAndFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk hc ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseCmp_len_lt hc
      simp only [parseAndFuel, parseCmpFuel_complete hc f (by omega)]
      exact parseAndTailFuel_complete ht f (by omega)

theorem parseAndTailFuel_complete : ∀ {ts l e rem}, ParseAndTail ts l e rem →
    ∀ fuel, 16 * ts.length + 9 ≤ fuel → parseAndTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons hc ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseCmp_len_lt hc
      simp only [List.length_cons] at hf
      simp only [parseAndTailFuel, parseCmpFuel_complete hc f (by omega)]
      exact parseAndTailFuel_complete ht f (by omega)
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        cases t <;> first | exact absurd rfl (hne rest) | rfl

theorem parseCmpFuel_complete : ∀ {ts e rem}, ParseCmp ts e rem →
    ∀ fuel, 16 * ts.length + 8 ≤ fuel → parseCmpFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk ha ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseAdd_len_lt ha
      simp only [parseCmpFuel, parseAddFuel_complete ha f (by omega)]
      exact parseCmpTailFuel_complete ht f (by omega)

theorem parseCmpTailFuel_complete : ∀ {ts l e rem}, ParseCmpTail ts l e rem →
    ∀ fuel, 16 * ts.length + 7 ≤ fuel → parseCmpTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons hop ha => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseCmpTailFuel, hop, parseAddFuel_complete ha f (by omega)]
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        simp only [parseCmpTailFuel, hne t rest rfl]

theorem parseAddFuel_complete : ∀ {ts e rem}, ParseAdd ts e rem →
    ∀ fuel, 16 * ts.length + 6 ≤ fuel → parseAddFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk hm ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseMul_len_lt hm
      simp only [parseAddFuel, parseMulFuel_complete hm f (by omega)]
      exact parseAddTailFuel_complete ht f (by omega)

theorem parseAddTailFuel_complete : ∀ {ts l e rem}, ParseAddTail ts l e rem →
    ∀ fuel, 16 * ts.length + 5 ≤ fuel → parseAddTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons hop hm ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseMul_len_lt hm
      simp only [List.length_cons] at hf
      simp only [parseAddTailFuel, hop, parseMulFuel_complete hm f (by omega)]
      exact parseAddTailFuel_complete ht f (by omega)
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        simp only [parseAddTailFuel, hne t rest rfl]

theorem parseMulFuel_complete : ∀ {ts e rem}, ParseMul ts e rem →
    ∀ fuel, 16 * ts.length + 4 ≤ fuel → parseMulFuel fuel ts = .ok (e, rem)
  | _, _, _, .mk hu ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseUnary_len_lt hu
      simp only [parseMulFuel, parseUnaryFuel_complete hu f (by omega)]
      exact parseMulTailFuel_complete ht f (by omega)

theorem parseMulTailFuel_complete : ∀ {ts l e rem}, ParseMulTail ts l e rem →
    ∀ fuel, 16 * ts.length + 3 ≤ fuel → parseMulTailFuel fuel ts l = .ok (e, rem)
  | _, _, _, _, .cons hop hu ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseUnary_len_lt hu
      simp only [List.length_cons] at hf
      simp only [parseMulTailFuel, hop, parseUnaryFuel_complete hu f (by omega)]
      exact parseMulTailFuel_complete ht f (by omega)
  | ts, _, _, _, .nil hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => rfl
      | cons t rest =>
        simp only [parseMulTailFuel, hne t rest rfl]

theorem parseUnaryFuel_complete : ∀ {ts e rem}, ParseUnary ts e rem →
    ∀ fuel, 16 * ts.length + 2 ≤ fuel → parseUnaryFuel fuel ts = .ok (e, rem)
  | _, _, _, .neg hu => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseUnaryFuel, parseUnaryFuel_complete hu f (by omega)]
  | _, _, _, .not hu => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseUnaryFuel, parseUnaryFuel_complete hu f (by omega)]
  | ts, _, _, .atom hnm hnb ha => fun fuel hf => by
    have ihA := parseAtomFuel_complete ha
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => cases ha
      | cons t rest =>
        cases t with
        | minus => exact absurd rfl (hnm rest)
        | bang => exact absurd rfl (hnb rest)
        | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
        | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
        | kwFalse | kwI64 | kwF32 | kwBool | ident _ | intLit _ | lparen | rparen
        | lbrace | rbrace | comma | colon | semi | arrow | implies | eqEq | bangEq
        | ltEq | gtEq | lt | gt | eq | andAnd | orOr | plus | star | slash
        | percent | amp | pipe | caret =>
          exact ihA f (by omega)

theorem parseAtomFuel_complete : ∀ {ts e rem}, ParseAtom ts e rem →
    ∀ fuel, 16 * ts.length + 1 ≤ fuel → parseAtomFuel fuel ts = .ok (e, rem)
  | _, _, _, .intLit => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | _, _, _, .litTrue => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | _, _, _, .litFalse => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | _, _, _, .paren he => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseAtomFuel, parseExprFuel_complete he f (by omega)]
      rfl
  | _, _, _, .call ha => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [parseAtomFuel, parseArgListFuel_complete ha f (by omega)]
      rfl
  | _, _, rem, .var hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases rem with
      | nil => rfl
      | cons t2 rest2 =>
        cases t2 <;> first | exact absurd rfl (hne rest2) | rfl

theorem parseArgListFuel_complete : ∀ {ts a rem}, ParseArgList ts a rem →
    ∀ fuel, 16 * ts.length + 16 ≤ fuel → parseArgListFuel fuel ts = .ok (a, rem)
  | _, _, _, .empty => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | ts, _, _, .nonEmpty hne he ht => fun fuel hf => by
    have ihE := parseExprFuel_complete he
    have ihT := parseArgTailFuel_complete ht
    have hlen := parseExpr_len_lt he
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => simp at hlen
      | cons t rest =>
        cases t <;> first
          | exact absurd rfl (hne rest)
          | (simp only [parseArgListFuel, ihE f (by omega), ihT f (by omega)]; rfl)

theorem parseArgTailFuel_complete : ∀ {ts a rem}, ParseArgTail ts a rem →
    ∀ fuel, 16 * ts.length + 15 ≤ fuel → parseArgTailFuel fuel ts = .ok (a, rem)
  | _, _, _, .close => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | _, _, _, .more he ht => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseExpr_len_lt he
      simp only [List.length_cons] at hf
      simp only [parseArgTailFuel, parseExprFuel_complete he f (by omega),
        parseArgTailFuel_complete ht f (by omega)]
      rfl
end

theorem parseExpr_complete {ts e rem} (h : ParseExpr ts e rem) :
    parseExpr ts = .ok (e, rem) :=
  parseExprFuel_complete h (16 * ts.length + 16) (by omega)

-- ---- 6. Statement Soundness & Completeness ----

theorem parseStmtAll_sound : ∀ (fuel : Nat),
    (∀ ts s rem, parseStmtFuel fuel ts = .ok (s, rem) → ParseStmt ts s rem) ∧
    (∀ ts ss rem, parseStmtsFuel fuel ts = .ok (ss, rem) → ParseStmts ts ss rem)
  | 0 => ⟨(fun _ _ _ h => by exact nomatch h), (fun _ _ _ h => by exact nomatch h)⟩
  | fuel + 1 =>
    let ih := parseStmtAll_sound fuel
    ⟨
      fun ts s rem h => by
        unfold parseStmtFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases t with
          | kwLet =>
            cases rest with
            | nil => cases h
            | cons tNm r0 =>
              cases r0 with
              | nil => cases h
              | cons tEq rest2 =>
                cases tNm with
                | ident nm =>
                  cases heq : isTokEq tEq with
                  | false => simp [heq] at h
                  | true =>
                    have hteq := (isTokEq_iff tEq).mp heq; subst hteq
                    simp only [heq, ↓reduceIte] at h
                    cases h1 : parseExpr rest2 with
                    | error err => simp [h1] at h
                    | ok p =>
                      simp only [h1] at h
                      cases hp2 : p.2 with
                      | nil => simp [hp2] at h
                      | cons tS ts1 =>
                        simp only [hp2] at h
                        cases hs : isTokSemi tS with
                        | false => simp [hs] at h
                        | true =>
                          have hts := (isTokSemi_iff tS).mp hs; subst hts
                          simp only [hs, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact ParseStmt.letBind (hp2 ▸ parseExpr_sound rest2 p.1 p.2 h1)
                | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
                | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
                | kwFalse | kwI64 | kwF32 | kwBool | intLit _ | lparen | rparen
                | lbrace | rbrace | comma | colon | semi | arrow | implies | eqEq
                | bangEq | ltEq | gtEq | lt | gt | eq | andAnd | orOr | bang
                | plus | minus | star | slash | percent | amp | pipe | caret => dsimp only at h; cases h
          | ident nm =>
            cases rest with
            | nil => cases h
            | cons tEq rest2 =>
              cases heq : isTokEq tEq with
              | false => simp [heq] at h
              | true =>
                have hteq := (isTokEq_iff tEq).mp heq; subst hteq
                simp only [heq, ↓reduceIte] at h
                cases h1 : parseExpr rest2 with
                | error err => simp [h1] at h
                | ok p =>
                  simp only [h1] at h
                  cases hp2 : p.2 with
                  | nil => simp [hp2] at h
                  | cons tS ts1 =>
                    simp only [hp2] at h
                    cases hs : isTokSemi tS with
                    | false => simp [hs] at h
                    | true =>
                      have hts := (isTokSemi_iff tS).mp hs; subst hts
                      simp only [hs, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ParseStmt.assign (hp2 ▸ parseExpr_sound rest2 p.1 p.2 h1)
          | kwReturn =>
            cases h1 : parseExpr rest with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1] at h
              cases hp2 : p.2 with
              | nil => simp [hp2] at h
              | cons tS ts1 =>
                simp only [hp2] at h
                cases hs : isTokSemi tS with
                | false => simp [hs] at h
                | true =>
                  have hts := (isTokSemi_iff tS).mp hs; subst hts
                  simp only [hs, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ParseStmt.ret (hp2 ▸ parseExpr_sound rest p.1 p.2 h1)
          | kwIf =>
            cases hc : parseExpr rest with
            | error err => simp [hc] at h
            | ok pc =>
              simp only [hc] at h
              cases hpc2 : pc.2 with
              | nil => simp [hpc2] at h
              | cons tLb ts1 =>
                simp only [hpc2] at h
                cases hlb : isTokLbrace tLb with
                | false => simp [hlb] at h
                | true =>
                  have htlb := (isTokLbrace_iff tLb).mp hlb; subst htlb
                  simp only [hlb, ↓reduceIte] at h
                  cases htb : parseStmtsFuel fuel ts1 with
                  | error err => simp [htb] at h
                  | ok ptb =>
                    simp only [htb] at h
                    cases hptb2 : ptb.2 with
                    | nil => simp [hptb2] at h
                    | cons tRb ts2 =>
                      simp only [hptb2] at h
                      cases hrb : isTokRbrace tRb with
                      | false => simp [hrb] at h
                      | true =>
                        have htrb := (isTokRbrace_iff tRb).mp hrb; subst htrb
                        simp only [hrb, ↓reduceIte] at h
                        cases ts2 with
                        | nil =>
                          simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact ParseStmt.ifOnly (hpc2 ▸ parseExpr_sound rest pc.1 pc.2 hc)
                            (hptb2 ▸ ih.2 ts1 ptb.1 ptb.2 htb) (by intro _ h'; cases h')
                        | cons tEl r3 =>
                          cases hel : isTokElse tEl with
                          | true =>
                            have htel := (isTokElse_iff tEl).mp hel; subst htel
                            simp only [hel, ↓reduceIte] at h
                            cases r3 with
                            | nil => cases h
                            | cons tLb2 ts3 =>
                              cases hlb2 : isTokLbrace tLb2 with
                              | false => simp [hlb2] at h
                              | true =>
                                have htlb2 := (isTokLbrace_iff tLb2).mp hlb2; subst htlb2
                                simp only [hlb2, ↓reduceIte] at h
                                cases heb : parseStmtsFuel fuel ts3 with
                                | error err => simp [heb] at h
                                | ok peb =>
                                  simp only [heb] at h
                                  cases hpeb2 : peb.2 with
                                  | nil => simp [hpeb2] at h
                                  | cons tRb2 ts4 =>
                                    simp only [hpeb2] at h
                                    cases hrb2 : isTokRbrace tRb2 with
                                    | false => simp [hrb2] at h
                                    | true =>
                                      have htrb2 := (isTokRbrace_iff tRb2).mp hrb2; subst htrb2
                                      simp only [hrb2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨rfl, rfl⟩
                                      exact ParseStmt.ifElse (hpc2 ▸ parseExpr_sound rest pc.1 pc.2 hc)
                                        (hptb2 ▸ ih.2 ts1 ptb.1 ptb.2 htb)
                                        (hpeb2 ▸ ih.2 ts3 peb.1 peb.2 heb)
                          | false =>
                            simp only [hel, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            exact ParseStmt.ifOnly (hpc2 ▸ parseExpr_sound rest pc.1 pc.2 hc)
                              (hptb2 ▸ ih.2 ts1 ptb.1 ptb.2 htb)
                              (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokElse_iff _).mpr rfl) (by simp [hel]))
          | kwWhile =>
            cases hc : parseExpr rest with
            | error err => simp [hc] at h
            | ok pc =>
              simp only [hc] at h
              cases hpc2 : pc.2 with
              | nil => simp [hpc2] at h
              | cons tNext ts1 =>
                simp only [hpc2] at h
                cases hinv : isTokInvariant tNext with
                | true =>
                  have htinv := (isTokInvariant_iff tNext).mp hinv; subst htinv
                  simp only [hinv, ↓reduceIte] at h
                  cases hi : parseExpr ts1 with
                  | error err => simp [hi] at h
                  | ok pi =>
                    simp only [hi] at h
                    cases hpi2 : pi.2 with
                    | nil => simp [hpi2] at h
                    | cons tLb ts2 =>
                      simp only [hpi2] at h
                      cases hlb : isTokLbrace tLb with
                      | false => simp [hlb] at h
                      | true =>
                        have htlb := (isTokLbrace_iff tLb).mp hlb; subst htlb
                        simp only [hlb, ↓reduceIte] at h
                        cases hb : parseStmtsFuel fuel ts2 with
                        | error err => simp [hb] at h
                        | ok pb =>
                          simp only [hb] at h
                          cases hpb2 : pb.2 with
                          | nil => simp [hpb2] at h
                          | cons tRb ts3 =>
                            simp only [hpb2] at h
                            cases hrb : isTokRbrace tRb with
                            | false => simp [hrb] at h
                            | true =>
                              have htrb := (isTokRbrace_iff tRb).mp hrb; subst htrb
                              simp only [hrb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl⟩
                              exact ParseStmt.whileInv (hpc2 ▸ parseExpr_sound rest pc.1 pc.2 hc)
                                (hpi2 ▸ parseExpr_sound ts1 pi.1 pi.2 hi)
                                (hpb2 ▸ ih.2 ts2 pb.1 pb.2 hb)
                | false =>
                  simp only [hinv, Bool.false_eq_true, ↓reduceIte] at h
                  cases hlb : isTokLbrace tNext with
                  | false => simp [hlb] at h
                  | true =>
                    have htlb := (isTokLbrace_iff tNext).mp hlb; subst htlb
                    simp only [hlb, ↓reduceIte] at h
                    cases hb : parseStmtsFuel fuel ts1 with
                    | error err => simp [hb] at h
                    | ok pb =>
                      simp only [hb] at h
                      cases hpb2 : pb.2 with
                      | nil => simp [hpb2] at h
                      | cons tRb ts2 =>
                        simp only [hpb2] at h
                        cases hrb : isTokRbrace tRb with
                        | false => simp [hrb] at h
                        | true =>
                          have htrb := (isTokRbrace_iff tRb).mp hrb; subst htrb
                          simp only [hrb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact ParseStmt.whilePlain (hpc2 ▸ parseExpr_sound rest pc.1 pc.2 hc)
                            (hpb2 ▸ ih.2 ts1 pb.1 pb.2 hb)
          | kwPub | kwFn | kwField | kwFiber | kwElse | kwRequires | kwEnsures
          | kwDecreases | kwInvariant | kwTrue | kwFalse | kwI64 | kwF32 | kwBool
          | intLit _ | lparen | rparen | lbrace | rbrace | comma | colon | semi
          | arrow | implies | eqEq | bangEq | ltEq | gtEq | lt | gt | eq
          | andAnd | orOr | bang | plus | minus | star | slash | percent
          | amp | pipe | caret => (dsimp only at h; exact nomatch h)
      ,
      fun ts ss rem h => by
        unfold parseStmtsFuel at h
        cases ts with
        | nil => cases h
        | cons t rest =>
          cases hrb : isTokRbrace t with
          | true =>
            have htrb := (isTokRbrace_iff t).mp hrb; subst htrb
            simp only [hrb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ParseStmts.nil
          | false =>
            simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h
            cases h1 : parseStmtFuel fuel (t :: rest) with
            | error err => simp [h1] at h
            | ok p =>
              simp only [h1] at h
              cases h2 : parseStmtsFuel fuel p.2 with
              | error err => simp [h2] at h
              | ok q =>
                simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ParseStmts.cons
                  (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokRbrace_iff _).mpr rfl) (by simp [hrb]))
                  (ih.1 _ p.1 p.2 h1) (ih.2 p.2 q.1 q.2 h2)
    ⟩

mutual
theorem parseStmtFuel_complete : ∀ {ts s rem}, ParseStmt ts s rem →
    ∀ fuel, 2 * ts.length + 1 ≤ fuel → parseStmtFuel fuel ts = .ok (s, rem)
  | _, _, _, .letBind he => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f => simp only [parseStmtFuel, parseExpr_complete he]; rfl
  | _, _, _, .assign he => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f => simp only [parseStmtFuel, parseExpr_complete he]; rfl
  | _, _, _, .ret he => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f => simp only [parseStmtFuel, parseExpr_complete he]; rfl
  | _, _, _, .ifElse hc htb heb => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h1 := parseExpr_len_lt hc
      have h2 := parseStmts_len_le htb
      simp only [List.length_cons] at h1 h2 hf
      simp only [parseStmtFuel, parseExpr_complete hc,
        parseStmtsFuel_complete htb f (by omega), parseStmtsFuel_complete heb f (by omega)]
      rfl
  | _, _, rem, .ifOnly hc htb hne => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h1 := parseExpr_len_lt hc
      simp only [List.length_cons] at h1 hf
      simp only [parseStmtFuel, parseExpr_complete hc, parseStmtsFuel_complete htb f (by omega)]
      cases rem with
      | nil => rfl
      | cons tEl r3 =>
        cases tEl <;> first | exact absurd rfl (hne r3) | rfl
  | _, _, _, .whileInv hc hi hb => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h1 := parseExpr_len_lt hc
      have h2 := parseExpr_len_lt hi
      simp only [List.length_cons] at h1 h2 hf
      simp only [parseStmtFuel, parseExpr_complete hc, parseExpr_complete hi,
        parseStmtsFuel_complete hb f (by omega)]
      rfl
  | _, _, _, .whilePlain hc hb => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h1 := parseExpr_len_lt hc
      simp only [List.length_cons] at h1 hf
      simp only [parseStmtFuel, parseExpr_complete hc, parseStmtsFuel_complete hb f (by omega)]
      rfl

theorem parseStmtsFuel_complete : ∀ {ts ss rem}, ParseStmts ts ss rem →
    ∀ fuel, 2 * ts.length + 2 ≤ fuel → parseStmtsFuel fuel ts = .ok (ss, rem)
  | _, _, _, .nil => fun fuel hf => by cases fuel with | zero => omega | succ _ => rfl
  | ts, _, _, .cons hne hs hss => fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f =>
      cases ts with
      | nil => have h := parseStmt_len_lt hs; simp at h
      | cons t rest =>
        have h1 := parseStmt_len_lt hs
        cases t <;> first
          | exact absurd rfl (hne rest)
          | (simp only [parseStmtsFuel, parseStmtFuel_complete hs f (by omega),
               parseStmtsFuel_complete hss f (by omega)]; rfl)
end

-- ---- 7. Function Declarations & Top-Level Program Soundness & Completeness ----

private theorem parseParamTail_sound : ∀ ts ps rem, parseParamTail ts = .ok (ps, rem) → ParseParamTail ts ps rem
  | [], _, _, h => by cases h
  | t :: rest, ps, rem, h => by
    unfold parseParamTail at h
    cases hrp : isTokRparen t with
    | true =>
      have htrp := (isTokRparen_iff t).mp hrp; subst htrp
      simp only [hrp, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ParseParamTail.close
    | false =>
      simp only [hrp, Bool.false_eq_true, ↓reduceIte] at h
      cases hcm : isTokComma t with
      | false => simp [hcm] at h
      | true =>
        have htcm := (isTokComma_iff t).mp hcm; subst htcm
        simp only [hcm, ↓reduceIte] at h
        cases rest with
        | nil => cases h
        | cons tNm r1 =>
          cases r1 with
          | nil => cases h
          | cons tCol r2 =>
            cases r2 with
            | nil => cases h
            | cons tTy rest2 =>
              cases tNm with
              | ident nm =>
                cases hcol : isTokColon tCol with
                | false => simp [hcol] at h
                | true =>
                  have htcol := (isTokColon_iff tCol).mp hcol; subst htcol
                  simp only [hcol, ↓reduceIte] at h
                  cases hty : tyOfTok? tTy with
                  | none => simp [hty] at h
                  | some ty =>
                    simp only [hty] at h
                    cases h1 : parseParamTail rest2 with
                    | error e => simp [h1] at h
                    | ok p =>
                      simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ParseParamTail.more hty (parseParamTail_sound rest2 p.1 p.2 h1)
              | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
              | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
              | kwFalse | kwI64 | kwF32 | kwBool | intLit _ | lparen | rparen
              | lbrace | rbrace | comma | colon | semi | arrow | implies | eqEq
              | bangEq | ltEq | gtEq | lt | gt | eq | andAnd | orOr | bang
              | plus | minus | star | slash | percent | amp | pipe | caret => dsimp only at h; cases h

private theorem parseParamTail_complete {ts ps rem} (h : ParseParamTail ts ps rem) :
    parseParamTail ts = .ok (ps, rem) := by
  induction h with
  | close => unfold parseParamTail; rfl
  | more hty _ ih => simp only [parseParamTail, hty, ih]; rfl

private theorem parseParams_sound (ts : List CoreTok) (ps : List CoreParam) (rem : List CoreTok)
    (h : parseParams ts = .ok (ps, rem)) : ParseParams ts ps rem := by
  unfold parseParams at h
  cases ts with
  | nil => cases h
  | cons t rest =>
    cases t with
    | rparen => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseParams.empty
    | ident nm =>
      cases rest with
      | nil => cases h
      | cons tCol r1 =>
        cases r1 with
        | nil => cases h
        | cons tTy rest2 =>
          cases hcol : isTokColon tCol with
          | false => simp [hcol] at h
          | true =>
            have htcol := (isTokColon_iff tCol).mp hcol; subst htcol
            simp only [hcol, ↓reduceIte] at h
            cases hty : tyOfTok? tTy with
            | none => simp [hty] at h
            | some ty =>
              simp only [hty] at h
              cases h1 : parseParamTail rest2 with
              | error e => simp [h1] at h
              | ok p =>
                simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ParseParams.nonEmpty hty (parseParamTail_sound rest2 p.1 p.2 h1)
    | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
    | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
    | kwFalse | kwI64 | kwF32 | kwBool | intLit _ | lparen | lbrace | rbrace
    | comma | colon | semi | arrow | implies | eqEq | bangEq | ltEq | gtEq
    | lt | gt | eq | andAnd | orOr | bang | plus | minus | star | slash
    | percent | amp | pipe | caret => dsimp only at h; cases h

private theorem parseParams_complete {ts ps rem} (h : ParseParams ts ps rem) :
    parseParams ts = .ok (ps, rem) := by
  cases h with
  | empty => rfl
  | nonEmpty hty ht => simp only [parseParams, hty, parseParamTail_complete ht]; rfl

private theorem parseOptReq_sound (ts : List CoreTok) (o : Option CoreExpr) (rem : List CoreTok)
    (h : parseOptReq ts = .ok (o, rem)) : ParseOptReq ts o rem := by
  unfold parseOptReq at h
  cases ts with
  | nil => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptReq.none (by intro _ h'; cases h')
  | cons t rest =>
    cases htok : isTokRequires t with
    | true =>
      have ht := (isTokRequires_iff t).mp htok; subst ht
      simp only [htok, ↓reduceIte] at h
      cases h1 : parseExpr rest with
      | error e => simp [h1] at h
      | ok p => simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptReq.some (parseExpr_sound rest p.1 p.2 h1)
    | false =>
      simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ParseOptReq.none (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokRequires_iff _).mpr rfl) (by simp [htok]))

private theorem parseOptReq_complete {ts o rem} (h : ParseOptReq ts o rem) : parseOptReq ts = .ok (o, rem) := by
  cases h with
  | some he => simp only [parseOptReq, parseExpr_complete he]; rfl
  | none hne =>
    cases ts with
    | nil => rfl
    | cons t rest => cases t <;> first | exact absurd rfl (hne rest) | rfl

private theorem parseOptEns_sound (ts : List CoreTok) (o : Option CoreExpr) (rem : List CoreTok)
    (h : parseOptEns ts = .ok (o, rem)) : ParseOptEns ts o rem := by
  unfold parseOptEns at h
  cases ts with
  | nil => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptEns.none (by intro _ h'; cases h')
  | cons t rest =>
    cases htok : isTokEnsures t with
    | true =>
      have ht := (isTokEnsures_iff t).mp htok; subst ht
      simp only [htok, ↓reduceIte] at h
      cases h1 : parseExpr rest with
      | error e => simp [h1] at h
      | ok p => simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptEns.some (parseExpr_sound rest p.1 p.2 h1)
    | false =>
      simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ParseOptEns.none (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokEnsures_iff _).mpr rfl) (by simp [htok]))

private theorem parseOptEns_complete {ts o rem} (h : ParseOptEns ts o rem) : parseOptEns ts = .ok (o, rem) := by
  cases h with
  | some he => simp only [parseOptEns, parseExpr_complete he]; rfl
  | none hne =>
    cases ts with
    | nil => rfl
    | cons t rest => cases t <;> first | exact absurd rfl (hne rest) | rfl

private theorem parseOptDec_sound (ts : List CoreTok) (o : Option CoreExpr) (rem : List CoreTok)
    (h : parseOptDec ts = .ok (o, rem)) : ParseOptDec ts o rem := by
  unfold parseOptDec at h
  cases ts with
  | nil => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptDec.none (by intro _ h'; cases h')
  | cons t rest =>
    cases htok : isTokDecreases t with
    | true =>
      have ht := (isTokDecreases_iff t).mp htok; subst ht
      simp only [htok, ↓reduceIte] at h
      cases h1 : parseExpr rest with
      | error e => simp [h1] at h
      | ok p => simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ParseOptDec.some (parseExpr_sound rest p.1 p.2 h1)
    | false =>
      simp only [htok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ParseOptDec.none (by intro _ h'; injection h' with ht; subst ht; exact absurd ((isTokDecreases_iff _).mpr rfl) (by simp [htok]))

private theorem parseOptDec_complete {ts o rem} (h : ParseOptDec ts o rem) : parseOptDec ts = .ok (o, rem) := by
  cases h with
  | some he => simp only [parseOptDec, parseExpr_complete he]; rfl
  | none hne =>
    cases ts with
    | nil => rfl
    | cons t rest => cases t <;> first | exact absurd rfl (hne rest) | rfl

private theorem parseFnPrefix_sound (ts : List CoreTok) (p : Bool) (k : FnKind) (rem : List CoreTok)
    (h : parseFnPrefix ts = .ok (p, k, rem)) : ParseFnPrefix ts p k rem := by
  unfold parseFnPrefix at h
  cases ts with
  | nil => cases h
  | cons t0 r0 =>
    cases t0 with
    | kwPub =>
      cases r0 with
      | nil => cases h
      | cons t1 r1 =>
        cases t1 with
        | kwFn =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.pubReg
        | kwField =>
          cases r1 with
          | nil => cases h
          | cons t2 r2 =>
            cases t2 <;> first
              | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.pubField)
              | exact nomatch h
        | kwFiber =>
          cases r1 with
          | nil => cases h
          | cons t2 r2 =>
            cases t2 <;> first
              | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.pubFiber)
              | exact nomatch h
        | kwPub | kwLet | kwIf | kwElse | kwWhile | kwReturn | kwRequires | kwEnsures
        | kwDecreases | kwInvariant | kwTrue | kwFalse | kwI64 | kwF32 | kwBool
        | ident _ | intLit _ | lparen | rparen | lbrace | rbrace | comma | colon
        | semi | arrow | implies | eqEq | bangEq | ltEq | gtEq | lt | gt | eq
        | andAnd | orOr | bang | plus | minus | star | slash | percent | amp
        | pipe | caret => cases h
    | kwFn =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.privReg
    | kwField =>
      cases r0 with
      | nil => cases h
      | cons t1 r1 =>
        cases t1 <;> first
          | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.privField)
          | exact nomatch h
    | kwFiber =>
      cases r0 with
      | nil => cases h
      | cons t1 r1 =>
        cases t1 <;> first
          | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ParseFnPrefix.privFiber)
          | exact nomatch h
    | kwLet | kwIf | kwElse | kwWhile | kwReturn | kwRequires | kwEnsures
    | kwDecreases | kwInvariant | kwTrue | kwFalse | kwI64 | kwF32 | kwBool
    | ident _ | intLit _ | lparen | rparen | lbrace | rbrace | comma | colon
    | semi | arrow | implies | eqEq | bangEq | ltEq | gtEq | lt | gt | eq
    | andAnd | orOr | bang | plus | minus | star | slash | percent | amp
    | pipe | caret => cases h

private theorem parseFnPrefix_complete {ts p k rem} (h : ParseFnPrefix ts p k rem) :
    parseFnPrefix ts = .ok (p, k, rem) := by
  cases h <;> rfl

private theorem parseFn_sound (ts : List CoreTok) (f : CoreFnDecl) (rem : List CoreTok)
    (h : parseFn ts = .ok (f, rem)) : ParseFn ts f rem := by
  unfold parseFn at h
  cases hp : parseFnPrefix ts with
  | error e => simp [hp] at h
  | ok pre =>
    simp only [hp] at h
    cases hr0 : pre.2.2 with
    | nil => simp [hr0] at h
    | cons tNm r1 =>
      cases r1 with
      | nil => simp [hr0] at h
      | cons tLp ts0 =>
        simp only [hr0] at h
        cases tNm with
        | ident nm =>
          cases hlp : isTokLparen tLp with
          | false => simp [hlp] at h
          | true =>
            have htlp := (isTokLparen_iff tLp).mp hlp; subst htlp
            simp only [hlp, ↓reduceIte] at h
            cases hpa : parseParams ts0 with
            | error e => simp [hpa] at h
            | ok pa =>
              simp only [hpa] at h
              cases hpa2 : pa.2 with
              | nil => simp [hpa2] at h
              | cons tArr r2 =>
                cases r2 with
                | nil => simp [hpa2] at h
                | cons tRet ts1 =>
                  simp only [hpa2] at h
                  cases harr : isTokArrow tArr with
                  | false => simp [harr] at h
                  | true =>
                    have htarr := (isTokArrow_iff tArr).mp harr; subst htarr
                    simp only [harr, ↓reduceIte] at h
                    cases hrt : tyOfTok? tRet with
                    | none => simp [hrt] at h
                    | some retTy =>
                      simp only [hrt] at h
                      cases hreq : parseOptReq ts1 with
                      | error e => simp [hreq] at h
                      | ok rq =>
                        simp only [hreq] at h
                        cases hens : parseOptEns rq.2 with
                        | error e => simp [hens] at h
                        | ok en =>
                          simp only [hens] at h
                          cases hdec : parseOptDec en.2 with
                          | error e => simp [hdec] at h
                          | ok dc =>
                            simp only [hdec] at h
                            cases hdc2 : dc.2 with
                            | nil => simp [hdc2] at h
                            | cons tLb ts4 =>
                              simp only [hdc2] at h
                              cases hlb : isTokLbrace tLb with
                              | false => simp [hlb] at h
                              | true =>
                                have htlb := (isTokLbrace_iff tLb).mp hlb; subst htlb
                                simp only [hlb, ↓reduceIte] at h
                                cases hb : parseStmts ts4 with
                                | error e => simp [hb] at h
                                | ok bd =>
                                  simp only [hb] at h
                                  cases hbd2 : bd.2 with
                                  | nil => simp [hbd2] at h
                                  | cons tRb ts5 =>
                                    simp only [hbd2] at h
                                    cases hrb : isTokRbrace tRb with
                                    | false => simp [hrb] at h
                                    | true =>
                                      have htrb := (isTokRbrace_iff tRb).mp hrb; subst htrb
                                      simp only [hrb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨rfl, rfl⟩
                                      exact ParseFn.mk
                                        (hr0 ▸ parseFnPrefix_sound ts pre.1 pre.2.1 pre.2.2 hp)
                                        (hpa2 ▸ parseParams_sound ts0 pa.1 pa.2 hpa)
                                        hrt
                                        (parseOptReq_sound ts1 rq.1 rq.2 hreq)
                                        (parseOptEns_sound rq.2 en.1 en.2 hens)
                                        (hdc2 ▸ parseOptDec_sound en.2 dc.1 dc.2 hdec)
                                        (hbd2 ▸ (parseStmtAll_sound _).2 ts4 bd.1 bd.2 hb)
        | kwPub | kwFn | kwField | kwFiber | kwLet | kwIf | kwElse | kwWhile
        | kwReturn | kwRequires | kwEnsures | kwDecreases | kwInvariant | kwTrue
        | kwFalse | kwI64 | kwF32 | kwBool | intLit _ | lparen | rparen
        | lbrace | rbrace | comma | colon | semi | arrow | implies | eqEq
        | bangEq | ltEq | gtEq | lt | gt | eq | andAnd | orOr | bang
        | plus | minus | star | slash | percent | amp | pipe | caret => dsimp only at h; cases h

private theorem parseFn_complete {ts f rem} (h : ParseFn ts f rem) :
    parseFn ts = .ok (f, rem) := by
  cases h with
  | mk hp hpa hrt hreq hens hdec hb =>
    simp only [parseFn, parseFnPrefix_complete hp, parseParams_complete hpa, hrt,
      parseOptReq_complete hreq, parseOptEns_complete hens, parseOptDec_complete hdec, parseStmts]
    rw [parseStmtsFuel_complete hb _ (by omega)]
    rfl

private theorem parseFnListFuel_sound : ∀ fuel ts fs,
    parseFnListFuel fuel ts = .ok fs → ParseFnList ts fs
  | _, [], fs, h => by unfold parseFnListFuel at h; injection h with hf; subst hf; exact ParseFnList.nil
  | 0, _ :: _, _, h => by cases h
  | fuel + 1, t :: rest, fs, h => by
    unfold parseFnListFuel at h
    cases hf : parseFn (t :: rest) with
    | error e => simp [hf] at h
    | ok p =>
      simp only [hf] at h
      cases hfl : parseFnListFuel fuel p.2 with
      | error e => simp [hfl] at h
      | ok fs' =>
        simp only [hfl, Except.ok.injEq] at h; subst h
        exact ParseFnList.cons (parseFn_sound _ p.1 p.2 hf) (parseFnListFuel_sound fuel p.2 fs' hfl)

private theorem parseFnListFuel_complete {ts fs} (h : ParseFnList ts fs) :
    ∀ fuel, ts.length < fuel → parseFnListFuel fuel ts = .ok fs := by
  induction h with
  | nil => intro fuel _; cases fuel <;> rfl
  | @cons ts0 f rest0 fs' hf _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hlen := parseFn_len_lt hf
      cases ts0 with
      | nil => simp at hlen
      | cons t rest =>
        simp only [parseFnListFuel, parseFn_complete hf, ih f (by omega)]

theorem parseCoreToks_sound (toks : List CoreTok) (ast : WrelaCore)
    (h : parseCoreToks toks = .ok ast) : ParseRel toks ast := by
  unfold parseCoreToks at h
  cases hfl : parseFnListFuel (toks.length + 1) toks with
  | error e => simp [hfl] at h
  | ok fs =>
    simp only [hfl, Except.ok.injEq] at h; subst h
    exact parseFnListFuel_sound _ toks fs hfl

theorem parseCoreToks_complete (toks : List CoreTok) (ast : WrelaCore)
    (h : ParseRel toks ast) : parseCoreToks toks = .ok ast := by
  cases ast with
  | mk fs =>
    unfold parseCoreToks
    rw [parseFnListFuel_complete h (toks.length + 1) (Nat.lt_succ_self _)]

-- ---- 8. Top-Level Pure-Kernel `VerifiedGrammar` Witness Over Production `CoreParser` ----

/-- Pure-Kernel `VerifiedGrammar` instantiation directly over production `CoreParser.runtimeGrammarImpl`! -/
theorem verifiedGrammarWitness : VerifiedGrammar runtimeGrammarImpl := {
  lexSound := lexCore_sound
  lexComplete := lexCore_complete
  parseSound := parseCoreToks_sound
  parseComplete := parseCoreToks_complete
  parseSourceComp := fun _ => rfl
  obsExact := fun _ => rfl
  obsDet := fun _ => rfl
}

end Wrela.Proof.Grammar
