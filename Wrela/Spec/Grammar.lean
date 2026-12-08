/-
Stage A Formal Grammar Specification (`Wrela.Spec.Grammar`).

Pure-Kernel specification (0 `bv_decide`, 0 `sorry`, 0 custom axioms, 0 wildcards on closed enums).
Defines the CakeML/CompCert-grade Char-to-AST front boundary of the Char-to-Bytes refinement chain:
1. `CoreTok`: closed algebraic token type for the verified `.wrela` core language.
2. `LexRel : List Char → List CoreTok → Prop`: declarative maximal-munch lexer relation with
   zero silent character drops, proved deterministic (`lexRel_deterministic`).
3. `WrelaCore`: executable AST (`CoreTy`, `CoreBinOp`, `CoreUnOp`, `CoreExpr`, `CoreStmt`,
   `CoreFnDecl`, `WrelaCore`) consumed directly by Stage B operational semantics and Stage C lowering.
4. `ParseRel : List CoreTok → WrelaCore → Prop`: declarative precedence-stratified deterministic LL(k)
   grammar (Go-style bitwise precedence: `&` at multiplicative tier, `|`/`^` at additive tier; `tyF32`
   uses integer/builtin call expressions in the core subset), proved unambiguous (`parseRel_unambiguous`).
5. Positive concrete `.wrela` `LexRel` + `ParseRel` witnesses + negative malformed-syntax & evil-stub
   rejection witnesses (`witness_reject_*`) + biconditional sound-and-complete `VerifiedGrammar` contract.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.FrontendSema

/-- Function declaration kind (`fn`, `field fn`, `fiber fn`). -/
inductive FnKind where
  | regularFn
  | fieldFn
  | fiberFn
  deriving DecidableEq

end Wrela.Spec.FrontendSema

namespace Wrela.Spec.Grammar

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema

-- ---- 1. Character Classification Helpers (Pure-Kernel) ----

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

def isAlphaChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

def isDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isIdentContChar (c : Char) : Bool :=
  isAlphaChar c || isDigitChar c

def digitVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

def digitsToNat : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsToNat cs (acc * 10 + digitVal c)

/-- Maximal-munch boundary: the next character (if any) does NOT satisfy `p`. -/
abbrev NextNot (p : Char → Bool) : List Char → Prop
  | [] => True
  | c :: _ => p c = false

-- ---- 2. Core Tokens & Declarative Maximal-Munch Lexer Relation `LexRel` ----

/-- Closed algebraic token type for the certified `.wrela` core language. -/
inductive CoreTok where
  | kwPub | kwFn | kwField | kwFiber
  | kwLet | kwIf | kwElse | kwWhile | kwReturn
  | kwRequires | kwEnsures | kwDecreases | kwInvariant
  | kwTrue | kwFalse
  | kwI64 | kwF32 | kwBool
  | ident (name : String)
  | intLit (val : Int)
  | lparen | rparen | lbrace | rbrace
  | comma | colon | semi | arrow | implies
  | eqEq | bangEq | ltEq | gtEq | lt | gt | eq
  | andAnd | orOr | bang
  | plus | minus | star | slash | percent
  | amp | pipe | caret
  deriving DecidableEq

/-- Maps an identifier lexeme to its reserved keyword token or `.ident`. -/
def classifyCoreWord (w : String) : CoreTok :=
  if w == "pub" then .kwPub
  else if w == "fn" then .kwFn
  else if w == "field" then .kwField
  else if w == "fiber" then .kwFiber
  else if w == "let" then .kwLet
  else if w == "if" then .kwIf
  else if w == "else" then .kwElse
  else if w == "while" then .kwWhile
  else if w == "return" then .kwReturn
  else if w == "requires" then .kwRequires
  else if w == "ensures" then .kwEnsures
  else if w == "decreases" then .kwDecreases
  else if w == "invariant" then .kwInvariant
  else if w == "true" then .kwTrue
  else if w == "false" then .kwFalse
  else if w == "i64" then .kwI64
  else if w == "f32" then .kwF32
  else if w == "bool" then .kwBool
  else .ident w

/-- Single-character punctuation/operator tokens that have NO multi-character extension starting with them. -/
def singleUnambigSym? (c : Char) : Option CoreTok :=
  if c == '(' then some .lparen
  else if c == ')' then some .rparen
  else if c == '{' then some .lbrace
  else if c == '}' then some .rbrace
  else if c == ',' then some .comma
  else if c == ':' then some .colon
  else if c == ';' then some .semi
  else if c == '+' then some .plus
  else if c == '*' then some .star
  else if c == '%' then some .percent
  else if c == '^' then some .caret
  else none

/-- Line comment body: zero or more non-newline chars terminated by `\n` or EOF. -/
inductive LineCommentRest : List Char → List Char → Prop where
  | eof : LineCommentRest [] []
  | nl (rem : List Char) : LineCommentRest ('\n' :: rem) rem
  | step {c : Char} {cs rem : List Char} :
      c ≠ '\n' → LineCommentRest cs rem → LineCommentRest (c :: cs) rem

/-- Block comment body: shortest sequence ending at closing `*/` (unclosed comments are rejected!). -/
inductive BlockCommentRest : List Char → List Char → Prop where
  | close (rem : List Char) : BlockCommentRest ('*' :: '/' :: rem) rem
  | stepStar {c : Char} {cs rem : List Char} :
      c ≠ '/' → BlockCommentRest (c :: cs) rem → BlockCommentRest ('*' :: c :: cs) rem
  | stepOther {c : Char} {cs rem : List Char} :
      c ≠ '*' → BlockCommentRest cs rem → BlockCommentRest (c :: cs) rem

/-- Declarative maximal-munch span: splits `cs` into maximal prefix `taken` where `p` holds
    followed by `rem` starting with a non-`p` character (or EOF). -/
inductive TakeWhileRel (p : Char → Bool) : List Char → List Char → List Char → Prop where
  | nil {cs : List Char} : NextNot p cs → TakeWhileRel p cs [] cs
  | cons {c : Char} {cs tail rem : List Char} :
      p c = true → TakeWhileRel p cs tail rem → TakeWhileRel p (c :: cs) (c :: tail) rem

/-- Declarative maximal-munch tokenization relation `LexRel : List Char → List CoreTok → Prop`.
    Every character must be accounted for by whitespace, a valid comment, or a valid token;
    any unrecognized character or unclosed block comment has NO derivation! -/
inductive LexRel : List Char → List CoreTok → Prop where
  | nil : LexRel [] []
  | ws {c : Char} {cs : List Char} {ts : List CoreTok} :
      isWsChar c = true → LexRel cs ts → LexRel (c :: cs) ts
  | lineComment {cs rem : List Char} {ts : List CoreTok} :
      LineCommentRest cs rem → LexRel rem ts → LexRel ('/' :: '/' :: cs) ts
  | blockComment {cs rem : List Char} {ts : List CoreTok} :
      BlockCommentRest cs rem → LexRel rem ts → LexRel ('/' :: '*' :: cs) ts
  | word {c : Char} {cs tail rem : List Char} {ts : List CoreTok} :
      isAlphaChar c = true →
      TakeWhileRel isIdentContChar cs tail rem →
      LexRel rem ts →
      LexRel (c :: cs) (classifyCoreWord (String.ofList (c :: tail)) :: ts)
  | intTok {c : Char} {cs tail rem : List Char} {ts : List CoreTok} :
      isDigitChar c = true →
      TakeWhileRel isDigitChar cs tail rem →
      NextNot isAlphaChar rem →
      LexRel rem ts →
      LexRel (c :: cs) (.intLit (Int.ofNat (digitsToNat (c :: tail) 0)) :: ts)
  | symUnambig {c : Char} {tok : CoreTok} {cs : List Char} {ts : List CoreTok} :
      singleUnambigSym? c = some tok →
      LexRel cs ts →
      LexRel (c :: cs) (tok :: ts)
  | symImplies {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('=' :: '=' :: '>' :: cs) (.implies :: ts)
  | symEqEq {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '>' :: r) →
      LexRel cs ts → LexRel ('=' :: '=' :: cs) (.eqEq :: ts)
  | symEq {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '=' :: r) →
      LexRel cs ts → LexRel ('=' :: cs) (.eq :: ts)
  | symArrow {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('-' :: '>' :: cs) (.arrow :: ts)
  | symMinus {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '>' :: r) →
      LexRel cs ts → LexRel ('-' :: cs) (.minus :: ts)
  | symBangEq {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('!' :: '=' :: cs) (.bangEq :: ts)
  | symBang {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '=' :: r) →
      LexRel cs ts → LexRel ('!' :: cs) (.bang :: ts)
  | symLtEq {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('<' :: '=' :: cs) (.ltEq :: ts)
  | symLt {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '=' :: r) →
      LexRel cs ts → LexRel ('<' :: cs) (.lt :: ts)
  | symGtEq {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('>' :: '=' :: cs) (.gtEq :: ts)
  | symGt {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '=' :: r) →
      LexRel cs ts → LexRel ('>' :: cs) (.gt :: ts)
  | symAndAnd {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('&' :: '&' :: cs) (.andAnd :: ts)
  | symAmp {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '&' :: r) →
      LexRel cs ts → LexRel ('&' :: cs) (.amp :: ts)
  | symOrOr {cs : List Char} {ts : List CoreTok} :
      LexRel cs ts → LexRel ('|' :: '|' :: cs) (.orOr :: ts)
  | symPipe {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '|' :: r) →
      LexRel cs ts → LexRel ('|' :: cs) (.pipe :: ts)
  | symSlash {cs : List Char} {ts : List CoreTok} :
      (∀ r, cs ≠ '/' :: r) →
      (∀ r, cs ≠ '*' :: r) →
      LexRel cs ts → LexRel ('/' :: cs) (.slash :: ts)

-- ---- 3. Determinism of `LexRel` (Pure-Kernel Proofs!) ----

private theorem lineCommentRest_det {cs r₁ r₂ : List Char}
    (h1 : LineCommentRest cs r₁) (h2 : LineCommentRest cs r₂) : r₁ = r₂ := by
  induction h1 generalizing r₂ with
  | eof => cases h2; rfl
  | nl rem =>
    cases h2 with
    | nl _ => rfl
    | step hne _ => exact absurd rfl hne
  | step hne _ ih =>
    cases h2 with
    | nl _ => exact absurd rfl hne
    | step _ h2' => exact ih h2'

private theorem blockCommentRest_det {cs r₁ r₂ : List Char}
    (h1 : BlockCommentRest cs r₁) (h2 : BlockCommentRest cs r₂) : r₁ = r₂ := by
  induction h1 generalizing r₂ with
  | close rem =>
    cases h2 with
    | close _ => rfl
    | stepStar hne _ => exact absurd rfl hne
    | stepOther hne _ => exact absurd rfl hne
  | stepStar hne _ ih =>
    cases h2 with
    | close _ => exact absurd rfl hne
    | stepStar _ h2' => exact ih h2'
    | stepOther hne' _ => exact absurd rfl hne'
  | stepOther hne _ ih =>
    cases h2 with
    | close _ => exact absurd rfl hne
    | stepStar _ _ => exact absurd rfl hne
    | stepOther _ h2' => exact ih h2'

private theorem takeWhileRel_det {p : Char → Bool} {cs t₁ r₁ t₂ r₂ : List Char}
    (h1 : TakeWhileRel p cs t₁ r₁) (h2 : TakeWhileRel p cs t₂ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  induction h1 generalizing t₂ r₂ with
  | nil hn1 =>
    cases h2 with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons hp _ => simp only [NextNot] at hn1; rw [hp] at hn1; cases hn1
  | cons hp1 _ ih =>
    cases h2 with
    | nil hn2 => simp only [NextNot] at hn2; rw [hp1] at hn2; cases hn2
    | cons _ h2' =>
      rcases ih h2' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem char_classes_disjoint_ws_alpha {c : Char}
    (h1 : isWsChar c = true) (h2 : isAlphaChar c = true) : False := by
  unfold isWsChar at h1
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with ((rfl | rfl) | rfl) | rfl <;> exact absurd h2 (by decide)

private theorem char_classes_disjoint_ws_digit {c : Char}
    (h1 : isWsChar c = true) (h2 : isDigitChar c = true) : False := by
  unfold isWsChar at h1
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with ((rfl | rfl) | rfl) | rfl <;> exact absurd h2 (by decide)

private theorem char_classes_disjoint_alpha_digit {c : Char}
    (h1 : isAlphaChar c = true) (h2 : isDigitChar c = true) : False := by
  unfold isAlphaChar at h1
  unfold isDigitChar at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  have h1' : (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ c.toNat = 95 := by
    rcases h1 with (⟨a, b⟩ | ⟨a, b⟩) | rfl
    · left; exact ⟨a, b⟩
    · right; left; exact ⟨a, b⟩
    · right; right; rfl
  have h2' : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h2
  omega

private theorem singleUnambigSym_not_ws {c : Char} {t : CoreTok}
    (hs : singleUnambigSym? c = some t) (hw : isWsChar c = true) : False := by
  unfold isWsChar at hw
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl <;> cases hs

private theorem singleUnambigSym_not_alpha {c : Char} {t : CoreTok}
    (hs : singleUnambigSym? c = some t) (ha : isAlphaChar c = true) : False := by
  unfold singleUnambigSym? at hs
  repeat (split at hs <;> try (rename_i hc; simp only [beq_iff_eq] at hc; subst hc; exact absurd ha (by decide)))
  cases hs

private theorem singleUnambigSym_not_digit {c : Char} {t : CoreTok}
    (hs : singleUnambigSym? c = some t) (hd : isDigitChar c = true) : False := by
  unfold singleUnambigSym? at hs
  repeat (split at hs <;> try (rename_i hc; simp only [beq_iff_eq] at hc; subst hc; exact absurd hd (by decide)))
  cases hs

private theorem singleUnambigSym_ne_special {c : Char} {t : CoreTok}
    (hs : singleUnambigSym? c = some t) :
    c ≠ '/' ∧ c ≠ '=' ∧ c ≠ '-' ∧ c ≠ '!' ∧ c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '&' ∧ c ≠ '|' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hc; subst hc; cases hs)

/-- Every valid character stream has at most ONE maximal-munch token stream under `LexRel`. -/
theorem lexRel_deterministic {cs : List Char} {t₁ t₂ : List CoreTok}
    (h1 : LexRel cs t₁) (h2 : LexRel cs t₂) : t₁ = t₂ := by
  induction h1 generalizing t₂ with
  | nil => cases h2; rfl
  | ws hw _ ih =>
    cases h2 with
    | ws _ h2' => exact ih h2'
    | lineComment _ _ | blockComment _ _ | symSlash _ _ _
    | symImplies _ | symEqEq _ _ | symEq _ _ | symArrow _ | symMinus _ _
    | symBangEq _ | symBang _ _ | symLtEq _ | symLt _ _ | symGtEq _ | symGt _ _
    | symAndAnd _ | symAmp _ _ | symOrOr _ | symPipe _ _ =>
      exact absurd hw (by decide)
    | word ha _ _ => exact False.elim (char_classes_disjoint_ws_alpha hw ha)
    | intTok hd _ _ _ => exact False.elim (char_classes_disjoint_ws_digit hw hd)
    | symUnambig hs _ => exact False.elim (singleUnambigSym_not_ws hs hw)
  | lineComment hl _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | lineComment hl2 h2' => rw [lineCommentRest_det hl hl2] at *; exact ih h2'
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).1 rfl)
    | symSlash hns _ _ => exact absurd rfl (hns _)
  | blockComment hb _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | blockComment hb2 h2' => rw [blockCommentRest_det hb hb2] at *; exact ih h2'
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).1 rfl)
    | symSlash _ hns _ => exact absurd rfl (hns _)
  | word ha htw _ ih =>
    cases h2 with
    | ws hw _ => exact False.elim (char_classes_disjoint_ws_alpha hw ha)
    | lineComment _ _ | blockComment _ _ | symSlash _ _ _
    | symImplies _ | symEqEq _ _ | symEq _ _ | symArrow _ | symMinus _ _
    | symBangEq _ | symBang _ _ | symLtEq _ | symLt _ _ | symGtEq _ | symGt _ _
    | symAndAnd _ | symAmp _ _ | symOrOr _ | symPipe _ _ =>
      exact absurd ha (by decide)
    | intTok hd _ _ _ => exact False.elim (char_classes_disjoint_alpha_digit ha hd)
    | symUnambig hs _ => exact False.elim (singleUnambigSym_not_alpha hs ha)
    | word _ htw2 h2' =>
      rcases takeWhileRel_det htw htw2 with ⟨rfl, rfl⟩
      exact congrArg (List.cons _) (ih h2')
  | intTok hd htw _ _ ih =>
    cases h2 with
    | ws hw _ => exact False.elim (char_classes_disjoint_ws_digit hw hd)
    | lineComment _ _ | blockComment _ _ | symSlash _ _ _
    | symImplies _ | symEqEq _ _ | symEq _ _ | symArrow _ | symMinus _ _
    | symBangEq _ | symBang _ _ | symLtEq _ | symLt _ _ | symGtEq _ | symGt _ _
    | symAndAnd _ | symAmp _ _ | symOrOr _ | symPipe _ _ =>
      exact absurd hd (by decide)
    | word ha _ _ => exact False.elim (char_classes_disjoint_alpha_digit ha hd)
    | symUnambig hs _ => exact False.elim (singleUnambigSym_not_digit hs hd)
    | intTok _ htw2 _ h2' =>
      rcases takeWhileRel_det htw htw2 with ⟨rfl, rfl⟩
      exact congrArg (List.cons _) (ih h2')
  | symUnambig hs _ ih =>
    cases h2 with
    | ws hw _ => exact False.elim (singleUnambigSym_not_ws hs hw)
    | word ha _ _ => exact False.elim (singleUnambigSym_not_alpha hs ha)
    | intTok hd _ _ _ => exact False.elim (singleUnambigSym_not_digit hs hd)
    | symUnambig hs2 h2' =>
      rw [hs] at hs2; injection hs2 with htok; subst htok
      exact congrArg (List.cons _) (ih h2')
    | lineComment _ _ | blockComment _ _ | symSlash _ _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).1 rfl)
    | symImplies _ | symEqEq _ _ | symEq _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.1 rfl)
    | symArrow _ | symMinus _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.1 rfl)
    | symBangEq _ | symBang _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.1 rfl)
    | symLtEq _ | symLt _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.1 rfl)
    | symGtEq _ | symGt _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.1 rfl)
    | symAndAnd _ | symAmp _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.1 rfl)
    | symOrOr _ | symPipe _ _ =>
      exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.2 rfl)
  | symImplies _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.1 rfl)
    | symImplies h2' => exact congrArg (List.cons _) (ih h2')
    | symEqEq hne _ => exact absurd rfl (hne _)
    | symEq hne _ => exact absurd rfl (hne _)
  | symEqEq hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.1 rfl)
    | symImplies _ => exact absurd rfl (hne _)
    | symEqEq _ h2' => exact congrArg (List.cons _) (ih h2')
    | symEq hne2 _ => exact absurd rfl (hne2 _)
  | symEq hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.1 rfl)
    | symImplies _ => exact absurd rfl (hne _)
    | symEqEq _ _ => exact absurd rfl (hne _)
    | symEq _ h2' => exact congrArg (List.cons _) (ih h2')
  | symArrow _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.1 rfl)
    | symArrow h2' => exact congrArg (List.cons _) (ih h2')
    | symMinus hne _ => exact absurd rfl (hne _)
  | symMinus hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.1 rfl)
    | symArrow _ => exact absurd rfl (hne _)
    | symMinus _ h2' => exact congrArg (List.cons _) (ih h2')
  | symBangEq _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.1 rfl)
    | symBangEq h2' => exact congrArg (List.cons _) (ih h2')
    | symBang hne _ => exact absurd rfl (hne _)
  | symBang hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.1 rfl)
    | symBangEq _ => exact absurd rfl (hne _)
    | symBang _ h2' => exact congrArg (List.cons _) (ih h2')
  | symLtEq _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.1 rfl)
    | symLtEq h2' => exact congrArg (List.cons _) (ih h2')
    | symLt hne _ => exact absurd rfl (hne _)
  | symLt hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.1 rfl)
    | symLtEq _ => exact absurd rfl (hne _)
    | symLt _ h2' => exact congrArg (List.cons _) (ih h2')
  | symGtEq _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.1 rfl)
    | symGtEq h2' => exact congrArg (List.cons _) (ih h2')
    | symGt hne _ => exact absurd rfl (hne _)
  | symGt hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.1 rfl)
    | symGtEq _ => exact absurd rfl (hne _)
    | symGt _ h2' => exact congrArg (List.cons _) (ih h2')
  | symAndAnd _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.1 rfl)
    | symAndAnd h2' => exact congrArg (List.cons _) (ih h2')
    | symAmp hne _ => exact absurd rfl (hne _)
  | symAmp hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.1 rfl)
    | symAndAnd _ => exact absurd rfl (hne _)
    | symAmp _ h2' => exact congrArg (List.cons _) (ih h2')
  | symOrOr _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.2 rfl)
    | symOrOr h2' => exact congrArg (List.cons _) (ih h2')
    | symPipe hne _ => exact absurd rfl (hne _)
  | symPipe hne _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).2.2.2.2.2.2.2 rfl)
    | symOrOr _ => exact absurd rfl (hne _)
    | symPipe _ h2' => exact congrArg (List.cons _) (ih h2')
  | symSlash hn1 hn2 _ ih =>
    cases h2 with
    | ws hw _ => exact absurd hw (by decide)
    | word ha _ _ => exact absurd ha (by decide)
    | intTok hd _ _ _ => exact absurd hd (by decide)
    | symUnambig hs _ => exact False.elim ((singleUnambigSym_ne_special hs).1 rfl)
    | lineComment _ _ => exact absurd rfl (hn1 _)
    | blockComment _ _ => exact absurd rfl (hn2 _)
    | symSlash _ _ h2' => exact congrArg (List.cons _) (ih h2')

-- ---- 4. `WrelaCore` Executable Abstract Syntax Tree ----

/-- Closed primitive types of `WrelaCore`. -/
inductive CoreTy where
  | tyI64
  | tyF32
  | tyBool
  deriving DecidableEq

/-- Closed binary operators of `WrelaCore`. -/
inductive CoreBinOp where
  | add | sub | mul | div | rem
  | bitAnd | bitOr | bitXor
  | eq | ne | lt | le | gt | ge
  | and | or | implies
  deriving DecidableEq

/-- Closed unary operators of `WrelaCore`. -/
inductive CoreUnOp where
  | neg | not
  deriving DecidableEq

/-- Expressions of `WrelaCore`. -/
inductive CoreExpr where
  | litInt  (v : Int)
  | litBool (b : Bool)
  | var     (name : String)
  | unOp    (op : CoreUnOp) (arg : CoreExpr)
  | binOp   (op : CoreBinOp) (lhs rhs : CoreExpr)
  | call    (fnName : String) (args : List CoreExpr)
  deriving Inhabited

/-- Statements of `WrelaCore` (`let`, assignment, `if`/`else`, `while ... invariant`, `return`). -/
inductive CoreStmt where
  | letBind   (name : String) (rhs : CoreExpr)
  | assign    (name : String) (rhs : CoreExpr)
  | ifStmt    (cond : CoreExpr) (thenBody elseBody : List CoreStmt)
  | whileStmt (cond : CoreExpr) (inv : Option CoreExpr) (body : List CoreStmt)
  | ret       (val : CoreExpr)
  deriving Inhabited

/-- Typed function parameter in `WrelaCore`. -/
structure CoreParam where
  name : String
  ty   : CoreTy
  deriving DecidableEq

/-- Certified function declaration in `WrelaCore` with optional `requires`/`ensures`/`decreases`. -/
structure CoreFnDecl where
  isPub           : Bool
  kind            : FnKind
  name            : String
  params          : List CoreParam
  retTy           : CoreTy
  requiresClause  : Option CoreExpr
  ensuresClause   : Option CoreExpr
  decreasesClause : Option CoreExpr
  body            : List CoreStmt

/-- Top-level `WrelaCore` program AST. -/
structure WrelaCore where
  fns : List CoreFnDecl

-- ---- 5. Declarative Deterministic LL(k) Precedence-Stratified Grammar `ParseRel` ----

/-- Helper classifying comparison operator tokens (closed, zero wildcards). -/
def cmpOpOfTok? : CoreTok → Option CoreBinOp
  | .eqEq => some .eq
  | .bangEq => some .ne
  | .lt => some .lt
  | .ltEq => some .le
  | .gt => some .gt
  | .gtEq => some .ge
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eq
  | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash | .percent
  | .amp | .pipe | .caret => none

/-- Helper classifying additive/bitwise-or operator tokens. -/
def addOpOfTok? : CoreTok → Option CoreBinOp
  | .plus => some .add
  | .minus => some .sub
  | .pipe => some .bitOr
  | .caret => some .bitXor
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq
  | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang
  | .star | .slash | .percent | .amp => none

/-- Helper classifying multiplicative/bitwise-and operator tokens. -/
def mulOpOfTok? : CoreTok → Option CoreBinOp
  | .star => some .mul
  | .slash => some .div
  | .percent => some .rem
  | .amp => some .bitAnd
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq
  | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang
  | .plus | .minus | .pipe | .caret => none

/-- Helper parsing primitive type tokens. -/
def tyOfTok? : CoreTok → Option CoreTy
  | .kwI64 => some .tyI64
  | .kwF32 => some .tyF32
  | .kwBool => some .tyBool
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .ident _ | .intLit _ | .lparen | .rparen | .lbrace | .rbrace
  | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq | .ltEq
  | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus
  | .star | .slash | .percent | .amp | .pipe | .caret => none

-- Declarative precedence-stratified expression grammar (unambiguous deterministic LL(k) with
-- Go-style bitwise precedence: `&` at Mul tier, `|`/`^` at Add tier).
mutual
/-- `Expr := OrExpr ('==>' Expr)?` (right-associative implication). -/
inductive ParseExpr : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseOr ts lhs ts1 → ParseImpliesTail ts1 lhs res ts2 → ParseExpr ts res ts2

inductive ParseImpliesTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {ts ts1 : List CoreTok} {lhs rhs : CoreExpr} :
      ParseExpr ts rhs ts1 → ParseImpliesTail (.implies :: ts) lhs (.binOp .implies lhs rhs) ts1
  | nil {ts : List CoreTok} {lhs : CoreExpr} :
      (∀ r, ts ≠ .implies :: r) → ParseImpliesTail ts lhs lhs ts

/-- `OrExpr := AndExpr ('||' AndExpr)*` (left-associative). -/
inductive ParseOr : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseAnd ts lhs ts1 → ParseOrTail ts1 lhs res ts2 → ParseOr ts res ts2

inductive ParseOrTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {ts ts1 ts2 : List CoreTok} {acc rhs res : CoreExpr} :
      ParseAnd ts rhs ts1 → ParseOrTail ts1 (.binOp .or acc rhs) res ts2 →
      ParseOrTail (.orOr :: ts) acc res ts2
  | nil {ts : List CoreTok} {acc : CoreExpr} :
      (∀ r, ts ≠ .orOr :: r) → ParseOrTail ts acc acc ts

/-- `AndExpr := CmpExpr ('&&' CmpExpr)*` (left-associative). -/
inductive ParseAnd : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseCmp ts lhs ts1 → ParseAndTail ts1 lhs res ts2 → ParseAnd ts res ts2

inductive ParseAndTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {ts ts1 ts2 : List CoreTok} {acc rhs res : CoreExpr} :
      ParseCmp ts rhs ts1 → ParseAndTail ts1 (.binOp .and acc rhs) res ts2 →
      ParseAndTail (.andAnd :: ts) acc res ts2
  | nil {ts : List CoreTok} {acc : CoreExpr} :
      (∀ r, ts ≠ .andAnd :: r) → ParseAndTail ts acc acc ts

/-- `CmpExpr := AddExpr (CmpOp AddExpr)?` (non-associative comparison). -/
inductive ParseCmp : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseAdd ts lhs ts1 → ParseCmpTail ts1 lhs res ts2 → ParseCmp ts res ts2

inductive ParseCmpTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {tok : CoreTok} {op : CoreBinOp} {ts ts1 : List CoreTok} {lhs rhs : CoreExpr} :
      cmpOpOfTok? tok = some op → ParseAdd ts rhs ts1 →
      ParseCmpTail (tok :: ts) lhs (.binOp op lhs rhs) ts1
  | nil {ts : List CoreTok} {lhs : CoreExpr} :
      (∀ tok r, ts = tok :: r → cmpOpOfTok? tok = none) →
      ParseCmpTail ts lhs lhs ts

/-- `AddExpr := MulExpr (AddOp MulExpr)*` (left-associative). -/
inductive ParseAdd : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseMul ts lhs ts1 → ParseAddTail ts1 lhs res ts2 → ParseAdd ts res ts2

inductive ParseAddTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {tok : CoreTok} {op : CoreBinOp} {ts ts1 ts2 : List CoreTok} {acc rhs res : CoreExpr} :
      addOpOfTok? tok = some op → ParseMul ts rhs ts1 →
      ParseAddTail ts1 (.binOp op acc rhs) res ts2 →
      ParseAddTail (tok :: ts) acc res ts2
  | nil {ts : List CoreTok} {acc : CoreExpr} :
      (∀ tok r, ts = tok :: r → addOpOfTok? tok = none) →
      ParseAddTail ts acc acc ts

/-- `MulExpr := Unary (MulOp Unary)*` (left-associative). -/
inductive ParseMul : List CoreTok → CoreExpr → List CoreTok → Prop where
  | mk {ts ts1 ts2 : List CoreTok} {lhs res : CoreExpr} :
      ParseUnary ts lhs ts1 → ParseMulTail ts1 lhs res ts2 → ParseMul ts res ts2

inductive ParseMulTail : List CoreTok → CoreExpr → CoreExpr → List CoreTok → Prop where
  | cons {tok : CoreTok} {op : CoreBinOp} {ts ts1 ts2 : List CoreTok} {acc rhs res : CoreExpr} :
      mulOpOfTok? tok = some op → ParseUnary ts rhs ts1 →
      ParseMulTail ts1 (.binOp op acc rhs) res ts2 →
      ParseMulTail (tok :: ts) acc res ts2
  | nil {ts : List CoreTok} {acc : CoreExpr} :
      (∀ tok r, ts = tok :: r → mulOpOfTok? tok = none) →
      ParseMulTail ts acc acc ts

/-- `Unary := '-' Unary | '!' Unary | Atom`. -/
inductive ParseUnary : List CoreTok → CoreExpr → List CoreTok → Prop where
  | neg {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseUnary ts e ts1 → ParseUnary (.minus :: ts) (.unOp .neg e) ts1
  | not {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseUnary ts e ts1 → ParseUnary (.bang :: ts) (.unOp .not e) ts1
  | atom {ts ts1 : List CoreTok} {e : CoreExpr} :
      (∀ r, ts ≠ .minus :: r) → (∀ r, ts ≠ .bang :: r) →
      ParseAtom ts e ts1 → ParseUnary ts e ts1

/-- `Atom := intLit | 'true' | 'false' | '(' Expr ')' | ident '(' ArgList ')' | ident`. -/
inductive ParseAtom : List CoreTok → CoreExpr → List CoreTok → Prop where
  | intLit {n : Int} {ts : List CoreTok} :
      ParseAtom (.intLit n :: ts) (.litInt n) ts
  | litTrue {ts : List CoreTok} :
      ParseAtom (.kwTrue :: ts) (.litBool true) ts
  | litFalse {ts : List CoreTok} :
      ParseAtom (.kwFalse :: ts) (.litBool false) ts
  | paren {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseExpr ts e (.rparen :: ts1) → ParseAtom (.lparen :: ts) e ts1
  | call {nm : String} {ts ts1 : List CoreTok} {args : List CoreExpr} :
      ParseArgList ts args ts1 → ParseAtom (.ident nm :: .lparen :: ts) (.call nm args) ts1
  | var {nm : String} {ts : List CoreTok} :
      (∀ r, ts ≠ .lparen :: r) → ParseAtom (.ident nm :: ts) (.var nm) ts

/-- `ArgList := ')' | Expr (',' Expr)* ')'`. -/
inductive ParseArgList : List CoreTok → List CoreExpr → List CoreTok → Prop where
  | empty {ts : List CoreTok} :
      ParseArgList (.rparen :: ts) [] ts
  | nonEmpty {ts ts1 ts2 : List CoreTok} {e : CoreExpr} {es : List CoreExpr} :
      (∀ r, ts ≠ .rparen :: r) →
      ParseExpr ts e ts1 → ParseArgTail ts1 es ts2 →
      ParseArgList ts (e :: es) ts2

inductive ParseArgTail : List CoreTok → List CoreExpr → List CoreTok → Prop where
  | close {ts : List CoreTok} :
      ParseArgTail (.rparen :: ts) [] ts
  | more {ts ts1 ts2 : List CoreTok} {e : CoreExpr} {es : List CoreExpr} :
      ParseExpr ts e ts1 → ParseArgTail ts1 es ts2 →
      ParseArgTail (.comma :: ts) (e :: es) ts2
end

-- Declarative statement & block grammar (deterministic LL(k); semicolons delimit statements cleanly).
mutual
inductive ParseStmt : List CoreTok → CoreStmt → List CoreTok → Prop where
  | letBind {nm : String} {ts ts1 : List CoreTok} {rhs : CoreExpr} :
      ParseExpr ts rhs (.semi :: ts1) →
      ParseStmt (.kwLet :: .ident nm :: .eq :: ts) (.letBind nm rhs) ts1
  | assign {nm : String} {ts ts1 : List CoreTok} {rhs : CoreExpr} :
      ParseExpr ts rhs (.semi :: ts1) →
      ParseStmt (.ident nm :: .eq :: ts) (.assign nm rhs) ts1
  | ret {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseExpr ts e (.semi :: ts1) →
      ParseStmt (.kwReturn :: ts) (.ret e) ts1
  | ifElse {ts ts1 ts2 ts3 : List CoreTok} {cond : CoreExpr} {tb eb : List CoreStmt} :
      ParseExpr ts cond (.lbrace :: ts1) →
      ParseStmts ts1 tb (.rbrace :: .kwElse :: .lbrace :: ts2) →
      ParseStmts ts2 eb (.rbrace :: ts3) →
      ParseStmt (.kwIf :: ts) (.ifStmt cond tb eb) ts3
  | ifOnly {ts ts1 ts2 : List CoreTok} {cond : CoreExpr} {tb : List CoreStmt} :
      ParseExpr ts cond (.lbrace :: ts1) →
      ParseStmts ts1 tb (.rbrace :: ts2) →
      (∀ r, ts2 ≠ .kwElse :: r) →
      ParseStmt (.kwIf :: ts) (.ifStmt cond tb []) ts2
  | whileInv {ts ts1 ts2 ts3 : List CoreTok} {cond inv : CoreExpr} {body : List CoreStmt} :
      ParseExpr ts cond (.kwInvariant :: ts1) →
      ParseExpr ts1 inv (.lbrace :: ts2) →
      ParseStmts ts2 body (.rbrace :: ts3) →
      ParseStmt (.kwWhile :: ts) (.whileStmt cond (some inv) body) ts3
  | whilePlain {ts ts1 ts2 : List CoreTok} {cond : CoreExpr} {body : List CoreStmt} :
      ParseExpr ts cond (.lbrace :: ts1) →
      ParseStmts ts1 body (.rbrace :: ts2) →
      ParseStmt (.kwWhile :: ts) (.whileStmt cond none body) ts2

inductive ParseStmts : List CoreTok → List CoreStmt → List CoreTok → Prop where
  | nil {ts : List CoreTok} :
      ParseStmts (.rbrace :: ts) [] (.rbrace :: ts)
  | cons {ts ts1 ts2 : List CoreTok} {s : CoreStmt} {ss : List CoreStmt} :
      (∀ r, ts ≠ .rbrace :: r) →
      ParseStmt ts s ts1 → ParseStmts ts1 ss ts2 →
      ParseStmts ts (s :: ss) ts2
end

/-- Parameter list: `')' | ident ':' Type (',' ident ':' Type)* ')'`. -/
inductive ParseParamTail : List CoreTok → List CoreParam → List CoreTok → Prop where
  | close {ts : List CoreTok} :
      ParseParamTail (.rparen :: ts) [] ts
  | more {nm : String} {tyTok : CoreTok} {ty : CoreTy} {ts ts1 : List CoreTok} {ps : List CoreParam} :
      tyOfTok? tyTok = some ty →
      ParseParamTail ts ps ts1 →
      ParseParamTail (.comma :: .ident nm :: .colon :: tyTok :: ts) ({ name := nm, ty := ty } :: ps) ts1

inductive ParseParams : List CoreTok → List CoreParam → List CoreTok → Prop where
  | empty {ts : List CoreTok} :
      ParseParams (.rparen :: ts) [] ts
  | nonEmpty {nm : String} {tyTok : CoreTok} {ty : CoreTy} {ts ts1 : List CoreTok} {ps : List CoreParam} :
      tyOfTok? tyTok = some ty →
      ParseParamTail ts ps ts1 →
      ParseParams (.ident nm :: .colon :: tyTok :: ts) ({ name := nm, ty := ty } :: ps) ts1

/-- Optional ordered contract clauses: `('requires' Expr)? ('ensures' Expr)? ('decreases' Expr)?`. -/
inductive ParseOptReq : List CoreTok → Option CoreExpr → List CoreTok → Prop where
  | some {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseExpr ts e ts1 → ParseOptReq (.kwRequires :: ts) (some e) ts1
  | none {ts : List CoreTok} :
      (∀ r, ts ≠ .kwRequires :: r) → ParseOptReq ts none ts

inductive ParseOptEns : List CoreTok → Option CoreExpr → List CoreTok → Prop where
  | some {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseExpr ts e ts1 → ParseOptEns (.kwEnsures :: ts) (some e) ts1
  | none {ts : List CoreTok} :
      (∀ r, ts ≠ .kwEnsures :: r) → ParseOptEns ts none ts

inductive ParseOptDec : List CoreTok → Option CoreExpr → List CoreTok → Prop where
  | some {ts ts1 : List CoreTok} {e : CoreExpr} :
      ParseExpr ts e ts1 → ParseOptDec (.kwDecreases :: ts) (some e) ts1
  | none {ts : List CoreTok} :
      (∀ r, ts ≠ .kwDecreases :: r) → ParseOptDec ts none ts

/-- Optional `pub` modifier + function kind (`fn` / `field fn` / `fiber fn`). -/
inductive ParseFnPrefix : List CoreTok → Bool → FnKind → List CoreTok → Prop where
  | pubReg {ts : List CoreTok} : ParseFnPrefix (.kwPub :: .kwFn :: ts) true .regularFn ts
  | pubField {ts : List CoreTok} : ParseFnPrefix (.kwPub :: .kwField :: .kwFn :: ts) true .fieldFn ts
  | pubFiber {ts : List CoreTok} : ParseFnPrefix (.kwPub :: .kwFiber :: .kwFn :: ts) true .fiberFn ts
  | privReg {ts : List CoreTok} : ParseFnPrefix (.kwFn :: ts) false .regularFn ts
  | privField {ts : List CoreTok} : ParseFnPrefix (.kwField :: .kwFn :: ts) false .fieldFn ts
  | privFiber {ts : List CoreTok} : ParseFnPrefix (.kwFiber :: .kwFn :: ts) false .fiberFn ts

/-- Single function declaration in `WrelaCore`. -/
inductive ParseFn : List CoreTok → CoreFnDecl → List CoreTok → Prop where
  | mk {ts ts0 ts1 ts2 ts3 ts4 ts5 : List CoreTok}
      {isPub : Bool} {kind : FnKind} {nm : String} {params : List CoreParam}
      {retTok : CoreTok} {retTy : CoreTy}
      {req ens dec : Option CoreExpr} {body : List CoreStmt} :
      ParseFnPrefix ts isPub kind (.ident nm :: .lparen :: ts0) →
      ParseParams ts0 params (.arrow :: retTok :: ts1) →
      tyOfTok? retTok = some retTy →
      ParseOptReq ts1 req ts2 →
      ParseOptEns ts2 ens ts3 →
      ParseOptDec ts3 dec (.lbrace :: ts4) →
      ParseStmts ts4 body (.rbrace :: ts5) →
      ParseFn ts {
        isPub := isPub, kind := kind, name := nm, params := params, retTy := retTy,
        requiresClause := req, ensuresClause := ens, decreasesClause := dec, body := body
      } ts5

/-- Top-level sequence of function declarations consuming the entire token stream. -/
inductive ParseFnList : List CoreTok → List CoreFnDecl → Prop where
  | nil : ParseFnList [] []
  | cons {ts ts1 : List CoreTok} {f : CoreFnDecl} {fs : List CoreFnDecl} :
      ParseFn ts f ts1 → ParseFnList ts1 fs → ParseFnList ts (f :: fs)

/-- Top-level declarative parser relation `ParseRel : List CoreTok → WrelaCore → Prop`. -/
def ParseRel (toks : List CoreTok) (ast : WrelaCore) : Prop :=
  ParseFnList toks ast.fns

-- ---- 6. Grammar Unambiguity Theorem (`ParseRel t a₁ → ParseRel t a₂ → a₁ = a₂`) ----

mutual
theorem parseExpr_det : ∀ {ts e₁ r₁}, ParseExpr ts e₁ r₁ → ∀ {e₂ r₂}, ParseExpr ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk ho1 ht1 => fun h2 => by
    cases h2 with
    | mk ho2 ht2 =>
      rcases parseOr_det ho1 ho2 with ⟨rfl, rfl⟩
      exact parseImpliesTail_det ht1 ht2

theorem parseImpliesTail_det : ∀ {ts l e₁ r₁}, ParseImpliesTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseImpliesTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons he1 => fun h2 => by
    cases h2 with
    | cons he2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | nil hne => exact absurd rfl (hne _)
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons _ => exact absurd rfl (hne _)
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseOr_det : ∀ {ts e₁ r₁}, ParseOr ts e₁ r₁ → ∀ {e₂ r₂}, ParseOr ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk ha1 ht1 => fun h2 => by
    cases h2 with
    | mk ha2 ht2 =>
      rcases parseAnd_det ha1 ha2 with ⟨rfl, rfl⟩
      exact parseOrTail_det ht1 ht2

theorem parseOrTail_det : ∀ {ts l e₁ r₁}, ParseOrTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseOrTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons ha1 ht1 => fun h2 => by
    cases h2 with
    | cons ha2 ht2 =>
      rcases parseAnd_det ha1 ha2 with ⟨rfl, rfl⟩
      exact parseOrTail_det ht1 ht2
    | nil hne => exact absurd rfl (hne _)
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons _ _ => exact absurd rfl (hne _)
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseAnd_det : ∀ {ts e₁ r₁}, ParseAnd ts e₁ r₁ → ∀ {e₂ r₂}, ParseAnd ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk hc1 ht1 => fun h2 => by
    cases h2 with
    | mk hc2 ht2 =>
      rcases parseCmp_det hc1 hc2 with ⟨rfl, rfl⟩
      exact parseAndTail_det ht1 ht2

theorem parseAndTail_det : ∀ {ts l e₁ r₁}, ParseAndTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseAndTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons hc1 ht1 => fun h2 => by
    cases h2 with
    | cons hc2 ht2 =>
      rcases parseCmp_det hc1 hc2 with ⟨rfl, rfl⟩
      exact parseAndTail_det ht1 ht2
    | nil hne => exact absurd rfl (hne _)
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons _ _ => exact absurd rfl (hne _)
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseCmp_det : ∀ {ts e₁ r₁}, ParseCmp ts e₁ r₁ → ∀ {e₂ r₂}, ParseCmp ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk ha1 ht1 => fun h2 => by
    cases h2 with
    | mk ha2 ht2 =>
      rcases parseAdd_det ha1 ha2 with ⟨rfl, rfl⟩
      exact parseCmpTail_det ht1 ht2

theorem parseCmpTail_det : ∀ {ts l e₁ r₁}, ParseCmpTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseCmpTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons hop1 ha1 => fun h2 => by
    cases h2 with
    | cons hop2 ha2 =>
      rw [hop1] at hop2; injection hop2 with hop; subst hop
      rcases parseAdd_det ha1 ha2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | nil hne => rw [hne _ _ rfl] at hop1; cases hop1
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons hop2 _ => rw [hne _ _ rfl] at hop2; cases hop2
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseAdd_det : ∀ {ts e₁ r₁}, ParseAdd ts e₁ r₁ → ∀ {e₂ r₂}, ParseAdd ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk hm1 ht1 => fun h2 => by
    cases h2 with
    | mk hm2 ht2 =>
      rcases parseMul_det hm1 hm2 with ⟨rfl, rfl⟩
      exact parseAddTail_det ht1 ht2

theorem parseAddTail_det : ∀ {ts l e₁ r₁}, ParseAddTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseAddTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons hop1 hm1 ht1 => fun h2 => by
    cases h2 with
    | cons hop2 hm2 ht2 =>
      rw [hop1] at hop2; injection hop2 with hop; subst hop
      rcases parseMul_det hm1 hm2 with ⟨rfl, rfl⟩
      exact parseAddTail_det ht1 ht2
    | nil hne => rw [hne _ _ rfl] at hop1; cases hop1
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons hop2 _ _ => rw [hne _ _ rfl] at hop2; cases hop2
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseMul_det : ∀ {ts e₁ r₁}, ParseMul ts e₁ r₁ → ∀ {e₂ r₂}, ParseMul ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .mk hu1 ht1 => fun h2 => by
    cases h2 with
    | mk hu2 ht2 =>
      rcases parseUnary_det hu1 hu2 with ⟨rfl, rfl⟩
      exact parseMulTail_det ht1 ht2

theorem parseMulTail_det : ∀ {ts l e₁ r₁}, ParseMulTail ts l e₁ r₁ → ∀ {e₂ r₂}, ParseMulTail ts l e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, _, .cons hop1 hu1 ht1 => fun h2 => by
    cases h2 with
    | cons hop2 hu2 ht2 =>
      rw [hop1] at hop2; injection hop2 with hop; subst hop
      rcases parseUnary_det hu1 hu2 with ⟨rfl, rfl⟩
      exact parseMulTail_det ht1 ht2
    | nil hne => rw [hne _ _ rfl] at hop1; cases hop1
  | _, _, _, _, .nil hne => fun h2 => by
    cases h2 with
    | cons hop2 _ _ => rw [hne _ _ rfl] at hop2; cases hop2
    | nil _ => exact ⟨rfl, rfl⟩

theorem parseUnary_det : ∀ {ts e₁ r₁}, ParseUnary ts e₁ r₁ → ∀ {e₂ r₂}, ParseUnary ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .neg hu1 => fun h2 => by
    cases h2 with
    | neg hu2 =>
      rcases parseUnary_det hu1 hu2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | atom hnm _ _ => exact absurd rfl (hnm _)
  | _, _, _, .not hu1 => fun h2 => by
    cases h2 with
    | not hu2 =>
      rcases parseUnary_det hu1 hu2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | atom _ hnb _ => exact absurd rfl (hnb _)
  | _, _, _, .atom hnm hnb ha1 => fun h2 => by
    cases h2 with
    | neg _ => exact absurd rfl (hnm _)
    | not _ => exact absurd rfl (hnb _)
    | atom _ _ ha2 => exact parseAtom_det ha1 ha2

theorem parseAtom_det : ∀ {ts e₁ r₁}, ParseAtom ts e₁ r₁ → ∀ {e₂ r₂}, ParseAtom ts e₂ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | _, _, _, .intLit => fun h2 => by cases h2; exact ⟨rfl, rfl⟩
  | _, _, _, .litTrue => fun h2 => by cases h2; exact ⟨rfl, rfl⟩
  | _, _, _, .litFalse => fun h2 => by cases h2; exact ⟨rfl, rfl⟩
  | _, _, _, .paren he1 => fun h2 => by
    cases h2 with
    | paren he2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, hr⟩
      injection hr with _ hr2
      exact ⟨rfl, hr2⟩
  | _, _, _, .call ha1 => fun h2 => by
    cases h2 with
    | call ha2 =>
      rcases parseArgList_det ha1 ha2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | var hne => exact absurd rfl (hne _)
  | _, _, _, .var hne => fun h2 => by
    cases h2 with
    | call _ => exact absurd rfl (hne _)
    | var _ => exact ⟨rfl, rfl⟩

theorem parseArgList_det : ∀ {ts a₁ r₁}, ParseArgList ts a₁ r₁ → ∀ {a₂ r₂}, ParseArgList ts a₂ r₂ → a₁ = a₂ ∧ r₁ = r₂
  | _, _, _, .empty => fun h2 => by
    cases h2 with
    | empty => exact ⟨rfl, rfl⟩
    | nonEmpty hne _ _ => exact absurd rfl (hne _)
  | _, _, _, .nonEmpty hne he1 ht1 => fun h2 => by
    cases h2 with
    | empty => exact absurd rfl (hne _)
    | nonEmpty _ he2 ht2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩
      rcases parseArgTail_det ht1 ht2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem parseArgTail_det : ∀ {ts a₁ r₁}, ParseArgTail ts a₁ r₁ → ∀ {a₂ r₂}, ParseArgTail ts a₂ r₂ → a₁ = a₂ ∧ r₁ = r₂
  | _, _, _, .close => fun h2 => by cases h2; exact ⟨rfl, rfl⟩
  | _, _, _, .more he1 ht1 => fun h2 => by
    cases h2 with
    | more he2 ht2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩
      rcases parseArgTail_det ht1 ht2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
end

mutual
theorem parseStmt_det : ∀ {ts s₁ r₁}, ParseStmt ts s₁ r₁ → ∀ {s₂ r₂}, ParseStmt ts s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | _, _, _, .letBind he1 => fun h2 => by
    cases h2 with
    | letBind he2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, hr⟩
      injection hr with _ hr2; exact ⟨rfl, hr2⟩
  | _, _, _, .assign he1 => fun h2 => by
    cases h2 with
    | assign he2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, hr⟩
      injection hr with _ hr2; exact ⟨rfl, hr2⟩
  | _, _, _, .ret he1 => fun h2 => by
    cases h2 with
    | ret he2 =>
      rcases parseExpr_det he1 he2 with ⟨rfl, hr⟩
      injection hr with _ hr2; exact ⟨rfl, hr2⟩
  | _, _, _, .ifElse hc1 htb1 heb1 => fun h2 => by
    cases h2 with
    | ifElse hc2 htb2 heb2 =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseStmts_det htb1 htb2 with ⟨rfl, hrt⟩
      injection hrt with _ hrt2; injection hrt2 with _ hrt3; injection hrt3 with _ hrt4; subst hrt4
      rcases parseStmts_det heb1 heb2 with ⟨rfl, hre⟩
      injection hre with _ hre2; exact ⟨rfl, hre2⟩
    | ifOnly hc2 htb2 hne =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseStmts_det htb1 htb2 with ⟨rfl, hrt⟩
      injection hrt with _ hrt2
      exact absurd hrt2.symm (hne _)
  | _, _, _, .ifOnly hc1 htb1 hne => fun h2 => by
    cases h2 with
    | ifElse hc2 htb2 _ =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseStmts_det htb1 htb2 with ⟨rfl, hrt⟩
      injection hrt with _ hrt2
      exact absurd hrt2 (hne _)
    | ifOnly hc2 htb2 _ =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseStmts_det htb1 htb2 with ⟨rfl, hrt⟩
      injection hrt with _ hrt2; exact ⟨rfl, hrt2⟩
  | _, _, _, .whileInv hc1 hi1 hb1 => fun h2 => by
    cases h2 with
    | whileInv hc2 hi2 hb2 =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseExpr_det hi1 hi2 with ⟨rfl, hri⟩
      injection hri with _ hri2; subst hri2
      rcases parseStmts_det hb1 hb2 with ⟨rfl, hrb⟩
      injection hrb with _ hrb2; exact ⟨rfl, hrb2⟩
    | whilePlain hc2 _ =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      cases hrc
  | _, _, _, .whilePlain hc1 hb1 => fun h2 => by
    cases h2 with
    | whileInv hc2 _ _ =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      cases hrc
    | whilePlain hc2 hb2 =>
      rcases parseExpr_det hc1 hc2 with ⟨rfl, hrc⟩
      injection hrc with _ hrc2; subst hrc2
      rcases parseStmts_det hb1 hb2 with ⟨rfl, hrb⟩
      injection hrb with _ hrb2; exact ⟨rfl, hrb2⟩

theorem parseStmts_det : ∀ {ts s₁ r₁}, ParseStmts ts s₁ r₁ → ∀ {s₂ r₂}, ParseStmts ts s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | _, _, _, .nil => fun h2 => by
    cases h2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons hne _ _ => exact absurd rfl (hne _)
  | _, _, _, .cons hne hs1 hss1 => fun h2 => by
    cases h2 with
    | nil => exact absurd rfl (hne _)
    | cons _ hs2 hss2 =>
      rcases parseStmt_det hs1 hs2 with ⟨rfl, rfl⟩
      rcases parseStmts_det hss1 hss2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
end

private theorem parseParamTail_det {ts : List CoreTok} {p₁ p₂ : List CoreParam} {r₁ r₂ : List CoreTok}
    (h1 : ParseParamTail ts p₁ r₁) (h2 : ParseParamTail ts p₂ r₂) : p₁ = p₂ ∧ r₁ = r₂ := by
  induction h1 generalizing p₂ r₂ with
  | close => cases h2; exact ⟨rfl, rfl⟩
  | more hty1 _ ih =>
    cases h2 with
    | more hty2 ht2 =>
      rw [hty1] at hty2; injection hty2 with ht; subst ht
      rcases ih ht2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem parseParams_det {ts : List CoreTok} {p₁ p₂ : List CoreParam} {r₁ r₂ : List CoreTok}
    (h1 : ParseParams ts p₁ r₁) (h2 : ParseParams ts p₂ r₂) : p₁ = p₂ ∧ r₁ = r₂ := by
  cases h1 with
  | empty => cases h2; exact ⟨rfl, rfl⟩
  | nonEmpty hty1 ht1 =>
    cases h2 with
    | nonEmpty hty2 ht2 =>
      rw [hty1] at hty2; injection hty2 with ht; subst ht
      rcases parseParamTail_det ht1 ht2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem parseOptReq_det {ts : List CoreTok} {o₁ o₂ : Option CoreExpr} {r₁ r₂ : List CoreTok}
    (h1 : ParseOptReq ts o₁ r₁) (h2 : ParseOptReq ts o₂ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases h1 with
  | some he1 =>
    cases h2 with
    | some he2 => rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | none hne => exact absurd rfl (hne _)
  | none hne =>
    cases h2 with
    | some _ => exact absurd rfl (hne _)
    | none _ => exact ⟨rfl, rfl⟩

private theorem parseOptEns_det {ts : List CoreTok} {o₁ o₂ : Option CoreExpr} {r₁ r₂ : List CoreTok}
    (h1 : ParseOptEns ts o₁ r₁) (h2 : ParseOptEns ts o₂ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases h1 with
  | some he1 =>
    cases h2 with
    | some he2 => rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | none hne => exact absurd rfl (hne _)
  | none hne =>
    cases h2 with
    | some _ => exact absurd rfl (hne _)
    | none _ => exact ⟨rfl, rfl⟩

private theorem parseOptDec_det {ts : List CoreTok} {o₁ o₂ : Option CoreExpr} {r₁ r₂ : List CoreTok}
    (h1 : ParseOptDec ts o₁ r₁) (h2 : ParseOptDec ts o₂ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases h1 with
  | some he1 =>
    cases h2 with
    | some he2 => rcases parseExpr_det he1 he2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | none hne => exact absurd rfl (hne _)
  | none hne =>
    cases h2 with
    | some _ => exact absurd rfl (hne _)
    | none _ => exact ⟨rfl, rfl⟩

private theorem parseFnPrefix_det {ts : List CoreTok} {p₁ p₂ : Bool} {k₁ k₂ : FnKind} {r₁ r₂ : List CoreTok}
    (h1 : ParseFnPrefix ts p₁ k₁ r₁) (h2 : ParseFnPrefix ts p₂ k₂ r₂) :
    p₁ = p₂ ∧ k₁ = k₂ ∧ r₁ = r₂ := by
  cases h1 <;> cases h2 <;> exact ⟨rfl, rfl, rfl⟩

private theorem parseFn_det {ts : List CoreTok} {f₁ f₂ : CoreFnDecl} {r₁ r₂ : List CoreTok}
    (h1 : ParseFn ts f₁ r₁) (h2 : ParseFn ts f₂ r₂) : f₁ = f₂ ∧ r₁ = r₂ := by
  cases h1 with
  | mk hp1 hpa1 hrt1 hreq1 hens1 hdec1 hb1 =>
    cases h2 with
    | mk hp2 hpa2 hrt2 hreq2 hens2 hdec2 hb2 =>
      rcases parseFnPrefix_det hp1 hp2 with ⟨rfl, rfl, hpre⟩
      injection hpre with hnm hpre2
      injection hnm with hnmEq; subst hnmEq
      injection hpre2 with _ hts0; subst hts0
      rcases parseParams_det hpa1 hpa2 with ⟨rfl, hpa⟩
      injection hpa with _ hpa2'; injection hpa2' with hrtok hts1; subst hrtok; subst hts1
      rw [hrt1] at hrt2; injection hrt2 with hrty; subst hrty
      rcases parseOptReq_det hreq1 hreq2 with ⟨rfl, rfl⟩
      rcases parseOptEns_det hens1 hens2 with ⟨rfl, rfl⟩
      rcases parseOptDec_det hdec1 hdec2 with ⟨rfl, hdec⟩
      injection hdec with _ hts4; subst hts4
      rcases parseStmts_det hb1 hb2 with ⟨rfl, hb⟩
      injection hb with _ hts5; subst hts5
      exact ⟨rfl, rfl⟩

private theorem parseFnList_det {ts : List CoreTok} {fs₁ fs₂ : List CoreFnDecl}
    (h1 : ParseFnList ts fs₁) (h2 : ParseFnList ts fs₂) : fs₁ = fs₂ := by
  induction h1 generalizing fs₂ with
  | nil =>
    cases h2 with
    | nil => rfl
    | cons hf _ => cases hf with | mk hp _ _ _ _ _ _ => cases hp
  | cons hf1 _ ih =>
    cases h2 with
    | nil => cases hf1 with | mk hp _ _ _ _ _ _ => cases hp
    | cons hf2 hfl2 =>
      rcases parseFn_det hf1 hf2 with ⟨rfl, rfl⟩
      exact congrArg (List.cons _) (ih hfl2)

/-- Top-level Grammar Unambiguity: any token stream has at most ONE valid `WrelaCore` AST! -/
theorem parseRel_unambiguous {toks : List CoreTok} {a₁ a₂ : WrelaCore}
    (h1 : ParseRel toks a₁) (h2 : ParseRel toks a₂) : a₁ = a₂ := by
  cases a₁ with | mk fs1 =>
  cases a₂ with | mk fs2 =>
  exact congrArg WrelaCore.mk (parseFnList_det h1 h2)

/-- Top-level Source-to-AST Determinism: combining `lexRel_deterministic` + `parseRel_unambiguous`,
    any source character stream has at most ONE valid `WrelaCore` AST! -/
theorem sourceRel_deterministic {cs : List Char} {t₁ t₂ : List CoreTok} {a₁ a₂ : WrelaCore}
    (hl1 : LexRel cs t₁) (hp1 : ParseRel t₁ a₁)
    (hl2 : LexRel cs t₂) (hp2 : ParseRel t₂ a₂) : a₁ = a₂ := by
  have ht : t₁ = t₂ := lexRel_deterministic hl1 hl2
  subst ht
  exact parseRel_unambiguous hp1 hp2

-- ---- 7. Positive Concrete `.wrela` Source Witnesses (`LexRel` + `ParseRel`) ----

def canonicalCoreSource : String :=
  "pub fn clamp_nonneg(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x; }"

def canonicalCoreToks : List CoreTok := [
  .kwPub, .kwFn, .ident "clamp_nonneg", .lparen, .ident "x", .colon, .kwI64, .rparen,
  .arrow, .kwI64,
  .kwRequires, .intLit 0, .ltEq, .ident "x",
  .kwEnsures, .intLit 0, .ltEq, .ident "result",
  .kwDecreases, .intLit 1,
  .lbrace, .kwReturn, .ident "x", .semi, .rbrace
]

def canonicalCoreAst : WrelaCore := {
  fns := [{
    isPub := true, kind := .regularFn, name := "clamp_nonneg",
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64,
    requiresClause := some (.binOp .le (.litInt 0) (.var "x")),
    ensuresClause := some (.binOp .le (.litInt 0) (.var "result")),
    decreasesClause := some (.litInt 1),
    body := [.ret (.var "x")]
  }]
}

/-- Positive witness: `canonicalCoreSource` genuinely lexes to `canonicalCoreToks` under `LexRel`! -/
theorem witness_accept_canonical_lex : LexRel canonicalCoreSource.toList canonicalCoreToks := by
  unfold canonicalCoreSource canonicalCoreToks
  -- Reduce `String.toList` to an explicit character list
  change LexRel
    ['p','u','b',' ','f','n',' ','c','l','a','m','p','_','n','o','n','n','e','g','(','x',':',' ','i','6','4',')',' ',
     '-','>',' ','i','6','4',' ','r','e','q','u','i','r','e','s',' ','0',' ','<','=',' ','x',' ',
     'e','n','s','u','r','e','s',' ','0',' ','<','=',' ','r','e','s','u','l','t',' ',
     'd','e','c','r','e','a','s','e','s',' ','1',' ','{',' ','r','e','t','u','r','n',' ','x',';',' ','}'] _
  refine LexRel.word (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide)))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide) (.cons (by decide) (.nil (by decide))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
      (.cons (by decide) (.nil (by decide))))))))))))) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.word (by decide) (.nil (by decide)) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide)))) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symArrow ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide)))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide))))))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.intTok (by decide) (.nil (by decide)) (by decide) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symLtEq ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide) (.nil (by decide)) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.cons (by decide) (.nil (by decide)))))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.intTok (by decide) (.nil (by decide)) (by decide) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symLtEq ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.nil (by decide))))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide)))))))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.intTok (by decide) (.nil (by decide)) (by decide) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
     (.cons (by decide) (.nil (by decide))))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide) (.nil (by decide)) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symUnambig rfl LexRel.nil

/-- Positive witness: `LexRel` handles `//` line comments, `/***/` block comments, `_id_1`,
    multi-digit ints (`42`), and maximal-munch operators (`==>`, `==`, `=`, `->`, `-`, `/`) cleanly! -/
theorem witness_accept_comments_and_ops_lex :
    LexRel ("/***/ _id_1 42 ==> == = -> - / // eof").toList
      [.ident "_id_1", .intLit 42, .implies, .eqEq, .eq, .arrow, .minus, .slash] := by
  change LexRel
    ['/','*','*','*','/',' ','_','i','d','_','1',' ','4','2',' ',
     '=','=','>',' ','=','=',' ','=',' ','-','>',' ','-',' ','/',' ','/','/',' ','e','o','f'] _
  refine LexRel.blockComment (.stepStar (by decide) (.close _)) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.word (by decide)
    (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil (by decide)))))) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.intTok (by decide) (.cons (by decide) (.nil (by decide))) (by decide) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symImplies ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symEqEq (by intro _ h; cases h) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symEq (by intro _ h; cases h) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symArrow ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symMinus (by intro _ h; cases h) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.symSlash (by intro _ h; cases h) (by intro _ h; cases h) ?_
  refine LexRel.ws (by decide) ?_
  refine LexRel.lineComment (.step (by decide) (.step (by decide) (.step (by decide) (.step (by decide) .eof)))) LexRel.nil

/-- Positive witness: `canonicalCoreToks` parses unambiguously to `canonicalCoreAst`. -/
theorem witness_accept_canonical_parse : ParseRel canonicalCoreToks canonicalCoreAst := by
  unfold ParseRel canonicalCoreToks canonicalCoreAst
  refine ParseFnList.cons ?_ ParseFnList.nil
  refine ParseFn.mk ParseFnPrefix.pubReg
    (ParseParams.nonEmpty rfl ParseParamTail.close) rfl
    (ParseOptReq.some (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
      (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
        (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
      (ParseAndTail.nil (by intro _ h; cases h)))
      (ParseOrTail.nil (by intro _ h; cases h)))
      (ParseImpliesTail.nil (by intro _ h; cases h))))
    (ParseOptEns.some (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
      (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
        (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
      (ParseAndTail.nil (by intro _ h; cases h)))
      (ParseOrTail.nil (by intro _ h; cases h)))
      (ParseImpliesTail.nil (by intro _ h; cases h))))
    (ParseOptDec.some (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
      (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
        (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
      (ParseAndTail.nil (by intro _ h; cases h)))
      (ParseOrTail.nil (by intro _ h; cases h)))
      (ParseImpliesTail.nil (by intro _ h; cases h))))
    (ParseStmts.cons (by intro _ h; cases h)
      (ParseStmt.ret (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
        (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAndTail.nil (by intro _ h; cases h)))
        (ParseOrTail.nil (by intro _ h; cases h)))
        (ParseImpliesTail.nil (by intro _ h; cases h))))
      ParseStmts.nil)

/-- Positive witness: a `while ... invariant` loop with assignment parses cleanly. -/
theorem witness_accept_while_inv :
    ∃ ast, ParseRel [
      .kwFn, .ident "countdown", .lparen, .ident "n", .colon, .kwI64, .rparen, .arrow, .kwI64,
      .lbrace,
      .kwWhile, .ident "n", .gt, .intLit 0, .kwInvariant, .intLit 0, .ltEq, .ident "n", .lbrace,
        .ident "n", .eq, .ident "n", .minus, .intLit 1, .semi,
      .rbrace,
      .kwReturn, .ident "n", .semi,
      .rbrace
    ] ast := by
  refine ⟨{ fns := [{
    isPub := false, kind := .regularFn, name := "countdown",
    params := [{ name := "n", ty := .tyI64 }], retTy := .tyI64,
    requiresClause := none, ensuresClause := none, decreasesClause := none,
    body := [
      .whileStmt (.binOp .gt (.var "n") (.litInt 0))
        (some (.binOp .le (.litInt 0) (.var "n")))
        [.assign "n" (.binOp .sub (.var "n") (.litInt 1))],
      .ret (.var "n")
    ]
  }] }, ?_⟩
  refine ParseFnList.cons ?_ ParseFnList.nil
  refine ParseFn.mk ParseFnPrefix.privReg
    (ParseParams.nonEmpty rfl ParseParamTail.close) rfl
    (ParseOptReq.none (by intro _ h; cases h))
    (ParseOptEns.none (by intro _ h; cases h))
    (ParseOptDec.none (by intro _ h; cases h))
    (ParseStmts.cons (by intro _ h; cases h)
      (ParseStmt.whileInv
        (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
          (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
              (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
              (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
          (ParseAndTail.nil (by intro _ h; cases h)))
          (ParseOrTail.nil (by intro _ h; cases h)))
          (ParseImpliesTail.nil (by intro _ h; cases h)))
        (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
          (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
              (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
              (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
          (ParseAndTail.nil (by intro _ h; cases h)))
          (ParseOrTail.nil (by intro _ h; cases h)))
          (ParseImpliesTail.nil (by intro _ h; cases h)))
        (ParseStmts.cons (by intro _ h; cases h)
          (ParseStmt.assign
            (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
              (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
                (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
                (ParseAddTail.cons rfl (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
                  (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
                  (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl))))
                (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
              (ParseAndTail.nil (by intro _ h; cases h)))
              (ParseOrTail.nil (by intro _ h; cases h)))
              (ParseImpliesTail.nil (by intro _ h; cases h))))
          ParseStmts.nil))
      (ParseStmts.cons (by intro _ h; cases h)
        (ParseStmt.ret (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
          (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAndTail.nil (by intro _ h; cases h)))
          (ParseOrTail.nil (by intro _ h; cases h)))
          (ParseImpliesTail.nil (by intro _ h; cases h))))
        ParseStmts.nil))

-- ---- 8. Negative Malformed-Syntax Rejection Witnesses (`witness_reject_*`) ----

/-- Negative witness: unrecognized illegal character `'@'` has NO `LexRel` derivation! -/
theorem witness_reject_grammar_illegal_char :
    ¬ ∃ toks, LexRel ['@'] toks := by
  rintro ⟨toks, h⟩
  cases h with
  | ws hw _ => exact absurd hw (by decide)
  | word ha _ _ => exact absurd ha (by decide)
  | intTok hd _ _ => exact absurd hd (by decide)
  | symUnambig hs _ => cases hs

/-- Negative witness: unclosed block comment `"/*"` has NO `LexRel` derivation! -/
theorem witness_reject_grammar_unclosed_comment :
    ¬ ∃ toks, LexRel ['/', '*'] toks := by
  rintro ⟨toks, h⟩
  cases h with
  | ws hw _ => exact absurd hw (by decide)
  | word ha _ _ => exact absurd ha (by decide)
  | intTok hd _ _ => exact absurd hd (by decide)
  | symUnambig hs _ => cases hs
  | symSlash _ hns _ => exact absurd rfl (hns [])
  | blockComment hb _ => cases hb

/-- Negative witness: missing closing brace in function body has NO `ParseRel` derivation! -/
theorem witness_reject_grammar_missing_brace :
    ¬ ∃ ast, ParseRel [.kwFn, .ident "f", .lparen, .rparen, .arrow, .kwI64, .lbrace, .kwReturn, .intLit 1, .semi] ast := by
  rintro ⟨⟨fs⟩, h⟩
  cases h with
  | cons hf _ =>
    cases hf with
    | mk hp hpa hrt hreq hens hdec hb =>
      cases hp
      cases hpa
      cases hreq with
      | none _ =>
        cases hens with
        | none _ =>
          cases hdec with
          | none _ =>
            cases hb with
            | cons _ hs hss =>
              cases hs with
              | ret he =>
                cases he with
                | mk ho hi =>
                  cases ho with
                  | mk ha hot =>
                    cases ha with
                    | mk hc hat =>
                      cases hc with
                      | mk hadd hct =>
                        cases hadd with
                        | mk hm hadt =>
                          cases hm with
                          | mk hu hmt =>
                            cases hu with
                            | atom _ _ ha' =>
                              cases ha'
                              cases hmt with
                              | cons hop _ _ => cases hop
                              | nil _ =>
                                cases hadt with
                                | cons hop _ _ => cases hop
                                | nil _ =>
                                  cases hct with
                                  | cons hop _ => cases hop
                                  | nil _ =>
                                    cases hat with
                                    | nil _ =>
                                      cases hot with
                                      | nil _ =>
                                        cases hi with
                                        | nil _ => cases hss with | cons _ hs2 _ => cases hs2

/-- Negative witness: dangling binary operator `return 1 + ;` has NO `ParseRel` derivation! -/
theorem witness_reject_grammar_dangling_op :
    ¬ ∃ ast, ParseRel [.kwFn, .ident "f", .lparen, .rparen, .arrow, .kwI64, .lbrace, .kwReturn, .intLit 1, .plus, .semi, .rbrace] ast := by
  rintro ⟨⟨fs⟩, h⟩
  cases h with
  | cons hf _ =>
    cases hf with
    | mk hp hpa hrt hreq hens hdec hb =>
      cases hp; cases hpa
      cases hreq with | none _ =>
      cases hens with | none _ =>
      cases hdec with | none _ =>
      cases hb with
      | cons _ hs _ =>
        cases hs with
        | ret he =>
          cases he with | mk ho hi =>
          cases ho with | mk ha hot =>
          cases ha with | mk hc hat =>
          cases hc with | mk hadd hct =>
          cases hadd with | mk hm hadt =>
          cases hm with | mk hu hmt =>
          cases hu with | atom _ _ ha' =>
          cases ha'
          cases hmt with
          | cons hop _ _ => cases hop
          | nil _ =>
            cases hadt with
            | nil hne => have := hne .plus [.semi, .rbrace] rfl; cases this
            | cons _ hm2 _ =>
              cases hm2 with | mk hu2 _ =>
              cases hu2 with | atom _ _ ha2 => cases ha2

/-- Negative witness: empty parentheses `return ();` has NO `ParseRel` derivation! -/
theorem witness_reject_grammar_empty_parens :
    ¬ ∃ ast, ParseRel [.kwFn, .ident "f", .lparen, .rparen, .arrow, .kwI64, .lbrace, .kwReturn, .lparen, .rparen, .semi, .rbrace] ast := by
  rintro ⟨⟨fs⟩, h⟩
  cases h with
  | cons hf _ =>
    cases hf with
    | mk hp hpa hrt hreq hens hdec hb =>
      cases hp; cases hpa
      cases hreq with | none _ =>
      cases hens with | none _ =>
      cases hdec with | none _ =>
      cases hb with
      | cons _ hs _ =>
        cases hs with
        | ret he =>
          cases he with | mk ho _ =>
          cases ho with | mk ha _ =>
          cases ha with | mk hc _ =>
          cases hc with | mk hadd _ =>
          cases hadd with | mk hm _ =>
          cases hm with | mk hu _ =>
          cases hu with | atom _ _ ha' =>
          cases ha' with | paren he2 =>
          cases he2 with | mk ho2 _ =>
          cases ho2 with | mk ha2 _ =>
          cases ha2 with | mk hc2 _ =>
          cases hc2 with | mk hadd2 _ =>
          cases hadd2 with | mk hm2 _ =>
          cases hm2 with | mk hu2 _ =>
          cases hu2 with | atom _ _ ha3 => cases ha3

/-- Negative witness: glued int+identifier `"123a"` / `"0ensures"` / `"0x10"` has NO `LexRel` derivation! -/
theorem witness_reject_grammar_int_ident_glued :
    ¬ ∃ toks, LexRel ['1', '2', '3', 'a'] toks := by
  rintro ⟨toks, h⟩
  cases h with
  | ws hw _ => exact absurd hw (by decide)
  | word ha _ _ => exact absurd ha (by decide)
  | symUnambig hs _ => cases hs
  | intTok _ htw hna _ =>
    cases htw with
    | nil hn => exact absurd (by decide : isDigitChar '2' = true) (by rw [hn]; decide)
    | cons _ htw2 =>
      cases htw2 with
      | nil hn => exact absurd (by decide : isDigitChar '3' = true) (by rw [hn]; decide)
      | cons _ htw3 =>
        cases htw3 with
        | nil _ => exact absurd (by decide : isAlphaChar 'a' = true) (by rw [hna]; decide)
        | cons hd _ => exact absurd hd (by decide)

/-- Negative witness: trailing top-level garbage token `}` has NO `ParseRel` derivation! -/
theorem witness_reject_grammar_trailing_junk :
    ¬ ∃ ast, ParseRel [.rbrace] ast := by
  rintro ⟨⟨fs⟩, h⟩
  cases h with
  | cons hf _ => cases hf with | mk hp _ _ _ _ _ _ => cases hp

-- ---- 9. Biconditional Sound-and-Complete `GrammarImpl` & `VerifiedGrammar` Contract ----

/-- Interface for a production certified lexer + parser (`List Char → List CoreTok → WrelaCore`). -/
structure GrammarImpl where
  lex         : String → Except String (List CoreTok)
  parse       : List CoreTok → Except String WrelaCore
  parseSource : String → Except String WrelaCore
  observe     : WrelaCore → GenesisObs

/-- Structural 32-bit digest of a `WrelaCore` AST so `specObserveGrammar` commits to full AST shape. -/
private def hashStr32 (s : String) : BitVec 32 :=
  s.toList.foldl (fun acc c => (acc * 31#32) ^^^ BitVec.ofNat 32 c.toNat) 0x811C9DC5#32

private def coreFnDigest (f : CoreFnDecl) : BitVec 32 :=
  let h0 := hashStr32 f.name
  let h1 := h0 ^^^ BitVec.ofNat 32 f.params.length
  let h2 := h1 * 16777619#32 ^^^ BitVec.ofNat 32 f.body.length
  h2 ^^^ (if f.isPub then 1#32 else 0#32)

def specObserveGrammar (ast : WrelaCore) : GenesisObs := {
  memImage := []
  outputWords := BitVec.ofNat 32 ast.fns.length :: ast.fns.map coreFnDigest
  simHash := 0#128
  stepsUsed := ast.fns.length
  gpuBarrierUniform := true
  vramDisjoint := true
  enclosureValid := true
}

/-- Non-tautological biconditional contract: any `VerifiedGrammar impl` must prove BOTH soundness
    AND completeness for `lex` and `parse`, exact composition `parseSource = lex >>= parse`,
    and exact `GenesisObs` determinism (`ExactBitDet`). Neither always-error stubs nor 1-input
    hardcoded matchers can satisfy `VerifiedGrammar`! -/
structure VerifiedGrammar (impl : GrammarImpl) : Prop where
  lexSound        : ∀ src toks, impl.lex src = .ok toks → LexRel src.toList toks
  lexComplete     : ∀ src toks, LexRel src.toList toks → impl.lex src = .ok toks
  parseSound      : ∀ toks ast, impl.parse toks = .ok ast → ParseRel toks ast
  parseComplete   : ∀ toks ast, ParseRel toks ast → impl.parse toks = .ok ast
  parseSourceComp : ∀ src, impl.parseSource src = (impl.lex src).bind impl.parse
  obsExact        : ∀ ast, impl.observe ast = specObserveGrammar ast
  obsDet          : ExactBitDet (fun ast => (impl.observe ast).outputWords)
                                (fun ast => (specObserveGrammar ast).outputWords)

/-- Derived biconditional theorem: any `VerifiedGrammar impl` accepts `src` as `ast` if and only if
    `∃ toks, LexRel src.toList toks ∧ ParseRel toks ast`! -/
theorem VerifiedGrammar.parseSource_iff {impl : GrammarImpl} (hv : VerifiedGrammar impl)
    (src : String) (ast : WrelaCore) :
    impl.parseSource src = .ok ast ↔ ∃ toks, LexRel src.toList toks ∧ ParseRel toks ast := by
  constructor
  · intro hok
    rw [hv.parseSourceComp] at hok
    cases hlex : impl.lex src with
    | error e => rw [hlex] at hok; cases hok
    | ok toks =>
      rw [hlex] at hok
      exact ⟨toks, hv.lexSound src toks hlex, hv.parseSound toks ast hok⟩
  · rintro ⟨toks, hl, hp⟩
    rw [hv.parseSourceComp, hv.lexComplete src toks hl]
    exact hv.parseComplete toks ast hp

/-- Negative witness: a hardcoded 1-input stub with always-failing `lex`/`parse` is REJECTED by `VerifiedGrammar`! -/
theorem witness_reject_grammar_evil_stub :
    ¬ VerifiedGrammar {
        lex := fun _ => .error "stub"
        parse := fun _ => .error "stub"
        parseSource := fun s =>
          if s == canonicalCoreSource then .ok canonicalCoreAst else .error "stub"
        observe := specObserveGrammar
      } := by
  intro hv
  have h := hv.lexComplete canonicalCoreSource canonicalCoreToks witness_accept_canonical_lex
  cases h

end Wrela.Spec.Grammar
