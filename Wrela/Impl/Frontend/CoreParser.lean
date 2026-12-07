/-
Certified Production Core Lexer & Recursive-Descent Parser (`Wrela.Impl.Frontend.CoreParser`).

Zero `Lean.*` imports, zero `partial`, zero `unsafe`, zero wildcards on closed enums.
Implements `Wrela.Spec.Grammar.GrammarImpl` (`runtimeGrammarImpl`) with linear-time fuel-indexed
lexing and deterministic LL(3) recursive-descent parsing whose biconditional soundness AND
completeness wrt `LexRel` and `ParseRel` are proved in `Wrela.Proof.Grammar`.
-/

import Wrela.Spec.Grammar

namespace Wrela.Impl.Frontend.CoreParser

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar

-- ---- 1. Certified Maximal-Munch Lexer (`List Char → Except String (List CoreTok)`) ----

def takeWhileChars (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (t, r) := takeWhileChars p cs
      (c :: t, r)
    else
      ([], c :: cs)

def skipLineComment : List Char → List Char
  | [] => []
  | c :: cs => if c == '\n' then cs else skipLineComment cs

def skipBlockComment : List Char → Except String (List Char)
  | [] => .error "unclosed block comment"
  | c :: cs =>
    if c == '*' then
      match cs with
      | [] => .error "unclosed block comment"
      | c2 :: r2 =>
        if c2 == '/' then .ok r2
        else skipBlockComment (c2 :: r2)
    else
      skipBlockComment cs

def lexCoreFuel : Nat → List Char → Except String (List CoreTok)
  | _, [] => .ok []
  | 0, _ :: _ => .error "lexer fuel exhausted"
  | fuel + 1, c :: cs =>
    if isWsChar c then
      lexCoreFuel fuel cs
    else if isAlphaChar c then
      let (tail, rem) := takeWhileChars isIdentContChar cs
      match lexCoreFuel fuel rem with
      | .ok ts => .ok (classifyCoreWord (String.ofList (c :: tail)) :: ts)
      | .error e => .error e
    else if isDigitChar c then
      let (tail, rem) := takeWhileChars isDigitChar cs
      match rem with
      | next :: _ =>
        if isAlphaChar next then
          .error "malformed integer literal followed immediately by identifier character"
        else
          match lexCoreFuel fuel rem with
          | .ok ts => .ok (.intLit (Int.ofNat (digitsToNat (c :: tail) 0)) :: ts)
          | .error e => .error e
      | [] =>
        match lexCoreFuel fuel [] with
        | .ok ts => .ok (.intLit (Int.ofNat (digitsToNat (c :: tail) 0)) :: ts)
        | .error e => .error e
    else
      match singleUnambigSym? c with
      | some tok =>
        match lexCoreFuel fuel cs with
        | .ok ts => .ok (tok :: ts)
        | .error e => .error e
      | none =>
        if c == '/' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.slash :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '/' then
              lexCoreFuel fuel (skipLineComment rest)
            else if c2 == '*' then
              match skipBlockComment rest with
              | .ok rem => lexCoreFuel fuel rem
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.slash :: ts)
              | .error e => .error e
        else if c == '=' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.eq :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '=' then
              match rest with
              | [] =>
                match lexCoreFuel fuel [] with
                | .ok ts => .ok (.eqEq :: ts)
                | .error e => .error e
              | c3 :: r3 =>
                if c3 == '>' then
                  match lexCoreFuel fuel r3 with
                  | .ok ts => .ok (.implies :: ts)
                  | .error e => .error e
                else
                  match lexCoreFuel fuel (c3 :: r3) with
                  | .ok ts => .ok (.eqEq :: ts)
                  | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.eq :: ts)
              | .error e => .error e
        else if c == '-' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.minus :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '>' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.arrow :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.minus :: ts)
              | .error e => .error e
        else if c == '!' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.bang :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '=' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.bangEq :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.bang :: ts)
              | .error e => .error e
        else if c == '<' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.lt :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '=' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.ltEq :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.lt :: ts)
              | .error e => .error e
        else if c == '>' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.gt :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '=' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.gtEq :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.gt :: ts)
              | .error e => .error e
        else if c == '&' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.amp :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '&' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.andAnd :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.amp :: ts)
              | .error e => .error e
        else if c == '|' then
          match cs with
          | [] =>
            match lexCoreFuel fuel [] with
            | .ok ts => .ok (.pipe :: ts)
            | .error e => .error e
          | c2 :: rest =>
            if c2 == '|' then
              match lexCoreFuel fuel rest with
              | .ok ts => .ok (.orOr :: ts)
              | .error e => .error e
            else
              match lexCoreFuel fuel (c2 :: rest) with
              | .ok ts => .ok (.pipe :: ts)
              | .error e => .error e
        else
          .error s!"unrecognized character '{c}'"

def lexCore (src : String) : Except String (List CoreTok) :=
  let cs := src.toList
  lexCoreFuel (cs.length + 1) cs

-- ---- 2. Certified Deterministic LL(3) Recursive-Descent Parser (`List CoreTok → Except String WrelaCore`) ----

-- Notice: linear fuel bounds (`16 * ts.length + 16` for expressions, `2 * ts.length + 4` for statements,
-- `toks.length + 1` for top-level declarations) are provably sufficient for EVERY `ParseRel` derivation!
-- All matches on `CoreTok` enumerate EVERY constructor explicitly (zero wildcards!).

def isTokImplies : CoreTok → Bool
  | .implies => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .eqEq | .bangEq | .ltEq
  | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokOr : CoreTok → Bool
  | .orOr => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokAnd : CoreTok → Bool
  | .andAnd => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokRparen : CoreTok → Bool
  | .rparen => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokLparen : CoreTok → Bool
  | .lparen => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokRbrace : CoreTok → Bool
  | .rbrace => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokLbrace : CoreTok → Bool
  | .lbrace => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokSemi : CoreTok → Bool
  | .semi => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokComma : CoreTok → Bool
  | .comma => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokElse : CoreTok → Bool
  | .kwElse => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokInvariant : CoreTok → Bool
  | .kwInvariant => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokEq : CoreTok → Bool
  | .eq => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokArrow : CoreTok → Bool
  | .arrow => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokColon : CoreTok → Bool
  | .colon => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokRequires : CoreTok → Bool
  | .kwRequires => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokEnsures : CoreTok → Bool
  | .kwEnsures => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwDecreases | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

def isTokDecreases : CoreTok → Bool
  | .kwDecreases => true
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
  | .kwReturn | .kwRequires | .kwEnsures | .kwInvariant | .kwTrue
  | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
  | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
  | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
  | .slash | .percent | .amp | .pipe | .caret => false

-- Expression recursive-descent parser indexed by strict descending fuel (`fuel = 16 * ts.length + 16`).
-- Using a unified expression fuel that decrements by 1 on every descent step guarantees simple structural
-- induction in Lean 4 without any `WellFounded.fix` overhead, while `16 * ts.length + 16` is provably
-- sufficient for EVERY `ParseExpr` derivation!
mutual
def parseExprFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "expression fuel exhausted"
  | fuel + 1, ts =>
    match parseOrFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseImpliesTailFuel fuel ts1 lhs

def parseImpliesTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "implies fuel exhausted"
  | fuel + 1, ts, lhs =>
    match ts with
    | t :: rest =>
      if isTokImplies t then
        match parseExprFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => .ok (.binOp .implies lhs rhs, ts1)
      else .ok (lhs, t :: rest)
    | [] => .ok (lhs, [])

def parseOrFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "or fuel exhausted"
  | fuel + 1, ts =>
    match parseAndFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseOrTailFuel fuel ts1 lhs

def parseOrTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "or-tail fuel exhausted"
  | fuel + 1, ts, acc =>
    match ts with
    | t :: rest =>
      if isTokOr t then
        match parseAndFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => parseOrTailFuel fuel ts1 (.binOp .or acc rhs)
      else .ok (acc, t :: rest)
    | [] => .ok (acc, [])

def parseAndFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "and fuel exhausted"
  | fuel + 1, ts =>
    match parseCmpFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseAndTailFuel fuel ts1 lhs

def parseAndTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "and-tail fuel exhausted"
  | fuel + 1, ts, acc =>
    match ts with
    | t :: rest =>
      if isTokAnd t then
        match parseCmpFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => parseAndTailFuel fuel ts1 (.binOp .and acc rhs)
      else .ok (acc, t :: rest)
    | [] => .ok (acc, [])

def parseCmpFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "cmp fuel exhausted"
  | fuel + 1, ts =>
    match parseAddFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseCmpTailFuel fuel ts1 lhs

def parseCmpTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "cmp-tail fuel exhausted"
  | fuel + 1, ts, lhs =>
    match ts with
    | t :: rest =>
      match cmpOpOfTok? t with
      | some op =>
        match parseAddFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => .ok (.binOp op lhs rhs, ts1)
      | none => .ok (lhs, t :: rest)
    | [] => .ok (lhs, [])

def parseAddFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "add fuel exhausted"
  | fuel + 1, ts =>
    match parseMulFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseAddTailFuel fuel ts1 lhs

def parseAddTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "add-tail fuel exhausted"
  | fuel + 1, ts, acc =>
    match ts with
    | t :: rest =>
      match addOpOfTok? t with
      | some op =>
        match parseMulFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => parseAddTailFuel fuel ts1 (.binOp op acc rhs)
      | none => .ok (acc, t :: rest)
    | [] => .ok (acc, [])

def parseMulFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "mul fuel exhausted"
  | fuel + 1, ts =>
    match parseUnaryFuel fuel ts with
    | .error e => .error e
    | .ok (lhs, ts1) => parseMulTailFuel fuel ts1 lhs

def parseMulTailFuel : Nat → List CoreTok → CoreExpr → Except String (CoreExpr × List CoreTok)
  | 0, _, _ => .error "mul-tail fuel exhausted"
  | fuel + 1, ts, acc =>
    match ts with
    | t :: rest =>
      match mulOpOfTok? t with
      | some op =>
        match parseUnaryFuel fuel rest with
        | .error e => .error e
        | .ok (rhs, ts1) => parseMulTailFuel fuel ts1 (.binOp op acc rhs)
      | none => .ok (acc, t :: rest)
    | [] => .ok (acc, [])

def parseUnaryFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "unary fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "unexpected EOF in unary expression"
    | t :: rest =>
      match t with
      | .minus =>
        match parseUnaryFuel fuel rest with
        | .error e => .error e
        | .ok (e, ts1) => .ok (.unOp .neg e, ts1)
      | .bang =>
        match parseUnaryFuel fuel rest with
        | .error e => .error e
        | .ok (e, ts1) => .ok (.unOp .not e, ts1)
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
      | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
      | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
      | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
      | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .plus | .star | .slash
      | .percent | .amp | .pipe | .caret =>
        parseAtomFuel fuel (t :: rest)

def parseAtomFuel : Nat → List CoreTok → Except String (CoreExpr × List CoreTok)
  | 0, _ => .error "atom fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "unexpected EOF in atom"
    | t :: rest =>
      match t with
      | .intLit n => .ok (.litInt n, rest)
      | .kwTrue => .ok (.litBool true, rest)
      | .kwFalse => .ok (.litBool false, rest)
      | .lparen =>
        match parseExprFuel fuel rest with
        | .error e => .error e
        | .ok (e, r1) =>
          match r1 with
          | t2 :: ts1 => if isTokRparen t2 then .ok (e, ts1) else .error "expected ')'"
          | [] => .error "expected ')'"
      | .ident nm =>
        match rest with
        | t2 :: rest2 =>
          if isTokLparen t2 then
            match parseArgListFuel fuel rest2 with
            | .error e => .error e
            | .ok (args, ts1) => .ok (.call nm args, ts1)
          else .ok (.var nm, t2 :: rest2)
        | [] => .ok (.var nm, [])
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
      | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwI64
      | .kwF32 | .kwBool | .rparen | .lbrace | .rbrace | .comma | .colon | .semi
      | .arrow | .implies | .eqEq | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq
      | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash | .percent
      | .amp | .pipe | .caret =>
        .error "unexpected token in atom"

def parseArgListFuel : Nat → List CoreTok → Except String (List CoreExpr × List CoreTok)
  | 0, _ => .error "arglist fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "expected ')' or argument"
    | t :: rest =>
      if isTokRparen t then .ok ([], rest)
      else
        match parseExprFuel fuel (t :: rest) with
        | .error e => .error e
        | .ok (e, ts1) =>
          match parseArgTailFuel fuel ts1 with
          | .error err => .error err
          | .ok (es, ts2) => .ok (e :: es, ts2)

def parseArgTailFuel : Nat → List CoreTok → Except String (List CoreExpr × List CoreTok)
  | 0, _ => .error "argtail fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "expected ',' or ')'"
    | t :: rest =>
      if isTokRparen t then .ok ([], rest)
      else if isTokComma t then
        match parseExprFuel fuel rest with
        | .error e => .error e
        | .ok (e, ts1) =>
          match parseArgTailFuel fuel ts1 with
          | .error err => .error err
          | .ok (es, ts2) => .ok (e :: es, ts2)
      else .error "expected ',' or ')'"
end

/-- Top-level expression parser giving generous guaranteed-sufficient fuel `16 * ts.length + 16`. -/
def parseExpr (ts : List CoreTok) : Except String (CoreExpr × List CoreTok) :=
  parseExprFuel (16 * ts.length + 16) ts

-- Statement & block recursive-descent parser (fuel = 2 * ts.length + 4).
mutual
def parseStmtFuel : Nat → List CoreTok → Except String (CoreStmt × List CoreTok)
  | 0, _ => .error "stmt fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "unexpected EOF in statement"
    | t :: rest =>
      match t with
      | .kwLet =>
        match rest with
        | tNm :: tEq :: rest2 =>
          match tNm with
          | .ident nm =>
            if isTokEq tEq then
              match parseExpr rest2 with
              | .error e => .error e
              | .ok (rhs, r1) =>
                match r1 with
                | tS :: ts1 => if isTokSemi tS then .ok (.letBind nm rhs, ts1) else .error "expected ';'"
                | [] => .error "expected ';'"
            else .error "expected '=' after let name"
          | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
          | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
          | .kwFalse | .kwI64 | .kwF32 | .kwBool | .intLit _ | .lparen | .rparen
          | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq
          | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang
          | .plus | .minus | .star | .slash | .percent | .amp | .pipe | .caret =>
            .error "expected identifier after let"
        | _ => .error "malformed let statement"
      | .ident nm =>
        match rest with
        | tEq :: rest2 =>
          if isTokEq tEq then
            match parseExpr rest2 with
            | .error e => .error e
            | .ok (rhs, r1) =>
              match r1 with
              | tS :: ts1 => if isTokSemi tS then .ok (.assign nm rhs, ts1) else .error "expected ';'"
              | [] => .error "expected ';'"
          else .error "expected '=' in assignment"
        | [] => .error "expected '=' in assignment"
      | .kwReturn =>
        match parseExpr rest with
        | .error e => .error e
        | .ok (e, r1) =>
          match r1 with
          | tS :: ts1 => if isTokSemi tS then .ok (.ret e, ts1) else .error "expected ';'"
          | [] => .error "expected ';'"
      | .kwIf =>
        match parseExpr rest with
        | .error e => .error e
        | .ok (cond, r1) =>
          match r1 with
          | tLb :: ts1 =>
            if isTokLbrace tLb then
              match parseStmtsFuel fuel ts1 with
              | .error e => .error e
              | .ok (tb, r2) =>
                match r2 with
                | tRb :: ts2 =>
                  if isTokRbrace tRb then
                    match ts2 with
                    | tEl :: r3 =>
                      if isTokElse tEl then
                        match r3 with
                        | tLb2 :: ts3 =>
                          if isTokLbrace tLb2 then
                            match parseStmtsFuel fuel ts3 with
                            | .error e => .error e
                            | .ok (eb, r4) =>
                              match r4 with
                              | tRb2 :: ts4 =>
                                if isTokRbrace tRb2 then .ok (.ifStmt cond tb eb, ts4)
                                else .error "expected '}' after else body"
                              | [] => .error "expected '}' after else body"
                          else .error "expected '{' after else"
                        | [] => .error "expected '{' after else"
                      else .ok (.ifStmt cond tb [], tEl :: r3)
                    | [] => .ok (.ifStmt cond tb [], [])
                  else .error "expected '}' after if body"
                | [] => .error "expected '}' after if body"
            else .error "expected '{' after if condition"
          | [] => .error "expected '{' after if condition"
      | .kwWhile =>
        match parseExpr rest with
        | .error e => .error e
        | .ok (cond, r1) =>
          match r1 with
          | tNext :: ts1 =>
            if isTokInvariant tNext then
              match parseExpr ts1 with
              | .error e => .error e
              | .ok (inv, r2) =>
                match r2 with
                | tLb :: ts2 =>
                  if isTokLbrace tLb then
                    match parseStmtsFuel fuel ts2 with
                    | .error e => .error e
                    | .ok (body, r3) =>
                      match r3 with
                      | tRb :: ts3 =>
                        if isTokRbrace tRb then .ok (.whileStmt cond (some inv) body, ts3)
                        else .error "expected '}' after while body"
                      | [] => .error "expected '}' after while body"
                  else .error "expected '{' after invariant"
                | [] => .error "expected '{' after invariant"
            else if isTokLbrace tNext then
              match parseStmtsFuel fuel ts1 with
              | .error e => .error e
              | .ok (body, r2) =>
                match r2 with
                | tRb :: ts2 =>
                  if isTokRbrace tRb then .ok (.whileStmt cond none body, ts2)
                  else .error "expected '}' after while body"
                | [] => .error "expected '}' after while body"
            else .error "expected 'invariant' or '{' after while condition"
          | [] => .error "expected '{' after while condition"
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwElse | .kwRequires | .kwEnsures
      | .kwDecreases | .kwInvariant | .kwTrue | .kwFalse | .kwI64 | .kwF32 | .kwBool
      | .intLit _ | .lparen | .rparen | .lbrace | .rbrace | .comma | .colon | .semi
      | .arrow | .implies | .eqEq | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq
      | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash | .percent
      | .amp | .pipe | .caret =>
        .error "unexpected token at start of statement"

def parseStmtsFuel : Nat → List CoreTok → Except String (List CoreStmt × List CoreTok)
  | 0, _ => .error "stmts fuel exhausted"
  | fuel + 1, ts =>
    match ts with
    | [] => .error "unexpected EOF inside block (expected '}')"
    | t :: rest =>
      if isTokRbrace t then .ok ([], t :: rest)
      else
        match parseStmtFuel fuel (t :: rest) with
        | .error e => .error e
        | .ok (s, ts1) =>
          match parseStmtsFuel fuel ts1 with
          | .error e => .error e
          | .ok (ss, ts2) => .ok (s :: ss, ts2)
end

def parseStmts (ts : List CoreTok) : Except String (List CoreStmt × List CoreTok) :=
  parseStmtsFuel (2 * ts.length + 4) ts

-- Parameter list parser
def parseParamTail : List CoreTok → Except String (List CoreParam × List CoreTok)
  | [] => .error "unexpected EOF in parameter list"
  | t :: rest =>
    if isTokRparen t then .ok ([], rest)
    else if isTokComma t then
      match rest with
      | tNm :: tCol :: tTy :: rest2 =>
        match tNm with
        | .ident nm =>
          if isTokColon tCol then
            match tyOfTok? tTy with
            | some ty =>
              match parseParamTail rest2 with
              | .error e => .error e
              | .ok (ps, rem) => .ok ({ name := nm, ty := ty } :: ps, rem)
            | none => .error "expected parameter type"
          else .error "expected ':' after parameter name"
        | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
        | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
        | .kwFalse | .kwI64 | .kwF32 | .kwBool | .intLit _ | .lparen | .rparen
        | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq
        | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang
        | .plus | .minus | .star | .slash | .percent | .amp | .pipe | .caret =>
          .error "expected parameter name"
      | _ => .error "malformed parameter"
    else .error "expected ',' or ')' in parameter list"

def parseParams : List CoreTok → Except String (List CoreParam × List CoreTok)
  | [] => .error "unexpected EOF in parameter list"
  | t :: rest =>
    match t with
    | .rparen => .ok ([], rest)
    | .ident nm =>
      match rest with
      | tCol :: tTy :: rest2 =>
        if isTokColon tCol then
          match tyOfTok? tTy with
          | some ty =>
            match parseParamTail rest2 with
            | .error e => .error e
            | .ok (ps, rem) => .ok ({ name := nm, ty := ty } :: ps, rem)
          | none => .error "expected parameter type"
        else .error "expected ':' after parameter name"
      | _ => .error "malformed parameter list"
    | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
    | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
    | .kwFalse | .kwI64 | .kwF32 | .kwBool | .intLit _ | .lparen | .lbrace | .rbrace
    | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq | .ltEq | .gtEq
    | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash
    | .percent | .amp | .pipe | .caret =>
      .error "malformed parameter list"

def parseOptReq : List CoreTok → Except String (Option CoreExpr × List CoreTok)
  | [] => .ok (none, [])
  | t :: rest =>
    if isTokRequires t then
      match parseExpr rest with
      | .error e => .error e
      | .ok (e, rem) => .ok (some e, rem)
    else .ok (none, t :: rest)

def parseOptEns : List CoreTok → Except String (Option CoreExpr × List CoreTok)
  | [] => .ok (none, [])
  | t :: rest =>
    if isTokEnsures t then
      match parseExpr rest with
      | .error e => .error e
      | .ok (e, rem) => .ok (some e, rem)
    else .ok (none, t :: rest)

def parseOptDec : List CoreTok → Except String (Option CoreExpr × List CoreTok)
  | [] => .ok (none, [])
  | t :: rest =>
    if isTokDecreases t then
      match parseExpr rest with
      | .error e => .error e
      | .ok (e, rem) => .ok (some e, rem)
    else .ok (none, t :: rest)

def parseFnPrefix (ts : List CoreTok) : Except String (Bool × FnKind × List CoreTok) :=
  match ts with
  | [] => .error "unexpected EOF at function declaration"
  | t0 :: r0 =>
    match t0 with
    | .kwPub =>
      match r0 with
      | [] => .error "expected 'fn', 'field fn', or 'fiber fn' after 'pub'"
      | t1 :: r1 =>
        match t1 with
        | .kwFn => .ok (true, .regularFn, r1)
        | .kwField =>
          match r1 with
          | t2 :: r2 =>
            match t2 with
            | .kwFn => .ok (true, .fieldFn, r2)
            | .kwPub | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
            | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
            | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
            | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
            | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
            | .slash | .percent | .amp | .pipe | .caret => .error "expected 'fn' after 'field'"
          | [] => .error "expected 'fn' after 'field'"
        | .kwFiber =>
          match r1 with
          | t2 :: r2 =>
            match t2 with
            | .kwFn => .ok (true, .fiberFn, r2)
            | .kwPub | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
            | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
            | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
            | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
            | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
            | .slash | .percent | .amp | .pipe | .caret => .error "expected 'fn' after 'fiber'"
          | [] => .error "expected 'fn' after 'fiber'"
        | .kwPub | .kwLet | .kwIf | .kwElse | .kwWhile | .kwReturn | .kwRequires | .kwEnsures
        | .kwDecreases | .kwInvariant | .kwTrue | .kwFalse | .kwI64 | .kwF32 | .kwBool
        | .ident _ | .intLit _ | .lparen | .rparen | .lbrace | .rbrace | .comma | .colon
        | .semi | .arrow | .implies | .eqEq | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq
        | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash | .percent | .amp
        | .pipe | .caret => .error "expected 'fn', 'field', or 'fiber' after 'pub'"
    | .kwFn => .ok (false, .regularFn, r0)
    | .kwField =>
      match r0 with
      | t1 :: r1 =>
        match t1 with
        | .kwFn => .ok (false, .fieldFn, r1)
        | .kwPub | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
        | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
        | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
        | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
        | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
        | .slash | .percent | .amp | .pipe | .caret => .error "expected 'fn' after 'field'"
      | [] => .error "expected 'fn' after 'field'"
    | .kwFiber =>
      match r0 with
      | t1 :: r1 =>
        match t1 with
        | .kwFn => .ok (false, .fiberFn, r1)
        | .kwPub | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
        | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
        | .kwFalse | .kwI64 | .kwF32 | .kwBool | .ident _ | .intLit _ | .lparen | .rparen
        | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq | .bangEq
        | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang | .plus | .minus | .star
        | .slash | .percent | .amp | .pipe | .caret => .error "expected 'fn' after 'fiber'"
      | [] => .error "expected 'fn' after 'fiber'"
    | .kwLet | .kwIf | .kwElse | .kwWhile | .kwReturn | .kwRequires | .kwEnsures
    | .kwDecreases | .kwInvariant | .kwTrue | .kwFalse | .kwI64 | .kwF32 | .kwBool
    | .ident _ | .intLit _ | .lparen | .rparen | .lbrace | .rbrace | .comma | .colon
    | .semi | .arrow | .implies | .eqEq | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq
    | .andAnd | .orOr | .bang | .plus | .minus | .star | .slash | .percent | .amp
    | .pipe | .caret => .error "expected function declaration"

def parseFn (ts : List CoreTok) : Except String (CoreFnDecl × List CoreTok) :=
  match parseFnPrefix ts with
  | .error e => .error e
  | .ok (isPub, kind, r0) =>
    match r0 with
    | tNm :: tLp :: ts0 =>
      match tNm with
      | .ident nm =>
        if isTokLparen tLp then
          match parseParams ts0 with
          | .error e => .error e
          | .ok (params, r1) =>
            match r1 with
            | tArr :: tRet :: ts1 =>
              if isTokArrow tArr then
                match tyOfTok? tRet with
                | some retTy =>
                  match parseOptReq ts1 with
                  | .error e => .error e
                  | .ok (req, ts2) =>
                    match parseOptEns ts2 with
                    | .error e => .error e
                    | .ok (ens, ts3) =>
                      match parseOptDec ts3 with
                      | .error e => .error e
                      | .ok (dec, r2) =>
                        match r2 with
                        | tLb :: ts4 =>
                          if isTokLbrace tLb then
                            match parseStmts ts4 with
                            | .error e => .error e
                            | .ok (body, r3) =>
                              match r3 with
                              | tRb :: ts5 =>
                                if isTokRbrace tRb then
                                  .ok ({
                                    isPub := isPub, kind := kind, name := nm, params := params,
                                    retTy := retTy, requiresClause := req, ensuresClause := ens,
                                    decreasesClause := dec, body := body
                                  }, ts5)
                                else .error "expected '}' after function body"
                              | [] => .error "expected '}' after function body"
                          else .error "expected '{' before function body"
                        | [] => .error "expected '{' before function body"
                | none => .error "expected return type"
              else .error "expected '->' before return type"
            | _ => .error "expected '-> <type>'"
        else .error "expected '(' after function name"
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwLet | .kwIf | .kwElse | .kwWhile
      | .kwReturn | .kwRequires | .kwEnsures | .kwDecreases | .kwInvariant | .kwTrue
      | .kwFalse | .kwI64 | .kwF32 | .kwBool | .intLit _ | .lparen | .rparen
      | .lbrace | .rbrace | .comma | .colon | .semi | .arrow | .implies | .eqEq
      | .bangEq | .ltEq | .gtEq | .lt | .gt | .eq | .andAnd | .orOr | .bang
      | .plus | .minus | .star | .slash | .percent | .amp | .pipe | .caret =>
        .error "expected function name"
    | _ => .error "expected function name and '('"

def parseFnListFuel : Nat → List CoreTok → Except String (List CoreFnDecl)
  | _, [] => .ok []
  | 0, _ :: _ => .error "program fuel exhausted"
  | fuel + 1, ts =>
    match parseFn ts with
    | .error e => .error e
    | .ok (f, ts1) =>
      match parseFnListFuel fuel ts1 with
      | .error e => .error e
      | .ok fs => .ok (f :: fs)

def parseCoreToks (toks : List CoreTok) : Except String WrelaCore :=
  match parseFnListFuel (toks.length + 1) toks with
  | .error e => .error e
  | .ok fs => .ok { fns := fs }

def parseCoreSource (src : String) : Except String WrelaCore :=
  (lexCore src).bind parseCoreToks

/-- Production `GrammarImpl` verified biconditionally in `Wrela.Proof.Grammar`! -/
def runtimeGrammarImpl : GrammarImpl := {
  lex := lexCore
  parse := parseCoreToks
  parseSource := parseCoreSource
  observe := specObserveGrammar
}

end Wrela.Impl.Frontend.CoreParser
