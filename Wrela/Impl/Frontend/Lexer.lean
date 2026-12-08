/-
Pure `.wrela` Lexer (`Wrela.Impl.Frontend.Lexer`).

Zero `Lean.*` imports, zero C/FFI, total fuel-bounded scanner producing tokens with line numbers
for Pure `.wrela` modules (`lib/`, `game/`), including hexadecimal (`0x...`), binary (`0b...`),
scientific notation (`1.0e-5`, `1e6`), SI numeric suffixes (`cm`, `mm`, `m`, `ms`, `s`, `rad`,
`kg`, `K`), contract keywords (`requires`, `ensures`, `decreases`, `modifies`, `invariant`,
`prove`), attributes (`@test`, `#replay`), and `//` / `/* */` comments.
-/

import Wrela.Impl.Frontend.SemaTypes

namespace Wrela.Impl.Frontend.Lexer

open Wrela.Impl.Frontend.SemaTypes

inductive TokKind where
  | kwPub
  | kwFn
  | kwField
  | kwFiber
  | kwStruct
  | kwEnum
  | kwConst
  | kwUse
  | kwLet
  | kwVar
  | kwIf
  | kwElse
  | kwFor
  | kwWhile
  | kwReturn
  | kwYield
  | kwRequires
  | kwEnsures
  | kwDecreases
  | kwModifies
  | kwInvariant
  | kwProve
  | kwTrue
  | kwFalse
  | attrTest
  | attrReplay
  | ident (s : String)
  | intLit (v : Int) (unit : UnitKind)
  | floatLit (raw : String) (unit : UnitKind)
  | strLit (s : String)
  | sym (s : String)
  deriving DecidableEq

structure Token where
  kind : TokKind
  line : Nat
  deriving DecidableEq

def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def isHexDigit (c : Char) : Bool :=
  c.isDigit || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')

def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if c >= 'a' && c <= 'f' then 10 + (c.toNat - 'a'.toNat)
  else if c >= 'A' && c <= 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def classifyWord (w : String) : TokKind :=
  if w == "pub" then .kwPub
  else if w == "fn" then .kwFn
  else if w == "field" then .kwField
  else if w == "fiber" then .kwFiber
  else if w == "struct" then .kwStruct
  else if w == "enum" then .kwEnum
  else if w == "const" then .kwConst
  else if w == "use" then .kwUse
  else if w == "let" then .kwLet
  else if w == "var" then .kwVar
  else if w == "if" then .kwIf
  else if w == "else" then .kwElse
  else if w == "for" then .kwFor
  else if w == "while" then .kwWhile
  else if w == "return" then .kwReturn
  else if w == "yield" then .kwYield
  else if w == "requires" then .kwRequires
  else if w == "ensures" then .kwEnsures
  else if w == "decreases" then .kwDecreases
  else if w == "modifies" then .kwModifies
  else if w == "invariant" then .kwInvariant
  else if w == "prove" then .kwProve
  else if w == "true" then .kwTrue
  else if w == "false" then .kwFalse
  else .ident w

def parseUnitSuffix (s : String) : UnitKind :=
  if s == "m" then .meter
  else if s == "cm" then .cm
  else if s == "mm" then .mm
  else if s == "s" then .second
  else if s == "ms" then .ms
  else if s == "rad" then .rad
  else if s == "kg" then .kg
  else if s == "K" then .kelvin
  else .dimless

private def scanLineComment (cs : List Char) (line : Nat) : List Char × Nat :=
  match cs with
  | [] => ([], line)
  | '\n' :: rest => (rest, line + 1)
  | _ :: rest => scanLineComment rest line

private def scanBlockComment (cs : List Char) (line : Nat) : List Char × Nat × Bool :=
  match cs with
  | [] => ([], line, false)
  | '*' :: '/' :: rest => (rest, line, true)
  | '\n' :: rest => scanBlockComment rest (line + 1)
  | _ :: rest => scanBlockComment rest line

private def scanStringLit (cs : List Char) (acc : List Char) (line : Nat) : String × List Char × Nat × Bool :=
  match cs with
  | [] => (String.ofList acc.reverse, [], line, false)
  | '"' :: rest => (String.ofList acc.reverse, rest, line, true)
  | '\\' :: '\n' :: rest => scanStringLit rest ('\n' :: acc) (line + 1)
  | '\\' :: c :: rest => scanStringLit rest (c :: acc) line
  | '\n' :: rest => scanStringLit rest ('\n' :: acc) (line + 1)
  | c :: rest => scanStringLit rest (c :: acc) line

private def takeWhileChars (p : Char → Bool) (cs : List Char) (acc : List Char) : String × List Char :=
  match cs with
  | c :: rest => if p c then takeWhileChars p rest (c :: acc) else (String.ofList acc.reverse, cs)
  | [] => (String.ofList acc.reverse, [])

private def parseNatChars (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    if c.isDigit then acc * 10 + (c.toNat - '0'.toNat) else acc) 0

private def parseHexChars (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    if isHexDigit c then acc * 16 + hexDigitVal c else acc) 0

private def parseBinChars (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    if c == '0' then acc * 2 else if c == '1' then acc * 2 + 1 else acc) 0

/-- Scan optional scientific exponent `('e'|'E') ('+'|'-')? digits`. -/
private def scanSciExp (cs : List Char) : Option (String × List Char) :=
  match cs with
  | e :: sign :: d :: rest =>
    if (e == 'e' || e == 'E') && (sign == '+' || sign == '-') && d.isDigit then
      let (digs, after) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (d :: rest) []
      some (String.singleton e ++ String.singleton sign ++ digs, after)
    else if (e == 'e' || e == 'E') && sign.isDigit then
      let (digs, after) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (sign :: d :: rest) []
      some (String.singleton e ++ digs, after)
    else none
  | e :: d :: rest =>
    if (e == 'e' || e == 'E') && d.isDigit then
      let (digs, after) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (d :: rest) []
      some (String.singleton e ++ digs, after)
    else none
  | _ => none

private def lexAux (fuel : Nat) (cs : List Char) (line : Nat) (acc : List Token)
    (errs : List String) : List Token × List String :=
  match fuel, cs with
  | 0, _ => (acc.reverse, errs.reverse)
  | _, [] => (acc.reverse, errs.reverse)
  | fuel + 1, c :: rest =>
    if c == '\n' then
      lexAux fuel rest (line + 1) acc errs
    else if c == ' ' || c == '\t' || c == '\r' then
      lexAux fuel rest line acc errs
    else if c == '/' then
      match rest with
      | '/' :: r2 =>
        let (after, line') := scanLineComment r2 line
        lexAux fuel after line' acc errs
      | '*' :: r2 =>
        let (after, line', closed) := scanBlockComment r2 line
        let errs' := if closed then errs else s!"unclosed block comment at line {line}" :: errs
        lexAux fuel after line' acc errs'
      | _ => lexAux fuel rest line ({ kind := .sym "/", line } :: acc) errs
    else if c == '"' then
      let (s, after, line', closed) := scanStringLit rest [] line
      let errs' := if closed then errs else s!"unclosed string literal at line {line}" :: errs
      lexAux fuel after line' ({ kind := .strLit s, line } :: acc) errs'
    else if c == '@' then
      let (w, after) := takeWhileChars isIdentCont rest []
      let tk := if w == "test" then .attrTest else .ident ("@" ++ w)
      lexAux fuel after line ({ kind := tk, line } :: acc) errs
    else if c == '#' then
      let (w, after) := takeWhileChars isIdentCont rest []
      let tk := if w == "replay" then .attrReplay else .ident ("#" ++ w)
      lexAux fuel after line ({ kind := tk, line } :: acc) errs
    else if isIdentStart c then
      let (w, after) := takeWhileChars isIdentCont (c :: rest) []
      lexAux fuel after line ({ kind := classifyWord w, line } :: acc) errs
    else if c == '0' then
      match rest with
      | 'x' :: r2 | 'X' :: r2 =>
        let (hexPart, afterHex) := takeWhileChars (fun ch => isHexDigit ch || ch == '_') r2 []
        let hasDig := hexPart.toList.any isHexDigit
        let errs' := if hasDig then errs else s!"empty hex literal at line {line}" :: errs
        lexAux fuel afterHex line ({ kind := .intLit (Int.ofNat (parseHexChars hexPart)) .dimless, line } :: acc) errs'
      | 'b' :: r2 | 'B' :: r2 =>
        let (binPart, afterBin) := takeWhileChars (fun ch => ch == '0' || ch == '1' || ch == '_') r2 []
        let hasDig := binPart.toList.any (fun ch => ch == '0' || ch == '1')
        let errs' := if hasDig then errs else s!"empty binary literal at line {line}" :: errs
        lexAux fuel afterBin line ({ kind := .intLit (Int.ofNat (parseBinChars binPart)) .dimless, line } :: acc) errs'
      | _ =>
        let (intPart, afterInt) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (c :: rest) []
        match afterInt with
        | '.' :: d :: r2 =>
          if d.isDigit then
            let (fracPart, afterFrac) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (d :: r2) []
            let (rawNum, afterSci) :=
              match scanSciExp afterFrac with
              | some (expStr, rem) => (intPart ++ "." ++ fracPart ++ expStr, rem)
              | none => (intPart ++ "." ++ fracPart, afterFrac)
            let (suf, afterSuf) := takeWhileChars isIdentStart afterSci []
            lexAux fuel afterSuf line ({ kind := .floatLit rawNum (parseUnitSuffix suf), line } :: acc) errs
          else
            let (suf, afterSuf) := takeWhileChars isIdentStart afterInt []
            lexAux fuel afterSuf line ({ kind := .intLit (Int.ofNat (parseNatChars intPart)) (parseUnitSuffix suf), line } :: acc) errs
        | _ =>
          match scanSciExp afterInt with
          | some (expStr, rem) =>
            let (suf, afterSuf) := takeWhileChars isIdentStart rem []
            lexAux fuel afterSuf line ({ kind := .floatLit (intPart ++ expStr) (parseUnitSuffix suf), line } :: acc) errs
          | none =>
            let (suf, afterSuf) := takeWhileChars isIdentStart afterInt []
            lexAux fuel afterSuf line ({ kind := .intLit (Int.ofNat (parseNatChars intPart)) (parseUnitSuffix suf), line } :: acc) errs
    else if c.isDigit then
      let (intPart, afterInt) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (c :: rest) []
      match afterInt with
      | '.' :: d :: r2 =>
        if d.isDigit then
          let (fracPart, afterFrac) := takeWhileChars (fun ch => ch.isDigit || ch == '_') (d :: r2) []
          let (rawNum, afterSci) :=
            match scanSciExp afterFrac with
            | some (expStr, rem) => (intPart ++ "." ++ fracPart ++ expStr, rem)
            | none => (intPart ++ "." ++ fracPart, afterFrac)
          let (suf, afterSuf) := takeWhileChars isIdentStart afterSci []
          lexAux fuel afterSuf line ({ kind := .floatLit rawNum (parseUnitSuffix suf), line } :: acc) errs
        else
          let (suf, afterSuf) := takeWhileChars isIdentStart afterInt []
          lexAux fuel afterSuf line ({ kind := .intLit (Int.ofNat (parseNatChars intPart)) (parseUnitSuffix suf), line } :: acc) errs
      | _ =>
        match scanSciExp afterInt with
        | some (expStr, rem) =>
          let (suf, afterSuf) := takeWhileChars isIdentStart rem []
          lexAux fuel afterSuf line ({ kind := .floatLit (intPart ++ expStr) (parseUnitSuffix suf), line } :: acc) errs
        | none =>
          let (suf, afterSuf) := takeWhileChars isIdentStart afterInt []
          lexAux fuel afterSuf line ({ kind := .intLit (Int.ofNat (parseNatChars intPart)) (parseUnitSuffix suf), line } :: acc) errs
    else
      match c, rest with
      | ':', ':' :: r2 => lexAux fuel r2 line ({ kind := .sym "::", line } :: acc) errs
      | '-', '>' :: r2 => lexAux fuel r2 line ({ kind := .sym "->", line } :: acc) errs
      | '=', '=' :: '>' :: r3 => lexAux fuel r3 line ({ kind := .sym "==>", line } :: acc) errs
      | '=', '>' :: r2 => lexAux fuel r2 line ({ kind := .sym "=>", line } :: acc) errs
      | '=', '=' :: r2 => lexAux fuel r2 line ({ kind := .sym "==", line } :: acc) errs
      | '!', '=' :: r2 => lexAux fuel r2 line ({ kind := .sym "!=", line } :: acc) errs
      | '<', '=' :: r2 => lexAux fuel r2 line ({ kind := .sym "<=", line } :: acc) errs
      | '>', '=' :: r2 => lexAux fuel r2 line ({ kind := .sym ">=", line } :: acc) errs
      | '&', '&' :: r2 => lexAux fuel r2 line ({ kind := .sym "&&", line } :: acc) errs
      | '|', '|' :: r2 => lexAux fuel r2 line ({ kind := .sym "||", line } :: acc) errs
      | '<', '<' :: r2 => lexAux fuel r2 line ({ kind := .sym "<<", line } :: acc) errs
      | '>', '>' :: r2 => lexAux fuel r2 line ({ kind := .sym ">>", line } :: acc) errs
      | '.', '.' :: r2 => lexAux fuel r2 line ({ kind := .sym "..", line } :: acc) errs
      | _, _ => lexAux fuel rest line ({ kind := .sym (String.singleton c), line } :: acc) errs

/-- Tokenize Pure `.wrela` source text, reporting unclosed comments/strings and empty hex/bin literals. -/
def lexWrelaChecked (src : String) : List Token × List String :=
  let cs := src.toList
  lexAux (cs.length + 1) cs 1 [] []

/-- Tokenize Pure `.wrela` source text into a token stream. -/
def lexWrela (src : String) : List Token :=
  (lexWrelaChecked src).1

end Wrela.Impl.Frontend.Lexer
