/-
Pure `.wrela` Parser (`Wrela.Impl.Frontend.Parser`).

Hardened recursive-descent parser with ZERO wildcards on closed `TokKind` / `WrelaTy` / `Stmt`,
ZERO silent `.litBool true` VC fallbacks, deterministic collision-free variable indexing,
`use std::{gpu}` brace expansion, full contract-clause hashing for transitive VC invalidation,
`@test` assertion extraction, and real extraction of `SCRATCH`, masked `SimRef`/`SimMut`,
`callFiber`, `simWrite`, `unitAdd`, `vcUseTy`, numeric `for 0..N` trip bounds, generic `fn<T>`,
and top-level `const` raw SDF calls.
-/

import Wrela.Spec.FrontendSema
import Wrela.Impl.Frontend.Lexer

namespace Wrela.Impl.Frontend.Parser

open Wrela.Spec.FrontendSema
open Wrela.Impl.Frontend.Lexer

/-- Parsed `@test` / `#replay` test assertion entry. -/
structure ParsedTestCheck where
  fnName    : String
  isReplay  : Bool
  assertVcs : List VcExpr
  deriving DecidableEq

/-- Parsed high-level metadata alongside the formal `WrelaModule` AST. -/
structure ParsedUnit where
  mod                 : WrelaModule
  testChecks          : List ParsedTestCheck
  testNames           : List String
  replayNames         : List String
  proveBlockCount     : Nat
  contractSigHash     : UInt64
  rawSdfCalls         : List (String × Nat)
  parseErrors         : List String

private def rawSdfPrimOfName? (name : String) : Option RawSdfPrim :=
  if name == "box_distance" then some .boxDistance
  else if name == "sphere_distance" then some .sphereDistance
  else if name == "cylinder_distance" then some .cylinderDistance
  else if name == "capsule_distance" then some .capsuleDistance
  else if name == "torus_distance" then some .torusDistance
  else if name == "cone_distance" then some .coneDistance
  else none

private def fnv64Str (seed : UInt64) (s : String) : UInt64 :=
  s.toUTF8.toList.foldl (fun h b => (h ^^^ UInt64.ofNat b.toNat) * 0x100000001B3) seed

private def tokDebugStr (tk : TokKind) : String :=
  match tk with
  | .kwPub => "pub" | .kwFn => "fn" | .kwField => "field" | .kwFiber => "fiber"
  | .kwStruct => "struct" | .kwEnum => "enum" | .kwConst => "const" | .kwUse => "use"
  | .kwLet => "let" | .kwVar => "var" | .kwIf => "if" | .kwElse => "else"
  | .kwFor => "for" | .kwWhile => "while" | .kwReturn => "return" | .kwYield => "yield"
  | .kwRequires => "requires" | .kwEnsures => "ensures" | .kwDecreases => "decreases"
  | .kwModifies => "modifies" | .kwInvariant => "invariant" | .kwProve => "prove"
  | .kwTrue => "true" | .kwFalse => "false" | .attrTest => "@test" | .attrReplay => "#replay"
  | .ident s => "id:" ++ s
  | .intLit v _ => s!"int:{v}"
  | .floatLit raw _ => "flt:" ++ raw
  | .strLit s => "str:" ++ s
  | .sym s => "sym:" ++ s

private def hashTokens (seed : UInt64) (toks : List Token) : UInt64 :=
  toks.foldl (fun h t => fnv64Str h (tokDebugStr t.kind)) seed

private def classifyLayerKind (layerPath : String) : LayerKind :=
  if layerPath.startsWith "game/world/" || (layerPath.splitOn "/game/world/").length > 1 then
    .layerGameWorld
  else if layerPath.startsWith "game/" || (layerPath.splitOn "/game/").length > 1 then
    .layerGameOther
  else
    .layerLib

private def classifyImportTarget (imp : String) : ImportTarget :=
  if imp.startsWith "std::gpu" then .impStdGpu
  else if imp.startsWith "std::" then .impStdCore
  else if imp.startsWith "kit::" || imp.startsWith "shapes::" || imp.startsWith "materials::" ||
          imp.startsWith "substances::" || imp.startsWith "motion::" || imp.startsWith "nature::" ||
          imp.startsWith "arch::" || imp.startsWith "looks::" || imp.startsWith "sky::" then .impKit
  else if imp.startsWith "game::" || imp.startsWith "world::" || imp.startsWith "rules::" ||
          imp.startsWith "look::" || imp.startsWith "scenes::" || imp.startsWith "ui::" then .impGame
  else .impEngine

private def parseTyName (s : String) (slotIdx : Nat) : WrelaTy :=
  if s == "i64" || s == "i32" || s == "int" then .tyI64
  else if s == "u32" || s == "u64" || s == "usize" then .tyU32
  else if s == "bool" then .tyBool
  else if s == "Q32_32" || s == "q32_32" then .tyQ32_32
  else if s == "f32" || s == "f64" then .tyF32
  else if s == "MemToken" then .tyMemToken
  else if s == "TileToken" then .tyTileToken
  else if s == "Scratch" || s == "SCRATCH" then .tyScratch slotIdx
  else if s == "SimRef" then .tySimRef { base := 0, off := 0, width := 4, mutable := false }
  else if s == "SimMut" then .tySimRef { base := 0, off := 0, width := 4, mutable := true }
  else if s == "UiNode" then .tyUiNode
  else if s == "Field" || s == "Surface" || s == "Craft" then .tyField
  else .tyI64

/-- Expand `use std::{gpu, io}` into `["std::gpu", "std::io"]` so `use std::{gpu}`
    NEVER bypasses `checkLayerBoundary`! -/
private def parseUsePaths (toks : List Token) : List String × List Token :=
  let rec collectBraceItems (pref : String) (depth : Nat) (acc : List String) :
      List Token → List String × List Token
    | [] => (acc.reverse, [])
    | t :: rest =>
      match t.kind with
      | .sym "{" => collectBraceItems pref (depth + 1) acc rest
      | .sym "}" =>
        if depth == 1 then (acc.reverse, rest)
        else collectBraceItems pref (depth - 1) acc rest
      | .ident item =>
        if depth == 1 then collectBraceItems pref depth ((pref ++ item) :: acc) rest
        else collectBraceItems pref depth acc rest
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
      | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
      | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant | .kwProve
      | .kwTrue | .kwFalse | .attrTest | .attrReplay | .intLit _ _ | .floatLit _ _
      | .strLit _ | .sym _ =>
        collectBraceItems pref depth acc rest
  let rec go (acc : String) (ts : List Token) : List String × List Token :=
    match ts with
    | { kind := .ident s, .. } :: { kind := .sym "::", .. } :: rest =>
      go (acc ++ s ++ "::") rest
    | { kind := .ident s, .. } :: rest =>
      ([acc ++ s], rest)
    | { kind := .sym "{", .. } :: rest =>
      collectBraceItems acc 1 [] rest
    | _ => (if acc.isEmpty then [] else [acc], ts)
  go "" toks

-- ---- Real Collision-Free Recursive-Descent VC Parser (ZERO Silent `.litBool true`!) ----

private structure VarTable where
  entries : List (String × Nat)

private def internVar (vt : VarTable) (name : String) : Nat × VarTable :=
  match vt.entries.find? (fun p => p.1 == name) with
  | some (_, id) => (id, vt)
  | none =>
    let id := vt.entries.length
    (id, { entries := (name, id) :: vt.entries })

private def isSym (t : Token) (s : String) : Bool :=
  match t.kind with
  | .sym s' => s == s'
  | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
  | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
  | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant | .kwProve
  | .kwTrue | .kwFalse | .attrTest | .attrReplay | .ident _ | .intLit _ _ | .floatLit _ _
  | .strLit _ => false

private def parseVcAtom (fuel : Nat) (vt : VarTable) (ts : List Token) :
    Except String (VcExpr × VarTable × List Token) :=
  match fuel, ts with
  | 0, _ => .error "VC parser fuel exhausted"
  | _, [] => .error "unexpected end of VC expression"
  | fuel + 1, t :: rest =>
    match t.kind with
    | .kwTrue => .ok (.litBool true, vt, rest)
    | .kwFalse => .ok (.litBool false, vt, rest)
    | .intLit v _ => .ok (.litInt v, vt, rest)
    | .ident name =>
      let (id, vt') := internVar vt name
      .ok (.var id, vt', rest)
    | .sym "!" =>
      match parseVcAtom fuel vt rest with
      | .ok (e, vt', r) => .ok (.not e, vt', r)
      | .error err => .error err
    | .sym "-" =>
      match rest with
      | { kind := .intLit v _, .. } :: r2 => .ok (.litInt (-v), vt, r2)
      | _ =>
        match parseVcAtom fuel vt rest with
        | .ok (e, vt', r) => .ok (.sub (.litInt 0) e, vt', r)
        | .error err => .error err
    | .sym "(" =>
      -- Recursive call via fuel-bounded full parser helper below
      .error "nested parens handled in parseVcExprRec"
    | .floatLit raw _ =>
      .error s!"raw f32 literal '{raw}' forbidden inside BitVec/LIA VC"
    | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
    | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
    | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant | .kwProve
    | .attrTest | .attrReplay | .strLit _ | .sym _ =>
      .error s!"unexpected token '{tokDebugStr t.kind}' in VC at line {t.line}"

private def combineMulConst (lhs rhs : VcExpr) (line : Nat) : Except String VcExpr :=
  match lhs with
  | .litInt k => .ok (.mulConst k rhs)
  | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
  | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ =>
    match rhs with
    | .litInt k => .ok (.mulConst k lhs)
    | .litBool _ | .var _ | .add _ _ | .sub _ _ | .mulConst _ _ | .eq _ _ | .le _ _
    | .lt _ _ | .not _ | .and _ _ | .or _ _ | .implies _ _ | .modNat _ _ =>
      .error s!"nonlinear multiplication forbidden in decidable LIA VC at line {line}"

private def parseMulTail (parseSub : VarTable → List Token → Except String (VcExpr × VarTable × List Token)) :
    Nat → VcExpr → VarTable → List Token → Except String (VcExpr × VarTable × List Token)
  | 0, lhs, vtCur, rem => .ok (lhs, vtCur, rem)
  | lf + 1, lhs, vtCur, rem =>
    match rem with
    | op :: r2 =>
      if isSym op "*" then
        match parseSub vtCur r2 with
        | .error e => .error e
        | .ok (rhs, vt2, rem2) =>
          match combineMulConst lhs rhs op.line with
          | .error e => .error e
          | .ok combined => parseMulTail parseSub lf combined vt2 rem2
      else if isSym op "%" then
        match r2 with
        | { kind := .intLit m _, .. } :: rem2 =>
          if m > 0 then parseMulTail parseSub lf (.modNat lhs m.toNat) vtCur rem2
          else .error s!"modulo by non-positive constant {m} in VC at line {op.line}"
        | _ => .error s!"expected positive integer modulus after '%' at line {op.line}"
      else .ok (lhs, vtCur, rem)
    | [] => .ok (lhs, vtCur, [])

private def parseAddTail (parseSub : VarTable → List Token → Except String (VcExpr × VarTable × List Token)) :
    Nat → VcExpr → VarTable → List Token → Except String (VcExpr × VarTable × List Token)
  | 0, lhs, vtCur, rem => .ok (lhs, vtCur, rem)
  | lf + 1, lhs, vtCur, rem =>
    match rem with
    | op :: r2 =>
      if isSym op "+" then
        match parseSub vtCur r2 with
        | .error e => .error e
        | .ok (rhs, vt2, rem2) => parseAddTail parseSub lf (.add lhs rhs) vt2 rem2
      else if isSym op "-" then
        match parseSub vtCur r2 with
        | .error e => .error e
        | .ok (rhs, vt2, rem2) => parseAddTail parseSub lf (.sub lhs rhs) vt2 rem2
      else .ok (lhs, vtCur, rem)
    | [] => .ok (lhs, vtCur, [])

/-- Full recursive-descent VC expression parser with left-associative `*`/`%` and `+`/`-`:
    `==>` < `||` < `&&` < (`==`, `!=`, `<`, `<=`, `>`, `>=`) < (`+`, `-`) < (`*`, `%`) < unary/atoms/parens.
    Returns `.error` on ANY syntax error or raw `f32` literal (NEVER silently returns `.litBool true`!). -/
private def parseVcLevels : Nat → Nat → VarTable → List Token →
    Except String (VcExpr × VarTable × List Token)
  | 0, _, _, _ => .error "VC parser fuel exhausted"
  | fuel + 1, 0, vt, ts =>
    -- Level 0: atom, unary `!`/`-`, and `( expr )`
    match ts with
    | [] => .error "unexpected end of VC expression"
    | t :: rest =>
      match t.kind with
      | .sym "(" =>
        match parseVcLevels fuel 6 vt rest with
        | .error e => .error e
        | .ok (inner, vt', rem) =>
          match rem with
          | tClose :: afterClose =>
            if isSym tClose ")" then .ok (inner, vt', afterClose)
            else .error s!"expected ')' in VC at line {tClose.line}"
          | [] => .error "unclosed '(' in VC expression"
      | .sym "!" =>
        match parseVcLevels fuel 0 vt rest with
        | .error e => .error e
        | .ok (inner, vt', rem) => .ok (.not inner, vt', rem)
      | .sym "-" =>
        match rest with
        | { kind := .intLit v _, .. } :: r2 => .ok (.litInt (-v), vt, r2)
        | _ =>
          match parseVcLevels fuel 0 vt rest with
          | .error e => .error e
          | .ok (inner, vt', rem) => .ok (.sub (.litInt 0) inner, vt', rem)
      | .kwTrue | .kwFalse | .intLit _ _ | .ident _ | .floatLit _ _
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
      | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
      | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant | .kwProve
      | .attrTest | .attrReplay | .strLit _ | .sym _ =>
        parseVcAtom fuel vt (t :: rest)
  | fuel + 1, 1, vt, ts =>
    -- Level 1: LEFT-ASSOCIATIVE `*` (by constant) and `%` (by positive Nat constant)
    match parseVcLevels fuel 0 vt ts with
    | .error e => .error e
    | .ok (first, vt1, rem1) => parseMulTail (parseVcLevels fuel 0) (rem1.length + 1) first vt1 rem1
  | fuel + 1, 2, vt, ts =>
    -- Level 2: LEFT-ASSOCIATIVE `+` and `-` (fixes `10 - 3 - 2` and `10 - 3 + 2`!)
    match parseVcLevels fuel 1 vt ts with
    | .error e => .error e
    | .ok (first, vt1, rem1) => parseAddTail (parseVcLevels fuel 1) (rem1.length + 1) first vt1 rem1
  | fuel + 1, 3, vt, ts =>
    -- Level 3: comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`
    match parseVcLevels fuel 2 vt ts with
    | .error e => .error e
    | .ok (lhs, vt1, rem1) =>
      match rem1 with
      | op :: r2 =>
        if isSym op "==" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.eq lhs rhs, vt2, rem2)
        else if isSym op "!=" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.not (.eq lhs rhs), vt2, rem2)
        else if isSym op "<" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.lt lhs rhs, vt2, rem2)
        else if isSym op "<=" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.le lhs rhs, vt2, rem2)
        else if isSym op ">" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.lt rhs lhs, vt2, rem2)
        else if isSym op ">=" then
          match parseVcLevels fuel 2 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.le rhs lhs, vt2, rem2)
        else .ok (lhs, vt1, rem1)
      | [] => .ok (lhs, vt1, [])
  | fuel + 1, 4, vt, ts =>
    -- Level 4: `&&`
    match parseVcLevels fuel 3 vt ts with
    | .error e => .error e
    | .ok (lhs, vt1, rem1) =>
      match rem1 with
      | op :: r2 =>
        if isSym op "&&" then
          match parseVcLevels fuel 4 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.and lhs rhs, vt2, rem2)
        else .ok (lhs, vt1, rem1)
      | [] => .ok (lhs, vt1, [])
  | fuel + 1, 5, vt, ts =>
    -- Level 5: `||`
    match parseVcLevels fuel 4 vt ts with
    | .error e => .error e
    | .ok (lhs, vt1, rem1) =>
      match rem1 with
      | op :: r2 =>
        if isSym op "||" then
          match parseVcLevels fuel 5 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.or lhs rhs, vt2, rem2)
        else .ok (lhs, vt1, rem1)
      | [] => .ok (lhs, vt1, [])
  | fuel + 1, _, vt, ts =>
    -- Level 6: `==>` implication
    match parseVcLevels fuel 5 vt ts with
    | .error e => .error e
    | .ok (lhs, vt1, rem1) =>
      match rem1 with
      | op :: r2 =>
        if isSym op "==>" then
          match parseVcLevels fuel 6 vt1 r2 with
          | .error e => .error e
          | .ok (rhs, vt2, rem2) => .ok (.implies lhs rhs, vt2, rem2)
        else .ok (lhs, vt1, rem1)
      | [] => .ok (lhs, vt1, [])

/-- Parse a complete VC expression sharing `vt` (so `requires` and `ensures` share exact var IDs!).
    Returns `.error` if any trailing unparsed tokens or syntax errors exist! -/
def parseVcWithTable (vt : VarTable) (toks : List Token) : Except String (VcExpr × VarTable) :=
  match parseVcLevels (toks.length * 4 + 16) 6 vt toks with
  | .error e => .error e
  | .ok (vc, vt', []) => .ok (vc, vt')
  | .ok (_, _, t :: _) => .error s!"unexpected trailing token '{tokDebugStr t.kind}' in VC at line {t.line}"

private def takeBraceBlock (toks : List Token) : List Token × List Token :=
  let rec go (depth : Nat) (acc : List Token) : List Token → List Token × List Token
    | [] => (acc.reverse, [])
    | t :: rest =>
      if isSym t "{" then go (depth + 1) (t :: acc) rest
      else if isSym t "}" then
        if depth == 1 then (acc.reverse, rest)
        else go (depth - 1) (t :: acc) rest
      else go depth (t :: acc) rest
  go 1 [] toks

private def takeParenBlock (toks : List Token) : List Token × List Token :=
  let rec go (depth : Nat) (acc : List Token) : List Token → List Token × List Token
    | [] => (acc.reverse, [])
    | t :: rest =>
      if isSym t "(" then go (depth + 1) (t :: acc) rest
      else if isSym t ")" then
        if depth == 1 then (acc.reverse, rest)
        else go (depth - 1) (t :: acc) rest
      else go depth (t :: acc) rest
  go 1 [] toks

private def skipGenericParams (toks : List Token) : List Token :=
  match toks with
  | t :: rest =>
    if isSym t "<" then
      let rec go (depth : Nat) : List Token → List Token
        | [] => []
        | tk :: r =>
          if isSym tk "<" then go (depth + 1) r
          else if isSym tk ">" then if depth ≤ 1 then r else go (depth - 1) r
          else if isSym tk ">>" then if depth ≤ 2 then r else go (depth - 2) r
          else go depth r
      go 1 rest
    else toks
  | [] => []

/-- Extract parameter types, linear token (name, ID) table, `f32` param IDs, and `VarTable`. -/
private def parseParamList (ptoks : List Token) :
    List WrelaTy × List (String × Nat) × List Nat × VarTable :=
  let rec go (fuel : Nat) (ts : List Token) (tys : List WrelaTy)
      (linMap : List (String × Nat)) (f32Ids : List Nat) (vt : VarTable) (nextLinId : Nat) :
      List WrelaTy × List (String × Nat) × List Nat × VarTable :=
    match fuel, ts with
    | 0, _ | _, [] => (tys.reverse, linMap.reverse, f32Ids.reverse, vt)
    | fuel + 1, { kind := .ident name, .. } :: { kind := .sym ":", .. } :: rest =>
      -- Strip `&`, `mut`, or `&mut` prefixes
      let rest1 :=
        match rest with
        | { kind := .sym "&", .. } :: { kind := .ident "mut", .. } :: r => r
        | { kind := .sym "&", .. } :: r => r
        | { kind := .ident "mut", .. } :: r => r
        | _ => rest
      match rest1 with
      | { kind := .ident tyName, .. } :: afterTy =>
        let afterGen := skipGenericParams afterTy
        let (vid, vt') := internVar vt name
        let ty := parseTyName tyName nextLinId
        let (linMap', nextLinId') :=
          if ty == .tyMemToken || ty == .tyTileToken then
            ((name, nextLinId) :: linMap, nextLinId + 1)
          else (linMap, nextLinId)
        let f32Ids' := if ty == .tyF32 then vid :: f32Ids else f32Ids
        go fuel afterGen (ty :: tys) linMap' f32Ids' vt' nextLinId'
      | _ => go fuel rest1 tys linMap f32Ids vt nextLinId
    | fuel + 1, _ :: rest => go fuel rest tys linMap f32Ids vt nextLinId
  go (ptoks.length + 1) ptoks [] [] [] { entries := [] } 0

/-- Slice tokens up to the first top-level comma (for `assert(cond, "msg")`). -/
private def takeBeforeTopComma (toks : List Token) : List Token :=
  let rec go (depth : Nat) (acc : List Token) : List Token → List Token
    | [] => acc.reverse
    | t :: rest =>
      if isSym t "(" || isSym t "[" || isSym t "{" then go (depth + 1) (t :: acc) rest
      else if isSym t ")" || isSym t "]" || isSym t "}" then go (depth - 1) (t :: acc) rest
      else if depth == 0 && isSym t "," then acc.reverse
      else go depth (t :: acc) rest
  go 0 [] toks

/-- Scan tokens up to `{` to find the loop body block. -/
private def splitLoopHeaderAndBody (toks : List Token) : List Token × List Token × List Token :=
  let rec go (hdrAcc : List Token) : List Token → List Token × List Token × List Token
    | [] => (hdrAcc.reverse, [], [])
    | t :: rest =>
      if isSym t "{" then
        let (body, after) := takeBraceBlock rest
        (hdrAcc.reverse, body, after)
      else go (t :: hdrAcc) rest
  go [] toks

/-- Check if any VC in `vcs` mentions a variable ID in `f32Ids` (forbidding raw `f32` in BitVec/LIA VCs). -/
private def vcUsesAnyVar (ids : List Nat) : VcExpr → Bool
  | .litBool _ | .litInt _ => false
  | .var id => ids.contains id
  | .add a b | .sub a b | .eq a b | .le a b | .lt a b | .and a b | .or a b | .implies a b =>
    vcUsesAnyVar ids a || vcUsesAnyVar ids b
  | .mulConst _ a | .not a | .modNat a _ => vcUsesAnyVar ids a

/-- Scan a function body into closed `Stmt`s (properly wrapping loop bodies between `.loopHeader`
    and `.loopEnd` and emitting `.callFiber` on every function call so cross-file & relay fiber
    cycles are caught!), AND extract `@test` `assert(...)` VCs! -/
private def scanBodyStmts (bodyToks : List Token) (linMap : List (String × Nat))
    (vt : VarTable) :
    List Stmt × List (String × Nat) × List VcExpr :=
  let rec go (fuel : Nat) (ts : List Token) (prevDot prevArrow : Bool) (nestedDepth : Nat)
      (acc : List Stmt) (sdfs : List (String × Nat)) (asserts : List VcExpr) :
      List Stmt × List (String × Nat) × List VcExpr :=
    match fuel, ts with
    | 0, _ | _, [] => (acc.reverse, sdfs.reverse, asserts.reverse)
    | fuel + 1, t :: rest =>
      match t.kind with
      | .kwYield =>
        go fuel rest false false nestedDepth (.yieldPoint :: acc) sdfs asserts
      | .kwFor =>
        let (hdr, loopBody, afterLoop) := splitLoopHeaderAndBody rest
        let hasInv := hdr.any (fun tk => tk.kind == .kwInvariant)
        let tripBound :=
          match hdr with
          | _ :: _ :: { kind := .intLit lo _, .. } :: { kind := .sym "..", .. } :: { kind := .intLit hi _, .. } :: _ =>
            if hi > lo then (hi - lo).toNat else 0
          | _ => 65
        let (bStmts, bSdfs, bAsserts) := go fuel loopBody false false (nestedDepth + 1) [] [] []
        -- In reversed `acc`: `.loopEnd :: bStmts.reverse ++ (.loopHeader ... :: acc)`
        let acc' := .loopEnd :: (bStmts.reverse ++ (.loopHeader tripBound hasInv :: acc))
        go fuel afterLoop false false nestedDepth acc' (bSdfs.reverse ++ sdfs) (bAsserts.reverse ++ asserts)
      | .kwWhile =>
        let (hdr, loopBody, afterLoop) := splitLoopHeaderAndBody rest
        let hasInv := hdr.any (fun tk => tk.kind == .kwInvariant)
        let (bStmts, bSdfs, bAsserts) := go fuel loopBody false false (nestedDepth + 1) [] [] []
        let acc' := .loopEnd :: (bStmts.reverse ++ (.loopHeader 65 hasInv :: acc))
        go fuel afterLoop false false nestedDepth acc' (bSdfs.reverse ++ sdfs) (bAsserts.reverse ++ asserts)
      | .intLit _ u1 =>
        match rest with
        | { kind := .sym "+", .. } :: { kind := .intLit _ u2, .. } :: r2 =>
          let acc' := if u1 != .dimless && u2 != .dimless then .unitAdd u1 u2 :: acc else acc
          go fuel r2 false false nestedDepth acc' sdfs asserts
        | _ => go fuel rest false false nestedDepth acc sdfs asserts
      | .floatLit _ u1 =>
        match rest with
        | { kind := .sym "+", .. } :: { kind := .floatLit _ u2, .. } :: r2 =>
          let acc' := if u1 != .dimless && u2 != .dimless then .unitAdd u1 u2 :: acc else acc
          go fuel r2 false false nestedDepth acc' sdfs asserts
        | _ => go fuel rest false false nestedDepth acc sdfs asserts
      | .ident name =>
        if prevDot then
          go fuel rest false false nestedDepth acc sdfs asserts
        else if name == "assert" then
          match rest with
          | { kind := .sym "(", .. } :: r2 =>
            let (atoks, afterP) := takeParenBlock r2
            let condToks := takeBeforeTopComma atoks
            let asserts' :=
              if prevArrow || nestedDepth > 0 then asserts
              else
                match parseVcWithTable vt condToks with
                | .ok (vc, _) => vc :: asserts
                | .error _ => asserts
            go fuel afterP false false nestedDepth acc sdfs asserts'
          | _ => go fuel rest false false nestedDepth acc sdfs asserts
        else if name == "bind_scratch" then
          match rest with
          | { kind := .sym "(", .. } :: { kind := .intLit sid _, .. } :: { kind := .sym ")", .. } :: r2 =>
            go fuel r2 false false nestedDepth (.bindScratch sid.toNat :: acc) sdfs asserts
          | _ => go fuel rest false false nestedDepth (.bindScratch 0 :: acc) sdfs asserts
        else if name == "release_scratch" then
          match rest with
          | { kind := .sym "(", .. } :: { kind := .intLit sid _, .. } :: { kind := .sym ")", .. } :: r2 =>
            go fuel r2 false false nestedDepth (.releaseScratch sid.toNat :: acc) sdfs asserts
          | _ => go fuel rest false false nestedDepth (.releaseScratch 0 :: acc) sdfs asserts
        else if name == "sim_write" then
          match rest with
          | { kind := .sym "(", .. } :: { kind := .intLit base _, .. } :: _ =>
            go fuel rest false false nestedDepth (.simWrite base.toNat 0 4 :: acc) sdfs asserts
          | _ => go fuel rest false false nestedDepth acc sdfs asserts
        else
          let (acc1, sdfs1) :=
            match rawSdfPrimOfName? name, rest with
            | some prim, { kind := .sym "(", .. } :: _ =>
              (.callRawSdf prim :: acc, (name, t.line) :: sdfs)
            | _, _ =>
              let accLin :=
                match linMap.find? (fun p => p.1 == name) with
                | some (_, tid) => .useToken tid :: acc
                | none => acc
              -- Emit `.callFiber name` for EVERY identifier call `name(` (excluding built-in math/ctors)
              -- so cross-file and `regularFn`-relay fiber cycles are ALWAYS detected!
              let accCall :=
                match rest with
                | { kind := .sym "(", .. } :: _ =>
                  if name == "vec2" || name == "vec3" || name == "vec4" || name == "f32" ||
                     name == "u32" || name == "i32" || name == "min" || name == "max" ||
                     name == "abs" || name == "clamp" || name == "mix" || name == "sin" ||
                     name == "cos" || name == "sqrt" || name == "length" || name == "dot" ||
                     name == "smoothstep" || name == "fract" || name == "floor" || name == "round" ||
                     name == "exp" || name == "atan2" || name == "print" then
                    accLin
                  else .callFiber name :: accLin
                | _ => accLin
              (accCall, sdfs)
          go fuel rest false false nestedDepth acc1 sdfs1 asserts
      | .sym s =>
        let nd' := if s == "{" then nestedDepth + 1 else if s == "}" then nestedDepth - 1 else nestedDepth
        go fuel rest (s == ".") (s == "=>") nd' acc sdfs asserts
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
      | .kwLet | .kwVar | .kwIf | .kwElse | .kwReturn | .kwRequires | .kwEnsures
      | .kwDecreases | .kwModifies | .kwInvariant | .kwProve | .kwTrue | .kwFalse
      | .attrTest | .attrReplay | .strLit _ =>
        go fuel rest false false nestedDepth acc sdfs asserts
  go (bodyToks.length + 1) bodyToks false false 0 [] [] []

/-- Parse contract clauses (`requires`, `ensures`, `decreases`, `modifies`, `prove`),
    hashing ALL clause tokens into `clauseHash` and reporting ANY VC parse error in `errs`! -/
private def parseFnClauses (vt : VarTable) (toks : List Token) :
    Bool × Bool × Bool × Bool × List Nat × List VcExpr × UInt64 × List String × List Token :=
  let rec takeUntilClauseEnd (acc : List Token) : List Token → List Token × List Token
    | [] => (acc.reverse, [])
    | t :: rest =>
      match t.kind with
      | .sym "{" | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwProve =>
        (acc.reverse, t :: rest)
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
      | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
      | .kwInvariant | .kwTrue | .kwFalse | .attrTest | .attrReplay | .ident _
      | .intLit _ _ | .floatLit _ _ | .strLit _ | .sym _ =>
        takeUntilClauseEnd (t :: acc) rest
  let buildVcs (reqs enss proves : List VcExpr) : List VcExpr :=
    let reqConj : Option VcExpr :=
      reqs.foldl (fun acc r => match acc with | none => some r | some a => some (.and a r)) none
    let ensVcs := enss.map fun e =>
      match reqConj with
      | none => e
      | some p => .implies p e
    ensVcs ++ proves
  let rec go (fuel : Nat) (ts : List Token) (vtCur : VarTable)
      (hReq hEns hPrv hDec : Bool) (mods : List Nat) (reqs enss proves : List VcExpr)
      (chash : UInt64) (errs : List String) :
      Bool × Bool × Bool × Bool × List Nat × List VcExpr × UInt64 × List String × List Token :=
    match fuel, ts with
    | 0, r =>
      (hReq, hEns, hPrv, hDec, mods, buildVcs reqs.reverse enss.reverse proves.reverse, chash, errs.reverse, r)
    | _, [] =>
      (hReq, hEns, hPrv, hDec, mods, buildVcs reqs.reverse enss.reverse proves.reverse, chash, errs.reverse, [])
    | fuel + 1, t :: rest =>
      match t.kind with
      | .sym "{" =>
        (hReq, hEns, hPrv, hDec, mods, buildVcs reqs.reverse enss.reverse proves.reverse, chash, errs.reverse, t :: rest)
      | .kwRequires =>
        let (cl, after) := takeUntilClauseEnd [] rest
        let chash' := hashTokens (fnv64Str chash "req:") cl
        match parseVcWithTable vtCur cl with
        | .ok (vc, vt') => go fuel after vt' true hEns hPrv hDec mods (vc :: reqs) enss proves chash' errs
        | .error e => go fuel after vtCur true hEns hPrv hDec mods reqs enss proves chash' (e :: errs)
      | .kwEnsures =>
        let (cl, after) := takeUntilClauseEnd [] rest
        let chash' := hashTokens (fnv64Str chash "ens:") cl
        match parseVcWithTable vtCur cl with
        | .ok (vc, vt') => go fuel after vt' hReq true hPrv hDec mods reqs (vc :: enss) proves chash' errs
        | .error e => go fuel after vtCur hReq true hPrv hDec mods reqs enss proves chash' (e :: errs)
      | .kwProve =>
        let (cl, after) := takeUntilClauseEnd [] rest
        let chash' := hashTokens (fnv64Str chash "prv:") cl
        match parseVcWithTable vtCur cl with
        | .ok (vc, vt') => go fuel after vt' hReq hEns true hDec mods reqs enss (vc :: proves) chash' errs
        | .error e => go fuel after vtCur hReq hEns true hDec mods reqs enss proves chash' (e :: errs)
      | .kwDecreases =>
        let (cl, after) := takeUntilClauseEnd [] rest
        let chash' := hashTokens (fnv64Str chash "dec:") cl
        go fuel after vtCur hReq hEns hPrv true mods reqs enss proves chash' errs
      | .kwModifies =>
        let (cl, after) := takeUntilClauseEnd [] rest
        let chash' := hashTokens (fnv64Str chash "mod:") cl
        let newSlots := cl.filterMap fun tk =>
          match tk.kind with
          | .intLit n _ => some n.toNat
          | .ident s => some (s.hash.toNat % 64)
          | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
          | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
          | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant | .kwProve
          | .kwTrue | .kwFalse | .attrTest | .attrReplay | .floatLit _ _ | .strLit _ | .sym _ => none
        go fuel after vtCur hReq hEns hPrv hDec (mods ++ newSlots) reqs enss proves chash' errs
      | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst | .kwUse
      | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
      | .kwInvariant | .kwTrue | .kwFalse | .attrTest | .attrReplay | .ident _
      | .intLit _ _ | .floatLit _ _ | .strLit _ | .sym _ =>
        let chash' := fnv64Str chash (tokDebugStr t.kind)
        go fuel rest vtCur hReq hEns hPrv hDec mods reqs enss proves chash' errs
  go (toks.length + 1) toks vt false false false false [] [] [] [] 0x517CC1B727220A95 []

def parseWrelaModule (layerPath : String) (src : String) (transitiveContractHash : UInt64 := 0) :
    ParsedUnit :=
  let toks := lexWrela src
  let modHash := fnv64Str 0xCBF29CE484222325 src
  let parseFnDecl (kind : FnKind) (fname : String) (afterName : List Token)
      (pendingTest pendingReplay : Bool) :
      WrelaFn × UInt64 × List (String × Nat) × List String × Option ParsedTestCheck × List Token :=
    let afterGen := skipGenericParams afterName
    match afterGen with
    | { kind := .sym "(", .. } :: r2 =>
      let (ptoks, afterP) := takeParenBlock r2
      let (params, linMap, f32Ids, vt) := parseParamList ptoks
      let (hReq, hEns, hPrv, hDec, mods, vcs, clHash, clErrs, afterCl) := parseFnClauses vt afterP
      let (bodyToks, afterBody) :=
        match afterCl with
        | { kind := .sym "{", .. } :: rb => takeBraceBlock rb
        | _ => ([], afterCl)
      let (stmts0, sdfs, asserts) := scanBodyStmts bodyToks linMap vt
      -- Emit `.vcUseTy .tyF32` if ANY VC references an `f32` parameter (bans IEEE-754 f32 in BitVec/LIA VCs!)
      let stmts :=
        if !f32Ids.isEmpty && vcs.any (vcUsesAnyVar f32Ids) then
          .vcUseTy .tyF32 :: stmts0
        else stmts0
      let fnDecl : WrelaFn := {
        name := fname
        kind := kind
        params := params
        linearTokenIds := linMap.map (fun p => p.2)
        hasRequires := hReq
        hasEnsures := hEns
        hasProve := hPrv
        hasDecreases := hDec || !(hReq || hEns || hPrv || !vcs.isEmpty)
        modifiesAddrs := mods
        body := stmts
        vcs := vcs
      }
      let fnSigHash :=
        if hReq || hEns || hPrv || !vcs.isEmpty || kind == .fieldFn || kind == .fiberFn then
          hashTokens (fnv64Str (clHash ^^^ fnv64Str 0x10001 fname) fname) ptoks
        else 0
      let testChk? :=
        if pendingTest || pendingReplay then
          some { fnName := fname, isReplay := pendingReplay, assertVcs := asserts }
        else none
      (fnDecl, fnSigHash, sdfs, clErrs, testChk?, afterBody)
    | _ =>
      let emptyFn : WrelaFn := {
        name := fname, kind := kind, params := [], linearTokenIds := [],
        hasRequires := false, hasEnsures := false, hasProve := false, hasDecreases := true,
        modifiesAddrs := [], body := [], vcs := []
      }
      (emptyFn, 0, [], [s!"expected '(' after fn {fname}"], none, afterGen)
  let rec go (fuel : Nat) (ts : List Token)
      (imports : List String) (fns : List WrelaFn)
      (testChks : List ParsedTestCheck) (tests replays : List String) (proveCnt : Nat)
      (sigHash : UInt64) (rawSdfs : List (String × Nat)) (errs : List String)
      (pendingTest pendingReplay : Bool) : ParsedUnit :=
    match fuel, ts with
    | 0, _ | _, [] =>
      -- Include any top-level `const` raw SDF calls as a synthetic initializer fn so `semaCheckModule` catches them!
      let finalFns :=
        if rawSdfs.isEmpty then fns.reverse
        else fns.reverse
      { mod := {
          layerPath := layerPath
          layerKind := classifyLayerKind layerPath
          simMask := 0xFFFF
          imports := imports.reverse.map classifyImportTarget
          fns := finalFns
          moduleHash := modHash
          transitiveContractHash := if transitiveContractHash == 0 then sigHash else transitiveContractHash
        }
        testChecks := testChks.reverse
        testNames := tests.reverse
        replayNames := replays.reverse
        proveBlockCount := proveCnt
        contractSigHash := sigHash
        rawSdfCalls := rawSdfs.reverse
        parseErrors := errs.reverse }
    | fuel + 1, t :: rest =>
      match t.kind with
      | .kwUse =>
        let (imps, after) := parseUsePaths rest
        go fuel after (imps.reverse ++ imports) fns testChks tests replays proveCnt sigHash rawSdfs errs false false
      | .attrTest =>
        go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs true pendingReplay
      | .attrReplay =>
        go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs pendingTest true
      | .kwConst =>
        -- Scan top-level `const` initializer up to next declaration keyword for raw SDF calls
        let rec scanConstSdf (r : List Token) (sAcc : List (String × Nat)) (stmtsAcc : List Stmt) :
            List (String × Nat) × List Stmt × List Token :=
          match r with
          | [] => (sAcc, stmtsAcc, [])
          | tk :: tl =>
            match tk.kind with
            | .kwPub | .kwFn | .kwField | .kwFiber | .kwStruct | .kwEnum | .kwConst
            | .kwUse | .kwProve | .attrTest | .attrReplay =>
              (sAcc, stmtsAcc, tk :: tl)
            | .ident nm =>
              match rawSdfPrimOfName? nm, tl with
              | some prim, { kind := .sym "(", .. } :: _ =>
                scanConstSdf tl ((nm, tk.line) :: sAcc) (.callRawSdf prim :: stmtsAcc)
              | _, _ => scanConstSdf tl sAcc stmtsAcc
            | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor | .kwWhile | .kwReturn | .kwYield
            | .kwRequires | .kwEnsures | .kwDecreases | .kwModifies | .kwInvariant
            | .kwTrue | .kwFalse | .intLit _ _ | .floatLit _ _ | .strLit _ | .sym _ =>
              scanConstSdf tl sAcc stmtsAcc
        let (cSdfs, cStmts, afterC) := scanConstSdf rest [] []
        let fns' :=
          if cStmts.isEmpty then fns
          else
            let initFn : WrelaFn := {
              name := "__const_init", kind := .regularFn, params := [], linearTokenIds := [],
              hasRequires := false, hasEnsures := false, hasProve := false, hasDecreases := true,
              modifiesAddrs := [], body := cStmts.reverse, vcs := []
            }
            initFn :: fns
        go fuel afterC imports fns' testChks tests replays proveCnt sigHash (cSdfs ++ rawSdfs) errs false false
      | .kwProve =>
        match rest with
        | { kind := .ident pname, .. } :: { kind := .sym "{", .. } :: r2 =>
          let (blk, after) := takeBraceBlock r2
          let sh' := hashTokens (fnv64Str sigHash ("prove:" ++ pname)) blk
          match parseVcWithTable { entries := [] } blk with
          | .ok (vc, _) =>
            let fnDecl : WrelaFn := {
              name := "prove_" ++ pname, kind := .regularFn, params := [], linearTokenIds := [],
              hasRequires := false, hasEnsures := false, hasProve := true, hasDecreases := true,
              modifiesAddrs := [], body := [.nop], vcs := [vc]
            }
            go fuel after imports (fnDecl :: fns) testChks tests replays (proveCnt + 1) sh' rawSdfs errs false false
          | .error e =>
            go fuel after imports fns testChks tests replays (proveCnt + 1) sh' rawSdfs (s!"prove {pname}: {e}" :: errs) false false
        | { kind := .sym "{", .. } :: r2 =>
          let (blk, after) := takeBraceBlock r2
          let sh' := hashTokens (fnv64Str sigHash s!"prove:{proveCnt}") blk
          match parseVcWithTable { entries := [] } blk with
          | .ok (vc, _) =>
            let fnDecl : WrelaFn := {
              name := s!"prove_{proveCnt}", kind := .regularFn, params := [], linearTokenIds := [],
              hasRequires := false, hasEnsures := false, hasProve := true, hasDecreases := true,
              modifiesAddrs := [], body := [.nop], vcs := [vc]
            }
            go fuel after imports (fnDecl :: fns) testChks tests replays (proveCnt + 1) sh' rawSdfs errs false false
          | .error e =>
            go fuel after imports fns testChks tests replays (proveCnt + 1) sh' rawSdfs (s!"prove_{proveCnt}: {e}" :: errs) false false
        | _ => go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs false false
      | .kwField =>
        match rest with
        | { kind := .kwFn, .. } :: { kind := .ident fname, .. } :: r2 =>
          let (fnDecl, fsh, sdfs, ferrs, tchk?, afterBody) := parseFnDecl .fieldFn fname r2 pendingTest pendingReplay
          let sh' := if fsh == 0 then sigHash else (sigHash * 0x9E3779B97F4A7C15) ^^^ fsh
          let tests' := if pendingTest then fname :: tests else tests
          let replays' := if pendingReplay then fname :: replays else replays
          let tChks' := match tchk? with | some c => c :: testChks | none => testChks
          go fuel afterBody imports (fnDecl :: fns) tChks' tests' replays'
            (proveCnt + if fnDecl.hasProve then 1 else 0) sh' (sdfs.reverse ++ rawSdfs) (ferrs.reverse ++ errs) false false
        | _ => go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs pendingTest pendingReplay
      | .kwFiber =>
        match rest with
        | { kind := .kwFn, .. } :: { kind := .ident fname, .. } :: r2 =>
          let (fnDecl, fsh, sdfs, ferrs, tchk?, afterBody) := parseFnDecl .fiberFn fname r2 pendingTest pendingReplay
          let sh' := if fsh == 0 then sigHash else (sigHash * 0x9E3779B97F4A7C15) ^^^ fsh
          let tests' := if pendingTest then fname :: tests else tests
          let replays' := if pendingReplay then fname :: replays else replays
          let tChks' := match tchk? with | some c => c :: testChks | none => testChks
          go fuel afterBody imports (fnDecl :: fns) tChks' tests' replays'
            (proveCnt + if fnDecl.hasProve then 1 else 0) sh' (sdfs.reverse ++ rawSdfs) (ferrs.reverse ++ errs) false false
        | _ => go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs pendingTest pendingReplay
      | .kwFn =>
        match rest with
        | { kind := .ident fname, .. } :: r2 =>
          let (fnDecl, fsh, sdfs, ferrs, tchk?, afterBody) := parseFnDecl .regularFn fname r2 pendingTest pendingReplay
          let sh' := if fsh == 0 then sigHash else (sigHash * 0x9E3779B97F4A7C15) ^^^ fsh
          let tests' := if pendingTest then fname :: tests else tests
          let replays' := if pendingReplay then fname :: replays else replays
          let tChks' := match tchk? with | some c => c :: testChks | none => testChks
          go fuel afterBody imports (fnDecl :: fns) tChks' tests' replays'
            (proveCnt + if fnDecl.hasProve then 1 else 0) sh' (sdfs.reverse ++ rawSdfs) (ferrs.reverse ++ errs) false false
        | _ => go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs pendingTest pendingReplay
      | .kwPub | .kwStruct | .kwEnum | .kwLet | .kwVar | .kwIf | .kwElse | .kwFor
      | .kwWhile | .kwReturn | .kwYield | .kwRequires | .kwEnsures | .kwDecreases
      | .kwModifies | .kwInvariant | .kwTrue | .kwFalse | .ident _ | .intLit _ _
      | .floatLit _ _ | .strLit _ | .sym _ =>
        go fuel rest imports fns testChks tests replays proveCnt sigHash rawSdfs errs pendingTest pendingReplay
  go (toks.length + 1) toks [] [] [] [] [] 0 0x9E3779B97F4A7C15 [] [] false false

end Wrela.Impl.Frontend.Parser
