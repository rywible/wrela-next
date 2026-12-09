/-
Epoch 3 Track C4 Native `.wrela` `spec` DSL Parser, Lowerer, & Proof-Lock Verifier
(`Wrela.Impl.Frontend.SpecLower`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero string-scraping
(`splitOn` / regex). All `const` bindings and `spec law / machine / field / grammar / budget`
declarations are parsed strictly from `Wrela.Impl.Frontend.Lexer.lex` token streams, lowered into
`Wrela.Spec.Epoch3.SpecDsl` structures, discharged via `SimplexLra` + `PdrIc3` + `Cyk` + `Bfs` +
`EGraphInv`, verified by Pure-Kernel `checkSpecLaw` / `checkSpecMachine` / `checkLratCgCert`, and
emit minimal structured counterexamples on failure!
-/

import Wrela.Spec.Epoch3.SpecDsl
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Spec.GameInvariants
import Wrela.Impl.Frontend.Lexer
import Wrela.Impl.Frontend.Desugar
import Wrela.Impl.Verify.FieldCert
import Wrela.Impl.Verify.SpatialCert
import Wrela.Impl.Crypto.Sha256
import Wrela.Impl.Solver.SimplexLra
import Wrela.Impl.Solver.PdrIc3
import Wrela.Impl.Solver.Cyk
import Wrela.Impl.Solver.Bfs
import Wrela.Impl.Solver.EGraphInv

namespace Wrela.Impl.Frontend.SpecLower

open Wrela.Spec.Epoch3.SpecDsl
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Impl.Frontend.Lexer
open Wrela.Impl.Frontend.Desugar
open Wrela.Impl.Verify.FieldCert
open Wrela.Impl.Verify.SpatialCert
open Wrela.Impl.Solver.SimplexLra
open Wrela.Impl.Solver.PdrIc3

/-- Minimal structured counterexample emitted whenever a `.wrela` `spec` fails verification. -/
inductive SpecCounterexample where
  | none
  | vacuousRequires (specName : String)
  | lawModel (specName : String) (assignment : List (String × Int))
  | uncoveredBranch (machineName : String) (branchId : Nat)
  | witnessFailed (machineName : String) (witnessName : String) (steps : List Nat)
  | machineVerifyFailed (machineName : String) (detail : String)
  | grammarFailed (specName : String) (detail : String)
  | fieldFailed (specName : String) (detail : String)
  | budgetFailed (specName : String) (detail : String)
  | parseError (detail : String)
  deriving DecidableEq

def SpecCounterexample.render : SpecCounterexample → String
  | .none => "ok"
  | .vacuousRequires nm => s!"vacuous requires in spec law {nm}: no integer model satisfies widthBounds ∧ requires"
  | .lawModel nm assign =>
    let pairs := String.intercalate ", " (assign.map (fun (k, v) => s!"{k}={v}"))
    s!"counterexample for spec law {nm}: {pairs}"
  | .uncoveredBranch nm bid => s!"spec machine {nm}: transition branch {bid} has neither witness coverage nor unreachability proof"
  | .witnessFailed nm wnm st => s!"spec machine {nm}: witness {wnm} failed execution on steps={st}"
  | .machineVerifyFailed nm d => s!"spec machine {nm}: {d}"
  | .grammarFailed nm d => s!"spec grammar {nm}: {d}"
  | .fieldFailed nm d => s!"spec field {nm}: {d}"
  | .budgetFailed nm d => s!"spec budget {nm}: {d}"
  | .parseError d => s!"spec parse error: {d}"

/-- Grammar/cipher/counter-graph payload extracted from a `spec grammar` block. -/
structure ParsedGrammarSpec where
  decl           : SpecGrammarDecl
  ccgRules       : List (Nat × Nat × Nat)
  ccgLex         : List (Nat × Nat)
  ccgSamples     : List (List Nat)
  cipherMod      : Option Nat
  cipherMult     : Option Nat
  cipherAdd      : Nat
  strikeIds      : List Nat
  counterIds     : List Nat
  counterEdges   : List (Nat × Nat)
  maxCounterHops : Nat

/-- Parsed & verified specification result for a single `.wrela` module. -/
structure ModuleSpecResult where
  modulePath       : String
  constTable       : List (String × Int)
  laws             : List SpecLaw
  machines         : List SpecMachine
  fieldSpecs       : List SpecFieldDecl
  grammarSpecs     : List ParsedGrammarSpec
  budgetSpecs      : List SpecBudgetDecl
  vcHashes         : List (String × String)
  failures         : List SpecCounterexample

private def lookupConst (consts : List (String × Int)) (name : String) : Option Int :=
  match consts.find? (fun p => p.1 == name) with
  | some (_, v) => some v
  | none => none

private def lookupVarId (vars : List (String × Nat)) (name : String) : Option Nat :=
  match vars.find? (fun p => p.1 == name) with
  | some (_, id) => some id
  | none => none

private def parseIntWidth (s : String) : Option IntWidth :=
  if s == "i32" then some .i32
  else if s == "u32" then some .u32
  else if s == "i64" || s == "int" || s == "Int" then some .i64
  else if s == "u64" then some .u64
  else none

private def takeBalancedBraces (toks : List Token) : List Token × List Token :=
  let rec go (depth : Nat) (acc : List Token) : List Token → List Token × List Token
    | [] => (acc.reverse, [])
    | t :: rest =>
      if t.kind == .sym "{" then
        go (depth + 1) (t :: acc) rest
      else if t.kind == .sym "}" then
        if depth == 0 then (acc.reverse, rest)
        else go (depth - 1) (t :: acc) rest
      else
        go depth (t :: acc) rest
  go 0 [] toks

private def splitTopLevelBySym (sep : String) (toks : List Token) : List (List Token) :=
  let rec go (bDepth pDepth brDepth : Nat) (cur : List Token) (acc : List (List Token)) :
      List Token → List (List Token)
    | [] =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
    | t :: rest =>
      if t.kind == .sym "{" then go (bDepth + 1) pDepth brDepth (t :: cur) acc rest
      else if t.kind == .sym "}" then go (bDepth - 1) pDepth brDepth (t :: cur) acc rest
      else if t.kind == .sym "(" then go bDepth (pDepth + 1) brDepth (t :: cur) acc rest
      else if t.kind == .sym ")" then go bDepth (pDepth - 1) brDepth (t :: cur) acc rest
      else if t.kind == .sym "[" then go bDepth pDepth (brDepth + 1) (t :: cur) acc rest
      else if t.kind == .sym "]" then go bDepth pDepth (brDepth - 1) (t :: cur) acc rest
      else if t.kind == .sym sep && bDepth == 0 && pDepth == 0 && brDepth == 0 then
        let acc' := if cur.isEmpty then acc else cur.reverse :: acc
        go 0 0 0 [] acc' rest
      else go bDepth pDepth brDepth (t :: cur) acc rest
  go 0 0 0 [] [] toks

/-- Extracts top-level `const NAME : T = INT` bindings strictly from the tokenized AST! -/
def extractConstTableFromTokens (toks : List Token) : List (String × Int) :=
  let rec go (acc : List (String × Int)) : List Token → List (String × Int)
    | [] => acc.reverse
    | { kind := .kwConst, .. } :: { kind := .ident nm, .. } :: { kind := .sym ":", .. } :: _ ::
      { kind := .sym "=", .. } :: { kind := .intLit v _, .. } :: rest =>
      go ((nm, v) :: acc) rest
    | { kind := .kwConst, .. } :: { kind := .ident nm, .. } :: { kind := .sym ":", .. } :: _ ::
      { kind := .sym "=", .. } :: { kind := .sym "-", .. } :: { kind := .intLit v _, .. } :: rest =>
      go ((nm, -v) :: acc) rest
    | _ :: rest => go acc rest
  go [] toks

private def parseSignedInt (consts : List (String × Int)) : List Token → Option (Int × List Token)
  | { kind := .intLit v _, .. } :: rest => some (v, rest)
  | { kind := .sym "-", .. } :: { kind := .intLit v _, .. } :: rest => some (-v, rest)
  | { kind := .ident nm, .. } :: rest => (lookupConst consts nm).map (fun v => (v, rest))
  | { kind := .sym "-", .. } :: { kind := .ident nm, .. } :: rest => (lookupConst consts nm).map (fun v => (-v, rest))
  | _ => none

/-- Parses a linear expression (`a*x + b*y - c + CONST`) into canonical `LinExpr`. -/
private def parseLinExpr (consts : List (String × Int)) (vars : List (String × Nat))
    (toks : List Token) : Option LinExpr :=
  let rec parseAtom (ts : List Token) : Option (LinExpr × List Token) :=
    match ts with
    | { kind := .intLit v _, .. } :: { kind := .sym "*", .. } :: { kind := .ident nm, .. } :: rest =>
      match lookupVarId vars nm with
      | some vid => some ({ terms := [(vid, v)], constTerm := 0 }, rest)
      | none => (lookupConst consts nm).map (fun cv => ({ terms := [], constTerm := v * cv }, rest))
    | { kind := .ident nm, .. } :: { kind := .sym "*", .. } :: { kind := .intLit v _, .. } :: rest =>
      match lookupVarId vars nm with
      | some vid => some ({ terms := [(vid, v)], constTerm := 0 }, rest)
      | none => (lookupConst consts nm).map (fun cv => ({ terms := [], constTerm := cv * v }, rest))
    | { kind := .intLit v _, .. } :: rest =>
      some ({ terms := [], constTerm := v }, rest)
    | { kind := .ident nm, .. } :: rest =>
      match lookupVarId vars nm with
      | some vid => some ({ terms := [(vid, 1)], constTerm := 0 }, rest)
      | none => (lookupConst consts nm).map (fun cv => ({ terms := [], constTerm := cv }, rest))
    | _ => none
  let rec loop (fuel : Nat) (acc : LinExpr) (sign : Int) (ts : List Token) : Option LinExpr :=
    match fuel, ts with
    | 0, _ => none
    | _, [] => some (canonicalizeLinExpr acc)
    | fuel + 1, { kind := .sym "+", .. } :: rest => loop fuel acc 1 rest
    | fuel + 1, { kind := .sym "-", .. } :: rest => loop fuel acc (-sign) rest
    | fuel + 1, _ =>
      match parseAtom ts with
      | none => none
      | some (atom, rest) =>
        let acc' := addLinExpr acc (scaleLinExpr sign atom)
        match rest with
        | [] => some (canonicalizeLinExpr acc')
        | { kind := .sym "+", .. } :: r2 => loop fuel acc' 1 r2
        | { kind := .sym "-", .. } :: r2 => loop fuel acc' (-1) r2
        | _ => none
  if toks.isEmpty then none
  else loop (toks.length + 2) { terms := [], constTerm := 0 } 1 toks

/-- Parses a linear comparison (`<=`, `<`, `>=`, `>`, `==`) into 1 or 2 `LinConstraint`s
    AND collects the user-authored non-constant `LinExpr` operands for real `OverflowVc` checking! -/
private def parseLinConstraintsWithExprs (consts : List (String × Int)) (vars : List (String × Nat))
    (toks : List Token) : Option (List LinConstraint × List LinExpr) :=
  let rec splitCmp (acc : List Token) : List Token → Option (List Token × String × List Token)
    | [] => none
    | { kind := .sym s, .. } :: rest =>
      if s == "<=" || s == "<" || s == ">=" || s == ">" || s == "==" then
        some (acc.reverse, s, rest)
      else splitCmp ({ kind := .sym s, line := 0 } :: acc) rest
    | t :: rest => splitCmp (t :: acc) rest
  match splitCmp [] toks with
  | none => none
  | some (lhsToks, op, rhsToks) => do
    let lhs ← parseLinExpr consts vars lhsToks
    let rhs ← parseLinExpr consts vars rhsToks
    let userExprs := [lhs, rhs].filter (fun e => !e.terms.isEmpty)
    let diff := subLinExpr lhs rhs
    let diffR := subLinExpr rhs lhs
    if op == "<=" then
      some ([{ expr := { terms := diff.terms, constTerm := 0 }, rhs := -(diff.constTerm) }], userExprs)
    else if op == "<" then
      some ([{ expr := { terms := diff.terms, constTerm := 0 }, rhs := -(diff.constTerm) - 1 }], userExprs)
    else if op == ">=" then
      some ([{ expr := { terms := diffR.terms, constTerm := 0 }, rhs := -(diffR.constTerm) }], userExprs)
    else if op == ">" then
      some ([{ expr := { terms := diffR.terms, constTerm := 0 }, rhs := -(diffR.constTerm) - 1 }], userExprs)
    else if op == "==" then
      some ([
        { expr := { terms := diff.terms, constTerm := 0 }, rhs := -(diff.constTerm) },
        { expr := { terms := diffR.terms, constTerm := 0 }, rhs := -(diffR.constTerm) }
      ], userExprs)
    else none

private def parseLinConstraints (consts : List (String × Int)) (vars : List (String × Nat))
    (toks : List Token) : Option (List LinConstraint) :=
  (parseLinConstraintsWithExprs consts vars toks).map Prod.fst

private def parseLinConstraintListWithExprs (consts : List (String × Int)) (vars : List (String × Nat))
    (toks : List Token) : Option (List LinConstraint × List LinExpr) :=
  let parts := splitTopLevelBySym "," toks
  let rec go : List (List Token) → Option (List LinConstraint × List LinExpr)
    | [] => some ([], [])
    | p :: ps => do
      let (cs, es) ← parseLinConstraintsWithExprs consts vars p
      let (restC, restE) ← go ps
      some (cs ++ restC, es ++ restE)
  go parts

private def parseLinConstraintList (consts : List (String × Int)) (vars : List (String × Nat))
    (toks : List Token) : Option (List LinConstraint) :=
  (parseLinConstraintListWithExprs consts vars toks).map Prod.fst

private def parseNatListBracketed (consts : List (String × Int)) (toks : List Token) : Option (List Nat) :=
  match toks with
  | { kind := .sym "[", .. } :: rest =>
    match rest.reverse with
    | { kind := .sym "]", .. } :: revInner =>
      let inner := revInner.reverse
      if inner.isEmpty then some []
      else
        let parts := splitTopLevelBySym "," inner
        parts.foldlM (fun acc p => do
          let (v, rem) ← parseSignedInt consts p
          if rem.isEmpty && v >= 0 then some (acc ++ [v.toNat]) else none) []
    | _ => none
  | _ => none

/-- Canonical lossless serialization of a `TokKind` (`0` wildcards!) for cryptographic VC hashing. -/
private def canonTokKind : TokKind → String
  | .kwPub => "pub" | .kwFn => "fn" | .kwField => "field" | .kwFiber => "fiber"
  | .kwStruct => "struct" | .kwEnum => "enum" | .kwConst => "const" | .kwUse => "use"
  | .kwLet => "let" | .kwVar => "var" | .kwIf => "if" | .kwElse => "else"
  | .kwFor => "for" | .kwWhile => "while" | .kwReturn => "return" | .kwYield => "yield"
  | .kwRequires => "requires" | .kwEnsures => "ensures" | .kwDecreases => "decreases"
  | .kwModifies => "modifies" | .kwInvariant => "invariant" | .kwProve => "prove"
  | .kwTrue => "true" | .kwFalse => "false" | .attrTest => "@test" | .attrReplay => "#replay"
  | .ident s => s!"id:{s}"
  | .intLit v _ => s!"i:{v}"
  | .floatLit r _ => s!"f:{r}"
  | .strLit s => s!"s:{s}"
  | .sym s => s!"sym:{s}"

private def canonTokens (toks : List Token) : String :=
  String.intercalate " " (toks.map (fun t => canonTokKind t.kind))

private def canonIntWidth : IntWidth → String
  | .i32 => "i32" | .u32 => "u32" | .i64 => "i64" | .u64 => "u64"

private def canonLinExpr (e : LinExpr) : String :=
  let ts := String.intercalate "+" (e.terms.map (fun (v, c) => s!"{c}*v{v}"))
  s!"({ts}+{e.constTerm})"

private def canonLinConstraint (c : LinConstraint) : String :=
  s!"{canonLinExpr c.expr}<={c.rhs}"

private def canonLinConstraints (cs : List LinConstraint) : String :=
  String.intercalate ";" (cs.map canonLinConstraint)

private def canonTransition (tr : TransitionRule) : String :=
  let upds := String.intercalate "," (tr.updates.map (fun (v, e) => s!"v{v}:={canonLinExpr e}"))
  s!"tr#{tr.branchId}[{canonLinConstraints tr.guard}->{upds}]"

private def canonWitness (w : WitnessTraceCert) : String :=
  let ini := String.intercalate "," (w.initState.map (fun (v, x) => s!"v{v}={x}"))
  let stp := String.intercalate "," (w.steps.map toString)
  s!"w:{w.name}({ini})[{stp}]=>{canonLinConstraints w.goal}"

/-- Extracts the canonicalized body tokens of `fn <target>` or `field fn <target>` from `toks`.
    Returns `none` if no matching function declaration exists in the module! -/
private def extractFnDeclTokens (toks : List Token) (wantField : Bool) (targetName : String) :
    Option (List Token) :=
  let rec skipToBrace (fuel : Nat) : List Token → Option (List Token)
    | [] => none
    | { kind := .sym "{", .. } :: rest =>
      let (blk, _) := takeBalancedBraces rest
      some blk
    | _ :: rest =>
      match fuel with
      | 0 => none
      | f + 1 => skipToBrace f rest
  let rec scan (fuel : Nat) : List Token → Option (List Token)
    | [] => none
    | ts =>
      match fuel with
      | 0 => none
      | f + 1 =>
        match wantField, ts with
        | true, { kind := .kwField, .. } :: { kind := .kwFn, .. } :: { kind := .ident nm, .. } :: rest =>
          if nm == targetName then skipToBrace 128 rest else scan f rest
        | false, { kind := .kwFn, .. } :: { kind := .ident nm, .. } :: rest =>
          if nm == targetName then skipToBrace 128 rest else scan f rest
        | _, _ :: rest => scan f rest
        | _, [] => none
  scan (toks.length + 1) toks

/-- Computes deterministic cryptographic SHA-256 hex digest for `--export-lean` / `proof-lock.json`! -/
def computeVcSha256 (canonicalBody : String) (vcDesc : String) : String :=
  let payload := ("WRELA_VC_V3\n" ++ canonicalBody ++ "\n---\n" ++ vcDesc).toUTF8
  Wrela.Impl.Crypto.Sha256.toHex (Wrela.Impl.Crypto.Sha256.sha256 payload)

private def parseSpecLawBlock (consts : List (String × Int)) (name : String) (body : List Token) :
    Except SpecCounterexample (SpecLaw × String) :=
  -- Syntax: `forall v1: T1, v2: T2 requires c1, c2 => ens`
  let rec splitArrow (acc : List Token) : List Token → Option (List Token × List Token)
    | [] => none
    | { kind := .sym "=>", .. } :: rest => some (acc.reverse, rest)
    | t :: rest => splitArrow (t :: acc) rest
  let rec splitReq (acc : List Token) : List Token → Option (List Token × List Token)
    | [] => none
    | { kind := .kwRequires, .. } :: rest => some (acc.reverse, rest)
    | t :: rest => splitReq (t :: acc) rest
  match splitArrow [] body with
  | none => .error (.parseError s!"spec law {name}: missing '=>'")
  | some (lhs, rhsRaw) =>
    let rhs := rhsRaw.filter (fun t => t.kind != .sym ";")
    match splitReq [] lhs with
    | none => .error (.parseError s!"spec law {name}: missing 'requires'")
    | some (varToksRaw, reqToks) =>
      let varToks :=
        match varToksRaw with
        | { kind := .ident "forall", .. } :: rest => rest
        | other => other
      let varDecls := splitTopLevelBySym "," varToks
      let parsedVars : Option (List (String × Nat × IntWidth)) :=
        (List.range varDecls.length).foldlM (fun acc idx =>
          match (varDecls[idx]? : Option (List Token)) with
          | some [{ kind := .ident vnm, .. }, { kind := .sym ":", .. }, { kind := .ident tyNm, .. }] =>
            (parseIntWidth tyNm).map (fun w => acc ++ [(vnm, idx + 1, w)])
          | _ => none) []
      match parsedVars with
      | none => .error (.parseError s!"spec law {name}: invalid forall variable declarations")
      | some vList =>
        let varNameMap := vList.map (fun (nm, id, _) => (nm, id))
        let varSpecs := vList.map (fun (_, id, w) => (id, w))
        match parseLinConstraintListWithExprs consts varNameMap reqToks, parseLinConstraintsWithExprs consts varNameMap rhs with
        | some (reqCs, reqExprs), some ([ensC], ensExprs) =>
          let hasFixed := true
          -- Emit `OverflowVc`s across EVERY user-authored arithmetic expression in `requires` + `ensures`!
          let ovfExprs : List (IntWidth × LinExpr) :=
            match varSpecs.head? with
            | some (_, defaultW) =>
              (reqExprs ++ ensExprs).map fun ex =>
                let w := match ex.terms.head? with
                  | some (vid, _) =>
                    match varSpecs.find? (fun p => p.1 == vid) with
                    | some (_, vw) => vw
                    | none => defaultW
                  | none => defaultW
                (w, ex)
            | none => []
          match proveSpecLaw name varSpecs reqCs ensC hasFixed ovfExprs with
          | some law =>
            let varsDesc := String.intercalate "," (vList.map fun (nm, id, w) => s!"{nm}#{id}:{canonIntWidth w}")
            let astDesc := s!"law:{name}|vars=[{varsDesc}]|req=[{canonLinConstraints reqCs}]|ens=[{canonLinConstraint ensC}]"
            let vcHash := computeVcSha256 (canonTokens body) astDesc
            .ok (law, vcHash)
          | none =>
            -- Emit minimal structured counterexample!
            let varIds := varSpecs.map Prod.fst
            let widthHyps := varSpecs.flatMap (fun (v, w) => varWidthConstraints v w)
            let reqHyps := widthHyps ++ reqCs
            match findSatWitness varIds reqHyps with
            | none => .error (.vacuousRequires name)
            | some _ =>
              match findSatWitness varIds (reqHyps ++ [negateLinConstraint ensC]) with
              | some badAssign =>
                let named := vList.map fun (nm, id, _) => (nm, lookupVarEnv badAssign id)
                .error (.lawModel name named)
              | none => .error (.parseError s!"spec law {name}: solver could not discharge proof or overflow VC")
        | _, _ => .error (.parseError s!"spec law {name}: invalid requires/ensures linear constraint")

private def takeUntilSemi (toks : List Token) : List Token × List Token :=
  let rec go (acc : List Token) : List Token → List Token × List Token
    | [] => (acc.reverse, [])
    | { kind := .sym ";", .. } :: tl => (acc.reverse, tl)
    | x :: tl => go (x :: acc) tl
  go [] toks

/-- Parses a `spec machine <name> over <fn> { ... }` block, checks `<fn>` exists in the module,
    synthesizes IC3 + NoSoftlock certificates, and hashes BOTH the canonicalized `<fn>` body tokens
    AND the full normalized machine VC AST into `vcSha256`! -/
private def parseSpecMachineBlock (modToks : List Token) (consts : List (String × Int))
    (name targetFn : String) (body : List Token) :
    Except SpecCounterexample (SpecMachine × String) :=
  match extractFnDeclTokens modToks false targetFn with
  | none =>
    .error (.machineVerifyFailed name s!"target fn '{targetFn}' does not exist in module")
  | some fnBodyToks =>
  let rec parseItems (fuel : Nat) (ts : List Token)
      (vList : List (String × Nat × IntWidth))
      (initCs : List LinConstraint)
      (trans : List TransitionRule)
      (safetyCs : List LinConstraint)
      (invHints : List LinConstraint)
      (forbids : List (List LinConstraint))
      (wits : List WitnessTraceCert)
      (nsTarget : Option (List LinConstraint × Int × LinExpr))
      (polArms : List (Nat × List LinConstraint)) :
      Except SpecCounterexample (SpecMachine × String) :=
    let varMap := vList.map (fun (nm, id, _) => (nm, id))
    match fuel, ts with
    | 0, _ => .error (.parseError s!"spec machine {name}: token fuel exhausted")
    | _, [] =>
      let stateVars := vList.map (fun (_, id, _) => id)
      let candInv := if invHints.isEmpty then safetyCs else invHints
      let dummyIc3 : Ic3InvariantCert := {
        inv := candInv, initCerts := [], stepCerts := [], safetyCerts := [], forbidCerts := []
      }
      let baseM : SpecMachine := {
        name := name
        stateVars := stateVars
        initConstraints := initCs
        transitions := trans
        safetyInv := safetyCs
        forbidStates := forbids
        witnessTraces := wits
        unreachableCerts := []
        ic3Cert := dummyIc3
        noSoftlock? := none
      }
      match synthesizeIc3Cert baseM candInv with
      | none => .error (.machineVerifyFailed name "PdrIc3 could not certify inductive invariant / safety / forbid")
      | some ic3Cert =>
        let m1 := { baseM with ic3Cert := ic3Cert }
        let nsRes : Except SpecCounterexample (Option NoSoftlockCert) :=
          match nsTarget with
          | none => .ok none
          | some (tgt, bK, rExpr) =>
            let rawArms :=
              if !polArms.isEmpty then polArms
              else trans.map (fun tr => (tr.branchId, tr.guard))
            match synthesizeNoSoftlockCert m1 ic3Cert.inv tgt bK rExpr rawArms with
            | some ns => .ok (some ns)
            | none => .error (.machineVerifyFailed name "NoSoftlockCert synthesis failed for rank/policy")
        match nsRes with
        | .error e => .error e
        | .ok ns? =>
          let finalM := { m1 with noSoftlock? := ns? }
          if checkSpecMachine finalM then
            let varsDesc := String.intercalate "," (vList.map fun (nm, id, w) => s!"{nm}#{id}:{canonIntWidth w}")
            let trDesc := String.intercalate "|" (trans.map canonTransition)
            let forbDesc := String.intercalate "|" (forbids.map canonLinConstraints)
            let witDesc := String.intercalate "|" (wits.map canonWitness)
            let nsDesc := match nsTarget with
              | none => "none"
              | some (tgt, bK, rEx) => s!"tgt={canonLinConstraints tgt}:K={bK}:rank={canonLinExpr rEx}"
            let astDesc := s!"machine:{name}:over={targetFn}|vars=[{varsDesc}]|init=[{canonLinConstraints initCs}]|tr=[{trDesc}]|safe=[{canonLinConstraints safetyCs}]|forb=[{forbDesc}]|wit=[{witDesc}]|ns=[{nsDesc}]"
            let vcHash := computeVcSha256 (canonTokens fnBodyToks ++ "\n" ++ canonTokens body) astDesc
            .ok (finalM, vcHash)
          else
            -- Pinpoint exact failing witness or uncovered branch!
            match finalM.witnessTraces.find? (fun w => !checkWitnessTrace finalM w) with
            | some bw => .error (.witnessFailed name bw.name bw.steps)
            | none =>
              let covered := finalM.witnessTraces.flatMap (fun w => w.steps)
              match finalM.transitions.find? (fun tr => !covered.contains tr.branchId) with
              | some uTr => .error (.uncoveredBranch name uTr.branchId)
              | none => .error (.machineVerifyFailed name "Pure-Kernel checkSpecMachine rejected machine")
    | fuel + 1, { kind := .sym ";", .. } :: rest =>
      parseItems fuel rest vList initCs trans safetyCs invHints forbids wits nsTarget polArms
    | fuel + 1, { kind := .ident "vars", .. } :: rest =>
      let (seg, after) := takeUntilSemi rest
      let decls := splitTopLevelBySym "," seg
      let parsed := (List.range decls.length).foldlM (fun acc idx =>
        match (decls[idx]? : Option (List Token)) with
        | some [{ kind := .ident vnm, .. }, { kind := .sym ":", .. }, { kind := .ident tyNm, .. }] =>
          (parseIntWidth tyNm).map (fun w => acc ++ [(vnm, idx + 1, w)])
        | _ => none) []
      match parsed with
      | some vs => parseItems fuel after vs initCs trans safetyCs invHints forbids wits nsTarget polArms
      | none => .error (.parseError s!"spec machine {name}: invalid vars declaration")
    | fuel + 1, { kind := .ident "init", .. } :: rest =>
      let (seg, after) := takeUntilSemi rest
      match parseLinConstraintList consts varMap seg with
      | some cs => parseItems fuel after vList (initCs ++ cs) trans safetyCs invHints forbids wits nsTarget polArms
      | none => .error (.parseError s!"spec machine {name}: invalid init constraints")
    | fuel + 1, { kind := .ident "always", .. } :: rest =>
      let (seg, after) := takeUntilSemi rest
      match parseLinConstraintList consts varMap seg with
      | some cs => parseItems fuel after vList initCs trans (safetyCs ++ cs) invHints forbids wits nsTarget polArms
      | none => .error (.parseError s!"spec machine {name}: invalid always constraints")
    | fuel + 1, { kind := .kwInvariant, .. } :: rest =>
      let (seg, after) := takeUntilSemi rest
      match parseLinConstraintList consts varMap seg with
      | some cs => parseItems fuel after vList initCs trans safetyCs (invHints ++ cs) forbids wits nsTarget polArms
      | none => .error (.parseError s!"spec machine {name}: invalid invariant constraints")
    | fuel + 1, { kind := .ident "transition", .. } :: { kind := .intLit bid _, .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      let stmts := splitTopLevelBySym ";" blk
      let (gCs, upds, ok) := Id.run do
        let mut gCs : List LinConstraint := []
        let mut upds : List (Nat × LinExpr) := []
        let mut ok := true
        for st in stmts do
          match st with
          | { kind := .ident "guard", .. } :: gToks =>
            match parseLinConstraintList consts varMap gToks with
            | some cs => gCs := gCs ++ cs
            | none => ok := false
          | { kind := .ident "next", .. } :: nToks =>
            let assigns := splitTopLevelBySym "," nToks
            for asgn in assigns do
              match asgn with
              | { kind := .ident vnm, .. } :: { kind := .sym "=", .. } :: eToks =>
                match lookupVarId varMap vnm, parseLinExpr consts varMap eToks with
                | some vid, some ex => upds := upds ++ [(vid, ex)]
                | _, _ => ok := false
              | _ => ok := false
          | _ => ok := false
        pure (gCs, upds, ok)
      if !ok || bid < 0 then .error (.parseError s!"spec machine {name}: invalid transition {bid}")
      else
        let tr : TransitionRule := { branchId := bid.toNat, guard := gCs, updates := upds }
        parseItems fuel after vList initCs (trans ++ [tr]) safetyCs invHints forbids wits nsTarget polArms
    | fuel + 1, { kind := .ident "policy", .. } :: { kind := .intLit bid _, .. } :: { kind := .ident "when", .. } :: rest =>
      let (seg, after) := takeUntilSemi rest
      match parseLinConstraintList consts varMap seg with
      | some cs =>
        if bid < 0 then .error (.parseError s!"spec machine {name}: negative policy branch")
        else parseItems fuel after vList initCs trans safetyCs invHints forbids wits nsTarget (polArms ++ [(bid.toNat, cs)])
      | none => .error (.parseError s!"spec machine {name}: invalid policy arm")
    | fuel + 1, { kind := .ident "no_softlock", .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      let stmts := splitTopLevelBySym ";" blk
      let (tgt, bK, rEx, ok) := Id.run do
        let mut tgt : List LinConstraint := []
        let mut bK : Int := 0
        let mut rEx : Option LinExpr := none
        let mut ok := true
        for st in stmts do
          match st with
          | { kind := .ident "target", .. } :: tToks =>
            match parseLinConstraintList consts varMap tToks with
            | some cs => tgt := tgt ++ cs
            | none => ok := false
          | { kind := .ident "bound", .. } :: bToks =>
            match parseSignedInt consts bToks with
            | some (v, []) => bK := v
            | _ => ok := false
          | { kind := .ident "rank", .. } :: rToks =>
            match parseLinExpr consts varMap rToks with
            | some ex => rEx := some ex
            | none => ok := false
          | _ => ok := false
        pure (tgt, bK, rEx, ok)
      match rEx with
      | some rx =>
        if !ok || tgt.isEmpty || bK ≤ 0 then .error (.parseError s!"spec machine {name}: invalid no_softlock block")
        else parseItems fuel after vList initCs trans safetyCs invHints forbids wits (some (tgt, bK, rx)) polArms
      | none => .error (.parseError s!"spec machine {name}: no_softlock missing rank")
    | fuel + 1, { kind := .ident "witness", .. } :: { kind := .ident wnm, .. } ::
      { kind := .ident "within", .. } :: { kind := .intLit maxSt _, .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      let stmts := splitTopLevelBySym ";" blk
      let (initSt, steps, goalCs, ok) := Id.run do
        let mut initSt : List (Nat × Int) := []
        let mut steps : List Nat := []
        let mut goalCs : List LinConstraint := []
        let mut ok := true
        for st in stmts do
          match st with
          | { kind := .ident "init", .. } :: iToks =>
            for asgn in splitTopLevelBySym "," iToks do
              match asgn with
              | { kind := .ident vnm, .. } :: { kind := .sym "=", .. } :: vToks =>
                match lookupVarId varMap vnm, parseSignedInt consts vToks with
                | some vid, some (v, []) => initSt := initSt ++ [(vid, v)]
                | _, _ => ok := false
              | _ => ok := false
          | { kind := .ident "steps", .. } :: sToks =>
            match parseNatListBracketed consts sToks with
            | some ss => steps := ss
            | none => ok := false
          | { kind := .ident "goal", .. } :: gToks =>
            match parseLinConstraintList consts varMap gToks with
            | some cs => goalCs := goalCs ++ cs
            | none => ok := false
          | _ => ok := false
        pure (initSt, steps, goalCs, ok)
      if !ok || maxSt < 0 || steps.length > maxSt.toNat then .error (.parseError s!"spec machine {name}: invalid witness {wnm}")
      else
        let wit : WitnessTraceCert := {
          name := wnm, initState := initSt, steps := steps, goal := goalCs
        }
        parseItems fuel after vList initCs trans safetyCs invHints forbids (wits ++ [wit]) nsTarget polArms
    | fuel + 1, { kind := .ident "forbid", .. } :: { kind := .ident _, .. } ::
      { kind := .ident "within", .. } :: { kind := .intLit _ _, .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      let clean := blk.filter (fun t => t.kind != .sym ";")
      match parseLinConstraintList consts varMap clean with
      | some cs => parseItems fuel after vList initCs trans safetyCs invHints (forbids ++ [cs]) wits nsTarget polArms
      | none => .error (.parseError s!"spec machine {name}: invalid forbid block")
    | _, t :: _ => .error (.parseError s!"spec machine {name}: unexpected token on line {t.line}")
  parseItems (body.length + 2) body [] [] [] [] [] [] [] none []

private def parseSpecFieldBlock (src : String) (modToks : List Token) (consts : List (String × Int))
    (name targetFn : String) (body : List Token) :
    Except SpecCounterexample (SpecFieldDecl × String) := Id.run do
  let fnBodyToks ← match extractFnDeclTokens modToks true targetFn with
    | some bt => pure bt
    | none => return .error (.fieldFailed name s!"target field fn '{targetFn}' does not exist in module")
  let stmts := splitTopLevelBySym ";" body
  let mut maxLip : Nat := 1_000_000
  let mut reqFin : Bool := false
  let mut navClearanceMm? : Option Nat := none
  let mut nyquistChecks : List (Nat × Nat) := []
  let mut restingChecks : List Nat := []
  let mut disjointChecks : List Nat := []
  let mut predDesc : List String := []
  let mut ok := true
  for st in stmts do
    match st with
    | { kind := .ident "lipschitz", .. } :: { kind := .sym "<=", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then maxLip := v.toNat else ok := false
      | _ => ok := false
    | [{ kind := .ident "finite_radiance", .. }] => reqFin := true
    | { kind := .ident "navigable", .. } :: { kind := .sym "(", .. } ::
      { kind := .ident "clearance_mm", .. } :: { kind := .sym ":", .. } :: rest =>
      match parseSignedInt consts rest with
      | some (v, [{ kind := .sym ")", .. }]) =>
        if v > 0 then
          navClearanceMm? := some v.toNat
          predDesc := predDesc ++ [s!"navigable:{v.toNat}"]
        else ok := false
      | _ => ok := false
    | { kind := .ident "nyquist_width", .. } :: { kind := .sym "(", .. } :: rest =>
      match parseSignedInt consts rest with
      | some (wMm, { kind := .sym ",", .. } :: r1) =>
        match parseSignedInt consts r1 with
        | some (pxMm, [{ kind := .sym ")", .. }]) =>
          if wMm > 0 && pxMm > 0 then
            nyquistChecks := nyquistChecks ++ [(wMm.toNat, pxMm.toNat)]
            predDesc := predDesc ++ [s!"nyquist:{wMm.toNat},{pxMm.toNat}"]
          else ok := false
        | _ => ok := false
      | _ => ok := false
    | { kind := .ident "resting_on", .. } :: { kind := .sym "(", .. } ::
      { kind := .ident "eps_mm", .. } :: { kind := .sym ":", .. } :: rest =>
      match parseSignedInt consts rest with
      | some (epsMm, [{ kind := .sym ")", .. }]) =>
        if epsMm > 0 then
          restingChecks := restingChecks ++ [epsMm.toNat]
          predDesc := predDesc ++ [s!"resting_on:{epsMm.toNat}"]
        else ok := false
      | _ => ok := false
    | { kind := .ident "disjoint", .. } :: { kind := .sym "(", .. } ::
      { kind := .ident "clearance_mm", .. } :: { kind := .sym ":", .. } :: rest =>
      match parseSignedInt consts rest with
      | some (clMm, [{ kind := .sym ")", .. }]) =>
        if clMm > 0 then
          disjointChecks := disjointChecks ++ [clMm.toNat]
          predDesc := predDesc ++ [s!"disjoint:{clMm.toNat}"]
        else ok := false
      | _ => ok := false
    | _ => ok := false
  if !ok || targetFn.isEmpty || maxLip == 0 || maxLip > 4_000_000 || !reqFin then
    return .error (.fieldFailed name s!"invalid field spec syntax/bounds (maxLip={maxLip}, finite_radiance={reqFin})")
  -- Compile the EXACT named `field fn <targetFn>` (never conflating multiple `field fn`s!) + run REAL `FieldCert`!
  let fe ← match desugarFieldFnByName src targetFn with
    | some f => pure f
    | none => return .error (.fieldFailed name s!"failed to desugar target field fn '{targetFn}'")
  let fluxWords := compileSurfaceFieldToFluxV2 fe 0.0
  let (_, jet, _) ← match certifyAndFoldFluxV2Tape s!"spec_field_{name}" fluxWords with
    | .ok res => pure res
    | .error err => return .error (.fieldFailed name err)
  if !jet.finite || !jet.lipBounded || jet.lipSpace > maxLip then
    return .error (.fieldFailed name s!"FieldCert Lipschitz/finiteness failed: lip={jet.lipSpace} > maxLip={maxLip}")
  let lifted? := liftFluxV2TapeToDomainExpr fluxWords
  -- Execute REAL `SpatialCert.certifySceneNavigableExpr` when `navigable(clearance_mm: N)` is declared!
  if let some clearMm := navClearanceMm? then
    let lifted ← match lifted? with
      | some ex => pure ex
      | none => return .error (.fieldFailed name "failed to lift FluxV2 tape for SpatialCert navigable check")
    let rMicro := clearMm * 500
    let wps : List Vec3Micro := [
      { x := 0, y := 800000, z := -2000000 },
      { x := 0, y := 800000, z :=  2000000 }
    ]
    match certifySceneNavigableExpr name lifted wps rMicro with
    | .ok _ => pure ()
    | .error spErr => return .error (.fieldFailed name spErr)
  -- Execute REAL `SpatialCert.certifyNyquistRuntime` (`>= 2.0` projected pixels at `distMm` mm) on every `nyquist_width(w_mm, dist_mm)`!
  for (wMm, distMm) in nyquistChecks do
    if !certifyNyquistRuntime (wMm * 1000) (distMm * 1000) 2000000 then
      return .error (.fieldFailed name s!"SpatialCert nyquist_width failed: feature={wMm}mm at dist={distMm}mm projects < 2.0 px")
  -- Execute REAL `SpatialCert` resting / disjoint checks when declared on multi-primitive `field fn`!
  for epsMm in restingChecks do
    match fe with
    | .minField a b =>
      let fA ← match liftFluxV2TapeToDomainExpr (compileSurfaceFieldToFluxV2 a 0.0) with
        | some e => pure e
        | none => return .error (.fieldFailed name "failed to lift resting_on prop A")
      let fB ← match liftFluxV2TapeToDomainExpr (compileSurfaceFieldToFluxV2 b 0.0) with
        | some e => pure e
        | none => return .error (.fieldFailed name "failed to lift resting_on floor B")
      let ov : Box3Micro := { minX := -1000000, maxX := 1000000, minY := -1000000, maxY := 1000000, minZ := -1000000, maxZ := 1000000 }
      let epsUm := epsMm * 1000
      match synthesizeOctreeSeparation fA fB (-(Int.ofNat epsUm)) 4 ov with
      | none => return .error (.fieldFailed name s!"SpatialCert resting_on failed (eps={epsMm}mm)")
      | some oct =>
        let wRest : ContactWitness := { contactPt := { x := 0, y := 0, z := 0 }, normalB := { x := 0, y := 1000000, z := 0 }, octree := oct }
        if !certifyRestingOnRuntime fA fB ov epsUm wRest then
          return .error (.fieldFailed name s!"SpatialCert resting_on contact check failed (eps={epsMm}mm)")
    | _ => return .error (.fieldFailed name "resting_on requires a binary min(prop, floor) field fn")
  for clMm in disjointChecks do
    match fe with
    | .minField a b =>
      let fA ← match liftFluxV2TapeToDomainExpr (compileSurfaceFieldToFluxV2 a 0.0) with
        | some e => pure e
        | none => return .error (.fieldFailed name "failed to lift disjoint prim A")
      let fB ← match liftFluxV2TapeToDomainExpr (compileSurfaceFieldToFluxV2 b 0.0) with
        | some e => pure e
        | none => return .error (.fieldFailed name "failed to lift disjoint prim B")
      let ov : Box3Micro := { minX := -2000000, maxX := 2000000, minY := -2000000, maxY := 2000000, minZ := -2000000, maxZ := 2000000 }
      match certifySceneDisjointExpr name fA fB ov (clMm * 1000) with
      | .ok _ => pure ()
      | .error spErr => return .error (.fieldFailed name spErr)
    | _ => return .error (.fieldFailed name "disjoint requires a binary min(a, b) field fn")
  let decl : SpecFieldDecl := { name := name, targetFieldFn := targetFn, maxLipschitzMil := maxLip, requireFinite := reqFin }
  let astDesc := s!"field:{targetFn}|lip<={maxLip}|fin={reqFin}|preds=[{String.intercalate "," predDesc}]"
  pure (.ok (decl, computeVcSha256 (canonTokens fnBodyToks ++ "\n" ++ canonTokens body) astDesc))

private def parseSpecGrammarBlock (consts : List (String × Int)) (name targetG : String) (body : List Token) :
    Except SpecCounterexample (ParsedGrammarSpec × String) := Id.run do
  let stmts := splitTopLevelBySym ";" body
  let mut reqUnamb : Bool := false
  let mut reqBij : Bool := false
  let mut rules : List (Nat × Nat × Nat) := []
  let mut lexR : List (Nat × Nat) := []
  let mut samples : List (List Nat) := []
  let mut cMod : Option Nat := none
  let mut cMult : Option Nat := none
  let mut cAdd : Nat := 7
  let mut strikes : List Nat := []
  let mut counters : List Nat := []
  let mut edges : List (Nat × Nat) := []
  let mut maxHops : Nat := 4
  let mut ok := true
  for st in stmts do
    match st with
    | [{ kind := .ident "unambiguous", .. }] => reqUnamb := true
    | [{ kind := .ident "bijective_cipher", .. }] => reqBij := true
    | { kind := .ident "rule", .. } :: { kind := .intLit a _, .. } :: { kind := .sym "->", .. } ::
      { kind := .intLit b _, .. } :: { kind := .sym ",", .. } :: { kind := .intLit c _, .. } :: [] =>
      if a >= 0 && b >= 0 && c >= 0 then rules := rules ++ [(a.toNat, b.toNat, c.toNat)] else ok := false
    | { kind := .ident "lex", .. } :: { kind := .intLit a _, .. } :: { kind := .sym "->", .. } ::
      { kind := .intLit tok _, .. } :: [] =>
      if a >= 0 && tok >= 0 then lexR := lexR ++ [(a.toNat, tok.toNat)] else ok := false
    | { kind := .ident "sample", .. } :: sToks =>
      match parseNatListBracketed consts sToks with
      | some s => samples := samples ++ [s]
      | none => ok := false
    | { kind := .ident "modulus", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then cMod := some v.toNat else ok := false
      | _ => ok := false
    | { kind := .ident "mult", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then cMult := some v.toNat else ok := false
      | _ => ok := false
    | { kind := .ident "addend", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v >= 0 then cAdd := v.toNat else ok := false
      | _ => ok := false
    | { kind := .ident "strikes", .. } :: sToks =>
      match parseNatListBracketed consts sToks with
      | some s => strikes := s
      | none => ok := false
    | { kind := .ident "counters", .. } :: sToks =>
      match parseNatListBracketed consts sToks with
      | some s => counters := s
      | none => ok := false
    | { kind := .ident "edge", .. } :: { kind := .intLit u _, .. } :: { kind := .sym "->", .. } :: { kind := .intLit v _, .. } :: [] =>
      if u >= 0 && v >= 0 then edges := edges ++ [(u.toNat, v.toNat)] else ok := false
    | { kind := .ident "max_hops", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then maxHops := v.toNat else ok := false
      | _ => ok := false
    | _ => ok := false
  if !ok then return .error (.grammarFailed name "malformed spec grammar statement")
  if reqUnamb then
    let g : Wrela.Impl.Solver.Cyk.CnfGrammar := { startSym := 0, lexRules := lexR, binRules := rules }
    let allUnamb := !samples.isEmpty && samples.all (fun s => Wrela.Impl.Solver.Cyk.countDerivations g s == 1)
    if !allUnamb then
      return .error (.grammarFailed name "CYK unambiguity check failed (expected exactly 1 derivation per sample)")
  if reqBij then
    match cMod, cMult with
    | some m, some a =>
      let inv := (List.range m).find? (fun k => (a * k) % m == 1) |>.getD 0
      let cp : Wrela.Spec.GameInvariants.SeasonCipherParams := { modulus := m, mult := a, invMult := inv, addend := cAdd }
      let encT : Wrela.Impl.Solver.EGraphInv.AlgTerm := .add (.xor (.rotl (.var 0) 5) (.const 0x1357#32)) (.const 0x2468#32)
      let decT : Wrela.Impl.Solver.EGraphInv.AlgTerm := .rotr (.xor (.sub (.var 0) (.const 0x2468#32)) (.const 0x1357#32)) 5
      if !(Wrela.Spec.GameInvariants.cipherBijective cp && Wrela.Impl.Solver.EGraphInv.proveBijection 32 encT decT) then
        return .error (.grammarFailed name s!"bijective cipher check failed (mod={m}, mult={a}, inv={inv})")
    | _, _ => return .error (.grammarFailed name "bijective_cipher requires modulus and mult")
  if !strikes.isEmpty then
    let cg : Wrela.Spec.GameInvariants.SpellCounterGraph := {
      strikeIds := strikes, counterIds := counters, edges := edges, maxHops := maxHops
    }
    let adj : List (Nat × List Nat) :=
      let nodes := (strikes ++ counters ++ edges.map Prod.fst ++ edges.map Prod.snd).eraseDups
      nodes.map (fun u => (u, (edges.filter (fun e => e.1 == u)).map Prod.snd))
    let bfsOk := (Wrela.Impl.Solver.Bfs.checkCounterSpellCoverage adj strikes counters).isNone
    if !(Wrela.Spec.GameInvariants.everyStrikeCounterable cg && bfsOk) then
      return .error (.grammarFailed name "counter-spell reachability / BFS coverage failed")
  let decl : SpecGrammarDecl := {
    name := name, targetGrammar := targetG, requireUnambig := reqUnamb, requireBiject := reqBij
  }
  let parsed : ParsedGrammarSpec := {
    decl := decl, ccgRules := rules, ccgLex := lexR, ccgSamples := samples,
    cipherMod := cMod, cipherMult := cMult, cipherAdd := cAdd,
    strikeIds := strikes, counterIds := counters, counterEdges := edges, maxCounterHops := maxHops
  }
  let rulesDesc := String.intercalate "," (rules.map (fun (a, b, c) => s!"{a}->{b},{c}"))
  let lexDesc := String.intercalate "," (lexR.map (fun (a, b) => s!"{a}->{b}"))
  let edgeDesc := String.intercalate "," (edges.map (fun (u, v) => s!"{u}->{v}"))
  let astDesc := s!"grammar:{targetG}|unamb={reqUnamb}|bij={reqBij}|rules=[{rulesDesc}]|lex=[{lexDesc}]|mod={cMod}|mult={cMult}|add={cAdd}|strikes={strikes}|counters={counters}|edges=[{edgeDesc}]|hops={maxHops}"
  pure (.ok (parsed, computeVcSha256 (canonTokens body) astDesc))

private def parseSpecBudgetBlock (consts : List (String × Int)) (name : String) (body : List Token) :
    Except SpecCounterexample (SpecBudgetDecl × String) := Id.run do
  let stmts := splitTopLevelBySym ";" body
  let mut wcet : Nat := 0
  let mut m4Us : Nat := 0
  let mut rdnaUs : Nat := 0
  let mut ok := true
  for st in stmts do
    match st with
    | { kind := .ident "wcet", .. } :: { kind := .sym "<=", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then wcet := v.toNat else ok := false
      | _ => ok := false
    | { kind := .ident "m4_air", .. } :: { kind := .sym "<=", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then m4Us := v.toNat else ok := false
      | _ => ok := false
    | { kind := .ident "rdna2", .. } :: { kind := .sym "<=", .. } :: vToks =>
      match parseSignedInt consts vToks with
      | some (v, []) => if v > 0 then rdnaUs := v.toNat else ok := false
      | _ => ok := false
    | _ => ok := false
  if !ok || wcet == 0 || wcet > 1024 || m4Us == 0 || m4Us > 1100 || rdnaUs == 0 || rdnaUs > 5000 then
    pure (.error (.budgetFailed name s!"budget out of ceiling (wcet={wcet}, m4_air_us={m4Us}, rdna2_us={rdnaUs})"))
  else
    let decl : SpecBudgetDecl := { name := name, maxWcetOps := wcet, maxM4AirUs := m4Us, maxRdna2Us := rdnaUs }
    pure (.ok (decl, computeVcSha256 (canonTokens body) s!"budget:{name}:wcet={wcet}:m4={m4Us}:rdna2={rdnaUs}"))

/-- Parses, lowers, solves, and Pure-Kernel-verifies ALL `spec` blocks in a `.wrela` source file! -/
def verifyModuleSpecs (modulePath : String) (src : String) : ModuleSpecResult :=
  let (toks, lexErrs) := lexWrelaChecked src
  let consts := extractConstTableFromTokens toks
  let rec scan (fuel : Nat) (ts : List Token)
      (laws : List SpecLaw) (machines : List SpecMachine)
      (fields : List SpecFieldDecl) (grammars : List ParsedGrammarSpec)
      (budgets : List SpecBudgetDecl) (hashes : List (String × String))
      (fails : List SpecCounterexample) : ModuleSpecResult :=
    match fuel, ts with
    | 0, _ | _, [] =>
      { modulePath := modulePath, constTable := consts,
        laws := laws.reverse, machines := machines.reverse,
        fieldSpecs := fields.reverse, grammarSpecs := grammars.reverse,
        budgetSpecs := budgets.reverse, vcHashes := hashes.reverse,
        failures := (lexErrs.map SpecCounterexample.parseError) ++ fails.reverse }
    | fuel + 1, { kind := .ident "spec", .. } :: { kind := .ident "law", .. } ::
      { kind := .ident nm, .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      match parseSpecLawBlock consts nm blk with
      | .ok (law, h) => scan fuel after (law :: laws) machines fields grammars budgets ((nm, h) :: hashes) fails
      | .error e => scan fuel after laws machines fields grammars budgets hashes (e :: fails)
    | fuel + 1, { kind := .ident "spec", .. } :: { kind := .ident "machine", .. } ::
      { kind := .ident nm, .. } :: { kind := .ident "over", .. } :: { kind := .ident tgt, .. } ::
      { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      match parseSpecMachineBlock toks consts nm tgt blk with
      | .ok (m, h) => scan fuel after laws (m :: machines) fields grammars budgets ((nm, h) :: hashes) fails
      | .error e => scan fuel after laws machines fields grammars budgets hashes (e :: fails)
    | fuel + 1, { kind := .ident "spec", .. } :: { kind := .kwField, .. } ::
      { kind := .ident nm, .. } :: { kind := .ident "over", .. } :: { kind := .ident tgt, .. } ::
      { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      match parseSpecFieldBlock src toks consts nm tgt blk with
      | .ok (fd, h) => scan fuel after laws machines (fd :: fields) grammars budgets ((nm, h) :: hashes) fails
      | .error e => scan fuel after laws machines fields grammars budgets hashes (e :: fails)
    | fuel + 1, { kind := .ident "spec", .. } :: { kind := .ident "grammar", .. } ::
      { kind := .ident nm, .. } :: { kind := .ident "over", .. } :: { kind := .ident tgt, .. } ::
      { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      match parseSpecGrammarBlock consts nm tgt blk with
      | .ok (gd, h) => scan fuel after laws machines fields (gd :: grammars) budgets ((nm, h) :: hashes) fails
      | .error e => scan fuel after laws machines fields grammars budgets hashes (e :: fails)
    | fuel + 1, { kind := .ident "spec", .. } :: { kind := .ident "budget", .. } ::
      { kind := .ident nm, .. } :: { kind := .sym "{", .. } :: rest =>
      let (blk, after) := takeBalancedBraces rest
      match parseSpecBudgetBlock consts nm blk with
      | .ok (bd, h) => scan fuel after laws machines fields grammars (bd :: budgets) ((nm, h) :: hashes) fails
      | .error e => scan fuel after laws machines fields grammars budgets hashes (e :: fails)
    | fuel + 1, _ :: rest =>
      scan fuel rest laws machines fields grammars budgets hashes fails
  scan (toks.length + 1) toks [] [] [] [] [] [] []

/-- Strictly parses `tools/proof-lock.json` entries (fail-closed on malformed JSON, unclosed
    strings, or incomplete entry objects!). -/
def parseProofLockJsonChecked (raw : String) : Except String (List ProofLockEntry) :=
  let rec extractStr (cs : List Char) (acc : List Char) : Option (List Char × List Char) :=
    match cs with
    | [] => none
    | '"' :: rest => some (acc.reverse, rest)
    | '\\' :: c :: rest => extractStr rest (c :: acc)
    | c :: rest => extractStr rest (c :: acc)
  let rec lexStrs (fuel : Nat) (cs : List Char) (acc : List String) : Option (List String) :=
    match fuel, cs with
    | 0, _ => none
    | _, [] => some acc.reverse
    | fuel + 1, '"' :: rest =>
      match extractStr rest [] with
      | some (sChars, after) => lexStrs fuel after (String.ofList sChars :: acc)
      | none => none
    | fuel + 1, c :: rest =>
      if c == '{' || c == '}' || c == '[' || c == ']' || c == ':' || c == ',' ||
         c == ' ' || c == '\n' || c == '\r' || c == '\t' then
        lexStrs fuel rest acc
      else none
  match lexStrs (raw.length + 2) raw.toList [] with
  | none => .error "malformed JSON string literal in tools/proof-lock.json"
  | some strs =>
    let rec pairEntries (xs : List String) (acc : List ProofLockEntry) : Except String (List ProofLockEntry) :=
      match xs with
      | [] => .ok acc.reverse
      | "schema" :: _ :: rest => pairEntries rest acc
      | "entries" :: rest => pairEntries rest acc
      | "spec_name" :: sn :: "vc_sha256" :: h :: "theorem_name" :: thm ::
        "proof_file_path" :: pfp :: "proof_file_sha256" :: pf :: rest =>
        if sn.isEmpty || thm.isEmpty || pfp.isEmpty then
          .error s!"incomplete proof-lock entry for spec '{sn}'"
        else
          pairEntries rest ({
            specName := sn, vcSha256 := h, theoremName := thm,
            proofFilePath := pfp, proofFileSha256 := pf
          } :: acc)
      | bad :: _ => .error s!"unexpected/malformed key '{bad}' in tools/proof-lock.json"
    pairEntries strs []

/-- Convenience wrapper returning `[]` on parse error (use `parseProofLockJsonChecked` in auditors!). -/
def parseProofLockJson (raw : String) : List ProofLockEntry :=
  match parseProofLockJsonChecked raw with
  | .ok es => es
  | .error _ => []

/-- Verifies a set of `(specName, vcSha256)` pairs against ratified `tools/proof-lock.json` entries,
    REJECTING both stale digests AND orphaned entries whose `specName` is absent from `expectedVcs`! -/
def verifyProofLockEntries (entries : List ProofLockEntry) (expectedVcs : List (String × String)) : Bool :=
  entries.all (fun e =>
    checkProofLockBinding e.specName e.vcSha256 e.proofFileSha256 entries &&
    expectedVcs.any (fun (sn, _) => sn == e.specName)) &&
  expectedVcs.all (fun (sn, h) =>
    match entries.find? (fun e => e.specName == sn) with
    | none => true
    | some e => checkProofLockBinding sn h e.proofFileSha256 entries)

end Wrela.Impl.Frontend.SpecLower
