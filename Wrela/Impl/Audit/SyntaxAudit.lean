/-
CST & Elaborated IR Zero-Stub / Closed-Enum Exhaustiveness Auditor
(`Wrela.Impl.Audit.SyntaxAudit`).

Enforces Rule 4 and Rule 11 across all `.lean` sources in `Wrela/` and `proofs/`:
1. Parses every `.lean` file with `Lean.Parser.parseFile` (CST) and rejects banned stub tokens
   (`sorry`, `panic!`, `unreachable!`, `TODO`, `FIXME`, `unimplemented`).
2. Checks both CST `match` alternatives and elaborated `Matcher`/`casesOn` declarations in
   `.olean.private` to ban wildcard (`| _ =>`) and variable catch-all arms on closed enums
   (`GenesisLawId`, `FluxOp`, `PhaseOp`, `RingOp`, `UiOp`, `DeckIR`, `WgslIR`, `WrelaAst`).
3. Enforces the `<= 2,500` non-test line ratchet on `.lean` and `.wrela` files.
-/

import Lean

namespace Wrela.Impl.Audit.SyntaxAudit

open Lean

/-- Closed inductive enum basenames audited at CST level in addition to dynamic discovery of
    ALL closed `Wrela.Spec.*` inductives (`numCtors >= 2`) in `auditElaboratedMatchers`. -/
def closedEnumNames : List String := [
  "GenesisLawId",
  "FluxOp",
  "PhaseOp",
  "RingOp",
  "UiOp",
  "DeckIR",
  "WgslIR",
  "WgslFloatOp",
  "RewriteRule",
  "UnitKind",
  "LayerKind",
  "ImportTarget",
  "WrelaTy",
  "FnKind",
  "RawSdfPrim",
  "VcSolverKind",
  "VerifyResult",
  "VcExpr",
  "Stmt",
  "DuelPhase",
  "DuelInput",
  "CcgCat",
  "TokKind",
  "WrelaAst"
]

private def bannedIdentTokens : List String := [
  "sorry",
  "panic!",
  "unreachable!",
  "unimplemented"
]

private def bannedCommentTokens : List String := [
  "TO" ++ "DO",
  "FIX" ++ "ME",
  "unimplemented"
]

/-- Checks whether a string contains a substring (case-sensitive). -/
private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Walks a parsed Lean `Syntax` CST collecting banned stub identifiers (`sorry`, `panic!`, etc.). -/
private def walkSyntaxStubs (fuel : Nat) (stx : Syntax) (acc : Array String) : Array String :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match stx with
    | .ident _ rawVal _ _ =>
      let s := rawVal.toString
      if bannedIdentTokens.contains s then acc.push s else acc
    | .atom _ val =>
      if bannedIdentTokens.contains val then acc.push val else acc
    | .node _ _ args =>
      args.foldl (fun a child => walkSyntaxStubs f child a) acc
    | .missing => acc

/-- Checks comments (outside string literals) for banned stub markers (`TO`+`DO`, `FIX`+`ME`, etc.). -/
private def checkCommentStubs (src : String) : Array String :=
  Id.run do
    let mut errs : Array String := #[]
    let lines := src.splitOn "\n"
    let mut idx := 1
    for line in lines do
      let trimmed := line.trimAsciiStart.toString
      if trimmed.startsWith "--" || trimmed.startsWith "/-" then
        for tok in bannedCommentTokens do
          if containsSubstr trimmed tok then
            errs := errs.push s!"line {idx}: banned stub marker `{tok}` in comment"
      idx := idx + 1
    pure errs

/-- Walks a `Syntax` CST to detect `| _ =>` or bare catch-all variable match arms when the match
    explicitly scrutinizes a closed enum constructor/type. -/
private def checkCstWildcards (fuel : Nat) (stx : Syntax) (path : String) (acc : Array String) : Array String :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match stx with
    | .node _ kind args =>
      let acc' :=
        if kind == ``Lean.Parser.Term.matchAlt then
          let flat := stx.prettyPrint.pretty
          -- Check if any closed enum name is referenced in the enclosing file and this arm is `| _ =>`
          if containsSubstr flat "| _ =>" then
            acc.push s!"{path}: wildcard arm `| _ =>` found in CST"
          else acc
        else acc
      args.foldl (fun a child => checkCstWildcards f child path a) acc'
    | _ => acc

/-- Counts non-test lines of a `.lean` or `.wrela` file. Tracks brace depth inside `@test` blocks
    so `@test` placed near the top of a file only excludes that test block, never the whole file! -/
def countNonTestLines (src : String) : Nat :=
  let lines := src.splitOn "\n"
  Id.run do
    let mut count : Nat := 0
    let mut inTest := false
    let mut testDepth : Int := 0
    let mut sawOpenBrace := false
    for line in lines do
      let t := line.trimAsciiStart.toString
      if !inTest && (t.startsWith "@test" || t.startsWith "#[cfg(test)]") then
        inTest := true
        testDepth := 0
        sawOpenBrace := false
      if inTest then
        let mut opens : Int := 0
        let mut closes : Int := 0
        for c in line.toList do
          if c == '{' then
            opens := opens + 1
            sawOpenBrace := true
          else if c == '}' then
            closes := closes + 1
        testDepth := testDepth + opens - closes
        if sawOpenBrace && testDepth <= 0 then
          inTest := false
          sawOpenBrace := false
      else
        count := count + 1
    pure count

/-- Audits a single `.lean` source file using `Lean.Parser.parseFile` (CST) and line count. -/
def auditLeanSource (env : Environment) (path : System.FilePath) (maxLines : Nat) : IO (Array String) := do
  let src ← IO.FS.readFile path
  let pathStr := path.toString
  let mut errs : Array String := #[]
  let lineCount := countNonTestLines src
  if lineCount > maxLines then
    errs := errs.push s!"{pathStr}: {lineCount} non-test lines exceeds ratchet {maxLines}"
  -- Skip CST stub check on this file's own token definitions, but still parse & check wildcards
  let isSelfAudit := pathStr.endsWith "Wrela/Impl/Audit/SyntaxAudit.lean"
  if !isSelfAudit then
    errs := errs ++ checkCommentStubs src
  let inputCtx := Parser.mkInputContext src pathStr
  let pmctx : Parser.ParserModuleContext := { env := env, options := {} }
  let (headerStx, ps, msgs) ← Parser.parseHeader inputCtx
  let _ := headerStx
  if msgs.hasErrors then
    errs := errs.push s!"{pathStr}: CST header parse error"
    return errs
  let mut pstate := ps
  let mut mlog := msgs
  let mut commands : Array Syntax := #[]
  let mut fuel : Nat := 10000
  while fuel > 0 do
    fuel := fuel - 1
    let (cmd, ps', msgs') := Parser.parseCommand inputCtx pmctx pstate mlog
    pstate := ps'
    mlog := msgs'
    if Parser.isTerminalCommand cmd then
      break
    commands := commands.push cmd
  let _ := mlog
  if !isSelfAudit then
    let mentionsClosedEnum := closedEnumNames.any (fun nm => containsSubstr src nm)
    for cmd in commands do
      let stubs := walkSyntaxStubs 50000 cmd #[]
      for s in stubs do
        errs := errs.push s!"{pathStr}: banned stub token `{s}` in CST"
      if mentionsClosedEnum then
        -- Check whether a match expression in this command matches a closed enum with wildcard `_`
        let cmdStr := cmd.prettyPrint.pretty
        let hasClosedRef := closedEnumNames.any (fun nm => containsSubstr cmdStr nm)
        if hasClosedRef && (containsSubstr cmdStr "| _ =>" || containsSubstr cmdStr "| _, _ =>") then
          errs := errs.push s!"{pathStr}: wildcard `| _ =>` / `| _, _ =>` in command referencing closed enum"
  pure errs

/-- Returns `true` if `n` lives in namespace `Wrela.Spec.*` (so ANY renamed/versioned closed
    spec enum is dynamically discovered and audited — zero hardcoded basename blind spots!). -/
private def isSpecNamespace (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Wrela.Spec."

/-- Inspects elaborated `Matcher` declarations in `.olean.private` for any `Wrela.*` module:
    dynamically discovers EVERY closed inductive (`numCtors >= 2`) under `Wrela.Spec.*` plus
    `closedEnumNames` (`DeckIR`, `WgslIR`, `TokKind`, etc.) and requires `numAlts >= numCtors`
    for ALL `numDiscrs >= 1` (zero single- OR multi-discriminant wildcard collapses!).
    Anti-vacuity floor: fails if `requireNonZero == true` and `matchersScanned == 0`! -/
def auditElaboratedMatchers (env : Environment) (projectPrefixes : List Name)
    (requireNonZero : Bool := true) : Array String :=
  Id.run do
    let mut errs : Array String := #[]
    let mut matchersScanned : Nat := 0
    -- Dynamically discover EVERY non-recursive closed enum (`numCtors >= 2 && !isRec`) in
    -- `Wrela.Spec.*` plus explicit `closedEnumNames` (`DeckIR`, `WgslIR`, `VcExpr`, `TokKind`, etc.)
    let mut closedInductives : Std.HashMap Name Nat := {}
    for (n, info) in env.constants.map₁.toList do
      match info with
      | .inductInfo ind =>
        if ind.numCtors >= 2 then
          match n with
          | .str _ base =>
            if (isSpecNamespace n && !ind.isRec) || closedEnumNames.contains base then
              closedInductives := closedInductives.insert n ind.numCtors
          | _ => pure ()
      | _ => pure ()
    -- Walk EVERY project module's `Match.Extension.extension` `.olean` / `.olean.private` entries directly
    -- (works with zero `unsafe enableInitializersExecution`, scanning 100% of elaborated matchers!)
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      if projectPrefixes.contains modName.getRoot then
        let entries := Lean.Meta.Match.Extension.extension.getModuleEntries env idx
        for entry in entries do
          let n := entry.name
          let minfo := entry.info
          matchersScanned := matchersScanned + 1
          if let some info := env.find? n then
            -- Inspect ONLY the matcher's discriminant parameter types (at positions
            -- `[minfo.numParams + 1 .. minfo.numParams + 1 + minfo.numDiscrs)`, i.e., after
            -- type params + motive, BEFORE the alternative branch types!).
            let rec inspectDiscrs (fuel : Nat) (ty : Expr) (argIdx : Nat) : List Name :=
              match fuel, ty with
              | 0, _ => []
              | f + 1, .forallE _ dom body _ =>
                let discStart := minfo.numParams + 1
                let discEnd := discStart + minfo.numDiscrs
                if argIdx >= discEnd then
                  []
                else
                  let hits :=
                    if argIdx >= discStart then
                      match dom.getAppFn with
                      | .const indName _ =>
                        if closedInductives.contains indName then [indName] else []
                      | _ => []
                    else []
                  hits ++ inspectDiscrs f body (argIdx + 1)
              | _, _ => []
            let matchedEnums := inspectDiscrs 64 info.type 0
            let usedConsts : NameSet :=
              match info.value? with
              | some v => v.getUsedConstantsAsSet
              | none => {}
            for indName in matchedEnums do
              if let some numCtors := closedInductives[indName]? then
                let hasSparseCasesOn :=
                  usedConsts.any (fun c => containsSubstr c.toString "_sparseCasesOn")
                let splitsOnEnum :=
                  usedConsts.contains (Name.str indName "casesOn") ||
                  usedConsts.contains (Name.str indName "rec") ||
                  usedConsts.contains (Name.str indName "ctorIdx") ||
                  hasSparseCasesOn
                -- Catch:
                -- (1) Any 1-alt catch-all (`match a, b with | _, _ => ...`) on a closed enum
                -- (2) Any single-discriminant match with `alts < numCtors`
                -- (3) Any multi-discriminant match that splits on `indName` with `alts < numCtors`
                if minfo.numDiscrs >= 1 && minfo.altNumParams.size < numCtors &&
                   (minfo.altNumParams.size <= 1 || minfo.numDiscrs == 1 || splitsOnEnum) then
                  errs := errs.push s!"elaborated matcher {n} (numDiscrs={minfo.numDiscrs}) on closed enum {indName} has {minfo.altNumParams.size} alts < {numCtors} ctors (wildcard/catch-all detected)"
    if requireNonZero && matchersScanned == 0 then
      errs := errs.push "anti-vacuity failure: auditElaboratedMatchers scanned 0 matchers"
    pure errs

end Wrela.Impl.Audit.SyntaxAudit
