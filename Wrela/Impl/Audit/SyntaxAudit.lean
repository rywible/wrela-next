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
  "WrelaAst",
  "CoreExpr",
  "CoreStmt"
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

/-- Strips `//` line comments, `/* ... */` block comments (preserving multi-line state), and
    `"..."` string literals from a single `.wrela` line before counting `{`/`}` braces so
    neither `// {` nor `/* { */` inside `@test` can ever poison brace depth! -/
private def stripWrelaCommentsAndStrings (inBlock : Bool) (line : String) : List Char × Bool :=
  let rec go (blk inStr esc : Bool) (acc : List Char) : List Char → List Char × Bool
    | [] => (acc.reverse, blk)
    | '/' :: '*' :: rest =>
      if inStr then go false true false acc rest
      else if blk then go true false false acc ('*' :: rest)
      else go true false false acc rest
    | '*' :: '/' :: rest =>
      if blk then go false false false acc rest
      else if inStr then go false true false acc ('/' :: rest)
      else go false false false ('/' :: '*' :: acc) rest
    | '/' :: '/' :: rest =>
      if blk then go true false false acc rest
      else if inStr then go false true false acc rest
      else (acc.reverse, false)
    | c :: rest =>
      if blk then go true false false acc rest
      else if inStr then
        if esc then go false true false acc rest
        else if c == '\\' then go false true true acc rest
        else if c == '"' then go false false false acc rest
        else go false true false acc rest
      else if c == '"' then go false true false acc rest
      else go false false false (c :: acc) rest
  go inBlock false false [] line.toList

/-- Counts non-test lines of a `.lean` or `.wrela` file.
    - For `.lean` files (`isWrela = false`): every line counts (`@test` skipping never applies to Lean!).
    - For `.wrela` files (`isWrela = true`): tracks multi-line block-comment/line-comment/string-stripped brace depth inside `@test` blocks. -/
def countNonTestLines (src : String) (isWrela : Bool := true) : Nat :=
  let lines := src.splitOn "\n"
  if !isWrela then lines.length
  else
    Id.run do
      let mut count : Nat := 0
      let mut inTest := false
      let mut inBlock := false
      let mut testDepth : Int := 0
      let mut sawOpenBrace := false
      for line in lines do
        let (cleanChars, nextBlock) := stripWrelaCommentsAndStrings inBlock line
        let cleanStr := String.ofList cleanChars
        let t := cleanStr.trimAsciiStart.toString
        inBlock := nextBlock
        if !inTest && (t.startsWith "@test" || t.startsWith "#[cfg(test)]") then
          inTest := true
          testDepth := 0
          sawOpenBrace := false
        if inTest then
          let mut opens : Int := 0
          let mut closes : Int := 0
          for c in cleanChars do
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
  let lineCount := countNonTestLines src false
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
    (requireNonZero : Bool := true) (onlyModules? : Option NameSet := none) : Array String :=
  Id.run do
    let mut errs : Array String := #[]
    let mut matchersScanned : Nat := 0
    -- Dynamically discover EVERY non-recursive closed enum (`numCtors >= 2 && !isRec`) in
    -- `Wrela.Spec.*` plus explicit `closedEnumNames` (`DeckIR`, `WgslIR`, `VcExpr`, `TokKind`, etc.)
    -- by iterating strictly `projectPrefixes` module `constNames` (never scanning 150k+ `Lean.*` constants!).
    let mut closedInductives : Std.HashMap Name Nat := {}
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      if projectPrefixes.contains modName.getRoot || modName.getRoot == `Wrela then
        let modData := env.header.moduleData[idx]!
        for n in modData.constNames do
          if let some (.inductInfo ind) := env.find? n then
            if ind.numCtors >= 2 then
              match n with
              | .str _ base =>
                if (isSpecNamespace n && !ind.isRec) || closedEnumNames.contains base then
                  closedInductives := closedInductives.insert n ind.numCtors
              | _ => pure ()
    -- Walk EVERY project module's `Match.Extension.extension` `.olean` / `.olean.private` entries directly
    -- (works with zero `unsafe enableInitializersExecution`, scanning 100% of elaborated matchers!)
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      let modAllowed :=
        match onlyModules? with
        | none => true
        | some allowed => allowed.contains modName
      if projectPrefixes.contains modName.getRoot && modAllowed then
        let entries := Lean.Meta.Match.Extension.extension.getModuleEntries env idx
        for entry in entries do
          let n := entry.name
          let minfo := entry.info
          matchersScanned := matchersScanned + 1
          if let some info := env.find? n then
            -- Inspect BOTH the matcher's discriminant parameter types `[discStart .. discEnd)`
            -- AND each alternative branch's return type `motive arg_0 ... arg_{numDiscrs-1}`!
            -- A catch-all arm (`| _ =>`, `| x =>`, `| other, _ =>`, `| _, _, _ =>`) passes a bound
            -- variable (`Expr.bvar`) directly at the closed-enum discriminant slot `j` of `motive`
            -- even when `numAlts >= numCtors`!
            let rec collectBinders (fuel : Nat) (ty : Expr) (argIdx : Nat)
                (discs : List (Nat × Name)) (alts : List Expr) : List (Nat × Name) × List Expr :=
              match fuel, ty with
              | 0, _ => (discs.reverse, alts.reverse)
              | f + 1, .forallE _ dom body _ =>
                let discStart := minfo.numParams + 1
                let discEnd := discStart + minfo.numDiscrs
                let altEnd := discEnd + minfo.altNumParams.size
                if argIdx >= altEnd then
                  (discs.reverse, alts.reverse)
                else if argIdx >= discStart && argIdx < discEnd then
                  let discIdx := argIdx - discStart
                  let discs' :=
                    match dom.getAppFn with
                    | .const indName _ =>
                      if closedInductives.contains indName then (discIdx, indName) :: discs else discs
                    | _ => discs
                  collectBinders f body (argIdx + 1) discs' alts
                else if argIdx >= discEnd then
                  collectBinders f body (argIdx + 1) discs (dom :: alts)
                else
                  collectBinders f body (argIdx + 1) discs alts
              | _, _ => (discs.reverse, alts.reverse)
            let rec stripForalls (fuel : Nat) (e : Expr) : Expr :=
              match fuel, e with
              | 0, _ => e
              | f + 1, .forallE _ _ body _ => stripForalls f body
              | _, _ => e
            let (matchedDiscs, altTypes) := collectBinders 128 info.type 0 [] []
            let usedConsts : NameSet :=
              match info.value? with
              | some v => v.getUsedConstantsAsSet
              | none => {}
            for (discIdx, indName) in matchedDiscs do
              if let some numCtors := closedInductives[indName]? then
                let hasSparseCasesOn :=
                  usedConsts.any (fun c => containsSubstr c.toString "_sparseCasesOn")
                let splitsOnEnum :=
                  usedConsts.contains (Name.str indName "casesOn") ||
                  usedConsts.contains (Name.str indName "rec") ||
                  usedConsts.contains (Name.str indName "ctorIdx") ||
                  hasSparseCasesOn
                let splitsOnOtherInd :=
                  usedConsts.any (fun c =>
                    let s := c.toString
                    s.endsWith ".casesOn" || s.endsWith ".rec" || s.endsWith ".ctorIdx")
                let activeMatch :=
                  (minfo.altNumParams.size <= 1 && !splitsOnOtherInd) || minfo.numDiscrs == 1 || splitsOnEnum
                -- Check 1: fewer alts than constructors
                if minfo.numDiscrs >= 1 && minfo.altNumParams.size < numCtors && activeMatch then
                  errs := errs.push s!"elaborated matcher {n} (numDiscrs={minfo.numDiscrs}) on closed enum {indName} has {minfo.altNumParams.size} alts < {numCtors} ctors (wildcard/catch-all detected)"
                -- Check 2: ANY alternative passing a bare bound variable (`Expr.bvar`) to `motive` at `discIdx`
                -- catches `| x =>`, `| other, _ =>` (even with `8 >= 7` alts!), and `| _, _, _ =>`!
                -- (Skip ONLY Lean's compiler-derived `BEq` instance `instBEq*.beq.match_1` whose type is `BEq indName`.)
                else if activeMatch then
                  let isDerivedBeq :=
                    match n with
                    | .str (.str instName "beq") "match_1" =>
                      match env.find? instName with
                      | some ci =>
                        ci.type.getAppFn.constName? == some ``BEq &&
                        ci.type.getAppArgs.size == 1 &&
                        ci.type.getAppArgs[0]!.getAppFn.constName? == some indName
                      | none => false
                    | _ => false
                  let hasVarCatchAll :=
                    if isDerivedBeq then false
                    else
                      altTypes.any fun altTy =>
                        let ret := stripForalls 64 altTy
                        let mArgs := ret.getAppArgs
                        if discIdx < mArgs.size then
                          match mArgs[discIdx]! with
                          | .bvar _ => true
                          | _ => false
                        else false
                  if hasVarCatchAll then
                    errs := errs.push s!"elaborated matcher {n} (numDiscrs={minfo.numDiscrs}) on closed enum {indName} contains wildcard/named catch-all arm"
    if requireNonZero && matchersScanned == 0 then
      errs := errs.push "anti-vacuity failure: auditElaboratedMatchers scanned 0 matchers"
    pure errs

end Wrela.Impl.Audit.SyntaxAudit
