/-
Pure-Lean Spec Ratification Tool (`Wrela.Impl.Cli.SpecRatify`).

Permanently locked in `tools/spec-lock.json`. Zero `Lean.*` imports!
Implements `w spec --ratify <Spec.lean>` per §5.1 Rule 1:
- Forbids modifying immutable files (`Genesis.lean`, `Wrela/Impl/Audit/*`, `SpecRatify.lean`).
- Requires a spec-lock-only working tree (zero dirty files in `Wrela/Impl/` or `Wrela/Proof/`).
- Invokes standalone `wrela-audit --check-spec <ModName>` (Pure-Kernel + uncached `nanoda_bin`).
- Verifies at least `2` independent Red-Team review sign-offs (`docs/audits/<spec>.md`).
- Computes SHA-256 via `wrela-audit --sha256` and atomically updates `tools/spec-lock.json`.
-/

namespace Wrela.Impl.Cli.SpecRatify

private def immutablePaths : List String := [
  "Wrela/Spec/Genesis.lean",
  "Wrela/Impl/Audit.lean",
  "Wrela/Impl/Audit/Sha256.lean",
  "Wrela/Impl/Audit/ReifyBV.lean",
  "Wrela/Impl/Audit/SyntaxAudit.lean",
  "Wrela/Impl/Audit/Main.lean",
  "Wrela/Impl/Cli/SpecRatify.lean"
]

private def modNameOfSpecPath (path : String) : String :=
  let noExt := if path.endsWith ".lean" then (path.dropEnd 5).toString else path
  String.intercalate "." (noExt.splitOn "/")

private def specAuditRelPath (path : String) : String :=
  let noPrefix := if path.startsWith "Wrela/Spec/" then (path.drop 11).toString else (path.splitOn "/").getLastD path
  if noPrefix.endsWith ".lean" then (noPrefix.dropEnd 5).toString else noPrefix

private def runCmd (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  pure (out.exitCode, out.stdout, out.stderr)

/-- Counts independent Red-Team sign-off markers (`REVIEWER_SIGNOFF: PASS (0 exploits)`) in audit log. -/
private def countRedTeamSignoffs (logPath : System.FilePath) : IO Nat := do
  if !(← logPath.pathExists) then
    return 0
  let src ← IO.FS.readFile logPath
  let mut n : Nat := 0
  for line in src.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "REVIEWER_SIGNOFF: PASS" && (t.splitOn "0 exploits").length > 1 then
      n := n + 1
  pure n

/-- Inserts or updates `"<key>": "<val>"` inside the `"locked_specs"` JSON object of `tools/spec-lock.json`. -/
private def upsertLockedSpecJson (raw key val : String) : Except String String :=
  let needle := "\"locked_specs\": {"
  let parts := raw.splitOn needle
  if parts.length != 2 then
    .error "tools/spec-lock.json missing canonical `\"locked_specs\": {` header"
  else
    let prefixPart := parts[0]!
    let rest := parts[1]!
    let closeParts := rest.splitOn "\n  },"
    if closeParts.length < 2 then
      .error "tools/spec-lock.json missing canonical `locked_specs` closing brace"
    else
      let body := closeParts[0]!
      let tail := String.intercalate "\n  }," closeParts.tail!
      let existingLines :=
        (body.splitOn "\n").filterMap fun l =>
          let t := l.trimAscii.toString
          if t.isEmpty then none
          else
            let clean := if t.endsWith "," then (t.dropEnd 1).toString else t
            if clean.startsWith s!"\"{key}\":" then none else some clean
      let newEntry := s!"\"{key}\": \"{val}\""
      let allEntries := existingLines ++ [newEntry]
      let formatted :=
        if allEntries.isEmpty then ""
        else "\n    " ++ String.intercalate ",\n    " allEntries
      .ok (prefixPart ++ needle ++ formatted ++ "\n  }," ++ tail)

/-- Removes `"<key>"` from the `"locked_specs"` JSON object of `tools/spec-lock.json`
    (for owner-approved Greenfield Epoch retirement of superseded specs). -/
private def removeLockedSpecJson (raw key : String) : Except String String :=
  let needle := "\"locked_specs\": {"
  let parts := raw.splitOn needle
  if parts.length != 2 then
    .error "tools/spec-lock.json missing canonical `\"locked_specs\": {` header"
  else
    let prefixPart := parts[0]!
    let rest := parts[1]!
    let closeParts := rest.splitOn "\n  },"
    if closeParts.length < 2 then
      .error "tools/spec-lock.json missing canonical `locked_specs` closing brace"
    else
      let body := closeParts[0]!
      let tail := String.intercalate "\n  }," closeParts.tail!
      let remainingLines :=
        (body.splitOn "\n").filterMap fun l =>
          let t := l.trimAscii.toString
          if t.isEmpty then none
          else
            let clean := if t.endsWith "," then (t.dropEnd 1).toString else t
            if clean.startsWith s!"\"{key}\":" then none else some clean
      let formatted :=
        if remainingLines.isEmpty then ""
        else "\n    " ++ String.intercalate ",\n    " remainingLines
      .ok (prefixPart ++ needle ++ formatted ++ "\n  }," ++ tail)

/-- Appends new reject witness names into `"witness_rejects": [` of `tools/spec-lock.json`
    (deduplicating existing entries). -/
private def appendWitnessRejectsJson (raw : String) (extraRejects : List String) : Except String String :=
  if extraRejects.isEmpty then .ok raw
  else
    let needle := "\"witness_rejects\": ["
    let parts := raw.splitOn needle
    if parts.length != 2 then
      .error "tools/spec-lock.json missing canonical `\"witness_rejects\": [` header"
    else
      let prefixPart := parts[0]!
      let rest := parts[1]!
      let closeParts := rest.splitOn "\n  ]"
      if closeParts.length < 2 then
        .error "tools/spec-lock.json missing canonical `witness_rejects` closing bracket"
      else
        let body := closeParts[0]!
        let tail := String.intercalate "\n  ]" closeParts.tail!
        let existing :=
          (body.splitOn "\n").filterMap fun l =>
            let t := l.trimAscii.toString
            if t.isEmpty then none
            else
              let clean := if t.endsWith "," then (t.dropEnd 1).toString else t
              some clean
        let added := extraRejects.filterMap fun r =>
          let quoted := s!"\"{r}\""
          if existing.contains quoted then none else some quoted
        let allEntries := existing ++ added
        let formatted :=
          if allEntries.isEmpty then ""
          else "\n    " ++ String.intercalate ",\n    " allEntries
        .ok (prefixPart ++ needle ++ formatted ++ "\n  ]" ++ tail)

/-- Removes all `"<modPrefix>.*"` entries from `"witness_rejects": [` of `tools/spec-lock.json`
    so retiring a superseded spec keeps `pinnedRejects == discoveredRejects` exact. -/
private def removeWitnessRejectsByPrefixJson (raw : String) (modPrefix : String) : Except String String :=
  let needle := "\"witness_rejects\": ["
  let parts := raw.splitOn needle
  if parts.length != 2 then
    .error "tools/spec-lock.json missing canonical `\"witness_rejects\": [` header"
  else
    let prefixPart := parts[0]!
    let rest := parts[1]!
    let closeParts := rest.splitOn "\n  ]"
    if closeParts.length < 2 then
      .error "tools/spec-lock.json missing canonical `witness_rejects` closing bracket"
    else
      let body := closeParts[0]!
      let tail := String.intercalate "\n  ]" closeParts.tail!
      let matchPrefix := s!"\"{modPrefix}."
      let remaining :=
        (body.splitOn "\n").filterMap fun l =>
          let t := l.trimAscii.toString
          if t.isEmpty then none
          else
            let clean := if t.endsWith "," then (t.dropEnd 1).toString else t
            if clean.startsWith matchPrefix then none else some clean
      let formatted :=
        if remaining.isEmpty then ""
        else "\n    " ++ String.intercalate ",\n    " remaining
      .ok (prefixPart ++ needle ++ formatted ++ "\n  ]" ++ tail)

/-- Executes `w spec --retire <Spec.lean>` (owner-approved Greenfield Epoch retirement). -/
def retireSpec (specPath : String) : IO UInt32 := do
  if immutablePaths.contains specPath then
    IO.eprintln s!"FAIL: {specPath} is permanently immutable and cannot be retired"
    return 1
  if !specPath.startsWith "Wrela/Spec/" || !specPath.endsWith ".lean" then
    IO.eprintln s!"FAIL: spec path must be Wrela/Spec/<Name>.lean (got {specPath})"
    return 1
  let (_, stOut, _) ← runCmd "git" #["status", "--porcelain"]
  for line in stOut.splitOn "\n" do
    if line.length >= 4 then
      let f := (line.drop 3).trimAscii.toString
      if f.startsWith "Wrela/Impl/" || f.startsWith "Wrela/Proof/" then
        IO.eprintln s!"FAIL: spec retirement requires a spec-lock-only commit; dirty non-spec file: {f}"
        return 1
  let lockRaw ← IO.FS.readFile "tools/spec-lock.json"
  let updated1 ← match removeLockedSpecJson lockRaw specPath with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"FAIL: {e}"
      return 1
  let modName := modNameOfSpecPath specPath
  let updated ← match removeWitnessRejectsByPrefixJson updated1 modName with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"FAIL: {e}"
      return 1
  IO.FS.writeFile "tools/spec-lock.json" updated
  IO.println s!"PASS retired {specPath} (and pruned {modName}.* witness_rejects) from tools/spec-lock.json"
  pure 0

/-- Executes `w spec --ratify <Spec.lean> [--add-reject <constName> ...]`. -/
def ratifySpec (specPath : String) (extraRejects : List String := []) : IO UInt32 := do
  if immutablePaths.contains specPath then
    IO.eprintln s!"FAIL: {specPath} is permanently immutable and cannot be modified or re-ratified"
    return 1
  if !specPath.startsWith "Wrela/Spec/" || !specPath.endsWith ".lean" then
    IO.eprintln s!"FAIL: spec path must be Wrela/Spec/<Name>.lean (got {specPath})"
    return 1
  if !(← System.FilePath.pathExists specPath) then
    IO.eprintln s!"FAIL: spec file does not exist: {specPath}"
    return 1
  -- 1. Enforce zero dirty files in `Wrela/Impl/` or `Wrela/Proof/`
  let (_, stOut, _) ← runCmd "git" #["status", "--porcelain"]
  for line in stOut.splitOn "\n" do
    if line.length >= 4 then
      let f := (line.drop 3).trimAscii.toString
      if f.startsWith "Wrela/Impl/" || f.startsWith "Wrela/Proof/" then
        IO.eprintln s!"FAIL: spec ratification requires a spec-lock-only commit; dirty non-spec file: {f}"
        return 1
  -- 2. Verify >= 2 independent Red-Team sign-offs in `docs/audits/<Spec>.md`
  let logPath : System.FilePath := s!"docs/audits/{specAuditRelPath specPath}.md"
  let signoffs ← countRedTeamSignoffs logPath
  if signoffs < 2 then
    IO.eprintln s!"FAIL: {specPath} requires >= 2 independent Red-Team sign-offs in {logPath} (found {signoffs})"
    return 1
  -- 3. Build `WrelaSpec` and run standalone `wrela-audit --check-spec <ModName>` (uncached nanoda_bin)
  let (bCode, _, bErr) ← runCmd "lake" #["build", "WrelaSpec", "wrela-audit"]
  if bCode != 0 then
    IO.eprintln s!"FAIL: lake build failed:\n{bErr}"
    return 1
  let modName := modNameOfSpecPath specPath
  let (aCode, aOut, aErr) ← runCmd ".lake/build/bin/wrela-audit" #["--check-spec", modName]
  if aCode != 0 then
    IO.eprintln s!"FAIL: wrela-audit --check-spec {modName} failed:\n{aOut}\n{aErr}"
    return 1
  -- 4. Compute SHA-256 via `wrela-audit --sha256` and update `tools/spec-lock.json`
  let (hCode, hOut, hErr) ← runCmd ".lake/build/bin/wrela-audit" #["--sha256", specPath]
  if hCode != 0 then
    IO.eprintln s!"FAIL: sha256 failed: {hErr}"
    return 1
  let digest := hOut.trimAscii.toString
  let lockRaw ← IO.FS.readFile "tools/spec-lock.json"
  -- Verify every requested `--add-reject` witness exists in the spec before appending
  let specSrc ← IO.FS.readFile specPath
  for r in extraRejects do
    let shortName := (r.splitOn ".").getLastD r
    if (specSrc.splitOn s!"theorem {shortName}").length <= 1 then
      IO.eprintln s!"FAIL: requested --add-reject witness '{r}' not found as `theorem {shortName}` in {specPath}"
      return 1
  let updated1 ← match upsertLockedSpecJson lockRaw specPath digest with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"FAIL: {e}"
      return 1
  let updated ← match appendWitnessRejectsJson updated1 extraRejects with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"FAIL: {e}"
      return 1
  IO.FS.writeFile "tools/spec-lock.json" updated
  IO.println s!"PASS ratified {specPath} ({digest}, +{extraRejects.length} witness_rejects)"
  pure 0

end Wrela.Impl.Cli.SpecRatify
