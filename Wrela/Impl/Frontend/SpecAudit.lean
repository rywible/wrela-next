/-
Epoch 3 Track C4 Anti-Vacuity Spec-Tightness Auditor (`Wrela.Impl.Frontend.SpecAudit`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Audits all required `.wrela` game rules, UI shell, and diagnostic scenes (`SCENE 5`, `SCENE 6`)
  through `SpecLower.verifyModuleSpecs` + Pure-Kernel `SpecDsl.checkSpecLaw`, `checkSpecMachine`,
  and `checkSpecAuditFloors` (`evaluatedSpecs >= moduleCount`, `evaluatedWitnesses >= specMachineCount`).
- Synthesizes up to `K` extremal boundary traces per `spec machine` for `w prove --show-boundaries`.
- Verifies `tools/proof-lock.json` integrity via Pure-Kernel `SpecDsl.checkProofLockBinding`.
-/

import Wrela.Spec.Epoch3.SpecDsl
import Wrela.Impl.Frontend.SpecLower
import Wrela.Impl.Solver.PdrIc3

namespace Wrela.Impl.Frontend.SpecAudit

open Wrela.Spec.Epoch3.SpecDsl
open Wrela.Impl.Frontend.SpecLower
open Wrela.Impl.Solver.PdrIc3

/-- Canonical list of game rule, UI, and diagnostic `.wrela` modules audited for Epoch 3 specs. -/
def canonicalSpecModulePaths : List String := [
  "game/rules/parry_duel.wrela",
  "game/rules/spell_workbench.wrela",
  "game/rules/spell_grammar.wrela",
  "game/rules/spell_lexicon.wrela",
  "game/ui/shell.wrela",
  "game/scenes/scene_05_range.wrela",
  "game/scenes/scene_06_holes.wrela"
]

/-- Aggregate audit summary across all scanned `.wrela` modules. -/
structure SpecAuditReport where
  modulesScanned     : Nat
  evaluatedSpecs     : Nat
  specLawCount       : Nat
  specMachineCount   : Nat
  evaluatedWitnesses : Nat
  fieldSpecCount     : Nat
  grammarSpecCount   : Nat
  budgetSpecCount    : Nat
  floorsOk           : Bool
  proofLockOk        : Bool
  results            : List ModuleSpecResult
  errors             : List String

def totalSpecsInResult (r : ModuleSpecResult) : Nat :=
  r.laws.length + r.machines.length + r.fieldSpecs.length + r.grammarSpecs.length + r.budgetSpecs.length

def totalWitnessesInResult (r : ModuleSpecResult) : Nat :=
  r.machines.foldl (fun acc m => acc + m.witnessTraces.length) 0

/-- Audits a list of `(path, source)` modules purely (usable in both CLI and mutant tests!). -/
def auditModuleSources (mods : List (String × String)) (proofLockEntries : List ProofLockEntry := []) :
    SpecAuditReport := Id.run do
  let results := mods.map (fun (p, s) => verifyModuleSpecs p s)
  let modCnt := results.length
  let evalSpecs := results.foldl (fun a r => a + totalSpecsInResult r) 0
  let lawCnt := results.foldl (fun a r => a + r.laws.length) 0
  let machCnt := results.foldl (fun a r => a + r.machines.length) 0
  let witCnt := results.foldl (fun a r => a + totalWitnessesInResult r) 0
  let fldCnt := results.foldl (fun a r => a + r.fieldSpecs.length) 0
  let grmCnt := results.foldl (fun a r => a + r.grammarSpecs.length) 0
  let bdgCnt := results.foldl (fun a r => a + r.budgetSpecs.length) 0
  -- Enforce positive floor counts via Pure-Kernel `checkSpecAuditFloors`!
  let floors : SpecAuditSummary := {
    moduleCount := modCnt
    evaluatedSpecs := evalSpecs
    specMachineCount := machCnt
    evaluatedWitnesses := witCnt
  }
  let floorsOk := checkSpecAuditFloors floors
  -- Enforce every module has >= 1 passing spec and zero counterexample failures,
  -- AND every `spec law` / `spec machine` passes Pure-Kernel re-verification!
  let mut errs : List String := []
  for r in results do
    if totalSpecsInResult r == 0 then
      errs := errs ++ [s!"{r.modulePath}: 0 spec blocks evaluated (anti-vacuity floor violated)"]
    for f in r.failures do
      errs := errs ++ [s!"{r.modulePath}: {f.render}"]
    for law in r.laws do
      if !checkSpecLaw law then
        errs := errs ++ [s!"{r.modulePath}: Pure-Kernel checkSpecLaw rejected {law.name}"]
    for m in r.machines do
      if !checkSpecMachine m then
        errs := errs ++ [s!"{r.modulePath}: Pure-Kernel checkSpecMachine rejected {m.name}"]
  if !floorsOk then
    errs := errs ++ [s!"spec-audit floors violated (modules={modCnt}, specs={evalSpecs}, machines={machCnt}, witnesses={witCnt})"]
  -- Verify `tools/proof-lock.json` entries have no duplicate spec names and valid SHA-256 bindings
  let allVcs := results.flatMap (fun r => r.vcHashes)
  let lockOk := verifyProofLockEntries proofLockEntries allVcs
  if !lockOk then
    let mismatchDetails := proofLockEntries.filterMap fun e =>
      match allVcs.find? (fun (sn, _) => sn == e.specName) with
      | none => some s!"orphaned entry {e.specName}"
      | some (_, actualH) =>
        if actualH != e.vcSha256 then some s!"{e.specName}: locked={e.vcSha256} actual={actualH}" else none
    let detailStr := if mismatchDetails.isEmpty then "" else s!" ({String.intercalate "; " mismatchDetails})"
    errs := errs ++ [s!"tools/proof-lock.json failed Pure-Kernel checkProofLockBinding{detailStr}"]
  pure {
    modulesScanned := modCnt
    evaluatedSpecs := evalSpecs
    specLawCount := lawCnt
    specMachineCount := machCnt
    evaluatedWitnesses := witCnt
    fieldSpecCount := fldCnt
    grammarSpecCount := grmCnt
    budgetSpecCount := bdgCnt
    floorsOk := floorsOk
    proofLockOk := lockOk
    results := results
    errors := errs
  }

/-- Runs the full repository spec audit across `canonicalSpecModulePaths` + `tools/proof-lock.json`! -/
def runRepoSpecAudit : IO SpecAuditReport := do
  let mut mods : List (String × String) := []
  let mut missingErrs : List String := []
  for p in canonicalSpecModulePaths do
    let fp : System.FilePath := ⟨p⟩
    if ← fp.pathExists then
      let src ← IO.FS.readFile fp
      mods := mods ++ [(p, src)]
    else
      missingErrs := missingErrs ++ [s!"missing required spec module: {p}"]
  let hasToolchainDir ← System.FilePath.pathExists "Wrela"
  let lockFp : System.FilePath := ⟨"tools/proof-lock.json"⟩
  let (lockEntries, lockParseErrs) ←
    if ← lockFp.pathExists then
      let raw ← IO.FS.readFile lockFp
      match parseProofLockJsonChecked raw with
      | .ok es => pure (es, [])
      | .error pe => pure ([], [s!"tools/proof-lock.json parse error: {pe}"])
    else
      pure ([], if hasToolchainDir then ["missing tools/proof-lock.json"] else [])
  let rep := auditModuleSources mods lockEntries
  -- Cryptographically verify actual on-disk SHA-256 AND theorem presence for every ratified proof
  -- file in `tools/proof-lock.json` whenever running inside the toolchain repository!
  let mut fileLockErrs : List String := lockParseErrs
  if hasToolchainDir && lockEntries.isEmpty then
    fileLockErrs := fileLockErrs ++ ["tools/proof-lock.json has 0 ratified entries"]
  for entry in lockEntries do
    let pfp : System.FilePath := ⟨entry.proofFilePath⟩
    if !(← pfp.pathExists) then
      fileLockErrs := fileLockErrs ++ [s!"proof-lock file missing: {entry.proofFilePath}"]
    else
      let bytes ← IO.FS.readBinFile pfp
      let actualSha := Wrela.Impl.Crypto.Sha256.toHex (Wrela.Impl.Crypto.Sha256.sha256 bytes)
      if !checkProofLockBinding entry.specName entry.vcSha256 actualSha lockEntries then
        fileLockErrs := fileLockErrs ++ [s!"proof-lock SHA-256 mismatch for {entry.specName} ({entry.proofFilePath})"]
      let pSrc ← IO.FS.readFile pfp
      let shortThm := (entry.theoremName.splitOn ".").getLastD entry.theoremName
      let hasThm := (pSrc.splitOn s!"theorem {shortThm}").length > 1 ||
                    (pSrc.splitOn s!"def {shortThm}").length > 1
      if shortThm.isEmpty || !hasThm then
        fileLockErrs := fileLockErrs ++ [s!"proof-lock theorem '{entry.theoremName}' not found in {entry.proofFilePath}"]
  pure { rep with
    proofLockOk := rep.proofLockOk && fileLockErrs.isEmpty
    errors := missingErrs ++ fileLockErrs ++ rep.errors }

/-- Formats extremal boundary traces for every `spec machine` (`w prove --show-boundaries`). -/
def formatBoundaryTraces (rep : SpecAuditReport) (maxPerMachine : Nat := 4) : String :=
  Id.run do
    let mut lines : List String := []
    for r in rep.results do
      for m in r.machines do
        let traces := synthesizeBoundaryTraces m maxPerMachine
        lines := lines ++ [s!"machine {r.modulePath}::{m.name} (branches={m.transitions.length}, witnesses={m.witnessTraces.length}, boundary_traces={traces.length}):"]
        for (initSt, steps, finSt) in traces do
          let fmtSt (st : List (Nat × Int)) :=
            String.intercalate ", " (st.map (fun (v, x) => s!"v{v}={x}"))
          lines := lines ++ [s!"  init=[{fmtSt initSt}] --steps={steps}--> final=[{fmtSt finSt}]"]
    String.intercalate "\n" lines

end Wrela.Impl.Frontend.SpecAudit
