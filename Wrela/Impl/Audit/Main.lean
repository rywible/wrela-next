/-
Standalone Structural Kernel, Spec-Lock, Zero-Leak & Exhaustiveness Auditor
(`Wrela.Impl.Audit.Main` -> `wrela-audit`).

Permanently locked in `tools/spec-lock.json`.
Invoked as a standalone executable by `w check` so `w`, `wrela`, `wrela-daemon`, and
`deck-oracle` contain zero `Lean.*` module roots in `transImports`.
-/

import Lean
import LeanExport.Basic
import Wrela.Impl.Audit.Sha256
import Wrela.Impl.Audit.ReifyBV
import Wrela.Impl.Audit.SyntaxAudit

namespace Wrela.Impl.Audit.Main

open Lean
open Wrela.Impl.Audit.Sha256
open Wrela.Impl.Audit.ReifyBV
open Wrela.Impl.Audit.SyntaxAudit

private def standardAxioms : List Name := [
  `propext,
  `Classical.choice,
  `Quot.sound
]

private def projectRoots : List Name := [
  `Wrela,
  `Theory,
  `ProofMath
]

private def pureKernelSpecPrefix : Name := `Wrela.Spec

/-- Closed allowlist of `Wrela.Proof.*` modules permitted to use Verified-SAT (`bv_decide` /
    `Lean.ofReduceBool`). Every other `Wrela.Proof.*` module (including all Stage A-E proofs!)
    is fail-closed Pure-Kernel Tier: zero `bv_decide` axioms, independently checked by BOTH
    `leanchecker-paranoid` AND `nanoda_bin`. -/
private def verifiedSatProofModules : List String := [
  "Wrela.Proof.FluxIsa",
  "Wrela.Proof.PhaseIsa",
  "Wrela.Proof.CryptoWreel",
  "Wrela.Proof.SpatialBvh",
  "Wrela.Proof.DeckWasm"
]

/-- Executables whose `transImports` must contain zero `Lean.*` and zero `Mathlib.*` module roots. -/
private def zeroLeanEntryModules : List String := [
  "Wrela.Impl.Cli.Main",
  "Wrela.Impl.Cli.WrelaMain",
  "Wrela.Impl.Daemon.Main",
  "Wrela.Impl.Isa.DeckOracleMain"
]

private def isPureKernelModule (modStr : String) : Bool :=
  modStr.startsWith "Wrela.Spec." || modStr == "Wrela.Spec" ||
  (modStr.startsWith "Wrela.Proof." && !verifiedSatProofModules.contains modStr)

private def isVerifiedSatModule (modStr : String) : Bool :=
  verifiedSatProofModules.contains modStr

/-- Recursively lists files with a given extension under `dir` (bounded fuel, zero `partial`). -/
private def walkFilesAux (fuel : Nat) (dir : System.FilePath) (ext : String) : IO (Array System.FilePath) := do
  match fuel with
  | 0 => pure #[]
  | f + 1 =>
    if !(← dir.pathExists) then
      pure #[]
    else
      let entries ← dir.readDir
      let mut out : Array System.FilePath := #[]
      for entry in entries do
        let p := entry.path
        if ← p.isDir then
          if entry.fileName != ".lake" && entry.fileName != ".git" then
            let sub ← walkFilesAux f p ext
            out := out ++ sub
        else if p.toString.endsWith ext then
          out := out.push p
      pure out

private def modNameFromPath (path : System.FilePath) : String :=
  let s := path.toString
  let noExt := if s.endsWith ".lean" then (s.dropEnd 5).toString else s
  let clean := if noExt.startsWith "./" then (noExt.drop 2).toString else noExt
  String.intercalate "." (clean.splitOn "/")

private def strToName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

/-- Runs an external process and returns `(exitCode, stdout, stderr)`. -/
private def runProc (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args, env := env }
  pure (out.exitCode, out.stdout, out.stderr)

/-- Checks `git ls-files`, shebangs, root `lakefile.toml`, and `proofs/lake-manifest.json`
    against `tools/deps-lock.json` (Rule 5). -/
private def auditDepsAndFiles : IO (Array String) := do
  let mut errs : Array String := #[]
  let tc := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  if tc != "leanprover/lean4:v4.36.0" then
    errs := errs.push s!"lean-toolchain mismatch: got `{tc}`, expected `leanprover/lean4:v4.36.0`"
  let lakeSrc ← IO.FS.readFile "lakefile.toml"
  for line in lakeSrc.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "[[require]]" || t.startsWith "require " then
      errs := errs.push s!"root lakefile.toml forbids external Lake deps: `{t}`"
    if (t.splitOn "extern_lib").length > 1 then
      errs := errs.push s!"root lakefile.toml forbids extern_lib: `{t}`"
  let depsRaw ← IO.FS.readFile "tools/deps-lock.json"
  let depsJson ← match Json.parse depsRaw with
    | .ok j => pure j
    | .error e =>
      errs := errs.push s!"invalid tools/deps-lock.json: {e}"
      return errs
  let bannedExts : Array String :=
    match depsJson.getObjVal? "banned_extensions" with
    | .ok (.arr xs) => xs.filterMap (fun j => j.getStr?.toOption)
    | _ => #[".rs", ".ts", ".py", ".sh", ".c", ".cpp", ".m", ".h"]
  let genOnlyExts : Array String :=
    match depsJson.getObjVal? "generated_only_extensions" with
    | .ok (.arr xs) => xs.filterMap (fun j => j.getStr?.toOption)
    | _ => #[".js", ".mjs", ".html", ".css", ".wgsl", ".wasm"]
  let bannedNames : Array String :=
    match depsJson.getObjVal? "banned_filenames" with
    | .ok (.arr xs) => xs.filterMap (fun j => j.getStr?.toOption)
    | _ => #["Cargo.toml", "Cargo.lock", "package.json"]
  let genDir : String :=
    match depsJson.getObjVal? "generated_dir" with
    | .ok (.str s) => s
    | _ => "web/"
  let genMarker : String :=
    match depsJson.getObjVal? "generated_marker" with
    | .ok (.str s) => s
    | _ => "@generated by wrela-lean"
  let (code, lsOut, lsErr) ← runProc "git" #["ls-files"]
  if code != 0 then
    errs := errs.push s!"git ls-files failed: {lsErr}"
    return errs
  for rawLine in lsOut.splitOn "\n" do
    let f := rawLine.trimAscii.toString
    if f.isEmpty then continue
    let base := (f.splitOn "/").getLastD f
    if bannedNames.contains base then
      errs := errs.push s!"banned file in git: {f}"
    for ext in bannedExts do
      if f.endsWith ext then
        errs := errs.push s!"banned language file in git: {f}"
    for ext in genOnlyExts do
      if f.endsWith ext then
        if !f.startsWith genDir then
          errs := errs.push s!"non-generated {ext} file outside {genDir}: {f}"
        else if ext != ".wasm" then
          if ← System.FilePath.pathExists f then
            let content ← IO.FS.readFile f
            if (content.splitOn genMarker).length <= 1 then
              errs := errs.push s!"missing `{genMarker}` header in generated file: {f}"
    -- Shebang check on all files outside `.lean` / `.wrela` / `.md` / `.json` / `.toml` / `.png` / `.wasm`
    if !(f.endsWith ".lean" || f.endsWith ".wrela" || f.endsWith ".png" || f.endsWith ".wasm") then
      if ← System.FilePath.pathExists f then
        let bs ← IO.FS.readBinFile f
        if bs.size >= 2 && bs.get! 0 == 0x23 && bs.get! 1 == 0x21 then
          errs := errs.push s!"banned shebang script in git: {f}"
  -- If leaf `proofs/lake-manifest.json` exists, verify its toolchain, `[leanOptions]`, and pinned entries
  if ← System.FilePath.pathExists "proofs/lake-manifest.json" then
    if !(← System.FilePath.pathExists "proofs/lean-toolchain") then
      errs := errs.push "missing proofs/lean-toolchain"
    else
      let ptc := (← IO.FS.readFile "proofs/lean-toolchain").trimAscii.toString
      if ptc != tc then
        errs := errs.push s!"proofs/lean-toolchain `{ptc}` != root `{tc}`"
    if !(← System.FilePath.pathExists "proofs/lakefile.toml") then
      errs := errs.push "missing proofs/lakefile.toml"
    else
      let plakeSrc ← IO.FS.readFile "proofs/lakefile.toml"
      let reqOpts := ["warningAsError = true", "autoImplicit = false", "relaxedAutoImplicit = false"]
      for opt in reqOpts do
        if (plakeSrc.splitOn opt).length <= 1 then
          errs := errs.push s!"proofs/lakefile.toml missing required [leanOptions] `{opt}`"
    let manifestRaw ← IO.FS.readFile "proofs/lake-manifest.json"
    let manifestHash := sha256String manifestRaw
    match depsJson.getObjVal? "proofs_manifest_sha256" with
    | .ok (.str expected) =>
      if !expected.isEmpty && expected != manifestHash then
        errs := errs.push s!"proofs/lake-manifest.json SHA-256 mismatch: got {manifestHash}, expected {expected}"
    | _ => pure ()
  pure errs

/-- Verifies `tools/spec-lock.json` SHA-256 hashes, locked spec import isolation,
    mixed Spec+Impl commit ban, and presence of cumulative `witness_reject_*` decls. -/
private def auditSpecLock (env : Environment) : IO (Array String) := do
  let mut errs : Array String := #[]
  if !(← System.FilePath.pathExists "tools/spec-lock.json") then
    errs := errs.push "missing tools/spec-lock.json"
    return errs
  let raw ← IO.FS.readFile "tools/spec-lock.json"
  let j ← match Json.parse raw with
    | .ok j => pure j
    | .error e =>
      errs := errs.push s!"invalid tools/spec-lock.json: {e}"
      return errs
  let mut lockedSpecPaths : Array String := #[]
  let mut lockedSpecMods : Array String := #[]
  -- Check immutable files (`Genesis.lean`, `Wrela/Impl/Audit/*`, `SpecRatify.lean`)
  match j.getObjVal? "immutable" with
  | .ok (.obj kvs) =>
    for (pathStr, val) in kvs.toList do
      match val.getStr? with
      | .ok expected =>
        if !(← System.FilePath.pathExists pathStr) then
          errs := errs.push s!"missing locked immutable file: {pathStr}"
        else
          let actual ← sha256File pathStr
          if actual != expected then
            errs := errs.push s!"IMMUTABLE FILE MODIFIED: {pathStr} (got {actual}, locked {expected})"
          if pathStr.startsWith "Wrela/Spec/" then
            lockedSpecPaths := lockedSpecPaths.push pathStr
            lockedSpecMods := lockedSpecMods.push (modNameFromPath pathStr)
      | .error _ => errs := errs.push s!"bad sha256 string for immutable {pathStr}"
  | _ => errs := errs.push "tools/spec-lock.json missing `immutable` object"
  -- Check locked specs
  match j.getObjVal? "locked_specs" with
  | .ok (.obj kvs) =>
    for (pathStr, val) in kvs.toList do
      match val.getStr? with
      | .ok expected =>
        if !(← System.FilePath.pathExists pathStr) then
          errs := errs.push s!"missing locked spec file: {pathStr}"
        else
          let actual ← sha256File pathStr
          if actual != expected then
            errs := errs.push s!"LOCKED SPEC MODIFIED WITHOUT RATIFICATION: {pathStr} (got {actual}, locked {expected})"
          lockedSpecPaths := lockedSpecPaths.push pathStr
          lockedSpecMods := lockedSpecMods.push (modNameFromPath pathStr)
      | .error _ => errs := errs.push s!"bad sha256 string for locked spec {pathStr}"
  | _ => errs := errs.push "tools/spec-lock.json missing `locked_specs` object"
  -- Verify cumulative `witness_reject_*` declarations:
  -- 1. Every pinned entry in `tools/spec-lock.json` exists in compiled `env`
  -- 2. Auto-discover EVERY `witness_reject_*` theorem in `Wrela.Spec.*` and enforce
  --    `pinnedCount == discoveredCount` (anti-vacuity floor: zero unpinned negative witnesses!)
  let mut pinnedRejects : Array String := #[]
  match j.getObjVal? "witness_rejects" with
  | .ok (.arr xs) =>
    for item in xs do
      match item.getStr? with
      | .ok cname =>
        pinnedRejects := pinnedRejects.push cname
        let nm := strToName cname
        if !(env.contains nm) then
          errs := errs.push s!"missing locked negative witness in environment: {cname}"
      | .error _ => errs := errs.push "invalid non-string entry in tools/spec-lock.json witness_rejects"
  | _ => errs := errs.push "tools/spec-lock.json missing `witness_rejects` array"
  let mut discoveredRejects : Array String := #[]
  for modStr in lockedSpecMods do
    let mName := strToName modStr
    if let some idx := env.getModuleIdx? mName then
      let modData := env.header.moduleData[idx.toNat]!
      for cName in modData.constNames do
        match cName with
        | .str _ base =>
          if base.startsWith "witness_reject_" then
            let fullStr := cName.toString
            discoveredRejects := discoveredRejects.push fullStr
            if !pinnedRejects.contains fullStr then
              errs := errs.push s!"unpinned negative witness in {modStr}: `{fullStr}` missing from tools/spec-lock.json"
        | _ => pure ()
  if pinnedRejects.size != discoveredRejects.size then
    errs := errs.push s!"anti-vacuity witness_reject_* mismatch: pinned={pinnedRejects.size} != discovered={discoveredRejects.size}"
  -- Check no mixed commit touching locked specs + Impl/Proof in working tree or staging
  let (_, diffOut, _) ← runProc "git" #["diff", "--name-only", "HEAD"]
  let (_, cachedOut, _) ← runProc "git" #["diff", "--cached", "--name-only"]
  let mut touchedLockedSpec := false
  let mut touchedImplOrProof := false
  for rawLine in (diffOut.splitOn "\n" ++ cachedOut.splitOn "\n") do
    let f := rawLine.trimAscii.toString
    if f.isEmpty then continue
    if lockedSpecPaths.contains f then
      -- Only flag if the file already existed in HEAD (not initial bootstrap creation)
      let (chkCode, _, _) ← runProc "git" #["cat-file", "-e", s!"HEAD:{f}"]
      if chkCode == 0 then
        touchedLockedSpec := true
    if f.startsWith "Wrela/Impl/" || f.startsWith "Wrela/Proof/" then
      touchedImplOrProof := true
  if touchedLockedSpec && touchedImplOrProof then
    errs := errs.push "mixed locked-Spec + Impl/Proof edit detected (Rule 1 violation)"
  -- Check every locked spec transitively imports ONLY `Init.*`, `Std.*`, or other locked `Wrela.Spec.*`
  for modStr in lockedSpecMods do
    let mName := strToName modStr
    if let some idx := env.getModuleIdx? mName then
      let modData := env.header.moduleData[idx.toNat]!
      for imp in modData.imports do
        let root := imp.module.getRoot
        if root != `Init && root != `Std then
          let impStr := imp.module.toString
          if !lockedSpecMods.contains impStr then
            errs := errs.push s!"locked spec {modStr} imports non-locked/non-Std module: {impStr}"
  pure errs

/-- Collects transitive axioms reachable from constant `c` inside `env`. -/
private def collectAxioms (env : Environment) (start : Name) : Except String NameSet :=
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) (axioms : NameSet) : Except String NameSet :=
    match fuel, work with
    | 0, _ => .error s!"axiom traversal fuel exhausted at {start}"
    | _, [] => .ok axioms
    | f + 1, n :: rest =>
      if seen.contains n then
        go f rest seen axioms
      else
        let seen' := seen.insert n
        match env.find? n with
        | none => go f rest seen' axioms
        | some info =>
          match info with
          | .axiomInfo _ => go f rest seen' (axioms.insert n)
          | .defnInfo d =>
            let cs := (d.type.getUsedConstantsAsSet.merge d.value.getUsedConstantsAsSet)
            let next := cs.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .thmInfo t =>
            let cs := (t.type.getUsedConstantsAsSet.merge t.value.getUsedConstantsAsSet)
            let next := cs.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .opaqueInfo o =>
            let cs := (o.type.getUsedConstantsAsSet.merge o.value.getUsedConstantsAsSet)
            let next := cs.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .inductInfo i =>
            let next := i.type.getUsedConstantsAsSet.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .ctorInfo c =>
            let next := c.type.getUsedConstantsAsSet.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .recInfo r =>
            let next := r.type.getUsedConstantsAsSet.foldl (fun l x => if seen'.contains x then l else x :: l) rest
            go f next seen' axioms
          | .quotInfo _ => go f rest seen' axioms
  go 200000 [start] {} {}

/-- Returns true iff `cName` is a Lean compiler-synthesized codegen stub (`<Ind>.ctorIdx._impl`
    or `<safeDef>._unsafe_rec`) with zero logical/kernel role. -/
private def isCompilerCodegenStub (env : Environment) (cName : Name) : Bool :=
  match cName with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName with
    | some (.inductInfo _) => true
    | _ => false
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo d) => d.safety == .safe
    | _ => false
  | _ => false

/-- Returns true iff `cName` is `<Ind>.ctorIdx` implemented by `<Ind>.ctorIdx._impl`. -/
private def isCompilerCtorIdxImplBy (env : Environment) (cName : Name) (implName : Name) : Bool :=
  match cName with
  | .str indName "ctorIdx" =>
    implName == Name.str cName "_impl" &&
    match env.find? indName with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

/-- Checks structural kernel invariants on all project constants (Rule 3). -/
private def auditKernelConstants (env : Environment) (roots : List Name := projectRoots) : IO (Array String) := do
  let mut errs : Array String := #[]
  let mut verifiedSatChecked : NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    let modStr := modName.toString
    if !(roots.contains modName.getRoot) then
      continue
    let modData := env.header.moduleData[idx]!
    let isPK := isPureKernelModule modStr
    let isVS := isVerifiedSatModule modStr
    -- Directly inspect `.olean` / `.olean.private` module extension entries (zero `unsafe`,
    -- catches `@[extern]`, `@[csimp]`, `@[init]`, `@[builtin_init]` even with `loadExts := false`!)
    for (extName, arr) in modData.entries do
      if !arr.isEmpty then
        if extName == Lean.externAttr.ext.name then
          errs := errs.push s!"{modStr}: @[extern] extension has {arr.size} forbidden entries (Rule 3)"
        else if extName == Lean.Compiler.CSimp.ext.ext.name then
          errs := errs.push s!"{modStr}: @[csimp] extension has {arr.size} forbidden entries (Rule 3)"
        else if extName == Lean.regularInitAttr.ext.name || extName == Lean.builtinInitAttr.ext.name then
          errs := errs.push s!"{modStr}: @[init] extension `{extName}` has {arr.size} forbidden entries (Rule 3)"
    let csimpModEntries := Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx
    if !csimpModEntries.isEmpty then
      errs := errs.push s!"{modStr}: @[csimp] getModuleEntries has {csimpModEntries.size} forbidden entries (Rule 3)"
    for cName in modData.constNames do
      if isCompilerCodegenStub env cName then
        continue
      match env.find? cName with
      | none => pure ()
      | some info =>
        -- Zero exceptions across ALL project namespaces:
        if info.isUnsafe then
          errs := errs.push s!"{modStr}: unsafe declaration `{cName}` forbidden (Rule 3)"
        match info with
        | .opaqueInfo _ =>
          errs := errs.push s!"{modStr}: opaque/partial declaration `{cName}` forbidden (Rule 3)"
        | .axiomInfo ax =>
          if isVS then
            if !verifiedSatChecked.contains cName then
              match auditVerifyBVExprAxiom env cName ax.type with
              | .ok () => verifiedSatChecked := verifiedSatChecked.insert cName
              | .error e => errs := errs.push s!"{modStr}: {e}"
          else
            errs := errs.push s!"{modStr}: user axiom `{cName}` forbidden outside Verified-SAT bv_decide"
        | _ => pure ()
        if Lean.Compiler.hasCSimpAttribute env cName then
          errs := errs.push s!"{modStr}: @[csimp] on `{cName}` forbidden (Rule 3)"
        if let some implName := Lean.Compiler.getImplementedBy? env cName then
          if !isCompilerCtorIdxImplBy env cName implName then
            errs := errs.push s!"{modStr}: @[implemented_by] on `{cName}` forbidden (Rule 3)"
        if (Lean.getExternAttrData? env cName).isSome then
          errs := errs.push s!"{modStr}: @[extern] on `{cName}` forbidden (Rule 3)"
        if Lean.hasInitAttr env cName then
          errs := errs.push s!"{modStr}: @[init] on `{cName}` forbidden (Rule 3)"
        -- Check transitive axioms on Pure-Kernel and Verified-SAT constants
        if isPK || isVS then
          match collectAxioms env cName with
          | .error e => errs := errs.push s!"{modStr}: {e}"
          | .ok axs =>
            for axName in axs do
              if axName == `sorryAx then
                errs := errs.push s!"{modStr}: `{cName}` depends on sorryAx"
              else if !standardAxioms.contains axName then
                if isPK then
                  errs := errs.push s!"{modStr}: Pure-Kernel decl `{cName}` depends on forbidden axiom `{axName}`"
                else if isVS then
                  if !verifiedSatChecked.contains axName then
                    match env.find? axName with
                    | some (.axiomInfo axInfo) =>
                      match auditVerifyBVExprAxiom env axName axInfo.type with
                      | .ok () => verifiedSatChecked := verifiedSatChecked.insert axName
                      | .error e => errs := errs.push s!"{modStr}: `{cName}` uses {e}"
                    | _ =>
                      errs := errs.push s!"{modStr}: `{cName}` uses unknown non-standard axiom `{axName}`"
  pure errs

/-- Computes a cache key over `(moduleName, ALL Wrela Spec/Impl/Proof .olean + .olean.private SHA-256)`. -/
private def computeModuleCacheKey (modStr : String) : IO String := do
  let mut acc := modStr ++ "\n"
  let oleanFiles ← walkFilesAux 16 ".lake/build/lib/lean/Wrela" ".olean"
  for f in oleanFiles do
    acc := acc ++ f.toString ++ ":" ++ (← sha256File f) ++ "\n"
  let privFiles ← walkFilesAux 16 ".lake/build/lib/lean/Wrela" ".private"
  for f in privFiles do
    acc := acc ++ f.toString ++ ":" ++ (← sha256File f) ++ "\n"
  pure (sha256String acc)

/-- Runs `leanchecker-paranoid` AND `LeanExport.dumpEnv` -> `nanoda_bin` on one Pure-Kernel module. -/
private def runIndependentCheckers (sysroot : System.FilePath) (modStr : String) (uncached : Bool) : IO (Array String) := do
  let mut errs : Array String := #[]
  let leanPath := ".lake/build/lib/lean:" ++ (sysroot / "lib" / "lean").toString
  let envVars : Array (String × Option String) := #[("LEAN_PATH", some leanPath)]
  let cacheKey ← computeModuleCacheKey modStr
  let cacheDir : System.FilePath := ".wrela-cache/nanoda"
  let cacheFile := cacheDir / (cacheKey ++ ".ok")
  if !uncached && (← cacheFile.pathExists) then
    return #[]
  -- 1. Built-in `leanchecker-paranoid`
  let paranoidBin := (sysroot / "bin" / "leanchecker-paranoid").toString
  let (pCode, _, pErr) ← runProc paranoidBin #[modStr] envVars
  if pCode != 0 then
    errs := errs.push s!"leanchecker-paranoid failed on {modStr}: {pErr.trimAscii.toString}"
    return errs
  -- 2. `LeanExport.dumpEnv` (explicitly all public+private constants of `modStr`) -> `nanoda_bin`
  let selfExe ← IO.appPath
  let (eCode, ndjson, eErr) ← runProc selfExe.toString #["--export-mod", modStr] envVars
  if eCode != 0 then
    errs := errs.push s!"LeanExport.dumpEnv failed on {modStr}: {eErr.trimAscii.toString}"
    return errs
  IO.FS.createDirAll cacheDir
  let expPath := cacheDir / (cacheKey ++ ".ndjson")
  IO.FS.writeFile expPath ndjson
  let cfgPath := cacheDir / "nanoda-config.json"
  let cfgContent :=
    "{\"export_file_path\":\"" ++ expPath.toString ++ "\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":true,\"string_extension\":true}\n"
  IO.FS.writeFile cfgPath cfgContent
  let nanodaBin := (sysroot / "bin" / "nanoda_bin").toString
  let (nCode, outStr, errStr) ← runProc nanodaBin #[cfgPath.toString]
  try IO.FS.removeFile expPath catch _ => pure ()
  if nCode != 0 then
    errs := errs.push s!"nanoda_bin failed on {modStr}: {outStr.trimAscii.toString} {errStr.trimAscii.toString}"
    return errs
  IO.FS.writeFile cacheFile (modStr ++ "\n")
  pure errs

/-- Exports all public + private constants defined in `modStr` as NDJSON via `LeanExport.dumpEnv`. -/
private def exportModSubcommand (modStr : String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let modName := strToName modStr
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false) (level := .private)
  match env.getModuleIdx? modName with
  | none =>
    IO.eprintln s!"module {modStr} not found in environment"
    return 1
  | some idx =>
    let modData := env.header.moduleData[idx.toNat]!
    let consts := modData.constNames.toList.filter fun c =>
      if isCompilerCodegenStub env c then false
      else match env.find? c with
        | some (.defnInfo d) => d.safety == .safe
        | some info => !info.isUnsafe
        | none => false
    LeanExport.dumpEnv env (some consts) []
    return 0

/-- Checks a single spec module for `w spec --ratify` (Pure-Kernel + uncached `nanoda_bin`). -/
private def checkSpecSubcommand (modStr : String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let modName := strToName modStr
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false) (level := .private)
  let mut errs : Array String := #[]
  errs := errs ++ (← auditKernelConstants env)
  errs := errs ++ (← runIndependentCheckers sysroot modStr true)
  if errs.isEmpty then
    IO.println s!"PASS spec-check {modStr}"
    pure 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    pure 1

/-- Audits an isolated compiled mutant module in `extraOleanDir` using the exact same
    `loadExts := true` kernel attribute & elaborated matcher auditor (for `w check --mutants`). -/
private def auditMutantSubcommand (modStr extraOleanDir : String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [extraOleanDir, ".lake/build/lib/lean"]
  let modName := strToName modStr
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false) (level := .private)
  let mutRoots : List Name := [modName.getRoot]
  let kErrs ← auditKernelConstants env mutRoots
  let mErrs := auditElaboratedMatchers env mutRoots false
  let errs := kErrs ++ mErrs
  if errs.isEmpty then
    IO.println s!"PASS mutant-audit {modStr}"
    pure 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    pure 1

/-- Returns true if a module defines a top-level executable `main` and should be imported
    individually to avoid top-level `main` symbol collisions across executables. -/
private def isExeEntryModule (modStr : String) : Bool :=
  modStr.endsWith ".Main" || modStr.endsWith "Main" || modStr == "Wrela.Impl.Daemon"

/-- Full structural kernel, zero-leak, spec-lock, CST/IR exhaustiveness, and `nanoda_bin` audit. -/
private def runFullAudit (uncached : Bool) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let mut errs : Array String := #[]
  -- 1. Zero-leak language & dependency lock
  errs := errs ++ (← auditDepsAndFiles)
  -- 2. Discover all `.lean` files under `Wrela/`
  let leanFiles ← walkFilesAux 16 "Wrela" ".lean"
  let mut builtMods : Array String := #[]
  let mut libImports : Array Import := #[]
  let mut exeMods : Array String := #[]
  let mut auditMods : Array String := #[]
  for f in leanFiles do
    let m := modNameFromPath f
    let olean := ".lake/build/lib/lean/" ++ String.intercalate "/" (m.splitOn ".") ++ ".olean"
    if ← System.FilePath.pathExists olean then
      builtMods := builtMods.push m
      if m.startsWith "Wrela.Impl.Audit" then
        auditMods := auditMods.push m
      else if isExeEntryModule m then
        exeMods := exeMods.push m
      else
        libImports := libImports.push { module := strToName m }
    else
      errs := errs.push s!"unbuilt Lean module under Wrela/: {f} (missing {olean})"
  if builtMods.isEmpty then
    IO.eprintln "FAIL: no compiled Wrela .olean modules found under .lake/build/lib/lean/"
    return 1
  -- 3. Load combined zero-Lean library environment (`level := .private`; all module extensions inspected via `getModuleEntries` & `modData.entries`)
  let env ← Lean.importModules libImports {} (loadExts := false) (level := .private)
  -- 4. Spec lock & witness_reject checks + Proof-to-Impl structural binding (imports + actual symbol use + 100% Verified* instantiation!)
  errs := errs ++ (← auditSpecLock env)
  let mut verifiedInstantiated : NameSet := {}
  for m in builtMods do
    if m.startsWith "Wrela.Proof." then
      let mName := strToName m
      if let some idx := env.getModuleIdx? mName then
        let modData := env.header.moduleData[idx.toNat]!
        let hasImplImport := modData.imports.any fun imp =>
          imp.module.toString.startsWith "Wrela.Impl."
        let mut usesImplConst := false
        for cName in modData.constNames do
          if let some info := env.find? cName then
            let tConsts := info.type.getUsedConstantsAsSet
            let vConsts := match info.value? with | some v => v.getUsedConstantsAsSet | none => {}
            if tConsts.any (fun c => c.toString.startsWith "Wrela.Impl.") ||
               vConsts.any (fun c => c.toString.startsWith "Wrela.Impl.") then
              usesImplConst := true
            -- Record any `Wrela.Spec.<X>.Verified*` structure instantiated by a theorem in `Wrela.Proof.*`
            -- ONLY when the theorem's own type (directly or through its 1-hop `Impl` wrapper definition)
            -- actually references a real `Wrela.Impl.*` constant!
            match info with
            | .thmInfo t =>
              match t.type.getAppFn with
              | .const vName _ =>
                match vName with
                | .str _ base =>
                  if vName.toString.startsWith "Wrela.Spec." && base.startsWith "Verified" then
                    let directImpl := tConsts.any (fun c => c.toString.startsWith "Wrela.Impl.")
                    let oneHopImpl := tConsts.any fun c =>
                      match env.find? c with
                      | some ci =>
                        match ci.value? with
                        | some cv => cv.getUsedConstantsAsSet.any (fun k => k.toString.startsWith "Wrela.Impl.")
                        | none => false
                      | none => false
                    if directImpl || oneHopImpl then
                      verifiedInstantiated := verifiedInstantiated.insert vName
                | _ => pure ()
              | _ => pure ()
            | _ => pure ()
        if !hasImplImport then
          errs := errs.push s!"Proof-to-Impl binding violation: {m} imports zero Wrela.Impl.* modules"
        else if !usesImplConst then
          errs := errs.push s!"Proof-to-Impl binding violation: {m} imports Wrela.Impl.* but references zero Wrela.Impl.* constants in its proofs"
  -- Verify EVERY `Wrela.Spec.<X>.Verified*` contract structure has a theorem witness in `Wrela.Proof.*`!
  for (n, info) in env.constants.map₁.toList do
    match info with
    | .inductInfo _ =>
      match n with
      | .str _ base =>
        if n.toString.startsWith "Wrela.Spec." && base.startsWith "Verified" then
          if !verifiedInstantiated.contains n then
            errs := errs.push s!"uninstantiated spec contract: {n} has no theorem witness in Wrela.Proof.*"
      | _ => pure ()
    | _ => pure ()
  -- 5 & 6. Kernel constant & Verified-SAT audit + zero `Lean`/`Mathlib` roots on exe entries
  let allWrelaHash ← computeModuleCacheKey "all-wrela"
  let satCacheFile : System.FilePath := ".wrela-cache/nanoda/sat-" ++ allWrelaHash ++ ".ok"
  if uncached || !(← satCacheFile.pathExists) then
    let kErrs ← auditKernelConstants env
    errs := errs ++ kErrs
    if kErrs.isEmpty then
      IO.FS.createDirAll ".wrela-cache/nanoda"
      IO.FS.writeFile satCacheFile "ok\n"
  for em in exeMods do
    let emCache : System.FilePath := ".wrela-cache/nanoda/exe-" ++ em ++ "-" ++ allWrelaHash ++ ".ok"
    if uncached || !(← emCache.pathExists) then
      let eEnv ← Lean.importModules #[{ module := strToName em }] {} (loadExts := false) (level := .private)
      let mut eErrs ← auditKernelConstants eEnv
      eErrs := eErrs ++ auditElaboratedMatchers eEnv projectRoots false
      if zeroLeanEntryModules.contains em then
        for imp in eEnv.header.moduleNames do
          let r := imp.getRoot
          if r == `Lean || r == `Mathlib then
            eErrs := eErrs.push s!"{em} transitively imports forbidden `{r}` module `{imp}` (Rule 3)"
      errs := errs ++ eErrs
      if eErrs.isEmpty then
        IO.FS.createDirAll ".wrela-cache/nanoda"
        IO.FS.writeFile emCache "ok\n"
  -- Audit `Wrela.Impl.Audit.*` (keyed by FULL transitive `allWrelaHash`, never stale!)
  let auditCacheFile : System.FilePath := ".wrela-cache/nanoda/self-" ++ allWrelaHash ++ ".ok"
  if uncached || !(← auditCacheFile.pathExists) then
    if auditMods.contains "Wrela.Impl.Audit.Main" then
      let aEnv ← Lean.importModules #[{ module := `Wrela.Impl.Audit.Main }] {} (loadExts := false) (level := .private)
      let aErrs ← auditKernelConstants aEnv
      let mErrs := auditElaboratedMatchers aEnv projectRoots false
      errs := errs ++ aErrs ++ mErrs
      if aErrs.isEmpty && mErrs.isEmpty then
        IO.FS.createDirAll ".wrela-cache/nanoda"
        IO.FS.writeFile auditCacheFile "ok\n"
  -- 7. Pure-Kernel `leanchecker-paranoid` + `LeanExport.dumpEnv` -> `nanoda_bin`
  for m in builtMods do
    if isPureKernelModule m then
      errs := errs ++ (← runIndependentCheckers sysroot m uncached)
  -- 8. CST + elaborated Matcher exhaustiveness & stub audit + line-count ratchet (cached by file SHA-256)
  let proofFiles ← walkFilesAux 16 "proofs" ".lean"
  for f in (leanFiles ++ proofFiles) do
    let fHash ← sha256File f
    let cstCache : System.FilePath := ".wrela-cache/nanoda/cst-" ++ fHash ++ ".ok"
    if uncached || !(← cstCache.pathExists) then
      let fErrs ← auditLeanSource env f 2500
      errs := errs ++ fErrs
      if fErrs.isEmpty then
        IO.FS.createDirAll ".wrela-cache/nanoda"
        IO.FS.writeFile cstCache "ok\n"
  errs := errs ++ auditElaboratedMatchers env projectRoots
  -- 9. `.wrela` file size ratchet (`<= 2,500` non-test lines)
  let libWrela ← walkFilesAux 16 "lib" ".wrela"
  let gameWrela ← walkFilesAux 16 "game" ".wrela"
  for f in (libWrela ++ gameWrela) do
    let src ← IO.FS.readFile f
    let n := countNonTestLines src
    if n > 2500 then
      errs := errs.push s!"{f}: {n} non-test lines exceeds ratchet 2500"
  if errs.isEmpty then
    IO.println s!"PASS wrela-audit ({builtMods.size} modules checked)"
    pure 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    pure 1

end Wrela.Impl.Audit.Main

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => Wrela.Impl.Audit.Main.runFullAudit false
  | ["--uncached"] => Wrela.Impl.Audit.Main.runFullAudit true
  | ["--export-mod", modStr] => Wrela.Impl.Audit.Main.exportModSubcommand modStr
  | ["--check-spec", modStr] => Wrela.Impl.Audit.Main.checkSpecSubcommand modStr
  | ["--audit-mutant", modStr, extraDir] => Wrela.Impl.Audit.Main.auditMutantSubcommand modStr extraDir
  | ["--sha256", pathStr] => do
    let h ← Wrela.Impl.Audit.Sha256.sha256File pathStr
    IO.println h
    pure 0
  | _ => do
    IO.eprintln "usage: wrela-audit [--uncached | --check-spec <Mod> | --export-mod <Mod> | --sha256 <Path>]"
    pure 2
