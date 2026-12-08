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
  "Wrela.Proof.DeckWasm",
  "Wrela.Proof.Epoch2.FluxV2Isa",
  "Wrela.Proof.Epoch2.CryptoWreel",
  "Wrela.Proof.Epoch2.DeckWasm",
  "Wrela.Proof.AotWasmRefinement"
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

/-- Returns direct constant dependencies of a declaration `info` (excluding axioms/quots). -/
private def directUsedConsts (info : ConstantInfo) : NameSet :=
  match info with
  | .defnInfo d   => d.type.getUsedConstantsAsSet.merge d.value.getUsedConstantsAsSet
  | .thmInfo t    => t.type.getUsedConstantsAsSet.merge t.value.getUsedConstantsAsSet
  | .opaqueInfo o => o.type.getUsedConstantsAsSet.merge o.value.getUsedConstantsAsSet
  | .inductInfo i => i.type.getUsedConstantsAsSet
  | .ctorInfo c   => c.type.getUsedConstantsAsSet
  | .recInfo r    => r.type.getUsedConstantsAsSet
  | .axiomInfo _  => {}
  | .quotInfo _   => {}

/-- Memoized linear `O(V + E)` transitive axiom collector sharing `memo` across all constants
    in `auditKernelConstants`. Tracks strict `ancestors` so direct self-recursion caches cleanly
    and mutual-recursion SCCs never cache partial results. -/
private def collectAxiomsMemoAux (env : Environment) (memoRef : IO.Ref (Std.HashMap Name NameSet))
    (fuel : Nat) (ancestors : NameSet) (cur : Name) : IO (Except String (NameSet × Bool)) := do
  match fuel with
  | 0 => pure (.error s!"axiom traversal fuel exhausted at {cur}")
  | f + 1 =>
    let memo ← memoRef.get
    if let some cached := memo[cur]? then
      return .ok (cached, false)
    if ancestors.contains cur then
      return .ok ({}, true)
    match env.find? cur with
    | none =>
      memoRef.modify (fun mp => mp.insert cur {})
      pure (.ok ({}, false))
    | some (.axiomInfo _) =>
      let single := NameSet.empty.insert cur
      memoRef.modify (fun mp => mp.insert cur single)
      pure (.ok (single, false))
    | some (.quotInfo _) =>
      memoRef.modify (fun mp => mp.insert cur {})
      pure (.ok ({}, false))
    | some info =>
      let deps := directUsedConsts info
      let nextAnc := ancestors.insert cur
      let mut acc : NameSet := {}
      let mut hitAnc := false
      for child in deps do
        if child != cur then
          match ← collectAxiomsMemoAux env memoRef f nextAnc child with
          | .error e => return .error e
          | .ok (cAxs, cHit) =>
            acc := acc.merge cAxs
            if cHit then hitAnc := true
      if !hitAnc then
        memoRef.modify (fun mp => mp.insert cur acc)
      pure (.ok (acc, hitAnc))

private def collectAxiomsMemo (env : Environment) (memoRef : IO.Ref (Std.HashMap Name NameSet))
    (start : Name) : IO (Except String NameSet) := do
  match ← collectAxiomsMemoAux env memoRef 200000 {} start with
  | .error e => pure (.error e)
  | .ok (axs, _) => pure (.ok axs)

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

/-- Checks structural kernel invariants on all project constants (Rule 3), optionally scoped
    to `onlyModules?` (avoiding redundant re-audits of shared transitive imports). -/
private def auditKernelConstants (env : Environment) (roots : List Name := projectRoots)
    (onlyModules? : Option NameSet := none) : IO (Array String) := do
  let mut errs : Array String := #[]
  let mut verifiedSatChecked : NameSet := {}
  let axMemo ← IO.mkRef ({} : Std.HashMap Name NameSet)
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    let modStr := modName.toString
    if !(roots.contains modName.getRoot) then
      continue
    match onlyModules? with
    | some allowed => if !allowed.contains modName then continue
    | none => pure ()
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
        -- Check transitive axioms on Pure-Kernel and Verified-SAT constants (linear memoized!)
        if isPK || isVS then
          match ← collectAxiomsMemo env axMemo cName with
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

/-- Collects the deterministic sorted transitive `Wrela.*` import closure of `modStr`
    directly from the loaded `Environment` header (bounded fuel, zero `partial`). -/
private def collectTransitiveWrelaImports (env : Environment) (modStr : String) : Array String :=
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) : NameSet :=
    match fuel, work with
    | 0, _ => seen
    | _, [] => seen
    | f + 1, m :: rest =>
      if seen.contains m then
        go f rest seen
      else
        let seen' := seen.insert m
        match env.getModuleIdx? m with
        | none => go f rest seen'
        | some idx =>
          let modData := env.header.moduleData[idx.toNat]!
          let next := modData.imports.foldl (fun acc imp =>
            if imp.module.getRoot == `Wrela && !seen'.contains imp.module then
              imp.module :: acc
            else acc) rest
          go f next seen'
  let start := strToName modStr
  let closure := go 4096 [start] {}
  let arr := closure.foldl (fun acc n => acc.push n.toString) #[]
  arr.qsort (· < ·)

/-- Returns the `.olean` and `.olean.private` paths for a `Wrela.*` module name. -/
private def oleanPathsForMod (modStr : String) : System.FilePath × System.FilePath :=
  let rel := ".lake/build/lib/lean/" ++ String.intercalate "/" (modStr.splitOn ".")
  (System.FilePath.mk (rel ++ ".olean"), System.FilePath.mk (rel ++ ".olean.private"))

/-- Computes a fast deterministic digest over the auditor's own source files + `lean-toolchain`
    (seconds -> <1 ms vs hashing the 102 MB `wrela-audit` binary). -/
private def computeAuditSelfHash : IO String := do
  let mut files : Array System.FilePath := #["lean-toolchain", "Wrela/Impl/Audit.lean"]
  let auditFiles ← walkFilesAux 8 "Wrela/Impl/Audit" ".lean"
  files := (files ++ auditFiles).qsort (fun a b => a.toString < b.toString)
  let mut acc := "audit-self-v3\n"
  for f in files do
    let h ← if ← f.pathExists then sha256File f else pure "missing"
    acc := acc ++ f.toString ++ ":" ++ h ++ "\n"
  pure (sha256String acc)

/-- Pre-populates `fileCache` for large `.olean` / `.olean.private` / `.lean` file sets using
    a single batched `/usr/bin/shasum -a 256` (macOS) or `/usr/bin/sha256sum` (Linux) call,
    falling back seamlessly to zero-copy pure-Lean `sha256File` if absent. -/
private def prehashFilesBatched (cache : IO.Ref (Std.HashMap String String))
    (paths : Array System.FilePath) : IO Unit := do
  let mut existing : Array String := #[]
  for p in paths do
    if ← p.pathExists then
      existing := existing.push p.toString
  if existing.isEmpty then return ()
  let (cmd?, baseArgs) : Option String × Array String ←
    if ← System.FilePath.pathExists "/usr/bin/shasum" then
      pure (some "/usr/bin/shasum", #["-a", "256"])
    else if ← System.FilePath.pathExists "/usr/bin/sha256sum" then
      pure (some "/usr/bin/sha256sum", #[])
    else
      pure (none, #[])
  match cmd? with
  | none => pure ()
  | some cmd =>
    let chunkSize := 200
    let mut off := 0
    while off < existing.size do
      let stop := min existing.size (off + chunkSize)
      let slice := existing.extract off stop
      let (rc, out, _) ← runProc cmd (baseArgs ++ slice)
      if rc == 0 then
        let mut updates : Array (String × String) := #[]
        for line in out.splitOn "\n" do
          if line.length > 66 then
            let hex := (line.take 64).toString
            let rest := (line.drop 64).toString
            let pStr :=
              if rest.startsWith "  " || rest.startsWith " *" then (rest.drop 2).toString
              else rest.trimAsciiStart.toString
            if !pStr.isEmpty then
              updates := updates.push (pStr, hex)
        cache.modify fun mp =>
          updates.foldl (fun m (k, v) => m.insert k v) mp
      off := stop

/-- Memoized file SHA-256 helper returning `"missing"` if absent. -/
private def sha256FileMemo (cache : IO.Ref (Std.HashMap String String)) (path : System.FilePath) : IO String := do
  let key := path.toString
  let m ← cache.get
  match m[key]? with
  | some h => pure h
  | none =>
    let h ← if ← path.pathExists then sha256File path else pure "missing"
    cache.modify (fun mp => mp.insert key h)
    pure h

/-- Computes a per-module cache key for external `leanchecker-paranoid` + `nanoda_bin` strictly
    over `(moduleName, lean-toolchain, transitive Wrela.* import closure .olean + .olean.private SHA-256)`.
    An edit to `Wrela/Impl/*` or `SyntaxAudit.lean` never invalidates `Wrela.Spec.*` external kernel caches! -/
private def computeNanodaCacheKey (env : Environment) (toolchainHash : String)
    (fileCache : IO.Ref (Std.HashMap String String)) (modStr : String) : IO String := do
  let mut acc := "v4-nanoda\n" ++ modStr ++ "\ntc:" ++ toolchainHash ++ "\n"
  let transMods := collectTransitiveWrelaImports env modStr
  for m in transMods do
    let (ol, priv) := oleanPathsForMod m
    let hOl ← sha256FileMemo fileCache ol
    let hPriv ← sha256FileMemo fileCache priv
    acc := acc ++ m ++ ":" ++ hOl ++ ":" ++ hPriv ++ "\n"
  pure (sha256String acc)

/-- Computes a per-module cache key strictly over `(moduleName, auditor source SHA-256,
    transitive Wrela.* import closure .olean + .olean.private SHA-256)`.
    An edit to `Wrela/Impl/*` never invalidates `Wrela.Spec.*` cache keys! -/
private def computeModuleCacheKey (env : Environment) (selfHash : String)
    (fileCache : IO.Ref (Std.HashMap String String)) (modStr : String) : IO String := do
  let mut acc := "v3-trans\n" ++ modStr ++ "\nself:" ++ selfHash ++ "\n"
  let transMods := collectTransitiveWrelaImports env modStr
  for m in transMods do
    let (ol, priv) := oleanPathsForMod m
    let hOl ← sha256FileMemo fileCache ol
    let hPriv ← sha256FileMemo fileCache priv
    acc := acc ++ m ++ ":" ++ hOl ++ ":" ++ hPriv ++ "\n"
  pure (sha256String acc)

/-- Collects all non-stub safe public+private constants defined in `modStr`. -/
private def safeModuleConsts (env : Environment) (modStr : String) : List Name :=
  match env.getModuleIdx? (strToName modStr) with
  | none => []
  | some idx =>
    let modData := env.header.moduleData[idx.toNat]!
    modData.constNames.toList.filter fun c =>
      if isCompilerCodegenStub env c then false
      else match env.find? c with
        | some (.defnInfo d) => d.safety == .safe
        | some info => !info.isUnsafe
        | none => false

/-- Exports all safe public+private constants of `modStrs` into `outPath` in a short-lived
    child process so the OS immediately reclaims `LeanExport`'s large expression-table heap
    before `leanchecker-paranoid` or `nanoda_bin` runs. -/
private def exportModsFileSubcommand (outPath : String) (modStrs : List String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let imports := modStrs.toArray.map fun m => { module := strToName m : Import }
  let env ← Lean.importModules imports {} (loadExts := false) (level := .private)
  let mut allConsts : List Name := []
  for modStr in modStrs do
    allConsts := allConsts ++ safeModuleConsts env modStr
  IO.FS.withFile outPath .write fun h => do
    let strm := IO.FS.Stream.ofHandle h
    IO.withStdout strm (LeanExport.dumpEnv env (some allConsts) [])
  pure 0

/-- Spawns a short-lived `wrela-audit --export-mods-file` child process to write NDJSON
    without retaining `LeanExport`'s 4 GB heap in the parent process. -/
private def dumpModsViaChild (sysroot : System.FilePath) (modStrs : List String)
    (expPath : System.FilePath) : IO (Except String Unit) := do
  let selfExe ← IO.appPath
  let leanPath := ".lake/build/lib/lean:" ++ (sysroot / "lib" / "lean").toString
  let envVars : Array (String × Option String) := #[("LEAN_PATH", some leanPath)]
  let args : Array String := #["--export-mods-file", expPath.toString] ++ modStrs.toArray
  let (rc, out, err) ← runProc selfExe.toString args envVars
  if rc != 0 then
    pure (.error s!"export-mods-file failed (exit {rc}): {out.trimAscii.toString} {err.trimAscii.toString}")
  else
    pure (.ok ())

/-- Executes `nanoda_bin` on an already-exported `.ndjson` file using a unique per-shard config. -/
private def runNanodaOnFile (sysroot : System.FilePath) (expPath cfgPath : System.FilePath)
    (label : String) : IO (Array String) := do
  let cfgContent :=
    "{\"export_file_path\":\"" ++ expPath.toString ++ "\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":true,\"string_extension\":true}\n"
  IO.FS.writeFile cfgPath cfgContent
  let nanodaBin := (sysroot / "bin" / "nanoda_bin").toString
  let (nCode, outStr, errStr) ← runProc nanodaBin #[cfgPath.toString]
  try IO.FS.removeFile expPath catch _ => pure ()
  try IO.FS.removeFile cfgPath catch _ => pure ()
  if nCode != 0 then
    pure #[s!"nanoda_bin failed on {label}: {outStr.trimAscii.toString} {errStr.trimAscii.toString}"]
  else
    pure #[]

/-- Exports `modStr` in a short-lived child process and verifies with `nanoda_bin` using a
    unique per-run `nanoda-config-<runKey>.json`. -/
private def runChildNanoda (sysroot : System.FilePath) (modStr runKey : String) : IO (Array String) := do
  let cacheDir : System.FilePath := ".wrela-cache/nanoda"
  IO.FS.createDirAll cacheDir
  let expPath := cacheDir / (runKey ++ ".ndjson")
  let cfgPath := cacheDir / ("nanoda-config-" ++ runKey ++ ".json")
  match ← dumpModsViaChild sysroot [modStr] expPath with
  | .error e => pure #[s!"{modStr}: {e}"]
  | .ok () => runNanodaOnFile sysroot expPath cfgPath modStr

private inductive CheckerJob where
  | paranoid (modStr : String)
  | nanodaShard (expPath cfgPath : System.FilePath) (label : String)
  deriving Inhabited

/-- Modules whose paranoid kernel reduction requires exclusive host RAM (run serially in Phase 2
    so 16 GB machines never swap-thrash). -/
private def isExclusiveRamModule (modStr : String) : Bool :=
  modStr == "Wrela.Spec.WgslSemantics"

/-- Runs `leanchecker-paranoid` AND sharded parallel `nanoda_bin` in two memory-safe phases:
    - Phase 1: all normal dirty Pure-Kernel modules in a 4-worker parallel pool (2 `nanoda_bin`
      shards exported via short-lived child so parent RAM stays tiny), caching immediately on pass.
    - Phase 2: RAM-heavy exclusive modules (e.g. Epoch 1 `Wrela.Spec.WgslSemantics`) run one at
      a time with full host RAM and zero swap thrashing, caching immediately on pass. -/
private def runIndependentCheckersBatch (sysroot : System.FilePath) (env : Environment)
    (dirtyMods : Array (String × String)) : IO (Array String) := do
  if dirtyMods.isEmpty then
    return #[]
  let leanPath := ".lake/build/lib/lean:" ++ (sysroot / "lib" / "lean").toString
  let envVars : Array (String × Option String) := #[("LEAN_PATH", some leanPath)]
  let paranoidBin := (sysroot / "bin" / "leanchecker-paranoid").toString
  let cacheDir : System.FilePath := ".wrela-cache/nanoda"
  IO.FS.createDirAll cacheDir
  let normalMods := dirtyMods.filter fun (m, _) => !isExclusiveRamModule m
  let heavyMods := dirtyMods.filter fun (m, _) => isExclusiveRamModule m
  let mut errs : Array String := #[]
  -- Phase 1: Parallel 4-worker pool over all normal dirty Pure-Kernel modules
  if !normalMods.isEmpty then
    let mut sized : Array (Nat × String × String) := #[]
    for (modStr, ck) in normalMods do
      let (ol, _) := oleanPathsForMod modStr
      let sz : Nat ← try (pure (← ol.metadata).byteSize.toNat) catch _ => pure 0
      sized := sized.push (sz, modStr, ck)
    sized := sized.qsort fun a b => a.1 > b.1
    let nonEmptyMods := sized.filter fun (_, m, _) => !(safeModuleConsts env m).isEmpty
    let numShards := min 2 nonEmptyMods.size
    let mut shardMods : Array (List String) := Array.replicate numShards []
    let mut shardKeys : Array String := Array.replicate numShards "sh-v4\n"
    for idx in [:nonEmptyMods.size] do
      let (_, m, ck) := nonEmptyMods[idx]!
      let s := idx % numShards
      shardMods := shardMods.set! s (shardMods[s]! ++ [m])
      shardKeys := shardKeys.set! s (shardKeys[s]! ++ m ++ ":" ++ ck ++ "\n")
    let mut jobs : Array CheckerJob := #[]
    for s in [:numShards] do
      let mods := shardMods[s]!
      if !mods.isEmpty then
        let sk := sha256String (shardKeys[s]!)
        let expPath := cacheDir / s!"shard-{s}-{sk}.ndjson"
        let cfgPath := cacheDir / s!"nanoda-config-shard-{s}-{sk}.json"
        match ← dumpModsViaChild sysroot mods expPath with
        | .error e => errs := errs.push s!"nanoda export shard {s}: {e}"
        | .ok () => jobs := jobs.push (.nanodaShard expPath cfgPath s!"shard {s} ({mods.length} mods)")
    if errs.isEmpty then
      let mut paranoidJobs : Array CheckerJob := #[]
      for (_, modStr, _) in sized do
        let mConsts := safeModuleConsts env modStr
        if !(modStr == "Wrela.Spec" && mConsts.isEmpty) then
          paranoidJobs := paranoidJobs.push (.paranoid modStr)
      let allJobs := jobs ++ paranoidJobs
      let nextIdx ← IO.mkRef (0 : Nat)
      let workerCount := min 4 allJobs.size
      let mut tasks : Array (Task (Except IO.Error (Array String))) := #[]
      for _ in [:workerCount] do
        let t ← IO.asTask (prio := .dedicated) do
          let mut wErrs : Array String := #[]
          for _ in [:allJobs.size] do
            let i ← nextIdx.modifyGet fun cur => (cur, cur + 1)
            if i >= allJobs.size then
              break
            match allJobs[i]! with
            | .paranoid modStr =>
              let (pCode, pOut, pErr) ← runProc paranoidBin #[modStr] envVars
              if pCode != 0 then
                wErrs := wErrs.push s!"leanchecker-paranoid failed on {modStr} (exit {pCode}): {pOut.trimAscii.toString} {pErr.trimAscii.toString}"
            | .nanodaShard expPath cfgPath label =>
              let nErrs ← runNanodaOnFile sysroot expPath cfgPath label
              wErrs := wErrs ++ nErrs
          pure wErrs
        tasks := tasks.push t
      let mut p1Errs : Array String := #[]
      for t in tasks do
        match ← IO.wait t with
        | .ok wErrs => p1Errs := p1Errs ++ wErrs
        | .error e => p1Errs := p1Errs.push s!"checker worker error: {e}"
      errs := errs ++ p1Errs
      if p1Errs.isEmpty then
        for (modStr, ck) in normalMods do
          IO.FS.writeFile (cacheDir / (ck ++ ".ok")) (modStr ++ "\n")
  -- Phase 2: Exclusive 1-at-a-time checking for RAM-heavy modules (zero swap thrashing!)
  for (modStr, ck) in heavyMods do
    let mut hErrs : Array String := #[]
    let (pCode, pOut, pErr) ← runProc paranoidBin #[modStr] envVars
    if pCode != 0 then
      hErrs := hErrs.push s!"leanchecker-paranoid failed on {modStr} (exit {pCode}): {pOut.trimAscii.toString} {pErr.trimAscii.toString}"
    if hErrs.isEmpty then
      hErrs := hErrs ++ (← runChildNanoda sysroot modStr ("heavy-" ++ ck))
    errs := errs ++ hErrs
    if hErrs.isEmpty then
      IO.FS.writeFile (cacheDir / (ck ++ ".ok")) (modStr ++ "\n")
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
  | some _ =>
    LeanExport.dumpEnv env (some (safeModuleConsts env modStr)) []
    return 0

/-- Checks a single spec module for `w spec --ratify` (Pure-Kernel + uncached `nanoda_bin`). -/
private def checkSpecSubcommand (modStr : String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let modName := strToName modStr
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false) (level := .private)
  let selfHash ← computeAuditSelfHash
  let fileCache ← IO.mkRef ({} : Std.HashMap String String)
  let ck ← computeModuleCacheKey env selfHash fileCache modStr
  let mut errs : Array String := #[]
  errs := errs ++ (← auditKernelConstants env)
  let leanPath := ".lake/build/lib/lean:" ++ (sysroot / "lib" / "lean").toString
  let (pCode, _, pErr) ← runProc (sysroot / "bin" / "leanchecker-paranoid").toString #[modStr] #[("LEAN_PATH", some leanPath)]
  if pCode != 0 then
    errs := errs.push s!"leanchecker-paranoid failed on {modStr}: {pErr.trimAscii.toString}"
  errs := errs ++ (← runChildNanoda sysroot modStr ("spec-" ++ ck))
  if errs.isEmpty then
    IO.println s!"PASS spec-check {modStr}"
    pure 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    pure 1

/-- Audits an isolated compiled mutant module in `extraOleanDir` using the exact same
    `loadExts := false` kernel attribute & elaborated matcher auditor (for `w check --mutants`). -/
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

/-- Explicit allowlist of executable entry modules (defining top-level `main`) imported
    individually to avoid top-level `main` symbol collisions across executables. -/
private def exeEntryModules : List String := [
  "Wrela.Impl.Cli.Main",
  "Wrela.Impl.Cli.WrelaMain",
  "Wrela.Impl.Daemon.Main",
  "Wrela.Impl.Daemon",
  "Wrela.Impl.Isa.DeckOracleMain"
]

private def isExeEntryModule (modStr : String) : Bool :=
  exeEntryModules.contains modStr

/-- Full structural kernel, zero-leak, spec-lock, CST/IR exhaustiveness, and `nanoda_bin` audit. -/
private def runFullAudit (uncached : Bool) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot [".lake/build/lib/lean"]
  let mut errs : Array String := #[]
  -- 1. Zero-leak language & dependency lock
  errs := errs ++ (← auditDepsAndFiles)
  -- 2. Discover all `.lean` files under `Wrela/`
  let leanFiles ← walkFilesAux 16 "Wrela" ".lean"
  let proofFiles ← walkFilesAux 16 "proofs" ".lean"
  let mut builtMods : Array String := #[]
  let mut libModNames : Array String := #[]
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
        libModNames := libModNames.push m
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
  for idx in [:env.header.moduleNames.size] do
    let modStr := env.header.moduleNames[idx]!.toString
    if modStr.startsWith "Wrela.Spec." || modStr == "Wrela.Spec" then
      let modData := env.header.moduleData[idx]!
      for n in modData.constNames do
        if let some (.inductInfo _) := env.find? n then
          match n with
          | .str _ base =>
            if base.startsWith "Verified" && !verifiedInstantiated.contains n then
              errs := errs.push s!"uninstantiated spec contract: {n} has no theorem witness in Wrela.Proof.*"
          | _ => pure ()
  -- 5 & 6. Per-module transitive-closure cache keys (batched hardware SHA-256 + auditor source hash)
  let selfHash ← computeAuditSelfHash
  let fileCache ← IO.mkRef ({} : Std.HashMap String String)
  let oleanFiles ← walkFilesAux 16 ".lake/build/lib/lean/Wrela" ".olean"
  let privFiles ← walkFilesAux 16 ".lake/build/lib/lean/Wrela" ".private"
  prehashFilesBatched fileCache (oleanFiles ++ privFiles ++ leanFiles ++ proofFiles)
  let cacheDir : System.FilePath := ".wrela-cache/nanoda"
  IO.FS.createDirAll cacheDir
  -- Library kernel constant + Verified-SAT audit (strictly per-module transitive cache!)
  let mut modKeyMap : Std.HashMap String String := {}
  let mut dirtyKernelMods : NameSet := {}
  let mut dirtyKernelList : Array (String × String) := #[]
  for m in libModNames do
    let mk ← computeModuleCacheKey env selfHash fileCache m
    modKeyMap := modKeyMap.insert m mk
    let kCache := cacheDir / ("k-" ++ mk ++ ".ok")
    if uncached || !(← kCache.pathExists) then
      dirtyKernelMods := dirtyKernelMods.insert (strToName m)
      dirtyKernelList := dirtyKernelList.push (m, mk)
  if !dirtyKernelList.isEmpty then
    let kErrs ← auditKernelConstants env projectRoots (some dirtyKernelMods)
    errs := errs ++ kErrs
    if kErrs.isEmpty then
      for (m, mk) in dirtyKernelList do
        IO.FS.writeFile (cacheDir / ("k-" ++ mk ++ ".ok")) (m ++ "\n")
  -- Executable entry module audits (each scoped strictly to its own module + full zero-Lean import check!)
  for em in exeMods do
    let eEnv ← Lean.importModules #[{ module := strToName em }] {} (loadExts := false) (level := .private)
    let emKey ← computeModuleCacheKey eEnv selfHash fileCache em
    let emCache := cacheDir / ("exe-" ++ emKey ++ ".ok")
    if uncached || !(← emCache.pathExists) then
      let onlyEm := NameSet.empty.insert (strToName em)
      let mut eErrs ← auditKernelConstants eEnv projectRoots (some onlyEm)
      eErrs := eErrs ++ auditElaboratedMatchers eEnv projectRoots false (some onlyEm)
      if zeroLeanEntryModules.contains em then
        for imp in eEnv.header.moduleNames do
          let r := imp.getRoot
          if r == `Lean || r == `Mathlib then
            eErrs := eErrs.push s!"{em} transitively imports forbidden `{r}` module `{imp}` (Rule 3)"
      errs := errs ++ eErrs
      if eErrs.isEmpty then
        IO.FS.writeFile emCache (em ++ "\n")
  -- Audit `Wrela.Impl.Audit.*` (scoped strictly to `Wrela.Impl.Audit.*` modules + transitive cache!)
  if auditMods.contains "Wrela.Impl.Audit.Main" then
    let aEnv ← Lean.importModules #[{ module := `Wrela.Impl.Audit.Main }] {} (loadExts := false) (level := .private)
    let selfModKey ← computeModuleCacheKey aEnv selfHash fileCache "Wrela.Impl.Audit.Main"
    let auditCacheFile := cacheDir / ("self-" ++ selfModKey ++ ".ok")
    if uncached || !(← auditCacheFile.pathExists) then
      let auditModSet := auditMods.foldl (fun s m => s.insert (strToName m)) NameSet.empty
      let aErrs ← auditKernelConstants aEnv projectRoots (some auditModSet)
      let mErrs := auditElaboratedMatchers aEnv projectRoots false (some auditModSet)
      errs := errs ++ aErrs ++ mErrs
      if aErrs.isEmpty && mErrs.isEmpty then
        IO.FS.writeFile auditCacheFile "ok\n"
  -- 7. Pure-Kernel `leanchecker-paranoid` (parallel pool) + sharded `nanoda_bin`
  let tcHash ← sha256File "lean-toolchain"
  let mut dirtyPkMods : Array (String × String) := #[]
  for m in libModNames do
    if isPureKernelModule m then
      let ck ← computeNanodaCacheKey env tcHash fileCache m
      let cacheFile := cacheDir / (ck ++ ".ok")
      if uncached || !(← cacheFile.pathExists) then
        dirtyPkMods := dirtyPkMods.push (m, ck)
  errs := errs ++ (← runIndependentCheckersBatch sysroot env dirtyPkMods)
  -- 8. CST + elaborated Matcher exhaustiveness & stub audit + line-count ratchet (cached by file SHA-256)
  for f in (leanFiles ++ proofFiles) do
    let fHash ← sha256FileMemo fileCache f
    let cstCache : System.FilePath := cacheDir / ("cst-" ++ fHash ++ ".ok")
    if uncached || !(← cstCache.pathExists) then
      let fErrs ← auditLeanSource env f 2500
      errs := errs ++ fErrs
      if fErrs.isEmpty then
        IO.FS.writeFile cstCache "ok\n"
  errs := errs ++ auditElaboratedMatchers env projectRoots true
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
  | "--export-mods-file" :: outPath :: modStrs =>
    Wrela.Impl.Audit.Main.exportModsFileSubcommand outPath modStrs
  | ["--check-spec", modStr] => Wrela.Impl.Audit.Main.checkSpecSubcommand modStr
  | ["--audit-mutant", modStr, extraDir] => Wrela.Impl.Audit.Main.auditMutantSubcommand modStr extraDir
  | ["--sha256", pathStr] => do
    let h ← Wrela.Impl.Audit.Sha256.sha256File pathStr
    IO.println h
    pure 0
  | _ => do
    IO.eprintln "usage: wrela-audit [--uncached | --check-spec <Mod> | --export-mod <Mod> | --sha256 <Path>]"
    pure 2
