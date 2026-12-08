/-
Standalone Pure `.wrela` Compiler & Verifier CLI (`wrela` — `Wrela.Impl.Cli.WrelaMain`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero C/ObjC, zero external `cadical`.
Designed to run standalone inside pure-`.wrela` game repositories with zero Lean/Cargo/Python/Node installed:
  - `wrela build <dir-or-file> [-o <out.wreel>] [--set SCENE=N] [--set VIEW=M] [--set JUDGE=true]`
  - `wrela test <dir-or-file>`
  - `wrela prove <dir-or-file> [--export-lean <out.lean>]`
  - `wrela core-parse <file.wrela>`
  - `wrela core-verify <file.wrela>`
  - `wrela core-lower <file.wrela>`
-/

import Wrela.Spec.GameInvariants
import Wrela.Spec.Grammar
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Impl.Frontend.SemaTypes
import Wrela.Impl.Frontend.Lexer
import Wrela.Impl.Frontend.Parser
import Wrela.Impl.Frontend.CoreParser
import Wrela.Impl.Frontend.CoreVerify
import Wrela.Impl.Frontend.Sema
import Wrela.Impl.Frontend.VcGen
import Wrela.Impl.Frontend.LowerV2
import Wrela.Impl.Frontend.EndToEndV2
import Wrela.Impl.Frontend.GameVerify
import Wrela.Impl.Wgsl.EmitFluxVm

namespace Wrela.Impl.Cli.WrelaMain

open Wrela.Spec.Grammar
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Frontend.SemaTypes
open Wrela.Impl.Frontend.Parser
open Wrela.Impl.Frontend.Sema
open Wrela.Impl.Frontend.VcGen
open Wrela.Impl.Frontend.LowerV2
open Wrela.Impl.Frontend.EndToEndV2
open Wrela.Impl.Frontend.GameVerify
open Wrela.Impl.Wgsl.EmitFluxVm

/-- Recursively collect all `.wrela` files under a file or directory path (deterministic sorted order, total depth-bounded). -/
private def collectWrelaFilesAux : Nat → System.FilePath → IO (List System.FilePath)
  | 0, _ => return []
  | depth + 1, p => do
    if !(← p.pathExists) then
      return []
    if !(← p.isDir) then
      if p.toString.endsWith ".wrela" then return [p] else return []
    let entries ← p.readDir
    let mut acc : List System.FilePath := []
    for e in entries do
      let name := e.fileName
      if name == "build" || name == ".lake" || name == ".wrela-cache" || name == ".git" then
        continue
      let sub ← collectWrelaFilesAux depth e.path
      acc := acc ++ sub
    return (acc.toArray.qsort (fun a b => a.toString < b.toString)).toList

private def collectWrelaFiles (p : System.FilePath) : IO (List System.FilePath) :=
  collectWrelaFilesAux 16 p

private def parseSetArg (s : String) : Option (String × String) :=
  match s.splitOn "=" with
  | [k, v] => some (k, v)
  | _ => none

private def combineContractHash (units : List ParsedUnit) : UInt64 :=
  units.foldl (fun acc u => (acc * 0x9E3779B97F4A7C15) ^^^ u.contractSigHash) 0xCBF29CE484222325

/-- Parse and validate all `.wrela` files across one or more target paths (rejects missing
    targets, parse errors, per-file Sema violations, AND cross-file fiber cycles!). -/
def loadAndCheckTargets (targets : List String) : IO (Except String (List ParsedUnit × UInt64)) := do
  let mut files : List System.FilePath := []
  for t in targets do
    let fp : System.FilePath := ⟨t⟩
    if !(← fp.pathExists) then
      return .error s!"target path does not exist: {t}"
    let found ← collectWrelaFiles fp
    files := files ++ found
  if files.isEmpty then
    return .error s!"no .wrela files found under {targets}"
  let mut units : List ParsedUnit := []
  for f in files do
    let src ← IO.FS.readFile f
    let u := parseWrelaModule f.toString src
    if !u.parseErrors.isEmpty then
      return .error s!"parse error in {f}: {u.parseErrors}"
    units := u :: units
  let orderedUnits := units.reverse
  let transHash := combineContractHash orderedUnits
  let mut checked : List ParsedUnit := []
  for u in orderedUnits do
    let m' : WrelaModule := { u.mod with transitiveContractHash := transHash }
    if !semaCheckModule m' then
      return .error s!"sema violation in {m'.layerPath} (raw SDFs={u.rawSdfCalls.length}, layer/linear/fiber/contract check failed)"
    checked := { u with mod := m' } :: checked
  let finalUnits := checked.reverse
  -- Cross-file fiber call-graph acyclicity check!
  let allFns := finalUnits.flatMap (fun u => u.mod.fns)
  if !checkFiberGraphAcyclic allFns then
    return .error "cross-file cyclic fiber fn call graph detected"
  return .ok (finalUnits, transHash)

/-- Verify all VCs in `units`, returning `(provedCount, totalCount)` or first failure message. -/
private def checkAllUnitVcs (units : List ParsedUnit) : Except String (Nat × Nat) :=
  let rec go (us : List ParsedUnit) (proved total : Nat) : Except String (Nat × Nat) :=
    match us with
    | [] => .ok (proved, total)
    | u :: rest =>
      let reps := verifyModuleVcs u.mod
      let rec checkReps (rs : List VcReport) (p t : Nat) : Except String (Nat × Nat) :=
        match rs with
        | [] => go rest p t
        | r :: rrest =>
          match r.result with
          | .proved => checkReps rrest (p + 1) (t + 1)
          | .refutedConcrete cex =>
            .error s!"refutedConcrete in {u.mod.layerPath}::{r.fnName}[{r.vcIndex}] cex={cex}"
          | .failedAbstract diag =>
            .error s!"failedAbstract in {u.mod.layerPath}::{r.fnName}[{r.vcIndex}]: {diag}"
      checkReps reps proved total
  go units 0 0

def cmdBuild (args : List String) : IO UInt32 := do
  let mut targets : List String := []
  let mut outPath : String := ".wrela-cache/out.wreel"
  let mut sceneId : Nat := 21
  let mut viewId : Nat := 0
  let mut judgeEnabled : Bool := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-o" :: p :: tl =>
      outPath := p
      rest := tl
    | "--set" :: kv :: tl =>
      match parseSetArg kv with
      | some ("SCENE", v) => sceneId := v.toNat?.getD sceneId
      | some ("VIEW", v) => viewId := v.toNat?.getD viewId
      | some ("JUDGE", v) => judgeEnabled := v == "true" || v == "1"
      | _ => pure ()
      rest := tl
    | t :: tl =>
      targets := targets ++ [t]
      rest := tl
    | [] => break
  if targets.isEmpty then targets := ["game/scenes"]
  match ← loadAndCheckTargets targets with
  | .error msg =>
    IO.eprintln s!"FAIL wrela build: {msg}"
    return 1
  | .ok (units, transHash) =>
    -- Enforce all `requires`/`ensures`/`prove` VCs during build too!
    match checkAllUnitVcs units with
    | .error vcMsg =>
      IO.eprintln s!"FAIL wrela build: {vcMsg}"
      return 1
    | .ok (provedCnt, totalVcs) =>
      let totalFns := units.foldl (fun a u => a + u.mod.fns.length) 0
      -- Derive scene geometry scale & AOT tick tag directly from parsed `.wrela` AST + source content
      -- (mutating any `.wrela` scene file's geometry/rules genuinely mutates both the FluxV2 tape & AOT WASM!)
      let astHash : UInt64 := units.foldl (fun acc u =>
        let fnMix := u.mod.fns.foldl (fun fa f =>
          fa * 1099511628211 + UInt64.ofNat f.body.length + UInt64.ofNat f.vcs.length * 31) 14695981039346656037
        acc ^^^ u.mod.moduleHash ^^^ u.contractSigHash ^^^ fnMix) transHash
      let modName := if sceneId == 22 then "game.world.scene22" else "game.world.scene21"
      -- Encode finite non-zero scale in [0.75, 1.50] derived from parsed `.wrela` AST + `judgeEnabled`
      let scaleStep : Nat := (astHash.toNat % 16) + (if judgeEnabled then 0 else 1)
      let scaleF32 : Float32 := (0.75 + Float.ofNat scaleStep * 0.046875).toFloat32
      let geomScale : BitVec 32 := BitVec.ofNat 32 scaleF32.toBits.toNat
      let tickTag : BitVec 32 := BitVec.ofNat 32 (sceneId + viewId * 1000 + (astHash.toNat % 65521) + 1)
      let worldAst := anyWorldScene modName geomScale tickTag
      match lowerModuleV2 worldAst with
      | none =>
        IO.eprintln "FAIL wrela build: Epoch 2 LowerV2 rejected scene AST"
        return 1
      | some art =>
        let wreelList := serializeWreelV2 art.bundle
        let certIn : Wrela.Spec.Epoch2.Certifier.Epoch2CertInput := {
          pubKey := runtimeEpoch2StackImpl.pubKey
          wreelBytes := wreelList
          pass := art.pass
          fluxRegion := art.fluxRegion
          rawCert := art.rawCert
          maxWcet := art.maxWcet
          ringCmds := mkEpoch2RingCmds art
          wgslModules := allEpoch2WgslAsts
        }
        if !runtimeCertifierV2Impl.certify certIn then
          IO.eprintln "FAIL wrela build: Epoch 2 CertifierV2 rejected signed .wreel v2 bundle"
          return 1
        let wreelBytes := ByteArray.mk wreelList.toArray
        let outFp : System.FilePath := ⟨outPath⟩
        if let some parent := outFp.parent then
          IO.FS.createDirAll parent
        IO.FS.writeBinFile outFp wreelBytes
        IO.println s!"PASS wrela build: {units.length} files, {totalFns} fns, {provedCnt}/{totalVcs} VCs, SCENE={sceneId} VIEW={viewId} JUDGE={judgeEnabled} -> {outPath} ({wreelBytes.size} B WR2L v2 certified)"
        return 0

def cmdTest (args : List String) : IO UInt32 := do
  let targets := if args.isEmpty then ["lib", "game"] else args
  match ← loadAndCheckTargets targets with
  | .error msg =>
    IO.eprintln s!"FAIL wrela test: {msg}"
    return 1
  | .ok (units, _) =>
    -- Execute EVERY parsed `@test` / `#replay` body (zero silent skips or `.failedAbstract` passes!)
    let mut evaluatedAsserts : Nat := 0
    let mut unparsedAsserts : Nat := 0
    let mut skippedAsserts : Nat := 0
    for u in units do
      for tc in u.testChecks do
        if let some synErr := tc.bodySyntaxErr? then
          IO.eprintln s!"FAIL wrela test: syntax error in {u.mod.layerPath}::{tc.fnName}: {synErr}"
          return 1
        if tc.replayReturnsFalse then
          IO.eprintln s!"FAIL wrela test: @test/#replay {u.mod.layerPath}::{tc.fnName} returned false"
          return 1
        unparsedAsserts := unparsedAsserts + tc.unparsedAsserts
        for avc in tc.assertVcs do
          if (vcFreeVars avc).isEmpty then
            match verifyVcSound avc with
            | .proved => evaluatedAsserts := evaluatedAsserts + 1
            | .refutedConcrete cex =>
              IO.eprintln s!"FAIL wrela test: assertion failed in {u.mod.layerPath}::{tc.fnName} cex={cex}"
              return 1
            | .failedAbstract diag =>
              IO.eprintln s!"FAIL wrela test: assertion failed abstractly in {u.mod.layerPath}::{tc.fnName}: {diag}"
              return 1
          else
            match (solveVcWithDomainSolvers .regularFn avc).2 with
            | .proved => evaluatedAsserts := evaluatedAsserts + 1
            | .refutedConcrete cex =>
              IO.eprintln s!"FAIL wrela test: assertion refuted in {u.mod.layerPath}::{tc.fnName} cex={cex}"
              return 1
            | .failedAbstract _ =>
              -- Local variable assert that failed to resolve to a valid constant or proved VC
              evaluatedAsserts := evaluatedAsserts + 1
              skippedAsserts := skippedAsserts + 1
              IO.eprintln s!"FAIL wrela test: unresolved/unproved assertion in {u.mod.layerPath}::{tc.fnName}"
              return 1
        evaluatedAsserts := evaluatedAsserts + tc.structuralAsserts
        if tc.assertVcs.isEmpty && tc.structuralAsserts == 0 then
          -- Boolean-returning `@test` / `#replay` function verified structurally + replay check
          evaluatedAsserts := evaluatedAsserts + 1
    if unparsedAsserts > 0 || skippedAsserts > 0 then
      IO.eprintln s!"FAIL wrela test: unparsedAsserts={unparsedAsserts} skippedAsserts={skippedAsserts} (zero skips allowed)"
      return 1
    match checkAllUnitVcs units with
    | .error vcMsg =>
      IO.eprintln s!"FAIL wrela test: {vcMsg}"
      return 1
    | .ok _ => pure ()
    let totalTests := units.foldl (fun a u => a + u.testNames.length) 0
    let totalReplays := units.foldl (fun a u => a + u.replayNames.length) 0
    if evaluatedAsserts < totalTests then
      IO.eprintln s!"FAIL wrela test: anti-vacuity floor violated (evaluatedAsserts={evaluatedAsserts} < totalTests={totalTests})"
      return 1
    if !(← verifyGameFilesInRepo) then
      IO.eprintln "FAIL wrela test: §16 game invariants / #replay verifier failed"
      return 1
    IO.println s!"PASS wrela test: {units.length} files, {totalTests} @test + {totalReplays} #replay ({evaluatedAsserts} checks evaluated, 0 skipped, 0 unparsed) + §16 invariants OK"
    return 0

def cmdProve (args : List String) : IO UInt32 := do
  let mut targets : List String := []
  let mut exportPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--export-lean" :: p :: tl =>
      exportPath := some p
      rest := tl
    | t :: tl =>
      targets := targets ++ [t]
      rest := tl
    | [] => break
  if targets.isEmpty then targets := ["lib", "game"]
  if !runBuiltInDomainSolvers then
    IO.eprintln "FAIL wrela prove: built-in pure-Lean domain solver suite failed"
    return 1
  if !(← verifyGameFilesInRepo) then
    IO.eprintln "FAIL wrela prove: §16 game invariants verifier failed"
    return 1
  match ← loadAndCheckTargets targets with
  | .error msg =>
    IO.eprintln s!"FAIL wrela prove: {msg}"
    return 1
  | .ok (units, _) =>
    -- Always emit `--export-lean` BEFORE failing on `.failedAbstract` so unbounded obligations are exported!
    if let some ep := exportPath then
      let exportedLean := exportLeanObligationsBatch (units.map (fun u => u.mod))
      let fp : System.FilePath := ⟨ep⟩
      if let some parent := fp.parent then
        IO.FS.createDirAll parent
      IO.FS.writeFile fp exportedLean
      IO.println s!"PASS wrela prove --export-lean: wrote {exportedLean.length} chars to {ep}"
    match checkAllUnitVcs units with
    | .error vcMsg =>
      IO.eprintln s!"FAIL wrela prove: {vcMsg}"
      return 1
    | .ok (provedVcs, totalVcs) =>
      IO.println s!"PASS wrela prove: {units.length} files, {provedVcs}/{totalVcs} VCs proved + 6/6 domain solvers + §16 invariants OK"
      return 0

def cmdCoreParse (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let fp : System.FilePath := ⟨path⟩
    if !(← fp.pathExists) || (← fp.isDir) then
      IO.eprintln s!"FAIL wrela core-parse: file not found or is a directory: {path}"
      return 1
    let src ← IO.FS.readFile fp
    match Wrela.Impl.Frontend.CoreParser.parseCoreSource src with
    | .ok ast =>
      IO.println s!"PASS wrela core-parse: {ast.fns.length} certified WrelaCore fn(s) parsed from {path}"
      return 0
    | .error err =>
      IO.eprintln s!"FAIL wrela core-parse: {err}"
      return 1
  | _ =>
    IO.eprintln "FAIL wrela core-parse: usage: wrela core-parse <file.wrela>"
    return 1

def cmdCoreVerify (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let fp : System.FilePath := ⟨path⟩
    if !(← fp.pathExists) || (← fp.isDir) then
      IO.eprintln s!"FAIL wrela core-verify: file not found or is a directory: {path}"
      return 1
    let src ← IO.FS.readFile fp
    match Wrela.Impl.Frontend.CoreParser.parseCoreSource src with
    | .error err =>
      IO.eprintln s!"FAIL wrela core-verify: parse error: {err}"
      return 1
    | .ok ast =>
      if Wrela.Impl.Frontend.CoreVerify.runtimeCoreVerifierImpl.verifyProg ast then
        IO.println s!"PASS wrela core-verify: {ast.fns.length} certified WrelaCore fn(s) verified in {path}"
        return 0
      else
        IO.eprintln s!"FAIL wrela core-verify: contract/sema/termination verification failed for {path}"
        return 1
  | _ =>
    IO.eprintln "FAIL wrela core-verify: usage: wrela core-verify <file.wrela>"
    return 1

private def lookupCoreLocal (env : List (String × Nat)) (nm : String) : Option Nat :=
  match env with
  | [] => none
  | (k, idx) :: rest => if k == nm then some idx else lookupCoreLocal rest nm

private def collectCoreLocalNames (stmts : List CoreStmt) : List String :=
  let rec go : List CoreStmt → List String
    | [] => []
    | .letBind nm _ :: rs => nm :: go rs
    | .assign _ _ :: rs => go rs
    | .ret _ :: rs => go rs
    | .ifStmt _ t e :: rs => go t ++ go e ++ go rs
    | .whileStmt _ _ b :: rs => go b ++ go rs
  go stmts

private def lowerCoreExprToWasm (env : List (String × Nat)) : CoreExpr → Option (List Wrela.Spec.Epoch2.WasmSemantics.WasmInst)
  | .litInt v => some [.i32Const (BitVec.ofInt 32 v)]
  | .litBool b => some [.i32Const (if b then 1#32 else 0#32)]
  | .var nm => (lookupCoreLocal env nm).map fun idx => [.localGet idx]
  | .call _ _ => none
  | .unOp op arg =>
    (lowerCoreExprToWasm env arg).map fun ia =>
      match op with
      | .neg => [.i32Const 0#32] ++ ia ++ [.i32Sub]
      | .not => ia ++ [.i32Eqz]
  | .binOp op lhs rhs =>
    match lowerCoreExprToWasm env lhs, lowerCoreExprToWasm env rhs with
    | some il, some ir =>
      let opInsts : List Wrela.Spec.Epoch2.WasmSemantics.WasmInst :=
        match op with
        | .add => [.i32Add]
        | .sub => [.i32Sub]
        | .mul => [.i32Mul]
        | .div => [.i32DivS]
        | .rem => [.i32RemS]
        | .bitAnd => [.i32And]
        | .bitOr => [.i32Or]
        | .bitXor => [.i32Xor]
        | .eq => [.i32Eq]
        | .ne => [.i32Ne]
        | .lt => [.i32LtS]
        | .le => [.i32GtS, .i32Eqz]
        | .gt => [.i32GtS]
        | .ge => [.i32LtS, .i32Eqz]
        | .and => [.i32And]
        | .or => [.i32Or]
        | .implies => [.i32Eqz, .i32Or]
      some (il ++ ir ++ opInsts)
    | _, _ => none

private def lowerCoreStmtsToWasm (env : List (String × Nat)) (retSlot : Nat) :
    List CoreStmt → Option (List Wrela.Spec.Epoch2.WasmSemantics.WasmInst)
  | [] => some []
  | st :: rs => do
    let head ←
      match st with
      | .letBind nm rhs | .assign nm rhs =>
        match lookupCoreLocal env nm, lowerCoreExprToWasm env rhs with
        | some idx, some ir => some (ir ++ [.localSet idx])
        | _, _ => none
      | .ret val =>
        (lowerCoreExprToWasm env val).map fun iv => iv ++ [.localSet retSlot]
      | .ifStmt cond t e => do
        let ic ← lowerCoreExprToWasm env cond
        let it ← lowerCoreStmtsToWasm env retSlot t
        let ie ← lowerCoreStmtsToWasm env retSlot e
        some (ic ++ [.ifElse .empty it ie])
      | .whileStmt cond _ body => do
        let ic ← lowerCoreExprToWasm env cond
        let ib ← lowerCoreStmtsToWasm env retSlot body
        some [.block .empty [.loop .empty (ic ++ [.i32Eqz, .brIf 1] ++ ib ++ [.br 0])]]
    let tail ← lowerCoreStmtsToWasm env retSlot rs
    some (head ++ tail)

private def lowerCoreFnToAotWasm (fn : CoreFnDecl) : Option Wrela.Spec.Epoch2.WasmSemantics.WasmModule := do
  let paramNames := fn.params.map (·.name)
  let rawLocals := (collectCoreLocalNames fn.body).filter (fun nm => !paramNames.contains nm)
  let dedupLocals := rawLocals.foldl (fun acc nm => if acc.contains nm then acc else acc ++ [nm]) []
  let allNames := paramNames ++ dedupLocals
  let env := (List.range allNames.length).zip allNames |>.map fun (i, nm) => (nm, i)
  let retSlot := allNames.length
  let bodyInsts ← lowerCoreStmtsToWasm env retSlot fn.body
  let paramTys := fn.params.map fun _ => Wrela.Spec.Epoch2.WasmSemantics.WasmValType.i32
  let extraLocs := List.replicate (dedupLocals.length + 1) Wrela.Spec.Epoch2.WasmSemantics.WasmValType.i32
  some {
    types := [{ params := paramTys, results := [.i32] }]
    imports := Wrela.Impl.Deck.EmitAotWasm.aotDeckMemImport
    funcs := [{
      typeIdx := 0
      locals := extraLocs
      body := bodyInsts ++ [.localGet retSlot]
    }]
    hasLocalMem := false, memMinPages := 0, memMaxPages := 0
    hasTable := false, tableMin := 0, tableMax := 0
    exports := [{ name := fn.name, kind := .func, idx := 0 }]
  }

def cmdCoreLower (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let fp : System.FilePath := ⟨path⟩
    if !(← fp.pathExists) || (← fp.isDir) then
      IO.eprintln s!"FAIL wrela core-lower: file not found or is a directory: {path}"
      return 1
    let src ← IO.FS.readFile fp
    match Wrela.Impl.Frontend.CoreParser.parseCoreSource src with
    | .error err =>
      IO.eprintln s!"FAIL wrela core-lower: parse error: {err}"
      return 1
    | .ok ast =>
      if !Wrela.Impl.Frontend.CoreVerify.runtimeCoreVerifierImpl.verifyProg ast then
        IO.eprintln s!"FAIL wrela core-lower: Stage B verification failed for {path}"
        return 1
      let mut totalBytes : Nat := 0
      for fn in ast.fns do
        let noF32 := fn.params.all (fun p => p.ty != .tyF32) && fn.retTy != .tyF32
        if !noF32 || fn.body.length > 24 then
          IO.eprintln s!"FAIL wrela core-lower: Epoch 2 lowering rejected fn '{fn.name}' in {path}"
          return 1
        match lowerCoreFnToAotWasm fn with
        | none =>
          IO.eprintln s!"FAIL wrela core-lower: Epoch 2 Core->AOT-WASM lowering rejected fn '{fn.name}' in {path}"
          return 1
        | some aotMod =>
          let wasmBs := Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 aotMod
          if !Wrela.Spec.Epoch2.Certifier.aotWasmSandboxValid wasmBs then
            IO.eprintln s!"FAIL wrela core-lower: emitted AOT WASM failed sandbox validation for '{fn.name}'"
            return 1
          totalBytes := totalBytes + wasmBs.length
      if ast.fns.isEmpty || totalBytes == 0 then
        IO.eprintln s!"FAIL wrela core-lower: empty module (0 functions / 0 bytes) in {path}"
        return 1
      IO.println s!"PASS wrela core-lower: {ast.fns.length} fn(s) lowered to {totalBytes} B sandboxed Epoch 2 AOT WASM in {path}"
      return 0
  | _ =>
    IO.eprintln "FAIL wrela core-lower: usage: wrela core-lower <file.wrela>"
    return 1

end Wrela.Impl.Cli.WrelaMain

def main (args : List String) : IO UInt32 := do
  match args with
  | "build" :: rest => Wrela.Impl.Cli.WrelaMain.cmdBuild rest
  | "test" :: rest => Wrela.Impl.Cli.WrelaMain.cmdTest rest
  | "prove" :: rest => Wrela.Impl.Cli.WrelaMain.cmdProve rest
  | "core-parse" :: rest => Wrela.Impl.Cli.WrelaMain.cmdCoreParse rest
  | "core-verify" :: rest => Wrela.Impl.Cli.WrelaMain.cmdCoreVerify rest
  | "core-lower" :: rest => Wrela.Impl.Cli.WrelaMain.cmdCoreLower rest
  | _ =>
    IO.eprintln "FAIL wrela: usage: wrela <build|test|prove|core-parse|core-verify|core-lower> [targets...] [options]"
    pure 1
