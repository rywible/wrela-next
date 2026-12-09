/-
Native Lean 4 Architecture Layer Checker (`w layers`), CPU Test Runner (`w test`),
Differential Soak (`w soak`), Full Verification Gate (`w gate`), and Cache/Daemon Lifecycle
(`w status`, `w trim`, `w prune`, `w stop`) (`Wrela.Impl.Cli.LayersAndGate`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
-/

import Std.Async.TCP
import Wrela.Impl.Cli.BrowserServer
import Wrela.Impl.Cli.ImageTools
import Wrela.Impl.Cli.SimPerf
import Wrela.Impl.Deck.EmitAotWasm
import Wrela.Impl.Wgsl.EmitFluxVm
import Wrela.Impl.Frontend.LowerV2
import Wrela.Impl.Frontend.EndToEndV2
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.CompilerTV
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Spec.Epoch2.EndToEnd
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Spec.Epoch3.GpuSim
import Wrela.Impl.Ir.Rvsdg
import Wrela.Impl.Ir.EGraphOpt
import Wrela.Impl.Frontend.Desugar
import Wrela.Impl.Sim.ArchModel
import Wrela.Impl.Verify
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Spec.Epoch3.SpecDsl
import Wrela.Spec.Epoch3.Netcode
import Wrela.Impl.Sim.WaveTrace
import Wrela.Impl.Solver.SimplexLra
import Wrela.Impl.Solver.PdrIc3
import Wrela.Impl.Frontend.SpecLower
import Wrela.Impl.Frontend.SpecAudit
import Wrela.Impl.Opt.Netcode
import Wrela.Impl.Opt.AutoTune

namespace Wrela.Impl.Cli.LayersAndGate

open Std.Async
open Std.Net
open Wrela.Impl.Cli.BrowserServer
open Wrela.Impl.Cli.ImageTools
open Wrela.Impl.Cli.SimPerf
open Wrela.Impl.Deck.EmitAotWasm
open Wrela.Impl.Wgsl.EmitFluxVm
open Wrela.Impl.Frontend.LowerV2
open Wrela.Impl.Frontend.EndToEndV2
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Spec.Epoch2.EndToEnd

private def runCmd (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  pure (out.exitCode, out.stdout, out.stderr)

/-- Shared Track C2 anti-cheat predicate (used by both `cmdLayers` AND Mutant #6!). -/
def hasSimSceneIdCheat (src : String) : Bool :=
  (src.splitOn "sceneId").length > 1 ||
  (src.splitOn "scene == 21").length > 1 ||
  (src.splitOn "scene == 22").length > 1

/-- Shared Track C3 web-bundle isolation predicate (used by both `cmdLayers` AND Mutant #13!). -/
def hasForbiddenCpuRefImport (src : String) : Bool :=
  (src.splitOn "\n").any fun line =>
    let t := line.trimAscii.toString
    t.startsWith "import " && Wrela.Spec.Epoch3.VisualCert.isCpuRefImport (t.drop 7).toString

private def rawSdfPrimitiveNames : List String := [
  "box_distance", "sphere_distance", "cylinder_distance",
  "capsule_distance", "torus_distance", "cone_distance"
]

private def hasCallWithOptionalSpace (src fnName : String) : Bool :=
  match src.splitOn fnName with
  | [] | [_] => false
  | _ :: rest =>
    rest.any fun chunk =>
      let t := chunk.trimAsciiStart.toString
      t.startsWith "("

/-- Strips `//` line comments, `/* ... */` block comments (tracking multi-line state), and
    `"..."` string literals from a `.wrela` line before counting braces. -/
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

private def braceDeltaChars (chars : List Char) : Int × Bool :=
  chars.foldl
    (fun (d, saw) c =>
      if c == '{' then (d + 1, true)
      else if c == '}' then (d - 1, saw)
      else (d, saw))
    (0, false)

/-- Counts non-test lines: every line counts for `.lean` (`isWrela = false`); for `.wrela`
    (`isWrela = true`), strips `//`, `/* ... */` (multi-line), and strings so neither `// {`
    nor `/* { */` inside `@test` can ever poison brace depth! -/
private def countNonTestLines (src : String) (isWrela : Bool := true) : Nat :=
  let lines := src.splitOn "\n"
  if !isWrela then lines.length
  else
    let rec go (inTest inBlock sawBrace : Bool) (depth : Int) (acc : Nat) : List String → Nat
      | [] => acc
      | l :: ls =>
        let (cleanChars, nextBlock) := stripWrelaCommentsAndStrings inBlock l
        let t := (String.ofList cleanChars).trimAscii.toString
        if !inTest then
          if t.startsWith "@test" || t.startsWith "#[cfg(test)]" then
            let (d, sb) := braceDeltaChars cleanChars
            if sb && d <= 0 then go false nextBlock false 0 acc ls
            else go true nextBlock sb d acc ls
          else
            go false nextBlock false 0 (acc + 1) ls
        else
          let (dl, sbl) := braceDeltaChars cleanChars
          let sb := sawBrace || sbl
          let d := depth + dl
          if sb && d <= 0 then go false nextBlock false 0 acc ls
          else go true nextBlock sb d acc ls
    go false false false 0 0 lines

private def hasStdGpuUse (src : String) : Bool :=
  -- Collapse whitespace so multi-line `use std::{\n  gpu\n}` is caught identically to single-line!
  let compact := String.ofList (src.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c)
  let chunks := compact.splitOn "use "
  match chunks with
  | [] | [_] => false
  | _ :: rest =>
    rest.any fun chunk =>
      let head := (chunk.take 160).toString
      ((head.splitOn "std::gpu").length > 1) ||
      ((head.splitOn "std::{").length > 1 && (head.splitOn "gpu").length > 1)

/-- `w layers`: enforces Rules 1–12 across `Wrela/`, `proofs/`, `lib/`, `game/`, `web/`. -/
def cmdLayers : IO UInt32 := do
  let (gCode, gOut, gErr) ← runCmd "git" #["ls-files"]
  if gCode != 0 then
    IO.eprintln s!"FAIL layers git ls-files:\n{gErr}"
    return 1
  let files := (gOut.splitOn "\n").filter (fun s => !s.trimAscii.toString.isEmpty)
  let mut checkedFiles : Nat := 0
  let mut specModules : List String := []
  let mut proofModules : List String := []
  for f in files do
    let path := f.trimAscii.toString
    if !(← System.FilePath.pathExists path) then continue
    -- Rule 11: <= 2,500 non-test lines for every .lean and .wrela file
    if path.endsWith ".lean" || path.endsWith ".wrela" then
      checkedFiles := checkedFiles + 1
      let src ← IO.FS.readFile path
      let nLines := countNonTestLines src (path.endsWith ".wrela")
      if nLines > 2500 then
        IO.eprintln s!"FAIL layers (Rule 11): {path} has {nLines} non-test lines (> 2500)"
        return 1
      -- Layer downward dependencies
      if path.startsWith "game/" then
        if hasStdGpuUse src then
          IO.eprintln s!"FAIL layers (Rule 1): {path} imports std::gpu from game/"
          return 1
      if path.startsWith "lib/" then
        if (src.splitOn "use game::").length > 1 then
          IO.eprintln s!"FAIL layers (Rule 1): {path} imports game/ from lib/"
          return 1
      if path.startsWith "Wrela/Spec/" then
        if (src.splitOn "import Wrela.Impl").length > 1 || (src.splitOn "import Wrela.Proof").length > 1 then
          IO.eprintln s!"FAIL layers (Rule 1): {path} imports Impl/Proof from Wrela/Spec/"
          return 1
        if path != "Wrela/Spec/Genesis.lean" then
          let stem := ((path.drop 11).dropEnd 5).toString.replace "/" "."
          specModules := specModules ++ [stem]
      if path.startsWith "Wrela/Proof/" then
        let stem := ((path.drop 12).dropEnd 5).toString.replace "/" "."
        proofModules := proofModules ++ [stem]
      -- Track C2 anti-cheat rule: ZERO scene-ID conditionals in `Wrela/Impl/Sim/`!
      if path.startsWith "Wrela/Impl/Sim/" && path.endsWith ".lean" then
        if hasSimSceneIdCheat src then
          IO.eprintln s!"FAIL layers (Track C2): {path} contains forbidden scene-ID conditional inside Wrela/Impl/Sim/"
          return 1
      -- Track C3 web-bundle isolation rule: ZERO `CpuRefImage` / `Wrela.Impl.Sim` imports in `Deck/` or `JsEmit/`!
      if (path.startsWith "Wrela/Impl/Deck/" || path.startsWith "Wrela/Impl/JsEmit/") && path.endsWith ".lean" then
        if hasForbiddenCpuRefImport src then
          IO.eprintln s!"FAIL layers (Track C3): {path} imports forbidden CPU oracle module into web runtime"
          return 1
      -- Rule 10: zero raw SDF primitives in game/world/ (including whitespace before `(`)
      if path.startsWith "game/world/" && path.endsWith ".wrela" then
        for prim in rawSdfPrimitiveNames do
          if hasCallWithOptionalSpace src prim then
            IO.eprintln s!"FAIL layers (Rule 10): {path} contains raw SDF primitive `{prim}`"
            return 1
    -- Rule 12: every code file in web/ must carry `@generated by wrela-lean`
    if path.startsWith "web/" && (path.endsWith ".js" || path.endsWith ".html" || path.endsWith ".css" || path.endsWith ".wgsl") then
      let src ← IO.FS.readFile path
      if (src.splitOn "@generated by wrela-lean").length <= 1 then
        IO.eprintln s!"FAIL layers (Rule 12): {path} missing `@generated by wrela-lean` marker"
        return 1
  -- Rule 9: Wire-or-Delete — all Wrela/Spec/*.lean and Wrela/Proof/*.lean reachable from roots
  let specRoot ← IO.FS.readFile "Wrela/Spec.lean"
  for sm in specModules do
    if (specRoot.splitOn s!"import Wrela.Spec.{sm}").length <= 1 then
      IO.eprintln s!"FAIL layers (Rule 9): Wrela/Spec/{sm}.lean is not imported by Wrela/Spec.lean"
      return 1
  let proofRoot ← IO.FS.readFile "Wrela/Proof.lean"
  for pm in proofModules do
    if (proofRoot.splitOn s!"import Wrela.Proof.{pm}").length <= 1 then
      IO.eprintln s!"FAIL layers (Rule 9): Wrela/Proof/{pm}.lean is not imported by Wrela/Proof.lean"
      return 1
  -- Track C4 anti-vacuity gate: zero string-scraping & zero hardcoded fallbacks in `GameVerify.lean`!
  let gvSrc ← IO.FS.readFile "Wrela/Impl/Frontend/GameVerify.lean"
  for forbidden in ["extractConstNat?", "extractShellUiNodes", "canonicalCcgLex", "canonicalCounterGraph", "canonicalUiGraph", ".splitOn"] do
    if (gvSrc.splitOn forbidden).length > 1 then
      IO.eprintln s!"FAIL layers (Track C4): Wrela/Impl/Frontend/GameVerify.lean contains forbidden string-scraper/fallback `{forbidden}`"
      return 1
  -- Track C4 positive verification floors across native `.wrela` `spec` blocks
  let specRep ← Wrela.Impl.Frontend.SpecAudit.runRepoSpecAudit
  if !specRep.errors.isEmpty || !specRep.floorsOk || !specRep.proofLockOk then
    for e in specRep.errors do
      IO.eprintln s!"FAIL layers (Track C4 spec-audit): {e}"
    return 1
  IO.println s!"PASS layers (Rules 1-12): {checkedFiles} Lean+Wrela files checked, {specRep.evaluatedSpecs} native specs ({specRep.evaluatedWitnesses} witnesses), 0 layer/SDF/size/wiring violations"
  pure 0

/-- Epoch 2 End-to-End Positive Controls and ALL 13/13 Section 7.2 Mandatory Negative Mutants
    (`#1..#13`, including live Chromium Ed25519 signature rejection, SHA-256 tamper rejection,
    scene-swap rejection, and real `.wrela` file mutation -> `wrela build` `.wreel` diff!).
    Returns `(killedMutants, passedPositiveControls)`. -/
private def runEpoch2MutantGate (wrelaBin : String) (mutDir : System.FilePath) : IO (Except String (Nat × Nat)) := do
  let mut killed : Nat := 0
  let mut posOk : Nat := 0
  -- Positive: `deck.wasm` & `modal16.wasm` decode + static validation
  let deckBytes := emitDeckWasmV2Bytes
  let modalBytes := emitModal16WasmV2Bytes
  match decodeWasmModuleV2 deckBytes, decodeWasmModuleV2 modalBytes with
  | some dm, some mm =>
    if !checkStaticModuleV2 dm || !checkStaticModuleWithPagesV2 1 false mm then
      return .error "FAIL positive-control epoch2_wasm_pos: deck.wasm/modal16.wasm failed checkStaticModuleV2!"
    posOk := posOk + 2
  | _, _ =>
    return .error "FAIL positive-control epoch2_wasm_pos: deck.wasm/modal16.wasm failed decodeWasmModuleV2!"
  -- Negative: corrupted WASM magic & truncated binary rejected by `decodeWasmModuleV2`
  let badMagicBytes := match deckBytes with | _ :: rest => ((0x01 : UInt8)) :: rest | [] => []
  if (decodeWasmModuleV2 badMagicBytes).isSome then
    return .error "FAIL mutant-kill epoch2_wasm_bad_magic: corrupted magic SURVIVED decodeWasmModuleV2!"
  killed := killed + 1
  if (decodeWasmModuleV2 deckBytes.dropLast).isSome then
    return .error "FAIL mutant-kill epoch2_wasm_truncated: truncated deck.wasm SURVIVED decodeWasmModuleV2!"
  killed := killed + 1
  -- Section 7.2 Mutants #1..#3 (`raw_div_zero`, `raw_nan_input`, `raw_neg_zero_escape`) with paired positive control!
  let wDivRaw := encodeFluxV2Word { op := .div4, rawBit := true, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
  let wOut0 := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
  let goodDivCert : RawCert := { defaultLowerRawCert with hasDivOp := true }
  if !validateFluxV2Stream .traceVm goodDivCert [wDivRaw, wOut0] then
    return .error "FAIL positive-control #1-3: valid RAW div4+storeOut with goodDivCert rejected!"
  posOk := posOk + 1
  -- Mutant #1 (`raw_div_zero`): RAW-mode `div4` with divisor interval crossing zero rejected!
  let badDivCert : RawCert := { goodDivCert with divisorInterval := { lo := -10, hi := 10, finite := true } }
  if validateFluxV2Stream .traceVm badDivCert [wDivRaw, wOut0] then
    return .error "FAIL mutant-kill #1 raw_div_zero: unchecked RAW div4 SURVIVED validateFluxV2Stream!"
  killed := killed + 1
  -- Mutant #2 (`raw_nan_input`): ONLY flipping `inputsFinite := false` on `goodDivCert` rejected!
  let badNanCert : RawCert := { goodDivCert with inputsFinite := false }
  if validateFluxV2Stream .traceVm badNanCert [wDivRaw, wOut0] then
    return .error "FAIL mutant-kill #2 raw_nan_input: uncertified RAW NaN input SURVIVED validateFluxV2Stream!"
  killed := killed + 1
  -- Mutant #3 (`raw_neg_zero_escape`): ONLY flipping `hasExitNegZeroCan := false` OR dropping `STORE_OUT` rejected!
  let badNegZCert : RawCert := { goodDivCert with hasExitNegZeroCan := false }
  if validateFluxV2Stream .traceVm badNegZCert [wDivRaw, wOut0] ||
     validateFluxV2Stream .traceVm goodDivCert [wDivRaw] then
    return .error "FAIL mutant-kill #3 raw_neg_zero_escape: uncanonicalized -0.0 or missing STORE_OUT SURVIVED!"
  killed := killed + 2
  -- Section 7.2 Mutant #4 (`unsound_brick_prune`) with paired disjoint positive control (`wgslErrMicro = 10 > 0`)!
  if !brickPruneMinSound { lo := 0, hi := 500, finite := true } { lo := 600, hi := 1500, finite := true } 10 then
    return .error "FAIL positive-control #4: valid disjoint brickPruneMinSound rejected!"
  posOk := posOk + 1
  if brickPruneMinSound { lo := 0, hi := 1000, finite := true } { lo := 500, hi := 1500, finite := true } 10 then
    return .error "FAIL mutant-kill #4 unsound_brick_prune: overlapping HBL brick prune SURVIVED!"
  killed := killed + 1
  -- Section 7.2 Mutant #5 (`cone_step_overstep`) with valid trig positive control!
  let coneQ : ConeStep4DQuery := {
    distMicro := 1000000, ccd4Margin := 5000, wgslMargin := 1000, lipMilli := 1000,
    tMicro := 500000, sinThetaMicro := 100000, cosThetaMicro := 994987
  }
  let safeStep := safeConeStep4DMicro coneQ
  let safeBack := safeConeBackoffMicro (coneQ.tMicro + safeStep) coneQ.cosThetaMicro
  if safeStep == 0 || !coneStepProposalSound coneQ safeStep safeBack then
    return .error s!"FAIL positive-control #5: valid CONE_STEP_4D proposal (step={safeStep}, back={safeBack}) rejected!"
  posOk := posOk + 1
  if coneStepProposalSound coneQ (safeStep + 1000) safeBack ||
     coneStepProposalSound coneQ safeStep (safeBack + 1000) then
    return .error "FAIL mutant-kill #5 cone_step_overstep: overstep or un-backed-off fine start SURVIVED!"
  killed := killed + 2
  -- Section 7.2 Mutant #6 (`unverified_hint_bypass`): `HINT_WITNESS` without paired `CERTIFY_WITNESS` rejected!
  let wHint := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
  if validateFluxV2Stream .traceVm defaultLowerRawCert [wHint, wOut0] then
    return .error "FAIL mutant-kill #6 unverified_hint_bypass: uncertified HINT_WITNESS SURVIVED!"
  killed := killed + 1
  -- Section 7.2 Mutant #7 (`swar_wave_cfl_overflow`): `c2Q12 > 2047` rejected by `SwarWaveConfig.sound`!
  if ({ c2Q12 := 2048, maxAbsH := 4095, hasHaloSync := true } : SwarWaveConfig).sound then
    return .error "FAIL mutant-kill #7 swar_wave_cfl_overflow: CFL-violating c2=2048 SURVIVED!"
  killed := killed + 1
  -- Section 7.2 Mutant #8 (`wgsl_tier_b_fp`): Tier B FP helper rejected on WGSL modules!
  for m in allEpoch2PassDescs do
    let src := emitFluxVmWgsl m.pass
    if (src.splitOn "enable f16").length > 1 || (src.splitOn "var<private>").length > 1 then
      return .error s!"FAIL positive-control epoch2_wgsl_pos: {m.pass.filename} has forbidden f16 or var<private>!"
    posOk := posOk + 1
  match allEpoch2WgslAsts with
  | m0 :: _ =>
    if ({ m0 with hasTierBFpHelper := true } : WgslModuleAst).valid then
      return .error "FAIL mutant-kill #8 wgsl_tier_b_fp: Tier B FP helper SURVIVED WgslModuleAst.valid!"
    killed := killed + 1
  | [] => return .error "FAIL positive-control epoch2_wgsl_asts: empty WGSL AST list!"
  -- Section 7.2 Mutant #9 (`reg_or_sram_overflow`): test a real VM pass (`.traceVm`) for VGPR > 9, kept > 0, SRAM > 16 KiB!
  match allEpoch2PassDescs.find? (fun p => p.pass == .traceVm) with
  | some pVm =>
    if !pVm.valid then
      return .error "FAIL positive-control #9: traceVm WgslPassDesc unexpectedly invalid!"
    posOk := posOk + 1
    let badRegPass : WgslPassDesc := { pVm with regFileVec4Count := 10 }
    let badSpillPass : WgslPassDesc := { pVm with keptSpillRegs := 1 }
    let badSramPass : WgslPassDesc := { pVm with workgroupSramBytes := 16385 }
    if badRegPass.valid || badSpillPass.valid || badSramPass.valid then
      return .error "FAIL mutant-kill #9 reg_or_sram_overflow: VM VGPR/spill/SRAM overflow SURVIVED WgslPassDesc.valid!"
    killed := killed + 3
  | none => return .error "FAIL positive-control epoch2_pass_descs: missing traceVm descriptor!"
  -- Section 7.2 Mutant #10 (`aot_wasm_unverified_import` + out-of-SIM store): rejected by `aotWasmSandboxValid`!
  let badImpMod : WasmModule := {
    types := [{ params := [], results := [.i32] }]
    imports := [{ modName := "env", fieldName := "evil", kind := .mem 64 64 }]
    funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 0#32] }]
    hasLocalMem := false, memMinPages := 0, memMaxPages := 0
    hasTable := false, tableMin := 0, tableMax := 0
    exports := [{ name := "tick", kind := .func, idx := 0 }]
  }
  let badAotMod : WasmModule := {
    types := [{ params := [], results := [.i32] }]
    imports := aotDeckMemImport
    funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 0#32, .i32Const 1#32, .i32Store 2 0, .i32Const 0#32] }]
    hasLocalMem := false, memMinPages := 0, memMaxPages := 0
    hasTable := false, tableMin := 0, tableMax := 0
    exports := [{ name := "tick", kind := .func, idx := 0 }]
  }
  if aotWasmSandboxValid (encodeWasmModuleV2 badImpMod) || aotWasmSandboxValid (encodeWasmModuleV2 badAotMod) then
    return .error "FAIL mutant-kill #10 aot_wasm_unverified_import: bad import or out-of-SIM store SURVIVED!"
  killed := killed + 2
  -- Section 7.2 Mutant #11 (`sim_memory_oob`): OOB (> 4 MiB) and overlapping-undo SIM layouts rejected!
  if ({ canonicalEpoch2Layout with simBase := 0x3E0000 } : RegionLayout).valid ||
     ({ canonicalEpoch2Layout with simBase := canonicalEpoch2Layout.undoRingBase } : RegionLayout).valid then
    return .error "FAIL mutant-kill #11 sim_memory_oob: OOB/overlapping SIM layout SURVIVED RegionLayout.valid!"
  killed := killed + 2
  -- Section 7.2 Mutant #12 (`ring1_stub_cmd` & `oracle_opcode_skip`): invalid Ring 1 cmd AND incomplete opcode coverage rejected!
  let badRingCmd : RingCmd := {
    op := .dispatchPass, pass := .traceVm, srcSlab := 0#32, dstSlab := 0#32,
    offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32
  }
  if badRingCmd.valid || (RingOp.ofCode 99#32).isSome then
    return .error "FAIL mutant-kill #12 ring1_stub_cmd: invalid Ring 1 cmd/code SURVIVED!"
  if allOpsParityCovered (allFluxV2Ops.filter (· != .coneStep4D)) ||
     allOpsParityCovered (allFluxV2Ops.filter (· != .swarWaveQ312)) then
    return .error "FAIL mutant-kill #12 oracle_opcode_skip: incomplete FluxV2 opcode list SURVIVED allOpsParityCovered!"
  killed := killed + 3
  -- Section 7.2 Mutant #13 (`wreel_scene_bypass`):
  -- #13a: In-memory LowerV2 + CertifierV2 + static bypass rejection
  let m21 := anyWorldScene "game.world.scene21" 0x3F800000#32 21#32
  let m22 := anyWorldScene "game.world.scene22" 0x3F800000#32 22#32
  let mCan := anyWorldScene "game.world.scene21" 0x40000000#32 42#32
  match lowerModuleV2 m21, lowerModuleV2 m22, lowerModuleV2 mCan with
  | some a21, some a22, some aCan =>
    let o21 := runEpoch2Scene a21
    let o22 := runEpoch2Scene a22
    let oCan := runEpoch2Scene aCan
    if !sceneMutationObserved o21 o22 || !sceneMutationObserved o21 oCan then
      return .error "FAIL positive-control epoch2_scene_mutation: S21/S22/Canary failed sceneMutationObserved!"
    posOk := posOk + 2
    if sceneMutationObserved o21 o21 then
      return .error "FAIL mutant-kill #13a witness_reject_wreel_scene_bypass: identical obs SURVIVED!"
    killed := killed + 1
    -- #13b: Flip a signature byte (keep header+SHA-256 intact!) -> MUST fail `CertifierV2`!
    let raw21 := serializeWreelV2 a21.bundle
    let tamperedSig := raw21.set (raw21.length - 5) ((raw21.getD (raw21.length - 5) 0) ^^^ 0xFF)
    let badCertIn : Epoch2CertInput := {
      pubKey := runtimeEpoch2StackImpl.pubKey
      wreelBytes := tamperedSig
      pass := a21.pass
      fluxRegion := a21.fluxRegion
      rawCert := a21.rawCert
      maxWcet := a21.maxWcet
      ringCmds := mkEpoch2RingCmds a21
      wgslModules := allEpoch2WgslAsts
    }
    if runtimeCertifierV2Impl.certify badCertIn then
      return .error "FAIL mutant-kill #13b epoch2_tampered_sig: tampered Ed25519 sig SURVIVED CertifierV2!"
    killed := killed + 1
  | _, _, _ =>
    return .error "FAIL positive-control epoch2_lower_v2: lowerModuleV2 failed on canonical scenes!"
  -- #13c (REAL `.wrela` FILE MUTATION: literal + operator `+` vs `-` -> `wrela build` -> DISTINCT `.wreel` v2 + COMMENT INVARIANCE!):
  let scA := mutDir / "scene_a.wrela"
  let scAComment := mutDir / "scene_a_comment.wrela"
  let scB := mutDir / "scene_b.wrela"
  let scOp := mutDir / "scene_op.wrela"
  let outA := mutDir / "scene_a.wreel"
  let outAComment := mutDir / "scene_a_comment.wreel"
  let outB := mutDir / "scene_b.wreel"
  let outOp := mutDir / "scene_op.wreel"
  IO.FS.writeFile scA "fn scene_scale(x: i64) -> i64 {\n  let h = x + 10\n  return h\n}\n"
  IO.FS.writeFile scAComment "// purely a comment change\nfn scene_scale(x: i64) -> i64 {\n  let h = x + 10\n  return h\n}\n"
  IO.FS.writeFile scB "fn scene_scale(x: i64) -> i64 {\n  let h = x + 27\n  return h\n}\n"
  IO.FS.writeFile scOp "fn scene_scale(x: i64) -> i64 {\n  let h = x - 10\n  return h\n}\n"
  let (rcA, _, errA) ← runCmd wrelaBin #["build", scA.toString, "--set", "SCENE=21", "-o", outA.toString]
  let (rcAC, _, errAC) ← runCmd wrelaBin #["build", scAComment.toString, "--set", "SCENE=21", "-o", outAComment.toString]
  let (rcB, _, errB) ← runCmd wrelaBin #["build", scB.toString, "--set", "SCENE=21", "-o", outB.toString]
  let (rcOp, _, errOp) ← runCmd wrelaBin #["build", scOp.toString, "--set", "SCENE=21", "-o", outOp.toString]
  if rcA != 0 || rcAC != 0 || rcB != 0 || rcOp != 0 then
    return .error s!"FAIL positive-control #13c wrela build failed:\n{errA}\n{errAC}\n{errB}\n{errOp}"
  let bytesA ← IO.FS.readBinFile outA
  let bytesAC ← IO.FS.readBinFile outAComment
  let bytesB ← IO.FS.readBinFile outB
  let bytesOp ← IO.FS.readBinFile outOp
  if bytesA != bytesAC then
    return .error "FAIL positive-control #13c: comment-only edit changed compiled .wreel v2 bytes!"
  match parseWreelV2 bytesA.data.toList, parseWreelV2 bytesB.data.toList, parseWreelV2 bytesOp.data.toList with
  | some bA, some bB, some bOp =>
    if bA.fluxV2Bytes == bB.fluxV2Bytes || bA.aotWasmBytes == bB.aotWasmBytes ||
       bA.fluxV2Bytes == bOp.fluxV2Bytes || bA.aotWasmBytes == bOp.aotWasmBytes then
      return .error "FAIL mutant-kill #13c wreel_scene_bypass: mutating .wrela literal or operator did NOT change compiled FluxV2 tape & AOT WASM!"
    killed := killed + 2
  | _, _, _ => return .error "FAIL positive-control #13c: wrela build emitted unparseable .wreel v2!"
  -- #13d (LIVE CHROMIUM Ed25519): Corrupting signature byte (SHA-256 intact!) MUST fail with exact Ed25519 error!
  let origWreel ← IO.FS.readBinFile "web/scene21.wreel"
  let badSigWreel := origWreel.set! (origWreel.size - 10) (origWreel.get! (origWreel.size - 10) ^^^ 0xFF)
  let sigErrMsg ←
    try
      IO.FS.writeBinFile "web/scene21.wreel" badSigWreel
      match ← runChromiumSession 21 0 false false 15000 0 none false with
      | .ok (rep, _, _) => pure rep
      | .error e => pure e
    finally
      IO.FS.writeBinFile "web/scene21.wreel" origWreel
  if (sigErrMsg.splitOn "Ed25519 signature invalid").length <= 1 then
    return .error s!"FAIL mutant-kill #13d: corrupted Ed25519 sig did not trigger 'Ed25519 signature invalid': {sigErrMsg}"
  killed := killed + 1
  -- #13e (LIVE CHROMIUM SHA-256): Corrupting payload byte MUST fail with exact SHA-256 mismatch error!
  let badPayWreel := origWreel.set! 36 (origWreel.get! 36 ^^^ 0xFF)
  let payErrMsg ←
    try
      IO.FS.writeBinFile "web/scene21.wreel" badPayWreel
      match ← runChromiumSession 21 0 false false 15000 0 none false with
      | .ok (rep, _, _) => pure rep
      | .error e => pure e
    finally
      IO.FS.writeBinFile "web/scene21.wreel" origWreel
  if (payErrMsg.splitOn "SHA-256 mismatch").length <= 1 then
    return .error s!"FAIL mutant-kill #13e: corrupted payload did not trigger 'SHA-256 mismatch': {payErrMsg}"
  killed := killed + 1
  -- #13f (LIVE CHROMIUM SCENE-SWAP): Swapping signed `scene22.wreel` into `scene21.wreel` MUST fail with `sceneId mismatch`!
  let s22Wreel ← IO.FS.readBinFile "web/scene22.wreel"
  let swapErrMsg ←
    try
      IO.FS.writeBinFile "web/scene21.wreel" s22Wreel
      match ← runChromiumSession 21 0 false false 15000 0 none false with
      | .ok (rep, _, _) => pure rep
      | .error e => pure e
    finally
      IO.FS.writeBinFile "web/scene21.wreel" origWreel
  if (swapErrMsg.splitOn "sceneId mismatch").length <= 1 then
    return .error s!"FAIL mutant-kill #13f: signed scene22->scene21 swap did not trigger 'sceneId mismatch': {swapErrMsg}"
  killed := killed + 1
  -- Epoch 3 Track C1 Mutants (`witness_reject_rvsdg_unsound_rewrite`, `witness_reject_rvsdg_unbounded_loop`):
  let badAdd := Wrela.Spec.Epoch3.RvsdgCompiler.RvsdgNode.simple (.prim .addI64)
    [.simple (.param 0) [], .simple (.litI64 1) []]
  let badSub := Wrela.Spec.Epoch3.RvsdgCompiler.RvsdgNode.simple (.prim .subI64)
    [.simple (.param 0) [], .simple (.litI64 1) []]
  if Wrela.Spec.Epoch3.RvsdgCompiler.checkRvsdgRewriteCert (fun _ => .tyI64) (.tierA .addZeroI64) badAdd badSub then
    return .error "FAIL mutant-kill E3-C1 witness_reject_rvsdg_unsound_rewrite: x+1 -> x-1 SURVIVED checkRvsdgRewriteCert!"
  killed := killed + 1
  let unboundedLoopMod : Wrela.Spec.Epoch3.RvsdgCompiler.FullCoreModule := {
    name := "mut.unbounded"
    sceneId := 99
    fns := [{
      name := "bad_loop"
      kind := .tickSimFn
      params := []
      retTy := .tyU32
      body := [.whileLoop none (.litBool true) [], .ret (.litU32 0#32)]
    }]
  }
  if (Wrela.Impl.Ir.Rvsdg.lowerFullCoreModule unboundedLoopMod).isSome then
    return .error "FAIL mutant-kill E3-C1 witness_reject_rvsdg_unbounded_loop: unbounded whileLoop SURVIVED lowerFullCoreModule!"
  killed := killed + 1
  -- Positive control: valid Dual-RVSDG compile of all 9 Epoch 3 scenes succeeds!
  for (sid, srcPath, _) in Wrela.Impl.Frontend.Desugar.epoch3SceneManifest do
    match ← Wrela.Impl.Frontend.Desugar.compileWrelaFileToArtifact sid 0 false srcPath 0.0 with
    | .error e => return .error s!"FAIL positive-control E3-C1 scene {sid.toNat}: {e}"
    | .ok _ => posOk := posOk + 1
  -- Epoch 3 Track C2 Mutants (Plan Sec 6.2 #3-#6) — REAL non-vacuous negative kills!
  -- #3: unused arch field (`l1Ways` & `clockMhz` & `cuCount` elasticity >= 5% on production `ArchModel`,
  -- AND a broken field-ignoring predictor FAILS the exact same elasticity check!)
  let rtBase := Wrela.Spec.Epoch3.GpuSim.refTrace
  let l1WTrace : Wrela.Spec.Epoch3.GpuSim.TileTraceSummary := {
    rtBase with
    aluF32OpsPerStep := 0, aluF16OpsPerPixel := 0, sfuOpsPerStep := 0,
    tex2dOpsPerPixel := 0, tex3dOpsPerStep := 0, ropPixels := 0,
    dramBaseBytesPerPx := 0, tilePassBytesPerPx := 0,
    l1UniqueLinesPerWave := 0, reuseHist := [{ distanceLines := 380, accessCount := 5000000 }]
  }
  let l1WKernel : Wrela.Spec.Epoch3.GpuSim.KernelStaticStats :=
    { liveScalarRegs := 16, workgroupSramBytes := 0, workgroupThreads := 64, passCount := 1, barrierCount := 0 }
  let checkElastic (pred : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile → Wrela.Spec.Epoch3.GpuSim.CalibParams →
      Wrela.Spec.Epoch3.GpuSim.KernelStaticStats → Wrela.Spec.Epoch3.GpuSim.TileTraceSummary → Nat)
      (fld : Wrela.Spec.Epoch3.GpuSim.GpuProfileField)
      (ks : Wrela.Spec.Epoch3.GpuSim.KernelStaticStats) (tr : Wrela.Spec.Epoch3.GpuSim.TileTraceSummary) : Bool :=
    let p0 := Wrela.Spec.Epoch3.GpuSim.refProfile
    let p1 := Wrela.Spec.Epoch3.GpuSim.perturbProfileField p0 fld
    let b := pred p0 Wrela.Spec.Epoch3.GpuSim.refCalib ks tr
    let a := pred p1 Wrela.Spec.Epoch3.GpuSim.refCalib ks tr
    let d := if b ≤ a then a - b else b - a
    b > 0 && d * 20 ≥ b
  if !checkElastic Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs .l1Ways l1WKernel l1WTrace ||
     !checkElastic Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs .clockMhz Wrela.Spec.Epoch3.GpuSim.refKernel rtBase ||
     !checkElastic Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs .computeUnits Wrela.Spec.Epoch3.GpuSim.refKernel rtBase then
    return .error "FAIL positive-control E3-C2: ArchModel elasticity < 5% on l1Ways/clockMhz/computeUnits"
  posOk := posOk + 1
  -- Negative Mutant #3: broken predictor that ignores `l1Ways` (replaces `p.l1Ways` with constant `4`) MUST FAIL!
  let brokenIgnoreL1Ways (p : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile) c ks tr :=
    Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs { p with l1Ways := 4 } c ks tr
  if checkElastic brokenIgnoreL1Ways .l1Ways l1WKernel l1WTrace then
    return .error "FAIL mutant-kill E3-C2 witness_reject_sim_unused_arch_field: l1Ways-ignoring model SURVIVED!"
  killed := killed + 1
  -- Positive + Negative Mutant #4: monotonicity check passes on `ArchModel` AND REJECTS a broken non-monotonic model!
  let checkMono (pred : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile → Wrela.Spec.Epoch3.GpuSim.CalibParams →
      Wrela.Spec.Epoch3.GpuSim.KernelStaticStats → Wrela.Spec.Epoch3.GpuSim.TileTraceSummary → Nat) : Bool :=
    let lo := pred Wrela.Spec.Epoch3.GpuSim.refProfile Wrela.Spec.Epoch3.GpuSim.refCalib Wrela.Spec.Epoch3.GpuSim.refKernel rtBase
    let hi := pred Wrela.Spec.Epoch3.GpuSim.refProfile Wrela.Spec.Epoch3.GpuSim.refCalib Wrela.Spec.Epoch3.GpuSim.refKernel { rtBase with aluF32OpsPerStep := 64 }
    hi ≥ lo
  if !checkMono Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs then
    return .error "FAIL positive-control E3-C2: ArchModel violated aluF32 monotonicity"
  let brokenNonMono (p : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile) c ks tr :=
    let base := Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs p c ks tr
    if tr.aluF32OpsPerStep ≥ 64 then base / 2 else base
  if checkMono brokenNonMono then
    return .error "FAIL mutant-kill E3-C2 witness_reject_sim_non_monotonic: non-monotonic predictor SURVIVED!"
  posOk := posOk + 1
  killed := killed + 1
  -- Positive + Negative Mutant #5: WCET >= Expected check passes on `ArchModel` AND REJECTS a broken `wcet < expected` predictor!
  let checkWcetDominates (expPred wcetPred : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile → Wrela.Spec.Epoch3.GpuSim.CalibParams →
      Wrela.Spec.Epoch3.GpuSim.KernelStaticStats → Wrela.Spec.Epoch3.GpuSim.TileTraceSummary → Nat) : Bool :=
    let e := expPred Wrela.Spec.Epoch3.GpuSim.refProfile Wrela.Spec.Epoch3.GpuSim.refCalib Wrela.Spec.Epoch3.GpuSim.refKernel rtBase
    let w := wcetPred Wrela.Spec.Epoch3.GpuSim.refProfile Wrela.Spec.Epoch3.GpuSim.refCalib Wrela.Spec.Epoch3.GpuSim.refKernel rtBase
    e > 0 && w ≥ e
  let brokenUnderWcet (p : Wrela.Spec.Epoch3.GpuSim.FullGpuProfile) c ks tr :=
    Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs p c ks tr / 2
  if !checkWcetDominates Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs Wrela.Impl.Sim.ArchModel.predictFrameWcetNs then
    return .error "FAIL positive-control E3-C2: ArchModel WCET < Expected"
  if checkWcetDominates Wrela.Impl.Sim.ArchModel.predictFrameExpectedNs brokenUnderWcet then
    return .error "FAIL mutant-kill E3-C2 witness_reject_sim_wcet_under_expected: wcet < expected SURVIVED!"
  posOk := posOk + 1
  killed := killed + 1
  -- Positive + Negative Mutant #6: `Wrela/Impl/Sim/` sceneId anti-cheat check passes on clean files
  -- AND REJECTS an injected `if sceneId == 21` cheat snippet via the exact `cmdLayers` predicate!
  let simArchSrc ← IO.FS.readFile "Wrela/Impl/Sim/ArchModel.lean"
  let simTraceSrc ← IO.FS.readFile "Wrela/Impl/Sim/WaveTrace.lean"
  if hasSimSceneIdCheat simArchSrc || hasSimSceneIdCheat simTraceSrc then
    return .error "FAIL positive-control E3-C2: sceneId leaked into Wrela/Impl/Sim/"
  if !hasSimSceneIdCheat "def cheat (sceneId : Nat) := if sceneId == 21 then 500 else 1000\n" ||
     !hasSimSceneIdCheat "def cheat2 (scene : Nat) := if scene == 22 then 500 else 1000\n" then
    return .error "FAIL mutant-kill E3-C2 witness_reject_sim_scene_id_cheat: injected sceneId cheat SURVIVED!"
  posOk := posOk + 1
  killed := killed + 1
  -- Epoch 3 Track C3 Mutants (Plan Sec 6.2 #7-#13):
  let boxOrigin : Wrela.Spec.Epoch3.VisualCert.DomainBox4 := {
    xLo := -1000000, xHi := 1000000, yLo := -1000000, yHi := 1000000,
    zLo := -1000000, zHi := 1000000, tLo := 0, tHi := 0
  }
  -- #7: `||d_C f|| = 2.5` without `floor_f12(1/L_b)` scaling AND discontinuous `fract`/`floor` rejected; `norm3(p)` at `p = 0` PASSES!
  let scaled25 : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr := .mul (.constF12 0x0410#13) (.var 0)
  let norm3Origin : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr := .norm3E (.var 0) (.var 1) (.var 2)
  if Wrela.Impl.Verify.FieldCert.certifyFieldRuntime scaled25 boxOrigin none then
    return .error "FAIL mutant-kill E3-C3 witness_reject_field_lipschitz_overstep: unscaled 2.5*x SURVIVED FieldCert!"
  if Wrela.Impl.Verify.FieldCert.certifyFieldRuntime (.fractE (.var 0)) boxOrigin none then
    return .error "FAIL mutant-kill E3-C3 witness_reject_field_lipschitz_overstep: discontinuous fract(x) SURVIVED FieldCert!"
  if !Wrela.Impl.Verify.FieldCert.certifyFieldRuntime norm3Origin boxOrigin none then
    return .error "FAIL positive-control E3-C3: norm3(p) containing p=0 rejected by FieldCert!"
  if !Wrela.Impl.Verify.FieldCert.certifyFieldRuntime scaled25 boxOrigin (Wrela.Impl.Verify.FieldCert.computeInvLipRuntime 2500000) then
    return .error "FAIL positive-control E3-C3: folded floor_f12(1/2.5) rejected by FieldCert!"
  killed := killed + 1; posOk := posOk + 1
  -- #8: unguarded `0 / 0` normal, `sqrt(neg)` radiance, `storeOut` non-termination, `skipIfScaleLt`,
  --     genuine `f12` NaN (`0x07C1#13`, `exp5=31`) in `sminE`, invalid `sminMax4` `imm13 >= 2`,
  --     AND paired 3D-PASS / 4D-FAIL `dot34` (`w`-only NaN) + valid `smoothMinField(0.25)` positive control!
  let badStoreOutTape : List (BitVec 32) := [
    encodeFluxV2Word { op := .div4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0,
    Wrela.Impl.Frontend.LowerV2.mkConst4 0 0#13,
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  let badSkipTape : List (BitVec 32) := [
    encodeFluxV2Word { op := .skipIfScaleLt, rawBit := false, toAcc := false, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  let badSminImmTape : List (BitVec 32) := [
    encodeFluxV2Word { op := .sminMax4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 2#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  let goodSminTape : List (BitVec 32) := [
    encodeFluxV2Word { op := .sminMax4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  -- `r1 = env4 1` -> `(x, y, z, 1.0)`; `r2 = swiz4 r1, 0x3F` -> `(1.0, 1.0, 1.0, x)`; `r3 = sqrt4 r2` -> `(1.0, 1.0, 1.0, sqrt(x))`!
  -- Lanes `x,y,z` are strictly finite `1.0`, while ONLY lane `w` is NaN (`sqrt(x)` on `[-8, 8]`)!
  let dotWPrefix : List (BitVec 32) := [
    encodeFluxV2Word { op := .env4, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 1#13 },
    encodeFluxV2Word { op := .swiz4, rawBit := false, toAcc := false, dst := 2#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0x3F#13 },
    encodeFluxV2Word { op := .sqrt4, rawBit := false, toAcc := false, dst := 3#3, ra := 2#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
  ]
  let goodDot3Tape := dotWPrefix ++ [
    encodeFluxV2Word { op := .dot34, rawBit := false, toAcc := true, dst := 0#3, ra := 3#3, rb := 3#3, bcastB := .xyzw, imm13 := 0#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  let badDot4WTape := dotWPrefix ++ [
    encodeFluxV2Word { op := .dot34, rawBit := false, toAcc := true, dst := 0#3, ra := 3#3, rb := 3#3, bcastB := .xyzw, imm13 := 1#13 },
    Wrela.Impl.Frontend.LowerV2.mkStoreOut 0
  ]
  let fcOk (ws : List (BitVec 32)) : Bool :=
    match Wrela.Impl.Verify.FieldCert.certifyAndFoldFluxV2Tape "mut" ws with | .ok _ => true | .error _ => false
  let smoothJoinOk : Bool :=
    match Wrela.Impl.Frontend.Desugar.compileSurfaceFieldToFluxV2Checked
            (.smoothMinField (.planeY 1.0) (.orbSphere 0.0 0.0 0.0 0.5) 0.25) 0.0 with
    | .ok ws => fcOk ws
    | .error _ => false
  if !fcOk goodSminTape || !fcOk goodDot3Tape || !smoothJoinOk then
    return .error "FAIL positive-control E3-C3: valid sminMax4(0), 3D dot34, or smoothMinField(0.25) rejected by FieldCert!"
  if Wrela.Impl.Verify.FieldCert.certifyFieldRuntime (.div (.var 0) (.var 0)) boxOrigin none ||
     Wrela.Impl.Verify.FieldCert.certifyFieldRuntime (.sqrtE (.var 0)) boxOrigin none ||
     Wrela.Impl.Verify.FieldCert.certifyFieldRuntime (.sminE (.var 0) (.var 1) 0x07C1#13) boxOrigin none ||
     fcOk badStoreOutTape || fcOk badSkipTape || fcOk badSminImmTape || fcOk badDot4WTape then
    return .error "FAIL mutant-kill E3-C3 witness_reject_field_nan_radiance: NaN/storeOut/skipIfScaleLt/sminMax4/dot34-4D bypass SURVIVED FieldCert!"
  killed := killed + 1
  -- #9: uncertified additive BSDF / `rho+tau > 1` / bad `eta^2`-reciprocity rejected; production BSDF PASSES!
  if Wrela.Impl.Verify.OpticalCert.certifyBsdfRuntime (.uncertifiedAdditive (.lambert 700000) (.ggx 500000 200000)) then
    return .error "FAIL mutant-kill E3-C3 witness_reject_brdf_energy_gain: additive BSDF SURVIVED OpticalCert!"
  if Wrela.Impl.Verify.OpticalCert.certifyBsdfRuntime (.dielectricInterface 1500000 600000 500000 2250000) then
    return .error "FAIL mutant-kill E3-C3 witness_reject_brdf_energy_gain: rho+tau>1 SURVIVED OpticalCert!"
  if Wrela.Impl.Verify.OpticalCert.certifyBsdfRuntime (.dielectricInterface 1500000 400000 400000 1000000) then
    return .error "FAIL mutant-kill E3-C3 witness_reject_brdf_energy_gain: bad eta^2-reciprocity SURVIVED OpticalCert!"
  if !Wrela.Impl.Verify.OpticalCert.certifyBsdfRuntime Wrela.Impl.Verify.OpticalCert.productionLightingBsdf then
    return .error "FAIL positive-control E3-C3: productionLightingBsdf rejected by OpticalCert!"
  -- Anti-vacuity: OpticalCert.certifySubstanceSource MUST reject out-of-range albedo > 1.0,
  -- simple `clamp(roughness, 0.01, 0.9)`, AND compound `brass.wrela` `clamp(<expr>, 0.01, 0.88)`!
  let badAlbedoOk := match Wrela.Impl.Verify.OpticalCert.certifySubstanceSource "bad_albedo.wrela"
    "pub fn bad(albedo: vec3 = vec3(1.5, 0.5, 0.5)) { Substance { roughness: 0.5, ior: 1.5 } }\n" with
    | .ok _ => true | .error _ => false
  let badRoughOk := match Wrela.Impl.Verify.OpticalCert.certifySubstanceSource "bad_rough.wrela"
    "pub fn bad(albedo: vec3 = vec3(0.5, 0.5, 0.5)) { Substance { roughness: clamp(roughness, 0.01, 0.9), ior: 1.5 } }\n" with
    | .ok _ => true | .error _ => false
  let brassSrc ← IO.FS.readFile "lib/kit/substances/brass.wrela"
  let badBrassOk := match Wrela.Impl.Verify.OpticalCert.certifySubstanceSource "bad_brass.wrela"
    (brassSrc.replace "0.14," "0.01,") with
    | .ok _ => true | .error _ => false
  let badMatteDefaultOk := match Wrela.Impl.Verify.OpticalCert.certifySubstanceSource "bad_matte1.wrela"
    "pub fn matte(albedo: vec3 = vec3(5.0, 5.0, 5.0)) -> Substance { lambert(albedo) }\n" with
    | .ok _ => true | .error _ => false
  let badMatteLitOk := match Wrela.Impl.Verify.OpticalCert.certifySubstanceSource "bad_matte2.wrela"
    "pub fn matte() -> Substance { lambert(vec3(5.0, 5.0, 5.0)) }\n" with
    | .ok _ => true | .error _ => false
  if badAlbedoOk || badRoughOk || badBrassOk || badMatteDefaultOk || badMatteLitOk then
    return .error "FAIL mutant-kill E3-C3 OpticalCert: albedo>1.0, compound clamp roughness<0.045, or matte bypass SURVIVED certifySubstanceSource!"
  killed := killed + 1; posOk := posOk + 1
  -- #10 & #11: spatial 5 mm interpenetration and 15.6 mm floating gap rejected; baseline restingOn PASSES!
  let uBox3 : Wrela.Spec.Epoch3.VisualCert.Box3Micro := {
    minX := -1000000, maxX := 1000000, minY := -1000000, maxY := 1000000, minZ := -1000000, maxZ := 1000000
  }
  let fBFloor : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr := .var 1
  let fAPen : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr := .sub (.negE (.var 1)) (.constF12 0x01D2#13)
  let fAFloat : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr := .sub (.constF12 0x0240#13) (.var 1)
  let octOk ← match Wrela.Impl.Verify.SpatialCert.synthesizeOctreeSeparation (.negE (.var 1)) fBFloor (-1000) 4 uBox3 with
    | some o => pure o
    | none => return .error "FAIL positive-control E3-C3: failed to synthesize restingOn octree!"
  let wBase : Wrela.Spec.Epoch3.VisualCert.ContactWitness := {
    contactPt := { x := 0, y := 0, z := 0 }, normalB := { x := 0, y := 1000000, z := 0 }, octree := octOk
  }
  if !Wrela.Impl.Verify.SpatialCert.certifyRestingOnRuntime (.negE (.var 1)) fBFloor uBox3 1000 wBase then
    return .error "FAIL positive-control E3-C3: valid restingOn rejected!"
  if Wrela.Impl.Verify.SpatialCert.certifyRestingOnRuntime fAPen fBFloor uBox3 1000 wBase then
    return .error "FAIL mutant-kill E3-C3 witness_reject_spatial_interpenetration: 5 mm overlap SURVIVED SpatialCert!"
  if Wrela.Impl.Verify.SpatialCert.certifyRestingOnRuntime fAFloat fBFloor uBox3 1000 wBase then
    return .error "FAIL mutant-kill E3-C3 witness_reject_spatial_floating_gap: floating gap SURVIVED SpatialCert!"
  killed := killed + 2; posOk := posOk + 1
  -- #12: wall-blocked corridor rejected; open corridor PASSES!
  let wallWorld : Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr :=
    .sub (.absE (.sub (.var 0) (.constF12 0x0380#13))) (.constF12 0x02F3#13)
  let cp0 : Wrela.Spec.Epoch3.VisualCert.Vec3Micro := { x := 0, y := 1000000, z := 0 }
  let cp1 : Wrela.Spec.Epoch3.VisualCert.Vec3Micro := { x := 1000000, y := 1000000, z := 0 }
  let badSeg := Wrela.Impl.Verify.SpatialCert.mkInflatedSegment cp0 cp1 300000
  if Wrela.Impl.Verify.SpatialCert.certifyNavigableRuntime wallWorld cp0 cp1 300000 [badSeg] then
    return .error "FAIL mutant-kill E3-C3 witness_reject_spatial_blocked_corridor: wall-blocked corridor SURVIVED!"
  if !Wrela.Impl.Verify.SpatialCert.certifyNavigableRuntime fBFloor cp0 cp1 300000 [badSeg] then
    return .error "FAIL positive-control E3-C3: valid open corridor rejected!"
  killed := killed + 1; posOk := posOk + 1
  -- #13: CPU reference oracle import leak into Deck / JsEmit rejected!
  let leakRep : Wrela.Spec.Epoch3.VisualCert.CpuRefParityReport := {
    checkedPixels := 230400, interiorPsnrCentiDb := 4800, envelopePsnrCentiDb := 4500, boundaryPxBps := 50,
    deckImports := ["Wrela.Impl.Sim.CpuRefImage"], jsEmitImports := ["Wrela.Impl.Wgsl.EmitFluxVm"]
  }
  if Wrela.Impl.Verify.SpatialCert.certifyCpuOracleRuntime leakRep then
    return .error "FAIL mutant-kill E3-C3 witness_reject_cpu_ref_web_leak: CpuRefImage leak SURVIVED!"
  let jsEmitSrc ← IO.FS.readFile "Wrela/Impl/JsEmit/EmitJs.lean"
  let deckSrc ← IO.FS.readFile "Wrela/Impl/Deck/EmitAotWasm.lean"
  if hasForbiddenCpuRefImport jsEmitSrc || hasForbiddenCpuRefImport deckSrc then
    return .error "FAIL positive-control E3-C3: CpuRefImage imported in Deck/JsEmit!"
  if !hasForbiddenCpuRefImport "import Wrela.Impl.Sim.CpuRefImage\ndef x := 0\n" then
    return .error "FAIL mutant-kill E3-C3 witness_reject_cpu_ref_web_leak: injected CpuRefImage import SURVIVED!"
  killed := killed + 1
  -- ==========================================================================
  -- Epoch 3 Track C4 (`SpecDsl` / `LratCgCert` / `SpecLower` / `SpecAudit`):
  -- Positive Controls + ALL `6` Section 6.2 Negative Mutants (`#14..#19`)!
  -- ==========================================================================
  let c4Impl := Wrela.Impl.Solver.PdrIc3.runtimeSpecDslImpl
  -- Positive control: valid native `.wrela` `spec law` & `spec machine` pass end-to-end `SpecLower` + `SpecAudit`!
  let posSpecSrc :=
    "pub const LIM: i64 = 10\n" ++
    "pub fn step(s: i64) -> i64 { return s }\n" ++
    "spec law pos_law { forall x: i64 requires 0 <= x, x <= LIM => x <= 10 }\n" ++
    "spec machine pos_mach over step {\n" ++
    "  vars s: i64;\n" ++
    "  init s == 0;\n" ++
    "  transition 0 { guard s == 0; next s = 1; }\n" ++
    "  transition 1 { guard s == 1; next s = 0; }\n" ++
    "  always 0 <= s, s <= 1;\n" ++
    "  no_softlock { target s <= 0; bound 2; rank s; }\n" ++
    "  policy 1 when s >= 1;\n" ++
    "  witness cyc within 2 { init s = 0; steps [0, 1]; goal s == 0; }\n" ++
    "  forbid bad within 2 { s >= 2; }\n" ++
    "}\n"
  let posAudit := Wrela.Impl.Frontend.SpecAudit.auditModuleSources [("pos.wrela", posSpecSrc)]
  if !posAudit.errors.isEmpty || !posAudit.floorsOk || posAudit.specLawCount != 1 || posAudit.specMachineCount != 1 then
    return .error s!"FAIL positive-control E3-C4 SpecLower/SpecAudit rejected valid native spec: {posAudit.errors}"
  posOk := posOk + 2
  -- Mutant #14 (`witness_reject_spec_vacuous_precond`): unsatisfiable `requires` rejected!
  let vacSrc := "spec law vac { forall x: i32 requires x <= 0, x >= 1 => x >= 10 }\n"
  let vacRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "vac.wrela" vacSrc
  if vacRes.failures.isEmpty || !vacRes.laws.isEmpty then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_vacuous_precond: vacuous spec law SURVIVED!"
  killed := killed + 1
  -- Mutant #15 (`witness_reject_spec_uncovered_transition`): uncovered transition branch & missing target fn rejected!
  let uncovSrc :=
    "pub fn step(s: i64) -> i64 { return s }\n" ++
    "spec machine uncov over step {\n" ++
    "  vars s: i64;\n" ++
    "  init s == 0;\n" ++
    "  transition 0 { guard s == 0; next s = 1; }\n" ++
    "  transition 1 { guard s == 1; next s = 0; }\n" ++
    "  always 0 <= s, s <= 1;\n" ++
    "  witness only0 within 1 { init s = 0; steps [0]; goal s == 1; }\n" ++
    "}\n"
  let uncovRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "uncov.wrela" uncovSrc
  let missingFnRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "missing.wrela"
    "spec field bad_f over nonexistent_sdf { lipschitz <= 1000000; finite_radiance; }\n"
  let badNavRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "bad_nav.wrela"
    "pub field fn scene_sdf(p: vec3) -> f32 {\n  let ground = flagstone_paving_plane(p, 2.0)\n  let lp = ashlar_plinth(p, -1.2, 0.75, 0.0, 0.4, 0.75, 0.4)\n  let rp = ashlar_plinth(p, 1.2, 0.75, 0.0, 0.4, 0.75, 0.4)\n  return min(min(lp, rp), ground)\n}\nspec field bad_nav over scene_sdf { lipschitz <= 1000000; finite_radiance; navigable(clearance_mm: 5000); }\n"
  let badNyqRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "bad_nyq.wrela"
    "pub field fn scene_sdf(p: vec3) -> f32 {\n  return flagstone_paving_plane(p, 2.0)\n}\nspec field bad_nyq over scene_sdf { lipschitz <= 1000000; finite_radiance; nyquist_width(1, 5000); }\n"
  let multiFieldBadRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "multi_field.wrela"
    "pub field fn bad_sdf(p: vec3) -> f32 {\n  let a = ashlar_plinth(p, 0.0, 0.0, 0.0, 1.0, 1.0, 1.0)\n  return add_relief(a, a)\n}\npub field fn good_sdf(p: vec3) -> f32 {\n  return flagstone_paving_plane(p, 2.0)\n}\nspec field chk_bad over bad_sdf { lipschitz <= 1000000; finite_radiance; }\n"
  if uncovRes.failures.isEmpty || !uncovRes.machines.isEmpty || missingFnRes.failures.isEmpty ||
     badNavRes.failures.isEmpty || badNyqRes.failures.isEmpty || multiFieldBadRes.failures.isEmpty then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_uncovered_transition: uncovered branch, missing/wrong field fn, impossible clearance, or bad nyquist_width SURVIVED!"
  killed := killed + 1
  -- Mutant #16 (`witness_reject_spec_violated_forbid`): reachable forbid state rejected!
  let forbSrc :=
    "pub fn step(s: i64) -> i64 { return s }\n" ++
    "spec machine bad_forb over step {\n" ++
    "  vars s: i64;\n" ++
    "  init s == 0;\n" ++
    "  transition 0 { guard s == 0; next s = 2; }\n" ++
    "  always 0 <= s, s <= 2;\n" ++
    "  witness reach2 within 1 { init s = 0; steps [0]; goal s == 2; }\n" ++
    "  forbid boom within 2 { s >= 2; }\n" ++
    "}\n"
  let forbRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "forb.wrela" forbSrc
  if forbRes.failures.isEmpty || !forbRes.machines.isEmpty then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_violated_forbid: reachable forbid state SURVIVED!"
  killed := killed + 1
  -- Mutant #17 (`witness_reject_spec_bad_lia_cut`): forged CG divisor AND negative Farkas multiplier rejected!
  let badCgHyps : List Wrela.Spec.Epoch3.SpecDsl.LinConstraint := [
    { expr := { terms := [(1, 2)], constTerm := 0 }, rhs := 1 },
    { expr := { terms := [(1, -1)], constTerm := 0 }, rhs := -1 }
  ]
  let badCgCert : Wrela.Spec.Epoch3.SpecDsl.LiaCutCert :=
    .cgCut [1, 0] 3 (.farkasLeaf [1, 0, 1]) -- 3 does NOT divide 2!
  let negFarkasCert : Wrela.Spec.Epoch3.SpecDsl.LiaCutCert := .farkasLeaf [-1, 1]
  if c4Impl.verifyLiaCut badCgHyps badCgCert || c4Impl.verifyLiaCut badCgHyps negFarkasCert then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_bad_lia_cut: forged CG divisor or negative Farkas SURVIVED!"
  killed := killed + 1
  -- Mutant #18 (`witness_reject_spec_bad_ic3_or_rank`): non-decreasing rank in `no_softlock` rejected!
  let badRankSrc :=
    "pub fn step(s: i64) -> i64 { return s }\n" ++
    "spec machine bad_rank over step {\n" ++
    "  vars s: i64;\n" ++
    "  init s == 0;\n" ++
    "  transition 0 { guard s == 0; next s = 1; }\n" ++
    "  transition 1 { guard s == 1; next s = 1; }\n" ++
    "  always 0 <= s, s <= 1;\n" ++
    "  no_softlock { target s <= 0; bound 2; rank s; }\n" ++
    "  policy 1 when s >= 1;\n" ++
    "  witness w0 within 2 { init s = 0; steps [0, 1]; goal s == 1; }\n" ++
    "}\n"
  let badRankRes := Wrela.Impl.Frontend.SpecLower.verifyModuleSpecs "badrank.wrela" badRankSrc
  if badRankRes.failures.isEmpty || !badRankRes.machines.isEmpty then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_bad_ic3_or_rank: non-decreasing rank SURVIVED!"
  killed := killed + 1
  -- Mutant #19 (`witness_reject_spec_stale_bound_proof`): REAL `.wrela` function body / constraint mutation
  -- changes `vcSha256`, failing `auditModuleSources` against a locked entry + rejecting orphaned/malformed lock entries!
  let origVcs := (posAudit.results.headD { modulePath := "", constTable := [], laws := [], machines := [], fieldSpecs := [], grammarSpecs := [], budgetSpecs := [], vcHashes := [], failures := [] }).vcHashes
  let origMachHash := (origVcs.find? (fun p => p.1 == "pos_mach")).map Prod.snd |>.getD ""
  let shaB := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
  let lockMachEntry : Wrela.Spec.Epoch3.SpecDsl.ProofLockEntry := {
    specName := "pos_mach", vcSha256 := origMachHash, theoremName := "Wrela.Proof.Epoch3.SpecDsl.verified_spec_dsl_runtime",
    proofFilePath := "Wrela/Proof/Epoch3/SpecDsl.lean", proofFileSha256 := shaB
  }
  let mutBodySrc := posSpecSrc.replace "return s" "return s + 0"
  let staleBodyAudit := Wrela.Impl.Frontend.SpecAudit.auditModuleSources [("pos.wrela", mutBodySrc)] [lockMachEntry]
  let orphanEntry : Wrela.Spec.Epoch3.SpecDsl.ProofLockEntry := { lockMachEntry with specName := "orphan_nonexistent_spec" }
  let orphanAudit := Wrela.Impl.Frontend.SpecAudit.auditModuleSources [("pos.wrela", posSpecSrc)] [orphanEntry]
  let badJsonOk := match Wrela.Impl.Frontend.SpecLower.parseProofLockJsonChecked "{\"entries\":[{\"bad_key\":\"x\"}]}" with | .ok _ => true | .error _ => false
  if origMachHash.isEmpty || staleBodyAudit.proofLockOk || orphanAudit.proofLockOk || badJsonOk then
    return .error "FAIL mutant-kill E3-C4 witness_reject_spec_stale_bound_proof: mutated body/orphan/malformed proof-lock SURVIVED!"
  killed := killed + 1
  -- ==========================================================================
  -- Epoch 3 Track C5 (`Netcode` / `WTZ3` Spell Policy / `AutoTune`):
  -- Positive Controls + ALL `3` Section 6.2 Negative Mutants (`#20..#22`)!
  -- ==========================================================================
  let c5Impl := Wrela.Impl.Opt.Netcode.runtimeNetcodeImpl
  -- Positive control: valid `SCRATCH` netcode layout, full-module Tier A `tick_sim`,
  -- out-of-order 2-peer speculative rollback convergence (with dup idempotence!),
  -- real CYK/BFS/WTZ3 spell policy, and 9-GPU certified AutoTune candidate!
  let p0t0 : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 0, peerId := 0, actionWord := 0x11#32, authTag := 1#64 }
  let p1t0 : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 0, peerId := 1, actionWord := 0x22#32, authTag := 2#64 }
  let p0t1 : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 1, peerId := 0, actionWord := 0x33#32, authTag := 3#64 }
  let p1t1 : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 1, peerId := 1, actionWord := 0x44#32, authTag := 4#64 }
  let sA : List (Option Wrela.Spec.Epoch3.Netcode.PeerInput) := [some p0t0, some p1t0, none, some p0t1, some p1t1, none]
  let sB : List (Option Wrela.Spec.Epoch3.Netcode.PeerInput) := [some p1t0, some p1t0, none, some p1t1, none, some p0t0, some p0t1]
  if !c5Impl.validateMemoryConfig c5Impl.prodMemConfig ||
     !c5Impl.validateTickWasm c5Impl.prodTickWasm ||
     !c5Impl.checkConvergence 2 2 [1#32, 2#32, 3#32, 4#32] sA sB then
    return .error "FAIL positive-control E3-C5 Netcode rollback convergence rejected!"
  posOk := posOk + 1
  -- Mutant #20 (`witness_reject_netcode_rollback_desync`): equivocation, `authTag=0`, future ring overflow,
  -- `0x244000` WTZ3 scratch collision, non-Tier-A WASM, and 17-tick `D_max=16` freeze!
  let p0t0Bad : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 0, peerId := 0, actionWord := 0x99#32, authTag := 1#64 }
  let pUnauth : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 0, peerId := 0, actionWord := 0x11#32, authTag := 0#64 }
  let pFut    : Wrela.Spec.Epoch3.Netcode.PeerInput := { tick := 64, peerId := 0, actionWord := 0x11#32, authTag := 1#64 }
  let badWasm : WasmModule := { c5Impl.prodTickWasm with
    funcs := [{ typeIdx := 0, locals := [], body := [.f32Const 0#32, .f32Const 0#32, .f32Div, .drop, .localGet 0, .ret] }] }
  let initPeer := Wrela.Spec.Epoch3.Netcode.initRollbackPeer 2 [1#32, 2#32]
  if c5Impl.checkConvergence 2 1 [1#32, 2#32] [some p0t0, some p1t0, none] [some p0t0Bad, some p1t0, none] ||
     (c5Impl.deliver initPeer pUnauth).isSome ||
     (c5Impl.deliver initPeer pFut).isSome ||
     c5Impl.validateMemoryConfig { c5Impl.prodMemConfig with inputRingBase := 0x244000 } ||
     c5Impl.validateTickWasm badWasm ||
     (Wrela.Spec.Epoch3.Netcode.runPeerSchedule 2 17 [1#32] (List.replicate 17 none)).isSome then
    return .error "FAIL mutant-kill E3-C5 witness_reject_netcode_rollback_desync: rollback exploit SURVIVED!"
  killed := killed + 1
  -- Positive + Mutant #21 (`witness_reject_spell_policy_violation`): real CYK/BFS/energy/WTZ3/0-keys/0-compiles!
  -- Also verify the EXACT bit layout emitted by `game/rules/spell_workbench.wrela`'s `emit_wtz3_spell_word`:
  -- `w0 = 25 | 128 | (root<<11) | (second<<14)`, `w1 = 32 | 128` decodes to `[.i32Add4, .storeOut]`!
  let wbWord0 : BitVec 32 := BitVec.ofNat 32 (25 ||| 128 ||| (0 <<< 11) ||| (1 <<< 14))
  let wbWord1 : BitVec 32 := BitVec.ofNat 32 (32 ||| 128)
  let wtzWord := encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
  let wtzOut  := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
  if wbWord0 != wtzWord || wbWord1 != wtzOut then
    return .error "FAIL positive-control E3-C5 spell_workbench WTZ3 bit layout mismatch with FluxV2Isa!"
  let posSpell : Wrela.Spec.Epoch3.Netcode.Wtz3SpellSubmission := {
    ccgLex := Wrela.Spec.GameInvariants.canonicalCcgLex
    ccgRules := Wrela.Spec.GameInvariants.canonicalCcgRules
    utteranceTokens := [1, 3]
    inputEnergyQ16 := 12 * 65536, outputEnergyQ16 := 12 * 65536
    counterGraph := Wrela.Spec.GameInvariants.canonicalCounterGraph, strikeId := 10
    wtz3Cert := defaultLowerRawCert, wtz3Words := [wbWord0, wbWord1]
    clientSigningKeysCount := 0, runtimeCompilesCount := 0, castTimeUs := 120
  }
  if !c5Impl.certifySpell posSpell then
    return .error "FAIL positive-control E3-C5 valid WTZ3 spell submission rejected!"
  posOk := posOk + 1
  -- Ambiguous CYK utterance (token 1 has both .energy and .matter -> 2 distinct parse trees!)
  -- & uncounterable strike + energy gain + key/compile/latency/length violations!
  let ambigLex := posSpell.ccgLex ++ [{ tokenId := 1, cat := .matter }]
  if c5Impl.certifySpell { posSpell with ccgLex := ambigLex } ||
     c5Impl.certifySpell { posSpell with strikeId := 999 } ||
     c5Impl.certifySpell { posSpell with outputEnergyQ16 := 13 * 65536 } ||
     c5Impl.certifySpell { posSpell with clientSigningKeysCount := 1 } ||
     c5Impl.certifySpell { posSpell with runtimeCompilesCount := 1 } ||
     c5Impl.certifySpell { posSpell with castTimeUs := 500 } ||
     c5Impl.certifySpell { posSpell with wtz3Words := List.replicate 261 wtzWord } then
    return .error "FAIL mutant-kill E3-C5 witness_reject_spell_policy_violation: bad WTZ3 spell SURVIVED!"
  -- Anti-vacuity: verify `compileSpellWorkbenchWasmMod` genuinely compiles `spell_workbench.wrela` bodies
  -- (mutating `certify_live_wtz3_cast` or `cyk_utterance_derivations` MUST produce distinct WASM bytecode
  --  AND evaluate to `0` instead of `2` under exact Core WASM 2.0 semantics)!
  let wbSrc ← IO.FS.readFile "game/rules/spell_workbench.wrela"
  let wbMutRet := wbSrc.replace "return 2" "return 0"
  let wbMutCyk := wbSrc.replace "derivs = derivs + 1" "derivs = derivs + 2"
  let wbOrigMod ← match Wrela.Impl.Frontend.Desugar.compileSpellWorkbenchWasmMod wbSrc with
    | .ok m => pure m | .error e => return .error s!"FAIL positive-control E3-C5 spell_workbench compile: {e}"
  let wbMutRetMod ← match Wrela.Impl.Frontend.Desugar.compileSpellWorkbenchWasmMod wbMutRet with
    | .ok m => pure m | .error e => return .error s!"FAIL mutant E3-C5 wbMutRet compile: {e}"
  let wbMutCykMod ← match Wrela.Impl.Frontend.Desugar.compileSpellWorkbenchWasmMod wbMutCyk with
    | .ok m => pure m | .error e => return .error s!"FAIL mutant E3-C5 wbMutCyk compile: {e}"
  let toU32 (x : Int) : Nat := (x % 4294967296 + 4294967296).toNat % 4294967296
  let toS32 (x : Int) : Int :=
    let u := toU32 x
    if u >= 2147483648 then Int.ofNat u - 4294967296 else Int.ofNat u
  let evalWasm32Call (m : WasmModule) (entryIdx : Nat) (entryArgs : List Int) : Option Int :=
    let rec runInsts (fuel : Nat) (fnIdx : Nat) (locs : Array Int) (stk : List Int)
        (insts : List WasmInst) : Option (Array Int × List Int × Option Nat) :=
      match fuel, insts with
      | 0, _ => none
      | _, [] => some (locs, stk, none)
      | fuel' + 1, inst :: rest =>
        let step : Option (Array Int × List Int × Option Nat) :=
          match inst with
          | .nop => some (locs, stk, none)
          | .i32Const v => some (locs, Int.ofNat v.toNat :: stk, none)
          | .localGet i => some (locs, locs.getD i 0 :: stk, none)
          | .localSet i => match stk with | v :: s => some (locs.set! i v, s, none) | _ => none
          | .localTee i => match stk with | v :: s => some (locs.set! i v, v :: s, none) | _ => none
          | .i32Eqz => match stk with | a :: s => some (locs, (if toU32 a == 0 then 1 else 0) :: s, none) | _ => none
          | .i32Eq => match stk with | b :: a :: s => some (locs, (if toU32 a == toU32 b then 1 else 0) :: s, none) | _ => none
          | .i32Ne => match stk with | b :: a :: s => some (locs, (if toU32 a != toU32 b then 1 else 0) :: s, none) | _ => none
          | .i32LtS => match stk with | b :: a :: s => some (locs, (if toS32 a < toS32 b then 1 else 0) :: s, none) | _ => none
          | .i32GtS => match stk with | b :: a :: s => some (locs, (if toS32 a > toS32 b then 1 else 0) :: s, none) | _ => none
          | .i32LtU => match stk with | b :: a :: s => some (locs, (if toU32 a < toU32 b then 1 else 0) :: s, none) | _ => none
          | .i32LeU => match stk with | b :: a :: s => some (locs, (if toU32 a <= toU32 b then 1 else 0) :: s, none) | _ => none
          | .i32GeU => match stk with | b :: a :: s => some (locs, (if toU32 a >= toU32 b then 1 else 0) :: s, none) | _ => none
          | .i32Add => match stk with | b :: a :: s => some (locs, Int.ofNat ((toU32 a + toU32 b) % 4294967296) :: s, none) | _ => none
          | .i32Sub => match stk with | b :: a :: s => some (locs, Int.ofNat ((toU32 a + 4294967296 - toU32 b) % 4294967296) :: s, none) | _ => none
          | .i32Mul => match stk with | b :: a :: s => some (locs, Int.ofNat ((toU32 a * toU32 b) % 4294967296) :: s, none) | _ => none
          | .i32And => match stk with | b :: a :: s => some (locs, Int.ofNat (toU32 a &&& toU32 b) :: s, none) | _ => none
          | .i32Or => match stk with | b :: a :: s => some (locs, Int.ofNat (toU32 a ||| toU32 b) :: s, none) | _ => none
          | .i32Shl => match stk with | b :: a :: s => some (locs, Int.ofNat ((toU32 a <<< (toU32 b &&& 31)) % 4294967296) :: s, none) | _ => none
          | .i32ShrU => match stk with | b :: a :: s => some (locs, Int.ofNat (toU32 a >>> (toU32 b &&& 31)) :: s, none) | _ => none
          | .i32Store _ _ => match stk with | _ :: _ :: s => some (locs, s, none) | _ => none
          | .ret => some (locs, stk, some 9999)
          | .br d => some (locs, stk, some d)
          | .brIf d => match stk with | c :: s => some (locs, s, if toU32 c != 0 then some d else none) | _ => none
          | .ifElse _ t e =>
            match stk with
            | c :: s => runInsts fuel' fnIdx locs s (if toU32 c != 0 then t else e)
            | _ => none
          | .block _ body =>
            match runInsts fuel' fnIdx locs stk body with
            | some (l', s', some 0) => some (l', s', none)
            | some (l', s', some d) => some (l', s', some (if d == 9999 then 9999 else d - 1))
            | other => other
          | .loop _ body =>
            let rec runL (lf : Nat) (l0 : Array Int) (s0 : List Int) : Option (Array Int × List Int × Option Nat) :=
              match lf with
              | 0 => none
              | lf' + 1 =>
                match runInsts fuel' fnIdx l0 s0 body with
                | some (l1, s1, some 0) => runL lf' l1 s1
                | some (l1, s1, some d) => some (l1, s1, some (if d == 9999 then 9999 else d - 1))
                | other => other
            runL 32 locs stk
          | .call callee =>
            match m.funcs[callee]?, m.types[callee]? with
            | some cf, some ct =>
              let nArgs := ct.params.length
              if stk.length < nArgs then none
              else
                let args := (stk.take nArgs).reverse
                let sRem := stk.drop nArgs
                let cLocs := (args ++ List.replicate cf.locals.length 0).toArray
                match runInsts fuel' callee cLocs [] cf.body with
                | some (_, rv :: _, _) => some (locs, rv :: sRem, none)
                | _ => none
            | _, _ => none
          | _ => none
        match step with
        | some (l', s', none) => runInsts fuel' fnIdx l' s' rest
        | other => other
    match m.funcs[entryIdx]? with
    | some tf =>
      match runInsts 400 entryIdx (entryArgs ++ List.replicate tf.locals.length 0).toArray [] tf.body with
      | some (_, rv :: _, _) => some rv
      | _ => none
    | none => none
  let bsOrig := encodeWasmModuleV2 wbOrigMod
  let bsMutRet := encodeWasmModuleV2 wbMutRetMod
  let bsMutCyk := encodeWasmModuleV2 wbMutCykMod
  -- Verify valid cast == 2, mutated bodies == 0, AND `u32::MAX (0xFFFFFFFF)` signedness exploit == 0!
  if bsOrig == bsMutRet || bsOrig == bsMutCyk ||
     evalWasm32Call wbOrigMod 8 [] != some 2 ||
     evalWasm32Call wbOrigMod 7 [0xFFFFFFFF, 0, 1, 3, 393216] != some 0 ||
     evalWasm32Call wbMutRetMod 8 [] != some 0 ||
     evalWasm32Call wbMutCykMod 8 [] != some 0 then
    return .error "FAIL mutant-kill E3-C5 spell_workbench compiler: mutated `.wrela` body or u32::MAX exploit did not reject!"
  killed := killed + 1
  -- Positive + Mutant #22 (`witness_reject_autotune_unverified_rewrite`): unverified rewrite, >5% GPU reg, fake GPU!
  let posGpus : List Wrela.Spec.Epoch3.Netcode.GpuCostPair := [
    { gpuId := "amd_rdna2_handheld", baselineUs := 4200, candidateUs := 3950 },
    { gpuId := "intel_arc_b580",     baselineUs := 1200, candidateUs := 1180 },
    { gpuId := "intel_iris_xe",      baselineUs := 3100, candidateUs := 3050 },
    { gpuId := "m4_air",             baselineUs := 900,  candidateUs := 810  },
    { gpuId := "m4_pro",             baselineUs := 540,  candidateUs := 520  },
    { gpuId := "nvidia_a100",        baselineUs := 240,  candidateUs := 245  },
    { gpuId := "nvidia_l4",          baselineUs := 620,  candidateUs := 610  },
    { gpuId := "nvidia_rtx4060",     baselineUs := 500,  candidateUs := 510  },
    { gpuId := "nvidia_t4",          baselineUs := 1150, candidateUs := 1140 }
  ]
  let posAuto ← match Wrela.Impl.Opt.AutoTune.buildCertifiedAutoTuneRecord 12 5 0 posGpus
      Wrela.Impl.Ir.Rvsdg.defaultSpatialFluxV2Words Wrela.Impl.Ir.Rvsdg.defaultSpatialFluxV2Words with
    | some rec => pure rec
    | none => return .error "FAIL positive-control E3-C5 buildCertifiedAutoTuneRecord returned none!"
  if !c5Impl.certifyAutoTune posAuto then
    return .error "FAIL positive-control E3-C5 valid AutoTuneCandidate rejected!"
  posOk := posOk + 1
  let badRegGpus := posGpus.map (fun g => if g.gpuId == "nvidia_rtx4060" then { g with candidateUs := 530 } else g)
  let badFakeGpus := posGpus.map (fun g => if g.gpuId == "nvidia_t4" then { g with gpuId := "fake_gpu" } else g)
  -- Anti-vacuity: verifyTapeEquivalence27 MUST reject a miscompiling peephole that alters distance!
  let miscompCand := Wrela.Impl.Ir.Rvsdg.defaultSpatialFluxV2Words.dropLast ++
    [Wrela.Impl.Frontend.LowerV2.mkConst4 0 0x0400#13, Wrela.Impl.Frontend.LowerV2.mkStoreOut 0]
  if c5Impl.certifyAutoTune { posAuto with afterNode := .simple (.litF12 1#13) [] } ||
     c5Impl.certifyAutoTune { posAuto with gpuCosts := badRegGpus } ||
     c5Impl.certifyAutoTune { posAuto with gpuCosts := badFakeGpus } ||
     c5Impl.certifyAutoTune { posAuto with simTimeMs := 10 } ||
     Wrela.Impl.Opt.AutoTune.verifyTapeEquivalence27 Wrela.Impl.Ir.Rvsdg.defaultSpatialFluxV2Words miscompCand then
    return .error "FAIL mutant-kill E3-C5 witness_reject_autotune_unverified_rewrite: unverified/miscompiling autotune SURVIVED!"
  killed := killed + 1
  pure (.ok (killed, posOk))

private inductive MutantJob where
  | wrelaKill (name subcmd src : String)
  | wrelaPass (name subcmd src : String)
  | coreVerifyKill (name src : String)
  | coreLowerKillAfterVerify (name src : String)
  | gameWorldKill (name subcmd src : String)
  | auditKill (modName src : String)
  deriving Inhabited

/-- Automated Mutant-Kill Self-Test (`w check --mutants`, run inside `w gate`!):
    Runs all ~70 isolated `wrela` / `lean` / `wrela-audit` mutant & positive-control checks
    concurrently across an 8-worker pool while keeping shared-file mutations (`web/*`) serialized,
    proving every critical verifier ACTUALLY FAILS on planted faults! -/
def cmdMutantCheck : IO UInt32 := do
  let cwd ← IO.currentDir
  let wrelaBin := (cwd / ".lake" / "build" / "bin" / "wrela").toString
  let auditBin := (cwd / ".lake" / "build" / "bin" / "wrela-audit").toString
  let wBin := (cwd / ".lake" / "build" / "bin" / "w").toString
  let mutDir := cwd / ".wrela-cache" / "mutant-kill"
  let _ ← runCmd "/bin/rm" #["-rf", mutDir.toString]
  IO.FS.createDirAll mutDir
  let gameMutDir := mutDir / "game" / "world"
  IO.FS.createDirAll gameMutDir
  let runWrelaFile (fp : System.FilePath) (subcmd src : String) : IO (UInt32 × String × String) := do
    IO.FS.writeFile fp src
    let res ← runCmd wrelaBin #[subcmd, fp.toString]
    let _ ← runCmd "/bin/rm" #["-f", fp.toString]
    pure res
  let jobs : Array MutantJob := #[
    -- 1-6. Core `prove` / `test` / `#replay` mutants + positive controls
    .wrelaPass "ensures_result_ok" "prove"
      "pub fn ok(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x }\n",
    .wrelaKill "ensures_ret_neg" "prove"
      "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return -999 }\n",
    .wrelaKill "decreases_const_rec" "prove"
      "pub fn inf(x: i64) -> i64 decreases 1 { inf(x) }\n",
    .wrelaKill "prove_literal_only" "prove"
      "prove triv { 3 < 12 }\n",
    .wrelaKill "prove_false_spec_law" "prove"
      "spec law bad_target_law { forall x: i64 requires 0 <= x, x <= 10 => x <= 5 }\n",
    .wrelaKill "test_unparseable" "test"
      "@test\nfn bad_syn() { let x = ; }\n",
    .wrelaKill "test_false_local" "test"
      "@test\nfn bad_local() { let x = 2; assert(x > 5) }\n",
    .wrelaKill "replay_false" "test"
      "#replay\n@test\npub fn bad_replay() -> bool { false }\n",
    -- 7-8. `game/world/` layer & raw SDF mutants
    .gameWorldKill "bad_gpu" "build" "use {std::gpu}\npub fn x() -> i64 { 0 }\n",
    .gameWorldKill "bad_sdf" "build" "pub fn x() -> f32 { box_distance (0) }\n",
    -- 12-16. `wrela-audit` negative mutants
    .auditKill "MutExtern" "@[extern \"c_bad_mutant\"] def badExtMut : Unit → Unit := fun _ => ()\n",
    .auditKill "MutCsimp" "@[csimp] theorem badCsimpMut : @Nat.add = @Nat.add := rfl\n",
    .auditKill "MutImplBy" "def badImplTargetMut : Nat := 1\n@[implemented_by badImplTargetMut] def badImplSrcMut : Nat := 0\n",
    .auditKill "MutMultiMatch" "import Wrela.Spec.Epoch2.FluxV2Isa\ndef badMultiMut (a b : Wrela.Spec.Epoch2.FluxV2Isa.FluxV2Op) : Nat := match a, b with | .add4, .sub4 => 1 | _, _ => 0\n",
    .auditKill "MutNamedCatchAll" "import Wrela.Spec.Genesis\ndef badNamed (law : Wrela.Spec.Genesis.GenesisLawId) (n : Nat) : Nat := match law, n with | .sandboxContained, 0 => 0 | .sandboxContained, 1 => 1 | .sandboxContained, 2 => 2 | .sandboxContained, 3 => 3 | .sandboxContained, 4 => 4 | .sandboxContained, 5 => 5 | .sandboxContained, 6 => 6 | other, _ => 99\n",
    -- 19-26. P0-1 / P1-2 / P1-3 contract & termination mutants
    .wrelaKill "p0_eq_bool_unsound" "prove" "prove bad_eq { (a && b && c && d) ==> (a == b) }\n",
    .wrelaPass "ensures_implicit_ok" "prove" "pub fn ok_imp(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { x }\n",
    .wrelaKill "ensures_implicit_ret" "prove" "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { -999 }\n",
    .wrelaPass "ensures_multi_ok" "prove" "pub fn ok_m(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x == 999 { return x } return x }\n",
    .wrelaKill "ensures_multi_ret" "prove" "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x == 999 { return x } return -999 }\n",
    .wrelaKill "ensures_ifelse_tail_neg" "prove" "pub fn evil(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x >= 0 { -999 } else { -999 } }\n",
    .wrelaKill "ensures_unparseable_ret" "prove" "pub fn evil2(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x * x - 999 }\n",
    .wrelaPass "loop_true_inv_ok" "prove" "pub fn ok_l() decreases 1 { for i in 0..1000 invariant 0 <= i { } }\n",
    .wrelaKill "loop_false_inv" "prove" "pub fn bad() decreases 1 { for i in 0..1000 invariant 1 > 2 { } }\n",
    .wrelaKill "decreases_unchanged" "prove" "pub fn inf(x: i64) -> i64 decreases x { inf(x) }\n",
    .wrelaKill "decreases_const_ident" "prove" "const K: i64 = 1\npub fn inf(x: i64) -> i64 decreases K { inf(x) }\n",
    .wrelaKill "decreases_multi_arg" "prove" "pub fn inf(x: i64, y: i64) -> i64 decreases x { inf(x, y) }\n",
    .wrelaKill "decreases_increasing" "prove" "pub fn inf(x: i64) -> i64 decreases x { inf(x + 1) }\n",
    .wrelaKill "decreases_mutual_unchanged" "prove" "pub fn a(x: i64) -> i64 decreases x { b(x) }\npub fn b(x: i64) -> i64 decreases x { a(x) }\n",
    -- 27-33. P1-3 `@test` / `#replay` mutants
    .wrelaKill "test_var_false" "test" "@test\nfn bad_var() { var x = 2; assert(x > 5) }\n",
    .wrelaKill "test_float_false" "test" "@test\nfn bad_flt() { assert(1.0 > 2.0) }\n",
    .wrelaKill "test_float_compound_false" "test" "@test\nfn bad_flt2() { assert(1.0 + 1.0 > 5.0) }\n",
    .wrelaKill "test_float_sci_false" "test" "@test\nfn bad_flt3() { assert(1.0e5 < 2.0) }\n",
    .wrelaKill "test_bare_false" "test" "@test\nfn bad_bool() -> bool { false }\n",
    .wrelaKill "test_ret_expr_false" "test" "@test\nfn bad_ret() -> bool { return 1 == 2 }\n",
    .wrelaKill "test_match_assert_false" "test" "@test\nfn bad_m() { match 0 { _ => assert(false) } }\n",
    .wrelaKill "replay_let_false" "test" "#replay\n@test\npub fn bad_r() -> bool { let x = 0; x == 1 }\n",
    -- 39-45. Stage A Certified WrelaCore Lexer/Parser positive + 7 negative mutants
    .wrelaPass "core_pos" "core-parse" "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 ensures result >= 0 { let y = x + 1; return y; }\n",
    .wrelaKill "core_illegal_char" "core-parse" "pub fn f() -> i64 { return @1; }\n",
    .wrelaKill "core_unclosed_comment" "core-parse" "/* unclosed comment\n",
    .wrelaKill "core_glued_int_ident" "core-parse" "pub fn f(x: i64) -> i64 ensures 0ensures { return x; }\n",
    .wrelaKill "core_missing_rbrace" "core-parse" "pub fn f(x: i64) -> i64 { return x;\n",
    .wrelaKill "core_dangling_op" "core-parse" "pub fn f(x: i64) -> i64 { return 1 + ; }\n",
    .wrelaKill "core_empty_parens" "core-parse" "pub fn f(x: i64) -> i64 { return (); }\n",
    .wrelaKill "core_trailing_garbage" "core-parse" "pub fn f(x: i64) -> i64 { return x; } let z = 1;\n",
    -- 46-59. Stage B Verified CoreSemantics Verifier: 5 positive controls + 14 negative semantic mutants
    .wrelaPass "core_verify_pos_clamp" "core-verify" "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 && x <= 1000000 ensures result >= 0 { let y = x + 1; return y; }\n",
    .wrelaPass "core_verify_pos_while" "core-verify" "pub fn loop_k(n: i64) -> i64 requires 0 <= n && n <= 100 ensures result == 0 { while (n > 0) invariant n >= 0 { n = n - 1; } return n; }\n",
    .wrelaPass "core_verify_pos_rec" "core-verify" "pub fn countdown_k(x: i64) -> i64 requires 0 <= x && x <= 100 ensures result == 0 decreases x { if (x == 0) { return 0; } else { return countdown_k(x - 1); } }\n",
    .wrelaPass "core_verify_pos_short_circuit" "core-verify" "pub fn safe_div(b: i64) -> i64 requires b > 0 && 10 / b > 0 ensures result >= 0 { return 10 / b; }\n",
    .wrelaPass "core_verify_pos_field_fiber" "core-verify" "field fn f(x: i64) -> i64 { return x; }\nfiber fn r(x: i64) -> i64 { return f(x); }\n",
    .coreVerifyKill "core_verify_bad_ensures" "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n",
    .coreVerifyKill "core_verify_div_zero" "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return 10 / x; }\n",
    .coreVerifyKill "core_verify_trap_requires" "pub fn f(x: i64) -> i64 requires 10 / x > 0 ensures result >= 0 { return 1; }\n",
    .coreVerifyKill "core_verify_false_invariant" "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n > 0 { n = n - 1; } return n; }\n",
    .coreVerifyKill "core_verify_bad_callee_req" "pub fn g(y: i64) -> i64 requires y > 0 { return y; }\npub fn f(x: i64) -> i64 { return g(0); }\n",
    .coreVerifyKill "core_verify_i64_overflow" "pub fn f(x: i64) -> i64 { return x + 1; }\n",
    .coreVerifyKill "core_verify_trap_decreases" "pub fn f(x: i64) -> i64 requires x >= 0 decreases 10 / x { return 0; }\n",
    .coreVerifyKill "core_verify_nonterm_rec" "pub fn f(x: i64) -> i64 requires x >= 0 decreases x { if (x == 0) { return 0; } else { return f(x); } }\n",
    .coreVerifyKill "core_verify_nonterm_while" "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n >= 0 { n = n; } return n; }\n",
    .coreVerifyKill "core_verify_fiber_cycle" "fiber fn a(x: i64) -> i64 decreases x { return a(x - 1); }\n",
    .coreVerifyKill "core_verify_int64min_div_neg1" "pub fn f(x: i64) -> i64 { return x / (-1); }\n",
    .coreVerifyKill "core_verify_neg_decreases" "pub fn f(x: i64) -> i64 decreases x { return 0; }\n",
    .coreVerifyKill "core_verify_shadowed_loop_var" "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n >= 0 { let n = n - 1; } return n; }\n",
    .coreVerifyKill "core_verify_field_calls_fiber" "fiber fn g(x: i64) -> i64 { return x; }\nfield fn f(x: i64) -> i64 { return g(x); }\n",
    -- 60-65. Stage C Verified Lowering Refinement (`core-lower`): 4 positive + 6 negative mutants
    .wrelaPass "core_lower_pos_clamp" "core-lower" "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 && x <= 1000000 ensures result >= 0 { let y = x + 1; return y; }\n",
    .wrelaPass "core_lower_pos_while" "core-lower" "pub fn loop_k(n: i64) -> i64 requires 0 <= n && n <= 100 ensures result == 0 { while (n > 0) invariant n >= 0 { n = n - 1; } return n; }\n",
    .wrelaPass "core_lower_pos_branch" "core-lower" "pub fn branch_ok(x: i64) -> i64 requires 0 <= x && x <= 1000000 { if (x > 5) { return x - 5; } else { return x + 5; } }\n",
    .wrelaPass "core_lower_pos_bool" "core-lower" "pub fn bool_ok(a: bool, b: bool) -> bool { let c = (a && !b) || (a == b); return c; }\n",
    .wrelaPass "core_lower_pos_shadow_param" "core-lower" "pub fn shadow_param(x: i64) -> i64 requires x >= 0 && x <= 10 ensures result >= 0 && result <= 10 { if (x >= 0) { let x = 99; } else { let y = 0; } return x; }\n",
    .wrelaPass "core_lower_pos_branch_diff_ty" "core-lower" "pub fn branch_diff_ty(b: bool) -> i64 { if (b) { let t = 1; return t; } else { let t = true; if (t) { return 2; } else { return 3; } } }\n",
    .wrelaPass "core_lower_bad_stageb_parses" "core-parse" "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n",
    .wrelaKill "core_lower_bad_stageb" "core-lower" "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n",
    .coreLowerKillAfterVerify "core_lower_rec_call" "pub fn countdown_k(x: i64) -> i64 requires 0 <= x && x <= 100 ensures result == 0 decreases x { if (x == 0) { return 0; } else { return countdown_k(x - 1); } }\n",
    .coreLowerKillAfterVerify "core_lower_cross_call" "field fn f(x: i64) -> i64 { return x; }\nfiber fn r(x: i64) -> i64 { return f(x); }\n",
    .coreLowerKillAfterVerify "core_lower_f32_param" "pub fn idf(x: f32) -> f32 { return x; }\n",
    .coreLowerKillAfterVerify "core_lower_oversized_body" s!"pub fn big(x: i64) -> i64 \{ {String.intercalate " " ((List.range 28).map (fun i => s!"let v{i} = 0;"))} return x; }\n",
    .coreLowerKillAfterVerify "core_lower_empty_module" "// comment-only empty module\n"
  ]
  -- Spawn bounded 8-worker pool across all ~74 independent subprocess mutant jobs!
  let nextIdx ← IO.mkRef (0 : Nat)
  let workerCount := min 8 jobs.size
  let mut workerTasks : Array (Task (Except IO.Error (Array String))) := #[]
  for _ in [:workerCount] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut wErrs : Array String := #[]
      for _ in [:jobs.size] do
        let i ← nextIdx.modifyGet fun cur => (cur, cur + 1)
        if i >= jobs.size then break
        match jobs[i]! with
        | .wrelaKill name subcmd src =>
          let (rc, _, _) ← runWrelaFile (mutDir / s!"{name}.wrela") subcmd src
          if rc == 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: mutant '{name}' ({subcmd}) SURVIVED!"
        | .wrelaPass name subcmd src =>
          let (rc, out, err) ← runWrelaFile (mutDir / s!"{name}_pos.wrela") subcmd src
          if rc != 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: positive control '{name}' ({subcmd}) unexpectedly FAILED:\n{out}\n{err}"
        | .coreVerifyKill name src =>
          let (pRc, pOut, pErr) ← runWrelaFile (mutDir / s!"{name}_p.wrela") "core-parse" src
          if pRc != 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: positive control '{name}_parses' (core-parse) unexpectedly FAILED:\n{pOut}\n{pErr}"
          else
            let (vRc, _, _) ← runWrelaFile (mutDir / s!"{name}_v.wrela") "core-verify" src
            if vRc == 0 then
              wErrs := wErrs.push s!"FAIL mutant-kill: mutant '{name}' (core-verify) SURVIVED!"
        | .coreLowerKillAfterVerify name src =>
          let (vRc, vOut, vErr) ← runWrelaFile (mutDir / s!"{name}_v.wrela") "core-verify" src
          if vRc != 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: positive control '{name}_verifies' (core-verify) unexpectedly FAILED:\n{vOut}\n{vErr}"
          else
            let (lRc, _, _) ← runWrelaFile (mutDir / s!"{name}_l.wrela") "core-lower" src
            if lRc == 0 then
              wErrs := wErrs.push s!"FAIL mutant-kill: mutant '{name}' (core-lower) SURVIVED!"
        | .gameWorldKill name subcmd src =>
          let (rc, _, _) ← runWrelaFile (gameMutDir / s!"{name}.wrela") subcmd src
          if rc == 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: game/world mutant '{name}' ({subcmd}) SURVIVED!"
        | .auditKill modName src =>
          let leanFp := mutDir / s!"{modName}.lean"
          let oleanFp := mutDir / s!"{modName}.olean"
          IO.FS.writeFile leanFp src
          let comp ← IO.Process.output {
            cmd := "lake",
            args := #["env", "lean", leanFp.toString, "-o", oleanFp.toString]
          }
          if comp.exitCode != 0 then
            wErrs := wErrs.push s!"FAIL mutant-kill: could not compile Lean mutant {modName}:\n{comp.stdout}\n{comp.stderr}"
          else
            let (aRc, _, _) ← runCmd auditBin #["--audit-mutant", modName, mutDir.toString]
            let _ ← runCmd "/bin/rm" #["-f", leanFp.toString, oleanFp.toString, oleanFp.toString ++ ".private"]
            if aRc == 0 then
              wErrs := wErrs.push s!"FAIL mutant-kill: wrela-audit mutant '{modName}' SURVIVED!"
      pure wErrs
    workerTasks := workerTasks.push t
  -- Concurrently execute fast in-memory checks (9-10, 34-36, Stage D/E) + serialized shared `web/*` mutations (11, 17-18)!
  let hugeSrc := "@test\nfn t() {}\n" ++ String.join (List.replicate 2501 "let a = 1\n")
  if countNonTestLines hugeSrc <= 2500 then
    IO.eprintln s!"FAIL mutant-kill: countNonTestLines({countNonTestLines hugeSrc}) bypassed 2500-line cap!"
    return 1
  if !hasStdGpuUse "use {std::gpu}\n" then
    IO.eprintln "FAIL mutant-kill: hasStdGpuUse missed `use {std::gpu}`!"
    return 1
  if !hasCallWithOptionalSpace "fn x() { box_distance (0) }" "box_distance" then
    IO.eprintln "FAIL mutant-kill: hasCallWithOptionalSpace missed `box_distance (`!"
    return 1
  let lineCommentInsideTest := "@test\nfn t() {\n// {\n}\n" ++ String.join (List.replicate 2501 "let a = 1\n")
  if countNonTestLines lineCommentInsideTest true <= 2500 then
    IO.eprintln s!"FAIL mutant-kill: countNonTestLines line-comment brace bypass SURVIVED ({countNonTestLines lineCommentInsideTest true})!"
    return 1
  let blockCommentInsideTest := "@test\n/* { */\nfn t() {}\n" ++ String.join (List.replicate 2501 "let a = 1\n")
  if countNonTestLines blockCommentInsideTest true <= 2500 then
    IO.eprintln s!"FAIL mutant-kill: countNonTestLines block-comment brace bypass SURVIVED ({countNonTestLines blockCommentInsideTest true})!"
    return 1
  let leanCommentBypass := "/-\n@test\n-/\n" ++ String.join (List.replicate 2501 "def x := 1\n")
  if countNonTestLines leanCommentBypass false <= 2500 then
    IO.eprintln s!"FAIL mutant-kill: countNonTestLines .lean @test bypass SURVIVED!"
    return 1
  if !hasStdGpuUse "use std::{\n  gpu\n}\n" then
    IO.eprintln "FAIL mutant-kill: multi-line `use std::{ gpu }` bypass SURVIVED!"
    return 1
  -- Serialized shared-file mutations on `web/deck_visbuf.wgsl`, `web/deck.wasm`, `web/host.gen.js`
  let origVisbuf ← IO.FS.readFile "web/deck_visbuf.wgsl"
  let brokenVisbuf := origVisbuf.replace "fn vs_vis_box" "fn vs_broken_mutant"
  let wgslKilled ←
    try
      IO.FS.writeFile "web/deck_visbuf.wgsl" brokenVisbuf
      let rc ← runChromiumCheck 21 0 none false none
      pure (rc != 0)
    finally
      IO.FS.writeFile "web/deck_visbuf.wgsl" origVisbuf
  if !wgslKilled then
    IO.eprintln "FAIL mutant-kill: broken WGSL entrypoint SURVIVED `w web --check`!"
    return 1
  let deckBak := mutDir / "deck.wasm.bak"
  let deckBytesFs ← IO.FS.readBinFile "web/deck.wasm"
  IO.FS.writeBinFile deckBak deckBytesFs
  let deckMissingKilled ←
    try
      let _ ← runCmd "/bin/rm" #["-f", "web/deck.wasm"]
      let (rc, _, _) ← runCmd wBin #["check", "--stage12-only"]
      pure (rc != 0)
    finally
      IO.FS.writeBinFile "web/deck.wasm" deckBytesFs
  if !deckMissingKilled then
    IO.eprintln "FAIL mutant-kill: missing web/deck.wasm SURVIVED `w check`!"
    return 1
  let hostSrc ← IO.FS.readFile "web/host.gen.js"
  let hostMissingKilled ←
    try
      let _ ← runCmd "/bin/rm" #["-f", "web/host.gen.js"]
      let (rc, _, _) ← runCmd wBin #["check", "--stage12-only"]
      pure (rc != 0)
    finally
      IO.FS.writeFile "web/host.gen.js" hostSrc
  if !hostMissingKilled then
    IO.eprintln "FAIL mutant-kill: missing web/host.gen.js SURVIVED `w check`!"
    return 1
  let (e2eKilled, e2ePos) ←
    match ← runEpoch2MutantGate wrelaBin mutDir with
    | .error e =>
      IO.eprintln e
      let _ ← runCmd "/bin/rm" #["-rf", mutDir.toString]
      return 1
    | .ok p => pure p
  -- Join all 8 parallel mutant-kill workers
  let mut workerFailed := false
  for t in workerTasks do
    match ← IO.wait t with
    | .error e =>
      IO.eprintln s!"FAIL mutant-kill worker error: {e}"
      workerFailed := true
    | .ok wErrs =>
      for err in wErrs do
        IO.eprintln err
        workerFailed := true
  let _ ← runCmd "/bin/rm" #["-rf", mutDir.toString]
  if workerFailed then return 1
  let jobKills := jobs.foldl (fun a j => match j with | .wrelaPass _ _ _ => a | _ => a + 1) 0
  let jobPos := jobs.foldl (fun a j => match j with | .wrelaPass _ _ _ | .coreVerifyKill _ _ | .coreLowerKillAfterVerify _ _ => a + 1 | _ => a) 0
  let totalKilled := jobKills + 10 + e2eKilled
  let totalPos := jobPos + e2ePos
  IO.println s!"PASS mutant-kill: {totalKilled}/{totalKilled} negative mutants killed (incl. 13/13 Epoch 2 Sec 7.2) + {totalPos}/{totalPos} positive controls PASS"
  pure 0

/-- `w test [pkg ...]`: runs `layers` + pure-`.wrela` CPU `test` & `prove` with zero GPU use. -/
def cmdTest (pkgs : List String) : IO UInt32 := do
  let lr ← cmdLayers
  if lr != 0 then return lr
  let targets := if pkgs.isEmpty then #["lib", "game"] else pkgs.toArray
  let (tCode, tOut, tErr) ← runCmd ".lake/build/bin/wrela" (#["test"] ++ targets)
  if tCode != 0 then
    IO.eprintln s!"FAIL w test:\n{tOut}\n{tErr}"
    return 1
  IO.println tOut.trimAscii.toString
  let (pCode, pOut, pErr) ← runCmd ".lake/build/bin/wrela" (#["prove"] ++ targets)
  if pCode != 0 then
    IO.eprintln s!"FAIL w test prove:\n{pOut}\n{pErr}"
    return 1
  IO.println pOut.trimAscii.toString
  IO.println "PASS w test (zero GPU)"
  pure 0

/-- `w soak`: runs 100,000-bundle differential check (`deck-oracle`) concurrently with a
    single-boot multi-scene headless Chromium WebGPU soak (`SCENE 21` + `SCENE 22` + golden `PSNR >= 42 dB`). -/
def cmdSoak : IO UInt32 := do
  let oracleTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/deck-oracle" #["--diff-100k"])
  let browserRc ← runBatchedCheckBrowserSuite true
  if browserRc != 0 then return browserRc
  match ← IO.wait oracleTask with
  | .error e =>
    IO.eprintln s!"FAIL soak deck-oracle task: {e}"
    return 1
  | .ok (oCode, oOut, oErr) =>
    if oCode != 0 then
      IO.eprintln s!"FAIL soak deck-oracle:\n{oOut}\n{oErr}"
      return 1
    IO.println oOut.trimAscii.toString
  IO.println "PASS w soak: 100000 differential checks + SCENE 21/22 Chromium WebGPU + golden PSNR >= 42 dB OK"
  pure 0

/-- `w status`: reports stage, git state, cache size, Chromium/tool availability, and daemon status. -/
def cmdStatusFull (stage : Nat) : IO UInt32 := do
  let (_, branch, _) ← runCmd "git" #["rev-parse", "--abbrev-ref", "HEAD"]
  let (_, head, _) ← runCmd "git" #["rev-parse", "--short", "HEAD"]
  let chrome? ← findChromiumBin
  let chromeStr := chrome?.getD "not-found"
  let (_, duOut, _) ← runCmd "du" #["-sh", ".wrela-cache"]
  let cacheStr := if duOut.trimAscii.toString.isEmpty then "0B" else (duOut.trimAscii.toString.splitOn "\t").headD "0B"
  let daemonLive ← do
    try
      let c ← TCP.Socket.Client.mk
      let _ ← (c.connect (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 47921 })).block
      let _ ← c.shutdown.block
      pure true
    catch _ => pure false
  IO.println s!"wrela-lean status: stage={stage} branch={branch.trimAscii} head={head.trimAscii} daemon={if daemonLive then "running" else "stopped"} cache={cacheStr} chrome={chromeStr}"
  pure 0

/-- `w trim`: trims ephemeral scratch artifacts in `.wrela-cache/` while preserving `nanoda` cache. -/
def cmdTrim : IO UInt32 := do
  let targets := #[".wrela-cache/clip_frames", ".wrela-cache/zero-lean-smoke", ".wrela-cache/deck.opt.wasm", ".wrela-cache/deck.opt.wasm.br"]
  for t in targets do
    let _ ← runCmd "/bin/rm" #["-rf", t]
  IO.println "PASS trim: cleared ephemeral scratch files in .wrela-cache/ (preserved nanoda cache)"
  pure 0

/-- `w prune`: removes all `.wrela-cache/` artifacts cleanly (restoring disk usage to 0 B). -/
def cmdPrune : IO UInt32 := do
  let _ ← runCmd "/bin/rm" #["-rf", ".wrela-cache"]
  IO.println "PASS prune: cleared .wrela-cache/"
  pure 0

/-- `w stop`: cleanly shuts down any running background `wrela-daemon` on `127.0.0.1:47921`. -/
def cmdStop : IO UInt32 := do
  try
    let c ← TCP.Socket.Client.mk
    let _ ← (c.connect (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 47921 })).block
    let _ ← (c.send "STOP\n".toUTF8).block
    let _ ← c.shutdown.block
    IO.println "PASS stop: stopped background wrela-daemon"
    pure 0
  catch _ =>
    IO.println "PASS stop: no background wrela-daemon running"
    pure 0

end Wrela.Impl.Cli.LayersAndGate
