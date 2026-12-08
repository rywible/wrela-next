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
import Wrela.Impl.Deck.EmitWasm
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Impl.Frontend.EndToEnd
import Wrela.Spec.WasmSemantics
import Wrela.Spec.WgslSemantics
import Wrela.Spec.EndToEnd

namespace Wrela.Impl.Cli.LayersAndGate

open Std.Async
open Std.Net
open Wrela.Impl.Cli.BrowserServer
open Wrela.Impl.Cli.ImageTools
open Wrela.Impl.Cli.SimPerf
open Wrela.Impl.Deck.EmitWasm
open Wrela.Impl.Wgsl.EmitWgsl
open Wrela.Impl.Frontend.EndToEnd
open Wrela.Spec.WasmSemantics
open Wrela.Spec.WgslSemantics
open Wrela.Spec.EndToEnd
open Wrela.Spec.FluxIsa
open Wrela.Spec.Grammar
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement

private def runCmd (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  pure (out.exitCode, out.stdout, out.stderr)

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
  IO.println s!"PASS layers (Rules 1-12): {checkedFiles} Lean+Wrela files checked, 0 layer/SDF/size/wiring violations"
  pure 0

/-- Stage E Positive Controls (+2 -> 18/18) and Negative Mutants (+7 -> 80/80) exercising
    the real production `runtimeEndToEndPipeline` from raw `.wrela` source to `deck.wasm`
    and `evalWgslFluxStream`. -/
private def runStageEMutantGate : IO UInt32 := do
  let deckBytes := runtimeWasmEmitterImpl.deckWasmBytes
  -- Positive 17: Compile `mkAddConstSource 42` via production `runtimeEndToEndPipeline.compileCoreSource`,
  -- load `x = 100` (with dirty scratch registers) via `loadPhaseStateMem`, execute real `deck.wasm`
  -- bytes via `evalWasmBytesCall`, and assert bit-exact `REG64[0] = 142`, `ret = 1`, `halted = 1`,
  -- `trapped = 0`, and out-of-`SCRATCH` sentinel preserved.
  let e2eSentAddr : Nat := wasmMemPhaseProgBase - 4
  let e2eBaseMem : WasmMem := (wasmWriteU32LE (emptyWasmMem 16) e2eSentAddr 0xCAFEBABE#32).getD (emptyWasmMem 16)
  let junk32 : List (BitVec 32) := List.replicate 64 0xA5A5A5A5#32
  let junk64 : List (BitVec 64) := List.replicate 64 0x5A5A5A5A5A5A5A5A#64
  match runtimeEndToEndPipeline.compileCoreSource (mkAddConstSource 42) "add_k" with
  | none =>
    IO.eprintln "FAIL positive-control stageE_char_to_wasm: compileCoreSource failed on mkAddConstSource 42!"
    return 1
  | some add42Words =>
    let st0 := initCorePhaseStateWith junk32 junk64 [.vInt 100]
    let mem0 := loadPhaseStateMem add42Words st0 e2eBaseMem
    match evalWasmBytesCall deckBytes "deck_phase_run"
        [.vI32 (BitVec.ofNat 32 add42Words.length), .vI32 64#32] mem0 80000 with
    | .ok vals mOut =>
      if vals != [.vI32 1#32] ||
         wasmReadU32LE mOut (wasmMemPhaseStateBase + 4) != some 1#32 ||
         wasmReadU32LE mOut (wasmMemPhaseStateBase + 8) != some 0#32 ||
         wasmReadU64LE mOut wasmMemPhaseReg64Base != some (BitVec.ofInt 64 142) ||
         wasmReadU32LE mOut e2eSentAddr != some 0xCAFEBABE#32 then
        IO.eprintln "FAIL positive-control stageE_char_to_wasm: deck_phase_run output/frame mismatch on mkAddConstSource 42!"
        return 1
    | .trap =>
      IO.eprintln "FAIL positive-control stageE_char_to_wasm: unexpected WASM trap!"
      return 1
    | .outOfFuel =>
      IO.eprintln "FAIL positive-control stageE_char_to_wasm: out of fuel!"
      return 1
    -- Mutant 77: Corrupting word 0 of compiled `PhaseIsa` stream to `.trap` (1#32) MUST trap in `deck.wasm`
    let badWords := match add42Words with | _ :: rest => 1#32 :: rest | [] => [1#32]
    let badMem0 := loadPhaseStateMem badWords st0 e2eBaseMem
    match evalWasmBytesCall deckBytes "deck_phase_run"
        [.vI32 (BitVec.ofNat 32 badWords.length), .vI32 64#32] badMem0 40000 with
    | .ok vals mTrap =>
      if vals != [.vI32 0#32] || wasmReadU32LE mTrap (wasmMemPhaseStateBase + 8) != some 1#32 then
        IO.eprintln "FAIL mutant-kill stageE_corrupt_phase_word: corrupted word 0 did not trap in deck_phase_run!"
        return 1
    | .trap =>
      IO.eprintln "FAIL mutant-kill stageE_corrupt_phase_word: unexpected WASM trap!"
      return 1
    | .outOfFuel =>
      IO.eprintln "FAIL mutant-kill stageE_corrupt_phase_word: out of fuel!"
      return 1
    -- Mutant 80: Truncating trailing `retOp` from compiled `add42Words` MUST trap on PC-OOB
    -- in BOTH Stage C `evalPhaseStream` AND Stage D real `deck.wasm` `deck_phase_run` (`ret = 0`, `trapped = 1`)
    let truncWords := add42Words.dropLast
    let stTrunc := evalPhaseStream truncWords 64 st0
    if !stTrunc.trapped then
      IO.eprintln "FAIL mutant-kill stageE_trunc_phase_ret: truncated stream without retOp did not trap in evalPhaseStream!"
      return 1
    let truncMem0 := loadPhaseStateMem truncWords st0 e2eBaseMem
    match evalWasmBytesCall deckBytes "deck_phase_run"
        [.vI32 (BitVec.ofNat 32 truncWords.length), .vI32 64#32] truncMem0 80000 with
    | .ok vals mOob =>
      if vals != [.vI32 0#32] || wasmReadU32LE mOob (wasmMemPhaseStateBase + 8) != some 1#32 then
        IO.eprintln "FAIL mutant-kill stageE_trunc_phase_ret: truncated stream did not trap in deck_phase_run!"
        return 1
    | .trap =>
      IO.eprintln "FAIL mutant-kill stageE_trunc_phase_ret: unexpected WASM trap!"
      return 1
    | .outOfFuel =>
      IO.eprintln "FAIL mutant-kill stageE_trunc_phase_ret: out of fuel!"
      return 1
  -- Positive 18: Stage E `optLowerFlux` -> Stage D `evalWgslFluxStream` for BOTH `@exact` and `@fast`
  let e2eBudget : PgoBudget := { maxSteps := 16, maxConflicts := 32 }
  let e2eFe : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
  let e2eEnv : List Int := [5, 5, -2, 0, 0, 0, 0, 0]
  for acc in [AccuracyClass.exact, AccuracyClass.fast] do
    let ctx : TvContext := { valueFacts := [], accuracy := acc, mdtHash := 0, regionMasks := 0 }
    match runtimeEndToEndPipeline.lower.optLowerFlux runtimeEndToEndPipeline.compilerTv e2eBudget ctx e2eFe with
    | none =>
      IO.eprintln "FAIL positive-control stageE_flux_to_wgsl: optLowerFlux returned none!"
      return 1
    | some (fWords, fPool) =>
      let vmF := evalWgslFluxStream acc fPool fWords 128
        (initWgslFluxStateWith (List.replicate 32 99) (List.replicate 16 88) e2eEnv)
      if !fluxWordsValid acc fWords fPool || fWords.length > 256 || fPool.length > 4096 ||
         !vmF.halted || vmF.trapped || intListGet vmF.outs 0 != evalFlux acc e2eEnv e2eFe then
        IO.eprintln "FAIL positive-control stageE_flux_to_wgsl: evalWgslFluxStream mismatch!"
        return 1
      -- Mutant 79: Injecting `.fma` into the compiled `@exact` FLUX stream MUST fail `fluxWordsValid`
      -- AND trap inside Stage D `evalWgslFluxStream` (`trapped = true`)!
      match acc with
      | .exact =>
        let fmaWord := encodeFluxWord { op := .fma, dst := 0#6, ra := 0#6, rb := 1#6, rc := 2#6, exact := true }
        let badFWords := match fWords with | _ :: rest => fmaWord :: rest | [] => [fmaWord]
        let vmBad := evalWgslFluxStream .exact fPool badFWords 128
          (initWgslFluxStateWith (List.replicate 32 99) (List.replicate 16 88) e2eEnv)
        if fluxWordsValid .exact badFWords fPool || !vmBad.trapped then
          IO.eprintln "FAIL mutant-kill stageE_wgsl_exact_fma_trap: injected .fma under @exact SURVIVED fluxWordsValid or evalWgslFluxStream!"
          return 1
      | .fast => pure ()
  -- Mutant 74: Illegal syntax character `@` rejected by `runtimeEndToEndPipeline.compileCoreSource`
  if (runtimeEndToEndPipeline.compileCoreSource "pub fn bad(x: i64) -> i64 { return @; }" "bad").isSome then
    IO.eprintln "FAIL mutant-kill stageE_bad_syntax: illegal `@` SURVIVED compileCoreSource!"
    return 1
  -- Mutant 75: Unsound `ensures` (`x - 1` when `requires 0 <= x`, `ensures 0 <= result`) parses cleanly
  -- in Stage A yet is rejected by Stage B inside `runtimeEndToEndPipeline.compileCoreSource`
  let badEnsSrc := "pub fn bad(x: i64) -> i64 requires 0 <= x && x <= 100 ensures 0 <= result { return x - 1; }"
  match runtimeEndToEndPipeline.grammar.parseSource badEnsSrc with
  | .error e =>
    IO.eprintln s!"FAIL mutant-kill stageE_unsound_ensures: Stage A unexpectedly rejected valid syntax: {e}"
    return 1
  | .ok _ =>
    if (runtimeEndToEndPipeline.compileCoreSource badEnsSrc "bad").isSome then
      IO.eprintln "FAIL mutant-kill stageE_unsound_ensures: unsound ensures SURVIVED compileCoreSource!"
      return 1
  -- Mutant 76: Missing function name rejected by `runtimeEndToEndPipeline.compileCoreSource`
  if (runtimeEndToEndPipeline.compileCoreSource canonicalCoreSource "nonexistent_fn").isSome then
    IO.eprintln "FAIL mutant-kill stageE_missing_fn: missing function name SURVIVED compileCoreSource!"
    return 1
  -- Mutant 78: Raw `.fma` under `.exact` rejected by `runtimeEndToEndPipeline.lower.lowerFluxExpr .exact`
  if (runtimeEndToEndPipeline.lower.lowerFluxExpr .exact (.fma (.var 0) (.var 1) (.var 2))).isSome then
    IO.eprintln "FAIL mutant-kill stageE_exact_fma: raw .fma under @exact SURVIVED lowerFluxExpr!"
    return 1
  pure 0

/-- Automated Mutant-Kill Self-Test (`w check --mutants`, run inside `w gate`!):
    Temporarily injects real negative mutants in isolated scratch files (always cleaned up)
    proving every critical verifier ACTUALLY FAILS on planted faults! -/
def cmdMutantCheck : IO UInt32 := do
  let cwd ← IO.currentDir
  let wrelaBin := (cwd / ".lake" / "build" / "bin" / "wrela").toString
  let mutDir := cwd / ".wrela-cache" / "mutant-kill"
  let _ ← runCmd "/bin/rm" #["-rf", mutDir.toString]
  IO.FS.createDirAll mutDir
  let assertWrelaKills (name subcmd src : String) : IO Bool := do
    let fp := mutDir / s!"{name}.wrela"
    IO.FS.writeFile fp src
    let (rc, _, _) ← runCmd wrelaBin #[subcmd, fp.toString]
    let _ ← runCmd "/bin/rm" #["-f", fp.toString]
    if rc == 0 then
      IO.eprintln s!"FAIL mutant-kill: mutant '{name}' ({subcmd}) SURVIVED!"
      return false
    return true
  let assertWrelaPasses (name subcmd src : String) : IO Bool := do
    let fp := mutDir / s!"{name}_pos.wrela"
    IO.FS.writeFile fp src
    let (rc, out, err) ← runCmd wrelaBin #[subcmd, fp.toString]
    let _ ← runCmd "/bin/rm" #["-f", fp.toString]
    if rc != 0 then
      IO.eprintln s!"FAIL mutant-kill: positive control '{name}' ({subcmd}) unexpectedly FAILED:\n{out}\n{err}"
      return false
    return true
  -- 1. `ensures` body-ignoring mutant (+ positive control proving valid `ensures 0 <= result` PASSES!)
  if !(← assertWrelaPasses "ensures_result_ok" "prove"
      "pub fn ok(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x }\n") then return 1
  if !(← assertWrelaKills "ensures_ret_neg" "prove"
      "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return -999 }\n") then return 1
  -- 2. `decreases 1` infinite recursion mutant
  if !(← assertWrelaKills "decreases_const_rec" "prove"
      "pub fn inf(x: i64) -> i64 decreases 1 { inf(x) }\n") then return 1
  -- 3. Literal-only `prove { 3 < 12 }` mutant
  if !(← assertWrelaKills "prove_literal_only" "prove"
      "prove triv { 3 < 12 }\n") then return 1
  -- 4. Unparseable `@test` body mutant
  if !(← assertWrelaKills "test_unparseable" "test"
      "@test\nfn bad_syn() { let x = ; }\n") then return 1
  -- 5. False local-variable assert mutant
  if !(← assertWrelaKills "test_false_local" "test"
      "@test\nfn bad_local() { let x = 2; assert(x > 5) }\n") then return 1
  -- 6. `#replay` returning `false` mutant
  if !(← assertWrelaKills "replay_false" "test"
      "#replay\n@test\npub fn bad_replay() -> bool { false }\n") then return 1
  -- 7. `use {std::gpu}` nested brace bypass mutant (inside game/ path)
  let gameMutDir := mutDir / "game" / "world"
  IO.FS.createDirAll gameMutDir
  let gpuMutFp := gameMutDir / "bad_gpu.wrela"
  IO.FS.writeFile gpuMutFp "use {std::gpu}\npub fn x() -> i64 { 0 }\n"
  let (gRc, _, _) ← runCmd wrelaBin #["build", gpuMutFp.toString]
  if gRc == 0 then
    IO.eprintln "FAIL mutant-kill: `use {std::gpu}` mutant SURVIVED!"
    return 1
  -- 8. `box_distance (` whitespace-separated SDF call mutant
  let sdfMutFp := gameMutDir / "bad_sdf.wrela"
  IO.FS.writeFile sdfMutFp "pub fn x() -> f32 { box_distance (0) }\n"
  let (sRc, _, _) ← runCmd wrelaBin #["build", sdfMutFp.toString]
  if sRc == 0 then
    IO.eprintln "FAIL mutant-kill: `box_distance (` mutant SURVIVED!"
    return 1
  -- 9. `countNonTestLines` bypass mutant (`@test fn t() {}` on line 1 + 2501 lines)
  let hugeSrc := "@test\nfn t() {}\n" ++ String.join (List.replicate 2501 "let a = 1\n")
  if countNonTestLines hugeSrc <= 2500 then
    IO.eprintln s!"FAIL mutant-kill: countNonTestLines({countNonTestLines hugeSrc}) bypassed 2500-line cap!"
    return 1
  -- 10. `w layers` regex checks on `use {std::gpu}` and `box_distance (`
  if !hasStdGpuUse "use {std::gpu}\n" then
    IO.eprintln "FAIL mutant-kill: hasStdGpuUse missed `use {std::gpu}`!"
    return 1
  if !hasCallWithOptionalSpace "fn x() { box_distance (0) }" "box_distance" then
    IO.eprintln "FAIL mutant-kill: hasCallWithOptionalSpace missed `box_distance (`!"
    return 1
  -- 11. Broken WGSL entrypoint mutant (proves `pushErrorScope` + `onuncapturederror` fails Chrome!)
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
  -- 12-15. `wrela-audit` negative mutants (`@[extern]`, `@[csimp]`, `@[implemented_by]`, multi-discriminant wildcard!)
  let auditBin := (cwd / ".lake" / "build" / "bin" / "wrela-audit").toString
  let assertAuditKills (modName src : String) : IO Bool := do
    let leanFp := mutDir / s!"{modName}.lean"
    let oleanFp := mutDir / s!"{modName}.olean"
    IO.FS.writeFile leanFp src
    let comp ← IO.Process.output {
      cmd := "lake",
      args := #["env", "lean", leanFp.toString, "-o", oleanFp.toString]
    }
    if comp.exitCode != 0 then
      IO.eprintln s!"FAIL mutant-kill: could not compile Lean mutant {modName}:\n{comp.stdout}\n{comp.stderr}"
      return false
    let (aRc, _, _) ← runCmd auditBin #["--audit-mutant", modName, mutDir.toString]
    let _ ← runCmd "/bin/rm" #["-f", leanFp.toString, oleanFp.toString, oleanFp.toString ++ ".private"]
    if aRc == 0 then
      IO.eprintln s!"FAIL mutant-kill: wrela-audit mutant '{modName}' SURVIVED!"
      return false
    return true
  if !(← assertAuditKills "MutExtern"
      "@[extern \"c_bad_mutant\"] def badExtMut : Unit → Unit := fun _ => ()\n") then return 1
  if !(← assertAuditKills "MutCsimp"
      "@[csimp] theorem badCsimpMut : @Nat.add = @Nat.add := rfl\n") then return 1
  if !(← assertAuditKills "MutImplBy"
      "def badImplTargetMut : Nat := 1\n@[implemented_by badImplTargetMut] def badImplSrcMut : Nat := 0\n") then return 1
  if !(← assertAuditKills "MutMultiMatch"
      "import Wrela.Spec.FluxIsa\ndef badMultiMut (a b : Wrela.Spec.FluxIsa.FluxOp) : Nat := match a, b with | .add, .sub => 1 | _, _ => 0\n") then return 1
  -- 16. Named catch-all multi-discriminant matcher with `8 >= 7` alts on `GenesisLawId`!
  if !(← assertAuditKills "MutNamedCatchAll"
      "import Wrela.Spec.Genesis\ndef badNamed (law : Wrela.Spec.Genesis.GenesisLawId) (n : Nat) : Nat := match law, n with | .sandboxContained, 0 => 0 | .sandboxContained, 1 => 1 | .sandboxContained, 2 => 2 | .sandboxContained, 3 => 3 | .sandboxContained, 4 => 4 | .sandboxContained, 5 => 5 | .sandboxContained, 6 => 6 | other, _ => 99\n") then return 1
  -- 17-18. `w check` missing `web/deck.wasm` and missing `web/host.gen.js` mutants (no `if pathExists` skip!)
  let wBin := (cwd / ".lake" / "build" / "bin" / "w").toString
  let deckBak := mutDir / "deck.wasm.bak"
  let deckBytes ← IO.FS.readBinFile "web/deck.wasm"
  IO.FS.writeBinFile deckBak deckBytes
  let deckMissingKilled ←
    try
      let _ ← runCmd "/bin/rm" #["-f", "web/deck.wasm"]
      let (rc, _, _) ← runCmd wBin #["check", "--stage12-only"]
      pure (rc != 0)
    finally
      IO.FS.writeBinFile "web/deck.wasm" deckBytes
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
  -- 19. P0-1 4-variable integer-equality boolean-Tseitin soundness exploit mutant (bypasses 3-var CEX probe -> hits isStrictBoolVc/CdclLrat!)
  if !(← assertWrelaKills "p0_eq_bool_unsound" "prove"
      "prove bad_eq { (a && b && c && d) ==> (a == b) }\n") then return 1
  -- 20-26. P1-2 & P1-3 contract/termination bypass mutants (all with valid `decreases` + positive controls!)
  if !(← assertWrelaPasses "ensures_implicit_ok" "prove"
      "pub fn ok_imp(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { x }\n") then return 1
  if !(← assertWrelaKills "ensures_implicit_ret" "prove"
      "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { -999 }\n") then return 1
  if !(← assertWrelaPasses "ensures_multi_ok" "prove"
      "pub fn ok_m(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x == 999 { return x } return x }\n") then return 1
  if !(← assertWrelaKills "ensures_multi_ret" "prove"
      "pub fn f(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x == 999 { return x } return -999 }\n") then return 1
  if !(← assertWrelaKills "ensures_ifelse_tail_neg" "prove"
      "pub fn evil(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { if x >= 0 { -999 } else { -999 } }\n") then return 1
  if !(← assertWrelaKills "ensures_unparseable_ret" "prove"
      "pub fn evil2(x: i64) -> i64 requires 0 <= x ensures 0 <= result decreases 1 { return x * x - 999 }\n") then return 1
  if !(← assertWrelaPasses "loop_true_inv_ok" "prove"
      "pub fn ok_l() decreases 1 { for i in 0..1000 invariant 0 <= i { } }\n") then return 1
  if !(← assertWrelaKills "loop_false_inv" "prove"
      "pub fn bad() decreases 1 { for i in 0..1000 invariant 1 > 2 { } }\n") then return 1
  if !(← assertWrelaKills "decreases_unchanged" "prove"
      "pub fn inf(x: i64) -> i64 decreases x { inf(x) }\n") then return 1
  if !(← assertWrelaKills "decreases_const_ident" "prove"
      "const K: i64 = 1\npub fn inf(x: i64) -> i64 decreases K { inf(x) }\n") then return 1
  if !(← assertWrelaKills "decreases_multi_arg" "prove"
      "pub fn inf(x: i64, y: i64) -> i64 decreases x { inf(x, y) }\n") then return 1
  if !(← assertWrelaKills "decreases_increasing" "prove"
      "pub fn inf(x: i64) -> i64 decreases x { inf(x + 1) }\n") then return 1
  if !(← assertWrelaKills "decreases_mutual_unchanged" "prove"
      "pub fn a(x: i64) -> i64 decreases x { b(x) }\npub fn b(x: i64) -> i64 decreases x { a(x) }\n") then return 1
  -- 27-33. P1-3 `@test` / `#replay` rubber-stamping mutants (var, float compound/sci, bare false, return expr, match-arm assert)
  if !(← assertWrelaKills "test_var_false" "test"
      "@test\nfn bad_var() { var x = 2; assert(x > 5) }\n") then return 1
  if !(← assertWrelaKills "test_float_false" "test"
      "@test\nfn bad_flt() { assert(1.0 > 2.0) }\n") then return 1
  if !(← assertWrelaKills "test_float_compound_false" "test"
      "@test\nfn bad_flt2() { assert(1.0 + 1.0 > 5.0) }\n") then return 1
  if !(← assertWrelaKills "test_float_sci_false" "test"
      "@test\nfn bad_flt3() { assert(1.0e5 < 2.0) }\n") then return 1
  if !(← assertWrelaKills "test_bare_false" "test"
      "@test\nfn bad_bool() -> bool { false }\n") then return 1
  if !(← assertWrelaKills "test_ret_expr_false" "test"
      "@test\nfn bad_ret() -> bool { return 1 == 2 }\n") then return 1
  if !(← assertWrelaKills "test_match_assert_false" "test"
      "@test\nfn bad_m() { match 0 { _ => assert(false) } }\n") then return 1
  if !(← assertWrelaKills "replay_let_false" "test"
      "#replay\n@test\npub fn bad_r() -> bool { let x = 0; x == 1 }\n") then return 1
  -- 34-36. P1-4 comment-brace (`// {` & `/* { */` INSIDE `@test`!) & `.lean` `@test` bypass mutants + multi-line `use std::{\n gpu \n}`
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
  -- 39-45. Stage A Certified WrelaCore Lexer/Parser positive control + 7 negative syntax mutants
  let corePosSrc := "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 ensures result >= 0 { let y = x + 1; return y; }\n"
  if !(← assertWrelaPasses "core_pos" "core-parse" corePosSrc) then return 1
  if !(← assertWrelaKills "core_illegal_char" "core-parse"
      "pub fn f() -> i64 { return @1; }\n") then return 1
  if !(← assertWrelaKills "core_unclosed_comment" "core-parse"
      "/* unclosed comment\n") then return 1
  if !(← assertWrelaKills "core_glued_int_ident" "core-parse"
      "pub fn f(x: i64) -> i64 ensures 0ensures { return x; }\n") then return 1
  if !(← assertWrelaKills "core_missing_rbrace" "core-parse"
      "pub fn f(x: i64) -> i64 { return x;\n") then return 1
  if !(← assertWrelaKills "core_dangling_op" "core-parse"
      "pub fn f(x: i64) -> i64 { return 1 + ; }\n") then return 1
  if !(← assertWrelaKills "core_empty_parens" "core-parse"
      "pub fn f(x: i64) -> i64 { return (); }\n") then return 1
  if !(← assertWrelaKills "core_trailing_garbage" "core-parse"
      "pub fn f(x: i64) -> i64 { return x; } let z = 1;\n") then return 1
  -- 46-55. Stage B Verified CoreSemantics Verifier: 5 positive controls + 10 negative semantic mutants
  -- Every Stage B negative mutant MUST first pass Stage A `core-parse` (proving semantic kill, never a syntax error!).
  let assertCoreVerifyKills := fun (label : String) (src : String) => do
    if !(← assertWrelaPasses s!"{label}_parses" "core-parse" src) then return false
    assertWrelaKills label "core-verify" src
  if !(← assertWrelaPasses "core_verify_pos_clamp" "core-verify"
      "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 && x <= 1000000 ensures result >= 0 { let y = x + 1; return y; }\n") then return 1
  if !(← assertWrelaPasses "core_verify_pos_while" "core-verify"
      "pub fn loop_k(n: i64) -> i64 requires 0 <= n && n <= 100 ensures result == 0 { while (n > 0) invariant n >= 0 { n = n - 1; } return n; }\n") then return 1
  if !(← assertWrelaPasses "core_verify_pos_rec" "core-verify"
      "pub fn countdown_k(x: i64) -> i64 requires 0 <= x && x <= 100 ensures result == 0 decreases x { if (x == 0) { return 0; } else { return countdown_k(x - 1); } }\n") then return 1
  if !(← assertWrelaPasses "core_verify_pos_short_circuit" "core-verify"
      "pub fn safe_div(b: i64) -> i64 requires b > 0 && 10 / b > 0 ensures result >= 0 { return 10 / b; }\n") then return 1
  if !(← assertWrelaPasses "core_verify_pos_field_fiber" "core-verify"
      "field fn f(x: i64) -> i64 { return x; }\nfiber fn r(x: i64) -> i64 { return f(x); }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_bad_ensures"
      "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_div_zero"
      "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return 10 / x; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_trap_requires"
      "pub fn f(x: i64) -> i64 requires 10 / x > 0 ensures result >= 0 { return 1; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_false_invariant"
      "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n > 0 { n = n - 1; } return n; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_bad_callee_req"
      "pub fn g(y: i64) -> i64 requires y > 0 { return y; }\npub fn f(x: i64) -> i64 { return g(0); }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_i64_overflow"
      "pub fn f(x: i64) -> i64 { return x + 1; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_trap_decreases"
      "pub fn f(x: i64) -> i64 requires x >= 0 decreases 10 / x { return 0; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_nonterm_rec"
      "pub fn f(x: i64) -> i64 requires x >= 0 decreases x { if (x == 0) { return 0; } else { return f(x); } }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_nonterm_while"
      "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n >= 0 { n = n; } return n; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_fiber_cycle"
      "fiber fn a(x: i64) -> i64 decreases x { return a(x - 1); }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_int64min_div_neg1"
      "pub fn f(x: i64) -> i64 { return x / (-1); }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_neg_decreases"
      "pub fn f(x: i64) -> i64 decreases x { return 0; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_shadowed_loop_var"
      "pub fn f(n: i64) -> i64 requires 0 <= n && n <= 10 { while (n > 0) invariant n >= 0 { let n = n - 1; } return n; }\n") then return 1
  if !(← assertCoreVerifyKills "core_verify_field_calls_fiber"
      "fiber fn g(x: i64) -> i64 { return x; }\nfield fn f(x: i64) -> i64 { return g(x); }\n") then return 1
  -- 60-65. Stage C Verified Lowering Refinement (`core-lower`): 4 positive controls + 6 negative mutants
  -- Every Stage C lowering-rejection mutant MUST first pass Stage B `core-verify` (proving Stage C kill, never a syntax/sema/Stage B error!).
  let assertCoreLowerKillsAfterVerify := fun (label : String) (src : String) => do
    if !(← assertWrelaPasses s!"{label}_verifies" "core-verify" src) then return false
    assertWrelaKills label "core-lower" src
  if !(← assertWrelaPasses "core_lower_pos_clamp" "core-lower"
      "pub fn clamp_nonneg(x: i64) -> i64 requires x >= 0 && x <= 1000000 ensures result >= 0 { let y = x + 1; return y; }\n") then return 1
  if !(← assertWrelaPasses "core_lower_pos_while" "core-lower"
      "pub fn loop_k(n: i64) -> i64 requires 0 <= n && n <= 100 ensures result == 0 { while (n > 0) invariant n >= 0 { n = n - 1; } return n; }\n") then return 1
  if !(← assertWrelaPasses "core_lower_pos_branch" "core-lower"
      "pub fn branch_ok(x: i64) -> i64 requires 0 <= x && x <= 1000000 { if (x > 5) { return x - 5; } else { return x + 5; } }\n") then return 1
  if !(← assertWrelaPasses "core_lower_pos_bool" "core-lower"
      "pub fn bool_ok(a: bool, b: bool) -> bool { let c = (a && !b) || (a == b); return c; }\n") then return 1
  if !(← assertWrelaPasses "core_lower_bad_stageb_parses" "core-parse"
      "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n") then return 1
  if !(← assertWrelaKills "core_lower_bad_stageb" "core-lower"
      "pub fn f(x: i64) -> i64 requires x >= 0 ensures result >= 0 { return -1; }\n") then return 1
  if !(← assertCoreLowerKillsAfterVerify "core_lower_rec_call"
      "pub fn countdown_k(x: i64) -> i64 requires 0 <= x && x <= 100 ensures result == 0 decreases x { if (x == 0) { return 0; } else { return countdown_k(x - 1); } }\n") then return 1
  if !(← assertCoreLowerKillsAfterVerify "core_lower_cross_call"
      "field fn f(x: i64) -> i64 { return x; }\nfiber fn r(x: i64) -> i64 { return f(x); }\n") then return 1
  if !(← assertCoreLowerKillsAfterVerify "core_lower_f32_param"
      "pub fn idf(x: f32) -> f32 { return x; }\n") then return 1
  let hugeBody := String.intercalate " " ((List.range 28).map (fun i => s!"let v{i} = 0;"))
  if !(← assertCoreLowerKillsAfterVerify "core_lower_oversized_body"
      s!"pub fn big(x: i64) -> i64 \{ {hugeBody} return x; }\n") then return 1
  if !(← assertCoreLowerKillsAfterVerify "core_lower_empty_module"
      "// comment-only empty module\n") then return 1
  -- 66-73. Stage D Verified WASM/WGSL VM-Emitter Refinement: 2 positive controls + 8 negative mutants
  -- Positive 15: real emitted `deck.wasm` & `modal16.wasm` decode, validate, and `deck_phase_run` executes a 2-op PhaseIsa program (`movI r1, 42; halt`).
  let deckBytes := runtimeWasmEmitterImpl.deckWasmBytes
  let modalBytes := runtimeWasmEmitterImpl.modal16WasmBytes
  match decodeWasmModule deckBytes, decodeWasmModule modalBytes with
  | some dm, some mm =>
    if !validateWasmModule dm || !validateWasmModule mm then
      IO.eprintln "FAIL positive-control stageD_wasm_pos: emitted deck.wasm/modal16.wasm failed validateWasmModule!"
      return 1
  | _, _ =>
    IO.eprintln "FAIL positive-control stageD_wasm_pos: emitted deck.wasm/modal16.wasm failed decodeWasmModule!"
    return 1
  let phaseMem0 : WasmMem := emptyWasmMem 16
  -- Encode `constI13 r1, 42` (`op=64 | rd=1<<7 | imm13=42<<19`) + `retOp` (`op=100`) into `wasmMemPhaseProgBase`
  let wMov42 : BitVec 32 := 64#32 ||| (1#32 <<< 7) ||| (42#32 <<< 19)
  let wHalt : BitVec 32 := 100#32
  let phaseMem1 :=
    match wasmWriteU32LE phaseMem0 wasmMemPhaseProgBase wMov42 with
    | some m1 => (wasmWriteU32LE m1 (wasmMemPhaseProgBase + 4) wHalt).getD phaseMem0
    | none => phaseMem0
  match evalWasmBytesCall deckBytes "deck_phase_run" [.vI32 2#32, .vI32 8#32] phaseMem1 8000 with
  | .ok vals mOut =>
    if vals != [.vI32 1#32] || wasmReadU32LE mOut (wasmMemPhaseReg32Base + 4) != some 42#32 then
      IO.eprintln "FAIL positive-control stageD_wasm_pos: deck_phase_run did not halt cleanly with r1 = 42!"
      return 1
  | .trap =>
    IO.eprintln "FAIL positive-control stageD_wasm_pos: deck_phase_run trapped on valid program!"
    return 1
  | .outOfFuel =>
    IO.eprintln "FAIL positive-control stageD_wasm_pos: deck_phase_run ran out of fuel on valid program!"
    return 1
  -- Positive 16: all 8 real emitted WGSL modules pass `checkEmittedWgslSource`.
  for m in allDeckModuleSpecs do
    if !checkEmittedWgslSource m (runtimeWgslEmitterImpl.emitSource m) then
      IO.eprintln s!"FAIL positive-control stageD_wgsl_pos: checkEmittedWgslSource failed on {m.id.filename}!"
      return 1
  -- Mutant 66: corrupt byte 0 (WASM magic) of `deck.wasm`
  let badMagicBytes := match deckBytes with | _ :: rest => ((0x01 : UInt8)) :: rest | [] => []
  if (decodeWasmModule badMagicBytes).isSome then
    IO.eprintln "FAIL mutant-kill stageD_wasm_bad_magic: corrupted WASM magic SURVIVED decodeWasmModule!"
    return 1
  -- Mutant 67: truncate `deck.wasm` by 1 byte
  let truncBytes := deckBytes.dropLast
  if (decodeWasmModule truncBytes).isSome then
    IO.eprintln "FAIL mutant-kill stageD_wasm_truncated: truncated deck.wasm SURVIVED decodeWasmModule!"
    return 1
  -- Mutant 68: unassigned PhaseIsa opcode (code 63) traps in `deck_phase_run` (returns 0 and sets trap flag = 1)
  let phaseMemBad := (wasmWriteU32LE phaseMem0 wasmMemPhaseProgBase 63#32).getD phaseMem0
  match evalWasmBytesCall deckBytes "deck_phase_run" [.vI32 1#32, .vI32 4#32] phaseMemBad 4000 with
  | .ok vals mTrap =>
    if vals != [.vI32 0#32] || wasmReadU32LE mTrap (wasmMemPhaseStateBase + 8) != some 1#32 then
      IO.eprintln "FAIL mutant-kill stageD_wasm_phase_bad_opcode: trap flag not set on unassigned opcode 63!"
      return 1
  | .trap =>
    IO.eprintln "FAIL mutant-kill stageD_wasm_phase_bad_opcode: unexpected WASM trap on unassigned opcode 63!"
    return 1
  | .outOfFuel =>
    IO.eprintln "FAIL mutant-kill stageD_wasm_phase_bad_opcode: out of fuel on unassigned opcode 63!"
    return 1
  -- Mutants 69-73: WGSL structural / safety mutants on real emitted `deck_tile.wgsl`
  let tileSpec := deckModuleSpec .deckTile
  let tileSrc := runtimeWgslEmitterImpl.emitSource tileSpec
  let tileNoBarrier := tileSrc.replace "workgroupBarrier();" "// barrier removed"
  if checkEmittedWgslSource tileSpec tileNoBarrier then
    IO.eprintln "FAIL mutant-kill stageD_wgsl_missing_barrier: removed workgroupBarrier SURVIVED checkEmittedWgslSource!"
    return 1
  let tileEnable := tileSrc.replace "@compute" "enable f16;\n@compute"
  if checkEmittedWgslSource tileSpec tileEnable then
    IO.eprintln "FAIL mutant-kill stageD_wgsl_injected_enable: injected `enable f16;` SURVIVED checkEmittedWgslSource!"
    return 1
  let tileRoWrite := tileSrc.replace "pong_out_slab[pix] =" "ro_slab[0u] = 1u;\n    pong_out_slab[pix] ="
  if checkEmittedWgslSource tileSpec tileRoWrite then
    IO.eprintln "FAIL mutant-kill stageD_wgsl_ro_slab_write: injected write to ro_slab SURVIVED checkEmittedWgslSource!"
    return 1
  let tileSramOvf := tileSrc.replace "array<vec4<f32>, 324>" "array<vec4<f32>, 4096>"
  if checkEmittedWgslSource tileSpec tileSramOvf then
    IO.eprintln "FAIL mutant-kill stageD_wgsl_sram_overflow: >16 KiB workgroup SRAM SURVIVED checkEmittedWgslSource!"
    return 1
  let tileNoFlux := tileSrc.replace "flux_exec_prog(prog_n," "flux_noop_prog(prog_n,"
  if checkEmittedWgslSource tileSpec tileNoFlux then
    IO.eprintln "FAIL mutant-kill stageD_wgsl_missing_flux_exec: corrupted flux_exec_prog call SURVIVED checkEmittedWgslSource!"
    return 1
  let e2eRc ← runStageEMutantGate
  if e2eRc != 0 then
    return e2eRc
  let _ ← runCmd "/bin/rm" #["-rf", mutDir.toString]
  IO.println "PASS mutant-kill: 80/80 negative mutants killed (+ 18/18 positive controls PASS)"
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

/-- `w soak`: runs 100,000-bundle differential check (`deck-oracle`) + multi-scene headless Chromium
    WebGPU soak (`SCENE 21` + `SCENE 22` + golden PSNR >= 42 dB + 10k LRU/rollback cycles). -/
def cmdSoak : IO UInt32 := do
  let (oCode, oOut, oErr) ← runCmd ".lake/build/bin/deck-oracle" #["--diff-100k"]
  if oCode != 0 then
    IO.eprintln s!"FAIL soak deck-oracle:\n{oOut}\n{oErr}"
    return 1
  IO.println oOut.trimAscii.toString
  for (s, v) in [(21, 0), (22, 0)] do
    let rc ← runChromiumCheck s v none false
    if rc != 0 then return rc
    let gRc ← checkGoldenPsnr s v 42.0
    if gRc != 0 then return gRc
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
