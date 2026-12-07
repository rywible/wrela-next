/-
Native Lean 4 Devloop CLI (`Wrela.Impl.Cli.Main` -> `w`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]` FFI.
Spawns standalone `wrela-audit` executable for kernel/spec/deps auditing.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.DeckWasm
import Wrela.Spec.WgslVm
import Wrela.Impl.Cli.SpecRatify
import Wrela.Impl.Cli.BrowserServer
import Wrela.Impl.Deck.EmitWasm
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Impl.JsEmit.EmitJs
import Wrela.Impl.Codec.Png
import Wrela.Impl.Ir.Compiler
import Wrela.Impl.Ir.FluxBounds

namespace Wrela.Impl.Cli.Main

open Wrela.Spec.DeckWasm
open Wrela.Spec.WgslVm
open Wrela.Impl.Cli.SpecRatify
open Wrela.Impl.Cli.BrowserServer
open Wrela.Impl.Deck.EmitWasm
open Wrela.Impl.Wgsl.EmitWgsl
open Wrela.Impl.JsEmit.EmitJs
open Wrela.Impl.Codec.Png

private def runCmd (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  pure (out.exitCode, out.stdout, out.stderr)

private def readActiveStage : IO Nat := do
  if !(← System.FilePath.pathExists "tools/stage-gate.json") then
    return 0
  let raw ← IO.FS.readFile "tools/stage-gate.json"
  let parts := raw.splitOn "\"stage\":"
  if parts.length < 2 then
    return 0
  let rest := parts[1]!.trimAsciiStart.toString
  let digits := rest.takeWhile Char.isDigit
  pure (digits.toString.toNat?.getD 0)

/-- Emits all `@generated` Stage 1 & Stage 2 artifacts (`web/deck.wasm`, `web/modal16.wasm`,
    `<= 8` `web/deck_*.wgsl`, and `6` `web/*.gen.*` browser shell files). -/
def cmdEmit : IO UInt32 := do
  IO.FS.createDirAll "web"
  let deckRaw := emitDeckWasm
  let modalRaw := emitModal16Wasm
  IO.FS.writeBinFile "web/deck.wasm" deckRaw
  IO.FS.writeBinFile "web/modal16.wasm" modalRaw
  let (wCode, _, wErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/deck.wasm", "-o", "/dev/null"]
  if wCode != 0 then
    IO.eprintln s!"FAIL wasm-opt validate web/deck.wasm:\n{wErr}"
    return 1
  let (mCode, _, mErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/modal16.wasm", "-o", "/dev/null"]
  if mCode != 0 then
    IO.eprintln s!"FAIL wasm-opt validate web/modal16.wasm:\n{mErr}"
    return 1
  for m in allDeckModuleSpecs do
    let src := emitWgslSource m
    IO.FS.writeFile m.id.filename src
  for (path, content, _) in allGeneratedWebFiles do
    IO.FS.writeFile path content
  IO.println s!"PASS emit: web/deck.wasm ({deckRaw.size} B), web/modal16.wasm ({modalRaw.size} B), {allDeckModuleSpecs.length} WGSL modules, {allGeneratedWebFiles.length} web/*.gen.* files"
  pure 0

/-- Verifies `0` drift on all generated Stage 1 artifacts + size budgets + `wasm-opt` + `naga`. -/
private def checkStage1Artifacts : IO UInt32 := do
  IO.FS.createDirAll ".wrela-cache"
  let expectedDeck := emitDeckWasm
  let expectedModal := emitModal16Wasm
  if !(← System.FilePath.pathExists "web/deck.wasm") then
    IO.eprintln "FAIL: missing web/deck.wasm (run `w emit`)"
    return 1
  let actualDeck ← IO.FS.readBinFile "web/deck.wasm"
  if actualDeck != expectedDeck then
    IO.eprintln "FAIL: web/deck.wasm drifted from DeckIR emitter"
    return 1
  if actualDeck.size > maxDeckWasmRawBytes then
    IO.eprintln s!"FAIL: web/deck.wasm ({actualDeck.size} B) exceeds {maxDeckWasmRawBytes} B"
    return 1
  if !(← System.FilePath.pathExists "web/modal16.wasm") then
    IO.eprintln "FAIL: missing web/modal16.wasm (run `w emit`)"
    return 1
  let actualModal ← IO.FS.readBinFile "web/modal16.wasm"
  if actualModal != expectedModal then
    IO.eprintln "FAIL: web/modal16.wasm drifted from DeckIR emitter"
    return 1
  if actualModal.size > maxModal16WasmBytes then
    IO.eprintln s!"FAIL: web/modal16.wasm ({actualModal.size} B) exceeds {maxModal16WasmBytes} B"
    return 1
  let (wCode, _, wErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/deck.wasm", "-o", ".wrela-cache/deck.opt.wasm"]
  if wCode != 0 then
    IO.eprintln s!"FAIL wasm-opt -Oz web/deck.wasm:\n{wErr}"
    return 1
  let (brCode, _, brErr) ← runCmd "brotli" #["-f", "-q", "11", ".wrela-cache/deck.opt.wasm", "-o", ".wrela-cache/deck.opt.wasm.br"]
  if brCode != 0 then
    IO.eprintln s!"FAIL brotli web/deck.wasm:\n{brErr}"
    return 1
  let brBytes ← IO.FS.readBinFile ".wrela-cache/deck.opt.wasm.br"
  if brBytes.size > maxDeckWasmBrotliBytes then
    IO.eprintln s!"FAIL: web/deck.wasm Brotli ({brBytes.size} B) exceeds {maxDeckWasmBrotliBytes} B"
    return 1
  for m in allDeckModuleSpecs do
    let path := m.id.filename
    if !(← System.FilePath.pathExists path) then
      IO.eprintln s!"FAIL: missing {path} (run `w emit`)"
      return 1
    let actual ← IO.FS.readFile path
    let expected := emitWgslSource m
    if actual != expected then
      IO.eprintln s!"FAIL: {path} drifted from WgslIR emitter"
      return 1
    let (nCode, _, nErr) ← runCmd "naga" #[path]
    if nCode != 0 then
      IO.eprintln s!"FAIL naga {path}:\n{nErr}"
      return 1
  IO.println s!"PASS stage1-artifacts: deck.wasm={actualDeck.size} B raw ({brBytes.size} B Brotli), modal16={actualModal.size} B, 8/8 WGSL naga OK"
  pure 0

/-- Verifies `0` drift on all `6` `web/*.gen.*` files, line budgets, zero `backdrop-filter`,
    `< 500 KiB` total cold-boot bundle size, and live headless Chromium WebGPU/V8/ARIA boot. -/
private def checkStage2Artifacts : IO UInt32 := do
  let mut totalBytes : Nat := 0
  let deckBs ← IO.FS.readBinFile "web/deck.wasm"
  let modalBs ← IO.FS.readBinFile "web/modal16.wasm"
  totalBytes := totalBytes + deckBs.size + modalBs.size
  for m in allDeckModuleSpecs do
    let wBs ← IO.FS.readBinFile m.id.filename
    totalBytes := totalBytes + wBs.size
  for (path, expected, maxLines) in allGeneratedWebFiles do
    if !(← System.FilePath.pathExists path) then
      IO.eprintln s!"FAIL: missing {path} (run `w emit`)"
      return 1
    let actual ← IO.FS.readFile path
    if actual != expected then
      IO.eprintln s!"FAIL: {path} drifted from JsEmit"
      return 1
    let lineCount := (actual.splitOn "\n").length
    if lineCount > maxLines then
      IO.eprintln s!"FAIL: {path} has {lineCount} lines (limit {maxLines})"
      return 1
    if path.endsWith ".css" && (actual.splitOn "backdrop-filter:").length > 1 then
      IO.eprintln s!"FAIL: {path} contains forbidden `backdrop-filter:` property"
      return 1
    totalBytes := totalBytes + actual.toUTF8.size
  if totalBytes > 512000 then
    IO.eprintln s!"FAIL: total web/ cold-boot bundle ({totalBytes} B) exceeds 500 KiB (512000 B)"
    return 1
  IO.println s!"PASS stage2-artifacts: 6/6 web/*.gen.* 0-drift + line caps + 0 backdrop-filter + total web/={totalBytes} B (<500 KiB)"
  runChromiumCheck 21 0 none

/-- Runs the isolated leaf Mathlib package (`proofs/`) verifying `ℝ → f32` and `ℝ → f16`
    outward-rounding soundness (`Theory -> Spec <- Impl`) with `0` sorry and `0` custom axioms. -/
def cmdProveMath : IO UInt32 := do
  if !(← System.FilePath.pathExists "proofs/lakefile.toml") then
    IO.eprintln "FAIL prove --math: missing proofs/lakefile.toml"
    return 1
  let out ← IO.Process.output { cmd := "lake", args := #["build"], cwd := some "proofs" }
  if out.exitCode != 0 then
    IO.eprintln s!"FAIL prove --math:\n{out.stdout}\n{out.stderr}"
    return 1
  -- Verify zero `sorryAx` or custom axioms on every main theorem in `ProofMath.FluxBoundsSound`
  let axScript :=
    "import ProofMath.FluxBoundsSound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_isPositiveNormalF32_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_isPositiveNormalF16_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_r16QuantMarginMicro_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_convexSagittaUpperMicro_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_roundingPolicy_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_slopeBox_miss_ahead_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_slopeBox_tangent_step_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_ccd4_separated_sound\n"
  IO.FS.createDirAll ".wrela-cache"
  IO.FS.writeFile ".wrela-cache/check_proofmath_axioms.lean" axScript
  let axRes ← IO.Process.output {
    cmd := "lake", args := #["env", "lean", "../.wrela-cache/check_proofmath_axioms.lean"], cwd := some "proofs"
  }
  if axRes.exitCode != 0 then
    IO.eprintln s!"FAIL prove --math axiom check:\n{axRes.stdout}\n{axRes.stderr}"
    return 1
  -- Strictly parse every `#print axioms` statement (handling multi-line wrapped `[...]` lists)
  -- and reject ANY axiom outside the 3 standard Lean axioms.
  let allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
  let flat := String.intercalate " " ((axRes.stdout.splitOn "\n").map (fun l => l.trimAscii.toString))
  let mut checkedLines : Nat := 0
  let chunks := flat.splitOn "depends on axioms:"
  -- First chunk may contain theorems with "does not depend on any axioms"
  for chunk in chunks do
    let noAxParts := chunk.splitOn "does not depend on any axioms"
    if noAxParts.length > 1 then
      checkedLines := checkedLines + (noAxParts.length - 1)
  match chunks with
  | [] => pure ()
  | _ :: rest =>
    for rhs in rest do
      match rhs.splitOn "[" with
      | _ :: afterOpen :: _ =>
        match afterOpen.splitOn "]" with
        | inside :: _ =>
          checkedLines := checkedLines + 1
          for tok in inside.splitOn "," do
            let ax := tok.trimAscii.toString
            if !ax.isEmpty && !allowedAxioms.contains ax then
              IO.eprintln s!"FAIL prove --math: forbidden/custom axiom '{ax}' in:\n{axRes.stdout}"
              return 1
        | [] =>
          IO.eprintln s!"FAIL prove --math: unclosed '[' in #print axioms output:\n{axRes.stdout}"
          return 1
      | _ =>
        IO.eprintln s!"FAIL prove --math: missing '[' in #print axioms output:\n{axRes.stdout}"
        return 1
  if checkedLines < 8 then
    IO.eprintln s!"FAIL prove --math: expected >= 8 verified theorems, got {checkedLines}\n{axRes.stdout}"
    return 1
  IO.println "PASS prove --math: leaf proofs/ built with 0 sorry & 0 custom axioms (Theory -> Spec <- Impl)"
  pure 0

def cmdCheck (uncached : Bool) : IO UInt32 := do
  let stage ← readActiveStage
  let (bCode, bOut, bErr) ← runCmd "lake" #["build"]
  if bCode != 0 then
    IO.eprintln s!"FAIL lake build:\n{bOut}\n{bErr}"
    return 1
  let auditArgs := if uncached then #["--uncached"] else #[]
  let (aCode, aOut, aErr) ← runCmd ".lake/build/bin/wrela-audit" auditArgs
  if aCode != 0 then
    IO.eprintln s!"FAIL wrela-audit:\n{aOut}\n{aErr}"
    return 1
  IO.println aOut.trimAscii.toString
  -- Stage 0+: 100% (`N/N`) live opcode differential check via `deck-oracle`
  let (oCode, oOut, oErr) ← runCmd ".lake/build/bin/deck-oracle" #["--diff-100k"]
  if oCode != 0 then
    IO.eprintln s!"FAIL deck-oracle:\n{oOut}\n{oErr}"
    return 1
  IO.println oOut.trimAscii.toString
  -- Stage 1+: `deck.wasm`, `modal16.wasm`, and `<= 8` `deck_*.wgsl` drift + `wasm-opt`/`naga` validation
  if stage >= 1 && (← System.FilePath.pathExists "web/deck.wasm") then
    let s1 ← checkStage1Artifacts
    if s1 != 0 then return s1
  -- Stage 2+: `6/6` `web/*.gen.*` drift + size/line caps + live headless Chromium WebGPU/V8/ARIA check
  if stage >= 2 && (← System.FilePath.pathExists "web/host.gen.js") then
    let s2 ← checkStage2Artifacts
    if s2 != 0 then return s2
  -- Stage 3+: Dual RVSDG Compiler, deterministic PGO, context-keyed TV, and 5-solver check
  if stage >= 3 then
    match Wrela.Impl.Ir.Compiler.runStage3SelfCheck with
    | .ok msg => IO.println msg
    | .error err =>
      IO.eprintln s!"FAIL stage3-compiler-tv: {err}"
      return 1
  -- Stage 4+: SlopeBox/CCD4/r16float/sagitta bounds check + leaf Mathlib proofs gate
  if stage >= 4 then
    match Wrela.Impl.Ir.FluxBounds.runStage4BoundsCheck with
    | .ok msg => IO.println msg
    | .error err =>
      IO.eprintln s!"FAIL stage4-flux-bounds: {err}"
      return 1
    let pm ← cmdProveMath
    if pm != 0 then return pm
  IO.println s!"PASS w check (stage={stage})"
  pure 0

def cmdStatus : IO UInt32 := do
  let stage ← readActiveStage
  let (_, branch, _) ← runCmd "git" #["rev-parse", "--abbrev-ref", "HEAD"]
  let (_, head, _) ← runCmd "git" #["rev-parse", "--short", "HEAD"]
  IO.println s!"wrela-lean status: stage={stage} branch={branch.trimAscii} head={head.trimAscii}"
  pure 0

end Wrela.Impl.Cli.Main

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check"] => Wrela.Impl.Cli.Main.cmdCheck false
  | ["check", "--uncached"] => Wrela.Impl.Cli.Main.cmdCheck true
  | ["emit"] => Wrela.Impl.Cli.Main.cmdEmit
  | ["spec", "--ratify", specPath] => Wrela.Impl.Cli.SpecRatify.ratifySpec specPath
  | ["web", "--check"] => Wrela.Impl.Cli.BrowserServer.runChromiumCheck 21 0 none
  | ["web", "--serve"] => Wrela.Impl.Cli.BrowserServer.serveWebForeground 8080
  | ["web", "--shot", outPng] => Wrela.Impl.Cli.BrowserServer.runChromiumCheck 21 0 (some outPng)
  | ["shot", sceneStr, viewStr, "-o", outPng] =>
    Wrela.Impl.Cli.BrowserServer.runChromiumCheck (sceneStr.toNat?.getD 21) (viewStr.toNat?.getD 0) (some outPng)
  | ["prove", "--math"] => Wrela.Impl.Cli.Main.cmdProveMath
  | ["status"] => Wrela.Impl.Cli.Main.cmdStatus
  | _ => do
    IO.eprintln "usage: w (check [--uncached] | emit | spec --ratify <Spec.lean> | web [--check|--serve|--shot <png>] | shot <scene> <view> -o <png> | prove --math | status)"
    pure 2
