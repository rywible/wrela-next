/-
Native Lean 4 Devloop CLI (`Wrela.Impl.Cli.Main` -> `w`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]` FFI.
Spawns standalone `wrela-audit` executable for kernel/spec/deps auditing.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.DeckWasm
import Wrela.Spec.WgslVm
import Wrela.Impl.Cli.SpecRatify
import Wrela.Impl.Deck.EmitWasm
import Wrela.Impl.Wgsl.EmitWgsl

namespace Wrela.Impl.Cli.Main

open Wrela.Spec.DeckWasm
open Wrela.Spec.WgslVm
open Wrela.Impl.Cli.SpecRatify
open Wrela.Impl.Deck.EmitWasm
open Wrela.Impl.Wgsl.EmitWgsl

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

/-- Emits all `@generated` Stage 1 artifacts (`web/deck.wasm`, `web/modal16.wasm`, and `<= 8` `web/deck_*.wgsl`). -/
def cmdEmit : IO UInt32 := do
  IO.FS.createDirAll "web"
  let deckRaw := emitDeckWasm
  let modalRaw := emitModal16Wasm
  IO.FS.writeBinFile "web/deck.wasm" deckRaw
  IO.FS.writeBinFile "web/modal16.wasm" modalRaw
  -- Validate emitted WASM with `wasm-opt` if available (strict Core WASM 2.0 + SIMD + tail-call)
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
  IO.println s!"PASS emit: web/deck.wasm ({deckRaw.size} B), web/modal16.wasm ({modalRaw.size} B), {allDeckModuleSpecs.length} WGSL modules"
  pure 0

/-- Verifies `0` drift on all generated Stage 1 artifacts + size budgets + `wasm-opt` + `naga`. -/
private def checkStage1Artifacts : IO UInt32 := do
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
  -- Validate `deck.wasm` with `wasm-opt` + check Brotli size `<= 36 KiB`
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
  -- Check `0` drift and `naga` validation on ALL `<= 8` `web/deck_*.wgsl` modules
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
  | ["status"] => Wrela.Impl.Cli.Main.cmdStatus
  | _ => do
    IO.eprintln "usage: w (check [--uncached] | emit | spec --ratify <Spec.lean> | status)"
    pure 2
