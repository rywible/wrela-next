/-
Native Lean 4 Devloop CLI (`Wrela.Impl.Cli.Main` -> `w`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]` FFI.
Spawns standalone `wrela-audit` executable for kernel/spec/deps auditing.
-/

import Wrela.Spec.Genesis
import Wrela.Impl.Cli.SpecRatify

namespace Wrela.Impl.Cli.Main

open Wrela.Impl.Cli.SpecRatify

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
  | ["spec", "--ratify", specPath] => Wrela.Impl.Cli.SpecRatify.ratifySpec specPath
  | ["status"] => Wrela.Impl.Cli.Main.cmdStatus
  | _ => do
    IO.eprintln "usage: w (check [--uncached] | spec --ratify <Spec.lean> | status)"
    pure 2
