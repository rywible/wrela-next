/-
Executable entrypoint for `deck-oracle` (`Wrela.Impl.Isa.DeckOracleMain`).
Zero `Lean.*` / `Mathlib.*` imports. Delegates directly to `Wrela.Impl.Isa.DeckOracle`.
-/

import Wrela.Impl.Isa.DeckOracle

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--diff-100k"] => Wrela.Impl.Isa.DeckOracle.runDiff100k
  | ["--serve"] => Wrela.Impl.Isa.DeckOracle.runServe
  | _ => do
    IO.eprintln "usage: deck-oracle [--diff-100k | --serve]"
    pure 2
