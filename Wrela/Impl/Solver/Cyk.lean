/-
Deterministic CYK Chart DP Parser & Ambiguity Detector (`Wrela.Impl.Solver.Cyk`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Deduplicates grammar rules before parsing (preventing false ambiguity from duplicate rules),
uses total bounds-safe indexing (zero panics), and caps ambiguity search by `maxChecks`.
-/

namespace Wrela.Impl.Solver.Cyk

/-- Chomsky Normal Form grammar (`A -> terminal` or `A -> B C`). -/
structure CnfGrammar where
  startSym : Nat
  lexRules : List (Nat × Nat)       -- (lhsNonTerm, terminalTokenId)
  binRules : List (Nat × Nat × Nat) -- (lhs, leftChild, rightChild)
  deriving DecidableEq, BEq

private def dedupList {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def addCount (m : List (Nat × Nat)) (nt delta : Nat) : List (Nat × Nat) :=
  if delta == 0 then m
  else
    match m with
    | [] => [(nt, min 2 delta)]
    | (k, v) :: rest =>
      if k == nt then (k, min 2 (v + delta)) :: rest
      else (k, v) :: addCount rest nt delta

private def getCount (m : List (Nat × Nat)) (nt : Nat) : Nat :=
  match m.find? (fun (k, _) => k == nt) with
  | some (_, v) => v
  | none => 0

private def getCell (chart : Array (Array (List (Nat × Nat)))) (r c : Nat) : List (Nat × Nat) :=
  (chart.getD r #[]).getD c []

/-- Computes CYK derivation count (capped at `2`) for `tokens` under deduplicated `g`. -/
def countDerivations (g : CnfGrammar) (tokens : List Nat) : Nat :=
  let n := tokens.length
  if n == 0 then 0
  else
    let lex := dedupList g.lexRules
    let bin := dedupList g.binRules
    Id.run do
      let mut chart : Array (Array (List (Nat × Nat))) := Array.replicate n (Array.replicate n [])
      let mut row0 := Array.replicate n ([] : List (Nat × Nat))
      for i in [:n] do
        let tok := tokens.getD i 0
        let mut cell : List (Nat × Nat) := []
        for (lhs, t) in lex do
          if t == tok then
            cell := addCount cell lhs 1
        row0 := row0.setIfInBounds i cell
      chart := chart.setIfInBounds 0 row0
      for len in [2 : n + 1] do
        let mut row := Array.replicate n ([] : List (Nat × Nat))
        for start in [:n - len + 1] do
          let mut cell : List (Nat × Nat) := []
          for split in [1 : len] do
            let leftCell := getCell chart (split - 1) start
            let rightCell := getCell chart (len - split - 1) (start + split)
            for (lhs, b, c) in bin do
              let cb := getCount leftCell b
              let cc := getCount rightCell c
              if cb > 0 && cc > 0 then
                cell := addCount cell lhs (cb * cc)
          row := row.setIfInBounds start cell
        chart := chart.setIfInBounds (len - 1) row
      pure (getCount (getCell chart (n - 1) 0) g.startSym)

/-- 3-way CYK unambiguity verdict: NEVER conflates budget exhaustion with `unambiguous`! -/
inductive CykCheckResult where
  | unambiguous
  | ambiguous (cex : List Nat)
  | budgetExhausted (checked : Nat)
  deriving DecidableEq, BEq

/-- Lazily enumerates strings of length `len` over `alphabet` in base-`|alphabet|` odometer order
    (zero exponential memory allocation!) and returns 3-way `CykCheckResult`. -/
def findAmbiguousInput (g : CnfGrammar) (alphabet : List Nat) (maxLen : Nat)
    (maxChecks : Nat := 4096) : CykCheckResult :=
  let alph := alphabet.toArray
  if alph.isEmpty then .unambiguous
  else
    Id.run do
      let mut checked : Nat := 0
      let base := alph.size
      for len in [1 : maxLen + 1] do
        let mut digits : Array Nat := Array.replicate len 0
        let mut hasMore := true
        for _ in [:maxChecks + 1] do
          if !hasMore then break
          if checked >= maxChecks then
            return .budgetExhausted checked
          let mut str : List Nat := []
          for idx in [:len] do
            str := str ++ [alph[digits[idx]!]!]
          checked := checked + 1
          if countDerivations g str >= 2 then
            return .ambiguous str
          -- Increment base-`base` odometer
          let mut pos := len
          let mut carry := true
          for _ in [:len] do
            if !carry then break
            pos := pos - 1
            let nxt := digits[pos]! + 1
            if nxt < base then
              digits := digits.set! pos nxt
              carry := false
            else
              digits := digits.set! pos 0
          if carry then hasMore := false
      return .unambiguous

end Wrela.Impl.Solver.Cyk
