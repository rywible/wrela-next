/-
Deterministic BFS Fixed-Point Reachability & Counter-Spell Graph Solver
(`Wrela.Impl.Solver.Bfs`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Handles duplicate node keys cleanly by merging all adjacency lists for `u`.
-/

namespace Wrela.Impl.Solver.Bfs

/-- Directed graph represented as adjacency lists `(node, neighbors)`. -/
abbrev AdjGraph := List (Nat × List Nat)

/-- Merges all neighbor lists associated with node `u` (safe under duplicate keys). -/
private def neighborsOf (g : AdjGraph) (u : Nat) : List Nat :=
  g.foldl (fun acc (k, nbrs) =>
    if k == u then
      nbrs.foldl (fun a v => if a.contains v then a else a ++ [v]) acc
    else acc) []

private def bfsStep (g : AdjGraph) (visited frontier : List Nat) : List Nat × List Nat :=
  let next := frontier.foldl (fun acc u =>
    (neighborsOf g u).foldl (fun acc2 v =>
      if visited.contains v || acc2.contains v then acc2 else v :: acc2) acc) []
  (visited ++ next, next)

private def bfsFuel (g : AdjGraph) (visited frontier : List Nat) : Nat → List Nat
  | 0 => visited
  | fuel + 1 =>
    if frontier.isEmpty then visited
    else
      let (v', f') := bfsStep g visited frontier
      bfsFuel g v' f' fuel

/-- Computes all nodes reachable from `starts` in at most `g.length + 1` BFS rounds. -/
def reachableFrom (g : AdjGraph) (starts : List Nat) : List Nat :=
  bfsFuel g starts starts (g.length + 1)

/-- Checks whether every target in `targets` is reachable from `start` (returns first missing node if not). -/
def checkAllReachable (g : AdjGraph) (start : Nat) (targets : List Nat) : Option Nat :=
  let vis := reachableFrom g [start]
  targets.find? (fun t => !vis.contains t)

/-- Checks whether every attack node in `attacks` has at least one reachable counter-spell in `counters`. -/
def checkCounterSpellCoverage (g : AdjGraph) (attacks counters : List Nat) : Option Nat :=
  attacks.find? fun atk =>
    let vis := reachableFrom g [atk]
    !(counters.any (fun c => vis.contains c))

end Wrela.Impl.Solver.Bfs
