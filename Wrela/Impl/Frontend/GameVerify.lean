/-
Runtime §16 Game Invariants Verifier (`Wrela.Impl.Frontend.GameVerify`).

Zero `Lean.*` imports. Implements `Wrela.Spec.GameInvariants.GameInvariantsImpl` and
executes the Stage 5 game-contract suite cross-checked directly against Stage 3
`Wrela.Impl.Solver.{Cyk,Bfs,EGraphInv}`.
-/

import Wrela.Spec.GameInvariants
import Wrela.Impl.Solver.Cyk
import Wrela.Impl.Solver.Bfs
import Wrela.Impl.Solver.EGraphInv

namespace Wrela.Impl.Frontend.GameVerify

open Wrela.Spec.Genesis
open Wrela.Spec.GameInvariants

/-- Canonical runtime `GameInvariantsImpl` satisfying `VerifiedGameInvariants`. -/
def runtimeGameInvariantsImpl : GameInvariantsImpl := {
  checkParryLiveness := parryWindowFeasible
  execReplay := runReplay
  checkCcgUnambiguous := ccgUnambiguous
  checkCipherBijective := cipherBijective
  checkCounterReach := everyStrikeCounterable
  checkUiReach := allUiControlsReachable
  observe := specObserveGame
}

/-- Stage 5 self-check exercising ALL 6 §16 game invariants (positive + negative cases)
    AND cross-checking our Stage 3 `Cyk`, `Bfs`, and `EGraphInv` solvers directly! -/
def gameInvariantsSelfCheck : Bool :=
  let impl := runtimeGameInvariantsImpl
  let parryOk := impl.checkParryLiveness canonicalDuelCfg
  let parryBad := !impl.checkParryLiveness { canonicalDuelCfg with inputLatencyTicks := 12 }
  let (h1, ph1) := impl.execReplay canonicalDuelCfg 0x5EED1234 [.strike, .none, .none, .none, .raiseWard, .castCounter]
  let (h2, ph2) := impl.execReplay canonicalDuelCfg 0x5EED1234 [.strike, .none, .none, .none, .raiseWard, .castCounter]
  let replayDet := h1 == h2 && ph1 == .casting 4 && ph2 == .casting 4
  let ccgOk := impl.checkCcgUnambiguous canonicalCcgLex canonicalCcgRules [[1, 3], [2, 3], [1, 4, 3], [1, 3, 5]]
  let ccgBad := !impl.checkCcgUnambiguous ({ tokenId := 1, cat := .matter } :: canonicalCcgLex) canonicalCcgRules [[1, 3]]
  let ccgEmpty := !impl.checkCcgUnambiguous canonicalCcgLex canonicalCcgRules []
  let cipherOk := impl.checkCipherBijective canonicalCipher
  let cipherBad := !impl.checkCipherBijective { canonicalCipher with mult := 2 }
  let counterOk := impl.checkCounterReach canonicalCounterGraph
  let counterSelfBad := !impl.checkCounterReach { strikeIds := [10], counterIds := [10], edges := [], maxHops := 0 }
  let counterBad := !impl.checkCounterReach { canonicalCounterGraph with strikeIds := [10, 11, 12] }
  let uiOk := impl.checkUiReach canonicalUiGraph
  let uiTrapBad := !impl.checkUiReach { rootId := 0, interactiveIds := [0, 1], navEdges := [(0, 1)], maxHops := 4 }
  let uiBad := !impl.checkUiReach { canonicalUiGraph with interactiveIds := [0, 1, 2, 3, 4, 99] }
  -- Cross-check Stage 3 solvers (`Cyk`, `Bfs`, `EGraphInv`) on real game domains
  let s3Grammar : Wrela.Impl.Solver.Cyk.CnfGrammar := {
    startSym := 0
    lexRules := [(1, 10), (2, 11)]
    binRules := [(0, 1, 2)]
  }
  let s3Cyk := Wrela.Impl.Solver.Cyk.countDerivations s3Grammar [10, 11] == 1
  let s3Bfs := (Wrela.Impl.Solver.Bfs.checkCounterSpellCoverage
    [(10, [30]), (30, [20])] [10] [20]).isNone
  let encTerm : Wrela.Impl.Solver.EGraphInv.AlgTerm :=
    .add (.xor (.rotl (.var 0) 5) (.const 0x1357#32)) (.const 0x2468#32)
  let decTerm : Wrela.Impl.Solver.EGraphInv.AlgTerm :=
    .rotr (.xor (.sub (.var 0) (.const 0x2468#32)) (.const 0x1357#32)) 5
  let s3Egraph := Wrela.Impl.Solver.EGraphInv.proveBijection 32 encTerm decTerm
  parryOk && parryBad && replayDet && ccgOk && ccgBad && ccgEmpty &&
  cipherOk && cipherBad && counterOk && counterSelfBad && counterBad &&
  uiOk && uiTrapBad && uiBad && s3Cyk && s3Bfs && s3Egraph

end Wrela.Impl.Frontend.GameVerify
