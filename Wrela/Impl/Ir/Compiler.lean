/-
Dual RVSDG Compiler Backend (`FluxIR` + `PhaseIR`), Deterministic PGO, and Context-Keyed
Digest-Cached Translation Validation (`Wrela.Impl.Ir.Compiler`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Executes multi-step deterministic PGO optimization + trace-verified context-keyed TV +
bottom-up `PhaseIR` optimization + all 5 deterministic pure-Lean solvers (`Lia`, `EGraphInv`,
`Cyk`, `Bfs`, `CdclLrat` + `Std.Tactic.BVDecide.LRAT.check`).
-/

import Wrela.Spec.CompilerTV
import Wrela.Impl.Ir.FluxBounds
import Wrela.Impl.Solver.Lia
import Wrela.Impl.Solver.EGraphInv
import Wrela.Impl.Solver.Cyk
import Wrela.Impl.Solver.Bfs
import Wrela.Impl.Solver.CdclLrat

namespace Wrela.Impl.Ir.Compiler

open Wrela.Spec.Genesis
open Wrela.Spec.CompilerTV
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.EGraphInv
open Wrela.Impl.Solver.Cyk
open Wrela.Impl.Solver.Bfs
open Wrela.Impl.Solver.CdclLrat

/-- Bottom-up deterministic `PhaseIR` RVSDG optimizer using verified `applyPhaseRule`. -/
def optimizePhaseExpr : PhaseExpr → PhaseExpr
  | .const32 v => .const32 v
  | .var32 i => .var32 i
  | .add32 a b =>
    let e := PhaseExpr.add32 (optimizePhaseExpr a) (optimizePhaseExpr b)
    (applyPhaseRule .phaseAddZeroRight e).getD e
  | .sub32 a b =>
    let e := PhaseExpr.sub32 (optimizePhaseExpr a) (optimizePhaseExpr b)
    (applyPhaseRule .phaseSubSelf e).getD e
  | .mul32 a b => .mul32 (optimizePhaseExpr a) (optimizePhaseExpr b)
  | .divS32 a b => .divS32 (optimizePhaseExpr a) (optimizePhaseExpr b)
  | .remS32 a b => .remS32 (optimizePhaseExpr a) (optimizePhaseExpr b)
  | .and32 a b =>
    let e := PhaseExpr.and32 (optimizePhaseExpr a) (optimizePhaseExpr b)
    (applyPhaseRule .phaseAndIdem e).getD e
  | .or32 a b =>
    let e := PhaseExpr.or32 (optimizePhaseExpr a) (optimizePhaseExpr b)
    (applyPhaseRule .phaseOrIdem e).getD e
  | .xor32 a b =>
    let e := PhaseExpr.xor32 (optimizePhaseExpr a) (optimizePhaseExpr b)
    (applyPhaseRule .phaseXorSelf e).getD e
  | .eq32 a b => .eq32 (optimizePhaseExpr a) (optimizePhaseExpr b)
  | .ltS32 a b => .ltS32 (optimizePhaseExpr a) (optimizePhaseExpr b)
  | .gamma c t f => .gamma (optimizePhaseExpr c) (optimizePhaseExpr t) (optimizePhaseExpr f)
  | .theta init delta trips =>
    let e := PhaseExpr.theta (optimizePhaseExpr init) delta trips
    (applyPhaseRule .phaseThetaFold e).getD e

/-- Real `CompilerTvImpl` verified directly by `Wrela.Proof.CompilerTV`. -/
def backendCompilerImpl : CompilerTvImpl := {
  optimizeFlux := runPgoWithTrace
  optimizePhase := optimizePhaseExpr
  verifyFlux := fun cache ctx src dst tr => tvCheckCached cache ctx src dst tr
  applyPhase := applyPhaseRule
  stepPgo := pgoStep
  coveredRules := allRewriteRules
  observe := fun b ctx fe pe =>
    specObserveCompiler ctx (runPgoWithTrace b ctx fe).1 (optimizePhaseExpr pe)
}

/-- Compiles a `FluxExpr` under `budget` and `ctx`, validating its multi-step trace via
    context-keyed digest-cached Translation Validation. -/
def compileAndValidateFlux (cache : List TvCacheEntry) (budget : PgoBudget)
    (ctx : TvContext) (src : FluxExpr) : Except String (FluxExpr × List TvCacheEntry) :=
  let (opt, trace) := backendCompilerImpl.optimizeFlux budget ctx src
  let (ok, cache') := backendCompilerImpl.verifyFlux cache ctx src opt trace
  if ok then .ok (opt, cache')
  else .error "FAIL compiler-tv: optimized FluxExpr failed Translation Validation"

/-- Runs the Stage 3 compiler, multi-step TV, PGO determinism, and 5-solver regression suite. -/
def runStage3SelfCheck : Except String String := do
  let budget : PgoBudget := { maxSteps := 32, maxConflicts := 128 }
  let exactCtx : TvContext := {
    valueFacts := [{ varIdx := 0, lo := 1, hi := 1000 }]
    accuracy := .exact, mdtHash := 0xCAFEBABE, regionMasks := 0x7
  }
  let fastCtx : TvContext := { exactCtx with accuracy := .fast }

  -- 1. Multi-step FluxIR PGO + trace-witnessed TV under `@exact` (add 0 + sub 0 -> var 0)
  let fMultiSrc : FluxExpr := .add (.const 0) (.sub (.var 0) (.const 0))
  let (fMultiDst, c1) ← compileAndValidateFlux [] budget exactCtx fMultiSrc
  if fMultiDst != .var 0 then throw "FluxIR multi-step PGO+TV failed to simplify to var 0"

  -- 2. Fact-guarded select folding under `ValueFacts` (`lo = 1 > 0`)
  let fSelSrc : FluxExpr := .select (.var 0) (.const 42) (.const 99)
  let (fSelDst, c2) ← compileAndValidateFlux c1 budget exactCtx fSelSrc
  if fSelDst != .const 42 then throw "FluxIR ValueFact select fold failed"

  -- 3. Multi-step `@fast` FMA fusion (`add (add (mul x y) z) 0 -> fma x y z`)
  let fFmaSrc : FluxExpr := .add (.add (.mul (.var 0) (.var 1)) (.var 2)) (.const 0)
  let (fFastDst, c3) ← compileAndValidateFlux c2 budget fastCtx fFmaSrc
  if fFastDst != .fma (.var 0) (.var 1) (.var 2) then throw "FluxIR @fast multi-step FMA fusion failed"

  -- 4. Verify `@exact` strictly blocks FMA fusion AND stale cache cannot leak across any single field
  let (exactFmaBlocked, _) := backendCompilerImpl.verifyFlux c3 exactCtx fFmaSrc fFastDst []
  if exactFmaBlocked then throw "UNSOUND: @exact accepted fused FMA from @fast TV cache!"
  if tvCacheHit c3 { fastCtx with mdtHash := 0x1111 } fFmaSrc fFastDst then
    throw "UNSOUND: stale cache hit after mdtHash change"
  if tvCacheHit c3 { fastCtx with regionMasks := 0xFF } fFmaSrc fFastDst then
    throw "UNSOUND: stale cache hit after regionMasks change"

  -- 5. Verified bottom-up PhaseIR optimization
  let pSrc : PhaseExpr := .add32 (.theta (.const32 10#32) 3#32 4) (.xor32 (.var32 0) (.var32 0))
  let pOpt := backendCompilerImpl.optimizePhase pSrc
  if pOpt != .const32 22#32 || evalPhase [7#32] pOpt != evalPhase [7#32] pSrc then
    throw "PhaseIR bottom-up theta/xor optimization mismatch"

  -- 6. Sound unbounded Presburger LIA solver (including Q32.32 >= 2^32 and zero-hyp refusal!)
  match solveLia 64 [.bound 0 4294967296 8589934592] with
  | .sat _ => pure ()
  | _ => throw "LIA falsely rejected satisfiable Q32.32 bound >= 2^32"
  if proveDiffImplication 64 [] 0 1 2000000000 then
    throw "UNSOUND: LIA proved false unbounded diff with zero hypotheses!"
  if !proveDiffImplication 64 [] 0 0 0 then
    throw "LIA failed tautology x0 - x0 <= 0"
  if !proveDiffImplication 64 [.diff 0 1 (-10), .diff 1 2 (-5)] 0 2 (-15) then
    throw "LIA Bellman-Ford failed unbounded difference transitivity"
  if proveDiffImplication 64 [.diff 0 1 (-10), .diff 1 2 (-5)] 0 2 (-20) then
    throw "LIA proved invalid difference implication"

  -- 7. E-Graph invertibility prover (ARX/XOR-rot seasonal cipher)
  let enc : AlgTerm := .xor (.rotl (.add (.var 0) (.const 0x9E3779B9#32)) 7) (.const 0xA5A5A5A5#32)
  let dec : AlgTerm := .sub (.rotr (.xor (.var 0) (.const 0xA5A5A5A5#32)) 7) (.const 0x9E3779B9#32)
  if !proveBijection 16 enc dec then throw "E-Graph invertibility failed valid cipher"
  let badDec : AlgTerm := .sub (.rotr (.xor (.var 0) (.const 0x11111111#32)) 7) (.const 0x9E3779B9#32)
  if proveBijection 16 enc badDec then throw "E-Graph invertibility accepted broken cipher"

  -- 8. CYK chart DP unambiguity + duplicate-rule immunity + explicit budgetExhausted check
  let dupUnambigG : CnfGrammar := {
    startSym := 0, lexRules := [(1, 10), (1, 10), (2, 20)], binRules := [(0, 1, 2), (0, 1, 2)]
  }
  match findAmbiguousInput dupUnambigG [10, 20] 3 with
  | .unambiguous => pure ()
  | .ambiguous _ | .budgetExhausted _ => throw "CYK false ambiguity on deduplicated grammar"
  let ambigG : CnfGrammar := {
    startSym := 0, lexRules := [(0, 10)], binRules := [(0, 0, 0)]
  }
  match findAmbiguousInput ambigG [10] 3 with
  | .ambiguous [10, 10, 10] => pure ()
  | .ambiguous _ | .unambiguous | .budgetExhausted _ => throw "CYK failed concrete counterexample [10, 10, 10]"
  -- Verify budget exhaustion NEVER silently passes as `.unambiguous`!
  match findAmbiguousInput dupUnambigG [10, 20] 4 2 with
  | .budgetExhausted _ => pure ()
  | .unambiguous | .ambiguous _ => throw "CYK silently returned unambiguous on budget exhaustion"

  -- 9. BFS reachability with duplicate adjacency keys
  let spellGraph : AdjGraph := [(1, [2]), (1, [3]), (2, [4]), (3, [5]), (4, [1]), (5, [])]
  if (checkCounterSpellCoverage spellGraph [1, 2] [5]).isSome then
    throw "BFS missed edge from duplicate source key"
  if checkCounterSpellCoverage spellGraph [1, 5] [4] != some 5 then
    throw "BFS failed to detect uncovered attack node 5"

  -- 10. Conflict-capped pure-Lean CDCL SAT + proven `Std.Tactic.BVDecide.LRAT.check`
  -- 10a: Malformed literal `0` rejected
  match solveSatVerified 64 [[1], [0]] with
  | .unknownBudget => pure ()
  | _ => throw "UNSOUND: CdclLrat accepted malformed literal 0"
  -- 10b: 3-var depth-2 UNSAT cube verified by proven `LRAT.check`
  let unsat3 : CnfFormula := [
    [1, 2, 3], [1, 2, -3], [1, -2, 3], [1, -2, -3],
    [-1, 2, 3], [-1, 2, -3], [-1, -2, 3], [-1, -2, -3]
  ]
  match solveSatVerified 64 unsat3 with
  | .unsatLratVerified proof =>
    if proof.isEmpty then throw "empty LRAT proof"
  | _ => throw "CDCL+LRAT failed to prove 3-var UNSAT cube"
  -- 10c: Strict conflict cap (`maxConflicts = 2` MUST stop before exhausting 8-leaf 3-var cube)
  match solveSatVerified 2 unsat3 with
  | .unknownBudget => pure ()
  | _ => throw "CDCL+LRAT violated strict maxConflicts=2 budget cap"
  -- 10d: Conflict-free SAT succeeds even with `maxConflicts = 0`
  match solveSatVerified 0 [[1, 2], [-1, 2]] with
  | .sat _ => pure ()
  | _ => throw "CDCL+LRAT failed conflict-free SAT with maxConflicts=0"

  -- 11. Wired FluxBounds SlopeBox/CCD4/r16float/sagitta check
  let _ ← Wrela.Impl.Ir.FluxBounds.runStage4BoundsCheck

  .ok s!"PASS stage3-compiler-tv: FluxIR+PhaseIR multi-step TV OK, @exact FMA & stale-cache blocked, 5/5 solvers OK (unbounded LIA, EGraphInv, CYK, BFS, CDCL+LRAT.check)"

end Wrela.Impl.Ir.Compiler
