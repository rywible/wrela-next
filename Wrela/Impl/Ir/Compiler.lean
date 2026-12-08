/-
Epoch 2 Compiler Backend (`HblTile` + `CompilerTV` + 5 Deterministic Pure-Lean Solvers)
(`Wrela.Impl.Ir.Compiler`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Executes Epoch 2 HBL outward-rounded affine-interval pruning + associative tree-height reduction
+ 4-wide SLP batching + Ring 2 PGO MDT validation + all 5 deterministic pure-Lean solvers
(`Lia`, `EGraphInv`, `Cyk`, `Bfs`, `CdclLrat` + `Std.Tactic.BVDecide.LRAT.check`).
-/

import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.CompilerTV
import Wrela.Impl.Ir.HblTile
import Wrela.Impl.Ir.FluxBounds
import Wrela.Impl.Solver.Lia
import Wrela.Impl.Solver.EGraphInv
import Wrela.Impl.Solver.Cyk
import Wrela.Impl.Solver.Bfs
import Wrela.Impl.Solver.CdclLrat

namespace Wrela.Impl.Ir.Compiler

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Impl.Ir.HblTile
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.EGraphInv
open Wrela.Impl.Solver.Cyk
open Wrela.Impl.Solver.Bfs
open Wrela.Impl.Solver.CdclLrat

/-- Runs the Epoch 2 compiler TV, HBL pruning, associative SLP reduction, Ring 2 MDT,
    and 5-solver regression suite. -/
def runStage3SelfCheck : Except String String := do
  -- 1. Outward-rounded HBL affine-interval pruning + TV certificate check
  let ia : MicroInterval := { lo := 100000, hi := 200000, finite := true }
  let ib : MicroInterval := { lo := 500000, hi := 600000, finite := true }
  let (dropMin, minCert) := pruneBrickMin ia ib 1000
  if !dropMin || !runtimeCompilerTvV2Impl.checkRewrite minCert then
    throw "Epoch 2 HBL min-prune certificate rejected valid separated intervals"
  let (dropOverlap, ovCert) := pruneBrickMin ia { lo := 150000, hi := 300000, finite := true } 1000
  if dropOverlap || !runtimeCompilerTvV2Impl.checkRewrite ovCert then
    throw "UNSOUND: Epoch 2 HBL min-prune dropped overlapping interval!"
  let (dropMax, maxCert) := pruneBrickMax ib ia 1000
  if !dropMax || !runtimeCompilerTvV2Impl.checkRewrite maxCert then
    throw "Epoch 2 HBL max-prune certificate rejected valid separated intervals"
  let (gamRes, gamCert) := pruneBrickGamma ia 1000
  if gamRes != some true || !runtimeCompilerTvV2Impl.checkRewrite gamCert then
    throw "Epoch 2 HBL gamma-prune failed positive interval"

  -- 2. Associative tree-height reduction + 4-wide SLP horizontal batching TV
  let linear4 : ReduceTree :=
    .node .i32Add (.node .i32Add (.node .i32Add (.var 0) (.var 1)) (.var 2)) (.var 3)
  let slp4 := packSlp4 .i32Add (.var 0) (.var 1) (.var 2) (.var 3)
  if !runtimeCompilerTvV2Impl.checkTreeEq linear4 slp4 then
    throw "Epoch 2 CompilerTV rejected sound 4-wide SLP associative rewrite"
  let bal4 := balanceReduceTree linear4
  if !runtimeCompilerTvV2Impl.checkTreeEq linear4 bal4 then
    throw "Epoch 2 CompilerTV rejected balanced associative tree"
  if assocOpToSlpFluxV2Op .i32Add != .sum4H || assocOpToSlpFluxV2Op .minOp != .min4H ||
     assocOpToSlpFluxV2Op .maxOp != .max4H then
    throw "Epoch 2 SLP opcode mapping mismatch"

  -- 3. Ring 2 PGO MDT macro table normalization & verification
  let addW := encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := false, dst := 0#3, ra := 1#3, rb := 2#3, bcastB := .xyzw, imm13 := 0#13 }
  let nopW := encodeFluxV2Word { op := .nop, rawBit := false, toAcc := false, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
  let cert0 : RawCert := {
    inputsFinite := true, domainsValid := true, outputsFinite := true,
    hasDivOp := false, divisorInterval := { lo := 1000000, hi := 1000000, finite := true },
    hasExitNegZeroCan := true
  }
  match buildVerifiedMdtEntry 0 .traceVm cert0 [nopW, addW] with
  | none => throw "Epoch 2 Ring 2 MDT rejected valid macro entry"
  | some entry =>
    if !runtimeCompilerTvV2Impl.checkMdt [entry] then
      throw "Epoch 2 CompilerTV checkMdt rejected verified MDT entry"

  -- 4. Sound unbounded Presburger LIA solver (including Q32.32 >= 2^32 and zero-hyp refusal!)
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

  -- 5. E-Graph invertibility prover (ARX/XOR-rot seasonal cipher)
  let enc : AlgTerm := .xor (.rotl (.add (.var 0) (.const 0x9E3779B9#32)) 7) (.const 0xA5A5A5A5#32)
  let dec : AlgTerm := .sub (.rotr (.xor (.var 0) (.const 0xA5A5A5A5#32)) 7) (.const 0x9E3779B9#32)
  if !proveBijection 16 enc dec then throw "E-Graph invertibility failed valid cipher"
  let badDec : AlgTerm := .sub (.rotr (.xor (.var 0) (.const 0x11111111#32)) 7) (.const 0x9E3779B9#32)
  if proveBijection 16 enc badDec then throw "E-Graph invertibility accepted broken cipher"

  -- 6. CYK chart DP unambiguity + duplicate-rule immunity + explicit budgetExhausted check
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
  match findAmbiguousInput dupUnambigG [10, 20] 4 2 with
  | .budgetExhausted _ => pure ()
  | .unambiguous | .ambiguous _ => throw "CYK silently returned unambiguous on budget exhaustion"

  -- 7. BFS reachability with duplicate adjacency keys
  let spellGraph : AdjGraph := [(1, [2]), (1, [3]), (2, [4]), (3, [5]), (4, [1]), (5, [])]
  if (checkCounterSpellCoverage spellGraph [1, 2] [5]).isSome then
    throw "BFS missed edge from duplicate source key"
  if checkCounterSpellCoverage spellGraph [1, 5] [4] != some 5 then
    throw "BFS failed to detect uncovered attack node 5"

  -- 8. Conflict-capped pure-Lean CDCL SAT + proven `Std.Tactic.BVDecide.LRAT.check`
  match solveSatVerified 64 [[1], [0]] with
  | .unknownBudget => pure ()
  | _ => throw "UNSOUND: CdclLrat accepted malformed literal 0"
  let unsat3 : CnfFormula := [
    [1, 2, 3], [1, 2, -3], [1, -2, 3], [1, -2, -3],
    [-1, 2, 3], [-1, 2, -3], [-1, -2, 3], [-1, -2, -3]
  ]
  match solveSatVerified 64 unsat3 with
  | .unsatLratVerified proof =>
    if proof.isEmpty then throw "empty LRAT proof"
  | _ => throw "CDCL+LRAT failed to prove 3-var UNSAT cube"
  match solveSatVerified 2 unsat3 with
  | .unknownBudget => pure ()
  | _ => throw "CDCL+LRAT violated strict maxConflicts=2 budget cap"
  match solveSatVerified 0 [[1, 2], [-1, 2]] with
  | .sat _ => pure ()
  | _ => throw "CDCL+LRAT failed conflict-free SAT with maxConflicts=0"

  -- 9. Wired FluxBounds SlopeBox/CCD4/r16float/sagitta check
  let _ ← Wrela.Impl.Ir.FluxBounds.runStage4BoundsCheck

  .ok "PASS stage3-compiler-tv: Epoch 2 HBL+SLP+MDT TV OK, 5/5 solvers OK (unbounded LIA, EGraphInv, CYK, BFS, CDCL+LRAT.check)"

end Wrela.Impl.Ir.Compiler
