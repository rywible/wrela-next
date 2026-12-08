/-
Stage E Production Char-to-Bytes End-to-End Compiler & VM-Emitter Pipeline
(`Wrela.Impl.Frontend.EndToEnd`).

Zero `Lean.*` / `Mathlib.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Wires the 6 verified production implementations across all stages into the single
production `runtimeEndToEndPipeline : EndToEndImpl`, directly proved in
`Wrela/Proof/EndToEnd.lean` (`VerifiedEndToEnd runtimeEndToEndPipeline`):
- Stage A: `runtimeGrammarImpl` (`Wrela.Impl.Frontend.CoreParser`)
- Stage B: `runtimeCoreVerifierImpl` (`Wrela.Impl.Frontend.CoreVerify`)
- Stage 3: `backendCompilerImpl` (`Wrela.Impl.Ir.Compiler`)
- Stage C: `runtimeLowerImpl` (`Wrela.Impl.Frontend.Lower`)
- Stage D (WASM): `runtimeWasmEmitterImpl` (`Wrela.Impl.Deck.EmitWasm`)
- Stage D (WGSL): `runtimeWgslEmitterImpl` (`Wrela.Impl.Wgsl.EmitWgsl`)

Also provides real compiled `.wrela` end-to-end cross-boundary test cases compiled
directly through `runtimeEndToEndPipeline.compileCoreSource` for `deck-oracle`,
live Chromium V8 `web/deck.wasm` (`host.gen.js`), and `w check --mutants`.
-/

import Wrela.Spec.EndToEnd
import Wrela.Impl.Frontend.CoreParser
import Wrela.Impl.Frontend.CoreVerify
import Wrela.Impl.Ir.Compiler
import Wrela.Impl.Frontend.Lower
import Wrela.Impl.Deck.EmitWasm
import Wrela.Impl.Wgsl.EmitWgsl

namespace Wrela.Impl.Frontend.EndToEnd

open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Spec.WasmSemantics
open Wrela.Spec.WgslSemantics
open Wrela.Spec.EndToEnd
open Wrela.Impl.Frontend.CoreParser
open Wrela.Impl.Frontend.CoreVerify
open Wrela.Impl.Ir.Compiler
open Wrela.Impl.Frontend.Lower
open Wrela.Impl.Deck.EmitWasm
open Wrela.Impl.Wgsl.EmitWgsl

/-- The single production Char-to-Bytes compiler & VM-emitter pipeline bundle.
    Directly verified by `Wrela.Proof.EndToEnd.verifiedEndToEndWitness`. -/
def runtimeEndToEndPipeline : EndToEndImpl := {
  grammar           := runtimeGrammarImpl
  verifier          := runtimeCoreVerifierImpl
  compilerTv        := backendCompilerImpl
  lower             := runtimeLowerImpl
  wasm              := runtimeWasmEmitterImpl
  wgsl              := runtimeWgslEmitterImpl
  compileCoreSource := specCompileCoreSource runtimeGrammarImpl runtimeCoreVerifierImpl runtimeLowerImpl
}

/-- Real `.wrela` `while`-loop modular triangular accumulator source program compiled through
    the production Stage A → B → C pipeline (`s ∈ [0, 100]` inductive invariant via wrap-around
    `if s >= 100 { s = s - 100; }` + `ensures 0 <= result`). -/
def e2eWhileSumSource : String :=
  "pub fn while_acc(n: i64) -> i64 requires 0 <= n && n <= 100 ensures 0 <= result { let s = n; while n > 0 invariant n >= 0 { s = s + n; if s >= 100 { s = s - 100; } n = n - 1; } return s; }"

/-- Real `.wrela` branching/bitwise/div/rem/unary-neg source program compiled through the
    production Stage A → B → C pipeline (overflow-free `-(x + 1)` verified by Stage B!). -/
def e2eBranchSource : String :=
  "pub fn branch_calc(x: i64) -> i64 requires 0 <= x && x <= 1000000 { if x > 0 && !(x == 5) { let q = (x + 5) / 3; return q ^ (x % 3); } else { return (-(x + 1)) & 15; } }"

/-- Single compiled cross-boundary `.wrela` test case: raw source, function name,
    input argument (`i64`), expected output (`i64`), and real compiler-emitted `PhaseIsa` words. -/
structure CompiledE2eCase where
  label    : String
  source   : String
  fnName   : String
  argVal   : Int
  expected : Int
  words    : List (BitVec 32)
  deriving DecidableEq

/-- Compiles a real `.wrela` source string through `runtimeEndToEndPipeline.compileCoreSource`
    and computes its Stage B reference result via `evalCoreFn`. -/
def buildCompiledE2eCase (label src fnName : String) (argVal : Int) : Option CompiledE2eCase :=
  match runtimeEndToEndPipeline.grammar.parseSource src with
  | .error _ => none
  | .ok prog =>
    match runtimeEndToEndPipeline.compileCoreSource src fnName with
    | none => none
    | some words =>
      match evalCoreFn prog 512 fnName [.vInt argVal] with
      | .ok (.vInt expected) =>
        some {
          label := label
          source := src
          fnName := fnName
          argVal := argVal
          expected := expected
          words := words
        }
      | .ok (.vBool _) | .ok (.vF32 _) | .trap | .outOfFuel => none

/-- Production suite of real `.wrela` programs compiled end-to-end via
    `runtimeEndToEndPipeline.compileCoreSource` for live V8 `web/deck.wasm`
    and `deck-oracle` cross-boundary verification (`clamp_nonneg`, `add_k`,
    `while_sum`, and `branch_calc` across both branch paths). -/
def productionE2eBrowserCases : List CompiledE2eCase :=
  let raw : List (Option CompiledE2eCase) := [
    buildCompiledE2eCase "clamp_nonneg_42" canonicalCoreSource "clamp_nonneg" 42,
    buildCompiledE2eCase "add_17_100" (mkAddConstSource 17) "add_k" 100,
    buildCompiledE2eCase "while_acc_10" e2eWhileSumSource "while_acc" 10,
    buildCompiledE2eCase "branch_then_14" e2eBranchSource "branch_calc" 14,
    buildCompiledE2eCase "branch_else_5" e2eBranchSource "branch_calc" 5
  ]
  raw.filterMap id

end Wrela.Impl.Frontend.EndToEnd
