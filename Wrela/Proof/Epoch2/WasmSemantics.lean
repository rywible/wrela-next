/-
Epoch 2 Core WASM 2.0 + `f64` + Emitted-Only SIMD128 Semantics Proofs
(`Wrela.Proof.Epoch2.WasmSemantics`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Instantiates `VerifiedWasmSemanticsV2` directly over production
`EmitAotWasm.runtimeWasmSemanticsV2Impl`.
-/

import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.WasmSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Impl.Deck.EmitAotWasm

theorem memAccessInBounds_sandbox (a o w : Nat) (h : memAccessInBounds a o w = true) :
    SandboxContained epoch2FixedMemBytes (a + o) w := by
  unfold memAccessInBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem verifiedWasmSemanticsV2Witness : VerifiedWasmSemanticsV2 runtimeWasmSemanticsV2Impl := {
  decodeMatches   := fun _ => rfl
  checkMatches    := fun _ => rfl
  verifyMatches   := fun _ => rfl
  simdMatches     := fun _ _ _ _ => rfl
  simdExactDet128 := by
    intro op a b s out hout _
    unfold runtimeWasmSemanticsV2Impl
    simp [hout]
  evalFuncMatches := fun _ _ _ => rfl
  memBoundMatches := fun _ _ _ => rfl
  memSandbox      := memAccessInBounds_sandbox
  obsValidMatches := fun _ => rfl
}

end Wrela.Proof.Epoch2.WasmSemantics
