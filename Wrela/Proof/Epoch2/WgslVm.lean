/-
Epoch 2 ISA-Derived Optimal Fixed WGSL Tape-VM Pass Suite Proofs
(`Wrela.Proof.Epoch2.WgslVm`).

Pure-Kernel Tier (`0` sorry, `0` custom axioms).
Instantiates `VerifiedWgslVmV2` directly over production `EmitFluxVm.runtimeWgslVmV2Impl`,
proving `passSuiteValid`, `Genesis.NoVramAlias`, `Genesis.UniformBarrier` (both positive and
negative lane uniformity!), and `GenesisObs` across all `5` Core WebGPU 1.0 passes.
-/

import Wrela.Spec.Epoch2.WgslVm
import Wrela.Impl.Wgsl.EmitFluxVm

namespace Wrela.Proof.Epoch2.WgslVm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Impl.Wgsl.EmitFluxVm

private theorem replicate_true_uniform (n : Nat) :
    UniformBarrier (List.replicate n true) := by
  unfold UniformBarrier
  left
  intro x hx
  exact (List.mem_replicate.mp hx).2

private theorem nonUniform_lanes_not_uniform (n : Nat) :
    ¬ UniformBarrier (true :: false :: List.replicate n true) := by
  unfold UniformBarrier
  intro h
  rcases h with ht | hf
  · have hmem : false ∈ (true :: false :: List.replicate n true) := by simp
    exact Bool.false_ne_true (ht false hmem)
  · have hmem : true ∈ (true :: false :: List.replicate n true) := by simp
    exact Bool.false_ne_true (hf true hmem).symm

private theorem noVramAlias_of_canon (d : WgslPassDesc) (hd : d ∈ allEpoch2PassDescs) :
    NoVramAlias d.readSlabs d.writeSlabs := by
  unfold allEpoch2PassDescs canonicalEpoch2PassSuite at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    intro r hr w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hw
    omega

theorem verifiedWgslVmV2Witness : VerifiedWgslVmV2 runtimeWgslVmV2Impl := {
  validateMatches := fun _ => rfl
  suiteValid      := by decide
  noVramAlias     := noVramAlias_of_canon
  uniformBarriers := by
    intro d lanes
    unfold runtimeWgslVmV2Impl laneBarriersRuntime
    dsimp only
    cases hb : d.barriersUniform with
    | true =>
      simp only [↓reduceIte]
      refine ⟨by simp, fun _ => replicate_true_uniform lanes, fun h _ => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases lanes with
      | zero => exact ⟨rfl, fun h => False.elim h, fun _ hge => by omega⟩
      | succ k =>
        cases k with
        | zero => exact ⟨rfl, fun h => False.elim h, fun _ hge => by omega⟩
        | succ m =>
          refine ⟨by simp, fun h => False.elim h, fun _ _ => nonUniform_lanes_not_uniform m⟩
  obsMatches      := fun _ => ⟨rfl, rfl, rfl⟩
}

end Wrela.Proof.Epoch2.WgslVm
