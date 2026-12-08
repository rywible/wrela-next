/-
Epoch 2 Numerical & Approximation Bounds Proofs (`Wrela.Proof.Epoch2.ApproxConst`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Instantiates `VerifiedApproxConst` directly over production `EmitAotWasm.runtimeApproxConstImpl`.
-/

import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.ApproxConst

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Impl.Deck.EmitAotWasm

theorem brickPruneMin_encloses (ia ib : MicroInterval) (e : Nat) (va vb : Int)
    (h : brickPruneMinSound ia ib e = true)
    (ha : EnclosureSound ia.lo ia.hi va)
    (hb : EnclosureSound ib.lo ib.hi vb) :
    va + Int.ofNat e ≤ vb - Int.ofNat e := by
  unfold brickPruneMinSound at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨_, _⟩, _⟩, hsep⟩
  unfold EnclosureSound at ha hb
  omega

theorem clampI16_natAbs_le (x : Int) : (clampI16 x).natAbs ≤ i16MaxAbs := by
  unfold clampI16 i16MaxAbs
  by_cases hhi : x > Int.ofNat 32767
  · simp only [hhi, ↓reduceIte]; decide
  · simp only [hhi, ↓reduceIte]
    by_cases hlo : x < -(Int.ofNat 32767)
    · simp only [hlo, ↓reduceIte]; decide
    · simp only [hlo, ↓reduceIte]
      cases x with
      | ofNat n =>
        change n ≤ 32767
        have hn : ¬(Int.ofNat n > Int.ofNat 32767) := hhi
        have : n ≤ 32767 := Nat.not_lt.mp (fun hlt => hn (Int.ofNat_lt.mpr hlt))
        exact this
      | negSucc n =>
        change n + 1 ≤ 32767
        have h32 : -(Int.ofNat 32767) = (-32767 : Int) := rfl
        rw [Int.negSucc_eq, h32] at hlo
        omega

theorem evalSwarWave_bounded_i16 (c : Nat) (hp hc hl hr hd hu : Int) :
    (evalSwarWaveStepQ312 c hp hc hl hr hd hu).natAbs ≤ i16MaxAbs :=
  clampI16_natAbs_le _

theorem verifiedApproxConstWitness : VerifiedApproxConst runtimeApproxConstImpl := {
  rawMatches        := fun _ => rfl
  brickPruneMatches := fun _ _ _ => rfl
  brickMaxMatches   := fun _ _ _ => rfl
  pruneEncloses     := brickPruneMin_encloses
  coneStepMatches   := fun _ _ _ => rfl
  swarMatches       := fun _ => rfl
  swarEvalMatches   := fun _ _ _ _ _ _ _ => rfl
  swarBoundedI16    := evalSwarWave_bounded_i16
  tropicalMatches   := fun _ _ _ _ => rfl
  qmcMatches        := fun _ _ _ => rfl
  tierBEftMatches   := fun _ _ => rfl
  exitCanonExactDet := fun _ => rfl
  obsMatches        := fun _ => rfl
}

end Wrela.Proof.Epoch2.ApproxConst
