/-
Epoch 3 Track C3 Pure-Kernel Soundness Proof (`Wrela.Proof.Epoch3.VisualCert`).

Binds directly to production `Wrela.Impl.Verify.SpatialCert.runtimeVisualCertImpl`
(covering `FieldCert`, `OpticalCert`, `SpatialCert`) and proves ALL 15 obligations of
`Wrela.Spec.Epoch3.VisualCert.VerifiedVisualCert` with zero `sorry` and zero custom axioms!
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Impl.Verify.FieldCert
import Wrela.Impl.Verify.OpticalCert
import Wrela.Impl.Verify.SpatialCert

namespace Wrela.Proof.Epoch3.VisualCert

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Impl.Verify.FieldCert
open Wrela.Impl.Verify.OpticalCert
open Wrela.Impl.Verify.SpatialCert

-- ============================================================================
-- Section 1: Exact `floorF12InvLip` Soundness & Completeness Lemmas
-- ============================================================================

private theorem floorF12InvLipSearch_sound (lip : Nat) :
    ∀ fuel lo hi imm, floorF12InvLipSearch lip fuel lo hi = some imm → f12ProdLeOne imm lip = true
  | 0, lo, hi, imm, h => by
    unfold floorF12InvLipSearch at h
    dsimp only at h
    split at h
    · rename_i hOk
      cases h
      exact hOk
    · contradiction
  | fuel + 1, lo, hi, imm, h => by
    unfold floorF12InvLipSearch at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hOk
        cases h
        exact hOk
      · contradiction
    · split at h
      · exact floorF12InvLipSearch_sound lip fuel ((lo + hi + 1) / 2) hi imm h
      · exact floorF12InvLipSearch_sound lip fuel lo ((lo + hi + 1) / 2 - 1) imm h

private theorem floorF12InvLipSearch_isSome (lip : Nat) :
    ∀ fuel lo hi, f12ProdLeOne (BitVec.ofNat 13 lo) lip = true →
      (floorF12InvLipSearch lip fuel lo hi).isSome = true
  | 0, lo, hi, hLo => by
    unfold floorF12InvLipSearch
    simp only [hLo, ↓reduceIte, Option.isSome_some]
  | fuel + 1, lo, hi, hLo => by
    unfold floorF12InvLipSearch
    dsimp only
    split
    · exact Option.isSome_some
    · split
      · rename_i hMid
        exact floorF12InvLipSearch_isSome lip fuel ((lo + hi + 1) / 2) hi hMid
      · exact floorF12InvLipSearch_isSome lip fuel lo ((lo + hi + 1) / 2 - 1) hLo

private theorem f12ProdLeOne_one (lip : Nat) (h : lip ≤ microScale) :
    f12ProdLeOne 0x03C0#13 lip = true := by
  unfold f12ProdLeOne
  have h1 : (((0x03C0#13 >>> 11) &&& 1#13).toNat) = 0 := by decide
  have h2 : (((0x03C0#13 >>> 6) &&& 0x1F#13).toNat) = 15 := by decide
  have h3 : ((0x03C0#13 &&& 0x3F#13).toNat) = 0 := by decide
  dsimp only
  rw [h1, h2, h3]
  have hCond : (0 != 0 || 15 == 0 || 15 == 31) = false := by decide
  have hExp : ¬(15 ≥ 21) := by omega
  simp only [hCond, Bool.false_eq_true, ↓reduceIte, hExp, decide_eq_true_eq]
  unfold microScale at h ⊢
  omega

private theorem f12ProdLeOne_minPos (lip : Nat) (h : lip ≤ 16384 * microScale) :
    f12ProdLeOne (BitVec.ofNat 13 0x0040) lip = true := by
  unfold f12ProdLeOne
  have h1 : (((BitVec.ofNat 13 0x0040 >>> 11) &&& 1#13).toNat) = 0 := by decide
  have h2 : (((BitVec.ofNat 13 0x0040 >>> 6) &&& 0x1F#13).toNat) = 1 := by decide
  have h3 : ((BitVec.ofNat 13 0x0040 &&& 0x3F#13).toNat) = 0 := by decide
  dsimp only
  rw [h1, h2, h3]
  have hCond : (0 != 0 || 1 == 0 || 1 == 31) = false := by decide
  have hExp : ¬(1 ≥ 21) := by omega
  simp only [hCond, Bool.false_eq_true, ↓reduceIte, hExp, decide_eq_true_eq]
  unfold microScale at h ⊢
  omega

private theorem floorF12InvLip_sound (lip : Nat) (imm : BitVec 13)
    (h : floorF12InvLip lip = some imm) : f12ProdLeOne imm lip = true := by
  unfold floorF12InvLip at h
  split at h
  · rename_i hLe
    cases h
    exact f12ProdLeOne_one lip hLe
  · exact floorF12InvLipSearch_sound lip 11 0x0040 0x03C0 imm h

private theorem floorF12InvLip_complete (lip : Nat) (hLo : microScale < lip)
    (hHi : lip ≤ 16384 * microScale) : (floorF12InvLip lip).isSome = true := by
  unfold floorF12InvLip
  have hNotLe : ¬(lip ≤ microScale) := by omega
  simp only [hNotLe, ↓reduceIte]
  exact floorF12InvLipSearch_isSome lip 11 0x0040 0x03C0 (f12ProdLeOne_minPos lip hHi)

-- ============================================================================
-- Section 2: Unbounded `floorIsqrt` / `ceilIsqrt` Exactness & `norm3_origin_ok`
-- ============================================================================

private theorem isqrtAux_bounds (n : Nat) :
    ∀ k acc, acc * acc ≤ n → n < (acc + (1 <<< k)) * (acc + (1 <<< k)) →
      let r := isqrtAux n k acc
      r * r ≤ n ∧ n < (r + 1) * (r + 1)
  | 0, acc, hLo, hHi => by
    simpa [isqrtAux] using And.intro hLo hHi
  | k + 1, acc, hLo, hHi => by
    unfold isqrtAux
    dsimp only
    have hPow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
      omega
    by_cases hCand : (acc + 1 <<< k) * (acc + 1 <<< k) ≤ n
    · simp only [hCand, ↓reduceIte]
      apply isqrtAux_bounds n k (acc + 1 <<< k) hCand
      rw [hPow] at hHi
      have hEq : acc + (1 <<< k) + (1 <<< k) = acc + ((1 <<< k) + (1 <<< k)) := by omega
      rw [hEq]
      exact hHi
    · simp only [hCand, ↓reduceIte]
      apply isqrtAux_bounds n k acc hLo
      omega

private theorem nat_lt_pow_two_log2_succ (n : Nat) :
    n < (1 <<< (Nat.log2 n / 2 + 1)) * (1 <<< (Nat.log2 n / 2 + 1)) := by
  have h1 : 1 <<< (Nat.log2 n / 2 + 1) = 2 ^ (Nat.log2 n / 2 + 1) := by
    simp [Nat.shiftLeft_eq]
  rw [h1, ← Nat.pow_add]
  have hExp : Nat.log2 n + 1 ≤ (Nat.log2 n / 2 + 1) + (Nat.log2 n / 2 + 1) := by omega
  have hPowMono : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ ((Nat.log2 n / 2 + 1) + (Nat.log2 n / 2 + 1)) :=
    Nat.pow_le_pow_right (by omega) hExp
  have hLt : n < 2 ^ (Nat.log2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  omega

private theorem floorIsqrt_bounds (n : Nat) :
    floorIsqrt n * floorIsqrt n ≤ n ∧ n < (floorIsqrt n + 1) * (floorIsqrt n + 1) := by
  unfold floorIsqrt
  apply isqrtAux_bounds n (Nat.log2 n / 2 + 1) 0 (by omega)
  simpa using nat_lt_pow_two_log2_succ n

private theorem ceilIsqrt_sq_ge (n : Nat) : n ≤ ceilIsqrt n * ceilIsqrt n := by
  unfold ceilIsqrt
  have ⟨_, hHi⟩ := floorIsqrt_bounds n
  dsimp only
  split
  · omega
  · omega

private theorem floorIsqrt_le_ceilIsqrt_of_le {a b : Nat} (h : a ≤ b) :
    floorIsqrt a ≤ ceilIsqrt b := by
  have ⟨hLo, _⟩ := floorIsqrt_bounds a
  have hHi := ceilIsqrt_sq_ge b
  by_cases hCmp : floorIsqrt a ≤ ceilIsqrt b
  · exact hCmp
  · have hGt : ceilIsqrt b + 1 ≤ floorIsqrt a := by omega
    have hMul : (ceilIsqrt b + 1) * (ceilIsqrt b + 1) ≤ floorIsqrt a * floorIsqrt a :=
      Nat.mul_le_mul hGt hGt
    have hSq : ceilIsqrt b * ceilIsqrt b < (ceilIsqrt b + 1) * (ceilIsqrt b + 1) := by
      have : (ceilIsqrt b + 1) * (ceilIsqrt b + 1) =
        ceilIsqrt b * ceilIsqrt b + 2 * ceilIsqrt b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    omega

private theorem ivAbs_lo_le_hi (iv : MicroInterval) (hV : iv.valid = true) :
    (ivAbs iv).lo.toNat ≤ (ivAbs iv).hi.toNat := by
  unfold ivAbs
  rw [hV]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold MicroInterval.valid at hV
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
  rcases hV with ⟨_, hLe⟩
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · unfold microMax
      dsimp only
      split <;> omega

private theorem norm3_origin_cert_true (b : DomainBox4) (hb : b.valid = true) :
    checkFieldCert (.norm3E (.var 0) (.var 1) (.var 2)) b none = true := by
  have hbParts : b.xLo ≤ b.xHi ∧ b.yLo ≤ b.yHi ∧ b.zLo ≤ b.zHi ∧ b.tLo ≤ b.tHi := by
    unfold DomainBox4.valid at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
  rcases hbParts with ⟨hx, hy, hz, _⟩
  unfold checkFieldCert
  rw [hb]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (let jet := FluxDomain.norm3D (coordJet 0 b.xLo b.xHi) (coordJet 1 b.yLo b.yHi) (coordJet 2 b.zLo b.zHi)
    jet.finite && jet.val.valid && jet.lipBounded && validLipScaleFolding jet.lipSpace none) = true
  have hX : coordJet 0 b.xLo b.xHi =
      { val := { lo := b.xLo, hi := b.xHi, finite := true },
        gx := microScale, gy := 0, gz := 0, lipSpace := microScale, lipTime := 0,
        lipBounded := true, finite := true } := by
    unfold coordJet; simp [hx]
  have hY : coordJet 1 b.yLo b.yHi =
      { val := { lo := b.yLo, hi := b.yHi, finite := true },
        gx := 0, gy := microScale, gz := 0, lipSpace := microScale, lipTime := 0,
        lipBounded := true, finite := true } := by
    unfold coordJet; simp [hy]
  have hZ : coordJet 2 b.zLo b.zHi =
      { val := { lo := b.zLo, hi := b.zHi, finite := true },
        gx := 0, gy := 0, gz := microScale, lipSpace := microScale, lipTime := 0,
        lipBounded := true, finite := true } := by
    unfold coordJet; simp [hz]
  dsimp only
  rw [hX, hY, hZ]
  have hVx : ({ lo := b.xLo, hi := b.xHi, finite := true } : MicroInterval).valid = true := by
    unfold MicroInterval.valid; simp [hx]
  have hVy : ({ lo := b.yLo, hi := b.yHi, finite := true } : MicroInterval).valid = true := by
    unfold MicroInterval.valid; simp [hy]
  have hVz : ({ lo := b.zLo, hi := b.zHi, finite := true } : MicroInterval).valid = true := by
    unfold MicroInterval.valid; simp [hz]
  have hLip : schurLip3
      { val := { lo := b.xLo, hi := b.xHi, finite := true }, gx := microScale, gy := 0, gz := 0,
        lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
      { val := { lo := b.yLo, hi := b.yHi, finite := true }, gx := 0, gy := microScale, gz := 0,
        lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
      { val := { lo := b.zLo, hi := b.zHi, finite := true }, gx := 0, gy := 0, gz := microScale,
        lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true } = microScale := by
    unfold schurLip3
    dsimp only
    decide
  have hAx := ivAbs_lo_le_hi { lo := b.xLo, hi := b.xHi, finite := true } hVx
  have hAy := ivAbs_lo_le_hi { lo := b.yLo, hi := b.yHi, finite := true } hVy
  have hAz := ivAbs_lo_le_hi { lo := b.zLo, hi := b.zHi, finite := true } hVz
  have hSqLe :
      (ivAbs { lo := b.xLo, hi := b.xHi, finite := true }).lo.toNat *
        (ivAbs { lo := b.xLo, hi := b.xHi, finite := true }).lo.toNat +
      (ivAbs { lo := b.yLo, hi := b.yHi, finite := true }).lo.toNat *
        (ivAbs { lo := b.yLo, hi := b.yHi, finite := true }).lo.toNat +
      (ivAbs { lo := b.zLo, hi := b.zHi, finite := true }).lo.toNat *
        (ivAbs { lo := b.zLo, hi := b.zHi, finite := true }).lo.toNat ≤
      (ivAbs { lo := b.xLo, hi := b.xHi, finite := true }).hi.toNat *
        (ivAbs { lo := b.xLo, hi := b.xHi, finite := true }).hi.toNat +
      (ivAbs { lo := b.yLo, hi := b.yHi, finite := true }).hi.toNat *
        (ivAbs { lo := b.yLo, hi := b.yHi, finite := true }).hi.toNat +
      (ivAbs { lo := b.zLo, hi := b.zHi, finite := true }).hi.toNat *
        (ivAbs { lo := b.zLo, hi := b.zHi, finite := true }).hi.toNat := by
    have m1 := Nat.mul_le_mul hAx hAx
    have m2 := Nat.mul_le_mul hAy hAy
    have m3 := Nat.mul_le_mul hAz hAz
    omega
  have hSqrtLe := floorIsqrt_le_ceilIsqrt_of_le hSqLe
  change (let j :=
      if !true || !true || !true ||
         !({ lo := b.xLo, hi := b.xHi, finite := true } : MicroInterval).valid ||
         !({ lo := b.yLo, hi := b.yHi, finite := true } : MicroInterval).valid ||
         !({ lo := b.zLo, hi := b.zHi, finite := true } : MicroInterval).valid
      then invalidJet
      else
        let ax := ivAbs { lo := b.xLo, hi := b.xHi, finite := true }
        let ay := ivAbs { lo := b.yLo, hi := b.yHi, finite := true }
        let az := ivAbs { lo := b.zLo, hi := b.zHi, finite := true }
        let sqLo := ax.lo.toNat * ax.lo.toNat + ay.lo.toNat * ay.lo.toNat + az.lo.toNat * az.lo.toNat
        let sqHi := ax.hi.toNat * ax.hi.toNat + ay.hi.toNat * ay.hi.toNat + az.hi.toNat * az.hi.toNat
        {
          val := { lo := Int.ofNat (floorIsqrt sqLo), hi := Int.ofNat (ceilIsqrt sqHi), finite := true }
          gx := ceilIsqrt (microScale * microScale + 0 * 0 + 0 * 0)
          gy := ceilIsqrt (0 * 0 + microScale * microScale + 0 * 0)
          gz := ceilIsqrt (0 * 0 + 0 * 0 + microScale * microScale)
          lipSpace := schurLip3
            { val := { lo := b.xLo, hi := b.xHi, finite := true }, gx := microScale, gy := 0, gz := 0,
              lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
            { val := { lo := b.yLo, hi := b.yHi, finite := true }, gx := 0, gy := microScale, gz := 0,
              lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
            { val := { lo := b.zLo, hi := b.zHi, finite := true }, gx := 0, gy := 0, gz := microScale,
              lipSpace := microScale, lipTime := 0, lipBounded := true, finite := true }
          lipTime := ceilIsqrt (0 * 0 + 0 * 0 + 0 * 0)
          lipBounded := true && true && true
          finite := true
        }
    j.finite && j.val.valid && j.lipBounded && validLipScaleFolding j.lipSpace none) = true
  simp only [hVx, hVy, hVz, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and, hLip]
  have hFold : validLipScaleFolding microScale none = true := by decide
  rw [hFold]
  simp only [Bool.and_true]
  unfold MicroInterval.valid
  simp only [Bool.true_and, decide_eq_true_eq]
  exact Int.ofNat_le.mpr hSqrtLe

-- ============================================================================
-- Section 3: Main Production Contract Theorem (`VerifiedVisualCert`)
-- ============================================================================

/-- **Main Track C3 Theorem:** Production `runtimeVisualCertImpl` (`FieldCert` + `OpticalCert` +
    `SpatialCert`) satisfies ALL 15 laws of `VerifiedVisualCert` with zero `sorry` and zero axioms! -/
theorem verified_visual_cert_runtime : VerifiedVisualCert runtimeVisualCertImpl where
  field_matches := fun _ _ _ => rfl
  inv_lip_matches := fun _ => rfl
  inv_lip_sound := fun lip imm h => floorF12InvLip_sound lip imm h
  inv_lip_complete := fun lip hLo hHi => floorF12InvLip_complete lip hLo hHi
  norm3_origin_ok := fun b hb => norm3_origin_cert_true b hb
  wgsl_err_matches := fun _ => rfl
  bsdf_matches := fun _ => rfl
  bsdf_sound_energy := fun e h => by
    change checkBsdfCert e = true at h
    unfold checkBsdfCert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.2⟩
  mat_box_matches := fun _ => rfl
  resting_matches := fun _ _ _ _ _ => rfl
  disjoint_matches := fun _ _ _ _ _ => rfl
  navigable_matches := fun _ _ _ _ _ => rfl
  nyquist_matches := fun _ _ _ => rfl
  cpu_oracle_matches := fun _ => rfl
  obs_det := fun e box sc => by
    refine ⟨?_, rfl⟩
    intro _
    rfl

end Wrela.Proof.Epoch3.VisualCert
