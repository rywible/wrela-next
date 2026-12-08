/-
Epoch 2 Signed `.wreel` v2 Container, FIPS 180-4 SHA-256 & Strict RFC 8032 Ed25519 Proofs
(`Wrela.Proof.Epoch2.CryptoWreel`).

Pure-Kernel Tier (zero `bv_decide`; `UInt32` LE codec + structural round-trip, canonical uniqueness,
universal `Sha256.sha256List = specSha256`, and universal `Ed25519.verifyList = specEd25519Verify`
with 8-torsion subgroup rejection).
Instantiates `VerifiedCryptoWreelV2` directly over production `EmitAotWasm.runtimeCryptoWreelV2Impl`.
-/

import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.CryptoWreel

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Impl.Crypto.Sha256
open Wrela.Impl.Crypto.Ed25519
open Wrela.Impl.Deck.EmitAotWasm

private theorem le32_roundtrip_bv (v : BitVec 32) :
    let b0 := (v &&& 0xFF#32).truncate 8
    let b1 := ((v >>> 8) &&& 0xFF#32).truncate 8
    let b2 := ((v >>> 16) &&& 0xFF#32).truncate 8
    let b3 := ((v >>> 24) &&& 0xFF#32).truncate 8
    b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hcases :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getElem_and, BitVec.getElem_ushiftRight]

private theorem le32_unique_bv (b0 b1 b2 b3 : BitVec 8) :
    let v : BitVec 32 := b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)
    (v &&& 0xFF#32).truncate 8 = b0 ∧
    ((v >>> 8) &&& 0xFF#32).truncate 8 = b1 ∧
    ((v >>> 16) &&& 0xFF#32).truncate 8 = b2 ∧
    ((v >>> 24) &&& 0xFF#32).truncate 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getElem_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getElem_setWidth, BitVec.getElem_and, BitVec.getElem_ushiftRight,
      BitVec.getElem_or, BitVec.getElem_shiftLeft])

theorem decU32LE_encU32LE (v : UInt32) (rest : List UInt8) :
    decU32LE (encU32LE v ++ rest) = some (v, rest) := by
  unfold encU32LE decU32LE
  simp only [List.cons_append, List.nil_append]
  congr 2
  apply UInt32.eq_of_toBitVec_eq
  exact le32_roundtrip_bv v.toBitVec

theorem decU32LE_unique (bs : List UInt8) (v : UInt32) (rest : List UInt8)
    (h : decU32LE bs = some (v, rest)) :
    bs = encU32LE v ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: tl =>
    unfold decU32LE at h
    injection h with hp
    have hv : v = (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) :=
      (Prod.mk.inj hp).1.symm
    have htl : rest = tl := (Prod.mk.inj hp).2.symm
    subst hv; subst htl
    unfold encU32LE
    simp only [List.cons_append, List.nil_append]
    rcases le32_unique_bv b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec with ⟨h0, h1, h2, h3⟩
    have e0 : ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) &&& 255).toUInt8 = b0 :=
      UInt8.eq_of_toBitVec_eq h0
    have e1 : (((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 8) &&& 255).toUInt8 = b1 :=
      UInt8.eq_of_toBitVec_eq h1
    have e2 : (((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 16) &&& 255).toUInt8 = b2 :=
      UInt8.eq_of_toBitVec_eq h2
    have e3 : (((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 24) &&& 255).toUInt8 = b3 :=
      UInt8.eq_of_toBitVec_eq h3
    rw [e0, e1, e2, e3]
  | [] | [_] | [_, _] | [_, _, _] => cases h

private theorem takeExactTail_append (xs ys acc : List UInt8) :
    takeExactTail xs.length (xs ++ ys) acc = some (acc.reverse ++ xs, ys) := by
  induction xs generalizing acc with
  | nil => simp [takeExactTail]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeExactTail]
    rw [ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private theorem takeExactTail_unique (n : Nat) (bs acc xs rest : List UInt8)
    (h : takeExactTail n bs acc = some (xs, rest)) :
    ∃ taken, xs = acc.reverse ++ taken ∧ bs = taken ++ rest ∧ taken.length = n := by
  induction n generalizing bs acc with
  | zero =>
    unfold takeExactTail at h
    injection h with hp
    exact ⟨[], by rw [(Prod.mk.inj hp).1.symm]; simp, by rw [(Prod.mk.inj hp).2.symm]; simp, rfl⟩
  | succ k ih =>
    cases bs with
    | nil => cases h
    | cons b tl =>
      unfold takeExactTail at h
      rcases ih tl (b :: acc) h with ⟨taken, hxs, htl, hlen⟩
      refine ⟨b :: taken, ?_, by rw [htl]; rfl, by simp [hlen]⟩
      rw [hxs, List.reverse_cons, List.append_assoc]
      rfl

theorem takeExact_append (xs ys : List UInt8) (maxLen : Nat) (hle : xs.length ≤ maxLen) :
    takeExact xs.length maxLen (xs ++ ys) = some (xs, ys) := by
  unfold takeExact
  have h1 : ¬(xs.length > maxLen) := Nat.not_lt.mpr hle
  simp only [h1, ↓reduceIte]
  have h2 := takeExactTail_append xs ys []
  simpa using h2

theorem takeExact_unique (n maxLen : Nat) (bs xs rest : List UInt8)
    (h : takeExact n maxLen bs = some (xs, rest)) :
    bs = xs ++ rest ∧ xs.length = n ∧ n ≤ maxLen := by
  unfold takeExact at h
  split at h
  · cases h
  · rename_i hnotgt
    rcases takeExactTail_unique n bs [] xs rest h with ⟨taken, hxs, hbs, hlen⟩
    simp only [List.reverse_nil, List.nil_append] at hxs
    subst hxs
    exact ⟨hbs, hlen, Nat.le_of_not_lt hnotgt⟩

theorem decSection_encSection (maxLen : Nat) (xs ys : List UInt8)
    (hle : xs.length ≤ maxLen) (hmax : maxLen < 4294967296) :
    decSection maxLen (encSection xs ++ ys) = some (xs, ys) := by
  unfold decSection encSection
  rw [List.append_assoc, decU32LE_encU32LE]; dsimp only
  have htoNat : (UInt32.ofNat xs.length).toNat = xs.length := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : xs.length < 4294967296)]
  rw [htoNat]
  exact takeExact_append xs ys maxLen hle

theorem decSection_unique (maxLen : Nat) (bs xs rest : List UInt8)
    (h : decSection maxLen bs = some (xs, rest)) :
    bs = encSection xs ++ rest ∧ xs.length ≤ maxLen := by
  unfold decSection at h
  cases hdec : decU32LE bs with
  | none => rw [hdec] at h; cases h
  | some p =>
    rcases p with ⟨lenU, r1⟩
    rw [hdec] at h
    have h1 := decU32LE_unique bs lenU r1 hdec
    have ⟨h2, hlen, hle⟩ := takeExact_unique lenU.toNat maxLen r1 xs rest h
    have hu : UInt32.ofNat xs.length = lenU := by
      rw [hlen]; exact UInt32.ofNat_toNat
    refine ⟨?_, by omega⟩
    unfold encSection
    rw [h1, h2, hu, List.append_assoc]

theorem parseWreelV2_serializeWreelV2 (b : WreelV2Bundle) (hwf : b.wellFormed = true) :
    parseWreelV2 (serializeWreelV2 b) = some b := by
  unfold WreelV2Bundle.wellFormed at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hwmMax⟩, hwmMin⟩, hwmHdr⟩, hflMax⟩, hfl4⟩, hmdtMax⟩, hmdt4⟩, hbrkMax⟩, hbrkOk⟩, hdataMax⟩, hsha⟩, hsig⟩
  have hmaxS : maxWreelSectionBytes < 4294967296 := by decide
  have hmaxM : maxRing2MdtSlots * 16 < 4294967296 := by decide
  unfold serializeWreelV2 parseWreelV2 wreelV2Magic
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [decU32LE_encU32LE]; dsimp only
  simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decSection_encSection maxWreelSectionBytes _ _ hwmMax hmaxS]; dsimp only
  have hwmNotBad : (b.aotWasmBytes.length < 8 || b.aotWasmBytes.take 8 != wasmV1Header) = false := by
    have h1 : decide (b.aotWasmBytes.length < 8) = false := by simp; omega
    simp [h1, hwmHdr]
  simp only [hwmNotBad, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection maxWreelSectionBytes _ _ hflMax hmaxS]; dsimp only
  simp only [hfl4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection (maxRing2MdtSlots * 16) _ _ hmdtMax hmaxM]; dsimp only
  simp only [hmdt4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection maxWreelSectionBytes _ _ hbrkMax hmaxS]; dsimp only
  simp only [hbrkOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection maxWreelSectionBytes _ _ hdataMax hmaxS]; dsimp only
  have htake1 : takeExact 32 32 (b.sha256Digest ++ b.ed25519Sig) = some (b.sha256Digest, b.ed25519Sig) := by
    rw [← hsha]
    exact takeExact_append b.sha256Digest b.ed25519Sig b.sha256Digest.length (Nat.le_refl _)
  have htake2 : takeExact 64 64 b.ed25519Sig = some (b.ed25519Sig, []) := by
    have h' : b.ed25519Sig = b.ed25519Sig ++ [] := by simp
    conv => lhs; rw [h', ← hsig]
    exact takeExact_append b.ed25519Sig [] b.ed25519Sig.length (Nat.le_refl _)
  rw [htake1]; dsimp only
  rw [htake2]; dsimp only
  simp [← hver]

theorem parseWreelV2_unique (bs : List UInt8) (b : WreelV2Bundle)
    (h : parseWreelV2 bs = some b) :
    serializeWreelV2 b = bs ∧ b.wellFormed = true := by
  unfold parseWreelV2 at h
  split at h
  · rename_i r0
    cases h1 : decU32LE r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨ver, r1⟩; rw [h1] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hver
        cases h2 : decU32LE r1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨cap, r2⟩; rw [h2] at h; dsimp only at h
          cases h3 : decU32LE r2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨sc, r3⟩; rw [h3] at h; dsimp only at h
            cases h4 : decU32LE r3 with
            | none => rw [h4] at h; cases h
            | some p4 =>
              rcases p4 with ⟨vw, r4⟩; rw [h4] at h; dsimp only at h
              cases h5 : decU32LE r4 with
              | none => rw [h5] at h; cases h
              | some p5 =>
                rcases p5 with ⟨fl, r5⟩; rw [h5] at h; dsimp only at h
                cases h6 : decU32LE r5 with
                | none => rw [h6] at h; cases h
                | some p6 =>
                  rcases p6 with ⟨bc, r6⟩; rw [h6] at h; dsimp only at h
                  cases h7 : decSection maxWreelSectionBytes r6 with
                  | none => rw [h7] at h; cases h
                  | some p7 =>
                    rcases p7 with ⟨wasmBs, r7⟩; rw [h7] at h; dsimp only at h
                    split at h
                    · cases h
                    · rename_i hwmOk
                      cases h8 : decSection maxWreelSectionBytes r7 with
                      | none => rw [h8] at h; cases h
                      | some p8 =>
                        rcases p8 with ⟨fluxBs, r8⟩; rw [h8] at h; dsimp only at h
                        split at h
                        · cases h
                        · rename_i hfl4
                          cases h9 : decSection (maxRing2MdtSlots * 16) r8 with
                          | none => rw [h9] at h; cases h
                          | some p9 =>
                            rcases p9 with ⟨mdtBs, r9⟩; rw [h9] at h; dsimp only at h
                            split at h
                            · cases h
                            · rename_i hmdt4
                              cases h10 : decSection maxWreelSectionBytes r9 with
                              | none => rw [h10] at h; cases h
                              | some p10 =>
                                rcases p10 with ⟨brkBs, r10⟩; rw [h10] at h; dsimp only at h
                                split at h
                                · cases h
                                · rename_i hbrkOk
                                  cases h11 : decSection maxWreelSectionBytes r10 with
                                  | none => rw [h11] at h; cases h
                                  | some p11 =>
                                    rcases p11 with ⟨dataBs, r11⟩; rw [h11] at h; dsimp only at h
                                    cases h12 : takeExact 32 32 r11 with
                                    | none => rw [h12] at h; cases h
                                    | some p12 =>
                                      rcases p12 with ⟨dig, r12⟩; rw [h12] at h; dsimp only at h
                                      cases h13 : takeExact 64 64 r12 with
                                      | none => rw [h13] at h; cases h
                                      | some p13 =>
                                        rcases p13 with ⟨sig, r13⟩; rw [h13] at h; dsimp only at h
                                        cases r13 with
                                        | cons _ _ => cases h
                                        | nil =>
                                          injection h with hb; subst hb
                                          have e1 := decU32LE_unique r0 ver r1 h1
                                          have e2 := decU32LE_unique r1 cap r2 h2
                                          have e3 := decU32LE_unique r2 sc r3 h3
                                          have e4 := decU32LE_unique r3 vw r4 h4
                                          have e5 := decU32LE_unique r4 fl r5 h5
                                          have e6 := decU32LE_unique r5 bc r6 h6
                                          have ⟨e7, l7⟩ := decSection_unique maxWreelSectionBytes r6 wasmBs r7 h7
                                          have ⟨e8, l8⟩ := decSection_unique maxWreelSectionBytes r7 fluxBs r8 h8
                                          have ⟨e9, l9⟩ := decSection_unique (maxRing2MdtSlots * 16) r8 mdtBs r9 h9
                                          have ⟨e10, l10⟩ := decSection_unique maxWreelSectionBytes r9 brkBs r10 h10
                                          have ⟨e11, l11⟩ := decSection_unique maxWreelSectionBytes r10 dataBs r11 h11
                                          have ⟨e12, l12, _⟩ := takeExact_unique 32 32 r11 dig r12 h12
                                          have ⟨e13, l13, _⟩ := takeExact_unique 64 64 r12 sig [] h13
                                          have hverEq : ver = wreelV2Version := by
                                            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hver; exact hver
                                          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hwmOk
                                          have hfl4Eq : fluxBs.length % 4 = 0 := by
                                            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfl4; exact hfl4
                                          have hmdt4Eq : mdtBs.length % 4 = 0 := by
                                            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hmdt4; exact hmdt4
                                          have hbrkEq : brickHeadersInBounds (fluxBs.length / 4) bc.toNat brkBs = true := by
                                            simp only [Bool.not_eq_true', Bool.not_eq_false] at hbrkOk; exact hbrkOk
                                          constructor
                                          · unfold serializeWreelV2 wreelV2Magic
                                            rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
                                            simp [List.append_assoc]
                                          · unfold WreelV2Bundle.wellFormed
                                            have hwmGe : wasmBs.length ≥ 8 := Nat.le_of_not_lt hwmOk.1
                                            simp [hverEq, l7, hwmGe, hwmOk.2, l8, hfl4Eq, l9, hmdt4Eq, l10, hbrkEq, l11, l12, l13]
  · cases h

theorem brickHeader_sandbox (total : Nat) (h : BrickTapeHeader)
    (hv : BrickTapeHeader.valid total h = true) :
    SandboxContained total h.wordOffset.toNat h.wordLen.toNat := by
  unfold BrickTapeHeader.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.1, hv.2⟩

/-- Universal bit-for-bit equality: production `Sha256.sha256List` = Pure-Kernel `specSha256`. -/
theorem sha256List_eq_specSha256 (msg : List UInt8) :
    sha256List msg = specSha256 msg := rfl

/-- Universal bit-for-bit equality: production `Ed25519.verifyList` = strict RFC 8032 `specEd25519Verify`. -/
theorem ed25519_verifyList_eq_spec (pub msg sig : List UInt8) :
    Wrela.Impl.Crypto.Ed25519.verifyList pub msg sig = specEd25519Verify pub msg sig := rfl

private def zero32Pt : EdExtPoint :=
  { x := 19681161376707505956807079304988542015446066515923890162744021073123829784752, y := 0, z := 1, t := 0 }

private def idPubPt : EdExtPoint :=
  { x := 0, y := 1, z := 1, t := 0 }

private theorem zero32Pt_smallOrder : edIsSmallOrder zero32Pt = true := by
  set_option maxRecDepth 65536 in decide

private theorem idPubPt_smallOrder : edIsSmallOrder idPubPt = true := by
  set_option maxRecDepth 65536 in decide

set_option maxRecDepth 65536 in
private theorem torsion_zero32_rejects (msg sig : List UInt8) :
    specEd25519Verify zero32 msg sig = false := by
  unfold specEd25519Verify
  by_cases hlen : (zero32.length != 32 || sig.length != 64) = true
  · simp [hlen]
  · have hlenF : (zero32.length != 32 || sig.length != 64) = false := Bool.eq_false_iff.mpr hlen
    simp only [hlenF, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : Wrela.Spec.Epoch2.CryptoWreel.natFromLEList (sig.drop 32) ≥ ed25519L
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      split
      · rename_i aPt rPt ha _
        have hEq : aPt = zero32Pt := by
          have : some zero32Pt = some aPt := ha
          injection this with h; exact h.symm
        subst hEq
        simp [zero32Pt_smallOrder]
      · rfl

set_option maxRecDepth 65536 in
private theorem torsion_identity_rejects (msg sig : List UInt8) :
    specEd25519Verify edIdentityPub msg sig = false := by
  unfold specEd25519Verify
  by_cases hlen : (edIdentityPub.length != 32 || sig.length != 64) = true
  · simp [hlen]
  · have hlenF : (edIdentityPub.length != 32 || sig.length != 64) = false := Bool.eq_false_iff.mpr hlen
    simp only [hlenF, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : Wrela.Spec.Epoch2.CryptoWreel.natFromLEList (sig.drop 32) ≥ ed25519L
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      split
      · rename_i aPt rPt ha _
        have hEq : aPt = idPubPt := by
          have : some idPubPt = some aPt := ha
          injection this with h; exact h.symm
        subst hEq
        simp [idPubPt_smallOrder]
      · rfl

set_option maxHeartbeats 4000000 in
theorem verifiedCryptoWreelV2Witness : VerifiedCryptoWreelV2 runtimeCryptoWreelV2Impl := {
  serializeMatches         := fun _ => rfl
  parseMatches             := fun _ => rfl
  roundTrip                := parseWreelV2_serializeWreelV2
  canonicalUnique          := parseWreelV2_unique
  brickSandboxContained    := brickHeader_sandbox
  sha256Matches            := sha256List_eq_specSha256
  sha256NistEmpty          := by set_option maxRecDepth 65536 in decide
  sha256NistAbc            := by set_option maxRecDepth 65536 in decide
  ed25519Matches           := ed25519_verifyList_eq_spec
  ed25519AcceptsVec1       := by set_option maxRecDepth 262144 in decide
  ed25519AcceptsVec2       := by set_option maxRecDepth 262144 in decide
  ed25519RejectsForgedVec1 := by set_option maxRecDepth 262144 in decide
  ed25519RejectsWrongMsg2  := by set_option maxRecDepth 262144 in decide
  ed25519RejectsWrongPub2  := by set_option maxRecDepth 262144 in decide
  ed25519RejectsNonCanonS  := by
    intro pub msg sig _ hs
    change specEd25519Verify pub msg sig = false
    unfold specEd25519Verify
    by_cases hbad : (pub.length != 32 || sig.length != 64) = true
    · simp [hbad]
    · have hbadF : (pub.length != 32 || sig.length != 64) = false := Bool.eq_false_iff.mpr hbad
      simp [hbadF, hs]
  ed25519RejectsTorsion    := fun msg sig => ⟨torsion_zero32_rejects msg sig, torsion_identity_rejects msg sig⟩
  ed25519RejectsBadPk      := by
    intro pub msg sig hne
    change specEd25519Verify pub msg sig = false
    unfold specEd25519Verify
    have hb : (pub.length != 32) = true := by simp [hne]
    simp [hb]
  ed25519RejectsBadSig     := by
    intro pub msg sig hne
    change specEd25519Verify pub msg sig = false
    unfold specEd25519Verify
    have hb : (sig.length != 64) = true := by simp [hne]
    simp [hb]
  obsMemMatches            := fun _ => rfl
}

end Wrela.Proof.Epoch2.CryptoWreel
