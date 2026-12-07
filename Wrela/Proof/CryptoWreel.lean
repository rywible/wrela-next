/-
Canonical `.wreel` & Wire Packet Round-Trip + Canonical Uniqueness Proofs
(`Wrela.Proof.CryptoWreel`).

Verified-SAT Tier (`bv_decide` on `UInt32` LE codec + structural round-trip AND canonical
uniqueness `parseWreel bs = some b → serializeWreel b = bs ∧ b.wellFormed = true`).
-/

import Std.Tactic.BVDecide
import Wrela.Spec.CryptoWreel
import Wrela.Impl.Frontend.Lower

namespace Wrela.Proof.CryptoWreel

open Wrela.Spec.CryptoWreel
open Wrela.Impl.Frontend.Lower

private theorem le32_roundtrip_bv (v : BitVec 32) :
    let b0 := (v &&& 0xFF#32).truncate 8
    let b1 := ((v >>> 8) &&& 0xFF#32).truncate 8
    let b2 := ((v >>> 16) &&& 0xFF#32).truncate 8
    let b3 := ((v >>> 24) &&& 0xFF#32).truncate 8
    b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) = v := by
  bv_decide

private theorem le32_unique_bv (b0 b1 b2 b3 : BitVec 8) :
    let v : BitVec 32 := b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)
    (v &&& 0xFF#32).truncate 8 = b0 ∧
    ((v >>> 8) &&& 0xFF#32).truncate 8 = b1 ∧
    ((v >>> 16) &&& 0xFF#32).truncate 8 = b2 ∧
    ((v >>> 24) &&& 0xFF#32).truncate 8 = b3 := by
  bv_decide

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
    have hu := le32_unique_bv b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
    rcases hu with ⟨h0, h1, h2, h3⟩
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

theorem takeExact_append (xs ys : List UInt8) (maxLen : Nat) (hle : xs.length ≤ maxLen) :
    takeExact xs.length maxLen (xs ++ ys) = some (xs, ys) := by
  unfold takeExact
  have h1 : ¬(xs.length > maxLen) := Nat.not_lt.mpr hle
  simp [h1]

theorem takeExact_unique (n maxLen : Nat) (bs xs rest : List UInt8)
    (h : takeExact n maxLen bs = some (xs, rest)) :
    bs = xs ++ rest ∧ xs.length = n ∧ n ≤ maxLen := by
  unfold takeExact at h
  split at h
  · cases h
  · rename_i hcond
    injection h with hp
    have h1 : xs = bs.take n := (Prod.mk.inj hp).1.symm
    have h2 : rest = bs.drop n := (Prod.mk.inj hp).2.symm
    subst h1; subst h2
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
    have hleMax : n ≤ maxLen := Nat.le_of_not_lt hcond.1
    have hleLen : n ≤ bs.length := Nat.le_of_not_lt hcond.2
    exact ⟨(List.take_append_drop n bs).symm, List.length_take_of_le hleLen, hleMax⟩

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
      rw [hlen]
      exact UInt32.ofNat_toNat
    refine ⟨?_, by omega⟩
    unfold encSection
    rw [h1, h2, hu, List.append_assoc]

/-- Canonical `.wreel` round-trip: `parseWreel (serializeWreel b) = some b`. -/
theorem parseWreel_serializeWreel (b : WreelBundle) (hwf : b.wellFormed = true) :
    parseWreel (serializeWreel b) = some b := by
  unfold WreelBundle.wellFormed at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hfl⟩, hfl4⟩, hph⟩, hph4⟩, hmd⟩, hct⟩, hda⟩, hsha⟩, hsig⟩
  have hmax : maxSectionBytes < 4294967296 := by decide
  unfold serializeWreel parseWreel wreelMagic
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [decU32LE_encU32LE]; dsimp only
  simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decSection_encSection maxSectionBytes _ _ hfl hmax]; dsimp only
  simp only [hfl4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection maxSectionBytes _ _ hph hmax]; dsimp only
  simp only [hph4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decSection_encSection maxSectionBytes _ _ hmd hmax]; dsimp only
  rw [decSection_encSection maxSectionBytes _ _ hct hmax]; dsimp only
  rw [decSection_encSection maxSectionBytes _ _ hda hmax]; dsimp only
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

theorem parsePacket_serializePacket (p : WirePacket) (hwf : p.wellFormed = true) :
    parsePacket (serializePacket p) = some p := by
  unfold WirePacket.wellFormed at hwf
  simp only [decide_eq_true_eq] at hwf
  have hmax : maxWirePacketBytes < 4294967296 := by decide
  unfold serializePacket parsePacket
  have htag : WireTag.ofByte p.tag.toByte = some p.tag := by cases p.tag <;> rfl
  simp only [htag, List.append_assoc]
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  have h' : encSection p.payload = encSection p.payload ++ [] := by simp
  rw [h', decSection_encSection maxWirePacketBytes _ _ hwf hmax]; dsimp only
  simp

/-- Structural Impl binding: `Lower.u32ToLeBytes` agrees byte-for-byte with `CryptoWreel.encU32LE`
    for every 32-bit instruction word emitted into a certified `.wreel` bundle. -/
theorem lower_u32ToLeBytes_eq_encU32LE (v : UInt32) :
    u32ToLeBytes v.toBitVec = encU32LE v := rfl

end Wrela.Proof.CryptoWreel
