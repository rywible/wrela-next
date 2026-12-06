/-
Canonical `.wreel` & Wire Packet Round-Trip Proofs (`Wrela.Proof.CryptoWreel`).

Verified-SAT Tier (`bv_decide` on `UInt32` LE codec + structural round-trip on `parseWreel`).
-/

import Std.Tactic.BVDecide
import Wrela.Spec.CryptoWreel

namespace Wrela.Proof.CryptoWreel

open Wrela.Spec.CryptoWreel

private theorem le32_roundtrip_bv (v : BitVec 32) :
    let b0 := (v &&& 0xFF#32).truncate 8
    let b1 := ((v >>> 8) &&& 0xFF#32).truncate 8
    let b2 := ((v >>> 16) &&& 0xFF#32).truncate 8
    let b3 := ((v >>> 24) &&& 0xFF#32).truncate 8
    b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) = v := by
  bv_decide

theorem decU32LE_encU32LE (v : UInt32) (rest : List UInt8) :
    decU32LE (encU32LE v ++ rest) = some (v, rest) := by
  unfold encU32LE decU32LE
  simp only [List.cons_append, List.nil_append]
  congr 2
  apply UInt32.eq_of_toBitVec_eq
  exact le32_roundtrip_bv v.toBitVec

theorem takeExact_append (xs ys : List UInt8) (maxLen : Nat) (hle : xs.length ≤ maxLen) :
    takeExact xs.length maxLen (xs ++ ys) = some (xs, ys) := by
  unfold takeExact
  have h1 : ¬(xs.length > maxLen) := Nat.not_lt.mpr hle
  simp [h1]

theorem decSection_encSection (xs ys : List UInt8) (hle : xs.length ≤ maxSectionBytes) :
    decSection (encSection xs ++ ys) = some (xs, ys) := by
  unfold decSection encSection
  rw [List.append_assoc, decU32LE_encU32LE]
  dsimp only
  have hlt : xs.length < 4294967296 := by
    unfold maxSectionBytes at hle; omega
  have htoNat : (UInt32.ofNat xs.length).toNat = xs.length := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  rw [htoNat]
  exact takeExact_append xs ys maxSectionBytes hle

/-- Canonical `.wreel` round-trip: `parseWreel (serializeWreel b) = some b` for every well-formed bundle. -/
theorem parseWreel_serializeWreel (b : WreelBundle) (hwf : b.wellFormed = true) :
    parseWreel (serializeWreel b) = some b := by
  unfold WreelBundle.wellFormed at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨hver, hfl⟩, hph⟩, hmd⟩, hct⟩, hda⟩, hsha⟩, hsig⟩
  unfold serializeWreel parseWreel wreelMagic
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [decU32LE_encU32LE]; dsimp only
  simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  rw [decSection_encSection _ _ hfl]; dsimp only
  rw [decSection_encSection _ _ hph]; dsimp only
  rw [decSection_encSection _ _ hmd]; dsimp only
  rw [decSection_encSection _ _ hct]; dsimp only
  rw [decSection_encSection _ _ hda]; dsimp only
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

theorem parsePacket_serializePacket (p : WirePacket) (hle : p.payload.length ≤ maxSectionBytes) :
    parsePacket (serializePacket p) = some p := by
  unfold serializePacket parsePacket
  simp only [List.append_assoc]
  rw [decU32LE_encU32LE]; dsimp only
  rw [decU32LE_encU32LE]; dsimp only
  have h' : encSection p.payload = encSection p.payload ++ [] := by simp
  rw [h', decSection_encSection _ _ hle]; dsimp only
  simp

end Wrela.Proof.CryptoWreel
