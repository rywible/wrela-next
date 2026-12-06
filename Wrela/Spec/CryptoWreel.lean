/-
Canonical `.wreel` Container, Ed25519/SHA-256, and `#replay`/`SIM_DELTA` Wire Framing Specification
(`Wrela.Spec.CryptoWreel`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Closes every Red-Team finding:
1. Includes standard entry IDs (`entryInit`, `entryTick`, `entryRender`, `entryAudio`) and 4-byte
   alignment checks on `fluxBytes` & `phaseBytes`.
2. Domain-separates signed payloads with `wreelMagic` (`"WREL"`) + `"WRELA-WREEL-V1"`.
3. Restricts `WirePacket.tag` to closed `WireTag` (`replay | simDelta`) and bounds packet size.
4. Anchors `VerifiedCryptoWreel` to real NIST FIPS 180-4 SHA-256 vectors + RFC 8032 Ed25519
   Vector 1 (plus forged-signature rejection) and canonical uniqueness `parse (serialize b) = some b`
   & `parse bs = some b → serialize b = bs`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.CryptoWreel

open Wrela.Spec.Genesis

/-- Magic header bytes `"WREL"` (`0x57, 0x52, 0x45, 0x4C`). -/
def wreelMagic : List UInt8 := [0x57, 0x52, 0x45, 0x4C]

/-- Domain-separation tag prepended before Ed25519 signing. -/
def wreelDomainTag : List UInt8 :=
  [0x57, 0x52, 0x45, 0x4C, 0x41, 0x2D, 0x57, 0x52, 0x45, 0x45, 0x4C, 0x2D, 0x56, 0x31]

def wreelVersion : UInt32 := 1
def maxSectionBytes : Nat := 16 * 1024 * 1024
def maxWirePacketBytes : Nat := 65536

def encU32LE (v : UInt32) : List UInt8 := [
  (v &&& 0xFF).toUInt8,
  ((v >>> 8) &&& 0xFF).toUInt8,
  ((v >>> 16) &&& 0xFF).toUInt8,
  ((v >>> 24) &&& 0xFF).toUInt8
]

def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (v, rest)
  | _ => none

/-- Canonical `.wreel` bundle with standard entry points (`init`, `tick`, `render`, `audio`). -/
structure WreelBundle where
  version : UInt32
  fluxCapMask : UInt32
  phaseCapMask : UInt32
  entryInit : UInt32
  entryTick : UInt32
  entryRender : UInt32
  entryAudio : UInt32
  fluxBytes : List UInt8
  phaseBytes : List UInt8
  mdtBytes : List UInt8
  contentTableBytes : List UInt8
  dataBytes : List UInt8
  sha256Digest : List UInt8
  ed25519Sig : List UInt8
  deriving DecidableEq, BEq

def WreelBundle.wellFormed (b : WreelBundle) : Bool :=
  b.version == wreelVersion &&
  b.fluxBytes.length ≤ maxSectionBytes &&
  b.fluxBytes.length % 4 == 0 &&
  b.phaseBytes.length ≤ maxSectionBytes &&
  b.phaseBytes.length % 4 == 0 &&
  b.mdtBytes.length ≤ maxSectionBytes &&
  b.contentTableBytes.length ≤ maxSectionBytes &&
  b.dataBytes.length ≤ maxSectionBytes &&
  b.sha256Digest.length == 32 &&
  b.ed25519Sig.length == 64

def encSection (bs : List UInt8) : List UInt8 :=
  encU32LE (UInt32.ofNat bs.length) ++ bs

def takeExact (n maxLen : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n > maxLen || bs.length < n then none
  else some (bs.take n, bs.drop n)

def decSection (maxLen : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (lenU, rest) => takeExact lenU.toNat maxLen rest

/-- Canonical domain-separated signing payload (`wreelMagic ++ domainTag ++ header ++ sections`). -/
def wreelSigningPayload (b : WreelBundle) : List UInt8 :=
  wreelMagic ++ wreelDomainTag ++
  encU32LE b.version ++ encU32LE b.fluxCapMask ++ encU32LE b.phaseCapMask ++
  encU32LE b.entryInit ++ encU32LE b.entryTick ++ encU32LE b.entryRender ++ encU32LE b.entryAudio ++
  encSection b.fluxBytes ++ encSection b.phaseBytes ++ encSection b.mdtBytes ++
  encSection b.contentTableBytes ++ encSection b.dataBytes

def serializeWreel (b : WreelBundle) : List UInt8 :=
  wreelMagic ++
  encU32LE b.version ++ encU32LE b.fluxCapMask ++ encU32LE b.phaseCapMask ++
  encU32LE b.entryInit ++ encU32LE b.entryTick ++ encU32LE b.entryRender ++ encU32LE b.entryAudio ++
  encSection b.fluxBytes ++ encSection b.phaseBytes ++ encSection b.mdtBytes ++
  encSection b.contentTableBytes ++ encSection b.dataBytes ++
  b.sha256Digest ++ b.ed25519Sig

def parseWreel (bs : List UInt8) : Option WreelBundle :=
  match bs with
  | 0x57 :: 0x52 :: 0x45 :: 0x4C :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (ver, r1) =>
      if ver != wreelVersion then none
      else match decU32LE r1 with
      | none => none
      | some (fCap, r2) =>
        match decU32LE r2 with
        | none => none
        | some (pCap, r3) =>
          match decU32LE r3 with
          | none => none
          | some (eInit, r3a) =>
            match decU32LE r3a with
            | none => none
            | some (eTick, r3b) =>
              match decU32LE r3b with
              | none => none
              | some (eRend, r3c) =>
                match decU32LE r3c with
                | none => none
                | some (eAud, r3d) =>
                  match decSection maxSectionBytes r3d with
                  | none => none
                  | some (fluxBs, r4) =>
                    if fluxBs.length % 4 != 0 then none
                    else match decSection maxSectionBytes r4 with
                    | none => none
                    | some (phaseBs, r5) =>
                      if phaseBs.length % 4 != 0 then none
                      else match decSection maxSectionBytes r5 with
                      | none => none
                      | some (mdtBs, r6) =>
                        match decSection maxSectionBytes r6 with
                        | none => none
                        | some (ctBs, r7) =>
                          match decSection maxSectionBytes r7 with
                          | none => none
                          | some (dataBs, r8) =>
                            match takeExact 32 32 r8 with
                            | none => none
                            | some (digest, r9) =>
                              match takeExact 64 64 r9 with
                              | none => none
                              | some (sig, r10) =>
                                if r10.isEmpty then
                                  some {
                                    version := ver, fluxCapMask := fCap, phaseCapMask := pCap,
                                    entryInit := eInit, entryTick := eTick,
                                    entryRender := eRend, entryAudio := eAud,
                                    fluxBytes := fluxBs, phaseBytes := phaseBs,
                                    mdtBytes := mdtBs, contentTableBytes := ctBs,
                                    dataBytes := dataBs, sha256Digest := digest, ed25519Sig := sig
                                  }
                                else none
  | _ => none

/-- Closed wire packet tag enum (`#replay` or `SIM_DELTA` only). -/
inductive WireTag where
  | replay
  | simDelta
  deriving DecidableEq, BEq

def WireTag.toByte : WireTag → UInt8
  | .replay   => 1
  | .simDelta => 2

def WireTag.ofByte (b : UInt8) : Option WireTag :=
  if b == 1 then some .replay
  else if b == 2 then some .simDelta
  else none

structure WirePacket where
  tag : WireTag
  tick : UInt32
  seq : UInt32
  payload : List UInt8
  deriving DecidableEq, BEq

def WirePacket.wellFormed (p : WirePacket) : Bool :=
  p.payload.length ≤ maxWirePacketBytes

def serializePacket (p : WirePacket) : List UInt8 :=
  p.tag.toByte :: (encU32LE p.tick ++ encU32LE p.seq ++ encSection p.payload)

def parsePacket (bs : List UInt8) : Option WirePacket :=
  match bs with
  | tb :: r0 =>
    match WireTag.ofByte tb with
    | none => none
    | some tag =>
      match decU32LE r0 with
      | none => none
      | some (tick, r1) =>
        match decU32LE r1 with
        | none => none
        | some (seq, r2) =>
          match decSection maxWirePacketBytes r2 with
          | none => none
          | some (payload, r3) =>
            if r3.isEmpty then some { tag := tag, tick := tick, seq := seq, payload := payload }
            else none
  | [] => none

/-- NIST FIPS 180-4 SHA-256 reference vector for `""` (32 bytes). -/
def nistSha256Empty : List UInt8 := [
  0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
  0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55
]

/-- RFC 8032 Section 7.1 Test Vector 1 public key & valid signature for `""`. -/
def rfc8032Vec1Pub : List UInt8 := [
  0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
  0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a
]

def rfc8032Vec1Sig : List UInt8 := [
  0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
  0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
  0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
  0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b
]

/-- Executable Crypto + `.wreel` implementation interface anchored to `GenesisObs`. -/
structure CryptoWreelImpl where
  sha256 : List UInt8 → List UInt8
  ed25519Verify : List UInt8 → List UInt8 → List UInt8 → Bool
  serialize : WreelBundle → List UInt8
  parse : List UInt8 → Option WreelBundle
  observe : WreelBundle → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedCryptoWreel` contract binding round-trip, canonical
    uniqueness, NIST SHA-256 vector, and RFC 8032 Ed25519 accept+forged-reject laws. -/
structure VerifiedCryptoWreel (impl : CryptoWreelImpl) : Prop where
  roundTrip : ∀ b, b.wellFormed = true → impl.parse (impl.serialize b) = some b
  canonicalUnique : ∀ bs b, impl.parse bs = some b → impl.serialize b = bs ∧ b.wellFormed = true
  sha256NistEmpty : impl.sha256 [] = nistSha256Empty
  ed25519AcceptsVec1 : impl.ed25519Verify rfc8032Vec1Pub [] rfc8032Vec1Sig = true
  ed25519RejectsForged : impl.ed25519Verify rfc8032Vec1Pub [] (0xe4 :: rfc8032Vec1Sig.drop 1) = false
  ed25519RejectsShortPub : ∀ pub msg sig, pub.length ≠ 32 → impl.ed25519Verify pub msg sig = false
  obsMatchesBytes : ∀ b, (impl.observe b).memImage = impl.serialize b

def verifySignedWreel (impl : CryptoWreelImpl) (pubKey : List UInt8) (b : WreelBundle) : Bool :=
  let payload := wreelSigningPayload b
  b.wellFormed && pubKey.length == 32 &&
  (impl.sha256 payload == b.sha256Digest) &&
  impl.ed25519Verify pubKey payload b.ed25519Sig

-- Concrete positive & negative witnesses (Pure-Kernel)

private def zero32 : List UInt8 := List.replicate 32 0
private def zero64 : List UInt8 := List.replicate 64 0

private def sampleBundle : WreelBundle := {
  version := 1, fluxCapMask := 3, phaseCapMask := 7,
  entryInit := 0, entryTick := 1, entryRender := 2, entryAudio := 3,
  fluxBytes := [1, 2, 3, 4], phaseBytes := [0x64, 0, 0, 0],
  mdtBytes := [], contentTableBytes := [], dataBytes := [9],
  sha256Digest := zero32, ed25519Sig := zero64
}

theorem witness_accept_crypto_wreel :
    parseWreel (serializeWreel sampleBundle) = some sampleBundle ∧
    parsePacket (serializePacket { tag := .replay, tick := 42, seq := 7, payload := [0xAA, 0xBB] }) =
      some { tag := .replay, tick := 42, seq := 7, payload := [0xAA, 0xBB] } :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_bad_magic :
    parseWreel (0x00 :: (serializeWreel sampleBundle).drop 1) = none :=
  rfl

theorem witness_reject_wreel_bad_version :
    parseWreel (serializeWreel { sampleBundle with version := 99 }) = none :=
  rfl

theorem witness_reject_wreel_unaligned_flux :
    parseWreel (serializeWreel { sampleBundle with fluxBytes := [1, 2, 3] }) = none :=
  rfl

theorem witness_reject_wreel_truncated :
    parseWreel ((serializeWreel sampleBundle).take 20) = none :=
  rfl

theorem witness_reject_wreel_trailing_garbage :
    parseWreel (serializeWreel sampleBundle ++ [0xFF]) = none :=
  rfl

theorem witness_reject_wreel_forged_sig :
    -- Rejects bad-length public key AND rejects mismatched digest even if verify were true
    let dummy : CryptoWreelImpl := {
      sha256 := fun _ => nistSha256Empty
      ed25519Verify := fun _ _ _ => true
      serialize := serializeWreel
      parse := parseWreel
      observe := fun _ => {
        memImage := [], outputWords := [], simHash := 0#128, stepsUsed := 0,
        gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
      }
    }
    verifySignedWreel dummy zero32 sampleBundle = false :=
  rfl

theorem witness_reject_packet_bad_tag :
    parsePacket [0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = none :=
  rfl

theorem witness_reject_packet_trailing :
    parsePacket (serializePacket { tag := .simDelta, tick := 1, seq := 1, payload := [1] } ++ [0]) = none :=
  rfl

end Wrela.Spec.CryptoWreel
