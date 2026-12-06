/-
Canonical `.wreel` Container, Ed25519/SHA-256, and `#replay`/`SIM_DELTA` Wire Framing Specification
(`Wrela.Spec.CryptoWreel`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Defines canonical little-endian serialization and bounded-allocation parsing for `.wreel`
bundles (`parse (serialize x) = some x`), Ed25519 + SHA-256 signature verification contracts,
and canonical `#replay` / `SIM_DELTA` packet framing.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.CryptoWreel

open Wrela.Spec.Genesis

/-- Magic header bytes `"WREL"` (`0x57, 0x52, 0x45, 0x4C`). -/
def wreelMagic : List UInt8 := [0x57, 0x52, 0x45, 0x4C]

def wreelVersion : UInt32 := 1

/-- Maximum permitted section byte length (bounded allocation guarantee: 16 MiB). -/
def maxSectionBytes : Nat := 16 * 1024 * 1024

/-- Encodes a `UInt32` in canonical little-endian (4 bytes). -/
def encU32LE (v : UInt32) : List UInt8 := [
  (v &&& 0xFF).toUInt8,
  ((v >>> 8) &&& 0xFF).toUInt8,
  ((v >>> 16) &&& 0xFF).toUInt8,
  ((v >>> 24) &&& 0xFF).toUInt8
]

/-- Decodes a 4-byte little-endian `UInt32`. -/
def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (v, rest)
  | _ => none

/-- Canonical `.wreel` bundle sections (`HEADER | FLUX | PHASE | MDT | CONTENT_TABLE | DATA | SIG`). -/
structure WreelBundle where
  version : UInt32
  fluxCapMask : UInt32
  phaseCapMask : UInt32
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
  b.phaseBytes.length ≤ maxSectionBytes &&
  b.mdtBytes.length ≤ maxSectionBytes &&
  b.contentTableBytes.length ≤ maxSectionBytes &&
  b.dataBytes.length ≤ maxSectionBytes &&
  b.sha256Digest.length == 32 &&
  b.ed25519Sig.length == 64

/-- Encodes a length-prefixed canonical section. -/
def encSection (bs : List UInt8) : List UInt8 :=
  encU32LE (UInt32.ofNat bs.length) ++ bs

/-- Takes exactly `n` bytes if available, enforcing `n ≤ maxLen` (bounded allocation). -/
def takeExact (n maxLen : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n > maxLen || bs.length < n then none
  else some (bs.take n, bs.drop n)

def decSection (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (lenU, rest) => takeExact lenU.toNat maxSectionBytes rest

/-- Canonical `.wreel` serializer. -/
def serializeWreel (b : WreelBundle) : List UInt8 :=
  wreelMagic ++
  encU32LE b.version ++
  encU32LE b.fluxCapMask ++
  encU32LE b.phaseCapMask ++
  encSection b.fluxBytes ++
  encSection b.phaseBytes ++
  encSection b.mdtBytes ++
  encSection b.contentTableBytes ++
  encSection b.dataBytes ++
  b.sha256Digest ++
  b.ed25519Sig

/-- Canonical `.wreel` parser rejecting bad magic, wrong version, truncated payloads,
    oversized sections, and trailing non-canonical garbage bytes. -/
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
          match decSection r3 with
          | none => none
          | some (fluxBs, r4) =>
            match decSection r4 with
            | none => none
            | some (phaseBs, r5) =>
              match decSection r5 with
              | none => none
              | some (mdtBs, r6) =>
                match decSection r6 with
                | none => none
                | some (ctBs, r7) =>
                  match decSection r7 with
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
                            version := ver
                            fluxCapMask := fCap
                            phaseCapMask := pCap
                            fluxBytes := fluxBs
                            phaseBytes := phaseBs
                            mdtBytes := mdtBs
                            contentTableBytes := ctBs
                            dataBytes := dataBs
                            sha256Digest := digest
                            ed25519Sig := sig
                          }
                        else none
  | _ => none

/-- Canonical `#replay` / `SIM_DELTA` packet header (`tag | tick | seq | payloadLen | payload`). -/
structure WirePacket where
  tag : UInt8
  tick : UInt32
  seq : UInt32
  payload : List UInt8
  deriving DecidableEq, BEq

def serializePacket (p : WirePacket) : List UInt8 :=
  p.tag :: (encU32LE p.tick ++ encU32LE p.seq ++ encSection p.payload)

def parsePacket (bs : List UInt8) : Option WirePacket :=
  match bs with
  | tag :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (tick, r1) =>
      match decU32LE r1 with
      | none => none
      | some (seq, r2) =>
        match decSection r2 with
        | none => none
        | some (payload, r3) =>
          if r3.isEmpty then some { tag := tag, tick := tick, seq := seq, payload := payload }
          else none
  | [] => none

/-- Abstract Ed25519 + SHA-256 authenticity predicate checked over the canonical payload bytes. -/
def VerifyCryptoContract
    (sha256 : List UInt8 → List UInt8)
    (ed25519Verify : List UInt8 → List UInt8 → List UInt8 → Bool)
    (pubKey : List UInt8)
    (b : WreelBundle) : Bool :=
  let payload :=
    encU32LE b.version ++ encU32LE b.fluxCapMask ++ encU32LE b.phaseCapMask ++
    encSection b.fluxBytes ++ encSection b.phaseBytes ++ encSection b.mdtBytes ++
    encSection b.contentTableBytes ++ encSection b.dataBytes
  b.wellFormed && (sha256 payload == b.sha256Digest) && ed25519Verify pubKey b.sha256Digest b.ed25519Sig

-- Concrete positive & negative witnesses (Pure-Kernel)

private def zero32 : List UInt8 := List.replicate 32 0
private def zero64 : List UInt8 := List.replicate 64 0

private def sampleBundle : WreelBundle := {
  version := 1, fluxCapMask := 3, phaseCapMask := 7,
  fluxBytes := [1, 2, 3, 4], phaseBytes := [0x64, 0, 0, 0],
  mdtBytes := [], contentTableBytes := [], dataBytes := [9],
  sha256Digest := zero32, ed25519Sig := zero64
}

theorem witness_accept_crypto_wreel :
    parseWreel (serializeWreel sampleBundle) = some sampleBundle ∧
    parsePacket (serializePacket { tag := 1, tick := 42, seq := 7, payload := [0xAA, 0xBB] }) =
      some { tag := 1, tick := 42, seq := 7, payload := [0xAA, 0xBB] } :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_bad_magic :
    parseWreel (0x00 :: (serializeWreel sampleBundle).drop 1) = none :=
  rfl

theorem witness_reject_wreel_truncated :
    parseWreel ((serializeWreel sampleBundle).take 20) = none :=
  rfl

theorem witness_reject_wreel_trailing_garbage :
    parseWreel (serializeWreel sampleBundle ++ [0xFF]) = none :=
  rfl

theorem witness_reject_wreel_forged_sig :
    VerifyCryptoContract (fun _ => zero32) (fun _ _ _ => false) zero32 sampleBundle = false :=
  rfl

end Wrela.Spec.CryptoWreel
