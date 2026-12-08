/-
Epoch 2 Signed `.wreel` Bundle Container & Wire Framing Specification
(`Wrela.Spec.Epoch2.CryptoWreel`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.FluxV2Isa}` only).
Defines the Epoch 2 `.wreel` v2 container (`WR2L` magic, version 2, domain-separated `"WRELA-WREEL-V2"`):
- Signed AOT Core WASM 2.0 + SIMD128 CPU section (`\0asm\1\0\0\0` magic + version)
- `4 B`-aligned `FluxV2` GPU bytecode tape section
- `4 B`-aligned Ring 2 PGO MDT macro table (`<= 30` slots)
- Per-brick `8 B` `(offset, len)` pruned sub-tape directory (bounds-checked `0 < len ≤ maxTraceVmProgOps`
  and `offset + len ≤ totalFluxWords`, anchored to `Genesis.SandboxContained`)
- `#replay` / `SIM_DELTA` wire packet framing (`WireTag`, `WirePacket`)
- Pure-Kernel FIPS 180-4 SHA-256 (`specSha256`) and strict RFC 8032 Ed25519 (`specEd25519Verify`,
  enforcing canonical `S < L` and rejecting ALL 8 small-order torsion points via `8 * P = O`),
  binding `impl.sha256` and `impl.ed25519Verify` universally with zero lookup-table backdoors.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.FluxV2Isa

namespace Wrela.Spec.Epoch2.CryptoWreel

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.FluxV2Isa

/-- Magic header bytes `"WR2L"` (`0x57, 0x52, 0x32, 0x4C`). -/
def wreelV2Magic : List UInt8 := [0x57, 0x52, 0x32, 0x4C]

/-- Canonical Core WASM 2.0 binary magic + version 1 (`\0asm\1\0\0\0`). -/
def wasmV1Header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Domain-separation tag `"WRELA-WREEL-V2"` prepended before Ed25519 signing. -/
def wreelV2DomainTag : List UInt8 :=
  [0x57, 0x52, 0x45, 0x4C, 0x41, 0x2D, 0x57, 0x52, 0x45, 0x45, 0x4C, 0x2D, 0x56, 0x32]

def wreelV2Version : UInt32 := 2
def maxWreelSectionBytes : Nat := 16 * 1024 * 1024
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

def encSection (bs : List UInt8) : List UInt8 :=
  encU32LE (UInt32.ofNat bs.length) ++ bs

/-- Tail-recursive exact byte-slice extractor (`O(n)`, zero stack overflow on large sections). -/
def takeExactTail : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, b :: rest, acc => takeExactTail n rest (b :: acc)
  | _ + 1, [], _ => none

def takeExact (n maxLen : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n > maxLen then none
  else takeExactTail n bs []

def decSection (maxLen : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (lenU, rest) => takeExact lenU.toNat maxLen rest

/-- Per-brick `8 B` `(offset, len)` header referencing compacted `4 B` `FluxV2` sub-tapes. -/
structure BrickTapeHeader where
  wordOffset : UInt32
  wordLen    : UInt32
  deriving DecidableEq, BEq

/-- Enforces non-empty sub-tape (`0 < wordLen`), `sh_prog` SRAM ceiling (`wordLen ≤ maxTraceVmProgOps`),
    and exact `Genesis.SandboxContained` bounds (`wordOffset + wordLen ≤ totalFluxWords`) in `Nat`. -/
def BrickTapeHeader.valid (totalFluxWords : Nat) (h : BrickTapeHeader) : Bool :=
  decide (0 < h.wordLen.toNat) &&
  decide (h.wordLen.toNat ≤ maxTraceVmProgOps) &&
  decide (h.wordOffset.toNat + h.wordLen.toNat ≤ totalFluxWords)

/-- Streaming bounds check over every `8 B` `(wordOffset, wordLen)` entry in `brickHdrBytes`. -/
def brickHeadersInBoundsAux (totalFluxWords : Nat) : Nat → List UInt8 → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | rem + 1, bs =>
    match decU32LE bs with
    | none => false
    | some (wOff, r1) =>
      match decU32LE r1 with
      | none => false
      | some (wLen, r2) =>
        if BrickTapeHeader.valid totalFluxWords { wordOffset := wOff, wordLen := wLen } then
          brickHeadersInBoundsAux totalFluxWords rem r2
        else false

def brickHeadersInBounds (totalFluxWords count : Nat) (bs : List UInt8) : Bool :=
  if bs.length != count * 8 then false
  else brickHeadersInBoundsAux totalFluxWords count bs

/-- Epoch 2 `.wreel` bundle containing AOT WASM 2.0 + SIMD128 CPU code and `4 B` `FluxV2` GPU tapes. -/
structure WreelV2Bundle where
  version       : UInt32
  capMask       : UInt32
  sceneId       : UInt32
  viewId        : UInt32
  flags         : UInt32
  brickCount    : UInt32
  aotWasmBytes  : List UInt8
  fluxV2Bytes   : List UInt8
  mdtBytes      : List UInt8
  brickHdrBytes : List UInt8
  dataBytes     : List UInt8
  sha256Digest  : List UInt8
  ed25519Sig    : List UInt8
  deriving DecidableEq, BEq

def WreelV2Bundle.wellFormed (b : WreelV2Bundle) : Bool :=
  b.version == wreelV2Version &&
  b.aotWasmBytes.length ≤ maxWreelSectionBytes &&
  b.aotWasmBytes.length ≥ 8 &&
  b.aotWasmBytes.take 8 == wasmV1Header &&
  b.fluxV2Bytes.length ≤ maxWreelSectionBytes &&
  b.fluxV2Bytes.length % 4 == 0 &&
  b.mdtBytes.length ≤ maxRing2MdtSlots * 16 &&
  b.mdtBytes.length % 4 == 0 &&
  b.brickHdrBytes.length ≤ maxWreelSectionBytes &&
  brickHeadersInBounds (b.fluxV2Bytes.length / 4) b.brickCount.toNat b.brickHdrBytes &&
  b.dataBytes.length ≤ maxWreelSectionBytes &&
  b.sha256Digest.length == 32 &&
  b.ed25519Sig.length == 64

/-- Canonical domain-separated signing payload (`wreelV2Magic ++ domainTag ++ header ++ sections`). -/
def wreelV2SigningPayload (b : WreelV2Bundle) : List UInt8 :=
  wreelV2Magic ++ wreelV2DomainTag ++
  encU32LE b.version ++ encU32LE b.capMask ++ encU32LE b.sceneId ++
  encU32LE b.viewId ++ encU32LE b.flags ++ encU32LE b.brickCount ++
  encSection b.aotWasmBytes ++ encSection b.fluxV2Bytes ++ encSection b.mdtBytes ++
  encSection b.brickHdrBytes ++ encSection b.dataBytes

def serializeWreelV2 (b : WreelV2Bundle) : List UInt8 :=
  wreelV2Magic ++
  encU32LE b.version ++ encU32LE b.capMask ++ encU32LE b.sceneId ++
  encU32LE b.viewId ++ encU32LE b.flags ++ encU32LE b.brickCount ++
  encSection b.aotWasmBytes ++ encSection b.fluxV2Bytes ++ encSection b.mdtBytes ++
  encSection b.brickHdrBytes ++ encSection b.dataBytes ++
  b.sha256Digest ++ b.ed25519Sig

def parseWreelV2 (bs : List UInt8) : Option WreelV2Bundle :=
  match bs with
  | 0x57 :: 0x52 :: 0x32 :: 0x4C :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (ver, r1) =>
      if ver != wreelV2Version then none
      else match decU32LE r1 with
      | none => none
      | some (cap, r2) =>
        match decU32LE r2 with
        | none => none
        | some (sc, r3) =>
          match decU32LE r3 with
          | none => none
          | some (vw, r4) =>
            match decU32LE r4 with
            | none => none
            | some (fl, r5) =>
              match decU32LE r5 with
              | none => none
              | some (bc, r6) =>
                match decSection maxWreelSectionBytes r6 with
                | none => none
                | some (wasmBs, r7) =>
                  if wasmBs.length < 8 || wasmBs.take 8 != wasmV1Header then none
                  else match decSection maxWreelSectionBytes r7 with
                  | none => none
                  | some (fluxBs, r8) =>
                    if fluxBs.length % 4 != 0 then none
                    else match decSection (maxRing2MdtSlots * 16) r8 with
                    | none => none
                    | some (mdtBs, r9) =>
                      if mdtBs.length % 4 != 0 then none
                      else match decSection maxWreelSectionBytes r9 with
                      | none => none
                      | some (brkBs, r10) =>
                        if !brickHeadersInBounds (fluxBs.length / 4) bc.toNat brkBs then none
                        else match decSection maxWreelSectionBytes r10 with
                        | none => none
                        | some (dataBs, r11) =>
                          match takeExact 32 32 r11 with
                          | none => none
                          | some (dig, r12) =>
                            match takeExact 64 64 r12 with
                            | none => none
                            | some (sig, r13) =>
                              if r13.isEmpty then
                                some {
                                  version := ver, capMask := cap, sceneId := sc, viewId := vw,
                                  flags := fl, brickCount := bc,
                                  aotWasmBytes := wasmBs, fluxV2Bytes := fluxBs, mdtBytes := mdtBs,
                                  brickHdrBytes := brkBs, dataBytes := dataBs,
                                  sha256Digest := dig, ed25519Sig := sig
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
  tag     : WireTag
  tick    : UInt32
  seq     : UInt32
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

-- ============================================================================
-- Pure-Kernel FIPS 180-4 SHA-256 / SHA-512 & Strict RFC 8032 Ed25519 Spec
-- ============================================================================

private def foldNat {α : Type} (n : Nat) (f : Nat → α → α) (init : α) : α :=
  let rec go : Nat → Nat → α → α
    | 0, _, acc => acc
    | k + 1, i, acc => go k (i + 1) (f i acc)
  go n 0 init

private def rotr32 (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
private def rotr64 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

private def readBe32Arr (bs : Array UInt8) (off : Nat) : UInt32 :=
  ((bs.getD off 0).toUInt32 <<< 24) ||| ((bs.getD (off + 1) 0).toUInt32 <<< 16) |||
  ((bs.getD (off + 2) 0).toUInt32 <<< 8) ||| (bs.getD (off + 3) 0).toUInt32

private def readBe64Arr (bs : Array UInt8) (off : Nat) : UInt64 :=
  ((readBe32Arr bs off).toUInt64 <<< 32) ||| (readBe32Arr bs (off + 4)).toUInt64

private def k256 : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- Pure-Kernel FIPS 180-4 SHA-256 reference specification (zero `panic!`, zero `partial`). -/
def specSha256 (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := msg.length.toUInt64 * 8
  let rem := (msg.length + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 := (List.range 8).map fun i =>
    ((bitLen >>> UInt64.ofNat ((7 - i) * 8)) &&& 0xFF).toUInt8
  let padded : Array UInt8 :=
    (msg ++ (0x80 :: List.replicate padZeros 0) ++ lenBytes).toArray
  let initSt : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let finalSt := foldNat (padded.size / 64) (fun blk st =>
    let base := blk * 64
    let w0 := foldNat 16 (fun i w => w.setIfInBounds i (readBe32Arr padded (base + i * 4))) (Array.replicate 64 0)
    let w := foldNat 48 (fun j w =>
      let i := j + 16
      let w15 := w.getD (i - 15) 0
      let w2 := w.getD (i - 2) 0
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w.setIfInBounds i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)) w0
    let st' := foldNat 64 (fun i cur =>
      let a := cur.getD 0 0; let b := cur.getD 1 0; let c := cur.getD 2 0; let d := cur.getD 3 0
      let e := cur.getD 4 0; let f := cur.getD 5 0; let g := cur.getD 6 0; let h := cur.getD 7 0
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + k256.getD i 0 + w.getD i 0
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      #[t1 + t2, a, b, c, d + t1, e, f, g]) st
    #[st.getD 0 0 + st'.getD 0 0, st.getD 1 0 + st'.getD 1 0,
      st.getD 2 0 + st'.getD 2 0, st.getD 3 0 + st'.getD 3 0,
      st.getD 4 0 + st'.getD 4 0, st.getD 5 0 + st'.getD 5 0,
      st.getD 6 0 + st'.getD 6 0, st.getD 7 0 + st'.getD 7 0]) initSt
  finalSt.toList.flatMap fun (word : UInt32) => [
    ((word >>> 24) &&& 0xFF).toUInt8,
    ((word >>> 16) &&& 0xFF).toUInt8,
    ((word >>> 8) &&& 0xFF).toUInt8,
    (word &&& 0xFF).toUInt8
  ]

private def k512 : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

def specSha512 (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := msg.length.toUInt64 * 8
  let rem := (msg.length + 1) % 128
  let padZeros := if rem ≤ 112 then 112 - rem else 240 - rem
  let lenBytes : List UInt8 := List.replicate 8 0 ++ (List.range 8).map fun i =>
    ((bitLen >>> UInt64.ofNat ((7 - i) * 8)) &&& 0xFF).toUInt8
  let padded : Array UInt8 :=
    (msg ++ (0x80 :: List.replicate padZeros 0) ++ lenBytes).toArray
  let initSt : Array UInt64 := #[
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179
  ]
  let finalSt := foldNat (padded.size / 128) (fun blk st =>
    let base := blk * 128
    let w0 := foldNat 16 (fun i w => w.setIfInBounds i (readBe64Arr padded (base + i * 8))) (Array.replicate 80 0)
    let w := foldNat 64 (fun j w =>
      let i := j + 16
      let w15 := w.getD (i - 15) 0
      let w2 := w.getD (i - 2) 0
      let s0 := (rotr64 w15 1) ^^^ (rotr64 w15 8) ^^^ (w15 >>> 7)
      let s1 := (rotr64 w2 19) ^^^ (rotr64 w2 61) ^^^ (w2 >>> 6)
      w.setIfInBounds i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)) w0
    let st' := foldNat 80 (fun i cur =>
      let a := cur.getD 0 0; let b := cur.getD 1 0; let c := cur.getD 2 0; let d := cur.getD 3 0
      let e := cur.getD 4 0; let f := cur.getD 5 0; let g := cur.getD 6 0; let h := cur.getD 7 0
      let s1 := (rotr64 e 14) ^^^ (rotr64 e 18) ^^^ (rotr64 e 41)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + k512.getD i 0 + w.getD i 0
      let s0 := (rotr64 a 28) ^^^ (rotr64 a 34) ^^^ (rotr64 a 39)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      #[t1 + t2, a, b, c, d + t1, e, f, g]) st
    #[st.getD 0 0 + st'.getD 0 0, st.getD 1 0 + st'.getD 1 0,
      st.getD 2 0 + st'.getD 2 0, st.getD 3 0 + st'.getD 3 0,
      st.getD 4 0 + st'.getD 4 0, st.getD 5 0 + st'.getD 5 0,
      st.getD 6 0 + st'.getD 6 0, st.getD 7 0 + st'.getD 7 0]) initSt
  finalSt.toList.flatMap fun (word : UInt64) => (List.range 8).map fun j =>
    ((word >>> UInt64.ofNat ((7 - j) * 8)) &&& 0xFF).toUInt8

def ed25519P : Nat := (1 <<< 255) - 19
def ed25519L : Nat := (1 <<< 252) + 27742317777372353535851937790883648493

private def edAddP (a b : Nat) : Nat := (a + b) % ed25519P
private def edSubP (a b : Nat) : Nat := (a + ed25519P - (b % ed25519P)) % ed25519P
private def edMulP (a b : Nat) : Nat := (a * b) % ed25519P

private def edPowMod (base exp modulus : Nat) : Nat :=
  let rec go (fuel b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % modulus else acc
        go f ((b * b) % modulus) (e / 2) acc'
  go 260 (base % modulus) exp 1

private def edInvP (a : Nat) : Nat := edPowMod a (ed25519P - 2) ed25519P
private def edD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
private def edSqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

structure EdExtPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving DecidableEq, BEq

private def edZero : EdExtPoint := { x := 0, y := 1, z := 1, t := 0 }

private def edBase : EdExtPoint := {
  x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  y := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  z := 1
  t := 46827403850823179245072216630277197565144205554125654976674165829533817101731
}

private def edPointAdd (a b : EdExtPoint) : EdExtPoint :=
  let a1 := edMulP (edSubP a.y a.x) (edSubP b.y b.x)
  let b1 := edMulP (edAddP a.y a.x) (edAddP b.y b.x)
  let c1 := edMulP (edMulP 2 edD) (edMulP a.t b.t)
  let d1 := edMulP 2 (edMulP a.z b.z)
  let e1 := edSubP b1 a1
  let f1 := edSubP d1 c1
  let g1 := edAddP d1 c1
  let h1 := edAddP b1 a1
  { x := edMulP e1 f1, y := edMulP g1 h1, z := edMulP f1 g1, t := edMulP e1 h1 }

private def edPointMul (s : Nat) (pt : EdExtPoint) : EdExtPoint :=
  let rec go (fuel k : Nat) (addend acc : EdExtPoint) : EdExtPoint :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if k == 0 then acc
      else
        let acc' := if k % 2 == 1 then edPointAdd acc addend else acc
        go f (k / 2) (edPointAdd addend addend) acc'
  go 260 s pt edZero

/-- True iff `pt` lies in the 8-element small-order torsion subgroup (`8 * pt = O`),
    catching identity `[1, 0..0]`, order-2, order-4 (`zero32`), and order-8 points. -/
def edIsSmallOrder (pt : EdExtPoint) : Bool :=
  let p2 := edPointAdd pt pt
  let p4 := edPointAdd p2 p2
  let p8 := edPointAdd p4 p4
  p8.x % ed25519P == 0 && p8.y % ed25519P == p8.z % ed25519P

def natFromLEList : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * natFromLEList rest

private def edRecoverX (y : Nat) (sign : Bool) : Option Nat :=
  if y ≥ ed25519P then none
  else
    let y2 := edMulP y y
    let x2 := edMulP (edSubP y2 1) (edInvP (edAddP (edMulP edD y2) 1))
    if x2 == 0 then
      if sign then none else some 0
    else
      let x0 := edPowMod x2 ((ed25519P + 3) / 8) ed25519P
      let x1 := if edMulP x0 x0 != x2 then edMulP x0 edSqrtM1 else x0
      if edMulP x1 x1 != x2 then none
      else
        let x := if (x1 % 2 == 1) != sign then edSubP 0 x1 else x1
        some x

private def edDecodePoint (bs : List UInt8) : Option EdExtPoint :=
  if bs.length != 32 then none
  else
    let last := bs.getD 31 0
    let sign := (last &&& 0x80) != 0
    let bs' := bs.take 31 ++ [last &&& 0x7F]
    let y := natFromLEList bs'
    match edRecoverX y sign with
    | none => none
    | some x => some { x := x, y := y, z := 1, t := edMulP x y }

/-- Strict Pure-Kernel RFC 8032 Ed25519 verifier: enforces `pub.length == 32`, `sig.length == 64`,
    canonical scalar `S < L`, valid curve encodings, AND rejects all 8 small-order torsion points
    for both public key `A` and commitment `R`. -/
def specEd25519Verify (pubKey msg sig : List UInt8) : Bool :=
  if pubKey.length != 32 || sig.length != 64 then false
  else
    let rEnc := sig.take 32
    let s := natFromLEList (sig.drop 32)
    if s ≥ ed25519L then false
    else
      match edDecodePoint pubKey, edDecodePoint rEnc with
      | some aPt, some rPt =>
        if edIsSmallOrder aPt || edIsSmallOrder rPt then false
        else
          let k := natFromLEList (specSha512 (rEnc ++ pubKey ++ msg)) % ed25519L
          let lhs := edPointMul s edBase
          let rhs := edPointAdd rPt (edPointMul k aPt)
          edMulP lhs.x rhs.z == edMulP rhs.x lhs.z && edMulP lhs.y rhs.z == edMulP rhs.y lhs.z
      | _, _ => false

/-- NIST FIPS 180-4 SHA-256 reference vector for `""` (32 bytes). -/
def nistSha256Empty : List UInt8 := [
  0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
  0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55
]

/-- NIST FIPS 180-4 SHA-256 reference vector for `"abc"` (`[0x61, 0x62, 0x63]`, 32 bytes). -/
def nistSha256Abc : List UInt8 := [
  0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
  0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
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

/-- RFC 8032 Section 7.1 Test Vector 2 public key & valid signature for `[0x72]`. -/
def rfc8032Vec2Pub : List UInt8 := [
  0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a, 0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e, 0xbc,
  0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c, 0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4, 0x66, 0x0c
]

def rfc8032Vec2Sig : List UInt8 := [
  0x92, 0xa0, 0x09, 0xa9, 0xf0, 0xd4, 0xca, 0xb8, 0x72, 0x0e, 0x82, 0x0b, 0x5f, 0x64, 0x25, 0x40,
  0xa2, 0xb2, 0x7b, 0x54, 0x16, 0x50, 0x3f, 0x8f, 0xb3, 0x76, 0x22, 0x23, 0xeb, 0xdb, 0x69, 0xda,
  0x08, 0x5a, 0xc1, 0xe4, 0x3e, 0x15, 0x99, 0x6e, 0x45, 0x8f, 0x36, 0x13, 0xd0, 0xf1, 0x1d, 0x8c,
  0x38, 0x7b, 0x2e, 0xae, 0xb4, 0x30, 0x2a, 0xee, 0xb0, 0x0d, 0x29, 0x16, 0x12, 0xbb, 0x0c, 0x00
]

def zero32 : List UInt8 := List.replicate 32 0
def zero64 : List UInt8 := List.replicate 64 0
def edIdentityPub : List UInt8 := 0x01 :: List.replicate 31 0

def sampleGoodWreelV2 : WreelV2Bundle := {
  version := wreelV2Version, capMask := 1, sceneId := 21, viewId := 0,
  flags := 1, brickCount := 1,
  aotWasmBytes := wasmV1Header,
  fluxV2Bytes := [0x20, 0x00, 0x00, 0x00],
  mdtBytes := [],
  brickHdrBytes := [0, 0, 0, 0, 1, 0, 0, 0],
  dataBytes := [21, 0, 1, 0],
  sha256Digest := zero32,
  ed25519Sig := zero64
}

structure CryptoWreelV2Impl where
  sha256        : List UInt8 → List UInt8
  ed25519Verify : List UInt8 → List UInt8 → List UInt8 → Bool
  serialize     : WreelV2Bundle → List UInt8
  parse         : List UInt8 → Option WreelV2Bundle
  observe       : WreelV2Bundle → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedCryptoWreelV2` contract universally binding
    `impl.serialize`/`impl.parse`, `impl.sha256` to FIPS 180-4 `specSha256`, and
    `impl.ed25519Verify` to strict RFC 8032 `specEd25519Verify` (with `S < L` and
    small-order torsion rejection), plus `Genesis.SandboxContained` and test vectors. -/
structure VerifiedCryptoWreelV2 (impl : CryptoWreelV2Impl) : Prop where
  serializeMatches         : ∀ b, impl.serialize b = serializeWreelV2 b
  parseMatches             : ∀ bs, impl.parse bs = parseWreelV2 bs
  roundTrip                : ∀ b, b.wellFormed = true → impl.parse (impl.serialize b) = some b
  canonicalUnique          : ∀ bs b, impl.parse bs = some b → impl.serialize b = bs ∧ b.wellFormed = true
  brickSandboxContained    : ∀ total h, BrickTapeHeader.valid total h = true →
    SandboxContained total h.wordOffset.toNat h.wordLen.toNat
  sha256Matches            : ∀ msg, impl.sha256 msg = specSha256 msg
  sha256NistEmpty          : impl.sha256 [] = nistSha256Empty
  sha256NistAbc            : impl.sha256 [0x61, 0x62, 0x63] = nistSha256Abc
  ed25519Matches           : ∀ pub msg sig, impl.ed25519Verify pub msg sig = specEd25519Verify pub msg sig
  ed25519AcceptsVec1       : impl.ed25519Verify rfc8032Vec1Pub [] rfc8032Vec1Sig = true
  ed25519AcceptsVec2       : impl.ed25519Verify rfc8032Vec2Pub [0x72] rfc8032Vec2Sig = true
  ed25519RejectsForgedVec1 : impl.ed25519Verify rfc8032Vec1Pub [] (0xe4 :: rfc8032Vec1Sig.drop 1) = false
  ed25519RejectsWrongMsg2  : impl.ed25519Verify rfc8032Vec2Pub [0x73] rfc8032Vec2Sig = false
  ed25519RejectsWrongPub2  : impl.ed25519Verify rfc8032Vec1Pub [0x72] rfc8032Vec2Sig = false
  ed25519RejectsNonCanonS  : ∀ pub msg sig, sig.length = 64 →
    natFromLEList (sig.drop 32) ≥ ed25519L → impl.ed25519Verify pub msg sig = false
  ed25519RejectsTorsion    : ∀ msg sig,
    impl.ed25519Verify zero32 msg sig = false ∧
    impl.ed25519Verify edIdentityPub msg sig = false
  ed25519RejectsBadPk      : ∀ pub msg sig, pub.length ≠ 32 → impl.ed25519Verify pub msg sig = false
  ed25519RejectsBadSig     : ∀ pub msg sig, sig.length ≠ 64 → impl.ed25519Verify pub msg sig = false
  obsMemMatches            : ∀ b, (impl.observe b).memImage = impl.serialize b

def verifySignedWreelV2 (impl : CryptoWreelV2Impl) (pubKey : List UInt8) (b : WreelV2Bundle) : Bool :=
  let payload := wreelV2SigningPayload b
  b.wellFormed && pubKey.length == 32 &&
  (impl.sha256 payload == b.sha256Digest) &&
  impl.ed25519Verify pubKey payload b.ed25519Sig

-- ---- Concrete Positive & Negative Witnesses (Pure-Kernel, instant `rfl`) ----

theorem witness_accept_wreel_v2_roundtrip :
    parseWreelV2 (serializeWreelV2 sampleGoodWreelV2) = some sampleGoodWreelV2 ∧
    parsePacket (serializePacket { tag := .replay, tick := 42, seq := 7, payload := [0xAA, 0xBB] }) =
      some { tag := .replay, tick := 42, seq := 7, payload := [0xAA, 0xBB] } :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_v2_bad_magic :
    parseWreelV2 (0x00 :: (serializeWreelV2 sampleGoodWreelV2).drop 1) = none :=
  rfl

theorem witness_reject_wreel_v2_bad_version :
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with version := 1 }) = none ∧
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with version := 99 }) = none :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_v2_unaligned_flux :
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with fluxV2Bytes := [1, 2, 3] }) = none :=
  rfl

theorem witness_reject_wreel_v2_bad_mdt :
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with mdtBytes := [0x42] }) = none ∧
    decSection (maxRing2MdtSlots * 16) (encU32LE 484) = none :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_v2_oob_brick_hdr :
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with brickHdrBytes := [0, 0, 0, 0, 5, 0, 0, 0] }) = none ∧
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with brickHdrBytes := [1, 0, 0, 0, 0, 0, 0, 0] }) = none ∧
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with brickCount := 2 }) = none ∧
    BrickTapeHeader.valid 1000 { wordOffset := 0, wordLen := 769 } = false ∧
    BrickTapeHeader.valid 1000 { wordOffset := 0xFFFFFFFF, wordLen := 1 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_reject_wreel_v2_bad_wasm_magic :
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with aotWasmBytes := [1, 2, 3, 4, 5, 6, 7, 8] }) = none ∧
    parseWreelV2 (serializeWreelV2 { sampleGoodWreelV2 with aotWasmBytes := [0x00, 0x61, 0x73, 0x6D, 0xFF, 0xFF, 0xFF, 0xFF] }) = none :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_v2_truncated_or_trailing :
    parseWreelV2 ((serializeWreelV2 sampleGoodWreelV2).take 20) = none ∧
    parseWreelV2 (serializeWreelV2 sampleGoodWreelV2 ++ [0xFF]) = none :=
  ⟨rfl, rfl⟩

/-- Exercises BOTH digest mismatch rejection AND signature-only rejection (where `sha256` matches
    `b.sha256Digest` so deleting `impl.ed25519Verify` breaks this witness!). -/
theorem witness_reject_wreel_v2_forged_sig :
    let dummyDigestMismatch : CryptoWreelV2Impl := {
      sha256 := fun _ => nistSha256Empty
      ed25519Verify := fun _ _ _ => true
      serialize := serializeWreelV2
      parse := parseWreelV2
      observe := fun _ => {
        memImage := [], outputWords := [], simHash := 0#128, stepsUsed := 0,
        gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
      }
    }
    let dummySigReject : CryptoWreelV2Impl := {
      dummyDigestMismatch with ed25519Verify := fun _ _ _ => false
    }
    let bMatchingDigest := { sampleGoodWreelV2 with sha256Digest := nistSha256Empty }
    verifySignedWreelV2 dummyDigestMismatch rfc8032Vec1Pub sampleGoodWreelV2 = false ∧
    verifySignedWreelV2 dummySigReject rfc8032Vec1Pub bMatchingDigest = false :=
  ⟨rfl, rfl⟩

theorem witness_reject_wreel_v2_bad_packet :
    parsePacket [0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = none ∧
    parsePacket (serializePacket { tag := .simDelta, tick := 1, seq := 1, payload := [1] } ++ [0]) = none :=
  ⟨rfl, rfl⟩

end Wrela.Spec.Epoch2.CryptoWreel
