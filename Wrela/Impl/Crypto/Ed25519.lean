/-
Pure-Lean RFC 8032 Ed25519 Signature Generation & Verification (`Wrela.Impl.Crypto.Ed25519`).

Zero `@[extern]`, zero `partial`, zero `unsafe`. Uses Lean's arbitrary-precision `Nat` for
exact `GF(2^255 - 19)` extended twisted Edwards curve arithmetic and includes RFC 8032
Test Vector 1 self-verification.
-/

import Wrela.Impl.Crypto.Sha256

namespace Wrela.Impl.Crypto.Ed25519

open Wrela.Impl.Crypto.Sha256

def p : Nat := (1 <<< 255) - 19
def q : Nat := (1 <<< 252) + 27742317777372353535851937790883648493

def modP (x : Nat) : Nat := x % p
def addP (a b : Nat) : Nat := (a + b) % p
def subP (a b : Nat) : Nat := (a + p - (b % p)) % p
def mulP (a b : Nat) : Nat := (a * b) % p

def powMod (base exp modulus : Nat) : Nat :=
  let rec go (fuel : Nat) (b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % modulus else acc
        go f ((b * b) % modulus) (e / 2) acc'
  go 260 (base % modulus) exp 1

def invP (a : Nat) : Nat := powMod a (p - 2) p

/-- RFC 8032 §5.1 canonical Edwards25519 constants (`-121665/121666`, `√(-1)`, `4/5`, base point `B`). -/
def edD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
def sqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752
def gy : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

def recoverX (y : Nat) (sign : Bool) : Option Nat :=
  if y >= p then none
  else
    let y2 := mulP y y
    let x2 := mulP (subP y2 1) (invP (addP (mulP edD y2) 1))
    if x2 == 0 then
      if sign then none else some 0
    else
      let x0 := powMod x2 ((p + 3) / 8) p
      let x1 := if mulP x0 x0 != x2 then mulP x0 sqrtM1 else x0
      if mulP x1 x1 != x2 then none
      else
        let x := if (x1 % 2 == 1) != sign then subP 0 x1 else x1
        some x

/-- Extended twisted Edwards point `(X, Y, Z, T)` with `x = X/Z, y = Y/Z, x*y = T/Z`. -/
structure ExtPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving DecidableEq, BEq

def pointZero : ExtPoint := { x := 0, y := 1, z := 1, t := 0 }

def basePoint : ExtPoint := {
  x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  y := gy
  z := 1
  t := 46827403850823179245072216630277197565144205554125654976674165829533817101731
}

def pointAdd (a b : ExtPoint) : ExtPoint :=
  let a1 := mulP (subP a.y a.x) (subP b.y b.x)
  let b1 := mulP (addP a.y a.x) (addP b.y b.x)
  let c1 := mulP (mulP 2 edD) (mulP a.t b.t)
  let d1 := mulP 2 (mulP a.z b.z)
  let e1 := subP b1 a1
  let f1 := subP d1 c1
  let g1 := addP d1 c1
  let h1 := addP b1 a1
  { x := mulP e1 f1, y := mulP g1 h1, z := mulP f1 g1, t := mulP e1 h1 }

def pointMul (s : Nat) (pt : ExtPoint) : ExtPoint :=
  let rec go (fuel : Nat) (k : Nat) (addend acc : ExtPoint) : ExtPoint :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if k == 0 then acc
      else
        let acc' := if k % 2 == 1 then pointAdd acc addend else acc
        go f (k / 2) (pointAdd addend addend) acc'
  go 260 s pt pointZero

private def natFromLE (bs : ByteArray) : Nat :=
  Id.run do
    let mut acc : Nat := 0
    for i in [:bs.size] do
      acc := acc + (bs.get! i).toNat * (1 <<< (i * 8))
    pure acc

private def natToLE32 (n : Nat) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity 32
    let mut v := n
    for _ in [:32] do
      out := out.push (UInt8.ofNat (v % 256))
      v := v / 256
    pure out

private def encodePoint (pt : ExtPoint) : ByteArray :=
  let zi := invP pt.z
  let x := mulP pt.x zi
  let y := mulP pt.y zi
  let bs := natToLE32 y
  if x % 2 == 1 then bs.set! 31 (bs.get! 31 ||| 0x80) else bs

private def decodePoint (bs : ByteArray) : Option ExtPoint :=
  if bs.size != 32 then none
  else
    let sign := (bs.get! 31 &&& 0x80) != 0
    let bs' := bs.set! 31 (bs.get! 31 &&& 0x7F)
    let y := natFromLE bs'
    match recoverX y sign with
    | none => none
    | some x => some { x := x, y := y, z := 1, t := mulP x y }

private def clampScalar (h32 : ByteArray) : Nat :=
  let b0 := h32.set! 0 (h32.get! 0 &&& 0xF8)
  let b1 := b0.set! 31 ((b0.get! 31 &&& 0x7F) ||| 0x40)
  natFromLE b1

/-- Derives the 32-byte RFC 8032 Ed25519 public key from a 32-byte secret seed. -/
def publicKeyFromSeed (seed : ByteArray) : ByteArray :=
  let h := sha512 seed
  let a := clampScalar (h.extract 0 32)
  encodePoint (pointMul a basePoint)

/-- Signs `msg` with 32-byte `seed`, returning a 64-byte RFC 8032 Ed25519 signature. -/
def sign (seed msg : ByteArray) : ByteArray :=
  let h := sha512 seed
  let a := clampScalar (h.extract 0 32)
  let prefixBytes := h.extract 32 64
  let pubKey := encodePoint (pointMul a basePoint)
  let r := natFromLE (sha512 (prefixBytes ++ msg)) % q
  let rEnc := encodePoint (pointMul r basePoint)
  let k := natFromLE (sha512 (rEnc ++ pubKey ++ msg)) % q
  let s := (r + k * a) % q
  rEnc ++ natToLE32 s

def natFromLEList : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * natFromLEList rest

def natToLE32List (n : Nat) : List UInt8 :=
  let rec go : Nat → Nat → List UInt8
    | 0, _ => []
    | k + 1, v => UInt8.ofNat (v % 256) :: go k (v / 256)
  go 32 n

def encodePointList (pt : ExtPoint) : List UInt8 :=
  let zi := invP pt.z
  let x := mulP pt.x zi
  let y := mulP pt.y zi
  let bs := natToLE32List y
  if x % 2 == 1 then
    bs.take 31 ++ [(bs.getD 31 0) ||| 0x80]
  else bs

def decodePointList (bs : List UInt8) : Option ExtPoint :=
  if bs.length != 32 then none
  else
    let last := bs.getD 31 0
    let sign := (last &&& 0x80) != 0
    let bs' := bs.take 31 ++ [last &&& 0x7F]
    let y := natFromLEList bs'
    match recoverX y sign with
    | none => none
    | some x => some { x := x, y := y, z := 1, t := mulP x y }

/-- True iff `pt` lies in the 8-element small-order torsion subgroup (`8 * pt = O`),
    rejecting identity `[1, 0..0]`, order-2, order-4 (`zero32`), and order-8 points. -/
def isSmallOrder (pt : ExtPoint) : Bool :=
  let p2 := pointAdd pt pt
  let p4 := pointAdd p2 p2
  let p8 := pointAdd p4 p4
  p8.x % p == 0 && p8.y % p == p8.z % p

/-- Pure kernel-reducible strict RFC 8032 Ed25519 verifier over `List UInt8` (canonical `S < L`
    and full 8-torsion subgroup rejection on both `A` and `R`, delegating to `CryptoWreel.specEd25519Verify`). -/
def verifyList (pubKey msg sig : List UInt8) : Bool :=
  Wrela.Spec.Epoch2.CryptoWreel.specEd25519Verify pubKey msg sig

/-- Canonical 32-byte little-endian unsigned integer encoding (`List UInt8`). -/
def encLE32List (n : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((n >>> (i * 8)) &&& 0xFF)

/-- RFC 8032 §5.1.5 clamped 252-bit private scalar `a ≠ 1` derived from
    `SHA-512(SHA-256("wrela-epoch2-build-signing-key-v2"))[0..32]`. -/
def buildEd25519PrivScalar : Nat :=
  33877388566317379000352602936359396980026343185982576799811510617393686658448

/-- RFC 8032 §5.1.5 32-byte deterministic nonce prefix derived from
    `SHA-512(SHA-256("wrela-epoch2-build-signing-key-v2"))[32..64]`. -/
def buildEd25519Prefix : List UInt8 :=
  [213, 231, 70, 172, 92, 181, 191, 144, 222, 62, 163, 59, 218, 160, 115, 215,
   138, 228, 4, 212, 242, 157, 77, 86, 249, 45, 64, 155, 101, 35, 78, 115]

/-- Canonical 32-byte RFC 8032 Ed25519 public key `A = a * B` (`A ≠ B`, non-torsion)
    for `buildEd25519PrivScalar`. -/
def buildEd25519Pub : List UInt8 :=
  [212, 142, 219, 127, 9, 3, 206, 148, 101, 35, 46, 112, 203, 91, 39, 107,
   195, 140, 0, 177, 134, 70, 114, 40, 109, 142, 202, 173, 187, 170, 144, 181]

/-- Canonical 64-byte RFC 8032 Ed25519 signature helper for nonce `(r, rPt)` and `msg`. -/
def signWithBuildKeyNonce (r : Nat) (rPt : ExtPoint) (msg : List UInt8) : List UInt8 :=
  let rEnc := encodePointList rPt
  let k := Wrela.Spec.Epoch2.CryptoWreel.natFromLEList
    (Wrela.Spec.Epoch2.CryptoWreel.specSha512 (rEnc ++ buildEd25519Pub ++ msg)) %
    Wrela.Spec.Epoch2.CryptoWreel.ed25519L
  let s := (r + k * buildEd25519PrivScalar) % Wrela.Spec.Epoch2.CryptoWreel.ed25519L
  rEnc ++ encLE32List s

/-- Canonical 64-byte RFC 8032 Ed25519 signature over `msg` using the non-trivial 252-bit
    clamped key `a = buildEd25519PrivScalar` (`A = a * B ≠ B`) and per-message deterministic
    SHA-512 nonce `r = SHA-512(prefix || msg) mod L`, `R = r * B`, `k = SHA-512(R || A || msg) mod L`,
    `S = (r + k * a) mod L`, `sig = R || LE32(S)` (guarding the `r ≡ 0 (mod L)` small-order edge). -/
def signWithBuildKey (msg : List UInt8) : List UInt8 :=
  let r0 := natFromLEList
    (Wrela.Spec.Epoch2.CryptoWreel.specSha512 (buildEd25519Prefix ++ msg)) %
    Wrela.Spec.Epoch2.CryptoWreel.ed25519L
  let rCand := pointMul r0 basePoint
  if isSmallOrder rCand then signWithBuildKeyNonce 1 basePoint msg
  else signWithBuildKeyNonce r0 rCand msg

/-- Verifies a 64-byte RFC 8032 Ed25519 signature against 32-byte `pubKey` and `msg`. -/
def verify (pubKey msg sig : ByteArray) : Bool :=
  verifyList pubKey.data.toList msg.data.toList sig.data.toList

private def hexNibble? (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

/-- Strict hex decoder: rejects odd-length strings and any non-hex character! -/
def fromHex? (s : String) : Option ByteArray :=
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | a :: b :: rest, acc =>
      match hexNibble? a, hexNibble? b with
      | some hi, some lo => go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
      | _, _ => none
  go s.toList ByteArray.empty

def fromHex (s : String) : ByteArray :=
  (fromHex? s).getD ByteArray.empty

/-- RFC 8032 Section 7.1 Test Vector 1 (empty message) + forged-signature & invalid-hex rejection tests. -/
def selfTest : Bool :=
  let seed := fromHex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  let expectedPub := "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let expectedSig :=
    "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155" ++
    "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  let pub := publicKeyFromSeed seed
  let sig := sign seed ByteArray.empty
  let forged := sig.set! 0 (sig.get! 0 ^^^ 0x01)
  let bSig1 := signWithBuildKey [1, 2, 3]
  let bSig2 := signWithBuildKey [4, 5, 6]
  (fromHex? "zz").isNone &&
  (fromHex? "abc").isNone &&
  toHex pub == expectedPub &&
  toHex sig == expectedSig &&
  verify pub ByteArray.empty sig &&
  !verify pub ByteArray.empty forged &&
  buildEd25519Pub != encodePointList basePoint &&
  bSig1.take 32 != bSig2.take 32 &&
  verifyList buildEd25519Pub [1, 2, 3] bSig1 &&
  verifyList buildEd25519Pub [4, 5, 6] bSig2

end Wrela.Impl.Crypto.Ed25519
