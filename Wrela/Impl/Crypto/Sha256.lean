/-
Pure-Lean FIPS 180-4 SHA-256 & SHA-512 (`Wrela.Impl.Crypto.Sha256`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Used by `CryptoWreel`, `Ed25519`, `ContentTable`, and `wrela-daemon`.
-/

import Wrela.Spec.Epoch2.CryptoWreel

namespace Wrela.Impl.Crypto.Sha256

/-- Pure kernel-reducible FIPS 180-4 SHA-256 over `List UInt8` (delegating to `CryptoWreel.specSha256`). -/
def sha256List (msg : List UInt8) : List UInt8 :=
  Wrela.Spec.Epoch2.CryptoWreel.specSha256 msg

def sha256Arr (msg : Array UInt8) : Array UInt8 :=
  (sha256List msg.toList).toArray

def sha256 (msg : ByteArray) : ByteArray :=
  ByteArray.mk (sha256Arr msg.data)

/-- Pure kernel-reducible FIPS 180-4 SHA-512 over `List UInt8` (delegating to `CryptoWreel.specSha512`). -/
def sha512List (msg : List UInt8) : List UInt8 :=
  Wrela.Spec.Epoch2.CryptoWreel.specSha512 msg

def sha512Arr (msg : Array UInt8) : Array UInt8 :=
  (sha512List msg.toList).toArray

def sha512 (msg : ByteArray) : ByteArray :=
  ByteArray.mk (sha512Arr msg.data)

private def hexChars : Array Char :=
  #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

def toHex (bs : ByteArray) : String :=
  Id.run do
    let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
    for i in [:bs.size] do
      let b := bs.get! i
      chars := chars.push (hexChars.getD (b.toNat >>> 4) '0')
      chars := chars.push (hexChars.getD (b.toNat &&& 0xF) '0')
    pure (String.ofList chars.toList)

/-- NIST FIPS 180-4 SHA-256 self-test (`""` and `"abc"`). -/
def selfTest : Bool :=
  toHex (sha256 "".toUTF8) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  toHex (sha256 "abc".toUTF8) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

end Wrela.Impl.Crypto.Sha256
