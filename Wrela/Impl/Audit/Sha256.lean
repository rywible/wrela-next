/-
Pure-Lean FIPS 180-4 SHA-256 (`Wrela.Impl.Audit.Sha256`).

Zero `@[extern]`, zero `partial`, zero `unsafe`. Self-contained inside `Wrela/Impl/Audit/`
so the locked auditor has no mutable implementation dependencies.
-/

namespace Wrela.Impl.Audit.Sha256

private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBe32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def padMessage (msg : ByteArray) : ByteArray :=
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let rem := (msg.size + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (msg.size + 1 + padZeros + 8)
    out := out ++ msg
    out := out.push 0x80
    for _ in [:padZeros] do
      out := out.push 0x00
    for i in [:8] do
      let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
      out := out.push ((bitLen >>> shift) &&& 0xFF).toUInt8
    pure out

private def compressBlock (st : Array UInt32) (bs : ByteArray) (blockOff : Nat) : Array UInt32 :=
  Id.run do
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (readBe32 bs (blockOff + i * 4))
    for i in [16:64] do
      let w15 := w.getD (i - 15) 0
      let w2 := w.getD (i - 2) 0
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      let val := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
      w := w.set! i val
    let mut a := st.getD 0 0
    let mut b := st.getD 1 0
    let mut c := st.getD 2 0
    let mut d := st.getD 3 0
    let mut e := st.getD 4 0
    let mut f := st.getD 5 0
    let mut g := st.getD 6 0
    let mut h := st.getD 7 0
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + kTable.getD i 0 + w.getD i 0
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    pure #[
      st.getD 0 0 + a, st.getD 1 0 + b, st.getD 2 0 + c, st.getD 3 0 + d,
      st.getD 4 0 + e, st.getD 5 0 + f, st.getD 6 0 + g, st.getD 7 0 + h
    ]

/-- Computes raw 32-byte SHA-256 digest of `msg`. -/
def sha256Bytes (msg : ByteArray) : ByteArray :=
  let padded := padMessage msg
  let nBlocks := padded.size / 64
  Id.run do
    let mut st : Array UInt32 := #[
      0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    ]
    for b in [:nBlocks] do
      st := compressBlock st padded (b * 64)
    let mut out := ByteArray.emptyWithCapacity 32
    for word in st do
      out := out.push ((word >>> 24) &&& 0xFF).toUInt8
      out := out.push ((word >>> 16) &&& 0xFF).toUInt8
      out := out.push ((word >>> 8) &&& 0xFF).toUInt8
      out := out.push (word &&& 0xFF).toUInt8
    pure out

private def hexChars : Array Char :=
  #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

/-- Encodes a `ByteArray` as lowercase hexadecimal. -/
def toHex (bs : ByteArray) : String :=
  Id.run do
    let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
    for i in [:bs.size] do
      let b := bs.get! i
      chars := chars.push (hexChars.getD (b.toNat >>> 4) '0')
      chars := chars.push (hexChars.getD (b.toNat &&& 0xF) '0')
    pure (String.ofList chars.toList)

/-- Computes lowercase hex SHA-256 digest of `msg`. -/
def sha256Hex (msg : ByteArray) : String :=
  toHex (sha256Bytes msg)

/-- Computes lowercase hex SHA-256 digest of UTF-8 string `s`. -/
def sha256String (s : String) : String :=
  sha256Hex s.toUTF8

/-- Computes lowercase hex SHA-256 digest of a file on disk. -/
def sha256File (path : System.FilePath) : IO String := do
  let bs ← IO.FS.readBinFile path
  pure (sha256Hex bs)

end Wrela.Impl.Audit.Sha256
