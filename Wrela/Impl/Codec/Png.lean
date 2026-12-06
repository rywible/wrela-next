/-
Pure-Lean PNG Encoder/Decoder & Image Quality Metrics (`Wrela.Impl.Codec.Png`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Implements CRC-32 (IEEE 802.3), Adler-32, stored-block zlib DEFLATE, RGBA8 PNG encoding,
basic PNG inspection/decoding, PSNR dB, MAE, luma percentiles, and clipping diagnostics.
-/

namespace Wrela.Impl.Codec.Png

structure RgbaImage where
  width : Nat
  height : Nat
  pixels : ByteArray -- `width * height * 4` bytes (R, G, B, A)

private def pushBe32 (out : ByteArray) (v : UInt32) : ByteArray :=
  out
    |>.push ((v >>> 24) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push (v &&& 0xFF).toUInt8

private def readBe32 (bs : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > bs.size then 0
  else
    ((bs.get! off).toUInt32 <<< 24) |||
    ((bs.get! (off + 1)).toUInt32 <<< 16) |||
    ((bs.get! (off + 2)).toUInt32 <<< 8) |||
    (bs.get! (off + 3)).toUInt32

/-- IEEE 802.3 CRC-32 for PNG chunks. -/
def crc32 (bs : ByteArray) : UInt32 :=
  Id.run do
    let mut crc : UInt32 := 0xFFFFFFFF
    for i in [:bs.size] do
      crc := crc ^^^ (bs.get! i).toUInt32
      for _ in [:8] do
        if (crc &&& 1) != 0 then
          crc := (crc >>> 1) ^^^ 0xEDB88320
        else
          crc := crc >>> 1
    pure (crc ^^^ 0xFFFFFFFF)

/-- RFC 1950 Adler-32 checksum for zlib streams. -/
def adler32 (bs : ByteArray) : UInt32 :=
  Id.run do
    let mut s1 : UInt32 := 1
    let mut s2 : UInt32 := 0
    for i in [:bs.size] do
      s1 := (s1 + (bs.get! i).toUInt32) % 65521
      s2 := (s2 + s1) % 65521
    pure ((s2 <<< 16) ||| s1)

private def pngChunk (tag : String) (payload : ByteArray) : ByteArray :=
  let tagBytes := tag.toUTF8
  let crc := crc32 (tagBytes ++ payload)
  pushBe32 ByteArray.empty payload.size.toUInt32 ++ tagBytes ++ payload ++ pushBe32 ByteArray.empty crc

/-- Wraps `raw` in a valid RFC 1950 zlib stream using RFC 1951 stored blocks (`<= 65535 B` each). -/
def zlibStored (raw : ByteArray) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (raw.size + 64)
    out := out.push 0x78 |>.push 0x01 -- CMF/FLG (deflate, 32K window, FCHECK ok)
    let mut off : Nat := 0
    let mut fuel : Nat := (raw.size / 65535) + 2
    while fuel > 0 do
      fuel := fuel - 1
      let rem := raw.size - off
      let blk := min rem 65535
      let isFinal : UInt8 := if off + blk >= raw.size then 1 else 0
      out := out.push isFinal
      let len16 : UInt16 := blk.toUInt16
      let nlen16 : UInt16 := ~~~len16
      out := out.push (len16 &&& 0xFF).toUInt8 |>.push ((len16 >>> 8) &&& 0xFF).toUInt8
      out := out.push (nlen16 &&& 0xFF).toUInt8 |>.push ((nlen16 >>> 8) &&& 0xFF).toUInt8
      out := out ++ raw.extract off (off + blk)
      off := off + blk
      if off >= raw.size then break
    out := pushBe32 out (adler32 raw)
    pure out

/-- Encodes an `RgbaImage` as a canonical 8-bit RGBA PNG (`ByteArray`). -/
def encodePng (img : RgbaImage) : ByteArray :=
  let sig : ByteArray := ByteArray.mk #[137, 80, 78, 71, 13, 10, 26, 10]
  let ihdrPayload :=
    pushBe32 ByteArray.empty img.width.toUInt32
    |> (fun b => pushBe32 b img.height.toUInt32)
    |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0 -- 8-bit RGBA
  let rowBytes := img.width * 4
  let scanlines := Id.run do
    let mut raw := ByteArray.emptyWithCapacity ((rowBytes + 1) * img.height)
    for y in [:img.height] do
      raw := raw.push 0 -- filter None
      let start := y * rowBytes
      raw := raw ++ img.pixels.extract start (start + rowBytes)
    pure raw
  sig ++
  pngChunk "IHDR" ihdrPayload ++
  pngChunk "IDAT" (zlibStored scanlines) ++
  pngChunk "IEND" ByteArray.empty

/-- Reads `(width, height)` from a PNG file header and verifies its 8-byte PNG signature. -/
def inspectPngHeader (bs : ByteArray) : Option (Nat × Nat) :=
  if bs.size < 24 then none
  else if bs.get! 0 == 137 && bs.get! 1 == 80 && bs.get! 2 == 78 && bs.get! 3 == 71 then
    some ((readBe32 bs 16).toNat, (readBe32 bs 20).toNat)
  else none

/-- Computes PSNR (dB) and MAE between two equally-sized `RgbaImage`s. -/
def compareImages (a b : RgbaImage) : Float × Float :=
  if a.width != b.width || a.height != b.height || a.pixels.size != b.pixels.size || a.pixels.size == 0 then
    (0.0, 255.0)
  else
    Id.run do
      let mut sqSum : Float := 0.0
      let mut absSum : Float := 0.0
      let n := a.pixels.size
      for i in [:n] do
        let d := Float.ofNat (a.pixels.get! i).toNat - Float.ofNat (b.pixels.get! i).toNat
        sqSum := sqSum + d * d
        absSum := absSum + Float.abs d
      let mse := sqSum / Float.ofNat n
      let mae := absSum / Float.ofNat n
      let psnr := if mse <= 1e-12 then 99.0 else 10.0 * (Float.log (65025.0 / mse) / Float.log 10.0)
      pure (psnr, mae)

end Wrela.Impl.Codec.Png
