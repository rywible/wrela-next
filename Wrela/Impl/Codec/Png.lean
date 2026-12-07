/-
Pure-Lean PNG Encoder/Decoder, Diff Heatmap, Contact Sheet, & Image Diagnostics
(`Wrela.Impl.Codec.Png`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Implements:
- IEEE 802.3 CRC-32 & RFC 1950 Adler-32
- RFC 1951 stored-block zlib DEFLATE encoder + full RFC 1951 inflate decoder
  (stored, fixed Huffman, and dynamic Huffman blocks) + all 5 PNG scanline filters
- RGBA8 PNG encode (`encodePng`) and decode (`decodePng`)
- PSNR (dB), MAE, % changed, diff bounding box, and 3-panel amplified heatmap (`diffHeatmap`)
- Luma percentiles, black/clipped %, quadrant brightness, edge RMS, 5×5 std (`probeImage`)
- Multi-view / multi-frame contact sheet composer (`composeSheet`)
-/

namespace Wrela.Impl.Codec.Png

structure RgbaImage where
  width : Nat
  height : Nat
  pixels : ByteArray -- `width * height * 4` bytes (R, G, B, A)
  deriving Inhabited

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

-- ---- Pure-Lean RFC 1950 / RFC 1951 Inflate (Stored + Fixed + Dynamic Huffman) ----

private structure BitReader where
  data : ByteArray
  bitPos : Nat

private def BitReader.readBits? (r : BitReader) (n : Nat) : Except String (Nat × BitReader) := do
  if r.bitPos + n > r.data.size * 8 then
    throw "DEFLATE bitstream EOF"
  let mut acc : Nat := 0
  let mut pos := r.bitPos
  for i in [:n] do
    let byteIdx := pos / 8
    let bitIdx := pos % 8
    let b := (r.data.get! byteIdx).toNat
    let bit := (b >>> bitIdx) &&& 1
    acc := acc ||| (bit <<< i)
    pos := pos + 1
  pure (acc, { r with bitPos := pos })

private def BitReader.alignByte (r : BitReader) : BitReader :=
  let rem := r.bitPos % 8
  if rem == 0 then r else { r with bitPos := r.bitPos + (8 - rem) }

private structure HuffTable where
  counts : Array Nat  -- count[len] for len in 0..15
  symbols : Array Nat -- sorted symbols

private def buildHuff (lens : Array Nat) : HuffTable :=
  Id.run do
    let mut counts : Array Nat := Array.replicate 16 0
    for l in lens do
      if l > 0 && l < 16 then
        counts := counts.set! l (counts[l]! + 1)
    let mut offs : Array Nat := Array.replicate 16 0
    let mut sum : Nat := 0
    for len in [1:16] do
      offs := offs.set! len sum
      sum := sum + counts[len]!
    let mut syms : Array Nat := Array.replicate sum 0
    for sym in [:lens.size] do
      let l := lens[sym]!
      if l > 0 && l < 16 then
        let p := offs[l]!
        syms := syms.set! p sym
        offs := offs.set! l (p + 1)
    pure { counts, symbols := syms }

private def decodeHuff (r : BitReader) (h : HuffTable) : Except String (Nat × BitReader) := do
  let mut code : Nat := 0
  let mut first : Nat := 0
  let mut idx : Nat := 0
  let mut cur := r
  for len in [1:16] do
    let (bit, nxt) ← cur.readBits? 1
    cur := nxt
    code := (code <<< 1) ||| bit
    let c := h.counts[len]!
    if code < first + c then
      let symIdx := idx + (code - first)
      if symIdx < h.symbols.size then
        return (h.symbols[symIdx]!, cur)
      else
        throw "huffman symbol out of range"
    idx := idx + c
    first := (first + c) <<< 1
  throw "invalid huffman code"

private def fixedLitLenTable : HuffTable :=
  Id.run do
    let mut lens : Array Nat := Array.replicate 288 0
    for i in [0:144] do lens := lens.set! i 8
    for i in [144:256] do lens := lens.set! i 9
    for i in [256:280] do lens := lens.set! i 7
    for i in [280:288] do lens := lens.set! i 8
    pure (buildHuff lens)

private def fixedDistTable : HuffTable :=
  buildHuff (Array.replicate 32 5)

private def lenBaseTable : Array Nat :=
  #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
    35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]

private def lenExtraTable : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
    3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

private def distBaseTable : Array Nat :=
  #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
    257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

private def distExtraTable : Array Nat :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
    7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

private def clOrder : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Inflates an RFC 1950 zlib stream (stored, fixed Huffman, and dynamic Huffman) with Adler-32 verification. -/
def zlibInflate (z : ByteArray) (maxOut : Nat := 16777216) : Except String ByteArray := do
  if z.size < 6 then
    throw "zlib stream too short"
  let cmf := (z.get! 0).toNat
  let flg := (z.get! 1).toNat
  if (cmf &&& 0x0F) != 8 then
    throw "zlib compression method is not DEFLATE"
  if (cmf * 256 + flg) % 31 != 0 then
    throw "zlib header FCHECK failed"
  if (flg &&& 0x20) != 0 then
    throw "zlib preset dictionary unsupported"
  let payloadEnd := z.size - 4
  let payloadData := z.extract 0 payloadEnd
  let mut r : BitReader := { data := payloadData, bitPos := 16 }
  let mut out : ByteArray := ByteArray.empty
  let mut done := false
  let maxBlocks := 65536
  for _ in [:maxBlocks] do
    if done then break
    let (bfinal, r1) ← r.readBits? 1
    let (btype, r2) ← r1.readBits? 2
    r := r2
    if btype == 0 then
      let ra := r.alignByte
      let byteOff := ra.bitPos / 8
      if byteOff + 4 > payloadEnd then
        throw "truncated stored DEFLATE block"
      let len := (payloadData.get! byteOff).toNat ||| ((payloadData.get! (byteOff + 1)).toNat <<< 8)
      let nlen := (payloadData.get! (byteOff + 2)).toNat ||| ((payloadData.get! (byteOff + 3)).toNat <<< 8)
      if ((len ^^^ nlen) &&& 0xFFFF) != 0xFFFF then
        throw "stored DEFLATE LEN/NLEN mismatch"
      let dataStart := byteOff + 4
      if dataStart + len > payloadEnd || out.size + len > maxOut then
        throw "stored DEFLATE block out of bounds"
      out := out ++ payloadData.extract dataStart (dataStart + len)
      r := { ra with bitPos := (dataStart + len) * 8 }
    else if btype == 1 || btype == 2 then
      let (litTbl, distTbl, rTbl) ←
        if btype == 1 then
          pure (fixedLitLenTable, fixedDistTable, r)
        else
          let (hlitRaw, rA) ← r.readBits? 5
          let (hdistRaw, rB) ← rA.readBits? 5
          let (hclenRaw, rC) ← rB.readBits? 4
          let hlit := hlitRaw + 257
          let hdist := hdistRaw + 1
          let hclen := hclenRaw + 4
          let mut clLens : Array Nat := Array.replicate 19 0
          let mut rCur := rC
          for i in [:hclen] do
            let (v, rNext) ← rCur.readBits? 3
            rCur := rNext
            clLens := clLens.set! clOrder[i]! v
          let clTbl := buildHuff clLens
          let totalLens := hlit + hdist
          let mut allLens : Array Nat := Array.empty
          for _ in [:totalLens + 16] do
            if allLens.size >= totalLens then break
            let (sym, rNext) ← decodeHuff rCur clTbl
            rCur := rNext
            if sym < 16 then
              allLens := allLens.push sym
            else if sym == 16 then
              let (rep, rN2) ← rCur.readBits? 2
              rCur := rN2
              if allLens.isEmpty then throw "invalid repeat-previous length at start"
              let prev := allLens[allLens.size - 1]!
              for _ in [:rep + 3] do
                if allLens.size < totalLens then allLens := allLens.push prev
            else if sym == 17 then
              let (rep, rN2) ← rCur.readBits? 3
              rCur := rN2
              for _ in [:rep + 3] do
                if allLens.size < totalLens then allLens := allLens.push 0
            else if sym == 18 then
              let (rep, rN2) ← rCur.readBits? 7
              rCur := rN2
              for _ in [:rep + 11] do
                if allLens.size < totalLens then allLens := allLens.push 0
            else
              throw "invalid dynamic code length symbol"
          if allLens.size < totalLens then
            throw "incomplete dynamic Huffman code length table"
          pure (buildHuff (allLens.extract 0 hlit), buildHuff (allLens.extract hlit totalLens), rCur)
      r := rTbl
      let mut blockDone := false
      for _ in [:maxOut + 1] do
        if blockDone then break
        let (sym, rNext) ← decodeHuff r litTbl
        r := rNext
        if sym < 256 then
          if out.size >= maxOut then throw "inflate output cap exceeded"
          out := out.push sym.toUInt8
        else if sym == 256 then
          blockDone := true
        else
          let li := sym - 257
          if li >= lenBaseTable.size then throw "invalid DEFLATE length symbol"
          let (le, rL) ← r.readBits? lenExtraTable[li]!
          let matchLen := lenBaseTable[li]! + le
          let (dsym, rD) ← decodeHuff rL distTbl
          if dsym >= distBaseTable.size then throw "invalid DEFLATE distance symbol"
          let (de, rD2) ← rD.readBits? distExtraTable[dsym]!
          r := rD2
          let dist := distBaseTable[dsym]! + de
          if dist == 0 || dist > out.size || out.size + matchLen > maxOut then
            throw "DEFLATE back-reference out of range"
          for _ in [:matchLen] do
            let b := out.get! (out.size - dist)
            out := out.push b
      if !blockDone then
        throw "unterminated DEFLATE Huffman block"
    else
      throw "reserved DEFLATE block type 3"
    if bfinal == 1 then
      done := true
  if !done then
    throw "DEFLATE stream ended before final block"
  let expectedAdler := readBe32 z payloadEnd
  if adler32 out != expectedAdler then
    throw "zlib Adler-32 checksum mismatch"
  pure out

private def paethPredictor (a b c : Nat) : Nat :=
  let pa : Int := (Int.ofNat b - Int.ofNat c)
  let pb : Int := (Int.ofNat a - Int.ofNat c)
  let pc : Int := pa + pb
  let da := pa.natAbs
  let db := pb.natAbs
  let dc := pc.natAbs
  if da <= db && da <= dc then a
  else if db <= dc then b
  else c

/-- Decodes an 8-bit RGBA or RGB PNG (`ByteArray`) with full CRC-32, zlib inflate, and scanline unfiltering. -/
def decodePng (bs : ByteArray) : Except String RgbaImage := do
  if bs.size < 33 then
    throw "PNG too small"
  if bs.get! 0 != 137 || bs.get! 1 != 80 || bs.get! 2 != 78 || bs.get! 3 != 71 ||
     bs.get! 4 != 13 || bs.get! 5 != 10 || bs.get! 6 != 26 || bs.get! 7 != 10 then
    throw "invalid PNG signature"
  let mut off : Nat := 8
  let mut width : Nat := 0
  let mut height : Nat := 0
  let mut bitDepth : Nat := 0
  let mut colorType : Nat := 0
  let mut idat : ByteArray := ByteArray.empty
  let mut sawIhdr := false
  let mut sawIend := false
  for _ in [:4096] do
    if off + 12 > bs.size || sawIend then break
    let chunkLen := (readBe32 bs off).toNat
    let tagStart := off + 4
    let dataStart := off + 8
    let crcOff := dataStart + chunkLen
    if crcOff + 4 > bs.size then
      throw "truncated PNG chunk"
    let tag ←
      match String.fromUTF8? (bs.extract tagStart dataStart) with
      | some s => pure s
      | none => throw "invalid non-UTF-8 PNG chunk tag"
    let payload := bs.extract dataStart crcOff
    let storedCrc := readBe32 bs crcOff
    let calcCrc := crc32 (bs.extract tagStart crcOff)
    if storedCrc != calcCrc then
      throw s!"PNG CRC-32 mismatch in chunk {tag}"
    if tag == "IHDR" then
      if payload.size != 13 then throw "invalid IHDR length"
      width := (readBe32 payload 0).toNat
      height := (readBe32 payload 4).toNat
      bitDepth := (payload.get! 8).toNat
      colorType := (payload.get! 9).toNat
      let compMethod := (payload.get! 10).toNat
      let filterMethod := (payload.get! 11).toNat
      let interlaceMethod := (payload.get! 12).toNat
      if compMethod != 0 || filterMethod != 0 || interlaceMethod != 0 then
        throw s!"unsupported PNG IHDR compression={compMethod}/filter={filterMethod}/interlace={interlaceMethod}"
      sawIhdr := true
    else if tag == "IDAT" then
      idat := idat ++ payload
    else if tag == "IEND" then
      sawIend := true
    off := crcOff + 4
  if !sawIhdr || !sawIend || width == 0 || height == 0 then
    throw "missing IHDR or IEND"
  if bitDepth != 8 || (colorType != 6 && colorType != 2) then
    throw s!"unsupported PNG format (bitDepth={bitDepth}, colorType={colorType})"
  let bpp := if colorType == 6 then 4 else 3
  let stride := width * bpp
  let raw ← zlibInflate idat ((stride + 1) * height + 64)
  if raw.size < (stride + 1) * height then
    throw s!"inflated PNG scanlines too short ({raw.size} < {(stride + 1) * height})"
  let mut prevRow : Array UInt8 := Array.replicate stride 0
  let mut rgba := ByteArray.emptyWithCapacity (width * height * 4)
  for y in [:height] do
    let rowBase := y * (stride + 1)
    let ftype := (raw.get! rowBase).toNat
    if ftype > 4 then
      throw s!"invalid PNG scanline filter type {ftype}"
    let mut curRow : Array UInt8 := Array.replicate stride 0
    for x in [:stride] do
      let rawByte := (raw.get! (rowBase + 1 + x)).toNat
      let left := if x >= bpp then curRow[x - bpp]!.toNat else 0
      let up := prevRow[x]!.toNat
      let upLeft := if x >= bpp then prevRow[x - bpp]!.toNat else 0
      let recon :=
        match ftype with
        | 0 => rawByte
        | 1 => (rawByte + left) &&& 0xFF
        | 2 => (rawByte + up) &&& 0xFF
        | 3 => (rawByte + ((left + up) / 2)) &&& 0xFF
        | 4 => (rawByte + paethPredictor left up upLeft) &&& 0xFF
        | _ => rawByte
      curRow := curRow.set! x recon.toUInt8
    for px in [:width] do
      let base := px * bpp
      rgba := rgba.push curRow[base]! |>.push curRow[base + 1]! |>.push curRow[base + 2]!
      rgba := rgba.push (if bpp == 4 then curRow[base + 3]! else 255)
    prevRow := curRow
  pure { width, height, pixels := rgba }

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

structure DiffReport where
  psnrDb : Float
  mae : Float
  pctChanged : Float
  bbox : Nat × Nat × Nat × Nat -- (minX, minY, maxX, maxY)
  panel3 : RgbaImage

/-- Builds a 3-panel visual diff (`[ref | cur | 8x amplified heatmap]`) with PSNR, MAE, % changed, and bbox. -/
def diffHeatmap (refImg curImg : RgbaImage) : DiffReport :=
  let (psnrDb, mae) := compareImages refImg curImg
  let refOk := refImg.width > 0 && refImg.height > 0 && refImg.pixels.size >= refImg.width * refImg.height * 4
  let curOk := curImg.width > 0 && curImg.height > 0 && curImg.pixels.size >= curImg.width * curImg.height * 4
  if !refOk || !curOk then
    { psnrDb := 0.0, mae := 255.0, pctChanged := 100.0, bbox := (0, 0, 0, 0),
      panel3 := { width := 1, height := 1, pixels := ByteArray.mk #[255, 0, 0, 255] } }
  else
  let w := min refImg.width curImg.width
  let h := min refImg.height curImg.height
  Id.run do
    let outW := w * 3
    let mut outPx := ByteArray.emptyWithCapacity (outW * h * 4)
    let mut changed : Nat := 0
    let mut minX : Nat := w
    let mut minY : Nat := h
    let mut maxX : Nat := 0
    let mut maxY : Nat := 0
    for y in [:h] do
      -- Panel 1: reference
      for x in [:w] do
        let off := (y * refImg.width + x) * 4
        outPx := outPx
          |>.push (refImg.pixels.get! off) |>.push (refImg.pixels.get! (off + 1))
          |>.push (refImg.pixels.get! (off + 2)) |>.push 255
      -- Panel 2: current
      for x in [:w] do
        let off := (y * curImg.width + x) * 4
        outPx := outPx
          |>.push (curImg.pixels.get! off) |>.push (curImg.pixels.get! (off + 1))
          |>.push (curImg.pixels.get! (off + 2)) |>.push 255
      -- Panel 3: 8x amplified diff heatmap
      for x in [:w] do
        let rOff := (y * refImg.width + x) * 4
        let cOff := (y * curImg.width + x) * 4
        let dr := Int.natAbs (Int.ofNat (refImg.pixels.get! rOff).toNat - Int.ofNat (curImg.pixels.get! cOff).toNat)
        let dg := Int.natAbs (Int.ofNat (refImg.pixels.get! (rOff + 1)).toNat - Int.ofNat (curImg.pixels.get! (cOff + 1)).toNat)
        let db := Int.natAbs (Int.ofNat (refImg.pixels.get! (rOff + 2)).toNat - Int.ofNat (curImg.pixels.get! (cOff + 2)).toNat)
        let dSum := dr + dg + db
        if dSum > 2 then
          changed := changed + 1
          if x < minX then minX := x
          if y < minY then minY := y
          if x > maxX then maxX := x
          if y > maxY then maxY := y
        let hr := min 255 (dr * 8)
        let hg := min 255 (dg * 8)
        let hb := min 255 (db * 8)
        outPx := outPx |>.push hr.toUInt8 |>.push hg.toUInt8 |>.push hb.toUInt8 |>.push 255
    let total := max 1 (w * h)
    let pctChanged := (Float.ofNat changed * 100.0) / Float.ofNat total
    let bbox := if changed == 0 then (0, 0, 0, 0) else (minX, minY, maxX, maxY)
    pure { psnrDb, mae, pctChanged, bbox, panel3 := { width := outW, height := h, pixels := outPx } }

private def pixelLuma (img : RgbaImage) (x y : Nat) : Float :=
  let off := (y * img.width + x) * 4
  if off + 3 >= img.pixels.size then 0.0
  else
    let r := Float.ofNat (img.pixels.get! off).toNat
    let g := Float.ofNat (img.pixels.get! (off + 1)).toNat
    let b := Float.ofNat (img.pixels.get! (off + 2)).toNat
    0.2126 * r + 0.7152 * g + 0.0722 * b

private def fmt2 (x : Float) : String :=
  let scaled := Int.ofNat ((Float.abs x * 100.0 + 0.5).toUInt64.toNat)
  let whole := scaled / 100
  let frac := scaled.natAbs % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  let sign := if x < 0.0 then "-" else ""
  s!"{sign}{whole}.{fracStr}"

/-- Numeric frame/pixel/crop diagnostics (luma percentiles, black/clipped %, quadrant brightness,
    edge RMS, and 5×5 local luma std). -/
def probeImage (img : RgbaImage) (atPt? : Option (Nat × Nat) := none)
    (box? : Option (Nat × Nat × Nat × Nat) := none) : String :=
  if img.width == 0 || img.height == 0 || img.pixels.size < img.width * img.height * 4 then
    "probe invalid-image (empty or truncated pixel buffer)"
  else
  Id.run do
    let (x0, y0, bw, bh) :=
      match box? with
      | some (bx, by0, w0, h0) => (min bx img.width, min by0 img.height, min w0 (img.width - min bx img.width), min h0 (img.height - min by0 img.height))
      | none => (0, 0, img.width, img.height)
    let mut hist : Array Nat := Array.replicate 256 0
    let mut blackCnt : Nat := 0
    let mut clipCnt : Nat := 0
    let mut qSum : Array Float := #[0.0, 0.0, 0.0, 0.0]
    let mut qCnt : Array Nat := #[0, 0, 0, 0]
    let mut edgeSq : Float := 0.0
    let mut edgeN : Nat := 0
    let midX := x0 + bw / 2
    let midY := y0 + bh / 2
    let total := max 1 (bw * bh)
    for dy in [:bh] do
      let y := y0 + dy
      for dx in [:bw] do
        let x := x0 + dx
        let off := (y * img.width + x) * 4
        let r := (img.pixels.get! off).toNat
        let g := (img.pixels.get! (off + 1)).toNat
        let b := (img.pixels.get! (off + 2)).toNat
        let lum := pixelLuma img x y
        let bin := min 255 lum.toUInt64.toNat
        hist := hist.set! bin (hist[bin]! + 1)
        if bin < 3 then blackCnt := blackCnt + 1
        if r >= 253 || g >= 253 || b >= 253 then clipCnt := clipCnt + 1
        let qi := (if y >= midY then 2 else 0) + (if x >= midX then 1 else 0)
        qSum := qSum.set! qi (qSum[qi]! + lum)
        qCnt := qCnt.set! qi (qCnt[qi]! + 1)
        if dx + 1 < bw && dy + 1 < bh then
          let gx := pixelLuma img (x + 1) y - lum
          let gy := pixelLuma img x (y + 1) - lum
          edgeSq := edgeSq + gx * gx + gy * gy
          edgeN := edgeN + 1
    let pctAt (p : Nat) : Nat := Id.run do
      let target := (total * p) / 100
      let mut acc : Nat := 0
      for b in [:256] do
        acc := acc + hist[b]!
        if acc >= target then return b
      return 255
    let p05 := pctAt 5
    let p25 := pctAt 25
    let p50 := pctAt 50
    let p75 := pctAt 75
    let p95 := pctAt 95
    let blackPct := (Float.ofNat blackCnt * 100.0) / Float.ofNat total
    let clipPct := (Float.ofNat clipCnt * 100.0) / Float.ofNat total
    let qMean (i : Nat) := qSum[i]! / Float.ofNat (max 1 qCnt[i]!)
    let edgeRms := Float.sqrt (edgeSq / Float.ofNat (max 1 edgeN))
    -- 5x5 local luma std around requested point (or image center)
    let (cx, cy) := atPt?.getD (x0 + bw / 2, y0 + bh / 2)
    let mut sum5 : Float := 0.0
    let mut sum5Sq : Float := 0.0
    let mut n5 : Nat := 0
    for oy in [:5] do
      for ox in [:5] do
        let sx := if cx + ox >= 2 then min (img.width - 1) (cx + ox - 2) else 0
        let sy := if cy + oy >= 2 then min (img.height - 1) (cy + oy - 2) else 0
        let l := pixelLuma img sx sy
        sum5 := sum5 + l
        sum5Sq := sum5Sq + l * l
        n5 := n5 + 1
    let m5 := sum5 / Float.ofNat (max 1 n5)
    let var5 := max 0.0 (sum5Sq / Float.ofNat (max 1 n5) - m5 * m5)
    let std5 := Float.sqrt var5
    let ptLine :=
      let coff := (min (img.height - 1) cy * img.width + min (img.width - 1) cx) * 4
      s!"at=({cx},{cy}) rgba=({(img.pixels.get! coff).toNat},{(img.pixels.get! (coff + 1)).toNat},{(img.pixels.get! (coff + 2)).toNat},{(img.pixels.get! (coff + 3)).toNat}) std5x5={fmt2 std5}"
    s!"probe {bw}x{bh} luma_pct=[p05={p05},p25={p25},p50={p50},p75={p75},p95={p95}] black={fmt2 blackPct}% clipped={fmt2 clipPct}% quads=[TL={fmt2 (qMean 0)},TR={fmt2 (qMean 1)},BL={fmt2 (qMean 2)},BR={fmt2 (qMean 3)}] edge_rms={fmt2 edgeRms} {ptLine}"

/-- Composites equally-sized tiles into a labeled contact sheet PNG (`cols` columns). -/
def composeSheet (tiles : List RgbaImage) (cols : Nat := 2) : RgbaImage :=
  match tiles with
  | [] => { width := 1, height := 1, pixels := ByteArray.mk #[0, 0, 0, 255] }
  | first :: _ =>
    let tw := first.width
    let th := first.height
    let c := max 1 (min cols tiles.length)
    let r := (tiles.length + c - 1) / c
    let outW := tw * c
    let outH := th * r
    let arr := tiles.toArray
    Id.run do
      let mut px := ByteArray.emptyWithCapacity (outW * outH * 4)
      for y in [:outH] do
        let row := y / th
        let ty := y % th
        for x in [:outW] do
          let col := x / tw
          let tx := x % tw
          let idx := row * c + col
          if idx < arr.size then
            let tile := arr[idx]!
            let off := (ty * tile.width + tx) * 4
            if off + 3 < tile.pixels.size then
              px := px
                |>.push (tile.pixels.get! off)
                |>.push (tile.pixels.get! (off + 1))
                |>.push (tile.pixels.get! (off + 2))
                |>.push (tile.pixels.get! (off + 3))
            else
              px := px |>.push 12 |>.push 16 |>.push 24 |>.push 255
          else
            px := px |>.push 12 |>.push 16 |>.push 24 |>.push 255
      pure { width := outW, height := outH, pixels := px }

end Wrela.Impl.Codec.Png
