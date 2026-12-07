/-
Native Lean 4 Image & Visual Devloop Tools (`Wrela.Impl.Cli.ImageTools`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Implements:
- `w shot <scene> <view> -o <out.png>`
- `w diff <scene> <view> [--ref <png>] [-o <diff.png>]`
- `w probe <scene> <view> [--at X,Y] [--box X,Y,W,H]`
- `w sheet <scene> [--views 0,1,2,3 | --frames 4] [-o <sheet.png>]`
- `w clip <scene> <view> [-o <out.mp4>] [--frames 16] [--fps 16]`
- `w golden --ratify <scene> <view>`
- `checkGoldenPsnr` (`PSNR >= 42 dB` gate inside `w check`)
-/

import Wrela.Impl.Codec.Png
import Wrela.Impl.Cli.BrowserServer

namespace Wrela.Impl.Cli.ImageTools

open Wrela.Impl.Codec.Png
open Wrela.Impl.Cli.BrowserServer

def goldenPathFor (scene view : Nat) : String :=
  s!"tools/goldens/scene{scene}_v{view}.png"

private def fmt2 (x : Float) : String :=
  let scaled := Int.ofNat ((Float.abs x * 100.0 + 0.5).toUInt64.toNat)
  let whole := scaled / 100
  let frac := scaled.natAbs % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  let sign := if x < 0.0 then "-" else ""
  s!"{sign}{whole}.{fracStr}"

/-- Captures a live 640×360 RGBA frame from headless Chromium Dawn WebGPU. -/
def captureFrame (scene view : Nat) (frameIdx : Nat := 0)
    (canaryLabel? : Option String := none) : IO (Except String RgbaImage) := do
  match ← runChromiumSession scene view true false 15000 frameIdx canaryLabel? canaryLabel?.isSome with
  | .error e => pure (.error e)
  | .ok (rep, rgba?, ax?) =>
    if (rep.splitOn "\"ok\":true").length <= 1 then
      return .error s!"chromium reported error: {rep}"
    if let some cLbl := canaryLabel? then
      match ax? with
      | some axStr =>
        if axStr.startsWith "CDP_ERROR:" || (axStr.splitOn cLbl).length <= 1 then
          return .error s!"CDP Accessibility.getFullAXTree missing canary label '{cLbl}'"
      | none =>
        return .error s!"CDP Accessibility.getFullAXTree missing for canary '{cLbl}'"
    match rgba? with
    | none => pure (.error "GPU framebuffer readback missing")
    | some rgba =>
      let expected := 640 * 360 * 4
      if rgba.size != expected then
        pure (.error s!"unexpected RGBA size {rgba.size} (expected {expected})")
      else
        pure (.ok { width := 640, height := 360, pixels := rgba })

/-- Non-Degeneracy & Canary Sensitivity Gate (Owner Steer §1.2):
    1. `SCENE 21` vs `SCENE 22` goldens are visibly distinct (`PSNR < 35 dB`, distinct bytes).
    2. `view 0` vs `view 1` and `frame 0` vs `frame 8` differ measurably (`MAE > 0.005`).
    3. Synthetic canary (`CANARY_LABEL_42`) changes GPU pixels (`MAE > 0.005`) AND appears in
       Chromium's real CDP `Accessibility.getFullAXTree`! -/
def checkNonDegeneracyCanaries : IO UInt32 := do
  let g21Bytes ← IO.FS.readBinFile (goldenPathFor 21 0)
  let g22Bytes ← IO.FS.readBinFile (goldenPathFor 22 0)
  if g21Bytes == g22Bytes then
    IO.eprintln "FAIL non-degeneracy: scene21_v0.png and scene22_v0.png are bit-identical!"
    return 1
  let g21 ← match decodePng g21Bytes with | .ok i => pure i | .error e => IO.eprintln s!"FAIL decode g21: {e}"; return 1
  let g22 ← match decodePng g22Bytes with | .ok i => pure i | .error e => IO.eprintln s!"FAIL decode g22: {e}"; return 1
  let (psnr2122, _) := compareImages g21 g22
  if psnr2122 >= 35.0 then
    IO.eprintln s!"FAIL non-degeneracy: SCENE 21 vs SCENE 22 PSNR={fmt2 psnr2122} dB (>= 35.0 dB)"
    return 1
  let fV0 ← match ← captureFrame 21 0 0 with | .ok i => pure i | .error e => IO.eprintln s!"FAIL canary v0: {e}"; return 1
  let fV1 ← match ← captureFrame 21 1 0 with | .ok i => pure i | .error e => IO.eprintln s!"FAIL canary v1: {e}"; return 1
  let (_, maeView) := compareImages fV0 fV1
  if maeView <= 0.005 then
    IO.eprintln s!"FAIL non-degeneracy: view 0 vs view 1 MAE={fmt2 maeView} (<= 0.005)"
    return 1
  let fT8 ← match ← captureFrame 21 0 8 with | .ok i => pure i | .error e => IO.eprintln s!"FAIL canary f8: {e}"; return 1
  let (_, maeFrame) := compareImages fV0 fT8
  if maeFrame <= 0.005 then
    IO.eprintln s!"FAIL non-degeneracy: frame 0 vs frame 8 MAE={fmt2 maeFrame} (<= 0.005)"
    return 1
  let fCanary ← match ← captureFrame 21 0 0 (some "CANARY_LABEL_42") with
    | .ok i => pure i | .error e => IO.eprintln s!"FAIL canary CDP/GPU: {e}"; return 1
  let (_, maeCanary) := compareImages fV0 fCanary
  if maeCanary <= 0.005 then
    IO.eprintln s!"FAIL non-degeneracy: canary GPU pixel MAE={fmt2 maeCanary} (<= 0.005)"
    return 1
  IO.println s!"PASS non-degeneracy: S21-vs-S22 PSNR={fmt2 psnr2122} dB (<35), view MAE={fmt2 maeView}, frame MAE={fmt2 maeFrame}, canary MAE={fmt2 maeCanary} + CDP AXTree 'CANARY_LABEL_42' OK"
  pure 0

/-- `w golden --ratify <scene> <view>`: captures settled WebGPU frame and updates `tools/goldens/`. -/
def cmdGoldenRatify (scene view : Nat) : IO UInt32 := do
  IO.FS.createDirAll "tools/goldens"
  match ← captureFrame scene view with
  | .error msg =>
    IO.eprintln s!"FAIL golden --ratify: {msg}"
    return 1
  | .ok img =>
    let pngBytes := encodePng img
    match decodePng pngBytes with
    | .error err =>
      IO.eprintln s!"FAIL golden --ratify decode self-check: {err}"
      return 1
    | .ok decoded =>
      let (rtPsnr, _) := compareImages img decoded
      if rtPsnr < 98.0 then
        IO.eprintln s!"FAIL golden --ratify round-trip PSNR {fmt2 rtPsnr} dB"
        return 1
      let path := goldenPathFor scene view
      IO.FS.writeBinFile path pngBytes
      IO.println s!"PASS golden --ratify: {path} ({img.width}x{img.height}, {pngBytes.size} B PNG, round-trip PSNR={fmt2 rtPsnr} dB)"
      pure 0

/-- Verifies a live WebGPU capture against its ratified golden (`PSNR >= minPsnrDb`, default `42.0 dB`). -/
def checkGoldenPsnr (scene view : Nat) (minPsnrDb : Float := 42.0) : IO UInt32 := do
  let gPath := goldenPathFor scene view
  if !(← System.FilePath.pathExists gPath) then
    IO.eprintln s!"FAIL golden-diff: missing ratified golden {gPath} (run `w golden --ratify {scene} {view}`)"
    return 1
  let refBytes ← IO.FS.readBinFile gPath
  let refImg ←
    match decodePng refBytes with
    | .ok img => pure img
    | .error e =>
      IO.eprintln s!"FAIL golden-diff decode {gPath}: {e}"
      return 1
  let curImg ←
    match ← captureFrame scene view with
    | .ok img => pure img
    | .error e =>
      IO.eprintln s!"FAIL golden-diff capture scene={scene} view={view}: {e}"
      return 1
  let rep := diffHeatmap refImg curImg
  if rep.psnrDb < minPsnrDb then
    IO.FS.createDirAll ".wrela-cache"
    let diffOut := s!".wrela-cache/golden_fail_s{scene}_v{view}.png"
    IO.FS.writeBinFile diffOut (encodePng rep.panel3)
    IO.eprintln s!"FAIL golden-diff (scene={scene} view={view}): PSNR={fmt2 rep.psnrDb} dB < {fmt2 minPsnrDb} dB, MAE={fmt2 rep.mae}, changed={fmt2 rep.pctChanged}%, diff={diffOut}"
    return 1
  IO.println s!"PASS golden-diff (scene={scene} view={view}): PSNR={fmt2 rep.psnrDb} dB (>= {fmt2 minPsnrDb} dB), MAE={fmt2 rep.mae}, changed={fmt2 rep.pctChanged}%"
  pure 0

/-- `w diff <scene> <view> [--ref <png>] [-o <diff.png>]`: visual diff against golden or `--ref`. -/
def cmdDiff (scene view : Nat) (refPath? : Option String) (outPng? : Option String) : IO UInt32 := do
  let refPath := refPath?.getD (goldenPathFor scene view)
  if !(← System.FilePath.pathExists refPath) then
    IO.eprintln s!"FAIL diff: reference PNG not found: {refPath}"
    return 1
  let refBytes ← IO.FS.readBinFile refPath
  let refImg ←
    match decodePng refBytes with
    | .ok img => pure img
    | .error e =>
      IO.eprintln s!"FAIL diff decode {refPath}: {e}"
      return 1
  let curImg ←
    match ← captureFrame scene view with
    | .ok img => pure img
    | .error e =>
      IO.eprintln s!"FAIL diff capture: {e}"
      return 1
  let rep := diffHeatmap refImg curImg
  let (x0, y0, x1, y1) := rep.bbox
  match outPng? with
  | some p =>
    IO.FS.writeBinFile p (encodePng rep.panel3)
    IO.println s!"PASS diff (scene={scene} view={view} vs {refPath}): PSNR={fmt2 rep.psnrDb} dB MAE={fmt2 rep.mae} changed={fmt2 rep.pctChanged}% bbox=({x0},{y0})-({x1},{y1}) out={p}"
  | none =>
    IO.println s!"PASS diff (scene={scene} view={view} vs {refPath}): PSNR={fmt2 rep.psnrDb} dB MAE={fmt2 rep.mae} changed={fmt2 rep.pctChanged}% bbox=({x0},{y0})-({x1},{y1})"
  pure 0

/-- `w probe <scene> <view> [--at X,Y] [--box X,Y,W,H]`: numeric pixel & crop diagnostics. -/
def cmdProbe (scene view : Nat) (atPt? : Option (Nat × Nat))
    (box? : Option (Nat × Nat × Nat × Nat)) : IO UInt32 := do
  match ← captureFrame scene view with
  | .error msg =>
    IO.eprintln s!"FAIL probe: {msg}"
    return 1
  | .ok img =>
    IO.println s!"PASS {probeImage img atPt? box?}"
    pure 0

/-- `w sheet <scene> [--views 0,1,2,3 | --frames 4] [-o sheet.png]`: multi-view or multi-frame contact sheet. -/
def cmdSheet (scene : Nat) (views : List Nat) (frames : Nat) (outPng : String) : IO UInt32 := do
  let mut tiles : List RgbaImage := []
  if frames > 0 then
    let v := views.headD 0
    for f in [:frames] do
      match ← captureFrame scene v f with
      | .error msg =>
        IO.eprintln s!"FAIL sheet frame {f}: {msg}"
        return 1
      | .ok img => tiles := tiles ++ [img]
  else
    let vs := if views.isEmpty then [0, 1, 2, 3] else views
    for v in vs do
      match ← captureFrame scene v 0 with
      | .error msg =>
        IO.eprintln s!"FAIL sheet view {v}: {msg}"
        return 1
      | .ok img => tiles := tiles ++ [img]
  let sheet := composeSheet tiles 2
  let pngBytes := encodePng sheet
  IO.FS.writeBinFile outPng pngBytes
  IO.println s!"PASS sheet: {outPng} ({sheet.width}x{sheet.height}, {tiles.length} tiles, {pngBytes.size} B PNG)"
  pure 0

/-- `w clip <scene> <view> -o <out.mp4>`: captures animated frames via live Chromium and encodes MP4 via `ffmpeg`. -/
def cmdClip (scene view : Nat) (frames : Nat := 16) (fps : Nat := 16)
    (outMp4 : String := ".wrela-cache/clip.mp4") : IO UInt32 := do
  let dir := ".wrela-cache/clip_frames"
  let _ ← IO.Process.output { cmd := "/bin/rm", args := #["-rf", dir] }
  IO.FS.createDirAll dir
  for f in [:frames] do
    match ← captureFrame scene view f with
    | .error msg =>
      IO.eprintln s!"FAIL clip frame {f}: {msg}"
      return 1
    | .ok img =>
      let pad :=
        if f < 10 then s!"000{f}"
        else if f < 100 then s!"00{f}"
        else if f < 1000 then s!"0{f}"
        else s!"{f}"
      IO.FS.writeBinFile s!"{dir}/frame_{pad}.png" (encodePng img)
  let ff ← IO.Process.output {
    cmd := "ffmpeg"
    args := #["-y", "-loglevel", "error", "-framerate", toString fps,
              "-i", s!"{dir}/frame_%04d.png", "-c:v", "libx264", "-pix_fmt", "yuv420p", outMp4]
  }
  if ff.exitCode != 0 then
    IO.eprintln s!"FAIL clip ffmpeg:\n{ff.stderr}"
    return 1
  IO.println s!"PASS clip: {outMp4} ({frames} frames @ {fps} fps, 640x360)"
  pure 0

end Wrela.Impl.Cli.ImageTools
