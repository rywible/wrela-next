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
import Wrela.Impl.Sim.CpuRefImage
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch3.VisualCert

namespace Wrela.Impl.Cli.ImageTools

open Wrela.Impl.Codec.Png
open Wrela.Impl.Cli.BrowserServer
open Wrela.Impl.Sim.CpuRefImage
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch3.VisualCert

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
    match validateChromiumReport rep ax? canaryLabel?.isSome canaryLabel? with
    | .error e => return .error e
    | .ok () => pure ()
    match rgba? with
    | none => pure (.error "GPU framebuffer readback missing")
    | some rgba =>
      let expected := 640 * 360 * 4
      if rgba.size != expected then
        pure (.error s!"unexpected RGBA size {rgba.size} (expected {expected})")
      else
        pure (.ok { width := 640, height := 360, pixels := rgba })

private def rgbaToImage (rgba? : Option ByteArray) (label : String) : Except String RgbaImage :=
  match rgba? with
  | none => .error s!"{label}: GPU framebuffer readback missing"
  | some rgba =>
    let expected := 640 * 360 * 4
    if rgba.size != expected then
      .error s!"{label}: unexpected RGBA size {rgba.size} (expected {expected})"
    else
      .ok { width := 640, height := 360, pixels := rgba }

/-- Compares an already-captured `curImg` against its ratified golden (`PSNR >= minPsnrDb`). -/
def checkGoldenPsnrWithImage (scene view : Nat) (curImg : RgbaImage) (minPsnrDb : Float := 42.0) : IO UInt32 := do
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
  let rep := diffHeatmap refImg curImg
  if rep.psnrDb < minPsnrDb then
    IO.FS.createDirAll ".wrela-cache"
    let diffOut := s!".wrela-cache/golden_fail_s{scene}_v{view}.png"
    IO.FS.writeBinFile diffOut (encodePng rep.panel3)
    IO.eprintln s!"FAIL golden-diff (scene={scene} view={view}): PSNR={fmt2 rep.psnrDb} dB < {fmt2 minPsnrDb} dB, MAE={fmt2 rep.mae}, changed={fmt2 rep.pctChanged}%, diff={diffOut}"
    return 1
  IO.println s!"PASS golden-diff (scene={scene} view={view}): PSNR={fmt2 rep.psnrDb} dB (>= {fmt2 minPsnrDb} dB), MAE={fmt2 rep.mae}, changed={fmt2 rep.pctChanged}%"
  pure 0

/-- Single-boot batched Chromium suite for `w check`: runs Stage 2 (`web-check` + CDP AXTree)
    and, when `includeStage6 = true`, Stage 6 goldens (`SCENE 21` + `SCENE 22` `PSNR >= 42 dB`)
    + all non-degeneracy & CDP AXTree canaries (`view 1`, `frame 8`, `CANARY_LABEL_42`) in ONE
    shared headless Chrome session (reusing `(21, 0, f0)` across all 3 consumers). -/
def runBatchedCheckBrowserSuite (includeStage6 : Bool) : IO UInt32 := do
  let specs : List BatchCaptureSpec :=
    if includeStage6 then
      [
        { sceneId := 21, viewId := 0, frameIdx := 0, shot := true, canaryLabel := "" },
        { sceneId := 22, viewId := 0, frameIdx := 0, shot := true, canaryLabel := "" },
        { sceneId := 21, viewId := 1, frameIdx := 0, shot := true, canaryLabel := "" },
        { sceneId := 21, viewId := 0, frameIdx := 8, shot := true, canaryLabel := "" },
        { sceneId := 21, viewId := 0, frameIdx := 0, shot := true, canaryLabel := "CANARY_LABEL_42" }
      ]
    else
      [{ sceneId := 21, viewId := 0, frameIdx := 0, shot := false, canaryLabel := "" }]
  match ← runChromiumBatch specs true false 25000 with
  | .error msg =>
    IO.eprintln s!"FAIL chromium-batch: {msg}"
    return 1
  | .ok res =>
    match validateChromiumReport res.report res.axMap[0]? true none with
    | .error e =>
      IO.eprintln s!"FAIL {e}"
      return 1
    | .ok () => pure ()
    IO.println s!"PASS web-check: headless Chromium V8 Epoch 2 deck.wasm (10k LRU+WTZ3+AOT tick+.wreel v2 verified) + modal16 + WebGPU 5/5 WGSL (0 per-scene compiles, visbuf+0 errors) + CDP Accessibility.getFullAXTree OK (scene=21 view=0, 1-boot batch={specs.length})"
    if !includeStage6 then
      return 0
    let f21 ← match rgbaToImage res.rgbaMap[0]? "scene21_v0" with | .ok i => pure i | .error e => IO.eprintln s!"FAIL {e}"; return 1
    let f22 ← match rgbaToImage res.rgbaMap[1]? "scene22_v0" with | .ok i => pure i | .error e => IO.eprintln s!"FAIL {e}"; return 1
    let fV1 ← match rgbaToImage res.rgbaMap[2]? "scene21_v1" with | .ok i => pure i | .error e => IO.eprintln s!"FAIL {e}"; return 1
    let fT8 ← match rgbaToImage res.rgbaMap[3]? "scene21_f8" with | .ok i => pure i | .error e => IO.eprintln s!"FAIL {e}"; return 1
    let fCanary ← match rgbaToImage res.rgbaMap[4]? "scene21_canary" with | .ok i => pure i | .error e => IO.eprintln s!"FAIL {e}"; return 1
    let gp21 ← checkGoldenPsnrWithImage 21 0 f21 42.0
    if gp21 != 0 then return gp21
    let gp22 ← checkGoldenPsnrWithImage 22 0 f22 42.0
    if gp22 != 0 then return gp22
    -- Non-degeneracy & canary sensitivity checks (identical thresholds, zero weakened invariants)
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
    let (_, maeView) := compareImages f21 fV1
    if maeView <= 0.005 then
      IO.eprintln s!"FAIL non-degeneracy: view 0 vs view 1 MAE={fmt2 maeView} (<= 0.005)"
      return 1
    let (_, maeFrame) := compareImages f21 fT8
    if maeFrame <= 0.005 then
      IO.eprintln s!"FAIL non-degeneracy: frame 0 vs frame 8 MAE={fmt2 maeFrame} (<= 0.005)"
      return 1
    match res.axMap[4]? with
    | none =>
      IO.eprintln "FAIL canary CDP Accessibility.getFullAXTree missing for 'CANARY_LABEL_42'"
      return 1
    | some axStr =>
      if axStr.startsWith "CDP_ERROR:" || (axStr.splitOn "CANARY_LABEL_42").length <= 1 then
        IO.eprintln "FAIL canary CDP Accessibility.getFullAXTree missing label 'CANARY_LABEL_42'"
        return 1
    let (_, maeCanary) := compareImages f21 fCanary
    if maeCanary <= 0.005 then
      IO.eprintln s!"FAIL non-degeneracy: canary GPU pixel MAE={fmt2 maeCanary} (<= 0.005)"
      return 1
    IO.println s!"PASS non-degeneracy: S21-vs-S22 PSNR={fmt2 psnr2122} dB (<35), view MAE={fmt2 maeView}, frame MAE={fmt2 maeFrame}, canary MAE={fmt2 maeCanary} + CDP AXTree 'CANARY_LABEL_42' OK"
    pure 0

/-- Non-Degeneracy & Canary Sensitivity Gate (standalone single-boot batch). -/
def checkNonDegeneracyCanaries : IO UInt32 := do
  runBatchedCheckBrowserSuite true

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

/-- Renders a compiled `web/scene<N>.wreel` bundle offline on CPU via `CpuRefImage` (`0` Chromium!). -/
def renderCpuOracleScene (scene view : Nat) (frameIdx : Nat := 0) : IO (Except String CpuOracleFrame) := do
  let path := s!"web/scene{scene}.wreel"
  if !(← System.FilePath.pathExists path) then
    return .error s!"missing compiled .wreel v2 bundle: {path} (run `w emit`)"
  let raw ← IO.FS.readBinFile path
  match parseWreelV2 raw.data.toList with
  | none => pure (.error s!"corrupt/unparseable .wreel v2 bundle: {path}")
  | some b => pure (.ok (renderCpuOracleFrame b view frameIdx))

/-- `w shot <scene> <view> --cpu-oracle -o <out.png>`: offline CPU reference PNG capture (`0` Chromium). -/
def cmdShotCpuOracle (scene view : Nat) (outPng : String) : IO UInt32 := do
  match ← renderCpuOracleScene scene view 0 with
  | .error e =>
    IO.eprintln s!"FAIL shot --cpu-oracle: {e}"
    return 1
  | .ok frame =>
    let img : RgbaImage := { width := frame.width, height := frame.height, pixels := frame.rgba }
    IO.FS.writeBinFile outPng (encodePng img)
    IO.println s!"PASS shot --cpu-oracle (scene={scene} view={view}): {outPng} ({img.width}x{img.height}, 0 Chromium)"
    pure 0

/-- `w probe <scene> <view> --cpu-oracle [--at X,Y] [--box X,Y,W,H]`: offline CPU-oracle pixel probe. -/
def cmdProbeCpuOracle (scene view : Nat) (atPt? : Option (Nat × Nat))
    (box? : Option (Nat × Nat × Nat × Nat)) : IO UInt32 := do
  match ← renderCpuOracleScene scene view 0 with
  | .error e =>
    IO.eprintln s!"FAIL probe --cpu-oracle: {e}"
    return 1
  | .ok frame =>
    let img : RgbaImage := { width := frame.width, height := frame.height, pixels := frame.rgba }
    IO.println s!"PASS probe --cpu-oracle (scene={scene} view={view}, 0 Chromium): {probeImage img atPt? box?}"
    pure 0

/-- Two-part ULP-aware CPU-oracle vs live Dawn WebGPU parity check (`>= 44 dB` smooth interior,
    `>= 42 dB` `1 px` envelope, `< 1.5%` boundary pixels). -/
def checkCpuOracleDawnParity (scene view : Nat) : IO UInt32 := do
  let cpu ← match ← renderCpuOracleScene scene view 0 with
    | .ok f => pure f
    | .error e => IO.eprintln s!"FAIL cpu-oracle parity (scene={scene}): {e}"; return 1
  let dawnImg ← match ← captureFrame scene view 0 with
    | .ok img => pure img
    | .error e => IO.eprintln s!"FAIL cpu-oracle parity Dawn capture (scene={scene}): {e}"; return 1
  let m := compareCpuOracleToDawnRgba cpu dawnImg.pixels
  let bndPct := Float.ofNat m.boundaryPxBps / 100.0
  if m.interiorPsnrCentiDb < 4400 || m.envelopePsnrCentiDb < 4200 || m.boundaryPxBps >= 150 then
    IO.eprintln s!"FAIL cpu-oracle parity (scene={scene} view={view}): interior={fmt2 m.interiorPsnrDb} dB (need >=44.00), envelope={fmt2 m.envelopePsnrDb} dB (need >=42.00), boundary={fmt2 bndPct}% (need <1.50%)"
    return 1
  IO.println s!"PASS cpu-oracle parity (scene={scene} view={view}): interior={fmt2 m.interiorPsnrDb} dB (>=44), envelope={fmt2 m.envelopePsnrDb} dB (>=42), boundary={fmt2 bndPct}% (<1.5%)"
  pure 0

/-- `w sheet <scene> [--views 0,1,2,3 | --frames 4] [-o sheet.png]`: multi-view or multi-frame contact sheet in 1 Chrome boot. -/
def cmdSheet (scene : Nat) (views : List Nat) (frames : Nat) (outPng : String) : IO UInt32 := do
  let specs : List BatchCaptureSpec :=
    if frames > 0 then
      let v := views.headD 0
      (List.range frames).map fun f => { sceneId := scene, viewId := v, frameIdx := f, shot := true }
    else
      let vs := if views.isEmpty then [0, 1, 2, 3] else views
      vs.map fun v => { sceneId := scene, viewId := v, frameIdx := 0, shot := true }
  match ← runChromiumBatch specs false false 30000 with
  | .error msg =>
    IO.eprintln s!"FAIL sheet: {msg}"
    return 1
  | .ok res =>
    match validateChromiumReport res.report none false none with
    | .error ve =>
      IO.eprintln s!"FAIL sheet: {ve}"
      return 1
    | .ok () => pure ()
    let mut tiles : List RgbaImage := []
    for idx in [:specs.length] do
      match rgbaToImage res.rgbaMap[idx]? s!"sheet tile {idx}" with
      | .error msg =>
        IO.eprintln s!"FAIL {msg}"
        return 1
      | .ok img => tiles := tiles ++ [img]
    let sheet := composeSheet tiles 2
    let pngBytes := encodePng sheet
    IO.FS.writeBinFile outPng pngBytes
    IO.println s!"PASS sheet: {outPng} ({sheet.width}x{sheet.height}, {tiles.length} tiles, {pngBytes.size} B PNG, 1-boot batch)"
    pure 0

/-- `w clip <scene> <view> -o <out.mp4>`: captures animated frames in 1 Chrome boot and encodes MP4 via `ffmpeg`. -/
def cmdClip (scene view : Nat) (frames : Nat := 16) (fps : Nat := 16)
    (outMp4 : String := ".wrela-cache/clip.mp4") : IO UInt32 := do
  let dir := ".wrela-cache/clip_frames"
  let _ ← IO.Process.output { cmd := "/bin/rm", args := #["-rf", dir] }
  IO.FS.createDirAll dir
  let specs : List BatchCaptureSpec :=
    (List.range frames).map fun f => { sceneId := scene, viewId := view, frameIdx := f, shot := true }
  match ← runChromiumBatch specs false false 45000 with
  | .error msg =>
    IO.eprintln s!"FAIL clip: {msg}"
    return 1
  | .ok res =>
    match validateChromiumReport res.report none false none with
    | .error ve =>
      IO.eprintln s!"FAIL clip: {ve}"
      return 1
    | .ok () => pure ()
    for f in [:frames] do
      match rgbaToImage res.rgbaMap[f]? s!"clip frame {f}" with
      | .error msg =>
        IO.eprintln s!"FAIL {msg}"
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
  IO.println s!"PASS clip: {outMp4} ({frames} frames @ {fps} fps, 640x360, 1-boot batch)"
  pure 0

end Wrela.Impl.Cli.ImageTools
