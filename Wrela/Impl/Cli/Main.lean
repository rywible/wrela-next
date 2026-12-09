/-
Native Lean 4 Devloop CLI (`Wrela.Impl.Cli.Main` -> `w`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]` FFI.
Spawns standalone `wrela-audit` executable for kernel/spec/deps auditing.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.DeckWasm
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Impl.Cli.SpecRatify
import Wrela.Impl.Cli.BrowserServer
import Wrela.Impl.Cli.ImageTools
import Wrela.Impl.Cli.SimPerf
import Wrela.Impl.Cli.LayersAndGate
import Wrela.Impl.Deck.EmitAotWasm
import Wrela.Impl.Wgsl.EmitFluxVm
import Wrela.Impl.JsEmit.EmitJs
import Wrela.Impl.Codec.Png
import Wrela.Impl.Crypto.Sha256
import Wrela.Impl.Ir.Compiler
import Wrela.Impl.Ir.FluxBounds
import Wrela.Impl.Frontend.Desugar
import Wrela.Impl.Frontend.SpecAudit
import Wrela.Impl.Opt
import Wrela.Impl.Verify
import Wrela.Impl.Sim.CpuRefImage
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch3.VisualCert

namespace Wrela.Impl.Cli.Main

open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Impl.Cli.SpecRatify
open Wrela.Impl.Cli.BrowserServer
open Wrela.Impl.Cli.ImageTools
open Wrela.Impl.Cli.SimPerf
open Wrela.Impl.Cli.LayersAndGate
open Wrela.Impl.Deck.EmitAotWasm
open Wrela.Impl.Wgsl.EmitFluxVm
open Wrela.Impl.JsEmit.EmitJs
open Wrela.Impl.Codec.Png
open Wrela.Impl.Frontend.Desugar
open Wrela.Impl.Frontend.SpecAudit
open Wrela.Impl.Opt.Netcode
open Wrela.Impl.Opt.AutoTune
open Wrela.Impl.Verify.FieldCert
open Wrela.Impl.Verify.OpticalCert
open Wrela.Impl.Verify.SpatialCert
open Wrela.Impl.Sim.CpuRefImage
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch3.VisualCert

private def runCmd (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  pure (out.exitCode, out.stdout, out.stderr)

private def readActiveStage : IO Nat := do
  if !(← System.FilePath.pathExists "tools/stage-gate.json") then
    return 0
  let raw ← IO.FS.readFile "tools/stage-gate.json"
  let parts := raw.splitOn "\"stage\":"
  if parts.length < 2 then
    return 0
  let rest := parts[1]!.trimAsciiStart.toString
  let digits := rest.takeWhile Char.isDigit
  pure (digits.toString.toNat?.getD 0)

/-- Compiles all 9 Epoch 3 static/showcase scenes (`SCENE 1, 4, 12, 13, 14, 15, 19, 21, 22`)
    plus the `SCENE 21` mutation canary directly from `game/scenes/scene_*.wrela` via the
    verified Dual-RVSDG compiler (`Desugar.compileWrelaFileToArtifact`). -/
private def compileAllEpoch3WreelBundles : IO (Except String (List (String × ByteArray))) := do
  let mut out : List (String × ByteArray) := []
  for (sid, srcPath, outPath) in epoch3SceneManifest do
    match ← compileWrelaFileToArtifact sid 0 false srcPath 0.0 with
    | .error e => return .error s!"scene {sid.toNat} ({srcPath}): {e}"
    | .ok art =>
      out := out ++ [(outPath, ByteArray.mk (serializeWreelV2 art.bundle).toArray)]
  -- Also emit the `SCENE 21` geometry+rule mutation canary via the exact same Dual-RVSDG path!
  match ← compileWrelaFileToArtifact 21 0 true "game/scenes/scene_21_canary.wrela" 0.5 with
  | .error e => return .error s!"scene21_canary: {e}"
  | .ok art =>
    out := out ++ [("web/scene21_canary.wreel", ByteArray.mk (serializeWreelV2 art.bundle).toArray)]
  pure (.ok out)

/-- Certifies `productionLightingBsdf`, canonical presets, AND real tokenized `lib/kit/substances/*.wrela`
    files on disk via `OpticalCert.certifySubstanceSource`. -/
private def certifyAllKitMaterialsOnDisk : IO (Except String Nat) := do
  let baseCnt ← match certifyAllKitMaterials with
    | .ok n => pure n
    | .error e => return .error e
  let mut tot := baseCnt
  for path in canonicalKitSubstanceFiles do
    if !(← System.FilePath.pathExists path) then
      return .error s!"FAIL OpticalCert: missing kit substance file {path}"
    let src ← IO.FS.readFile path
    match certifySubstanceSource path src with
    | .ok k => tot := tot + k
    | .error e => return .error e
  pure (.ok tot)

/-- Certifies baseline spatial invariants PLUS real navigable corridors & pier disjointness
    lifted directly from `game/scenes/{scene_06_holes,scene_22_duel}.wrela`! -/
private def certifyAllGameScenesSpatialOnDisk : IO (Except String Nat) := do
  let baseCnt ← match certifyBaselineSpatialScene with
    | .ok n => pure n
    | .error e => return .error e
  let mut tot := baseCnt
  let liftSceneFile (path : String) : IO (Except String Wrela.Spec.Epoch3.FluxDomain.FluxDomainExpr) := do
    if !(← System.FilePath.pathExists path) then
      return .error s!"FAIL SpatialCert: missing scene file {path}"
    let src ← IO.FS.readFile path
    let u := desugarWrelaSource src
    match u.fieldExpr? with
    | none => return .error s!"FAIL SpatialCert: no field fn parsed in {path}"
    | some fe =>
      let ws := compileSurfaceFieldToFluxV2 fe 0.0
      match liftFluxV2TapeToDomainExpr ws with
      | some ex => pure (.ok ex)
      | none => return .error s!"FAIL SpatialCert: failed to lift FluxV2 tape from {path}"
  -- 1. `scene_06_holes.wrela`: verify navigable corridor (`r = 0.30 m`) through the twin piers at `x = 0, y = 0.8 m`
  match ← liftSceneFile "game/scenes/scene_06_holes.wrela" with
  | .error e => return .error e
  | .ok holesExpr =>
    let wps : List Vec3Micro := [
      { x := 0, y := 800000, z := -2000000 },
      { x := 0, y := 800000, z :=  2000000 }
    ]
    match certifySceneNavigableExpr "scene_06_holes" holesExpr wps 300000 with
    | .ok k => tot := tot + k
    | .error e => return .error e
  -- 2. `scene_22_duel.wrela`: verify navigable sanctuary corridor (`r = 0.30 m`) between the twin spires (`x = 0, y = 0.2 m, z = -2..2 m`)
  match ← liftSceneFile "game/scenes/scene_22_duel.wrela" with
  | .error e => return .error e
  | .ok duelExpr =>
    let wps : List Vec3Micro := [
      { x := 0, y := 200000, z := -2000000 },
      { x := 0, y := 200000, z :=  2000000 }
    ]
    match certifySceneNavigableExpr "scene_22_duel" duelExpr wps 300000 with
    | .ok k => tot := tot + k
    | .error e => return .error e
  -- 3. `scene_06_holes.wrela`: extract the two `.plinthBox` piers DIRECTLY from disk (zero hardcoded coords!)
  --    and certify octree disjointness (`clearance >= 0.70 m`) between left and right piers!
  let holesSrc ← IO.FS.readFile "game/scenes/scene_06_holes.wrela"
  let rec collectPlinths : SurfaceFieldExpr → List SurfaceFieldExpr
    | .minField a b => collectPlinths a ++ collectPlinths b
    | .maxField a b => collectPlinths a ++ collectPlinths b
    | .plinthBox cx cy cz hx hy hz => [.plinthBox cx cy cz hx hy hz]
    | _ => []
  let piers := match (desugarWrelaSource holesSrc).fieldExpr? with
    | some fe => collectPlinths fe
    | none => []
  match piers with
  | pL :: pR :: _ =>
    let leftPierWs := compileSurfaceFieldToFluxV2 pL 0.0
    let rightPierWs := compileSurfaceFieldToFluxV2 pR 0.0
    match liftFluxV2TapeToDomainExpr leftPierWs, liftFluxV2TapeToDomainExpr rightPierWs with
    | some fL, some fR =>
      let pierBox : Box3Micro := {
        minX := -2000000, maxX := 2000000, minY := 0, maxY := 1600000, minZ := -500000, maxZ := 500000
      }
      match certifySceneDisjointExpr "scene_06_holes_piers" fL fR pierBox 700000 with
      | .ok k => tot := tot + k
      | .error e => return .error e
    | _, _ => return .error "FAIL SpatialCert: failed to lift parsed scene_06_holes pier primitives"
  | _ => return .error "FAIL SpatialCert: expected >= 2 parsed plinthBox piers in game/scenes/scene_06_holes.wrela"
  pure (.ok tot)

/-- Emits all `@generated` artifacts (`web/deck.wasm`, `web/modal16.wasm`,
    `5/5` `web/deck_*.wgsl`, `6/6` `web/*.gen.*` browser shell files, and `10` signed `.wreel` v2
    bundles for all `9` Epoch 3 scenes + canary). -/
def cmdEmit : IO UInt32 := do
  IO.FS.createDirAll "web"
  let deckRaw := emitDeckWasmV2
  let modalRaw := emitModal16WasmV2
  IO.FS.writeBinFile "web/deck.wasm" deckRaw
  IO.FS.writeBinFile "web/modal16.wasm" modalRaw
  let (wCode, _, wErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/deck.wasm", "-o", "/dev/null"]
  if wCode != 0 then
    IO.eprintln s!"FAIL wasm-opt validate web/deck.wasm:\n{wErr}"
    return 1
  let (mCode, _, mErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/modal16.wasm", "-o", "/dev/null"]
  if mCode != 0 then
    IO.eprintln s!"FAIL wasm-opt validate web/modal16.wasm:\n{mErr}"
    return 1
  for m in allEpoch2PassDescs do
    let src := emitFluxVmWgsl m.pass
    IO.FS.writeFile m.pass.filename src
  for (path, content, _) in allGeneratedWebFiles do
    IO.FS.writeFile path content
  let matCount ← match ← certifyAllKitMaterialsOnDisk with
    | .ok n => pure n
    | .error e => IO.eprintln e; return 1
  let spCount ← match ← certifyAllGameScenesSpatialOnDisk with
    | .ok n => pure n
    | .error e => IO.eprintln e; return 1
  let wreelBundles ← match ← compileAllEpoch3WreelBundles with
    | .ok bs => pure bs
    | .error e =>
      IO.eprintln s!"FAIL emit Dual-RVSDG scenes: {e}"
      return 1
  for (wPath, wBytes) in wreelBundles do
    if wBytes.isEmpty then
      IO.eprintln s!"FAIL emit: empty .wreel v2 bundle {wPath}"
      return 1
    IO.FS.writeBinFile wPath wBytes
  IO.println s!"PASS emit: web/deck.wasm ({deckRaw.size} B), web/modal16.wasm ({modalRaw.size} B), {allEpoch2PassDescs.length} WGSL passes, {allGeneratedWebFiles.length} web/*.gen.* files, {wreelBundles.length} Dual-RVSDG FieldCert-verified .wreel v2 bundles, OpticalCert ({matCount} kits) + SpatialCert ({spCount} checks) OK"
  pure 0

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def sha256HexBytes (bs : ByteArray) : String :=
  let dig := Wrela.Impl.Crypto.Sha256.sha256 bs
  Id.run do
    let mut cs : Array Char := Array.mkEmpty (dig.size * 2)
    for i in [:dig.size] do
      let b := dig.get! i
      cs := cs.push (hexDigit (b.toNat >>> 4))
      cs := cs.push (hexDigit (b.toNat &&& 0xF))
    pure (String.ofList cs.toList)

private def walkExtFiles (fuel : Nat) (dir : System.FilePath) (ext : String) : IO (Array System.FilePath) := do
  match fuel with
  | 0 => pure #[]
  | f + 1 =>
    if !(← dir.pathExists) then pure #[]
    else
      let entries ← dir.readDir
      let mut out : Array System.FilePath := #[]
      for e in entries do
        let p := e.path
        if ← p.isDir then
          if e.fileName != ".lake" && e.fileName != ".git" then
            out := out ++ (← walkExtFiles f p ext)
        else if p.toString.endsWith ext then
          out := out.push p
      pure out

/-- Verifies `0` drift on all generated Stage 1 artifacts + size budgets + `wasm-opt`/`brotli`/`naga`.
    External tool invocations (`wasm-opt`, `brotli`, parallel 5× `naga`) are cached by content SHA-256
    when `uncached = false`; 0-drift and raw byte caps ALWAYS run on every invocation. -/
def checkStage1Artifacts (uncached : Bool := false) : IO UInt32 := do
  IO.FS.createDirAll ".wrela-cache"
  let expectedDeck := emitDeckWasmV2
  let expectedModal := emitModal16WasmV2
  if !(← System.FilePath.pathExists "web/deck.wasm") then
    IO.eprintln "FAIL: missing web/deck.wasm (run `w emit`)"
    return 1
  let actualDeck ← IO.FS.readBinFile "web/deck.wasm"
  if actualDeck != expectedDeck then
    IO.eprintln "FAIL: web/deck.wasm drifted from Epoch 2 EmitAotWasm"
    return 1
  if actualDeck.size > maxDeckWasmRawBytes then
    IO.eprintln s!"FAIL: web/deck.wasm ({actualDeck.size} B) exceeds {maxDeckWasmRawBytes} B"
    return 1
  if !(← System.FilePath.pathExists "web/modal16.wasm") then
    IO.eprintln "FAIL: missing web/modal16.wasm (run `w emit`)"
    return 1
  let actualModal ← IO.FS.readBinFile "web/modal16.wasm"
  if actualModal != expectedModal then
    IO.eprintln "FAIL: web/modal16.wasm drifted from Epoch 2 EmitAotWasm"
    return 1
  if actualModal.size > maxModal16WasmBytes then
    IO.eprintln s!"FAIL: web/modal16.wasm ({actualModal.size} B) exceeds {maxModal16WasmBytes} B"
    return 1
  let mut digestAcc := "stage1-epoch2-v1\ndeck:" ++ sha256HexBytes actualDeck ++ "\nmodal:" ++ sha256HexBytes actualModal ++ "\n"
  let mut wgslPaths : Array String := #[]
  for m in allEpoch2PassDescs do
    let path := m.pass.filename
    if !(← System.FilePath.pathExists path) then
      IO.eprintln s!"FAIL: missing {path} (run `w emit`)"
      return 1
    let actual ← IO.FS.readFile path
    let expected := emitFluxVmWgsl m.pass
    if actual != expected then
      IO.eprintln s!"FAIL: {path} drifted from Epoch 2 EmitFluxVm"
      return 1
    digestAcc := digestAcc ++ path ++ ":" ++ sha256HexBytes actual.toUTF8 ++ "\n"
    wgslPaths := wgslPaths.push path
  let expectedWreels ← match ← compileAllEpoch3WreelBundles with
    | .ok bs => pure bs
    | .error e =>
      IO.eprintln s!"FAIL stage1 Dual-RVSDG compile: {e}"
      return 1
  for (wPath, expectedWreel) in expectedWreels do
    if !(← System.FilePath.pathExists wPath) then
      IO.eprintln s!"FAIL: missing {wPath} (run `w emit`)"
      return 1
    let actualWreel ← IO.FS.readBinFile wPath
    if actualWreel != expectedWreel then
      IO.eprintln s!"FAIL: {wPath} drifted from Epoch 3 Dual-RVSDG compiler"
      return 1
    digestAcc := digestAcc ++ wPath ++ ":" ++ sha256HexBytes actualWreel ++ "\n"
  let cacheKey := sha256HexBytes digestAcc.toUTF8
  let cacheFile : System.FilePath := ".wrela-cache/stage1-" ++ cacheKey ++ ".ok"
  if !uncached && (← cacheFile.pathExists) then
    let cachedBr := (← IO.FS.readFile cacheFile).trimAscii.toString
    IO.println s!"PASS stage1-artifacts: Epoch 2 deck.wasm={actualDeck.size} B raw ({cachedBr} B Brotli), modal16={actualModal.size} B, {wgslPaths.size}/{wgslPaths.size} WGSL naga OK + {expectedWreels.length} Dual-RVSDG .wreel v2 (cached)"
    return 0
  let wasmTask ← IO.asTask (prio := .dedicated) do
    let (wCode, _, wErr) ← runCmd "wasm-opt" #["-Oz", "--enable-simd", "--enable-tail-call", "web/deck.wasm", "-o", ".wrela-cache/deck.opt.wasm"]
    if wCode != 0 then
      return Except.error s!"FAIL wasm-opt -Oz web/deck.wasm:\n{wErr}"
    let (brCode, _, brErr) ← runCmd "brotli" #["-f", "-q", "11", ".wrela-cache/deck.opt.wasm", "-o", ".wrela-cache/deck.opt.wasm.br"]
    if brCode != 0 then
      return Except.error s!"FAIL brotli web/deck.wasm:\n{brErr}"
    let brBytes ← IO.FS.readBinFile ".wrela-cache/deck.opt.wasm.br"
    if brBytes.size > targetDeckWasmBrotliBytes then
      return Except.error s!"FAIL: web/deck.wasm Brotli ({brBytes.size} B) exceeds {targetDeckWasmBrotliBytes} B"
    pure (Except.ok brBytes.size)
  let mut nagaTasks : Array (String × Task (Except IO.Error (UInt32 × String × String))) := #[]
  for path in wgslPaths do
    let t ← IO.asTask (prio := .dedicated) (runCmd "naga" #[path])
    nagaTasks := nagaTasks.push (path, t)
  let brSize ← match ← IO.wait wasmTask with
    | .error e =>
      IO.eprintln s!"FAIL stage1 wasm-opt task: {e}"
      return 1
    | .ok (.error msg) =>
      IO.eprintln msg
      return 1
    | .ok (.ok sz) => pure sz
  for (path, t) in nagaTasks do
    match ← IO.wait t with
    | .error e =>
      IO.eprintln s!"FAIL naga task {path}: {e}"
      return 1
    | .ok (nCode, _, nErr) =>
      if nCode != 0 then
        IO.eprintln s!"FAIL naga {path}:\n{nErr}"
        return 1
  IO.FS.writeFile cacheFile (toString brSize ++ "\n")
  IO.println s!"PASS stage1-artifacts: Epoch 2 deck.wasm={actualDeck.size} B raw ({brSize} B Brotli), modal16={actualModal.size} B, {wgslPaths.size}/{wgslPaths.size} WGSL naga OK + {expectedWreels.length} Dual-RVSDG .wreel v2"
  pure 0

/-- Verifies `0` drift on all `6` `web/*.gen.*` files, line budgets, zero `backdrop-filter`,
    `< 500 KiB` total cold-boot bundle size, and live headless Chromium WebGPU/V8/ARIA boot. -/
def checkStage2Artifacts (runBrowser : Bool := true) : IO UInt32 := do
  let mut totalBytes : Nat := 0
  if !(← System.FilePath.pathExists "web/deck.wasm") then
    IO.eprintln "FAIL: missing web/deck.wasm (run `w emit`)"
    return 1
  if !(← System.FilePath.pathExists "web/modal16.wasm") then
    IO.eprintln "FAIL: missing web/modal16.wasm (run `w emit`)"
    return 1
  let deckBs ← IO.FS.readBinFile "web/deck.wasm"
  let modalBs ← IO.FS.readBinFile "web/modal16.wasm"
  totalBytes := totalBytes + deckBs.size + modalBs.size
  for m in allEpoch2PassDescs do
    let fPath := m.pass.filename
    if !(← System.FilePath.pathExists fPath) then
      IO.eprintln s!"FAIL: missing {fPath} (run `w emit`)"
      return 1
    let wBs ← IO.FS.readBinFile fPath
    totalBytes := totalBytes + wBs.size
  for (path, expected, maxLines) in allGeneratedWebFiles do
    if !(← System.FilePath.pathExists path) then
      IO.eprintln s!"FAIL: missing {path} (run `w emit`)"
      return 1
    let actual ← IO.FS.readFile path
    if actual != expected then
      IO.eprintln s!"FAIL: {path} drifted from JsEmit"
      return 1
    let lineCount := (actual.splitOn "\n").length
    if lineCount > maxLines then
      IO.eprintln s!"FAIL: {path} has {lineCount} lines (limit {maxLines})"
      return 1
    if path.endsWith ".css" && (actual.splitOn "backdrop-filter:").length > 1 then
      IO.eprintln s!"FAIL: {path} contains forbidden `backdrop-filter:` property"
      return 1
    totalBytes := totalBytes + actual.toUTF8.size
  if totalBytes > 512000 then
    IO.eprintln s!"FAIL: total web/ cold-boot bundle ({totalBytes} B) exceeds 500 KiB (512000 B)"
    return 1
  IO.println s!"PASS stage2-artifacts: 6/6 web/*.gen.* 0-drift + line caps + 0 backdrop-filter + total web/={totalBytes} B (<500 KiB)"
  if runBrowser then
    runChromiumCheck 21 0 none
  else
    pure 0

/-- Computes a content SHA-256 key across all inputs of `proofs/` (`Theory/**`, `ProofMath/**`,
    `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and bridge specs). -/
private def computeProveMathCacheKey : IO String := do
  let theoryFiles ← walkExtFiles 12 "proofs/Theory" ".lean"
  let pmFiles ← walkExtFiles 12 "proofs/ProofMath" ".lean"
  let fixed : Array System.FilePath := #[
    "proofs/Theory.lean",
    "proofs/ProofMath.lean",
    "proofs/lakefile.toml",
    "proofs/lake-manifest.json",
    "proofs/lean-toolchain",
    "Wrela/Spec/FluxBoundsConst.lean",
    "Wrela/Spec/Epoch2/ApproxConst.lean",
    "Wrela/Spec/Epoch3/FluxDomain.lean",
    "Wrela/Spec/Epoch3/RvsdgCompiler.lean",
    "Wrela/Spec/Epoch3/VisualCert.lean",
    "Wrela/Spec/Epoch3/Netcode.lean"
  ]
  let all := (fixed ++ theoryFiles ++ pmFiles).qsort (fun a b => a.toString < b.toString)
  let mut acc := "prove-math-v1\n"
  for p in all do
    if ← p.pathExists then
      let bs ← IO.FS.readBinFile p
      acc := acc ++ p.toString ++ ":" ++ sha256HexBytes bs ++ "\n"
  pure (sha256HexBytes acc.toUTF8)

/-- Runs the isolated leaf Mathlib package (`proofs/`) verifying `ℝ → f32` and `ℝ → f16`
    outward-rounding soundness (`Theory -> Spec <- Impl`) with `0` sorry and `0` custom axioms.
    Cached by content SHA-256 when `uncached = false`. -/
def cmdProveMath (uncached : Bool := false) : IO UInt32 := do
  if !(← System.FilePath.pathExists "proofs/lakefile.toml") then
    IO.eprintln "FAIL prove --math: missing proofs/lakefile.toml"
    return 1
  IO.FS.createDirAll ".wrela-cache"
  let cacheKey ← computeProveMathCacheKey
  let cacheFile : System.FilePath := ".wrela-cache/prove-math-" ++ cacheKey ++ ".ok"
  if !uncached && (← cacheFile.pathExists) then
    IO.println "PASS prove --math: leaf proofs/ built with 0 sorry & 0 custom axioms (Theory -> Spec <- Impl, cached)"
    return 0
  let out ← IO.Process.output { cmd := "lake", args := #["build"], cwd := some "proofs" }
  if out.exitCode != 0 then
    IO.eprintln s!"FAIL prove --math:\n{out.stdout}\n{out.stderr}"
    return 1
  -- Verify zero `sorryAx` or custom axioms on every main theorem in `ProofMath.FluxBoundsSound`
  let axScript :=
    "import ProofMath.FluxBoundsSound\n" ++
    "import ProofMath.ApproxSound\n" ++
    "import Theory.Compiler.RewriteSound\n" ++
    "import Theory.Visual.FieldAdSound\n" ++
    "import Theory.Visual.BrdfSound\n" ++
    "import Theory.Visual.SpatialOctreeSound\n" ++
    "import Theory.Netcode.RollbackConverge\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_isPositiveNormalF32_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_isPositiveNormalF16_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_r16QuantMarginMicro_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_convexSagittaUpperMicro_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_roundingPolicy_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_slopeBox_miss_ahead_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_slopeBox_tangent_step_sound\n" ++
    "#print axioms ProofMath.FluxBoundsSound.spec_ccd4_separated_sound\n" ++
    "#print axioms ProofMath.ApproxSound.spec_brickPruneMinSound_exact\n" ++
    "#print axioms ProofMath.ApproxSound.spec_brickPruneMaxSound_exact\n" ++
    "#print axioms ProofMath.ApproxSound.spec_brickPruneGammaTrue_exact\n" ++
    "#print axioms ProofMath.ApproxSound.spec_brickPruneGammaFalse_exact\n" ++
    "#print axioms ProofMath.ApproxSound.spec_safeConeStep4DMicro_le_real\n" ++
    "#print axioms ProofMath.ApproxSound.spec_safeConeBackoffMicro_sound\n" ++
    "#print axioms ProofMath.ApproxSound.spec_swarWaveConfig_symplectic_sound\n" ++
    "#print axioms ProofMath.ApproxSound.spec_tropicalSminCutoffSound_exact\n" ++
    "#print axioms ProofMath.ApproxSound.spec_rawExitCanonical_eq_guarded\n" ++
    "#print axioms ProofMath.ApproxSound.spec_rawDivFiniteClosure\n" ++
    "#print axioms ProofMath.ApproxSound.spec_rawFmaFiniteClosure\n" ++
    "#print axioms Theory.Compiler.RewriteSound.realEncloses_of_microEncloses\n" ++
    "#print axioms Theory.Compiler.RewriteSound.tierC_real_error_bound\n" ++
    "#print axioms Theory.Compiler.RewriteSound.interval_add_real_sound\n" ++
    "#print axioms Theory.Compiler.RewriteSound.interval_sub_real_sound\n" ++
    "#print axioms Theory.Compiler.RewriteSound.poly_smin_real_bounds\n" ++
    "#print axioms Theory.Visual.FieldAdSound.f12ProdLeOne_real_sound\n" ++
    "#print axioms Theory.Visual.FieldAdSound.lebourg_sphere_trace_no_cross\n" ++
    "#print axioms Theory.Visual.FieldAdSound.clarke_norm3_lipschitz_sound\n" ++
    "#print axioms Theory.Visual.FieldAdSound.clarke_abs_min_max_lipschitz_sound\n" ++
    "#print axioms Theory.Visual.BrdfSound.fresnel_schlick_bounds\n" ++
    "#print axioms Theory.Visual.BrdfSound.ggx_ndf_smith_nonneg_reciprocal\n" ++
    "#print axioms Theory.Visual.BrdfSound.fresnel_layer_energy_conserving\n" ++
    "#print axioms Theory.Visual.BrdfSound.dielectric_eta_sq_reciprocity\n" ++
    "#print axioms Theory.Visual.BrdfSound.checkBsdfCert_energy_sound\n" ++
    "#print axioms Theory.Visual.BrdfSound.lambert_rho_hd_le_one\n" ++
    "#print axioms Theory.Visual.BrdfSound.fresnel_ggx_lambert_rho_hd_le_one\n" ++
    "#print axioms Theory.Visual.SpatialOctreeSound.octree_leaf_separation_sound\n" ++
    "#print axioms Theory.Visual.SpatialOctreeSound.octant_split_covers_box\n" ++
    "#print axioms Theory.Visual.SpatialOctreeSound.lipschitz_corridor_segment_sound\n" ++
    "#print axioms Theory.Netcode.RollbackConverge.confirmed_horizon_abstract_convergence\n" ++
    "#print axioms Theory.Netcode.RollbackConverge.spec_lookupPeerAction_perm\n" ++
    "#print axioms Theory.Netcode.RollbackConverge.spec_replayTicks_perm_converges\n" ++
    "#print axioms Theory.Netcode.RollbackConverge.spec_confirmed_horizon_rewind_exact\n"
  IO.FS.writeFile ".wrela-cache/check_proofmath_axioms.lean" axScript
  let axRes ← IO.Process.output {
    cmd := "lake", args := #["env", "lean", "../.wrela-cache/check_proofmath_axioms.lean"], cwd := some "proofs"
  }
  if axRes.exitCode != 0 then
    IO.eprintln s!"FAIL prove --math axiom check:\n{axRes.stdout}\n{axRes.stderr}"
    return 1
  -- Strictly parse every `#print axioms` statement (handling multi-line wrapped `[...]` lists)
  -- and reject ANY axiom outside the 3 standard Lean axioms.
  let allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
  let flat := String.intercalate " " ((axRes.stdout.splitOn "\n").map (fun l => l.trimAscii.toString))
  let mut checkedLines : Nat := 0
  let chunks := flat.splitOn "depends on axioms:"
  -- First chunk may contain theorems with "does not depend on any axioms"
  for chunk in chunks do
    let noAxParts := chunk.splitOn "does not depend on any axioms"
    if noAxParts.length > 1 then
      checkedLines := checkedLines + (noAxParts.length - 1)
  match chunks with
  | [] => pure ()
  | _ :: rest =>
    for rhs in rest do
      match rhs.splitOn "[" with
      | _ :: afterOpen :: _ =>
        match afterOpen.splitOn "]" with
        | inside :: _ =>
          checkedLines := checkedLines + 1
          for tok in inside.splitOn "," do
            let ax := tok.trimAscii.toString
            if !ax.isEmpty && !allowedAxioms.contains ax then
              IO.eprintln s!"FAIL prove --math: forbidden/custom axiom '{ax}' in:\n{axRes.stdout}"
              return 1
        | [] =>
          IO.eprintln s!"FAIL prove --math: unclosed '[' in #print axioms output:\n{axRes.stdout}"
          return 1
      | _ =>
        IO.eprintln s!"FAIL prove --math: missing '[' in #print axioms output:\n{axRes.stdout}"
        return 1
  if checkedLines < 42 then
    IO.eprintln s!"FAIL prove --math: expected >= 42 verified theorems, got {checkedLines}\n{axRes.stdout}"
    return 1
  IO.FS.writeFile cacheFile "ok\n"
  IO.println "PASS prove --math: leaf proofs/ built with 0 sorry & 0 custom axioms (Theory -> Spec <- Impl)"
  pure 0

/-- Stage 5 gate: `wrela-daemon --bench` + parallelized isolated **Zero-Lean Game Repo Smoke Test**
    (copies `lib/` + `game/` into a clean temp dir with `PATH=/usr/bin:/bin` — zero `lean`,
    `lake`, `cargo`, `python3`, or `node` — and runs standalone `wrela build`/`test`/`prove`
    plus all 6 negative exploit checks concurrently). Note: `Wrela.Proof.FrontendSema` and
    `Wrela.Proof.Grammar` are already verified by `wrela-audit` (`leanchecker-paranoid` + `nanoda_bin`). -/
def runStage5Checks : IO UInt32 := do
  -- 1. Launch zero-`Lean.*` `wrela-daemon --bench` concurrently with the isolated smoke repo setup
  let daemonTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/wrela-daemon" #["--bench"])
  -- 2. Isolated Zero-Lean Game Repo Smoke Test (`PATH=/usr/bin:/bin`, zero lean/lake/cargo/python3/node)
  let cwd ← IO.currentDir
  let wrelaBin := (cwd / ".lake" / "build" / "bin" / "wrela").toString
  let smokeDir := cwd / ".wrela-cache" / "zero-lean-smoke"
  let _ ← IO.Process.output { cmd := "/bin/rm", args := #["-rf", smokeDir.toString] }
  IO.FS.createDirAll smokeDir
  let (cpCode, cpOut, cpErr) ← runCmd "/bin/cp" #["-R", "lib", "game", smokeDir.toString]
  if cpCode != 0 then
    IO.eprintln s!"FAIL stage5-zero-lean-smoke copy:\n{cpOut}\n{cpErr}"
    return 1
  let strippedEnv : Array (String × Option String) := #[("PATH", some "/usr/bin:/bin")]
  let runIsolated (wArgs : Array String) : IO (UInt32 × String × String) := do
    let out ← IO.Process.output {
      cmd := wrelaBin, args := wArgs, cwd := some smokeDir, env := strippedEnv
    }
    pure (out.exitCode, out.stdout, out.stderr)
  -- Run `wrela build`, `wrela test`, `wrela prove` concurrently!
  let bTask ← IO.asTask (prio := .dedicated) (runIsolated #["build", "game/scenes", "-o", "out.wreel", "--set", "SCENE=21", "--set", "VIEW=0", "--set", "JUDGE=true"])
  let tTask ← IO.asTask (prio := .dedicated) (runIsolated #["test", "lib", "game"])
  let pTask ← IO.asTask (prio := .dedicated) (runIsolated #["prove", "lib", "game"])
  match ← IO.wait bTask with
  | .error e => IO.eprintln s!"FAIL stage5-zero-lean-smoke build task: {e}"; return 1
  | .ok (b1, bo1, be1) =>
    if b1 != 0 then IO.eprintln s!"FAIL stage5-zero-lean-smoke build:\n{bo1}\n{be1}"; return 1
  match ← IO.wait tTask with
  | .error e => IO.eprintln s!"FAIL stage5-zero-lean-smoke test task: {e}"; return 1
  | .ok (t1, to1, te1) =>
    if t1 != 0 then IO.eprintln s!"FAIL stage5-zero-lean-smoke test:\n{to1}\n{te1}"; return 1
  match ← IO.wait pTask with
  | .error e => IO.eprintln s!"FAIL stage5-zero-lean-smoke prove task: {e}"; return 1
  | .ok (p1, po1, pe1) =>
    if p1 != 0 then IO.eprintln s!"FAIL stage5-zero-lean-smoke prove:\n{po1}\n{pe1}"; return 1
  -- 3. Run all 6 negative exploit checks concurrently in isolated unique files!
  let negDir := smokeDir / "neg_test"
  IO.FS.createDirAll negDir
  let negCases : Array (String × String × String × String × String) := #[
    ("bad_vc", "prove bad { 1 > 2 }\n", "prove", "neg_test/bad_vc.wrela", "1 > 2"),
    ("bad_lia_var0", "prove bad { 17 <= x ==> x <= -999 }\n", "prove", "neg_test/bad_lia.wrela", "LIA var 0 collision"),
    ("bad_sub_assoc", "prove bad { 10 - 3 - 2 == 9 }\n", "prove", "neg_test/bad_sub.wrela", "left-assoc sub"),
    ("bad_f32_vc", "pub fn bad(x: f32) -> f32 ensures x == x decreases 1 { x }\n", "prove", "neg_test/bad_f32.wrela", "raw f32 param in VC"),
    ("bad_loop_tok", "pub fn bad(tok: MemToken) { for i in 0..4 { use_tok(tok) } }\n", "build", "neg_test/bad_tok.wrela", "in-loop linear token"),
    ("bad_gpu_sdf", "use std::{gpu}\npub fn x() -> f32 { box_distance(0) }\n", "build", "game/world/_bad_sdf_check.wrela", "raw SDF + use std::{gpu} in game/world/")
  ]
  let mut negTasks : Array (Task (Except IO.Error (Option String))) := #[]
  for (fileName, content, subcmd, targetRel, label) in negCases do
    let t ← IO.asTask (prio := .dedicated) do
      IO.FS.writeFile (smokeDir / targetRel) content
      let (rc, _, _) ← runIsolated #[subcmd, targetRel]
      let _ ← IO.Process.output { cmd := "/bin/rm", args := #["-f", (smokeDir / targetRel).toString] }
      if rc == 0 then
        pure (some s!"FAIL stage5-zero-lean-smoke: negative exploit '{label}' ({fileName}) was NOT rejected!")
      else
        pure none
    negTasks := negTasks.push t
  for t in negTasks do
    match ← IO.wait t with
    | .error e => IO.eprintln s!"FAIL stage5 neg task: {e}"; return 1
    | .ok (some err) => IO.eprintln err; return 1
    | .ok none => pure ()
  match ← IO.wait daemonTask with
  | .error e => IO.eprintln s!"FAIL stage5-daemon task: {e}"; return 1
  | .ok (dCode, dOut, dErr) =>
    if dCode != 0 then IO.eprintln s!"FAIL stage5-daemon:\n{dOut}\n{dErr}"; return 1
    IO.println dOut.trimAscii.toString
  IO.println s!"PASS stage5-zero-lean-smoke: isolated PATH=/usr/bin:/bin wrela build/test/prove OK + 6/6 negative exploits rejected"
  pure 0

/-- `w check --cpu`: CPU-only daily devloop with ZERO Chromium launches!
    Runs `lake build`, `wrela-audit`, `deck-oracle --diff-100k`, `FieldCert`/`OpticalCert`/`SpatialCert`
    across all 9 scenes, `wrela-sim` v2 9-GPU check, offline CPU-oracle `probe` & non-degeneracy
    (`SCENE 21` vs `SCENE 22`), `w layers`, `cost-budget`, Stage 3/4/5, and `prove --math`. -/
def cmdCheckCpu : IO UInt32 := do
  let stage ← readActiveStage
  let (bCode, bOut, bErr) ← runCmd "lake" #["build"]
  if bCode != 0 then
    IO.eprintln s!"FAIL lake build:\n{bOut}\n{bErr}"
    return 1
  let auditTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/wrela-audit" #[])
  let oracleTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/deck-oracle" #["--diff-100k"])
  let certCpuTask ← IO.asTask (prio := .dedicated) do
    let matCnt ← match ← certifyAllKitMaterialsOnDisk with
      | .ok n => pure n
      | .error e => IO.eprintln e; return (1 : UInt32)
    let spCnt ← match ← certifyAllGameScenesSpatialOnDisk with
      | .ok n => pure n
      | .error e => IO.eprintln e; return (1 : UInt32)
    for (sid, srcPath, _) in epoch3SceneManifest do
      match ← compileWrelaFileToArtifact sid 0 false srcPath 0.0 with
      | .error e => IO.eprintln s!"FAIL FieldCert scene {sid.toNat}: {e}"; return (1 : UInt32)
      | .ok _ => pure ()
    IO.println s!"PASS visual-cert (CPU): 9/9 scenes FieldCert OK + OpticalCert ({matCnt} kits) + SpatialCert ({spCnt} checks)"
    let simRc ← cmdSim 21 0 false false
    if simRc != 0 then return simRc
    let f21 ← match ← renderCpuOracleScene 21 0 0 with
      | .ok f => pure f
      | .error e => IO.eprintln s!"FAIL cpu-oracle S21: {e}"; return (1 : UInt32)
    let f22 ← match ← renderCpuOracleScene 22 0 0 with
      | .ok f => pure f
      | .error e => IO.eprintln s!"FAIL cpu-oracle S22: {e}"; return (1 : UInt32)
    let img21 : RgbaImage := { width := f21.width, height := f21.height, pixels := f21.rgba }
    let img22 : RgbaImage := { width := f22.width, height := f22.height, pixels := f22.rgba }
    let (psnr2122, _) := compareImages img21 img22
    if psnr2122 >= 35.0 then
      IO.eprintln s!"FAIL cpu-oracle non-degeneracy: S21-vs-S22 PSNR={psnr2122} dB (>= 35 dB)"
      return (1 : UInt32)
    IO.println s!"PASS cpu-oracle (0 Chromium): {probeImage img21 none none} | S21-vs-S22 PSNR={psnr2122} dB (<35)"
    pure (0 : UInt32)
  let staticTask ← IO.asTask (prio := .dedicated) do
    let s1 ← checkStage1Artifacts false
    if s1 != 0 then return s1
    let s2 ← checkStage2Artifacts false
    if s2 != 0 then return s2
    let lr ← cmdLayers
    if lr != 0 then return lr
    let cb ← checkCostBudgets
    if cb != 0 then return cb
    let pm ← cmdProveMath false
    if pm != 0 then return pm
    pure (0 : UInt32)
  let mut failed := false
  match ← IO.wait auditTask with
  | .error e => IO.eprintln s!"FAIL wrela-audit task: {e}"; failed := true
  | .ok (aCode, aOut, aErr) =>
    if aCode != 0 then IO.eprintln s!"FAIL wrela-audit:\n{aOut}\n{aErr}"; failed := true
    else IO.println aOut.trimAscii.toString
  match ← IO.wait oracleTask with
  | .error e => IO.eprintln s!"FAIL deck-oracle task: {e}"; failed := true
  | .ok (oCode, oOut, oErr) =>
    if oCode != 0 then IO.eprintln s!"FAIL deck-oracle:\n{oOut}\n{oErr}"; failed := true
    else IO.println oOut.trimAscii.toString
  for (lbl, t) in #[("visual-cert+cpu-oracle", certCpuTask), ("static+math", staticTask)] do
    match ← IO.wait t with
    | .error e => IO.eprintln s!"FAIL {lbl} task: {e}"; failed := true
    | .ok rc => if rc != 0 then failed := true
  if failed then return 1
  IO.println s!"PASS w check --cpu (stage={stage}, 0 Chromium launches)"
  pure 0

def cmdCheck (uncached : Bool) : IO UInt32 := do
  let stage ← readActiveStage
  let (bCode, bOut, bErr) ← runCmd "lake" #["build"]
  if bCode != 0 then
    IO.eprintln s!"FAIL lake build:\n{bOut}\n{bErr}"
    return 1
  -- Run all independent verification stages concurrently after `lake build` succeeds!
  let auditArgs := if uncached then #["--uncached"] else #[]
  let auditTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/wrela-audit" auditArgs)
  let oracleTask ← IO.asTask (prio := .dedicated) (runCmd ".lake/build/bin/deck-oracle" #["--diff-100k"])
  let staticTask ← IO.asTask (prio := .dedicated) do
    if stage >= 1 then
      let s1 ← checkStage1Artifacts uncached
      if s1 != 0 then return s1
    if stage >= 2 then
      let s2 ← checkStage2Artifacts false
      if s2 != 0 then return s2
    if stage >= 6 then
      let lr ← cmdLayers
      if lr != 0 then return lr
      let cb ← checkCostBudgets
      if cb != 0 then return cb
    pure (0 : UInt32)
  let browserTask ← IO.asTask (prio := .dedicated) do
    if stage >= 2 then
      runBatchedCheckBrowserSuite (stage >= 6)
    else
      pure (0 : UInt32)
  let irMathTask ← IO.asTask (prio := .dedicated) do
    if stage >= 3 then
      match Wrela.Impl.Ir.Compiler.runStage3SelfCheck with
      | .ok msg => IO.println msg
      | .error err =>
        IO.eprintln s!"FAIL stage3-compiler-tv: {err}"
        return 1
    if stage >= 4 then
      match Wrela.Impl.Ir.FluxBounds.runStage4BoundsCheck with
      | .ok msg => IO.println msg
      | .error err =>
        IO.eprintln s!"FAIL stage4-flux-bounds: {err}"
        return 1
      let pm ← cmdProveMath uncached
      if pm != 0 then return pm
    pure (0 : UInt32)
  let stage5Task ← IO.asTask (prio := .dedicated) do
    if stage >= 5 then runStage5Checks else pure (0 : UInt32)
  let mut failed := false
  match ← IO.wait auditTask with
  | .error e => IO.eprintln s!"FAIL wrela-audit task: {e}"; failed := true
  | .ok (aCode, aOut, aErr) =>
    if aCode != 0 then IO.eprintln s!"FAIL wrela-audit:\n{aOut}\n{aErr}"; failed := true
    else IO.println aOut.trimAscii.toString
  match ← IO.wait oracleTask with
  | .error e => IO.eprintln s!"FAIL deck-oracle task: {e}"; failed := true
  | .ok (oCode, oOut, oErr) =>
    if oCode != 0 then IO.eprintln s!"FAIL deck-oracle:\n{oOut}\n{oErr}"; failed := true
    else IO.println oOut.trimAscii.toString
  for (lbl, t) in #[("static", staticTask), ("browser", browserTask), ("ir/math", irMathTask), ("stage5", stage5Task)] do
    match ← IO.wait t with
    | .error e => IO.eprintln s!"FAIL {lbl} task: {e}"; failed := true
    | .ok rc => if rc != 0 then failed := true
  if failed then return 1
  IO.println s!"PASS w check (stage={stage})"
  pure 0

/-- Parses all `"key": number` entries (including scientific notation `1.5e-3`) from a flat JSON object. -/
private def parseFlatJsonNumbers (raw : String) : List (String × Float) :=
  Id.run do
    let mut acc : List (String × Float) := []
    for line in raw.splitOn "\n" do
      let t := line.trimAscii.toString
      if t.startsWith "\"" then
        match t.splitOn "\":" with
        | kPart :: vPart :: _ =>
          let key := (kPart.drop 1).toString
          let vStr := (vPart.trimAscii.toString.takeWhile fun c =>
            c.isDigit || c == '.' || c == '-' || c == '+' || c == 'e' || c == 'E').toString
          if !vStr.isEmpty then
            let lower := vStr.toLower
            let (mantStr, expVal) : String × Int :=
              match lower.splitOn "e" with
              | [m, eStr] =>
                let eNeg := eStr.startsWith "-"
                let eClean := if eNeg || eStr.startsWith "+" then (eStr.drop 1).toString else eStr
                let eNat := eClean.toNat?.getD 0
                (m, if eNeg then -(Int.ofNat eNat) else Int.ofNat eNat)
              | _ => (lower, 0)
            let neg := mantStr.startsWith "-"
            let absStr := if neg || mantStr.startsWith "+" then (mantStr.drop 1).toString else mantStr
            let mag : Float :=
              match absStr.splitOn "." with
              | [w] => Float.ofNat (w.toNat?.getD 0)
              | w :: f :: _ =>
                let wf := Float.ofNat (w.toNat?.getD 0)
                let ff := Float.ofNat (f.toNat?.getD 0) / Float.pow 10.0 (Float.ofNat f.length)
                wf + ff
              | [] => 0.0
            let scaled :=
              if expVal == 0 then mag
              else if expVal > 0 then mag * Float.pow 10.0 (Float.ofNat expVal.toNat)
              else mag / Float.pow 10.0 (Float.ofNat (-expVal).toNat)
            let v := if neg then -scaled else scaled
            acc := (key, v) :: acc
        | _ => pure ()
    pure acc.reverse

/-- Checks EVERY `light/*` mark `<= 10.0%` AND bijective equality of keys between `tools/gate.json`
    and `tools/gate-ceilings.json` with every mark `<=` ceiling (AGENTS.md Rule 8). -/
private def checkGateMarks : IO UInt32 := do
  if !(← System.FilePath.pathExists "tools/gate.json") then
    IO.eprintln "FAIL gate: missing tools/gate.json"
    return 1
  if !(← System.FilePath.pathExists "tools/gate-ceilings.json") then
    IO.eprintln "FAIL gate: missing tools/gate-ceilings.json"
    return 1
  let gateEntries := parseFlatJsonNumbers (← IO.FS.readFile "tools/gate.json")
  let ceilingEntries := parseFlatJsonNumbers (← IO.FS.readFile "tools/gate-ceilings.json")
  if gateEntries.isEmpty || ceilingEntries.isEmpty then
    IO.eprintln "FAIL gate: empty tools/gate.json or tools/gate-ceilings.json"
    return 1
  let mut lightChecked : Nat := 0
  let mut totalChecked : Nat := 0
  for (key, val) in gateEntries do
    totalChecked := totalChecked + 1
    if key.startsWith "light/" then
      lightChecked := lightChecked + 1
      if val > 10.0 then
        IO.eprintln s!"FAIL gate: \"{key}\" = {val}% exceeds 10.0% limit in tools/gate.json"
        return 1
    match ceilingEntries.find? (fun p => p.1 == key) with
    | none =>
      IO.eprintln s!"FAIL gate: \"{key}\" in tools/gate.json has no ceiling entry in tools/gate-ceilings.json"
      return 1
    | some (_, ceil) =>
      if val > ceil then
        IO.eprintln s!"FAIL gate: \"{key}\" = {val} exceeds hard ceiling {ceil} in tools/gate-ceilings.json"
        return 1
  for (cKey, _) in ceilingEntries do
    if !(gateEntries.any (fun p => p.1 == cKey)) then
      IO.eprintln s!"FAIL gate: ceiling key \"{cKey}\" in tools/gate-ceilings.json is missing from tools/gate.json"
      return 1
  if lightChecked == 0 then
    IO.eprintln "FAIL gate: no light/* marks found in tools/gate.json"
    return 1
  IO.println s!"PASS gate-marks: {totalChecked}/{ceilingEntries.length} marks <= tools/gate-ceilings.json ({lightChecked}/{lightChecked} light/* <= 10.0%)"
  pure 0

/-- Verifies live V8 AOT WASM cast execution (`< 0.5 ms` per cast, `0` client signing keys,
    `0` runtime compiles) of `game/rules/spell_workbench.wrela`'s `certify_live_wtz3_cast`
    (CYK unambiguity + bounded BFS loop + Q16 energy check + `FluxV2` `WTZ3` word synthesis)! -/
private def checkLiveSpellWorkbenchWasm : IO UInt32 := do
  let src ← IO.FS.readFile "game/rules/spell_workbench.wrela"
  let art ← match compileSpellWorkbenchCastArtifact 91 src with
    | .error e => IO.eprintln s!"FAIL spell-workbench AOT compile: {e}"; return 1
    | .ok a => pure a
  let tmpPath := "web/scene91.wreel"
  IO.FS.writeBinFile tmpPath (ByteArray.mk (serializeWreelV2 art.bundle).toArray)
  let res ←
    try runChromiumSession 91 0 false true 15000
    finally let _ ← IO.Process.output { cmd := "/bin/rm", args := #["-f", tmpPath] }
  match res with
  | .error e => IO.eprintln s!"FAIL spell-workbench live V8 AOT: {e}"; return 1
  | .ok (rep, _, _) =>
    match validateChromiumReport rep none false none with
    | .error err => IO.eprintln s!"FAIL spell-workbench Chromium report: {err}"; return 1
    | .ok _ => pure ()
    let castMs := jsonExtractFloat rep "lastBundleAotTickMs" (-1.0)
    let castRet := (jsonExtractFloat rep "lastAotTick" 0.0).toUInt64.toNat
    let w0 := (jsonExtractFloat rep "lastSimWord68" 0.0).toUInt64.toNat
    let w1 := (jsonExtractFloat rep "lastSimWord72" 0.0).toUInt64.toNat
    let negAmbig := (jsonExtractFloat rep "lastSimWord76" 99.0).toUInt64.toNat
    let negEnergy := (jsonExtractFloat rep "lastSimWord80" 99.0).toUInt64.toNat
    let negRoot := (jsonExtractFloat rep "lastSimWord84" 99.0).toUInt64.toNat
    let negU32Max := (jsonExtractFloat rep "lastSimWord88" 99.0).toUInt64.toNat
    let wtz3Res := (jsonExtractFloat rep "lastWtz3Eval" (-1.0)).toUInt64.toNat
    let expW0 : Nat := 25 ||| 128 ||| (1 <<< 11) ||| (3 <<< 14)
    let expW1 : Nat := 32 ||| 128
    if castRet != 2 || w0 != expW0 || w1 != expW1 || negAmbig != 0 || negEnergy != 0 || negRoot != 0 || negU32Max != 0 || wtz3Res != 20 then
      IO.eprintln s!"FAIL spell-workbench live V8 AOT output mismatch: ret={castRet} (exp 2) w0={w0} (exp {expW0}) w1={w1} (exp {expW1}) neg=[{negAmbig},{negEnergy},{negRoot},{negU32Max}] (exp [0,0,0,0]) wtz3={wtz3Res} (exp 20)"
      return 1
    if castMs < 0.0 || castMs >= 0.5 then
      IO.eprintln s!"FAIL spell-workbench live V8 AOT cast time {castMs} ms (must be 0 <= t < 0.5 ms)"
      return 1
    IO.println s!"PASS spell-workbench live V8 AOT: cast_time={castMs} ms (<0.5 ms), ops={castRet}, WTZ3=[0x{Nat.toDigits 16 w0 |> String.ofList}, 0x{Nat.toDigits 16 w1 |> String.ofList}] -> deck_wtz3_eval={wtz3Res}, neg_casts=[0,0,0,0] (0 client keys, 0 runtime compiles)"
    pure 0

def cmdOptimize (scenes : List Nat) (verifyDawn : Bool) : IO UInt32 := do
  let targetScenes := if scenes.isEmpty then [1, 4, 12, 13, 14, 15, 19, 21, 22] else scenes
  let namedProfs ← match ← loadAllGpuProfiles with
    | .error e => IO.eprintln s!"FAIL optimize: {e}"; return 1
    | .ok ps => pure ps
  let profiles := namedProfs.map (fun g => (g.name, g.profile))
  let calib ← loadCalibParams
  let kStats := Wrela.Impl.Sim.WaveTrace.extractKernelStatsFromWgsl
  let mut improvedCount : Nat := 0
  let mut dawnImprovedCount : Nat := 0
  for sid in targetScenes do
    let srcPath := match sceneSourcePathFor? (UInt32.ofNat sid) with
      | some p => p
      | none => s!"game/scenes/scene_{sid}.wrela"
    let srcText ← IO.FS.readFile srcPath
    let baseArt ← match compileWrelaSourceToArtifact (UInt32.ofNat sid) 0 false srcText 0.0 with
      | .error e => IO.eprintln s!"FAIL optimize scene {sid}: {e}"; return 1
      | .ok a => pure a
    let out ← autoTuneSceneBundle sid profiles calib kStats baseArt.bundle
    if out.improved then
      improvedCount := improvedCount + 1
      IO.FS.createDirAll ".wrela-cache/optimized"
      IO.FS.writeBinFile s!".wrela-cache/optimized/scene{sid}.wreel" (ByteArray.mk (serializeWreelV2 out.optBundle).toArray)
    let mut dawnNote := ""
    if verifyDawn && out.improved then
      -- Measure live Dawn GPU timestamp BEFORE (baseline) vs AFTER (optimized) + two-part visual parity!
      let wreelPath := s!"web/scene{sid}.wreel"
      let origBytes ← IO.FS.readBinFile wreelPath
      let baseLive ← runChromiumSession sid 0 false true 15000
      let optLive ←
        try
          IO.FS.writeBinFile wreelPath (ByteArray.mk (serializeWreelV2 out.optBundle).toArray)
          runChromiumSession sid 0 true true 15000
        finally
          IO.FS.writeBinFile wreelPath origBytes
      match baseLive, optLive with
      | .ok (bRep, _, _), .ok (oRep, oRgba?, _) =>
        let bMs := jsonExtractFloat bRep "gpuTimestampMs" (-1.0)
        let oMs := jsonExtractFloat oRep "gpuTimestampMs" (-1.0)
        if bMs > 0.0 && oMs > 0.0 && oMs < bMs then
          dawnImprovedCount := dawnImprovedCount + 1
        let oRgba ← match oRgba? with
          | some bs => pure bs
          | none =>
            IO.eprintln s!"FAIL optimize --verify-dawn (scene={sid}): missing live Dawn framebuffer shot"
            return 1
        let cpuImg := renderCpuOracleFrame out.optBundle 0 0
        let m := compareCpuOracleToDawnRgba cpuImg oRgba
        if m.interiorPsnrCentiDb < 4400 || m.envelopePsnrCentiDb < 4200 || m.boundaryPxBps >= 150 then
          IO.eprintln s!"FAIL optimize --verify-dawn visual parity (scene={sid}): interior={m.interiorPsnrDb} dB, envelope={m.envelopePsnrDb} dB, boundary={m.boundaryPxBps} bps"
          return 1
        dawnNote := s!" dawn_live={bMs}ms->{oMs}ms parity={m.interiorPsnrDb}dB/{m.envelopePsnrDb}dB"
      | .error e, _ =>
        IO.eprintln s!"FAIL optimize --verify-dawn (scene={sid} base): {e}"
        return 1
      | _, .error e =>
        IO.eprintln s!"FAIL optimize --verify-dawn (scene={sid} opt): {e}"
        return 1
    IO.println s!"optimize scene={sid} strat={out.strategyName} ops={out.baseOps}->{out.optOps} sim_cpu={out.simTimeMs}ms m4_air={out.m4BaseUs}us->{out.m4OptUs}us rdna2={out.rdnaBaseUs}us->{out.rdnaOptUs}us max_reg_bps={out.maxRegressBps}{dawnNote}"
  if improvedCount < 3 && scenes.isEmpty then
    IO.eprintln s!"FAIL optimize: only {improvedCount} scenes improved (expected >= 3)"
    return 1
  if verifyDawn && dawnImprovedCount < 3 && scenes.isEmpty then
    IO.eprintln s!"FAIL optimize --verify-dawn: only {dawnImprovedCount} scenes improved on live Dawn (expected >= 3)"
    return 1
  IO.println s!"PASS optimize: {improvedCount}/{targetScenes.length} scenes improved (<=5% max reg across 9/9 GPUs, checkAutoTuneCandidate+FieldCert OK)"
  pure 0

/-- `w gate`: uncached full verification gate across ALL 9 Epoch 3 scenes (`1,4,12,13,14,15,19,21,22`),
    live Dawn `wrela-sim` v2 drift (`<= 8%` med / `<= 12%` max), two-part CPU-oracle vs Dawn parity
    (`>= 44 dB` interior / `>= 42 dB` envelope), live `spell_workbench.wrela` V8 AOT `< 0.5 ms`,
    `w optimize --verify-dawn`, uncached `w check`, ALL `22/22` Section 6.2 mutants, and `tools/gate.json`! -/
def cmdGate : IO UInt32 := do
  -- Run hardware GPU timestamp benchmarks BEFORE the uncached audit + mutant burst
  -- so fanless SoC thermal/DVFS throttling from CPU verification does not skew GPU clock readings.
  let gateScenes : List Nat := [1, 4, 12, 13, 14, 15, 19, 21, 22]
  let mut drifts : Array Float := #[]
  for sid in gateScenes do
    let pRc ← cmdPerf sid 0 false true
    if pRc != 0 then return pRc
    let baseRaw ← IO.FS.readFile s!".wrela-cache/perf_baseline_s{sid}_v0.json"
    let predMs := if System.Platform.isOSX then jsonExtractFloat baseRaw "m4_air_ms" 0.0
                  else jsonExtractFloat baseRaw "rdna2_ms" 0.0
    let liveMs := jsonExtractFloat baseRaw "gpu_ts_ms" 1.0
    let pct := (Float.abs (predMs - liveMs) / max liveMs 0.001) * 100.0
    drifts := drifts.push pct
  let sortedDrifts := drifts.qsort (· < ·)
  let medDrift := sortedDrifts[sortedDrifts.size / 2]?.getD 100.0
  let maxDrift := sortedDrifts[sortedDrifts.size - 1]?.getD 100.0
  if medDrift > 8.0 || maxDrift > 12.0 then
    IO.eprintln s!"FAIL gate 9-scene sim-drift: median={medDrift}% (>8.0%) or max={maxDrift}% (>12.0%)"
    return 1
  IO.println s!"PASS gate 9-scene sim-drift: median={medDrift}% (<=8.0%), max={maxDrift}% (<=12.0%)"
  for sid in gateScenes do
    let parRc ← checkCpuOracleDawnParity sid 0
    if parRc != 0 then return parRc
  let wbRc ← checkLiveSpellWorkbenchWasm
  if wbRc != 0 then return wbRc
  let optRc ← cmdOptimize [] true
  if optRc != 0 then return optRc
  let cRc ← cmdCheck true
  if cRc != 0 then return cRc
  let mRc ← cmdMutantCheck
  if mRc != 0 then return mRc
  let gRc ← checkGateMarks
  if gRc != 0 then return gRc
  IO.println "PASS w gate (9/9 Dawn perf+drift+parity + live V8 spell_workbench <0.5ms + optimize --verify-dawn + uncached nanoda_bin + 22/22 Epoch 3 + 13/13 Epoch 2 mutants + 100k soak + goldens >=42 dB + gate-marks)"
  pure 0

def cmdStatus : IO UInt32 := do
  let stage ← readActiveStage
  cmdStatusFull stage

private def parsePairNat (s : String) : Option (Nat × Nat) :=
  match s.splitOn "," with
  | [a, b] => do
    let x ← a.trimAscii.toString.toNat?
    let y ← b.trimAscii.toString.toNat?
    pure (x, y)
  | _ => none

private def parseQuadNat (s : String) : Option (Nat × Nat × Nat × Nat) :=
  match s.splitOn "," with
  | [a, b, c, d] => do
    let x ← a.trimAscii.toString.toNat?
    let y ← b.trimAscii.toString.toNat?
    let w ← c.trimAscii.toString.toNat?
    let h ← d.trimAscii.toString.toNat?
    pure (x, y, w, h)
  | _ => none

private def parseNatCsv (s : String) : List Nat :=
  (s.splitOn ",").filterMap (fun t => t.trimAscii.toString.toNat?)

def dispatchDiff (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (ref? out? : Option String) (cpuOracle : Bool) :
      List String → (List Nat × Option String × Option String × Bool)
    | [] => (pos, ref?, out?, cpuOracle)
    | "--ref" :: p :: xs => parse pos (some p) out? cpuOracle xs
    | "-o" :: p :: xs => parse pos ref? (some p) cpuOracle xs
    | "--cpu-oracle" :: xs => parse pos ref? out? true xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) ref? out? cpuOracle xs
      | none => parse pos ref? out? cpuOracle xs
  let (pos, ref?, out?, cpuOracle) := parse [] none none false rest
  let scene := pos.headD 21
  let view := (pos.drop 1).headD 0
  if cpuOracle then checkCpuOracleDawnParity scene view
  else cmdDiff scene view ref? out?

def dispatchProbe (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (at? : Option (Nat × Nat)) (box? : Option (Nat × Nat × Nat × Nat)) (cpuOracle : Bool) :
      List String → (List Nat × Option (Nat × Nat) × Option (Nat × Nat × Nat × Nat) × Bool)
    | [] => (pos, at?, box?, cpuOracle)
    | "--at" :: v :: xs => parse pos (parsePairNat v) box? cpuOracle xs
    | "--box" :: v :: xs => parse pos at? (parseQuadNat v) cpuOracle xs
    | "--cpu-oracle" :: xs => parse pos at? box? true xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) at? box? cpuOracle xs
      | none => parse pos at? box? cpuOracle xs
  let (pos, at?, box?, cpuOracle) := parse [] none none false rest
  if cpuOracle then cmdProbeCpuOracle (pos.headD 21) ((pos.drop 1).headD 0) at? box?
  else cmdProbe (pos.headD 21) ((pos.drop 1).headD 0) at? box?

def dispatchSheet (rest : List String) : IO UInt32 := do
  let rec parse (scene : Nat) (views : List Nat) (frames : Nat) (out : String) :
      List String → (Nat × List Nat × Nat × String)
    | [] => (scene, views, frames, out)
    | "--views" :: v :: xs => parse scene (parseNatCsv v) frames out xs
    | "--frames" :: f :: xs => parse scene views (f.toNat?.getD 4) out xs
    | "-o" :: p :: xs => parse scene views frames p xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse n views frames out xs
      | none => parse scene views frames out xs
  let (scene, views, frames, out) := parse 21 [] 0 ".wrela-cache/sheet.png" rest
  cmdSheet scene views frames out

def dispatchClip (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (frames fps : Nat) (out : String) :
      List String → (List Nat × Nat × Nat × String)
    | [] => (pos, frames, fps, out)
    | "--frames" :: f :: xs => parse pos (f.toNat?.getD 16) fps out xs
    | "--fps" :: f :: xs => parse pos frames (f.toNat?.getD 16) out xs
    | "-o" :: p :: xs => parse pos frames fps p xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) frames fps out xs
      | none => parse pos frames fps out xs
  let (pos, frames, fps, out) := parse [] 16 16 ".wrela-cache/clip.mp4" rest
  cmdClip (pos.headD 21) ((pos.drop 1).headD 0) frames fps out

def dispatchSim (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (fullMode calMode : Bool) : List String → (List Nat × Bool × Bool)
    | [] => (pos, fullMode, calMode)
    | "--full" :: xs => parse pos true calMode xs
    | "--calibrate" :: xs => parse pos fullMode true xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) fullMode calMode xs
      | none => parse pos fullMode calMode xs
  let (pos, fullMode, calMode) := parse [] false false rest
  cmdSim (pos.headD 21) ((pos.drop 1).headD 0) fullMode calMode

def dispatchPerf (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (diffMode serial : Bool) : List String → (List Nat × Bool × Bool)
    | [] => (pos, diffMode, serial)
    | "--diff" :: xs => parse pos true serial xs
    | "--serial" :: xs => parse pos diffMode true xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) diffMode serial xs
      | none => parse pos diffMode serial xs
  let (pos, diffMode, serial) := parse [] false false rest
  cmdPerf (pos.headD 21) ((pos.drop 1).headD 0) diffMode serial

def dispatchShot (rest : List String) : IO UInt32 := do
  let rec parse (pos : List Nat) (out : String) (cpuOracle : Bool) : List String → (List Nat × String × Bool)
    | [] => (pos, out, cpuOracle)
    | "-o" :: p :: xs => parse pos p cpuOracle xs
    | "--cpu-oracle" :: xs => parse pos out true xs
    | x :: xs =>
      match x.toNat? with
      | some n => parse (pos ++ [n]) out cpuOracle xs
      | none => parse pos out cpuOracle xs
  let (pos, out, cpuOracle) := parse [] ".wrela-cache/shot.png" false rest
  if cpuOracle then cmdShotCpuOracle (pos.headD 21) ((pos.drop 1).headD 0) out
  else runChromiumCheck (pos.headD 21) ((pos.drop 1).headD 0) (some out)

def dispatchGoldenRatify (rest : List String) : IO UInt32 := do
  let pos := rest.filterMap String.toNat?
  cmdGoldenRatify (pos.headD 21) ((pos.drop 1).headD 0)

def dispatchPgoTune (rest : List String) : IO UInt32 := do
  let pos := rest.filterMap String.toNat?
  cmdPgoTune (pos.headD 21) ((pos.drop 1).headD 0)

def dispatchOptimize (rest : List String) : IO UInt32 := do
  let verifyDawn := rest.contains "--verify-dawn"
  let scenes := rest.filterMap String.toNat?
  cmdOptimize scenes verifyDawn

def cmdProveSpecAudit : IO UInt32 := do
  let rep ← runRepoSpecAudit
  if !rep.errors.isEmpty || !rep.floorsOk || !rep.proofLockOk then
    for e in rep.errors do
      IO.eprintln s!"FAIL prove --spec-audit: {e}"
    return 1
  IO.println s!"PASS prove --spec-audit: {rep.modulesScanned} modules, {rep.evaluatedSpecs} specs ({rep.specLawCount} laws, {rep.specMachineCount} machines/{rep.evaluatedWitnesses} witnesses, {rep.fieldSpecCount} field, {rep.grammarSpecCount} grammar, {rep.budgetSpecCount} budget), floors=OK, proof-lock=OK"
  pure 0

def cmdProveBoundaries : IO UInt32 := do
  let rep ← runRepoSpecAudit
  if !rep.errors.isEmpty then
    for e in rep.errors do
      IO.eprintln s!"FAIL prove --show-boundaries: {e}"
    return 1
  let body := formatBoundaryTraces rep 4
  IO.println s!"PASS prove --show-boundaries: {rep.specMachineCount} machines, {rep.evaluatedWitnesses} witnesses\n{body}"
  pure 0

end Wrela.Impl.Cli.Main

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check"] => Wrela.Impl.Cli.Main.cmdCheck false
  | ["check", "--uncached"] => Wrela.Impl.Cli.Main.cmdCheck true
  | ["check", "--cpu"] => Wrela.Impl.Cli.Main.cmdCheckCpu
  | ["check", "--mutants"] => Wrela.Impl.Cli.LayersAndGate.cmdMutantCheck
  | ["check", "--stage12-only"] => do
    let r1 ← Wrela.Impl.Cli.Main.checkStage1Artifacts
    if r1 != 0 then return r1
    Wrela.Impl.Cli.Main.checkStage2Artifacts false
  | ["emit"] => Wrela.Impl.Cli.Main.cmdEmit
  | ["spec", "--ratify", specPath] => Wrela.Impl.Cli.SpecRatify.ratifySpec specPath
  | "spec" :: "--ratify" :: specPath :: "--add-reject" :: rejects =>
    Wrela.Impl.Cli.SpecRatify.ratifySpec specPath rejects
  | ["spec", "--retire", specPath] => Wrela.Impl.Cli.SpecRatify.retireSpec specPath
  | ["web", "--check"] => Wrela.Impl.Cli.BrowserServer.runChromiumCheck 21 0 none
  | ["web", "--serve"] => Wrela.Impl.Cli.BrowserServer.serveWebForeground 8080
  | ["web", "--shot", outPng] => Wrela.Impl.Cli.BrowserServer.runChromiumCheck 21 0 (some outPng)
  | ["web", "--diff"] => Wrela.Impl.Cli.ImageTools.cmdDiff 21 0 none (some ".wrela-cache/web_diff.png")
  | ["web", "--stop"] => Wrela.Impl.Cli.LayersAndGate.cmdStop
  | "shot" :: rest => Wrela.Impl.Cli.Main.dispatchShot rest
  | "diff" :: rest => Wrela.Impl.Cli.Main.dispatchDiff rest
  | "probe" :: rest => Wrela.Impl.Cli.Main.dispatchProbe rest
  | "sheet" :: rest => Wrela.Impl.Cli.Main.dispatchSheet rest
  | "clip" :: rest => Wrela.Impl.Cli.Main.dispatchClip rest
  | "sim" :: rest => Wrela.Impl.Cli.Main.dispatchSim rest
  | "perf" :: rest => Wrela.Impl.Cli.Main.dispatchPerf rest
  | "golden" :: "--ratify" :: rest => Wrela.Impl.Cli.Main.dispatchGoldenRatify rest
  | "pgo" :: "--tune" :: rest => Wrela.Impl.Cli.Main.dispatchPgoTune rest
  | ["prove", "--math"] => Wrela.Impl.Cli.Main.cmdProveMath
  | ["prove", "--spec-audit"] => Wrela.Impl.Cli.Main.cmdProveSpecAudit
  | ["prove", "--show-boundaries"] => Wrela.Impl.Cli.Main.cmdProveBoundaries
  | "optimize" :: rest => Wrela.Impl.Cli.Main.dispatchOptimize rest
  | "test" :: pkgs => Wrela.Impl.Cli.LayersAndGate.cmdTest pkgs
  | ["layers"] => Wrela.Impl.Cli.LayersAndGate.cmdLayers
  | ["soak"] => Wrela.Impl.Cli.LayersAndGate.cmdSoak
  | ["gate"] => Wrela.Impl.Cli.Main.cmdGate
  | ["status"] => Wrela.Impl.Cli.Main.cmdStatus
  | ["trim"] => Wrela.Impl.Cli.LayersAndGate.cmdTrim
  | ["prune"] => Wrela.Impl.Cli.LayersAndGate.cmdPrune
  | ["stop"] => Wrela.Impl.Cli.LayersAndGate.cmdStop
  | _ => do
    IO.eprintln "usage: w (check [--uncached] | emit | spec [--ratify|--retire] | web [--check|--serve|--shot|--diff|--stop] | shot | clip | diff | sheet | probe | sim [--full|--calibrate] | perf [--diff|--serial] | golden --ratify | pgo --tune | prove --math | test | layers | soak | gate | status | trim | prune | stop)"
    pure 2
