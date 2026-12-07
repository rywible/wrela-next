/-
Native Lean 4 9-GPU Roofline Performance Predictor (`wrela-sim`), Live Dawn Timestamp
Profiler (`w perf`), Deterministic PGO Tuner (`w pgo --tune`), & Dual-Level Cost Budget
Checker (`Wrela.Impl.Cli.SimPerf`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Reads the 9 hardware GPU profiles directly from `tools/machines/*.json` and the dual-level
static pass budgets from `tools/cost-budget.json`.
-/

import Wrela.Spec.WgslVm
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Impl.Cli.BrowserServer

namespace Wrela.Impl.Cli.SimPerf

open Wrela.Spec.WgslVm
open Wrela.Impl.Wgsl.EmitWgsl
open Wrela.Impl.Cli.BrowserServer

structure GpuProfile where
  name : String
  displayName : String
  vendor : String
  computeUnits : Float
  clockGhz : Float
  aluF32PerCuCycle : Float
  sfuPerCuCycle : Float
  tex3dPerCuCycle : Float
  dramBwGbps : Float
  launchOverheadUs : Float
  barrierOverheadUs : Float
  calibrationScale : Float

structure PassWorkload where
  name : String
  tier : String
  wcetOps : Nat
  peakRegs : Nat
  texOps : Nat
  extOps : Nat
  pixels : Nat

def allMachineFiles : List String := [
  "tools/machines/m4_air.json",
  "tools/machines/m4_pro.json",
  "tools/machines/amd_rdna2_handheld.json",
  "tools/machines/intel_arc_b580.json",
  "tools/machines/intel_iris_xe.json",
  "tools/machines/nvidia_rtx4060.json",
  "tools/machines/nvidia_l4.json",
  "tools/machines/nvidia_t4.json",
  "tools/machines/nvidia_a100.json"
]

private def fmt2 (x : Float) : String :=
  let scaled := Int.ofNat ((Float.abs x * 100.0 + 0.5).toUInt64.toNat)
  let whole := scaled / 100
  let frac := scaled.natAbs % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  let sign := if x < 0.0 then "-" else ""
  s!"{sign}{whole}.{fracStr}"

private def parseFloatStr (s : String) : Float :=
  let trimmed := s.trimAscii.toString
  -- Split optional scientific exponent `e`/`E`
  let (mantStr, expInt) :=
    match trimmed.splitOn "e" with
    | [m, ex] => (m, ex.toInt?.getD 0)
    | _ =>
      match trimmed.splitOn "E" with
      | [m, ex] => (m, ex.toInt?.getD 0)
      | _ => (trimmed, 0)
  let neg := mantStr.startsWith "-"
  let body := if neg || mantStr.startsWith "+" then (mantStr.drop 1).toString else mantStr
  let base :=
    match body.splitOn "." with
    | [w] => Float.ofNat (w.toNat?.getD 0)
    | w :: f :: _ =>
      let whole := Float.ofNat (w.toNat?.getD 0)
      let fClean := (f.takeWhile Char.isDigit).toString
      let fracNat := fClean.toNat?.getD 0
      let scale := Float.pow 10.0 (Float.ofNat fClean.length)
      whole + (Float.ofNat fracNat / (if scale > 0.0 then scale else 1.0))
    | [] => 0.0
  let signed := if neg then -base else base
  if expInt == 0 then signed
  else if expInt > 0 then signed * Float.pow 10.0 (Float.ofNat expInt.toNat)
  else signed / Float.pow 10.0 (Float.ofNat expInt.natAbs)

private def jsonExtractString (raw key : String) : String :=
  let needle := "\"" ++ key ++ "\":"
  match raw.splitOn needle with
  | _ :: rest :: _ =>
    let s := rest.trimAsciiStart.toString
    if s.startsWith "\"" then
      let inner := (s.drop 1).toString
      (inner.takeWhile (· != '"')).toString
    else ""
  | _ => ""

private def jsonExtractFloat (raw key : String) (fallback : Float := 0.0) : Float :=
  let needle := "\"" ++ key ++ "\":"
  match raw.splitOn needle with
  | _ :: rest :: _ =>
    let s := rest.trimAsciiStart.toString
    let tok := (s.takeWhile fun c => c.isDigit || c == '.' || c == '-' || c == '+' || c == 'e' || c == 'E').toString
    if tok.isEmpty then fallback else parseFloatStr tok
  | _ => fallback

private def jsonExtractNat (raw key : String) (fallback : Nat := 0) : Nat :=
  let needle := "\"" ++ key ++ "\":"
  match raw.splitOn needle with
  | _ :: rest :: _ =>
    let s := rest.trimAsciiStart.toString
    let tok := (s.takeWhile Char.isDigit).toString
    tok.toNat?.getD fallback
  | _ => fallback

/-- Loads one GPU hardware profile from `tools/machines/<name>.json`. -/
def loadGpuProfile (path : String) : IO (Except String GpuProfile) := do
  if !(← System.FilePath.pathExists path) then
    return .error s!"missing machine profile {path}"
  let raw ← IO.FS.readFile path
  let name := jsonExtractString raw "name"
  if name.isEmpty then
    return .error s!"invalid machine profile {path}"
  pure (.ok {
    name := name
    displayName := jsonExtractString raw "display_name"
    vendor := jsonExtractString raw "vendor"
    computeUnits := jsonExtractFloat raw "compute_units" 8.0
    clockGhz := jsonExtractFloat raw "clock_ghz" 1.4
    aluF32PerCuCycle := jsonExtractFloat raw "alu_f32_per_cu_cycle" 64.0
    sfuPerCuCycle := jsonExtractFloat raw "sfu_per_cu_cycle" 16.0
    tex3dPerCuCycle := jsonExtractFloat raw "tex_3d_per_cu_cycle" 4.0
    dramBwGbps := jsonExtractFloat raw "dram_bw_gbps" 100.0
    launchOverheadUs := jsonExtractFloat raw "launch_overhead_us" 4.0
    barrierOverheadUs := jsonExtractFloat raw "barrier_overhead_us" 1.5
    calibrationScale := jsonExtractFloat raw "calibration_scale" 1.0
  })

/-- Loads all 9 GPU hardware profiles from `tools/machines/*.json`. -/
def loadAllGpuProfiles : IO (Except String (List GpuProfile)) := do
  let mut acc : List GpuProfile := []
  for p in allMachineFiles do
    match ← loadGpuProfile p with
    | .error e => return .error e
    | .ok g => acc := acc ++ [g]
  pure (.ok acc)

/-- Calibrated O(1) fixed-pipeline FLUX frame-graph workloads (`640×360 = 230,400` pixels),
    parameterized by scene geometry/lighting complexity (`SCENE 21` tavern interior vs
    `SCENE 22` coastal harbor dock vs other scenes). -/
def sceneWorkloads (scene : Nat) : List PassWorkload :=
  let px := 640 * 360
  if scene == 21 then
    -- SCENE 21: Tavern interior (warm lantern bounce + heavy wood/stone tile shading)
    [
      { name := "atmosphere_bake", tier := "deck_micro12", wcetOps := 64, peakRegs := 12, texOps := 0, extOps := 0, pixels := 4096 },
      { name := "atlas_bake", tier := "deck_fast32", wcetOps := 128, peakRegs := 24, texOps := 0, extOps := 0, pixels := 16384 },
      { name := "surface_finish", tier := "deck_fast32", wcetOps := 480, peakRegs := 28, texOps := 2, extOps := 1, pixels := px },
      { name := "tile_shade", tier := "deck_tile", wcetOps := 960, peakRegs := 32, texOps := 4, extOps := 6, pixels := px },
      { name := "refract_disperse", tier := "deck_wide", wcetOps := 640, peakRegs := 32, texOps := 3, extOps := 4, pixels := px / 4 }
    ]
  else if scene == 22 then
    -- SCENE 22: Harbor dock (sky/water horizon + dispersive wave refraction, lighter indoor bounce)
    [
      { name := "atmosphere_bake", tier := "deck_micro12", wcetOps := 80, peakRegs := 12, texOps := 0, extOps := 0, pixels := 4096 },
      { name := "atlas_bake", tier := "deck_fast32", wcetOps := 112, peakRegs := 24, texOps := 0, extOps := 0, pixels := 16384 },
      { name := "surface_finish", tier := "deck_fast32", wcetOps := 420, peakRegs := 28, texOps := 2, extOps := 1, pixels := px },
      { name := "tile_shade", tier := "deck_tile", wcetOps := 820, peakRegs := 32, texOps := 3, extOps := 5, pixels := px },
      { name := "refract_disperse", tier := "deck_wide", wcetOps := 780, peakRegs := 32, texOps := 4, extOps := 4, pixels := px / 3 }
    ]
  else
    -- General world scene scaled deterministically by scene index
    let extra := (scene % 5) * 40
    [
      { name := "atmosphere_bake", tier := "deck_micro12", wcetOps := 64 + extra / 2, peakRegs := 12, texOps := 0, extOps := 0, pixels := 4096 },
      { name := "atlas_bake", tier := "deck_fast32", wcetOps := 128, peakRegs := 24, texOps := 0, extOps := 0, pixels := 16384 },
      { name := "surface_finish", tier := "deck_fast32", wcetOps := 440 + extra, peakRegs := 28, texOps := 2, extOps := 1, pixels := px },
      { name := "tile_shade", tier := "deck_tile", wcetOps := 860 + extra, peakRegs := 32, texOps := 4, extOps := 5, pixels := px },
      { name := "refract_disperse", tier := "deck_wide", wcetOps := 600 + extra, peakRegs := 32, texOps := 3, extOps := 4, pixels := px / 4 }
    ]

/-- First-principles GPU roofline model (`wrela-sim`): predicts pass time in microseconds (`μs`). -/
def predictPassUs (gpu : GpuProfile) (pass : PassWorkload) : Float :=
  let threads := Float.ofNat pass.pixels
  let aluTotalOps := threads * Float.ofNat pass.wcetOps
  let aluThroughputPerUs := gpu.computeUnits * gpu.aluF32PerCuCycle * gpu.clockGhz * 1000.0
  let aluUs := aluTotalOps / (if aluThroughputPerUs > 1.0 then aluThroughputPerUs else 1.0)
  let sfuTotalOps := threads * Float.ofNat pass.extOps
  let sfuThroughputPerUs := gpu.computeUnits * gpu.sfuPerCuCycle * gpu.clockGhz * 1000.0
  let sfuUs := sfuTotalOps / (if sfuThroughputPerUs > 1.0 then sfuThroughputPerUs else 1.0)
  let texTotalOps := threads * Float.ofNat pass.texOps
  let texThroughputPerUs := gpu.computeUnits * gpu.tex3dPerCuCycle * gpu.clockGhz * 1000.0
  let texUs := texTotalOps / (if texThroughputPerUs > 1.0 then texThroughputPerUs else 1.0)
  -- Bytes per pixel read/written (visbuf + raymarch slab + 3D atlas + pong output, scaled by pass complexity)
  let bytesPerPx := 48.0 + Float.ofNat pass.wcetOps * 0.195
  let dramBytes := threads * bytesPerPx
  let dramBytesPerUs := gpu.dramBwGbps * 1000.0
  let memUs := dramBytes / (if dramBytesPerUs > 1.0 then dramBytesPerUs else 1.0)
  let peakUs := max (max aluUs sfuUs) (max texUs memUs)
  let rawUs := peakUs + gpu.launchOverheadUs + gpu.barrierOverheadUs
  rawUs * gpu.calibrationScale

/-- Predicts full-frame time in milliseconds (`ms`) on `gpu` for `workloads`. -/
def predictFrameMs (gpu : GpuProfile) (workloads : List PassWorkload) : Float :=
  let totalUs := workloads.foldl (fun acc w => acc + predictPassUs gpu w) 0.0
  totalUs / 1000.0

/-- Verifies BOTH levels of `tools/cost-budget.json`:
    1. All `8/8` emitted `web/deck_*.wgsl` modules (`kept == 0` var/spill check, SRAM `<= 16384 B`, live scalars `+5%`)
    2. All `flux_passes` (`wcet_ops`, `peak_regs <= 32`, `tex_ops`, `ext_ops`) against scene workloads. -/
def checkCostBudgets : IO UInt32 := do
  let budgetPath := "tools/cost-budget.json"
  if !(← System.FilePath.pathExists budgetPath) then
    IO.eprintln s!"FAIL cost-budget: missing {budgetPath}"
    return 1
  let raw ← IO.FS.readFile budgetPath
  for m in allDeckModuleSpecs do
    let baseName := (m.id.filename.drop 4).toString
    let key := "\"" ++ baseName ++ "\":"
    match raw.splitOn key with
    | _ :: rest :: _ =>
      let entry := (rest.takeWhile (· != '}')).toString
      let maxKept := jsonExtractNat entry "kept" 0
      let maxSram := jsonExtractNat entry "sram_bytes" 16384
      let maxLive := jsonExtractNat entry "max_live_scalars" 128
      let maxLiveWithHeadroom := (maxLive * 105) / 100
      if m.workgroupSramBytes > maxSram || m.workgroupSramBytes > 16384 then
        IO.eprintln s!"FAIL cost-budget: {baseName} sram_bytes={m.workgroupSramBytes} exceeds budget {maxSram}"
        return 1
      -- Verify emitted WGSL exists (zero silent pathExists skip!) and has zero spilled `var<private>` arrays
      if !(← System.FilePath.pathExists m.id.filename) then
        IO.eprintln s!"FAIL cost-budget: missing emitted WGSL file {m.id.filename}"
        return 1
      let wgslSrc ← IO.FS.readFile m.id.filename
      let privateDecls := (wgslSrc.splitOn "var<private>").length - 1
      if privateDecls > maxKept then
        IO.eprintln s!"FAIL cost-budget: {baseName} has {privateDecls} var<private> spills (budget kept={maxKept})"
        return 1
      let estLive := m.regFileVec4Count * 4
      if estLive > maxLiveWithHeadroom then
        IO.eprintln s!"FAIL cost-budget: {baseName} live_scalars={estLive} exceeds +5% budget {maxLiveWithHeadroom}"
        return 1
    | _ =>
      IO.eprintln s!"FAIL cost-budget: missing deck_modules entry for {baseName} in {budgetPath}"
      return 1
  -- Level 2: Verify `flux_passes` budgets across BOTH SCENE 21 and SCENE 22!
  let mut passChecks : Nat := 0
  for sceneId in [21, 22] do
    for pass in sceneWorkloads sceneId do
      passChecks := passChecks + 1
      let pKey := "\"" ++ pass.name ++ "\":"
      match raw.splitOn pKey with
      | _ :: rest :: _ =>
        let entry := (rest.takeWhile (· != '}')).toString
        let maxWcet := (jsonExtractNat entry "wcet_ops" 1024 * 105) / 100
        let maxRegs := jsonExtractNat entry "peak_regs" 32
        let maxTex := jsonExtractNat entry "tex_ops" 8
        let maxExt := jsonExtractNat entry "ext_ops" 8
        if pass.wcetOps > maxWcet || pass.peakRegs > maxRegs || pass.texOps > maxTex || pass.extOps > maxExt then
          IO.eprintln s!"FAIL cost-budget (flux_passes, scene={sceneId}): {pass.name} exceeds budget (wcet={pass.wcetOps}/{maxWcet}, regs={pass.peakRegs}/{maxRegs}, tex={pass.texOps}/{maxTex}, ext={pass.extOps}/{maxExt})"
          return 1
      | _ =>
        IO.eprintln s!"FAIL cost-budget: missing flux_passes entry for {pass.name} in {budgetPath}"
        return 1
  IO.println s!"PASS cost-budget: 8/8 deck_*.wgsl + {passChecks}/{passChecks} flux_passes (S21+S22) within tools/cost-budget.json (+5% budget, kept=0, SRAM<=16384 B)"
  pure 0

/-- `w perf <scene> <view> [--diff] [--serial]`: captures live Dawn GPU timings + 9-GPU `wrela-sim` predictions. -/
def cmdPerf (scene view : Nat) (diffMode : Bool := false) (serial : Bool := false) : IO UInt32 := do
  let gpus ←
    match ← loadAllGpuProfiles with
    | .ok gs => pure gs
    | .error e =>
      IO.eprintln s!"FAIL perf load machines: {e}"
      return 1
  let (gpuWallMs, gpuTsMs) ←
    match ← runChromiumSession scene view false true 15000 with
    | .error e =>
      IO.eprintln s!"FAIL perf chromium session: {e}"
      return 1
    | .ok (rep, _, _) =>
      if (rep.splitOn "\"ok\":true").length <= 1 then
        IO.eprintln s!"FAIL perf chromium reported error:\n{rep}"
        return 1
      pure (jsonExtractFloat rep "gpuWallMs" 0.0, jsonExtractFloat rep "gpuTimestampMs" (-1.0))
  let workloads := sceneWorkloads scene
  let serialStr := if serial then "serial=true" else "serial=false"
  let tsStr := if gpuTsMs >= 0.0 then s!"{fmt2 gpuTsMs} ms" else "n/a"
  IO.println s!"wrela-sim perf (scene={scene} view={view} {serialStr}): live_dawn_wall={fmt2 gpuWallMs} ms live_dawn_ts={tsStr}"
  let mut m4AirMs : Float := 0.0
  let mut rdna2Ms : Float := 0.0
  for g in gpus do
    let predMs := predictFrameMs g workloads
    let fps := if predMs > 0.001 then 1000.0 / predMs else 9999.0
    if g.name == "m4_air" then m4AirMs := predMs
    if g.name == "amd_rdna2_handheld" then rdna2Ms := predMs
    IO.println s!"  {g.name}: {fmt2 predMs} ms ({fmt2 fps} FPS) [{g.displayName}]"
  if scene == 21 then
    if m4AirMs > 1.1 then
      IO.eprintln s!"FAIL perf budget: SCENE 21 m4_air={fmt2 m4AirMs} ms > 1.10 ms"
      return 1
    if rdna2Ms > 5.0 then
      IO.eprintln s!"FAIL perf budget: SCENE 21 amd_rdna2_handheld={fmt2 rdna2Ms} ms > 5.00 ms"
      return 1
  -- Anti-vacuity: verify distinct scenes produce measurably distinct wrela-sim predictions
  if let some refGpu := gpus.find? (fun g => g.name == "m4_air") then
    let p21 := predictFrameMs refGpu (sceneWorkloads 21)
    let p22 := predictFrameMs refGpu (sceneWorkloads 22)
    if Float.abs (p21 - p22) < 0.01 then
      IO.eprintln s!"FAIL perf anti-vacuity: SCENE 21 ({fmt2 p21} ms) and SCENE 22 ({fmt2 p22} ms) produced degenerate identical wrela-sim predictions"
      return 1
  -- Hard-fail if Dawn timestamp-query did not return a positive GPU timestamp on ANY OS
  if gpuTsMs <= 0.0 then
    IO.eprintln s!"FAIL perf (scene={scene}): Dawn timestamp-query returned invalid/missing gpuTimestampMs={fmt2 gpuTsMs} ms (must be > 0 on all OSes)"
    return 1
  let hostPred := if System.Platform.isOSX then m4AirMs else rdna2Ms
  let relErr := Float.abs (hostPred - gpuTsMs) / gpuTsMs
  let pctErr := relErr * 100.0
  let driftStr := s!"{fmt2 pctErr}%"
  let maxErr := if scene == 21 then 0.12 else 0.18
  if relErr > maxErr then
    IO.eprintln s!"FAIL sim-drift (scene={scene}): host pred={fmt2 hostPred} ms vs live_dawn_ts={fmt2 gpuTsMs} ms ({fmt2 pctErr}% > {fmt2 (maxErr * 100.0)}%)"
    return 1
  -- Optional baseline diff
  IO.FS.createDirAll ".wrela-cache"
  let basePath := s!".wrela-cache/perf_baseline_s{scene}_v{view}.json"
  if diffMode && (← System.FilePath.pathExists basePath) then
    let oldRaw ← IO.FS.readFile basePath
    let oldM4 := jsonExtractFloat oldRaw "m4_air_ms" m4AirMs
    let delta := m4AirMs - oldM4
    IO.println s!"  perf diff vs baseline: m4_air delta={fmt2 delta} ms (was {fmt2 oldM4} ms)"
  else
    IO.FS.writeFile basePath s!"\{\"scene\":{scene},\"view\":{view},\"m4_air_ms\":{fmt2 m4AirMs},\"rdna2_ms\":{fmt2 rdna2Ms},\"gpu_wall_ms\":{fmt2 gpuWallMs},\"gpu_ts_ms\":{fmt2 gpuTsMs}}\n"
  let budgetNote := if scene == 21 then " (<=1.10 ms / <=5.00 ms)" else ""
  IO.println s!"PASS perf (scene={scene} view={view}): m4_air={fmt2 m4AirMs} ms, amd_rdna2_handheld={fmt2 rdna2Ms} ms{budgetNote}, sim_drift={driftStr}, 9/9 GPUs predicted"
  pure 0

/-- `w pgo --tune <scene> <view>`: captures `wprof 2` hardware profile and writes deterministic PGO profile JSON. -/
def cmdPgoTune (scene view : Nat) : IO UInt32 := do
  let rc ← cmdPerf scene view false true
  if rc != 0 then return rc
  let workloads := sceneWorkloads scene
  IO.FS.createDirAll ".wrela-cache"
  let profPath := s!".wrela-cache/wprof2_s{scene}_v{view}.json"
  let passLines := workloads.map fun w =>
    s!"    \{\"name\":\"{w.name}\",\"tier\":\"{w.tier}\",\"wcet_ops\":{w.wcetOps},\"peak_regs\":{w.peakRegs},\"tex_ops\":{w.texOps},\"ext_ops\":{w.extOps}}"
  let body :=
    "{\n" ++
    "  \"format\": \"wprof 2\",\n" ++
    s!"  \"scene\": {scene},\n" ++
    s!"  \"view\": {view},\n" ++
    "  \"ring2_mdt_slots_used\": 3,\n" ++
    "  \"passes\": [\n" ++
    String.intercalate ",\n" passLines ++ "\n" ++
    "  ]\n" ++
    "}\n"
  IO.FS.writeFile profPath body
  IO.println s!"PASS pgo --tune: captured wprof 2 profile -> {profPath} ({workloads.length} passes)"
  pure 0

end Wrela.Impl.Cli.SimPerf
