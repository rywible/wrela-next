/-
Epoch 3 Track C2 Verified GPU Microarchitectural Execution Model (`wrela-sim` v2)
(`Wrela.Impl.Sim.ArchModel`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `Float` (exact Pure-Kernel `Nat` nanosecond
arithmetic), zero wildcards on closed enums, zero scene-ID parameters or branches.

Models all 30 fields of `FullGpuProfile` (`tools/machines/*.json` + `max_workgroup_sram_kb_per_cu`):
- Per-GPU `wave_width` (`16`/`32`/`64`) SIMT lockstep wave regrouping (`effectiveWaveStepsX100`)
- Occupancy limit `min(maxWavesPerCu, regFileCap, sramCap)` from static WGSL liveness (`KernelStaticStats`)
- Analytical Mattson reuse-distance `H(d)` L1/L2/DRAM hit/miss classification with associativity
  (`ways / (ways + 1)`) and Little's Law stall latency hiding
- TBDR on-chip tile memory (`tileWidth × tileHeight` tile setup + saturating `tileMemBytesPerPixel`
  spill) vs IMR cross-pass DRAM traffic
- Exact Expected (`predictFrameExpectedNs`) and WCET (`predictFrameWcetNs`) predictions verified
  against all 25 laws of `Wrela.Spec.Epoch3.GpuSim.VerifiedGpuSim` in `Wrela/Proof/Epoch3/GpuSim.lean`.
-/

import Wrela.Spec.Epoch3.GpuSim

namespace Wrela.Impl.Sim.ArchModel

open Wrela.Spec.Epoch3.GpuSim

-- ============================================================================
-- Section 1: SIMT Lockstep Wave Regrouping (`16` / `32` / `64` lanes)
-- ============================================================================

/-- Sums the maximum step count of each consecutive chunk of size `w` in `xs`
    (structurally recursive with fuel `xs.length` — zero `partial`). -/
def sumWaveMaxAux : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | _, _, [] => 0
  | fuel + 1, w, xs =>
    let w' := max 1 w
    let chunk := xs.take w'
    let rest := xs.drop w'
    maxNatList chunk + sumWaveMaxAux fuel w' rest

def sumWaveMax (w : Nat) (xs : List Nat) : Nat :=
  sumWaveMaxAux xs.length (max 1 w) xs

/-- Computes lockstep SIMT effective steps per lane scaled by `100` (`16.0 -> 1600`):
    `(sum_w max(w)) * waveWidth * 100 / laneSteps.length`. -/
def effectiveWaveStepsX100 (laneSteps : List Nat) (waveWidth : Nat) : Nat :=
  let n := max 1 laneSteps.length
  let w := max 1 waveWidth
  (sumWaveMax w laneSteps * w * 100) / n

-- ============================================================================
-- Section 2: Occupancy (`min(maxWaves, regCap, sramCap)`)
-- ============================================================================

/-- Computes active concurrent waves per CU bounded by hardware `maxWavesPerCu`,
    register-file capacity (using `regPackFactorBps`), and workgroup SRAM capacity
    (decoupled when `k.workgroupSramBytes = 0`). -/
def activeWavesPerCu (p : FullGpuProfile) (c : CalibParams) (k : KernelStaticStats) : Nat :=
  let regFileBytes := p.regFileKbPerCu * 1024
  let waveRegBytes := max 1 ((k.liveScalarRegs * c.regPackFactorBps * 4 * p.waveWidth) / 10000)
  let regCapWaves := max 1 (regFileBytes / waveRegBytes)
  let wavesPerWg := max 1 ((k.workgroupThreads + p.waveWidth - 1) / max 1 p.waveWidth)
  let sramCapWaves :=
    if k.workgroupSramBytes == 0 then p.maxWavesPerCu
    else max 1 ((p.maxWorkgroupSramKbPerCu * 1024 / k.workgroupSramBytes) * wavesPerWg)
  max 1 (min p.maxWavesPerCu (min regCapWaves sramCapWaves))

-- ============================================================================
-- Section 3: Analytical Reuse-Distance `H(d)` L1 / L2 / DRAM Cache Model
-- ============================================================================

/-- Effective associativity-adjusted L1 capacity in cache lines per CU:
    `(l1KbPerCu * 1024 / l1LineBytes) * l1Ways / (l1Ways + 1)`. -/
def effectiveL1Lines (p : FullGpuProfile) : Nat :=
  let totalLines := (p.l1KbPerCu * 1024) / max 1 p.l1LineBytes
  (totalLines * p.l1Ways) / (p.l1Ways + 1)

/-- Effective associativity-adjusted L2 capacity in cache lines across the GPU:
    `(l2Kb * 1024 / l2LineBytes) * l2Ways / (l2Ways + 1)`. -/
def effectiveL2Lines (p : FullGpuProfile) : Nat :=
  let totalLines := (p.l2Kb * 1024) / max 1 p.l2LineBytes
  (totalLines * p.l2Ways) / (p.l2Ways + 1)

/-- Evaluates a Mattson stack-distance reuse histogram `H(d)` analytically into
    `(l1Accesses, l2Accesses, dramAccesses)`. Every access probes L1; distances exceeding
    `l1Eff` miss L1 into L2; tile-scaled distances exceeding `l2Eff` miss L2 into DRAM. -/
def evalReuseHist (l1Eff l2Eff tileScale : Nat) : List ReuseBucket → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | b :: rest =>
    let (a1, a2, a3) := evalReuseHist l1Eff l2Eff tileScale rest
    let missL1 := if b.distanceLines > l1Eff then b.accessCount else 0
    let missL2 := if b.distanceLines > l1Eff && b.distanceLines * tileScale > l2Eff then b.accessCount else 0
    (b.accessCount + a1, missL1 + a2, missL2 + a3)

-- ============================================================================
-- Section 4: Core Microarchitectural Execution Engine (`predictCoreNs`)
-- ============================================================================

/-- Core nanosecond frame-time evaluator parameterized by `(effStepsX100, refineBps)`.
    Shared identically by `predictFrameExpectedNs` and `predictFrameWcetNs`, guaranteeing
    `WCET >= Expected`, `expected_indep_of_wcet_steps`, and exact uniform-max tightness! -/
def predictCoreNs (p : FullGpuProfile) (c : CalibParams) (k : KernelStaticStats)
    (t : TileTraceSummary) (effStepsX100 refineBps : Nat) : Nat :=
  let effPixels := (t.totalPixels * refineBps) / 10000
  let cuClk := max 1 (p.computeUnits * p.clockMhz)
  -- 1. Compute, SFU, Texture, and ROP pipelines (ns)
  let aluF32Ops := (effPixels * effStepsX100 * t.aluF32OpsPerStep * c.vmLoopCpiBps) / 1000000
  let aluF32Ns := (aluF32Ops * 1000) / max 1 (p.computeUnits * p.aluF32PerCuCycle * p.clockMhz)
  let aluF16Ns := (t.totalPixels * t.aluF16OpsPerPixel * 1000) / max 1 (p.computeUnits * p.aluF16PerCuCycle * p.clockMhz)
  let sfuNs := (effPixels * effStepsX100 * t.sfuOpsPerStep * 10) / max 1 (p.computeUnits * p.sfuPerCuCycle * p.clockMhz)
  let tex2dNs := (t.totalPixels * t.tex2dOpsPerPixel * 100000) / max 1 (p.computeUnits * p.tex2dPerCuCycleX100 * p.clockMhz)
  let tex3dNs := (effPixels * effStepsX100 * t.tex3dOpsPerStep * 1000) / max 1 (p.computeUnits * p.tex3dPerCuCycleX100 * p.clockMhz)
  let ropNs := (t.ropPixels * 1000) / max 1 (p.ropPixelsPerCycle * p.clockMhz)
  let computeNs := aluF32Ns + aluF16Ns + sfuNs + tex2dNs + tex3dNs + ropNs
  -- 2. Cache hierarchy `H(d)` + per-wave L1 working-set footprint + Little's Law stall hiding
  let l1Eff := effectiveL1Lines p
  let l2Eff := effectiveL2Lines p
  let tileScale := max 1 (t.totalTiles / max 1 t.sampledTiles)
  let (hL1, hL2, hDram) := evalReuseHist l1Eff l2Eff tileScale t.reuseHist
  let l1ExcessLines := t.l1UniqueLinesPerWave - l1Eff
  let waveCount := max 1 (t.totalPixels / 64)
  let wsL2Misses := l1ExcessLines * waveCount
  let totalL1Acc := hL1 + t.l1UniqueLinesPerWave * waveCount
  let totalL2Acc := hL2 + wsL2Misses
  let totalDramAcc := hDram
  let activeW := activeWavesPerCu p c k
  let stallCycles :=
    totalL1Acc * p.l1LatencyCycles +
    totalL2Acc * p.l2LatencyCycles +
    totalDramAcc * p.dramLatencyCycles
  let stallNs := (stallCycles * 1000) / max 1 (activeW * cuClk)
  -- 3. TBDR on-chip tile memory & tile setup vs IMR cross-pass DRAM traffic
  let (tileSpillBytesPerPx, tbdrTileSetupNs) :=
    match p.arch with
    | .imr => (t.tilePassBytesPerPx, 0)
    | .tbdr =>
      let spill := t.tilePassBytesPerPx - p.tileMemBytesPerPixel
      let tileArea := max 1 (p.tileWidth * p.tileHeight)
      let tileCnt := (t.totalPixels + tileArea - 1) / tileArea
      let setupNs := (tileCnt * 250000) / cuClk
      (spill, setupNs)
  -- 4. L2 and DRAM bandwidth time (ns)
  let baseBytes := t.totalPixels * (t.dramBaseBytesPerPx + tileSpillBytesPerPx)
  let l2Bytes := totalL2Acc * p.l1LineBytes + baseBytes
  let dramBytes := totalDramAcc * p.l2LineBytes + baseBytes
  let l2BwNs := (l2Bytes * 1000) / max 1 p.l2BwMbps
  let dramBwNs := (dramBytes * 1000) / max 1 p.dramBwMbps
  let memNs := l2BwNs + dramBwNs + stallNs + tbdrTileSetupNs
  -- 5. Dispatch launch & barrier overheads (ns)
  let launchNs := (k.passCount * p.launchOverheadNs * c.launchScaleBps) / 10000
  let barrierNs := (k.barrierCount * p.barrierOverheadNs * c.barrierScaleBps) / 10000
  let rawNs := max computeNs memNs + launchNs + barrierNs
  (rawNs * p.calibrationScaleBps) / 10000

/-- Expected frame time in nanoseconds (`ns`) for `(profile, calib, stats, trace)`. -/
def predictFrameExpectedNs (p : FullGpuProfile) (c : CalibParams) (k : KernelStaticStats)
    (t : TileTraceSummary) : Nat :=
  predictCoreNs p c k t (effectiveWaveStepsX100 t.laneSteps p.waveWidth) t.needsRefineBps

/-- Worst-case execution time (WCET) in nanoseconds (`ns`): `100%` refinement (`needsRefineBps = 10000`)
    and every lane stepping to `t.wcetStepsPerLane`. -/
def predictFrameWcetNs (p : FullGpuProfile) (c : CalibParams) (k : KernelStaticStats)
    (t : TileTraceSummary) : Nat :=
  predictCoreNs p c k t (t.wcetStepsPerLane * 100) 10000

/-- Production Epoch 3 Track C2 `GpuSimImpl` verified in `Wrela.Proof.Epoch3.GpuSim`. -/
def runtimeGpuSimImpl : GpuSimImpl := {
  predictFrameExpectedNs := predictFrameExpectedNs
  predictFrameWcetNs     := predictFrameWcetNs
}

/-- Convenience conversion from nanoseconds to milliseconds (`Float`) for CLI display. -/
def nsToMsFloat (ns : Nat) : Float :=
  Float.ofNat ns / 1000000.0

end Wrela.Impl.Sim.ArchModel
