/-
Epoch 3 Track C2 Pure-Kernel GPU Microarchitectural Simulator Contract
(`Wrela.Spec.Epoch3.GpuSim`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `Float` (pure `Nat` micro/nanosecond arithmetic
for deterministic Pure-Kernel verification via `leanchecker-paranoid` + `nanoda_bin`), zero
wildcards on closed enums, zero `partial`, zero `unsafe`.

Specifies:
1. `FullGpuProfile`: 100% of fields in `tools/machines/*.json` PLUS `maxWorkgroupSramKbPerCu`
   (`29` distinct numeric/architectural fields enumerated by closed `GpuProfileField`, with
   fixed-point `X100` texture rates supporting `intel_iris_xe.json`'s `0.5`/`0.25` and TBDR-gated
   tile fields supporting all 7 IMR profiles with `tile_width = 0`).
2. `KernelStaticStats`: deterministic static register/SRAM/op stats extracted from `WgslModuleAst`
   with valid workgroup sizes (`32 | 64 | 128 | 256`).
3. `TileTraceSummary`: hardware-independent contiguous `16x16` tile-cluster ray trace summary
   (`8x8` 64-lane workgroup step counts for per-GPU `waveWidth` regrouping, coarse `needs_refine`
   ratio, dynamic op-class histograms, monotone stack-distance reuse histogram `H(d)`, and static
   WCET upper bound).
4. `VerifiedGpuSim`: proves `WCET >= Expected`, `expected_indep_of_wcet_steps`,
   `wcet_matches_expected_at_uniform_max`, `wcet_steps_elastic`, full Expected & WCET monotonicity
   across workload, kernel, calibration, and all `24` directional profile fields, `>= 5%`
   bottleneck-regime elasticity inside `isRealisticRegime` pinned at `(refProfile, refCalib)` for
   EVERY ONE of the `29` `GpuProfileField`s plus all `4` calibration axes, `needsRefineBps`,
   `reuseHist` cache tier crossings, genuine SIMT `32` vs `64` wave divergence coupling,
   occupancy & TBDR/IMR decoupling, and parametric scene-ID invariance (`sceneIdInvariant`).
5. Four Pure-Kernel negative witnesses (`witness_reject_sim_unused_arch_field`,
   `witness_reject_sim_non_monotonic`, `witness_reject_sim_wcet_below_expected`,
   `witness_reject_sim_scene_id_cheat`).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.Epoch3.GpuSim

-- ============================================================================
-- Section 1: Closed Architectural Enums & 100% `tools/machines/*.json` Schema
-- ============================================================================

/-- GPU raster/tile memory architecture (`0` wildcards). -/
inductive GpuArchKind where
  | tbdr
  | imr
  deriving DecidableEq, BEq

/-- Closed enumeration of ALL `29` numeric/architectural fields in `tools/machines/*.json`
    plus `maxWorkgroupSramKbPerCu` (`tileWidth` and `tileHeight` separate; `0` wildcards allowed). -/
inductive GpuProfileField where
  | computeUnits
  | clockMhz
  | waveWidth
  | maxWavesPerCu
  | regFileKbPerCu
  | maxWorkgroupSramKbPerCu
  | aluF32PerCuCycle
  | aluF16PerCuCycle
  | sfuPerCuCycle
  | tex2dPerCuCycleX100
  | tex3dPerCuCycleX100
  | ropPixelsPerCycle
  | l1KbPerCu
  | l1LineBytes
  | l1Ways
  | l1LatencyCycles
  | l2Kb
  | l2LineBytes
  | l2Ways
  | l2BwMbps
  | l2LatencyCycles
  | dramBwMbps
  | dramLatencyCycles
  | tileWidth
  | tileHeight
  | tileMemBytesPerPixel
  | launchOverheadNs
  | barrierOverheadNs
  | calibrationScaleBps
  deriving DecidableEq, BEq

/-- Complete list of all `29` `GpuProfileField` constructors. -/
def allGpuProfileFields : List GpuProfileField := [
  .computeUnits, .clockMhz, .waveWidth, .maxWavesPerCu, .regFileKbPerCu,
  .maxWorkgroupSramKbPerCu, .aluF32PerCuCycle, .aluF16PerCuCycle, .sfuPerCuCycle,
  .tex2dPerCuCycleX100, .tex3dPerCuCycleX100, .ropPixelsPerCycle, .l1KbPerCu, .l1LineBytes,
  .l1Ways, .l1LatencyCycles, .l2Kb, .l2LineBytes, .l2Ways, .l2BwMbps, .l2LatencyCycles,
  .dramBwMbps, .dramLatencyCycles, .tileWidth, .tileHeight, .tileMemBytesPerPixel,
  .launchOverheadNs, .barrierOverheadNs, .calibrationScaleBps
]

theorem allGpuProfileFields_complete : ∀ f : GpuProfileField, f ∈ allGpuProfileFields := by
  intro f; cases f <;> simp [allGpuProfileFields]

/-- Pure-Kernel integer representation of 100% of `tools/machines/*.json` + `max_workgroup_sram_kb_per_cu`.
    Units: MHz (`1 GHz = 1000`), KiB (`1 MiB = 1024`), MB/s (`1 GB/s = 1000`), ns (`1 us = 1000`),
    fixed-point `X100` (`0.25 = 25`, `16.0 = 1600`), basis points (`1.0 = 10000`). -/
structure FullGpuProfile where
  arch                   : GpuArchKind
  computeUnits           : Nat
  clockMhz               : Nat
  waveWidth              : Nat
  maxWavesPerCu          : Nat
  regFileKbPerCu         : Nat
  maxWorkgroupSramKbPerCu : Nat
  aluF32PerCuCycle       : Nat
  aluF16PerCuCycle       : Nat
  sfuPerCuCycle          : Nat
  tex2dPerCuCycleX100    : Nat
  tex3dPerCuCycleX100    : Nat
  ropPixelsPerCycle      : Nat
  l1KbPerCu              : Nat
  l1LineBytes            : Nat
  l1Ways                 : Nat
  l1LatencyCycles        : Nat
  l2Kb                   : Nat
  l2LineBytes            : Nat
  l2Ways                 : Nat
  l2BwMbps               : Nat
  l2LatencyCycles        : Nat
  dramBwMbps             : Nat
  dramLatencyCycles      : Nat
  tileWidth              : Nat
  tileHeight             : Nat
  tileMemBytesPerPixel   : Nat
  launchOverheadNs       : Nat
  barrierOverheadNs      : Nat
  calibrationScaleBps    : Nat
  deriving DecidableEq, BEq

/-- Structural validity check for `FullGpuProfile`:
    - Positive divisors & non-degenerate cache set counts (`lineBytes * ways <= cacheBytes`).
    - Tile dimensions & tile memory required positive strictly for `.tbdr` (allowing `0` for all 7 `.imr` GPUs).
    - Positive launch/barrier overheads and calibration scale. -/
def FullGpuProfile.valid (p : FullGpuProfile) : Bool :=
  decide (0 < p.computeUnits) &&
  decide (0 < p.clockMhz) &&
  (p.waveWidth == 16 || p.waveWidth == 32 || p.waveWidth == 64) &&
  decide (0 < p.maxWavesPerCu) &&
  decide (0 < p.regFileKbPerCu) &&
  decide (0 < p.maxWorkgroupSramKbPerCu) &&
  decide (0 < p.aluF32PerCuCycle) &&
  decide (0 < p.aluF16PerCuCycle) &&
  decide (0 < p.sfuPerCuCycle) &&
  decide (0 < p.tex2dPerCuCycleX100) &&
  decide (0 < p.tex3dPerCuCycleX100) &&
  decide (0 < p.ropPixelsPerCycle) &&
  decide (0 < p.l1KbPerCu) &&
  decide (0 < p.l1LineBytes) &&
  decide (0 < p.l1Ways) &&
  decide (p.l1LineBytes * p.l1Ways ≤ p.l1KbPerCu * 1024) &&
  decide (0 < p.l1LatencyCycles) &&
  decide (0 < p.l2Kb) &&
  decide (0 < p.l2LineBytes) &&
  decide (0 < p.l2Ways) &&
  decide (p.l2LineBytes * p.l2Ways ≤ p.l2Kb * 1024) &&
  decide (0 < p.l2BwMbps) &&
  decide (0 < p.l2LatencyCycles) &&
  decide (0 < p.dramBwMbps) &&
  decide (0 < p.dramLatencyCycles) &&
  (match p.arch with
   | .imr => true
   | .tbdr => decide (0 < p.tileWidth) && decide (0 < p.tileHeight) && decide (0 < p.tileMemBytesPerPixel)) &&
  decide (0 < p.launchOverheadNs) &&
  decide (0 < p.barrierOverheadNs) &&
  decide (0 < p.calibrationScaleBps)

/-- Perturbs a single `GpuProfileField` by an exact `2×` factor (or `32 ↔ 64` for `waveWidth`),
    matching Plan §6.2 #3 while preserving `FullGpuProfile.valid` on realistic GPU profiles. -/
def perturbProfileField (p : FullGpuProfile) (f : GpuProfileField) : FullGpuProfile :=
  match f with
  | .computeUnits            => { p with computeUnits := p.computeUnits * 2 }
  | .clockMhz                => { p with clockMhz := p.clockMhz * 2 }
  | .waveWidth               => { p with waveWidth := if p.waveWidth == 32 then 64 else 32 }
  | .maxWavesPerCu           => { p with maxWavesPerCu := max 1 (p.maxWavesPerCu / 2) }
  | .regFileKbPerCu          => { p with regFileKbPerCu := max 1 (p.regFileKbPerCu / 2) }
  | .maxWorkgroupSramKbPerCu => { p with maxWorkgroupSramKbPerCu := max 1 (p.maxWorkgroupSramKbPerCu / 2) }
  | .aluF32PerCuCycle        => { p with aluF32PerCuCycle := p.aluF32PerCuCycle * 2 }
  | .aluF16PerCuCycle        => { p with aluF16PerCuCycle := p.aluF16PerCuCycle * 2 }
  | .sfuPerCuCycle           => { p with sfuPerCuCycle := p.sfuPerCuCycle * 2 }
  | .tex2dPerCuCycleX100     => { p with tex2dPerCuCycleX100 := p.tex2dPerCuCycleX100 * 2 }
  | .tex3dPerCuCycleX100     => { p with tex3dPerCuCycleX100 := p.tex3dPerCuCycleX100 * 2 }
  | .ropPixelsPerCycle       => { p with ropPixelsPerCycle := p.ropPixelsPerCycle * 2 }
  | .l1KbPerCu               => { p with l1KbPerCu := max 1 (p.l1KbPerCu / 2) }
  | .l1LineBytes             => { p with l1LineBytes := p.l1LineBytes * 2 }
  | .l1Ways                  => { p with l1Ways := max 1 (p.l1Ways / 2) }
  | .l1LatencyCycles         => { p with l1LatencyCycles := p.l1LatencyCycles * 2 }
  | .l2Kb                    => { p with l2Kb := max 1 (p.l2Kb / 2) }
  | .l2LineBytes             => { p with l2LineBytes := p.l2LineBytes * 2 }
  | .l2Ways                  => { p with l2Ways := max 1 (p.l2Ways / 2) }
  | .l2BwMbps                => { p with l2BwMbps := max 1 (p.l2BwMbps / 2) }
  | .l2LatencyCycles         => { p with l2LatencyCycles := p.l2LatencyCycles * 2 }
  | .dramBwMbps              => { p with dramBwMbps := max 1 (p.dramBwMbps / 2) }
  | .dramLatencyCycles       => { p with dramLatencyCycles := p.dramLatencyCycles * 2 }
  | .tileWidth               => { p with tileWidth := p.tileWidth * 2 }
  | .tileHeight              => { p with tileHeight := p.tileHeight * 2 }
  | .tileMemBytesPerPixel    => { p with tileMemBytesPerPixel := max 1 (p.tileMemBytesPerPixel / 2) }
  | .launchOverheadNs        => { p with launchOverheadNs := p.launchOverheadNs * 2 }
  | .barrierOverheadNs       => { p with barrierOverheadNs := p.barrierOverheadNs * 2 }
  | .calibrationScaleBps     => { p with calibrationScaleBps := p.calibrationScaleBps * 2 }

-- ============================================================================
-- Section 2: Static Kernel Stats, Hardware-Independent Tile Trace & Calibration
-- ============================================================================

/-- Deterministic static WGSL pass resource summary extracted directly from `WgslModuleAst`
    (`EmitFluxVm.lean` `5` passes; zero hand-typed VGPR files). -/
structure KernelStaticStats where
  liveScalarRegs     : Nat
  workgroupSramBytes : Nat
  workgroupThreads   : Nat
  passCount          : Nat
  barrierCount       : Nat
  deriving DecidableEq, BEq

def KernelStaticStats.valid (s : KernelStaticStats) : Bool :=
  decide (0 < s.liveScalarRegs) &&
  decide (s.workgroupSramBytes ≤ 12288) &&
  (s.workgroupThreads == 32 || s.workgroupThreads == 64 ||
   s.workgroupThreads == 128 || s.workgroupThreads == 256) &&
  decide (0 < s.passCount)

/-- Stack-distance (Mattson reuse-distance) histogram bucket: `(distanceLines, accessCount)`. -/
structure ReuseBucket where
  distanceLines : Nat
  accessCount   : Nat
  deriving DecidableEq, BEq

/-- Hardware-independent contiguous `16x16` tile-cluster ray trace summary (shared across all 9 GPUs).
    Contains ZERO `sceneId` fields by construction! -/
structure TileTraceSummary where
  totalTiles           : Nat
  sampledTiles         : Nat
  totalPixels          : Nat
  needsRefineBps       : Nat              -- [0..10000] fraction of fine pixels needing refinement
  laneSteps            : List Nat         -- non-empty multiple-of-64 (`8x8` workgroups) step counts
  wcetStepsPerLane     : Nat              -- static worst-case step bound (`>= max laneSteps`)
  aluF32OpsPerStep     : Nat              -- decoded FluxV2 F32 ops per step
  aluF16OpsPerPixel    : Nat              -- half-precision shading ops per pixel
  sfuOpsPerStep        : Nat              -- transcendental / sqrt / rsqrt ops per step
  tex2dOpsPerPixel     : Nat              -- 2D texture lookups per pixel
  tex3dOpsPerStep      : Nat              -- 3D SDF/brick texture lookups per step
  ropPixels            : Nat              -- rasterized output pixels
  l1UniqueLinesPerWave : Nat              -- per-wave working-set footprint in cache lines
  reuseHist            : List ReuseBucket -- stack-distance reuse histogram `H(d)`
  dramBaseBytesPerPx   : Nat              -- mandatory cross-pass / G-buffer bytes per pixel
  tilePassBytesPerPx   : Nat              -- per-pixel intermediate attachment traffic (TBDR on-chip vs IMR DRAM)
  deriving DecidableEq, BEq

def maxNatList (xs : List Nat) : Nat :=
  xs.foldl max 0

def TileTraceSummary.valid (t : TileTraceSummary) : Bool :=
  decide (0 < t.totalTiles) &&
  decide (0 < t.sampledTiles) &&
  decide (t.sampledTiles ≤ t.totalTiles) &&
  decide (0 < t.totalPixels) &&
  decide (t.needsRefineBps ≤ 10000) &&
  decide (0 < t.laneSteps.length) &&
  decide (t.laneSteps.length % 64 == 0) &&
  decide (maxNatList t.laneSteps ≤ t.wcetStepsPerLane)

/-- Minimal physical VM-loop calibration parameters fitted exclusively from the `10` synthetic
    orthogonal `.wreel` basis micro-tapes (`0` per-scene parameters), tightly bounded to `[0.25x, 4.0x]`. -/
structure CalibParams where
  vmLoopCpiBps     : Nat -- [2500..40000], 10000 = 1.0x CPI
  regPackFactorBps : Nat -- [2500..40000], 10000 = 1.0x live-scalar-to-VGPR packing
  launchScaleBps   : Nat -- [2500..40000], 10000 = 1.0x launch overhead
  barrierScaleBps  : Nat -- [2500..40000], 10000 = 1.0x barrier overhead
  deriving DecidableEq, BEq

def calibInPhysicalRange (x : Nat) : Bool :=
  decide (2500 ≤ x) && decide (x ≤ 40000)

def CalibParams.valid (c : CalibParams) : Bool :=
  calibInPhysicalRange c.vmLoopCpiBps &&
  calibInPhysicalRange c.regPackFactorBps &&
  calibInPhysicalRange c.launchScaleBps &&
  calibInPhysicalRange c.barrierScaleBps

/-- Closed enumeration of all `4` `CalibParams` fields (`0` wildcards). -/
inductive CalibField where
  | vmLoopCpiBps
  | regPackFactorBps
  | launchScaleBps
  | barrierScaleBps
  deriving DecidableEq, BEq

def perturbCalibField (c : CalibParams) (cf : CalibField) : CalibParams :=
  match cf with
  | .vmLoopCpiBps     => { c with vmLoopCpiBps := c.vmLoopCpiBps * 2 }
  | .regPackFactorBps => { c with regPackFactorBps := c.regPackFactorBps * 2 }
  | .launchScaleBps   => { c with launchScaleBps := c.launchScaleBps * 2 }
  | .barrierScaleBps  => { c with barrierScaleBps := c.barrierScaleBps * 2 }

/-- Closed enumeration of all `4` static demand fields in `KernelStaticStats` (`0` wildcards). -/
inductive KernelDemandField where
  | liveScalarRegs
  | workgroupSramBytes
  | passCount
  | barrierCount
  deriving DecidableEq, BEq

def perturbKernelDemandField (k : KernelStaticStats) (kf : KernelDemandField) : KernelStaticStats :=
  match kf with
  | .liveScalarRegs     => { k with liveScalarRegs := k.liveScalarRegs * 2 }
  | .workgroupSramBytes => { k with workgroupSramBytes := k.workgroupSramBytes * 2 }
  | .passCount          => { k with passCount := k.passCount * 2 }
  | .barrierCount       => { k with barrierCount := k.barrierCount * 2 }

-- ============================================================================
-- Section 3: Reference Profile (`m4_air` @ `640x360`, 64-lane `8x8` WG)
-- ============================================================================

def refProfile : FullGpuProfile := {
  arch := .tbdr
  computeUnits := 10
  clockMhz := 1400
  waveWidth := 32
  maxWavesPerCu := 48
  regFileKbPerCu := 256
  maxWorkgroupSramKbPerCu := 32
  aluF32PerCuCycle := 128
  aluF16PerCuCycle := 256
  sfuPerCuCycle := 32
  tex2dPerCuCycleX100 := 1600
  tex3dPerCuCycleX100 := 800
  ropPixelsPerCycle := 32
  l1KbPerCu := 32
  l1LineBytes := 64
  l1Ways := 4
  l1LatencyCycles := 20
  l2Kb := 24576
  l2LineBytes := 128
  l2Ways := 16
  l2BwMbps := 600000
  l2LatencyCycles := 85
  dramBwMbps := 120000
  dramLatencyCycles := 140
  tileWidth := 32
  tileHeight := 32
  tileMemBytesPerPixel := 32
  launchOverheadNs := 2500
  barrierOverheadNs := 1000
  calibrationScaleBps := 10000
}

theorem perturbProfileField_refProfile_valid :
    ∀ f : GpuProfileField, (perturbProfileField refProfile f).valid = true := by
  intro f; cases f <;> decide

def refCalib : CalibParams := {
  vmLoopCpiBps := 10000
  regPackFactorBps := 10000
  launchScaleBps := 10000
  barrierScaleBps := 10000
}

theorem perturbCalibField_refCalib_valid :
    ∀ cf : CalibField, (perturbCalibField refCalib cf).valid = true := by
  intro cf; cases cf <;> decide

def refKernel : KernelStaticStats := {
  liveScalarRegs := 36
  workgroupSramBytes := 4096
  workgroupThreads := 64
  passCount := 5
  barrierCount := 4
}

/-- Concrete `8x8` (64-lane) reference tile trace at `640x360` (`900` `16x16` tiles, `16` sampled). -/
def refTrace : TileTraceSummary := {
  totalTiles := 900
  sampledTiles := 16
  totalPixels := 230400
  needsRefineBps := 7500
  laneSteps := List.replicate 32 8 ++ List.replicate 32 20
  wcetStepsPerLane := 32
  aluF32OpsPerStep := 24
  aluF16OpsPerPixel := 16
  sfuOpsPerStep := 2
  tex2dOpsPerPixel := 2
  tex3dOpsPerStep := 1
  ropPixels := 230400
  l1UniqueLinesPerWave := 64
  reuseHist := [{ distanceLines := 32, accessCount := 1000 }]
  dramBaseBytesPerPx := 32
  tilePassBytesPerPx := 32
}

/-- Concrete uniform 64-lane `8x8` trace (`16` steps/lane, mean = `16`, zero divergence). -/
def uniformWaveTrace : TileTraceSummary := {
  refTrace with
  laneSteps := List.replicate 64 16
  wcetStepsPerLane := 32
  needsRefineBps := 10000
  aluF32OpsPerStep := 128
  aluF16OpsPerPixel := 0
  sfuOpsPerStep := 0
  tex2dOpsPerPixel := 0
  tex3dOpsPerStep := 0
  dramBaseBytesPerPx := 0
  tilePassBytesPerPx := 0
  reuseHist := []
}

/-- Concrete split-half 64-lane `8x8` trace (`32` lanes = `1` step, `32` lanes = `31` steps;
    identical mean = `16` steps/lane; `0` divergence at `waveWidth = 32`, `1.94×` lockstep penalty at `waveWidth = 64`). -/
def splitHalfWaveTrace : TileTraceSummary := {
  uniformWaveTrace with
  laneSteps := List.replicate 32 1 ++ List.replicate 32 31
  wcetStepsPerLane := 32
}

-- ============================================================================
-- Section 4: Monotonicity Orders, Realistic Regime & Verified Simulator Contract
-- ============================================================================

/-- Production `wrela-sim` v2 implementation interface (pure deterministic nanosecond predictions). -/
structure GpuSimImpl where
  predictFrameExpectedNs : FullGpuProfile → CalibParams → KernelStaticStats → TileTraceSummary → Nat
  predictFrameWcetNs     : FullGpuProfile → CalibParams → KernelStaticStats → TileTraceSummary → Nat

/-- Relative shift check: `|a - b| >= 5%` of `a` (`|a - b| * 20 >= a ∧ a > 0`). -/
def shiftedAtLeast5Pct (baseVal perturbedVal : Nat) : Prop :=
  0 < baseVal ∧ (if baseVal ≤ perturbedVal then perturbedVal - baseVal else baseVal - perturbedVal) * 20 ≥ baseVal

/-- Strict increase by at least 5%: `b > a` and `(b - a) * 20 >= a ∧ a > 0`. -/
def increasedAtLeast5Pct (baseVal largerVal : Nat) : Prop :=
  0 < baseVal ∧ baseVal < largerVal ∧ (largerVal - baseVal) * 20 ≥ baseVal

/-- Elementwise `≤` on equal-length lists of `Nat` (`0` external deps). -/
def listNatLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: xs, b :: ys => decide (a ≤ b) && listNatLe xs ys
  | _, _ => false

/-- Monotone stack-distance histogram dominance: appending buckets or increasing `distanceLines`
    or `accessCount` can only increase cache miss/latency demand (closes `reuseHist` covert channel!). -/
def reuseHistLe : List ReuseBucket → List ReuseBucket → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
    decide (a.distanceLines ≤ b.distanceLines) &&
    decide (a.accessCount ≤ b.accessCount) &&
    reuseHistLe xs ys

/-- Workload dominance relation: `t2` has `>=` demand on every dynamic compute, step, pixel,
    L1 footprint, reuse-histogram, and byte axis. -/
def traceWorkloadLe (t1 t2 : TileTraceSummary) : Prop :=
  t1.totalTiles = t2.totalTiles ∧
  t1.sampledTiles = t2.sampledTiles ∧
  t1.totalPixels ≤ t2.totalPixels ∧
  t1.needsRefineBps ≤ t2.needsRefineBps ∧
  listNatLe t1.laneSteps t2.laneSteps = true ∧
  t1.wcetStepsPerLane ≤ t2.wcetStepsPerLane ∧
  t1.aluF32OpsPerStep ≤ t2.aluF32OpsPerStep ∧
  t1.aluF16OpsPerPixel ≤ t2.aluF16OpsPerPixel ∧
  t1.sfuOpsPerStep ≤ t2.sfuOpsPerStep ∧
  t1.tex2dOpsPerPixel ≤ t2.tex2dOpsPerPixel ∧
  t1.tex3dOpsPerStep ≤ t2.tex3dOpsPerStep ∧
  t1.ropPixels ≤ t2.ropPixels ∧
  t1.l1UniqueLinesPerWave ≤ t2.l1UniqueLinesPerWave ∧
  reuseHistLe t1.reuseHist t2.reuseHist = true ∧
  t1.dramBaseBytesPerPx ≤ t2.dramBaseBytesPerPx ∧
  t1.tilePassBytesPerPx ≤ t2.tilePassBytesPerPx

/-- Static kernel demand dominance: more registers, SRAM, passes, or barriers can only maintain
    or increase predicted frame time. -/
def kernelDemandLe (k1 k2 : KernelStaticStats) : Prop :=
  k1.liveScalarRegs ≤ k2.liveScalarRegs ∧
  k1.workgroupSramBytes ≤ k2.workgroupSramBytes ∧
  k1.workgroupThreads = k2.workgroupThreads ∧
  k1.passCount ≤ k2.passCount ∧
  k1.barrierCount ≤ k2.barrierCount

/-- Calibration scaling dominance: higher CPI, register packing, launch, or barrier multipliers
    can only maintain or increase predicted frame time. -/
def calibDemandLe (c1 c2 : CalibParams) : Prop :=
  c1.vmLoopCpiBps ≤ c2.vmLoopCpiBps ∧
  c1.regPackFactorBps ≤ c2.regPackFactorBps ∧
  c1.launchScaleBps ≤ c2.launchScaleBps ∧
  c1.barrierScaleBps ≤ c2.barrierScaleBps

/-- Signed hardware capacity dominance (`p2` is strictly-or-equal faster than `p1` across all
    `24` directional profile fields; `6` structural layout fields held equal):
    - Compute, bandwidth, occupancy, cache size/ways, and tile capacity: `p1.x ≤ p2.x`.
    - Latencies, overheads, and calibration scale: `p2.x ≤ p1.x`. -/
def profileCapacityLe (p1 p2 : FullGpuProfile) : Prop :=
  p1.arch = p2.arch ∧
  p1.computeUnits ≤ p2.computeUnits ∧
  p1.clockMhz ≤ p2.clockMhz ∧
  p1.waveWidth = p2.waveWidth ∧
  p1.maxWavesPerCu ≤ p2.maxWavesPerCu ∧
  p1.regFileKbPerCu ≤ p2.regFileKbPerCu ∧
  p1.maxWorkgroupSramKbPerCu ≤ p2.maxWorkgroupSramKbPerCu ∧
  p1.aluF32PerCuCycle ≤ p2.aluF32PerCuCycle ∧
  p1.aluF16PerCuCycle ≤ p2.aluF16PerCuCycle ∧
  p1.sfuPerCuCycle ≤ p2.sfuPerCuCycle ∧
  p1.tex2dPerCuCycleX100 ≤ p2.tex2dPerCuCycleX100 ∧
  p1.tex3dPerCuCycleX100 ≤ p2.tex3dPerCuCycleX100 ∧
  p1.ropPixelsPerCycle ≤ p2.ropPixelsPerCycle ∧
  p1.l1KbPerCu ≤ p2.l1KbPerCu ∧
  p1.l1LineBytes = p2.l1LineBytes ∧
  p1.l1Ways ≤ p2.l1Ways ∧
  p2.l1LatencyCycles ≤ p1.l1LatencyCycles ∧
  p1.l2Kb ≤ p2.l2Kb ∧
  p1.l2LineBytes = p2.l2LineBytes ∧
  p1.l2Ways ≤ p2.l2Ways ∧
  p1.l2BwMbps ≤ p2.l2BwMbps ∧
  p2.l2LatencyCycles ≤ p1.l2LatencyCycles ∧
  p1.dramBwMbps ≤ p2.dramBwMbps ∧
  p2.dramLatencyCycles ≤ p1.dramLatencyCycles ∧
  p1.tileWidth = p2.tileWidth ∧
  p1.tileHeight = p2.tileHeight ∧
  p1.tileMemBytesPerPixel ≤ p2.tileMemBytesPerPixel ∧
  p2.launchOverheadNs ≤ p1.launchOverheadNs ∧
  p2.barrierOverheadNs ≤ p1.barrierOverheadNs ∧
  p2.calibrationScaleBps ≤ p1.calibrationScaleBps

/-- Checks all reuse-histogram buckets stay within realistic physical cache & access bounds. -/
def reuseHistInBounds : List ReuseBucket → Bool
  | [] => true
  | b :: rest =>
    decide (b.distanceLines ≤ 524288) &&
    decide (b.accessCount ≤ 10000000) &&
    reuseHistInBounds rest

/-- Pins `(k, t)` to real `640x360`, `8x8` workgroup (`64` threads, `64` lanes) production shader
    ranges so elasticity proofs CANNOT cheat with sentinel thresholds (`10^9` ops, `workgroupThreads = 999999`,
    or magic `reuseHist` tags). -/
def isRealisticRegime (k : KernelStaticStats) (t : TileTraceSummary) : Prop :=
  k.workgroupThreads = 64 ∧
  k.liveScalarRegs ≤ 512 ∧
  k.passCount ≤ 32 ∧
  k.barrierCount ≤ 64 ∧
  t.totalTiles = refTrace.totalTiles ∧
  t.sampledTiles = refTrace.sampledTiles ∧
  t.totalPixels = refTrace.totalPixels ∧
  t.laneSteps.length = 64 ∧
  t.wcetStepsPerLane ≤ 512 ∧
  t.aluF32OpsPerStep ≤ 4096 ∧
  t.aluF16OpsPerPixel ≤ 4096 ∧
  t.sfuOpsPerStep ≤ 512 ∧
  t.tex2dOpsPerPixel ≤ 256 ∧
  t.tex3dOpsPerStep ≤ 256 ∧
  t.ropPixels ≤ t.totalPixels * 8 ∧
  t.l1UniqueLinesPerWave ≤ 4096 ∧
  t.dramBaseBytesPerPx ≤ 1024 ∧
  t.tilePassBytesPerPx ≤ 512 ∧
  t.reuseHist.length ≤ 16 ∧
  reuseHistInBounds t.reuseHist = true

/-- Scene-ID invariance contract for any scene-tagged wrapper: two calls with identical
    `(profile, calib, stats, trace)` MUST return identical nanosecond predictions regardless
    of `sceneId1 ≠ sceneId2`. -/
def sceneIdInvariant
    (fn : Nat → FullGpuProfile → CalibParams → KernelStaticStats → TileTraceSummary → Nat) : Prop :=
  ∀ s1 s2 p c k t, fn s1 p c k t = fn s2 p c k t

/-- Complete Pure-Kernel soundness proof contract for `wrela-sim` v2 (`GpuSimImpl`). -/
structure VerifiedGpuSim (impl : GpuSimImpl) : Prop where
  -- 1. WCET safety, independence, uniform-max tightness, and genuine `wcetStepsPerLane` sensitivity
  wcet_ge_expected :
    ∀ p c k t, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      impl.predictFrameExpectedNs p c k t ≤ impl.predictFrameWcetNs p c k t
  expected_indep_of_wcet_steps :
    ∀ p c k t w, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      maxNatList t.laneSteps ≤ w →
      impl.predictFrameExpectedNs p c k { t with wcetStepsPerLane := w } =
      impl.predictFrameExpectedNs p c k t
  wcet_matches_expected_at_uniform_max :
    ∀ p c k t, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      t.needsRefineBps = 10000 →
      (∀ s ∈ t.laneSteps, s = t.wcetStepsPerLane) →
      impl.predictFrameWcetNs p c k t = impl.predictFrameExpectedNs p c k t
  wcet_steps_elastic :
    increasedAtLeast5Pct
      (impl.predictFrameWcetNs refProfile refCalib refKernel refTrace)
      (impl.predictFrameWcetNs refProfile refCalib refKernel
        { refTrace with wcetStepsPerLane := refTrace.wcetStepsPerLane * 2 })
  -- 2. Full monotonicity for BOTH Expected and WCET across workload, kernel, calibration, and hardware
  mono_ops_expected :
    ∀ p c k t1 t2, p.valid = true → c.valid = true → k.valid = true →
      t1.valid = true → t2.valid = true → traceWorkloadLe t1 t2 →
      impl.predictFrameExpectedNs p c k t1 ≤ impl.predictFrameExpectedNs p c k t2
  mono_ops_wcet :
    ∀ p c k t1 t2, p.valid = true → c.valid = true → k.valid = true →
      t1.valid = true → t2.valid = true → traceWorkloadLe t1 t2 →
      impl.predictFrameWcetNs p c k t1 ≤ impl.predictFrameWcetNs p c k t2
  mono_kernel_expected :
    ∀ p c k1 k2 t, p.valid = true → c.valid = true → k1.valid = true → k2.valid = true →
      t.valid = true → kernelDemandLe k1 k2 →
      impl.predictFrameExpectedNs p c k1 t ≤ impl.predictFrameExpectedNs p c k2 t
  mono_kernel_wcet :
    ∀ p c k1 k2 t, p.valid = true → c.valid = true → k1.valid = true → k2.valid = true →
      t.valid = true → kernelDemandLe k1 k2 →
      impl.predictFrameWcetNs p c k1 t ≤ impl.predictFrameWcetNs p c k2 t
  mono_calib_expected :
    ∀ p c1 c2 k t, p.valid = true → c1.valid = true → c2.valid = true → k.valid = true →
      t.valid = true → calibDemandLe c1 c2 →
      impl.predictFrameExpectedNs p c1 k t ≤ impl.predictFrameExpectedNs p c2 k t
  mono_calib_wcet :
    ∀ p c1 c2 k t, p.valid = true → c1.valid = true → c2.valid = true → k.valid = true →
      t.valid = true → calibDemandLe c1 c2 →
      impl.predictFrameWcetNs p c1 k t ≤ impl.predictFrameWcetNs p c2 k t
  anti_mono_hw_expected :
    ∀ p1 p2 c k t, p1.valid = true → p2.valid = true → c.valid = true → k.valid = true →
      t.valid = true → profileCapacityLe p1 p2 →
      impl.predictFrameExpectedNs p2 c k t ≤ impl.predictFrameExpectedNs p1 c k t
  anti_mono_hw_wcet :
    ∀ p1 p2 c k t, p1.valid = true → p2.valid = true → c.valid = true → k.valid = true →
      t.valid = true → profileCapacityLe p1 p2 →
      impl.predictFrameWcetNs p2 c k t ≤ impl.predictFrameWcetNs p1 c k t
  -- 3. Exhaustive 29/29 field elasticity inside realistic `640x360` / `8x8` regime at `(refProfile, refCalib)`
  all_fields_elastic :
    ∀ f : GpuProfileField,
      ∃ k t,
        k.valid = true ∧ t.valid = true ∧ isRealisticRegime k t ∧
        shiftedAtLeast5Pct
          (impl.predictFrameExpectedNs refProfile refCalib k t)
          (impl.predictFrameExpectedNs (perturbProfileField refProfile f) refCalib k t)
  -- 4. Concrete baseline, SIMT wave divergence, occupancy, cache H(d), and TBDR/IMR physical couplings
  simt_wave_divergence :
    impl.predictFrameExpectedNs refProfile refCalib refKernel splitHalfWaveTrace =
      impl.predictFrameExpectedNs refProfile refCalib refKernel uniformWaveTrace ∧
    increasedAtLeast5Pct
      (impl.predictFrameExpectedNs { refProfile with waveWidth := 64 } refCalib refKernel uniformWaveTrace)
      (impl.predictFrameExpectedNs { refProfile with waveWidth := 64 } refCalib refKernel splitHalfWaveTrace)
  sram_occupancy_decoupled :
    ∀ p c k t sramKb, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      0 < sramKb → k.workgroupSramBytes = 0 →
      impl.predictFrameExpectedNs { p with maxWorkgroupSramKbPerCu := sramKb } c k t =
      impl.predictFrameExpectedNs p c k t
  imr_ignores_tile_params :
    ∀ p c k t tw th tm, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      p.arch = .imr →
      impl.predictFrameExpectedNs { p with tileWidth := tw, tileHeight := th, tileMemBytesPerPixel := tm } c k t =
      impl.predictFrameExpectedNs p c k t
  tbdr_zero_tile_traffic_ignores_tile_mem :
    ∀ p c k t tm, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      p.arch = .tbdr → 0 < tm → t.tilePassBytesPerPx = 0 →
      impl.predictFrameExpectedNs { p with tileMemBytesPerPixel := tm } c k t =
      impl.predictFrameExpectedNs p c k t
  barrier_overhead_decoupled :
    ∀ p c k t bNs bScale, p.valid = true → c.valid = true → k.valid = true → t.valid = true →
      0 < bNs → calibInPhysicalRange bScale = true → k.barrierCount = 0 →
      impl.predictFrameExpectedNs { p with barrierOverheadNs := bNs } { c with barrierScaleBps := bScale } k t =
      impl.predictFrameExpectedNs p c k t
  cache_reuse_tier_elastic :
    ∃ (k : KernelStaticStats) (t : TileTraceSummary) (dLo dHi cnt : Nat),
      let tLo : TileTraceSummary := { t with reuseHist := [{ distanceLines := dLo, accessCount := cnt }] }
      let tHi : TileTraceSummary := { t with reuseHist := [{ distanceLines := dHi, accessCount := cnt }] }
      k.valid = true ∧ tLo.valid = true ∧ tHi.valid = true ∧
      isRealisticRegime k tLo ∧ isRealisticRegime k tHi ∧
      dLo < dHi ∧
      increasedAtLeast5Pct
        (impl.predictFrameExpectedNs refProfile refCalib k tLo)
        (impl.predictFrameExpectedNs refProfile refCalib k tHi)
  needs_refine_elastic :
    ∃ (k : KernelStaticStats) (t : TileTraceSummary),
      let tLo : TileTraceSummary := { t with needsRefineBps := 2500 }
      let tHi : TileTraceSummary := { t with needsRefineBps := 10000 }
      k.valid = true ∧ tLo.valid = true ∧ tHi.valid = true ∧
      isRealisticRegime k tLo ∧ isRealisticRegime k tHi ∧
      increasedAtLeast5Pct
        (impl.predictFrameExpectedNs refProfile refCalib k tLo)
        (impl.predictFrameExpectedNs refProfile refCalib k tHi)
  all_calib_fields_elastic :
    ∀ cf : CalibField,
      ∃ (k : KernelStaticStats) (t : TileTraceSummary), k.valid = true ∧ t.valid = true ∧ isRealisticRegime k t ∧
        increasedAtLeast5Pct
          (impl.predictFrameExpectedNs refProfile refCalib k t)
          (impl.predictFrameExpectedNs refProfile (perturbCalibField refCalib cf) k t)
  all_kernel_fields_elastic :
    ∀ kf : KernelDemandField,
      ∃ (k : KernelStaticStats) (t : TileTraceSummary),
        let kHi : KernelStaticStats := perturbKernelDemandField k kf
        k.valid = true ∧ kHi.valid = true ∧ t.valid = true ∧
        isRealisticRegime k t ∧ isRealisticRegime kHi t ∧
        increasedAtLeast5Pct
          (impl.predictFrameExpectedNs refProfile refCalib k t)
          (impl.predictFrameExpectedNs refProfile refCalib kHi t)
  baseline_workload_elastic :
    increasedAtLeast5Pct
      (impl.predictFrameExpectedNs refProfile refCalib refKernel refTrace)
      (impl.predictFrameExpectedNs refProfile refCalib refKernel
        { refTrace with aluF32OpsPerStep := refTrace.aluF32OpsPerStep * 4 })
  baseline_calib_elastic :
    increasedAtLeast5Pct
      (impl.predictFrameExpectedNs refProfile refCalib refKernel refTrace)
      (impl.predictFrameExpectedNs refProfile
        { refCalib with vmLoopCpiBps := 20000 }
        refKernel refTrace)
  arch_distinguishes_tbdr_imr :
    ∃ k t,
      k.valid = true ∧ t.valid = true ∧ isRealisticRegime k t ∧
      t.tilePassBytesPerPx ≤ refProfile.tileMemBytesPerPixel ∧
      increasedAtLeast5Pct
        (impl.predictFrameExpectedNs refProfile refCalib k t)
        (impl.predictFrameExpectedNs { refProfile with arch := .imr } refCalib k t)

-- ============================================================================
-- Section 5: Four Required Pure-Kernel Negative Witnesses
-- ============================================================================

/-- **Negative Witness #1 (`witness_reject_sim_unused_arch_field`):**
    Any simulator whose prediction fails `shiftedAtLeast5Pct` under `2×` perturbation of ANY
    `GpuProfileField` `f` inside `isRealisticRegime` CANNOT satisfy `VerifiedGpuSim`. -/
theorem witness_reject_sim_unused_arch_field (impl : GpuSimImpl) (f : GpuProfileField)
    (hSmallShift : ∀ k t, k.valid = true → t.valid = true → isRealisticRegime k t →
      ¬ shiftedAtLeast5Pct
          (impl.predictFrameExpectedNs refProfile refCalib k t)
          (impl.predictFrameExpectedNs (perturbProfileField refProfile f) refCalib k t)) :
    ¬ VerifiedGpuSim impl := by
  intro hv
  rcases hv.all_fields_elastic f with ⟨k, t, hk, ht, hReg, hShift⟩
  exact hSmallShift k t hk ht hReg hShift

/-- **Negative Witness #2 (`witness_reject_sim_non_monotonic`):**
    A buggy simulator whose predicted time DECREASES when `aluF32OpsPerStep` increases
    CANNOT satisfy `VerifiedGpuSim`. -/
theorem witness_reject_sim_non_monotonic :
    let badImpl : GpuSimImpl := {
      predictFrameExpectedNs := fun _ _ _ t => if t.aluF32OpsPerStep ≤ 24 then 500000 else 100000
      predictFrameWcetNs     := fun _ _ _ _ => 900000
    }
    ¬ VerifiedGpuSim badImpl := by
  intro badImpl hv
  let t2 : TileTraceSummary := { refTrace with aluF32OpsPerStep := 64 }
  have hLe : traceWorkloadLe refTrace t2 := by
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, by decide, Nat.le_refl _, by decide, Nat.le_refl _,
            Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by decide,
            Nat.le_refl _, Nat.le_refl _⟩
  have hMono := hv.mono_ops_expected refProfile refCalib refKernel refTrace t2
    (by decide) (by decide) (by decide) (by decide) (by decide) hLe
  dsimp only [badImpl, refTrace, t2] at hMono
  simp at hMono

/-- **Negative Witness #3 (`witness_reject_sim_wcet_below_expected`):**
    A simulator whose `predictFrameWcetNs` drops below `predictFrameExpectedNs`
    CANNOT satisfy `VerifiedGpuSim`. -/
theorem witness_reject_sim_wcet_below_expected :
    let badImpl : GpuSimImpl := {
      predictFrameExpectedNs := fun _ _ _ _ => 500000
      predictFrameWcetNs     := fun _ _ _ _ => 250000
    }
    ¬ VerifiedGpuSim badImpl := by
  intro badImpl hv
  have hWcet := hv.wcet_ge_expected refProfile refCalib refKernel refTrace
    (by decide) (by decide) (by decide) (by decide)
  dsimp only [badImpl] at hWcet
  omega

/-- **Negative Witness #4 (`witness_reject_sim_scene_id_cheat`):**
    A cheating scene-tagged simulator that alters predictions for `sceneId == 22` given identical
    `(profile, calib, stats, trace)` violates `sceneIdInvariant`. -/
theorem witness_reject_sim_scene_id_cheat :
    let cheatSim : Nat → FullGpuProfile → CalibParams → KernelStaticStats → TileTraceSummary → Nat :=
      fun sid _ _ _ _ => if sid == 22 then 620000 else 380000
    ¬ sceneIdInvariant cheatSim := by
  intro cheatSim hInv
  have hEq := hInv 21 22 refProfile refCalib refKernel refTrace
  dsimp only [cheatSim] at hEq
  simp at hEq

end Wrela.Spec.Epoch3.GpuSim
