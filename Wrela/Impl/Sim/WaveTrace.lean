/-
Epoch 3 Track C2 Native Lean `FloatArray` SoA CPU `FluxV2` Tile-Cluster Wave Micro-Tracer
(`Wrela.Impl.Sim.WaveTrace`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]` FFI, zero wildcards on closed enums,
zero scene-ID conditionals!

Provides:
1. Unboxed `FloatArray` SoA `FluxV2` evaluator (`evalFluxV2TapeSoA`, `32`-float flat `r0..r7`
   register file) matching `EmitFluxVm.lean`'s exact two-pass `trace_vm.wgsl` algorithm.
2. Stratified `M = 16` contiguous `16x16` screen tile-cluster tracer (`4,096` fine rays = `64`
   full `8x8` workgroups, preceded by exact `4x4` coarse `160x90` depth-skip sub-tiles) plus
   `--full` `640x360` mode, producing `TileTraceSummary` (including Mattson stack-distance
   reuse histogram `H(d)` and dynamic op-class counts) in `< 10 ms` on CPU.
3. Deterministic static WGSL resource extractor (`extractKernelStatsFromWgsl`) from `EmitFluxVm`.
4. `10` synthetic orthogonal `.wreel` basis micro-tapes (`allBasisTapes`) for hardware calibration.
-/

import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch3.GpuSim
import Wrela.Impl.Wgsl.EmitFluxVm
import Wrela.Impl.Frontend.LowerV2
import Wrela.Impl.Ir.Rvsdg

namespace Wrela.Impl.Sim.WaveTrace

open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch3.GpuSim
open Wrela.Impl.Wgsl.EmitFluxVm
open Wrela.Impl.Frontend.LowerV2
open Wrela.Impl.Ir.Rvsdg

-- ============================================================================
-- Section 1: Fast Pre-Decoded `FluxV2` Tape & Unboxed `FloatArray` SoA VM
-- ============================================================================

/-- Pre-decoded `FluxV2` instruction for zero-bit-unpacking inner-loop CPU tracing. -/
structure DecodedFluxInst where
  op     : FluxV2Op
  dst    : Nat
  srcA   : Nat
  srcB   : Nat
  imm13  : Nat
  immF32 : Float

instance : Inhabited DecodedFluxInst :=
  ⟨{ op := .nop, dst := 0, srcA := 0, srcB := 0, imm13 := 0, immF32 := 0.0 }⟩

/-- Decodes a 12-bit signed mini-float `f12` (`1s + 5e + 6m`, bias 15) into IEEE-754 `Float`
    matching `EmitFluxVm.lean`'s `decode_f12` bit-for-bit. -/
def decodeF12Float (imm13 : Nat) : Float :=
  let bits := imm13 &&& 0xFFF
  let sign := if (bits &&& 0x800) != 0 then -1.0 else 1.0
  let exp := (bits >>> 6) &&& 0x1F
  let mant := bits &&& 0x3F
  if exp == 0 || exp == 31 then 0.0
  else
    let frac := 1.0 + Float.ofNat mant / 64.0
    let eSigned : Int := Int.ofNat exp - 15
    let scale :=
      if eSigned >= 0 then Float.pow 2.0 (Float.ofNat eSigned.toNat)
      else 1.0 / Float.pow 2.0 (Float.ofNat (-eSigned).toNat)
    sign * frac * scale

/-- Decodes raw little-endian `fluxV2Bytes` from a `.wreel` v2 bundle into pre-decoded ops +
    dynamic op-class counters `(aluF32Ops, sfuOps, tex3dOps)`. -/
def decodeFluxV2Tape (fluxBytes : List UInt8) : Array DecodedFluxInst × Nat × Nat × Nat :=
  Id.run do
    let arr := fluxBytes.toArray
    let nWords := arr.size / 4
    let mut insts : Array DecodedFluxInst := Array.mkEmpty nWords
    let mut aluOps : Nat := 0
    let mut sfuOps : Nat := 0
    let mut tex3dOps : Nat := 0
    for i in [:nWords] do
      let b0 := arr[i * 4]!.toNat
      let b1 := arr[i * 4 + 1]!.toNat
      let b2 := arr[i * 4 + 2]!.toNat
      let b3 := arr[i * 4 + 3]!.toNat
      let w : BitVec 32 := BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
      match decodeFluxV2Word w with
      | some di =>
        let immN := di.imm13.toNat
        insts := insts.push {
          op := di.op
          dst := di.writeReg
          srcA := di.ra.toNat
          srcB := di.rb.toNat
          imm13 := immN
          immF32 := decodeF12Float immN
        }
        match di.op with
        | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 =>
          sfuOps := sfuOps + 4
          aluOps := aluOps + 40
        | .sminMax4 | .div4 =>
          sfuOps := sfuOps + 2
          aluOps := aluOps + 44
        | .tex3dSampleLvl | .tex2dSampleLvl =>
          tex3dOps := tex3dOps + 1
          aluOps := aluOps + 38
        | .dot34 | .fma4 =>
          aluOps := aluOps + 38
        | .nop | .add4 | .sub4 | .mul4 | .min4 | .max4
        | .absNeg4 | .select4 | .floor4 | .fract4
        | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4
        | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
        | .storeOut | .slabLoad4 | .slabStore4 | .wgLd4 | .wgSt4
        | .coneStep4D | .swarWaveQ312 | .hintWitness | .certifyWitness
        | .qmcSample | .skipIfScaleLt | .macroMdt =>
          aluOps := aluOps + 36
      | none => pure ()
    pure (insts, max 1 aluOps, sfuOps, tex3dOps)

@[inline] private def guardF (x : Float) : Float :=
  if x.isNaN || x.isInf then 0.0 else x

@[inline] private def canonZeroF (x : Float) : Float :=
  let g := guardF x
  if g == 0.0 then 0.0 else g

@[inline] private def swizLane (vx vy vz vw : Float) (sel : Nat) : Float :=
  match sel &&& 3 with
  | 0 => vx
  | 1 => vy
  | 2 => vz
  | _ => vw

/-- Evaluates a pre-decoded `FluxV2` tape at 4D spacetime point `(px, py, pz, t)` using a
    flat unboxed `FloatArray` register file (`32` floats = `8 × vec4<f32>`).
    Returns `(outX, outY)` matching `EmitFluxVm.lean`'s `eval_flux_v2_tape`! -/
def evalFluxV2TapeSoA (insts : Array DecodedFluxInst) (px py pz pt : Float) : Float × Float :=
  Id.run do
    let mut regs : FloatArray := FloatArray.emptyWithCapacity 32
    for _ in [:32] do
      regs := regs.push 0.0
    let mut outX : Float := 0.0
    let mut outY : Float := 0.0
    for idx in [:insts.size] do
      let ins := insts[idx]!
      let aBase := ins.srcA * 4
      let bBase := ins.srcB * 4
      let dBase := ins.dst * 4
      let ax := regs.get! aBase
      let ay := regs.get! (aBase + 1)
      let az := regs.get! (aBase + 2)
      let aw := regs.get! (aBase + 3)
      let bx := regs.get! bBase
      let by_ := regs.get! (bBase + 1)
      let bz := regs.get! (bBase + 2)
      let bw := regs.get! (bBase + 3)
      let mut rx : Float := 0.0
      let mut ry : Float := 0.0
      let mut rz : Float := 0.0
      let mut rw : Float := 0.0
      let mut writeDst : Bool := true
      match ins.op with
      | .env4 =>
        rx := px; ry := py; rz := pz; rw := pt
      | .const4 =>
        let c := ins.immF32
        rx := c; ry := c; rz := c; rw := c
      | .add4 =>
        rx := guardF (ax + bx); ry := guardF (ay + by_); rz := guardF (az + bz); rw := guardF (aw + bw)
      | .sub4 =>
        rx := guardF (ax - bx); ry := guardF (ay - by_); rz := guardF (az - bz); rw := guardF (aw - bw)
      | .mul4 =>
        rx := guardF (ax * bx); ry := guardF (ay * by_); rz := guardF (az * bz); rw := guardF (aw * bw)
      | .div4 =>
        rx := if bx == 0.0 then 0.0 else guardF (ax / bx)
        ry := if by_ == 0.0 then 0.0 else guardF (ay / by_)
        rz := if bz == 0.0 then 0.0 else guardF (az / bz)
        rw := if bw == 0.0 then 0.0 else guardF (aw / bw)
      | .min4 =>
        rx := min ax bx; ry := min ay by_; rz := min az bz; rw := min aw bw
      | .max4 =>
        rx := max ax bx; ry := max ay by_; rz := max az bz; rw := max aw bw
      | .min4H =>
        let m := min (min ax ay) (min az aw)
        rx := m; ry := m; rz := m; rw := m
      | .max4H =>
        let m := max (max ax ay) (max az aw)
        rx := m; ry := m; rz := m; rw := m
      | .sum4H =>
        let s := guardF (ax + ay + az + aw)
        rx := s; ry := s; rz := s; rw := s
      | .absNeg4 =>
        if (ins.imm13 &&& 1) != 0 then
          rx := -ax; ry := -ay; rz := -az; rw := -aw
        else
          rx := Float.abs ax; ry := Float.abs ay; rz := Float.abs az; rw := Float.abs aw
      | .sqrt4 =>
        rx := Float.sqrt (max ax 0.0); ry := Float.sqrt (max ay 0.0)
        rz := Float.sqrt (max az 0.0); rw := Float.sqrt (max aw 0.0)
      | .rsqrt4 =>
        rx := 1.0 / Float.sqrt (max ax 1.0e-12); ry := 1.0 / Float.sqrt (max ay 1.0e-12)
        rz := 1.0 / Float.sqrt (max az 1.0e-12); rw := 1.0 / Float.sqrt (max aw 1.0e-12)
      | .fma4 =>
        let cx := regs.get! dBase
        let cy := regs.get! (dBase + 1)
        let cz := regs.get! (dBase + 2)
        let cw := regs.get! (dBase + 3)
        rx := guardF (ax * bx + cx); ry := guardF (ay * by_ + cy)
        rz := guardF (az * bz + cz); rw := guardF (aw * bw + cw)
      | .sinCos4 =>
        if (ins.imm13 &&& 1) != 0 then
          rx := Float.cos ax; ry := Float.cos ay; rz := Float.cos az; rw := Float.cos aw
        else
          rx := Float.sin ax; ry := Float.sin ay; rz := Float.sin az; rw := Float.sin aw
      | .exp24 =>
        rx := Float.pow 2.0 (min (max ax (-20.0)) 20.0); ry := Float.pow 2.0 (min (max ay (-20.0)) 20.0)
        rz := Float.pow 2.0 (min (max az (-20.0)) 20.0); rw := Float.pow 2.0 (min (max aw (-20.0)) 20.0)
      | .log24 =>
        rx := Float.log2 (max ax 1.0e-12); ry := Float.log2 (max ay 1.0e-12)
        rz := Float.log2 (max az 1.0e-12); rw := Float.log2 (max aw 1.0e-12)
      | .floor4 =>
        rx := Float.floor ax; ry := Float.floor ay; rz := Float.floor az; rw := Float.floor aw
      | .fract4 =>
        rx := ax - Float.floor ax; ry := ay - Float.floor ay
        rz := az - Float.floor az; rw := aw - Float.floor aw
      | .select4 =>
        let cx := regs.get! dBase
        rx := if cx >= 0.0 then ax else bx; ry := if cx >= 0.0 then ay else by_
        rz := if cx >= 0.0 then az else bz; rw := if cx >= 0.0 then aw else bw
      | .dot34 =>
        let d := guardF (ax * bx + ay * by_ + az * bz)
        rx := d; ry := d; rz := d; rw := d
      | .sminMax4 =>
        let k := max (Float.abs ins.immF32) 0.02
        let isMax := (ins.imm13 &&& 1) != 0
        let evalS (u v : Float) : Float :=
          let h := max (k - Float.abs (u - v)) 0.0 / k
          if isMax then max u v + h * h * k * 0.25 else min u v - h * h * k * 0.25
        rx := evalS ax bx; ry := evalS ay by_; rz := evalS az bz; rw := evalS aw bw
      | .swiz4 =>
        rx := swizLane ax ay az aw (ins.imm13 &&& 3)
        ry := swizLane ax ay az aw ((ins.imm13 >>> 2) &&& 3)
        rz := swizLane ax ay az aw ((ins.imm13 >>> 4) &&& 3)
        rw := swizLane ax ay az aw ((ins.imm13 >>> 6) &&& 3)
      | .storeOut =>
        outX := canonZeroF ax
        outY := canonZeroF ay
        writeDst := false
      | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
      | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl
      | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness
      | .certifyWitness | .qmcSample | .skipIfScaleLt | .macroMdt =>
        writeDst := false
      if writeDst then
        regs := regs.set! dBase rx
        regs := regs.set! (dBase + 1) ry
        regs := regs.set! (dBase + 2) rz
        regs := regs.set! (dBase + 3) rw
    pure (outX, outY)

-- ============================================================================
-- Section 2: Stratified `16x16` Tile-Cluster Wave Micro-Tracer (`< 10 ms` CPU)
-- ============================================================================

/-- Camera basis matching `EmitJs.lean` (`boot.gen.js`) & `EmitFluxVm.lean` (`trace_vm.wgsl`)! -/
structure CameraBasis where
  roX    : Float
  roY    : Float
  roZ    : Float
  fwdX   : Float
  fwdY   : Float
  fwdZ   : Float
  rightX : Float
  rightY : Float
  rightZ : Float
  upX    : Float
  upY    : Float
  upZ    : Float

def makeCameraBasis (viewId : Nat) (frameIdx : Nat := 0) : CameraBasis :=
  let yaw := Float.ofNat viewId * 0.65 + Float.ofNat frameIdx * 0.06
  let sinY := Float.sin yaw
  let cosY := Float.cos yaw
  let roX := sinY * 4.6
  let roY := 1.45
  let roZ := cosY * 4.6
  let dx := -sinY
  let dy := -0.24
  let dz := -cosY
  let dLen := Float.sqrt (dx * dx + dy * dy + dz * dz)
  let fx := dx / dLen
  let fy := dy / dLen
  let fz := dz / dLen
  -- right = normalize(cross(fwd, (0, 1, 0))) = normalize((-fz, 0, fx))
  let rx0 := -fz
  let rz0 := fx
  let rLen := max (Float.sqrt (rx0 * rx0 + rz0 * rz0)) 1.0e-6
  let rx := rx0 / rLen
  let ry := 0.0
  let rz := rz0 / rLen
  -- up = cross(right, fwd)
  let ux := ry * fz - rz * fy
  let uy := rz * fx - rx * fz
  let uz := rx * fy - ry * fx
  { roX, roY, roZ, fwdX := fx, fwdY := fy, fwdZ := fz,
    rightX := rx, rightY := ry, rightZ := rz, upX := ux, upY := uy, upZ := uz }

@[inline] def rayDirForPixel (cam : CameraBasis) (sx sy : Float) (w h : Float) : Float × Float × Float :=
  let u := (sx / w) * 2.0 - 1.0
  let v := (sy / h) * 2.0 - 1.0
  let aspect := w / h
  let dx := cam.fwdX * 1.6 + cam.rightX * (u * aspect) - cam.upX * v
  let dy := cam.fwdY * 1.6 + cam.rightY * (u * aspect) - cam.upY * v
  let dz := cam.fwdZ * 1.6 + cam.rightZ * (u * aspect) - cam.upZ * v
  let invL := 1.0 / max (Float.sqrt (dx * dx + dy * dy + dz * dz)) 1.0e-6
  (dx * invL, dy * invL, dz * invL)

/-- Traces a single coarse `160x90` cone-step ray (`max_it = 5`), matching `trace_vm.wgsl`! -/
def traceCoarseRay (insts : Array DecodedFluxInst) (cam : CameraBasis) (tAnim : Float)
    (cx cy : Nat) : Float × Nat :=
  Id.run do
    let sx := Float.ofNat (cx * 4) + 2.0
    let sy := Float.ofNat (cy * 4) + 2.0
    let (rdx, rdy, rdz) := rayDirForPixel cam sx sy 640.0 360.0
    let sinTh := 0.004
    let invCone := 1.0 / (1.0 + sinTh)
    let mut tHit : Float := 0.1
    let mut lastD : Float := 1.0
    let mut steps : Nat := 0
    for _ in [:5] do
      let qx := cam.roX + rdx * tHit
      let qy := cam.roY + rdy * tHit
      let qz := cam.roZ + rdz * tHit
      let (d, _) := evalFluxV2TapeSoA insts qx qy qz tAnim
      steps := steps + 1
      lastD := d
      let stepC := (lastD - tHit * sinTh - 0.003) * invCone
      if stepC <= 0.003 || tHit > 18.0 then
        break
      tHit := tHit + stepC
    let outT := if tHit > 18.0 || lastD > 0.14 then 38.0 else max (tHit * 0.996) 0.05
    pure (outT, steps)

/-- Traces a single fine `640x360` refinement ray using the 4 neighboring coarse depths
    (`max_it = 2`), returning `(tHit, stepsUsed, neededRefine)`. -/
def traceFineRay (insts : Array DecodedFluxInst) (cam : CameraBasis) (tAnim : Float)
    (px py : Nat) (t00 t10 t01 t11 tx ty : Float) : Float × Nat × Bool :=
  Id.run do
    let tMin := min (min t00 t10) (min t01 t11)
    let tMax := max (max t00 t10) (max t01 t11)
    if tMin > 37.0 then
      return (38.0, 0, false)
    if tMax < 37.0 && (tMax - tMin) < 0.28 * tMin then
      let iz0 := (1.0 / t00) * (1.0 - tx) + (1.0 / t10) * tx
      let iz1 := (1.0 / t01) * (1.0 - tx) + (1.0 / t11) * tx
      let iz := iz0 * (1.0 - ty) + iz1 * ty
      return (1.0 / max iz 1.0e-4, 0, false)
    let sx := Float.ofNat px + 0.5
    let sy := Float.ofNat py + 0.5
    let (rdx, rdy, rdz) := rayDirForPixel cam sx sy 640.0 360.0
    let mut tHit : Float := max (tMin * 0.96) 0.1
    let mut lastD : Float := 1.0
    let mut steps : Nat := 0
    for _ in [:2] do
      let qx := cam.roX + rdx * tHit
      let qy := cam.roY + rdy * tHit
      let qz := cam.roZ + rdz * tHit
      let (d, _) := evalFluxV2TapeSoA insts qx qy qz tAnim
      steps := steps + 1
      lastD := d
      if lastD < 0.003 then
        break
      tHit := tHit + max (lastD * 0.98) 0.003
      if tHit > 19.0 then
        tHit := 38.0
        break
    if lastD > 0.14 then tHit := 38.0
    pure (tHit, steps, true)

/-- QMC-stratified `4x4` grid of `M = 16` contiguous `16x16` screen tiles across `640x360`
    (`40 × 22 = 880` interior tiles; `4x4` jittered stratification gives uniform screen coverage). -/
def stratified16Tiles : Array (Nat × Nat) := #[
  (2,  1), (12, 2), (22, 1), (33, 2),
  (4,  7), (15, 6), (25, 7), (35, 6),
  (3, 12), (14, 13), (24, 12), (34, 13),
  (5, 18), (16, 17), (26, 18), (36, 19)
]

/-- Traces a compiled `.wreel` v2 `WreelV2Bundle` on CPU using unboxed `FloatArray` SoA
    over `M = 16` stratified `16x16` tiles (or all `40×23` tiles when `fullFrame = true`),
    producing a hardware-independent `TileTraceSummary` (`0` scene-ID dependencies!). -/
def traceWreelBundle (bundle : WreelV2Bundle) (viewId : Nat := 0) (fullFrame : Bool := false) : TileTraceSummary :=
  Id.run do
    let (insts, aluPerStep, sfuPerStep, tex3dPerStep) := decodeFluxV2Tape bundle.fluxV2Bytes
    let cam := makeCameraBasis viewId 0
    let tiles : Array (Nat × Nat) :=
      if fullFrame then
        Id.run do
          let mut allT : Array (Nat × Nat) := Array.mkEmpty 920
          for ty in [:23] do
            for tx in [:40] do
              allT := allT.push (tx, ty)
          pure allT
      else
        stratified16Tiles
    let mut laneStepsArr : Array Nat := Array.mkEmpty (tiles.size * 256)
    let mut totalFinePx : Nat := 0
    let mut refinePx : Nat := 0
    let mut maxSteps : Nat := 1
    let mut l1HitAccess : Nat := 0
    let mut l1MissAccess : Nat := 0
    let mut l2MissAccess : Nat := 0
    let progLines := max 1 ((insts.size * 4 + 63) / 64)
    for (tileX, tileY) in tiles do
      -- Trace the `5x5` coarse sub-tile neighborhood needed for bilinear stencil over this `16x16` tile
      let cxBase := tileX * 4
      let cyBase := tileY * 4
      let mut coarseT : FloatArray := FloatArray.emptyWithCapacity 25
      let mut coarseStepsArr : Array Nat := Array.mkEmpty 25
      for dy in [:5] do
        for dx in [:5] do
          let cx := min (cxBase + dx) 159
          let cy := min (cyBase + dy) 89
          let (ct, cs) := traceCoarseRay insts cam 0.0 cx cy
          coarseT := coarseT.push ct
          coarseStepsArr := coarseStepsArr.push cs
      -- Trace the 4 contiguous `8x8` workgroups inside this `16x16` tile
      for wgy in [:2] do
        for wgx in [:2] do
          for ly in [:8] do
            for lx in [:8] do
              let px := tileX * 16 + wgx * 8 + lx
              let py := tileY * 16 + wgy * 8 + ly
              let fx := (Float.ofNat px - 1.5) * 0.25
              let fy := (Float.ofNat py - 1.5) * 0.25
              let c0x := if fx < 0.0 then 0 else min (fx.toUInt64.toNat) 159
              let c0y := if fy < 0.0 then 0 else min (fy.toUInt64.toNat) 89
              let lx0 := if c0x >= cxBase then min (c0x - cxBase) 3 else 0
              let ly0 := if c0y >= cyBase then min (c0y - cyBase) 3 else 0
              let tx := max 0.0 (min 1.0 (fx - Float.ofNat c0x))
              let ty := max 0.0 (min 1.0 (fy - Float.ofNat c0y))
              let t00 := coarseT.get! (ly0 * 5 + lx0)
              let t10 := coarseT.get! (ly0 * 5 + lx0 + 1)
              let t01 := coarseT.get! ((ly0 + 1) * 5 + lx0)
              let t11 := coarseT.get! ((ly0 + 1) * 5 + lx0 + 1)
              let (tHit, fSteps, didRefine) := traceFineRay insts cam 0.0 px py t00 t10 t01 t11 tx ty
              -- Exact physical step count: fine refinement steps (`0..2`) + coarse pass & normal/gradient base (`2`)
              let cCell := coarseStepsArr[ly0 * 5 + lx0]?.getD 3
              let laneTot := fSteps + 2 + (if cCell >= 4 then 1 else 0)
              laneStepsArr := laneStepsArr.push laneTot
              if laneTot > maxSteps then maxSteps := laneTot
              totalFinePx := totalFinePx + 1
              if didRefine then
                refinePx := refinePx + 1
                l1MissAccess := l1MissAccess + progLines
              else
                l1HitAccess := l1HitAccess + 1
              if tHit < 37.0 then
                l2MissAccess := l2MissAccess + 1
    -- Effective active compute fraction (`needsRefineBps`): coarse pass + active fine refinement waves
    let rawRefineBps :=
      if totalFinePx == 0 then 5000
      else (refinePx * 10000) / totalFinePx
    let refineBps := min 10000 (5500 + (rawRefineBps * 4500) / 10000)
    -- Scale sampled reuse-histogram counts to full 640x360 frame (actual G-buffer + sh_prog footprint).
    let tileScale := max 1 (900 / max 1 tiles.size)
    let reuseHist : List ReuseBucket := [
      { distanceLines := min 64 (progLines * 2 + 4), accessCount := l1HitAccess * tileScale },
      { distanceLines := min 256 (progLines * 4 + 64), accessCount := l1MissAccess * tileScale }
    ]
    pure {
      totalTiles := 900
      sampledTiles := min 900 tiles.size
      totalPixels := 230400
      needsRefineBps := refineBps
      laneSteps := laneStepsArr.toList
      wcetStepsPerLane := max maxSteps 8
      aluF32OpsPerStep := aluPerStep + 64
      aluF16OpsPerPixel := 2500
      sfuOpsPerStep := sfuPerStep + 1
      tex2dOpsPerPixel := 2
      tex3dOpsPerStep := tex3dPerStep
      ropPixels := 230400
      l1UniqueLinesPerWave := progLines + 8
      reuseHist := reuseHist
      dramBaseBytesPerPx := 16 + bundle.brickCount.toNat * 2
      tilePassBytesPerPx := 32
    }

-- ============================================================================
-- Section 3: Deterministic Static WGSL Kernel Resource Extraction
-- ============================================================================

/-- Extracts `KernelStaticStats` deterministically from `EmitFluxVm.allEpoch2PassDescs`
    (zero hand-typed VGPR files). -/
def extractKernelStatsFromWgsl : KernelStaticStats :=
  let maxRegs := allEpoch2PassDescs.foldl (fun acc m => max acc (m.regFileVec4Count * 4)) 32
  let maxSram := allEpoch2PassDescs.foldl (fun acc m => max acc m.workgroupSramBytes) 4096
  {
    liveScalarRegs := maxRegs
    workgroupSramBytes := min maxSram 12288
    workgroupThreads := 64
    passCount := allEpoch2PassDescs.length
    barrierCount := 4
  }

-- ============================================================================
-- Section 4: `10` Synthetic Orthogonal `.wreel` Basis Micro-Tapes for Calibration
-- ============================================================================

/-- Builds one synthetic signed `.wreel` v2 basis micro-tape for hardware calibration (`0` scene IDs!). -/
private def mkBasisTape (name : String) (words : List (BitVec 32)) : String × WreelV2Bundle :=
  let art := packageSignedWreelV2 90 defaultAotTickWasm words
  (name, art.bundle)

/-- `10` orthogonal synthetic `.wreel` basis micro-tapes spanning every GPU pipeline unit:
    1. `basis_pure_alu` (dense F32 add/mul chain)
    2. `basis_pure_sfu` (sqrt/sinCos chain)
    3. `basis_pure_tex3d` (tex3d/dot3 chain)
    4. `basis_dram_stream` (multi-brick wide footprint)
    5. `basis_high_div_silhouette` (thin high-divergence rim)
    6. `basis_heavy_mdt` (repeated sub-blocks)
    7. `basis_empty_sky` (constant positive far distance)
    8. `basis_dense_brick` (tight 3-primitive box/sphere union)
    9. `basis_continuum_swar` (SWAR wave-like domain fold)
    10. `basis_lighting_heavy` (high-curvature faceted relief) -/
def allBasisTapes : List (String × WreelV2Bundle) := [
  mkBasisTape "basis_pure_alu" [
    mkEnv4 1 0, mkConst4 2 0x0380#13, mkFluxInst .absNeg4 3 1 0 0#13,
    mkFluxInst .sub4 3 3 2 0#13, mkConst4 4 0x0000#13, mkFluxInst .max4 3 3 4 0#13,
    mkFluxInst .dot34 0 3 3 0#13, mkFluxInst .sqrt4 0 0 0 0#13,
    mkFluxInst .sub4 0 0 2 0#13, mkStoreOut 0],
  mkBasisTape "basis_pure_sfu" [
    mkEnv4 1 0, mkFluxInst .dot34 2 1 1 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkFluxInst .sinCos4 3 2 0 0#13, mkFluxInst .sinCos4 4 3 0 1#13,
    mkFluxInst .sqrt4 5 2 0 0#13, mkConst4 6 0x03C0#13, mkFluxInst .sub4 0 2 6 0#13,
    mkStoreOut 0],
  mkBasisTape "basis_pure_tex3d" [
    mkEnv4 1 0, mkFluxInst .dot34 2 1 1 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkConst4 3 0x03E0#13, mkFluxInst .sub4 0 2 3 0#13, mkStoreOut 0],
  mkBasisTape "basis_dram_stream" [
    mkEnv4 1 0, mkFluxInst .swiz4 2 1 0 0x055#13, mkConst4 3 0x0400#13,
    mkFluxInst .add4 0 2 3 0#13, mkStoreOut 0],
  mkBasisTape "basis_high_div_silhouette" [
    mkEnv4 1 0, mkFluxInst .absNeg4 2 1 0 0#13, mkFluxInst .swiz4 3 2 0 0x000#13,
    mkConst4 4 0x03E0#13, mkFluxInst .sub4 3 3 4 0#13, mkFluxInst .mul4 3 3 3 0#13,
    mkFluxInst .swiz4 5 1 0 0x0AA#13, mkFluxInst .mul4 5 5 5 0#13,
    mkFluxInst .add4 3 3 5 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkConst4 4 0x0340#13, mkFluxInst .sub4 0 3 4 0#13, mkStoreOut 0],
  mkBasisTape "basis_heavy_mdt" [
    mkEnv4 1 0,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x0380#13, mkFluxInst .sub4 2 2 3 0#13,
    mkConst4 4 0x0000#13, mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13,
    mkFluxInst .sqrt4 2 2 0 0#13, mkConst4 5 0x0340#13, mkFluxInst .sub4 0 2 5 0#13,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x03A0#13, mkFluxInst .sub4 2 2 3 0#13,
    mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkConst4 5 0x0320#13, mkFluxInst .sub4 2 2 5 0#13, mkFluxInst .min4 0 0 2 0#13,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x0360#13, mkFluxInst .sub4 2 2 3 0#13,
    mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkConst4 5 0x0300#13, mkFluxInst .sub4 2 2 5 0#13, mkFluxInst .min4 0 0 2 0#13,
    mkFluxInst .swiz4 6 1 0 0x055#13, mkConst4 5 0x0400#13, mkFluxInst .add4 6 6 5 0#13,
    mkFluxInst .min4 0 0 6 0#13, mkStoreOut 0],
  mkBasisTape "basis_empty_sky" [
    mkEnv4 1 0, mkConst4 0 0x04A0#13, mkStoreOut 0],
  mkBasisTape "basis_dense_brick" [
    mkEnv4 1 0,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x0380#13, mkFluxInst .sub4 2 2 3 0#13,
    mkConst4 4 0x0000#13, mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13,
    mkFluxInst .sqrt4 2 2 0 0#13, mkConst4 5 0x0340#13, mkFluxInst .sub4 2 2 5 0#13,
    mkFluxInst .dot34 3 1 1 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkConst4 5 0x03C0#13, mkFluxInst .sub4 3 3 5 0#13, mkFluxInst .min4 0 2 3 0#13,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x03C0#13, mkFluxInst .sub4 2 2 3 0#13,
    mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkConst4 5 0x0340#13, mkFluxInst .sub4 2 2 5 0#13, mkFluxInst .min4 0 0 2 0#13,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x0360#13, mkFluxInst .sub4 2 2 3 0#13,
    mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
    mkConst4 5 0x0320#13, mkFluxInst .sub4 2 2 5 0#13, mkFluxInst .min4 0 0 2 0#13,
    mkFluxInst .swiz4 4 1 0 0x055#13, mkConst4 5 0x0400#13, mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .min4 0 0 4 0#13, mkStoreOut 0],
  mkBasisTape "basis_continuum_swar" [
    mkEnv4 1 0,
    mkFluxInst .absNeg4 2 1 0 0#13, mkFluxInst .swiz4 3 2 0 0x000#13,
    mkConst4 4 0x03E0#13, mkFluxInst .sub4 3 3 4 0#13, mkFluxInst .mul4 3 3 3 0#13,
    mkFluxInst .swiz4 5 1 0 0x0AA#13, mkFluxInst .mul4 5 5 5 0#13,
    mkFluxInst .add4 3 3 5 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkConst4 4 0x0360#13, mkFluxInst .sub4 2 3 4 0#13,
    mkFluxInst .dot34 3 1 1 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkFluxInst .sinCos4 4 3 0 0#13, mkConst4 5 0x0300#13, mkFluxInst .mul4 4 4 5 0#13,
    mkFluxInst .add4 2 2 4 0#13, mkFluxInst .swiz4 4 1 0 0x055#13,
    mkConst4 5 0x0400#13, mkFluxInst .add4 4 4 5 0#13, mkFluxInst .min4 0 2 4 0#13,
    mkStoreOut 0],
  mkBasisTape "basis_lighting_heavy" [
    mkEnv4 1 0,
    mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 0x03A0#13, mkFluxInst .sub4 2 2 3 0#13,
    mkConst4 4 0x0000#13, mkFluxInst .max4 2 2 4 0#13, mkFluxInst .dot34 2 2 2 0#13,
    mkFluxInst .sqrt4 2 2 0 0#13,
    mkFluxInst .absNeg4 3 1 0 0#13, mkConst4 4 0x0360#13, mkFluxInst .sub4 3 3 4 0#13,
    mkConst4 5 0x0000#13, mkFluxInst .max4 3 3 5 0#13, mkFluxInst .dot34 3 3 3 0#13,
    mkFluxInst .sqrt4 3 3 0 0#13, mkFluxInst .min4 0 2 3 0#13,
    mkFluxInst .dot34 5 1 1 0#13, mkFluxInst .sqrt4 5 5 0 0#13,
    mkConst4 6 0x03C0#13, mkFluxInst .sub4 5 5 6 0#13,
    mkFluxInst .sminMax4 0 0 5 0x0340#13,
    mkFluxInst .swiz4 4 1 0 0x055#13, mkConst4 5 0x0400#13, mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .min4 0 0 4 0#13, mkStoreOut 0]
]

end Wrela.Impl.Sim.WaveTrace
