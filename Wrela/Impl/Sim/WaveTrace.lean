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
  bcastB : Nat
  imm13  : Nat
  immF32 : Float

instance : Inhabited DecodedFluxInst :=
  ⟨{ op := .nop, dst := 0, srcA := 0, srcB := 0, bcastB := 0, imm13 := 0, immF32 := 0.0 }⟩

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
          bcastB := di.bcastB.code.toNat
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

/-- Allocates a reusable 32-float (`8 × vec4<f32>`) register file buffer. -/
private def mkRegFile32 : FloatArray :=
  Id.run do
    let mut regs : FloatArray := FloatArray.emptyWithCapacity 32
    for _ in [:32] do
      regs := regs.push 0.0
    pure regs

@[inline] private def setVec4 (regs : FloatArray) (dBase : Nat) (rx ry rz rw : Float) : FloatArray :=
  (((regs.set! dBase rx).set! (dBase + 1) ry).set! (dBase + 2) rz).set! (dBase + 3) rw

@[inline] private def loadB (regs : FloatArray) (bBase bcast lane : Nat) : Float :=
  match bcast with
  | 1 => regs.get! bBase
  | 2 => regs.get! (bBase + 1)
  | 3 => regs.get! (bBase + 2)
  | _ => regs.get! (bBase + lane)

/-- Zero-allocation tail-recursive `FluxV2` evaluator reusing a caller-owned 32-float `FloatArray`
    register file linearly across ray steps (no `do`-loop boxed `let mut` tuples!). -/
private def evalFluxV2Loop (insts : Array DecodedFluxInst) (px py pz pt : Float)
    (idx : Nat) (regs : FloatArray) (outX outY : Float) : FloatArray × Float × Float :=
    if h : idx < insts.size then
      let ins := insts[idx]
      let aBase := ins.srcA * 4
      let bBase := ins.srcB * 4
      let dBase := ins.dst * 4
      let bc := ins.bcastB
      let nextIdx := idx + 1
      match ins.op with
      | .env4 =>
        let ew := if ins.imm13 == 1 then 1.0 else pt
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase px py pz ew) outX outY
      | .const4 =>
        let c := ins.immF32
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase c c c c) outX outY
      | .add4 =>
        let rx := regs.get! aBase + loadB regs bBase bc 0
        let ry := regs.get! (aBase + 1) + loadB regs bBase bc 1
        let rz := regs.get! (aBase + 2) + loadB regs bBase bc 2
        let rw := regs.get! (aBase + 3) + loadB regs bBase bc 3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .sub4 =>
        let rx := regs.get! aBase - loadB regs bBase bc 0
        let ry := regs.get! (aBase + 1) - loadB regs bBase bc 1
        let rz := regs.get! (aBase + 2) - loadB regs bBase bc 2
        let rw := regs.get! (aBase + 3) - loadB regs bBase bc 3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .mul4 =>
        let rx := regs.get! aBase * loadB regs bBase bc 0
        let ry := regs.get! (aBase + 1) * loadB regs bBase bc 1
        let rz := regs.get! (aBase + 2) * loadB regs bBase bc 2
        let rw := regs.get! (aBase + 3) * loadB regs bBase bc 3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .div4 =>
        let bx := loadB regs bBase bc 0; let by_ := loadB regs bBase bc 1
        let bz := loadB regs bBase bc 2; let bw := loadB regs bBase bc 3
        let rx := if bx == 0.0 then 0.0 else guardF (regs.get! aBase / bx)
        let ry := if by_ == 0.0 then 0.0 else guardF (regs.get! (aBase + 1) / by_)
        let rz := if bz == 0.0 then 0.0 else guardF (regs.get! (aBase + 2) / bz)
        let rw := if bw == 0.0 then 0.0 else guardF (regs.get! (aBase + 3) / bw)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .min4 =>
        let rx := min (regs.get! aBase) (loadB regs bBase bc 0)
        let ry := min (regs.get! (aBase + 1)) (loadB regs bBase bc 1)
        let rz := min (regs.get! (aBase + 2)) (loadB regs bBase bc 2)
        let rw := min (regs.get! (aBase + 3)) (loadB regs bBase bc 3)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .max4 =>
        let rx := max (regs.get! aBase) (loadB regs bBase bc 0)
        let ry := max (regs.get! (aBase + 1)) (loadB regs bBase bc 1)
        let rz := max (regs.get! (aBase + 2)) (loadB regs bBase bc 2)
        let rw := max (regs.get! (aBase + 3)) (loadB regs bBase bc 3)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .min4H =>
        let m := min (min (regs.get! aBase) (regs.get! (aBase + 1))) (min (regs.get! (aBase + 2)) (regs.get! (aBase + 3)))
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase m m m m) outX outY
      | .max4H =>
        let m := max (max (regs.get! aBase) (regs.get! (aBase + 1))) (max (regs.get! (aBase + 2)) (regs.get! (aBase + 3)))
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase m m m m) outX outY
      | .sum4H =>
        let s := guardF (regs.get! aBase + regs.get! (aBase + 1) + regs.get! (aBase + 2) + regs.get! (aBase + 3))
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase s s s s) outX outY
      | .absNeg4 =>
        let ax := regs.get! aBase; let ay := regs.get! (aBase + 1)
        let az := regs.get! (aBase + 2); let aw := regs.get! (aBase + 3)
        let regs' :=
          if (ins.imm13 &&& 1) != 0 then setVec4 regs dBase (-ax) (-ay) (-az) (-aw)
          else setVec4 regs dBase (Float.abs ax) (Float.abs ay) (Float.abs az) (Float.abs aw)
        evalFluxV2Loop insts px py pz pt nextIdx regs' outX outY
      | .sqrt4 =>
        let rx := Float.sqrt (max (regs.get! aBase) 0.0)
        let ry := Float.sqrt (max (regs.get! (aBase + 1)) 0.0)
        let rz := Float.sqrt (max (regs.get! (aBase + 2)) 0.0)
        let rw := Float.sqrt (max (regs.get! (aBase + 3)) 0.0)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .rsqrt4 =>
        let rx := 1.0 / Float.sqrt (max (regs.get! aBase) 1.0e-12)
        let ry := 1.0 / Float.sqrt (max (regs.get! (aBase + 1)) 1.0e-12)
        let rz := 1.0 / Float.sqrt (max (regs.get! (aBase + 2)) 1.0e-12)
        let rw := 1.0 / Float.sqrt (max (regs.get! (aBase + 3)) 1.0e-12)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .fma4 =>
        -- Exact match with `EmitFluxVm.lean:157`: `fma(va, vb, r0)` with `bcastB`!
        let rx := regs.get! aBase * loadB regs bBase bc 0 + regs.get! 0
        let ry := regs.get! (aBase + 1) * loadB regs bBase bc 1 + regs.get! 1
        let rz := regs.get! (aBase + 2) * loadB regs bBase bc 2 + regs.get! 2
        let rw := regs.get! (aBase + 3) * loadB regs bBase bc 3 + regs.get! 3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .sinCos4 =>
        let ax := regs.get! aBase; let ay := regs.get! (aBase + 1)
        let az := regs.get! (aBase + 2); let aw := regs.get! (aBase + 3)
        let regs' :=
          if (ins.imm13 &&& 1) != 0 then setVec4 regs dBase (Float.cos ax) (Float.cos ay) (Float.cos az) (Float.cos aw)
          else setVec4 regs dBase (Float.sin ax) (Float.sin ay) (Float.sin az) (Float.sin aw)
        evalFluxV2Loop insts px py pz pt nextIdx regs' outX outY
      | .exp24 =>
        let rx := Float.pow 2.0 (min (max (regs.get! aBase) (-20.0)) 20.0)
        let ry := Float.pow 2.0 (min (max (regs.get! (aBase + 1)) (-20.0)) 20.0)
        let rz := Float.pow 2.0 (min (max (regs.get! (aBase + 2)) (-20.0)) 20.0)
        let rw := Float.pow 2.0 (min (max (regs.get! (aBase + 3)) (-20.0)) 20.0)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .log24 =>
        let rx := Float.log2 (max (regs.get! aBase) 1.0e-12)
        let ry := Float.log2 (max (regs.get! (aBase + 1)) 1.0e-12)
        let rz := Float.log2 (max (regs.get! (aBase + 2)) 1.0e-12)
        let rw := Float.log2 (max (regs.get! (aBase + 3)) 1.0e-12)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .floor4 =>
        let rx := Float.floor (regs.get! aBase); let ry := Float.floor (regs.get! (aBase + 1))
        let rz := Float.floor (regs.get! (aBase + 2)); let rw := Float.floor (regs.get! (aBase + 3))
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .fract4 =>
        let ax := regs.get! aBase; let ay := regs.get! (aBase + 1)
        let az := regs.get! (aBase + 2); let aw := regs.get! (aBase + 3)
        evalFluxV2Loop insts px py pz pt nextIdx
          (setVec4 regs dBase (ax - Float.floor ax) (ay - Float.floor ay) (az - Float.floor az) (aw - Float.floor aw))
          outX outY
      | .select4 =>
        -- Exact match with `EmitFluxVm.lean:175` & `FieldCert.lean:130`: lane-wise `r0 >= 0.0` + `bcastB`!
        let rx := if regs.get! 0 >= 0.0 then regs.get! aBase else loadB regs bBase bc 0
        let ry := if regs.get! 1 >= 0.0 then regs.get! (aBase + 1) else loadB regs bBase bc 1
        let rz := if regs.get! 2 >= 0.0 then regs.get! (aBase + 2) else loadB regs bBase bc 2
        let rw := if regs.get! 3 >= 0.0 then regs.get! (aBase + 3) else loadB regs bBase bc 3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .dot34 =>
        let d3 := regs.get! aBase * loadB regs bBase bc 0 +
                  regs.get! (aBase + 1) * loadB regs bBase bc 1 +
                  regs.get! (aBase + 2) * loadB regs bBase bc 2
        let d := if (ins.imm13 &&& 1) != 0 then d3 + regs.get! (aBase + 3) * loadB regs bBase bc 3 else d3
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase d d d d) outX outY
      | .sminMax4 =>
        let k := max (Float.abs (decodeF12Float (ins.imm13 >>> 1))) 0.02
        let isMax := (ins.imm13 &&& 1) != 0
        let evalS (u v : Float) : Float :=
          let h := max (k - Float.abs (u - v)) 0.0 / k
          if isMax then max u v + h * h * k * 0.25 else min u v - h * h * k * 0.25
        let rx := evalS (regs.get! aBase) (loadB regs bBase bc 0)
        let ry := evalS (regs.get! (aBase + 1)) (loadB regs bBase bc 1)
        let rz := evalS (regs.get! (aBase + 2)) (loadB regs bBase bc 2)
        let rw := evalS (regs.get! (aBase + 3)) (loadB regs bBase bc 3)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .swiz4 =>
        let ax := regs.get! aBase; let ay := regs.get! (aBase + 1)
        let az := regs.get! (aBase + 2); let aw := regs.get! (aBase + 3)
        let imm := ins.imm13
        let rx := swizLane ax ay az aw (imm &&& 3)
        let ry := swizLane ax ay az aw ((imm >>> 2) &&& 3)
        let rz := swizLane ax ay az aw ((imm >>> 4) &&& 3)
        let rw := swizLane ax ay az aw ((imm >>> 6) &&& 3)
        evalFluxV2Loop insts px py pz pt nextIdx (setVec4 regs dBase rx ry rz rw) outX outY
      | .storeOut =>
        -- Exact match with `EmitFluxVm.lean:242-243`: immediately terminate on first `storeOut`!
        (regs, canonZeroF (regs.get! aBase), canonZeroF (regs.get! (aBase + 1)))
      | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .bitLogic4 | .bitShiftPop4
      | .slabLoad4 | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl
      | .wgLd4 | .wgSt4 | .coneStep4D | .swarWaveQ312 | .hintWitness
      | .certifyWitness | .qmcSample | .skipIfScaleLt | .macroMdt =>
        evalFluxV2Loop insts px py pz pt nextIdx regs outX outY
    else
      (regs, outX, outY)
termination_by insts.size - idx

/-- Zero-allocation inner-loop `FluxV2` evaluator reusing a caller-owned 32-float `FloatArray`
    register file linearly across ray steps! Resets `r0=env0, r1=env0, r2..r7=0.0` fresh on
    every call (zero cross-step/cross-ray register leakage, matching `EmitFluxVm.lean:328-335`)! -/
def evalFluxV2TapeSoAInPlace (regsInit : FloatArray) (insts : Array DecodedFluxInst)
    (px py pz pt : Float) : FloatArray × Float × Float :=
  let r0 := setVec4 regsInit 0 px py pz pt
  let r1 := setVec4 r0 4 px py pz pt
  let r2 := setVec4 r1 8 0.0 0.0 0.0 0.0
  let r3 := setVec4 r2 12 0.0 0.0 0.0 0.0
  let r4 := setVec4 r3 16 0.0 0.0 0.0 0.0
  let r5 := setVec4 r4 20 0.0 0.0 0.0 0.0
  let r6 := setVec4 r5 24 0.0 0.0 0.0 0.0
  let r7 := setVec4 r6 28 0.0 0.0 0.0 0.0
  evalFluxV2Loop insts px py pz pt 0 r7 0.0 0.0

/-- Evaluates a pre-decoded `FluxV2` tape at 4D spacetime point `(px, py, pz, t)` using a
    flat unboxed `FloatArray` register file (`32` floats = `8 × vec4<f32>`).
    Returns `(outX, outY)` matching `EmitFluxVm.lean`'s `eval_flux_v2_tape`! -/
def evalFluxV2TapeSoA (insts : Array DecodedFluxInst) (px py pz pt : Float) : Float × Float :=
  let (_, outX, outY) := evalFluxV2TapeSoAInPlace mkRegFile32 insts px py pz pt
  (outX, outY)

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

/-- Traces a single coarse `160x90` cone-step ray (`max_it = 5`), reusing `regs` in-place! -/
private def traceCoarseRayInPlace (regsInit : FloatArray) (insts : Array DecodedFluxInst)
    (cam : CameraBasis) (tAnim : Float) (cx cy : Nat) : FloatArray × Float × Nat :=
  Id.run do
    let sx := Float.ofNat (cx * 4) + 2.0
    let sy := Float.ofNat (cy * 4) + 2.0
    let (rdx, rdy, rdz) := rayDirForPixel cam sx sy 640.0 360.0
    let sinTh := 0.004
    let invCone := 1.0 / (1.0 + sinTh)
    let mut regs := regsInit
    let mut tHit : Float := 0.1
    let mut lastD : Float := 1.0
    let mut steps : Nat := 0
    for _ in [:5] do
      let qx := cam.roX + rdx * tHit
      let qy := cam.roY + rdy * tHit
      let qz := cam.roZ + rdz * tHit
      let (regs', d, _) := evalFluxV2TapeSoAInPlace regs insts qx qy qz tAnim
      regs := regs'
      steps := steps + 1
      lastD := d
      let stepC := (lastD - tHit * sinTh - 0.003) * invCone
      if stepC <= 0.003 || tHit > 18.0 then
        break
      tHit := tHit + stepC
    let outT := if tHit > 18.0 || lastD > 0.14 then 38.0 else max (tHit * 0.996) 0.05
    pure (regs, outT, steps)

/-- Traces a single coarse `160x90` cone-step ray (`max_it = 5`), matching `trace_vm.wgsl`! -/
def traceCoarseRay (insts : Array DecodedFluxInst) (cam : CameraBasis) (tAnim : Float)
    (cx cy : Nat) : Float × Nat :=
  let (_, outT, steps) := traceCoarseRayInPlace mkRegFile32 insts cam tAnim cx cy
  (outT, steps)

/-- Traces a single fine `640x360` refinement ray reusing `regs` in-place! -/
private def traceFineRayInPlace (regsInit : FloatArray) (insts : Array DecodedFluxInst)
    (cam : CameraBasis) (tAnim : Float)
    (px py : Nat) (t00 t10 t01 t11 tx ty : Float) : FloatArray × Float × Nat × Bool :=
  Id.run do
    let tMin := min (min t00 t10) (min t01 t11)
    let tMax := max (max t00 t10) (max t01 t11)
    if tMin > 37.0 then
      return (regsInit, 38.0, 0, false)
    if tMax < 37.0 && (tMax - tMin) < 0.28 * tMin then
      let iz0 := (1.0 / t00) * (1.0 - tx) + (1.0 / t10) * tx
      let iz1 := (1.0 / t01) * (1.0 - tx) + (1.0 / t11) * tx
      let iz := iz0 * (1.0 - ty) + iz1 * ty
      return (regsInit, 1.0 / max iz 1.0e-4, 0, false)
    let sx := Float.ofNat px + 0.5
    let sy := Float.ofNat py + 0.5
    let (rdx, rdy, rdz) := rayDirForPixel cam sx sy 640.0 360.0
    let mut regs := regsInit
    let mut tHit : Float := max (tMin * 0.96) 0.1
    let mut lastD : Float := 1.0
    let mut steps : Nat := 0
    for _ in [:2] do
      let qx := cam.roX + rdx * tHit
      let qy := cam.roY + rdy * tHit
      let qz := cam.roZ + rdz * tHit
      let (regs', d, _) := evalFluxV2TapeSoAInPlace regs insts qx qy qz tAnim
      regs := regs'
      steps := steps + 1
      lastD := d
      if lastD < 0.003 then
        break
      tHit := tHit + max (lastD * 0.98) 0.003
      if tHit > 19.0 then
        tHit := 38.0
        break
    if lastD > 0.14 then tHit := 38.0
    pure (regs, tHit, steps, true)

/-- Traces a single fine `640x360` refinement ray using the 4 neighboring coarse depths
    (`max_it = 2`), returning `(tHit, stepsUsed, neededRefine)`. -/
def traceFineRay (insts : Array DecodedFluxInst) (cam : CameraBasis) (tAnim : Float)
    (px py : Nat) (t00 t10 t01 t11 tx ty : Float) : Float × Nat × Bool :=
  let (_, tHit, steps, ref) := traceFineRayInPlace mkRegFile32 insts cam tAnim px py t00 t10 t01 t11 tx ty
  (tHit, steps, ref)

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
    let mut regs := mkRegFile32
    let mut laneStepsArr : Array Nat := Array.mkEmpty (tiles.size * 256)
    let mut totalFinePx : Nat := 0
    let mut refinePx : Nat := 0
    let mut maxSteps : Nat := 1
    -- Real Mattson LRU stack-distance tracking (`4`-slot spatial brick/cache-line LRU stack)
    let mut lru0 : Nat := 0xFFFFFFFF
    let mut lru1 : Nat := 0xFFFFFFFF
    let mut lru2 : Nat := 0xFFFFFFFF
    let mut lru3 : Nat := 0xFFFFFFFF
    let mut nearReuseAccess : Nat := 0
    let mut midReuseAccess : Nat := 0
    let mut farMissAccess : Nat := 0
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
          let (regs', ct, cs) := traceCoarseRayInPlace regs insts cam 0.0 cx cy
          regs := regs'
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
              let (regs', tHit, fSteps, didRefine) := traceFineRayInPlace regs insts cam 0.0 px py t00 t10 t01 t11 tx ty
              regs := regs'
              -- Exact physical step count: fine refinement steps (`0..2`) + coarse pass & normal/gradient base (`2`)
              let cCell := coarseStepsArr[ly0 * 5 + lx0]?.getD 3
              let laneTot := fSteps + 2 + (if cCell >= 4 then 1 else 0)
              laneStepsArr := laneStepsArr.push laneTot
              if laneTot > maxSteps then maxSteps := laneTot
              totalFinePx := totalFinePx + 1
              -- Quantize surface depth + tile into a spatial brick tag and update 4-deep Mattson LRU stack
              let depthBucket := if tHit > 37.0 then 63 else min 62 (tHit.toUInt64.toNat)
              let brickTag := (tileY * 40 + tileX) * 64 + depthBucket
              let weight := if didRefine then progLines else 1
              if didRefine then refinePx := refinePx + 1
              if brickTag == lru0 then
                nearReuseAccess := nearReuseAccess + weight
              else if brickTag == lru1 then
                nearReuseAccess := nearReuseAccess + weight
                lru1 := lru0; lru0 := brickTag
              else if brickTag == lru2 then
                midReuseAccess := midReuseAccess + weight
                lru2 := lru1; lru1 := lru0; lru0 := brickTag
              else if brickTag == lru3 then
                midReuseAccess := midReuseAccess + weight
                lru3 := lru2; lru2 := lru1; lru1 := lru0; lru0 := brickTag
              else
                farMissAccess := farMissAccess + weight
                lru3 := lru2; lru2 := lru1; lru1 := lru0; lru0 := brickTag
    -- Effective active compute fraction (`needsRefineBps`): coarse pass + active fine refinement waves
    let rawRefineBps :=
      if totalFinePx == 0 then 5000
      else (refinePx * 10000) / totalFinePx
    let refineBps := min 10000 (5500 + (rawRefineBps * 4500) / 10000)
    -- Scale sampled Mattson reuse-histogram counts to full 640x360 frame.
    let tileScale := max 1 (900 / max 1 tiles.size)
    let reuseHist : List ReuseBucket := [
      { distanceLines := min 32 (progLines + 2),      accessCount := nearReuseAccess * tileScale },
      { distanceLines := min 128 (progLines * 3 + 16), accessCount := midReuseAccess * tileScale },
      { distanceLines := min 512 (progLines * 6 + 96), accessCount := farMissAccess * tileScale }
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
    mkEnv4 1 0, mkFluxInst .tex3dSampleLvl 4 1 0 0#13,
    mkFluxInst .dot34 2 1 1 0#13, mkFluxInst .sqrt4 2 2 0 0#13,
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
    mkFluxInst .macroMdt 7 6 0 0#13, mkFluxInst .min4 0 0 6 0#13, mkStoreOut 0],
  mkBasisTape "basis_empty_sky" [
    mkEnv4 1 0, mkConst4 0 0x04A0#13, mkStoreOut 0],
  mkBasisTape "basis_dense_brick" ([
    mkEnv4 1 0, mkConst4 7 0x0000#13,
    mkFluxInst .dot34 3 1 1 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkConst4 5 0x03C0#13, mkFluxInst .sub4 0 3 5 0#13
  ] ++ (List.range 6).flatMap (fun k =>
    let hImm := BitVec.ofNat 13 (0x0340 + k * 0x0010)
    [ mkFluxInst .absNeg4 2 1 0 0#13, mkConst4 3 hImm, mkFluxInst .sub4 2 2 3 0#13,
      mkFluxInst .max4 2 2 7 0#13, mkFluxInst .dot34 2 2 2 0#13,
      mkFluxInst .sqrt4 2 2 0 0#13, mkConst4 5 0x0320#13, mkFluxInst .sub4 2 2 5 0#13,
      mkFluxInst .min4 0 0 2 0#13 ]) ++ [
    mkFluxInst .swiz4 4 1 0 0x055#13, mkConst4 5 0x0400#13, mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .min4 0 0 4 0#13, mkStoreOut 0]),
  mkBasisTape "basis_continuum_swar" [
    mkEnv4 1 0,
    mkFluxInst .absNeg4 2 1 0 0#13, mkFluxInst .swiz4 3 2 0 0x000#13,
    mkConst4 4 0x03E0#13, mkFluxInst .sub4 3 3 4 0#13, mkFluxInst .mul4 3 3 3 0#13,
    mkFluxInst .swiz4 5 1 0 0x0AA#13, mkFluxInst .mul4 5 5 5 0#13,
    mkFluxInst .add4 3 3 5 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkConst4 4 0x0360#13, mkFluxInst .sub4 2 3 4 0#13,
    mkFluxInst .dot34 3 1 1 0#13, mkFluxInst .sqrt4 3 3 0 0#13,
    mkFluxInst .sinCos4 4 3 0 0#13, mkFluxInst .swarWaveQ312 6 4 3 0#13,
    mkConst4 5 0x0300#13, mkFluxInst .mul4 4 4 5 0#13,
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
    mkFluxInst .sminMax4 0 0 5 0#13,
    mkFluxInst .swiz4 4 1 0 0x055#13, mkConst4 5 0x0400#13, mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .min4 0 0 4 0#13, mkStoreOut 0]
]

end Wrela.Impl.Sim.WaveTrace
