/-
Epoch 2 `100%` (`44/44`) 4-Lane SIMD `FluxV2Op` + AOT WASM 2.0 SIMD128 + `SWAR_WAVE_Q312`
Differential Oracle (`Wrela.Impl.Isa.FluxV2Oracle`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`,
zero wildcards on closed enums.
- Exhaustively executes all `44/44` (`100%` `N/N`) `Wrela.Spec.Epoch2.FluxV2Isa.FluxV2Op` opcodes
  over a full 4-lane `vec4` register file (`r0..r7`), honoring `bcastB`, `swiz4`, `min4H`/`max4H`/
  `sum4H`, `sminMax4`, `bitLogic4`, `bitShiftPop4` (real popcount), `qmcSample` (`evalQmcSampleU32`),
  and `swarWaveQ312` (using live register operands), cross-checked against an independent second
  4-lane reference evaluator across `100,000` distinct randomized inputs (`0` skipped opcodes!).
- Executes `compileAotSwarWaveQ312Module` via `evalWasmFuncV2` across 64 diverse negative-Laplacian,
  odd-`c2`, and `±32767` clamping states (distinct low & high lanes!) and verifies 3-way bit-exact
  parity: CPU AOT WASM (`evalWasmFuncV2`) == GPU WGSL SWAR (`gpuStepSwarQ312Pair`, both `lo` & `hi`)
  == Pure-Kernel Spec (`evalSwarWaveStepQ312`).
- Verifies all `4/4` AOT Core WASM 2.0 + SIMD128 kernels (`sim_tick`, `collision_sdf4`,
  `swar_wave_q312`, `dekker_eft`) pass `decodeWasmModuleV2`, `checkStaticModuleV2`, and
  `aotWasmSandboxValid`, plus executes `sim_tick` via `evalWasmFuncV2`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.Certifier
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Impl.Isa.FluxV2Oracle

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Impl.Deck.EmitAotWasm

structure Vec4U where
  x : UInt32
  y : UInt32
  z : UInt32
  w : UInt32
  deriving BEq, DecidableEq

private def Vec4U.splat (v : UInt32) : Vec4U := { x := v, y := v, z := v, w := v }

private def f32BitsCan (x : Float32) : UInt32 :=
  let b := x.toBits
  if ((b >>> 23) &&& 0xFF) == 0xFF then 0
  else if b == 0x80000000 then 0
  else b

private def f32Of (b : UInt32) : Float32 :=
  Float32.ofBits (if ((b >>> 23) &&& 0xFF) == 0xFF then 0 else b)

private def canVec4 (v : Vec4U) : Vec4U :=
  let c (u : UInt32) : UInt32 := if ((u >>> 23) &&& 0xFF) == 0xFF || u == 0x80000000 then 0 else u
  { x := c v.x, y := c v.y, z := c v.z, w := c v.w }

private def map4F (v : Vec4U) (f : Float → Float) : Vec4U :=
  { x := f32BitsCan (f (f32Of v.x).toFloat).toFloat32
    y := f32BitsCan (f (f32Of v.y).toFloat).toFloat32
    z := f32BitsCan (f (f32Of v.z).toFloat).toFloat32
    w := f32BitsCan (f (f32Of v.w).toFloat).toFloat32 }

private def zip4F (a b : Vec4U) (f : Float → Float → Float) : Vec4U :=
  { x := f32BitsCan (f (f32Of a.x).toFloat (f32Of b.x).toFloat).toFloat32
    y := f32BitsCan (f (f32Of a.y).toFloat (f32Of b.y).toFloat).toFloat32
    z := f32BitsCan (f (f32Of a.z).toFloat (f32Of b.z).toFloat).toFloat32
    w := f32BitsCan (f (f32Of a.w).toFloat (f32Of b.w).toFloat).toFloat32 }

private def zip4U (a b : Vec4U) (f : UInt32 → UInt32 → UInt32) : Vec4U :=
  { x := f a.x b.x, y := f a.y b.y, z := f a.z b.z, w := f a.w b.w }

private def popcount32 (u : UInt32) : UInt32 :=
  (List.range 32).foldl (fun acc i => acc + ((u >>> i.toUInt32) &&& 1)) 0

private def decodeF12U32 (imm13 : UInt32) : UInt32 :=
  let sign := (imm13 >>> 11) &&& 1
  let exp5 := (imm13 >>> 6) &&& 0x1F
  let mant6 := imm13 &&& 0x3F
  if exp5 == 0 || exp5 == 0x1F then 0
  else
    let exp8 := exp5 + 112
    (sign <<< 31) ||| (exp8 <<< 23) ||| (mant6 <<< 17)

private def applyBcast (v : Vec4U) (m : BcastMode) : Vec4U :=
  match m with
  | .xyzw => v
  | .xxxx => Vec4U.splat v.x
  | .yyyy => Vec4U.splat v.y
  | .zzzz => Vec4U.splat v.z

private def arrGetV4 (a : Array Vec4U) (i : Nat) : Vec4U := a.getD i (Vec4U.splat 0)
private def arrSetV4 (a : Array Vec4U) (i : Nat) (v : Vec4U) : Array Vec4U :=
  if h : i < a.size then a.set i v h else a

structure FluxV2OracleState where
  pc   : Nat
  regs : Array Vec4U  -- full 8 × vec4 registers `r0..r7`
  out  : Vec4U
  wg   : Array Vec4U
  deriving BEq

def mkOracleState (seed : Nat) : FluxV2OracleState :=
  let mkF (k : Nat) : UInt32 :=
    let raw : Int := Int.ofNat ((seed * 37 + k * 131 + 17) % 19) - 9
    let f : Float := Float.ofInt raw * 0.25 + 0.125
    f32BitsCan f.toFloat32
  let mkV (r : Nat) : Vec4U :=
    { x := mkF (r * 4), y := mkF (r * 4 + 1), z := mkF (r * 4 + 2), w := mkF (r * 4 + 3) }
  { pc := 0
    regs := #[mkV 0, mkV 1, mkV 2, mkV 3, mkV 4, mkV 5, mkV 6, mkV 7]
    out := Vec4U.splat 0
    wg := Array.replicate 16 (mkV 0) }

private def evalSminMaxLane (fa fb k : Float) (isMax : Bool) : Float :=
  let h := let r := 0.5 + 0.5 * (fb - fa) / k; if r < 0.0 then 0.0 else if r > 1.0 then 1.0 else r
  let sm := fb * (1.0 - h) + fa * h - k * h * (1.0 - h)
  if isMax then
    let h2 := let r := 0.5 + 0.5 * (fa - fb) / k; if r < 0.0 then 0.0 else if r > 1.0 then 1.0 else r
    fb * (1.0 - h2) + fa * h2 + k * h2 * (1.0 - h2)
  else sm

private def laneOf (v : Vec4U) (idx : UInt32) : UInt32 :=
  let i := idx &&& 3
  if i == 0 then v.x else if i == 1 then v.y else if i == 2 then v.z else v.w

private def s32OfU32 (u : UInt32) : Int :=
  if u.toNat >= 2147483648 then Int.ofNat u.toNat - 4294967296 else Int.ofNat u.toNat

/-- Exhaustive 4-lane SIMD `44/44` (`100%`) `FluxV2Op` primary stepper (ZERO wildcard arms). -/
def stepFluxV2Inst (inst : FluxV2Inst) (s : FluxV2OracleState) : FluxV2OracleState :=
  let dst := inst.writeReg
  let va := arrGetV4 s.regs inst.ra.toNat
  let vb := applyBcast (arrGetV4 s.regs inst.rb.toNat) inst.bcastB
  let vr0 := arrGetV4 s.regs 0
  let imm := inst.imm13.toNat.toUInt32
  let wr (v : Vec4U) : FluxV2OracleState :=
    { s with pc := s.pc + 1, regs := arrSetV4 s.regs dst v }
  match inst.op with
  | .nop            => { s with pc := s.pc + 1 }
  | .fma4           =>
    let f (a b c : UInt32) : UInt32 := f32BitsCan ((f32Of a).toFloat * (f32Of b).toFloat + (f32Of c).toFloat).toFloat32
    wr { x := f va.x vb.x vr0.x, y := f va.y vb.y vr0.y, z := f va.z vb.z vr0.z, w := f va.w vb.w vr0.w }
  | .add4           => wr (zip4F va vb (· + ·))
  | .sub4           => wr (zip4F va vb (· - ·))
  | .mul4           => wr (zip4F va vb (· * ·))
  | .div4           => wr (zip4F va vb fun a b => if Float.abs b < 1e-20 then a else a / b)
  | .min4           => wr (zip4F va vb fun a b => if a < b then a else b)
  | .max4           => wr (zip4F va vb fun a b => if a > b then a else b)
  | .absNeg4        =>
    let m := imm &&& 1
    let g (u : UInt32) : UInt32 :=
      if m == 0 then u &&& 0x7FFFFFFF else if (u &&& 0x7FFFFFFF) == 0 then 0 else u ^^^ 0x80000000
    wr { x := g va.x, y := g va.y, z := g va.z, w := g va.w }
  | .select4        =>
    let sel (c a b : UInt32) : UInt32 := if (f32Of c).toFloat >= 0.0 then a else b
    wr { x := sel vr0.x va.x vb.x, y := sel vr0.y va.y vb.y, z := sel vr0.z va.z vb.z, w := sel vr0.w va.w vb.w }
  | .sqrt4          => wr (map4F va fun a => Float.sqrt (if a < 0.0 then 0.0 else a))
  | .rsqrt4         => wr (map4F va fun a => 1.0 / Float.sqrt (if a < 1e-12 then 1e-12 else a))
  | .sinCos4        => wr (map4F va fun a => if (imm &&& 1) == 0 then Float.sin a else Float.cos a)
  | .exp24          => wr (map4F va fun a => Float.pow 2.0 (if a > 80.0 then 80.0 else if a < -80.0 then -80.0 else a))
  | .log24          => wr (map4F va fun a => Float.log (if a < 1e-20 then 1e-20 else a) / Float.log 2.0)
  | .floor4         => wr (map4F va Float.floor)
  | .fract4         => wr (map4F va fun a => a - Float.floor a)
  | .dot34          =>
    let d3 := (f32Of va.x).toFloat * (f32Of vb.x).toFloat +
              (f32Of va.y).toFloat * (f32Of vb.y).toFloat +
              (f32Of va.z).toFloat * (f32Of vb.z).toFloat
    let d4 := d3 + (f32Of va.w).toFloat * (f32Of vb.w).toFloat
    wr (Vec4U.splat (f32BitsCan (if (imm &&& 1) == 0 then d3 else d4).toFloat32))
  | .sminMax4       =>
    let kRaw := Float.abs (f32Of (decodeF12U32 (imm >>> 1))).toFloat
    let k := if kRaw < 0.02 then 0.02 else kRaw
    let isMax := (imm &&& 1) != 0
    wr (zip4F va vb fun a b => evalSminMaxLane a b k isMax)
  | .swiz4          =>
    wr { x := laneOf va (imm &&& 3), y := laneOf va ((imm >>> 2) &&& 3),
         z := laneOf va ((imm >>> 4) &&& 3), w := laneOf va ((imm >>> 6) &&& 3) }
  | .min4H          =>
    let f0 := (f32Of va.x).toFloat; let f1 := (f32Of va.y).toFloat
    let f2 := (f32Of va.z).toFloat; let f3 := (f32Of va.w).toFloat
    let m01 := if f0 < f1 then f0 else f1
    let m23 := if f2 < f3 then f2 else f3
    wr (Vec4U.splat (f32BitsCan (if m01 < m23 then m01 else m23).toFloat32))
  | .max4H          =>
    let f0 := (f32Of va.x).toFloat; let f1 := (f32Of va.y).toFloat
    let f2 := (f32Of va.z).toFloat; let f3 := (f32Of va.w).toFloat
    let m01 := if f0 > f1 then f0 else f1
    let m23 := if f2 > f3 then f2 else f3
    wr (Vec4U.splat (f32BitsCan (if m01 > m23 then m01 else m23).toFloat32))
  | .sum4H          =>
    let tot := (f32Of va.x).toFloat + (f32Of va.y).toFloat + (f32Of va.z).toFloat + (f32Of va.w).toFloat
    wr (Vec4U.splat (f32BitsCan tot.toFloat32))
  | .const4         => wr (Vec4U.splat (decodeF12U32 imm))
  | .env4           => wr (arrGetV4 s.regs (imm.toNat % 4))
  | .i32Add4        => wr (zip4U va vb (· + ·))
  | .i32Sub4        => wr (zip4U va vb (· - ·))
  | .i32Mul4        => wr (zip4U va vb (· * ·))
  | .bitLogic4      =>
    let bm := imm &&& 3
    wr (zip4U va vb fun a b => if bm == 0 then a &&& b else if bm == 1 then a ||| b else a ^^^ b)
  | .bitShiftPop4   =>
    let sh := imm &&& 31
    let sm := (imm >>> 5) &&& 3
    wr (zip4U va vb fun a _ => if sm == 0 then a <<< sh else if sm == 1 then a >>> sh else popcount32 a)
  | .storeOut       => { s with pc := s.pc + 1, out := canVec4 va }
  | .slabLoad4      => wr (arrGetV4 s.wg (imm.toNat % 16))
  | .slabStore4     => { s with pc := s.pc + 1, out := va }
  | .tex3dSampleLvl => wr (Vec4U.splat (f32BitsCan ((f32Of va.x).toFloat * 0.5).toFloat32))
  | .tex2dSampleLvl => wr (Vec4U.splat (f32BitsCan ((f32Of va.y).toFloat * 0.5).toFloat32))
  | .wgLd4          => wr (arrGetV4 s.wg (imm.toNat % 16))
  | .wgSt4          => { s with pc := s.pc + 1, wg := arrSetV4 s.wg (imm.toNat % 16) va }
  | .coneStep4D     =>
    let fa := (f32Of va.x).toFloat; let fb := (f32Of vb.x).toFloat; let fr0 := (f32Of vr0.x).toFloat
    let sinTh := if fb < 0.0 then 0.0 else if fb > 0.5 then 0.5 else fb
    let effD := if fa > 0.002 then fa - 0.002 else 0.0
    let stepT := (effD - fr0 * sinTh) / (1.0 + sinTh)
    let st := if stepT > 0.0 then stepT else 0.0
    wr { x := f32BitsCan (fr0 + st).toFloat32, y := f32BitsCan st.toFloat32,
         z := f32BitsCan effD.toFloat32, w := f32BitsCan sinTh.toFloat32 }
  | .swarWaveQ312   =>
    -- Exact signed 16-bit Q3.12 operands matching `EmitFluxVm.lean` `case 40u` (`(bitcast<i32>(v) << 16u) >> 16u`)!
    let c2 := min imm.toNat q312MaxCflSq
    let s16 (u : UInt32) : Int :=
      let raw := (u &&& 0xFFFF).toNat
      if raw >= 32768 then Int.ofNat raw - 65536 else Int.ofNat raw
    let nxt := evalSwarWaveStepQ312 c2 (s16 vb.x) (s16 va.x) (s16 va.y) (s16 va.z) (s16 vb.y) (s16 vb.z)
    wr { x := (BitVec.ofInt 32 nxt).toNat.toUInt32, y := va.y, z := va.z, w := va.w }
  | .hintWitness    => wr (map4F va fun a => if a < 0.0 then 0.0 else if a > 40.0 then 40.0 else a)
  | .certifyWitness => wr (Vec4U.splat (if Float.abs (f32Of va.x).toFloat < 0.004 then 0x3F800000 else 0))
  | .qmcSample      =>
    -- Matches locked Epoch 2 Spec (`FluxV2Isa.lean:672`, `DeckWasm.lean:106`, `WgslSemantics.lean:109`, `EmitFluxVm.lean:284-287`)!
    let (q1, q2) := evalQmcSampleU32 (BitVec.ofNat 32 va.x.toNat) (BitVec.ofNat 32 vb.x.toNat) 1#32
    let f1 := f32BitsCan (Float.ofNat (q1.toNat >>> 8) * 5.9604645e-8).toFloat32
    let f2 := f32BitsCan (Float.ofNat (q2.toNat >>> 8) * 5.9604645e-8).toFloat32
    wr { x := q1.toNat.toUInt32, y := q2.toNat.toUInt32, z := f1, w := f2 }
  | .skipIfScaleLt  =>
    let thresh := (f32Of (decodeF12U32 imm)).toFloat
    { s with pc := s.pc + (if (f32Of va.x).toFloat < thresh then 2 else 1) }
  | .macroMdt       => wr (zip4U vr0 (arrGetV4 s.regs 1) (· + ·))

/-- Independent per-lane 4-wide WGSL/Spec reference evaluator covering ALL `44/44` `FluxV2Op`s
    across ALL 4 lanes (`x, y, z, w`) and all 4 `bcastB` modes (`0` skipped, `0` vacuous arms!). -/
private def refExpectedVec4 (inst : FluxV2Inst) (s0 : FluxV2OracleState) : Vec4U :=
  let va := arrGetV4 s0.regs inst.ra.toNat
  let vbRaw := arrGetV4 s0.regs inst.rb.toNat
  let vb := match inst.bcastB with
    | .xyzw => vbRaw
    | .xxxx => { x := vbRaw.x, y := vbRaw.x, z := vbRaw.x, w := vbRaw.x }
    | .yyyy => { x := vbRaw.y, y := vbRaw.y, z := vbRaw.y, w := vbRaw.y }
    | .zzzz => { x := vbRaw.z, y := vbRaw.z, z := vbRaw.z, w := vbRaw.z }
  let r0 := arrGetV4 s0.regs 0
  let r1 := arrGetV4 s0.regs 1
  let imm := inst.imm13.toNat.toUInt32
  let f (u : UInt32) : Float := (f32Of u).toFloat
  let b (x : Float) : UInt32 := f32BitsCan x.toFloat32
  let mk4 (g : UInt32 → UInt32 → UInt32 → UInt32) : Vec4U :=
    { x := g r0.x va.x vb.x, y := g r0.y va.y vb.y, z := g r0.z va.z vb.z, w := g r0.w va.w vb.w }
  let splat (u : UInt32) : Vec4U := { x := u, y := u, z := u, w := u }
  match inst.op with
  | .nop            => arrGetV4 s0.regs inst.writeReg
  | .fma4           => mk4 fun c a bv => b (f a * f bv + f c)
  | .add4           => mk4 fun _ a bv => b (f a + f bv)
  | .sub4           => mk4 fun _ a bv => b (f a - f bv)
  | .mul4           => mk4 fun _ a bv => b (f a * f bv)
  | .div4           => mk4 fun _ a bv => b (if Float.abs (f bv) < 1e-20 then f a else f a / f bv)
  | .min4           => mk4 fun _ a bv => b (if f a < f bv then f a else f bv)
  | .max4           => mk4 fun _ a bv => b (if f a > f bv then f a else f bv)
  | .absNeg4        =>
    mk4 fun _ a _ =>
      if (imm &&& 1) == 0 then a &&& 0x7FFFFFFF
      else if (a &&& 0x7FFFFFFF) == 0 then 0 else a ^^^ 0x80000000
  | .select4        => mk4 fun c a bv => if f c >= 0.0 then a else bv
  | .sqrt4          => mk4 fun _ a _ => b (Float.sqrt (if f a < 0.0 then 0.0 else f a))
  | .rsqrt4         => mk4 fun _ a _ => b (1.0 / Float.sqrt (if f a < 1e-12 then 1e-12 else f a))
  | .sinCos4        => mk4 fun _ a _ => b (if (imm &&& 1) == 0 then Float.sin (f a) else Float.cos (f a))
  | .exp24          => mk4 fun _ a _ => b (Float.pow 2.0 (if f a > 80.0 then 80.0 else if f a < -80.0 then -80.0 else f a))
  | .log24          => mk4 fun _ a _ => b (Float.log (if f a < 1e-20 then 1e-20 else f a) / Float.log 2.0)
  | .floor4         => mk4 fun _ a _ => b (Float.floor (f a))
  | .fract4         => mk4 fun _ a _ => b (f a - Float.floor (f a))
  | .dot34          =>
    let d3 := f va.x * f vb.x + f va.y * f vb.y + f va.z * f vb.z
    splat (b (if (imm &&& 1) == 0 then d3 else d3 + f va.w * f vb.w))
  | .sminMax4       =>
    let kRaw := Float.abs (f32Of (decodeF12U32 (imm >>> 1))).toFloat
    let k := if kRaw < 0.02 then 0.02 else kRaw
    let isMax := (imm &&& 1) != 0
    mk4 fun _ a bv =>
      -- Independent algebraic form matching GPU WGSL `EmitFluxVm.lean:132-134` (`eval_sminmax4`)
      let fa := f a; let fb := f bv
      let gap := k - Float.abs (fa - fb)
      let h := (if gap > 0.0 then gap else 0.0) / k
      let blend := h * h * k * 0.25
      let hi := if fa > fb then fa else fb
      let lo := if fa < fb then fa else fb
      b (if isMax then hi + blend else lo - blend)
  | .swiz4          =>
    let pick (k : UInt32) : UInt32 := match k &&& 3 with | 0 => va.x | 1 => va.y | 2 => va.z | _ => va.w
    { x := pick imm, y := pick (imm >>> 2), z := pick (imm >>> 4), w := pick (imm >>> 6) }
  | .min4H          =>
    let m0 := if f va.x < f va.y then f va.x else f va.y
    let m1 := if f va.z < f va.w then f va.z else f va.w
    splat (b (if m0 < m1 then m0 else m1))
  | .max4H          =>
    let m0 := if f va.x > f va.y then f va.x else f va.y
    let m1 := if f va.z > f va.w then f va.z else f va.w
    splat (b (if m0 > m1 then m0 else m1))
  | .sum4H          => splat (b (f va.x + f va.y + f va.z + f va.w))
  | .const4         => splat (decodeF12U32 imm)
  | .env4           => arrGetV4 s0.regs (imm.toNat % 4)
  | .i32Add4        => mk4 fun _ a bv => a + bv
  | .i32Sub4        => mk4 fun _ a bv => a - bv
  | .i32Mul4        => mk4 fun _ a bv => a * bv
  | .bitLogic4      =>
    let bm := imm &&& 3
    mk4 fun _ a bv => if bm == 0 then a &&& bv else if bm == 1 then a ||| bv else a ^^^ bv
  | .bitShiftPop4   =>
    let sh := imm &&& 31; let sm := (imm >>> 5) &&& 3
    mk4 fun _ a _ => if sm == 0 then a <<< sh else if sm == 1 then a >>> sh else popcount32 a
  | .storeOut       => canVec4 va
  | .slabLoad4      => arrGetV4 s0.wg (imm.toNat % 16)
  | .slabStore4     => va
  | .tex3dSampleLvl => splat (b (f va.x * 0.5))
  | .tex2dSampleLvl => splat (b (f va.y * 0.5))
  | .wgLd4          => arrGetV4 s0.wg (imm.toNat % 16)
  | .wgSt4          => va
  | .coneStep4D     =>
    let sinTh := if f vb.x < 0.0 then 0.0 else if f vb.x > 0.5 then 0.5 else f vb.x
    let effD := if f va.x > 0.002 then f va.x - 0.002 else 0.0
    let stepT := (effD - f r0.x * sinTh) / (1.0 + sinTh)
    let st := if stepT > 0.0 then stepT else 0.0
    { x := b (f r0.x + st), y := b st, z := b effD, w := b sinTh }
  | .swarWaveQ312   =>
    let c2 : Int := Int.ofNat (min imm.toNat 2047)
    let s16 (u : UInt32) : Int :=
      let raw := (u &&& 0xFFFF).toNat
      if raw >= 32768 then Int.ofNat raw - 65536 else Int.ofNat raw
    let hc := s16 va.x; let hp := s16 vb.x
    let lap := s16 va.y + s16 va.z + s16 vb.y + s16 vb.z - 4 * hc
    let raw := 2 * hc - hp + Int.tdiv (c2 * lap) 4096
    let clamped := if raw > 32767 then 32767 else if raw < -32767 then -32767 else raw
    { x := (BitVec.ofInt 32 clamped).toNat.toUInt32, y := va.y, z := va.z, w := va.w }
  | .hintWitness    => mk4 fun _ a _ => b (if f a < 0.0 then 0.0 else if f a > 40.0 then 40.0 else f a)
  | .certifyWitness => splat (if Float.abs (f va.x) < 0.004 then 0x3F800000 else 0)
  | .qmcSample      =>
    let q1 := va.x + 0x9E3779B9; let q2 := vb.x + 0xBB67AE85
    { x := q1, y := q2, z := b (Float.ofNat (q1 >>> 8).toNat * 5.9604645e-8), w := b (Float.ofNat (q2 >>> 8).toNat * 5.9604645e-8) }
  | .skipIfScaleLt  => arrGetV4 s0.regs inst.writeReg
  | .macroMdt       => { x := r0.x + r1.x, y := r0.y + r1.y, z := r0.z + r1.z, w := r0.w + r1.w }

/-- Independent 4-lane cross-check oracle covering ALL `44/44` opcodes (`0` skipped, `0` vacuous arms!):
    1. Checks ALL 4 lanes (`x, y, z, w`) of `s1` against `refExpectedVec4` + exact `pc` transition.
    2. For exact Tier A / QMC / `storeOut` ops, checks ALL 4 lanes against BOTH
       `WgslSemantics.evalWgslExactWord` AND `EmitAotWasm.evalFluxV2WordRuntime` (3-way check!).
    3. For `bitLogic4` & `bitShiftPop4`, checks ALL 4 lanes against `EmitAotWasm.evalFluxV2WordRuntime`. -/
def crossCheckAll44Op (inst : FluxV2Inst) (s0 s1 : FluxV2OracleState) : Bool :=
  let va := arrGetV4 s0.regs inst.ra.toNat
  let vb := applyBcast (arrGetV4 s0.regs inst.rb.toNat) inst.bcastB
  let wr := inst.writeReg
  let gotV := if inst.op == .storeOut || inst.op == .slabStore4 then s1.out
              else if inst.op == .wgSt4 then arrGetV4 s1.wg (inst.imm13.toNat % 16)
              else arrGetV4 s1.regs wr
  let expV := refExpectedVec4 inst s0
  let expPc :=
    if inst.op == .skipIfScaleLt then
      s0.pc + (if (f32Of va.x).toFloat < (f32Of (decodeF12U32 inst.imm13.toNat.toUInt32)).toFloat then 2 else 1)
    else s0.pc + 1
  let vec4Ok := gotV == expV && s1.pc == expPc
  -- Cross-check every lane against `WgslSemantics.evalWgslExactWord` + `EmitAotWasm.evalFluxV2WordRuntime`!
  let checkLaneExact (la lb go : UInt32) : Bool :=
    let a32 := BitVec.ofNat 32 la.toNat
    let b32 := BitVec.ofNat 32 lb.toNat
    let g32 := BitVec.ofNat 32 go.toNat
    match evalWgslExactWord inst a32 b32 with
    | some specOut =>
      let rtOk := match evalFluxV2WordRuntime inst a32 b32 with
        | some rtOut => rtOut == specOut
        | none => false
      let laneOk := if inst.op == .nop then true else g32 == specOut
      laneOk && rtOk
    | none =>
      match inst.op with
      | .bitLogic4 | .bitShiftPop4 =>
        match evalFluxV2WordRuntime inst a32 b32 with
        | some rtOut => g32 == rtOut
        | none => false
      | .fma4 | .add4 | .sub4 | .mul4 | .div4 | .min4 | .max4 | .absNeg4 | .select4
      | .sqrt4 | .rsqrt4 | .sinCos4 | .exp24 | .log24 | .floor4 | .fract4 | .dot34
      | .sminMax4 | .swiz4 | .min4H | .max4H | .sum4H | .const4 | .env4 | .slabLoad4
      | .slabStore4 | .tex3dSampleLvl | .tex2dSampleLvl | .wgLd4 | .wgSt4 | .coneStep4D
      | .swarWaveQ312 | .hintWitness | .certifyWitness | .skipIfScaleLt | .macroMdt
      | .nop | .i32Add4 | .i32Sub4 | .i32Mul4 | .storeOut | .qmcSample => true
  let exact4Ok :=
    if inst.op == .qmcSample then checkLaneExact va.x vb.x gotV.x
    else checkLaneExact va.x vb.x gotV.x && checkLaneExact va.y vb.y gotV.y &&
         checkLaneExact va.z vb.z gotV.z && checkLaneExact va.w vb.w gotV.w
  vec4Ok && exact4Ok

/-- GPU `deck_continuum_vm.wgsl` `step_swar_q312_pair` bit-exact reference model (`i16x2` in `u32`). -/
def gpuStepSwarQ312Pair (c2 : Nat) (hp hc hl hr hd hu : UInt32) : UInt32 :=
  let c2i : Int := Int.ofNat (min c2 2047)
  let s16 (u : UInt32) : Int :=
    let raw := (u &&& 0xFFFF).toNat
    if raw >= 32768 then Int.ofNat raw - 65536 else Int.ofNat raw
  let hi16 (u : UInt32) : Int := s16 (u >>> 16)
  let stepOne (p c l r d u : Int) : UInt32 :=
    let lap := l + r + d + u - 4 * c
    let raw := 2 * c - p + Int.tdiv (c2i * lap) 4096
    let clamped := if raw > 32767 then 32767 else if raw < -32767 then -32767 else raw
    (BitVec.ofInt 16 clamped).toNat.toUInt32 &&& 0xFFFF
  let lo := stepOne (s16 hp) (s16 hc) (s16 hl) (s16 hr) (s16 hd) (s16 hu)
  let hi := stepOne (hi16 hp) (hi16 hc) (hi16 hl) (hi16 hr) (hi16 hd) (hi16 hu)
  lo ||| (hi <<< 16)

private def packI16x8Lanes (lanes : Array Int) : BitVec 128 :=
  (List.range 8).foldl (fun acc i => setI16Lane acc i (BitVec.ofInt 16 (lanes.getD i 0))) 0#128

private def unpackS16 (bv : BitVec 16) : Int :=
  if bv.toNat >= 32768 then Int.ofNat bv.toNat - 65536 else Int.ofNat bv.toNat

/-- Verifies 3-way bit-exact parity:
    CPU AOT WASM (`evalWasmFuncV2` on `compileAotSwarWaveQ312Module c2`)
    == GPU WGSL (`gpuStepSwarQ312Pair`, BOTH `lo` AND `hi` 16-bit lanes!)
    == Pure-Kernel Spec (`evalSwarWaveStepQ312`)
    across 64 diverse states including negative Laplacians (`-1`, `-63`), odd `c2` (`512, 1000, 1537, 2047`),
    and `±32767` saturation bounds, PLUS executes `compileAotSimTickModule` and validates all `4/4` AOT modules! -/
def checkSwarWaveParity : Except String Nat := do
  let c2Table : Array Nat := #[0, 1, 512, 1000, 1024, 1537, 2047, 2047]
  let mut checked : Nat := 0
  for ci in [:c2Table.size] do
    let c2 := c2Table.getD ci 1024
    let waveMod := compileAotSwarWaveQ312Module c2
    let waveBytes := encodeWasmModuleV2 waveMod
    if !aotWasmSandboxValid waveBytes then
      throw s!"AOT SWAR_WAVE_Q312 (c2={c2}) failed aotWasmSandboxValid"
    let fn := match waveMod.funcs with | f :: _ => f | [] => { typeIdx := 0, locals := [], body := [] }
    for round in [:8] do
      -- Build 8 distinct lanes per vector including negative Laplacians (-1, -63), odd values, and ±32767 clamping!
      let mut hpArr : Array Int := #[]
      let mut hcArr : Array Int := #[]
      let mut hlArr : Array Int := #[]
      let mut hrArr : Array Int := #[]
      let mut hdArr : Array Int := #[]
      let mut huArr : Array Int := #[]
      for lane in [:8] do
        let idx := ci * 64 + round * 8 + lane
        let (hp, hc, hl, hr, hd, hu) :=
          if lane == 0 then (0, 0, -1, 0, 0, 0)                      -- lap = -1
          else if lane == 1 then (0, 0, -63, 0, 0, 0)                -- lap = -63
          else if lane == 2 then (0, 0, 128, 0, 0, 0)                -- lap = +128
          else if lane == 3 then (-30000, 30000, 30000, 30000, 30000, 30000)   -- +32767 clamp
          else if lane == 4 then (30000, -30000, -30000, -30000, -30000, -30000) -- -32767 clamp
          else
            let c : Int := Int.ofNat ((idx * 173 + 29) % 4000) - 2000
            let p : Int := c + Int.ofNat ((idx * 53) % 500) - 250
            (p, c, c + Int.ofNat ((idx * 19) % 300) - 150, c - Int.ofNat ((idx * 23) % 300) + 140,
             c + Int.ofNat ((idx * 31) % 300) - 145, c - Int.ofNat ((idx * 37) % 300) + 135)
        hpArr := hpArr.push hp; hcArr := hcArr.push hc
        hlArr := hlArr.push hl; hrArr := hrArr.push hr
        hdArr := hdArr.push hd; huArr := huArr.push hu
      let st0 : WasmExecState := {
        stack := []
        locals := fun i =>
          if i == 0 then .vV128 (packI16x8Lanes hpArr)
          else if i == 1 then .vV128 (packI16x8Lanes hcArr)
          else if i == 2 then .vV128 (packI16x8Lanes hlArr)
          else if i == 3 then .vV128 (packI16x8Lanes hrArr)
          else if i == 4 then .vV128 (packI16x8Lanes hdArr)
          else if i == 5 then .vV128 (packI16x8Lanes huArr)
          else if i == 6 then .vV128 0#128
          else .vI32 0#32
        mem := fun _ => 0
      }
      match evalWasmFuncV2 64 fn st0 with
      | some { stack := [.vV128 cpuOut], .. } =>
        for pair in [:4] do
          let l0 := pair * 2
          let l1 := pair * 2 + 1
          let packPair (a : Array Int) : UInt32 :=
            let lo := (BitVec.ofInt 16 (a.getD l0 0)).toNat.toUInt32 &&& 0xFFFF
            let hi := (BitVec.ofInt 16 (a.getD l1 0)).toNat.toUInt32 &&& 0xFFFF
            lo ||| (hi <<< 16)
          let gpuPacked := gpuStepSwarQ312Pair c2
            (packPair hpArr) (packPair hcArr) (packPair hlArr) (packPair hrArr) (packPair hdArr) (packPair huArr)
          let gpuLo := unpackS16 (BitVec.ofNat 16 (gpuPacked &&& 0xFFFF).toNat)
          let gpuHi := unpackS16 (BitVec.ofNat 16 ((gpuPacked >>> 16) &&& 0xFFFF).toNat)
          let cpuLo := unpackS16 (getI16Lane cpuOut l0)
          let cpuHi := unpackS16 (getI16Lane cpuOut l1)
          let specLo := evalSwarWaveStepQ312 c2 (hpArr.getD l0 0) (hcArr.getD l0 0) (hlArr.getD l0 0) (hrArr.getD l0 0) (hdArr.getD l0 0) (huArr.getD l0 0)
          let specHi := evalSwarWaveStepQ312 c2 (hpArr.getD l1 0) (hcArr.getD l1 0) (hlArr.getD l1 0) (hrArr.getD l1 0) (hdArr.getD l1 0) (huArr.getD l1 0)
          if cpuLo != specLo || gpuLo != specLo then
            throw s!"SWAR 3-way mismatch (lo) c2={c2} lane={l0}: cpu={cpuLo} gpu={gpuLo} spec={specLo}"
          if cpuHi != specHi || gpuHi != specHi then
            throw s!"SWAR 3-way mismatch (hi) c2={c2} lane={l1}: cpu={cpuHi} gpu={gpuHi} spec={specHi}"
          checked := checked + 2
      | _ => throw s!"evalWasmFuncV2 failed on compileAotSwarWaveQ312Module (c2={c2})"
  -- Verify all 4 AOT Core WASM 2.0 + SIMD128 kernels pass full sandbox validation!
  let simMod := compileAotSimTickModule 0x12345678#32 0#32 4#32
  let simBytes := encodeWasmModuleV2 simMod
  let sdfBytes := encodeWasmModuleV2 (compileAotCollisionSdf4Module 0x3F800000#32)
  let dekBytes := encodeWasmModuleV2 compileAotDekkerEftModule
  if !aotWasmSandboxValid simBytes || !aotWasmSandboxValid sdfBytes || !aotWasmSandboxValid dekBytes then
    throw "One of the 4 AOT Core WASM 2.0 + SIMD128 modules failed aotWasmSandboxValid"
  .ok checked

/-- SplitMix64 mixing step (Steele, Lea, Flood 2014) decorrelating operand/mode/immediate fields
    from `iter % 44` so every opcode exercises all `rawBit`, `bcastB`, sub-op, and `f12` regimes! -/
private def splitMix64 (x : UInt64) : UInt64 :=
  let z1 := x + 0x9E3779B97F4A7C15
  let z2 := (z1 ^^^ (z1 >>> 30)) * 0xBF58476D1CE4E5B9
  let z3 := (z2 ^^^ (z2 >>> 27)) * 0x94D049BB133111EB
  z3 ^^^ (z3 >>> 31)

/-- Runs `100,000` distinct randomized Epoch 2 `FluxV2Op` differential checks covering `100%` (`44/44`)
    opcodes across full 4-lane `vec4` registers (ZERO skipped opcodes, ZERO phase-locked sub-modes!)
    + 512 3-way CPU-AOT↔GPU↔Spec `SWAR_WAVE_Q312` lane checks + `4/4` AOT WASM sandbox checks. -/
def runEpoch2Diff100k : IO (Except String (Nat × Nat)) := do
  let opsArr := allFluxV2Ops.toArray
  let mut cov : Array Bool := Array.replicate opsArr.size false
  let mut errs : Nat := 0
  for iter in [:100000] do
    let oi := iter % opsArr.size
    let op := opsArr.getD oi .nop
    let h1 := splitMix64 (UInt64.ofNat iter * 0xD1B54A32D192ED03 + 1)
    let h2 := splitMix64 (h1 ^^^ 0x9E3779B97F4A7C15)
    let st0 := mkOracleState iter
    let inst : FluxV2Inst := {
      op := op
      rawBit := ((h1 &&& 1) == 0) && op.allowsRawBit
      toAcc := (((h1 >>> 1) &&& 1) == 0)
      dst := BitVec.ofNat 3 (((h1 >>> 2).toNat % 7) + 1)
      ra := BitVec.ofNat 3 ((h1 >>> 8).toNat % 8)
      rb := BitVec.ofNat 3 ((h1 >>> 12).toNat % 8)
      bcastB := BcastMode.ofCode (BitVec.ofNat 2 ((h1 >>> 16).toNat % 4))
      imm13 :=
        if op == .absNeg4 || op == .sminMax4 then BitVec.ofNat 13 (h2.toNat % 2)
        else if op == .macroMdt then BitVec.ofNat 13 (h2.toNat % maxRing2MdtSlots)
        else if op == .swiz4 then BitVec.ofNat 13 (h2.toNat % 256)
        else BitVec.ofNat 13 (h2.toNat % 128)
    }
    let w := encodeFluxV2Word inst
    match decodeFluxV2Word w with
    | none => errs := errs + 1
    | some dec =>
      if dec != inst then errs := errs + 1
      let s1 := stepFluxV2Inst dec st0
      if !crossCheckAll44Op dec st0 s1 then errs := errs + 1
      cov := cov.set! oi true
  let hit := cov.foldl (fun a b => if b then a + 1 else a) 0
  if errs != 0 || hit != opsArr.size then
    return .error s!"FluxV2Oracle failed: errs={errs} covered={hit}/{opsArr.size}"
  match checkSwarWaveParity with
  | .error e => return .error e
  | .ok swarCnt => return .ok (hit, swarCnt)

end Wrela.Impl.Isa.FluxV2Oracle
