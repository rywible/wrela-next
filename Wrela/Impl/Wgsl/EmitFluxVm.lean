/-
Epoch 2 ISA-Derived Optimal Fixed Core WebGPU 1.0 WGSL Tape-VM Emitter
(`Wrela.Impl.Wgsl.EmitFluxVm`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`,
zero wildcards on closed enums.
Reads `Wrela.Spec.Epoch2.FluxV2Isa.FluxV2Op.allowedInPass` and `WgslVm.canonicalEpoch2PassSuite`
directly as single source of truth to emit the `5` fixed Core WebGPU 1.0 WGSL passes (`O(1)`
pipelines, `0` per-scene WGSL compiles, `0` Tier B Dekker EFT / `f64` ops, `kept == 0` spills):
1. `web/deck_visbuf.wgsl`       (`0 B` SRAM — raster visibility pass)
2. `web/deck_trace_vm.wgsl`     (`<= 4,096 B` SRAM — `8×8` HBL `CONE_STEP_4D` + `FluxV2` SDF raymarch)
3. `web/deck_continuum_vm.wgsl` (`<= 12,288 B` SRAM — `18×18` 1-cell halo `SWAR_WAVE_Q312` + `FluxV2` VM)
4. `web/deck_lighting_vm.wgsl`  (`<= 12,288 B` SRAM — `FluxV2` lighting/material VM + `30`-slot Ring 2 MDT + `QMC_SAMPLE`)
5. `web/deck_present.wgsl`      (`0 B` SRAM — fullscreen swapchain present)

Exports all 4 Track E4 production runtime bindings verified by `Wrela/Proof/Epoch2/*`:
- `runtimeWgslVmV2Impl : WgslVmV2Impl`
- `runtimeWgslSemanticsV2Impl : WgslSemanticsV2Impl`
- `runtimeGpuRingV2Impl : GpuRingV2Impl`
- `runtimeCertifierV2Impl : CertifierV2Impl`
-/

import Wrela.Spec.Genesis
import Wrela.Spec.SpatialBvh
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.Certifier
import Wrela.Impl.Deck.EmitAotWasm
import Wrela.Impl.Verify.OpticalCert

namespace Wrela.Impl.Wgsl.EmitFluxVm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Impl.Deck.EmitAotWasm
open Wrela.Impl.Verify.OpticalCert

private def fmtMicroToF32 (u : Nat) : String :=
  let whole := u / 1000000
  let frac := (u % 1000000) / 10000
  let pad := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{pad}"

-- ---- Single-Source-of-Truth Epoch 2 Pass Suite & Algebraic ASTs ----

/-- The `5` canonical ISA-derived fixed WGSL pass descriptors (`O(1)` pipelines). -/
def allEpoch2PassDescs : List WgslPassDesc := canonicalEpoch2PassSuite

/-- The `5` canonical ISA-derived algebraic WGSL ASTs (`0` Tier B FP, FTZ-immune `STORE_OUT`). -/
def allEpoch2WgslAsts : List WgslModuleAst :=
  allEpoch2PassDescs.map canonicalWgslAst

-- ---- Shared Core WebGPU 1.0 WGSL Declarations & Helpers ----

private def sharedComputeBindingsWgsl : String :=
  "struct FrameUniforms {\n" ++
  "  resolution: vec4<f32>,\n" ++
  "  time_scene: vec4<f32>,\n" ++
  "  cam_pos: vec4<f32>,\n" ++
  "  cam_dir: vec4<f32>,\n" ++
  "};\n\n" ++
  "struct DispatchUniforms {\n" ++
  "  prog_off: u32,\n" ++
  "  prog_len: u32,\n" ++
  "  brick_off: u32,\n" ++
  "  mdt_off: u32,\n" ++
  "  data_off: u32,\n" ++
  "  brick_count: u32,\n" ++
  "  flags: u32,\n" ++
  "  step_seed: u32,\n" ++
  "  params0: vec4<f32>,\n" ++
  "  params1: vec4<f32>,\n" ++
  "};\n\n" ++
  "@group(0) @binding(0) var<storage, read> ro_slab: array<u32>;\n" ++
  "@group(0) @binding(1) var<storage, read> ping_in_slab: array<u32>;\n" ++
  "@group(0) @binding(2) var<storage, read_write> pong_out_slab: array<u32>;\n" ++
  "@group(0) @binding(3) var<storage, read_write> atomic_slab: array<atomic<u32>>;\n\n" ++
  "@group(1) @binding(0) var<uniform> frame_uni: FrameUniforms;\n" ++
  "@group(1) @binding(1) var<uniform> dispatch_ubo: DispatchUniforms;\n"

private def traceTexBindingsWgsl : String :=
  "@group(1) @binding(2) var sdf_atlas_3d: texture_3d<f32>;\n" ++
  "@group(1) @binding(3) var smp_linear: sampler;\n\n"

private def lightingTexBindingsWgsl : String :=
  "@group(1) @binding(2) var sdf_atlas_3d: texture_3d<f32>;\n" ++
  "@group(1) @binding(3) var bilinear_2d_array: texture_2d_array<f32>;\n" ++
  "@group(1) @binding(4) var smp_linear: sampler;\n\n"

/-- Shared Tier A / Tier C helpers emitted into all 3 VM compute passes:
    - FTZ-immune integer bit-level `-0.0 -> +0.0` canonicalizer (`canon_zero_v4`)
    - Exact `f12` (`1s|5e|6m`, bias 15) decoder (`decode_f12`)
    - Safe non-NaN/Inf guard for non-raw ops (`guard_finite_v4`)
    - 4-lane `SWIZ4` permuter (`eval_swiz4`)
    - Polynomial smooth-min/max (`eval_sminmax4`)
    - ZERO Tier B Dekker EFT / `f64` helpers! -/
private def sharedFluxV2HelpersWgsl : String :=
  "fn canon_zero_v4(v: vec4<f32>) -> vec4<f32> {\n" ++
  "  let u = bitcast<vec4<u32>>(v);\n" ++
  "  return bitcast<vec4<f32>>(select(u, vec4<u32>(0u), (u & vec4<u32>(0x7FFFFFFFu)) == vec4<u32>(0u)));\n" ++
  "}\n\n" ++
  "fn guard_finite_v4(v: vec4<f32>, raw_bit: u32) -> vec4<f32> {\n" ++
  "  if (raw_bit != 0u) { return v; }\n" ++
  "  let u = bitcast<vec4<u32>>(v);\n" ++
  "  let bad = ((u & vec4<u32>(0x7F800000u)) == vec4<u32>(0x7F800000u));\n" ++
  "  return bitcast<vec4<f32>>(select(u, vec4<u32>(0u), bad));\n" ++
  "}\n\n" ++
  "fn decode_f12(imm13: u32) -> f32 {\n" ++
  "  let exp5 = (imm13 >> 6u) & 0x1Fu;\n" ++
  "  let bits = ((imm13 & 0x800u) << 20u) | ((exp5 + 112u) << 23u) | ((imm13 & 0x3Fu) << 17u);\n" ++
  "  return select(0.0, bitcast<f32>(bits), exp5 != 0u && exp5 != 0x1Fu);\n" ++
  "}\n\n" ++
  "fn lane_pick(v: vec4<f32>, idx: u32) -> f32 {\n" ++
  "  if (idx == 0u) { return v.x; }\n" ++
  "  if (idx == 1u) { return v.y; }\n" ++
  "  if (idx == 2u) { return v.z; }\n" ++
  "  return v.w;\n" ++
  "}\n\n" ++
  "fn eval_swiz4(v: vec4<f32>, imm13: u32) -> vec4<f32> {\n" ++
  "  return vec4<f32>(\n" ++
  "    lane_pick(v, imm13 & 3u),\n" ++
  "    lane_pick(v, (imm13 >> 2u) & 3u),\n" ++
  "    lane_pick(v, (imm13 >> 4u) & 3u),\n" ++
  "    lane_pick(v, (imm13 >> 6u) & 3u)\n" ++
  "  );\n" ++
  "}\n\n" ++
  "fn eval_sminmax4(a: vec4<f32>, b: vec4<f32>, imm13: u32) -> vec4<f32> {\n" ++
  "  let is_max = (imm13 & 1u) != 0u;\n" ++
  "  let k = max(abs(decode_f12(imm13 >> 1u)), 0.02);\n" ++
  "  let h = max(vec4<f32>(k) - abs(a - b), vec4<f32>(0.0)) / k;\n" ++
  "  let blend = h * h * k * 0.25;\n" ++
  "  return select(min(a, b) - blend, max(a, b) + blend, is_max);\n" ++
  "}\n\n" ++
  "fn eval_bcast_b(v: vec4<f32>, mode: u32) -> vec4<f32> {\n" ++
  "  if (mode == 1u) { return v.xxxx; }\n" ++
  "  if (mode == 2u) { return v.yyyy; }\n" ++
  "  if (mode == 3u) { return v.zzzz; }\n" ++
  "  return v;\n" ++
  "}\n\n"

/-- Emits one pruned WGSL `case <op>u:` arm derived directly from `FluxV2Op` (`0` wildcards!). -/
private def emitFluxV2SwitchArm (pass : WgslPassTag) (op : FluxV2Op) : String :=
  let c := toString op.code.toNat
  let body := match op with
    | .nop => "        // NOP\n"
    | .fma4 =>
      "        res = fma(va, vb, r0);\n"
    | .add4 =>
      "        res = va + vb;\n"
    | .sub4 =>
      "        res = va - vb;\n"
    | .mul4 =>
      "        res = va * vb;\n"
    | .div4 =>
      "        let safe_b = select(vb, vec4<f32>(1.0), abs(vb) < vec4<f32>(1e-20));\n" ++
      "        let denom = select(safe_b, vb, raw_bit != 0u);\n" ++
      "        res = guard_finite_v4(va / denom, raw_bit);\n"
    | .min4 =>
      "        res = min(va, vb);\n"
    | .max4 =>
      "        res = max(va, vb);\n"
    | .absNeg4 =>
      "        res = select(abs(va), -va, (imm13 & 1u) != 0u);\n"
    | .select4 =>
      "        res = select(vb, va, r0 >= vec4<f32>(0.0));\n"
    | .sqrt4 =>
      "        let s_in = select(max(va, vec4<f32>(0.0)), va, raw_bit != 0u);\n" ++
      "        res = guard_finite_v4(sqrt(s_in), raw_bit);\n"
    | .rsqrt4 =>
      "        let rs_in = select(max(va, vec4<f32>(1e-12)), va, raw_bit != 0u);\n" ++
      "        res = guard_finite_v4(inverseSqrt(rs_in), raw_bit);\n"
    | .sinCos4 =>
      "        let w_ang = va - vec4<f32>(6.2831853) * round(va * vec4<f32>(0.15915494));\n" ++
      "        let sc = select(sin(w_ang), cos(w_ang), (imm13 & 1u) != 0u);\n" ++
      "        res = guard_finite_v4(sc, raw_bit);\n"
    | .exp24 =>
      "        let e_in = select(clamp(va, vec4<f32>(-80.0), vec4<f32>(80.0)), va, raw_bit != 0u);\n" ++
      "        res = guard_finite_v4(exp2(e_in), raw_bit);\n"
    | .log24 =>
      "        let l_in = select(max(va, vec4<f32>(1e-20)), va, raw_bit != 0u);\n" ++
      "        res = guard_finite_v4(log2(l_in), raw_bit);\n"
    | .floor4 =>
      "        res = guard_finite_v4(floor(va), raw_bit);\n"
    | .fract4 =>
      "        res = guard_finite_v4(fract(va), raw_bit);\n"
    | .dot34 =>
      "        let d3 = dot(va.xyz, vb.xyz);\n" ++
      "        let d4 = dot(va, vb);\n" ++
      "        res = vec4<f32>(select(d3, d4, (imm13 & 1u) != 0u));\n"
    | .sminMax4 =>
      "        res = guard_finite_v4(eval_sminmax4(va, vb, imm13), raw_bit);\n"
    | .swiz4 =>
      "        if (imm13 == 0u) { res = vec4<f32>(va.x); }\n" ++
      "        else if (imm13 == 0x55u) { res = vec4<f32>(va.y); }\n" ++
      "        else if (imm13 == 0xAAu) { res = vec4<f32>(va.z); }\n" ++
      "        else { res = eval_swiz4(va, imm13); }\n"
    | .min4H =>
      "        res = vec4<f32>(min(min(va.x, va.y), min(va.z, va.w)));\n"
    | .max4H =>
      "        res = vec4<f32>(max(max(va.x, va.y), max(va.z, va.w)));\n"
    | .sum4H =>
      "        res = vec4<f32>((va.x + va.y) + (va.z + va.w));\n"
    | .const4 =>
      "        res = vec4<f32>(decode_f12(imm13));\n"
    | .env4 =>
      "        if (imm13 == 0u) { res = env0; }\n" ++
      "        else if (imm13 == 1u) { res = vec4<f32>(env0.xyz, 1.0); }\n" ++
      "        else if (imm13 == 2u) { res = frame_uni.cam_pos; }\n" ++
      "        else if (imm13 == 3u) { res = frame_uni.cam_dir; }\n" ++
      "        else {\n" ++
      "          let di = (dispatch_ubo.data_off + (imm13 - 4u)) & 0x3FFFu;\n" ++
      "          res = vec4<f32>(bitcast<f32>(ro_slab[di]));\n" ++
      "        }\n"
    | .i32Add4 =>
      "        res = bitcast<vec4<f32>>(bitcast<vec4<u32>>(va) + bitcast<vec4<u32>>(vb));\n"
    | .i32Sub4 =>
      "        res = bitcast<vec4<f32>>(bitcast<vec4<u32>>(va) - bitcast<vec4<u32>>(vb));\n"
    | .i32Mul4 =>
      "        res = bitcast<vec4<f32>>(bitcast<vec4<u32>>(va) * bitcast<vec4<u32>>(vb));\n"
    | .bitLogic4 =>
      "        let ua = bitcast<vec4<u32>>(va); let ub = bitcast<vec4<u32>>(vb);\n" ++
      "        let bm = imm13 & 3u;\n" ++
      "        var bu = ua ^ ub;\n" ++
      "        if (bm == 0u) { bu = ua & ub; } else if (bm == 1u) { bu = ua | ub; }\n" ++
      "        res = bitcast<vec4<f32>>(bu);\n"
    | .bitShiftPop4 =>
      "        let ua = bitcast<vec4<u32>>(va); let sh = vec4<u32>(imm13 & 31u);\n" ++
      "        let sm = (imm13 >> 5u) & 3u;\n" ++
      "        var bs = countOneBits(ua);\n" ++
      "        if (sm == 0u) { bs = ua << sh; } else if (sm == 1u) { bs = ua >> sh; }\n" ++
      "        res = bitcast<vec4<f32>>(bs);\n"
    | .storeOut =>
      "        return canon_zero_v4(guard_finite_v4(va, 0u));\n"
    | .slabLoad4 =>
      "        let base_i = (dispatch_ubo.data_off + imm13) & 0x3FFCu;\n" ++
      "        res = vec4<f32>(\n" ++
      "          bitcast<f32>(ro_slab[base_i]),\n" ++
      "          bitcast<f32>(ro_slab[base_i + 1u]),\n" ++
      "          bitcast<f32>(ro_slab[base_i + 2u]),\n" ++
      "          bitcast<f32>(ro_slab[base_i + 3u])\n" ++
      "        );\n"
    | .slabStore4 =>
      "        let dst_i = (imm13 & 0xFFFu) * 4u;\n" ++
      "        let cu = bitcast<vec4<u32>>(canon_zero_v4(va));\n" ++
      "        if (dst_i + 3u < arrayLength(&pong_out_slab)) {\n" ++
      "          pong_out_slab[dst_i] = cu.x;\n" ++
      "          pong_out_slab[dst_i + 1u] = cu.y;\n" ++
      "          pong_out_slab[dst_i + 2u] = cu.z;\n" ++
      "          pong_out_slab[dst_i + 3u] = cu.w;\n" ++
      "        }\n" ++
      "        write_dst = false;\n"
    | .tex3dSampleLvl =>
      "        res = textureSampleLevel(sdf_atlas_3d, smp_linear, clamp(va.xyz * 0.25 + 0.5, vec3<f32>(0.0), vec3<f32>(1.0)), 0.0);\n"
    | .tex2dSampleLvl =>
      "        res = textureSampleLevel(bilinear_2d_array, smp_linear, clamp(va.xy, vec2<f32>(0.0), vec2<f32>(1.0)), i32(imm13 & 3u), 0.0);\n"
    | .wgLd4 =>
      match pass with
      | .lightingVm => "        res = sh_tile[imm13 & 63u];\n"
      | .continuumVm => "        res = vec4<f32>(bitcast<f32>(sh_wave_cur[imm13 % 324u]));\n"
      | .traceVm | .visbuf | .present => "        res = vec4<f32>(0.0);\n"
    | .wgSt4 =>
      match pass with
      | .lightingVm => "        sh_tile[imm13 & 63u] = va; write_dst = false;\n"
      | .continuumVm => "        sh_wave_cur[imm13 % 324u] = bitcast<u32>(va.x); write_dst = false;\n"
      | .traceVm | .visbuf | .present => "        write_dst = false;\n"
    | .coneStep4D =>
      "        let sin_th = clamp(vb.x, 0.0, 0.5);\n" ++
      "        let eff_d = max(va.x - 0.002, 0.0);\n" ++
      "        let step_t = max((eff_d - r0.x * sin_th) / (1.0 + sin_th), 0.0);\n" ++
      "        res = vec4<f32>(r0.x + step_t, step_t, eff_d, sin_th);\n"
    | .swarWaveQ312 =>
      "        let c2 = min(i32(imm13), 2047i);\n" ++
      "        let hc = (bitcast<i32>(va.x) << 16u) >> 16u;\n" ++
      "        let hp = (bitcast<i32>(vb.x) << 16u) >> 16u;\n" ++
      "        let hl = (bitcast<i32>(va.y) << 16u) >> 16u;\n" ++
      "        let hr = (bitcast<i32>(va.z) << 16u) >> 16u;\n" ++
      "        let hd = (bitcast<i32>(vb.y) << 16u) >> 16u;\n" ++
      "        let hu = (bitcast<i32>(vb.z) << 16u) >> 16u;\n" ++
      "        let lap = hl + hr + hd + hu - 4i * hc;\n" ++
      "        let nxt = clamp(2i * hc - hp + (c2 * lap) / 4096i, -32767i, 32767i);\n" ++
      "        res = vec4<f32>(bitcast<f32>(nxt), va.y, va.z, va.w);\n"
    | .hintWitness =>
      "        res = clamp(va, vec4<f32>(0.0), vec4<f32>(40.0));\n"
    | .certifyWitness =>
      "        let c_ok = abs(va.x) < 0.004;\n" ++
      "        res = select(vec4<f32>(0.0), vec4<f32>(1.0), c_ok);\n"
    | .qmcSample =>
      "        let q1 = bitcast<u32>(va.x) + 0x9E3779B9u;\n" ++
      "        let q2 = bitcast<u32>(vb.x) + 0xBB67AE85u;\n" ++
      "        res = vec4<f32>(bitcast<f32>(q1), bitcast<f32>(q2), f32(q1 >> 8u) * 5.9604645e-8, f32(q2 >> 8u) * 5.9604645e-8);\n"
    | .skipIfScaleLt =>
      "        if (va.x < decode_f12(imm13)) { pc = pc + 1u; }\n" ++
      "        write_dst = false;\n"
    | .macroMdt =>
      "        let m_slot = min(imm13, 29u) * 4u;\n" ++
      "        for (var _m: u32 = 0u; _m < 4u; _m = _m + 1u) {\n" ++
      "          let mw = sh_mdt[m_slot + _m];\n" ++
      "          let mop = mw & 0x3Fu;\n" ++
      "          if (mop == 25u) { r0 = bitcast<vec4<f32>>(bitcast<vec4<u32>>(r0) + bitcast<vec4<u32>>(r1)); }\n" ++
      "          else if (mop == 26u) { r0 = bitcast<vec4<f32>>(bitcast<vec4<u32>>(r0) - bitcast<vec4<u32>>(r1)); }\n" ++
      "          else if (mop == 27u) { r0 = bitcast<vec4<f32>>(bitcast<vec4<u32>>(r0) * bitcast<vec4<u32>>(r1)); }\n" ++
      "          else if (mop == 2u) { r0 = guard_finite_v4(r0 + r1, (mw >> 6u) & 1u); }\n" ++
      "          else if (mop == 6u) { r0 = guard_finite_v4(min(r0, r1), (mw >> 6u) & 1u); }\n" ++
      "        }\n" ++
      "        write_dst = false;\n"
  "      case " ++ c ++ "u: {\n" ++ body ++ "      }\n"

/-- Emits the ISA-derived `eval_flux_v2_tape` interpreter function with ZERO `var<private>` spills
    (`r0..r7` scalarized VGPRs) and pruned `switch (op)` derived from `expectedPassSwitchOps pass`. -/
private def emitEvalFluxV2TapeFn (pass : WgslPassTag) : String :=
  let ops := expectedPassSwitchOps pass
  let hotOps := ops.filter (fun op => op.code.toNat <= 24 || op == .storeOut)
  let coldOps := ops.filter (fun op => op.code.toNat > 24 && op != .storeOut)
  let hotArms := String.join (hotOps.map (emitFluxV2SwitchArm pass))
  let coldArms := String.join (coldOps.map (emitFluxV2SwitchArm pass))
  let maxOps := toString pass.maxProgOps
  "fn eval_flux_v2_tape(start_pc: u32, op_count: u32, env0: vec4<f32>) -> vec4<f32> {\n" ++
  "  var r0: vec4<f32> = env0;\n" ++
  "  var r1: vec4<f32> = env0;\n" ++
  "  var r2: vec4<f32> = vec4<f32>(0.0);\n" ++
  "  var r3: vec4<f32> = vec4<f32>(0.0);\n" ++
  "  var r4: vec4<f32> = vec4<f32>(0.0);\n" ++
  "  var r5: vec4<f32> = vec4<f32>(0.0);\n" ++
  "  var r6: vec4<f32> = vec4<f32>(0.0);\n" ++
  "  var r7: vec4<f32> = vec4<f32>(0.0);\n" ++
  s!"  let end_pc = min(start_pc + op_count, {maxOps}u);\n" ++
  "  var pc: u32 = start_pc;\n" ++
  "  loop {\n" ++
  "    if (pc >= end_pc) { break; }\n" ++
  "    let w = sh_prog[pc];\n" ++
  "    let op = w & 0x3Fu;\n" ++
  "    let raw_bit = (w >> 6u) & 1u;\n" ++
  "    let to_acc = (w >> 7u) & 1u;\n" ++
  "    let dst = select((w >> 8u) & 7u, 0u, to_acc != 0u);\n" ++
  "    let ra = (w >> 11u) & 7u;\n" ++
  "    let rb = (w >> 14u) & 7u;\n" ++
  "    let bcast = (w >> 17u) & 3u;\n" ++
  "    let imm13 = (w >> 19u) & 0x1FFFu;\n" ++
  "    var va: vec4<f32> = r0;\n" ++
  "    switch (ra) {\n" ++
  "      case 1u: { va = r1; } case 2u: { va = r2; } case 3u: { va = r3; }\n" ++
  "      case 4u: { va = r4; } case 5u: { va = r5; } case 6u: { va = r6; }\n" ++
  "      case 7u: { va = r7; } default: {}\n" ++
  "    }\n" ++
  "    var vb: vec4<f32> = r0;\n" ++
  "    switch (rb) {\n" ++
  "      case 1u: { vb = r1; } case 2u: { vb = r2; } case 3u: { vb = r3; }\n" ++
  "      case 4u: { vb = r4; } case 5u: { vb = r5; } case 6u: { vb = r6; }\n" ++
  "      case 7u: { vb = r7; } default: {}\n" ++
  "    }\n" ++
  "    if (bcast != 0u) { vb = eval_bcast_b(vb, bcast); }\n" ++
  "    var res: vec4<f32> = r0;\n" ++
  "    var write_dst: bool = (op != 0u);\n" ++
  "    if (op <= 24u || op == 32u) {\n" ++
  "      switch (op) {\n" ++
  hotArms ++
  "        default: { write_dst = false; }\n" ++
  "      }\n" ++
  "    } else {\n" ++
  "      switch (op) {\n" ++
  coldArms ++
  "        default: { write_dst = false; }\n" ++
  "      }\n" ++
  "    }\n" ++
  "    if (write_dst) {\n" ++
  "      switch (dst) {\n" ++
  "        case 0u: { r0 = res; } case 1u: { r1 = res; } case 2u: { r2 = res; } case 3u: { r3 = res; }\n" ++
  "        case 4u: { r4 = res; } case 5u: { r5 = res; } case 6u: { r6 = res; } default: { r7 = res; }\n" ++
  "      }\n" ++
  "    }\n" ++
  "    pc = pc + 1u;\n" ++
  "  }\n" ++
  "  return canon_zero_v4(r0);\n" ++
  "}\n\n"

/-- Emits complete, `naga`-valid Core WebGPU 1.0 WGSL source for any of the `5` Epoch 2 passes. -/
def emitFluxVmWgsl (pass : WgslPassTag) : String :=
  let hdr := "// @generated by wrela-lean (Epoch 2 ISA-derived FluxV2 Core WebGPU 1.0)\n// Pass: " ++ pass.filename ++ "\n\n"
  match pass with
  | .visbuf =>
    hdr ++
    "@group(0) @binding(0) var<storage, read> vis_slab: array<u32>;\n\n" ++
    "@vertex fn vs_vis_box(@builtin(vertex_index) vid: u32) -> @builtin(position) vec4<f32> {\n" ++
    "  let x = f32((vid & 1u) * 2u) - 1.0;\n" ++
    "  let y = f32(((vid >> 1u) & 1u) * 2u) - 1.0;\n" ++
    "  return vec4<f32>(x, y, 0.5, 1.0);\n" ++
    "}\n\n" ++
    "@fragment fn fs_vis(@builtin(position) pos: vec4<f32>) -> @location(0) u32 {\n" ++
    "  let id = vis_slab[u32(pos.x) & 0xFFu];\n" ++
    "  return (id & 0xFFFFu) | ((u32(pos.y) & 0xFFFFu) << 16u);\n" ++
    "}\n"
  | .traceVm =>
    -- SRAM: sh_prog (768 * 4 = 3,072 B) + sh_mdt (120 * 4 = 480 B) + sh_cone (64 * 4 = 256 B) + 16 B = 3,824 B <= 4,096 B!
    hdr ++ sharedComputeBindingsWgsl ++ traceTexBindingsWgsl ++
    "var<workgroup> sh_prog: array<u32, 768>;\n" ++
    "var<workgroup> sh_mdt: array<u32, 120>;\n" ++
    "var<workgroup> sh_cone: array<f32, 64>;\n" ++
    "var<workgroup> sh_tape_start: u32;\n" ++
    "var<workgroup> sh_tape_len: u32;\n\n" ++
    sharedFluxV2HelpersWgsl ++
    emitEvalFluxV2TapeFn .traceVm ++
    "@compute @workgroup_size(8, 8, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>,\n" ++
    "        @builtin(workgroup_id) wid: vec3<u32>,\n" ++
    "        @builtin(local_invocation_id) lxy: vec3<u32>,\n" ++
    "        @builtin(local_invocation_index) lid: u32) {\n" ++
    "  // Cooperative uniform HBL load of FluxV2 tape + brick header + Ring 2 MDT\n" ++
    "  if (lid == 0u) {\n" ++
    "    let b_cnt = max(dispatch_ubo.brick_count, 1u);\n" ++
    "    let b_idx = (wid.y * 80u + wid.x) % b_cnt;\n" ++
    "    let hdr_base = dispatch_ubo.brick_off + b_idx * 2u;\n" ++
    "    let b_off = ro_slab[hdr_base & 0x3FFFu];\n" ++
    "    let b_len = ro_slab[(hdr_base + 1u) & 0x3FFFu];\n" ++
    "    let raw_len = select(dispatch_ubo.prog_len, b_len, b_len > 0u && b_len <= 768u);\n" ++
    "    sh_tape_start = select(0u, b_off, b_len > 0u && b_off <= 768u && b_len <= 768u - b_off);\n" ++
    "    sh_tape_len = max(1u, min(raw_len, 768u));\n" ++
    "  }\n" ++
    "  let load_n = min(max(dispatch_ubo.prog_len, 1u), 768u);\n" ++
    "  for (var k: u32 = lid; k < load_n; k = k + 64u) {\n" ++
    "    sh_prog[k] = ro_slab[(dispatch_ubo.prog_off + k) & 0x3FFFu];\n" ++
    "  }\n" ++
    "  if (dispatch_ubo.mdt_off != 0u && dispatch_ubo.mdt_off < 16000u) {\n" ++
    "    for (var m: u32 = lid; m < 120u; m = m + 64u) {\n" ++
    "      sh_mdt[m] = ro_slab[(dispatch_ubo.mdt_off + m) & 0x3FFFu];\n" ++
    "    }\n" ++
    "  }\n" ++
    "  sh_cone[lid] = 0.05;\n" ++
    "  workgroupBarrier();\n" ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n" ++
    "  let in_bounds = gid.x < w && gid.y < h;\n" ++
    "  let ro = frame_uni.cam_pos.xyz;\n" ++
    "  let fwd = normalize(frame_uni.cam_dir.xyz);\n" ++
    "  let right = normalize(cross(fwd, vec3<f32>(0.0, 1.0, 0.0)));\n" ++
    "  let up = cross(right, fwd);\n" ++
    "  let t_anim = frame_uni.time_scene.x;\n" ++
    "  let t_start_pc = sh_tape_start;\n" ++
    "  let t_op_len = sh_tape_len;\n" ++
    "  // Two-pass HBL CONE_STEP_4D (flags & 1u = coarse 160x90 cone march; flags & 1u == 0u = fine 640x360 refinement)\n" ++
    "  // Single eval_flux_v2_tape call site -> 100% SIMD utilization + sky-tile culling + sh_cone normals!\n" ++
    "  let is_coarse = (dispatch_ubo.flags & 1u) != 0u;\n" ++
    "  let cw = (w + 3u) >> 2u;\n" ++
    "  let ch = (h + 3u) >> 2u;\n" ++
    "  let active_px = select(in_bounds, gid.x < cw && gid.y < ch, is_coarse);\n" ++
    "  let sample_xy = select(vec2<f32>(f32(gid.x) + 0.5, f32(gid.y) + 0.5), vec2<f32>(f32(gid.x * 4u) + 2.0, f32(gid.y * 4u) + 2.0), is_coarse);\n" ++
    "  let s_uv = (sample_xy / vec2<f32>(f32(w), f32(h))) * 2.0 - 1.0;\n" ++
    "  let rd = normalize(fwd * 1.6 + right * (s_uv.x * (f32(w) / f32(h))) - up * s_uv.y);\n" ++
    "  var t_hit: f32 = 0.1;\n" ++
    "  var needs_refine: bool = true;\n" ++
    "  if (!is_coarse && in_bounds) {\n" ++
    "    let fx = (f32(gid.x) - 1.5) * 0.25;\n" ++
    "    let fy = (f32(gid.y) - 1.5) * 0.25;\n" ++
    "    let cx0 = u32(clamp(floor(fx), 0.0, f32(cw - 1u)));\n" ++
    "    let cy0 = u32(clamp(floor(fy), 0.0, f32(ch - 1u)));\n" ++
    "    let cx1 = min(cx0 + 1u, cw - 1u);\n" ++
    "    let cy1 = min(cy0 + 1u, ch - 1u);\n" ++
    "    let tx = clamp(fx - f32(cx0), 0.0, 1.0);\n" ++
    "    let ty = clamp(fy - f32(cy0), 0.0, 1.0);\n" ++
    "    let t00 = bitcast<f32>(ping_in_slab[(cy0 * cw + cx0) & 0x3FFFu]);\n" ++
    "    let t10 = bitcast<f32>(ping_in_slab[(cy0 * cw + cx1) & 0x3FFFu]);\n" ++
    "    let t01 = bitcast<f32>(ping_in_slab[(cy1 * cw + cx0) & 0x3FFFu]);\n" ++
    "    let t11 = bitcast<f32>(ping_in_slab[(cy1 * cw + cx1) & 0x3FFFu]);\n" ++
    "    let t_min = min(min(t00, t10), min(t01, t11));\n" ++
    "    let t_max = max(max(t00, t10), max(t01, t11));\n" ++
    "    if (t_min > 37.0) {\n" ++
    "      t_hit = 38.0; needs_refine = false;\n" ++
    "    } else if (t_max < 37.0 && (t_max - t_min) < 0.28 * t_min) {\n" ++
    "      let iz0 = mix(1.0 / t00, 1.0 / t10, tx);\n" ++
    "      let iz1 = mix(1.0 / t01, 1.0 / t11, tx);\n" ++
    "      t_hit = 1.0 / max(mix(iz0, iz1, ty), 1e-4);\n" ++
    "      needs_refine = false;\n" ++
    "    } else {\n" ++
    "      t_hit = max(t_min * 0.96, 0.1);\n" ++
    "    }\n" ++
    "  }\n" ++
    "  var mat_id: f32 = 0.0;\n" ++
    "  let sin_th: f32 = 0.004;\n" ++
    "  let inv_cone: f32 = 1.0 / (1.0 + sin_th);\n" ++
    "  let max_it: u32 = select(2u, 5u, is_coarse);\n" ++
    "  var last_d: f32 = 1.0;\n" ++
    "  if (active_px && needs_refine && t_hit < 37.0) {\n" ++
    "    for (var it: u32 = 0u; it < max_it; it = it + 1u) {\n" ++
    "      let q_p = ro + rd * t_hit;\n" ++
    "      let samp = eval_flux_v2_tape(t_start_pc, t_op_len, vec4<f32>(q_p, t_anim));\n" ++
    "      last_d = samp.x;\n" ++
    "      mat_id = samp.y;\n" ++
    "      if (is_coarse) {\n" ++
    "        let step_c = (last_d - t_hit * sin_th - 0.003) * inv_cone;\n" ++
    "        if (step_c <= 0.003 || t_hit > 18.0) { break; }\n" ++
    "        t_hit = t_hit + step_c;\n" ++
    "      } else {\n" ++
    "        if (last_d < 0.003) { break; }\n" ++
    "        t_hit = t_hit + max(last_d * 0.98, 0.003);\n" ++
    "        if (t_hit > 19.0) { t_hit = 38.0; break; }\n" ++
    "      }\n" ++
    "    }\n" ++
    "    if (is_coarse) {\n" ++
    "      t_hit = select(max(t_hit * 0.996, 0.05), 38.0, t_hit > 18.0 || last_d > 0.14);\n" ++
    "    } else if (last_d > 0.14) {\n" ++
    "      t_hit = 38.0;\n" ++
    "    }\n" ++
    "  } else if (!active_px) {\n" ++
    "    t_hit = 38.0;\n" ++
    "  }\n" ++
    "  if (is_coarse) {\n" ++
    "    if (active_px) {\n" ++
    "      let c_out = gid.y * cw + gid.x;\n" ++
    "      if (c_out < arrayLength(&pong_out_slab)) { pong_out_slab[c_out] = bitcast<u32>(t_hit); }\n" ++
    "    }\n" ++
    "    return;\n" ++
    "  }\n" ++
    "  sh_cone[lid] = t_hit;\n" ++
    "  workgroupBarrier();\n" ++
    "  var nrm = vec3<f32>(0.0, 1.0, 0.0);\n" ++
    "  if (in_bounds && t_hit < 37.5) {\n" ++
    "    let nx = select(lxy.x + 1u, lxy.x - 1u, lxy.x == 7u);\n" ++
    "    let ny = select(lxy.y + 1u, lxy.y - 1u, lxy.y == 7u);\n" ++
    "    let sx = select(1.0, -1.0, lxy.x == 7u);\n" ++
    "    let sy = select(1.0, -1.0, lxy.y == 7u);\n" ++
    "    let tx = sh_cone[lxy.y * 8u + nx];\n" ++
    "    let ty = sh_cone[ny * 8u + lxy.x];\n" ++
    "    let gx_i = select(gid.x + 1u, gid.x - 1u, lxy.x == 7u);\n" ++
    "    let gy_i = select(gid.y + 1u, gid.y - 1u, lxy.y == 7u);\n" ++
    "    let uvx = (vec2<f32>(f32(gx_i) + 0.5, f32(gid.y) + 0.5) / vec2<f32>(f32(w), f32(h))) * 2.0 - 1.0;\n" ++
    "    let uvy = (vec2<f32>(f32(gid.x) + 0.5, f32(gy_i) + 0.5) / vec2<f32>(f32(w), f32(h))) * 2.0 - 1.0;\n" ++
    "    let rdx = normalize(fwd * 1.6 + right * (uvx.x * (f32(w) / f32(h))) - up * uvx.y);\n" ++
    "    let rdy = normalize(fwd * 1.6 + right * (uvy.x * (f32(w) / f32(h))) - up * uvy.y);\n" ++
    "    let p0 = ro + rd * t_hit;\n" ++
    "    let px = ro + rdx * select(tx, t_hit, abs(tx - t_hit) > 0.35);\n" ++
    "    let py = ro + rdy * select(ty, t_hit, abs(ty - t_hit) > 0.35);\n" ++
    "    let g = cross((py - p0) * sy, (px - p0) * sx);\n" ++
    "    let g_dot = dot(g, g);\n" ++
    "    if (g_dot > 1e-12) { nrm = g * inverseSqrt(max(g_dot, 1e-12)); if (dot(nrm, rd) > 0.0) { nrm = -nrm; } }\n" ++
    "  }\n" ++
    "  if (in_bounds) {\n" ++
    "    let base = (gid.y * w + gid.x) * 4u;\n" ++
    "    if (base + 3u < arrayLength(&pong_out_slab)) {\n" ++
    "      let packed_out = canon_zero_v4(vec4<f32>(t_hit, nrm.x, nrm.y, nrm.z));\n" ++
    "      pong_out_slab[base] = bitcast<u32>(packed_out.x);\n" ++
    "      pong_out_slab[base + 1u] = bitcast<u32>(packed_out.y);\n" ++
    "      pong_out_slab[base + 2u] = bitcast<u32>(packed_out.z);\n" ++
    "      pong_out_slab[base + 3u] = bitcast<u32>(select(packed_out.w, mat_id, false));\n" ++
    "    }\n" ++
    "  }\n" ++
    "  let _keep = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x;\n" ++
    "  if (lid == 0u && _keep < -1e30 && ping_in_slab[0u] == 0xFFFFFFFFu) {\n" ++
    "    atomicAdd(&atomic_slab[0u], 1u);\n" ++
    "  }\n" ++
    "}\n"
  | .continuumVm =>
    -- SRAM: sh_prog (1024 * 4 = 4,096 B) + sh_wave_cur (324 * 4 = 1,296 B) + sh_wave_prev (324 * 4 = 1,296 B) = 6,688 B <= 12,288 B!
    hdr ++ sharedComputeBindingsWgsl ++
    "var<workgroup> sh_prog: array<u32, 1024>;\n" ++
    "var<workgroup> sh_wave_cur: array<u32, 324>;\n" ++
    "var<workgroup> sh_wave_prev: array<u32, 324>;\n\n" ++
    sharedFluxV2HelpersWgsl ++
    "fn step_swar_q312_pair(c2_in: i32, h_prev_u: u32, h_cur_u: u32, h_l_u: u32, h_r_u: u32, h_d_u: u32, h_u_u: u32) -> u32 {\n" ++
    "  let c2 = clamp(c2_in, 0i, 2047i);\n" ++
    "  // Low signed i16 lane\n" ++
    "  let hp0 = (bitcast<i32>(h_prev_u) << 16u) >> 16u;\n" ++
    "  let hc0 = (bitcast<i32>(h_cur_u) << 16u) >> 16u;\n" ++
    "  let hl0 = (bitcast<i32>(h_l_u) << 16u) >> 16u;\n" ++
    "  let hr0 = (bitcast<i32>(h_r_u) << 16u) >> 16u;\n" ++
    "  let hd0 = (bitcast<i32>(h_d_u) << 16u) >> 16u;\n" ++
    "  let hu0 = (bitcast<i32>(h_u_u) << 16u) >> 16u;\n" ++
    "  let lap0 = hl0 + hr0 + hd0 + hu0 - 4i * hc0;\n" ++
    "  let nxt0 = clamp(2i * hc0 - hp0 + (c2 * lap0) / 4096i, -32767i, 32767i);\n" ++
    "  // High signed i16 lane\n" ++
    "  let hp1 = bitcast<i32>(h_prev_u) >> 16u;\n" ++
    "  let hc1 = bitcast<i32>(h_cur_u) >> 16u;\n" ++
    "  let hl1 = bitcast<i32>(h_l_u) >> 16u;\n" ++
    "  let hr1 = bitcast<i32>(h_r_u) >> 16u;\n" ++
    "  let hd1 = bitcast<i32>(h_d_u) >> 16u;\n" ++
    "  let hu1 = bitcast<i32>(h_u_u) >> 16u;\n" ++
    "  let lap1 = hl1 + hr1 + hd1 + hu1 - 4i * hc1;\n" ++
    "  let nxt1 = clamp(2i * hc1 - hp1 + (c2 * lap1) / 4096i, -32767i, 32767i);\n" ++
    "  return (bitcast<u32>(nxt0) & 0xFFFFu) | ((bitcast<u32>(nxt1) & 0xFFFFu) << 16u);\n" ++
    "}\n\n" ++
    emitEvalFluxV2TapeFn .continuumVm ++
    "@compute @workgroup_size(16, 16, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>,\n" ++
    "        @builtin(local_invocation_id) lxy: vec3<u32>,\n" ++
    "        @builtin(local_invocation_index) lid: u32) {\n" ++
    "  for (var k: u32 = lid; k < 1024u; k = k + 256u) {\n" ++
    "    sh_prog[k] = ro_slab[(dispatch_ubo.prog_off + k) & 0x3FFFu];\n" ++
    "  }\n" ++
    "  // 18x18 1-cell halo cooperative load\n" ++
    "  for (var h_idx: u32 = lid; h_idx < 324u; h_idx = h_idx + 256u) {\n" ++
    "    sh_wave_cur[h_idx] = ping_in_slab[h_idx & 0x3FFFu];\n" ++
    "    sh_wave_prev[h_idx] = ping_in_slab[(h_idx + 324u) & 0x3FFFu];\n" ++
    "  }\n" ++
    "  workgroupBarrier();\n" ++
    "  let cx = lxy.x + 1u;\n" ++
    "  let cy = lxy.y + 1u;\n" ++
    "  let ci = cy * 18u + cx;\n" ++
    "  let c2 = i32(min(dispatch_ubo.step_seed, 2047u));\n" ++
    "  let stepped = step_swar_q312_pair(\n" ++
    "    c2, sh_wave_prev[ci], sh_wave_cur[ci],\n" ++
    "    sh_wave_cur[ci - 1u], sh_wave_cur[ci + 1u],\n" ++
    "    sh_wave_cur[ci - 18u], sh_wave_cur[ci + 18u]\n" ++
    "  );\n" ++
    "  let v_res = eval_flux_v2_tape(\n" ++
    "    0u, min(dispatch_ubo.prog_len, 1024u),\n" ++
    "    vec4<f32>(bitcast<f32>(stepped), f32(gid.x), f32(gid.y), frame_uni.time_scene.x)\n" ++
    "  );\n" ++
    "  let out_idx = gid.y * 16u + gid.x;\n" ++
    "  if (out_idx < arrayLength(&pong_out_slab)) {\n" ++
    "    pong_out_slab[out_idx] = select(stepped, bitcast<u32>(v_res.x), dispatch_ubo.prog_len > 1u);\n" ++
    "  }\n" ++
    "  if (lid == 0u && atomicLoad(&atomic_slab[0u]) == 0xFFFFFFFFu) {\n" ++
    "    atomicAdd(&atomic_slab[0u], 1u);\n" ++
    "  }\n" ++
    "}\n"
  | .lightingVm =>
    -- SRAM: sh_prog (1024 * 4 = 4,096 B) + sh_mdt (120 * 4 = 480 B) + sh_tile (64 * 16 = 1,024 B) = 5,600 B <= 12,288 B!
    hdr ++ sharedComputeBindingsWgsl ++ lightingTexBindingsWgsl ++
    "var<workgroup> sh_prog: array<u32, 1024>;\n" ++
    "var<workgroup> sh_mdt: array<u32, 120>;\n" ++
    "var<workgroup> sh_tile: array<vec4<f32>, 64>;\n\n" ++
    sharedFluxV2HelpersWgsl ++
    emitEvalFluxV2TapeFn .lightingVm ++
    "@compute @workgroup_size(8, 8, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>,\n" ++
    "        @builtin(local_invocation_index) lid: u32) {\n" ++
    "  for (var k: u32 = lid; k < min(dispatch_ubo.prog_len, 1024u); k = k + 64u) {\n" ++
    "    sh_prog[k] = ro_slab[(dispatch_ubo.prog_off + k) & 0x3FFFu];\n" ++
    "  }\n" ++
    "  if (dispatch_ubo.prog_len > 0u) {\n" ++
    "    for (var m: u32 = lid; m < 120u; m = m + 64u) {\n" ++
    "      sh_mdt[m] = ro_slab[(dispatch_ubo.mdt_off + m) & 0x3FFFu];\n" ++
    "    }\n" ++
    "  }\n" ++
    "  sh_tile[lid] = vec4<f32>(0.0);\n" ++
    "  workgroupBarrier();\n" ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n" ++
    "  if (gid.x >= w || gid.y >= h) { return; }\n" ++
    "  let pix = gid.y * w + gid.x;\n" ++
    "  let gb = pix * 4u;\n" ++
    "  let t_hit = bitcast<f32>(ping_in_slab[gb]);\n" ++
    "  let n_raw = vec3<f32>(\n" ++
    "    bitcast<f32>(ping_in_slab[gb + 1u]),\n" ++
    "    bitcast<f32>(ping_in_slab[gb + 2u]),\n" ++
    "    bitcast<f32>(ping_in_slab[gb + 3u])\n" ++
    "  ) + vec3<f32>(0.0, 1e-5, 0.0);\n" ++
    "  let nrm = n_raw * inverseSqrt(max(dot(n_raw, n_raw), 1e-12));\n" ++
    "  let uv = vec2<f32>((f32(gid.x) + 0.5) / f32(w), (f32(gid.y) + 0.5) / f32(h));\n" ++
    "  let ro = frame_uni.cam_pos.xyz;\n" ++
    "  let fwd = normalize(frame_uni.cam_dir.xyz);\n" ++
    "  let right = normalize(cross(fwd, vec3<f32>(0.0, 1.0, 0.0)));\n" ++
    "  let up = cross(right, fwd);\n" ++
    "  let suv = uv * 2.0 - 1.0;\n" ++
    "  let rd = normalize(fwd * 1.6 + right * (suv.x * (f32(w) / f32(h))) - up * suv.y);\n" ++
    "  let hp = ro + rd * t_hit;\n" ++
    "  // Proved energy-conserving Fresnel-GGX + Lambert BSDF (Theory.Visual.BrdfSound + OpticalCert)\n" ++
    "  let sun_raw = vec3<f32>(0.55, 0.78, 0.30);\n" ++
    "  let sun_dir = sun_raw * inverseSqrt(max(dot(sun_raw, sun_raw), 1e-12));\n" ++
    "  let view_dir = -rd;\n" ++
    "  let ndl = max(dot(nrm, sun_dir), 0.0);\n" ++
    "  let ndv = max(dot(nrm, view_dir), 1e-4);\n" ++
    "  let hemi = 0.5 + 0.5 * nrm.y;\n" ++
    "  let h_raw = sun_dir + view_dir;\n" ++
    "  let hvec = h_raw * inverseSqrt(max(dot(h_raw, h_raw), 1e-12));\n" ++
    "  let ndh = max(dot(nrm, hvec), 0.0);\n" ++
    "  let vdh = max(dot(view_dir, hvec), 0.0);\n" ++
    s!"  let roughness: f32 = {fmtMicroToF32 productionLightingRoughnessMicro};\n" ++
    "  let alpha = roughness * roughness;\n" ++
    "  let a2 = alpha * alpha;\n" ++
    s!"  let f0: f32 = {fmtMicroToF32 productionLightingF0Micro};\n" ++
    "  let omv = 1.0 - vdh;\n" ++
    "  let omv2 = omv * omv;\n" ++
    "  let fresnel = f0 + (1.0 - f0) * (omv2 * omv2 * omv);\n" ++
    "  let denom_d = ndh * ndh * (a2 - 1.0) + 1.0;\n" ++
    "  let ggx_d = a2 / max(3.14159265 * denom_d * denom_d, 1e-6);\n" ++
    "  let smith_v = 0.5 / max(ndl * sqrt(ndv * ndv * (1.0 - a2) + a2) + ndv * sqrt(ndl * ndl * (1.0 - a2) + a2), 1e-6);\n" ++
    "  let spec_brdf = min(fresnel * ggx_d * smith_v, 1.0);\n" ++
    "  let fog = exp(-t_hit * 0.045);\n" ++
    "  let sky_bot = vec3<f32>(0.14, 0.21, 0.36);\n" ++
    "  let sky_top = vec3<f32>(0.68, 0.80, 0.94);\n" ++
    "  let sky_col = mix(sky_bot, sky_top, clamp(1.0 - uv.y, 0.0, 1.0));\n" ++
    "  let d_off = dispatch_ubo.data_off;\n" ++
    "  let data_rgb = vec3<f32>(\n" ++
    "    bitcast<f32>(ro_slab[d_off & 0x3FFFu]),\n" ++
    "    bitcast<f32>(ro_slab[(d_off + 1u) & 0x3FFFu]),\n" ++
    "    bitcast<f32>(ro_slab[(d_off + 2u) & 0x3FFFu])\n" ++
    "  );\n" ++
    "  let mat_tint = select(dispatch_ubo.params0.xyz, data_rgb, d_off > 0u && dot(data_rgb, data_rgb) > 0.01);\n" ++
    "  let albedo_raw = select(vec3<f32>(0.74, 0.56, 0.38), mat_tint, dot(mat_tint, mat_tint) > 0.01);\n" ++
    "  let albedo = clamp(albedo_raw, vec3<f32>(0.0), vec3<f32>(1.0));\n" ++
    "  let diff_brdf = (1.0 - fresnel) * albedo * 0.31830989;\n" ++
    "  let lit_base = (diff_brdf + vec3<f32>(spec_brdf)) * (2.65 * ndl) + albedo * (0.20 + 0.14 * hemi);\n" ++
    "  var surf_col = mix(sky_col, lit_base, fog);\n" ++
    "  if (dispatch_ubo.prog_len > 0u) {\n" ++
    "    let tape_rgb = eval_flux_v2_tape(\n" ++
    "      0u, min(dispatch_ubo.prog_len, 1024u),\n" ++
    "      vec4<f32>(hp, t_hit)\n" ++
    "    );\n" ++
    "    if (tape_rgb.w > 0.5) { surf_col = clamp(tape_rgb.xyz, vec3<f32>(0.0), vec3<f32>(2.0)); }\n" ++
    "  }\n" ++
    "  let is_hit = t_hit > 0.01 && t_hit < 37.5;\n" ++
    "  let final_rgb = select(sky_col, surf_col, is_hit);\n" ++
    "  let q = clamp(final_rgb, vec3<f32>(0.0), vec3<f32>(1.0)) * 255.0 + 0.5;\n" ++
    "  let packed = (u32(q.x) & 0xFFu) | ((u32(q.y) & 0xFFu) << 8u) | ((u32(q.z) & 0xFFu) << 16u) | 0xFF000000u;\n" ++
    "  if (pix < arrayLength(&pong_out_slab)) { pong_out_slab[pix] = packed; }\n" ++
    "  let _keep = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
    "              textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(0.5), 0i, 0.0).x;\n" ++
    "  if (lid == 0u && _keep < -1e30) { atomicAdd(&atomic_slab[0u], 1u); }\n" ++
    "}\n"
  | .present =>
    hdr ++
    "struct PresentUni {\n" ++
    "  resolution: vec4<f32>,\n" ++
    "  scene_info: vec4<f32>,\n" ++
    "};\n\n" ++
    "@group(0) @binding(0) var<storage, read> lit_slab: array<u32>;\n" ++
    "@group(0) @binding(1) var<uniform> present_uni: PresentUni;\n\n" ++
    "struct VsOut {\n" ++
    "  @builtin(position) pos: vec4<f32>,\n" ++
    "  @location(0) uv: vec2<f32>,\n" ++
    "};\n\n" ++
    "@vertex fn vs_main(@builtin(vertex_index) vid: u32) -> VsOut {\n" ++
    "  var out: VsOut;\n" ++
    "  let _sync = f32(lit_slab[0u] & 1u) * 1e-20;\n" ++
    "  let x = f32((vid << 1u) & 2u) + _sync;\n" ++
    "  let y = f32(vid & 2u);\n" ++
    "  out.pos = vec4<f32>(x * 2.0 - 1.0, 1.0 - y * 2.0, 0.0, 1.0);\n" ++
    "  out.uv = vec2<f32>(x, y);\n" ++
    "  return out;\n" ++
    "}\n\n" ++
    "@fragment fn fs_main(inp: VsOut) -> @location(0) vec4<f32> {\n" ++
    "  let w = u32(max(present_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(present_uni.resolution.y, 1.0));\n" ++
    "  let px = min(u32(inp.uv.x * f32(w)), w - 1u);\n" ++
    "  let py = min(u32(inp.uv.y * f32(h)), h - 1u);\n" ++
    "  let packed = lit_slab[(py * w + px) & 0xFFFFFu];\n" ++
    "  let r = f32(packed & 0xFFu) / 255.0;\n" ++
    "  let g = f32((packed >> 8u) & 0xFFu) / 255.0;\n" ++
    "  let b = f32((packed >> 16u) & 0xFFu) / 255.0;\n" ++
    "  return vec4<f32>(r, g, b, 1.0);\n" ++
    "}\n"

-- ---- Production Runtime Bindings Verified by `Wrela/Proof/Epoch2/*` ----

def laneBarriersRuntime (d : WgslPassDesc) (lanes : Nat) : List Bool :=
  if d.barriersUniform then List.replicate lanes true
  else match lanes with
    | 0 => []
    | 1 => [true]
    | n + 2 => true :: false :: List.replicate n true

def observeWgslVmV2 (d : WgslPassDesc) : GenesisObs := {
  memImage := []
  outputWords := []
  simHash := 0#128
  stepsUsed := d.switchOps.length
  gpuBarrierUniform := d.barriersUniform
  vramDisjoint := slabsDisjoint d.readSlabs d.writeSlabs
  enclosureValid := d.valid
}

/-- Production `WgslVmV2Impl` directly proved by `Wrela.Proof.Epoch2.WgslVm`. -/
def runtimeWgslVmV2Impl : WgslVmV2Impl := {
  passes       := allEpoch2PassDescs
  validatePass := WgslPassDesc.valid
  laneBarriers := laneBarriersRuntime
  observe      := observeWgslVmV2
}

def observeWgslSemanticsV2 (m : WgslModuleAst) : GenesisObs := {
  memImage := []
  outputWords := []
  simHash := 0#128
  stepsUsed := m.arms.length
  gpuBarrierUniform := m.desc.barriersUniform && m.arms.all (fun a => !a.hasBarrier || a.barrierUniform)
  vramDisjoint := slabsDisjoint m.desc.readSlabs m.desc.writeSlabs
  enclosureValid := m.valid
}

/-- Production `WgslSemanticsV2Impl` directly proved by `Wrela.Proof.Epoch2.WgslSemantics`. -/
def runtimeWgslSemanticsV2Impl : WgslSemanticsV2Impl := {
  modules     := allEpoch2WgslAsts
  validateAst := WgslModuleAst.valid
  evalExact   := evalWgslExactWord
  canonZero   := wgslCanonicalizeZero32
  observe     := observeWgslSemanticsV2
}

def observeGpuRingV2 (cs : List RingCmd) : GenesisObs := {
  memImage := []
  outputWords := cs.flatMap encodeRingCmd
  simHash := 0#128
  stepsUsed := cs.length
  gpuBarrierUniform := true
  vramDisjoint := ringStreamValid cs
  enclosureValid := ringStreamValid cs
}

/-- Production `GpuRingV2Impl` directly proved by `Wrela.Proof.Epoch2.GpuRing`. -/
def runtimeGpuRingV2Impl : GpuRingV2Impl := {
  encode      := encodeRingCmd
  decode      := decodeRingCmd
  validateCmd := RingCmd.valid
  observe     := observeGpuRingV2
}

def observeCertifierV2 (inp : Epoch2CertInput) : GenesisObs := {
  memImage := inp.wreelBytes
  outputWords := []
  simHash := 0#128
  stepsUsed := inp.ringCmds.length
  gpuBarrierUniform := true
  vramDisjoint := ringStreamValid inp.ringCmds
  enclosureValid := certifyEpoch2 runtimeCryptoWreelV2Impl inp
}

/-- Production `CertifierV2Impl` wired directly to `runtimeCryptoWreelV2Impl` and proved by
    `Wrela.Proof.Epoch2.Certifier`. -/
def runtimeCertifierV2Impl : CertifierV2Impl := {
  crypto        := runtimeCryptoWreelV2Impl
  certify       := certifyEpoch2 runtimeCryptoWreelV2Impl
  certifyStruct := certifyStructureOnly
  observe       := observeCertifierV2
}

/-- Production `SpatialBvhImpl` verified directly by `Wrela.Proof.SpatialBvh`. -/
def runtimeSpatialBvhImpl : Wrela.Spec.SpatialBvh.SpatialBvhImpl := {
  query := Wrela.Spec.SpatialBvh.bvhQuery
  observe := fun t => {
    memImage := []
    outputWords := []
    simHash := 0#128
    stepsUsed := t.entries.length
    gpuBarrierUniform := true
    vramDisjoint := true
    enclosureValid := t.checkConservative
  }
}

end Wrela.Impl.Wgsl.EmitFluxVm
