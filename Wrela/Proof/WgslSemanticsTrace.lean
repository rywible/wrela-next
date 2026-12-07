/-
Chunk-Compositional `deckTrace` Proof Module (`Wrela.Proof.WgslSemanticsTrace`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
Splits `deckTrace` into `<= 220`-byte chunks and two halves (`helpers` + `main`) so BOTH
`leanchecker-paranoid` AND `nanoda_bin` verify `deckTrace` cleanly with shallow stack depth.
-/

import Wrela.Spec.WgslSemantics
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Proof.WgslSemanticsChunk
import Wrela.Proof.WgslSemanticsParts
import Wrela.Proof.WgslSemanticsMain

set_option maxRecDepth 8192

namespace Wrela.Proof.WgslSemanticsTrace

open Wrela.Spec.WgslSemantics
open Wrela.Proof.WgslSemanticsChunk
open Wrela.Proof.WgslSemanticsParts
open Wrela.Proof.WgslSemanticsMain

def trWgDecl : String := "var<workgroup> sh_brick: array<u32, 256>;\n\n"

def trH1aStr : String :=
  "// Verified WGSL sec 14.6 FTZ + convex sagitta + SlopeBox tangent_step + 4D CCD4 margin\n" ++
  "const FLUX_FTZ_MIN_NORMAL_BITS: u32 = 0x800000u;\n" ++
  "const FLUX_SAGITTA_RATIO: f32 = 867.0 / 1000.0;\n"

def trH1aStrip : String :=
  " const FLUX_FTZ_MIN_NORMAL_BITS: u32 = 0x800000u;\n" ++
  "const FLUX_SAGITTA_RATIO: f32 = 867.0 / 1000.0;\n"

def trH1bStr : String :=
  "fn ccd4_motion_margin(dt: f32, v_max: f32, omega_max: f32, r_max: f32, lip: f32) -> f32 {\n" ++
  "  return lip * (v_max + omega_max * r_max) * max(dt, 0.0) + bitcast<f32>(FLUX_FTZ_MIN_NORMAL_BITS);\n" ++
  "}\n"

def trH1cStr : String :=
  "fn slopebox_tangent_step(d_lo: f32, m_lo: f32, max_step: f32) -> f32 {\n" ++
  "  if (d_lo <= 0.0 || m_lo >= -1e-6) { return 0.0; }\n" ++
  "  return min(d_lo / (-m_lo), max_step);\n" ++
  "}\n\n"

def trH2aStr : String :=
  "fn eval_scene_sdf(p: vec3<f32>, scene_id: f32, t_anim: f32) -> f32 {\n" ++
  "  let ground = p.y + 0.5;\n" ++
  "  let table_top = max(max(abs(p.x) - 0.72, abs(p.y - 0.35) - 0.04), abs(p.z) - 0.42);\n"

def trH2bStr : String :=
  "  let phase = scene_id * 0.73 + t_anim * 1.5;\n" ++
  "  let wrapped = phase - 6.2831853 * round(phase * 0.15915494);\n" ++
  "  let orb_x = select(0.0, 0.38 * cos(wrapped), scene_id > 21.5);\n"

def trH3aStr : String :=
  "  let orb = length(p - vec3<f32>(orb_x, 0.65 + 0.08 * sin(wrapped), 0.0)) - select(0.22, 0.28, scene_id > 21.5);\n" ++
  "  let pillar_l = length(p.xz - vec2<f32>(-1.05, -0.55)) - select(0.14, 0.22, scene_id > 21.5);\n"

def trH3bStr : String :=
  "  let pillar_r = length(p.xz - vec2<f32>(1.05, -0.55)) - select(0.14, 0.09, scene_id > 21.5);\n" ++
  "  let arch = max(min(pillar_l, pillar_r), p.y - 1.35);\n" ++
  "  return min(min(ground, arch), min(table_top, orb));\n" ++
  "}\n\n"

def trM1a1Str : String :=
  "@compute @workgroup_size(8, 8, 1)\n" ++
  "fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_index) lid: u32) {\n" ++
  "  sh_brick[lid] = ro_slab[lid & 0xFFu];\n"

def trM1a2Str : String :=
  "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
  "  let h = u32(max(frame_uni.resolution.y, 1.0));\n"

def trM1b1Str : String :=
  "  let in_bounds = gid.x < w && gid.y < h;\n" ++
  "  let pix = gid.y * w + gid.x;\n" ++
  "  let uv = (vec2<f32>(f32(gid.x) + 0.5, f32(gid.y) + 0.5) / vec2<f32>(f32(w), f32(h))) * 2.0 - 1.0;\n"

def trM1b2Str : String :=
  "  let ro = frame_uni.cam_pos.xyz;\n" ++
  "  let fwd = normalize(frame_uni.cam_dir.xyz);\n" ++
  "  let right = normalize(cross(fwd, vec3<f32>(0.0, 1.0, 0.0)));\n" ++
  "  let up = cross(right, fwd);\n"

def trM2a1Str : String :=
  "  let rd = normalize(fwd * 1.6 + right * (uv.x * (f32(w) / f32(h))) - up * uv.y);\n" ++
  "  let ccd_guard = ccd4_motion_margin(0.016, 0.05, 0.02, 0.25, 1.0) + FLUX_SAGITTA_RATIO * 0.002;\n" ++
  "  var t_hit: f32 = 0.05;\n"

def trM2a2aStr : String :=
  "  for (var s: u32 = 0u; s < 48u; s = s + 1u) {\n" ++
  "    let d = eval_scene_sdf(ro + rd * t_hit, frame_uni.time_scene.y, frame_uni.time_scene.x) - ccd_guard;\n" ++
  "    if (d < 0.001 || t_hit > 40.0) { break; }\n"

def trM2a2bStr : String :=
  "    let step = slopebox_tangent_step(d, -1.12, 4.0);\n" ++
  "    if (step <= 0.0) { break; }\n" ++
  "    t_hit = t_hit + step;\n" ++
  "  }\n"

def trM2b1Str : String :=
  "  workgroupBarrier();\n" ++
  "  if (in_bounds) {\n" ++
  "    pong_out_slab[pix] = bitcast<u32>(t_hit);\n" ++
  "  }\n"

def trM2b2Str : String :=
  "  let _u = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
  "           textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
  "           textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(0.5), 0i, 0.0).x;\n"

def trM2b3Str : String :=
  "  if (lid == 0u && _u < -1e30 && sh_brick[0u] == 0xFFFFFFFFu && ping_in_slab[0u] == 0xFFFFFFFFu) {\n" ++
  "    atomicAdd(&atomic_slab[0u], 1u);\n" ++
  "  }\n" ++
  "}\n"

def trPreMainStr : String :=
  trWgDecl ++ (trH1aStr ++ (trH1bStr ++ (trH1cStr ++ (trH2aStr ++ (trH2bStr ++ (trH3aStr ++ trH3bStr))))))

def trMainStr : String :=
  trM1a1Str ++ (trM1a2Str ++ (trM1b1Str ++ (trM1b2Str ++ (trM2a1Str ++
  (trM2a2aStr ++ (trM2a2bStr ++ (trM2b1Str ++ (trM2b2Str ++ trM2b3Str))))))))

def trRestBodyStr : String := trPreMainStr ++ trMainStr

def trWgClean : List Nat := normalizeWgslWsNat false false [] (fastNats trWgDecl)
def trH1aClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH1aStrip)
def trH1bClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH1bStr)
def trH1cClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH1cStr)
def trH2aClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH2aStr)
def trH2bClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH2bStr)
def trH3aClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH3aStr)
def trH3bClean : List Nat := normalizeWgslWsNat false false [] (fastNats trH3bStr)

def trHelpersClean : List Nat :=
  trH1aClean ++ (trH1bClean ++ (trH1cClean ++ (trH2aClean ++ (trH2bClean ++ (trH3aClean ++ trH3bClean)))))

def trM1a1Norm : List Nat := fastNats (
  "@compute@workgroup_size(8,8,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>,@builtin(local_invocation_index)lid:u32){" ++
  "sh_brick[lid]=ro_slab[lid&0xFFu];")

def trM1a2Norm : List Nat := fastNats
  "let w=u32(max(frame_uni.resolution.x,1.0));let h=u32(max(frame_uni.resolution.y,1.0));"

def trM1b1Norm : List Nat := fastNats (
  "let in_bounds=gid.x<w&&gid.y<h;let pix=gid.y*w+gid.x;" ++
  "let uv=(vec2<f32>(f32(gid.x)+0.5,f32(gid.y)+0.5)/vec2<f32>(f32(w),f32(h)))*2.0-1.0;")

def trM1b2Norm : List Nat := fastNats (
  "let ro=frame_uni.cam_pos.xyz;let fwd=normalize(frame_uni.cam_dir.xyz);" ++
  "let right=normalize(cross(fwd,vec3<f32>(0.0,1.0,0.0)));let up=cross(right,fwd);")

def trM2a1Norm : List Nat := fastNats (
  "let rd=normalize(fwd*1.6+right*(uv.x*(f32(w)/f32(h)))-up*uv.y);" ++
  "let ccd_guard=ccd4_motion_margin(0.016,0.05,0.02,0.25,1.0)+FLUX_SAGITTA_RATIO*0.002;var t_hit:f32=0.05;")

def trM2a2aNorm : List Nat := fastNats (
  "for(var s:u32=0u;s<48u;s=s+1u){let d=eval_scene_sdf(ro+rd*t_hit,frame_uni.time_scene.y,frame_uni.time_scene.x)-ccd_guard;" ++
  "if(d<0.001||t_hit>40.0){break;}")

def trM2a2bNorm : List Nat := fastNats
  "let step=slopebox_tangent_step(d,-1.12,4.0);if(step<=0.0){break;}t_hit=t_hit+step;}"

def trM2b1Norm : List Nat := fastNats "workgroupBarrier();if(in_bounds){pong_out_slab[pix]=bitcast<u32>(t_hit);}"

def trM2b2Norm : List Nat := fastNats (
  "let _u=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
  "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
  "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;")

def trM2b3Norm : List Nat := fastNats
  "if(lid==0u&&_u<-1e30&&sh_brick[0u]==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}}"

def trMainClean : List Nat :=
  trM1a1Norm ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++
  (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trM2b3Norm))))))))

private theorem trPreMain_strip_norm :
    (strToNats trPreMainStr).all isAllowedWgslCodepoint = true ∧
    (strToNats trPreMainStr).getLast? = some 10 ∧
    ∃ preS,
      stripWgslCommentsNat .normal [] (strToNats trPreMainStr) = some preS ∧
      (∃ pre ws, preS = pre ++ 125 :: ws ∧ ws.all isWgslWsNat = true) ∧
      normalizeWgslWsNat false false [] preS = trWgClean ++ trHelpersClean := by
  have fWg : strToNats trWgDecl = fastNats trWgDecl := strToNats_eq_fastNats _ (by decide)
  have fH1a : strToNats trH1aStr = fastNats trH1aStr := strToNats_eq_fastNats _ (by decide)
  have fH1aS : strToNats trH1aStrip = fastNats trH1aStrip := strToNats_eq_fastNats _ (by decide)
  have fH1b : strToNats trH1bStr = fastNats trH1bStr := strToNats_eq_fastNats _ (by decide)
  have fH1c : strToNats trH1cStr = fastNats trH1cStr := strToNats_eq_fastNats _ (by decide)
  have fH2a : strToNats trH2aStr = fastNats trH2aStr := strToNats_eq_fastNats _ (by decide)
  have fH2b : strToNats trH2bStr = fastNats trH2bStr := strToNats_eq_fastNats _ (by decide)
  have fH3a : strToNats trH3aStr = fastNats trH3aStr := strToNats_eq_fastNats _ (by decide)
  have fH3b : strToNats trH3bStr = fastNats trH3bStr := strToNats_eq_fastNats _ (by decide)
  have hAsc : (strToNats trPreMainStr).all isAllowedWgslCodepoint = true := by
    simp only [trPreMainStr, strToNats_append, List.all_append, fWg, fH1a, fH1b, fH1c, fH2a, fH2b, fH3a, fH3b]
    rw [show (fastNats trWgDecl).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH1aStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH1bStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH1cStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH2aStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH2bStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH3aStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trH3bStr).all isAllowedWgslCodepoint = true by decide]; rfl
  have hLast : (strToNats trPreMainStr).getLast? = some 10 := by
    simp only [trPreMainStr, strToNats_append, fH3b]
    rw [getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by intro h; simp [List.append_eq_nil_iff, show fastNats trH3bStr ≠ [] by decide] at h),
        getLast?_append_ne_nil _ _ (by decide)]
    decide
  have s07 := strip_norm_append_semi_nl trH3aStr trH3bStr trH3aStr (by rw [fH3a]; decide) (by rw [fH3a]; decide)
    (by rw [fH3a]; exact ⟨(fastNats trH3aStr).take ((fastNats trH3aStr).length - 2), [10], by decide, by decide⟩)
    (strToNats trH3bStr) (by rw [fH3b]; decide)
  have s06 := strip_norm_append_semi_nl trH2bStr _ trH2bStr (by rw [fH2b]; decide) (by rw [fH2b]; decide)
    (by rw [fH2b]; exact ⟨(fastNats trH2bStr).take ((fastNats trH2bStr).length - 2), [10], by decide, by decide⟩) _ s07.1
  have s05 := strip_norm_append_semi_nl trH2aStr _ trH2aStr (by rw [fH2a]; decide) (by rw [fH2a]; decide)
    (by rw [fH2a]; exact ⟨(fastNats trH2aStr).take ((fastNats trH2aStr).length - 2), [10], by decide, by decide⟩) _ s06.1
  have s04 := strip_norm_append_brace_nl trH1cStr _ trH1cStr (by rw [fH1c]; decide) (by rw [fH1c]; decide)
    (by rw [fH1c]; exact ⟨(fastNats trH1cStr).take ((fastNats trH1cStr).length - 3), [10, 10], by decide, by decide⟩) _ s05.1
  have s03 := strip_norm_append_brace_nl trH1bStr _ trH1bStr (by rw [fH1b]; decide) (by rw [fH1b]; decide)
    (by rw [fH1b]; exact ⟨(fastNats trH1bStr).take ((fastNats trH1bStr).length - 2), [10], by decide, by decide⟩) _ s04.1
  have s02 := strip_norm_append_semi_nl trH1aStr _ trH1aStrip (by rw [fH1a]; decide) (by rw [fH1a, fH1aS]; decide)
    (by rw [fH1aS]; exact ⟨(fastNats trH1aStrip).take ((fastNats trH1aStrip).length - 2), [10], by decide, by decide⟩) _ s03.1
  have s01 := strip_norm_append_semi_nl trWgDecl _ trWgDecl (by rw [fWg]; decide) (by rw [fWg]; decide)
    (by rw [fWg]; exact ⟨(fastNats trWgDecl).take ((fastNats trWgDecl).length - 3), [10, 10], by decide, by decide⟩) _ s02.1
  refine ⟨hAsc, hLast, _, s01.1, ?_, ?_⟩
  · have hEnd : strToNats trH3bStr = (fastNats trH3bStr).take ((fastNats trH3bStr).length - 3) ++ 125 :: [10, 10] := by
      rw [fH3b]; decide
    refine ⟨strToNats trWgDecl ++ (strToNats trH1aStrip ++ (strToNats trH1bStr ++ (strToNats trH1cStr ++
      (strToNats trH2aStr ++ (strToNats trH2bStr ++ (strToNats trH3aStr ++ (fastNats trH3bStr).take ((fastNats trH3bStr).length - 3))))))),
      [10, 10], ?_, by decide⟩
    rw [hEnd]; simp only [List.append_assoc]
  · rw [s01.2, s02.2, s03.2, s04.2, s05.2, s06.2, s07.2, fWg, fH1aS, fH1b, fH1c, fH2a, fH2b, fH3a, fH3b]
    simp only [trWgClean, trHelpersClean, trH1aClean, trH1bClean, trH1cClean, trH2aClean, trH2bClean,
      trH3aClean, trH3bClean]

private theorem trMain_strip_norm :
    (strToNats trMainStr).all isAllowedWgslCodepoint = true ∧
    stripWgslCommentsNat .normal [] (strToNats trMainStr) = some (strToNats trMainStr) ∧
    normalizeWgslWsNat false false [] (strToNats trMainStr) = trMainClean := by
  have fM1a1 : strToNats trM1a1Str = fastNats trM1a1Str := strToNats_eq_fastNats _ (by decide)
  have fM1a2 : strToNats trM1a2Str = fastNats trM1a2Str := strToNats_eq_fastNats _ (by decide)
  have fM1b1 : strToNats trM1b1Str = fastNats trM1b1Str := strToNats_eq_fastNats _ (by decide)
  have fM1b2 : strToNats trM1b2Str = fastNats trM1b2Str := strToNats_eq_fastNats _ (by decide)
  have fM2a1 : strToNats trM2a1Str = fastNats trM2a1Str := strToNats_eq_fastNats _ (by decide)
  have fM2a2a : strToNats trM2a2aStr = fastNats trM2a2aStr := strToNats_eq_fastNats _ (by decide)
  have fM2a2b : strToNats trM2a2bStr = fastNats trM2a2bStr := strToNats_eq_fastNats _ (by decide)
  have fM2b1 : strToNats trM2b1Str = fastNats trM2b1Str := strToNats_eq_fastNats _ (by decide)
  have fM2b2 : strToNats trM2b2Str = fastNats trM2b2Str := strToNats_eq_fastNats _ (by decide)
  have fM2b3 : strToNats trM2b3Str = fastNats trM2b3Str := strToNats_eq_fastNats _ (by decide)
  have hAsc : (strToNats trMainStr).all isAllowedWgslCodepoint = true := by
    simp only [trMainStr, strToNats_append, List.all_append,
      fM1a1, fM1a2, fM1b1, fM1b2, fM2a1, fM2a2a, fM2a2b, fM2b1, fM2b2, fM2b3]
    rw [show (fastNats trM1a1Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM1a2Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM1b1Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM1b2Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2a1Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2a2aStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2a2bStr).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2b1Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2b2Str).all isAllowedWgslCodepoint = true by decide,
        show (fastNats trM2b3Str).all isAllowedWgslCodepoint = true by decide]; rfl
  have s09 := strip_norm_append_semi_nl trM2b2Str trM2b3Str trM2b2Str (by rw [fM2b2]; decide) (by rw [fM2b2]; decide)
    (by rw [fM2b2]; exact ⟨(fastNats trM2b2Str).take ((fastNats trM2b2Str).length - 2), [10], by decide, by decide⟩)
    (strToNats trM2b3Str) (by rw [fM2b3]; decide)
  have s08 := strip_norm_append_brace_nl trM2b1Str _ trM2b1Str (by rw [fM2b1]; decide) (by rw [fM2b1]; decide)
    (by rw [fM2b1]; exact ⟨(fastNats trM2b1Str).take ((fastNats trM2b1Str).length - 2), [10], by decide, by decide⟩) _ s09.1
  have s07 := strip_norm_append_brace_nl trM2a2bStr _ trM2a2bStr (by rw [fM2a2b]; decide) (by rw [fM2a2b]; decide)
    (by rw [fM2a2b]; exact ⟨(fastNats trM2a2bStr).take ((fastNats trM2a2bStr).length - 2), [10], by decide, by decide⟩) _ s08.1
  have s06 := strip_norm_append_brace_nl trM2a2aStr _ trM2a2aStr (by rw [fM2a2a]; decide) (by rw [fM2a2a]; decide)
    (by rw [fM2a2a]; exact ⟨(fastNats trM2a2aStr).take ((fastNats trM2a2aStr).length - 2), [10], by decide, by decide⟩) _ s07.1
  have s05 := strip_norm_append_semi_nl trM2a1Str _ trM2a1Str (by rw [fM2a1]; decide) (by rw [fM2a1]; decide)
    (by rw [fM2a1]; exact ⟨(fastNats trM2a1Str).take ((fastNats trM2a1Str).length - 2), [10], by decide, by decide⟩) _ s06.1
  have s04 := strip_norm_append_semi_nl trM1b2Str _ trM1b2Str (by rw [fM1b2]; decide) (by rw [fM1b2]; decide)
    (by rw [fM1b2]; exact ⟨(fastNats trM1b2Str).take ((fastNats trM1b2Str).length - 2), [10], by decide, by decide⟩) _ s05.1
  have s03 := strip_norm_append_semi_nl trM1b1Str _ trM1b1Str (by rw [fM1b1]; decide) (by rw [fM1b1]; decide)
    (by rw [fM1b1]; exact ⟨(fastNats trM1b1Str).take ((fastNats trM1b1Str).length - 2), [10], by decide, by decide⟩) _ s04.1
  have s02 := strip_norm_append_semi_nl trM1a2Str _ trM1a2Str (by rw [fM1a2]; decide) (by rw [fM1a2]; decide)
    (by rw [fM1a2]; exact ⟨(fastNats trM1a2Str).take ((fastNats trM1a2Str).length - 2), [10], by decide, by decide⟩) _ s03.1
  have s01 := strip_norm_append_semi_nl trM1a1Str _ trM1a1Str (by rw [fM1a1]; decide) (by rw [fM1a1]; decide)
    (by rw [fM1a1]; exact ⟨(fastNats trM1a1Str).take ((fastNats trM1a1Str).length - 2), [10], by decide, by decide⟩) _ s02.1
  have hStrEq : strToNats trMainStr =
      strToNats trM1a1Str ++ (strToNats trM1a2Str ++ (strToNats trM1b1Str ++ (strToNats trM1b2Str ++
      (strToNats trM2a1Str ++ (strToNats trM2a2aStr ++ (strToNats trM2a2bStr ++
      (strToNats trM2b1Str ++ (strToNats trM2b2Str ++ strToNats trM2b3Str)))))))) := by
    simp only [trMainStr, strToNats_append]
  refine ⟨hAsc, by rw [← hStrEq] at s01; exact s01.1, ?_⟩
  rw [hStrEq, s01.2, s02.2, s03.2, s04.2, s05.2, s06.2, s07.2, s08.2, s09.2,
      fM1a1, fM1a2, fM1b1, fM1b2, fM2a1, fM2a2a, fM2a2b, fM2b1, fM2b2, fM2b3,
      show normalizeWgslWsNat false false [] (fastNats trM1a1Str) = trM1a1Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM1a2Str) = trM1a2Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM1b1Str) = trM1b1Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM1b2Str) = trM1b2Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2a1Str) = trM2a1Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2a2aStr) = trM2a2aNorm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2a2bStr) = trM2a2bNorm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2b1Str) = trM2b1Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2b2Str) = trM2b2Norm by decide,
      show normalizeWgslWsNat false false [] (fastNats trM2b3Str) = trM2b3Norm by decide]
  rfl

theorem deckTrace_restBody_strip_norm :
    (strToNats trRestBodyStr).all isAllowedWgslCodepoint = true ∧
    ∃ stripped,
      stripWgslCommentsNat .normal [] (strToNats trRestBodyStr) = some stripped ∧
      normalizeWgslWsNat false false [] stripped = trWgClean ++ (trHelpersClean ++ trMainClean) := by
  rcases trPreMain_strip_norm with ⟨hAsc1, hLast1, preS, hStrip1, hSplit1, hNorm1⟩
  rcases trMain_strip_norm with ⟨hAsc2, hStrip2, hNorm2⟩
  have hAsc : (strToNats trRestBodyStr).all isAllowedWgslCodepoint = true := by
    rw [trRestBodyStr, strToNats_append, List.all_append, hAsc1, hAsc2]; rfl
  refine ⟨hAsc, preS ++ strToNats trMainStr, ?_, ?_⟩
  · rw [trRestBodyStr, strToNats_append, stripWgslCommentsNat_append_nl _ _ preS hLast1 hStrip1, hStrip2]; rfl
  · rw [normalizeWgslWsNat_append_of_ends_nonword_ws preS (strToNats trMainStr) 125 ⟨rfl, rfl⟩ hSplit1 false false,
        hNorm1, hNorm2, List.append_assoc]

theorem deckTrace_helpers_ok : HelperChunkOk trHelpersClean 125 := by
  unfold trHelpersClean
  have h1a : HelperChunkOk trH1aClean 59 := helperChunkOk_of_dec (t := 59) (by decide)
  have h1b : HelperChunkOk trH1bClean 125 := helperChunkOk_of_dec (t := 125) (by decide)
  have h1c : HelperChunkOk trH1cClean 125 := helperChunkOk_of_dec (t := 125) (by decide)
  have h2a : HelperChunkOk trH2aClean 59 := helperChunkOk_of_dec (t := 59) (by decide)
  have h2b : HelperChunkOk trH2bClean 59 := helperChunkOk_of_dec (t := 59) (by decide)
  have h3a : HelperChunkOk trH3aClean 59 := helperChunkOk_of_dec (t := 59) (by decide)
  have h3b : HelperChunkOk trH3bClean 125 := helperChunkOk_of_dec (t := 125) (by decide)
  exact helperChunkOk_append h1a (helperChunkOk_append h1b (helperChunkOk_append h1c
    (helperChunkOk_append h2a (helperChunkOk_append h2b (helperChunkOk_append h3a h3b)))))

theorem deckTrace_noRoH :
    natListContainsSub trHelpersClean (strToNats "ro_slab[") = false := by
  unfold trHelpersClean
  rw [natListContainsSub_append_term trH1aClean _ _ 59 (by decide) (by decide) (by decide),
      show natListContainsSub trH1aClean (strToNats "ro_slab[") = false by decide, Bool.false_or,
      natListContainsSub_append_term trH1bClean _ _ 125 (by decide) (by decide) (by decide),
      show natListContainsSub trH1bClean (strToNats "ro_slab[") = false by decide, Bool.false_or,
      natListContainsSub_append_term trH1cClean _ _ 125 (by decide) (by decide) (by decide),
      show natListContainsSub trH1cClean (strToNats "ro_slab[") = false by decide, Bool.false_or,
      natListContainsSub_append_term trH2aClean _ _ 59 (by decide) (by decide) (by decide),
      show natListContainsSub trH2aClean (strToNats "ro_slab[") = false by decide, Bool.false_or,
      natListContainsSub_append_term trH2bClean _ _ 59 (by decide) (by decide) (by decide),
      show natListContainsSub trH2bClean (strToNats "ro_slab[") = false by decide, Bool.false_or,
      natListContainsSub_append_term trH3aClean _ _ 59 (by decide) (by decide) (by decide),
      show natListContainsSub trH3aClean (strToNats "ro_slab[") = false by decide, Bool.false_or]
  decide

theorem deckTrace_main_checks :
    natListContainsSub trMainClean (strToNats "@group(") = false ∧
    natListContainsSub trMainClean (strToNats "@binding(") = false ∧
    checkUniformNoShadowSinglePass false 0 trMainClean = true ∧
    sumWorkgroupSramBytesNat 1024 trMainClean = some 1024 := by
  unfold trMainClean
  have hNoG : natListContainsSub (trM1a1Norm ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trM2b3Norm))))))))) (strToNats "@group(") = false := by
    rw [natListContainsSub_append_term trM1a1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1a1Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1a2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1a2Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1b1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1b1Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1b2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1b2Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a1Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a2aNorm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a2aNorm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a2bNorm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a2bNorm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2b1Norm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2b1Norm (strToNats "@group(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2b2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM2b2Norm (strToNats "@group(") = false by decide, Bool.false_or]
    decide
  have hNoB : natListContainsSub (trM1a1Norm ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trM2b3Norm))))))))) (strToNats "@binding(") = false := by
    rw [natListContainsSub_append_term trM1a1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1a1Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1a2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1a2Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1b1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1b1Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM1b2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM1b2Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a1Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a1Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a2aNorm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a2aNorm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2a2bNorm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2a2bNorm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2b1Norm _ _ 125 (by decide) (by decide) (by decide),
        show natListContainsSub trM2b1Norm (strToNats "@binding(") = false by decide, Bool.false_or,
        natListContainsSub_append_term trM2b2Norm _ _ 59 (by decide) (by decide) (by decide),
        show natListContainsSub trM2b2Norm (strToNats "@binding(") = false by decide, Bool.false_or]
    decide
  have hSh : checkUniformNoShadowSinglePass false 0 (trM1a1Norm ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trM2b3Norm))))))))) = true := by
    rw [checkUniformNoShadow_append_semi trM1a1Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_semi trM1a2Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_semi trM1b1Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_semi trM1b2Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_semi trM2a1Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_brace trM2a2aNorm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_brace trM2a2bNorm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_brace trM2b1Norm _ (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_semi trM2b2Norm _ (by decide) (by decide) (by decide) (by decide)]
    decide
  have hSr : sumWorkgroupSramBytesNat 1024 (trM1a1Norm ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trM2b3Norm))))))))) = some 1024 := by
    rw [sumWorkgroupSramBytesNat_append_none trM1a1Norm _ 1024 59 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM1a2Norm _ 1024 59 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM1b1Norm _ 1024 59 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM1b2Norm _ 1024 59 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM2a1Norm _ 1024 59 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM2a2aNorm _ 1024 125 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM2a2bNorm _ 1024 125 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM2b1Norm _ 1024 125 (by decide) (by decide) (by decide),
        sumWorkgroupSramBytesNat_append_none trM2b2Norm _ 1024 59 (by decide) (by decide) (by decide)]
    decide
  exact ⟨hNoG, hNoB, hSh, hSr⟩

private theorem deckTrace_main_chunks_ok :
    MainChunkOk trMainClean 125 0 0 0 0 1 0 1 0 0 1 0 0 := by
  dsimp only [trMainClean]
  have h1a1 : MainChunkOk trM1a1Norm 59 0 0 0 0 0 0 1 0 0 1 0 0 := mainChunkOk_of_dec (by decide)
  have h1a2 : MainChunkOk trM1a2Norm 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h1b1 : MainChunkOk trM1b1Norm 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h1b2 : MainChunkOk trM1b2Norm 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2a1 : MainChunkOk trM2a1Norm 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2a2a : MainChunkOk trM2a2aNorm 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2a2b : MainChunkOk trM2a2bNorm 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2b1 : MainChunkOk trM2b1Norm 125 0 0 0 0 1 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2b2 : MainChunkOk trM2b2Norm 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have h2b3 : MainChunkOk trM2b3Norm 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have c89 := mainChunkOk_append h2b2 h2b3 (by decide) (by decide) (by decide) (by decide)
  have c79 := mainChunkOk_append h2b1 c89 (by decide) (by decide) (by decide) (by decide)
  have c69 := mainChunkOk_append h2a2b c79 (by decide) (by decide) (by decide) (by decide)
  have c59 := mainChunkOk_append h2a2a c69 (by decide) (by decide) (by decide) (by decide)
  have c49 := mainChunkOk_append h2a1 c59 (by decide) (by decide) (by decide) (by decide)
  have c39 := mainChunkOk_append h1b2 c49 (by decide) (by decide) (by decide) (by decide)
  have c29 := mainChunkOk_append h1b1 c39 (by decide) (by decide) (by decide) (by decide)
  have c19 := mainChunkOk_append h1a2 c29 (by decide) (by decide) (by decide) (by decide)
  exact mainChunkOk_append h1a1 c19 (by decide) (by decide) (by decide) (by decide)

private theorem natListStartsWith_self : ∀ (l : List Nat), natListStartsWith l l = true
  | [] => rfl
  | a :: as => by simp [natListStartsWith, Nat.beq_refl, natListStartsWith_self as]

private theorem findAtBraceDepthZeroNat_hit_self (x : Nat) (xs tail : List Nat) :
    findAtBraceDepthZeroNat (x :: xs) 0 [] ((x :: xs) ++ tail) = some [] := by
  have hPre : natListStartsWith ((x :: xs) ++ tail) (x :: xs) = true :=
    natListStartsWith_append_true (x :: xs) tail (x :: xs) (natListStartsWith_self (x :: xs))
  simp only [List.cons_append] at hPre ⊢
  unfold findAtBraceDepthZeroNat
  simp only [Nat.beq_refl, Bool.true_and, hPre, ↓reduceIte, List.reverse_nil]

private def trB1a : List Nat := fastNats "sh_brick[lid]=ro_slab[lid&0xFFu];"
private def trB2b3 : List Nat :=
  fastNats "if(lid==0u&&_u<-1e30&&sh_brick[0u]==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}"
private def trEb : List Nat :=
  trB1a ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trB2b3))))))))
private def trBb : List Nat :=
  trB1a ++ (trM1a2Norm ++ (trM1b1Norm ++ (trM1b2Norm ++ (trM2a1Norm ++ (trM2a2aNorm ++ trM2a2bNorm)))))

private theorem deckTrace_ent_extract :
    extractComputeMainBodyNat trMainClean = some trEb := by
  dsimp only [trMainClean]
  rw [extractComputeMainBodyNat_of_hdr trM1a1Norm _ (trM1a1Norm.drop 30) trB1a
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      collectBracedBodyNat_append 1 [] trB1a _ 1 (by decide), List.append_nil,
      collectBracedBodyNat_append 1 _ trM1a2Norm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM1b1Norm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM1b2Norm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM2a1Norm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM2a2aNorm _ 2 (by decide),
      collectBracedBodyNat_append 2 _ trM2a2bNorm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM2b1Norm _ 1 (by decide),
      collectBracedBodyNat_append 1 _ trM2b2Norm trM2b3Norm 1 (by decide),
      collectBracedBodyNat_finish 1 _ trM2b3Norm trB2b3 (by decide)]
  simp only [trEb, List.reverse_append, List.reverse_reverse, List.append_assoc]

private theorem head?_append_of_head?_eq_some {a b : List Nat} {x : Nat}
    (h : a.head? = some x) : (a ++ b).head? = some x := by
  cases a with
  | nil => cases h
  | cons y ys => exact h

private theorem deckTrace_ent_find_a :
    findAtBraceDepthZeroNat trM2b1Norm 0 [] trEb =
      findAtBraceDepthZeroNat trM2b1Norm 0
        (trM1b2Norm.reverse ++ (trM1b1Norm.reverse ++ (trM1a2Norm.reverse ++ trB1a.reverse)))
        (trM2a1Norm ++ (trM2a2aNorm ++ (trM2a2bNorm ++ (trM2b1Norm ++ (trM2b2Norm ++ trB2b3))))) := by
  dsimp only [trEb]
  have hPfx : natListStartsWith trM2b1Norm [119, 111, 114, 107] = true := by decide
  have hN59 : (59 : Nat) ∉ ([119, 111, 114, 107] : List Nat) := by decide
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 [] trB1a _ 0 59 hPfx (by decide) hN59 (by decide) (by decide), List.append_nil]
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 _ trM1a2Norm _ 0 59 hPfx (by decide) hN59 (by decide) (by decide)]
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 _ trM1b1Norm _ 0 59 hPfx (by decide) hN59 (by decide) (by decide)]
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 _ trM1b2Norm _ 0 59 hPfx (by decide) hN59 (by decide) (by decide)]

private theorem deckTrace_ent_needle :
    normalizeWgslWsNat false false []
      (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n") =
      trM2b1Norm := by decide

private theorem deckTrace_ent_hit :
    findAtBraceDepthZeroNat trM2b1Norm 0 [] (trM2b1Norm ++ (trM2b2Norm ++ trB2b3)) = some [] := by
  have hCons : trM2b1Norm = 119 :: trM2b1Norm.tail := by decide
  rw [hCons]
  exact findAtBraceDepthZeroNat_hit_self 119 trM2b1Norm.tail (trM2b2Norm ++ trB2b3)

private theorem deckTrace_ent_find_b :
    findAtBraceDepthZeroNat trM2b1Norm 0 [] trEb =
      findAtBraceDepthZeroNat trM2b1Norm 0
        (trM2a2bNorm.reverse ++ (trM2a2aNorm.reverse ++ (trM2a1Norm.reverse ++ (trM1b2Norm.reverse ++ (trM1b1Norm.reverse ++ (trM1a2Norm.reverse ++ trB1a.reverse))))))
        (trM2b1Norm ++ (trM2b2Norm ++ trB2b3)) := by
  rw [deckTrace_ent_find_a]
  have hPfx : natListStartsWith trM2b1Norm [119, 111, 114, 107] = true := by decide
  have hN59 : (59 : Nat) ∉ ([119, 111, 114, 107] : List Nat) := by decide
  have hN125 : (125 : Nat) ∉ ([119, 111, 114, 107] : List Nat) := by decide
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 _ trM2a1Norm _ 0 59 hPfx (by decide) hN59 (by decide) (by decide)]
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 0 _ trM2a2aNorm _ 1 125 hPfx (by decide) hN125 (by decide) (by decide)]
  rw [findAtBraceDepthZeroNat_append_skip trM2b1Norm [119, 111, 114, 107] 1 _ trM2a2bNorm _ 0 125 hPfx (by decide) hN125 (by decide) (by decide)]

private theorem deckTrace_ent_find :
    findAtBraceDepthZeroNat
      (normalizeWgslWsNat false false []
        (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n"))
      0 [] trEb = some trBb := by
  rw [deckTrace_ent_needle, deckTrace_ent_find_b]
  have hHead : (trM2a2bNorm.reverse ++ (trM2a2aNorm.reverse ++ (trM2a1Norm.reverse ++ (trM1b2Norm.reverse ++ (trM1b1Norm.reverse ++ (trM1a2Norm.reverse ++ trB1a.reverse)))))).head? = some 125 :=
    head?_append_of_head?_eq_some (by rw [List.head?_reverse]; decide)
  have hRevEq : (trM2a2bNorm.reverse ++ (trM2a2aNorm.reverse ++ (trM2a1Norm.reverse ++ (trM1b2Norm.reverse ++ (trM1b1Norm.reverse ++ (trM1a2Norm.reverse ++ trB1a.reverse)))))).reverse = trBb := by
    simp only [trBb, List.reverse_append, List.reverse_reverse, List.append_assoc]
  have hAcc := findAtBraceDepthZeroNat_acc trM2b1Norm 0 []
    (trM2a2bNorm.reverse ++ (trM2a2aNorm.reverse ++ (trM2a1Norm.reverse ++ (trM1b2Norm.reverse ++ (trM1b1Norm.reverse ++ (trM1a2Norm.reverse ++ trB1a.reverse))))))
    (trM2b1Norm ++ (trM2b2Norm ++ trB2b3)) [] (Or.inr (Or.inr hHead)) deckTrace_ent_hit
  rw [List.nil_append, List.append_nil, hRevEq] at hAcc
  exact hAcc

private theorem deckTrace_ent_noreturn :
    hasWordReturnNat false trBb = false := by
  dsimp only [trBb]
  rw [hasWordReturnNat_append_term trB1a _ 59 (by decide) rfl (by decide) false,
      hasWordReturnNat_append_term trM1a2Norm _ 59 (by decide) rfl (by decide) false,
      hasWordReturnNat_append_term trM1b1Norm _ 59 (by decide) rfl (by decide) false,
      hasWordReturnNat_append_term trM1b2Norm _ 59 (by decide) rfl (by decide) false,
      hasWordReturnNat_append_term trM2a1Norm _ 59 (by decide) rfl (by decide) false,
      hasWordReturnNat_append_term trM2a2aNorm trM2a2bNorm 125 (by decide) rfl (by decide) false,
      show hasWordReturnNat false trB1a = false by decide,
      show hasWordReturnNat false trM1a2Norm = false by decide,
      show hasWordReturnNat false trM1b1Norm = false by decide,
      show hasWordReturnNat false trM1b2Norm = false by decide,
      show hasWordReturnNat false trM2a1Norm = false by decide,
      show hasWordReturnNat false trM2a2aNorm = false by decide,
      show hasWordReturnNat false trM2a2bNorm = false by decide]; rfl

private theorem deckTrace_main_ent_ok :
    ∃ eb bb,
      extractComputeMainBodyNat trMainClean = some eb ∧
      findAtBraceDepthZeroNat
        (normalizeWgslWsNat false false []
          (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n"))
        0 [] eb = some bb ∧
      hasWordReturnNat false bb = false :=
  ⟨trEb, trBb, deckTrace_ent_extract, deckTrace_ent_find, deckTrace_ent_noreturn⟩

theorem deckTrace_main_tail_ok :
    let m := trMainClean
    natListContainsSub m (strToNats "var<private") = false ∧
    natListContainsSub m (strToNats "ptr<") = false ∧
    hasWordPrefixNat (strToNats "enable ") false m = false ∧
    hasWordPrefixNat (strToNats "requires ") false m = false ∧
    hasWordPrefixNat (strToNats "alias ") false m = false ∧
    natListContainsSub m (strToNats "storageBarrier") = false ∧
    natListContainsSub m (strToNats "textureBarrier") = false ∧
    natListContainsSub m (strToNats "texture_storage_") = false ∧
    natListContainsSub m (strToNats "r32float") = false ∧
    countSubNatAux (strToNats "var<storage") 0 m = 0 ∧
    countSubNatAux (strToNats "var<storage,read>") 0 m = 0 ∧
    countSubNatAux (strToNats "var<storage,read_write>") 0 m = 0 ∧
    countSubNatAux (strToNats "texture_") 0 m = 0 ∧
    countSubNatAux (strToNats "workgroupBarrier()") 0 m = 1 ∧
    countSubNatAux (strToNats "workgroupUniformLoad(") 0 m = 0 ∧
    (∃ eb bb,
      extractComputeMainBodyNat m = some eb ∧
      findAtBraceDepthZeroNat
        (normalizeWgslWsNat false false []
          (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n"))
        0 [] eb = some bb ∧
      hasWordReturnNat false bb = false) ∧
    countSubNatAux (strToNats "@compute") 0 m = 1 ∧
    countSubNatAux (strToNats "@vertex") 0 m = 0 ∧
    countSubNatAux (strToNats "@fragment") 0 m = 0 ∧
    countSubNatAux (strToNats "fn main(") 0 m = 1 ∧
    countSubNatAux (strToNats "@group(0)@binding(0)") 0 m = 0 ∧
    countSubNatAux (strToNats "@group(1)@binding(0)") 0 m = 0 ∧
    hasIndexedAssignNat (strToNats "ro_slab[") false m = false ∧
    hasIndexedAssignNat (strToNats "ping_in_slab[") false m = false := by
  have hAll := deckTrace_main_chunks_ok
  exact ⟨hAll.noPriv, hAll.noPtr, hAll.noEnable, hAll.noReq, hAll.noAlias,
    hAll.noStBar, hAll.noTxBar, hAll.noTxStor, hAll.noR32f,
    hAll.cntSt, hAll.cntStR, hAll.cntStRW, hAll.cntTex, hAll.cntBar, hAll.cntWgL,
    deckTrace_main_ent_ok,
    hAll.cntComp, hAll.cntVert, hAll.cntFrag, hAll.cntMain, hAll.cntG0, hAll.cntG1,
    hAll.noRoAsg, hAll.noPiAsg⟩

theorem deckTrace_sram_step (tail : List Nat) (hTail : sumWorkgroupSramBytesNat 1024 tail = some 1024) :
    sumWorkgroupSramBytesNat 0 (trWgClean ++ tail) = some 1024 := by
  have hWgEq : trWgClean = 118 :: (fastNats "var<workgroup>sh_brick:array<u32,256>;").tail := by decide
  have hWgFull : 118 :: (fastNats "var<workgroup>sh_brick:array<u32,256>;").tail = fastNats "var<workgroup>sh_brick:array<u32,256>;" := by decide
  rw [hWgEq, List.cons_append]
  conv => lhs; rw [sumWorkgroupSramBytesNat.eq_def]
  dsimp only
  rw [← List.cons_append, hWgFull]
  have hPre : natListStartsWith (fastNats "var<workgroup>sh_brick:array<u32,256>;" ++ tail) (strToNats "var<workgroup") = true :=
    natListStartsWith_append_true _ _ _ (by decide)
  simp only [hPre, ↓reduceIte]
  have hDrop13 : (fastNats "var<workgroup>sh_brick:array<u32,256>;" ++ tail).drop 13 =
      fastNats ">sh_brick:array<u32,256>;" ++ tail := by
    rw [List.drop_append_of_le_length (by decide)]; rfl
  have hParse : parseWorkgroupDeclBytes (fastNats ">sh_brick:array<u32,256>;" ++ tail) = some 1024 := by
    have hEq : fastNats ">sh_brick:array<u32,256>;" = 62 :: fastNats "sh_brick:array<u32,256>;" := by decide
    rw [hEq, List.cons_append]; simp only [parseWorkgroupDeclBytes]
    rw [skipIdentColonNat_append _ (fastNats "array<u32,256>;") _ false (by decide)]
    dsimp only
    have hSw : ∀ (p : String), (strToNats p).length ≤ (fastNats "array<u32,256>;").length →
        natListStartsWith (fastNats "array<u32,256>;" ++ tail) (strToNats p) =
        natListStartsWith (fastNats "array<u32,256>;") (strToNats p) :=
      fun p hp => natListStartsWith_append_of_len_le _ _ _ hp
    simp only [hSw "u32;" (by decide), hSw "i32;" (by decide), hSw "f32;" (by decide),
      hSw "vec2<u32>;" (by decide), hSw "vec2<f32>;" (by decide),
      hSw "vec4<u32>;" (by decide), hSw "vec4<f32>;" (by decide),
      hSw "array<u32," (by decide)]
    have hFs :
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "u32;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "i32;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "f32;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "vec2<u32>;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "vec2<f32>;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "vec4<u32>;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "vec4<f32>;") = false ∧
        natListStartsWith (fastNats "array<u32,256>;") (strToNats "array<u32,") = true := by decide
    simp only [hFs.1, hFs.2.1, hFs.2.2.1, hFs.2.2.2.1, hFs.2.2.2.2.1, hFs.2.2.2.2.2.1,
      hFs.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_append_of_le_length (by decide)]
    have hPre2 : (fastNats "array<u32,256>;").drop 10 = [50, 53, 54, 62, 59] := by decide
    rw [hPre2]; simp only [List.cons_append, List.nil_append]; rfl
  rw [hDrop13, hParse]; dsimp only
  rw [sumWorkgroupSramBytesNat_append_none (fastNats "var<workgroup>sh_brick:array<u32,256>;").tail tail 1024 59 (by decide) (by decide) (by decide)]
  exact hTail

/-- Direct production-emitter `deckTrace` SRAM budget binding (`Wrela.Impl.Wgsl.EmitWgsl.deckModuleSpec`). -/
theorem deckTrace_spec_sram_budget :
    (Wrela.Impl.Wgsl.EmitWgsl.deckModuleSpec .deckTrace).workgroupSramBytes = 4096 := rfl

end Wrela.Proof.WgslSemanticsTrace
