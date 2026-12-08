/-
Epoch 3 Track C3 Build-Time Optical & Material Energy Conservation Certifier (`OpticalCert`)
(`Wrela.Impl.Verify.OpticalCert`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Certifies the production `lighting_vm.wgsl` Fresnel-GGX + Lambert BSDF kernel (`productionLightingBsdf`).
- Certifies every `lib/kit/` material field into the valid physical parameter hyperbox `S_valid`
  (`albedo ∈ [0, 1]^3`, `roughness ∈ [0.045, 1]`, `metallic ∈ [0, 1]`, `ior ∈ [1.0, 3.0]`).
-/

import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.VisualCert

namespace Wrela.Impl.Verify.OpticalCert

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.VisualCert

/-- Proved energy-conserving Fresnel-GGX + Lambert BSDF model matching `EmitFluxVm.lean`'s
    `lighting_vm.wgsl` kernel (`ior = 1.5`, `f0 = 0.04`, `roughness = 0.32 >= 0.045`,
    `albedo ∈ [0, 1]^3`). -/
def productionLightingBsdf : BsdfExpr :=
  .fresnelLayer 1500000 (.ggx 40000 320000) (.lambert 740000)

private def mkBox (lo hi : Int) : MicroInterval := { lo := lo, hi := hi, finite := true }

/-- Canonical `lib/kit/` material domain enclosures certified into `S_valid` at build time. -/
def kitMaterialPresets : List (String × MaterialBox × BsdfExpr) := [
  ("wood_oak",
    { albedoR := mkBox 520000 760000, albedoG := mkBox 360000 580000, albedoB := mkBox 220000 400000,
      roughness := mkBox 320000 780000, metallic := mkBox 0 0, ior := mkBox 1480000 1550000 },
    .fresnelLayer 1500000 (.ggx 40000 450000) (.orenNayar 740000 600000)),
  ("stone_masonry",
    { albedoR := mkBox 420000 680000, albedoG := mkBox 400000 660000, albedoB := mkBox 380000 620000,
      roughness := mkBox 580000 920000, metallic := mkBox 0 0, ior := mkBox 1500000 1600000 },
    .fresnelLayer 1520000 (.ggx 42000 720000) (.orenNayar 660000 780000)),
  ("nautical_brass",
    { albedoR := mkBox 720000 940000, albedoG := mkBox 560000 780000, albedoB := mkBox 220000 380000,
      roughness := mkBox 140000 420000, metallic := mkBox 850000 1000000, ior := mkBox 1800000 2600000 },
    .convexMix 900000 (.ggx 850000 220000) (.lambert 400000)),
  ("garment_cloth",
    { albedoR := mkBox 180000 840000, albedoG := mkBox 180000 820000, albedoB := mkBox 220000 860000,
      roughness := mkBox 700000 980000, metallic := mkBox 0 0, ior := mkBox 1450000 1550000 },
    .sggx 820000 850000),
  ("water_harbor",
    { albedoR := mkBox 80000 260000, albedoG := mkBox 220000 480000, albedoB := mkBox 360000 680000,
      roughness := mkBox 45000 180000, metallic := mkBox 0 0, ior := mkBox 1330000 1340000 },
    .fresnelLayer 1333000 (.ggx 20000 60000) (.dielectricInterface 1333000 200000 780000 1776889)),
  ("terrain_loam",
    { albedoR := mkBox 240000 540000, albedoG := mkBox 260000 560000, albedoB := mkBox 180000 380000,
      roughness := mkBox 720000 960000, metallic := mkBox 0 0, ior := mkBox 1450000 1550000 },
    .orenNayar 540000 840000),
  ("energy_arcane",
    { albedoR := mkBox 250000 950000, albedoG := mkBox 450000 950000, albedoB := mkBox 700000 980000,
      roughness := mkBox 120000 350000, metallic := mkBox 0 250000, ior := mkBox 1400000 1800000 },
    .fresnelLayer 1500000 (.ggx 40000 180000) (.lambert 880000))
]

/-- Production `certifyBsdf` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyBsdfRuntime (e : BsdfExpr) : Bool :=
  checkBsdfCert e

/-- Production `certifyMaterialBox` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyMaterialBoxRuntime (mb : MaterialBox) : Bool :=
  mb.inValidBox

/-- Certifies `productionLightingBsdf` and all `lib/kit/` material enclosures at build time. -/
def certifyAllKitMaterials : Except String Nat := do
  if !certifyBsdfRuntime productionLightingBsdf then
    throw "FAIL OpticalCert: production lighting_vm BSDF failed checkBsdfCert"
  let mut count : Nat := 0
  for (name, mbox, bsdf) in kitMaterialPresets do
    if !certifyMaterialBoxRuntime mbox then
      throw s!"FAIL OpticalCert ({name}): material box outside valid S_valid hyperbox"
    if !certifyBsdfRuntime bsdf then
      throw s!"FAIL OpticalCert ({name}): BSDF failed energy conservation / eta^2-reciprocity check"
    count := count + 1
  pure count

end Wrela.Impl.Verify.OpticalCert
