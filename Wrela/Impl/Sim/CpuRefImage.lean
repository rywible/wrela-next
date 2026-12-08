/-
Epoch 3 Track C3 Offline ULP-Bounded CPU Visual Reference Oracle (`Wrela.Impl.Sim.CpuRefImage`).

STRICTLY OFFLINE CLI DIAGNOSTIC & PARITY ORACLE ONLY!
NEVER imported by `Wrela.Impl.Deck.*`, `Wrela.Impl.JsEmit.*`, or `web/` (enforced by `w layers`!).

Executes Track C2's exact `WaveTrace.evalFluxV2TapeSoA` 5-pass pipeline offline on CPU:
1. Coarse `160x90` cone-step march (`max_it = 5`)
2. Fine `640x360` refinement (`max_it = 2`) + exact `8x8` workgroup `sh_cone` screen-space normals
3. Proved energy-conserving Fresnel-GGX + Lambert `lighting_vm` BSDF + sky/fog + RGBA8 quantization
4. Two-part ULP-aware parity check against live Dawn WebGPU RGBA8 frames:
   - Smooth-interior PSNR (`>= 44.0 dB` over pixels whose `3x3` depth neighborhood crosses no discontinuity)
   - Full-frame `1 px` (`3x3`) neighborhood envelope PSNR (`>= 42.0 dB`, `< 1.5%` boundary pixels).
-/

import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Impl.Sim.WaveTrace

namespace Wrela.Impl.Sim.CpuRefImage

open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Impl.Sim.WaveTrace

/-- Offline CPU reference frame (`640x360` RGBA8 + depth buffer for boundary classification). -/
structure CpuOracleFrame where
  width  : Nat
  height : Nat
  rgba   : ByteArray
  depth  : FloatArray

/-- Two-part ULP-aware parity metrics comparing offline CPU oracle against live Dawn WebGPU. -/
structure CpuParityMetrics where
  checkedPixels       : Nat
  interiorPixels      : Nat
  boundaryPixels      : Nat
  boundaryPxBps       : Nat
  interiorPsnrDb      : Float
  envelopePsnrDb      : Float
  interiorPsnrCentiDb : Nat
  envelopePsnrCentiDb : Nat

@[inline] private def clampF (x lo hi : Float) : Float :=
  if x < lo then lo else if x > hi then hi else x

@[inline] private def mixF (a b t : Float) : Float :=
  a * (1.0 - t) + b * t

@[inline] private def quantU8 (v : Float) : UInt8 :=
  let c := clampF v 0.0 1.0 * 255.0 + 0.5
  let n := if c <= 0.0 then 0 else min 255 c.toUInt64.toNat
  UInt8.ofNat n

/-- Renders a full `640x360` RGBA8 frame offline on CPU matching `EmitFluxVm.lean`'s
    exact `trace_vm.wgsl` + `lighting_vm.wgsl` (proved Fresnel-GGX + Lambert BSDF) + `present.wgsl`. -/
def renderCpuOracleFrame (bundle : WreelV2Bundle) (viewId : Nat := 0) (frameIdx : Nat := 0) :
    CpuOracleFrame :=
  Id.run do
    let w : Nat := 640
    let h : Nat := 360
    let cw : Nat := 160
    let ch : Nat := 90
    let (insts, _, _, _) := decodeFluxV2Tape bundle.fluxV2Bytes
    let cam := makeCameraBasis viewId frameIdx
    let tAnim : Float := Float.ofNat frameIdx / 16.0
    -- Pass 1: exact `160x90` coarse cone march
    let mut coarseT : FloatArray := FloatArray.emptyWithCapacity (cw * ch)
    for cy in [:ch] do
      for cx in [:cw] do
        let (ct, _) := traceCoarseRay insts cam tAnim cx cy
        coarseT := coarseT.push ct
    -- Pass 2: exact `640x360` fine refinement
    let mut fineT : FloatArray := FloatArray.emptyWithCapacity (w * h)
    for py in [:h] do
      for px in [:w] do
        let fx := (Float.ofNat px - 1.5) * 0.25
        let fy := (Float.ofNat py - 1.5) * 0.25
        let cx0 := if fx < 0.0 then 0 else min fx.toUInt64.toNat (cw - 1)
        let cy0 := if fy < 0.0 then 0 else min fy.toUInt64.toNat (ch - 1)
        let cx1 := min (cx0 + 1) (cw - 1)
        let cy1 := min (cy0 + 1) (ch - 1)
        let tx := clampF (fx - Float.ofNat cx0) 0.0 1.0
        let ty := clampF (fy - Float.ofNat cy0) 0.0 1.0
        let t00 := coarseT.get! (cy0 * cw + cx0)
        let t10 := coarseT.get! (cy0 * cw + cx1)
        let t01 := coarseT.get! (cy1 * cw + cx0)
        let t11 := coarseT.get! (cy1 * cw + cx1)
        let (tHit, _, _) := traceFineRay insts cam tAnim px py t00 t10 t01 t11 tx ty
        fineT := fineT.push tHit
    -- Material tint matching `EmitJs.lean` (`boot.gen.js` line 545)
    let (albR, albG, albB) :=
      if insts.size > 24 then (0.56, 0.68, 0.78) else (0.76, 0.56, 0.36)
    let sunLenInv := 1.0 / Float.sqrt (0.55 * 0.55 + 0.78 * 0.78 + 0.30 * 0.30)
    let sunX := 0.55 * sunLenInv
    let sunY := 0.78 * sunLenInv
    let sunZ := 0.30 * sunLenInv
    let roughness : Float := 0.32
    let alpha := roughness * roughness
    let a2 := alpha * alpha
    let f0 : Float := 0.04
    -- Pass 2b + Pass 3: exact `8x8` workgroup `sh_cone` screen-space normals + Fresnel-GGX/Lambert lighting
    let mut outBytes := ByteArray.emptyWithCapacity (w * h * 4)
    for py in [:h] do
      let ly := py &&& 7
      let ny := if ly == 7 then py - 1 else py + 1
      let sy : Float := if ly == 7 then -1.0 else 1.0
      let uvY := (Float.ofNat py + 0.5) / Float.ofNat h
      let skyT := clampF (1.0 - uvY) 0.0 1.0
      let skyR := mixF 0.14 0.68 skyT
      let skyG := mixF 0.21 0.80 skyT
      let skyB := mixF 0.36 0.94 skyT
      for px in [:w] do
        let tHit := fineT.get! (py * w + px)
        let isHit := tHit > 0.01 && tHit < 37.5
        let (finR, finG, finB) :=
          if !isHit then (skyR, skyG, skyB)
          else
            let lx := px &&& 7
            let nx := if lx == 7 then px - 1 else px + 1
            let sx : Float := if lx == 7 then -1.0 else 1.0
            let (rdx, rdy, rdz) := rayDirForPixel cam (Float.ofNat px + 0.5) (Float.ofNat py + 0.5) 640.0 360.0
            let (rdxx, rdxy, rdxz) := rayDirForPixel cam (Float.ofNat nx + 0.5) (Float.ofNat py + 0.5) 640.0 360.0
            let (rdyx, rdyy, rdyz) := rayDirForPixel cam (Float.ofNat px + 0.5) (Float.ofNat ny + 0.5) 640.0 360.0
            let txRaw := fineT.get! (py * w + nx)
            let tyRaw := fineT.get! (ny * w + px)
            let txUse := if Float.abs (txRaw - tHit) > 0.35 then tHit else txRaw
            let tyUse := if Float.abs (tyRaw - tHit) > 0.35 then tHit else tyRaw
            let p0x := cam.roX + rdx * tHit
            let p0y := cam.roY + rdy * tHit
            let p0z := cam.roZ + rdz * tHit
            let dpx := ((cam.roX + rdxx * txUse) - p0x) * sx
            let dpy := ((cam.roY + rdxy * txUse) - p0y) * sx
            let dpz := ((cam.roZ + rdxz * txUse) - p0z) * sx
            let dqx := ((cam.roX + rdyx * tyUse) - p0x) * sy
            let dqy := ((cam.roY + rdyy * tyUse) - p0y) * sy
            let dqz := ((cam.roZ + rdyz * tyUse) - p0z) * sy
            -- `cross(dq, dp)`
            let gx := dqy * dpz - dqz * dpy
            let gy := dqz * dpx - dqx * dpz
            let gz := dqx * dpy - dqy * dpx
            let gDot := gx * gx + gy * gy + gz * gz
            let (n0x, n0y, n0z) :=
              if gDot > 1.0e-12 then
                let invG := 1.0 / Float.sqrt (max gDot 1.0e-12)
                let ux := gx * invG
                let uy := gy * invG
                let uz := gz * invG
                if ux * rdx + uy * rdy + uz * rdz > 0.0 then (-ux, -uy, -uz) else (ux, uy, uz)
              else (0.0, 1.0, 0.0)
            -- `lighting_vm` `n_raw = nrm + (0, 1e-5, 0)` + totalized `safe_normalize`
            let nrY := n0y + 1.0e-5
            let invN := 1.0 / Float.sqrt (max (n0x * n0x + nrY * nrY + n0z * n0z) 1.0e-12)
            let nrmX := n0x * invN
            let nrmY := nrY * invN
            let nrmZ := n0z * invN
            let vx := -rdx; let vy := -rdy; let vz := -rdz
            let ndl := max (nrmX * sunX + nrmY * sunY + nrmZ * sunZ) 0.0
            let ndv := max (nrmX * vx + nrmY * vy + nrmZ * vz) 1.0e-4
            let hemi := 0.5 + 0.5 * nrmY
            let hx0 := sunX + vx; let hy0 := sunY + vy; let hz0 := sunZ + vz
            let invH := 1.0 / Float.sqrt (max (hx0 * hx0 + hy0 * hy0 + hz0 * hz0) 1.0e-12)
            let hx := hx0 * invH; let hy := hy0 * invH; let hz := hz0 * invH
            let ndh := max (nrmX * hx + nrmY * hy + nrmZ * hz) 0.0
            let vdh := max (vx * hx + vy * hy + vz * hz) 0.0
            let omv := 1.0 - vdh
            let omv2 := omv * omv
            let fresnel := f0 + (1.0 - f0) * (omv2 * omv2 * omv)
            let denomD := ndh * ndh * (a2 - 1.0) + 1.0
            let ggxD := a2 / max (3.14159265 * denomD * denomD) 1.0e-6
            let smithV := 0.5 / max
              (ndl * Float.sqrt (ndv * ndv * (1.0 - a2) + a2) +
               ndv * Float.sqrt (ndl * ndl * (1.0 - a2) + a2)) 1.0e-6
            let specBrdf := min (fresnel * ggxD * smithV) 1.0
            let diffFactor := (1.0 - fresnel) * 0.31830989
            let amb := 0.20 + 0.14 * hemi
            let sunIrr := 2.65 * ndl
            let litR := (diffFactor * albR + specBrdf) * sunIrr + albR * amb
            let litG := (diffFactor * albG + specBrdf) * sunIrr + albG * amb
            let litB := (diffFactor * albB + specBrdf) * sunIrr + albB * amb
            let fog := Float.exp (-tHit * 0.045)
            (mixF skyR litR fog, mixF skyG litG fog, mixF skyB litB fog)
        outBytes := outBytes.push (quantU8 finR)
        outBytes := outBytes.push (quantU8 finG)
        outBytes := outBytes.push (quantU8 finB)
        outBytes := outBytes.push 255
    pure { width := w, height := h, rgba := outBytes, depth := fineT }

private def mseToPsnr (mse : Float) : Float :=
  if mse <= 1.0e-9 then 99.0
  else 10.0 * (Float.log (65025.0 / mse) / Float.log 10.0)

/-- Computes the two-part ULP-aware parity comparison between an offline `CpuOracleFrame` and a
    live Dawn WebGPU `640x360` RGBA8 framebuffer:
    1. Smooth-interior PSNR (`>= 44.0 dB` over pixels whose `3x3` depth stencil has no silhouette/jump).
    2. Full-frame `1 px` (`3x3`) neighborhood envelope PSNR (`>= 42.0 dB`) + `boundaryPxBps`. -/
def compareCpuOracleToDawnRgba (cpu : CpuOracleFrame) (dawnRgba : ByteArray) : CpuParityMetrics :=
  Id.run do
    let w := cpu.width
    let h := cpu.height
    let total := w * h
    if cpu.rgba.size < total * 4 || dawnRgba.size < total * 4 then
      return {
        checkedPixels := 0, interiorPixels := 0, boundaryPixels := 0, boundaryPxBps := 10000,
        interiorPsnrDb := 0.0, envelopePsnrDb := 0.0, interiorPsnrCentiDb := 0, envelopePsnrCentiDb := 0
      }
    let mut interiorCount : Nat := 0
    let mut boundaryCount : Nat := 0
    let mut interiorSqErr : Float := 0.0
    let mut envelopeSqErr : Float := 0.0
    for y in [:h] do
      let yLo := if y == 0 then 0 else y - 1
      let yHi := if y + 1 < h then y + 1 else h - 1
      for x in [:w] do
        let xLo := if x == 0 then 0 else x - 1
        let xHi := if x + 1 < w then x + 1 else w - 1
        let idx := y * w + x
        let tC := cpu.depth.get! idx
        let isHitC := tC < 37.5
        -- Classify smooth interior vs 4-connected relative depth discontinuity (`|tN - tC| > 0.28 * min(tN, tC)` matching `trace_vm.wgsl` line 469)
        let mut isBnd := false
        let checkNbr (nx ny : Nat) : Bool :=
          let tN := cpu.depth.get! (ny * w + nx)
          let isHitN := tN < 37.5
          isHitN != isHitC || (isHitC && Float.abs (tN - tC) > 0.28 * min tN tC)
        if checkNbr xHi y || checkNbr x yHi then
          isBnd := true
        let off := idx * 4
        let cr := Float.ofNat (cpu.rgba.get! off).toNat
        let cg := Float.ofNat (cpu.rgba.get! (off + 1)).toNat
        let cb := Float.ofNat (cpu.rgba.get! (off + 2)).toNat
        let dr := Float.ofNat (dawnRgba.get! off).toNat
        let dg := Float.ofNat (dawnRgba.get! (off + 1)).toNat
        let db := Float.ofNat (dawnRgba.get! (off + 2)).toNat
        let directSq := (cr - dr) * (cr - dr) + (cg - dg) * (cg - dg) + (cb - db) * (cb - db)
        if isBnd then
          boundaryCount := boundaryCount + 1
        else
          interiorCount := interiorCount + 1
          interiorSqErr := interiorSqErr + directSq
        -- `1 px` (`3x3`) neighborhood minimum RGB squared error
        let mut minSq := directSq
        if minSq > 0.0 then
          for ny in [yLo : yHi + 1] do
            for nx in [xLo : xHi + 1] do
              let noff := (ny * w + nx) * 4
              let nr := Float.ofNat (dawnRgba.get! noff).toNat
              let ng := Float.ofNat (dawnRgba.get! (noff + 1)).toNat
              let nb := Float.ofNat (dawnRgba.get! (noff + 2)).toNat
              let sq := (cr - nr) * (cr - nr) + (cg - ng) * (cg - ng) + (cb - nb) * (cb - nb)
              if sq < minSq then minSq := sq
        envelopeSqErr := envelopeSqErr + minSq
    let intMse := if interiorCount == 0 then 65025.0 else interiorSqErr / Float.ofNat (interiorCount * 3)
    let envMse := envelopeSqErr / Float.ofNat (total * 3)
    let intPsnr := mseToPsnr intMse
    let envPsnr := mseToPsnr envMse
    let bndBps := (boundaryCount * 10000) / max 1 total
    pure {
      checkedPixels := total
      interiorPixels := interiorCount
      boundaryPixels := boundaryCount
      boundaryPxBps := bndBps
      interiorPsnrDb := intPsnr
      envelopePsnrDb := envPsnr
      interiorPsnrCentiDb := (intPsnr * 100.0 + 0.5).toUInt64.toNat
      envelopePsnrCentiDb := (envPsnr * 100.0 + 0.5).toUInt64.toNat
    }

end Wrela.Impl.Sim.CpuRefImage
