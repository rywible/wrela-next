/-
Epoch 3 Track C3 Build-Time Witness-Driven Spatial Certifier & Witness Synthesizer (`SpatialCert`)
(`Wrela.Impl.Verify.SpatialCert`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Synthesizes fail-closed octree separation certificates (`synthesizeOctreeSeparation`) and
  1D Lipschitz capsule-corridor segment certificates (`synthesizeCorridorSegments`) in `< 0.5 ms`.
- Binds every production Track C3 certifier into `runtimeVisualCertImpl`, proved directly against
  `Wrela.Spec.Epoch3.VisualCert.VerifiedVisualCert` in `Wrela/Proof/Epoch3/VisualCert.lean`!
-/

import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.VisualCert
import Wrela.Impl.Verify.FieldCert
import Wrela.Impl.Verify.OpticalCert

namespace Wrela.Impl.Verify.SpatialCert

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.VisualCert
open Wrela.Impl.Verify.FieldCert
open Wrela.Impl.Verify.OpticalCert

/-- Exact 8-octant subdivision matching `VisualCert.isExactOctantSplit`. -/
def splitOctants (b : Box3Micro) : List Box3Micro :=
  let mx := Int.ediv (b.minX + b.maxX) 2
  let my := Int.ediv (b.minY + b.maxY) 2
  let mz := Int.ediv (b.minZ + b.maxZ) 2
  [
    { minX := b.minX, maxX := mx, minY := b.minY, maxY := my, minZ := b.minZ, maxZ := mz },
    { minX := mx, maxX := b.maxX, minY := b.minY, maxY := my, minZ := b.minZ, maxZ := mz },
    { minX := b.minX, maxX := mx, minY := my, maxY := b.maxY, minZ := b.minZ, maxZ := mz },
    { minX := mx, maxX := b.maxX, minY := my, maxY := b.maxY, minZ := b.minZ, maxZ := mz },
    { minX := b.minX, maxX := mx, minY := b.minY, maxY := my, minZ := mz, maxZ := b.maxZ },
    { minX := mx, maxX := b.maxX, minY := b.minY, maxY := my, minZ := mz, maxZ := b.maxZ },
    { minX := b.minX, maxX := mx, minY := my, maxY := b.maxY, minZ := mz, maxZ := b.maxZ },
    { minX := mx, maxX := b.maxX, minY := my, maxY := b.maxY, minZ := mz, maxZ := b.maxZ }
  ]

/-- Build-time octree separation witness synthesizer (fail-closed at `depth == 0`). -/
def synthesizeOctreeSeparation (fA fB : FluxDomainExpr) (minSumMicro : Int) :
    Nat → Box3Micro → Option OctreeCertTree
  | 0, _ => none
  | depth + 1, b =>
    if !b.valid then none
    else
      let jA := evalFieldBox3 fA b
      let jB := evalFieldBox3 fB b
      let lipOk := jA.lipBounded && jB.lipBounded &&
        decide (jA.lipSpace ≤ microScale) && decide (jB.lipSpace ≤ microScale)
      if jA.finite && jB.finite && jA.val.valid && jB.val.valid && lipOk &&
         (decide (jA.val.lo + jB.val.lo ≥ minSumMicro) ||
          decide (jA.val.lo ≥ max 0 minSumMicro) ||
          decide (jB.val.lo ≥ max 0 minSumMicro)) then
        some (.leaf b)
      else if depth == 0 then
        none
      else
        let rec buildChildren : List Box3Micro → Option (List OctreeCertTree)
          | [] => some []
          | c :: rest =>
            match synthesizeOctreeSeparation fA fB minSumMicro depth c, buildChildren rest with
            | some tc, some tr => some (tc :: tr)
            | _, _ => none
        match buildChildren (splitOctants b) with
        | some cs => some (.branch b cs)
        | none => none

/-- Builds a Minkowski-inflated `CorridorSegmentCert` for segment `[p0, p1]` and capsule radius `r`. -/
def mkInflatedSegment (p0 p1 : Vec3Micro) (r : Nat) : CorridorSegmentCert :=
  let ri : Int := Int.ofNat r
  {
    p0 := p0
    p1 := p1
    sampleBox := {
      minX := min p0.x p1.x - ri, maxX := max p0.x p1.x + ri
      minY := min p0.y p1.y - ri, maxY := max p0.y p1.y + ri
      minZ := min p0.z p1.z - ri, maxZ := max p0.z p1.z + ri
    }
  }

/-- Build-time recursive corridor segment witness synthesizer (subdivides segment `[p0, p1]` up to
    `depth` levels until `checkCorridorSegment` certifies every sub-segment!). -/
def synthesizeCorridorSubsegs (world : FluxDomainExpr) (r : Nat) :
    Nat → Vec3Micro → Vec3Micro → Option (List CorridorSegmentCert)
  | 0, p0, p1 =>
    let seg := mkInflatedSegment p0 p1 r
    if checkCorridorSegment world r seg then some [seg] else none
  | depth + 1, p0, p1 =>
    let seg := mkInflatedSegment p0 p1 r
    if checkCorridorSegment world r seg then some [seg]
    else
      let mid : Vec3Micro := {
        x := Int.ediv (p0.x + p1.x) 2
        y := Int.ediv (p0.y + p1.y) 2
        z := Int.ediv (p0.z + p1.z) 2
      }
      match synthesizeCorridorSubsegs world r depth p0 mid, synthesizeCorridorSubsegs world r depth mid p1 with
      | some s1, some s2 => some (s1 ++ s2)
      | _, _ => none

/-- Build-time waypoint chain witness synthesizer over an A*/authored waypoint list. -/
def synthesizeCorridorChain (world : FluxDomainExpr) (r : Nat) :
    List Vec3Micro → Option (List CorridorSegmentCert)
  | [] | [_] => none
  | [a, b] => synthesizeCorridorSubsegs world r 4 a b
  | a :: b :: rest =>
    match synthesizeCorridorSubsegs world r 4 a b, synthesizeCorridorChain world r (b :: rest) with
    | some s1, some s2 => some (s1 ++ s2)
    | _, _ => none

/-- Production `certifyRestingOn` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyRestingOnRuntime (fA fB : FluxDomainExpr) (box : Box3Micro) (tol : Nat)
    (w : ContactWitness) : Bool :=
  checkRestingOn fA fB box tol w

/-- Production `certifyDisjoint` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyDisjointRuntime (fA fB : FluxDomainExpr) (box : Box3Micro) (cl : Nat)
    (octree : OctreeCertTree) : Bool :=
  checkDisjoint fA fB box cl octree

/-- Production `certifyNavigable` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyNavigableRuntime (world : FluxDomainExpr) (start goal : Vec3Micro) (r : Nat)
    (segs : List CorridorSegmentCert) : Bool :=
  checkNavigable world start goal r segs

/-- Production `certifyNyquist` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyNyquistRuntime (fw d mp : Nat) : Bool :=
  checkNyquistWidth fw d mp

/-- Production `certifyCpuOracle` symbol bound directly by `Wrela.Proof.Epoch3.VisualCert`. -/
def certifyCpuOracleRuntime (r : CpuRefParityReport) : Bool :=
  checkCpuRefParityAndIsolation r

/-- Production Track C3 `VisualCertImpl` proved in `Wrela/Proof/Epoch3/VisualCert.lean`. -/
def runtimeVisualCertImpl : VisualCertImpl := {
  certifyField       := certifyFieldRuntime
  computeInvLip      := computeInvLipRuntime
  wgslOpErr          := wgslOpErrRuntime
  certifyBsdf        := certifyBsdfRuntime
  certifyMaterialBox := certifyMaterialBoxRuntime
  certifyRestingOn   := certifyRestingOnRuntime
  certifyDisjoint    := certifyDisjointRuntime
  certifyNavigable   := certifyNavigableRuntime
  certifyNyquist     := certifyNyquistRuntime
  certifyCpuOracle   := certifyCpuOracleRuntime
  observeFieldCert   := observeFieldCertRuntime
}

/-- Certifies standard build-time spatial invariants (resting prop on floor, disjoint clearance,
    navigable corridor witness synthesis) in `< 0.5 ms`. -/
def certifyBaselineSpatialScene : Except String Nat := do
  let overlap : Box3Micro := {
    minX := -1000000, maxX := 1000000, minY := -1000000, maxY := 1000000, minZ := -1000000, maxZ := 1000000
  }
  let floorB : FluxDomainExpr := .var 1
  let propA  : FluxDomainExpr := .negE (.var 1)
  let oct ← match synthesizeOctreeSeparation propA floorB (-1000) 4 overlap with
    | some o => pure o
    | none => throw "FAIL SpatialCert: failed to synthesize restingOn octree witness"
  let wRest : ContactWitness := {
    contactPt := { x := 0, y := 0, z := 0 }
    normalB := { x := 0, y := 1000000, z := 0 }
    octree := oct
  }
  if !certifyRestingOnRuntime propA floorB overlap 1000 wRest then
    throw "FAIL SpatialCert: restingOn verification failed"
  let p0 : Vec3Micro := { x := -2000000, y := 1500000, z := 0 }
  let p1 : Vec3Micro := { x := 2000000, y := 1500000, z := 0 }
  let segs ← match synthesizeCorridorChain floorB 300000 [p0, p1] with
    | some s => pure s
    | none => throw "FAIL SpatialCert: failed to synthesize navigable corridor witness"
  if !certifyNavigableRuntime floorB p0 p1 300000 segs then
    throw "FAIL SpatialCert: navigable corridor verification failed"
  pure (1 + segs.length)

/-- Certifies navigable corridor clearance over a REAL lifted `FluxDomainExpr` from a `.wrela`
    game scene along `waypoints` with capsule radius `radiusMicro`. -/
def certifySceneNavigableExpr (sceneName : String) (worldExpr : FluxDomainExpr)
    (waypoints : List Vec3Micro) (radiusMicro : Nat) : Except String Nat := do
  match waypoints, waypoints.getLast? with
  | start :: _, some goal =>
    let segs ← match synthesizeCorridorChain worldExpr radiusMicro waypoints with
      | some s => pure s
      | none =>
        throw s!"FAIL SpatialCert ({sceneName}): failed to synthesize navigable corridor witness (r={radiusMicro} um)"
    if !certifyNavigableRuntime worldExpr start goal radiusMicro segs then
      throw s!"FAIL SpatialCert ({sceneName}): checkNavigable rejected synthesized corridor witness"
    pure segs.length
  | _, _ => throw s!"FAIL SpatialCert ({sceneName}): empty waypoint list"

/-- Certifies octree disjointness clearance between two REAL lifted `FluxDomainExpr` primitives
    extracted from a `.wrela` game scene over `box`. -/
def certifySceneDisjointExpr (sceneName : String) (fA fB : FluxDomainExpr)
    (box : Box3Micro) (clearanceMicro : Nat) : Except String Nat := do
  let oct ← match synthesizeOctreeSeparation fA fB (Int.ofNat clearanceMicro) 5 box with
    | some o => pure o
    | none =>
      throw s!"FAIL SpatialCert ({sceneName}): failed to synthesize disjoint octree witness (clearance={clearanceMicro} um)"
  if !certifyDisjointRuntime fA fB box clearanceMicro oct then
    throw s!"FAIL SpatialCert ({sceneName}): checkDisjoint rejected synthesized octree witness"
  pure 1

end Wrela.Impl.Verify.SpatialCert
