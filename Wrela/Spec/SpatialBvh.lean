/-
Conservative Morton/LBVH Spatial Index Specification (`Wrela.Spec.SpatialBvh`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Defines 3D AABB overlap, 30-bit Morton encoding, capability-masked spatial entries
(`SPATIAL_QUERY_MASK`), LBVH tree traversal, and the overlap completeness theorem
(`object_overlaps_query ∧ cap_matches → returned_by_query`).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.SpatialBvh

open Wrela.Spec.Genesis

/-- 3D axis-aligned bounding box over fixed-point / integer spatial coordinates. -/
structure Aabb3 where
  minX : Int
  minY : Int
  minZ : Int
  maxX : Int
  maxY : Int
  maxZ : Int
  deriving DecidableEq, BEq

def Aabb3.overlaps (a b : Aabb3) : Bool :=
  (a.minX ≤ b.maxX) && (b.minX ≤ a.maxX) &&
  (a.minY ≤ b.maxY) && (b.minY ≤ a.maxY) &&
  (a.minZ ≤ b.maxZ) && (b.minZ ≤ a.maxZ)

def Aabb3.contains (outer inner : Aabb3) : Bool :=
  (outer.minX ≤ inner.minX) && (inner.maxX ≤ outer.maxX) &&
  (outer.minY ≤ inner.minY) && (inner.maxY ≤ outer.maxY) &&
  (outer.minZ ≤ inner.minZ) && (inner.maxZ ≤ outer.maxZ)

def Aabb3.union (a b : Aabb3) : Aabb3 := {
  minX := if a.minX ≤ b.minX then a.minX else b.minX
  minY := if a.minY ≤ b.minY then a.minY else b.minY
  minZ := if a.minZ ≤ b.minZ then a.minZ else b.minZ
  maxX := if a.maxX ≥ b.maxX then a.maxX else b.maxX
  maxY := if a.maxY ≥ b.maxY then a.maxY else b.maxY
  maxZ := if a.maxZ ≥ b.maxZ then a.maxZ else b.maxZ
}

/-- Spreads 10 bits into 30 bits with 2 zero bits between each bit (for 3D Morton Z-order). -/
def expandBits10 (v : BitVec 32) : BitVec 32 :=
  let x := v &&& 0x000003FF#32
  let x := (x ||| (x <<< 16)) &&& 0x030000FF#32
  let x := (x ||| (x <<< 8)) &&& 0x0300F00F#32
  let x := (x ||| (x <<< 4)) &&& 0x030C30C3#32
  (x ||| (x <<< 2)) &&& 0x09249249#32

/-- 30-bit 3D Morton code interleaving `(x, y, z)` (`10` bits each). -/
def morton3D (x y z : BitVec 32) : BitVec 32 :=
  (expandBits10 x <<< 2) ||| (expandBits10 y <<< 1) ||| expandBits10 z

/-- Spatial scene object with AABB and capability mask (`SPATIAL_QUERY_MASK`). -/
structure SpatialEntry where
  id : Nat
  box : Aabb3
  capMask : BitVec 32
  deriving DecidableEq, BEq

/-- Conservative LBVH tree (`leaf` holds an entry; `branch` caches conservative union AABB & OR'd capMask). -/
inductive BvhTree where
  | leaf (e : SpatialEntry)
  | branch (bounds : Aabb3) (capUnion : BitVec 32) (left right : BvhTree)
  deriving DecidableEq, BEq

def BvhTree.bounds : BvhTree → Aabb3
  | .leaf e => e.box
  | .branch b _ _ _ => b

def BvhTree.capUnion : BvhTree → BitVec 32
  | .leaf e => e.capMask
  | .branch _ c _ _ => c

/-- Predicate stating that every internal node conservatively encloses both children's AABBs and capMasks. -/
def BvhTree.conservative : BvhTree → Prop
  | .leaf _ => True
  | .branch b c l r =>
    b.contains l.bounds = true ∧
    b.contains r.bounds = true ∧
    (l.capUnion &&& c = l.capUnion) ∧
    (r.capUnion &&& c = r.capUnion) ∧
    l.conservative ∧ r.conservative

/-- Collects all entries stored in a `BvhTree`. -/
def BvhTree.entries : BvhTree → List SpatialEntry
  | .leaf e => [e]
  | .branch _ _ l r => l.entries ++ r.entries

/-- Capability-masked LBVH overlap query (`SPATIAL_QUERY_MASK`). -/
def bvhQuery (t : BvhTree) (qBox : Aabb3) (qMask : BitVec 32) : List Nat :=
  match t with
  | .leaf e =>
    if e.box.overlaps qBox && ((e.capMask &&& qMask) != 0#32) then [e.id] else []
  | .branch b c l r =>
    if b.overlaps qBox && ((c &&& qMask) != 0#32) then
      bvhQuery l qBox qMask ++ bvhQuery r qBox qMask
    else []

/-- Helper: if `outer.contains inner` and `inner.overlaps q`, then `outer.overlaps q`. -/
theorem aabb_contains_overlaps (outer inner q : Aabb3)
    (hc : outer.contains inner = true) (ho : inner.overlaps q = true) :
    outer.overlaps q = true := by
  unfold Aabb3.contains at hc
  unfold Aabb3.overlaps at ho ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ho ⊢
  omega

/-- Helper: if `childCap &&& parentCap = childCap` and `childCap &&& qMask ≠ 0`,
    then `parentCap &&& qMask ≠ 0`. -/
theorem capUnion_nonzero (childCap parentCap qMask : BitVec 32)
    (hsub : childCap &&& parentCap = childCap)
    (hnz : (childCap &&& qMask != 0#32) = true) :
    (parentCap &&& qMask != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq] at hnz ⊢
  intro hzero
  apply hnz
  calc
    childCap &&& qMask = (childCap &&& parentCap) &&& qMask := by rw [hsub]
    _ = childCap &&& (parentCap &&& qMask) := BitVec.and_assoc childCap parentCap qMask
    _ = childCap &&& 0#32 := by rw [hzero]
    _ = 0#32 := BitVec.and_zero

/-- Helper: every leaf entry inside a conservative `BvhTree` has its box contained in `t.bounds`
    and its `capMask` included in `t.capUnion`. -/
theorem bvh_entry_enclosed (t : BvhTree) (e : SpatialEntry)
    (hcons : t.conservative) (hmem : e ∈ t.entries) :
    t.bounds.contains e.box = true ∧ (e.capMask &&& t.capUnion = e.capMask) := by
  induction t with
  | leaf e0 =>
    simp only [BvhTree.entries, List.mem_singleton] at hmem
    subst hmem
    refine ⟨?_, BitVec.and_self⟩
    unfold BvhTree.bounds Aabb3.contains
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  | branch b c l r ihl ihr =>
    rcases hcons with ⟨hcl, hcr, hml, hmr, hlcons, hrcons⟩
    simp only [BvhTree.entries, List.mem_append] at hmem
    rcases hmem with hl | hr
    · have ⟨hbl, hcl'⟩ := ihl hlcons hl
      refine ⟨?_, ?_⟩
      · unfold BvhTree.bounds Aabb3.contains at hcl hbl ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl hbl ⊢
        omega
      · calc
          e.capMask &&& c = (e.capMask &&& l.capUnion) &&& c := by rw [hcl']
          _ = e.capMask &&& (l.capUnion &&& c) := BitVec.and_assoc _ _ _
          _ = e.capMask &&& l.capUnion := by rw [hml]
          _ = e.capMask := hcl'
    · have ⟨hbr, hcr'⟩ := ihr hrcons hr
      refine ⟨?_, ?_⟩
      · unfold BvhTree.bounds Aabb3.contains at hcr hbr ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr hbr ⊢
        omega
      · calc
          e.capMask &&& c = (e.capMask &&& r.capUnion) &&& c := by rw [hcr']
          _ = e.capMask &&& (r.capUnion &&& c) := BitVec.and_assoc _ _ _
          _ = e.capMask &&& r.capUnion := by rw [hmr]
          _ = e.capMask := hcr'

/-- **Conservative LBVH Overlap Completeness Theorem (Pure-Kernel):**
    If `t` is conservative and `e ∈ t.entries` overlaps `qBox` and matches `qMask`,
    then `e.id ∈ bvhQuery t qBox qMask`. -/
theorem bvhQuery_complete (t : BvhTree) (e : SpatialEntry) (qBox : Aabb3) (qMask : BitVec 32)
    (hcons : t.conservative) (hmem : e ∈ t.entries)
    (hov : e.box.overlaps qBox = true) (hcap : (e.capMask &&& qMask != 0#32) = true) :
    e.id ∈ bvhQuery t qBox qMask := by
  induction t with
  | leaf e0 =>
    simp only [BvhTree.entries, List.mem_singleton] at hmem
    subst hmem
    simp [bvhQuery, hov, hcap]
  | branch b c l r ihl ihr =>
    have ⟨hbEnc, hcEnc⟩ := bvh_entry_enclosed (.branch b c l r) e hcons hmem
    have hbOv : b.overlaps qBox = true := aabb_contains_overlaps b e.box qBox hbEnc hov
    have hcNz : (c &&& qMask != 0#32) = true := capUnion_nonzero e.capMask c qMask hcEnc hcap
    rcases hcons with ⟨_, _, _, _, hlcons, hrcons⟩
    simp only [bvhQuery, hbOv, hcNz, Bool.and_self, ↓reduceIte, List.mem_append]
    simp only [BvhTree.entries, List.mem_append] at hmem
    rcases hmem with hl | hr
    · exact Or.inl (ihl hlcons hl)
    · exact Or.inr (ihr hrcons hr)

-- Concrete positive & negative witnesses (Pure-Kernel)

private def parryBox : Aabb3 := { minX := 0, minY := 0, minZ := 0, maxX := 10, maxY := 10, maxZ := 10 }
private def boltBox  : Aabb3 := { minX := 5, minY := 5, minZ := 5, maxX := 15, maxY := 15, maxZ := 15 }
private def farBox   : Aabb3 := { minX := 50, minY := 50, minZ := 50, maxX := 60, maxY := 60, maxZ := 60 }

theorem witness_accept_spatial_bvh :
    let t := BvhTree.branch (parryBox.union farBox) 0x3#32
      (.leaf { id := 1, box := parryBox, capMask := 0x1#32 })
      (.leaf { id := 2, box := farBox, capMask := 0x2#32 })
    bvhQuery t boltBox 0x1#32 = [1] := by
  decide

theorem witness_reject_spatial_missed_aabb :
    -- A non-conservative parent box (missing `parryBox`) wrongly drops overlapping entry `1`!
    let badTree := BvhTree.branch farBox 0x3#32
      (.leaf { id := 1, box := parryBox, capMask := 0x1#32 })
      (.leaf { id := 2, box := farBox, capMask := 0x2#32 })
    bvhQuery badTree boltBox 0x1#32 = [] := by
  decide

theorem witness_reject_spatial_cap_mismatch :
    let t := BvhTree.leaf { id := 1, box := parryBox, capMask := 0x1#32 }
    bvhQuery t boltBox 0x2#32 = [] := by
  decide

end Wrela.Spec.SpatialBvh
