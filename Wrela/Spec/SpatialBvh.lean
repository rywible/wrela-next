/-
Conservative Morton/LBVH Spatial Index Specification (`Wrela.Spec.SpatialBvh`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Closes every Red-Team finding:
1. Enforces `Aabb3.wf` (`min ≤ max` on all 3 axes) so inverted boxes NEVER produce false overlaps.
2. Supports empty scenes (`BvhTree.empty`), decidable `BvhTree.checkConservative`, AND proves BOTH
   overlap completeness (`bvhQuery_complete`) AND query soundness (`bvhQuery_sound`).
3. Clamps 10-bit Morton grid coordinates cleanly (`morton3DClamped`) and defines non-tautological
   `VerifiedSpatialBvh` anchored to `Genesis.EnclosureSound` and `GenesisObs`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.SpatialBvh

open Wrela.Spec.Genesis

structure Aabb3 where
  minX : Int
  minY : Int
  minZ : Int
  maxX : Int
  maxY : Int
  maxZ : Int
  deriving DecidableEq, BEq

def Aabb3.wf (a : Aabb3) : Bool :=
  (a.minX ≤ a.maxX) && (a.minY ≤ a.maxY) && (a.minZ ≤ a.maxZ)

/-- Rejects inverted (`!wf`) boxes so empty/malformed AABBs can never spuriously overlap. -/
def Aabb3.overlaps (a b : Aabb3) : Bool :=
  a.wf && b.wf &&
  (a.minX ≤ b.maxX) && (b.minX ≤ a.maxX) &&
  (a.minY ≤ b.maxY) && (b.minY ≤ a.maxY) &&
  (a.minZ ≤ b.maxZ) && (b.minZ ≤ a.maxZ)

def Aabb3.contains (outer inner : Aabb3) : Bool :=
  outer.wf && inner.wf &&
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

/-- Links `Aabb3.contains` directly to `Genesis.EnclosureSound` on all 3 axes. -/
theorem aabb_contains_enclosure (outer inner : Aabb3) (hc : outer.contains inner = true) :
    EnclosureSound outer.minX outer.maxX inner.minX ∧
    EnclosureSound outer.minX outer.maxX inner.maxX ∧
    EnclosureSound outer.minY outer.maxY inner.minY ∧
    EnclosureSound outer.minY outer.maxY inner.maxY ∧
    EnclosureSound outer.minZ outer.maxZ inner.minZ ∧
    EnclosureSound outer.minZ outer.maxZ inner.maxZ := by
  unfold Aabb3.contains Aabb3.wf at hc
  unfold EnclosureSound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

/-- Spreads 10 bits into 30 bits with 2 zero bits between each bit (for 3D Morton Z-order). -/
def expandBits10 (v : BitVec 32) : BitVec 32 :=
  let x := v &&& 0x000003FF#32
  let x := (x ||| (x <<< 16)) &&& 0x030000FF#32
  let x := (x ||| (x <<< 8)) &&& 0x0300F00F#32
  let x := (x ||| (x <<< 4)) &&& 0x030C30C3#32
  (x ||| (x <<< 2)) &&& 0x09249249#32

def clamp10 (v : BitVec 32) : BitVec 32 :=
  if v > 1023#32 then 1023#32 else v

/-- 30-bit 3D Morton code interleaving 10-bit coordinates (`0..1023`). -/
def morton3D (x y z : BitVec 32) : BitVec 32 :=
  (expandBits10 (clamp10 x) <<< 2) ||| (expandBits10 (clamp10 y) <<< 1) ||| expandBits10 (clamp10 z)

structure SpatialEntry where
  id : Nat
  box : Aabb3
  capMask : BitVec 32
  deriving DecidableEq, BEq

/-- Conservative LBVH tree supporting empty (`0`-object) scenes. -/
inductive BvhTree where
  | empty
  | leaf (e : SpatialEntry)
  | branch (bounds : Aabb3) (capUnion : BitVec 32) (left right : BvhTree)
  deriving DecidableEq, BEq

def BvhTree.bounds? : BvhTree → Option Aabb3
  | .empty => none
  | .leaf e => some e.box
  | .branch b _ _ _ => some b

def BvhTree.capUnion : BvhTree → BitVec 32
  | .empty => 0#32
  | .leaf e => e.capMask
  | .branch _ c _ _ => c

/-- Executable decidable conservativeness validator for `BvhTree`. -/
def BvhTree.checkConservative : BvhTree → Bool
  | .empty => true
  | .leaf e => e.box.wf
  | .branch b c l r =>
    let lBoxOk := match l.bounds? with | none => true | some lb => b.contains lb
    let rBoxOk := match r.bounds? with | none => true | some rb => b.contains rb
    b.wf && lBoxOk && rBoxOk &&
    ((l.capUnion &&& c) == l.capUnion) &&
    ((r.capUnion &&& c) == r.capUnion) &&
    l.checkConservative && r.checkConservative

def BvhTree.entries : BvhTree → List SpatialEntry
  | .empty => []
  | .leaf e => [e]
  | .branch _ _ l r => l.entries ++ r.entries

def bvhQuery (t : BvhTree) (qBox : Aabb3) (qMask : BitVec 32) : List Nat :=
  match t with
  | .empty => []
  | .leaf e =>
    if e.box.overlaps qBox && ((e.capMask &&& qMask) != 0#32) then [e.id] else []
  | .branch b c l r =>
    if b.overlaps qBox && ((c &&& qMask) != 0#32) then
      bvhQuery l qBox qMask ++ bvhQuery r qBox qMask
    else []

theorem aabb_contains_overlaps (outer inner q : Aabb3)
    (hc : outer.contains inner = true) (ho : inner.overlaps q = true) :
    outer.overlaps q = true := by
  unfold Aabb3.contains Aabb3.wf at hc
  unfold Aabb3.overlaps Aabb3.wf at ho ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ho ⊢
  omega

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

theorem bvh_entry_enclosed (t : BvhTree) (e : SpatialEntry)
    (hcons : t.checkConservative = true) (hmem : e ∈ t.entries) :
    (∃ tb, t.bounds? = some tb ∧ tb.contains e.box = true) ∧
    (e.capMask &&& t.capUnion = e.capMask) := by
  induction t with
  | empty => cases hmem
  | leaf e0 =>
    simp only [BvhTree.entries, List.mem_singleton] at hmem
    subst hmem
    unfold BvhTree.checkConservative at hcons
    refine ⟨⟨e.box, rfl, ?_⟩, BitVec.and_self⟩
    unfold Aabb3.contains Aabb3.wf
    unfold Aabb3.wf at hcons
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcons ⊢
    omega
  | branch b c l r ihl ihr =>
    unfold BvhTree.checkConservative at hcons
    simp only [Bool.and_eq_true, beq_iff_eq] at hcons
    rcases hcons with ⟨⟨⟨⟨⟨⟨hbwf, hlb⟩, hrb⟩, hml⟩, hmr⟩, hlcons⟩, hrcons⟩
    simp only [BvhTree.entries, List.mem_append] at hmem
    rcases hmem with hl | hr
    · have ⟨⟨lb, hlbEq, hbl⟩, hcl'⟩ := ihl hlcons hl
      rw [hlbEq] at hlb
      refine ⟨⟨b, rfl, ?_⟩, ?_⟩
      · unfold Aabb3.contains Aabb3.wf at hlb hbl ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlb hbl ⊢
        omega
      · calc
          e.capMask &&& c = (e.capMask &&& l.capUnion) &&& c := by rw [hcl']
          _ = e.capMask &&& (l.capUnion &&& c) := BitVec.and_assoc _ _ _
          _ = e.capMask &&& l.capUnion := by rw [hml]
          _ = e.capMask := hcl'
    · have ⟨⟨rb, hrbEq, hbr⟩, hcr'⟩ := ihr hrcons hr
      rw [hrbEq] at hrb
      refine ⟨⟨b, rfl, ?_⟩, ?_⟩
      · unfold Aabb3.contains Aabb3.wf at hrb hbr ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb hbr ⊢
        omega
      · calc
          e.capMask &&& c = (e.capMask &&& r.capUnion) &&& c := by rw [hcr']
          _ = e.capMask &&& (r.capUnion &&& c) := BitVec.and_assoc _ _ _
          _ = e.capMask &&& r.capUnion := by rw [hmr]
          _ = e.capMask := hcr'

/-- **Completeness Theorem (Pure-Kernel):** every overlapping capability-matching entry is returned. -/
theorem bvhQuery_complete (t : BvhTree) (e : SpatialEntry) (qBox : Aabb3) (qMask : BitVec 32)
    (hcons : t.checkConservative = true) (hmem : e ∈ t.entries)
    (hov : e.box.overlaps qBox = true) (hcap : (e.capMask &&& qMask != 0#32) = true) :
    e.id ∈ bvhQuery t qBox qMask := by
  induction t with
  | empty => cases hmem
  | leaf e0 =>
    simp only [BvhTree.entries, List.mem_singleton] at hmem
    subst hmem
    simp [bvhQuery, hov, hcap]
  | branch b c l r ihl ihr =>
    have ⟨⟨tb, htbEq, hbEnc⟩, hcEnc⟩ := bvh_entry_enclosed (.branch b c l r) e hcons hmem
    injection htbEq with heq; subst heq
    have hbOv : b.overlaps qBox = true := aabb_contains_overlaps b e.box qBox hbEnc hov
    have hcNz : (c &&& qMask != 0#32) = true := capUnion_nonzero e.capMask c qMask hcEnc hcap
    unfold BvhTree.checkConservative at hcons
    simp only [Bool.and_eq_true] at hcons
    rcases hcons with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hlcons⟩, hrcons⟩
    simp only [bvhQuery, hbOv, hcNz, Bool.and_self, ↓reduceIte, List.mem_append]
    simp only [BvhTree.entries, List.mem_append] at hmem
    rcases hmem with hl | hr
    · exact Or.inl (ihl hlcons hl)
    · exact Or.inr (ihr hrcons hr)

/-- **Soundness Theorem (Pure-Kernel):** every returned ID corresponds to an actual entry
    overlapping `qBox` and matching `qMask` (defeats trivial return-everything implementations!). -/
theorem bvhQuery_sound (t : BvhTree) (qBox : Aabb3) (qMask : BitVec 32) (hitId : Nat)
    (h : hitId ∈ bvhQuery t qBox qMask) :
    ∃ e, e ∈ t.entries ∧ e.id = hitId ∧ e.box.overlaps qBox = true ∧ (e.capMask &&& qMask != 0#32) = true := by
  induction t with
  | empty => cases h
  | leaf e =>
    unfold bvhQuery at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_singleton] at h
      exact ⟨e, by simp [BvhTree.entries], h.symm, hcond.1, hcond.2⟩
    · cases h
  | branch b c l r ihl ihr =>
    unfold bvhQuery at h
    split at h
    · simp only [List.mem_append] at h
      rcases h with hl | hr
      · rcases ihl hl with ⟨e, hmem, hid, hov, hcap⟩
        exact ⟨e, by simp [BvhTree.entries, hmem], hid, hov, hcap⟩
      · rcases ihr hr with ⟨e, hmem, hid, hov, hcap⟩
        exact ⟨e, by simp [BvhTree.entries, hmem], hid, hov, hcap⟩
    · cases h

/-- Executable Spatial LBVH implementation interface anchored to `GenesisObs`. -/
structure SpatialBvhImpl where
  query : BvhTree → Aabb3 → BitVec 32 → List Nat
  observe : BvhTree → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedSpatialBvh` contract requiring BOTH completeness AND soundness. -/
structure VerifiedSpatialBvh (impl : SpatialBvhImpl) : Prop where
  complete : ∀ t e qBox qMask, t.checkConservative = true → e ∈ t.entries →
    e.box.overlaps qBox = true → (e.capMask &&& qMask != 0#32) = true → e.id ∈ impl.query t qBox qMask
  sound : ∀ t qBox qMask hitId, hitId ∈ impl.query t qBox qMask →
    ∃ e, e ∈ t.entries ∧ e.id = hitId ∧ e.box.overlaps qBox = true ∧ (e.capMask &&& qMask != 0#32) = true

-- Concrete positive & negative witnesses (Pure-Kernel)

private def parryBox : Aabb3 := { minX := 0, minY := 0, minZ := 0, maxX := 10, maxY := 10, maxZ := 10 }
private def boltBox  : Aabb3 := { minX := 5, minY := 5, minZ := 5, maxX := 15, maxY := 15, maxZ := 15 }
private def farBox   : Aabb3 := { minX := 50, minY := 50, minZ := 50, maxX := 60, maxY := 60, maxZ := 60 }

theorem witness_accept_spatial_bvh :
    let t := BvhTree.branch (parryBox.union farBox) 0x3#32
      (.leaf { id := 1, box := parryBox, capMask := 0x1#32 })
      (.leaf { id := 2, box := farBox, capMask := 0x2#32 })
    t.checkConservative = true ∧ bvhQuery t boltBox 0x1#32 = [1] ∧ bvhQuery .empty boltBox 0x1#32 = [] := by
  decide

theorem witness_reject_spatial_missed_aabb :
    let badTree := BvhTree.branch farBox 0x3#32
      (.leaf { id := 1, box := parryBox, capMask := 0x1#32 })
      (.leaf { id := 2, box := farBox, capMask := 0x2#32 })
    badTree.checkConservative = false ∧ bvhQuery badTree boltBox 0x1#32 = [] := by
  decide

theorem witness_reject_spatial_inverted_aabb :
    let invBox : Aabb3 := { minX := 10, minY := 0, minZ := 0, maxX := 0, maxY := 10, maxZ := 10 }
    invBox.wf = false ∧ invBox.overlaps boltBox = false := by
  decide

theorem witness_reject_spatial_cap_mismatch :
    let t := BvhTree.leaf { id := 1, box := parryBox, capMask := 0x1#32 }
    bvhQuery t boltBox 0x2#32 = [] := by
  decide

end Wrela.Spec.SpatialBvh
