/-
Epoch 2 Pure Algebraic `field fn` → `FluxV2` Compiler Completeness Foundations
(`Wrela.Proof.Epoch2.LowerGpuComplete`).

Proves (with zero `sorry` and zero custom axioms):
1. Pure `PoolsValid` & key-`Nodup` preservation for `compileDefsPrefix`.
2. `TopOrdered` invariant preservation across the `(zDefs, mDefs)` partition and `ordered := zDefs ++ mDefs`.
3. Universal destructive-compilation wrappers:
   - `compileDestructive_free2_all` (`keep.length ≤ 1`, `free.length ≥ 2`, `e.size ≤ 15`)
   - `compileDestructive_free1_allDead_le2NonUnique` & `compileDestructive_free1_dead7`
   - `compileDestructive_allDead_le2`, `compileDestructive_allDead_le4`, `compileDestructive_allDead_le8_free2`
4. Exact completeness proofs for:
   - Case 1: `zDefs.length ≥ 5` (`tryInlineZ` / `directInl`)
   - Case 2: `zDefs.length ≤ 4 ∧ ordered.length ≤ 6` (`ordered.length ≤ 6` branch)
   - Case 3: `zDefs.length ≤ 4 ∧ ordered.length = 7 ∧ rhs6.suS live6 ≤ 2` (`live7Res`)
   - `compileDefsPrefix_ordered_take_complete` (`ordered.take k` for any `k ≤ 6` when `zDefs.length ≤ 4`)
5. Frontend lowering completeness (`lowerFieldExpr_size_eq`, `lowerFieldStmtsAux_complete`).
-/

import Wrela.Impl.Frontend.LowerV2
import Wrela.Proof.Epoch2.LowerGpuCompleteBase
import Wrela.Proof.Epoch2.LowerGpuFieldTop

namespace Wrela.Proof.Epoch2.LowerGpuComplete

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Impl.Frontend.LowerV2
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerGpuField
open Wrela.Proof.Epoch2.LowerGpuFieldTop
open Wrela.Proof.Epoch2.LowerGpuCompleteBase

-- ============================================================================
-- Section 1: Pure `PoolsValid` / `Nodup` Preservation & `TopOrdered`
-- ============================================================================

theorem compileDefsPrefix_pools_pure
    (ds : List (Nat × FExpr)) (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hLiveLt : ∀ p ∈ live, p.2 < 8)
    (hLiveSndNd : (live.map Prod.snd).Nodup)
    (hLiveFstNd : (live.map Prod.fst).Nodup)
    (hAvailLt : ∀ r ∈ avail, r < 8)
    (hAvailNd : avail.Nodup)
    (hDisj : ∀ p ∈ live, p.2 ∉ avail)
    (hDsFstNd : (ds.map Prod.fst).Nodup)
    (hFstDisj : ∀ d ∈ ds, d.1 ∉ live.map Prod.fst)
    (hComp : compileDefsPrefix live avail ds = some (liveF, availF, ws)) :
    (∀ p ∈ liveF, p.2 < 8) ∧
    (liveF.map Prod.snd).Nodup ∧
    (liveF.map Prod.fst).Nodup ∧
    (∀ r ∈ availF, r < 8) ∧
    availF.Nodup ∧
    (∀ p ∈ liveF, p.2 ∉ availF) ∧
    (∀ r ∈ availF, r ∈ avail) ∧
    (∀ p ∈ live, p ∈ liveF) := by
  induction ds generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩
    exact ⟨hLiveLt, hLiveSndNd, hLiveFstNd, hAvailLt, hAvailNd, hDisj, (fun _ h => h), (fun _ h => h)⟩
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩
        rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        have hComp' : (match compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
            | none => none
            | some (lF, aF, wR) => some (lF, aF, (if w1.isEmpty then [mkBin4 .min dst r r] else w1) ++ wR)) =
            some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩
          rw [hRest] at hComp'; simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          have hRDefIn : rDef ∈ dst :: restAvail := by
            dsimp only [rDef]
            cases hEmp : w1.isEmpty
            · rcases (compileNoClobber_len_le_size live (dst :: restAvail) rhs r w1 hNC).2 with hIn | ⟨hNil, _⟩
              · exact hIn
              · simp [hNil] at hEmp
            · exact List.mem_cons_self ..
          have hRDefNotLive : rDef ∉ live.map Prod.snd := by
            intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
            exact hDisj p hp (hEq ▸ hRDefIn)
          simp only [List.map_cons, List.nodup_cons] at hDsFstNd
          have hIdNotLive : id ∉ live.map Prod.fst := hFstDisj (id, rhs) (List.mem_cons_self ..)
          have hRestFstDisj : ∀ d' ∈ rest, d'.1 ∉ ((id, rDef) :: live).map Prod.fst := by
            intro d' hd' hm
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with hEq | hInL
            · exact hDsFstNd.1 (hEq ▸ List.mem_map.mpr ⟨d', hd', rfl⟩)
            · exact hFstDisj d' (List.mem_cons_of_mem _ hd') hInL
          have hLiveLt' : ∀ p ∈ (id, rDef) :: live, p.2 < 8 := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hAvailLt rDef hRDefIn
            · exact hLiveLt p hp'
          have hDisj' : ∀ p ∈ (id, rDef) :: live, p.2 ∉ (dst :: restAvail).filter (· != rDef) := by
            intro p hp hm
            rcases List.mem_filter.mp hm with ⟨hmIn, hNe⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp at hNe
            · exact hDisj p hp' hmIn
          rcases ih ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) wRest hLiveLt'
            (by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hRDefNotLive, hLiveSndNd⟩)
            (by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hIdNotLive, hLiveFstNd⟩)
            (fun x hx => hAvailLt x (List.mem_filter.mp hx).1)
            (nodup_filter _ hAvailNd) hDisj' hDsFstNd.2 hRestFstDisj hRest with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨h1, h2, h3, h4, h5, h6, (fun x hx => (List.mem_filter.mp (h7 x hx)).1),
            (fun p hp => h8 p (List.mem_cons_of_mem _ hp))⟩

/-- Strict topological ordering of `defs`: distinct IDs, and every `defs[i].2` only uses IDs of
    strictly earlier entries `defs.take i`. -/
def TopOrdered (defs : List (Nat × FExpr)) : Prop :=
  (defs.map Prod.fst).Nodup ∧
  ∀ i (hi : i < defs.length), ∀ id, defs[i].2.usesVar id = true → id ∈ (defs.take i).map Prod.fst

theorem nodup_filter_fst (p : Nat × FExpr → Bool) (xs : List (Nat × FExpr))
    (hNd : (xs.map Prod.fst).Nodup) : ((xs.filter p).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hNd.1 ?_, ih hNd.2⟩
      rcases List.mem_map.mp hm with ⟨x, hx, hEq⟩
      exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hEq⟩
    · exact ih hNd.2

private theorem filter_topOrdered_aux (p : Nat × FExpr → Bool) :
    ∀ (l : List (Nat × FExpr)) (extra : List Nat),
      (∀ i (hi : i < l.length), ∀ id, l[i].2.usesVar id = true → id ∈ extra ∨ id ∈ (l.take i).map Prod.fst) →
      ∀ i (hi : i < (l.filter p).length), ∀ id,
        (l.filter p)[i].2.usesVar id = true →
        id ∈ extra ∨ id ∈ ((l.filter p).take i).map Prod.fst ∨ id ∈ (l.filter (fun d => !p d)).map Prod.fst
  | [], _, _, i, hi, _, _ => by simp at hi
  | hd :: tl, extra, hU, i, hi, id, hid => by
    have hUTl : ∀ j (hj : j < tl.length), ∀ x, tl[j].2.usesVar x = true →
        x ∈ (hd.1 :: extra) ∨ x ∈ (tl.take j).map Prod.fst := by
      intro j hj x hx
      rcases hU (j + 1) (by simp; omega) x hx with hEx | hTk
      · exact Or.inl (List.mem_cons_of_mem _ hEx)
      · simp only [List.take_succ_cons, List.map_cons, List.mem_cons] at hTk
        rcases hTk with rfl | hIn
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hIn
    by_cases hp : p hd = true
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hi hid ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hid
        rcases hU 0 (by simp) id hid with hEx | hTk
        · exact Or.inl hEx
        · simp at hTk
      | succ k =>
        simp only [List.getElem_cons_succ] at hid
        simp only [List.take_succ_cons, List.map_cons, List.mem_cons]
        rcases filter_topOrdered_aux p tl (hd.1 :: extra) hUTl k (by simp at hi; omega) id hid with hEx | hIn | hNot
        · rcases List.mem_cons.mp hEx with rfl | hEx'
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl hEx'
        · exact Or.inr (Or.inl (Or.inr hIn))
        · exact Or.inr (Or.inr hNot)
    · have hpf : p hd = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.mem_cons] at hi hid ⊢
      rcases filter_topOrdered_aux p tl (hd.1 :: extra) hUTl i hi id hid with hEx | hIn | hNot
      · rcases List.mem_cons.mp hEx with rfl | hEx'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl hEx'
      · exact Or.inr (Or.inl hIn)
      · exact Or.inr (Or.inr (Or.inr hNot))

private theorem fst_inj_of_nodup {α : Type} :
    ∀ {xs : List (Nat × α)}, (xs.map Prod.fst).Nodup → ∀ {a b : Nat × α}, a ∈ xs → b ∈ xs → a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | hd :: tl, hNd, a, b, ha, hb, hEq => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hNd.1 (hEq ▸ List.mem_map.mpr ⟨b, hb', rfl⟩))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hNd.1 (hEq.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩))
      · exact fst_inj_of_nodup hNd.2 ha' hb' hEq

theorem zDefs_mDefs_ordered_topOrdered (defs : List (Nat × FExpr))
    (hTop : TopOrdered defs) :
    let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
    let zDefs := defs.filter isZ
    let mDefs := defs.filter (fun d => !isZ d)
    TopOrdered (zDefs ++ mDefs) ∧
    (∀ z ∈ zDefs, ∀ id, z.2.usesVar id = true → False) ∧
    (∀ id, id ∈ (zDefs ++ mDefs).map Prod.fst ↔ id ∈ defs.map Prod.fst) ∧
    (∀ z ∈ zDefs, z.1 ∉ mDefs.map Prod.fst) ∧
    (zDefs.length + mDefs.length = defs.length) := by
  dsimp only
  let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
  let zDefs := defs.filter isZ
  let mDefs := defs.filter (fun d => !isZ d)
  have hZNoVar : ∀ z ∈ zDefs, ∀ id, z.2.usesVar id = true → False := by
    intro z hz id hid
    rcases List.mem_filter.mp hz with ⟨hzMem, hIsZ⟩
    simp only [isZ, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hIsZ
    rcases List.getElem_of_mem hzMem with ⟨i, hi, hEq⟩
    have hInPrev := hTop.2 i hi id (hEq ▸ hid)
    have hInDefs : id ∈ defs.map Prod.fst := by
      rcases List.mem_map.mp hInPrev with ⟨d, hd, rfl⟩
      exact List.mem_map.mpr ⟨d, List.mem_of_mem_take hd, rfl⟩
    have hHas := (hasAnyVar_iff (defs.map Prod.fst) z.2).mpr ⟨id, hInDefs, hid⟩
    simp [hHas] at hIsZ
  have hZDisjM : ∀ z ∈ zDefs, z.1 ∉ mDefs.map Prod.fst := by
    intro z hz hm
    rcases List.mem_map.mp hm with ⟨m, hmIn, hEq⟩
    rcases List.mem_filter.mp hz with ⟨hzD, hzP⟩
    rcases List.mem_filter.mp hmIn with ⟨hmD, hmP⟩
    have : z = m := fst_inj_of_nodup hTop.1 hzD hmD hEq.symm
    subst this; simp [hzP] at hmP
  have hOrdNd : ((zDefs ++ mDefs).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nodup_filter_fst _ defs hTop.1, nodup_filter_fst _ defs hTop.1, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
    exact hZDisjM z hz hy
  have hOrdUse : ∀ i (hi : i < (zDefs ++ mDefs).length), ∀ id,
      (zDefs ++ mDefs)[i].2.usesVar id = true → id ∈ ((zDefs ++ mDefs).take i).map Prod.fst := by
    intro i hi id hid
    by_cases hLt : i < zDefs.length
    · rw [List.getElem_append_left hLt] at hid
      exact False.elim (hZNoVar zDefs[i] (List.getElem_mem hLt) id hid)
    · have hGe : zDefs.length ≤ i := Nat.le_of_not_lt hLt
      let k := i - zDefs.length
      have hkLt : k < mDefs.length := by simp at hi; omega
      rw [List.getElem_append_right hGe] at hid
      have hFlt := filter_topOrdered_aux (fun d => !isZ d) defs [] (fun j hj x hx => Or.inr (hTop.2 j hj x hx)) k hkLt id hid
      have hNotNot : (defs.filter (fun d => !(!isZ d))) = zDefs := by
        congr 1; funext d; simp
      rw [hNotNot] at hFlt
      have hTake : (zDefs ++ mDefs).take i = zDefs ++ mDefs.take k := by
        rw [List.take_append]; simp [show i - zDefs.length = k from rfl, List.take_of_length_le hGe]
      rw [hTake, List.map_append, List.mem_append]
      rcases hFlt with hNil | hInM | hInZ
      · cases hNil
      · exact Or.inr hInM
      · exact Or.inl hInZ
  have hMemIff : ∀ id, id ∈ (zDefs ++ mDefs).map Prod.fst ↔ id ∈ defs.map Prod.fst := by
    intro id; constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨d, hd, rfl⟩
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_map.mpr ⟨d, (List.mem_filter.mp hd).1, rfl⟩
      · exact List.mem_map.mpr ⟨d, (List.mem_filter.mp hd).1, rfl⟩
    · intro hm; rcases List.mem_map.mp hm with ⟨d, hd, rfl⟩
      by_cases hP : isZ d = true
      · exact List.mem_map.mpr ⟨d, List.mem_append_left _ (List.mem_filter.mpr ⟨hd, hP⟩), rfl⟩
      · exact List.mem_map.mpr ⟨d, List.mem_append_right _ (List.mem_filter.mpr ⟨hd, by simp [Bool.eq_false_iff.mpr hP]⟩), rfl⟩
  exact ⟨⟨hOrdNd, hOrdUse⟩, hZNoVar, hMemIff, hZDisjM, length_filter_plus_not isZ defs⟩

theorem mDef_suS_le_three (defs : List (Nat × FExpr)) (d : Nat × FExpr) (prev : List Nat)
    (hSize : d.2.size ≤ 15)
    (hVars : ∀ id, d.2.usesVar id = true → id ∈ prev)
    (hNotZ : !(d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)) = true) :
    d.2.suS prev ≤ 3 := by
  have hLe4 : d.2.suS [] ≤ 4 := suS_le_four_of_size_le_16 [] d.2 (by omega)
  by_cases hHas : d.2.hasAnyVar (defs.map Prod.fst) = true
  · rcases (hasAnyVar_iff (defs.map Prod.fst) d.2).mp hHas with ⟨id, _, hid⟩
    have hHasPrev : d.2.hasAnyVar prev = true := (hasAnyVar_iff prev d.2).mpr ⟨id, hVars id hid, hid⟩
    exact suS_le_three_of_hasAnyVar prev d.2 (by omega) hHasPrev
  · have hHasF : d.2.hasAnyVar (defs.map Prod.fst) = false := Bool.eq_false_iff.mpr hHas
    have hNe4 : d.2.suS [] ≠ 4 := fun h => by simp [hHasF, h] at hNotZ
    have hLe3Empty : d.2.suS [] ≤ 3 := by omega
    have hMono : d.2.suS prev ≤ d.2.suS [] := suS_mono [] prev (fun _ h => by cases h) d.2
    omega

-- ============================================================================
-- Section 2: Shared `PoolsValid` Helpers & Universal Destructive Wrappers
-- ============================================================================

theorem poolsValid_free' (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free) :
    PoolsValid keep (dead.filter (fun p => e.usesVar p.1))
      (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd) := by
  refine ⟨hPool.1, (fun p hp => hPool.2.1 p (List.mem_filter.mp hp).1), ?_, ?_,
    nodup_map_filter_snd _ _ hPool.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro r hr; rcases List.mem_append.mp hr with hr | hr
    · exact hPool.2.2.1 r hr
    · rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hPool.2.1 p (List.mem_filter.mp hp).1
  · rw [List.nodup_append]
    refine ⟨hPool.2.2.2.1, nodup_map_filter_snd _ _ hPool.2.2.2.2.1, fun r hr s hs hEq => ?_⟩
    subst hEq; rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
    exact hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1 hr
  · intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
    exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
  · intro p hp hm; rcases List.mem_append.mp hm with hm | hm
    · exact hPool.2.2.2.2.2.2.1 p hp hm
    · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
  · intro p hp hm; rcases List.mem_append.mp hm with hm | hm
    · exact hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1 hm
    · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      have := dead_snd_inj hPool.2.2.2.2.1 (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 hEq
      subst this; have h1 := (List.mem_filter.mp hp).2; have h2 := (List.mem_filter.mp hq).2; simp [h1] at h2

theorem poolsValid_first (second : FExpr) (keep deadUsed : List (Nat × Nat)) (free' : List Nat)
    (hPool : PoolsValid keep deadUsed free') :
    PoolsValid (keep ++ deadUsed.filter (fun p => second.usesVar p.1))
      (deadUsed.filter (fun p => !second.usesVar p.1)) free' := by
  refine ⟨?_, (fun p hp => hPool.2.1 p (List.mem_filter.mp hp).1), hPool.2.2.1, hPool.2.2.2.1,
    nodup_map_filter_snd _ _ hPool.2.2.2.2.1, ?_, ?_, (fun p hp => hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1)⟩
  · intro p hp; rcases List.mem_append.mp hp with hp | hp
    · exact hPool.1 p hp
    · exact hPool.2.1 p (List.mem_filter.mp hp).1
  · intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
    · have := dead_snd_inj hPool.2.2.2.2.1 (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 hEq
      subst this; have h1 := (List.mem_filter.mp hp).2; have h2 := (List.mem_filter.mp hq).2; simp [h1] at h2
  · intro p hp; rcases List.mem_append.mp hp with hp | hp
    · exact hPool.2.2.2.2.2.2.1 p hp
    · exact hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1

theorem poolsValid_second (second : FExpr) (keep deadUsed : List (Nat × Nat)) (free' : List Nat) (r1 : Nat)
    (hPool : PoolsValid keep deadUsed free')
    (hR1Lt : r1 < 8) :
    let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
    let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
    let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
    let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
    let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
      (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
    PoolsValid keepFor2 deadKeep2' reclaimed := by
  dsimp only
  let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
  let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
  let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
  let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
  let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
    (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
  have hRecNd : reclaimed.Nodup := by
    apply nodup_filter; rw [List.nodup_append]
    refine ⟨nodup_map_filter_snd _ _ hPool.2.2.2.2.1, hPool.2.2.2.1, fun r hr s hs hEq => ?_⟩
    subst hEq; rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1 hs
  refine ⟨?_, (fun p hp => hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1), ?_, hRecNd,
    nodup_map_filter_snd _ _ (nodup_map_filter_snd _ _ hPool.2.2.2.2.1), ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact hPool.1 p hp
      · exact hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
    · split at hp
      · cases hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hR1Lt
  · intro r hr; rcases List.mem_append.mp (List.mem_filter.mp hr).1 with hr | hr
    · rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hPool.2.1 p (List.mem_filter.mp hp).1
    · exact hPool.2.2.1 r hr
  · intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
    rcases List.mem_filter.mp hq with ⟨hqK2, hqNe⟩
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hpK | hpEq
      · exact hPool.2.2.2.2.2.1 p hpK (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqK2).1, hEqQ⟩)
      · exact (bne_iff_ne.mp hqNe) (hEqQ ▸ beq_iff_eq.mp (List.mem_filter.mp hpEq).2)
    · split at hp
      · cases hp
      · simp only [List.mem_singleton] at hp; subst hp; exact (bne_iff_ne.mp hqNe) hEqQ
  · intro p hp hm; rcases List.mem_filter.mp hm with ⟨hmIn, hmNe⟩
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hpK | hpEq
      · rcases List.mem_append.mp hmIn with hmO | hmF
        · rcases List.mem_map.mp hmO with ⟨q, hq, hEq⟩
          exact hPool.2.2.2.2.2.1 p hpK (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
        · exact hPool.2.2.2.2.2.2.1 p hpK hmF
      · exact (bne_iff_ne.mp hmNe) (beq_iff_eq.mp (List.mem_filter.mp hpEq).2)
    · split at hp
      · cases hp
      · simp only [List.mem_singleton] at hp; subst hp; exact (bne_iff_ne.mp hmNe) rfl
  · intro p hp hm; rcases List.mem_filter.mp hm with ⟨hmIn, _⟩
    have hpK2 := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmIn with hmO | hmF
    · rcases List.mem_map.mp hmO with ⟨q, hq, hEq⟩
      have := dead_snd_inj hPool.2.2.2.2.1 (List.mem_filter.mp hpK2).1 (List.mem_filter.mp hq).1 hEq
      subst this; have h1 := (List.mem_filter.mp hpK2).2; have h2 := (List.mem_filter.mp hq).2; simp [h1] at h2
    · exact hPool.2.2.2.2.2.2.2 p (List.mem_filter.mp hpK2).1 hmF

theorem pickDst_isSome_of_free_pos (keep deadUsed : List (Nat × Nat)) (free' : List Nat) (r1 r2 : Nat)
    (hPool : PoolsValid keep deadUsed free') (hPos : 1 ≤ free'.length) :
    (if !(keep.map Prod.snd).contains r1 then some r1
     else if !(keep.map Prod.snd).contains r2 then some r2
     else ((deadUsed.map Prod.snd ++ free').filter (fun r => !(keep.map Prod.snd).contains r)).head?).isSome = true := by
  split
  · rfl
  · split
    · rfl
    · cases hF : free' with
      | nil => rw [hF] at hPos; simp at hPos
      | cons rf rrest =>
        have hrfNotK : (keep.map Prod.snd).contains rf = false := by
          cases hC : (keep.map Prod.snd).contains rf with
          | false => rfl
          | true =>
            rcases List.mem_map.mp (List.contains_iff_mem.mp hC) with ⟨k, hk, hEq⟩
            exact False.elim (hPool.2.2.2.2.2.2.1 k hk (hEq ▸ (hF ▸ List.mem_cons_self ..)))
        have hMem : rf ∈ (deadUsed.map Prod.snd ++ (rf :: rrest)).filter (fun r => !(keep.map Prod.snd).contains r) :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_cons_self ..), by simp only [hrfNotK, Bool.not_false]⟩
        cases hL : (deadUsed.map Prod.snd ++ (rf :: rrest)).filter (fun r => !(keep.map Prod.snd).contains r) with
        | nil => rw [hL] at hMem; cases hMem
        | cons _ _ => rfl

theorem compileDestructive_free2_all
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hDeadFstNd : (dead.map Prod.fst).Nodup)
    (hSize : e.size ≤ 15)
    (hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst)
    (hSum8 : keep.length + dead.length + free.length = 8)
    (hKeepLe1 : keep.length ≤ 1)
    (hFreeGe2 : 2 ≤ free.length) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  let deadUsed := dead.filter (fun p => e.usesVar p.1)
  let deadUnused := dead.filter (fun p => !e.usesVar p.1)
  let free' := free ++ deadUnused.map Prod.snd
  let cached := (keep ++ deadUsed).map Prod.fst
  have hPart : deadUsed.length + deadUnused.length = dead.length := length_filter_plus_not (fun p => e.usesVar p.1) dead
  have hFree'Len : free'.length = free.length + deadUnused.length := by simp [free', deadUnused]
  have hFree'Ge2 : 2 ≤ free'.length := by omega
  by_cases hHasAny : e.hasAnyVar cached = true
  · have hSu3 : e.suS cached ≤ 3 := suS_le_three_of_hasAnyVar cached e (by omega) hHasAny
    by_cases hFree'Ge3 : 3 ≤ free'.length
    · exact compileDestructive_of_suS keep dead free e hVars (by
        change e.suS cached ≤ free'.length; omega)
    · have hUsedGe5 : 5 ≤ deadUsed.length := by omega
      have hLeavesLe8 : fLeaves e ≤ 8 := (fLeaves_le_eight_of_size_le_16 e (by omega)).1
      have hWBound := fSuWeight_le_two_leaves_sub_two_used_add_unique e keep dead hDeadFstNd
      have hWLe : fSuWeight cached e ≤ 7 + fUniqueDead (dead.map Prod.fst) e := by
        dsimp only [cached, deadUsed] at hWBound hUsedGe5 ⊢; omega
      exact compileDestructive_free2_of_uniqueDead e keep dead free hPool hVars hFree'Ge2 hSu3 hWLe
  · have hHasF : e.hasAnyVar cached = false := Bool.eq_false_iff.mpr hHasAny
    have hDeadUsedZero : deadUsed.length = 0 := by
      cases hDU : deadUsed with
      | nil => rfl
      | cons p _ =>
        have hpMem : p ∈ deadUsed := by rw [hDU]; exact List.mem_cons_self ..
        have hpU : e.usesVar p.1 = true := (List.mem_filter.mp hpMem).2
        have hpC : p.1 ∈ cached := List.mem_map.mpr ⟨p, List.mem_append_right _ hpMem, rfl⟩
        have := (hasAnyVar_iff cached e).mpr ⟨p.1, hpC, hpU⟩
        simp [this] at hHasF
    have hFree'Ge7 : 7 ≤ free'.length := by omega
    have hSu4 : e.suS cached ≤ 4 := suS_le_four_of_size_le_16 cached e (by omega)
    exact compileDestructive_of_suS keep dead free e hVars (by
      change e.suS cached ≤ free'.length; omega)

/-- Every leaf of `e` is a `.lvar` belonging to `ids`. -/
def AllLeavesIn (ids : List Nat) : FExpr → Prop
  | .lit _ | .param _ => False
  | .lvar x => x ∈ ids
  | .bin _ a b => AllLeavesIn ids a ∧ AllLeavesIn ids b

theorem pow_suS_le_leaves_of_allLeavesIn (cached : List Nat) :
    ∀ e : FExpr, AllLeavesIn cached e → 2 ^ (e.suS cached) ≤ fLeaves e
  | .lit _, h => False.elim h
  | .param _, h => False.elim h
  | .lvar x, h => by
    have hc : cached.contains x = true := List.contains_iff_mem.mpr h
    simp only [FExpr.suS, hc, ↓reduceIte, Nat.pow_zero, fLeaves, Nat.le_refl]
  | .bin _ a b, ⟨ha, hb⟩ => by
    have iha := pow_suS_le_leaves_of_allLeavesIn cached a ha
    have ihb := pow_suS_le_leaves_of_allLeavesIn cached b hb
    simp only [FExpr.suS, fLeaves]
    cases haS : a.suS cached with
    | zero =>
      rw [haS] at iha
      cases hbS : b.suS cached with
      | zero => rw [hbS] at ihb; simp at iha ihb ⊢; omega
      | succ sb => rw [hbS] at ihb; simp; omega
    | succ sa =>
      rw [haS] at iha
      cases hbS : b.suS cached with
      | zero => rw [hbS] at ihb; simp; omega
      | succ sb =>
        rw [hbS] at ihb
        by_cases hEq : sa = sb
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_succ, Nat.mul_two] at iha ihb ⊢
          omega
        · have hNe : (sa + 1 == sb + 1) = false := beq_false_of_ne (by omega)
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          by_cases hLe : sa ≤ sb
          · rw [Nat.max_eq_right (by omega)]; omega
          · rw [Nat.max_eq_left (by omega)]; omega

theorem allLeavesIn_usesVar {ids : List Nat} :
    ∀ e : FExpr, AllLeavesIn ids e → ∀ id, e.usesVar id = true → id ∈ ids
  | .lit _, h, _, _ => False.elim h
  | .param _, h, _, _ => False.elim h
  | .lvar x, h, id, hid => by simp only [FExpr.usesVar, beq_iff_eq] at hid; exact hid ▸ h
  | .bin _ a b, ⟨ha, hb⟩, id, hid => by
    simp only [FExpr.usesVar, Bool.or_eq_true] at hid
    exact hid.elim (allLeavesIn_usesVar a ha id) (allLeavesIn_usesVar b hb id)

/-- Helper: if the `a`-then-`b` branch of `compileDestructive` succeeds (or `compileNoClobber` already succeeded),
    then `compileDestructive keep dead free (.bin op a b)` succeeds with `w.length ≤ size`. -/
private theorem compileDestructive_bin_of_ab
    (op : FBinOp) (a b : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (r1 r2 dst : Nat) (w1 w2 : List (BitVec 32))
    (hC1 : compileDestructive (keep ++ (dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => b.usesVar p.1))
        ((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => !b.usesVar p.1))
        (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd) a = some (r1, w1))
    (hw1 : w1.length ≤ a.size)
    (hC2 : compileDestructive
        (keep ++ ((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => b.usesVar p.1)).filter (fun p => p.2 == r1) ++
          (if (keep ++ (dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => b.usesVar p.1)).any (fun p => p.2 == r1)
           then [] else [(9999, r1)]))
        (((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => b.usesVar p.1)).filter (fun p => p.2 != r1))
        ((((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => !b.usesVar p.1)).map Prod.snd ++
          (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd)).filter (· != r1)) b = some (r2, w2))
    (hw2 : w2.length ≤ b.size)
    (hDst : (if !(keep.map Prod.snd).contains r1 then some r1
      else if !(keep.map Prod.snd).contains r2 then some r2
      else (((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).map Prod.snd ++
        (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd)).filter
        (fun r => !(keep.map Prod.snd).contains r)).head?) = some dst) :
    ∃ r w, compileDestructive keep dead free (.bin op a b) = some (r, w) ∧ w.length ≤ (FExpr.bin op a b).size := by
  unfold compileDestructive; dsimp only
  cases hNC : compileNoClobber _ _ (.bin op a b) with
  | some pr => exact ⟨pr.1, pr.2, rfl, (compileNoClobber_len_le_size _ _ _ pr.1 pr.2 hNC).1⟩
  | none =>
    dsimp only
    rw [hC1]; dsimp only; rw [hC2]; dsimp only; rw [hDst]
    exact ⟨dst, w1 ++ w2 ++ [mkBin4 op dst r1 r2], rfl, by simp [FExpr.size]; omega⟩

/-- Helper: if the `b`-then-`a` fallback branch of `compileDestructive` succeeds,
    then `compileDestructive keep dead free (.bin op a b)` succeeds with `w.length ≤ size`. -/
private theorem compileDestructive_bin_of_ba
    (op : FBinOp) (a b : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (r2 r1 dst : Nat) (w2 w1 : List (BitVec 32))
    (hC2 : compileDestructive (keep ++ (dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => a.usesVar p.1))
        ((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => !a.usesVar p.1))
        (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd) b = some (r2, w2))
    (_hw2 : w2.length ≤ b.size)
    (hC1 : compileDestructive
        (keep ++ ((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => a.usesVar p.1)).filter (fun p => p.2 == r2) ++
          (if (keep ++ (dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => a.usesVar p.1)).any (fun p => p.2 == r2)
           then [] else [(9999, r2)]))
        (((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => a.usesVar p.1)).filter (fun p => p.2 != r2))
        ((((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).filter (fun p => !a.usesVar p.1)).map Prod.snd ++
          (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd)).filter (· != r2)) a = some (r1, w1))
    (_hw1 : w1.length ≤ a.size)
    (hDst : (if !(keep.map Prod.snd).contains r2 then some r2
      else if !(keep.map Prod.snd).contains r1 then some r1
      else (((dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)).map Prod.snd ++
        (free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd)).filter
        (fun r => !(keep.map Prod.snd).contains r)).head?) = some dst) :
    ∃ r w, compileDestructive keep dead free (.bin op a b) = some (r, w) ∧ w.length ≤ (FExpr.bin op a b).size := by
  cases hFull : compileDestructive keep dead free (.bin op a b) with
  | some pr =>
    exact ⟨pr.1, pr.2, rfl, compileDestructive_len_le_size (.bin op a b) keep dead free pr.1 pr.2 hFull⟩
  | none =>
    exfalso
    unfold compileDestructive at hFull; dsimp only at hFull
    cases hNC : compileNoClobber _ _ (.bin op a b) with
    | some pr => rw [hNC] at hFull; cases hFull
    | none =>
      rw [hNC] at hFull; dsimp only at hFull
      split at hFull
      · cases hFull
      · rw [hC2] at hFull; dsimp only at hFull; rw [hC1] at hFull; dsimp only at hFull; rw [hDst] at hFull; cases hFull

/-- Any `≤ 2`-leaf tree whose leaves are ALL in `dead` compiles in `0` free registers! -/
theorem compileDestructive_allDead_le2
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hAll : AllLeavesIn (dead.map Prod.fst) e)
    (hL : fLeaves e ≤ 2) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  have hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst := fun id hid => by
    rw [List.map_append, List.mem_append]; exact Or.inr (allLeavesIn_usesVar e hAll id hid)
  cases e with
  | lit _ | param _ => cases hAll
  | lvar x =>
    exact compileDestructive_of_suS keep dead free (.lvar x) hVars (by
      have hc : ((keep ++ dead.filter (fun p => (FExpr.lvar x).usesVar p.1)).map Prod.fst).contains x = true := by
        rcases List.mem_map.mp hAll with ⟨p, hp, rfl⟩
        exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar]⟩), rfl⟩)
      simp only [FExpr.suS, hc, ↓reduceIte]; omega)
  | bin op a b =>
    have haP := fLeaves_pos a
    have hbP := fLeaves_pos b
    simp only [fLeaves] at hL
    cases a with
    | lit _ | param _ => cases hAll.1
    | bin _ x y => simp [fLeaves] at hL; have := fLeaves_pos x; have := fLeaves_pos y; omega
    | lvar xa =>
      cases b with
      | lit _ | param _ => cases hAll.2
      | bin _ x y => simp [fLeaves] at hL; have := fLeaves_pos x; have := fLeaves_pos y; omega
      | lvar xb =>
        rcases List.mem_map.mp hAll.1 with ⟨pa, hpaD, hpaEq⟩
        rcases List.mem_map.mp hAll.2 with ⟨pb, hpbD, hpbEq⟩
        have hDeadUsedA : pa ∈ dead.filter (fun p => (FExpr.bin op (.lvar xa) (.lvar xb)).usesVar p.1) :=
          List.mem_filter.mpr ⟨hpaD, by simp [FExpr.usesVar, hpaEq]⟩
        have hDeadUsedB : pb ∈ dead.filter (fun p => (FExpr.bin op (.lvar xa) (.lvar xb)).usesVar p.1) :=
          List.mem_filter.mpr ⟨hpbD, by simp [FExpr.usesVar, hpbEq]⟩
        let deadUsed := dead.filter (fun p => (FExpr.bin op (.lvar xa) (.lvar xb)).usesVar p.1)
        let free' := free ++ (dead.filter (fun p => !(FExpr.bin op (.lvar xa) (.lvar xb)).usesVar p.1)).map Prod.snd
        let deadKeepB := deadUsed.filter (fun p => (FExpr.lvar xb).usesVar p.1)
        let deadOnlyA := deadUsed.filter (fun p => !(FExpr.lvar xb).usesVar p.1)
        have hInA : xa ∈ ((keep ++ deadKeepB) ++ deadOnlyA).map Prod.fst := by
          by_cases hEq : xa = xb
          · exact List.mem_map.mpr ⟨pa, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hDeadUsedA, by simp [FExpr.usesVar, hpaEq, hEq]⟩)), hpaEq⟩
          · exact List.mem_map.mpr ⟨pa, List.mem_append_right _ (List.mem_filter.mpr ⟨hDeadUsedA, by simp [FExpr.usesVar, hpaEq, beq_false_of_ne (Ne.symm hEq)]⟩), hpaEq⟩
        rcases compileDestructive_of_suS (keep ++ deadKeepB) deadOnlyA free' (.lvar xa)
          (fun id hid => by simp only [FExpr.usesVar, beq_iff_eq] at hid; exact hid ▸ hInA)
          (by
            have hc : (((keep ++ deadKeepB) ++ deadOnlyA.filter (fun p => (FExpr.lvar xa).usesVar p.1)).map Prod.fst).contains xa = true := by
              apply List.contains_iff_mem.mpr
              by_cases hEq : xa = xb
              · exact List.mem_map.mpr ⟨pa, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hDeadUsedA, by simp [FExpr.usesVar, hpaEq, hEq]⟩)), hpaEq⟩
              · exact List.mem_map.mpr ⟨pa, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hDeadUsedA, by simp [FExpr.usesVar, hpaEq, beq_false_of_ne (Ne.symm hEq)]⟩, by simp [FExpr.usesVar, hpaEq]⟩), hpaEq⟩
            simp only [FExpr.suS, hc, ↓reduceIte]; omega) with ⟨r1, w1, hC1, hw1⟩
        let reclaimed := (deadOnlyA.map Prod.snd ++ free').filter (· != r1)
        let deadKeepB' := deadKeepB.filter (fun p => p.2 != r1)
        let keepForB := keep ++ deadKeepB.filter (fun p => p.2 == r1) ++
          (if (keep ++ deadKeepB).any (fun p => p.2 == r1) then [] else [(9999, r1)])
        have hpbK : pb ∈ deadKeepB := List.mem_filter.mpr ⟨hDeadUsedB, by simp [FExpr.usesVar, hpbEq]⟩
        have hInB : xb ∈ (keepForB ++ deadKeepB').map Prod.fst := by
          by_cases hEq : pb.2 = r1
          · exact List.mem_map.mpr ⟨pb, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpbK, by simp [hEq]⟩))), hpbEq⟩
          · exact List.mem_map.mpr ⟨pb, List.mem_append_right _ (List.mem_filter.mpr ⟨hpbK, by simp [hEq]⟩), hpbEq⟩
        rcases compileDestructive_of_suS keepForB deadKeepB' reclaimed (.lvar xb)
          (fun id hid => by simp only [FExpr.usesVar, beq_iff_eq] at hid; exact hid ▸ hInB)
          (by
            have hc : ((keepForB ++ deadKeepB'.filter (fun p => (FExpr.lvar xb).usesVar p.1)).map Prod.fst).contains xb = true := by
              apply List.contains_iff_mem.mpr
              by_cases hEq : pb.2 = r1
              · exact List.mem_map.mpr ⟨pb, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpbK, by simp [hEq]⟩))), hpbEq⟩
              · exact List.mem_map.mpr ⟨pb, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpbK, by simp [hEq]⟩, by simp [FExpr.usesVar, hpbEq]⟩), hpbEq⟩
            simp only [FExpr.suS, hc, ↓reduceIte]; omega) with ⟨r2, w2, hC2, hw2⟩
        have hDstSome : (if !(keep.map Prod.snd).contains r1 then some r1
            else if !(keep.map Prod.snd).contains r2 then some r2
            else ((deadUsed.map Prod.snd ++ free').filter (fun r => !(keep.map Prod.snd).contains r)).head?).isSome = true := by
          split
          · rfl
          · split
            · rfl
            · have hpaNotK : (keep.map Prod.snd).contains pa.2 = false := by
                cases hC : (keep.map Prod.snd).contains pa.2 with
                | false => rfl
                | true =>
                  rcases List.mem_map.mp (List.contains_iff_mem.mp hC) with ⟨k, hk, hEq⟩
                  exact False.elim (hPool.2.2.2.2.2.1 k hk (hEq ▸ List.mem_map.mpr ⟨pa, hpaD, rfl⟩))
              have hMem : pa.2 ∈ (deadUsed.map Prod.snd ++ free').filter (fun r => !(keep.map Prod.snd).contains r) :=
                List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨pa, hDeadUsedA, rfl⟩), by simp only [hpaNotK, Bool.not_false]⟩
              cases hL : (deadUsed.map Prod.snd ++ free').filter (fun r => !(keep.map Prod.snd).contains r) with
              | nil => rw [hL] at hMem; cases hMem
              | cons _ _ => rfl
        rcases Option.isSome_iff_exists.mp hDstSome with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ab op (.lvar xa) (.lvar xb) keep dead free r1 r2 dst w1 w2 hC1 hw1 hC2 hw2 hDst

/-- Any `≤ 4`-leaf tree whose leaves are ALL in `dead` compiles in `≥ 1` free register! -/
theorem compileDestructive_allDead_le4
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hAll : AllLeavesIn (dead.map Prod.fst) e)
    (hFree1 : 1 ≤ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length)
    (hL : fLeaves e ≤ 4) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  have hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst := fun id hid => by
    rw [List.map_append, List.mem_append]; exact Or.inr (allLeavesIn_usesVar e hAll id hid)
  let deadUsed := dead.filter (fun p => e.usesVar p.1)
  let free' := free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd
  let cached := (keep ++ deadUsed).map Prod.fst
  have hAllCached : AllLeavesIn cached e := by
    have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
        (∀ x, t.usesVar x = true → e.usesVar x = true) → AllLeavesIn cached t := by
      intro t; induction t with
      | lit _ | param _ => intro h; cases h
      | lvar x =>
        intro hx hU; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, hU p.1 (by simp [FExpr.usesVar])⟩), rfl⟩
      | bin _ a b iha ihb =>
        intro ⟨ha, hb⟩ hU
        exact ⟨iha ha (fun x hx => hU x (by simp [FExpr.usesVar, hx])),
               ihb hb (fun x hx => hU x (by simp [FExpr.usesVar, hx]))⟩
    exact hGen e hAll (fun _ h => h)
  have hFree'Ge1 : 1 ≤ free'.length := hFree1
  by_cases hL3 : fLeaves e ≤ 3
  · have hPow := pow_suS_le_leaves_of_allLeavesIn cached e hAllCached
    have hSu1 : e.suS cached ≤ 1 := by
      by_cases hGe : 2 ≤ e.suS cached
      · have h4 : 2 ^ 2 ≤ 2 ^ e.suS cached := Nat.pow_le_pow_right (by omega) hGe; omega
      · omega
    exact compileDestructive_of_suS keep dead free e hVars (by change e.suS cached ≤ free'.length; omega)
  · cases e with
    | lit _ | param _ | lvar _ => simp [fLeaves] at hL3
    | bin op a b =>
      have haP := fLeaves_pos a
      have hbP := fLeaves_pos b
      simp only [fLeaves] at hL hL3
      have hSum4 : fLeaves a + fLeaves b = 4 := by omega
      have hFree'Pool := poolsValid_free' (.bin op a b) keep dead free hPool
      have hFirstThenSecond : ∀ (first second : FExpr) (hF3 : fLeaves first ≤ 3) (hS2 : fLeaves second ≤ 2)
          (hAF : AllLeavesIn (dead.map Prod.fst) first) (hAS : AllLeavesIn (dead.map Prod.fst) second)
          (hU1 : ∀ x, first.usesVar x = true → (FExpr.bin op a b).usesVar x = true)
          (hU2 : ∀ x, second.usesVar x = true → (FExpr.bin op a b).usesVar x = true),
          let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
          let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
          ∃ r1 w1 r2 w2,
            compileDestructive (keep ++ deadKeep2) deadOnly1 free' first = some (r1, w1) ∧ w1.length ≤ first.size ∧
            let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
            let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
            let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
              (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
            compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
        intro first second hF3 hS2 hAF hAS hU1 hU2
        dsimp only
        let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
        let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
        have hVars1 : ∀ id, first.usesVar id = true → id ∈ ((keep ++ deadKeep2) ++ deadOnly1).map Prod.fst := by
          intro id hid
          rcases List.mem_map.mp (allLeavesIn_usesVar first hAF id hid) with ⟨p, hpD, rfl⟩
          have hpU : p ∈ deadUsed := List.mem_filter.mpr ⟨hpD, hU1 p.1 hid⟩
          by_cases hS : second.usesVar p.1 = true
          · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, hS⟩)), rfl⟩
          · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, by simp [Bool.eq_false_iff.mpr hS]⟩), rfl⟩
        have hAll1 : AllLeavesIn (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) first := by
          have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
              (∀ id, t.usesVar id = true → first.usesVar id = true) →
              AllLeavesIn (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) t := by
            intro t; induction t with
            | lit _ | param _ => intro h; cases h
            | lvar x =>
              intro hx hUt
              rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
              have hpF : first.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
              have hpU : p ∈ deadUsed := List.mem_filter.mpr ⟨hpD, hU1 p.1 hpF⟩
              by_cases hS : second.usesVar p.1 = true
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, hS⟩)), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpU, by simp [Bool.eq_false_iff.mpr hS]⟩, hpF⟩), rfl⟩
            | bin _ x y ihx ihy =>
              intro ⟨hx, hy⟩ hUt
              exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                     ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
          exact hGen first hAF (fun _ h => h)
        have hPow1 := pow_suS_le_leaves_of_allLeavesIn _ first hAll1
        have hSu1 : first.suS (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) ≤ 1 := by
          let c1 := ((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst
          change 2 ^ first.suS c1 ≤ fLeaves first at hPow1
          change first.suS c1 ≤ 1
          by_cases hGe : 2 ≤ first.suS c1
          · have h4 : 2 ^ 2 ≤ 2 ^ first.suS c1 := Nat.pow_le_pow_right (by omega) hGe; omega
          · omega
        rcases compileDestructive_of_suS (keep ++ deadKeep2) deadOnly1 free' first hVars1
          (by simp only [List.length_append]; omega) with ⟨r1, w1, hC1, hw1⟩
        let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
        let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
        let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
          (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
        have hRet1 := compileDestructive_ret_spec first (keep ++ deadKeep2) deadOnly1 free' r1 w1 hC1
        have hR1Lt : r1 < 8 := by
          rcases hRet1 with h | h | ⟨p, hp, _, hEqP⟩
          · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
          · exact hFree'Pool.2.2.1 r1 h
          · rw [← hEqP]; rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hp with hp | hp
              · exact hFree'Pool.1 p hp
              · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
            · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
        have hPool2 := poolsValid_second second keep deadUsed free' r1 hFree'Pool hR1Lt
        have hComp2 : ∃ r2 w2, compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
          by_cases hR1InK2 : r1 ∈ deadKeep2.map Prod.snd
          · have hR1NotRec : r1 ∉ deadOnly1.map Prod.snd ++ free' := by
              intro hm; rcases List.mem_map.mp hR1InK2 with ⟨q, hq, hEqQ⟩
              rcases List.mem_append.mp hm with hmO | hmF
              · rcases List.mem_map.mp hmO with ⟨p, hp, hEqP⟩
                have := dead_snd_inj hFree'Pool.2.2.2.2.1 (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 (hEqQ.trans hEqP.symm)
                subst this; have h1 := (List.mem_filter.mp hp).2; have h2 := (List.mem_filter.mp hq).2; simp [h2] at h1
              · exact hFree'Pool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 (hEqQ ▸ hmF)
            have hRecEq : reclaimed = deadOnly1.map Prod.snd ++ free' :=
              List.filter_eq_self.mpr (fun r hr => bne_iff_ne.mpr (fun h => hR1NotRec (h ▸ hr)))
            have hRecGe1 : 1 ≤ reclaimed.length := by rw [hRecEq, List.length_append]; omega
            have hVars2 : ∀ id, second.usesVar id = true → id ∈ (keepFor2 ++ deadKeep2').map Prod.fst := by
              intro id hid
              rcases List.mem_map.mp (allLeavesIn_usesVar second hAS id hid) with ⟨p, hpD, rfl⟩
              have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hid⟩, hid⟩
              by_cases hEq : p.2 = r1
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩))), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩), rfl⟩
            have hAll2 : AllLeavesIn ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) second := by
              have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
                  (∀ id, t.usesVar id = true → second.usesVar id = true) →
                  AllLeavesIn ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) t := by
                intro t; induction t with
                | lit _ | param _ => intro h; cases h
                | lvar x =>
                  intro hx hUt
                  rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
                  have hpS : second.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
                  have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hpS⟩, hpS⟩
                  by_cases hEq : p.2 = r1
                  · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩))), rfl⟩
                  · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩, hpS⟩), rfl⟩
                | bin _ x y ihx ihy =>
                  intro ⟨hx, hy⟩ hUt
                  exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                         ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
              exact hGen second hAS (fun _ h => h)
            have hPow2 := pow_suS_le_leaves_of_allLeavesIn _ second hAll2
            have hSu2 : second.suS ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) ≤ 1 := by
              let c2 := (keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst
              change 2 ^ second.suS c2 ≤ fLeaves second at hPow2
              change second.suS c2 ≤ 1
              by_cases hGe : 2 ≤ second.suS c2
              · have h4 : 2 ^ 2 ≤ 2 ^ second.suS c2 := Nat.pow_le_pow_right (by omega) hGe; omega
              · omega
            exact compileDestructive_of_suS keepFor2 deadKeep2' reclaimed second hVars2 (by simp only [List.length_append]; omega)
          · have hDK2'Eq : deadKeep2' = deadKeep2 :=
              List.filter_eq_self.mpr (fun p hp => bne_iff_ne.mpr (fun h => hR1InK2 (List.mem_map.mpr ⟨p, hp, h⟩)))
            have hAllS : AllLeavesIn (deadKeep2'.map Prod.fst) second := by
              rw [hDK2'Eq]
              have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
                  (∀ id, t.usesVar id = true → second.usesVar id = true) →
                  AllLeavesIn (deadKeep2.map Prod.fst) t := by
                intro t; induction t with
                | lit _ | param _ => intro h; cases h
                | lvar x =>
                  intro hx hUt; rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
                  have hpS : second.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
                  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hpS⟩, hpS⟩, rfl⟩
                | bin _ x y ihx ihy =>
                  intro ⟨hx, hy⟩ hUt
                  exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                         ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
              exact hGen second hAS (fun _ h => h)
            exact compileDestructive_allDead_le2 second keepFor2 deadKeep2' reclaimed hPool2 hAllS hS2
        rcases hComp2 with ⟨r2, w2, hC2, hw2⟩
        exact ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
      by_cases hb2 : fLeaves b ≤ 2
      · rcases hFirstThenSecond a b (by omega) hb2 hAll.1 hAll.2
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx]) with
          ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r1 r2 hFree'Pool hFree1) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ab op a b keep dead free r1 r2 dst w1 w2 hC1 hw1 hC2 hw2 hDst
      · rcases hFirstThenSecond b a (by omega) (by omega) hAll.2 hAll.1
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx]) with
          ⟨r2, w2, r1, w1, hC2, hw2, hC1, hw1⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r2 r1 hFree'Pool hFree1) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ba op a b keep dead free r2 r1 dst w2 w1 hC2 hw2 hC1 hw1 hDst

/-- Any `≤ 8`-leaf tree whose leaves are ALL in `dead` compiles in `≥ 2` free registers! -/
theorem compileDestructive_allDead_le8_free2
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hAll : AllLeavesIn (dead.map Prod.fst) e)
    (hFree2 : 2 ≤ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length)
    (hL : fLeaves e ≤ 8) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  have hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst := fun id hid => by
    rw [List.map_append, List.mem_append]; exact Or.inr (allLeavesIn_usesVar e hAll id hid)
  let deadUsed := dead.filter (fun p => e.usesVar p.1)
  let free' := free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd
  let cached := (keep ++ deadUsed).map Prod.fst
  have hAllCached : AllLeavesIn cached e := by
    have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
        (∀ x, t.usesVar x = true → e.usesVar x = true) → AllLeavesIn cached t := by
      intro t; induction t with
      | lit _ | param _ => intro h; cases h
      | lvar x =>
        intro hx hU; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, hU p.1 (by simp [FExpr.usesVar])⟩), rfl⟩
      | bin _ a b iha ihb =>
        intro ⟨ha, hb⟩ hU
        exact ⟨iha ha (fun x hx => hU x (by simp [FExpr.usesVar, hx])),
               ihb hb (fun x hx => hU x (by simp [FExpr.usesVar, hx]))⟩
    exact hGen e hAll (fun _ h => h)
  have hFree'Ge2 : 2 ≤ free'.length := hFree2
  by_cases hL7 : fLeaves e ≤ 7
  · have hPow := pow_suS_le_leaves_of_allLeavesIn cached e hAllCached
    have hSu2 : e.suS cached ≤ 2 := by
      by_cases hGe : 3 ≤ e.suS cached
      · have h8 : 2 ^ 3 ≤ 2 ^ e.suS cached := Nat.pow_le_pow_right (by omega) hGe; omega
      · omega
    exact compileDestructive_of_suS keep dead free e hVars (by change e.suS cached ≤ free'.length; omega)
  · cases e with
    | lit _ | param _ | lvar _ => simp [fLeaves] at hL7
    | bin op a b =>
      have haP := fLeaves_pos a
      have hbP := fLeaves_pos b
      simp only [fLeaves] at hL hL7
      have hSum8 : fLeaves a + fLeaves b = 8 := by omega
      have hFree'Pool := poolsValid_free' (.bin op a b) keep dead free hPool
      have hFirstThenSecond : ∀ (first second : FExpr) (hF7 : fLeaves first ≤ 7) (hS4 : fLeaves second ≤ 4)
          (hAF : AllLeavesIn (dead.map Prod.fst) first) (hAS : AllLeavesIn (dead.map Prod.fst) second)
          (hU1 : ∀ x, first.usesVar x = true → (FExpr.bin op a b).usesVar x = true)
          (hU2 : ∀ x, second.usesVar x = true → (FExpr.bin op a b).usesVar x = true),
          let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
          let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
          ∃ r1 w1 r2 w2,
            compileDestructive (keep ++ deadKeep2) deadOnly1 free' first = some (r1, w1) ∧ w1.length ≤ first.size ∧
            let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
            let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
            let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
              (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
            compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
        intro first second hF7 hS4 hAF hAS hU1 hU2
        dsimp only
        let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
        let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
        have hVars1 : ∀ id, first.usesVar id = true → id ∈ ((keep ++ deadKeep2) ++ deadOnly1).map Prod.fst := by
          intro id hid
          rcases List.mem_map.mp (allLeavesIn_usesVar first hAF id hid) with ⟨p, hpD, rfl⟩
          have hpU : p ∈ deadUsed := List.mem_filter.mpr ⟨hpD, hU1 p.1 hid⟩
          by_cases hS : second.usesVar p.1 = true
          · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, hS⟩)), rfl⟩
          · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, by simp [Bool.eq_false_iff.mpr hS]⟩), rfl⟩
        have hAll1 : AllLeavesIn (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) first := by
          have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
              (∀ id, t.usesVar id = true → first.usesVar id = true) →
              AllLeavesIn (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) t := by
            intro t; induction t with
            | lit _ | param _ => intro h; cases h
            | lvar x =>
              intro hx hUt
              rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
              have hpF : first.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
              have hpU : p ∈ deadUsed := List.mem_filter.mpr ⟨hpD, hU1 p.1 hpF⟩
              by_cases hS : second.usesVar p.1 = true
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, hS⟩)), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpU, by simp [Bool.eq_false_iff.mpr hS]⟩, hpF⟩), rfl⟩
            | bin _ x y ihx ihy =>
              intro ⟨hx, hy⟩ hUt
              exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                     ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
          exact hGen first hAF (fun _ h => h)
        have hPow1 := pow_suS_le_leaves_of_allLeavesIn _ first hAll1
        have hSu1 : first.suS (((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst) ≤ 2 := by
          let c1 := ((keep ++ deadKeep2) ++ deadOnly1.filter (fun p => first.usesVar p.1)).map Prod.fst
          change 2 ^ first.suS c1 ≤ fLeaves first at hPow1
          change first.suS c1 ≤ 2
          by_cases hGe : 3 ≤ first.suS c1
          · have h8 : 2 ^ 3 ≤ 2 ^ first.suS c1 := Nat.pow_le_pow_right (by omega) hGe; omega
          · omega
        rcases compileDestructive_of_suS (keep ++ deadKeep2) deadOnly1 free' first hVars1
          (by simp only [List.length_append]; omega) with ⟨r1, w1, hC1, hw1⟩
        let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
        let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
        let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
          (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
        have hRet1 := compileDestructive_ret_spec first (keep ++ deadKeep2) deadOnly1 free' r1 w1 hC1
        have hR1Lt : r1 < 8 := by
          rcases hRet1 with h | h | ⟨p, hp, _, hEqP⟩
          · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
          · exact hFree'Pool.2.2.1 r1 h
          · rw [← hEqP]; rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hp with hp | hp
              · exact hFree'Pool.1 p hp
              · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
            · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
        have hPool2 := poolsValid_second second keep deadUsed free' r1 hFree'Pool hR1Lt
        have hComp2 : ∃ r2 w2, compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
          have hBaseNd : (deadOnly1.map Prod.snd ++ free').Nodup := by
            rw [List.nodup_append]
            refine ⟨nodup_map_filter_snd _ _ hFree'Pool.2.2.2.2.1, hFree'Pool.2.2.2.1, fun r hr s hs hEq => ?_⟩
            subst hEq; rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
            exact hFree'Pool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1 hs
          have hRecGe1 : 1 ≤ reclaimed.length := by
            have hGe : (deadOnly1.map Prod.snd ++ free').length - 1 ≤ reclaimed.length :=
              length_filter_bne_ge_sub_one (deadOnly1.map Prod.snd ++ free') r1 hBaseNd
            simp only [List.length_append] at hGe; omega
          by_cases hR1InK2 : r1 ∈ deadKeep2.map Prod.snd
          · have hR1NotRec : r1 ∉ deadOnly1.map Prod.snd ++ free' := by
              intro hm; rcases List.mem_map.mp hR1InK2 with ⟨q, hq, hEqQ⟩
              rcases List.mem_append.mp hm with hmO | hmF
              · rcases List.mem_map.mp hmO with ⟨p, hp, hEqP⟩
                have := dead_snd_inj hFree'Pool.2.2.2.2.1 (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 (hEqQ.trans hEqP.symm)
                subst this; have h1 := (List.mem_filter.mp hp).2; have h2 := (List.mem_filter.mp hq).2; simp [h2] at h1
              · exact hFree'Pool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 (hEqQ ▸ hmF)
            have hRecEq : reclaimed = deadOnly1.map Prod.snd ++ free' :=
              List.filter_eq_self.mpr (fun r hr => bne_iff_ne.mpr (fun h => hR1NotRec (h ▸ hr)))
            have hRecGe2 : 2 ≤ reclaimed.length := by rw [hRecEq, List.length_append]; omega
            have hVars2 : ∀ id, second.usesVar id = true → id ∈ (keepFor2 ++ deadKeep2').map Prod.fst := by
              intro id hid
              rcases List.mem_map.mp (allLeavesIn_usesVar second hAS id hid) with ⟨p, hpD, rfl⟩
              have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hid⟩, hid⟩
              by_cases hEq : p.2 = r1
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩))), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩), rfl⟩
            have hAll2 : AllLeavesIn ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) second := by
              have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
                  (∀ id, t.usesVar id = true → second.usesVar id = true) →
                  AllLeavesIn ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) t := by
                intro t; induction t with
                | lit _ | param _ => intro h; cases h
                | lvar x =>
                  intro hx hUt
                  rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
                  have hpS : second.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
                  have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hpS⟩, hpS⟩
                  by_cases hEq : p.2 = r1
                  · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩))), rfl⟩
                  · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩, hpS⟩), rfl⟩
                | bin _ x y ihx ihy =>
                  intro ⟨hx, hy⟩ hUt
                  exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                         ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
              exact hGen second hAS (fun _ h => h)
            have hPow2 := pow_suS_le_leaves_of_allLeavesIn _ second hAll2
            have hSu2 : second.suS ((keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst) ≤ 2 := by
              let c2 := (keepFor2 ++ deadKeep2'.filter (fun p => second.usesVar p.1)).map Prod.fst
              change 2 ^ second.suS c2 ≤ fLeaves second at hPow2
              change second.suS c2 ≤ 2
              by_cases hGe : 3 ≤ second.suS c2
              · have h8 : 2 ^ 3 ≤ 2 ^ second.suS c2 := Nat.pow_le_pow_right (by omega) hGe; omega
              · omega
            exact compileDestructive_of_suS keepFor2 deadKeep2' reclaimed second hVars2 (by simp only [List.length_append]; omega)
          · have hDK2'Eq : deadKeep2' = deadKeep2 :=
              List.filter_eq_self.mpr (fun p hp => bne_iff_ne.mpr (fun h => hR1InK2 (List.mem_map.mpr ⟨p, hp, h⟩)))
            have hAllS : AllLeavesIn (deadKeep2'.map Prod.fst) second := by
              rw [hDK2'Eq]
              have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
                  (∀ id, t.usesVar id = true → second.usesVar id = true) →
                  AllLeavesIn (deadKeep2.map Prod.fst) t := by
                intro t; induction t with
                | lit _ | param _ => intro h; cases h
                | lvar x =>
                  intro hx hUt; rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
                  have hpS : second.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
                  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hpS⟩, hpS⟩, rfl⟩
                | bin _ x y ihx ihy =>
                  intro ⟨hx, hy⟩ hUt
                  exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                         ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
              exact hGen second hAS (fun _ h => h)
            exact compileDestructive_allDead_le4 second keepFor2 deadKeep2' reclaimed hPool2 hAllS
              (by simp only [List.length_append]; omega) hS4
        rcases hComp2 with ⟨r2, w2, hC2, hw2⟩
        exact ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
      by_cases hb4 : fLeaves b ≤ 4
      · rcases hFirstThenSecond a b (by omega) hb4 hAll.1 hAll.2
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx]) with
          ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r1 r2 hFree'Pool (by omega)) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ab op a b keep dead free r1 r2 dst w1 w2 hC1 hw1 hC2 hw2 hDst
      · rcases hFirstThenSecond b a (by omega) (by omega) hAll.2 hAll.1
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx]) with
          ⟨r2, w2, r1, w1, hC2, hw2, hC1, hw1⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r2 r1 hFree'Pool (by omega)) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ba op a b keep dead free r2 r1 dst w2 w1 hC2 hw2 hC1 hw1 hDst

private theorem fUniqueDead_mono_used (e : FExpr) (d1 d2 : List Nat)
    (hSub : ∀ x, x ∈ d1 → e.usesVar x = true → x ∈ d2) :
    fUniqueDead d1 e ≤ fUniqueDead d2 e := by
  unfold fUniqueDead
  apply nodup_sublist_len_le
  · exact nodup_filter _ (nodup_dedupNat d1)
  · intro x hx
    rcases List.mem_filter.mp hx with ⟨hxIn, hCnt⟩
    have hUse : e.usesVar x = true := (countVar_pos_iff x e).mp (by have := beq_iff_eq.mp hCnt; omega)
    exact List.mem_filter.mpr ⟨(mem_dedupNat x d2).mpr (hSub x ((mem_dedupNat x d1).mp hxIn) hUse), hCnt⟩

private theorem fUniqueDead_eq_of_used_mem_iff (e : FExpr) (d1 d2 : List Nat)
    (hIff : ∀ x, e.usesVar x = true → (x ∈ d1 ↔ x ∈ d2)) :
    fUniqueDead d1 e = fUniqueDead d2 e :=
  Nat.le_antisymm
    (fUniqueDead_mono_used e d1 d2 (fun x hx hu => (hIff x hu).mp hx))
    (fUniqueDead_mono_used e d2 d1 (fun x hx hu => (hIff x hu).mpr hx))

theorem compileDestructive_ret_not_unused_keep
    (t : FExpr) (k d : List (Nat × Nat)) (f : List Nat) (r : Nat) (w : List (BitVec 32))
    (hP : PoolsValid k d f)
    (hC : compileDestructive k d f t = some (r, w))
    (p : Nat × Nat) (hp : p ∈ k)
    (hNoU : ∀ q ∈ k, q.2 = p.2 → t.usesVar q.1 = false) : r ≠ p.2 := by
  intro hEq; subst hEq
  rcases compileDestructive_ret_spec t k d f p.2 w hC with hD | hF | ⟨q, hqKD, hqU, hqEq⟩
  · exact hP.2.2.2.2.2.1 p hp hD
  · exact hP.2.2.2.2.2.2.1 p hp hF
  · rcases List.mem_append.mp hqKD with hqK | hqD
    · have := hNoU q hqK hqEq; simp [hqU] at this
    · exact hP.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, hqD, hqEq⟩)

/-- When EVERY leaf of `e` is in `dead`, at most ONE var in `dead` appears twice (`fNonUnique ≤ 2`),
    and `free'.length ≥ 1`, `compileDestructive keep dead free e` ALWAYS succeeds! -/
theorem compileDestructive_free1_allDead_le2NonUnique
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hAll : AllLeavesIn (dead.map Prod.fst) e)
    (hFree1 : 1 ≤ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length)
    (hNU : fNonUnique (dead.map Prod.fst) e ≤ 2) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  induction e generalizing keep dead free with
  | lit _ | param _ => cases hAll
  | lvar x =>
    exact compileDestructive_allDead_le2 (.lvar x) keep dead free hPool hAll (by simp [fLeaves])
  | bin op a b iha ihb =>
    have hVars : ∀ id, (FExpr.bin op a b).usesVar id = true → id ∈ (keep ++ dead).map Prod.fst := fun id hid => by
      rw [List.map_append, List.mem_append]; exact Or.inr (allLeavesIn_usesVar (.bin op a b) hAll id hid)
    by_cases hNU1 : fNonUnique (dead.map Prod.fst) (.bin op a b) ≤ 1
    · exact compileDestructive_of_nonUnique (.bin op a b) keep dead free hPool hVars (by omega)
    · let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
      let free' := free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
      have hFree'Pool := poolsValid_free' (.bin op a b) keep dead free hPool
      have hBin := fNonUnique_bin_eq (dead.map Prod.fst) op a b
      have hNUaEq : fNonUnique ((deadUsed.filter (fun p => !b.usesVar p.1)).map Prod.fst) a =
          fNonUnique ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a := by
        simp only [fNonUnique]; congr 1
        refine fUniqueDead_eq_of_used_mem_iff a _ _ (fun x hux => ?_)
        constructor
        · intro hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rcases List.mem_filter.mp hp with ⟨hpU, hnb⟩
          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, (List.mem_filter.mp hpU).1, rfl⟩, hnb⟩
        · intro hx; rcases List.mem_filter.mp hx with ⟨hxD, hnb⟩
          rcases List.mem_map.mp hxD with ⟨p, hpD, rfl⟩
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, by simp [FExpr.usesVar, hux]⟩, hnb⟩, rfl⟩
      have hNUbEq : fNonUnique ((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.fst) b =
          fNonUnique ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b := by
        simp only [fNonUnique]; congr 1
        refine fUniqueDead_eq_of_used_mem_iff b _ _ (fun x hux => ?_)
        constructor
        · intro hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rcases List.mem_filter.mp hp with ⟨hpU, hna⟩
          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, (List.mem_filter.mp hpU).1, rfl⟩, hna⟩
        · intro hx; rcases List.mem_filter.mp hx with ⟨hxD, hna⟩
          rcases List.mem_map.mp hxD with ⟨p, hpD, rfl⟩
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, by simp [FExpr.usesVar, hux]⟩, hna⟩, rfl⟩
      have hFree'Ge1 : 1 ≤ free'.length := hFree1
      -- Helper for running `first` (`nu ≤ 1`) then `second` (`nu ≤ 2`)
      have hRunPair : ∀ (first second : FExpr)
            (hAF : AllLeavesIn (dead.map Prod.fst) first) (hAS : AllLeavesIn (dead.map Prod.fst) second)
            (hU1 : ∀ x, first.usesVar x = true → (FExpr.bin op a b).usesVar x = true)
            (hU2 : ∀ x, second.usesVar x = true → (FExpr.bin op a b).usesVar x = true)
            (hNUF : fNonUnique ((deadUsed.filter (fun p => !second.usesVar p.1)).map Prod.fst) first ≤ 1)
            (hNUS : fNonUnique ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst) second ≤ 2)
            (hSum : fNonUnique ((deadUsed.filter (fun p => !second.usesVar p.1)).map Prod.fst) first +
                    fNonUnique ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst) second = 2)
            (ihS : ∀ (k d : List (Nat × Nat)) (f : List Nat), PoolsValid k d f → AllLeavesIn (d.map Prod.fst) second →
              1 ≤ (f ++ (d.filter (fun p => !second.usesVar p.1)).map Prod.snd).length →
              fNonUnique (d.map Prod.fst) second ≤ 2 →
              ∃ r w, compileDestructive k d f second = some (r, w) ∧ w.length ≤ second.size),
            let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
            let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
            ∃ r1 w1 r2 w2,
              compileDestructive (keep ++ deadKeep2) deadOnly1 free' first = some (r1, w1) ∧ w1.length ≤ first.size ∧
              let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
              let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
              let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
                (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
              compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
          intro first second hAF hAS hU1 hU2 hNUF hNUS hSum ihS
          dsimp only
          let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
          let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
          have hPool1 := poolsValid_first second keep deadUsed free' hFree'Pool
          have hVars1 : ∀ id, first.usesVar id = true → id ∈ ((keep ++ deadKeep2) ++ deadOnly1).map Prod.fst := by
            intro id hid
            rcases List.mem_map.mp (allLeavesIn_usesVar first hAF id hid) with ⟨p, hpD, rfl⟩
            have hpU : p ∈ deadUsed := List.mem_filter.mpr ⟨hpD, hU1 p.1 hid⟩
            by_cases hS : second.usesVar p.1 = true
            · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, hS⟩)), rfl⟩
            · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpU, by simp [Bool.eq_false_iff.mpr hS]⟩), rfl⟩
          have hNUF' : fNonUnique (deadOnly1.map Prod.fst) first ≤ 1 := hNUF
          rcases compileDestructive_of_nonUnique first (keep ++ deadKeep2) deadOnly1 free' hPool1 hVars1
            (by simp only [List.length_append]; omega) with ⟨r1, w1, hC1, hw1⟩
          let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
          let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
          let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
            (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
          have hRet1 := compileDestructive_ret_spec first (keep ++ deadKeep2) deadOnly1 free' r1 w1 hC1
          have hR1Lt : r1 < 8 := by
            rcases hRet1 with h | h | ⟨p, hp, _, hEqP⟩
            · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
            · exact hFree'Pool.2.2.1 r1 h
            · rw [← hEqP]; rcases List.mem_append.mp hp with hp | hp
              · rcases List.mem_append.mp hp with hp | hp
                · exact hFree'Pool.1 p hp
                · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
              · exact hFree'Pool.2.1 p (List.mem_filter.mp hp).1
          have hPool2 := poolsValid_second second keep deadUsed free' r1 hFree'Pool hR1Lt
          have hVars2 : ∀ id, second.usesVar id = true → id ∈ (keepFor2 ++ deadKeep2').map Prod.fst := by
            intro id hid
            rcases List.mem_map.mp (allLeavesIn_usesVar second hAS id hid) with ⟨p, hpD, rfl⟩
            have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hid⟩, hid⟩
            by_cases hEq : p.2 = r1
            · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩))), rfl⟩
            · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, by simp [hEq]⟩), rfl⟩
          have hBaseNd : (deadOnly1.map Prod.snd ++ free').Nodup := by
            rw [List.nodup_append]
            refine ⟨nodup_map_filter_snd _ _ hFree'Pool.2.2.2.2.1, hFree'Pool.2.2.2.1, fun r hr s hs hEq => ?_⟩
            subst hEq; rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
            exact hFree'Pool.2.2.2.2.2.2.2 p (List.mem_filter.mp hp).1 hs
          have hRecGe1_of_O1 : 1 ≤ deadOnly1.length → 1 ≤ reclaimed.length := by
            intro hO1
            have hGe : (deadOnly1.map Prod.snd ++ free').length - 1 ≤ reclaimed.length :=
              length_filter_bne_ge_sub_one (deadOnly1.map Prod.snd ++ free') r1 hBaseNd
            simp only [List.length_append, List.length_map] at hGe; omega
          have hRecGe1_of_K2 : r1 ∈ deadKeep2.map Prod.snd → 1 ≤ reclaimed.length := by
            intro hIn
            have hNotRec : r1 ∉ deadOnly1.map Prod.snd ++ free' := by
              intro hm; rcases List.mem_map.mp hIn with ⟨q, hq, hEqQ⟩
              rcases List.mem_append.mp hm with hmO | hmF
              · rcases List.mem_map.mp hmO with ⟨p, hp, hEqP⟩
                have := dead_snd_inj hFree'Pool.2.2.2.2.1 (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 (hEqQ.trans hEqP.symm)
                subst this; have h1 := (List.mem_filter.mp hp).2; have h2 := (List.mem_filter.mp hq).2; simp [h2] at h1
              · exact hFree'Pool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 (hEqQ ▸ hmF)
            have hRecEq : reclaimed = deadOnly1.map Prod.snd ++ free' :=
              List.filter_eq_self.mpr (fun r hr => bne_iff_ne.mpr (fun h => hNotRec (h ▸ hr)))
            rw [hRecEq, List.length_append]; omega
          have hComp2 : ∃ r2 w2, compileDestructive keepFor2 deadKeep2' reclaimed second = some (r2, w2) ∧ w2.length ≤ second.size := by
            by_cases hZero : fNonUnique (deadOnly1.map Prod.fst) first = 0
            · have hU1Eq : fUniqueDead (deadOnly1.map Prod.fst) first = fLeaves first := by
                simp only [fNonUnique] at hZero; have := fUniqueDead_le_leaves (deadOnly1.map Prod.fst) first; omega
              have hO1Pos : 1 ≤ deadOnly1.length := by
                have hULe := fUniqueDead_le_length (deadOnly1.map Prod.fst) first
                have hLP := fLeaves_pos first
                simp only [List.length_map] at hULe; omega
              have hRec1 := hRecGe1_of_O1 hO1Pos
              have hR1NotK2 : r1 ∉ deadKeep2.map Prod.snd := by
                intro hInK2
                rcases List.mem_map.mp hInK2 with ⟨q, hqK2, hEqQ⟩
                have hNoShare : ∀ id, first.usesVar id = true → second.usesVar id = false := by
                  intro id hid
                  by_cases hST : second.usesVar id = true
                  · have hNotO1 : id ∉ deadOnly1.map Prod.fst := by
                      intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
                      have := (List.mem_filter.mp hp).2; rw [hEq] at this; simp [hST] at this
                    have hLt : ∀ (t : FExpr), t.usesVar id = true → fUniqueDead (deadOnly1.map Prod.fst) t < fLeaves t := by
                      intro t; induction t with
                      | lit _ | param _ => intro h; cases h
                      | lvar x =>
                        intro hx; simp only [FExpr.usesVar, beq_iff_eq] at hx; subst hx
                        have h0 : fUniqueDead (deadOnly1.map Prod.fst) (.lvar x) = 0 := by
                          unfold fUniqueDead
                          cases hF : (dedupNat (deadOnly1.map Prod.fst)).filter (fun k => (FExpr.lvar x).countVar k == 1) with
                          | nil => rfl
                          | cons y _ =>
                            have hy := List.mem_filter.mp (hF ▸ List.mem_cons_self ..)
                            have hyIn := (mem_dedupNat y _).mp hy.1
                            have hyEq : y = x := by
                              have := beq_iff_eq.mp hy.2; simp only [FExpr.countVar] at this
                              split at this <;> simp_all
                            exact False.elim (hNotO1 (hyEq ▸ hyIn))
                        simp [fLeaves, h0]
                      | bin op' x y ihx ihy =>
                        intro hxy; simp only [FExpr.usesVar, Bool.or_eq_true] at hxy
                        have hB := fNonUnique_bin_eq (deadOnly1.map Prod.fst) op' x y
                        dsimp only at hB
                        simp only [fNonUnique, fLeaves] at hB ⊢
                        have hFx := fUniqueDead_le_leaves ((deadOnly1.map Prod.fst).filter (!y.usesVar ·)) x
                        have hFy := fUniqueDead_le_leaves ((deadOnly1.map Prod.fst).filter (!x.usesVar ·)) y
                        have hMx := fUniqueDead_mono x ((deadOnly1.map Prod.fst).filter (!y.usesVar ·)) (deadOnly1.map Prod.fst) (fun z hz _ => (List.mem_filter.mp hz).1)
                        have hMy := fUniqueDead_mono y ((deadOnly1.map Prod.fst).filter (!x.usesVar ·)) (deadOnly1.map Prod.fst) (fun z hz _ => (List.mem_filter.mp hz).1)
                        rcases hxy with hx | hy
                        · have := ihx hx; omega
                        · have := ihy hy; omega
                    have := hLt first hid; omega
                  · exact Bool.eq_false_iff.mpr hST
                exact False.elim (by
                  have hNe := compileDestructive_ret_not_unused_keep first (keep ++ deadKeep2) deadOnly1 free' r1 w1 hPool1 hC1 q
                    (List.mem_append_right _ hqK2) (fun q' hq' hEq' => by
                      rcases List.mem_append.mp hq' with hInK | hInDK2
                      · exact False.elim (hFree'Pool.2.2.2.2.2.1 q' hInK (hEq' ▸ List.mem_map.mpr ⟨q, (List.mem_filter.mp hqK2).1, rfl⟩))
                      · have hEqQ' := dead_snd_inj hFree'Pool.2.2.2.2.1 (List.mem_filter.mp hInDK2).1 (List.mem_filter.mp hqK2).1 hEq'.symm
                        subst hEqQ'
                        by_cases hu : first.usesVar q'.1 = true
                        · have hF := hNoShare q'.1 hu
                          have hT := (List.mem_filter.mp hqK2).2; simp [hT] at hF
                        · exact Bool.eq_false_iff.mpr hu)
                  exact hNe hEqQ.symm)
              have hDK2'Eq : deadKeep2' = deadKeep2 :=
                List.filter_eq_self.mpr (fun p hp => bne_iff_ne.mpr (fun h => hR1NotK2 (List.mem_map.mpr ⟨p, hp, h⟩)))
              have hAllS : AllLeavesIn (deadKeep2'.map Prod.fst) second := by
                rw [hDK2'Eq]
                have hGen : ∀ t : FExpr, AllLeavesIn (dead.map Prod.fst) t →
                    (∀ id, t.usesVar id = true → second.usesVar id = true) →
                    AllLeavesIn (deadKeep2.map Prod.fst) t := by
                  intro t; induction t with
                  | lit _ | param _ => intro h; cases h
                  | lvar x =>
                    intro hx hUt; rcases List.mem_map.mp hx with ⟨p, hpD, rfl⟩
                    have hpS : second.usesVar p.1 = true := hUt p.1 (by simp [FExpr.usesVar])
                    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpD, hU2 p.1 hpS⟩, hpS⟩, rfl⟩
                  | bin _ x y ihx ihy =>
                    intro ⟨hx, hy⟩ hUt
                    exact ⟨ihx hx (fun id hid => hUt id (by simp [FExpr.usesVar, hid])),
                           ihy hy (fun id hid => hUt id (by simp [FExpr.usesVar, hid]))⟩
                exact hGen second hAS (fun _ h => h)
              have hNUS' : fNonUnique (deadKeep2'.map Prod.fst) second ≤ 2 := by
                rw [hDK2'Eq]
                have hMono := fUniqueDead_mono_used second ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst)
                  (deadKeep2.map Prod.fst) (fun x hx hux => by
                    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨(List.mem_filter.mp hp).1, hux⟩, rfl⟩)
                simp only [fNonUnique] at hNUS ⊢; omega
              exact ihS keepFor2 deadKeep2' reclaimed hPool2 hAllS (by simp only [List.length_append]; omega) hNUS'
            · -- `nuF = 1`, `nuS = 1`!
              have hSum' : fNonUnique (deadOnly1.map Prod.fst) first +
                  fNonUnique ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst) second = 2 := hSum
              have hNUS1 : fNonUnique ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst) second ≤ 1 := by omega
              -- `fNonUnique (deadKeep2'.map Prod.fst) second ≤ 1`, AND `reclaimed.length ≥ 1`!
              have hRec1 : 1 ≤ reclaimed.length := by
                by_cases hO1 : 1 ≤ deadOnly1.length
                · exact hRecGe1_of_O1 hO1
                · have hO1Nil : deadOnly1 = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have hFL1 : fLeaves first = 1 := by
                    have hU0 : fUniqueDead (deadOnly1.map Prod.fst) first = 0 := by simp [hO1Nil, fUniqueDead, dedupNat]
                    have hPos := fLeaves_pos first
                    simp only [fNonUnique, hU0] at hNUF'; omega
                  cases hFirst : first with
                  | lit _ | param _ => rw [hFirst] at hAF; cases hAF
                  | bin _ x y => rw [hFirst] at hFL1; simp [fLeaves] at hFL1; have := fLeaves_pos x; have := fLeaves_pos y; omega
                  | lvar x =>
                    rw [hFirst] at hC1 hAF hU1
                    unfold compileDestructive at hC1; dsimp only at hC1
                    cases hN : compileNoClobber _ _ (.lvar x) with
                    | none => rw [hN] at hC1; cases hC1
                    | some pr =>
                      rw [hN] at hC1; rcases pr with ⟨r1', w1'⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hC1; rcases hC1 with ⟨hEqR, hEqW⟩
                      rw [hEqR, hEqW] at hN
                      unfold compileNoClobber at hN
                      cases hL : lookupReg _ x with
                      | none => rw [hL] at hN; cases hN
                      | some rl =>
                        rw [hL] at hN
                        have hRl : rl = r1 := by injection hN with hP; injection hP
                        subst hRl
                        have hMem := lookupReg_mem _ x rl hL
                        rw [hO1Nil] at hMem; simp only [List.filter_nil, List.append_nil] at hMem
                        rcases List.mem_append.mp hMem with hInK | hInK2
                        · have hNotRec : rl ∉ deadOnly1.map Prod.snd ++ free' := by
                            rw [hO1Nil]; simp only [List.map_nil, List.nil_append]
                            exact hFree'Pool.2.2.2.2.2.2.1 (x, rl) hInK
                          have hRecEq : reclaimed = deadOnly1.map Prod.snd ++ free' :=
                            List.filter_eq_self.mpr (fun r hr => bne_iff_ne.mpr (fun h => hNotRec (h ▸ hr)))
                          rw [hRecEq, List.length_append]; omega
                        · exact hRecGe1_of_K2 (List.mem_map.mpr ⟨(x, rl), hInK2, rfl⟩)
              have hNUS2 : fNonUnique (deadKeep2'.map Prod.fst) second ≤ 1 := by
                have hMono : fUniqueDead ((deadUsed.filter (fun p => !first.usesVar p.1)).map Prod.fst) second ≤
                    fUniqueDead (deadKeep2'.map Prod.fst) second := by
                  apply fUniqueDead_mono_used second
                  intro x hx hux
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  rcases List.mem_filter.mp hp with ⟨hpU, hnf⟩
                  have hpK2 : p ∈ deadKeep2 := List.mem_filter.mpr ⟨hpU, hux⟩
                  have hpNe : p.2 ≠ r1 := by
                    intro hEq
                    have hNe := compileDestructive_ret_not_unused_keep first (keep ++ deadKeep2) deadOnly1 free' r1 w1 hPool1 hC1 p
                      (List.mem_append_right _ hpK2) (fun q' hq' hEq' => by
                        rcases List.mem_append.mp hq' with hInK | hInDK2
                        · exact False.elim (hFree'Pool.2.2.2.2.2.1 q' hInK (hEq' ▸ List.mem_map.mpr ⟨p, hpU, rfl⟩))
                        · have hEqQ' := dead_snd_inj hFree'Pool.2.2.2.2.1 (List.mem_filter.mp hInDK2).1 hpU hEq'.symm
                          subst hEqQ'; simpa [Bool.not_eq_true'] using hnf)
                    exact hNe hEq.symm
                  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpK2, by simp [hpNe]⟩, rfl⟩
                simp only [fNonUnique] at hNUS1 ⊢; omega
              exact compileDestructive_of_nonUnique second keepFor2 deadKeep2' reclaimed hPool2 hVars2
                (by simp only [List.length_append]; omega)
          rcases hComp2 with ⟨r2, w2, hC2, hw2⟩
          exact ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
      by_cases ha1 : fNonUnique ((deadUsed.filter (fun p => !b.usesVar p.1)).map Prod.fst) a ≤ 1
      · rcases hRunPair a b hAll.1 hAll.2
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx])
          ha1 (by omega) (by omega) ihb with ⟨r1, w1, r2, w2, hC1, hw1, hC2, hw2⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r1 r2 hFree'Pool hFree1) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ab op a b keep dead free r1 r2 dst w1 w2 hC1 hw1 hC2 hw2 hDst
      · rcases hRunPair b a hAll.2 hAll.1
          (fun x hx => by simp [FExpr.usesVar, hx]) (fun x hx => by simp [FExpr.usesVar, hx])
          (by omega) (by omega) (by omega) iha with ⟨r2, w2, r1, w1, hC2, hw2, hC1, hw1⟩
        rcases Option.isSome_iff_exists.mp (pickDst_isSome_of_free_pos keep deadUsed free' r2 r1 hFree'Pool hFree1) with ⟨dst, hDst⟩
        exact compileDestructive_bin_of_ba op a b keep dead free r2 r1 dst w2 w1 hC2 hw2 hC1 hw1 hDst

private theorem sum_countVar_lvar_le_one (x : Nat) :
    ∀ ids : List Nat, ids.Nodup → (ids.map fun id => (FExpr.lvar x).countVar id).sum ≤ 1
  | [], _ => by simp
  | a :: rest, hNd => by
    simp only [List.nodup_cons] at hNd
    simp only [List.map_cons, List.sum_cons, FExpr.countVar]
    by_cases hEq : x = a
    · subst hEq
      have hRestZ : (rest.map fun id => if x == id then 1 else 0).sum = 0 := by
        have hAll : ∀ y ∈ rest, (if x == y then 1 else 0) = 0 := fun y hy => by
          have hNe : x ≠ y := fun h => hNd.1 (h ▸ hy)
          simp [beq_false_of_ne hNe]
        clear hNd; induction rest with
        | nil => simp
        | cons b tl iht =>
          simp only [List.map_cons, List.sum_cons, hAll b (List.mem_cons_self ..),
            iht (fun y hy => hAll y (List.mem_cons_of_mem _ hy))]
      simp only [beq_self_eq_true, ↓reduceIte, hRestZ]; omega
    · have hNe : (x == a) = false := beq_false_of_ne hEq
      have ih := sum_countVar_lvar_le_one x rest hNd.2
      simp only [FExpr.countVar] at ih
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]; omega

private theorem sum_countVar_le_leaves (ids : List Nat) (hNd : ids.Nodup) :
    ∀ e : FExpr, (ids.map fun id => e.countVar id).sum ≤ fLeaves e ∧
      ((ids.map fun id => e.countVar id).sum = fLeaves e → AllLeavesIn ids e)
  | .lit _ | .param _ => by
    have hZ : ∀ l : List Nat, (l.map fun _ => (0 : Nat)).sum = 0 := by intro l; induction l <;> simp [*]
    exact ⟨by simp [FExpr.countVar, hZ, fLeaves], fun h => by simp [FExpr.countVar, hZ, fLeaves] at h⟩
  | .lvar x => by
    refine ⟨by simpa [fLeaves] using sum_countVar_lvar_le_one x ids hNd, fun hEq => ?_⟩
    simp only [fLeaves] at hEq
    by_cases hIn : x ∈ ids
    · exact hIn
    · have hZ : ∀ l : List Nat, x ∉ l → (l.map fun id => (FExpr.lvar x).countVar id).sum = 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hni; simp only [List.mem_cons, not_or] at hni
          have hNe : (x == a) = false := beq_false_of_ne hni.1
          have hTl := iht hni.2
          simp only [List.map_cons, List.sum_cons, hTl, Nat.add_zero]
          simp only [FExpr.countVar, hNe, Bool.false_eq_true, ↓reduceIte]
      have := hZ ids hIn; omega
  | .bin _ a b => by
    rcases sum_countVar_le_leaves ids hNd a with ⟨h1, h1Eq⟩
    rcases sum_countVar_le_leaves ids hNd b with ⟨h2, h2Eq⟩
    have hAdd : ∀ l : List Nat, (l.map fun id => a.countVar id + b.countVar id).sum =
        (l.map fun id => a.countVar id).sum + (l.map fun id => b.countVar id).sum := by
      intro l; induction l with
      | nil => simp
      | cons _ tl iht => simp only [List.map_cons, List.sum_cons, iht]; omega
    simp only [FExpr.countVar, hAdd, fLeaves]
    exact ⟨by omega, fun hEq => ⟨h1Eq (by omega), h2Eq (by omega)⟩⟩

private theorem sum_countVar_ge_two_used_sub_unique (e : FExpr) (ids : List Nat) (hNd : ids.Nodup)
    (hUsed : ∀ id ∈ ids, e.usesVar id = true) :
    2 * ids.length ≤ (ids.map fun id => e.countVar id).sum + fUniqueDead ids e := by
  have hAux : ∀ l : List Nat, l.Nodup → (∀ id ∈ l, e.usesVar id = true) →
      2 * l.length ≤ (l.map fun id => e.countVar id).sum + (l.filter fun id => e.countVar id == 1).length := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons a tl iht =>
      intro hN hU
      simp only [List.nodup_cons] at hN
      have hRec := iht hN.2 (fun x hx => hU x (List.mem_cons_of_mem _ hx))
      have hPos : 1 ≤ e.countVar a := (countVar_pos_iff a e).mpr (hU a (List.mem_cons_self ..))
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h1 : e.countVar a = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
      · have h1f : (e.countVar a == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]; omega
  have hStep := hAux ids hNd hUsed
  have hUniqGe : (ids.filter fun id => e.countVar id == 1).length ≤ fUniqueDead ids e := by
    unfold fUniqueDead
    apply nodup_sublist_len_le (ids.filter fun id => e.countVar id == 1)
      ((dedupNat ids).filter fun id => e.countVar id == 1) (nodup_filter _ hNd)
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxIn, hCnt⟩
    exact List.mem_filter.mpr ⟨(mem_dedupNat x ids).mpr hxIn, hCnt⟩
  omega

/-- Any `ret` with `ret.size ≤ 15` compiles in `compileDestructive [] live7 free7 ret`
    (`live7.length = 7`, `free7.length = 1`)! -/
theorem compileDestructive_free1_dead7
    (e : FExpr) (live7 : List (Nat × Nat)) (free7 : List Nat)
    (hPool : PoolsValid [] live7 free7)
    (hFstNd : (live7.map Prod.fst).Nodup)
    (hSize : e.size ≤ 15)
    (hVars : ∀ id, e.usesVar id = true → id ∈ live7.map Prod.fst)
    (hL7 : live7.length = 7) (hF7 : free7.length = 1) :
    ∃ r w, compileDestructive [] live7 free7 e = some (r, w) ∧ w.length ≤ e.size := by
  let deadUsed := live7.filter (fun p => e.usesVar p.1)
  let deadUnused := live7.filter (fun p => !e.usesVar p.1)
  let free' := free7 ++ deadUnused.map Prod.snd
  have hPart : deadUsed.length + deadUnused.length = 7 := by
    rw [length_filter_plus_not (fun p => e.usesVar p.1) live7, hL7]
  have hFree'Len : free'.length = 1 + deadUnused.length := by simp [free', deadUnused, hF7]
  by_cases hAll7 : deadUsed.length = 7
  · -- `e` uses ALL `7` vars of `live7` in `≤ 8` leaves!
    have hLeaves8 : fLeaves e ≤ 8 := (fLeaves_le_eight_of_size_le_16 e (by omega)).1
    have hUsedFstNd : (deadUsed.map Prod.fst).Nodup := by
      have hSub : ∀ p ∈ deadUsed, p ∈ live7 := fun p hp => (List.mem_filter.mp hp).1
      -- `deadUsed` is a filter of `live7`!
      have : ∀ (p : Nat × Nat → Bool) (xs : List (Nat × Nat)), (xs.map Prod.fst).Nodup → ((xs.filter p).map Prod.fst).Nodup := by
        intro q xs; induction xs with
        | nil => intro _; simp
        | cons hd tl iht =>
          intro hN; simp only [List.map_cons, List.nodup_cons] at hN; simp only [List.filter_cons]
          split
          · simp only [List.map_cons, List.nodup_cons]
            exact ⟨fun hm => hN.1 (by rcases List.mem_map.mp hm with ⟨y, hy, hEq⟩; exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hEq⟩), iht hN.2⟩
          · exact iht hN.2
      exact this (fun p => e.usesVar p.1) live7 hFstNd
    have hSumGe := sum_countVar_ge_two_used_sub_unique e (deadUsed.map Prod.fst) hUsedFstNd (fun id hid => by
      rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩; exact (List.mem_filter.mp hp).2)
    have hSumLe := sum_countVar_le_leaves (deadUsed.map Prod.fst) hUsedFstNd e
    have hULe := fUniqueDead_mono e (deadUsed.map Prod.fst) (live7.map Prod.fst) (fun x hx _ => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
    simp only [List.length_map, hAll7] at hSumGe
    by_cases hNU1 : fNonUnique (live7.map Prod.fst) e ≤ 1
    · exact compileDestructive_of_nonUnique e [] live7 free7 hPool (by simpa using hVars)
        (by
          have hLen' : (free7 ++ (live7.filter (fun p => !e.usesVar p.1)).map Prod.snd).length = free'.length := rfl
          omega)
    · -- `fNonUnique = 2`, so `fUniqueDead = 6`, `fLeaves e = 8`, `sum = 8` -> `AllLeavesIn (live7.map Prod.fst) e`!
      have hSumEq8 : ((deadUsed.map Prod.fst).map fun id => e.countVar id).sum = fLeaves e := by
        simp only [fNonUnique] at hNU1; omega
      have hAllU : AllLeavesIn (deadUsed.map Prod.fst) e := hSumLe.2 hSumEq8
      have hAll7L : AllLeavesIn (live7.map Prod.fst) e := by
        have hSub : ∀ x ∈ deadUsed.map Prod.fst, x ∈ live7.map Prod.fst := fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩
        have hGen : ∀ t : FExpr, AllLeavesIn (deadUsed.map Prod.fst) t → AllLeavesIn (live7.map Prod.fst) t := by
          intro t; induction t with
          | lit _ | param _ => intro h; cases h
          | lvar x => intro hx; exact hSub x hx
          | bin _ a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
        exact hGen e hAllU
      have hNU2 : fNonUnique (live7.map Prod.fst) e ≤ 2 := by simp only [fNonUnique]; omega
      exact compileDestructive_free1_allDead_le2NonUnique e [] live7 free7 hPool hAll7L
        (by change 1 ≤ free'.length; omega) hNU2
  · -- `deadUsed.length ≤ 6`, so `free'.length ≥ 2`!
    by_cases hFree3 : 3 ≤ free'.length
    · by_cases hHas : e.hasAnyVar (deadUsed.map Prod.fst) = true
      · have hSu3 := suS_le_three_of_hasAnyVar (deadUsed.map Prod.fst) e (by omega) hHas
        exact compileDestructive_of_suS [] live7 free7 e (by simpa using hVars)
          (by simp only [List.nil_append]; change e.suS (deadUsed.map Prod.fst) ≤ free'.length; omega)
      · have hHasF : e.hasAnyVar (deadUsed.map Prod.fst) = false := Bool.eq_false_iff.mpr hHas
        have hDU0 : deadUsed.length = 0 := by
          cases hD : deadUsed with
          | nil => rfl
          | cons p _ =>
            have hp : p ∈ deadUsed := by rw [hD]; exact List.mem_cons_self ..
            have := (hasAnyVar_iff (deadUsed.map Prod.fst) e).mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, (List.mem_filter.mp hp).2⟩
            simp [this] at hHasF
        have hSu4 := suS_le_four_of_size_le_16 (deadUsed.map Prod.fst) e (by omega)
        exact compileDestructive_of_suS [] live7 free7 e (by simpa using hVars)
          (by simp only [List.nil_append]; change e.suS (deadUsed.map Prod.fst) ≤ free'.length; omega)
    · -- `free'.length = 2`, `deadUsed.length = 6`!
      have hDU6 : deadUsed.length = 6 := by omega
      have hLeaves8 : fLeaves e ≤ 8 := (fLeaves_le_eight_of_size_le_16 e (by omega)).1
      have hHas : e.hasAnyVar (deadUsed.map Prod.fst) = true := by
        cases hD : deadUsed with
        | nil => rw [hD] at hDU6; simp at hDU6
        | cons p _ =>
          have hpDU : p ∈ deadUsed := by rw [hD]; exact List.mem_cons_self ..
          have hp : p ∈ live7.filter (fun q => e.usesVar q.1) := hpDU
          have hpU : e.usesVar p.1 = true := (List.mem_filter.mp hp).2
          exact (hasAnyVar_iff _ e).mpr ⟨p.1, List.mem_cons_self .., hpU⟩
      have hSu3 := suS_le_three_of_hasAnyVar (deadUsed.map Prod.fst) e (by omega) hHas
      have hWB := fSuWeight_le_two_leaves_sub_two_used_add_unique e [] live7 hFstNd
      have hWLe : fSuWeight ((([] : List (Nat × Nat)) ++ live7.filter (fun p => e.usesVar p.1)).map Prod.fst) e ≤
          7 + fUniqueDead (live7.map Prod.fst) e := by
        dsimp only [deadUsed] at hDU6; dsimp only at hWB; omega
      exact compileDestructive_free2_of_uniqueDead e [] live7 free7 hPool (by simpa using hVars)
        (by change 2 ≤ free'.length; omega)
        (by simp only [List.nil_append]; exact hSu3) hWLe

-- ============================================================================
-- Section 3: Completeness for `Z ≥ 5`, `ordered.length ≤ 6`, `live7Res`, and `ordered.take k`
-- ============================================================================

theorem compileDefsPrefix_ordered_take_complete
    (defs : List (Nat × FExpr)) (k : Nat)
    (hTop : TopOrdered defs)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15)
    (hZLe4 : (defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))).length ≤ 4)
    (hKLe6 : k ≤ 6) :
    let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
    let ordered := defs.filter isZ ++ defs.filter (fun d => !isZ d)
    ∃ liveF availF ws,
      compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] (ordered.take k) = some (liveF, availF, ws) ∧
      liveF.length = (ordered.take k).length ∧
      availF.length = 8 - (ordered.take k).length ∧
      (∀ id, id ∈ liveF.map Prod.fst ↔ id ∈ (ordered.take k).map Prod.fst) ∧
      PoolsValid [] liveF availF ∧
      (liveF.map Prod.fst).Nodup := by
  dsimp only
  let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
  let zDefs := defs.filter isZ
  let mDefs := defs.filter (fun d => !isZ d)
  let ordered := zDefs ++ mDefs
  have hZLe4' : zDefs.length ≤ 4 := hZLe4
  rcases zDefs_mDefs_ordered_topOrdered defs hTop with ⟨hOrdTop, _, _, _, _⟩
  have hTakeLen : (ordered.take k).length ≤ 8 := by have := List.length_take_le k ordered; omega
  have hStep : ∀ i (hi : i < (ordered.take k).length),
      let prev := ((ordered.take k).take i).map Prod.fst ++ ([] : List (Nat × Nat)).map Prod.fst
      (∀ id, (ordered.take k)[i].2.usesVar id = true → id ∈ prev) ∧
      (ordered.take k)[i].2.suS prev ≤ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).length - i := by
    intro i hi
    have hiOrd : i < ordered.length := by have := List.length_take_le' k ordered; omega
    have hiK : i < k := by have := List.length_take_le k ordered; omega
    have hGet : (ordered.take k)[i] = ordered[i] := List.getElem_take
    have hTakeTake : (ordered.take k).take i = ordered.take i := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    dsimp only
    simp only [hGet, hTakeTake, List.map_nil, List.append_nil, List.length_cons, List.length_nil]
    have hVars := hOrdTop.2 i hiOrd
    have hSz : ordered[i].2.size ≤ 15 := by
      have hMem := List.getElem_mem hiOrd
      rcases List.mem_append.mp hMem with hm | hm
      · exact hDefsSize _ (List.mem_filter.mp hm).1
      · exact hDefsSize _ (List.mem_filter.mp hm).1
    refine ⟨hVars, ?_⟩
    by_cases hi4 : i < 4
    · have := suS_le_four_of_size_le_16 ((ordered.take i).map Prod.fst) ordered[i].2 (by omega)
      omega
    · have hiGeZ : zDefs.length ≤ i := by omega
      have hInM : ordered[i] ∈ mDefs := by
        have : ordered[i] = mDefs[i - zDefs.length]'(by simp [ordered] at hiOrd; omega) :=
          List.getElem_append_right hiGeZ
        rw [this]; exact List.getElem_mem _
      have hNotZ := (List.mem_filter.mp hInM).2
      have hSu3 := mDef_suS_le_three defs ordered[i] ((ordered.take i).map Prod.fst) hSz hVars hNotZ
      omega
  rcases compileDefsPrefix_complete (ordered.take k) [] [0, 1, 2, 3, 4, 5, 6, 7]
    allRegs_nodup (by simpa using hTakeLen) hStep with ⟨liveF, availF, ws, hCP, hLL, hAL, hIdIff, _⟩
  have hTakeNd : ((ordered.take k).map Prod.fst).Nodup := by
    have : (ordered.take k).map Prod.fst = (ordered.map Prod.fst).take k := List.map_take
    rw [this]; exact List.Nodup.sublist (List.take_sublist k _) hOrdTop.1
  rcases compileDefsPrefix_pools_pure (ordered.take k) [] liveF [0, 1, 2, 3, 4, 5, 6, 7] availF ws
    (fun _ h => by cases h) List.nodup_nil List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
    hTakeNd (fun _ _ h => by cases h) hCP with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
  dsimp only [ordered, zDefs, mDefs, isZ] at hCP hLL hAL hIdIff
  refine ⟨liveF, availF, ws, hCP, by simpa using hLL, by simpa using hAL, (fun id => by simpa using hIdIff id),
    ⟨(fun _ h => by cases h), h1, h4, h5, h2, (fun _ h => by cases h), (fun _ h => by cases h), h6⟩, h3⟩

/-- Case 1 (`zDefs.length ≥ 5`, so `mDefs.length ≤ 2`): `tryInlineZ` (`directInl`) ALWAYS succeeds! -/
theorem compileNormalizedFieldRaw_complete_zGe5
    (defs : List (Nat × FExpr)) (ret : FExpr)
    (hLen : defs.length ≤ 7)
    (hTop : TopOrdered defs)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15)
    (hRetSize : ret.size ≤ 15)
    (hRetVars : ∀ id, ret.usesVar id = true → id ∈ defs.map Prod.fst)
    (hZGe5 : 5 ≤ (defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))).length) :
    (compileNormalizedFieldRaw defs ret).isSome = true := by
  unfold compileNormalizedFieldRaw; dsimp only
  let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
  let zDefs := defs.filter isZ
  let mDefs := defs.filter (fun d => !isZ d)
  have hZGe5' : 5 ≤ zDefs.length := hZGe5
  rcases zDefs_mDefs_ordered_topOrdered defs hTop with ⟨hOrdTop, hZNoVar, hOrdMem, hZDisjM, _⟩
  have hPartZM : zDefs.length + mDefs.length = defs.length := length_filter_plus_not isZ defs
  have hMLe2 : mDefs.length ≤ 2 := by omega
  have hCondB : (zDefs.length ≥ 4 && mDefs.length ≤ 3) = true := by simp; omega
  dsimp only [zDefs, mDefs, isZ] at hCondB
  simp only [hCondB, ↓reduceIte]
  let isEightZ (d : Nat × FExpr) : Bool :=
    !d.2.hasAnyVar (mDefs.map Prod.fst) && (d.2.inlineMap zDefs).suS [] == 7
  let mOrd := mDefs.filter isEightZ ++ mDefs.filter (fun d => !isEightZ d)
  let inlinedM := mOrd.map fun (id, e) => (id, e.inlineMap zDefs)
  have hMOrdLen : mOrd.length = mDefs.length := by
    simp only [mOrd, List.length_append, length_filter_plus_not]
  have hMOrdNd : (mOrd.map Prod.fst).Nodup := by
    have hMNd := nodup_filter_fst (fun d => !isZ d) defs hTop.1
    rw [List.map_append, List.nodup_append]
    refine ⟨nodup_filter_fst _ mDefs hMNd, nodup_filter_fst _ mDefs hMNd, fun x hx y hy hEq => ?_⟩
    subst hEq
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, hEqAB⟩
    rcases List.mem_filter.mp ha with ⟨haM, haP⟩
    rcases List.mem_filter.mp hb with ⟨hbM, hbP⟩
    have : a = b := fst_inj_of_nodup hMNd haM hbM hEqAB.symm
    subst this; simp [haP] at hbP
  have hInlMNd : (inlinedM.map Prod.fst).Nodup := by
    have : inlinedM.map Prod.fst = mOrd.map Prod.fst := by simp [inlinedM, List.map_map]
    rw [this]; exact hMOrdNd
  have hMOrdTop : ∀ i (hi : i < mOrd.length), ∀ id, mOrd[i].2.usesVar id = true →
      id ∈ zDefs.map Prod.fst ∨ id ∈ (mOrd.take i).map Prod.fst := by
    intro i hi id hid
    by_cases hi1 : i < (mDefs.filter isEightZ).length
    · rw [List.getElem_append_left hi1] at hid
      have hMem := List.getElem_mem hi1
      rcases List.mem_filter.mp hMem with ⟨hmM, h8⟩
      simp only [isEightZ, Bool.and_eq_true, Bool.not_eq_true'] at h8
      have hInOrd : id ∈ (zDefs ++ mDefs).map Prod.fst := by
        rcases List.getElem_of_mem (List.mem_filter.mp hmM).1 with ⟨j, hj, hEqJ⟩
        have hPrev := hTop.2 j hj id (hEqJ ▸ hid)
        apply (hOrdMem id).mpr
        rcases List.mem_map.mp hPrev with ⟨d, hd, rfl⟩
        exact List.mem_map.mpr ⟨d, List.mem_of_mem_take hd, rfl⟩
      rw [List.map_append, List.mem_append] at hInOrd
      rcases hInOrd with hZ | hM
      · exact Or.inl hZ
      · have hHas := (hasAnyVar_iff (mDefs.map Prod.fst) (mDefs.filter isEightZ)[i].2).mpr ⟨id, hM, hid⟩
        rw [hHas] at h8; cases h8.1
    · have hGe : (mDefs.filter isEightZ).length ≤ i := Nat.le_of_not_lt hi1
      let k := i - (mDefs.filter isEightZ).length
      have hkLt : k < (mDefs.filter (fun d => !isEightZ d)).length := by simp [mOrd] at hi; omega
      rw [List.getElem_append_right hGe] at hid
      have hMTop : ∀ j (hj : j < mDefs.length), ∀ x, mDefs[j].2.usesVar x = true →
          x ∈ zDefs.map Prod.fst ∨ x ∈ (mDefs.take j).map Prod.fst := by
        intro j hj x hx
        have hLtOrd : zDefs.length + j < (defs.filter isZ ++ defs.filter (fun d => !isZ d)).length := by
          rw [List.length_append]; change zDefs.length + j < zDefs.length + mDefs.length; omega
        have h1 := hOrdTop.2 (zDefs.length + j) hLtOrd x (by
          have hGetM : (defs.filter isZ ++ defs.filter (fun d => !isZ d))[zDefs.length + j]'hLtOrd = mDefs[j] := by
            rw [List.getElem_append_right (by change zDefs.length ≤ zDefs.length + j; omega)]
            simp [zDefs, mDefs]
          rw [hGetM]; exact hx)
        have hTk : (defs.filter isZ ++ defs.filter (fun d => !isZ d)).take (zDefs.length + j) = zDefs ++ mDefs.take j := by
          rw [List.take_append]
          have hZLen : (defs.filter isZ).length = zDefs.length := rfl
          rw [hZLen, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        rw [hTk, List.map_append, List.mem_append] at h1; exact h1
      have hFlt := filter_topOrdered_aux (fun d => !isEightZ d) mDefs (zDefs.map Prod.fst) hMTop k hkLt id hid
      have hNotNot : mDefs.filter (fun d => !(!isEightZ d)) = mDefs.filter isEightZ := by
        congr 1; funext d; simp
      rw [hNotNot] at hFlt
      have hTake : mOrd.take i = mDefs.filter isEightZ ++ (mDefs.filter (fun d => !isEightZ d)).take k := by
        dsimp only [mOrd]; rw [List.take_append]; simp [show i - (mDefs.filter isEightZ).length = k from rfl, List.take_of_length_le hGe]
      rw [hTake, List.map_append, List.mem_append]
      rcases hFlt with hZ | hIn2 | hIn1
      · exact Or.inl hZ
      · exact Or.inr (Or.inr hIn2)
      · exact Or.inr (Or.inl hIn1)
  have hFindNone_not_mem : ∀ x, (zDefs.find? (fun p => p.1 == x)).isNone = true → x ∉ zDefs.map Prod.fst := by
    have hAux : ∀ (l : List (Nat × FExpr)) (x : Nat), (l.find? (fun p => p.1 == x)).isNone = true → x ∉ l.map Prod.fst := by
      intro l; induction l with
      | nil => intro _ _ hm; cases hm
      | cons hd tl iht =>
        intro x hN hm
        simp only [List.find?] at hN
        by_cases hEq : hd.1 = x
        · simp [hEq] at hN
        · have hNe : (hd.1 == x) = false := beq_false_of_ne hEq
          simp only [hNe] at hN
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hEq rfl
          · exact iht x hN hm'
    exact hAux zDefs
  have hZNoVarF : ∀ z ∈ zDefs, ∀ id, z.2.usesVar id = false := fun z hz id => Bool.eq_false_iff.mpr (hZNoVar z hz id)
  have hStep : ∀ i (hi : i < inlinedM.length),
      let prev := (inlinedM.take i).map Prod.fst ++ ([] : List (Nat × Nat)).map Prod.fst
      (∀ id, inlinedM[i].2.usesVar id = true → id ∈ prev) ∧
      inlinedM[i].2.suS prev ≤ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).length - i := by
    intro i hi
    have hiM : i < mOrd.length := by simpa [inlinedM] using hi
    dsimp only; simp only [List.map_nil, List.append_nil, List.length_cons, List.length_nil]
    have hGet : inlinedM[i] = (mOrd[i].1, mOrd[i].2.inlineMap zDefs) := by simp [inlinedM]
    have hPrevEq : (inlinedM.take i).map Prod.fst = (mOrd.take i).map Prod.fst := by
      simp [inlinedM, List.map_take, List.map_map]; rfl
    rw [hGet, hPrevEq]
    have hVars : ∀ id, (mOrd[i].2.inlineMap zDefs).usesVar id = true → id ∈ (mOrd.take i).map Prod.fst := by
      intro id hid
      rcases (usesVar_inlineMap_iff zDefs hZNoVarF id mOrd[i].2).mp hid with ⟨hUse, hNotZ⟩
      rcases hMOrdTop i hiM id hUse with hZ | hIn
      · exact False.elim (hFindNone_not_mem id hNotZ hZ)
      · exact hIn
    have hSz : mOrd[i].2.size ≤ 15 := by
      have hMem := List.getElem_mem hiM
      rcases List.mem_append.mp hMem with hm | hm
      · exact hDefsSize _ (List.mem_filter.mp (List.mem_filter.mp hm).1).1
      · exact hDefsSize _ (List.mem_filter.mp (List.mem_filter.mp hm).1).1
    have hZSz : ∀ z ∈ zDefs, z.2.size ≤ 16 := fun z hz => by have := hDefsSize z (List.mem_filter.mp hz).1; omega
    have hSu7 := inlineMap_suS_le_seven zDefs ((mOrd.take i).map Prod.fst) mOrd[i].2 hZSz (by omega)
    exact ⟨hVars, by dsimp only; omega⟩
  rcases compileDefsPrefix_complete inlinedM [] [0, 1, 2, 3, 4, 5, 6, 7]
    allRegs_nodup (by simp [inlinedM]; omega) hStep with ⟨liveM, freeM, wM, hCP, hLL, hFL, hIdIff, _⟩
  have hRetVarsInl : ∀ id, (ret.inlineMap zDefs).usesVar id = true → id ∈ ([] ++ liveM).map Prod.fst := by
    intro id hid
    rcases (usesVar_inlineMap_iff zDefs hZNoVarF id ret).mp hid with ⟨hUse, hNotZ⟩
    have hInOrd : id ∈ (zDefs ++ mDefs).map Prod.fst := (hOrdMem id).mpr (hRetVars id hUse)
    rw [List.map_append, List.mem_append] at hInOrd
    rcases hInOrd with hZ | hM
    · exact False.elim (hFindNone_not_mem id hNotZ hZ)
    · simp only [List.nil_append]
      apply (hIdIff id).mpr
      left
      rcases List.mem_map.mp hM with ⟨m, hm, rfl⟩
      have hmOrd : m ∈ mOrd := by
        by_cases hp : isEightZ m = true
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hm, hp⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simp [Bool.eq_false_iff.mpr hp]⟩)
      exact List.mem_map.mpr ⟨(m.1, m.2.inlineMap zDefs), List.mem_map.mpr ⟨m, hmOrd, rfl⟩, rfl⟩
  have hZSz : ∀ z ∈ zDefs, z.2.size ≤ 16 := fun z hz => by have := hDefsSize z (List.mem_filter.mp hz).1; omega
  have hRetComp : ∃ rr wr, compileDestructive [] liveM freeM (ret.inlineMap zDefs) = some (rr, wr) := by
    let deadUsed := liveM.filter (fun p => (ret.inlineMap zDefs).usesVar p.1)
    let deadUnused := liveM.filter (fun p => !(ret.inlineMap zDefs).usesVar p.1)
    let free' := freeM ++ deadUnused.map Prod.snd
    have hPart := length_filter_plus_not (fun p => (ret.inlineMap zDefs).usesVar p.1) liveM
    have hFree'Len : free'.length = freeM.length + deadUnused.length := by simp [free', deadUnused]
    by_cases hZ8 : fZLeafCount (zDefs.map Prod.fst) ret = 8
    · -- `ret` uses ZERO vars outside `zDefs` -> `deadUsed = []`, `free'.length = 8 ≥ 7`!
      have hDU0 : deadUsed.length = 0 := by
        cases hD : deadUsed with
        | nil => rfl
        | cons p _ =>
          have hp : p ∈ liveM.filter (fun q => (ret.inlineMap zDefs).usesVar q.1) := by change p ∈ deadUsed; rw [hD]; exact List.mem_cons_self ..
          have hpU := (List.mem_filter.mp hp).2
          rcases (usesVar_inlineMap_iff zDefs hZNoVarF p.1 ret).mp hpU with ⟨hRetU, hNotZ⟩
          have hLeaves8 := (fLeaves_le_eight_of_size_le_16 ret (by omega)).1
          have hNoOther := fZLeafCount_eq_eight_no_other_var (zDefs.map Prod.fst) [p.1] ret
            (fun x hx => by
              have hxMem := List.contains_iff_mem.mp hx
              have hxNe : x ≠ p.1 := fun h => hFindNone_not_mem p.1 hNotZ (h ▸ hxMem)
              simp [hxNe])
            hLeaves8 hZ8
          have hHas := (hasAnyVar_iff [p.1] ret).mpr ⟨p.1, List.mem_cons_self .., hRetU⟩
          rw [hHas] at hNoOther; cases hNoOther
      have hSu7 := inlineMap_suS_le_seven zDefs (deadUsed.map Prod.fst) ret hZSz (by omega)
      rcases compileDestructive_of_suS [] liveM freeM (ret.inlineMap zDefs) hRetVarsInl
        (by
          simp only [List.nil_append]
          change (ret.inlineMap zDefs).suS (deadUsed.map Prod.fst) ≤ free'.length
          dsimp only [deadUsed, deadUnused] at hPart hDU0 hFree'Len
          simp only [inlinedM, List.length_map, List.length_nil, List.length_cons] at hLL hFL
          omega) with ⟨rr, wr, hC, _⟩
      exact ⟨rr, wr, hC⟩
    · have hLeaves8 := (fLeaves_le_eight_of_size_le_16 ret (by omega)).1
      have hZLe := fZLeafCount_le_leaves (zDefs.map Prod.fst) ret
      have hSu6 := inlineMap_suS_le_six_of_zLeaves_le_seven zDefs (deadUsed.map Prod.fst) ret hZSz (by omega) (by omega)
      rcases compileDestructive_of_suS [] liveM freeM (ret.inlineMap zDefs) hRetVarsInl
        (by simp only [List.nil_append]; change (ret.inlineMap zDefs).suS (deadUsed.map Prod.fst) ≤ free'.length; simp [inlinedM] at hFL; omega) with ⟨rr, wr, hC, _⟩
      exact ⟨rr, wr, hC⟩
  rcases hRetComp with ⟨rr, wr, hCR⟩
  rw [hCP]; dsimp only; rw [hCR]; rfl

/-- Case 2 (`zDefs.length ≤ 4` and `defs.length ≤ 6`): `ordered.length ≤ 6` branch ALWAYS succeeds! -/
theorem compileNormalizedFieldRaw_complete_le6
    (defs : List (Nat × FExpr)) (ret : FExpr)
    (hLen : defs.length ≤ 6)
    (hTop : TopOrdered defs)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15)
    (hRetSize : ret.size ≤ 15)
    (hRetVars : ∀ id, ret.usesVar id = true → id ∈ defs.map Prod.fst)
    (hZLe4 : (defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))).length ≤ 4) :
    (compileNormalizedFieldRaw defs ret).isSome = true := by
  unfold compileNormalizedFieldRaw; dsimp only
  split
  · rfl
  · let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
    let ordered := defs.filter isZ ++ defs.filter (fun d => !isZ d)
    rcases zDefs_mDefs_ordered_topOrdered defs hTop with ⟨_, _, hOrdMem, _, _⟩
    have hOrdLen : ordered.length ≤ 6 := by
      have := length_filter_plus_not isZ defs; simp only [ordered, List.length_append]; omega
    have hOrdLenRaw : (defs.filter isZ ++ defs.filter (fun d => !isZ d)).length ≤ 6 := hOrdLen
    dsimp only [isZ] at hOrdLenRaw
    simp only [hOrdLenRaw, ↓reduceIte]
    have hTakeEq : ordered.take ordered.length = ordered := List.take_length
    rcases compileDefsPrefix_ordered_take_complete defs ordered.length hTop hDefsSize hZLe4 hOrdLen with
      ⟨live, free, wDefs, hCP, hLL, hFL, hIdIff, hPool, hFstNd⟩
    rw [hTakeEq] at hCP hLL hFL hIdIff
    have hRetV : ∀ id, ret.usesVar id = true → id ∈ ([] ++ live).map Prod.fst := fun id hid => by
      simp only [List.nil_append]; exact (hIdIff id).mpr ((hOrdMem id).mpr (hRetVars id hid))
    rcases compileDestructive_free2_all ret [] live free hPool hFstNd hRetSize hRetV
      (by simp; omega) (by simp) (by omega) with ⟨rRet, wRet, hCR, _⟩
    rw [hCP]; dsimp only; rw [hCR]; rfl

/-- Case 3 (`zDefs.length ≤ 4`, `defs.length = 7`, and `rhs6.suS (pref6.map Prod.fst) ≤ 2`):
    `live7Res` ALWAYS succeeds! -/
theorem compileNormalizedFieldRaw_complete_live7
    (defs : List (Nat × FExpr)) (ret : FExpr)
    (hLen : defs.length = 7)
    (hTop : TopOrdered defs)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15)
    (hRetSize : ret.size ≤ 15)
    (hRetVars : ∀ id, ret.usesVar id = true → id ∈ defs.map Prod.fst)
    (hZLe4 : (defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))).length ≤ 4)
    (hSu2 : let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
            let ordered := defs.filter isZ ++ defs.filter (fun d => !isZ d)
            ∀ id6 rhs6, ordered[6]? = some (id6, rhs6) → rhs6.suS ((ordered.take 6).map Prod.fst) ≤ 2) :
    (compileNormalizedFieldRaw defs ret).isSome = true := by
  unfold compileNormalizedFieldRaw; dsimp only
  split
  · rfl
  · let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
    let zDefs := defs.filter isZ
    let mDefs := defs.filter (fun d => !isZ d)
    let ordered := zDefs ++ mDefs
    have hZLe4' : zDefs.length ≤ 4 := hZLe4
    rcases zDefs_mDefs_ordered_topOrdered defs hTop with ⟨hOrdTop, _, hOrdMem, _, _⟩
    have hOrdLen : ordered.length = 7 := by
      have := length_filter_plus_not isZ defs; simp only [ordered, zDefs, mDefs, List.length_append]; omega
    have hNotLe6 : ¬ ((defs.filter isZ ++ defs.filter (fun d => !isZ d)).length ≤ 6) := by
      change ¬ (ordered.length ≤ 6); omega
    dsimp only [isZ] at hNotLe6
    simp only [hNotLe6, ↓reduceIte]
    have hStep : ∀ i (hi : i < ordered.length),
        let prev := (ordered.take i).map Prod.fst ++ ([] : List (Nat × Nat)).map Prod.fst
        (∀ id, ordered[i].2.usesVar id = true → id ∈ prev) ∧
        ordered[i].2.suS prev ≤ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).length - i := by
      intro i hi; dsimp only; simp only [List.map_nil, List.append_nil, List.length_cons, List.length_nil]
      have hVars := hOrdTop.2 i hi
      have hSz : ordered[i].2.size ≤ 15 := by
        rcases List.mem_append.mp (List.getElem_mem hi) with hm | hm
        · exact hDefsSize _ (List.mem_filter.mp hm).1
        · exact hDefsSize _ (List.mem_filter.mp hm).1
      refine ⟨hVars, ?_⟩
      by_cases hi4 : i < 4
      · have := suS_le_four_of_size_le_16 ((ordered.take i).map Prod.fst) ordered[i].2 (by omega); omega
      · by_cases hi6 : i < 6
        · have hiGeZ : zDefs.length ≤ i := by omega
          have hInM : ordered[i] ∈ mDefs := by
            have : ordered[i] = mDefs[i - zDefs.length]'(by simp [ordered] at hi; omega) := List.getElem_append_right hiGeZ
            rw [this]; exact List.getElem_mem _
          have hSu3 := mDef_suS_le_three defs ordered[i] ((ordered.take i).map Prod.fst) hSz hVars (List.mem_filter.mp hInM).2
          omega
        · have hiEq6 : i = 6 := by omega
          subst hiEq6
          have hGet6 : ordered[6]? = some ordered[6] := List.getElem?_eq_getElem hi
          have hS2 := hSu2 ordered[6].1 ordered[6].2 hGet6
          omega
    rcases compileDefsPrefix_complete ordered [] [0, 1, 2, 3, 4, 5, 6, 7]
      allRegs_nodup (by simp; omega) hStep with ⟨live7, free7, wDefs7, hCP, hLL, hFL, hIdIff, _⟩
    rcases compileDefsPrefix_pools_pure ordered [] live7 [0, 1, 2, 3, 4, 5, 6, 7] free7 wDefs7
      (fun _ h => by cases h) List.nodup_nil List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
      hOrdTop.1 (fun _ _ h => by cases h) hCP with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
    have hPool7 : PoolsValid [] live7 free7 :=
      ⟨(fun _ h => by cases h), h1, h4, h5, h2, (fun _ h => by cases h), (fun _ h => by cases h), h6⟩
    have hRetV : ∀ id, ret.usesVar id = true → id ∈ live7.map Prod.fst := fun id hid =>
      (hIdIff id).mpr (Or.inl ((hOrdMem id).mpr (hRetVars id hid)))
    rcases compileDestructive_free1_dead7 ret live7 free7 hPool7 h3 hRetSize hRetV (by simpa [hOrdLen] using hLL)
      (by simpa [hOrdLen] using hFL) with ⟨rRet, wRet, hCR, _⟩
    dsimp only [ordered, zDefs, mDefs, isZ] at hCP
    rw [hCP]; dsimp only; rw [hCR]; rfl

-- ============================================================================
-- Section 4: Frontend Lowering Completeness (`lowerFieldExpr` & `lowerFieldStmtsAux`)
-- ============================================================================

def fieldExprSizeLocal : WrelaExpr → Nat
  | .litI32 _ | .litF32 _ | .var _ | .regionLd _ _ _ => 1
  | .add a b | .sub a b | .mul a b | .minExpr a b => 1 + fieldExprSizeLocal a + fieldExprSizeLocal b
  | .vec3Lit x y z => 1 + fieldExprSizeLocal x + fieldExprSizeLocal y + fieldExprSizeLocal z
  | .fieldGet base _ => 1 + fieldExprSizeLocal base
  | .structLit _ _ | .callFn _ _ _ _ | .rawSdfCall _ _ => 1

def fieldStmtsSmallLocal : List WrelaStmt → Bool
  | [] => true
  | .letBind _ _ rhs :: rest => decide (fieldExprSizeLocal rhs ≤ 16) && fieldStmtsSmallLocal rest
  | .retExpr val :: rest => decide (fieldExprSizeLocal val ≤ 16) && fieldStmtsSmallLocal rest
  | _ :: _ => false

theorem lowerFieldExpr_size_eq (fEnv : List (String × FExpr))
    (hUnit : ∀ p ∈ fEnv, p.2.size = 1) :
    ∀ (e : WrelaExpr) (fe : FExpr), lowerFieldExpr fEnv e = some fe →
      fe.size = fieldExprSizeLocal e
  | .litF32 _, fe, h => by simp only [lowerFieldExpr, Option.some.injEq] at h; subst h; rfl
  | .var nm, fe, h => by
    have hIn : (nm, fe) ∈ fEnv := by
      clear hUnit; induction fEnv with
      | nil => cases h
      | cons hd tl iht =>
        change (if hd.1 == nm then some hd.2 else _) = some fe at h
        split at h
        · rename_i hq; simp only [Option.some.injEq] at h; subst h
          have : hd.1 = nm := beq_iff_eq.mp hq; rw [← this]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (iht h)
    exact hUnit (nm, fe) hIn
  | .add a b, fe, h => by
    simp only [lowerFieldExpr] at h
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at h
    subst h
    have h1 := lowerFieldExpr_size_eq fEnv hUnit a _ ha
    have h2 := lowerFieldExpr_size_eq fEnv hUnit b _ hb
    simp [FExpr.size, fieldExprSizeLocal, h1, h2]
  | .sub a b, fe, h => by
    simp only [lowerFieldExpr] at h
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at h
    subst h
    have h1 := lowerFieldExpr_size_eq fEnv hUnit a _ ha
    have h2 := lowerFieldExpr_size_eq fEnv hUnit b _ hb
    simp [FExpr.size, fieldExprSizeLocal, h1, h2]
  | .mul a b, fe, h => by
    simp only [lowerFieldExpr] at h
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at h
    subst h
    have h1 := lowerFieldExpr_size_eq fEnv hUnit a _ ha
    have h2 := lowerFieldExpr_size_eq fEnv hUnit b _ hb
    simp [FExpr.size, fieldExprSizeLocal, h1, h2]
  | .minExpr a b, fe, h => by
    simp only [lowerFieldExpr] at h
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at h
    subst h
    have h1 := lowerFieldExpr_size_eq fEnv hUnit a _ ha
    have h2 := lowerFieldExpr_size_eq fEnv hUnit b _ hb
    simp [FExpr.size, fieldExprSizeLocal, h1, h2]
  | .callFn _ _ _ _, _, h | .litI32 _, _, h | .vec3Lit _ _ _, _, h
  | .fieldGet _ _, _, h | .structLit _ _, _, h | .rawSdfCall _ _, _, h
  | .regionLd _ _ _, _, h => by simp [lowerFieldExpr] at h

theorem lowerFieldStmtsAux_complete (envBase : BitVec 32)
    (stmts : List WrelaStmt) (wEnv : List (String × BitVec 32)) (fEnv : List (String × FExpr))
    (nextId : Nat) (defsAcc : List (Nat × FExpr)) (valAcc : Nat → BitVec 32)
    (out : BitVec 32)
    (hBound : nextId + stmts.length ≤ 8)
    (hAccLen : defsAcc.length = nextId)
    (hAccIds : ∀ i (hi : i < defsAcc.length), defsAcc[i].1 = i)
    (hAccTop : TopOrdered defsAcc)
    (hAccSize : ∀ d ∈ defsAcc, d.2.size ≤ 15)
    (hFEnvUnit : ∀ p ∈ fEnv, p.2.size = 1)
    (hFEnvIds : ∀ p ∈ fEnv, ∀ id, p.2.usesVar id = true → id < nextId)
    (hEnv : FEnvMatch envBase valAcc wEnv fEnv)
    (hSmall : fieldStmtsSmallLocal stmts = true)
    (hEval : evalWrelaFieldStmts wEnv stmts = some out) :
    ∃ defs ret,
      lowerFieldStmtsAux fEnv nextId defsAcc stmts = some (defs, ret) ∧
      defs.length < nextId + stmts.length ∧
      TopOrdered defs ∧
      (∀ d ∈ defs, d.2.size ≤ 15) ∧
      ret.size ≤ 15 ∧
      (∀ id, ret.usesVar id = true → id ∈ defs.map Prod.fst) := by
  induction stmts generalizing wEnv fEnv nextId defsAcc valAcc with
  | nil => simp [evalWrelaFieldStmts] at hEval
  | cons s rest ih =>
    cases s with
    | letBind nm ty rhs =>
      cases ty with
      | tF32 =>
        simp only [evalWrelaFieldStmts] at hEval
        cases hv : evalWrelaFieldExpr wEnv rhs with
        | none => simp [hv] at hEval
        | some vr =>
          simp only [hv] at hEval
          simp only [fieldStmtsSmallLocal, Bool.and_eq_true, decide_eq_true_eq] at hSmall
          rcases lowerFieldExpr_complete envBase valAcc wEnv fEnv hEnv rhs vr hv with ⟨fr, hfr, hFrEv⟩
          have hFrSz16 : fr.size ≤ 16 := by rw [lowerFieldExpr_size_eq fEnv hFEnvUnit rhs fr hfr]; exact hSmall.1
          have hFrSz15 : fr.size ≤ 15 := (fLeaves_le_eight_of_size_le_16 fr hFrSz16).2
          have hFrIds : ∀ id, fr.usesVar id = true → id < nextId :=
            lowerFieldExpr_usesVar_lt fEnv nextId hFEnvIds rhs fr hfr
          let valAcc' : Nat → BitVec 32 := fun k => if k == nextId then vr else valAcc k
          have hEnv' : FEnvMatch envBase valAcc' ((nm, vr) :: wEnv) ((nm, .lvar nextId) :: fEnv) := by
            intro x
            by_cases hEq : x = nm
            · subst hEq; constructor
              · intro v hv'
                change (if x == x then some vr else _) = some v at hv'
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv'; subst hv'
                refine ⟨.lvar nextId, ?_, by simp [FExpr.eval, valAcc']⟩
                change (if x == x then some (FExpr.lvar nextId) else _) = some (FExpr.lvar nextId); simp
              · intro fe hfe
                change (if x == x then some (FExpr.lvar nextId) else _) = some fe at hfe
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfe; subst hfe
                refine ⟨by simp [FExpr.wf]; omega,
                  (fun id hid => by simp only [FExpr.usesVar, beq_iff_eq] at hid; omega),
                  vr, ?_, by simp [FExpr.eval, valAcc']⟩
                change (if x == x then some vr else _) = some vr; simp
            · have hNe : (nm == x) = false := beq_false_of_ne (Ne.symm hEq)
              have hFExt : ∀ fe, lowerFieldExpr fEnv (.var x) = some fe → fe.eval envBase valAcc' = fe.eval envBase valAcc := by
                intro fe hfe; apply FExpr.eval_congr; intro id hid
                have hLt := lowerFieldExpr_usesVar_lt fEnv nextId hFEnvIds (.var x) fe hfe id hid
                simp only [valAcc', beq_false_of_ne (by omega : id ≠ nextId), Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro v hv'
                change (if nm == x then some vr else evalWrelaFieldExpr wEnv (.var x)) = some v at hv'
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hv'
                rcases (hEnv x).1 v hv' with ⟨fe, hfe, hEvFe⟩
                refine ⟨fe, ?_, by rw [hFExt fe hfe, hEvFe]⟩
                change (if nm == x then some (.lvar nextId) else lowerFieldExpr fEnv (.var x)) = some fe
                simp [hNe, hfe]
              · intro fe hfe
                change (if nm == x then some (.lvar nextId) else lowerFieldExpr fEnv (.var x)) = some fe at hfe
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hfe
                rcases (hEnv x).2 fe hfe with ⟨hW, hN, v, hv', hEvFe⟩
                refine ⟨hW, hN, v, ?_, by rw [hFExt fe hfe, hEvFe]⟩
                change (if nm == x then some vr else evalWrelaFieldExpr wEnv (.var x)) = some v
                simp [hNe, hv']
          have hAccIds' : ∀ i (hi : i < (defsAcc ++ [(nextId, fr)]).length), (defsAcc ++ [(nextId, fr)])[i].1 = i := by
            intro i hi
            by_cases hLt : i < defsAcc.length
            · rw [List.getElem_append_left hLt]; exact hAccIds i hLt
            · have hiEq : i = defsAcc.length := by simp at hi; omega
              rw [List.getElem_append_right (by omega)]; simp [hiEq, hAccLen]
          have hAccTop' : TopOrdered (defsAcc ++ [(nextId, fr)]) := by
            constructor
            · rw [List.map_append, List.nodup_append]
              refine ⟨hAccTop.1, by simp, fun x hx y hy hEq => ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy; subst hEq
              rcases List.mem_map.mp hx with ⟨d, hd, hEqD⟩
              rcases List.getElem_of_mem hd with ⟨j, hj, hGetJ⟩
              have := hAccIds j hj; rw [hGetJ] at this; omega
            · intro i hi id hid
              by_cases hLt : i < defsAcc.length
              · rw [List.getElem_append_left hLt] at hid
                have hTk : (defsAcc ++ [(nextId, fr)]).take i = defsAcc.take i := List.take_append_of_le_length (by omega)
                rw [hTk]; exact hAccTop.2 i hLt id hid
              · have hiEq : i = defsAcc.length := by simp at hi; omega
                rw [List.getElem_append_right (by omega)] at hid
                simp only [show i - defsAcc.length = 0 by omega, List.getElem_cons_zero] at hid
                have hIdLt : id < defsAcc.length := by have := hFrIds id hid; omega
                have hTk : (defsAcc ++ [(nextId, fr)]).take i = defsAcc := by rw [hiEq]; exact List.take_left
                rw [hTk]
                have hMem := List.getElem_mem hIdLt
                exact List.mem_map.mpr ⟨defsAcc[id], hMem, hAccIds id hIdLt⟩
          have hAccSize' : ∀ d ∈ defsAcc ++ [(nextId, fr)], d.2.size ≤ 15 := by
            intro d hd; rcases List.mem_append.mp hd with hd | hd
            · exact hAccSize d hd
            · simp only [List.mem_singleton] at hd; subst hd; exact hFrSz15
          have hFEnvUnit' : ∀ p ∈ ((nm, .lvar nextId) :: fEnv), p.2.size = 1 := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · rfl
            · exact hFEnvUnit p hp'
          have hFEnvIds' : ∀ p ∈ ((nm, .lvar nextId) :: fEnv), ∀ id, p.2.usesVar id = true → id < nextId + 1 := by
            intro p hp id hid; rcases List.mem_cons.mp hp with rfl | hp'
            · simp only [FExpr.usesVar, beq_iff_eq] at hid; omega
            · have := hFEnvIds p hp' id hid; omega
          rcases ih ((nm, vr) :: wEnv) ((nm, .lvar nextId) :: fEnv) (nextId + 1) (defsAcc ++ [(nextId, fr)]) valAcc'
            (by simp at hBound; omega) (by simp [hAccLen]) hAccIds' hAccTop' hAccSize' hFEnvUnit' hFEnvIds' hEnv' hSmall.2 hEval with
            ⟨defs, ret, hLow, hDLen, hDTop, hDSz, hRSz, hRV⟩
          exact ⟨defs, ret, by simp [lowerFieldStmtsAux, hfr, hLow], by simp; omega, hDTop, hDSz, hRSz, hRV⟩
      | tI64 | tI32 | tVec3 | tVec4 | tBool | tStruct _ => simp [evalWrelaFieldStmts] at hEval
    | retExpr val =>
      simp only [evalWrelaFieldStmts] at hEval
      cases hv : evalWrelaFieldExpr wEnv val with
      | none => simp [hv] at hEval
      | some v =>
        simp only [fieldStmtsSmallLocal, Bool.and_eq_true, decide_eq_true_eq] at hSmall
        rcases lowerFieldExpr_complete envBase valAcc wEnv fEnv hEnv val v hv with ⟨fv, hfv, _⟩
        have hFvSz16 : fv.size ≤ 16 := by rw [lowerFieldExpr_size_eq fEnv hFEnvUnit val fv hfv]; exact hSmall.1
        have hFvSz15 : fv.size ≤ 15 := (fLeaves_le_eight_of_size_le_16 fv hFvSz16).2
        have hFvIds : ∀ id, fv.usesVar id = true → id < nextId :=
          lowerFieldExpr_usesVar_lt fEnv nextId hFEnvIds val fv hfv
        have hRetV : ∀ id, fv.usesVar id = true → id ∈ defsAcc.map Prod.fst := fun id hid => by
          have hLt : id < defsAcc.length := by have := hFvIds id hid; omega
          exact List.mem_map.mpr ⟨defsAcc[id], List.getElem_mem hLt, hAccIds id hLt⟩
        exact ⟨defsAcc, fv, by simp [lowerFieldStmtsAux, hfv], by simp [hAccLen], hAccTop, hAccSize, hFvSz15, hRetV⟩
    | regionSt _ _ _ | forRange _ _ _ | uiCommit _ _ => simp [evalWrelaFieldStmts] at hEval

end Wrela.Proof.Epoch2.LowerGpuComplete
