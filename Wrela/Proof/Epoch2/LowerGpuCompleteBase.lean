/-
Epoch 2 Pure-Kernel Completeness Foundation for GPU `FluxV2` Algebraic `field fn` Compilation
(`Wrela.Proof.Epoch2.LowerGpuCompleteBase`).

Proves directly against production `Wrela.Impl.Frontend.LowerV2`:
1. `FExpr.leaves`, `FExpr.suWeight`, Strahler/Kraft inequality `2 ^ suS ≤ suWeight`, and exact
   bounds for `size ≤ 16` (`suS ≤ 4`, `suS ≤ 3` with cached leaf, `inlineMap` size `≤ 127` &
   `suS ≤ 7 / 6 / 5`).
2. `compileNoClobber_complete` and `compileDefsPrefix_complete` with exact word-length bounds.
3. `compileDestructive_of_suS`, `compileDestructive_of_nonUnique`, `compileDestructive_free2_of_dead4_noConst`,
   `compileDestructive_ret_inlineZ_complete`, and `materializeOutside_complete`.
4. Full completeness + `≤ 767` word-length bounds for:
   - ALL `defs.length ≤ 6`
   - ALL `defs.length = 7` with `zDefs.length ≥ 4` (both `mOther ≠ []` and Subcase 7C `mOther = []`).
-/

import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Impl.Frontend.LowerV2
import Wrela.Proof.Epoch2.LowerGpuWords
import Wrela.Proof.Epoch2.LowerGpuField

namespace Wrela.Proof.Epoch2.LowerGpuCompleteBase

open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Frontend.LowerV2
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerGpuField

-- ============================================================================
-- Section 1: Leaves, `suWeight`, Strahler/Kraft Bounds & `inlineMap` Bounds
-- ============================================================================

def fLeaves : FExpr → Nat
  | .lit _ | .param _ | .lvar _ => 1
  | .bin _ a b => fLeaves a + fLeaves b

theorem fLeaves_pos : ∀ e : FExpr, 1 ≤ fLeaves e
  | .lit _ | .param _ | .lvar _ => Nat.le_refl 1
  | .bin _ a b => by simp only [fLeaves]; have := fLeaves_pos a; have := fLeaves_pos b; omega

theorem fSize_add_one_eq_two_leaves : ∀ e : FExpr, e.size + 1 = 2 * fLeaves e
  | .lit _ | .param _ | .lvar _ => rfl
  | .bin _ a b => by
    simp only [FExpr.size, fLeaves]
    have ha := fSize_add_one_eq_two_leaves a
    have hb := fSize_add_one_eq_two_leaves b
    omega

theorem fLeaves_le_eight_of_size_le_16 (e : FExpr) (h : e.size ≤ 16) :
    fLeaves e ≤ 8 ∧ e.size ≤ 15 := by
  have hs := fSize_add_one_eq_two_leaves e
  omega

def fSuWeight (cached : List Nat) : FExpr → Nat
  | .lit _ | .param _ => 2
  | .lvar id => if cached.contains id then 1 else 2
  | .bin _ a b => fSuWeight cached a + fSuWeight cached b

theorem fSuWeight_pos (cached : List Nat) : ∀ e : FExpr, 1 ≤ fSuWeight cached e
  | .lit _ | .param _ => by simp [fSuWeight]
  | .lvar id => by simp only [fSuWeight]; split <;> omega
  | .bin _ a b => by
    simp only [fSuWeight]
    have := fSuWeight_pos cached a; have := fSuWeight_pos cached b; omega

theorem pow_suS_le_fSuWeight (cached : List Nat) :
    ∀ e : FExpr, 1 ≤ e.suS cached → 2 ^ (e.suS cached) ≤ fSuWeight cached e
  | .lit _, _ => by simp [FExpr.suS, fSuWeight]
  | .param _, _ => by simp [FExpr.suS, fSuWeight]
  | .lvar id, h => by
    simp only [FExpr.suS, fSuWeight] at h ⊢
    cases hc : cached.contains id <;> simp_all
  | .bin op a b, h => by
    simp only [FExpr.suS] at h ⊢
    simp only [fSuWeight]
    have haPos := fSuWeight_pos cached a
    have hbPos := fSuWeight_pos cached b
    generalize hsa : a.suS cached = sa at h ⊢
    generalize hsb : b.suS cached = sb at h ⊢
    cases sa with
    | zero =>
      cases sb with
      | zero => simp only []; omega
      | succ sb' =>
        have ihb := pow_suS_le_fSuWeight cached b (by omega)
        rw [hsb] at ihb
        simp only []; omega
    | succ sa' =>
      cases sb with
      | zero =>
        have iha := pow_suS_le_fSuWeight cached a (by omega)
        rw [hsa] at iha
        simp only []; omega
      | succ sb' =>
        have iha := pow_suS_le_fSuWeight cached a (by omega)
        have ihb := pow_suS_le_fSuWeight cached b (by omega)
        rw [hsa] at iha; rw [hsb] at ihb
        simp only []
        by_cases hEq : sa' + 1 = sb' + 1
        · have hE : sa' = sb' := by omega
          subst hE
          have hPow : 2 ^ (sa' + 1 + 1) = 2 ^ (sa' + 1) + 2 ^ (sa' + 1) := by
            rw [Nat.pow_succ]; omega
          simp only [beq_self_eq_true, ↓reduceIte]; omega
        · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
          by_cases hLe : sa' + 1 ≤ sb' + 1
          · rw [Nat.max_eq_right hLe]; omega
          · rw [Nat.max_eq_left (by omega : sb' + 1 ≤ sa' + 1)]; omega

theorem fSuWeight_le_two_leaves (cached : List Nat) :
    ∀ e : FExpr, fSuWeight cached e ≤ 2 * fLeaves e
  | .lit _ | .param _ => by simp [fSuWeight, fLeaves]
  | .lvar id => by simp only [fSuWeight, fLeaves]; split <;> omega
  | .bin _ a b => by
    simp only [fSuWeight, fLeaves]
    have := fSuWeight_le_two_leaves cached a
    have := fSuWeight_le_two_leaves cached b
    omega

theorem fSuWeight_lt_two_leaves_of_hasAnyVar (cached : List Nat) :
    ∀ e : FExpr, e.hasAnyVar cached = true → fSuWeight cached e + 1 ≤ 2 * fLeaves e
  | .lit _, h | .param _, h => by simp [FExpr.hasAnyVar] at h
  | .lvar id, h => by
    simp only [FExpr.hasAnyVar] at h
    simp only [fSuWeight, fLeaves, h, ↓reduceIte]; omega
  | .bin _ a b, h => by
    simp only [FExpr.hasAnyVar, Bool.or_eq_true] at h
    simp only [fSuWeight, fLeaves]
    rcases h with ha | hb
    · have := fSuWeight_lt_two_leaves_of_hasAnyVar cached a ha
      have := fSuWeight_le_two_leaves cached b
      omega
    · have := fSuWeight_le_two_leaves cached a
      have := fSuWeight_lt_two_leaves_of_hasAnyVar cached b hb
      omega

theorem suS_le_four_of_size_le_16 (cached : List Nat) (e : FExpr) (h : e.size ≤ 16) :
    e.suS cached ≤ 4 := by
  by_cases h0 : e.suS cached = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight cached e (by omega)
    have hW := fSuWeight_le_two_leaves cached e
    have hL := (fLeaves_le_eight_of_size_le_16 e h).1
    have hGe : ¬ (5 ≤ e.suS cached) := by
      intro h5
      have h32 : 32 ≤ 2 ^ e.suS cached := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h5
        simpa using this
      omega
    omega

theorem suS_le_three_of_hasAnyVar (cached : List Nat) (e : FExpr)
    (h : e.size ≤ 16) (hAny : e.hasAnyVar cached = true) :
    e.suS cached ≤ 3 := by
  by_cases h0 : e.suS cached = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight cached e (by omega)
    have hW := fSuWeight_lt_two_leaves_of_hasAnyVar cached e hAny
    have hL := (fLeaves_le_eight_of_size_le_16 e h).1
    have hGe : ¬ (4 ≤ e.suS cached) := by
      intro h4
      have h16 : 16 ≤ 2 ^ e.suS cached := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h4
        simpa using this
      omega
    omega

theorem suS_mono (c1 c2 : List Nat) (hSub : ∀ x, c1.contains x = true → c2.contains x = true) :
    ∀ e : FExpr, e.suS c2 ≤ e.suS c1
  | .lit _ | .param _ => Nat.le_refl 1
  | .lvar id => by
    simp only [FExpr.suS]
    cases h1 : c1.contains id
    · cases h2 : c2.contains id <;> simp
    · rw [hSub id h1]; simp
  | .bin _ a b => by
    have iha := suS_mono c1 c2 hSub a
    have ihb := suS_mono c1 c2 hSub b
    simp only [FExpr.suS]
    cases ha2 : a.suS c2 <;> cases hb2 : b.suS c2 <;>
    cases ha1 : a.suS c1 <;> cases hb1 : b.suS c1 <;> simp_all
    all_goals (try split)
    all_goals (try split)
    all_goals omega

theorem suS_eq_zero_iff (cached : List Nat) :
    ∀ e : FExpr, e.suS cached = 0 ↔ ∃ id, e = .lvar id ∧ cached.contains id = true
  | .lit _ | .param _ => by simp [FExpr.suS]
  | .lvar id => by
    simp only [FExpr.suS]
    cases hc : cached.contains id
    · constructor
      · intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rintro ⟨id', hEq, hC⟩; cases hEq; rw [hc] at hC; cases hC
    · constructor
      · intro _; exact ⟨id, rfl, hc⟩
      · intro _; simp only [↓reduceIte]
  | .bin _ a b => by
    simp only [FExpr.suS, reduceCtorEq, false_and, exists_false, iff_false]
    cases ha : a.suS cached <;> cases hb : b.suS cached <;> simp only []
    · decide
    · omega
    · omega
    · split <;> omega

theorem hasAnyVar_iff (cached : List Nat) :
    ∀ e : FExpr, e.hasAnyVar cached = true ↔ ∃ id ∈ cached, e.usesVar id = true
  | .lit _ | .param _ => by simp [FExpr.hasAnyVar, FExpr.usesVar]
  | .lvar id => by
    simp only [FExpr.hasAnyVar, FExpr.usesVar, List.contains_iff_mem]
    constructor
    · intro h; exact ⟨id, h, by simp⟩
    · rintro ⟨x, hx, hEq⟩; have h := beq_iff_eq.mp hEq; subst h; exact hx
  | .bin _ a b => by
    simp only [FExpr.hasAnyVar, FExpr.usesVar, Bool.or_eq_true, hasAnyVar_iff cached a, hasAnyVar_iff cached b]
    constructor
    · rintro (⟨x, hx, ha⟩ | ⟨x, hx, hb⟩)
      · exact ⟨x, hx, Or.inl ha⟩
      · exact ⟨x, hx, Or.inr hb⟩
    · rintro ⟨x, hx, ha | hb⟩
      · exact Or.inl ⟨x, hx, ha⟩
      · exact Or.inr ⟨x, hx, hb⟩

theorem usesVar_inlineMap_iff (zDefs : List (Nat × FExpr))
    (hZNoVar : ∀ z ∈ zDefs, ∀ id, z.2.usesVar id = false) (x : Nat) :
    ∀ e : FExpr, (e.inlineMap zDefs).usesVar x = true ↔
      e.usesVar x = true ∧ (zDefs.find? (fun p => p.1 == x)).isNone = true
  | .lit _ | .param _ => by simp [FExpr.inlineMap, FExpr.usesVar]
  | .lvar id => by
    simp only [FExpr.inlineMap, FExpr.usesVar]
    cases hf : zDefs.find? (fun p => p.1 == id) with
    | none =>
      simp only [FExpr.usesVar]
      constructor
      · intro hEq; have h := beq_iff_eq.mp hEq; subst h; simp [hf]
      · rintro ⟨hEq, _⟩; exact hEq
    | some z =>
      have hMem := List.mem_of_find?_eq_some hf
      have hIdEq : z.1 = id := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × FExpr => p.1 == id) hf)
      simp only [hZNoVar z hMem x, Bool.false_eq_true, false_iff, not_and]
      intro hEq; have h := beq_iff_eq.mp hEq; subst h; simp [hf]
  | .bin _ a b => by
    simp only [FExpr.inlineMap, FExpr.usesVar, Bool.or_eq_true,
      usesVar_inlineMap_iff zDefs hZNoVar x a, usesVar_inlineMap_iff zDefs hZNoVar x b]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

theorem inlineMap_size_le (zDefs : List (Nat × FExpr))
    (hZSize : ∀ z ∈ zDefs, z.2.size ≤ 15) :
    ∀ e : FExpr, (e.inlineMap zDefs).size + 1 ≤ 16 * fLeaves e
  | .lit _ | .param _ => by simp [FExpr.inlineMap, FExpr.size, fLeaves]
  | .lvar id => by
    simp only [FExpr.inlineMap, fLeaves]
    cases hf : zDefs.find? (fun p => p.1 == id) with
    | none => simp [FExpr.size]
    | some z =>
      dsimp only
      have := hZSize z (List.mem_of_find?_eq_some hf)
      omega
  | .bin _ a b => by
    simp only [FExpr.inlineMap, FExpr.size, fLeaves]
    have ha := inlineMap_size_le zDefs hZSize a
    have hb := inlineMap_size_le zDefs hZSize b
    omega

def fZLeafCount (zIds : List Nat) : FExpr → Nat
  | .lit _ | .param _ => 0
  | .lvar id => if zIds.contains id then 1 else 0
  | .bin _ a b => fZLeafCount zIds a + fZLeafCount zIds b

theorem fZLeafCount_le_leaves (zIds : List Nat) :
    ∀ e : FExpr, fZLeafCount zIds e ≤ fLeaves e
  | .lit _ | .param _ => by simp [fZLeafCount, fLeaves]
  | .lvar id => by simp only [fZLeafCount, fLeaves]; split <;> omega
  | .bin _ a b => by
    simp only [fZLeafCount, fLeaves]
    have := fZLeafCount_le_leaves zIds a; have := fZLeafCount_le_leaves zIds b; omega

theorem inlineMap_fSuWeight_le (zDefs : List (Nat × FExpr)) (cached : List Nat)
    (hZSize : ∀ z ∈ zDefs, z.2.size ≤ 16) :
    ∀ e : FExpr,
      fSuWeight cached (e.inlineMap zDefs) ≤
        14 * fZLeafCount (zDefs.map Prod.fst) e + 2 * fLeaves e
  | .lit _ | .param _ => by simp [FExpr.inlineMap, fSuWeight, fZLeafCount, fLeaves]
  | .lvar id => by
    simp only [FExpr.inlineMap, fZLeafCount, fLeaves]
    cases hf : zDefs.find? (fun p => p.1 == id) with
    | none =>
      simp only [fSuWeight]; split <;> split <;> omega
    | some z =>
      have hMem := List.mem_of_find?_eq_some hf
      have hIdEq : z.1 = id := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × FExpr => p.1 == id) hf)
      have hInZ : (zDefs.map Prod.fst).contains id = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨z, hMem, hIdEq⟩)
      have hW := fSuWeight_le_two_leaves cached z.2
      have hL := (fLeaves_le_eight_of_size_le_16 z.2 (hZSize z hMem)).1
      simp only [hInZ, ↓reduceIte]; omega
  | .bin _ a b => by
    simp only [FExpr.inlineMap, fSuWeight, fZLeafCount, fLeaves]
    have ha := inlineMap_fSuWeight_le zDefs cached hZSize a
    have hb := inlineMap_fSuWeight_le zDefs cached hZSize b
    omega

theorem inlineMap_suS_le_seven (zDefs : List (Nat × FExpr)) (cached : List Nat) (e : FExpr)
    (hZSize : ∀ z ∈ zDefs, z.2.size ≤ 16) (heSize : e.size ≤ 16) :
    (e.inlineMap zDefs).suS cached ≤ 7 := by
  by_cases h0 : (e.inlineMap zDefs).suS cached = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight cached (e.inlineMap zDefs) (by omega)
    have hW := inlineMap_fSuWeight_le zDefs cached hZSize e
    have hZLe := fZLeafCount_le_leaves (zDefs.map Prod.fst) e
    have hL := (fLeaves_le_eight_of_size_le_16 e heSize).1
    have hGe : ¬ (8 ≤ (e.inlineMap zDefs).suS cached) := by
      intro h8
      have h256 : 256 ≤ 2 ^ (e.inlineMap zDefs).suS cached := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h8
        simpa using this
      omega
    omega

theorem inlineMap_suS_le_six_of_zLeaves_le_seven (zDefs : List (Nat × FExpr)) (cached : List Nat) (e : FExpr)
    (hZSize : ∀ z ∈ zDefs, z.2.size ≤ 16) (heSize : e.size ≤ 16)
    (hZ7 : fZLeafCount (zDefs.map Prod.fst) e ≤ 7) :
    (e.inlineMap zDefs).suS cached ≤ 6 := by
  by_cases h0 : (e.inlineMap zDefs).suS cached = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight cached (e.inlineMap zDefs) (by omega)
    have hW := inlineMap_fSuWeight_le zDefs cached hZSize e
    have hL := (fLeaves_le_eight_of_size_le_16 e heSize).1
    have hGe : ¬ (7 ≤ (e.inlineMap zDefs).suS cached) := by
      intro h7
      have h128 : 128 ≤ 2 ^ (e.inlineMap zDefs).suS cached := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h7
        simpa using this
      omega
    omega

theorem inlineMap_suS_le_five_of_zLeaves_le_three (zDefs : List (Nat × FExpr)) (cached : List Nat) (e : FExpr)
    (hZSize : ∀ z ∈ zDefs, z.2.size ≤ 16) (heSize : e.size ≤ 16)
    (hZ3 : fZLeafCount (zDefs.map Prod.fst) e ≤ 3) :
    (e.inlineMap zDefs).suS cached ≤ 5 := by
  by_cases h0 : (e.inlineMap zDefs).suS cached = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight cached (e.inlineMap zDefs) (by omega)
    have hW := inlineMap_fSuWeight_le zDefs cached hZSize e
    have hL := (fLeaves_le_eight_of_size_le_16 e heSize).1
    have hGe : ¬ (6 ≤ (e.inlineMap zDefs).suS cached) := by
      intro h6
      have h64 : 64 ≤ 2 ^ (e.inlineMap zDefs).suS cached := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h6
        simpa using this
      omega
    omega

theorem fZLeafCount_eq_eight_no_other_var (zIds otherIds : List Nat) (e : FExpr)
    (hDisj : ∀ x, zIds.contains x = true → otherIds.contains x = false)
    (hL : fLeaves e ≤ 8) (hZ8 : fZLeafCount zIds e = 8) :
    e.hasAnyVar otherIds = false := by
  have hGen : ∀ t : FExpr, fZLeafCount zIds t = fLeaves t → t.hasAnyVar otherIds = false := by
    intro t
    induction t with
    | lit _ | param _ => intro h; simp [fZLeafCount, fLeaves] at h
    | lvar id =>
      intro h; simp only [fZLeafCount, fLeaves] at h
      cases hz : zIds.contains id
      · rw [hz] at h; simp at h
      · simp only [FExpr.hasAnyVar]; exact hDisj id hz
    | bin _ a b iha ihb =>
      intro h; simp only [fZLeafCount, fLeaves] at h
      have haLe := fZLeafCount_le_leaves zIds a
      have hbLe := fZLeafCount_le_leaves zIds b
      simp only [FExpr.hasAnyVar, Bool.or_eq_false_iff]
      exact ⟨iha (by omega), ihb (by omega)⟩
  have hLe := fZLeafCount_le_leaves zIds e
  exact hGen e (by omega)

-- ============================================================================
-- Section 2: `compileNoClobber_complete`, `compileDefsPrefix_complete`, `materializeOutside_complete`
-- ============================================================================

theorem lookupReg_isSome_of_mem (live : List (Nat × Nat)) (id : Nat)
    (hMem : id ∈ live.map Prod.fst) :
    ∃ r, lookupReg live id = some r := by
  induction live with
  | nil => simp at hMem
  | cons p rest ih =>
    simp only [lookupReg, List.find?_cons]
    by_cases hEq : (p.1 == id) = true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq
      simp only [hEq]
      simp only [List.map_cons, List.mem_cons] at hMem
      rcases hMem with rfl | hR
      · simp at hEq
      · exact ih hR

theorem compileNoClobber_complete (live : List (Nat × Nat)) (free : List Nat) (e : FExpr)
    (hVars : ∀ id, e.usesVar id = true → id ∈ live.map Prod.fst)
    (hSu : e.suS (live.map Prod.fst) ≤ free.length) :
    ∃ r w, compileNoClobber live free e = some (r, w) ∧ w.length ≤ e.size := by
  induction e generalizing free with
  | lvar id =>
    have hIn := hVars id (by simp [FExpr.usesVar])
    rcases lookupReg_isSome_of_mem live id hIn with ⟨r, hr⟩
    exact ⟨r, [], by simp [compileNoClobber, hr], by simp [FExpr.size]⟩
  | lit c =>
    cases free with
    | nil => simp [FExpr.suS] at hSu
    | cons dst rest => exact ⟨dst, [mkConst4 dst c], rfl, by simp [FExpr.size]⟩
  | param i =>
    cases free with
    | nil => simp [FExpr.suS] at hSu
    | cons dst rest => exact ⟨dst, [mkEnv4 dst i], rfl, by simp [FExpr.size]⟩
  | bin op a b iha ihb =>
    have hPos : 1 ≤ (FExpr.bin op a b).suS (live.map Prod.fst) := by
      have hNe : (FExpr.bin op a b).suS (live.map Prod.fst) ≠ 0 := fun h0 => by
        rcases (suS_eq_zero_iff (live.map Prod.fst) (.bin op a b)).mp h0 with ⟨_, h, _⟩; cases h
      omega
    cases free with
    | nil => simp at hSu; omega
    | cons dst restFree =>
      have hVa : ∀ id, a.usesVar id = true → id ∈ live.map Prod.fst :=
        fun id hid => hVars id (by simp [FExpr.usesVar, hid])
      have hVb : ∀ id, b.usesVar id = true → id ∈ live.map Prod.fst :=
        fun id hid => hVars id (by simp [FExpr.usesVar, hid])
      unfold compileNoClobber; dsimp only
      have hLvarOther : ∀ (ia : Nat) (b' : FExpr),
          (∀ id, b'.usesVar id = true → id ∈ live.map Prod.fst) →
          (∀ free, (∀ id, b'.usesVar id = true → id ∈ live.map Prod.fst) → b'.suS (live.map Prod.fst) ≤ free.length →
            ∃ r w, compileNoClobber live free b' = some (r, w) ∧ w.length ≤ b'.size) →
          ia ∈ live.map Prod.fst →
          (FExpr.bin op (.lvar ia) b').suS (live.map Prod.fst) ≤ (dst :: restFree).length →
          ∃ r w, (match lookupReg live ia, compileNoClobber live (dst :: restFree) b' with
            | some ra, some (rb, wb) => some (dst, wb ++ [mkBin4 op dst ra rb])
            | _, _ => none) = some (r, w) ∧ w.length ≤ (FExpr.bin op (.lvar ia) b').size := by
        intro ia b' hVb' ihb' hInA' hSu'
        rcases lookupReg_isSome_of_mem live ia hInA' with ⟨ra, hra⟩
        have hInA : (live.map Prod.fst).contains ia = true := List.contains_iff_mem.mpr hInA'
        have hSuB : b'.suS (live.map Prod.fst) ≤ (dst :: restFree).length := by
          simp only [FExpr.suS, hInA, ↓reduceIte] at hSu'
          cases hB0 : b'.suS (live.map Prod.fst) <;> simp [hB0] at hSu' ⊢ <;> omega
        rcases ihb' (dst :: restFree) hVb' hSuB with ⟨rb, wb, hcb, hwb⟩
        exact ⟨dst, wb ++ [mkBin4 op dst ra rb], by simp [hra, hcb], by simp [FExpr.size]; omega⟩
      have hOtherLvar : ∀ (a' : FExpr) (ib : Nat),
          (∀ id, a'.usesVar id = true → id ∈ live.map Prod.fst) →
          (∀ free, (∀ id, a'.usesVar id = true → id ∈ live.map Prod.fst) → a'.suS (live.map Prod.fst) ≤ free.length →
            ∃ r w, compileNoClobber live free a' = some (r, w) ∧ w.length ≤ a'.size) →
          ib ∈ live.map Prod.fst →
          (FExpr.bin op a' (.lvar ib)).suS (live.map Prod.fst) ≤ (dst :: restFree).length →
          ∃ r w, (match lookupReg live ib, compileNoClobber live (dst :: restFree) a' with
            | some rb, some (ra, wa) => some (dst, wa ++ [mkBin4 op dst ra rb])
            | _, _ => none) = some (r, w) ∧ w.length ≤ (FExpr.bin op a' (.lvar ib)).size := by
        intro a' ib hVa' iha' hInB' hSu'
        rcases lookupReg_isSome_of_mem live ib hInB' with ⟨rb, hrb⟩
        have hInB : (live.map Prod.fst).contains ib = true := List.contains_iff_mem.mpr hInB'
        have hSuA : a'.suS (live.map Prod.fst) ≤ (dst :: restFree).length := by
          simp only [FExpr.suS, hInB, ↓reduceIte] at hSu'
          cases hA0 : a'.suS (live.map Prod.fst) <;> simp [hA0] at hSu' ⊢ <;> omega
        rcases iha' (dst :: restFree) hVa' hSuA with ⟨ra, wa, hca, hwa⟩
        exact ⟨dst, wa ++ [mkBin4 op dst ra rb], by simp [hrb, hca], by simp [FExpr.size]; omega⟩
      have hBothOther : ∀ (a' b' : FExpr),
          (∀ id, a' ≠ .lvar id) → (∀ id, b' ≠ .lvar id) →
          (∀ id, a'.usesVar id = true → id ∈ live.map Prod.fst) →
          (∀ id, b'.usesVar id = true → id ∈ live.map Prod.fst) →
          (∀ free, (∀ id, a'.usesVar id = true → id ∈ live.map Prod.fst) → a'.suS (live.map Prod.fst) ≤ free.length →
            ∃ r w, compileNoClobber live free a' = some (r, w) ∧ w.length ≤ a'.size) →
          (∀ free, (∀ id, b'.usesVar id = true → id ∈ live.map Prod.fst) → b'.suS (live.map Prod.fst) ≤ free.length →
            ∃ r w, compileNoClobber live free b' = some (r, w) ∧ w.length ≤ b'.size) →
          (FExpr.bin op a' b').suS (live.map Prod.fst) ≤ (dst :: restFree).length →
          ∃ r w, (if a'.suS (live.map Prod.fst) ≥ b'.suS (live.map Prod.fst) then
            match compileNoClobber live (dst :: restFree) a' with
            | none => none
            | some (ra, wa) =>
              match compileNoClobber live restFree b' with
              | none => none
              | some (rb, wb) => some (dst, wa ++ wb ++ [mkBin4 op dst ra rb])
          else
            match compileNoClobber live (dst :: restFree) b' with
            | none => none
            | some (rb, wb) =>
              match compileNoClobber live restFree a' with
              | none => none
              | some (ra, wa) => some (dst, wb ++ wa ++ [mkBin4 op dst ra rb])) = some (r, w) ∧
            w.length ≤ (FExpr.bin op a' b').size := by
        intro a' b' hANL hBNL hVa' hVb' iha' ihb' hSu'
        have hAPos : 1 ≤ a'.suS (live.map Prod.fst) := by
          have : a'.suS (live.map Prod.fst) ≠ 0 := fun h0 => by
            rcases (suS_eq_zero_iff (live.map Prod.fst) a').mp h0 with ⟨id, h, _⟩; exact hANL id h
          omega
        have hBPos : 1 ≤ b'.suS (live.map Prod.fst) := by
          have : b'.suS (live.map Prod.fst) ≠ 0 := fun h0 => by
            rcases (suS_eq_zero_iff (live.map Prod.fst) b').mp h0 with ⟨id, h, _⟩; exact hBNL id h
          omega
        have hSuBin :
            (if a'.suS (live.map Prod.fst) == b'.suS (live.map Prod.fst) then
              a'.suS (live.map Prod.fst) + 1
            else max (a'.suS (live.map Prod.fst)) (b'.suS (live.map Prod.fst))) ≤
              (dst :: restFree).length := by
          simp only [FExpr.suS] at hSu'
          cases hA : a'.suS (live.map Prod.fst) with
          | zero => omega
          | succ sa' =>
            cases hB : b'.suS (live.map Prod.fst) with
            | zero => omega
            | succ sb' => simp only [hA, hB] at hSu'; exact hSu'
        by_cases hGe : a'.suS (live.map Prod.fst) ≥ b'.suS (live.map Prod.fst)
        · simp only [hGe, ↓reduceIte]
          have hSuA : a'.suS (live.map Prod.fst) ≤ (dst :: restFree).length := by
            split at hSuBin <;> omega
          have hSuB : b'.suS (live.map Prod.fst) ≤ restFree.length := by
            simp only [List.length_cons] at hSuBin
            by_cases hEq : a'.suS (live.map Prod.fst) = b'.suS (live.map Prod.fst)
            · simp [hEq] at hSuBin; omega
            · have : (a'.suS (live.map Prod.fst) == b'.suS (live.map Prod.fst)) = false := beq_false_of_ne hEq
              simp [this] at hSuBin; omega
          rcases iha' (dst :: restFree) hVa' hSuA with ⟨ra, wa, hca, hwa⟩
          rcases ihb' restFree hVb' hSuB with ⟨rb, wb, hcb, hwb⟩
          exact ⟨dst, wa ++ wb ++ [mkBin4 op dst ra rb], by simp [hca, hcb], by simp [FExpr.size]; omega⟩
        · simp only [hGe, ↓reduceIte]
          have hNe : a'.suS (live.map Prod.fst) ≠ b'.suS (live.map Prod.fst) := by omega
          have hBeqF : (a'.suS (live.map Prod.fst) == b'.suS (live.map Prod.fst)) = false := beq_false_of_ne hNe
          simp only [hBeqF, Bool.false_eq_true, ↓reduceIte] at hSuBin
          have hSuB : b'.suS (live.map Prod.fst) ≤ (dst :: restFree).length := by omega
          have hSuA : a'.suS (live.map Prod.fst) ≤ restFree.length := by
            simp only [List.length_cons] at hSuBin; omega
          rcases ihb' (dst :: restFree) hVb' hSuB with ⟨rb, wb, hcb, hwb⟩
          rcases iha' restFree hVa' hSuA with ⟨ra, wa, hca, hwa⟩
          exact ⟨dst, wb ++ wa ++ [mkBin4 op dst ra rb], by simp [hcb, hca], by simp [FExpr.size]; omega⟩
      cases a with
      | lvar ia =>
        cases b with
        | lvar ib =>
          rcases lookupReg_isSome_of_mem live ia (hVa ia (by simp [FExpr.usesVar])) with ⟨ra, hra⟩
          rcases lookupReg_isSome_of_mem live ib (hVb ib (by simp [FExpr.usesVar])) with ⟨rb, hrb⟩
          exact ⟨dst, [mkBin4 op dst ra rb], by simp [hra, hrb], by simp [FExpr.size]⟩
        | lit _ | param _ | bin _ _ _ =>
          exact hLvarOther ia _ hVb ihb (hVa ia (by simp [FExpr.usesVar])) hSu
      | lit _ | param _ | bin _ _ _ =>
        cases b with
        | lvar ib =>
          exact hOtherLvar _ ib hVa iha (hVb ib (by simp [FExpr.usesVar])) hSu
        | lit _ | param _ | bin _ _ _ =>
          exact hBothOther _ _ (by intro _ h; cases h) (by intro _ h; cases h) hVa hVb iha ihb hSu

theorem compileNoClobber_len_le_size (live : List (Nat × Nat)) (free : List Nat) (e : FExpr)
    (r : Nat) (w : List (BitVec 32))
    (hNC : compileNoClobber live free e = some (r, w)) :
    w.length ≤ e.size ∧
      (r ∈ free ∨ (w = [] ∧ ∃ p ∈ live, e.usesVar p.1 = true ∧ p.2 = r)) := by
  induction e generalizing free r w with
  | lit c =>
    cases free with
    | nil => simp [compileNoClobber] at hNC
    | cons dst _ =>
      simp only [compileNoClobber, Option.some.injEq, Prod.mk.injEq] at hNC
      rcases hNC with ⟨rfl, rfl⟩
      exact ⟨by simp [FExpr.size], Or.inl (List.mem_cons_self ..)⟩
  | param i =>
    cases free with
    | nil => simp [compileNoClobber] at hNC
    | cons dst _ =>
      simp only [compileNoClobber, Option.some.injEq, Prod.mk.injEq] at hNC
      rcases hNC with ⟨rfl, rfl⟩
      exact ⟨by simp [FExpr.size], Or.inl (List.mem_cons_self ..)⟩
  | lvar id =>
    simp only [compileNoClobber, lookupReg, Option.map_eq_some_iff] at hNC
    rcases hNC with ⟨r', ⟨p, hp, rfl⟩, hEq⟩
    simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    exact ⟨by simp [FExpr.size], Or.inr ⟨rfl, p, List.mem_of_find?_eq_some hp,
      by simp [FExpr.usesVar, beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == id) hp)], rfl⟩⟩
  | bin op a b iha ihb =>
    cases free with
    | nil => simp [compileNoClobber] at hNC
    | cons dst restFree =>
      unfold compileNoClobber at hNC; dsimp only at hNC
      have hBothLen : ∀ (a' b' : FExpr),
          (∀ free r w, compileNoClobber live free a' = some (r, w) → w.length ≤ a'.size ∧
            (r ∈ free ∨ (w = [] ∧ ∃ p ∈ live, a'.usesVar p.1 = true ∧ p.2 = r))) →
          (∀ free r w, compileNoClobber live free b' = some (r, w) → w.length ≤ b'.size ∧
            (r ∈ free ∨ (w = [] ∧ ∃ p ∈ live, b'.usesVar p.1 = true ∧ p.2 = r))) →
          (if a'.suS (live.map Prod.fst) ≥ b'.suS (live.map Prod.fst) then
            match compileNoClobber live (dst :: restFree) a' with
            | none => none
            | some (ra, wa) =>
              match compileNoClobber live restFree b' with
              | none => none
              | some (rb, wb) => some (dst, wa ++ wb ++ [mkBin4 op dst ra rb])
          else
            match compileNoClobber live (dst :: restFree) b' with
            | none => none
            | some (rb, wb) =>
              match compileNoClobber live restFree a' with
              | none => none
              | some (ra, wa) => some (dst, wb ++ wa ++ [mkBin4 op dst ra rb])) = some (r, w) →
          w.length ≤ (FExpr.bin op a' b').size ∧
            (r ∈ dst :: restFree ∨ (w = [] ∧ ∃ p ∈ live, (FExpr.bin op a' b').usesVar p.1 = true ∧ p.2 = r)) := by
        intro a' b' iha' ihb' h
        split at h
        · cases h1 : compileNoClobber live (dst :: restFree) a' with
          | none => rw [h1] at h; cases h
          | some p1 =>
            rcases p1 with ⟨ra, wa⟩; rw [h1] at h; dsimp only at h
            cases h2 : compileNoClobber live restFree b' with
            | none => rw [h2] at h; cases h
            | some p2 =>
              rcases p2 with ⟨rb, wb⟩; rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have ha := (iha' _ _ _ h1).1; have hb := (ihb' _ _ _ h2).1
              exact ⟨by simp [FExpr.size]; omega, Or.inl (List.mem_cons_self ..)⟩
        · cases h1 : compileNoClobber live (dst :: restFree) b' with
          | none => rw [h1] at h; cases h
          | some p1 =>
            rcases p1 with ⟨rb, wb⟩; rw [h1] at h; dsimp only at h
            cases h2 : compileNoClobber live restFree a' with
            | none => rw [h2] at h; cases h
            | some p2 =>
              rcases p2 with ⟨ra, wa⟩; rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hb := (ihb' _ _ _ h1).1; have ha := (iha' _ _ _ h2).1
              exact ⟨by simp [FExpr.size]; omega, Or.inl (List.mem_cons_self ..)⟩
      cases a with
      | lvar ia =>
        cases b with
        | lvar ib =>
          dsimp only at hNC
          cases h1 : lookupReg live ia <;> cases h2 : lookupReg live ib
          · rw [h1, h2] at hNC; cases hNC
          · rw [h1, h2] at hNC; cases hNC
          · rw [h1, h2] at hNC; cases hNC
          · rw [h1, h2] at hNC; simp only [Option.some.injEq, Prod.mk.injEq] at hNC
            rcases hNC with ⟨rfl, rfl⟩
            exact ⟨by simp [FExpr.size], Or.inl (List.mem_cons_self ..)⟩
        | lit _ | param _ | bin _ _ _ =>
          dsimp only at hNC
          cases h1 : lookupReg live ia with
          | none => rw [h1] at hNC; cases hNC
          | some ra =>
            rw [h1] at hNC
            cases h2 : compileNoClobber live (dst :: restFree) _ with
            | none => rw [h2] at hNC; cases hNC
            | some p2 =>
              rcases p2 with ⟨rb, wb⟩; rw [h2] at hNC
              simp only [Option.some.injEq, Prod.mk.injEq] at hNC; rcases hNC with ⟨rfl, rfl⟩
              have hb := (ihb _ _ _ h2).1
              exact ⟨by simp only [List.length_append, List.length_singleton, FExpr.size] at hb ⊢; omega, Or.inl (List.mem_cons_self ..)⟩
      | lit _ | param _ | bin _ _ _ =>
        cases b with
        | lvar ib =>
          dsimp only at hNC
          cases h1 : lookupReg live ib with
          | none => rw [h1] at hNC; cases hNC
          | some rb =>
            rw [h1] at hNC
            cases h2 : compileNoClobber live (dst :: restFree) _ with
            | none => rw [h2] at hNC; cases hNC
            | some p2 =>
              rcases p2 with ⟨ra, wa⟩; rw [h2] at hNC
              simp only [Option.some.injEq, Prod.mk.injEq] at hNC; rcases hNC with ⟨rfl, rfl⟩
              have ha := (iha _ _ _ h2).1
              exact ⟨by simp only [List.length_append, List.length_singleton, FExpr.size] at ha ⊢; omega, Or.inl (List.mem_cons_self ..)⟩
        | lit _ | param _ | bin _ _ _ =>
          dsimp only at hNC
          exact hBothLen _ _ iha ihb hNC

private theorem length_filter_bne_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) (hNodup : xs.Nodup) (hMem : x ∈ xs) :
    (xs.filter (· != x)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hNotIn, hTlNodup⟩
    rcases List.mem_cons.mp hMem with rfl | hInTl
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hAll : tl.filter (· != x) = tl := List.filter_eq_self.mpr fun y hy => by
        simp only [bne_iff_ne]; intro he; subst he; exact hNotIn hy
      rw [hAll]
    · have hNe : (hd != x) = true := bne_iff_ne.mpr (fun he => hNotIn (he ▸ hInTl))
      simp only [List.filter_cons, hNe, ↓reduceIte, List.length_cons]
      have := ih hTlNodup hInTl; omega

theorem compileDefsPrefix_complete
    (ds : List (Nat × FExpr)) (live : List (Nat × Nat)) (avail : List Nat)
    (hAvailNodup : avail.Nodup) (hLen : ds.length ≤ avail.length)
    (hStep : ∀ i (hi : i < ds.length),
      let prev := (ds.take i).map Prod.fst ++ live.map Prod.fst
      (∀ id, ds[i].2.usesVar id = true → id ∈ prev) ∧
      ds[i].2.suS prev ≤ avail.length - i) :
    ∃ liveF availF ws,
      compileDefsPrefix live avail ds = some (liveF, availF, ws) ∧
      liveF.length = live.length + ds.length ∧
      availF.length = avail.length - ds.length ∧
      (∀ id, id ∈ liveF.map Prod.fst ↔ id ∈ ds.map Prod.fst ∨ id ∈ live.map Prod.fst) ∧
      ws.length ≤ (ds.map (fun d => d.2.size)).sum := by
  induction ds generalizing live avail with
  | nil =>
    exact ⟨live, avail, [], rfl, by simp, by simp, (fun _ => by simp), by simp⟩
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp at hLen
    | cons dst restAvail =>
      have h0 := hStep 0 (by simp)
      simp only [List.take_zero, List.map_nil, List.nil_append, List.getElem_cons_zero, Nat.sub_zero] at h0
      rcases compileNoClobber_complete live (dst :: restAvail) rhs h0.1 h0.2 with ⟨r, w1, hNC, hw1⟩
      have hRDefIn : (if w1.isEmpty then dst else r) ∈ dst :: restAvail := by
        split
        · exact List.mem_cons_self ..
        · rename_i hNe
          rcases (compileNoClobber_len_le_size live (dst :: restAvail) rhs r w1 hNC).2 with hIn | ⟨hNil, _⟩
          · exact hIn
          · subst hNil; simp at hNe
      let rDef := if w1.isEmpty then dst else r
      let wDef := if w1.isEmpty then [mkBin4 .min dst r r] else w1
      let live' := (id, rDef) :: live
      let avail' := (dst :: restAvail).filter (· != rDef)
      have hAvail'Len : avail'.length = restAvail.length := by
        have := length_filter_bne_of_nodup (dst :: restAvail) rDef hAvailNodup hRDefIn
        simp only [List.length_cons] at this
        dsimp only [avail']; omega
      have hStepRest : ∀ i (hi : i < rest.length),
          let prev := (rest.take i).map Prod.fst ++ live'.map Prod.fst
          (∀ x, rest[i].2.usesVar x = true → x ∈ prev) ∧
          rest[i].2.suS prev ≤ avail'.length - i := by
        intro i hi
        have hS := hStep (i + 1) (by simp; omega)
        simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.getElem_cons_succ, List.length_cons] at hS
        have hSub : ∀ x, (id :: ((rest.take i).map Prod.fst ++ live.map Prod.fst)).contains x = true →
            ((rest.take i).map Prod.fst ++ live'.map Prod.fst).contains x = true := by
          intro x hx
          simp only [List.contains_iff_mem, List.mem_cons, List.mem_append, live', List.map_cons] at hx ⊢
          rcases hx with rfl | h1 | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        refine ⟨fun x hx => ?_, ?_⟩
        · have hm := hS.1 x hx
          exact List.contains_iff_mem.mp (hSub x (List.contains_iff_mem.mpr hm))
        · have hMono := suS_mono _ _ hSub rest[i].2
          omega
      rcases ih live' avail' (nodup_filter _ hAvailNodup) (by simp at hLen; omega) hStepRest with
        ⟨liveF, availF, wRest, hRest, hLFLen, hAFLen, hMemF, hWRest⟩
      have hWDefLen : wDef.length ≤ rhs.size := by
        dsimp only [wDef]; split
        · have := fSize_add_one_eq_two_leaves rhs; have := fLeaves_pos rhs; simp; omega
        · exact hw1
      refine ⟨liveF, availF, wDef ++ wRest, ?_, by simp [live'] at hLFLen ⊢; omega,
        by simp at hAFLen ⊢; omega, ?_, by simp; omega⟩
      · simp only [compileDefsPrefix, hNC]
        cases hEmp : w1.isEmpty <;> (dsimp only [rDef, wDef, live', avail'] at hRest ⊢; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRest ⊢; rw [hRest])
      · intro x; rw [hMemF]; simp only [live', List.map_cons, List.mem_cons]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem materializeOutside_complete (keep : List (Nat × Nat)) (r0 : Nat) (w0 : List (BitVec 32))
    (hLt8 : keep.length < 8) :
    ∃ r1 w1, materializeOutside keep r0 w0 = some (r1, w1) ∧ w1.length ≤ w0.length + 1 := by
  unfold materializeOutside
  by_cases hAny : keep.any (fun p => p.2 == r0) = true
  · simp only [hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNonEmpty : ([0, 1, 2, 3, 4, 5, 6, 7].filter (fun r => !keep.any (fun p => p.2 == r))) ≠ [] := by
      intro hNil
      have hAllIn : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 7], r ∈ keep.map Prod.snd := by
        intro r hr
        have hFalse : (!keep.any (fun p => p.2 == r)) = false := by
          have := List.filter_eq_nil_iff.mp hNil r hr
          cases hb : !keep.any (fun p => p.2 == r)
          · rfl
          · exact absurd hb this
        simp only [Bool.not_eq_false'] at hFalse
        rcases List.any_eq_true.mp hFalse with ⟨p, hp, hEq⟩
        exact List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hEq⟩
      have hSubLen : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a; induction a with
        | nil => intro _ _ _; simp
        | cons x xs ih =>
          intro b hNd hSub
          rcases List.nodup_cons.mp hNd with ⟨hxNot, hXsNd⟩
          have hxIn : x ∈ b := hSub x (List.mem_cons_self ..)
          have hSub' : ∀ y ∈ xs, y ∈ b.erase x := fun y hy =>
            (List.mem_erase_of_ne (fun he => by subst he; exact hxNot hy)).mpr (hSub y (List.mem_cons_of_mem _ hy))
          have hEraseLen : (b.erase x).length + 1 = b.length := by
            rw [List.length_erase_of_mem hxIn]; have : 0 < b.length := List.length_pos_of_mem hxIn; omega
          have := ih (b.erase x) hXsNd hSub'
          simp only [List.length_cons]; omega
      have h8 := hSubLen [0, 1, 2, 3, 4, 5, 6, 7] (keep.map Prod.snd) allRegs_nodup hAllIn
      simp at h8; omega
    cases hFilt : [0, 1, 2, 3, 4, 5, 6, 7].filter (fun r => !keep.any (fun p => p.2 == r)) with
    | nil => exact absurd hFilt hNonEmpty
    | cons dst _ => exact ⟨dst, w0 ++ [mkBin4 .min dst r0 r0], rfl, by simp⟩
  · simp only [Bool.not_eq_true] at hAny
    exact ⟨r0, w0, by simp [hAny], by omega⟩

-- ============================================================================
-- Section 3: `compileDestructive` Completeness (`suS` & `nonUnique` & Special Cases)
-- ============================================================================

theorem compileDestructive_of_suS (keep dead : List (Nat × Nat)) (free : List Nat) (e : FExpr)
    (hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst)
    (hSu : e.suS ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst) ≤
      (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  have hVars' : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst := by
    intro id hid
    rcases List.mem_map.mp (hVars id hid) with ⟨p, hp, rfl⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩
    · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, hid⟩), rfl⟩
  rcases compileNoClobber_complete _ _ e hVars' hSu with ⟨r, w, hNC, hw⟩
  exact ⟨r, w, by unfold compileDestructive; dsimp only; rw [hNC], hw⟩

theorem length_filter_plus_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      have := length_filter_plus_not p xs <;> omega

theorem countVar_pos_iff (id : Nat) :
    ∀ e : FExpr, 0 < e.countVar id ↔ e.usesVar id = true
  | .lit _ | .param _ => by simp [FExpr.countVar, FExpr.usesVar]
  | .lvar x => by simp only [FExpr.countVar, FExpr.usesVar]; cases x == id <;> simp
  | .bin _ a b => by
    simp only [FExpr.countVar, FExpr.usesVar, Bool.or_eq_true, ← countVar_pos_iff id a, ← countVar_pos_iff id b]; omega

theorem countVar_eq_zero_iff (id : Nat) (e : FExpr) :
    e.countVar id = 0 ↔ e.usesVar id = false := by
  have h := countVar_pos_iff id e
  cases hu : e.usesVar id <;> simp [hu] at h ⊢ <;> omega

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat (x : Nat) : ∀ xs : List Nat, x ∈ dedupNat xs ↔ x ∈ xs
  | [] => by simp [dedupNat]
  | y :: ys => by
    simp only [dedupNat]
    by_cases hc : ys.contains y = true
    · simp only [hc, ↓reduceIte, mem_dedupNat x ys, List.mem_cons]
      have hy : y ∈ ys := List.contains_iff_mem.mp hc
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupNat x ys]

private theorem contains_eq_false_of_not_mem (xs : List Nat) (x : Nat) (h : x ∉ xs) :
    xs.contains x = false := by
  cases hc : xs.contains x
  · rfl
  · exact absurd (List.contains_iff_mem.mp hc) h

private theorem not_mem_of_contains_false (xs : List Nat) (x : Nat) (h : xs.contains x = false) :
    x ∉ xs := fun hm => by
  have := List.contains_iff_mem.mpr hm; rw [h] at this; cases this

theorem nodup_dedupNat : ∀ xs : List Nat, (dedupNat xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [dedupNat]
    by_cases hc : ys.contains y = true
    · simp only [hc, ↓reduceIte]; exact nodup_dedupNat ys
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, nodup_dedupNat ys⟩
      rw [mem_dedupNat]; exact not_mem_of_contains_false ys y hc

theorem dedupNat_filter (p : Nat → Bool) : ∀ xs : List Nat,
    dedupNat (xs.filter p) = (dedupNat xs).filter p
  | [] => rfl
  | y :: ys => by
    simp only [List.filter_cons, dedupNat]
    cases hpy : p y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact dedupNat_filter p ys
      · simp [hpy, dedupNat_filter p ys]
    · simp only [↓reduceIte, dedupNat]
      have hCont : (ys.filter p).contains y = ys.contains y := by
        cases hC : ys.contains y
        · exact contains_eq_false_of_not_mem _ _ (fun hm => not_mem_of_contains_false ys y hC (List.mem_filter.mp hm).1)
        · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hC, hpy⟩)
      rw [hCont]
      cases ys.contains y
      · simp [hpy, dedupNat_filter p ys]
      · simp [dedupNat_filter p ys]

/-- Number of leaves of `e` that are NOT once-occurring variables of `deadIds`. -/
def fUniqueDead (deadIds : List Nat) (e : FExpr) : Nat :=
  ((dedupNat deadIds).filter (fun id => e.countVar id == 1)).length

private theorem countVar_sum_le_leaves (ids : List Nat) (hNd : ids.Nodup) :
    ∀ e : FExpr, (ids.map fun id => e.countVar id).sum ≤ fLeaves e
  | .lit _ | .param _ => by
    have hZ : ∀ l : List Nat, (l.map fun _ => (0 : Nat)).sum = 0 := by intro l; induction l <;> simp [*]
    simp only [FExpr.countVar, hZ, fLeaves]; omega
  | .lvar x => by
    simp only [fLeaves]
    induction ids with
    | nil => simp
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotIn, hTlNd⟩
      simp only [List.map_cons, List.sum_cons, FExpr.countVar]
      by_cases hEq : x = hd
      · subst hEq
        have hZero : ∀ l : List Nat, x ∉ l → (l.map fun id => if x == id then 1 else 0).sum = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hN
            have hNe : x ≠ y := fun he => hN (he ▸ List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihy (fun hm => hN (List.mem_cons_of_mem _ hm))
        have hz := hZero tl hNotIn
        simp only [beq_self_eq_true, ↓reduceIte]; omega
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hTlNd
  | .bin _ a b => by
    simp only [fLeaves]
    have hSplit : ∀ l : List Nat, (l.map fun id => a.countVar id + b.countVar id).sum =
        (l.map fun id => a.countVar id).sum + (l.map fun id => b.countVar id).sum := by
      intro l; induction l with
      | nil => rfl
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
    simp only [FExpr.countVar, hSplit]
    have := countVar_sum_le_leaves ids hNd a
    have := countVar_sum_le_leaves ids hNd b
    omega

theorem fUniqueDead_le_leaves (deadIds : List Nat) (e : FExpr) :
    fUniqueDead deadIds e ≤ fLeaves e := by
  unfold fUniqueDead
  have hFiltNd : ((dedupNat deadIds).filter (fun id => e.countVar id == 1)).Nodup :=
    nodup_filter _ (nodup_dedupNat deadIds)
  have hSum := countVar_sum_le_leaves _ hFiltNd e
  have hEqLen : (((dedupNat deadIds).filter (fun id => e.countVar id == 1)).map fun id => e.countVar id).sum =
      ((dedupNat deadIds).filter (fun id => e.countVar id == 1)).length := by
    have hGen : ∀ l : List Nat, (∀ x ∈ l, e.countVar x = 1) → (l.map fun id => e.countVar id).sum = l.length := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons y ys ihy =>
        intro hAll; simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hAll y (List.mem_cons_self ..), ihy (fun z hz => hAll z (List.mem_cons_of_mem _ hz))]; omega
    exact hGen _ (fun x hx => beq_iff_eq.mp (List.mem_filter.mp hx).2)
  omega

def fNonUnique (deadIds : List Nat) (e : FExpr) : Nat :=
  fLeaves e - fUniqueDead deadIds e

theorem fNonUnique_bin_eq (deadIds : List Nat) (op : FBinOp) (a b : FExpr) :
    let deadOnlyA := deadIds.filter (fun id => !b.usesVar id)
    let deadOnlyB := deadIds.filter (fun id => !a.usesVar id)
    fNonUnique deadOnlyA a + fNonUnique deadOnlyB b = fNonUnique deadIds (FExpr.bin op a b) := by
  dsimp only [fNonUnique, fLeaves]
  have hLeA := fUniqueDead_le_leaves (deadIds.filter (fun id => !b.usesVar id)) a
  have hLeB := fUniqueDead_le_leaves (deadIds.filter (fun id => !a.usesVar id)) b
  have hLeAB := fUniqueDead_le_leaves deadIds (FExpr.bin op a b)
  suffices hU : fUniqueDead (deadIds.filter (fun id => !b.usesVar id)) a +
      fUniqueDead (deadIds.filter (fun id => !a.usesVar id)) b =
      fUniqueDead deadIds (FExpr.bin op a b) by omega
  unfold fUniqueDead
  rw [dedupNat_filter, dedupNat_filter, List.filter_filter, List.filter_filter]
  have hPart : ∀ l : List Nat,
      (l.filter (fun id => (a.countVar id == 1) && !b.usesVar id)).length +
      (l.filter (fun id => (b.countVar id == 1) && !a.usesVar id)).length =
      (l.filter (fun id => (a.countVar id + b.countVar id) == 1)).length := by
    intro l; induction l with
    | nil => rfl
    | cons id tl ihl =>
      simp only [List.filter_cons]
      have ha0 := countVar_eq_zero_iff id a
      have hb0 := countVar_eq_zero_iff id b
      cases ha : a.countVar id with
      | zero =>
        have hUa : a.usesVar id = false := ha0.mp ha
        cases hb : b.countVar id with
        | zero => simp only [hUa, Bool.not_false, Bool.and_true, Nat.add_zero]; simp [ihl]
        | succ b' =>
          cases b' with
          | zero => simp only [hUa, Bool.not_false, Bool.and_true]; simp; omega
          | succ b'' =>
            have hUb : b.usesVar id = true := (countVar_pos_iff id b).mp (by omega)
            have hNe1 : ((b'' + 1 + 1) == 1) = false := beq_false_of_ne (by omega)
            simp only [hUa, hUb, hNe1, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Nat.zero_add,
              Bool.false_eq_true, ↓reduceIte]
            exact ihl
      | succ a' =>
        have hUa : a.usesVar id = true := (countVar_pos_iff id a).mp (by omega)
        cases a' with
        | zero =>
          cases hb : b.countVar id with
          | zero =>
            have hUb : b.usesVar id = false := hb0.mp hb
            simp only [hUa, hUb, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
            simp; omega
          | succ b' =>
            have hUb : b.usesVar id = true := (countVar_pos_iff id b).mp (by omega)
            have hNe1 : ((0 + 1 + (b' + 1)) == 1) = false := beq_false_of_ne (by omega)
            simp only [hUa, hUb, hNe1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ihl
        | succ a'' =>
          have hNe1 : ((a'' + 1 + 1) == 1) = false := beq_false_of_ne (by omega)
          have hNeSum : ((a'' + 1 + 1 + b.countVar id) == 1) = false := beq_false_of_ne (by omega)
          simp only [hUa, hNe1, hNeSum, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ihl
  simpa [FExpr.countVar] using hPart (dedupNat deadIds)

theorem compileDestructive_ret_spec (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (r : Nat) (w : List (BitVec 32))
    (hCD : compileDestructive keep dead free e = some (r, w)) :
    r ∈ dead.map Prod.snd ∨ r ∈ free ∨ ∃ p ∈ keep ++ dead, e.usesVar p.1 = true ∧ p.2 = r := by
  induction e generalizing keep dead free r w with
  | lit _ | param _ | lvar _ =>
    unfold compileDestructive at hCD; dsimp only at hCD
    cases hNC : compileNoClobber _ _ _ with
    | none => rw [hNC] at hCD; cases hCD
    | some pr =>
      rw [hNC] at hCD; simp only [Option.some.injEq] at hCD; subst hCD
      rcases (compileNoClobber_len_le_size _ _ _ _ _ hNC).2 with hF | ⟨_, p, hp, hU, hEq⟩
      · rcases List.mem_append.mp hF with hF | hF
        · exact Or.inr (Or.inl hF)
        · rcases List.mem_map.mp hF with ⟨q, hq, rfl⟩
          exact Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
      · rcases List.mem_append.mp hp with hp | hp
        · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hU, hEq⟩)
        · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp hp).1, hU, hEq⟩)
  | bin op a b iha ihb =>
    unfold compileDestructive at hCD; dsimp only at hCD
    cases hNC : compileNoClobber _ _ (.bin op a b) with
    | some pr =>
      rw [hNC] at hCD; simp only [Option.some.injEq] at hCD; subst hCD
      rcases (compileNoClobber_len_le_size _ _ _ _ _ hNC).2 with hF | ⟨_, p, hp, hU, hEq⟩
      · rcases List.mem_append.mp hF with hF | hF
        · exact Or.inr (Or.inl hF)
        · rcases List.mem_map.mp hF with ⟨q, hq, rfl⟩
          exact Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
      · rcases List.mem_append.mp hp with hp | hp
        · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hU, hEq⟩)
        · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp hp).1, hU, hEq⟩)
    | none =>
      rw [hNC] at hCD; dsimp only at hCD
      let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
      let free' := free ++ (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
      have hFree'In : ∀ x ∈ free', x ∈ dead.map Prod.snd ∨ x ∈ free := by
        intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact Or.inr hx
        · rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
      have hPickBranch : ∀ (e1 e2 : FExpr) (r1 r2 dst : Nat)
          (h1 : r1 ∈ dead.map Prod.snd ∨ r1 ∈ free ∨ ∃ p ∈ keep ++ dead, e1.usesVar p.1 = true ∧ p.2 = r1)
          (h2 : r2 ∈ dead.map Prod.snd ∨ r2 ∈ free ∨ ∃ p ∈ keep ++ dead, e2.usesVar p.1 = true ∧ p.2 = r2)
          (h1Sub : ∀ id, e1.usesVar id = true → (FExpr.bin op a b).usesVar id = true)
          (h2Sub : ∀ id, e2.usesVar id = true → (FExpr.bin op a b).usesVar id = true),
          (if !(keep.map Prod.snd).contains r1 then some r1
           else if !(keep.map Prod.snd).contains r2 then some r2
           else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) = some dst →
          dst ∈ dead.map Prod.snd ∨ dst ∈ free ∨ ∃ p ∈ keep ++ dead, (FExpr.bin op a b).usesVar p.1 = true ∧ p.2 = dst := by
        intro e1 e2 r1 r2 dst h1 h2 h1Sub h2Sub hPk
        split at hPk
        · simp only [Option.some.injEq] at hPk; subst hPk
          rcases h1 with h | h | ⟨p, hp, hu, he⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨p, hp, h1Sub p.1 hu, he⟩)
        · split at hPk
          · simp only [Option.some.injEq] at hPk; subst hPk
            rcases h2 with h | h | ⟨p, hp, hu, he⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨p, hp, h2Sub p.1 hu, he⟩)
          · have hMem := (List.mem_filter.mp (List.mem_of_head? hPk)).1
            rcases List.mem_append.mp hMem with hm | hm
            · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
              exact Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
            · rcases hFree'In dst hm with hd | hf
              · exact Or.inl hd
              · exact Or.inr (Or.inl hf)
      have hLiftStep : ∀ (first second : FExpr) (r1 w1 r2 w2 : Nat × List (BitVec 32) → Prop), True := fun _ _ _ _ _ _ => trivial
      clear hLiftStep
      have hStepSpec : ∀ (e1 e2 : FExpr) (r1 r2 : Nat) (w1 w2 : List (BitVec 32)),
          compileDestructive (keep ++ deadUsed.filter (fun p => e2.usesVar p.1))
            (deadUsed.filter (fun p => !e2.usesVar p.1)) free' e1 = some (r1, w1) →
          compileDestructive
            (keep ++ (deadUsed.filter (fun p => e2.usesVar p.1)).filter (fun p => p.2 == r1) ++
              (if (keep ++ deadUsed.filter (fun p => e2.usesVar p.1)).any (fun p => p.2 == r1) then [] else [(9999, r1)]))
            ((deadUsed.filter (fun p => e2.usesVar p.1)).filter (fun p => p.2 != r1))
            (((deadUsed.filter (fun p => !e2.usesVar p.1)).map Prod.snd ++ free').filter (· != r1)) e2 = some (r2, w2) →
          (∀ keep dead free r w, compileDestructive keep dead free e1 = some (r, w) →
            r ∈ dead.map Prod.snd ∨ r ∈ free ∨ ∃ p ∈ keep ++ dead, e1.usesVar p.1 = true ∧ p.2 = r) →
          (∀ keep dead free r w, compileDestructive keep dead free e2 = some (r, w) →
            r ∈ dead.map Prod.snd ∨ r ∈ free ∨ ∃ p ∈ keep ++ dead, e2.usesVar p.1 = true ∧ p.2 = r) →
          (∀ id, e1.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
          (∀ id, e2.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
          ∀ dst, (if !(keep.map Prod.snd).contains r1 then some r1
                  else if !(keep.map Prod.snd).contains r2 then some r2
                  else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) = some dst →
          dst ∈ dead.map Prod.snd ∨ dst ∈ free ∨ ∃ p ∈ keep ++ dead, (FExpr.bin op a b).usesVar p.1 = true ∧ p.2 = dst := by
        intro e1 e2 r1 r2 w1 w2 hC1 hC2 ih1 ih2 h1Sub h2Sub dst hPk
        have hr1 : r1 ∈ dead.map Prod.snd ∨ r1 ∈ free ∨ ∃ p ∈ keep ++ dead, e1.usesVar p.1 = true ∧ p.2 = r1 := by
          rcases ih1 _ _ _ r1 w1 hC1 with hm | hm | ⟨p, hp, hu, he⟩
          · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
            exact Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp (List.mem_filter.mp hq).1).1, rfl⟩)
          · rcases hFree'In r1 hm with hd | hf
            · exact Or.inl hd
            · exact Or.inr (Or.inl hf)
          · rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hp with hp | hp
              · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hu, he⟩)
              · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp (List.mem_filter.mp hp).1).1, hu, he⟩)
            · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp (List.mem_filter.mp hp).1).1, hu, he⟩)
        have hr2OrR1 : (r2 ∈ dead.map Prod.snd ∨ r2 ∈ free ∨ ∃ p ∈ keep ++ dead, e2.usesVar p.1 = true ∧ p.2 = r2) ∨ r2 = r1 := by
          rcases ih2 _ _ _ r2 w2 hC2 with hm | hm | ⟨p, hp, hu, he⟩
          · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
            exact Or.inl (Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hq).1).1).1, rfl⟩))
          · have hm' := (List.mem_filter.mp hm).1
            rcases List.mem_append.mp hm' with hm' | hm'
            · rcases List.mem_map.mp hm' with ⟨q, hq, rfl⟩
              exact Or.inl (Or.inl (List.mem_map.mpr ⟨q, (List.mem_filter.mp (List.mem_filter.mp hq).1).1, rfl⟩))
            · rcases hFree'In r2 hm' with hd | hf
              · exact Or.inl (Or.inl hd)
              · exact Or.inl (Or.inr (Or.inl hf))
          · rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hp with hp | hp
              · rcases List.mem_append.mp hp with hp | hp
                · exact Or.inl (Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hu, he⟩))
                · exact Or.inl (Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1).1, hu, he⟩))
              · split at hp
                · cases hp
                · simp at hp; subst hp; exact Or.inr he.symm
            · exact Or.inl (Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1).1, hu, he⟩))
        rcases hr2OrR1 with hr2 | hEqR
        · exact hPickBranch e1 e2 r1 r2 dst hr1 hr2 h1Sub h2Sub hPk
        · rw [hEqR] at hPk; exact hPickBranch e1 e1 r1 r1 dst hr1 hr1 h1Sub h1Sub hPk
      have hBA : (match compileDestructive (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
            (deadUsed.filter (fun p => !a.usesVar p.1)) free' b with
          | none => none
          | some (r2, w2) =>
            match compileDestructive
                (keep ++ (deadUsed.filter (fun p => a.usesVar p.1)).filter (fun p => p.2 == r2) ++
                  (if (keep ++ deadUsed.filter (fun p => a.usesVar p.1)).any (fun p => p.2 == r2) then [] else [(9999, r2)]))
                ((deadUsed.filter (fun p => a.usesVar p.1)).filter (fun p => p.2 != r2))
                (((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.snd ++ free').filter (· != r2)) a with
            | none => none
            | some (r1, w1) =>
              match (if !(keep.map Prod.snd).contains r2 then some r2
                     else if !(keep.map Prod.snd).contains r1 then some r1
                     else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
              | none => none
              | some dst => some (dst, w2 ++ w1 ++ [mkBin4 op dst r1 r2])) = some (r, w) →
          r ∈ dead.map Prod.snd ∨ r ∈ free ∨ ∃ p ∈ keep ++ dead, (FExpr.bin op a b).usesVar p.1 = true ∧ p.2 = r := by
        intro hB
        cases hC1 : compileDestructive (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
            (deadUsed.filter (fun p => !a.usesVar p.1)) free' b with
        | none => rw [hC1] at hB; cases hB
        | some p1 =>
          rcases p1 with ⟨r2, w2⟩; rw [hC1] at hB; dsimp only at hB
          cases hC2 : compileDestructive _ _ _ a with
          | none => rw [hC2] at hB; cases hB
          | some p2 =>
            rcases p2 with ⟨r1, w1⟩; rw [hC2] at hB; dsimp only at hB
            cases hPk : (if !(keep.map Prod.snd).contains r2 then some r2
                         else if !(keep.map Prod.snd).contains r1 then some r1
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hB; cases hB
            | some dst =>
              rw [hPk] at hB; simp only [Option.some.injEq, Prod.mk.injEq] at hB
              rcases hB with ⟨rfl, rfl⟩
              exact hStepSpec b a r2 r1 w2 w1 hC1 hC2 ihb iha
                (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) dst hPk
      cases hC1 : compileDestructive (keep ++ deadUsed.filter (fun p => b.usesVar p.1))
          (deadUsed.filter (fun p => !b.usesVar p.1)) free' a with
      | none => rw [hC1] at hCD; dsimp only at hCD; exact hBA hCD
      | some p1 =>
        rcases p1 with ⟨r1, w1⟩; rw [hC1] at hCD; dsimp only at hCD
        cases hC2 : compileDestructive _ _ _ b with
        | none => rw [hC2] at hCD; dsimp only at hCD; exact hBA hCD
        | some p2 =>
          rcases p2 with ⟨r2, w2⟩; rw [hC2] at hCD; dsimp only at hCD
          cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                       else if !(keep.map Prod.snd).contains r2 then some r2
                       else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
          | none => rw [hPk] at hCD; dsimp only at hCD; exact hBA hCD
          | some dst =>
            rw [hPk] at hCD; simp only [Option.some.injEq, Prod.mk.injEq] at hCD
            rcases hCD with ⟨rfl, rfl⟩
            exact hStepSpec a b r1 r2 w1 w2 hC1 hC2 iha ihb
              (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) dst hPk

theorem nodup_sublist_len_le {α : Type} [DecidableEq α] (a b : List α)
    (hNd : a.Nodup) (hSub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hXsNd⟩
    have hxIn : x ∈ b := hSub x (List.mem_cons_self ..)
    have hSub' : ∀ y ∈ xs, y ∈ b.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hxNot hy)).mpr (hSub y (List.mem_cons_of_mem _ hy))
    have hEraseLen : (b.erase x).length + 1 = b.length := by
      rw [List.length_erase_of_mem hxIn]; have : 0 < b.length := List.length_pos_of_mem hxIn; omega
    have := ih (b.erase x) hXsNd hSub'
    simp only [List.length_cons]; omega

theorem fUniqueDead_mono (e : FExpr) (d1 d2 : List Nat)
    (hSub : ∀ id, id ∈ d1 → e.countVar id = 1 → id ∈ d2) :
    fUniqueDead d1 e ≤ fUniqueDead d2 e := by
  unfold fUniqueDead
  refine nodup_sublist_len_le _ _ (nodup_filter _ (nodup_dedupNat d1)) ?_
  intro x hx
  rcases List.mem_filter.mp hx with ⟨hx1, hxC⟩
  exact List.mem_filter.mpr ⟨(mem_dedupNat x d2).mpr (hSub x ((mem_dedupNat x d1).mp hx1) (beq_iff_eq.mp hxC)), hxC⟩

theorem length_filter_bne_ge_sub_one (xs : List Nat) (x : Nat) (hNd : xs.Nodup) :
    xs.length - 1 ≤ (xs.filter (· != x)).length := by
  by_cases hm : x ∈ xs
  · have := length_filter_bne_of_nodup xs x hNd hm; omega
  · have hAll : xs.filter (· != x) = xs := List.filter_eq_self.mpr fun y hy => by
      simp only [bne_iff_ne]; intro he; subst he; exact hm hy
    rw [hAll]; omega

theorem compileDestructive_of_nonUnique
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst)
    (hNU : fNonUnique (dead.map Prod.fst) e ≤
      (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  induction e generalizing keep dead free with
  | lit c =>
    have hU0 : fUniqueDead (dead.map Prod.fst) (FExpr.lit c) = 0 := by
      simp [fUniqueDead, FExpr.countVar]
    have hGe1 : 1 ≤ (free ++ (dead.filter (fun p => !(FExpr.lit c).usesVar p.1)).map Prod.snd).length := by
      simp only [fNonUnique, fLeaves, hU0, Nat.sub_zero] at hNU; exact hNU
    exact compileDestructive_of_suS keep dead free (.lit c) hVars (by simp only [FExpr.suS]; exact hGe1)
  | param i =>
    have hU0 : fUniqueDead (dead.map Prod.fst) (FExpr.param i) = 0 := by
      simp [fUniqueDead, FExpr.countVar]
    have hGe1 : 1 ≤ (free ++ (dead.filter (fun p => !(FExpr.param i).usesVar p.1)).map Prod.snd).length := by
      simp only [fNonUnique, fLeaves, hU0, Nat.sub_zero] at hNU; exact hNU
    exact compileDestructive_of_suS keep dead free (.param i) hVars (by simp only [FExpr.suS]; exact hGe1)
  | lvar id =>
    have hIn := hVars id (by simp [FExpr.usesVar])
    have hIn' : id ∈ (keep ++ dead.filter (fun p => (FExpr.lvar id).usesVar p.1)).map Prod.fst := by
      rcases List.mem_map.mp hIn with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩
      · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, beq_self_eq_true p.1⟩), rfl⟩
    have hSu0 : (FExpr.lvar id).suS ((keep ++ dead.filter (fun p => (FExpr.lvar id).usesVar p.1)).map Prod.fst) = 0 := by
      simp only [FExpr.suS, List.contains_iff_mem.mpr hIn', ↓reduceIte]
    exact compileDestructive_of_suS keep dead free (.lvar id) hVars (by omega)
  | bin op a b iha ihb =>
    let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
    let deadUnusedRegs := (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
    let free' := free ++ deadUnusedRegs
    have hNU' : fNonUnique (dead.map Prod.fst) (FExpr.bin op a b) ≤ free'.length := hNU
    cases hNC : compileNoClobber (keep ++ deadUsed) free' (.bin op a b) with
    | some pr =>
      rcases pr with ⟨r, w⟩
      exact ⟨r, w, by unfold compileDestructive; dsimp only; rw [hNC],
        (compileNoClobber_len_le_size _ _ _ r w hNC).1⟩
    | none =>
      let deadKeepB := deadUsed.filter (fun p => b.usesVar p.1)
      let deadOnlyA := deadUsed.filter (fun p => !b.usesVar p.1)
      have hFree'Lt : ∀ f ∈ free', f < 8 := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf
        · exact hPool.2.2.1 f hf
        · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
          exact hPool.2.1 q (List.mem_filter.mp hq).1
      have hFree'Nodup : free'.Nodup := by
        refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
        intro x hx hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
        exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
      have hDUnodup : (deadUsed.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hPool.2.2.2.2.1
      have hDisjAll : ∀ p ∈ keep ++ deadUsed, p.2 ∉ free' := by
        intro p hp hm
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hm with hm | hm
          · exact hPool.2.2.2.2.2.2.1 p hp hm
          · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
            exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
        · rcases List.mem_filter.mp hp with ⟨hpD, hpU⟩
          rcases List.mem_append.mp hm with hm | hm
          · exact hPool.2.2.2.2.2.2.2 p hpD hm
          · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
            rcases List.mem_filter.mp hq with ⟨hqD, hqNU⟩
            have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpU] at hqNU
      have hPoolA : PoolsValid (keep ++ deadKeepB) deadOnlyA free' := by
        refine ⟨?_, (fun p hp => hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1),
          hFree'Lt, hFree'Nodup, nodup_map_filter_snd _ _ hDUnodup, ?_, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with hp | hp
          · exact hPool.1 p hp
          · exact hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
        · intro p hp hm
          rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
          rcases List.mem_filter.mp hq with ⟨hqDU, hqNB⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqDU).1, hEq⟩)
          · rcases List.mem_filter.mp hp with ⟨hpDU, hpB⟩
            have := dead_snd_inj hDUnodup hpDU hqDU hEq; subst this; simp [hpB] at hqNB
        · intro p hp hm
          rcases List.mem_append.mp hp with hp | hp
          · exact hDisjAll p (List.mem_append_left _ hp) hm
          · exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
        · intro p hp hm; exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
      have hVarsA : ∀ id, a.usesVar id = true → id ∈ ((keep ++ deadKeepB) ++ deadOnlyA).map Prod.fst := by
        intro id hid
        rcases List.mem_map.mp (hVars id (by simp [FExpr.usesVar, hid])) with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ hp), rfl⟩
        · have hpDU : p ∈ deadUsed := List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hid]⟩
          by_cases hb : b.usesVar p.1 = true
          · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpDU, hb⟩)), rfl⟩
          · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpDU, by simp [hb]⟩), rfl⟩
      have hSplitNU := fNonUnique_bin_eq (dead.map Prod.fst) op a b
      dsimp only at hSplitNU
      have hUAMono : fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a ≤
          fUniqueDead (deadOnlyA.map Prod.fst) a := by
        refine fUniqueDead_mono a _ _ fun id hid hC1 => ?_
        rcases List.mem_filter.mp hid with ⟨hidD, hNB⟩
        rcases List.mem_map.mp hidD with ⟨p, hp, rfl⟩
        have hUa : a.usesVar p.1 = true := (countVar_pos_iff p.1 a).mp (by omega)
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hUa]⟩, hNB⟩, rfl⟩
      have hKaLe : fNonUnique (deadOnlyA.map Prod.fst) a ≤
          fNonUnique ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a := by
        simp only [fNonUnique]; omega
      have hNUA : fNonUnique (deadOnlyA.map Prod.fst) a ≤
          (free' ++ (deadOnlyA.filter (fun p => !a.usesVar p.1)).map Prod.snd).length := by
        simp only [List.length_append]; omega
      rcases iha (keep ++ deadKeepB) deadOnlyA free' hPoolA hVarsA hNUA with ⟨r1, w1, hCD1, hw1⟩
      let reclaimed := (deadOnlyA.map Prod.snd ++ free').filter (· != r1)
      let deadKeepB' := deadKeepB.filter (fun p => p.2 != r1)
      let keepForB := keep ++ deadKeepB.filter (fun p => p.2 == r1) ++
        (if (keep ++ deadKeepB).any (fun p => p.2 == r1) then [] else [(9999, r1)])
      have hr1Spec := compileDestructive_ret_spec a (keep ++ deadKeepB) deadOnlyA free' r1 w1 hCD1
      have hr1Lt : r1 < 8 := by
        rcases hr1Spec with hm | hm | ⟨p, hp, _, rfl⟩
        · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩; exact hPoolA.2.1 q hq
        · exact hFree'Lt r1 hm
        · rcases List.mem_append.mp hp with hp | hp
          · exact hPoolA.1 p hp
          · exact hPoolA.2.1 p hp
      have hRecNodup : (deadOnlyA.map Prod.snd ++ free').Nodup :=
        nodup_append_of_disj hPoolA.2.2.2.2.1 hFree'Nodup (fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact hPoolA.2.2.2.2.2.2.2 q hq)
      have hPoolB : PoolsValid keepForB deadKeepB' reclaimed := by
        refine ⟨?_, (fun p hp => hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1).1),
          ?_, nodup_filter _ hRecNodup, nodup_map_filter_snd _ _ (nodup_map_filter_snd _ _ hDUnodup), ?_, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hPool.1 p hp
            · exact hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1).1
          · split at hp
            · cases hp
            · simp at hp; subst hp; exact hr1Lt
        · intro f hf
          rcases List.mem_append.mp (List.mem_filter.mp hf).1 with hf | hf
          · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPoolA.2.1 q hq
          · exact hFree'Lt f hf
        · intro p hp hm
          rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
          rcases List.mem_filter.mp hq with ⟨hqKB, hqNeR1⟩
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp (List.mem_filter.mp hqKB).1).1, hEq⟩)
            · rcases List.mem_filter.mp hp with ⟨_, hpEqR1⟩
              rw [hEq, beq_iff_eq.mp hpEqR1] at hqNeR1; simp at hqNeR1
          · split at hp
            · cases hp
            · simp at hp; subst hp; rw [hEq] at hqNeR1; simp at hqNeR1
        · intro p hp hm
          rcases List.mem_filter.mp hm with ⟨hmU, hNeR1⟩
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · rcases List.mem_append.mp hmU with hmU | hmU
              · exact hPoolA.2.2.2.2.2.1 p (List.mem_append_left _ hp) hmU
              · exact hPoolA.2.2.2.2.2.2.1 p (List.mem_append_left _ hp) hmU
            · rcases List.mem_filter.mp hp with ⟨hpKB, _⟩
              rcases List.mem_append.mp hmU with hmU | hmU
              · exact hPoolA.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) hmU
              · exact hPoolA.2.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) hmU
          · split at hp
            · cases hp
            · simp at hp; subst hp; simp at hNeR1
        · intro p hp hm
          rcases List.mem_filter.mp hp with ⟨hpKB, _⟩
          rcases List.mem_append.mp (List.mem_filter.mp hm).1 with hmU | hmU
          · exact hPoolA.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) hmU
          · exact hPoolA.2.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) hmU
      have hVarsB : ∀ id, b.usesVar id = true → id ∈ (keepForB ++ deadKeepB').map Prod.fst := by
        intro id hid
        rcases List.mem_map.mp (hVars id (by simp [FExpr.usesVar, hid])) with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)), rfl⟩
        · have hpKB : p ∈ deadKeepB := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hid]⟩, hid⟩
          by_cases he : p.2 = r1
          · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpKB, beq_iff_eq.mpr he⟩))), rfl⟩
          · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpKB, bne_iff_ne.mpr he⟩), rfl⟩
      have hUBMono : fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b ≤
          fUniqueDead (deadKeepB'.map Prod.fst) b := by
        refine fUniqueDead_mono b _ _ fun id hid hC1 => ?_
        rcases List.mem_filter.mp hid with ⟨hidD, hNA⟩
        rcases List.mem_map.mp hidD with ⟨p, hp, rfl⟩
        have hUb : b.usesVar p.1 = true := (countVar_pos_iff p.1 b).mp (by omega)
        have hpKB : p ∈ deadKeepB := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hUb]⟩, hUb⟩
        have hNeR1 : p.2 ≠ r1 := by
          intro hEq
          rcases hr1Spec with hm | hm | ⟨q, hq, hqUa, hqEq⟩
          · exact hPoolA.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) (hEq ▸ hm)
          · exact hPoolA.2.2.2.2.2.2.1 p (List.mem_append_right _ hpKB) (hEq ▸ hm)
          · rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact hPool.2.2.2.2.2.1 q hq (List.mem_map.mpr ⟨p, hp, hEq.trans hqEq.symm⟩)
              · have hqD : q ∈ dead := (List.mem_filter.mp (List.mem_filter.mp hq).1).1
                have hqp := dead_snd_inj hPool.2.2.2.2.1 hqD hp (by omega)
                subst hqp; simp [hqUa] at hNA
            · have hqD : q ∈ dead := (List.mem_filter.mp (List.mem_filter.mp hq).1).1
              have hqp := dead_snd_inj hPool.2.2.2.2.1 hqD hp (by omega)
              subst hqp; simp [hqUa] at hNA
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpKB, bne_iff_ne.mpr hNeR1⟩, rfl⟩
      have hRecLen : fNonUnique (deadKeepB'.map Prod.fst) b ≤ reclaimed.length := by
        have hGe := length_filter_bne_ge_sub_one (deadOnlyA.map Prod.snd ++ free') r1 hRecNodup
        simp only [List.length_append, List.length_map] at hGe
        have hKbLe : fNonUnique (deadKeepB'.map Prod.fst) b ≤
            fNonUnique ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b := by
          simp only [fNonUnique]; omega
        by_cases hKa0 : fNonUnique ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a = 0
        · have hUaPos : 1 ≤ fUniqueDead (deadOnlyA.map Prod.fst) a := by
            have := fLeaves_pos a
            simp only [fNonUnique] at hKa0; omega
          have hDeadOnlyAPos : 1 ≤ deadOnlyA.length := by
            have hSub : fUniqueDead (deadOnlyA.map Prod.fst) a ≤ (deadOnlyA.map Prod.fst).length := by
              unfold fUniqueDead
              refine nodup_sublist_len_le _ _ (nodup_filter _ (nodup_dedupNat _)) ?_
              intro x hx; exact (mem_dedupNat x _).mp (List.mem_filter.mp hx).1
            simp only [List.length_map] at hSub; omega
          dsimp only [reclaimed]; omega
        · dsimp only [reclaimed]; omega
      have hNUB : fNonUnique (deadKeepB'.map Prod.fst) b ≤
          (reclaimed ++ (deadKeepB'.filter (fun p => !b.usesVar p.1)).map Prod.snd).length := by
        simp only [List.length_append]; omega
      rcases ihb keepForB deadKeepB' reclaimed hPoolB hVarsB hNUB with ⟨r2, w2, hCD2, hw2⟩
      have hPickSome : ∃ dst,
          (if !(keep.map Prod.snd).contains r1 then some r1
           else if !(keep.map Prod.snd).contains r2 then some r2
           else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) = some dst := by
        by_cases h1 : (!(keep.map Prod.snd).contains r1) = true
        · exact ⟨r1, by simp only [h1, ↓reduceIte]⟩
        · have h1f : (!(keep.map Prod.snd).contains r1) = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : (!(keep.map Prod.snd).contains r2) = true
          · exact ⟨r2, by simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte]⟩
          · have h2f : (!(keep.map Prod.snd).contains r2) = false := Bool.eq_false_iff.mpr h2
            simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
            have hAllNotKeep : (deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr) =
                deadUsed.map Prod.snd ++ free' := by
              refine List.filter_eq_self.mpr fun rr hrr => ?_
              simp only [Bool.not_eq_true']
              refine contains_eq_false_of_not_mem _ _ fun hInK => ?_
              rcases List.mem_map.mp hInK with ⟨p, hp, hEq⟩
              rcases List.mem_append.mp hrr with hrr | hrr
              · rcases List.mem_map.mp hrr with ⟨q, hq, rfl⟩
                exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq.symm⟩)
              · exact hDisjAll p (List.mem_append_left _ hp) (hEq ▸ hrr)
            rw [hAllNotKeep]
            have hNonEmpty : deadUsed.map Prod.snd ++ free' ≠ [] := by
              intro hNil
              have hLen0 : deadUsed.length + free'.length = 0 := by
                have := congrArg List.length hNil
                simp only [List.length_append, List.length_map, List.length_nil] at this
                exact this
              have hKa0 : fNonUnique ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a = 0 := by omega
              have hUaPos : 1 ≤ fUniqueDead (deadOnlyA.map Prod.fst) a := by
                have := fLeaves_pos a; simp only [fNonUnique] at hKa0; omega
              have hSub : fUniqueDead (deadOnlyA.map Prod.fst) a ≤ deadOnlyA.length := by
                have hS : fUniqueDead (deadOnlyA.map Prod.fst) a ≤ (deadOnlyA.map Prod.fst).length := by
                  unfold fUniqueDead
                  refine nodup_sublist_len_le _ _ (nodup_filter _ (nodup_dedupNat _)) ?_
                  intro x hx; exact (mem_dedupNat x _).mp (List.mem_filter.mp hx).1
                simp only [List.length_map] at hS; exact hS
              have hDU : deadOnlyA.length ≤ deadUsed.length := List.length_filter_le _ _
              omega
            cases hL : deadUsed.map Prod.snd ++ free' with
            | nil => exact absurd hL hNonEmpty
            | cons dst _ => exact ⟨dst, rfl⟩
      rcases hPickSome with ⟨dst, hPk⟩
      refine ⟨dst, w1 ++ w2 ++ [mkBin4 op dst r1 r2], ?_, by simp [FExpr.size]; omega⟩
      unfold compileDestructive; dsimp only [deadUsed, deadUnusedRegs, free'] at hNC hCD1 hCD2 hPk ⊢
      rw [hNC]; dsimp only
      dsimp only [deadKeepB, deadOnlyA, reclaimed, deadKeepB', keepForB] at hCD1 hCD2
      rw [hCD1]; dsimp only; rw [hCD2]; dsimp only; rw [hPk]

-- ============================================================================
-- Section 4: Universal Length Bounds, `free ≥ 2` Completeness (`W ≤ 7 + u1`),
--            and Completeness for `defs.length ≤ 6` & `zDefs.length ≥ 5`
-- ============================================================================

theorem compileDestructive_len_le_size (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (r : Nat) (w : List (BitVec 32))
    (hCD : compileDestructive keep dead free e = some (r, w)) :
    w.length ≤ e.size := by
  induction e generalizing keep dead free r w with
  | lit _ | param _ | lvar _ =>
    unfold compileDestructive at hCD; dsimp only at hCD
    cases hNC : compileNoClobber _ _ _ with
    | none => rw [hNC] at hCD; cases hCD
    | some pr =>
      rw [hNC] at hCD; simp only [Option.some.injEq] at hCD; subst hCD
      exact (compileNoClobber_len_le_size _ _ _ _ _ hNC).1
  | bin op a b iha ihb =>
    unfold compileDestructive at hCD; dsimp only at hCD
    cases hNC : compileNoClobber _ _ (.bin op a b) with
    | some pr =>
      rw [hNC] at hCD; simp only [Option.some.injEq] at hCD; subst hCD
      exact (compileNoClobber_len_le_size _ _ _ _ _ hNC).1
    | none =>
      rw [hNC] at hCD; dsimp only at hCD
      have hBA : ∀ (deadUsed : List (Nat × Nat)) (free' : List Nat),
          (match compileDestructive (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
              (deadUsed.filter (fun p => !a.usesVar p.1)) free' b with
            | none => none
            | some (r2, w2) =>
              match compileDestructive
                  (keep ++ (deadUsed.filter (fun p => a.usesVar p.1)).filter (fun p => p.2 == r2) ++
                    (if (keep ++ deadUsed.filter (fun p => a.usesVar p.1)).any (fun p => p.2 == r2) then [] else [(9999, r2)]))
                  ((deadUsed.filter (fun p => a.usesVar p.1)).filter (fun p => p.2 != r2))
                  (((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.snd ++ free').filter (· != r2)) a with
              | none => none
              | some (r1, w1) =>
                match (if !(keep.map Prod.snd).contains r2 then some r2
                       else if !(keep.map Prod.snd).contains r1 then some r1
                       else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
                | none => none
                | some dst => some (dst, w2 ++ w1 ++ [mkBin4 op dst r1 r2])) = some (r, w) →
          w.length ≤ (FExpr.bin op a b).size := by
        intro deadUsed free' hB
        cases hC1 : compileDestructive _ _ _ b with
        | none => rw [hC1] at hB; cases hB
        | some p1 =>
          rcases p1 with ⟨r2, w2⟩; rw [hC1] at hB; dsimp only at hB
          cases hC2 : compileDestructive _ _ _ a with
          | none => rw [hC2] at hB; cases hB
          | some p2 =>
            rcases p2 with ⟨r1, w1⟩; rw [hC2] at hB; dsimp only at hB
            cases hPk : (if !(keep.map Prod.snd).contains r2 then some r2
                         else if !(keep.map Prod.snd).contains r1 then some r1
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hB; cases hB
            | some dst =>
              rw [hPk] at hB; simp only [Option.some.injEq, Prod.mk.injEq] at hB; rcases hB with ⟨rfl, rfl⟩
              have hb := ihb _ _ _ r2 w2 hC1; have ha := iha _ _ _ r1 w1 hC2
              simp only [List.length_append, List.length_singleton, FExpr.size]; omega
      cases hC1 : compileDestructive _ _ _ a with
      | none => rw [hC1] at hCD; dsimp only at hCD; exact hBA _ _ hCD
      | some p1 =>
        rcases p1 with ⟨r1, w1⟩; rw [hC1] at hCD; dsimp only at hCD
        cases hC2 : compileDestructive _ _ _ b with
        | none => rw [hC2] at hCD; dsimp only at hCD; exact hBA _ _ hCD
        | some p2 =>
          rcases p2 with ⟨r2, w2⟩; rw [hC2] at hCD; dsimp only at hCD
          cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                       else if !(keep.map Prod.snd).contains r2 then some r2
                       else _) with
          | none => rw [hPk] at hCD; dsimp only at hCD; exact hBA _ _ hCD
          | some dst =>
            rw [hPk] at hCD; simp only [Option.some.injEq, Prod.mk.injEq] at hCD; rcases hCD with ⟨rfl, rfl⟩
            have ha := iha _ _ _ r1 w1 hC1; have hb := ihb _ _ _ r2 w2 hC2
            simp only [List.length_append, List.length_singleton, FExpr.size]; omega

theorem compileDefsPrefix_len_le (ds : List (Nat × FExpr)) (live : List (Nat × Nat))
    (avail : List Nat) (liveF : List (Nat × Nat)) (availF : List Nat) (ws : List (BitVec 32))
    (hComp : compileDefsPrefix live avail ds = some (liveF, availF, ws)) :
    ws.length ≤ (ds.map (fun d => d.2.size)).sum := by
  induction ds generalizing live avail liveF availF ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨_, _, rfl⟩; simp
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some p1 =>
        rcases p1 with ⟨r, w1⟩; rw [hNC] at hComp; dsimp only at hComp
        have hw1 := (compileNoClobber_len_le_size _ _ _ r w1 hNC).1
        have hWDef : (if w1.isEmpty then [mkBin4 .min dst r r] else w1).length ≤ rhs.size := by
          split
          · have := fSize_add_one_eq_two_leaves rhs; have := fLeaves_pos rhs; simp; omega
          · exact hw1
        cases hEmp : w1.isEmpty
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp hWDef
          cases hR : compileDefsPrefix ((id, r) :: live) ((dst :: restAvail).filter (· != r)) rest with
          | none => rw [hR] at hComp; cases hComp
          | some pf =>
            rcases pf with ⟨lF, aF, wRest⟩; rw [hR] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl, rfl⟩
            have hWR := ih _ _ _ _ _ hR
            simp only [List.length_append, List.map_cons, List.sum_cons]; omega
        · simp only [hEmp, ↓reduceIte] at hComp hWDef
          cases hR : compileDefsPrefix ((id, dst) :: live) ((dst :: restAvail).filter (· != dst)) rest with
          | none => rw [hR] at hComp; cases hComp
          | some pf =>
            rcases pf with ⟨lF, aF, wRest⟩; rw [hR] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl, rfl⟩
            have hWR := ih _ _ _ _ _ hR
            simp only [List.length_append, List.map_cons, List.sum_cons]; omega

theorem materializeOutside_len_le (keep : List (Nat × Nat)) (r0 : Nat) (w0 : List (BitVec 32))
    (r1 : Nat) (w1 : List (BitVec 32))
    (hMat : materializeOutside keep r0 w0 = some (r1, w1)) :
    w1.length ≤ w0.length + 1 := by
  unfold materializeOutside at hMat
  split at hMat
  · simp only [Option.some.injEq, Prod.mk.injEq] at hMat; rcases hMat with ⟨rfl, rfl⟩; omega
  · cases hH : ([0, 1, 2, 3, 4, 5, 6, 7].filter (fun r => !keep.any (fun p => p.2 == r))).head? with
    | none => rw [hH] at hMat; cases hMat
    | some dst =>
      rw [hH] at hMat; simp only [Option.some.injEq, Prod.mk.injEq] at hMat; rcases hMat with ⟨rfl, rfl⟩
      simp

theorem fLeaves_le_fSuWeight (cached : List Nat) : ∀ e : FExpr, fLeaves e ≤ fSuWeight cached e
  | .lit _ | .param _ => by simp [fLeaves, fSuWeight]
  | .lvar id => by simp only [fLeaves, fSuWeight]; split <;> omega
  | .bin _ a b => by
    simp only [fLeaves, fSuWeight]
    have := fLeaves_le_fSuWeight cached a; have := fLeaves_le_fSuWeight cached b; omega

theorem fSuWeight_eq_of_mem_iff (c1 c2 : List Nat) :
    ∀ e : FExpr, (∀ id, e.usesVar id = true → (c1.contains id = c2.contains id)) →
      fSuWeight c1 e = fSuWeight c2 e
  | .lit _, _ | .param _, _ => rfl
  | .lvar id, h => by
    simp only [fSuWeight, h id (by simp [FExpr.usesVar])]
  | .bin _ a b, h => by
    simp only [fSuWeight]
    rw [fSuWeight_eq_of_mem_iff c1 c2 a (fun id hi => h id (by simp [FExpr.usesVar, hi])),
        fSuWeight_eq_of_mem_iff c1 c2 b (fun id hi => h id (by simp [FExpr.usesVar, hi]))]

theorem fUniqueDead_le_length (deadIds : List Nat) (e : FExpr) :
    fUniqueDead deadIds e ≤ deadIds.length := by
  unfold fUniqueDead
  refine nodup_sublist_len_le _ _ (nodup_filter _ (nodup_dedupNat deadIds)) ?_
  intro x hx; exact (mem_dedupNat x deadIds).mp (List.mem_filter.mp hx).1

theorem suS_mono_used (c1 c2 : List Nat) :
    ∀ e : FExpr, (∀ id, e.usesVar id = true → c1.contains id = true → c2.contains id = true) →
      e.suS c2 ≤ e.suS c1
  | .lit _, _ | .param _, _ => Nat.le_refl 1
  | .lvar id, h => by
    simp only [FExpr.suS]
    cases h1 : c1.contains id
    · cases c2.contains id <;> simp
    · rw [h id (by simp [FExpr.usesVar]) h1]; simp
  | .bin _ a b, h => by
    have iha := suS_mono_used c1 c2 a (fun id hi => h id (by simp [FExpr.usesVar, hi]))
    have ihb := suS_mono_used c1 c2 b (fun id hi => h id (by simp [FExpr.usesVar, hi]))
    simp only [FExpr.suS]
    cases ha2 : a.suS c2 <;> cases hb2 : b.suS c2 <;>
    cases ha1 : a.suS c1 <;> cases hb1 : b.suS c1 <;> simp_all
    all_goals (try split)
    all_goals (try split)
    all_goals omega

theorem compileDestructive_free2_of_uniqueDead
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat)
    (hPool : PoolsValid keep dead free)
    (hVars : ∀ id, e.usesVar id = true → id ∈ (keep ++ dead).map Prod.fst)
    (hFree2 : 2 ≤ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).length)
    (hSu3 : e.suS ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst) ≤ 3)
    (hW : fSuWeight ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst) e ≤
      7 + fUniqueDead (dead.map Prod.fst) e) :
    ∃ r w, compileDestructive keep dead free e = some (r, w) ∧ w.length ≤ e.size := by
  induction e generalizing keep dead free with
  | lit c =>
    exact compileDestructive_of_suS keep dead free (.lit c) hVars (by simp only [FExpr.suS]; omega)
  | param i =>
    exact compileDestructive_of_suS keep dead free (.param i) hVars (by simp only [FExpr.suS]; omega)
  | lvar id =>
    exact compileDestructive_of_suS keep dead free (.lvar id) hVars (by simp only [FExpr.suS]; split <;> omega)
  | bin op a b iha ihb =>
    let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
    let deadUnusedRegs := (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
    let free' := free ++ deadUnusedRegs
    let cached := (keep ++ deadUsed).map Prod.fst
    have hFree2' : 2 ≤ free'.length := hFree2
    have hSu3' : (FExpr.bin op a b).suS cached ≤ 3 := hSu3
    have hW' : fSuWeight cached (.bin op a b) ≤ 7 + fUniqueDead (dead.map Prod.fst) (.bin op a b) := hW
    by_cases hSuLe : (FExpr.bin op a b).suS cached ≤ free'.length
    · exact compileDestructive_of_suS keep dead free (.bin op a b) hVars hSuLe
    · cases hNC : compileNoClobber (keep ++ deadUsed) free' (.bin op a b) with
      | some pr =>
        rcases pr with ⟨r, w⟩
        exact ⟨r, w, by unfold compileDestructive; dsimp only; rw [hNC],
          (compileNoClobber_len_le_size _ _ _ r w hNC).1⟩
      | none =>
        have hSuEq3 : (FExpr.bin op a b).suS cached = 3 := by omega
        have hWGe8 : 8 ≤ fSuWeight cached (.bin op a b) := by
          have := pow_suS_le_fSuWeight cached (.bin op a b) (by omega)
          rw [hSuEq3] at this; exact this
        have hFree'Lt : ∀ f ∈ free', f < 8 := by
          intro f hf; rcases List.mem_append.mp hf with hf | hf
          · exact hPool.2.2.1 f hf
          · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
        have hFree'Nodup : free'.Nodup := by
          refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
          intro x hx hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
          exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
        have hDUnodup : (deadUsed.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hPool.2.2.2.2.1
        have hDisjAll : ∀ p ∈ keep ++ deadUsed, p.2 ∉ free' := by
          intro p hp hm
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hm with hm | hm
            · exact hPool.2.2.2.2.2.2.1 p hp hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
          · rcases List.mem_filter.mp hp with ⟨hpD, hpU⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact hPool.2.2.2.2.2.2.2 p hpD hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              rcases List.mem_filter.mp hq with ⟨hqD, hqNU⟩
              have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpU] at hqNU
        have hPick : ∀ r1 r2 : Nat, ∃ dst,
            (if !(keep.map Prod.snd).contains r1 then some r1
             else if !(keep.map Prod.snd).contains r2 then some r2
             else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) = some dst := by
          intro r1 r2
          by_cases h1 : (!(keep.map Prod.snd).contains r1) = true
          · exact ⟨r1, by simp only [h1, ↓reduceIte]⟩
          · have h1f : (!(keep.map Prod.snd).contains r1) = false := Bool.eq_false_iff.mpr h1
            by_cases h2 : (!(keep.map Prod.snd).contains r2) = true
            · exact ⟨r2, by simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte]⟩
            · have h2f : (!(keep.map Prod.snd).contains r2) = false := Bool.eq_false_iff.mpr h2
              simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
              have hAllNK : (deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr) =
                  deadUsed.map Prod.snd ++ free' := by
                refine List.filter_eq_self.mpr fun rr hrr => ?_
                simp only [Bool.not_eq_true']
                refine contains_eq_false_of_not_mem _ _ fun hInK => ?_
                rcases List.mem_map.mp hInK with ⟨p, hp, hEq⟩
                rcases List.mem_append.mp hrr with hrr | hrr
                · rcases List.mem_map.mp hrr with ⟨q, hq, rfl⟩
                  exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq.symm⟩)
                · exact hDisjAll p (List.mem_append_left _ hp) (hEq ▸ hrr)
              rw [hAllNK]
              cases hL : deadUsed.map Prod.snd ++ free' with
              | nil =>
                have := congrArg List.length hL
                simp only [List.length_append, List.length_nil] at this; omega
              | cons dst _ => exact ⟨dst, rfl⟩
        have hSubPools : ∀ (e1 e2 : FExpr),
            (∀ id, e1.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
            (∀ id, e2.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
            let dKeep2 := deadUsed.filter (fun p => e2.usesVar p.1)
            let dOnly1 := deadUsed.filter (fun p => !e2.usesVar p.1)
            PoolsValid (keep ++ dKeep2) dOnly1 free' ∧
            (∀ id, e1.usesVar id = true → id ∈ ((keep ++ dKeep2) ++ dOnly1).map Prod.fst) ∧
            (∀ id, e1.usesVar id = true → (cached.contains id = ((keep ++ dKeep2 ++ dOnly1.filter (fun p => e1.usesVar p.1)).map Prod.fst).contains id)) := by
          intro e1 e2 h1Sub h2Sub
          let dKeep2 := deadUsed.filter (fun p => e2.usesVar p.1)
          let dOnly1 := deadUsed.filter (fun p => !e2.usesVar p.1)
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨?_, (fun p hp => hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1),
              hFree'Lt, hFree'Nodup, nodup_map_filter_snd _ _ hDUnodup, ?_, ?_, ?_⟩
            · intro p hp; rcases List.mem_append.mp hp with hp | hp
              · exact hPool.1 p hp
              · exact hPool.2.1 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
            · intro p hp hm
              rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              rcases List.mem_filter.mp hq with ⟨hqDU, hqN2⟩
              rcases List.mem_append.mp hp with hp | hp
              · exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqDU).1, hEq⟩)
              · rcases List.mem_filter.mp hp with ⟨hpDU, hp2⟩
                have := dead_snd_inj hDUnodup hpDU hqDU hEq; subst this; simp [hp2] at hqN2
            · intro p hp hm; rcases List.mem_append.mp hp with hp | hp
              · exact hDisjAll p (List.mem_append_left _ hp) hm
              · exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
            · intro p hp hm; exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
          · intro id hid
            rcases List.mem_map.mp (hVars id (h1Sub id hid)) with ⟨p, hp, rfl⟩
            rcases List.mem_append.mp hp with hp | hp
            · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ hp), rfl⟩
            · have hpDU : p ∈ deadUsed := List.mem_filter.mpr ⟨hp, h1Sub p.1 hid⟩
              by_cases h2 : e2.usesVar p.1 = true
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpDU, h2⟩)), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpDU, by simp [h2]⟩), rfl⟩
          · intro id hid
            have hIn1 : id ∈ cached := by
              rcases List.mem_map.mp (hVars id (h1Sub id hid)) with ⟨p, hp, rfl⟩
              rcases List.mem_append.mp hp with hp | hp
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, h1Sub p.1 hid⟩), rfl⟩
            have hIn2 : id ∈ (keep ++ dKeep2 ++ dOnly1.filter (fun p => e1.usesVar p.1)).map Prod.fst := by
              rcases List.mem_map.mp (hVars id (h1Sub id hid)) with ⟨p, hp, rfl⟩
              rcases List.mem_append.mp hp with hp | hp
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ hp), rfl⟩
              · have hpDU : p ∈ deadUsed := List.mem_filter.mpr ⟨hp, h1Sub p.1 hid⟩
                by_cases h2 : e2.usesVar p.1 = true
                · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpDU, h2⟩)), rfl⟩
                · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpDU, by simp [h2]⟩, hid⟩), rfl⟩
            rw [List.contains_iff_mem.mpr hIn1, List.contains_iff_mem.mpr hIn2]
        have hSecondStep : ∀ (e1 e2 : FExpr) (r1 : Nat) (w1 : List (BitVec 32)),
            (∀ id, e1.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
            (∀ id, e2.usesVar id = true → (FExpr.bin op a b).usesVar id = true) →
            e2.suS cached ≤ 2 →
            1 ≤ (deadUsed.filter (fun p => !e2.usesVar p.1)).length →
            compileDestructive (keep ++ deadUsed.filter (fun p => e2.usesVar p.1))
              (deadUsed.filter (fun p => !e2.usesVar p.1)) free' e1 = some (r1, w1) →
            ∃ r2 w2,
              compileDestructive
                (keep ++ (deadUsed.filter (fun p => e2.usesVar p.1)).filter (fun p => p.2 == r1) ++
                  (if (keep ++ deadUsed.filter (fun p => e2.usesVar p.1)).any (fun p => p.2 == r1) then [] else [(9999, r1)]))
                ((deadUsed.filter (fun p => e2.usesVar p.1)).filter (fun p => p.2 != r1))
                (((deadUsed.filter (fun p => !e2.usesVar p.1)).map Prod.snd ++ free').filter (· != r1)) e2 = some (r2, w2) ∧
              w2.length ≤ e2.size := by
          intro e1 e2 r1 w1 h1Sub h2Sub hSu2 hD1Pos _
          let dKeep2 := deadUsed.filter (fun p => e2.usesVar p.1)
          let dOnly1 := deadUsed.filter (fun p => !e2.usesVar p.1)
          let reclaimed := (dOnly1.map Prod.snd ++ free').filter (· != r1)
          let dKeep2' := dKeep2.filter (fun p => p.2 != r1)
          let keepFor2 := keep ++ dKeep2.filter (fun p => p.2 == r1) ++
            (if (keep ++ dKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
          have hPool1 := (hSubPools e1 e2 h1Sub h2Sub).1
          have hRecNodup : (dOnly1.map Prod.snd ++ free').Nodup :=
            nodup_append_of_disj hPool1.2.2.2.2.1 hFree'Nodup (fun x hx => by
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact hPool1.2.2.2.2.2.2.2 q hq)
          have hRecLen : 2 ≤ reclaimed.length := by
            have := length_filter_bne_ge_sub_one (dOnly1.map Prod.snd ++ free') r1 hRecNodup
            simp only [List.length_append, List.length_map] at this
            have hD1Pos' : 1 ≤ dOnly1.length := hD1Pos
            have hRecEq : reclaimed.length = ((dOnly1.map Prod.snd ++ free').filter (· != r1)).length := rfl
            omega
          have hVars2 : ∀ id, e2.usesVar id = true → id ∈ (keepFor2 ++ dKeep2').map Prod.fst := by
            intro id hid
            rcases List.mem_map.mp (hVars id (h2Sub id hid)) with ⟨p, hp, rfl⟩
            rcases List.mem_append.mp hp with hp | hp
            · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)), rfl⟩
            · have hpK2 : p ∈ dKeep2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, h2Sub p.1 hid⟩, hid⟩
              by_cases he : p.2 = r1
              · exact List.mem_map.mpr ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, beq_iff_eq.mpr he⟩))), rfl⟩
              · exact List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hpK2, bne_iff_ne.mpr he⟩), rfl⟩
          have hSu2' : e2.suS ((keepFor2 ++ dKeep2'.filter (fun p => e2.usesVar p.1)).map Prod.fst) ≤
              (reclaimed ++ (dKeep2'.filter (fun p => !e2.usesVar p.1)).map Prod.snd).length := by
            have hMono := suS_mono_used cached ((keepFor2 ++ dKeep2'.filter (fun p => e2.usesVar p.1)).map Prod.fst) e2 fun id hid _ => by
              rcases List.mem_map.mp (hVars2 id hid) with ⟨p, hp, rfl⟩
              rcases List.mem_append.mp hp with hp | hp
              · exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)
              · exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, hid⟩), rfl⟩)
            simp only [List.length_append]; omega
          exact compileDestructive_of_suS keepFor2 dKeep2' reclaimed e2 hVars2 hSu2'
        -- Exact unique-dead split: `u1_a + u1_b = u1`.
        have hSplitNU := fNonUnique_bin_eq (dead.map Prod.fst) op a b
        simp only [fNonUnique, fLeaves] at hSplitNU
        have hLeA := fUniqueDead_le_leaves ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a
        have hLeB := fUniqueDead_le_leaves ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b
        have hLeAB := fUniqueDead_le_leaves (dead.map Prod.fst) (.bin op a b)
        simp only [fLeaves] at hLeAB
        have hUAdd : fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a +
            fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b =
            fUniqueDead (dead.map Prod.fst) (.bin op a b) := by omega
        have hUA_le_onlyA : fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a ≤
            fUniqueDead ((deadUsed.filter (fun p => !b.usesVar p.1)).map Prod.fst) a := by
          refine fUniqueDead_mono a _ _ fun id hid hC1 => ?_
          rcases List.mem_filter.mp hid with ⟨hidD, hNB⟩
          rcases List.mem_map.mp hidD with ⟨p, hp, rfl⟩
          have hUa := (countVar_pos_iff p.1 a).mp (by omega)
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hUa]⟩, hNB⟩, rfl⟩
        have hUB_le_onlyB : fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b ≤
            fUniqueDead ((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.fst) b := by
          refine fUniqueDead_mono b _ _ fun id hid hC1 => ?_
          rcases List.mem_filter.mp hid with ⟨hidD, hNA⟩
          rcases List.mem_map.mp hidD with ⟨p, hp, rfl⟩
          have hUb := (countVar_pos_iff p.1 b).mp (by omega)
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, by simp [FExpr.usesVar, hUb]⟩, hNA⟩, rfl⟩
        have hSuAB : a.suS cached ≤ 3 ∧ b.suS cached ≤ 3 ∧ ¬ (a.suS cached = 3 ∧ b.suS cached = 3) := by
          have hEq := hSuEq3
          simp only [FExpr.suS] at hEq
          cases ha : a.suS cached <;> cases hb : b.suS cached <;> simp [ha, hb] at hEq
          all_goals (try split at hEq)
          all_goals omega
        have hWAB : fSuWeight cached a + fSuWeight cached b ≤ 7 + fUniqueDead (dead.map Prod.fst) (.bin op a b) := hW
        have hUaLeWa : fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a ≤ fSuWeight cached a :=
          Nat.le_trans hLeA (fLeaves_le_fSuWeight cached a)
        have hUbLeWb : fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b ≤ fSuWeight cached b :=
          Nat.le_trans hLeB (fLeaves_le_fSuWeight cached b)
        -- Helper to finish via `abRes` or `baRes` once one side succeeds:
        have hTryAB : (∃ r1 w1, compileDestructive (keep ++ deadUsed.filter (fun p => b.usesVar p.1))
              (deadUsed.filter (fun p => !b.usesVar p.1)) free' a = some (r1, w1) ∧ w1.length ≤ a.size) →
            b.suS cached ≤ 2 → 1 ≤ (deadUsed.filter (fun p => !b.usesVar p.1)).length →
            ∃ r w, compileDestructive keep dead free (.bin op a b) = some (r, w) ∧ w.length ≤ (FExpr.bin op a b).size := by
          rintro ⟨r1, w1, hC1, hw1⟩ hSuB hD1Pos
          rcases hSecondStep a b r1 w1 (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) hSuB hD1Pos hC1 with
            ⟨r2, w2, hC2, hw2⟩
          rcases hPick r1 r2 with ⟨dst, hPk⟩
          refine ⟨dst, w1 ++ w2 ++ [mkBin4 op dst r1 r2], ?_, by simp [FExpr.size]; omega⟩
          unfold compileDestructive; dsimp only [deadUsed, deadUnusedRegs, free'] at hNC hC1 hC2 hPk ⊢
          rw [hNC]; dsimp only; rw [hC1]; dsimp only; rw [hC2]; dsimp only; rw [hPk]
        have hTryBA : (∃ r2 w2, compileDestructive (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
              (deadUsed.filter (fun p => !a.usesVar p.1)) free' b = some (r2, w2) ∧ w2.length ≤ b.size) →
            a.suS cached ≤ 2 → 1 ≤ (deadUsed.filter (fun p => !a.usesVar p.1)).length →
            ∃ r w, compileDestructive keep dead free (.bin op a b) = some (r, w) ∧ w.length ≤ (FExpr.bin op a b).size := by
          rintro ⟨r2, w2, hC2, hw2⟩ hSuA hD2Pos
          rcases hSecondStep b a r2 w2 (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) hSuA hD2Pos hC2 with
            ⟨r1, w1, hC1, hw1⟩
          rcases hPick r2 r1 with ⟨dst, hPk⟩
          -- If `abRes` already returns `some res`, use it directly!
          cases hCDRes : compileDestructive keep dead free (.bin op a b) with
          | some res =>
            rcases res with ⟨rRes, wRes⟩
            exact ⟨rRes, wRes, rfl, compileDestructive_len_le_size _ _ _ _ _ _ hCDRes⟩
          | none =>
            exfalso
            unfold compileDestructive at hCDRes
            dsimp only [deadUsed, deadUnusedRegs, free'] at hNC hC1 hC2 hPk hCDRes
            rw [hNC] at hCDRes; dsimp only at hCDRes
            split at hCDRes
            · cases hCDRes
            · rw [hC2] at hCDRes; dsimp only at hCDRes
              rw [hC1] at hCDRes; dsimp only at hCDRes
              rw [hPk] at hCDRes; cases hCDRes
        by_cases hA3 : a.suS cached = 3
        · have hWaGe8 : 8 ≤ fSuWeight cached a := by
            have := pow_suS_le_fSuWeight cached a (by omega); rw [hA3] at this; exact this
          have hUaGe1 : 1 ≤ fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a := by omega
          have hD1Pos : 1 ≤ (deadUsed.filter (fun p => !b.usesVar p.1)).length := by
            have hS := fUniqueDead_le_length ((deadUsed.filter (fun p => !b.usesVar p.1)).map Prod.fst) a
            simp only [List.length_map] at hS; omega
          rcases hSubPools a b (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) with
            ⟨hPool1, hVars1, hMem1⟩
          have hW1Eq := fSuWeight_eq_of_mem_iff cached _ a hMem1
          have hSu1Eq : a.suS ((keep ++ deadUsed.filter (fun p => b.usesVar p.1) ++
              (deadUsed.filter (fun p => !b.usesVar p.1)).filter (fun p => a.usesVar p.1)).map Prod.fst) ≤ 3 := by
            have := suS_mono_used cached _ a (fun id hi hc => by rw [← hMem1 id hi]; exact hc); omega
          have hC1 := iha (keep ++ deadUsed.filter (fun p => b.usesVar p.1))
            (deadUsed.filter (fun p => !b.usesVar p.1)) free' hPool1 hVars1
            (by simp only [List.length_append]; omega) hSu1Eq (by omega)
          exact hTryAB hC1 (by omega) hD1Pos
        · by_cases hB3 : b.suS cached = 3
          · have hWbGe8 : 8 ≤ fSuWeight cached b := by
              have := pow_suS_le_fSuWeight cached b (by omega); rw [hB3] at this; exact this
            have hUbGe1 : 1 ≤ fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b := by omega
            have hD2Pos : 1 ≤ (deadUsed.filter (fun p => !a.usesVar p.1)).length := by
              have hS := fUniqueDead_le_length ((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.fst) b
              simp only [List.length_map] at hS; omega
            rcases hSubPools b a (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) with
              ⟨hPool1, hVars1, hMem1⟩
            have hW1Eq := fSuWeight_eq_of_mem_iff cached _ b hMem1
            have hSu1Eq : b.suS ((keep ++ deadUsed.filter (fun p => a.usesVar p.1) ++
                (deadUsed.filter (fun p => !a.usesVar p.1)).filter (fun p => b.usesVar p.1)).map Prod.fst) ≤ 3 := by
              have := suS_mono_used cached _ b (fun id hi hc => by rw [← hMem1 id hi]; exact hc); omega
            have hC2 := ihb (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
              (deadUsed.filter (fun p => !a.usesVar p.1)) free' hPool1 hVars1
              (by simp only [List.length_append]; omega) hSu1Eq (by omega)
            exact hTryBA hC2 (by omega) hD2Pos
          · -- Both `a.suS ≤ 2` and `b.suS ≤ 2`, and `u1_a + u1_b ≥ 1`!
            have hU1Ge1 : 1 ≤ fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a +
                fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b := by omega
            by_cases hUaPos : 1 ≤ fUniqueDead ((dead.map Prod.fst).filter (fun id => !b.usesVar id)) a
            · have hD1Pos : 1 ≤ (deadUsed.filter (fun p => !b.usesVar p.1)).length := by
                have hS := fUniqueDead_le_length ((deadUsed.filter (fun p => !b.usesVar p.1)).map Prod.fst) a
                simp only [List.length_map] at hS; omega
              rcases hSubPools a b (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) with
                ⟨_, hVars1, hMem1⟩
              have hSuA' : a.suS ((keep ++ deadUsed.filter (fun p => b.usesVar p.1) ++
                  (deadUsed.filter (fun p => !b.usesVar p.1)).filter (fun p => a.usesVar p.1)).map Prod.fst) ≤
                  (free' ++ ((deadUsed.filter (fun p => !b.usesVar p.1)).filter (fun p => !a.usesVar p.1)).map Prod.snd).length := by
                have := suS_mono_used cached _ a (fun id hi hc => by rw [← hMem1 id hi]; exact hc)
                simp only [List.length_append]; omega
              exact hTryAB (compileDestructive_of_suS _ _ _ a hVars1 hSuA') (by omega) hD1Pos
            · have hUbPos : 1 ≤ fUniqueDead ((dead.map Prod.fst).filter (fun id => !a.usesVar id)) b := by omega
              have hD2Pos : 1 ≤ (deadUsed.filter (fun p => !a.usesVar p.1)).length := by
                have hS := fUniqueDead_le_length ((deadUsed.filter (fun p => !a.usesVar p.1)).map Prod.fst) b
                simp only [List.length_map] at hS; omega
              rcases hSubPools b a (fun id h => by simp [FExpr.usesVar, h]) (fun id h => by simp [FExpr.usesVar, h]) with
                ⟨_, hVars1, hMem1⟩
              have hSuB' : b.suS ((keep ++ deadUsed.filter (fun p => a.usesVar p.1) ++
                  (deadUsed.filter (fun p => !a.usesVar p.1)).filter (fun p => b.usesVar p.1)).map Prod.fst) ≤
                  (free' ++ ((deadUsed.filter (fun p => !a.usesVar p.1)).filter (fun p => !b.usesVar p.1)).map Prod.snd).length := by
                have := suS_mono_used cached _ b (fun id hi hc => by rw [← hMem1 id hi]; exact hc)
                simp only [List.length_append]; omega
              exact hTryBA (compileDestructive_of_suS _ _ _ b hVars1 hSuB') (by omega) hD2Pos

/-- Exact algebraic bound `fSuWeight ≤ 2 * fLeaves - 2 * usedCount + fUniqueDead`!
    Immediately discharges `W ≤ 7 + u1` whenever `usedCount ≥ 5` and `fLeaves ≤ 8`! -/
theorem fSuWeight_le_two_leaves_sub_two_used_add_unique
    (e : FExpr) (keep dead : List (Nat × Nat))
    (hDeadFstNd : (dead.map Prod.fst).Nodup) :
    let deadUsed := dead.filter (fun p => e.usesVar p.1)
    let cached := (keep ++ deadUsed).map Prod.fst
    fSuWeight cached e + 2 * deadUsed.length ≤ 2 * fLeaves e + fUniqueDead (dead.map Prod.fst) e := by
  dsimp only
  -- Every `p ∈ deadUsed` has `countVar p.1 e ≥ 1`; if `countVar ≠ 1`, then `countVar ≥ 2`!
  -- Also `fSuWeight cached e + (sum of countVar over deadUsed) ≤ 2 * fLeaves e`!
  have hWPlusSum : ∀ (ids : List Nat), ids.Nodup → (∀ id ∈ ids, ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst).contains id = true) →
      ∀ t : FExpr, fSuWeight ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst) t +
        (ids.map fun id => t.countVar id).sum ≤ 2 * fLeaves t := by
    intro ids hNd hAllIn t
    induction t with
    | lit _ | param _ =>
      have hZ : ∀ l : List Nat, (l.map fun _ => (0 : Nat)).sum = 0 := by intro l; induction l <;> simp [*]
      simp only [fSuWeight, FExpr.countVar, hZ, fLeaves]; omega
    | lvar x =>
      simp only [fSuWeight, fLeaves]
      by_cases hxIn : x ∈ ids
      · have hC : ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst).contains x = true := hAllIn x hxIn
        simp only [hC, ↓reduceIte]
        have hSum1 : (ids.map fun id => (FExpr.lvar x).countVar id).sum ≤ 1 := by
          have := countVar_sum_le_leaves ids hNd (.lvar x); simpa [fLeaves] using this
        omega
      · have hSum0 : ∀ l : List Nat, x ∉ l → (l.map fun id => (FExpr.lvar x).countVar id).sum = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hN
            have hNe : x ≠ y := fun he => hN (he ▸ List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons, FExpr.countVar, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihy (fun hm => hN (List.mem_cons_of_mem _ hm))
        rw [hSum0 ids hxIn]; split <;> omega
    | bin _ a b iha ihb =>
      simp only [fSuWeight, fLeaves]
      have hSplit : ∀ l : List Nat, (l.map fun id => a.countVar id + b.countVar id).sum =
          (l.map fun id => a.countVar id).sum + (l.map fun id => b.countVar id).sum := by
        intro l; induction l with
        | nil => rfl
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
      simp only [FExpr.countVar, hSplit]; omega
  let duIds := (dead.filter (fun p => e.usesVar p.1)).map Prod.fst
  have hDuNd : duIds.Nodup := by
    have hGen : ∀ (p : Nat × Nat → Bool) (xs : List (Nat × Nat)), (xs.map Prod.fst).Nodup → ((xs.filter p).map Prod.fst).Nodup := by
      intro p xs; induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons hd tl ih =>
        intro hN
        simp only [List.map_cons] at hN
        rcases List.nodup_cons.mp hN with ⟨hNot, hTl⟩
        simp only [List.filter_cons]
        cases p hd
        · exact ih hTl
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hTl⟩
          rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
          exact hNot (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
    exact hGen _ dead hDeadFstNd
  have hAllIn : ∀ id ∈ duIds, ((keep ++ dead.filter (fun p => e.usesVar p.1)).map Prod.fst).contains id = true := by
    intro id hid
    rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)
  have hMain := hWPlusSum duIds hDuNd hAllIn e
  -- Now relate `2 * duIds.length ≤ (duIds.map (e.countVar)).sum + fUniqueDead (dead.map Prod.fst) e`!
  have hCountGe : ∀ l : List Nat, (∀ id ∈ l, 1 ≤ e.countVar id) →
      2 * l.length ≤ (l.map fun id => e.countVar id).sum + (l.filter (fun id => e.countVar id == 1)).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hAll
      have hx := hAll x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h1 : e.countVar x = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; omega
  have hDuPos : ∀ id ∈ duIds, 1 ≤ e.countVar id := by
    intro id hid
    rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
    exact (countVar_pos_iff p.1 e).mpr (List.mem_filter.mp hp).2
  have hGe := hCountGe duIds hDuPos
  have hFiltLe : (duIds.filter (fun id => e.countVar id == 1)).length ≤ fUniqueDead (dead.map Prod.fst) e := by
    unfold fUniqueDead
    refine nodup_sublist_len_le _ _ (nodup_filter _ hDuNd) ?_
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxDu, hxC⟩
    rcases List.mem_map.mp hxDu with ⟨p, hp, rfl⟩
    exact List.mem_filter.mpr ⟨(mem_dedupNat p.1 _).mpr (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩), hxC⟩
  have hLenEq : duIds.length = (dead.filter (fun p => e.usesVar p.1)).length := List.length_map ..
  omega

/-- Universal `≤ 768` word-length bound for ANY successful `compileNormalizedFieldRaw defs ret`
    when `defs.length ≤ 7` and every expression has `size ≤ 15`! -/
private theorem subtreesFor_size_le (id6 : Nat) :
    ∀ (e : FExpr) (sub ret' : FExpr), (sub, ret') ∈ subtreesFor id6 e →
      sub.size ≤ e.size ∧ ret'.size ≤ e.size
  | .lit _, _, _, h => by simp [subtreesFor] at h
  | .param _, _, _, h => by simp [subtreesFor] at h
  | .lvar _, _, _, h => by simp [subtreesFor] at h
  | .bin op a b, sub, ret', h => by
    simp only [subtreesFor, List.mem_append, List.mem_map] at h
    rcases h with (hSelf | ⟨⟨s, a'⟩, hA, hEq⟩) | ⟨⟨s, b'⟩, hB, hEq⟩
    · split at hSelf
      · simp only [List.mem_singleton, Prod.mk.injEq] at hSelf
        rcases hSelf with ⟨rfl, rfl⟩
        exact ⟨Nat.le_refl _, by simp [FExpr.size]; omega⟩
      · simp at hSelf
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      rcases subtreesFor_size_le id6 a s a' hA with ⟨h1, h2⟩
      exact ⟨by simp [FExpr.size]; omega, by simp [FExpr.size]; omega⟩
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      rcases subtreesFor_size_le id6 b s b' hB with ⟨h1, h2⟩
      exact ⟨by simp [FExpr.size]; omega, by simp [FExpr.size]; omega⟩

theorem compileNormalizedFieldRaw_len_le (defs : List (Nat × FExpr)) (ret : FExpr)
    (rOut : Nat) (ws : List (BitVec 32))
    (hLen : defs.length ≤ 7)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15)
    (hRetSize : ret.size ≤ 15)
    (hComp : compileNormalizedFieldRaw defs ret = some (rOut, ws)) :
    ws.length + 1 ≤ maxTraceVmProgOps := by
  unfold compileNormalizedFieldRaw at hComp
  dsimp only at hComp
  let isZ (d : Nat × FExpr) : Bool := d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)
  generalize hZDef : defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)) = zDefs at hComp
  generalize hMDef : defs.filter (fun d => !(d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))) = mDefs at hComp
  have hZSize : ∀ z ∈ zDefs, z.2.size ≤ 15 := fun z hz => hDefsSize z (List.mem_filter.mp (hZDef ▸ hz)).1
  have hMSize : ∀ m ∈ mDefs, m.2.size ≤ 15 := fun m hm => hDefsSize m (List.mem_filter.mp (hMDef ▸ hm)).1
  have hZMLen : zDefs.length + mDefs.length = defs.length := by
    rw [← hZDef, ← hMDef]; exact length_filter_plus_not isZ defs
  have hInlSize : ∀ e : FExpr, e.size ≤ 15 → (e.inlineMap zDefs).size ≤ 127 := by
    intro e he
    have h1 := inlineMap_size_le zDefs hZSize e
    have h2 := (fLeaves_le_eight_of_size_le_16 e (by omega)).1
    omega
  have hSumLe : ∀ (ds : List (Nat × FExpr)) (k : Nat), (∀ d ∈ ds, d.2.size ≤ k) →
      (ds.map fun d => d.2.size).sum ≤ ds.length * k := by
    intro ds k; induction ds with
    | nil => intro _; simp
    | cons d rest ih =>
      intro hAll
      have h1 := hAll d (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  split at hComp
  · rename_i res hInlEq
    simp only [Option.some.injEq] at hComp; subst hComp
    by_cases hCondB : (zDefs.length ≥ 4 && mDefs.length ≤ 3) = true
    · have hCond : zDefs.length ≥ 4 ∧ mDefs.length ≤ 3 := by simpa using hCondB
      simp only [hCondB, ↓reduceIte] at hInlEq
      split at hInlEq
      · rename_i pr hDirEq
        simp only [Option.some.injEq] at hInlEq; subst hInlEq
        generalize hInlMDef : ((mDefs.filter (fun (d : Nat × FExpr) => !d.2.hasAnyVar (mDefs.map Prod.fst) && (d.2.inlineMap zDefs).suS [] == 7) ++
              mDefs.filter (fun (d : Nat × FExpr) => !(!d.2.hasAnyVar (mDefs.map Prod.fst) && (d.2.inlineMap zDefs).suS [] == 7))).map
              fun x => (x.1, x.2.inlineMap zDefs)) = inlinedM at hDirEq
        have hInlMLen : inlinedM.length = mDefs.length := by
          rw [← hInlMDef, List.length_map, List.length_append, length_filter_plus_not]
        have hInlMSize : ∀ d ∈ inlinedM, d.2.size ≤ 127 := by
          intro d hd; rw [← hInlMDef] at hd
          rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact hInlSize p.2 (hMSize p (List.mem_filter.mp hp).1)
          · exact hInlSize p.2 (hMSize p (List.mem_filter.mp hp).1)
        cases hCP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] inlinedM with
        | none => rw [hCP] at hDirEq; cases hDirEq
        | some p1 =>
          rcases p1 with ⟨liveM, freeM, wM⟩; rw [hCP] at hDirEq; dsimp only at hDirEq
          cases hCD : compileDestructive [] liveM freeM (ret.inlineMap zDefs) with
          | none => rw [hCD] at hDirEq; cases hDirEq
          | some p2 =>
            rcases p2 with ⟨rr, wr⟩; rw [hCD] at hDirEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hDirEq; rcases hDirEq with ⟨rfl, rfl⟩
            have hwM := compileDefsPrefix_len_le _ _ _ _ _ _ hCP
            have hS := hSumLe inlinedM 127 hInlMSize
            have hwR := compileDestructive_len_le_size _ _ _ _ _ _ hCD
            have hRetI := hInlSize ret hRetSize
            simp only [List.length_append, maxTraceVmProgOps]; omega
      · cases hM : mDefs with
        | nil => rw [hM] at hInlEq; cases hInlEq
        | cons d0 r0 =>
          cases r0 with
          | nil => rw [hM] at hInlEq; cases hInlEq
          | cons d1 r1 =>
            cases r1 with
            | nil => rw [hM] at hInlEq; cases hInlEq
            | cons d2 r2 =>
              cases r2 with
              | cons _ _ => rw [hM] at hInlEq; cases hInlEq
              | nil =>
                rw [hM] at hInlEq; dsimp only at hInlEq
                cases hCP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] (zDefs ++ [d0, d1]) with
                | none => rw [hCP] at hInlEq; cases hInlEq
                | some p1 =>
                  rcases p1 with ⟨live6, free6, wPref6⟩; rw [hCP] at hInlEq; dsimp only at hInlEq
                  cases hCD2 : compileDestructive _ _ free6 d2.2 with
                  | none => rw [hCD2] at hInlEq; cases hInlEq
                  | some p2 =>
                    rcases p2 with ⟨r2raw, w2raw⟩; rw [hCD2] at hInlEq; dsimp only at hInlEq
                    cases hMat : materializeOutside _ r2raw w2raw with
                    | none => rw [hMat] at hInlEq; cases hInlEq
                    | some p3 =>
                      rcases p3 with ⟨r2, w2⟩; rw [hMat] at hInlEq; dsimp only at hInlEq
                      cases hCDR : compileDestructive [] _ _ (ret.inlineMap zDefs) with
                      | none => rw [hCDR] at hInlEq; cases hInlEq
                      | some p4 =>
                        rcases p4 with ⟨rr, wr⟩; rw [hCDR] at hInlEq
                        simp only [Option.some.injEq, Prod.mk.injEq] at hInlEq; rcases hInlEq with ⟨rfl, rfl⟩
                        have hPrefSize : ∀ d ∈ zDefs ++ [d0, d1], d.2.size ≤ 15 := by
                          intro d hd; rcases List.mem_append.mp hd with hd | hd
                          · exact hZSize d hd
                          · exact hMSize d (by rw [hM]; simp at hd ⊢; rcases hd with rfl | rfl <;> simp)
                        have hwP := compileDefsPrefix_len_le _ _ _ _ _ _ hCP
                        have hSP := hSumLe (zDefs ++ [d0, d1]) 15 hPrefSize
                        have hd2Size : d2.2.size ≤ 15 := hMSize d2 (by rw [hM]; simp)
                        have hw2raw := compileDestructive_len_le_size _ _ _ _ _ _ hCD2
                        have hw2 := materializeOutside_len_le _ _ _ _ _ hMat
                        have hwR := compileDestructive_len_le_size _ _ _ _ _ _ hCDR
                        have hRetI := hInlSize ret hRetSize
                        simp only [List.length_append, List.length_cons, List.length_nil, maxTraceVmProgOps] at hwP hSP hZMLen hM ⊢
                        rw [hM] at hZMLen; simp only [List.length_cons, List.length_nil] at hZMLen
                        omega
    · have hCondF : (zDefs.length ≥ 4 && mDefs.length ≤ 3) = false := Bool.eq_false_iff.mpr hCondB
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hInlEq; cases hInlEq
  · generalize hOrdDef : zDefs ++ mDefs = ordered at hComp
    have hOrdLen : ordered.length = defs.length := by
      rw [← hOrdDef, List.length_append]; exact hZMLen
    have hOrdSize : ∀ d ∈ ordered, d.2.size ≤ 15 := by
      intro d hd; rw [← hOrdDef] at hd; rcases List.mem_append.mp hd with hd | hd
      · exact hZSize d hd
      · exact hMSize d hd
    split at hComp
    · rename_i hLe6
      cases hCP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] ordered with
      | none => rw [hCP] at hComp; cases hComp
      | some p1 =>
        rcases p1 with ⟨live, free, wDefs⟩; rw [hCP] at hComp; dsimp only at hComp
        cases hCD : compileDestructive [] live free ret with
        | none => rw [hCD] at hComp; cases hComp
        | some p2 =>
          rcases p2 with ⟨rRet, wRet⟩; rw [hCD] at hComp
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
          have hwD := compileDefsPrefix_len_le _ _ _ _ _ _ hCP
          have hSD := hSumLe ordered 15 hOrdSize
          have hwR := compileDestructive_len_le_size _ _ _ _ _ _ hCD
          simp only [List.length_append, maxTraceVmProgOps]; omega
    · split at hComp
      · rename_i resL7 hL7
        simp only [Option.some.injEq] at hComp; subst hComp
        cases hCP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] ordered with
        | none => rw [hCP] at hL7; cases hL7
        | some p1 =>
          rcases p1 with ⟨live7, free7, wDefs7⟩; rw [hCP] at hL7; dsimp only at hL7
          cases hCD : compileDestructive [] live7 free7 ret with
          | none => rw [hCD] at hL7; cases hL7
          | some p2 =>
            rcases p2 with ⟨rRet, wRet⟩; rw [hCD] at hL7
            simp only [Option.some.injEq, Prod.mk.injEq] at hL7; rcases hL7 with ⟨rfl, rfl⟩
            have hwD := compileDefsPrefix_len_le _ _ _ _ _ _ hCP
            have hSD := hSumLe ordered 15 hOrdSize
            have hwR := compileDestructive_len_le_size _ _ _ _ _ _ hCD
            simp only [List.length_append, maxTraceVmProgOps]; omega
      · cases hGet6 : ordered[6]? with
        | none => rw [hGet6] at hComp; cases hComp
        | some d6 =>
          rcases d6 with ⟨id6, rhs6⟩
          cases hCP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] (ordered.take 6) with
          | none => rw [hGet6, hCP] at hComp; cases hComp
          | some p1 =>
            rcases p1 with ⟨live6, free6, wPref6⟩
            rw [hGet6, hCP] at hComp; dsimp only at hComp
            have hPref6Len : wPref6.length ≤ 90 := by
              have hwP := compileDefsPrefix_len_le _ _ _ _ _ _ hCP
              have hSP := hSumLe (ordered.take 6) 15 (fun d hd => hOrdSize d (List.mem_of_mem_take hd))
              have hTL : (ordered.take 6).length ≤ 6 := List.length_take_le 6 ordered
              omega
            have hd6Size : rhs6.size ≤ 15 := by
              have := List.getElem?_eq_some_iff.mp hGet6
              rcases this with ⟨hLt, hEq⟩
              exact hOrdSize (id6, rhs6) (hEq ▸ List.getElem_mem hLt)
            have hVictimLen : ∀ (vList : List (Nat × Nat)) (rV : Nat) (wV : List (BitVec 32)),
                compileWithVictim ordered id6 rhs6 live6 free6 ret (maxTraceVmProgOps - 1 - wPref6.length) vList = some (rV, wV) →
                wV.length ≤ maxTraceVmProgOps - 1 - wPref6.length := by
              intro vList; induction vList with
              | nil => intro _ _ h; simp [compileWithVictim] at h
              | cons v vrest ihv =>
                intro rV wV hV
                unfold compileWithVictim at hV; dsimp only at hV
                cases h1 : compileDestructive _ _ _ rhs6 with
                | none => rw [h1] at hV; exact ihv _ _ hV
                | some p1 =>
                  rcases p1 with ⟨r6raw, w6raw⟩; rw [h1] at hV; dsimp only at hV
                  cases h2 : materializeOutside _ r6raw w6raw with
                  | none => rw [h2] at hV; exact ihv _ _ hV
                  | some p2 =>
                    rcases p2 with ⟨r6, w6⟩; rw [h2] at hV; dsimp only at hV
                    cases h3 : compileRetGeneral 2 ordered [] _ _ ret with
                    | none => rw [h3] at hV; exact ihv _ _ hV
                    | some p3 =>
                      rcases p3 with ⟨rRet, wRet⟩; rw [h3] at hV; dsimp only at hV
                      split at hV
                      · rename_i hB; simp only [Option.some.injEq, Prod.mk.injEq] at hV; rcases hV with ⟨rfl, rfl⟩; exact hB
                      · exact ihv _ _ hV
            generalize hAtt1Eq : (if (!ret.usesVar id6) = true then compileDestructive [] live6 free6 ret else _) = att1 at hComp
            cases att1 with
            | some pA =>
              rcases pA with ⟨rRet, wTail⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
              have hwTail : wTail.length ≤ 31 := by
                by_cases hu : (!ret.usesVar id6) = true
                · simp only [hu, ↓reduceIte] at hAtt1Eq
                  have := compileDestructive_len_le_size _ _ _ _ _ _ hAtt1Eq; omega
                · have huf : (!ret.usesVar id6) = false := Bool.eq_false_iff.mpr hu
                  simp only [huf, Bool.false_eq_true, ↓reduceIte] at hAtt1Eq
                  cases h1 : compileDestructive _ _ free6 rhs6 with
                  | none => rw [h1] at hAtt1Eq; cases hAtt1Eq
                  | some p1 =>
                    rcases p1 with ⟨r6raw, w6raw⟩; rw [h1] at hAtt1Eq; dsimp only at hAtt1Eq
                    cases h2 : materializeOutside _ r6raw w6raw with
                    | none => rw [h2] at hAtt1Eq; cases hAtt1Eq
                    | some p2 =>
                      rcases p2 with ⟨r6, w6⟩; rw [h2] at hAtt1Eq; dsimp only at hAtt1Eq
                      cases h3 : compileDestructive [] _ _ ret with
                      | none => rw [h3] at hAtt1Eq; cases hAtt1Eq
                      | some p3 =>
                        rcases p3 with ⟨rr, wr⟩; rw [h3] at hAtt1Eq
                        simp only [Option.some.injEq, Prod.mk.injEq] at hAtt1Eq; rcases hAtt1Eq with ⟨rfl, rfl⟩
                        have h1L := compileDestructive_len_le_size _ _ _ _ _ _ h1
                        have h2L := materializeOutside_len_le _ _ _ _ _ h2
                        have h3L := compileDestructive_len_le_size _ _ _ _ _ _ h3
                        simp only [List.length_append]; omega
              simp only [List.length_append, maxTraceVmProgOps]; omega
            | none =>
              dsimp only at hComp
              cases hPC : tryPreContract id6 rhs6 live6 free6 ret with
              | some pC =>
                rcases pC with ⟨rRet, wTail⟩; rw [hPC] at hComp
                simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
                unfold tryPreContract at hPC
                rcases List.findSome?_eq_some_iff.mp hPC with ⟨l1, ⟨sub, ret'⟩, l2, hSplit, hBody, _⟩
                have hSubSz := subtreesFor_size_le id6 ret sub ret' (by rw [hSplit]; simp)
                dsimp only at hBody
                cases hCS : compileDestructive _ _ free6 sub with
                | none => rw [hCS] at hBody; cases hBody
                | some pS =>
                  rcases pS with ⟨rSR, wSR⟩; rw [hCS] at hBody; dsimp only at hBody
                  cases hMS : materializeOutside _ rSR wSR with
                  | none => rw [hMS] at hBody; cases hBody
                  | some pS2 =>
                    rcases pS2 with ⟨rS, wS⟩; rw [hMS] at hBody; dsimp only at hBody
                    cases hC6 : compileDestructive _ _ _ rhs6 with
                    | none => rw [hC6] at hBody; cases hBody
                    | some p6 =>
                      rcases p6 with ⟨r6R, w6R⟩; rw [hC6] at hBody; dsimp only at hBody
                      cases hM6 : materializeOutside _ r6R w6R with
                      | none => rw [hM6] at hBody; cases hBody
                      | some p62 =>
                        rcases p62 with ⟨r6, w6⟩; rw [hM6] at hBody; dsimp only at hBody
                        cases hCR : compileDestructive [] _ _ ret' with
                        | none => rw [hCR] at hBody; cases hBody
                        | some pR =>
                          rcases pR with ⟨rR, wR⟩; rw [hCR] at hBody
                          simp only [Option.some.injEq, Prod.mk.injEq] at hBody; rcases hBody with ⟨rfl, rfl⟩
                          have h1 := compileDestructive_len_le_size _ _ _ _ _ _ hCS
                          have h2 := materializeOutside_len_le _ _ _ _ _ hMS
                          have h3 := compileDestructive_len_le_size _ _ _ _ _ _ hC6
                          have h4 := materializeOutside_len_le _ _ _ _ _ hM6
                          have h5 := compileDestructive_len_le_size _ _ _ _ _ _ hCR
                          simp only [List.length_append, maxTraceVmProgOps]; omega
              | none =>
                rw [hPC] at hComp; dsimp only at hComp
                cases hTS : tryTwoSplit ordered id6 rhs6 ret with
                | some resTS =>
                  rw [hTS] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                  unfold tryTwoSplit at hTS
                  cases hGet5 : ordered[5]? with
                  | none => rw [hGet5] at hTS; cases hTS
                  | some d5 =>
                    rcases d5 with ⟨id5, rhs5⟩
                    cases ret with
                    | lit _ | param _ | lvar _ => rw [hGet5] at hTS; cases hTS
                    | bin op a b =>
                      rw [hGet5] at hTS; dsimp only at hTS
                      have hd5Size : rhs5.size ≤ 15 := by
                        rcases List.getElem?_eq_some_iff.mp hGet5 with ⟨hLt, hEq⟩
                        exact hOrdSize (id5, rhs5) (hEq ▸ List.getElem_mem hLt)
                      have hIn8Len : ∀ e r1 w1, e.size ≤ 15 → compileIn8 (ordered.take 6) id6 rhs6 e = some (r1, w1) → w1.length ≤ 121 := by
                        intro e r1 w1 heSz h8; unfold compileIn8 at h8; dsimp only at h8
                        cases hP : compileDefsPrefix [] [0, 1, 2, 3, 4, 5, 6, 7] (ordered.take 6) with
                        | none => rw [hP] at h8; cases h8
                        | some pP =>
                          rcases pP with ⟨l6, f6, wp6⟩; rw [hP] at h8; dsimp only at h8
                          have hwp6 : wp6.length ≤ 90 := by
                            have := compileDefsPrefix_len_le _ _ _ _ _ _ hP
                            have := hSumLe (ordered.take 6) 15 (fun d hd => hOrdSize d (List.mem_of_mem_take hd))
                            have := List.length_take_le 6 ordered; omega
                          split at h8
                          · cases hE : compileDestructive [] l6 f6 e with
                            | none => rw [hE] at h8; cases h8
                            | some pE =>
                              rcases pE with ⟨rE, wE⟩; rw [hE] at h8
                              simp only [Option.some.injEq, Prod.mk.injEq] at h8; rcases h8 with ⟨rfl, rfl⟩
                              have := compileDestructive_len_le_size _ _ _ _ _ _ hE
                              simp only [List.length_append]; omega
                          · cases h6 : compileDestructive _ _ f6 rhs6 with
                            | none => rw [h6] at h8; cases h8
                            | some p6 =>
                              rcases p6 with ⟨r6R, w6R⟩; rw [h6] at h8; dsimp only at h8
                              cases hM : materializeOutside _ r6R w6R with
                              | none => rw [hM] at h8; cases h8
                              | some pM =>
                                rcases pM with ⟨r6, w6⟩; rw [hM] at h8; dsimp only at h8
                                cases hE : compileDestructive [] _ _ e with
                                | none => rw [hE] at h8; cases h8
                                | some pE =>
                                  rcases pE with ⟨rE, wE⟩; rw [hE] at h8
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h8; rcases h8 with ⟨rfl, rfl⟩
                                  have := compileDestructive_len_le_size _ _ _ _ _ _ h6
                                  have := materializeOutside_len_le _ _ _ _ _ hM
                                  have := compileDestructive_len_le_size _ _ _ _ _ _ hE
                                  simp only [List.length_append]; omega
                      have hIn7Len : ∀ e k1 f7 r2 w2, e.size ≤ 15 → compileIn7 (ordered.take 5) id5 rhs5 k1 f7 e = some (r2, w2) → w2.length ≤ 106 := by
                        intro e k1 f7 r2 w2 heSz h7; unfold compileIn7 at h7
                        cases hP : compileDefsPrefix k1 f7 (ordered.take 5) with
                        | none => rw [hP] at h7; cases h7
                        | some pP =>
                          rcases pP with ⟨l5, f5, wp5⟩; rw [hP] at h7; dsimp only at h7
                          have hwp5 : wp5.length ≤ 75 := by
                            have := compileDefsPrefix_len_le _ _ _ _ _ _ hP
                            have := hSumLe (ordered.take 5) 15 (fun d hd => hOrdSize d (List.mem_of_mem_take hd))
                            have := List.length_take_le 5 ordered; omega
                          split at h7
                          · cases hE : compileDestructive k1 _ f5 e with
                            | none => rw [hE] at h7; cases h7
                            | some pE =>
                              rcases pE with ⟨rE, wE⟩; rw [hE] at h7
                              simp only [Option.some.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨rfl, rfl⟩
                              have := compileDestructive_len_le_size _ _ _ _ _ _ hE
                              simp only [List.length_append]; omega
                          · cases h5 : compileDestructive _ _ f5 rhs5 with
                            | none => rw [h5] at h7; cases h7
                            | some p5 =>
                              rcases p5 with ⟨r5R, w5R⟩; rw [h5] at h7; dsimp only at h7
                              cases hM : materializeOutside _ r5R w5R with
                              | none => rw [hM] at h7; cases h7
                              | some pM =>
                                rcases pM with ⟨r5, w5⟩; rw [hM] at h7; dsimp only at h7
                                cases hE : compileDestructive k1 _ _ e with
                                | none => rw [hE] at h7; cases h7
                                | some pE =>
                                  rcases pE with ⟨rE, wE⟩; rw [hE] at h7
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨rfl, rfl⟩
                                  have := compileDestructive_len_le_size _ _ _ _ _ _ h5
                                  have := materializeOutside_len_le _ _ _ _ _ hM
                                  have := compileDestructive_len_le_size _ _ _ _ _ _ hE
                                  simp only [List.length_append]; omega
                      have haSz : a.size ≤ 15 := by simp [FExpr.size] at hRetSize; omega
                      have hbSz : b.size ≤ 15 := by simp [FExpr.size] at hRetSize; omega
                      split at hTS
                      · rename_i resAB hAB; simp only [Option.some.injEq] at hTS; subst hTS
                        cases h1 : compileIn8 (ordered.take 6) id6 rhs6 a with
                        | none => rw [h1] at hAB; cases hAB
                        | some p1 =>
                          rcases p1 with ⟨r1, w1⟩; rw [h1] at hAB; dsimp only at hAB
                          cases h2 : compileIn7 (ordered.take 5) id5 rhs5 [(9999, r1)] _ b with
                          | none => rw [h2] at hAB; cases hAB
                          | some p2 =>
                            rcases p2 with ⟨r2, w2⟩; rw [h2] at hAB
                            simp only [Option.some.injEq, Prod.mk.injEq] at hAB; rcases hAB with ⟨rfl, rfl⟩
                            have := hIn8Len a r1 w1 haSz h1
                            have := hIn7Len b [(9999, r1)] _ r2 w2 hbSz h2
                            simp only [List.length_append, List.length_singleton, maxTraceVmProgOps]; omega
                      · cases h1 : compileIn8 (ordered.take 6) id6 rhs6 b with
                        | none => rw [h1] at hTS; cases hTS
                        | some p1 =>
                          rcases p1 with ⟨r1, w1⟩; rw [h1] at hTS; dsimp only at hTS
                          cases h2 : compileIn7 (ordered.take 5) id5 rhs5 [(9999, r1)] _ a with
                          | none => rw [h2] at hTS; cases hTS
                          | some p2 =>
                            rcases p2 with ⟨r2, w2⟩; rw [h2] at hTS
                            simp only [Option.some.injEq, Prod.mk.injEq] at hTS; rcases hTS with ⟨rfl, rfl⟩
                            have := hIn8Len b r1 w1 hbSz h1
                            have := hIn7Len a [(9999, r1)] _ r2 w2 haSz h2
                            simp only [List.length_append, List.length_singleton, maxTraceVmProgOps]; omega
                | none =>
                  rw [hTS] at hComp; dsimp only at hComp
                  cases hV : compileWithVictim ordered id6 rhs6 live6 free6 ret (maxTraceVmProgOps - 1 - wPref6.length) live6 with
                  | none => rw [hV] at hComp; cases hComp
                  | some pV =>
                    rcases pV with ⟨rRet, wTail⟩; rw [hV] at hComp
                    simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
                    have hVL := hVictimLen live6 rRet wTail hV
                    simp only [List.length_append, maxTraceVmProgOps] at hVL ⊢; omega

end Wrela.Proof.Epoch2.LowerGpuCompleteBase
