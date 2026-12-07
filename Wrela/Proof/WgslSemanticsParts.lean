/-
Stage D WGSL Emitted Source Compositional Parts (`Wrela.Proof.WgslSemanticsParts`).

Pure-Kernel Tier (zero `bv_decide`, zero `Lean.*`, zero `Mathlib.*`, zero `sorry`, zero wildcards).
Independently verified by BOTH `leanchecker-paranoid` AND `nanoda_bin`.
Provides reusable pre-verified normalized chunks (`bindingsClean`, `aluClean`, `execClean`),
the `HelperChunkOk` invariant, prefix-skip master theorems, and 3-decl SRAM stepping.
-/

import Wrela.Spec.WgslSemantics
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Proof.WgslSemanticsChunk

namespace Wrela.Proof.WgslSemanticsParts

open Wrela.Spec.Genesis
open Wrela.Spec.WgslVm
open Wrela.Spec.WgslSemantics
open Wrela.Impl.Wgsl.EmitWgsl
open Wrela.Proof.WgslSemanticsChunk

set_option maxRecDepth 8192

/-- O(N) linear-time ASCII codepoint list from `String.toByteArray`, avoiding O(N^2) `String.toList` kernel indexing. -/
def fastNats (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

theorem strToNats_eq_fastNats (s : String)
    (hAscii : s.toByteArray.data.toList.all (fun b => b.toNat < 128) = true) :
    strToNats s = fastNats s := by
  have hCharNat : ∀ (b : UInt8), b.toNat < 128 → (Char.ofNat b.toNat).toNat = b.toNat := by
    intro b hb
    have hVal : b.toNat < 0xd800 ∨ (0xdfff < b.toNat ∧ b.toNat < 0x110000) := Or.inl (by omega)
    unfold Char.ofNat Char.ofNatAux Char.toNat
    simp only [Nat.isValidChar, hVal, ↓reduceDIte]
    rfl
  have hFlat : ∀ (xs : List UInt8), xs.all (fun b => b.toNat < 128) = true →
      List.flatMap String.utf8EncodeChar (xs.map (fun b => Char.ofNat b.toNat)) = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.flatMap_cons]
      have hC := hCharNat b h.1
      have hUtf8 : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
        unfold String.utf8EncodeChar
        have hv : (Char.ofNat b.toNat).val.toNat ≤ 127 := by
          change (Char.ofNat b.toNat).toNat ≤ 127; omega
        simp only [hv, ↓reduceIte]
        congr 1
        apply UInt8.toNat_inj.mp
        change (Char.ofNat b.toNat).toNat % 256 = b.toNat
        rw [hC]; exact Nat.mod_eq_of_lt (by omega)
      rw [hUtf8, ih h.2]; rfl
  have hChars : (s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)).utf8Encode = s.toByteArray := by
    unfold List.utf8Encode
    rw [hFlat s.toByteArray.data.toList hAscii]
    cases hba : s.toByteArray with
    | mk data =>
      cases data with
      | mk l =>
        simp only [List.toByteArray]
        have hLoop : ∀ (xs : List UInt8) (acc : ByteArray),
            List.toByteArray.loop xs acc = ByteArray.mk ⟨acc.data.toList ++ xs⟩ := by
          intro xs
          induction xs with
          | nil => intro acc; cases acc with | mk d => cases d with | mk ls => simp [List.toByteArray.loop]
          | cons y ys ih =>
            intro acc
            simp only [List.toByteArray.loop, ih]
            cases acc with | mk d => cases d with | mk ls =>
              simp [ByteArray.push, Array.push, List.append_assoc]
        simpa using hLoop l ByteArray.empty
  have hsEq : s = String.ofList (s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)) := by
    have hInj : ∀ (a b : String), a.toByteArray = b.toByteArray → a = b := by
      intro a b hab
      cases a with | ofByteArray ba1 _ =>
      cases b with | ofByteArray ba2 _ =>
      cases hab; rfl
    exact hInj _ _ (by rw [String.toByteArray_ofList, hChars])
  unfold strToNats fastNats
  conv => lhs; rw [hsEq]
  rw [String.toList_ofList, List.map_map]
  have hMap : ∀ (xs : List UInt8), xs.all (fun b => b.toNat < 128) = true →
      xs.map (Char.toNat ∘ fun b => Char.ofNat b.toNat) = xs.map UInt8.toNat := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, Function.comp_apply, hCharNat b h.1, ih h.2]
  exact hMap s.toByteArray.data.toList hAscii

theorem skipBalancedAnglesNat_append_some (depth : Nat) (xs ys res : List Nat)
    (h : skipBalancedAnglesNat depth xs = some res) :
    skipBalancedAnglesNat depth (xs ++ ys) = some (res ++ ys) := by
  induction xs generalizing depth res with
  | nil => simp [skipBalancedAnglesNat] at h
  | cons c cs ih =>
    simp only [List.cons_append]
    unfold skipBalancedAnglesNat at h
    conv => lhs; rw [skipBalancedAnglesNat]
    cases hc1 : Nat.beq c 60 with
    | true =>
      simp only [hc1, ↓reduceIte] at h ⊢
      exact ih (depth + 1) res h
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hc2 : Nat.beq c 62 with
      | true =>
        simp only [hc2, ↓reduceIte] at h ⊢
        cases hd1 : Nat.beq depth 1 with
        | true =>
          simp only [hd1, ↓reduceIte] at h ⊢
          injection h with h; subst h; rfl
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (depth - 1) res h
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih depth res h

theorem getLast?_append_ne_nil (a b : List Nat) (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys => rfl
    | cons x2 xs2 =>
      simp only [List.cons_append, List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem strToNats_append (a b : String) :
    strToNats (a ++ b) = strToNats a ++ strToNats b := by
  simp only [strToNats, String.toList_append, List.map_append]

theorem strip_norm_append_semi_nl (a b a' : String)
    (hLast : (strToNats a).getLast? = some 10)
    (hStripA : stripWgslCommentsNat .normal [] (strToNats a) = some (strToNats a'))
    (hNormSplit : ∃ pre ws, strToNats a' = pre ++ 59 :: ws ∧ ws.all isWgslWsNat = true)
    (b' : List Nat) (hStripB : stripWgslCommentsNat .normal [] (strToNats b) = some b') :
    stripWgslCommentsNat .normal [] (strToNats (a ++ b)) = some (strToNats a' ++ b') ∧
    normalizeWgslWsNat false false [] (strToNats a' ++ b') =
      normalizeWgslWsNat false false [] (strToNats a') ++ normalizeWgslWsNat false false [] b' := by
  rw [strToNats_append, stripWgslCommentsNat_append_nl (strToNats a) (strToNats b) (strToNats a') hLast hStripA, hStripB]
  exact ⟨rfl, normalizeWgslWsNat_append_of_ends_nonword_ws (strToNats a') b' 59 ⟨rfl, rfl⟩ hNormSplit false false⟩

theorem strip_norm_append_brace_nl (a b a' : String)
    (hLast : (strToNats a).getLast? = some 10)
    (hStripA : stripWgslCommentsNat .normal [] (strToNats a) = some (strToNats a'))
    (hNormSplit : ∃ pre ws, strToNats a' = pre ++ 125 :: ws ∧ ws.all isWgslWsNat = true)
    (b' : List Nat) (hStripB : stripWgslCommentsNat .normal [] (strToNats b) = some b') :
    stripWgslCommentsNat .normal [] (strToNats (a ++ b)) = some (strToNats a' ++ b') ∧
    normalizeWgslWsNat false false [] (strToNats a' ++ b') =
      normalizeWgslWsNat false false [] (strToNats a') ++ normalizeWgslWsNat false false [] b' := by
  rw [strToNats_append, stripWgslCommentsNat_append_nl (strToNats a) (strToNats b) (strToNats a') hLast hStripA, hStripB]
  exact ⟨rfl, normalizeWgslWsNat_append_of_ends_nonword_ws (strToNats a') b' 125 ⟨rfl, rfl⟩ hNormSplit false false⟩

/-- Shared chunk summary for ANY clean normalized WGSL prefix `c` ending in `;` (`59`) or `}` (`125`)
    that has zero forbidden constructs, zero `@`, zero `var<workgroup>`, zero `var<storage`,
    zero `texture_`, zero barriers/loads, zero entrypoints, zero `prog_n`, and passes
    `checkUniformNoShadowSinglePass`. Proved ONCE for `fluxAluHelper`, `fluxExecProgHelper`,
    and `deckTrace` math helpers in `<= 350`-char slices! -/
structure HelperChunkOk (c : List Nat) (t : Nat) : Prop where
  termOk          : t = 59 ∨ t = 125
  lastTerm        : c.getLast? = some t
  noPriv          : natListContainsSub c (strToNats "var<private") = false
  noPtr           : natListContainsSub c (strToNats "ptr<") = false
  noEnable        : hasWordPrefixNat (strToNats "enable ") false c = false
  noRequires      : hasWordPrefixNat (strToNats "requires ") false c = false
  noAlias         : hasWordPrefixNat (strToNats "alias ") false c = false
  noStBar         : natListContainsSub c (strToNats "storageBarrier") = false
  noTxBar         : natListContainsSub c (strToNats "textureBarrier") = false
  noTxSt          : natListContainsSub c (strToNats "texture_storage_") = false
  noR32           : natListContainsSub c (strToNats "r32float") = false
  noProgN         : natListContainsSub c (strToNats "prog_n") = false
  balAngles       : allVarAnglesBalanced c = true
  noShadow        : checkUniformNoShadowSinglePass false 0 c = true
  noGroup         : natListContainsSub c (strToNats "@group(") = false
  noBinding       : natListContainsSub c (strToNats "@binding(") = false
  noStorage       : countSubNatAux (strToNats "var<storage") 0 c = 0
  noStorageR      : countSubNatAux (strToNats "var<storage,read>") 0 c = 0
  noStorageRW     : countSubNatAux (strToNats "var<storage,read_write>") 0 c = 0
  noTex           : countSubNatAux (strToNats "texture_") 0 c = 0
  noWg            : natListContainsSub c (strToNats "var<workgroup") = false
  noBar           : countSubNatAux (strToNats "workgroupBarrier()") 0 c = 0
  noWgLoad        : countSubNatAux (strToNats "workgroupUniformLoad(") 0 c = 0
  noCompAttr      : natListContainsSub c (strToNats "@compute@workgroup_size(") = false
  noCompute       : countSubNatAux (strToNats "@compute") 0 c = 0
  noVertex        : countSubNatAux (strToNats "@vertex") 0 c = 0
  noFragment      : countSubNatAux (strToNats "@fragment") 0 c = 0
  noMain          : countSubNatAux (strToNats "fn main(") 0 c = 0
  noG0B0          : countSubNatAux (strToNats "@group(0)@binding(0)") 0 c = 0
  noG1B0          : countSubNatAux (strToNats "@group(1)@binding(0)") 0 c = 0
  noPingIdx       : natListContainsSub c (strToNats "ping_in_slab[") = false

theorem helperChunkOk_append {a b : List Nat} {ta tb : Nat}
    (ha : HelperChunkOk a ta) (hb : HelperChunkOk b tb) :
    HelperChunkOk (a ++ b) tb := by
  have hTaNotWord : isWgslWordNat ta = false := by rcases ha.termOk with rfl | rfl <;> rfl
  have hNotMem : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → ta ∉ strToNats s := by
    intro s hs; rcases ha.termOk with rfl | rfl; exact hs.1; exact hs.2
  have hContains : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → strToNats s ≠ [] →
      natListContainsSub a (strToNats s) = false → natListContainsSub b (strToNats s) = false →
      natListContainsSub (a ++ b) (strToNats s) = false := by
    intro s hs hne h1 h2
    rw [natListContainsSub_append_term a b (strToNats s) ta ha.lastTerm (hNotMem s hs) hne, h1, h2]; rfl
  have hCount0 : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 a = 0 → countSubNatAux (strToNats s) 0 b = 0 →
      countSubNatAux (strToNats s) 0 (a ++ b) = 0 := by
    intro s hs hne h1 h2
    rw [countSubNatAux_append_term (strToNats s) a b ta ha.lastTerm (hNotMem s hs) hne, h1, h2]
  have hWord0 : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) →
      hasWordPrefixNat (strToNats s) false a = false → hasWordPrefixNat (strToNats s) false b = false →
      hasWordPrefixNat (strToNats s) false (a ++ b) = false := by
    intro s hs h1 h2
    rw [hasWordPrefixNat_append_term (strToNats s) a b ta ha.lastTerm hTaNotWord (hNotMem s hs) false, h1, h2]; rfl
  have hBalApp : allVarAnglesBalanced (a ++ b) = true := by
    have hGen : ∀ (x : List Nat), x.getLast? = some ta → allVarAnglesBalanced x = true →
        allVarAnglesBalanced (x ++ b) = allVarAnglesBalanced b := by
      intro x
      induction x with
      | nil => intro h; simp at h
      | cons c rest ih =>
        intro hL hBx
        have hTaIn : ta ∈ c :: rest := List.mem_of_getLast? hL
        have hNotVL : ta ∉ strToNats "var<" := hNotMem "var<" (by decide)
        have hSw := natListStartsWith_append_of_mem_not_mem (c :: rest) b (strToNats "var<") ta hTaIn hNotVL
        unfold allVarAnglesBalanced at hBx
        simp only [Bool.and_eq_true] at hBx
        simp only [List.cons_append] at hSw ⊢
        conv => lhs; rw [allVarAnglesBalanced]
        rw [hSw]
        have hHead : (if natListStartsWith (c :: rest) (strToNats "var<") = true then
            (skipBalancedAnglesNat 1 ((c :: (rest ++ b)).drop 4)).isSome else true) = true := by
          cases hV : natListStartsWith (c :: rest) (strToNats "var<") with
          | false => rfl
          | true =>
            simp only [hV, ↓reduceIte] at hBx ⊢
            have hGt4 : 4 < (c :: rest).length := natListStartsWith_len_lt (c :: rest) (strToNats "var<") ta hV hTaIn hNotVL
            have hDrop4 : (c :: (rest ++ b)).drop 4 = (c :: rest).drop 4 ++ b := by
              have := List.drop_append_of_le_length (l₁ := c :: rest) (l₂ := b) (i := 4) (by omega)
              simpa only [List.cons_append] using this
            rw [hDrop4]
            cases hSk : skipBalancedAnglesNat 1 ((c :: rest).drop 4) with
            | none =>
              have hSk' : skipBalancedAnglesNat 1 (rest.drop 3) = none := hSk
              simp [hSk'] at hBx
            | some res => rw [skipBalancedAnglesNat_append_some 1 _ b res hSk]; rfl
        rw [hHead, Bool.true_and]
        cases rest with
        | nil => rfl
        | cons c2 rest2 =>
          have hL' : (c2 :: rest2).getLast? = some ta := by simpa [List.getLast?_cons_cons] using hL
          exact ih hL' hBx.2
    rw [hGen a ha.lastTerm ha.balAngles, hb.balAngles]
  have hBNe : b ≠ [] := by intro h; have hl := hb.lastTerm; rw [h] at hl; cases hl
  exact {
    termOk      := hb.termOk
    lastTerm    := by rw [getLast?_append_ne_nil a b hBNe]; exact hb.lastTerm
    noPriv      := hContains "var<private" (by decide) (by decide) ha.noPriv hb.noPriv
    noPtr       := hContains "ptr<" (by decide) (by decide) ha.noPtr hb.noPtr
    noEnable    := hWord0 "enable " (by decide) ha.noEnable hb.noEnable
    noRequires  := hWord0 "requires " (by decide) ha.noRequires hb.noRequires
    noAlias     := hWord0 "alias " (by decide) ha.noAlias hb.noAlias
    noStBar     := hContains "storageBarrier" (by decide) (by decide) ha.noStBar hb.noStBar
    noTxBar     := hContains "textureBarrier" (by decide) (by decide) ha.noTxBar hb.noTxBar
    noTxSt      := hContains "texture_storage_" (by decide) (by decide) ha.noTxSt hb.noTxSt
    noR32       := hContains "r32float" (by decide) (by decide) ha.noR32 hb.noR32
    noProgN     := hContains "prog_n" (by decide) (by decide) ha.noProgN hb.noProgN
    balAngles   := hBalApp
    noShadow    := by rw [checkUniformNoShadow_append_term ta ha.termOk a b ha.lastTerm ha.noProgN ha.balAngles ha.noShadow]; exact hb.noShadow
    noGroup     := hContains "@group(" (by decide) (by decide) ha.noGroup hb.noGroup
    noBinding   := hContains "@binding(" (by decide) (by decide) ha.noBinding hb.noBinding
    noStorage   := hCount0 "var<storage" (by decide) (by decide) ha.noStorage hb.noStorage
    noStorageR  := hCount0 "var<storage,read>" (by decide) (by decide) ha.noStorageR hb.noStorageR
    noStorageRW := hCount0 "var<storage,read_write>" (by decide) (by decide) ha.noStorageRW hb.noStorageRW
    noTex       := hCount0 "texture_" (by decide) (by decide) ha.noTex hb.noTex
    noWg        := hContains "var<workgroup" (by decide) (by decide) ha.noWg hb.noWg
    noBar       := hCount0 "workgroupBarrier()" (by decide) (by decide) ha.noBar hb.noBar
    noWgLoad    := hCount0 "workgroupUniformLoad(" (by decide) (by decide) ha.noWgLoad hb.noWgLoad
    noCompAttr  := hContains "@compute@workgroup_size(" (by decide) (by decide) ha.noCompAttr hb.noCompAttr
    noCompute   := hCount0 "@compute" (by decide) (by decide) ha.noCompute hb.noCompute
    noVertex    := hCount0 "@vertex" (by decide) (by decide) ha.noVertex hb.noVertex
    noFragment  := hCount0 "@fragment" (by decide) (by decide) ha.noFragment hb.noFragment
    noMain      := hCount0 "fn main(" (by decide) (by decide) ha.noMain hb.noMain
    noG0B0      := hCount0 "@group(0)@binding(0)" (by decide) (by decide) ha.noG0B0 hb.noG0B0
    noG1B0      := hCount0 "@group(1)@binding(0)" (by decide) (by decide) ha.noG1B0 hb.noG1B0
    noPingIdx   := hContains "ping_in_slab[" (by decide) (by decide) ha.noPingIdx hb.noPingIdx
  }

/-- Bool checkable predicate matching `HelperChunkOk c t` for fast `decide` on short `<= 350`-char slices! -/
def helperChunkDec (c : List Nat) (t : Nat) : Bool :=
  (t == 59 || t == 125) &&
  c.getLast? == some t &&
  !natListContainsSub c (fastNats "var<private") &&
  !natListContainsSub c (fastNats "ptr<") &&
  !hasWordPrefixNat (fastNats "enable ") false c &&
  !hasWordPrefixNat (fastNats "requires ") false c &&
  !hasWordPrefixNat (fastNats "alias ") false c &&
  !natListContainsSub c (fastNats "storageBarrier") &&
  !natListContainsSub c (fastNats "textureBarrier") &&
  !natListContainsSub c (fastNats "texture_storage_") &&
  !natListContainsSub c (fastNats "r32float") &&
  !natListContainsSub c (fastNats "prog_n") &&
  allVarAnglesBalanced c &&
  checkUniformNoShadowSinglePass false 0 c &&
  !natListContainsSub c (fastNats "@group(") &&
  !natListContainsSub c (fastNats "@binding(") &&
  countSubNatAux (fastNats "var<storage") 0 c == 0 &&
  countSubNatAux (fastNats "var<storage,read>") 0 c == 0 &&
  countSubNatAux (fastNats "var<storage,read_write>") 0 c == 0 &&
  countSubNatAux (fastNats "texture_") 0 c == 0 &&
  !natListContainsSub c (fastNats "var<workgroup") &&
  countSubNatAux (fastNats "workgroupBarrier()") 0 c == 0 &&
  countSubNatAux (fastNats "workgroupUniformLoad(") 0 c == 0 &&
  !natListContainsSub c (fastNats "@compute@workgroup_size(") &&
  countSubNatAux (fastNats "@compute") 0 c == 0 &&
  countSubNatAux (fastNats "@vertex") 0 c == 0 &&
  countSubNatAux (fastNats "@fragment") 0 c == 0 &&
  countSubNatAux (fastNats "fn main(") 0 c == 0 &&
  countSubNatAux (fastNats "@group(0)@binding(0)") 0 c == 0 &&
  countSubNatAux (fastNats "@group(1)@binding(0)") 0 c == 0 &&
  !natListContainsSub c (fastNats "ping_in_slab[")

theorem helperChunkOk_of_dec {c : List Nat} {t : Nat} (h : helperChunkDec c t = true) :
    HelperChunkOk c t := by
  unfold helperChunkDec at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩,
    h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  have rwF : ∀ s : String, s.toByteArray.data.toList.all (fun b => b.toNat < 128) = true →
      strToNats s = fastNats s := fun s hs => strToNats_eq_fastNats s hs
  exact {
    termOk := h1, lastTerm := h2,
    noPriv := by rw [rwF _ (by decide)]; exact h3,
    noPtr := by rw [rwF _ (by decide)]; exact h4,
    noEnable := by rw [rwF _ (by decide)]; exact h5,
    noRequires := by rw [rwF _ (by decide)]; exact h6,
    noAlias := by rw [rwF _ (by decide)]; exact h7,
    noStBar := by rw [rwF _ (by decide)]; exact h8,
    noTxBar := by rw [rwF _ (by decide)]; exact h9,
    noTxSt := by rw [rwF _ (by decide)]; exact h10,
    noR32 := by rw [rwF _ (by decide)]; exact h11,
    noProgN := by rw [rwF _ (by decide)]; exact h12,
    balAngles := h13, noShadow := h14,
    noGroup := by rw [rwF _ (by decide)]; exact h15,
    noBinding := by rw [rwF _ (by decide)]; exact h16,
    noStorage := by rw [rwF _ (by decide)]; exact h17,
    noStorageR := by rw [rwF _ (by decide)]; exact h18,
    noStorageRW := by rw [rwF _ (by decide)]; exact h19,
    noTex := by rw [rwF _ (by decide)]; exact h20,
    noWg := by rw [rwF _ (by decide)]; exact h21,
    noBar := by rw [rwF _ (by decide)]; exact h22,
    noWgLoad := by rw [rwF _ (by decide)]; exact h23,
    noCompAttr := by rw [rwF _ (by decide)]; exact h24,
    noCompute := by rw [rwF _ (by decide)]; exact h25,
    noVertex := by rw [rwF _ (by decide)]; exact h26,
    noFragment := by rw [rwF _ (by decide)]; exact h27,
    noMain := by rw [rwF _ (by decide)]; exact h28,
    noG0B0 := by rw [rwF _ (by decide)]; exact h29,
    noG1B0 := by rw [rwF _ (by decide)]; exact h30,
    noPingIdx := by rw [rwF _ (by decide)]; exact h31
  }

/-- Shared properties of `computeBindingsHeader` (proved ONCE in 2 short slices). -/
def hdrPart1 : String :=
  "struct FrameUni {\n" ++
  "  resolution: vec4<f32>,\n" ++
  "  cam_pos: vec4<f32>,\n" ++
  "  cam_dir: vec4<f32>,\n" ++
  "  sun_dir: vec4<f32>,\n" ++
  "  time_scene: vec4<f32>,\n" ++
  "};\n\n" ++
  "struct DispatchUbo {\n" ++
  "  prog_off: u32,\n" ++
  "  prog_len: u32,\n" ++
  "  pass_id: u32,\n" ++
  "  flags: u32,\n" ++
  "  tile_x: u32,\n" ++
  "  tile_y: u32,\n" ++
  "  seed: u32,\n" ++
  "  pad0: u32,\n" ++
  "  params0: vec4<f32>,\n" ++
  "  params1: vec4<f32>,\n" ++
  "};\n\n"

def hdrPart2 : String :=
  "@group(0) @binding(0) var<storage, read> ro_slab: array<u32>;\n" ++
  "@group(0) @binding(1) var sdf_atlas_3d: texture_3d<f32>;\n" ++
  "@group(0) @binding(2) var mat_atlas_3d: texture_3d<f32>;\n" ++
  "@group(0) @binding(3) var bilinear_2d_array: texture_2d_array<f32>;\n" ++
  "@group(0) @binding(4) var smp_linear: sampler;\n" ++
  "@group(0) @binding(5) var<uniform> frame_uni: FrameUni;\n\n" ++
  "@group(1) @binding(0) var<storage, read> ping_in_slab: array<u32>;\n" ++
  "@group(1) @binding(1) var<storage, read_write> pong_out_slab: array<u32>;\n" ++
  "@group(1) @binding(2) var<storage, read_write> atomic_slab: array<atomic<u32>>;\n" ++
  "@group(1) @binding(3) var<uniform> dispatch_ubo: DispatchUbo;\n\n"

theorem computeBindingsHeader_eq : computeBindingsHeader = hdrPart1 ++ hdrPart2 := by
  unfold computeBindingsHeader hdrPart1 hdrPart2
  simp only [String.append_assoc]

def bindingsClean1 : List Nat := normalizeWgslWsNat false false [] (fastNats hdrPart1)
def bindingsClean2 : List Nat := normalizeWgslWsNat false false [] (fastNats hdrPart2)
def bindingsClean : List Nat := bindingsClean1 ++ bindingsClean2

theorem strToNats_hdrPart1 : strToNats hdrPart1 = fastNats hdrPart1 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_hdrPart2 : strToNats hdrPart2 = fastNats hdrPart2 := strToNats_eq_fastNats _ (by decide)

theorem bindings_strip_norm :
    stripWgslCommentsNat .normal [] (strToNats computeBindingsHeader) = some (strToNats computeBindingsHeader) ∧
    normalizeWgslWsNat false false [] (strToNats computeBindingsHeader) = bindingsClean := by
  rw [computeBindingsHeader_eq]
  have hLast1 : (strToNats hdrPart1).getLast? = some 10 := by rw [strToNats_hdrPart1]; decide
  have hStrip1 : stripWgslCommentsNat .normal [] (strToNats hdrPart1) = some (strToNats hdrPart1) := by
    rw [strToNats_hdrPart1]; decide
  have hStrip2 : stripWgslCommentsNat .normal [] (strToNats hdrPart2) = some (strToNats hdrPart2) := by
    rw [strToNats_hdrPart2]; decide
  have hSplit1 : ∃ pre ws, strToNats hdrPart1 = pre ++ 59 :: ws ∧ ws.all isWgslWsNat = true := by
    rw [strToNats_hdrPart1]
    exact ⟨(fastNats hdrPart1).take ((fastNats hdrPart1).length - 3), [10, 10], by decide, by decide⟩
  have h1 := strip_norm_append_semi_nl hdrPart1 hdrPart2 hdrPart1 hLast1 hStrip1 hSplit1 (strToNats hdrPart2) hStrip2
  rw [strToNats_append] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  rw [h1.2, strToNats_hdrPart1, strToNats_hdrPart2]; rfl

theorem bindings_ascii : (strToNats computeBindingsHeader).all isAllowedWgslCodepoint = true := by
  rw [computeBindingsHeader_eq, strToNats_append, List.all_append, strToNats_hdrPart1, strToNats_hdrPart2]
  have h1 : (fastNats hdrPart1).all isAllowedWgslCodepoint = true := by decide
  have h2 : (fastNats hdrPart2).all isAllowedWgslCodepoint = true := by decide
  rw [h1, h2]; rfl

theorem strip_norm_prepend_bindings (rest : String) (restS : List Nat)
    (hStrip : stripWgslCommentsNat .normal [] (strToNats rest) = some restS) :
    stripWgslCommentsNat .normal [] (strToNats (computeBindingsHeader ++ rest)) =
      some (strToNats computeBindingsHeader ++ restS) ∧
    normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ restS) =
      bindingsClean ++ normalizeWgslWsNat false false [] restS := by
  have hLast : (strToNats computeBindingsHeader).getLast? = some 10 := by
    rw [computeBindingsHeader_eq, strToNats_append, strToNats_hdrPart2,
        getLast?_append_ne_nil _ _ (by decide)]; decide
  have hSplit : ∃ pre ws, strToNats computeBindingsHeader = pre ++ 59 :: ws ∧ ws.all isWgslWsNat = true := by
    rw [computeBindingsHeader_eq, strToNats_append, strToNats_hdrPart1, strToNats_hdrPart2]
    exact ⟨fastNats hdrPart1 ++ (fastNats hdrPart2).take ((fastNats hdrPart2).length - 3), [10, 10], by
      have h2 : fastNats hdrPart2 = (fastNats hdrPart2).take ((fastNats hdrPart2).length - 3) ++ [59, 10, 10] := by decide
      rw [List.append_assoc, ← h2], by decide⟩
  have h := strip_norm_append_semi_nl computeBindingsHeader rest computeBindingsHeader hLast bindings_strip_norm.1 hSplit restS hStrip
  exact ⟨h.1, by rw [h.2, bindings_strip_norm.2]⟩

theorem bindings1_helper : HelperChunkOk bindingsClean1 59 :=
  helperChunkOk_of_dec (by decide)

theorem bindings2_checks :
    bindingsClean2.getLast? = some 59 ∧
    natListContainsSub bindingsClean2 (strToNats "var<private") = false ∧
    natListContainsSub bindingsClean2 (strToNats "ptr<") = false ∧
    hasWordPrefixNat (strToNats "enable ") false bindingsClean2 = false ∧
    hasWordPrefixNat (strToNats "requires ") false bindingsClean2 = false ∧
    hasWordPrefixNat (strToNats "alias ") false bindingsClean2 = false ∧
    natListContainsSub bindingsClean2 (strToNats "storageBarrier") = false ∧
    natListContainsSub bindingsClean2 (strToNats "textureBarrier") = false ∧
    natListContainsSub bindingsClean2 (strToNats "texture_storage_") = false ∧
    natListContainsSub bindingsClean2 (strToNats "r32float") = false ∧
    natListContainsSub bindingsClean2 (strToNats "prog_n") = false ∧
    allVarAnglesBalanced bindingsClean2 = true ∧
    checkUniformNoShadowSinglePass false 0 bindingsClean2 = true ∧
    checkBindingsSinglePass 2 0 0 bindingsClean2 = true ∧
    countSubNatAux (strToNats "var<storage") 0 bindingsClean2 = 4 ∧
    countSubNatAux (strToNats "var<storage,read>") 0 bindingsClean2 = 2 ∧
    countSubNatAux (strToNats "var<storage,read_write>") 0 bindingsClean2 = 2 ∧
    countSubNatAux (strToNats "texture_") 0 bindingsClean2 = 3 ∧
    natListContainsSub bindingsClean2 (strToNats "var<workgroup") = false ∧
    countSubNatAux (strToNats "workgroupBarrier()") 0 bindingsClean2 = 0 ∧
    countSubNatAux (strToNats "workgroupUniformLoad(") 0 bindingsClean2 = 0 ∧
    natListContainsSub bindingsClean2 (strToNats "@compute@workgroup_size(") = false ∧
    countSubNatAux (strToNats "@compute") 0 bindingsClean2 = 0 ∧
    countSubNatAux (strToNats "@vertex") 0 bindingsClean2 = 0 ∧
    countSubNatAux (strToNats "@fragment") 0 bindingsClean2 = 0 ∧
    countSubNatAux (strToNats "fn main(") 0 bindingsClean2 = 0 ∧
    natListContainsSub bindingsClean2 (strToNats "@group(0)@binding(0)var<storage,read>ro_slab:") = true ∧
    countSubNatAux (strToNats "@group(0)@binding(0)") 0 bindingsClean2 = 1 ∧
    natListContainsSub bindingsClean2 (strToNats "@group(1)@binding(0)var<storage,read>ping_in_slab:") = true ∧
    countSubNatAux (strToNats "@group(1)@binding(0)") 0 bindingsClean2 = 1 ∧
    natListContainsSub bindingsClean2 (strToNats "ro_slab[") = false ∧
    natListContainsSub bindingsClean2 (strToNats "ping_in_slab[") = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `fluxAluHelper` split into 6 short `<= 320`-char slices ending in `;` / `}`: proved ONCE! -/
def aluS1 : String :=
  "fn flux_safe_f32(x: f32) -> f32 {\n" ++
  "  let b = bitcast<u32>(x);\n" ++
  "  if ((b & 0x7F800000u) == 0x7F800000u) { return 0.0; }\n" ++
  "  if (b == 0x80000000u) { return 0.0; }\n" ++
  "  return x;\n" ++
  "}\n\n"

def aluS2 : String :=
  "fn flux_wrap_pi(a: f32) -> f32 {\n" ++
  "  let r = a - 6.2831853 * round(a * 0.15915494);\n" ++
  "  return clamp(r, -3.1415926, 3.1415926);\n" ++
  "}\n\n"

def aluS3 : String :=
  "fn flux_step_alu(op: u32, a: f32, b: f32, c: f32) -> f32 {\n" ++
  "  switch (op) {\n" ++
  "    case 0u: { return flux_safe_f32(a); }\n" ++
  "    case 1u: { return flux_safe_f32(a + b); }\n" ++
  "    case 2u: { return flux_safe_f32(a - b); }\n" ++
  "    case 3u: { return flux_safe_f32(a * b); }\n" ++
  "    case 4u: { return select(0.0, flux_safe_f32(a / b), abs(b) > 1e-30); }\n" ++
  "    case 5u: { return flux_safe_f32(a * b + c); }\n"

def aluS4 : String :=
  "    case 6u: { return flux_safe_f32(select(b, a, a < b)); }\n" ++
  "    case 7u: { return flux_safe_f32(select(b, a, a > b)); }\n" ++
  "    case 8u: { return flux_safe_f32(abs(a)); }\n" ++
  "    case 9u: { return flux_safe_f32(-a); }\n" ++
  "    case 10u: { return flux_safe_f32(sqrt(max(a, 0.0))); }\n" ++
  "    case 11u: { return flux_safe_f32(inverseSqrt(max(a, 1e-12))); }\n" ++
  "    case 12u: { return flux_safe_f32(sin(flux_wrap_pi(a))); }\n"

def aluS5 : String :=
  "    case 13u: { return flux_safe_f32(cos(flux_wrap_pi(a))); }\n" ++
  "    case 14u: { return flux_safe_f32(exp2(clamp(a, -64.0, 64.0))); }\n" ++
  "    case 15u: { return flux_safe_f32(log2(max(a, 1e-12))); }\n" ++
  "    case 16u: { return flux_safe_f32(floor(a)); }\n" ++
  "    case 17u: { return flux_safe_f32(ceil(a)); }\n" ++
  "    case 18u: { return flux_safe_f32(fract(a)); }\n" ++
  "    case 19u: { return flux_safe_f32(clamp(a, b, c)); }\n"

def aluS6 : String :=
  "    case 20u: { return flux_safe_f32(mix(a, b, c)); }\n" ++
  "    case 21u: { return flux_safe_f32(step(a, b)); }\n" ++
  "    case 22u: { return flux_safe_f32(smoothstep(a, b, c)); }\n" ++
  "    case 27u: { return flux_safe_f32(select(b, a, c != 0.0)); }\n" ++
  "    case 28u: { return select(0.0, 1.0, a < b); }\n" ++
  "    case 29u: { return select(0.0, 1.0, a <= b); }\n" ++
  "    case 30u: { return select(0.0, 1.0, a == b); }\n" ++
  "    case 31u: { return flux_safe_f32(a); }\n" ++
  "    default: { return flux_safe_f32(a); }\n" ++
  "  }\n" ++
  "}\n\n"

theorem fluxAluHelper_eq :
    fluxAluHelper = aluS1 ++ (aluS2 ++ (aluS3 ++ (aluS4 ++ (aluS5 ++ aluS6)))) := by
  unfold fluxAluHelper aluS1 aluS2 aluS3 aluS4 aluS5 aluS6
  simp only [String.append_assoc]

def aluC1 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS1)
def aluC2 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS2)
def aluC3 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS3)
def aluC4 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS4)
def aluC5 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS5)
def aluC6 : List Nat := normalizeWgslWsNat false false [] (fastNats aluS6)
def aluClean : List Nat := aluC1 ++ (aluC2 ++ (aluC3 ++ (aluC4 ++ (aluC5 ++ aluC6))))

theorem strToNats_aluS1 : strToNats aluS1 = fastNats aluS1 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_aluS2 : strToNats aluS2 = fastNats aluS2 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_aluS3 : strToNats aluS3 = fastNats aluS3 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_aluS4 : strToNats aluS4 = fastNats aluS4 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_aluS5 : strToNats aluS5 = fastNats aluS5 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_aluS6 : strToNats aluS6 = fastNats aluS6 := strToNats_eq_fastNats _ (by decide)

theorem alu_ascii : (strToNats fluxAluHelper).all isAllowedWgslCodepoint = true := by
  rw [fluxAluHelper_eq]
  simp only [strToNats_append, List.all_append,
    strToNats_aluS1, strToNats_aluS2, strToNats_aluS3, strToNats_aluS4, strToNats_aluS5, strToNats_aluS6]
  have h1 : (fastNats aluS1).all isAllowedWgslCodepoint = true := by decide
  have h2 : (fastNats aluS2).all isAllowedWgslCodepoint = true := by decide
  have h3 : (fastNats aluS3).all isAllowedWgslCodepoint = true := by decide
  have h4 : (fastNats aluS4).all isAllowedWgslCodepoint = true := by decide
  have h5 : (fastNats aluS5).all isAllowedWgslCodepoint = true := by decide
  have h6 : (fastNats aluS6).all isAllowedWgslCodepoint = true := by decide
  rw [h1, h2, h3, h4, h5, h6]; rfl

theorem alu_strip_norm :
    stripWgslCommentsNat .normal [] (strToNats fluxAluHelper) = some (strToNats fluxAluHelper) ∧
    normalizeWgslWsNat false false [] (strToNats fluxAluHelper) = aluClean := by
  rw [fluxAluHelper_eq]
  have h56 := strip_norm_append_brace_nl aluS5 aluS6 aluS5
    (by rw [strToNats_aluS5]; decide) (by rw [strToNats_aluS5]; decide)
    (by rw [strToNats_aluS5]; exact ⟨(fastNats aluS5).take ((fastNats aluS5).length - 2), [10], by decide, by decide⟩)
    (strToNats aluS6) (by rw [strToNats_aluS6]; decide)
  have h456 := strip_norm_append_brace_nl aluS4 (aluS5 ++ aluS6) aluS4
    (by rw [strToNats_aluS4]; decide) (by rw [strToNats_aluS4]; decide)
    (by rw [strToNats_aluS4]; exact ⟨(fastNats aluS4).take ((fastNats aluS4).length - 2), [10], by decide, by decide⟩)
    (strToNats aluS5 ++ strToNats aluS6) h56.1
  have h3456 := strip_norm_append_brace_nl aluS3 (aluS4 ++ (aluS5 ++ aluS6)) aluS3
    (by rw [strToNats_aluS3]; decide) (by rw [strToNats_aluS3]; decide)
    (by rw [strToNats_aluS3]; exact ⟨(fastNats aluS3).take ((fastNats aluS3).length - 2), [10], by decide, by decide⟩)
    (strToNats aluS4 ++ (strToNats aluS5 ++ strToNats aluS6)) h456.1
  have h23456 := strip_norm_append_brace_nl aluS2 (aluS3 ++ (aluS4 ++ (aluS5 ++ aluS6))) aluS2
    (by rw [strToNats_aluS2]; decide) (by rw [strToNats_aluS2]; decide)
    (by rw [strToNats_aluS2]; exact ⟨(fastNats aluS2).take ((fastNats aluS2).length - 3), [10, 10], by decide, by decide⟩)
    (strToNats aluS3 ++ (strToNats aluS4 ++ (strToNats aluS5 ++ strToNats aluS6))) h3456.1
  have h123456 := strip_norm_append_brace_nl aluS1 (aluS2 ++ (aluS3 ++ (aluS4 ++ (aluS5 ++ aluS6)))) aluS1
    (by rw [strToNats_aluS1]; decide) (by rw [strToNats_aluS1]; decide)
    (by rw [strToNats_aluS1]; exact ⟨(fastNats aluS1).take ((fastNats aluS1).length - 3), [10, 10], by decide, by decide⟩)
    (strToNats aluS2 ++ (strToNats aluS3 ++ (strToNats aluS4 ++ (strToNats aluS5 ++ strToNats aluS6)))) h23456.1
  rw [strToNats_append, strToNats_append, strToNats_append, strToNats_append, strToNats_append] at h123456 ⊢
  refine ⟨h123456.1, ?_⟩
  rw [h123456.2, h23456.2, h3456.2, h456.2, h56.2,
      strToNats_aluS1, strToNats_aluS2, strToNats_aluS3, strToNats_aluS4, strToNats_aluS5, strToNats_aluS6]
  rfl

theorem strip_norm_prepend_alu (rest : String) (restS : List Nat)
    (hStrip : stripWgslCommentsNat .normal [] (strToNats rest) = some restS) :
    stripWgslCommentsNat .normal [] (strToNats (fluxAluHelper ++ rest)) =
      some (strToNats fluxAluHelper ++ restS) ∧
    normalizeWgslWsNat false false [] (strToNats fluxAluHelper ++ restS) =
      aluClean ++ normalizeWgslWsNat false false [] restS := by
  have hLast : (strToNats fluxAluHelper).getLast? = some 10 := by
    rw [fluxAluHelper_eq]
    simp only [strToNats_append, strToNats_aluS6, ← List.append_assoc]
    rw [getLast?_append_ne_nil _ _ (by decide)]; decide
  have hSplit : ∃ pre ws, strToNats fluxAluHelper = pre ++ 125 :: ws ∧ ws.all isWgslWsNat = true := by
    rw [fluxAluHelper_eq]
    simp only [strToNats_append, strToNats_aluS6, ← List.append_assoc]
    refine ⟨((((strToNats aluS1 ++ strToNats aluS2) ++ strToNats aluS3) ++ strToNats aluS4) ++ strToNats aluS5) ++
        (fastNats aluS6).take ((fastNats aluS6).length - 3), [10, 10], ?_, by decide⟩
    have h6 : fastNats aluS6 = (fastNats aluS6).take ((fastNats aluS6).length - 3) ++ 125 :: [10, 10] := by decide
    conv => lhs; rw [h6]
    simp only [List.append_assoc]
  have h := strip_norm_append_brace_nl fluxAluHelper rest fluxAluHelper hLast alu_strip_norm.1 hSplit restS hStrip
  exact ⟨h.1, by rw [h.2, alu_strip_norm.2]⟩

theorem alu_helper_ok : HelperChunkOk aluClean 125 :=
  helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
    (helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
      (helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
        (helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
          (helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
            (helperChunkOk_of_dec (t := 125) (by decide))))))

theorem alu_no_ro_idx : natListContainsSub aluClean (strToNats "ro_slab[") = false := by
  have h1 : natListContainsSub aluC1 (strToNats "ro_slab[") = false := by decide
  have h2 : natListContainsSub aluC2 (strToNats "ro_slab[") = false := by decide
  have h3 : natListContainsSub aluC3 (strToNats "ro_slab[") = false := by decide
  have h4 : natListContainsSub aluC4 (strToNats "ro_slab[") = false := by decide
  have h5 : natListContainsSub aluC5 (strToNats "ro_slab[") = false := by decide
  have h6 : natListContainsSub aluC6 (strToNats "ro_slab[") = false := by decide
  unfold aluClean
  rw [natListContainsSub_append_term aluC1 _ _ 125 (by decide) (by decide) (by decide),
      natListContainsSub_append_term aluC2 _ _ 125 (by decide) (by decide) (by decide),
      natListContainsSub_append_term aluC3 _ _ 125 (by decide) (by decide) (by decide),
      natListContainsSub_append_term aluC4 _ _ 125 (by decide) (by decide) (by decide),
      natListContainsSub_append_term aluC5 _ _ 125 (by decide) (by decide) (by decide),
      h1, h2, h3, h4, h5, h6]; rfl

theorem alu_canonical_parts :
    aluC1 = strToNats canonicalFluxSafeF32Norm ∧
    aluC2 = strToNats canonicalFluxWrapPiNorm ∧
    aluC3 ++ (aluC4 ++ (aluC5 ++ aluC6)) = canonicalFluxStepAluChars.map Char.toNat := by
  refine ⟨by rw [strToNats_eq_fastNats _ (by decide)]; decide,
          by rw [strToNats_eq_fastNats _ (by decide)]; decide, ?_⟩
  let k3 := "fn flux_step_alu(op:u32,a:f32,b:f32,c:f32)->f32{switch(op){" ++
    "case 0u:{return flux_safe_f32(a);}" ++ "case 1u:{return flux_safe_f32(a+b);}" ++
    "case 2u:{return flux_safe_f32(a-b);}" ++ "case 3u:{return flux_safe_f32(a*b);}" ++
    "case 4u:{return select(0.0,flux_safe_f32(a/b),abs(b)>1e-30);}" ++ "case 5u:{return flux_safe_f32(a*b+c);}"
  let k4 := "case 6u:{return flux_safe_f32(select(b,a,a<b));}" ++
    "case 7u:{return flux_safe_f32(select(b,a,a>b));}" ++ "case 8u:{return flux_safe_f32(abs(a));}" ++
    "case 9u:{return flux_safe_f32(-a);}" ++ "case 10u:{return flux_safe_f32(sqrt(max(a,0.0)));}" ++
    "case 11u:{return flux_safe_f32(inverseSqrt(max(a,1e-12)));}" ++ "case 12u:{return flux_safe_f32(sin(flux_wrap_pi(a)));}"
  let k5 := "case 13u:{return flux_safe_f32(cos(flux_wrap_pi(a)));}" ++
    "case 14u:{return flux_safe_f32(exp2(clamp(a,-64.0,64.0)));}" ++ "case 15u:{return flux_safe_f32(log2(max(a,1e-12)));}" ++
    "case 16u:{return flux_safe_f32(floor(a));}" ++ "case 17u:{return flux_safe_f32(ceil(a));}" ++
    "case 18u:{return flux_safe_f32(fract(a));}" ++ "case 19u:{return flux_safe_f32(clamp(a,b,c));}"
  let k6 := "case 20u:{return flux_safe_f32(mix(a,b,c));}" ++
    "case 21u:{return flux_safe_f32(step(a,b));}" ++ "case 22u:{return flux_safe_f32(smoothstep(a,b,c));}" ++
    "case 27u:{return flux_safe_f32(select(b,a,c!=0.0));}" ++ "case 28u:{return select(0.0,1.0,a<b);}" ++
    "case 29u:{return select(0.0,1.0,a<=b);}" ++ "case 30u:{return select(0.0,1.0,a==b);}" ++
    "case 31u:{return flux_safe_f32(a);}" ++ "default:{return flux_safe_f32(a);}}}"
  have h3 : aluC3 = strToNats k3 := by rw [strToNats_eq_fastNats k3 (by decide)]; decide
  have h4 : aluC4 = strToNats k4 := by rw [strToNats_eq_fastNats k4 (by decide)]; decide
  have h5 : aluC5 = strToNats k5 := by rw [strToNats_eq_fastNats k5 (by decide)]; decide
  have h6 : aluC6 = strToNats k6 := by rw [strToNats_eq_fastNats k6 (by decide)]; decide
  rw [h3, h4, h5, h6]
  unfold canonicalFluxStepAluChars
  simp only [k3, k4, k5, k6, strToNats, String.toList_append, List.map_append, List.append_assoc]

theorem alu_fn_counts :
    countSubNatAux (strToNats "fn flux_safe_f32(") 0 aluClean = 1 ∧
    countSubNatAux (strToNats "fn flux_wrap_pi(") 0 aluClean = 1 ∧
    countSubNatAux (strToNats "fn flux_step_alu(") 0 aluClean = 1 ∧
    countSubNatAux (strToNats "fn flux_exec_prog(") 0 aluClean = 0 := by
  have hCount : ∀ (s : String), 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 aluClean =
        countSubNatAux (strToNats s) 0 aluC1 + countSubNatAux (strToNats s) 0 aluC2 +
        countSubNatAux (strToNats s) 0 aluC3 + countSubNatAux (strToNats s) 0 aluC4 +
        countSubNatAux (strToNats s) 0 aluC5 + countSubNatAux (strToNats s) 0 aluC6 := by
    intro s hNm hNe
    unfold aluClean
    rw [countSubNatAux_append_term _ aluC1 _ 125 (by decide) hNm hNe,
        countSubNatAux_append_term _ aluC2 _ 125 (by decide) hNm hNe,
        countSubNatAux_append_term _ aluC3 _ 125 (by decide) hNm hNe,
        countSubNatAux_append_term _ aluC4 _ 125 (by decide) hNm hNe,
        countSubNatAux_append_term _ aluC5 _ 125 (by decide) hNm hNe]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCount _ (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide)]; decide

/-- `fluxExecProgHelper` split into 5 short `<= 320`-char slices ending in `;` / `}`: proved ONCE! -/
def execS1 : String :=
  "fn flux_lane_get(v: vec4<u32>, c: u32) -> f32 {\n" ++
  "  let u = select(select(v.x, v.y, c == 1u), select(v.z, v.w, c == 3u), c >= 2u);\n" ++
  "  return flux_safe_f32(bitcast<f32>(u));\n" ++
  "}\n\n"

def execS2 : String :=
  "fn flux_lane_set(v: vec4<u32>, c: u32, u: u32) -> vec4<u32> {\n" ++
  "  return vec4<u32>(select(v.x, u, c == 0u), select(v.y, u, c == 1u), select(v.z, u, c == 2u), select(v.w, u, c == 3u));\n" ++
  "}\n\n"

def execS3 : String :=
  "fn flux_exec_prog(n_ops: u32, init_a: f32, init_b: f32, init_acc: f32) -> f32 {\n" ++
  "  var regs: array<vec4<u32>, 9>;\n" ++
  "  regs[0] = vec4<u32>(bitcast<u32>(flux_safe_f32(init_a)), bitcast<u32>(flux_safe_f32(init_b)), bitcast<u32>(flux_safe_f32(init_acc)), 0u);\n" ++
  "  var acc: f32 = flux_safe_f32(init_acc);\n"

def execS4 : String :=
  "  for (var pc: u32 = 0u; pc < n_ops; pc = pc + 1u) {\n" ++
  "    let w = sh_prog[pc];\n" ++
  "    let op = w & 0x7Fu;\n" ++
  "    let dst = (w >> 7u) & 0x3Fu;\n" ++
  "    let ra = (w >> 13u) & 0x3Fu;\n" ++
  "    let rb = (w >> 19u) & 0x3Fu;\n" ++
  "    let rc = (w >> 25u) & 0x3Fu;\n" ++
  "    let exact = ((w >> 31u) & 1u) != 0u;\n" ++
  "    let va = flux_lane_get(regs[(ra >> 2u) & 7u], ra & 3u);\n" ++
  "    let vb = flux_lane_get(regs[(rb >> 2u) & 7u], rb & 3u);\n" ++
  "    let vc = flux_lane_get(regs[(rc >> 2u) & 7u], rc & 3u);\n" ++
  "    var res: f32 = acc;\n"

def execS5 : String :=
  "    if (op == 32u) {\n" ++
  "      let idx12 = (rc << 6u) | rb;\n" ++
  "      res = select(0.0, flux_safe_f32(bitcast<f32>(ro_slab[idx12 & 0x3FFFu])), exact);\n" ++
  "      let dv = (dst >> 2u) & 7u;\n" ++
  "      regs[dv] = flux_lane_set(regs[dv], dst & 3u, bitcast<u32>(res));\n" ++
  "    } else if (op == 50u) {\n" ++
  "      res = va;\n" ++
  "      regs[8] = vec4<u32>(bitcast<u32>(res), regs[8].y, regs[8].z, regs[8].w);\n" ++
  "    } else if (op != 0u) {\n" ++
  "      res = flux_step_alu(op, va, vb, vc);\n" ++
  "      let dv = (dst >> 2u) & 7u;\n" ++
  "      regs[dv] = flux_lane_set(regs[dv], dst & 3u, bitcast<u32>(res));\n" ++
  "    }\n" ++
  "    acc = res;\n" ++
  "  }\n" ++
  "  return acc;\n" ++
  "}\n\n"

theorem fluxExecProgHelper_eq :
    fluxExecProgHelper = execS1 ++ (execS2 ++ (execS3 ++ (execS4 ++ execS5))) := by
  unfold fluxExecProgHelper execS1 execS2 execS3 execS4 execS5
  simp only [String.append_assoc]

def execC1 : List Nat := normalizeWgslWsNat false false [] (fastNats execS1)
def execC2 : List Nat := normalizeWgslWsNat false false [] (fastNats execS2)
def execC3 : List Nat := normalizeWgslWsNat false false [] (fastNats execS3)
def execC4 : List Nat := normalizeWgslWsNat false false [] (fastNats execS4)
def execC5 : List Nat := normalizeWgslWsNat false false [] (fastNats execS5)
def execClean : List Nat := execC1 ++ (execC2 ++ (execC3 ++ (execC4 ++ execC5)))

theorem strToNats_execS1 : strToNats execS1 = fastNats execS1 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_execS2 : strToNats execS2 = fastNats execS2 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_execS3 : strToNats execS3 = fastNats execS3 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_execS4 : strToNats execS4 = fastNats execS4 := strToNats_eq_fastNats _ (by decide)
theorem strToNats_execS5 : strToNats execS5 = fastNats execS5 := strToNats_eq_fastNats _ (by decide)

theorem exec_ascii : (strToNats fluxExecProgHelper).all isAllowedWgslCodepoint = true := by
  rw [fluxExecProgHelper_eq]
  simp only [strToNats_append, List.all_append,
    strToNats_execS1, strToNats_execS2, strToNats_execS3, strToNats_execS4, strToNats_execS5]
  have h1 : (fastNats execS1).all isAllowedWgslCodepoint = true := by decide
  have h2 : (fastNats execS2).all isAllowedWgslCodepoint = true := by decide
  have h3 : (fastNats execS3).all isAllowedWgslCodepoint = true := by decide
  have h4 : (fastNats execS4).all isAllowedWgslCodepoint = true := by decide
  have h5 : (fastNats execS5).all isAllowedWgslCodepoint = true := by decide
  rw [h1, h2, h3, h4, h5]; rfl

theorem exec_strip_norm :
    stripWgslCommentsNat .normal [] (strToNats fluxExecProgHelper) = some (strToNats fluxExecProgHelper) ∧
    normalizeWgslWsNat false false [] (strToNats fluxExecProgHelper) = execClean := by
  rw [fluxExecProgHelper_eq]
  have h45 := strip_norm_append_semi_nl execS4 execS5 execS4
    (by rw [strToNats_execS4]; decide) (by rw [strToNats_execS4]; decide)
    (by rw [strToNats_execS4]; exact ⟨(fastNats execS4).take ((fastNats execS4).length - 2), [10], by decide, by decide⟩)
    (strToNats execS5) (by rw [strToNats_execS5]; decide)
  have h345 := strip_norm_append_semi_nl execS3 (execS4 ++ execS5) execS3
    (by rw [strToNats_execS3]; decide) (by rw [strToNats_execS3]; decide)
    (by rw [strToNats_execS3]; exact ⟨(fastNats execS3).take ((fastNats execS3).length - 2), [10], by decide, by decide⟩)
    (strToNats execS4 ++ strToNats execS5) h45.1
  have h2345 := strip_norm_append_brace_nl execS2 (execS3 ++ (execS4 ++ execS5)) execS2
    (by rw [strToNats_execS2]; decide) (by rw [strToNats_execS2]; decide)
    (by rw [strToNats_execS2]; exact ⟨(fastNats execS2).take ((fastNats execS2).length - 3), [10, 10], by decide, by decide⟩)
    (strToNats execS3 ++ (strToNats execS4 ++ strToNats execS5)) h345.1
  have h12345 := strip_norm_append_brace_nl execS1 (execS2 ++ (execS3 ++ (execS4 ++ execS5))) execS1
    (by rw [strToNats_execS1]; decide) (by rw [strToNats_execS1]; decide)
    (by rw [strToNats_execS1]; exact ⟨(fastNats execS1).take ((fastNats execS1).length - 3), [10, 10], by decide, by decide⟩)
    (strToNats execS2 ++ (strToNats execS3 ++ (strToNats execS4 ++ strToNats execS5))) h2345.1
  rw [strToNats_append, strToNats_append, strToNats_append, strToNats_append] at h12345 ⊢
  refine ⟨h12345.1, ?_⟩
  rw [h12345.2, h2345.2, h345.2, h45.2,
      strToNats_execS1, strToNats_execS2, strToNats_execS3, strToNats_execS4, strToNats_execS5]
  rfl

theorem strip_norm_prepend_exec (rest : String) (restS : List Nat)
    (hStrip : stripWgslCommentsNat .normal [] (strToNats rest) = some restS) :
    stripWgslCommentsNat .normal [] (strToNats (fluxExecProgHelper ++ rest)) =
      some (strToNats fluxExecProgHelper ++ restS) ∧
    normalizeWgslWsNat false false [] (strToNats fluxExecProgHelper ++ restS) =
      execClean ++ normalizeWgslWsNat false false [] restS := by
  have hLast : (strToNats fluxExecProgHelper).getLast? = some 10 := by
    rw [fluxExecProgHelper_eq]
    simp only [strToNats_append, strToNats_execS5, ← List.append_assoc]
    rw [getLast?_append_ne_nil _ _ (by decide)]; decide
  have hSplit : ∃ pre ws, strToNats fluxExecProgHelper = pre ++ 125 :: ws ∧ ws.all isWgslWsNat = true := by
    rw [fluxExecProgHelper_eq]
    simp only [strToNats_append, strToNats_execS5, ← List.append_assoc]
    refine ⟨(((strToNats execS1 ++ strToNats execS2) ++ strToNats execS3) ++ strToNats execS4) ++
        (fastNats execS5).take ((fastNats execS5).length - 3), [10, 10], ?_, by decide⟩
    have h5 : fastNats execS5 = (fastNats execS5).take ((fastNats execS5).length - 3) ++ 125 :: [10, 10] := by decide
    conv => lhs; rw [h5]
    simp only [List.append_assoc]
  have h := strip_norm_append_brace_nl fluxExecProgHelper rest fluxExecProgHelper hLast exec_strip_norm.1 hSplit restS hStrip
  exact ⟨h.1, by rw [h.2, exec_strip_norm.2]⟩

theorem exec_helper_ok : HelperChunkOk execClean 125 :=
  helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
    (helperChunkOk_append (helperChunkOk_of_dec (t := 125) (by decide))
      (helperChunkOk_append (helperChunkOk_of_dec (t := 59) (by decide))
        (helperChunkOk_append (helperChunkOk_of_dec (t := 59) (by decide))
          (helperChunkOk_of_dec (t := 125) (by decide)))))

theorem exec_canonical : execClean = canonicalFluxExecProgChars.map Char.toNat := by
  let k1 := "fn flux_lane_get(v:vec4<u32>,c:u32)->f32{" ++
    "let u=select(select(v.x,v.y,c==1u),select(v.z,v.w,c==3u),c>=2u);" ++
    "return flux_safe_f32(bitcast<f32>(u));}"
  let k2 := "fn flux_lane_set(v:vec4<u32>,c:u32,u:u32)->vec4<u32>{" ++
    "return vec4<u32>(select(v.x,u,c==0u),select(v.y,u,c==1u),select(v.z,u,c==2u),select(v.w,u,c==3u));}"
  let k3 := "fn flux_exec_prog(n_ops:u32,init_a:f32,init_b:f32,init_acc:f32)->f32{" ++
    "var regs:array<vec4<u32>,9>;" ++
    "regs[0]=vec4<u32>(bitcast<u32>(flux_safe_f32(init_a)),bitcast<u32>(flux_safe_f32(init_b)),bitcast<u32>(flux_safe_f32(init_acc)),0u);" ++
    "var acc:f32=flux_safe_f32(init_acc);"
  let k4 := "for(var pc:u32=0u;pc<n_ops;pc=pc+1u){" ++
    "let w=sh_prog[pc];" ++ "let op=w&0x7Fu;" ++ "let dst=(w>>7u)&0x3Fu;" ++ "let ra=(w>>13u)&0x3Fu;" ++
    "let rb=(w>>19u)&0x3Fu;" ++ "let rc=(w>>25u)&0x3Fu;" ++ "let exact=((w>>31u)&1u)!=0u;" ++
    "let va=flux_lane_get(regs[(ra>>2u)&7u],ra&3u);" ++ "let vb=flux_lane_get(regs[(rb>>2u)&7u],rb&3u);" ++
    "let vc=flux_lane_get(regs[(rc>>2u)&7u],rc&3u);" ++ "var res:f32=acc;"
  let k5 := "if(op==32u){" ++ "let idx12=(rc<<6u)|rb;" ++
    "res=select(0.0,flux_safe_f32(bitcast<f32>(ro_slab[idx12&0x3FFFu])),exact);" ++
    "let dv=(dst>>2u)&7u;" ++ "regs[dv]=flux_lane_set(regs[dv],dst&3u,bitcast<u32>(res));" ++
    "}else if(op==50u){" ++ "res=va;" ++ "regs[8]=vec4<u32>(bitcast<u32>(res),regs[8].y,regs[8].z,regs[8].w);" ++
    "}else if(op!=0u){" ++ "res=flux_step_alu(op,va,vb,vc);" ++ "let dv=(dst>>2u)&7u;" ++
    "regs[dv]=flux_lane_set(regs[dv],dst&3u,bitcast<u32>(res));" ++ "}" ++ "acc=res;}" ++ "return acc;}"
  have h1 : execC1 = strToNats k1 := by rw [strToNats_eq_fastNats k1 (by decide)]; decide
  have h2 : execC2 = strToNats k2 := by rw [strToNats_eq_fastNats k2 (by decide)]; decide
  have h3 : execC3 = strToNats k3 := by rw [strToNats_eq_fastNats k3 (by decide)]; decide
  have h4 : execC4 = strToNats k4 := by rw [strToNats_eq_fastNats k4 (by decide)]; decide
  have h5 : execC5 = strToNats k5 := by rw [strToNats_eq_fastNats k5 (by decide)]; decide
  unfold execClean
  rw [h1, h2, h3, h4, h5]
  unfold canonicalFluxExecProgChars
  simp only [k1, k2, k3, k4, k5, strToNats, String.toList_append, List.map_append, List.append_assoc]

theorem exec_fn_counts :
    countSubNatAux (strToNats "fn flux_safe_f32(") 0 execClean = 0 ∧
    countSubNatAux (strToNats "fn flux_wrap_pi(") 0 execClean = 0 ∧
    countSubNatAux (strToNats "fn flux_step_alu(") 0 execClean = 0 ∧
    countSubNatAux (strToNats "fn flux_exec_prog(") 0 execClean = 1 := by
  have hCount : ∀ (s : String), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 execClean =
        countSubNatAux (strToNats s) 0 execC1 + countSubNatAux (strToNats s) 0 execC2 +
        countSubNatAux (strToNats s) 0 execC3 + countSubNatAux (strToNats s) 0 execC4 +
        countSubNatAux (strToNats s) 0 execC5 := by
    intro s h59 h125 hNe
    unfold execClean
    rw [countSubNatAux_append_term _ execC1 _ 125 (by decide) h125 hNe,
        countSubNatAux_append_term _ execC2 _ 125 (by decide) h125 hNe,
        countSubNatAux_append_term _ execC3 _ 59 (by decide) h59 hNe,
        countSubNatAux_append_term _ execC4 _ 59 (by decide) h59 hNe]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCount _ (by decide) (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide) (by decide)]; decide
  · rw [hCount _ (by decide) (by decide) (by decide)]; decide

theorem hasIndexedAssignNat_exec_append (b : List Nat) :
    hasIndexedAssignNat (strToNats "ro_slab[") false (execClean ++ b) =
      hasIndexedAssignNat (strToNats "ro_slab[") false b := by
  have hNo1 : natListContainsSub execC1 (strToNats "ro_slab[") = false := by decide
  have hNo2 : natListContainsSub execC2 (strToNats "ro_slab[") = false := by decide
  have hNo3 : natListContainsSub execC3 (strToNats "ro_slab[") = false := by decide
  have hNo4 : natListContainsSub execC4 (strToNats "ro_slab[") = false := by decide
  -- Split `execC5` right around `ro_slab[idx12&0x3FFFu])),exact);` so we never scan past `;`!
  let e5a := fastNats "if(op==32u){let idx12=(rc<<6u)|rb;res=select(0.0,flux_safe_f32(bitcast<f32>("
  let e5b := fastNats "ro_slab[idx12&0x3FFFu])),exact);"
  let e5c := fastNats ("let dv=(dst>>2u)&7u;regs[dv]=flux_lane_set(regs[dv],dst&3u,bitcast<u32>(res));" ++
    "}else if(op==50u){res=va;regs[8]=vec4<u32>(bitcast<u32>(res),regs[8].y,regs[8].z,regs[8].w);" ++
    "}else if(op!=0u){res=flux_step_alu(op,va,vb,vc);let dv=(dst>>2u)&7u;" ++
    "regs[dv]=flux_lane_set(regs[dv],dst&3u,bitcast<u32>(res));}acc=res;}return acc;}")
  have hE5Eq : execC5 = e5a ++ (e5b ++ e5c) := by decide
  have hNo5c : natListContainsSub e5c (strToNats "ro_slab[") = false := by decide
  have hNo5a : natListContainsSub e5a (strToNats "ro_slab[") = false := by decide
  have hStepB : ∀ tail, hasIndexedAssignNat (strToNats "ro_slab[") false (e5b ++ tail) =
      hasIndexedAssignNat (strToNats "ro_slab[") false tail := by
    intro tail
    -- `e5b` is 33 chars starting with `ro_slab[idx12&0x3FFFu]))`, where the char after `]` is `)` (41 ≠ assign op)!
    -- After stepping past the leading `r` (114), the remaining 32 chars contain zero `ro_slab[` and end with `;` (59)!
    have hE5bCons : e5b = 114 :: e5b.tail := by decide
    have hNoTail : natListContainsSub e5b.tail (strToNats "ro_slab[") = false := by decide
    have hLastTail : e5b.tail.getLast? = some 59 := by decide
    have hRest := hasIndexedAssignNat_append_noPrefix (strToNats "ro_slab[") e5b.tail tail 59 hLastTail rfl (by decide) (by decide) hNoTail true
    rw [hE5bCons, List.cons_append]
    conv => lhs; rw [hasIndexedAssignNat]
    have hSw : natListStartsWith (114 :: (e5b.tail ++ tail)) (strToNats "ro_slab[") = true := by
      have hPre : natListStartsWith e5b (strToNats "ro_slab[") = true := by decide
      rw [hE5bCons] at hPre
      simpa only [List.cons_append] using natListStartsWith_append_true (114 :: e5b.tail) tail (strToNats "ro_slab[") hPre
    have hDrop : (114 :: (e5b.tail ++ tail)).drop (strToNats "ro_slab[").length = (e5b.drop 8) ++ tail := by
      have h8 : (strToNats "ro_slab[").length = 8 := by decide
      rw [h8, ← List.cons_append, ← hE5bCons]
      exact List.drop_append_of_le_length (by decide)
    have hSkip : skipBalancedBracketsNat 1 ((e5b.drop 8) ++ tail) = some (strToNats ")),exact);" ++ tail) := by
      have hSk0 : skipBalancedBracketsNat 1 (e5b.drop 8) = some (strToNats ")),exact);") := by decide
      have hGen : ∀ (d : Nat) (x res : List Nat), skipBalancedBracketsNat d x = some res →
          skipBalancedBracketsNat d (x ++ tail) = some (res ++ tail) := by
        intro d x
        induction x generalizing d with
        | nil => intro _ h; simp [skipBalancedBracketsNat] at h
        | cons u us ih =>
          intro res h
          unfold skipBalancedBracketsNat at h
          simp only [List.cons_append]
          conv => lhs; rw [skipBalancedBracketsNat]
          split at h
          · rename_i h91; simp only [h91, ↓reduceIte]; exact ih (d + 1) res h
          · rename_i hN91; simp only [hN91]
            split at h
            · rename_i h93; simp only [h93, ↓reduceIte]
              split at h
              · rename_i hD1; simp only [hD1, ↓reduceIte]; injection h with heq; subst heq; rfl
              · rename_i hND1; simp only [hND1]; exact ih (d - 1) res h
            · rename_i hN93; simp only [hN93]; exact ih d res h
      exact hGen 1 (e5b.drop 8) (strToNats ")),exact);") hSk0
    have hAssign : startsAssignOpNat (strToNats ")),exact);" ++ tail) = false := by
      have hPre : strToNats ")),exact);" = 41 :: 41 :: 44 :: strToNats "exact);" := by decide
      rw [hPre]; rfl
    have hW114 : isWgslWordNat 114 = true := rfl
    simp only [hSw, hDrop, hSkip, hAssign, hW114, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_or]
    exact hRest
  unfold execClean
  simp only [List.append_assoc]
  rw [hasIndexedAssignNat_append_noPrefix _ execC1 _ 125 (by decide) rfl (by decide) (by decide) hNo1 false,
      hasIndexedAssignNat_append_noPrefix _ execC2 _ 125 (by decide) rfl (by decide) (by decide) hNo2 false,
      hasIndexedAssignNat_append_noPrefix _ execC3 _ 59 (by decide) rfl (by decide) (by decide) hNo3 false,
      hasIndexedAssignNat_append_noPrefix _ execC4 _ 59 (by decide) rfl (by decide) (by decide) hNo4 false,
      hE5Eq]
  simp only [List.append_assoc]
  rw [hasIndexedAssignNat_append_noPrefix _ e5a _ 40 (by decide) rfl (by decide) (by decide) hNo5a false,
      hStepB (e5c ++ b),
      hasIndexedAssignNat_append_noPrefix _ e5c _ 125 (by decide) rfl (by decide) (by decide) hNo5c false]

/-- Strips the 2-line `// @generated by wrela-lean ...` comment prefix to pure whitespace so
    `normalizeWgslWsNat` drops it in O(1)! -/
theorem strip_norm_gen_hdr (fname rest : String) (restS : List Nat)
    (hFnameAscii : (strToNats fname).all (fun c => isAllowedWgslCodepoint c && !Nat.beq c 10 && !Nat.beq c 13) = true)
    (hStripRest : stripWgslCommentsNat .normal [] (strToNats rest) = some restS) :
    let hdr := "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n"
    (strToNats hdr).all isAllowedWgslCodepoint = true ∧
    natListStartsWith (strToNats (hdr ++ rest)) (strToNats "// @generated by wrela-lean") = true ∧
    stripWgslCommentsNat .normal [] (strToNats (hdr ++ rest)) = some ([32, 32, 10] ++ restS) ∧
    normalizeWgslWsNat false false [] ([32, 32, 10] ++ restS) = normalizeWgslWsNat false false [] restS := by
  dsimp only
  have hLine1Strip : stripWgslCommentsNat .normal [] (strToNats "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n") = some [32] := by decide
  have hLine2Strip : stripWgslCommentsNat .normal [] (strToNats ("// Module: " ++ fname ++ "\n\n")) = some [32, 10] := by
    have hInLine : ∀ (xs : List Nat), xs.all (fun c => !Nat.beq c 10 && !Nat.beq c 13) = true →
        stripWgslCommentsNat .inLine [] (xs ++ [10, 10]) = some [32, 10] := by
      intro xs hxs
      induction xs with
      | nil => decide
      | cons c cs ih =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hxs
        simp only [List.cons_append]
        conv => lhs; rw [stripWgslCommentsNat.eq_def]
        simp only [hxs.1.1, hxs.1.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact ih hxs.2
    have hNoNl : (strToNats fname).all (fun c => !Nat.beq c 10 && !Nat.beq c 13) = true := by
      rw [List.all_eq_true] at hFnameAscii ⊢
      intro c hc
      have h := hFnameAscii c hc
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.2⟩
    have hEq : strToNats ("// Module: " ++ fname ++ "\n\n") =
        strToNats "// Module: " ++ (strToNats fname ++ [10, 10]) := by
      simp only [strToNats_append, List.append_assoc]; rfl
    rw [hEq]
    have hPre : strToNats "// Module: " = [47, 47, 32, 77, 111, 100, 117, 108, 101, 58, 32] := by decide
    rw [hPre]
    simpa [stripWgslCommentsNat] using hInLine (strToNats fname) hNoNl
  have hHdrEq : ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n") =
      "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n" ++ ("// Module: " ++ fname ++ "\n\n") := by
    have hP : "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " =
        "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n" ++ "// Module: " := rfl
    rw [hP]; simp only [String.append_assoc]
  have hHdrStrip : stripWgslCommentsNat .normal [] (strToNats ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n")) =
      some [32, 32, 10] := by
    rw [hHdrEq, strToNats_append, stripWgslCommentsNat_append_nl _ _ [32] (by decide) hLine1Strip, hLine2Strip]
    rfl
  have hHdrLast : (strToNats ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n")).getLast? = some 10 := by
    have h2 : strToNats ("// Module: " ++ fname ++ "\n\n") = (strToNats ("// Module: " ++ fname)) ++ [10, 10] := by
      simp only [strToNats_append]; rfl
    have h2Ne : strToNats ("// Module: " ++ fname ++ "\n\n") ≠ [] := by
      rw [h2]; intro h; exact List.append_ne_nil_of_right_ne_nil _ (by decide) h
    rw [hHdrEq, strToNats_append, getLast?_append_ne_nil _ _ h2Ne, h2, getLast?_append_ne_nil _ _ (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hHdrEq, strToNats_append, List.all_append]
    have hA1 : (strToNats "// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n").all isAllowedWgslCodepoint = true := by decide
    have hA2 : (strToNats "// Module: ").all isAllowedWgslCodepoint = true := by decide
    have hA3 : (strToNats fname).all isAllowedWgslCodepoint = true := by
      rw [List.all_eq_true] at hFnameAscii ⊢; intro c hc; exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hFnameAscii c hc)).1).1
    have hA4 : (strToNats "\n\n").all isAllowedWgslCodepoint = true := by decide
    have hEq2 : strToNats ("// Module: " ++ fname ++ "\n\n") = strToNats "// Module: " ++ strToNats fname ++ strToNats "\n\n" := by
      simp only [strToNats_append]
    rw [hEq2, List.all_append, List.all_append, hA1, hA2, hA3, hA4]; rfl
  · rw [strToNats_append, hHdrEq, strToNats_append, List.append_assoc]
    exact natListStartsWith_append_true _ _ _ (by decide)
  · rw [strToNats_append, stripWgslCommentsNat_append_nl _ _ [32, 32, 10] hHdrLast hHdrStrip, hStripRest]; rfl
  · exact normalizeWgslWsNat_append_ws_prefix [32, 32, 10] restS (by decide) false

/-- Reusable master checker for `bindingsClean ++ tailClean`: eliminates scanning `bindingsClean`
    across ALL 6 compute shaders! -/
theorem check_bindings_prefix_skip (tailClean : List Nat)
    (hNoG : natListContainsSub tailClean (strToNats "@group(") = false)
    (hNoB : natListContainsSub tailClean (strToNats "@binding(") = false) :
    let full := bindingsClean ++ tailClean
    checkBindingsSinglePass 2 0 0 full = true ∧
    checkUniformNoShadowSinglePass false 0 full = checkUniformNoShadowSinglePass false 0 tailClean ∧
    natListContainsSub full (strToNats "var<private") = natListContainsSub tailClean (strToNats "var<private") ∧
    natListContainsSub full (strToNats "ptr<") = natListContainsSub tailClean (strToNats "ptr<") ∧
    hasWordPrefixNat (strToNats "enable ") false full = hasWordPrefixNat (strToNats "enable ") false tailClean ∧
    hasWordPrefixNat (strToNats "requires ") false full = hasWordPrefixNat (strToNats "requires ") false tailClean ∧
    hasWordPrefixNat (strToNats "alias ") false full = hasWordPrefixNat (strToNats "alias ") false tailClean ∧
    natListContainsSub full (strToNats "storageBarrier") = natListContainsSub tailClean (strToNats "storageBarrier") ∧
    natListContainsSub full (strToNats "textureBarrier") = natListContainsSub tailClean (strToNats "textureBarrier") ∧
    natListContainsSub full (strToNats "texture_storage_") = natListContainsSub tailClean (strToNats "texture_storage_") ∧
    natListContainsSub full (strToNats "r32float") = natListContainsSub tailClean (strToNats "r32float") ∧
    countSubNatAux (strToNats "var<storage") 0 full = 4 + countSubNatAux (strToNats "var<storage") 0 tailClean ∧
    countSubNatAux (strToNats "var<storage,read>") 0 full = 2 + countSubNatAux (strToNats "var<storage,read>") 0 tailClean ∧
    countSubNatAux (strToNats "var<storage,read_write>") 0 full = 2 + countSubNatAux (strToNats "var<storage,read_write>") 0 tailClean ∧
    countSubNatAux (strToNats "texture_") 0 full = 3 + countSubNatAux (strToNats "texture_") 0 tailClean ∧
    sumWorkgroupSramBytesNat 0 full = sumWorkgroupSramBytesNat 0 tailClean ∧
    countSubNatAux (strToNats "workgroupBarrier()") 0 full = countSubNatAux (strToNats "workgroupBarrier()") 0 tailClean ∧
    countSubNatAux (strToNats "workgroupUniformLoad(") 0 full = countSubNatAux (strToNats "workgroupUniformLoad(") 0 tailClean ∧
    extractComputeMainBodyNat full = extractComputeMainBodyNat tailClean ∧
    countSubNatAux (strToNats "@compute") 0 full = countSubNatAux (strToNats "@compute") 0 tailClean ∧
    countSubNatAux (strToNats "@vertex") 0 full = countSubNatAux (strToNats "@vertex") 0 tailClean ∧
    countSubNatAux (strToNats "@fragment") 0 full = countSubNatAux (strToNats "@fragment") 0 tailClean ∧
    countSubNatAux (strToNats "fn main(") 0 full = countSubNatAux (strToNats "fn main(") 0 tailClean ∧
    natListContainsSub full (strToNats "@group(0)@binding(0)var<storage,read>ro_slab:") = true ∧
    countSubNatAux (strToNats "@group(0)@binding(0)") 0 full = 1 + countSubNatAux (strToNats "@group(0)@binding(0)") 0 tailClean ∧
    natListContainsSub full (strToNats "@group(1)@binding(0)var<storage,read>ping_in_slab:") = true ∧
    countSubNatAux (strToNats "@group(1)@binding(0)") 0 full = 1 + countSubNatAux (strToNats "@group(1)@binding(0)") 0 tailClean ∧
    hasIndexedAssignNat (strToNats "ro_slab[") false full = hasIndexedAssignNat (strToNats "ro_slab[") false tailClean ∧
    hasIndexedAssignNat (strToNats "ping_in_slab[") false full = hasIndexedAssignNat (strToNats "ping_in_slab[") false tailClean := by
  have b1 := bindings1_helper
  rcases bindings2_checks with ⟨b2_last, b2_noPriv, b2_noPtr, b2_noEnable, b2_noReq, b2_noAlias,
    b2_noStBar, b2_noTxBar, b2_noTxSt, b2_noR32, b2_noProgN, b2_bal, b2_noShadow, b2_bind,
    b2_st, b2_stR, b2_stRW, b2_tex, b2_noWg, b2_bar, b2_wgLoad, b2_noCompAttr, b2_comp, b2_vert,
    b2_frag, b2_main, b2_hasG0B0, b2_cntG0B0, b2_hasG1B0, b2_cntG1B0, b2_noRo, b2_noPing⟩
  have hB1NoAt : bindingsClean1.all (fun c => !Nat.beq c 64) = true := by decide
  have hB1NoRo : natListContainsSub bindingsClean1 (strToNats "ro_slab[") = false := by decide
  have hB2Pos : 0 < bindingsClean2.length := by decide
  have hCont : ∀ (s : String), 59 ∉ strToNats s → strToNats s ≠ [] →
      natListContainsSub bindingsClean1 (strToNats s) = false →
      natListContainsSub bindingsClean2 (strToNats s) = false →
      natListContainsSub (bindingsClean ++ tailClean) (strToNats s) = natListContainsSub tailClean (strToNats s) := by
    intro s h59 hne h1 h2
    unfold bindingsClean; rw [List.append_assoc]
    rw [natListContainsSub_append_term bindingsClean1 _ _ 59 b1.lastTerm h59 hne, h1, Bool.false_or,
        natListContainsSub_append_term bindingsClean2 _ _ 59 b2_last h59 hne, h2, Bool.false_or]
  have hCnt : ∀ (s : String) (k : Nat), 59 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 bindingsClean1 = 0 →
      countSubNatAux (strToNats s) 0 bindingsClean2 = k →
      countSubNatAux (strToNats s) 0 (bindingsClean ++ tailClean) = k + countSubNatAux (strToNats s) 0 tailClean := by
    intro s k h59 hne h1 h2
    unfold bindingsClean; rw [List.append_assoc]
    rw [countSubNatAux_append_term _ bindingsClean1 _ 59 b1.lastTerm h59 hne, h1, Nat.zero_add,
        countSubNatAux_append_term _ bindingsClean2 _ 59 b2_last h59 hne, h2]
  have hWord : ∀ (s : String), 59 ∉ strToNats s →
      hasWordPrefixNat (strToNats s) false bindingsClean1 = false →
      hasWordPrefixNat (strToNats s) false bindingsClean2 = false →
      hasWordPrefixNat (strToNats s) false (bindingsClean ++ tailClean) = hasWordPrefixNat (strToNats s) false tailClean := by
    intro s h59 h1 h2
    unfold bindingsClean; rw [List.append_assoc]
    rw [hasWordPrefixNat_append_term _ bindingsClean1 _ 59 b1.lastTerm rfl h59 false, h1, Bool.false_or,
        hasWordPrefixNat_append_term _ bindingsClean2 _ 59 b2_last rfl h59 false, h2, Bool.false_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bindingsClean; rw [List.append_assoc, checkBindingsSinglePass_append_noAt 2 0 bindingsClean1 _ hB1NoAt]
    exact checkBindingsSinglePass_append_semi_noGroupBinding 2 bindingsClean2 tailClean b2_last hNoG hNoB 0 0 hB2Pos b2_bind
  · unfold bindingsClean; rw [List.append_assoc]
    rw [checkUniformNoShadow_append_semi bindingsClean1 _ b1.lastTerm b1.noProgN b1.balAngles b1.noShadow]
    exact checkUniformNoShadow_append_semi bindingsClean2 _ b2_last b2_noProgN b2_bal b2_noShadow
  · exact hCont "var<private" (by decide) (by decide) b1.noPriv b2_noPriv
  · exact hCont "ptr<" (by decide) (by decide) b1.noPtr b2_noPtr
  · exact hWord "enable " (by decide) b1.noEnable b2_noEnable
  · exact hWord "requires " (by decide) b1.noRequires b2_noReq
  · exact hWord "alias " (by decide) b1.noAlias b2_noAlias
  · exact hCont "storageBarrier" (by decide) (by decide) b1.noStBar b2_noStBar
  · exact hCont "textureBarrier" (by decide) (by decide) b1.noTxBar b2_noTxBar
  · exact hCont "texture_storage_" (by decide) (by decide) b1.noTxSt b2_noTxSt
  · exact hCont "r32float" (by decide) (by decide) b1.noR32 b2_noR32
  · exact hCnt "var<storage" 4 (by decide) (by decide) b1.noStorage b2_st
  · exact hCnt "var<storage,read>" 2 (by decide) (by decide) b1.noStorageR b2_stR
  · exact hCnt "var<storage,read_write>" 2 (by decide) (by decide) b1.noStorageRW b2_stRW
  · exact hCnt "texture_" 3 (by decide) (by decide) b1.noTex b2_tex
  · unfold bindingsClean; rw [List.append_assoc]
    rw [sumWorkgroupSramBytesNat_append_none bindingsClean1 _ 0 59 b1.lastTerm (by decide) b1.noWg,
        sumWorkgroupSramBytesNat_append_none bindingsClean2 _ 0 59 b2_last (by decide) b2_noWg]
  · simpa using hCnt "workgroupBarrier()" 0 (by decide) (by decide) b1.noBar b2_bar
  · simpa using hCnt "workgroupUniformLoad(" 0 (by decide) (by decide) b1.noWgLoad b2_wgLoad
  · unfold bindingsClean; rw [List.append_assoc]
    rw [extractComputeMainBodyNat_append_skip bindingsClean1 _ 59 b1.lastTerm (by decide) b1.noCompAttr,
        extractComputeMainBodyNat_append_skip bindingsClean2 _ 59 b2_last (by decide) b2_noCompAttr]
  · simpa using hCnt "@compute" 0 (by decide) (by decide) b1.noCompute b2_comp
  · simpa using hCnt "@vertex" 0 (by decide) (by decide) b1.noVertex b2_vert
  · simpa using hCnt "@fragment" 0 (by decide) (by decide) b1.noFragment b2_frag
  · simpa using hCnt "fn main(" 0 (by decide) (by decide) b1.noMain b2_main
  · unfold bindingsClean; rw [List.append_assoc]
    exact natListContainsSub_append_right bindingsClean1 _ _ (natListContainsSub_append_left bindingsClean2 tailClean _ b2_hasG0B0)
  · exact hCnt "@group(0)@binding(0)" 1 (by decide) (by decide) b1.noG0B0 b2_cntG0B0
  · unfold bindingsClean; rw [List.append_assoc]
    exact natListContainsSub_append_right bindingsClean1 _ _ (natListContainsSub_append_left bindingsClean2 tailClean _ b2_hasG1B0)
  · exact hCnt "@group(1)@binding(0)" 1 (by decide) (by decide) b1.noG1B0 b2_cntG1B0
  · unfold bindingsClean; rw [List.append_assoc]
    rw [hasIndexedAssignNat_append_noPrefix _ bindingsClean1 _ 59 b1.lastTerm rfl (by decide) (by decide) hB1NoRo false,
        hasIndexedAssignNat_append_noPrefix _ bindingsClean2 _ 59 b2_last rfl (by decide) (by decide) b2_noRo false]
  · unfold bindingsClean; rw [List.append_assoc]
    rw [hasIndexedAssignNat_append_noPrefix _ bindingsClean1 _ 59 b1.lastTerm rfl (by decide) (by decide) b1.noPingIdx false,
        hasIndexedAssignNat_append_noPrefix _ bindingsClean2 _ 59 b2_last rfl (by decide) (by decide) b2_noPing false]

/-- Helper prefix skip lemma: any `HelperChunkOk h th` drops cleanly off ALL compute scanners! -/
theorem helper_prefix_skip {h : List Nat} {th : Nat} (hh : HelperChunkOk h th) (tail : List Nat) :
    let full := h ++ tail
    natListContainsSub full (strToNats "@group(") = natListContainsSub tail (strToNats "@group(") ∧
    natListContainsSub full (strToNats "@binding(") = natListContainsSub tail (strToNats "@binding(") ∧
    checkUniformNoShadowSinglePass false 0 full = checkUniformNoShadowSinglePass false 0 tail ∧
    natListContainsSub full (strToNats "var<private") = natListContainsSub tail (strToNats "var<private") ∧
    natListContainsSub full (strToNats "ptr<") = natListContainsSub tail (strToNats "ptr<") ∧
    hasWordPrefixNat (strToNats "enable ") false full = hasWordPrefixNat (strToNats "enable ") false tail ∧
    hasWordPrefixNat (strToNats "requires ") false full = hasWordPrefixNat (strToNats "requires ") false tail ∧
    hasWordPrefixNat (strToNats "alias ") false full = hasWordPrefixNat (strToNats "alias ") false tail ∧
    natListContainsSub full (strToNats "storageBarrier") = natListContainsSub tail (strToNats "storageBarrier") ∧
    natListContainsSub full (strToNats "textureBarrier") = natListContainsSub tail (strToNats "textureBarrier") ∧
    natListContainsSub full (strToNats "texture_storage_") = natListContainsSub tail (strToNats "texture_storage_") ∧
    natListContainsSub full (strToNats "r32float") = natListContainsSub tail (strToNats "r32float") ∧
    countSubNatAux (strToNats "var<storage") 0 full = countSubNatAux (strToNats "var<storage") 0 tail ∧
    countSubNatAux (strToNats "var<storage,read>") 0 full = countSubNatAux (strToNats "var<storage,read>") 0 tail ∧
    countSubNatAux (strToNats "var<storage,read_write>") 0 full = countSubNatAux (strToNats "var<storage,read_write>") 0 tail ∧
    countSubNatAux (strToNats "texture_") 0 full = countSubNatAux (strToNats "texture_") 0 tail ∧
    sumWorkgroupSramBytesNat 0 full = sumWorkgroupSramBytesNat 0 tail ∧
    countSubNatAux (strToNats "workgroupBarrier()") 0 full = countSubNatAux (strToNats "workgroupBarrier()") 0 tail ∧
    countSubNatAux (strToNats "workgroupUniformLoad(") 0 full = countSubNatAux (strToNats "workgroupUniformLoad(") 0 tail ∧
    extractComputeMainBodyNat full = extractComputeMainBodyNat tail ∧
    countSubNatAux (strToNats "@compute") 0 full = countSubNatAux (strToNats "@compute") 0 tail ∧
    countSubNatAux (strToNats "@vertex") 0 full = countSubNatAux (strToNats "@vertex") 0 tail ∧
    countSubNatAux (strToNats "@fragment") 0 full = countSubNatAux (strToNats "@fragment") 0 tail ∧
    countSubNatAux (strToNats "fn main(") 0 full = countSubNatAux (strToNats "fn main(") 0 tail ∧
    countSubNatAux (strToNats "@group(0)@binding(0)") 0 full = countSubNatAux (strToNats "@group(0)@binding(0)") 0 tail ∧
    countSubNatAux (strToNats "@group(1)@binding(0)") 0 full = countSubNatAux (strToNats "@group(1)@binding(0)") 0 tail ∧
    hasIndexedAssignNat (strToNats "ping_in_slab[") false full = hasIndexedAssignNat (strToNats "ping_in_slab[") false tail := by
  have hNotWord : isWgslWordNat th = false := by rcases hh.termOk with rfl | rfl <;> rfl
  have hNotMem : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → th ∉ strToNats s := by
    intro s hs; rcases hh.termOk with rfl | rfl; exact hs.1; exact hs.2
  have hCont : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → strToNats s ≠ [] →
      natListContainsSub h (strToNats s) = false →
      natListContainsSub (h ++ tail) (strToNats s) = natListContainsSub tail (strToNats s) := by
    intro s hs hne h0
    rw [natListContainsSub_append_term h tail (strToNats s) th hh.lastTerm (hNotMem s hs) hne, h0, Bool.false_or]
  have hCnt : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 h = 0 →
      countSubNatAux (strToNats s) 0 (h ++ tail) = countSubNatAux (strToNats s) 0 tail := by
    intro s hs hne h0
    rw [countSubNatAux_append_term (strToNats s) h tail th hh.lastTerm (hNotMem s hs) hne, h0, Nat.zero_add]
  have hWord : ∀ (s : String), (59 ∉ strToNats s ∧ 125 ∉ strToNats s) →
      hasWordPrefixNat (strToNats s) false h = false →
      hasWordPrefixNat (strToNats s) false (h ++ tail) = hasWordPrefixNat (strToNats s) false tail := by
    intro s hs h0
    rw [hasWordPrefixNat_append_term (strToNats s) h tail th hh.lastTerm hNotWord (hNotMem s hs) false, h0, Bool.false_or]
  exact ⟨
    hCont "@group(" (by decide) (by decide) hh.noGroup,
    hCont "@binding(" (by decide) (by decide) hh.noBinding,
    checkUniformNoShadow_append_term th hh.termOk h tail hh.lastTerm hh.noProgN hh.balAngles hh.noShadow,
    hCont "var<private" (by decide) (by decide) hh.noPriv,
    hCont "ptr<" (by decide) (by decide) hh.noPtr,
    hWord "enable " (by decide) hh.noEnable,
    hWord "requires " (by decide) hh.noRequires,
    hWord "alias " (by decide) hh.noAlias,
    hCont "storageBarrier" (by decide) (by decide) hh.noStBar,
    hCont "textureBarrier" (by decide) (by decide) hh.noTxBar,
    hCont "texture_storage_" (by decide) (by decide) hh.noTxSt,
    hCont "r32float" (by decide) (by decide) hh.noR32,
    hCnt "var<storage" (by decide) (by decide) hh.noStorage,
    hCnt "var<storage,read>" (by decide) (by decide) hh.noStorageR,
    hCnt "var<storage,read_write>" (by decide) (by decide) hh.noStorageRW,
    hCnt "texture_" (by decide) (by decide) hh.noTex,
    sumWorkgroupSramBytesNat_append_none h tail 0 th hh.lastTerm (hNotMem "var<workgroup" (by decide)) hh.noWg,
    hCnt "workgroupBarrier()" (by decide) (by decide) hh.noBar,
    hCnt "workgroupUniformLoad(" (by decide) (by decide) hh.noWgLoad,
    extractComputeMainBodyNat_append_skip h tail th hh.lastTerm (hNotMem "@compute@workgroup_size(" (by decide)) hh.noCompAttr,
    hCnt "@compute" (by decide) (by decide) hh.noCompute,
    hCnt "@vertex" (by decide) (by decide) hh.noVertex,
    hCnt "@fragment" (by decide) (by decide) hh.noFragment,
    hCnt "fn main(" (by decide) (by decide) hh.noMain,
    hCnt "@group(0)@binding(0)" (by decide) (by decide) hh.noG0B0,
    hCnt "@group(1)@binding(0)" (by decide) (by decide) hh.noG1B0,
    hasIndexedAssignNat_append_noPrefix (strToNats "ping_in_slab[") h tail th hh.lastTerm hNotWord (hNotMem "ping_in_slab[" (by decide)) (by decide) hh.noPingIdx false
  ⟩


theorem natListStartsWith_append_of_len_le (a b p : List Nat) (hlen : p.length ≤ a.length) :
    natListStartsWith (a ++ b) p = natListStartsWith a p := by
  induction p generalizing a with
  | nil => simp [natListStartsWith]
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, natListStartsWith]
      cases hEq : Nat.beq y x with
      | true => simp only [Bool.true_and]; exact ih ys (by simp at hlen; omega)
      | false => simp only [Bool.false_and]

theorem skipIdentColonNat_append (x res u : List Nat) (saw : Bool)
    (h : skipIdentColonNat saw x = some res) :
    skipIdentColonNat saw (x ++ u) = some (res ++ u) := by
  induction x generalizing res saw with
  | nil => simp [skipIdentColonNat] at h
  | cons c cs ih =>
    unfold skipIdentColonNat at h
    simp only [List.cons_append]
    conv => lhs; rw [skipIdentColonNat]
    cases hc58 : Nat.beq c 58 with
    | true =>
      simp only [hc58, ↓reduceIte] at h ⊢
      cases saw with
      | true => simp only [↓reduceIte] at h ⊢; injection h with heq; subst heq; rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    | false =>
      simp only [hc58, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hw : isWgslWordNat c with
      | true => simp only [hw, ↓reduceIte] at h ⊢; exact ih res true h
      | false => simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Reusable 3-declaration `var<workgroup>` SRAM accumulator lemma for `deckTile` (6,212 B) & `deckWide` (5,124 B). -/
theorem sram_step_three_wg (arrName : String) (cntStr : String) (cntVal : Nat)
    (hNoWg3 : natListContainsSub (strToNats ("ar<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")) (strToNats "var<workgroup") = false)
    (hCntParse : ∀ tail, parseDecimalNatUntil 62 false 0 (strToNats (cntStr ++ ">;") ++ tail) = some (cntVal, 59 :: tail))
    (hArrIdent : ∀ tail, skipIdentColonNat false (strToNats (arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") ++ tail) =
      some (strToNats ("array<vec4<f32>," ++ cntStr ++ ">;") ++ tail))
    (tail : List Nat) :
    sumWorkgroupSramBytesNat 0
      (strToNats ("var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") ++ tail) =
    sumWorkgroupSramBytesNat (1024 + 4 + 16 * cntVal) tail := by
  have hStepOne : ∀ (acc : Nat) (decl : String) (bytes : Nat) (t : List Nat),
      natListStartsWith (strToNats decl) (strToNats "var<workgroup") = true →
      13 ≤ (strToNats decl).length →
      (strToNats decl).tail.getLast? = some 59 →
      natListContainsSub (strToNats decl).tail (strToNats "var<workgroup") = false →
      parseWorkgroupDeclBytes ((strToNats decl).drop 13 ++ t) = some bytes →
      sumWorkgroupSramBytesNat acc (strToNats decl ++ t) = sumWorkgroupSramBytesNat (acc + bytes) t := by
    intro acc decl bytes t hSw hLen hLast hNoWg hParse
    cases hd : strToNats decl with
    | nil => rw [hd] at hLen; simp at hLen
    | cons d ds =>
      rw [List.cons_append]
      conv => lhs; rw [sumWorkgroupSramBytesNat.eq_def]
      dsimp only
      rw [← List.cons_append, ← hd, natListStartsWith_append_true _ _ _ hSw]
      simp only [↓reduceIte, List.drop_append_of_le_length hLen, hParse]
      rw [hd] at hLast hNoWg
      exact sumWorkgroupSramBytesNat_append_none ds t (acc + bytes) 59 hLast (by decide) hNoWg
  have hSplit :
      strToNats ("var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") =
      strToNats "var<workgroup>sh_prog:array<u32,256>;" ++
      (strToNats "var<workgroup>sh_prog_len:u32;" ++
       strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")) := by
    have hP : "var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>" =
        "var<workgroup>sh_prog:array<u32,256>;" ++ ("var<workgroup>sh_prog_len:u32;" ++ "var<workgroup>") := rfl
    rw [hP, String.append_assoc, String.append_assoc, String.append_assoc, String.append_assoc]
    simp only [strToNats_append, List.append_assoc]
  rw [hSplit, List.append_assoc, List.append_assoc]
  have hDecl1 : strToNats "var<workgroup>sh_prog:array<u32,256>;" = fastNats "var<workgroup>sh_prog:array<u32,256>;" := strToNats_eq_fastNats _ (by decide)
  have hDecl2 : strToNats "var<workgroup>sh_prog_len:u32;" = fastNats "var<workgroup>sh_prog_len:u32;" := strToNats_eq_fastNats _ (by decide)
  -- 1. `sh_prog:array<u32,256>;` -> 1024
  rw [hStepOne 0 "var<workgroup>sh_prog:array<u32,256>;" 1024 _
    (by rw [hDecl1]; decide) (by rw [hDecl1]; decide) (by rw [hDecl1]; decide) (by rw [hDecl1]; decide) (by
    have hD : (strToNats "var<workgroup>sh_prog:array<u32,256>;").drop 13 = 62 :: fastNats "sh_prog:array<u32,256>;" := by rw [hDecl1]; decide
    rw [hD, List.cons_append]; simp only [parseWorkgroupDeclBytes]
    rw [skipIdentColonNat_append _ (fastNats "array<u32,256>;") _ false (by decide)]
    dsimp only
    have hSw : ∀ (p : String) (u : List Nat), (strToNats p).length ≤ (fastNats "array<u32,256>;").length →
        natListStartsWith (fastNats "array<u32,256>;" ++ u) (strToNats p) = natListStartsWith (fastNats "array<u32,256>;") (strToNats p) :=
      fun p u hp => natListStartsWith_append_of_len_le _ u _ hp
    simp only [hSw "u32;" _ (by decide), hSw "i32;" _ (by decide), hSw "f32;" _ (by decide),
      hSw "vec2<u32>;" _ (by decide), hSw "vec2<f32>;" _ (by decide), hSw "vec4<u32>;" _ (by decide),
      hSw "vec4<f32>;" _ (by decide), hSw "array<u32," _ (by decide)]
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
    rw [hPre2]; simp only [List.cons_append, List.nil_append]; rfl)]
  -- 2. `sh_prog_len:u32;` -> 4
  rw [hStepOne (0 + 1024) "var<workgroup>sh_prog_len:u32;" 4 _
    (by rw [hDecl2]; decide) (by rw [hDecl2]; decide) (by rw [hDecl2]; decide) (by rw [hDecl2]; decide) (by
    have hD : (strToNats "var<workgroup>sh_prog_len:u32;").drop 13 = 62 :: fastNats "sh_prog_len:u32;" := by rw [hDecl2]; decide
    rw [hD, List.cons_append]; simp only [parseWorkgroupDeclBytes]
    rw [skipIdentColonNat_append _ (fastNats "u32;") _ false (by decide)]
    dsimp only
    rw [natListStartsWith_append_true _ _ _ (by decide)]; rfl)]
  -- 3. `arrName:array<vec4<f32>,cntStr>;` -> 16 * cntVal
  have hDecl3 : strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") =
      strToNats "var<workgroup" ++ (62 :: strToNats (arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")) := by
    simp only [strToNats_append, List.append_assoc]
    have hP : strToNats "var<workgroup>" = strToNats "var<workgroup" ++ [62] := by decide
    rw [hP, List.append_assoc]; rfl
  have hSw3 : natListStartsWith (strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")) (strToNats "var<workgroup") = true := by
    rw [hDecl3]; exact natListStartsWith_append_true _ _ _ (by decide)
  have hDrop3 : (strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")).drop 13 =
      62 :: strToNats (arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") := by
    rw [hDecl3, List.drop_append_of_le_length (by decide)]; simp [show (strToNats "var<workgroup").length = 13 by decide]
  have hTail3 : (strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")).tail =
      strToNats ("ar<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") := by
    have hV : strToNats "var<workgroup>" = 118 :: strToNats "ar<workgroup>" := by decide
    simp only [strToNats_append, hV, List.cons_append]; rfl
  have hLast3 : (strToNats ("var<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;")).tail.getLast? = some 59 := by
    rw [hTail3]
    have hEnd : strToNats ("ar<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr ++ ">;") =
        strToNats ("ar<workgroup>" ++ arrName ++ ":array<vec4<f32>," ++ cntStr) ++ [62, 59] := by simp only [strToNats_append]; rfl
    rw [hEnd, getLast?_append_ne_nil _ _ (by decide)]; rfl
  rw [hStepOne (0 + 1024 + 4) _ (16 * cntVal) tail hSw3 (by rw [hDecl3, List.length_append]; simp [show (strToNats "var<workgroup").length = 13 by decide]) hLast3 (by rw [hTail3]; exact hNoWg3)]
  rw [hDrop3, List.cons_append]; simp only [parseWorkgroupDeclBytes]
  rw [hArrIdent tail]; dsimp only
  have hTyEq : strToNats ("array<vec4<f32>," ++ cntStr ++ ">;") = strToNats "array<vec4<f32>," ++ strToNats (cntStr ++ ">;") := by
    simp only [strToNats_append, List.append_assoc]
  rw [hTyEq, List.append_assoc]
  have hSw : ∀ (p : String), (strToNats p).length ≤ (strToNats "array<vec4<f32>,").length →
      natListStartsWith (strToNats "array<vec4<f32>," ++ (strToNats (cntStr ++ ">;") ++ tail)) (strToNats p) =
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats p) :=
    fun p hp => natListStartsWith_append_of_len_le _ _ _ hp
  have hArr : natListStartsWith (strToNats "array<vec4<f32>," ++ (strToNats (cntStr ++ ">;") ++ tail)) (strToNats "array<vec4<f32>,") = true :=
    natListStartsWith_append_true _ _ _ (by decide)
  simp only [hSw "u32;" (by decide), hSw "i32;" (by decide), hSw "f32;" (by decide),
    hSw "vec2<u32>;" (by decide), hSw "vec2<f32>;" (by decide), hSw "vec4<u32>;" (by decide),
    hSw "vec4<f32>;" (by decide), hSw "array<u32," (by decide), hSw "array<i32," (by decide),
    hSw "array<f32," (by decide), hSw "array<vec4<u32>," (by decide), hArr]
  have hFs :
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "u32;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "i32;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "f32;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "vec2<u32>;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "vec2<f32>;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "vec4<u32>;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "vec4<f32>;") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "array<u32,") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "array<i32,") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "array<f32,") = false ∧
      natListStartsWith (strToNats "array<vec4<f32>,") (strToNats "array<vec4<u32>,") = false := by decide
  simp only [hFs.1, hFs.2.1, hFs.2.2.1, hFs.2.2.2.1, hFs.2.2.2.2.1, hFs.2.2.2.2.2.1, hFs.2.2.2.2.2.2.1,
    hFs.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.2.2.2,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [List.drop_append_of_le_length (by decide), show (strToNats "array<vec4<f32>,").drop 16 = [] by decide, List.nil_append, hCntParse tail]; rfl

end Wrela.Proof.WgslSemanticsParts
