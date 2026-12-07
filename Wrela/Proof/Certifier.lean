/-
Certifier & Ring-2 Macro Expansion Bisimulation Proofs (`Wrela.Proof.Certifier`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Connects `Wrela.Spec.Certifier` directly to `VerifiedCertifier` and proves Ring-2 MDT
macro expansion bisimulation & early-clobber preservation.
-/

import Wrela.Spec.Certifier
import Wrela.Impl.Frontend.Lower

namespace Wrela.Proof.Certifier

open Wrela.Spec.Genesis
open Wrela.Spec.Certifier
open Wrela.Impl.Frontend.Lower

abbrev RegFile := Nat → UInt32

structure PrimInst where
  dst : Nat
  eval : RegFile → UInt32

def execPrim (inst : PrimInst) (rf : RegFile) : RegFile :=
  fun r => if r == inst.dst then inst.eval rf else rf r

def execSeq : List PrimInst → RegFile → RegFile
  | [], rf => rf
  | i :: is, rf => execSeq is (execPrim i rf)

def AgreeOn (live : Nat → Bool) (rf1 rf2 : RegFile) : Prop :=
  ∀ r, live r = true → rf1 r = rf2 r

def WritesWithin (allowed : Nat → Bool) : List PrimInst → Prop
  | [] => True
  | i :: is => allowed i.dst = true ∧ WritesWithin allowed is

theorem writes_outside_preserves (xs : List PrimInst) (allowed untouched : Nat → Bool)
    (hdisj : ∀ r, allowed r = true → untouched r = false)
    (hw : WritesWithin allowed xs) (rf : RegFile) :
    AgreeOn untouched (execSeq xs rf) rf := by
  induction xs generalizing rf with
  | nil => intro r _; rfl
  | cons x xs ih =>
    intro r hr
    rcases hw with ⟨hx, hxs⟩
    have h1 := ih hxs (execPrim x rf) r hr
    rw [execSeq, h1]
    simp only [execPrim]
    have hne : (r == x.dst) = false := by
      cases hEq : (r == x.dst)
      · rfl
      · have hEq' : r = x.dst := beq_iff_eq.mp hEq
        subst hEq'
        have hf := hdisj x.dst hx
        rw [hr] at hf
        cases hf
    simp [hne]

structure CertifiedMacro where
  dst : Nat
  scratch : Nat → Bool
  body : List PrimInst
  writesOk : WritesWithin (fun r => (r == dst) || scratch r) body

theorem macro_expansion_bisimulation (m : CertifiedMacro) (rf : RegFile) :
    let rfExp := execSeq m.body rf
    let rfFused : RegFile := fun r => if r == m.dst then rfExp m.dst else rf r
    AgreeOn (fun r => !m.scratch r) rfExp rfFused := by
  dsimp only
  intro r hr
  by_cases hd : r = m.dst
  · subst hd; simp
  · have hnot : (r == m.dst) = false := beq_false_of_ne hd
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hpres := writes_outside_preserves m.body
      (fun k => (k == m.dst) || m.scratch k)
      (fun k => !(k == m.dst) && !m.scratch k)
      (by intro k hk; cases h1 : (k == m.dst) <;> cases h2 : m.scratch k <;> simp_all)
      m.writesOk rf
    exact hpres r (by simp [hnot, hr])

theorem macro_no_early_clobber (pre : List PrimInst) (dst : Nat) (scratch : Nat → Bool)
    (hdisj : scratch dst = false) (hpre : WritesWithin scratch pre) (rf : RegFile) :
    execSeq pre rf dst = rf dst := by
  have hpres := writes_outside_preserves pre scratch (fun r => !scratch r)
    (by intro r hr; simp [hr]) hpre rf
  exact hpres dst (by simp [hdisj])

/-- Pure-Kernel `VerifiedCertifier` theorem linking production `Lower.runtimeCertifierImpl` to Genesis `NoVramAlias`. -/
theorem verifiedCertifierWitness : VerifiedCertifier runtimeCertifierImpl := {
  sound := by
    intro inp hchk
    have hs := certifyWreel_sound inp hchk
    refine ⟨hchk, ?_, ?_⟩
    · intro p hp
      exact (hs.2.2.2.2 p hp).1
    · dsimp only [runtimeCertifierImpl] at hchk ⊢
      unfold certifyWreel at hchk
      simp only [Bool.and_eq_true] at hchk
      rw [List.all_eq_true]
      intro p hp
      have hgr := hchk.2
      rw [List.all_eq_true] at hgr
      have hpp := hgr p hp
      simp only [Bool.and_eq_true] at hpp
      exact hpp.1
}

private theorem trunc7_pack_pure (c : BitVec 7) (dst ra rb rc : BitVec 6) (ex : Bool) :
    (c.zeroExtend 32 |||
      (dst.zeroExtend 32 <<< 7) |||
      (ra.zeroExtend 32 <<< 13) |||
      (rb.zeroExtend 32 <<< 19) |||
      (rc.zeroExtend 32 <<< 25) |||
      (if ex then 1#32 <<< 31 else 0#32)).truncate 7 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : i < 32 := by omega
  have h7 : i < 7 := hi
  have h13 : i < 13 := by omega
  have h19 : i < 19 := by omega
  have h25 : i < 25 := by omega
  have hex : (if ex = true then (1#32 <<< 31) else 0#32).getLsbD i = false := by
    cases ex
    · simp
    · match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, h7, h32, h13, h19, h25, hex,
    decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]

private theorem trunc7_encodeFluxWord_nonMacro (op : Wrela.Spec.FluxIsa.FluxOp)
    (hnm : op ≠ .macroCall) (dst ra rb rc : BitVec 6) (ex : Bool) :
    (Wrela.Spec.FluxIsa.encodeFluxWord
      { op := op, dst := dst, ra := ra, rb := rb, rc := rc, exact := ex }).truncate 7 = op.code := by
  cases op with
  | macroCall => exact absurd rfl hnm
  | nop | add | sub | mul | div | fma | min | max | abs | neg | sqrt | rsqrt
  | sin | cos | exp2 | log2 | floor | ceil | fract | clamp | mix | step | smoothstep
  | dot3 | cross3 | length3 | norm3 | select | cmpLt | cmpLe | cmpEq | mov | constF12
  | loadEnv | loadParam | storeOut | skipIfGt | skipIfLe | loopBegin | loopEnd | extOp =>
    exact trunc7_pack_pure _ dst ra rb rc ex

private theorem decodeFluxWord_encode_nonMacro (op : Wrela.Spec.FluxIsa.FluxOp)
    (dst ra rb rc : BitVec 6) (ex : Bool) (hNonMacro : op ≠ .macroCall) :
    (Wrela.Spec.FluxIsa.decodeFluxWord (Wrela.Spec.FluxIsa.encodeFluxWord
      { op := op, dst := dst, ra := ra, rb := rb, rc := rc, exact := ex })).isSome = true := by
  unfold Wrela.Spec.FluxIsa.decodeFluxWord
  rw [trunc7_encodeFluxWord_nonMacro op hNonMacro]
  dsimp only
  rw [Wrela.Spec.FluxIsa.fluxOp_ofCode_code]; rfl

private theorem compileFluxExprRec_decodable (acc : Wrela.Spec.CompilerTV.AccuracyClass)
    (fe : Wrela.Spec.CompilerTV.FluxExpr) :
    ∀ (varMap : List Nat) (dst : Nat) (pool : List Int),
      (compileFluxExprRec acc varMap dst fe pool).1.all
        (fun w => (Wrela.Spec.FluxIsa.decodeFluxWord w).isSome) = true := by
  induction fe with
  | const v =>
    intro varMap dst pool
    simp [compileFluxExprRec, decodeFluxWord_encode_nonMacro]
  | var i =>
    intro varMap dst pool
    simp [compileFluxExprRec, decodeFluxWord_encode_nonMacro]
  | neg a iha =>
    intro varMap dst pool
    simp [compileFluxExprRec, iha, decodeFluxWord_encode_nonMacro]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro varMap dst pool
    simp [compileFluxExprRec, iha, ihb, decodeFluxWord_encode_nonMacro]
  | fma a b c iha ihb ihc =>
    intro varMap dst pool
    cases acc <;> simp [compileFluxExprRec, iha, ihb, ihc, decodeFluxWord_encode_nonMacro]
  | select c t f ihc iht ihf =>
    intro varMap dst pool
    simp [compileFluxExprRec, iht, ihf, ihc, decodeFluxWord_encode_nonMacro]
  | letShare bound body ihb ihbody =>
    intro varMap dst pool
    simp [compileFluxExprRec, ihb, ihbody, decodeFluxWord_encode_nonMacro]

/-- Structural Impl binding: every `FluxExpr` lowered by `Lower.compileFluxExprRec` produces
    spec-decodable `FluxInst` words (Pure-Kernel, zero `bv_decide`). -/
theorem lower_compileFluxExpr_decodable (acc : Wrela.Spec.CompilerTV.AccuracyClass)
    (fe : Wrela.Spec.CompilerTV.FluxExpr) (r : BitVec 6) (pool : List Int) :
    (compileFluxExprRec acc [0, 1, 2, 3, 4, 5, 6, 7] r.toNat fe pool).1.all
      (fun w => (Wrela.Spec.FluxIsa.decodeFluxWord w).isSome) = true :=
  compileFluxExprRec_decodable acc fe [0, 1, 2, 3, 4, 5, 6, 7] r.toNat pool

end Wrela.Proof.Certifier
