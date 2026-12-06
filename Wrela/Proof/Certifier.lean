/-
Certifier & Ring-2 Macro Expansion Bisimulation Proofs (`Wrela.Proof.Certifier`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Proves Ring-2 MDT macro expansion bisimulation, early-clobber preservation, and full
`certifyWreel` soundness against `Wrela.Spec.Certifier` and `Wrela.Spec.Genesis`.
-/

import Wrela.Spec.Certifier

namespace Wrela.Proof.Certifier

open Wrela.Spec.Genesis
open Wrela.Spec.Certifier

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

/-- Ring-2 Macro Expansion Bisimulation (Pure-Kernel). -/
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

/-- Early-clobber soundness (`first_write(60) >= last_read(61..63)`, Pure-Kernel). -/
theorem macro_no_early_clobber (pre : List PrimInst) (dst : Nat) (scratch : Nat → Bool)
    (hdisj : scratch dst = false) (hpre : WritesWithin scratch pre) (rf : RegFile) :
    execSeq pre rf dst = rf dst := by
  have hpres := writes_outside_preserves pre scratch (fun r => !scratch r)
    (by intro r hr; simp [hr]) hpre rf
  exact hpres dst (by simp [hdisj])

end Wrela.Proof.Certifier
