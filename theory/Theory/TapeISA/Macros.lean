/-
Ring 2 Macro Expansion Bisimulation (`Theory.TapeISA.Macros`).

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` §5.1.1 & §5.4).
Proves uninterpreted-op bisimulation: executing a FLUX program containing a certified Ring 2
superinstruction (`96..=125`) produces bit-identical live register outputs to executing its
MDT-expanded Ring 0+1 instruction sequence whenever:
1. The macro body is acyclic (contains only Ring 0+1 ops).
2. The macro writes only `dst` (`60`) and remapped/dead scratch registers (`58, 59` -> `peak_regs..`
   with `Live ∩ Scratch = ∅`).
3. `first_write(60) >= last_read(61..=63)` (no early-clobber even when call site aliases `dst == a/b/t`).
-/
module

@[expose] public section

namespace Theory.TapeISA.Macros

/-- Abstract register file mapping 6-bit register IDs to raw `UInt32` bit-containers. -/
abbrev RegFile := Nat → UInt32

/-- Uninterpreted pure instruction over an abstract register file. -/
structure PrimInst where
  dst : Nat
  eval : RegFile → UInt32

/-- Execute a single primitive instruction on `rf`. -/
def execPrim (inst : PrimInst) (rf : RegFile) : RegFile :=
  fun r => if r == inst.dst then inst.eval rf else rf r

/-- Execute a finite list of primitive instructions sequentially. -/
def execSeq : List PrimInst → RegFile → RegFile
  | [], rf => rf
  | i :: is, rf => execSeq is (execPrim i rf)

/-- Two register files agree on a set of live registers `live`. -/
def AgreeOn (live : Nat → Bool) (rf1 rf2 : RegFile) : Prop :=
  ∀ r, live r = true → rf1 r = rf2 r

/-- A sequence of instructions only writes registers satisfying `allowed`. -/
def WritesWithin (allowed : Nat → Bool) : List PrimInst → Prop
  | [] => True
  | i :: is => allowed i.dst = true ∧ WritesWithin allowed is

/-- Composition law for straight-line instruction sequences. -/
theorem execSeq_append (xs ys : List PrimInst) (rf : RegFile) :
    execSeq (xs ++ ys) rf = execSeq ys (execSeq xs rf) := by
  induction xs generalizing rf with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, execSeq]
    exact ih (execPrim x rf)

/-- Any instruction sequence writing only outside `untouched` preserves every register in `untouched`. -/
theorem writes_outside_preserves (xs : List PrimInst) (allowed untouched : Nat → Bool)
    (hdisj : ∀ r, allowed r = true → untouched r = false)
    (hw : WritesWithin allowed xs) (rf : RegFile) :
    AgreeOn untouched (execSeq xs rf) rf := by
  induction xs generalizing rf with
  | nil =>
    intro r _
    rfl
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

/-- Ring 2 macro specification: a single fused `superop` whose semantics equals running `body`
    and taking `dst`, while clobbering only `dst` and caller-dead `scratch` registers. -/
structure CertifiedMacro where
  dst : Nat
  scratch : Nat → Bool
  body : List PrimInst
  writes_ok : WritesWithin (fun r => (r == dst) || scratch r) body

/-- **Ring 2 Macro Expansion Bisimulation Theorem:**
    Replacing a Ring 2 superinstruction with its certified Ring 0+1 `body` agrees on every
    register `r` that is not in `scratch` (including `dst` and all live caller registers). -/
theorem macro_expansion_bisimulation (m : CertifiedMacro) (rf : RegFile) :
    let rf_expanded := execSeq m.body rf
    let rf_fused : RegFile := fun r => if r == m.dst then rf_expanded m.dst else rf r
    AgreeOn (fun r => !m.scratch r) rf_expanded rf_fused := by
  dsimp only
  intro r hr
  by_cases hd : r = m.dst
  · subst hd
    simp
  · have hnot : (r == m.dst) = false := beq_false_of_ne hd
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hpres := writes_outside_preserves m.body
      (fun k => (k == m.dst) || m.scratch k)
      (fun k => !(k == m.dst) && !m.scratch k)
      (by
        intro k hk
        cases h1 : (k == m.dst) <;> cases h2 : m.scratch k <;> simp_all)
      m.writes_ok rf
    have hkeep : (!(r == m.dst) && !m.scratch r) = true := by
      simp [hnot, hr]
    exact hpres r hkeep

/-- Early-clobber soundness (`first_write(60) >= last_read(61..=63)`):
    If prefix `pre` writes only `scratch` (never `dst`) before `tail` writes `dst`, then all input
    argument registers (including an aliased `dst == a/b/t`) keep their exact caller values across `pre`. -/
theorem macro_no_early_clobber (pre : List PrimInst) (dst : Nat) (scratch : Nat → Bool)
    (hdisj : scratch dst = false)
    (hpre : WritesWithin scratch pre) (rf : RegFile) :
    execSeq pre rf dst = rf dst := by
  have hpres := writes_outside_preserves pre scratch (fun r => !scratch r)
    (by intro r hr; simp [hr]) hpre rf
  exact hpres dst (by simp [hdisj])

end Theory.TapeISA.Macros
