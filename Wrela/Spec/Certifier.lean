/-
Refinement-to-Bytes `.wreel` + `FrameGraph` Certifier Specification (`Wrela.Spec.Certifier`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, FluxIsa, PhaseIsa}` only).
Specifies:
1. MDT macro certification (`first_write(60) >= last_read(61..63)`, remapped scratch `58, 59`,
   and `dst + width <= peak_regs`).
2. Structured PHASE branch certification (`vmBranchTarget == jitBranchTarget`, zero jump into
   word `W1` of 2-word Format E instructions).
3. `FrameGraph` VRAM disjointness (`NoVramAlias`).
4. Bounded WCET (`<= W_tier`) for certified bundles.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.FluxIsa
import Wrela.Spec.PhaseIsa

namespace Wrela.Spec.Certifier

open Wrela.Spec.Genesis
open Wrela.Spec.FluxIsa
open Wrela.Spec.PhaseIsa

/-- A single primitive operation inside an MDT Ring-2 macro body.
    Register `60` = `MACRO_ARG_DST`; `61..63` = `MACRO_ARG_A/B/T`; `58..59` = `MACRO_SCRATCH_0/1`. -/
structure MdtBodyOp where
  dst : Nat
  reads : List Nat
  width : Nat
  deriving DecidableEq, BEq

structure MdtMacro where
  macroId : Nat
  body : List MdtBodyOp
  deriving DecidableEq, BEq

/-- Computes the earliest index writing register `r` (or `none` if never written). -/
def firstWriteIdx (body : List MdtBodyOp) (r : Nat) : Option Nat :=
  let rec go (idx : Nat) : List MdtBodyOp → Option Nat
    | [] => none
    | op :: rest => if op.dst == r then some idx else go (idx + 1) rest
  go 0 body

/-- Computes the latest index reading any register in `61..63` (or `none` if none read). -/
def lastArgReadIdx (body : List MdtBodyOp) : Option Nat :=
  let rec go (idx : Nat) (best : Option Nat) : List MdtBodyOp → Option Nat
    | [] => best
    | op :: rest =>
      let readsArg := op.reads.any (fun r => r == 61 || r == 62 || r == 63)
      let best' := if readsArg then some idx else best
      go (idx + 1) best' rest
  go 0 none body

/-- Checks MDT soundness (`first_write(60) >= last_read(61..63)`, writes only `60`/`58`/`59`,
    and scratch slots `peakRegs, peakRegs + 1 < tierRegCap`). -/
def certifyMdtMacro (m : MdtMacro) (peakRegs tierRegCap : Nat) : Bool :=
  let writesAllowed := m.body.all (fun op =>
    (op.dst == 60 || op.dst == 58 || op.dst == 59) && op.width >= 1 &&
    (if op.dst == 60 then op.width ≤ peakRegs else true))
  let scratchFit := peakRegs + 2 ≤ tierRegCap
  let orderOk :=
    match firstWriteIdx m.body 60, lastArgReadIdx m.body with
    | some fw, some lr => fw >= lr
    | _, _ => true
  writesAllowed && scratchFit && orderOk

/-- Computes the exact list of valid instruction-start PCs (excluding `W1` of 2-word Format E ops). -/
def validInstructionPcs (words : List (BitVec 32)) : List Nat :=
  let rec go (pc : Nat) (skipNext : Bool) : List (BitVec 32) → List Nat
    | [] => []
    | w :: rest =>
      if skipNext then
        go (pc + 1) false rest
      else
        let code : BitVec 7 := w.truncate 7
        let isWide := wordLenOfCode code == 2
        pc :: go (pc + 1) isWide rest
  go 0 false words

/-- Structured branch record comparing VM relative target and JIT block-depth target. -/
structure BranchCheck where
  vmTarget : Nat
  jitTarget : Nat
  deriving DecidableEq, BEq

/-- Certifies all branch targets land on valid instruction starts (never `W1`) and agree between VM & JIT. -/
def certifyBranches (words : List (BitVec 32)) (branches : List BranchCheck) : Bool :=
  let validPcs := validInstructionPcs words
  branches.all (fun b => b.vmTarget == b.jitTarget && validPcs.contains b.vmTarget)

/-- Frame-graph pass slab descriptor. -/
structure PassSlabDesc where
  passId : Nat
  readSlabs : List Nat
  writeSlabs : List Nat
  wcetOps : Nat
  deriving DecidableEq, BEq

/-- Checks that a single pass never reads and writes the same VRAM slab (`NoVramAlias`). -/
def passDisjoint (p : PassSlabDesc) : Bool :=
  p.readSlabs.all (fun r => !p.writeSlabs.contains r)

/-- Certifier input bundle abstraction bound directly to executable words and passes. -/
structure CertInput where
  tierRegCap : Nat
  tierWcetCap : Nat
  peakRegs : Nat
  fluxWords : List (BitVec 32)
  phaseWords : List (BitVec 32)
  branches : List BranchCheck
  macros : List MdtMacro
  passes : List PassSlabDesc
  deriving DecidableEq, BEq

/-- Executable bundle certifier returning `true` iff WCET, FLUX encoding, MDT macros,
    PHASE branch targets, and FrameGraph VRAM disjointness all pass. -/
def certifyWreel (inp : CertInput) : Bool :=
  let fluxOk :=
    inp.fluxWords.length ≤ inp.tierWcetCap &&
    (inp.fluxWords.zipIdx).all (fun (w, pc) =>
      match decodeFluxWord w with
      | none => false
      | some inst => fluxInstValidAt pc inst)
  let mdtOk := inp.macros.all (fun m => certifyMdtMacro m inp.peakRegs inp.tierRegCap)
  let brOk := certifyBranches inp.phaseWords inp.branches
  let graphOk := inp.passes.all (fun p => passDisjoint p && p.wcetOps ≤ inp.tierWcetCap)
  fluxOk && mdtOk && brOk && graphOk

/-- Pure-Kernel proposition linking `passDisjoint p = true` directly to Genesis `NoVramAlias`. -/
theorem passDisjoint_implies_noVramAlias (p : PassSlabDesc) (h : passDisjoint p = true) :
    NoVramAlias p.readSlabs p.writeSlabs := by
  intro r hr w hw heq
  subst heq
  unfold passDisjoint at h
  rw [List.all_eq_true] at h
  have hr' := h r hr
  have hmem : p.writeSlabs.contains r = true := List.elem_eq_true_of_mem hw
  rw [hmem] at hr'
  cases hr'

/-- Pure-Kernel soundness theorem: `certifyWreel inp = true` implies `NoVramAlias` for every pass
    and `vmTarget = jitTarget` for every branch. -/
theorem certifyWreel_sound (inp : CertInput) (h : certifyWreel inp = true) :
    inp.fluxWords.length ≤ inp.tierWcetCap ∧
    (∀ b, b ∈ inp.branches → b.vmTarget = b.jitTarget) ∧
    (∀ p, p ∈ inp.passes → NoVramAlias p.readSlabs p.writeSlabs ∧ p.wcetOps ≤ inp.tierWcetCap) := by
  unfold certifyWreel at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hlen, _⟩, _⟩, hbr⟩, hgr⟩
  refine ⟨hlen, ?_, ?_⟩
  · intro b hb
    unfold certifyBranches at hbr
    rw [List.all_eq_true] at hbr
    have hbb := hbr b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hbb
    exact hbb.1
  · intro p hp
    rw [List.all_eq_true] at hgr
    have hpp := hgr p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
    exact ⟨passDisjoint_implies_noVramAlias p hpp.1, hpp.2⟩

-- Concrete positive & negative witnesses (Pure-Kernel)

private def goodFluxWord : BitVec 32 :=
  encodeFluxWord { op := .add, dst := 1#6, ra := 2#6, rb := 3#6, rc := 0#6, exact := true }

private def goodMacro : MdtMacro :=
  { macroId := 0, body := [
      { dst := 58, reads := [61, 62], width := 1 },
      { dst := 60, reads := [58, 63], width := 1 }
    ] }

private def earlyClobberMacro : MdtMacro :=
  { macroId := 1, body := [
      { dst := 60, reads := [61], width := 1 },
      { dst := 58, reads := [62], width := 1 }
    ] }

theorem witness_accept_certifier :
    certifyWreel {
      tierRegCap := 12, tierWcetCap := 64, peakRegs := 8,
      fluxWords := [goodFluxWord],
      phaseWords := [0x00000078#32, 0x00000000#32, 0x00000064#32], -- CONST_64 (2 words) + RETURN
      branches := [{ vmTarget := 2, jitTarget := 2 }],
      macros := [goodMacro],
      passes := [{ passId := 0, readSlabs := [0, 1], writeSlabs := [2], wcetOps := 32 }]
    } = true := by
  decide

theorem witness_reject_cert_early_clobber :
    certifyMdtMacro earlyClobberMacro 8 12 = false := by
  decide

theorem witness_reject_cert_vram_overlap :
    passDisjoint { passId := 0, readSlabs := [0, 2], writeSlabs := [2, 3], wcetOps := 16 } = false := by
  decide

theorem witness_reject_cert_w1_jump :
    -- Word 0 is CONST_64 (Format E, 2 words), so PC 1 is `W1` and MUST be rejected as a branch target
    certifyBranches [0x00000078#32, 0x00000000#32, 0x00000064#32] [{ vmTarget := 1, jitTarget := 1 }] = false := by
  decide

end Wrela.Spec.Certifier
