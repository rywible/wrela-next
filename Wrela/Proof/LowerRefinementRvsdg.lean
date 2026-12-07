/-
Stage C Pure-Kernel Lowering Refinement Proofs — Part 2 (`Wrela.Proof.LowerRefinementRvsdg`).

Pure-Kernel Tier (zero `bv_decide`, zero `sorry`, zero custom axioms, zero wildcards on closed enums).
Directly imports production `Wrela.Impl.Frontend.Lower` and `Wrela.Proof.LowerRefinementIsa` and proves:
- Complete Leg 2 (`lowerPhaseExprImpl` + `optLowerPhaseImpl`).
- Complete Leg 3 (`lowerFluxExprImpl` + `optLowerFluxImpl` + `sanitizeF32Impl`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.Certifier
import Wrela.Spec.CompilerTV
import Wrela.Spec.LowerRefinement
import Wrela.Impl.Frontend.Lower
import Wrela.Proof.LowerRefinementIsa

namespace Wrela.Proof.LowerRefinementRvsdg

open Wrela.Spec.Genesis
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.Certifier
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Impl.Frontend.Lower
open Wrela.Proof.LowerRefinementIsa

-- ============================================================================
-- Section 5: Leg 2 Complete Proofs (`lowerPhaseExprImpl` + `optLowerPhaseImpl`)
-- ============================================================================

theorem compilePhaseExprRec_len (dst : Nat) (pe : PhaseExpr) :
    (compilePhaseExprRec dst pe).length ≤ 6 * phaseExprSize pe := by
  induction pe generalizing dst with
  | const32 _ => simp [compilePhaseExprRec, emitConst32, phaseExprSize]
  | var32 _ => simp [compilePhaseExprRec, phaseExprSize]
  | add32 a b iha ihb | sub32 a b iha ihb | mul32 a b iha ihb | divS32 a b iha ihb
  | remS32 a b iha ihb | and32 a b iha ihb | or32 a b iha ihb | xor32 a b iha ihb | ltS32 a b iha ihb =>
    have h1 := iha dst; have h2 := ihb (dst + 1)
    simp only [compilePhaseExprRec, List.length_append, List.length_singleton, phaseExprSize]; omega
  | eq32 a b iha ihb =>
    have h1 := iha dst; have h2 := ihb (dst + 1)
    simp only [compilePhaseExprRec, List.length_append, List.length_cons, List.length_nil, phaseExprSize]; omega
  | gamma c t f ihc iht ihf =>
    have h1 := ihc dst; have h2 := iht dst; have h3 := ihf dst
    simp only [compilePhaseExprRec, List.length_append, List.length_singleton, phaseExprSize]; omega
  | theta init _ _ ihi =>
    have h1 := ihi dst
    simp only [compilePhaseExprRec, emitConst32, List.length_append, List.length_cons, List.length_nil, phaseExprSize]; omega

theorem compilePhaseExprRec_segCert (dst : Nat) (pe : PhaseExpr) (hsz : phaseExprSize pe ≤ 256) :
    PhaseSegCert (compilePhaseExprRec dst pe) := by
  induction pe generalizing dst with
  | const32 v => exact phaseSegCert_emitConst32 dst v
  | var32 i => exact phaseSegCert_encPhaseR .mov (reg6 dst) (reg6 i) 0#6 rfl (by decide)
  | add32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Add (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | sub32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Sub (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | mul32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Mul (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | divS32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32DivS (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | remS32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32RemS (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | and32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32And (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | or32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Or (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | xor32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | ltS32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega)))
      (phaseSegCert_encPhaseR .i32Cmp (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
  | eq32 a b iha ihb =>
    simp only [phaseExprSize] at hsz
    have htail : PhaseSegCert [encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1)),
                               encPhaseI .i32CmpiEq (reg6 dst) (reg6 dst) 0#13] :=
      phaseSegCert_append
        (phaseSegCert_encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))
        (phaseSegCert_encPhaseI .i32CmpiEq (reg6 dst) (reg6 dst) 0#13 rfl (by decide))
    exact phaseSegCert_append (phaseSegCert_append (iha dst (by omega)) (ihb (dst + 1) (by omega))) htail
  | gamma c t f ihc iht ihf =>
    simp only [phaseExprSize] at hsz
    have htLen := compilePhaseExprRec_len dst t
    have hfLen := compilePhaseExprRec_len dst f
    simpa [compilePhaseExprRec, List.append_assoc] using
      phaseSegCert_append (ihc dst (by omega))
        (phaseSegCert_ifElse (iht dst (by omega)) (ihf dst (by omega)) (by omega) (by omega))
  | theta init delta trips ihi =>
    simp only [phaseExprSize] at hsz
    exact phaseSegCert_append
      (phaseSegCert_append (ihi dst (by omega)) (phaseSegCert_emitConst32 (dst + 1) (BitVec.ofNat 32 trips * delta)))
      (phaseSegCert_encPhaseR .i32Add (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))

private theorem phaseExprRegNeed_pos (pe : PhaseExpr) : 1 ≤ phaseExprRegNeed pe := by
  induction pe with
  | const32 _ | var32 _ => exact Nat.le_refl 1
  | add32 _ _ iha _ | sub32 _ _ iha _ | mul32 _ _ iha _ | divS32 _ _ iha _ | remS32 _ _ iha _
  | and32 _ _ iha _ | or32 _ _ iha _ | xor32 _ _ iha _ | ltS32 _ _ iha _ | eq32 _ _ iha _ =>
    simp only [phaseExprRegNeed]; omega
  | gamma _ _ _ ihc _ _ => simp only [phaseExprRegNeed]; omega
  | theta _ _ _ ihi => simp only [phaseExprRegNeed]; omega

private theorem list_getD_singleton (pre suf : List (BitVec 32)) (w : BitVec 32) (n : Nat) (hn : n = pre.length) :
    (pre ++ [w] ++ suf).getD n 0#32 = w := by
  subst hn; simp

private theorem list_getD_pair0 (pre suf : List (BitVec 32)) (w0 w1 : BitVec 32) (n : Nat) (hn : n = pre.length) :
    (pre ++ [w0, w1] ++ suf).getD n 0#32 = w0 := by
  subst hn; simp

private theorem list_getD_pair1 (pre suf : List (BitVec 32)) (w0 w1 : BitVec 32) (n : Nat) (hn : n = pre.length + 1) :
    (pre ++ [w0, w1] ++ suf).getD n 0#32 = w1 := by
  subst hn; simp

private theorem trapFreeRemS32_eq (a b : BitVec 32) :
    Wrela.Spec.PhaseIsa.trapFreeRemS32 a b = Wrela.Spec.CompilerTV.trapFreeRemS32 a b := by
  unfold Wrela.Spec.PhaseIsa.trapFreeRemS32 Wrela.Spec.CompilerTV.trapFreeRemS32
  by_cases h1 : b = 0#32
  · simp [h1]
  · by_cases h2 : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
    · simp [h2.1, h2.2]
    · simp [h1, h2]

private theorem stepPhaseWord_encPhaseR_i32 (op : PhaseOp) (dst src : Nat) (hdst : dst < 64) (hsrc : src < 64)
    (s : PhaseExecState) :
    let w := encPhaseR op (reg6 dst) (reg6 dst) (reg6 src)
    let va := reg32Get s.regs32 dst
    let vb := reg32Get s.regs32 src
    (op = .i32Add → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va + vb) }) ∧
    (op = .i32Sub → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va - vb) }) ∧
    (op = .i32Mul → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va * vb) }) ∧
    (op = .i32DivS → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (Wrela.Spec.PhaseIsa.trapFreeDivS32 va vb) }) ∧
    (op = .i32RemS → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (Wrela.Spec.PhaseIsa.trapFreeRemS32 va vb) }) ∧
    (op = .i32And → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va &&& vb) }) ∧
    (op = .i32Or → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va ||| vb) }) ∧
    (op = .i32Xor → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (va ^^^ vb) }) ∧
    (op = .i32Cmp → stepPhaseWord w s = { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (if va.slt vb then 1#32 else 0#32) }) := by
  intro w va vb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h; subst h
    rcases decodePhaseWord_encPhaseR _ (reg6 dst) (reg6 dst) (reg6 src) 0#6 with ⟨i, hd, hop, hrd, hra, hrb, _⟩
    unfold stepPhaseWord; rw [hd]; dsimp only
    simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra, hrb, reg6_toNat dst hdst, reg6_toNat src hsrc, va, vb]

private theorem compilePhaseExprRec_sound (pe : PhaseExpr) (env : List (BitVec 32)) :
    ∀ (dst : Nat) (pre suf : List (BitVec 32)) (s : PhaseExecState),
      phaseExprVarsIn 16 pe = true →
      16 ≤ dst →
      dst + phaseExprRegNeed pe ≤ 64 →
      phaseExprSize pe ≤ 256 →
      s.pc = pre.length → s.halted = false → s.trapped = false →
      s.regs32.length = 64 →
      (∀ i < 16, reg32Get s.regs32 i = env.getD i 0#32) →
      ∃ steps s',
        evalPhaseStream (pre ++ compilePhaseExprRec dst pe ++ suf) steps s = s' ∧
        s'.pc = pre.length + (compilePhaseExprRec dst pe).length ∧
        s'.halted = false ∧ s'.trapped = false ∧ s'.regs32.length = 64 ∧
        reg32Get s'.regs32 dst = evalPhase env pe ∧
        (∀ r, r < dst → reg32Get s'.regs32 r = reg32Get s.regs32 r) := by
  induction pe with
  | const32 v =>
    intro dst pre suf s _ _ hreg _ hpc hnh hnt hl32 _
    simp only [phaseExprRegNeed] at hreg
    refine ⟨5, _, emitConst32_sound pre suf dst v (by omega) s hpc hnh hnt hl32,
      by simp [compilePhaseExprRec, emitConst32], hnh, hnt, by rw [reg32Set_length, hl32],
      reg32Get_set_same _ dst _ (by omega),
      fun r hr => reg32Get_set_ne _ dst r _ (by omega)⟩
  | var32 i =>
    intro dst pre suf s hvars h16 hreg _ hpc hnh hnt hl32 hEnv
    have hi16 : i < 16 := of_decide_eq_true hvars
    simp only [phaseExprRegNeed] at hreg
    let w := encPhaseR .mov (reg6 dst) (reg6 i) 0#6
    let ws := pre ++ [w] ++ suf
    have hw : ws.getD s.pc 0#32 = w := by rw [hpc]; simp [ws]
    have hlt : s.pc < ws.length := by rw [hpc]; simp [ws]
    rcases decodePhaseWord_encPhaseR .mov (reg6 dst) (reg6 i) 0#6 0#6 with ⟨inst, hd, hop, hrd, hra, _, _⟩
    have hstep : stepPhaseWord w s = { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 dst (env.getD i 0#32) } := by
      unfold stepPhaseWord; rw [hd]; dsimp only
      simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra,
        reg6_toNat dst (by omega), reg6_toNat i (by omega), hpc, hEnv i hi16]
    refine ⟨1, _, (evalPhaseStream_step ws s hnh hnt hlt hw).trans hstep,
      by simp [compilePhaseExprRec], hnh, hnt, by rw [reg32Set_length, hl32],
      reg32Get_set_same _ dst _ (by omega),
      fun r hr => reg32Get_set_ne _ dst r _ (by omega)⟩
  | add32 a b iha ihb | sub32 a b iha ihb | mul32 a b iha ihb | divS32 a b iha ihb
  | remS32 a b iha ihb | and32 a b iha ihb | or32 a b iha ihb | xor32 a b iha ihb | ltS32 a b iha ihb =>
    intro dst pre suf s hvars h16 hreg hsz hpc hnh hnt hl32 hEnv
    simp only [phaseExprVarsIn, Bool.and_eq_true] at hvars
    simp only [phaseExprRegNeed] at hreg; simp only [phaseExprSize] at hsz
    have hregB := phaseExprRegNeed_pos b
    let wa := compilePhaseExprRec dst a; let wb := compilePhaseExprRec (dst + 1) b
    have hRun : ∀ (op : PhaseOp),
        let wop := encPhaseR op (reg6 dst) (reg6 dst) (reg6 (dst + 1))
        ∃ ka kb sb,
          evalPhaseStream (pre ++ (wa ++ wb ++ [wop]) ++ suf) (ka + kb + 1) s = stepPhaseWord wop sb ∧
          sb.pc = pre.length + wa.length + wb.length ∧ sb.halted = false ∧ sb.trapped = false ∧
          sb.regs32.length = 64 ∧
          reg32Get sb.regs32 dst = evalPhase env a ∧
          reg32Get sb.regs32 (dst + 1) = evalPhase env b ∧
          (∀ r, r < dst → reg32Get sb.regs32 r = reg32Get s.regs32 r) := by
      intro op
      let wop := encPhaseR op (reg6 dst) (reg6 dst) (reg6 (dst + 1))
      let ws := pre ++ (wa ++ wb ++ [wop]) ++ suf
      have hwsA : ws = pre ++ wa ++ (wb ++ [wop] ++ suf) := by simp [ws, List.append_assoc]
      have hwsB : ws = (pre ++ wa) ++ wb ++ ([wop] ++ suf) := by simp [ws, List.append_assoc]
      have hwsOp : ws = (pre ++ wa ++ wb) ++ [wop] ++ suf := by simp [ws, List.append_assoc]
      rcases iha dst pre (wb ++ [wop] ++ suf) s hvars.1 h16 (by omega) (by omega) hpc hnh hnt hl32 hEnv with
        ⟨ka, sa, hEa, hpcA, hnhA, hntA, hlA, hvalA, hpresA⟩
      rcases ihb (dst + 1) (pre ++ wa) ([wop] ++ suf) sa hvars.2 (by omega) (by omega) (by omega)
        (by simp [hpcA, wa]) hnhA hntA hlA (fun i hi => by rw [hpresA i (by omega), hEnv i hi]) with
        ⟨kb, sb, hEb, hpcB, hnhB, hntB, hlB, hvalB, hpresB⟩
      have hpcB' : sb.pc = pre.length + wa.length + wb.length := by simp [hpcB, wb]
      have hwOp : ws.getD sb.pc 0#32 = wop := by
        rw [hwsOp]; exact list_getD_singleton (pre ++ wa ++ wb) suf wop sb.pc (by simp [hpcB']; omega)
      have hltOp : sb.pc < ws.length := by rw [hpcB', hwsOp]; simp; omega
      refine ⟨ka, kb, sb, ?_, hpcB', hnhB, hntB, hlB, by rw [hpresB dst (by omega), hvalA], hvalB,
        fun r hr => by rw [hpresB r (by omega), hpresA r hr]⟩
      rw [evalPhaseStream_add, evalPhaseStream_add]
      rw [show evalPhaseStream ws ka s = sa by rw [hwsA]; exact hEa]
      rw [show evalPhaseStream ws kb sa = sb by rw [hwsB]; exact hEb]
      exact evalPhaseStream_step ws sb hnhB hntB hltOp hwOp
    first
    | (rcases hRun .i32Add with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Add dst (dst + 1) (by omega) (by omega) sb).1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32Sub with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Sub dst (dst + 1) (by omega) (by omega) sb).2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32Mul with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Mul dst (dst + 1) (by omega) (by omega) sb).2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32DivS with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32DivS dst (dst + 1) (by omega) (by omega) sb).2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32RemS with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32RemS dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB, trapFreeRemS32_eq]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32And with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32And dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32Or with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Or dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32Xor with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Xor dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hRun .i32Cmp with ⟨ka, kb, sb, hE, hpcB, hnhB, hntB, hlB, hvA, hvB, hprB⟩
       have hst := (stepPhaseWord_encPhaseR_i32 .i32Cmp dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.2.2.2.2 rfl
       refine ⟨ka + kb + 1, _, hE.trans hst, by simp [compilePhaseExprRec, wa, wb, hpcB]; omega,
         hnhB, hntB, by rw [reg32Set_length, hlB],
         by rw [reg32Get_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [reg32Get_set_ne _ dst r _ (by omega), hprB r hr]⟩)
  | eq32 a b iha ihb =>
    intro dst pre suf s hvars h16 hreg hsz hpc hnh hnt hl32 hEnv
    simp only [phaseExprVarsIn, Bool.and_eq_true] at hvars
    simp only [phaseExprRegNeed] at hreg; simp only [phaseExprSize] at hsz
    have hregB := phaseExprRegNeed_pos b
    let wa := compilePhaseExprRec dst a; let wb := compilePhaseExprRec (dst + 1) b
    let wx := encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1))
    let weq := encPhaseI .i32CmpiEq (reg6 dst) (reg6 dst) 0#13
    let ws := pre ++ (wa ++ wb ++ [wx, weq]) ++ suf
    have hwsA : ws = pre ++ wa ++ (wb ++ [wx, weq] ++ suf) := by simp [ws, List.append_assoc]
    have hwsB : ws = (pre ++ wa) ++ wb ++ ([wx, weq] ++ suf) := by simp [ws, List.append_assoc]
    have hwsE : ws = (pre ++ wa ++ wb) ++ [wx, weq] ++ suf := by simp [ws, List.append_assoc]
    rcases iha dst pre (wb ++ [wx, weq] ++ suf) s hvars.1 h16 (by omega) (by omega) hpc hnh hnt hl32 hEnv with
      ⟨ka, sa, hEa, hpcA, hnhA, hntA, hlA, hvalA, hpresA⟩
    rcases ihb (dst + 1) (pre ++ wa) ([wx, weq] ++ suf) sa hvars.2 (by omega) (by omega) (by omega)
      (by simp [hpcA, wa]) hnhA hntA hlA (fun i hi => by rw [hpresA i (by omega), hEnv i hi]) with
      ⟨kb, sb, hEb, hpcB, hnhB, hntB, hlB, hvalB, hpresB⟩
    have hpcB' : sb.pc = pre.length + wa.length + wb.length := by simp [hpcB, wb]
    have hwx : ws.getD sb.pc 0#32 = wx := by
      rw [hwsE]; exact list_getD_pair0 (pre ++ wa ++ wb) suf wx weq sb.pc (by simp [hpcB']; omega)
    have hweq : ws.getD (pre.length + wa.length + wb.length + 1) 0#32 = weq := by
      rw [hwsE]; exact list_getD_pair1 (pre ++ wa ++ wb) suf wx weq _ (by simp; omega)
    have hlt0 : sb.pc < ws.length := by rw [hpcB', hwsE]; simp; omega
    have hlt1 : pre.length + wa.length + wb.length + 1 < ws.length := by rw [hwsE]; simp; omega
    have hst1 : stepPhaseWord wx sb =
        { sb with pc := pre.length + wa.length + wb.length + 1,
                  regs32 := reg32Set sb.regs32 dst (evalPhase env a ^^^ evalPhase env b) } := by
      have h := (stepPhaseWord_encPhaseR_i32 .i32Xor dst (dst + 1) (by omega) (by omega) sb).2.2.2.2.2.2.2.1 rfl
      rw [hpcB', hpresB dst (by omega), hvalA, hvalB] at h
      exact h
    let sb1 := { sb with pc := pre.length + wa.length + wb.length + 1,
                         regs32 := reg32Set sb.regs32 dst (evalPhase env a ^^^ evalPhase env b) }
    have hxorEq : ((evalPhase env a ^^^ evalPhase env b) == 0#32) = (evalPhase env a == evalPhase env b) := by
      by_cases heq : evalPhase env a = evalPhase env b
      · simp [heq]
      · have hne : (evalPhase env a ^^^ evalPhase env b) ≠ 0#32 := by
          intro h0; apply heq
          have h1 : (evalPhase env a ^^^ evalPhase env b) ^^^ evalPhase env b = 0#32 ^^^ evalPhase env b :=
            congrArg (· ^^^ evalPhase env b) h0
          simpa [BitVec.xor_assoc] using h1
        simp [beq_false_of_ne heq, beq_false_of_ne hne]
    rcases decodePhaseWord_encPhaseI .i32CmpiEq (reg6 dst) (reg6 dst) 0#13 with ⟨_, hd2, hop2, hrd2, hra2, himm2⟩
    let sb2 := { sb1 with pc := pre.length + wa.length + wb.length + 2,
                          regs32 := reg32Set sb1.regs32 dst (if evalPhase env a == evalPhase env b then 1#32 else 0#32) }
    have hst2 : stepPhaseWord weq sb1 = sb2 := by
      unfold stepPhaseWord; rw [hd2]; dsimp only
      have hz0 : BitVec.signExtend 32 0#13 = 0#32 := by decide
      simp [hop2, phaseInstStoreAllowed, PhaseOp.isStore, hrd2, hra2, himm2, reg6_toNat dst (by omega),
        sb1, sb2, reg32Get_set_same sb.regs32 dst _ (by omega), hz0, hxorEq]
    refine ⟨ka + kb + 1 + 1, sb2, ?_, by simp [sb2, compilePhaseExprRec, wa, wb]; omega,
      hnhB, hntB, by simp [sb2, sb1, reg32Set_length, hlB],
      by simp only [sb2, sb1, evalPhase]; exact reg32Get_set_same _ dst _ (by rw [reg32Set_length]; omega),
      fun r hr => by simp only [sb2, sb1]; rw [reg32Get_set_ne _ dst r _ (by omega), reg32Get_set_ne _ dst r _ (by omega), hpresB r (by omega), hpresA r hr]⟩
    change evalPhaseStream ws (ka + kb + 1 + 1) s = sb2
    rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
    have hE1 : evalPhaseStream ws ka s = sa := by rw [hwsA]; exact hEa
    have hE2 : evalPhaseStream ws kb sa = sb := by rw [hwsB]; exact hEb
    have hE3 : evalPhaseStream ws 1 sb = sb1 := (evalPhaseStream_step ws sb hnhB hntB hlt0 hwx).trans hst1
    rw [hE1, hE2, hE3]
    exact (evalPhaseStream_step ws sb1 hnhB hntB hlt1 hweq).trans hst2
  | gamma c t f ihc iht ihf =>
    intro dst pre suf s hvars h16 hreg hsz hpc hnh hnt hl32 hEnv
    simp only [phaseExprVarsIn, Bool.and_eq_true] at hvars
    simp only [phaseExprRegNeed] at hreg; simp only [phaseExprSize] at hsz
    have hregC := phaseExprRegNeed_pos c
    let cw := compilePhaseExprRec dst c
    let tw := compilePhaseExprRec dst t
    let fw := compilePhaseExprRec dst f
    let wIf := encPhaseIf (reg6 dst) (BitVec.ofNat 19 (tw.length + 1))
    let wElse := encPhaseElse (BitVec.ofNat 25 fw.length)
    let wEnd := encPhaseR .endOp 0#6 0#6 0#6
    let ws := pre ++ (cw ++ [wIf] ++ tw ++ [wElse] ++ fw ++ [wEnd]) ++ suf
    have htwLen := compilePhaseExprRec_len dst t
    have hfwLen := compilePhaseExprRec_len dst f
    have hwsC : ws = pre ++ cw ++ ([wIf] ++ tw ++ [wElse] ++ fw ++ [wEnd] ++ suf) := by simp [ws, List.append_assoc]
    rcases ihc dst pre ([wIf] ++ tw ++ [wElse] ++ fw ++ [wEnd] ++ suf) s hvars.1.1 h16 (by omega) (by omega) hpc hnh hnt hl32 hEnv with
      ⟨kc, sc, hEc, hpcC, hnhC, hntC, hlC, hvalC, hpresC⟩
    rcases decodePhaseWord_encPhaseIf (reg6 dst) (BitVec.ofNat 19 (tw.length + 1)) with ⟨_, hdIf, hopIf, hrdIf, hrelIf⟩
    rcases decodePhaseWord_encPhaseElse (BitVec.ofNat 25 fw.length) with ⟨_, hdElse, hopElse, hrelElse⟩
    rcases decodePhaseWord_encPhaseR .endOp 0#6 0#6 0#6 0#6 with ⟨_, hdEnd, hopEnd, _, _, _, _⟩
    have hwIf : ws.getD sc.pc 0#32 = wIf := by
      have hsplit : ws = (pre ++ cw) ++ [wIf] ++ (tw ++ [wElse] ++ fw ++ [wEnd] ++ suf) := by simp [ws, List.append_assoc]
      rw [hsplit]; exact list_getD_singleton (pre ++ cw) _ wIf sc.pc (by simp [hpcC, cw])
    have hltIf : sc.pc < ws.length := by rw [hpcC]; simp [ws, cw]
    have hwEnd : ws.getD (pre.length + cw.length + 1 + tw.length + 1 + fw.length) 0#32 = wEnd := by
      have hsplit : ws = (pre ++ cw ++ [wIf] ++ tw ++ [wElse] ++ fw) ++ [wEnd] ++ suf := by simp [ws, List.append_assoc]
      rw [hsplit]; exact list_getD_singleton (pre ++ cw ++ [wIf] ++ tw ++ [wElse] ++ fw) suf wEnd _ (by simp; omega)
    have hltEnd : pre.length + cw.length + 1 + tw.length + 1 + fw.length < ws.length := by simp [ws]; omega
    by_cases hcond : (evalPhase env c != 0#32) = true
    · let sIf := { sc with pc := pre.length + cw.length + 1 }
      have hStepIf : stepPhaseWord wIf sc = sIf := by
        unfold stepPhaseWord; rw [hdIf]; dsimp only
        simp [hopIf, phaseInstStoreAllowed, PhaseOp.isStore, hrdIf, reg6_toNat dst (by omega), hvalC, hcond, hpcC, sIf, cw]
      have hwsT : ws = (pre ++ cw ++ [wIf]) ++ tw ++ ([wElse] ++ fw ++ [wEnd] ++ suf) := by simp [ws, List.append_assoc]
      rcases iht dst (pre ++ cw ++ [wIf]) ([wElse] ++ fw ++ [wEnd] ++ suf) sIf hvars.1.2 h16 (by omega) (by omega)
        (by simp [sIf]; omega) hnhC hntC hlC (fun i hi => by rw [hpresC i (by omega), hEnv i hi]) with
        ⟨kt, st, hEt, hpcT, hnhT, hntT, hlT, hvalT, hpresT⟩
      have hpcT' : st.pc = pre.length + cw.length + 1 + tw.length := by simp [hpcT, tw]; omega
      have hwElse : ws.getD st.pc 0#32 = wElse := by
        have hsplit : ws = (pre ++ cw ++ [wIf] ++ tw) ++ [wElse] ++ (fw ++ [wEnd] ++ suf) := by simp [ws, List.append_assoc]
        rw [hsplit]; exact list_getD_singleton (pre ++ cw ++ [wIf] ++ tw) _ wElse st.pc (by simp [hpcT']; omega)
      have hltElse : st.pc < ws.length := by rw [hpcT']; simp [ws]; omega
      have hRelElseNat : (BitVec.ofNat 25 fw.length).toNat = fw.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [fw]; omega)]
      let sElse := { st with pc := pre.length + cw.length + 1 + tw.length + 1 + fw.length }
      have hStepElse : stepPhaseWord wElse st = sElse := by
        unfold stepPhaseWord; rw [hdElse]; dsimp only
        simp only [hopElse, phaseInstStoreAllowed, PhaseOp.isStore, hrelElse, hRelElseNat, hpcT', sElse,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 1; omega
      let sEnd := { st with pc := pre.length + cw.length + 1 + tw.length + 1 + fw.length + 1 }
      have hStepEnd : stepPhaseWord wEnd sElse = sEnd := by
        unfold stepPhaseWord; rw [hdEnd]; dsimp only
        simp [hopEnd, phaseInstStoreAllowed, PhaseOp.isStore, sElse, sEnd]
      refine ⟨kc + 1 + kt + 1 + 1, sEnd, ?_, ?_⟩
      · change evalPhaseStream ws (kc + 1 + kt + 1 + 1) s = sEnd
        rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
        have hE1 : evalPhaseStream ws kc s = sc := by rw [hwsC]; exact hEc
        have hE2 : evalPhaseStream ws 1 sc = sIf := (evalPhaseStream_step ws sc hnhC hntC hltIf hwIf).trans hStepIf
        have hE3 : evalPhaseStream ws kt sIf = st := by rw [hwsT]; exact hEt
        have hE4 : evalPhaseStream ws 1 st = sElse := (evalPhaseStream_step ws st hnhT hntT hltElse hwElse).trans hStepElse
        rw [hE1, hE2, hE3, hE4]
        exact (evalPhaseStream_step ws sElse hnhT hntT hltEnd hwEnd).trans hStepEnd
      · refine ⟨by simp [sEnd, compilePhaseExprRec, cw, tw, fw]; omega,
          hnhT, hntT, hlT, by simp [sEnd, evalPhase, hcond, hvalT],
          fun r hr => by simp only [sEnd]; rw [hpresT r hr]; exact hpresC r hr⟩
    · have hcondF : (evalPhase env c != 0#32) = false := Bool.eq_false_iff.mpr hcond
      have hRelIfNat : ((wIf >>> 13).truncate 19).toNat = tw.length + 1 := by
        rw [hrelIf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tw]; omega)]
      let sIf := { sc with pc := pre.length + cw.length + 1 + tw.length + 1 }
      have hStepIf : stepPhaseWord wIf sc = sIf := by
        unfold stepPhaseWord; rw [hdIf]; dsimp only
        simp only [hopIf, phaseInstStoreAllowed, PhaseOp.isStore, hrdIf, reg6_toNat dst (by omega),
          hvalC, hcondF, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRelIfNat, hpcC, sIf, cw]
        congr 1; omega
      have hwsF : ws = (pre ++ cw ++ [wIf] ++ tw ++ [wElse]) ++ fw ++ ([wEnd] ++ suf) := by simp [ws, List.append_assoc]
      rcases ihf dst (pre ++ cw ++ [wIf] ++ tw ++ [wElse]) ([wEnd] ++ suf) sIf hvars.2 h16 (by omega) (by omega)
        (by simp [sIf]; omega) hnhC hntC hlC (fun i hi => by rw [hpresC i (by omega), hEnv i hi]) with
        ⟨kf, sf, hEf, hpcF, hnhF, hntF, hlF, hvalF, hpresF⟩
      have hpcF' : sf.pc = pre.length + cw.length + 1 + tw.length + 1 + fw.length := by simp [hpcF, fw]; omega
      let sEnd := { sf with pc := pre.length + cw.length + 1 + tw.length + 1 + fw.length + 1 }
      have hStepEnd : stepPhaseWord wEnd sf = sEnd := by
        unfold stepPhaseWord; rw [hdEnd]; dsimp only
        simp [hopEnd, phaseInstStoreAllowed, PhaseOp.isStore, hpcF', sEnd]
      refine ⟨kc + 1 + kf + 1, sEnd, ?_, ?_⟩
      · change evalPhaseStream ws (kc + 1 + kf + 1) s = sEnd
        rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
        have hE1 : evalPhaseStream ws kc s = sc := by rw [hwsC]; exact hEc
        have hE2 : evalPhaseStream ws 1 sc = sIf := (evalPhaseStream_step ws sc hnhC hntC hltIf hwIf).trans hStepIf
        have hE3 : evalPhaseStream ws kf sIf = sf := by rw [hwsF]; exact hEf
        rw [hE1, hE2, hE3]
        exact (evalPhaseStream_step ws sf hnhF hntF (by rw [hpcF']; exact hltEnd) (by rw [hpcF']; exact hwEnd)).trans hStepEnd
      · refine ⟨by simp [sEnd, compilePhaseExprRec, cw, tw, fw]; omega,
          hnhF, hntF, hlF, by simp [sEnd, evalPhase, hcondF, hvalF],
          fun r hr => by simp only [sEnd]; rw [hpresF r hr]; exact hpresC r hr⟩
  | theta init delta trips ihi =>
    intro dst pre suf s hvars h16 hreg hsz hpc hnh hnt hl32 hEnv
    simp only [phaseExprVarsIn] at hvars
    simp only [phaseExprRegNeed] at hreg; simp only [phaseExprSize] at hsz
    let iw := compilePhaseExprRec dst init
    let dv := BitVec.ofNat 32 trips * delta
    let dw := emitConst32 (dst + 1) dv
    let wadd := encPhaseR .i32Add (reg6 dst) (reg6 dst) (reg6 (dst + 1))
    let ws := pre ++ (iw ++ dw ++ [wadd]) ++ suf
    have hwsI : ws = pre ++ iw ++ (dw ++ [wadd] ++ suf) := by simp [ws, List.append_assoc]
    have hwsD : ws = (pre ++ iw) ++ dw ++ ([wadd] ++ suf) := by simp [ws, List.append_assoc]
    have hwsA : ws = (pre ++ iw ++ dw) ++ [wadd] ++ suf := by simp [ws, List.append_assoc]
    rcases ihi dst pre (dw ++ [wadd] ++ suf) s hvars h16 (by omega) (by omega) hpc hnh hnt hl32 hEnv with
      ⟨ki, si, hEi, hpcI, hnhI, hntI, hlI, hvalI, hpresI⟩
    have hEd := emitConst32_sound (pre ++ iw) ([wadd] ++ suf) (dst + 1) dv (by omega) si (by simp [hpcI, iw]) hnhI hntI hlI
    let sd := { si with pc := (pre ++ iw).length + 5, regs32 := reg32Set si.regs32 (dst + 1) dv }
    have hpcD : sd.pc = pre.length + iw.length + dw.length := by simp [sd, dw, emitConst32]
    have hwA : ws.getD sd.pc 0#32 = wadd := by
      rw [hwsA]; exact list_getD_singleton (pre ++ iw ++ dw) suf wadd sd.pc (by simp [hpcD]; omega)
    have hltA : sd.pc < ws.length := by rw [hpcD, hwsA]; simp; omega
    let sOut := { sd with pc := sd.pc + 1, regs32 := reg32Set sd.regs32 dst (reg32Get sd.regs32 dst + reg32Get sd.regs32 (dst + 1)) }
    have hstA : stepPhaseWord wadd sd = sOut := (stepPhaseWord_encPhaseR_i32 .i32Add dst (dst + 1) (by omega) (by omega) sd).1 rfl
    refine ⟨ki + 5 + 1, sOut, ?_,
      by simp [sOut, compilePhaseExprRec, iw, dw, dv, hpcD]; omega,
      hnhI, hntI, by simp [sOut, sd, reg32Set_length, hlI], ?_, ?_⟩
    · change evalPhaseStream ws (ki + 5 + 1) s = sOut
      rw [evalPhaseStream_add, evalPhaseStream_add]
      have hE1 : evalPhaseStream ws ki s = si := by rw [hwsI]; exact hEi
      have hE2 : evalPhaseStream ws 5 si = sd := by rw [hwsD]; exact hEd
      rw [hE1, hE2]
      exact (evalPhaseStream_step ws sd hnhI hntI hltA hwA).trans hstA
    · simp only [sOut, sd, evalPhase, evalThetaClosed]
      rw [reg32Get_set_same (reg32Set si.regs32 (dst + 1) dv) dst _ (by rw [reg32Set_length]; omega),
          reg32Get_set_ne si.regs32 (dst + 1) dst dv (by omega),
          reg32Get_set_same si.regs32 (dst + 1) dv (by omega), hvalI]
    · intro r hr; simp only [sOut, sd]
      rw [reg32Get_set_ne _ dst r _ (by omega), reg32Get_set_ne _ (dst + 1) r _ (by omega), hpresI r hr]

private theorem loadPhaseVars_len (env : List (BitVec 32)) (k : Nat) (s : PhaseExecState) :
    (loadPhaseVarsIntoStateAux env k s).regs32.length = s.regs32.length ∧
    (loadPhaseVarsIntoStateAux env k s).pc = s.pc ∧
    (loadPhaseVarsIntoStateAux env k s).halted = s.halted ∧
    (loadPhaseVarsIntoStateAux env k s).trapped = s.trapped := by
  induction k with
  | zero => simp [loadPhaseVarsIntoStateAux]
  | succ k ih => simp [loadPhaseVarsIntoStateAux, reg32Set_length, ih]

private theorem loadPhaseVars_get (env : List (BitVec 32)) (k : Nat) (s : PhaseExecState)
    (hl : s.regs32.length = 64) (hk : k ≤ 64) :
    ∀ i < k, reg32Get (loadPhaseVarsIntoStateAux env k s).regs32 i = env.getD i 0#32 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [loadPhaseVarsIntoStateAux]
    by_cases heq : i = k
    · subst heq
      exact reg32Get_set_same _ i _ (by rw [(loadPhaseVars_len env i s).1, hl]; omega)
    · rw [reg32Get_set_ne _ k i _ (Ne.symm heq)]
      exact ih (by omega) i (by omega)

theorem lowerPhaseExprImpl_cert (pe : PhaseExpr) (words : List (BitVec 32))
    (h : lowerPhaseExprImpl pe = some words) : phaseWordsValid words = true := by
  unfold lowerPhaseExprImpl at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hv; injection h with heq; subst heq; exact hv
    · cases h
  · cases h

theorem lowerPhaseExprImpl_acceptsAll (pe : PhaseExpr)
    (hv : phaseExprVarsIn 16 pe = true) (hr : phaseExprRegNeed pe ≤ 40) (hs : phaseExprSize pe ≤ 256) :
    (lowerPhaseExprImpl pe).isSome = true := by
  unfold lowerPhaseExprImpl
  have hcond : (phaseExprVarsIn 16 pe && decide (phaseExprRegNeed pe ≤ 40) && decide (phaseExprSize pe ≤ 256)) = true := by
    simp [hv, hr, hs]
  simp only [hcond, ↓reduceIte]
  let ws := compilePhaseExprRec 16 pe ++ [encPhaseR .mov 0#6 16#6 0#6, encPhaseR .retOp 0#6 0#6 0#6]
  have hlen : ws.length ≤ 4096 := by
    have h1 := compilePhaseExprRec_len 16 pe
    simp only [ws, List.length_append, List.length_cons, List.length_nil]; omega
  have hne : (!ws.isEmpty) = true := by
    cases hw : ws with
    | nil => have : ws.length ≥ 2 := by simp [ws]
             rw [hw] at this; simp at this
    | cons _ _ => rfl
  have sMov := phaseSegCert_encPhaseR .mov 0#6 16#6 0#6 rfl (by decide)
  have sRet := phaseSegCert_encPhaseR .retOp 0#6 0#6 0#6 rfl (by decide)
  have hCert : PhaseSegCert ws :=
    phaseSegCert_append (compilePhaseExprRec_segCert 16 pe hs) (phaseSegCert_append sMov sRet)
  have hValid := phaseWordsValid_of_segCert ws 4096 hne hlen hCert
  simp [ws, hValid]

theorem lowerPhaseExprImpl_refines (pe : PhaseExpr) (env : List (BitVec 32)) (words : List (BitVec 32))
    (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (h : lowerPhaseExprImpl pe = some words) (hv : phaseExprVarsIn 16 pe = true)
    (hj32 : junk32.length = 64) (_hj64 : junk64.length = 64) :
    ∃ steps,
      let s := evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)
      s.halted = true ∧ s.trapped = false ∧ reg32Get s.regs32 0 = evalPhase env pe := by
  unfold lowerPhaseExprImpl at h
  split at h
  · rename_i hcond
    dsimp only at h
    split at h
    · injection h with hwEq
      subst hwEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      let s0 := initPhaseExprStateWith junk32 junk64 env
      have hs0 := loadPhaseVars_len env 16 { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false }
      have hEnv := loadPhaseVars_get env 16 { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false } hj32 (by omega)
      let code := compilePhaseExprRec 16 pe
      let wMov := encPhaseR .mov 0#6 16#6 0#6
      let wRet := encPhaseR .retOp 0#6 0#6 0#6
      rcases compilePhaseExprRec_sound pe env 16 [] [wMov, wRet] s0 hv (by omega) (by omega) hcond.2
        (by simpa [s0, initPhaseExprStateWith] using hs0.2.1)
        (by simpa [s0, initPhaseExprStateWith] using hs0.2.2.1)
        (by simpa [s0, initPhaseExprStateWith] using hs0.2.2.2)
        (by simpa [s0, initPhaseExprStateWith, hj32] using hs0.1) hEnv with
        ⟨k1, s1, hE1, hpc1, hnh1, hnt1, hl1, hval1, _⟩
      have hpc1' : s1.pc = code.length := by simpa [code] using hpc1
      rcases decodePhaseWord_encPhaseR .mov 0#6 16#6 0#6 0#6 with ⟨_, hdM, hopM, hrdM, hraM, _, _⟩
      rcases decodePhaseWord_encPhaseR .retOp 0#6 0#6 0#6 0#6 with ⟨_, hdR, hopR, _, _, _, _⟩
      let full := code ++ [wMov, wRet]
      have hwM : full.getD s1.pc 0#32 = wMov := by
        rw [hpc1']; simp [full]
      have hwR : full.getD (code.length + 1) 0#32 = wRet := by
        simp [full]
      have hltM : s1.pc < full.length := by rw [hpc1']; simp [full]
      have hltR : code.length + 1 < full.length := by simp [full]
      let sM := { s1 with pc := code.length + 1, regs32 := reg32Set s1.regs32 0 (evalPhase env pe) }
      have hStepM : stepPhaseWord wMov s1 = sM := by
        unfold stepPhaseWord; rw [hdM]; dsimp only
        simp [hopM, phaseInstStoreAllowed, PhaseOp.isStore, hrdM, hraM, hpc1', hval1, sM]
      have hStepR : stepPhaseWord wRet sM = { sM with halted := true } := by
        unfold stepPhaseWord; rw [hdR]; dsimp only
        simp [hopR, phaseInstStoreAllowed, PhaseOp.isStore]
      refine ⟨k1 + 1 + 1, ?_⟩
      change let sf := evalPhaseStream full (k1 + 1 + 1) s0; sf.halted = true ∧ sf.trapped = false ∧ reg32Get sf.regs32 0 = evalPhase env pe
      dsimp only
      rw [evalPhaseStream_add, evalPhaseStream_add]
      have hE1' : evalPhaseStream full k1 s0 = s1 := by simpa [full, code] using hE1
      have hE2 : evalPhaseStream full 1 s1 = sM := (evalPhaseStream_step full s1 hnh1 hnt1 hltM hwM).trans hStepM
      have hE3 : evalPhaseStream full 1 sM = { sM with halted := true } :=
        (evalPhaseStream_step full sM hnh1 hnt1 hltR hwR).trans hStepR
      rw [hE1', hE2, hE3]
      exact ⟨rfl, hnt1, reg32Get_set_same _ 0 _ (by omega)⟩
    · cases h
  · cases h

theorem optLowerPhaseImpl_refines (tvImpl : CompilerTvImpl) (pe : PhaseExpr) (env : List (BitVec 32))
    (words : List (BitVec 32)) (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (hTv : VerifiedCompilerTV tvImpl) (h : optLowerPhaseImpl tvImpl pe = some words)
    (hv : phaseExprVarsIn 16 (tvImpl.optimizePhase pe) = true)
    (hj32 : junk32.length = 64) (hj64 : junk64.length = 64) :
    ∃ steps,
      let s := evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)
      phaseWordsValid words = true ∧
      s.halted = true ∧ s.trapped = false ∧ reg32Get s.regs32 0 = evalPhase env pe := by
  unfold optLowerPhaseImpl at h
  have hCert := lowerPhaseExprImpl_cert _ words h
  rcases lowerPhaseExprImpl_refines (tvImpl.optimizePhase pe) env words junk32 junk64 h hv hj32 hj64 with ⟨steps, hh, hnt, hval⟩
  exact ⟨steps, hCert, hh, hnt, hval.trans (hTv.phaseOptPreservesSem pe env)⟩

-- ============================================================================
-- Section 6: Leg 3 Complete Proofs (`lowerFluxExprImpl` + `optLowerFluxImpl` + `sanitizeF32Impl`)
-- ============================================================================

private theorem compileFluxExprRec_pool_mono (acc : AccuracyClass) (fe : FluxExpr) :
    ∀ (vm : List Nat) (d : Nat) (p : List Int),
      p.length ≤ (compileFluxExprRec acc vm d fe p).2.length := by
  induction fe with
  | const _ => intro _ _ p; simp [compileFluxExprRec]
  | var _ => intro _ _ p; simp [compileFluxExprRec]
  | neg x ihx => intro vm d p; exact ihx vm d p
  | add x y ihx ihy | sub x y ihx ihy | mul x y ihx ihy | min x y ihx ihy | max x y ihx ihy =>
    intro vm d p; exact Nat.le_trans (ihx vm d p) (ihy vm (d + 1) _)
  | fma x y z ihx ihy ihz =>
    intro vm d p
    cases acc <;> exact Nat.le_trans (ihx vm d p) (Nat.le_trans (ihy vm (d + 1) _) (ihz vm (d + 2) _))
  | select c t f ihc iht ihf =>
    intro vm d p; exact Nat.le_trans (ihc vm d p) (Nat.le_trans (iht vm (d + 1) _) (ihf vm (d + 2) _))
  | letShare x y ihx ihy =>
    intro vm d p; exact Nat.le_trans (ihx vm d p) (ihy (d :: vm) (d + 1) _)

private theorem fluxExprRegNeed_pos (fe : FluxExpr) : 1 ≤ fluxExprRegNeed fe := by
  induction fe with
  | const _ | var _ => exact Nat.le_refl 1
  | neg _ iha => exact iha
  | add _ _ iha _ | sub _ _ iha _ | mul _ _ iha _ | min _ _ iha _ | max _ _ iha _ =>
    simp only [fluxExprRegNeed]; omega
  | fma _ _ _ iha _ _ => simp only [fluxExprRegNeed]; omega
  | select _ _ _ _ iht _ => simp only [fluxExprRegNeed]; omega
  | letShare _ _ ihb _ => simp only [fluxExprRegNeed]; omega

private theorem fluxInstModeled_mono (acc : AccuracyClass) (p1 p2 : Nat) (inst : FluxInst)
    (hle : p1 ≤ p2) (hm : fluxInstModeled acc p1 inst = true) :
    fluxInstModeled acc p2 inst = true := by
  unfold fluxInstModeled at hm ⊢
  rcases inst with ⟨op, dst, ra, rb, rc, ex, ms⟩
  dsimp only at hm ⊢
  cases op with
  | constF12 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    exact ⟨hm.1, Nat.lt_of_lt_of_le hm.2 hle⟩
  | nop | add | sub | mul | div | fma | min | max | abs | neg | sqrt | rsqrt
  | sin | cos | exp2 | log2 | floor | ceil | fract | clamp | mix | step | smoothstep
  | dot3 | cross3 | length3 | norm3 | select | cmpLt | cmpLe | cmpEq | mov
  | loadEnv | loadParam | storeOut | skipIfGt | skipIfLe | loopBegin | loopEnd
  | macroCall | extOp => exact hm

private theorem compileFluxExprRec_props (acc : AccuracyClass) (fe : FluxExpr) :
    ∀ (varMap : List Nat) (dst : Nat) (pool : List Int),
      fluxExprAllowed acc fe = true →
      (∀ r ∈ varMap, r < dst) →
      dst + fluxExprRegNeed fe ≤ 32 →
      let (ws, pool') := compileFluxExprRec acc varMap dst fe pool
      ws.length ≤ 2 * fluxExprSize fe ∧
      pool'.length ≤ pool.length + fluxExprSize fe ∧
      (∀ idx < pool.length, intListGet pool' idx = intListGet pool idx) ∧
      (∀ w ∈ ws, ∃ inst, decodeFluxWord w = some inst ∧
        fluxInstValidAt 0 1 32 inst = true ∧
        fluxInstModeled acc pool'.length inst = true ∧
        inst.op ≠ .extOp ∧ inst.op ≠ .loopBegin ∧ inst.op ≠ .loopEnd ∧
        inst.op ≠ .skipIfGt ∧ inst.op ≠ .skipIfLe) := by
  have mkInstOk : ∀ (op : FluxOp) (rd ra rb rc : BitVec 6) (ex : Bool) (pLen : Nat),
      op ≠ .macroCall → op ≠ .extOp → op ≠ .loopBegin → op ≠ .loopEnd →
      op ≠ .skipIfGt → op ≠ .skipIfLe →
      fluxInstValidAt 0 1 32 { op := op, dst := rd, ra := ra, rb := rb, rc := rc, exact := ex, macroSlot := 0 } = true →
      fluxInstModeled acc pLen { op := op, dst := rd, ra := ra, rb := rb, rc := rc, exact := ex, macroSlot := 0 } = true →
      ∃ inst, decodeFluxWord (encodeFluxWord { op := op, dst := rd, ra := ra, rb := rb, rc := rc, exact := ex }) = some inst ∧
        fluxInstValidAt 0 1 32 inst = true ∧ fluxInstModeled acc pLen inst = true ∧
        inst.op ≠ .extOp ∧ inst.op ≠ .loopBegin ∧ inst.op ≠ .loopEnd ∧
        inst.op ≠ .skipIfGt ∧ inst.op ≠ .skipIfLe := by
    intro op rd ra rb rc ex pLen hnm hne hnlb hnle hnsg hnsl hv hm
    exact ⟨_, decodeFluxWord_encode_nonMacro op rd ra rb rc ex hnm, hv, hm, hne, hnlb, hnle, hnsg, hnsl⟩
  induction fe with
  | const v =>
    intro varMap dst pool _ _ hreg
    simp only [fluxExprRegNeed] at hreg
    simp only [compileFluxExprRec, fluxExprSize, List.length_singleton, List.length_append]
    refine ⟨by omega, by omega, fun idx hidx => by simp [intListGet, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx], ?_⟩
    intro w hw; simp at hw; subst hw
    apply mkInstOk .constF12 (reg6 dst) 0#6 (BitVec.ofNat 6 (pool.length % 64)) (BitVec.ofNat 6 ((pool.length / 64) % 64)) true (pool.length + 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), show dst < 32 by omega]
    · have hrb : (BitVec.ofNat 6 (pool.length % 64)).toNat = pool.length % 64 := by simp [Nat.mod_eq_of_lt (by omega : pool.length % 64 < 64)]
      have hrc : (BitVec.ofNat 6 ((pool.length / 64) % 64)).toNat = (pool.length / 64) % 64 := by simp [Nat.mod_eq_of_lt (by omega : (pool.length / 64) % 64 < 64)]
      have hlt : ((pool.length / 64 % 64) <<< 6 ||| pool.length % 64) < pool.length + 1 := by
        rw [Nat.or_comm, nat_lor_shift_eq_add _ _ 6 (by omega)]; omega
      unfold fluxInstModeled; dsimp only
      simp only [hrb, hrc, hlt, decide_true, Bool.and_self]
  | var i =>
    intro varMap dst pool _ hvm hreg
    simp only [fluxExprRegNeed] at hreg
    simp only [compileFluxExprRec, fluxExprSize, List.length_singleton]
    have hsrcLt : varMap.getD i 0 < 32 := by
      by_cases hi : i < varMap.length
      · have hmem : varMap.getD i 0 ∈ varMap := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        have := hvm _ hmem; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hi)]; decide
    refine ⟨by omega, by omega, fun _ _ => trivial, ?_⟩
    intro w hw; simp at hw; subst hw
    apply mkInstOk .mov (reg6 dst) (reg6 (varMap.getD i 0)) 0#6 0#6 (acc == .exact) pool.length
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold fluxInstValidAt; dsimp only
      have h0 : (0#6).toNat < 32 := by decide
      simp only [reg6_toNat dst (by omega), reg6_toNat (varMap.getD i 0) (by omega),
        show dst < 32 by omega, hsrcLt, h0, decide_true, Bool.and_self]
    · cases acc <;> rfl
  | neg a iha =>
    intro varMap dst pool hal hvm hreg
    simp only [fluxExprAllowed] at hal; simp only [fluxExprRegNeed] at hreg
    have h1 := iha varMap dst pool hal hvm hreg
    have hregA := fluxExprRegNeed_pos a
    simp only [compileFluxExprRec, fluxExprSize, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, h1.2.2.1, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · exact h1.2.2.2 w hw1
    · simp at hw2; subst hw2
      apply mkInstOk .neg (reg6 dst) (reg6 dst) 0#6 0#6 (acc == .exact) _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), show dst < 32 by omega]
      · cases acc <;> rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro varMap dst pool hal hvm hreg
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprRegNeed] at hreg
    have h1 := iha varMap dst pool hal.1 hvm (by omega)
    have h2 := ihb varMap (dst + 1) (compileFluxExprRec acc varMap dst a pool).2 hal.2
      (fun r hr => by have := hvm r hr; omega) (by omega)
    have hregB := fluxExprRegNeed_pos b
    have hPoolMono := compileFluxExprRec_pool_mono acc b varMap (dst + 1) (compileFluxExprRec acc varMap dst a pool).2
    have hPoolMonoA := compileFluxExprRec_pool_mono acc a varMap dst pool
    simp only [compileFluxExprRec, fluxExprSize, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, fun idx hidx => by rw [h2.2.2.1 idx (by omega), h1.2.2.1 idx hidx], ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hwa | hwb
    · rcases List.mem_append.mp hwa with hw1 | hw2
      · rcases h1.2.2.2 w hw1 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
        exact ⟨inst, hd, hv, fluxInstModeled_mono acc _ _ inst hPoolMono hm, hn1, hn2, hn3, hn4, hn5⟩
      · exact h2.2.2.2 w hw2
    · simp at hwb; subst hwb
      apply mkInstOk _ (reg6 dst) (reg6 dst) (reg6 (dst + 1)) 0#6 (acc == .exact) _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), show dst < 32 by omega, show dst + 1 < 32 by omega]
      · cases acc <;> rfl
  | fma a b c iha ihb ihc =>
    intro varMap dst pool hal hvm hreg
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    cases acc with
    | exact => simp at hal
    | fast =>
      simp only [beq_self_eq_true, true_and] at hal
      simp only [fluxExprRegNeed] at hreg
      have h1 := iha varMap dst pool hal.1.1 hvm (by omega)
      have h2 := ihb varMap (dst + 1) (compileFluxExprRec .fast varMap dst a pool).2 hal.1.2 (fun r hr => by have := hvm r hr; omega) (by omega)
      have h3 := ihc varMap (dst + 2) (compileFluxExprRec .fast varMap (dst + 1) b (compileFluxExprRec .fast varMap dst a pool).2).2 hal.2 (fun r hr => by have := hvm r hr; omega) (by omega)
      have hregC := fluxExprRegNeed_pos c
      have hp01 := compileFluxExprRec_pool_mono .fast a varMap dst pool
      have hp12 := compileFluxExprRec_pool_mono .fast b varMap (dst + 1) (compileFluxExprRec .fast varMap dst a pool).2
      have hp23 := compileFluxExprRec_pool_mono .fast c varMap (dst + 2) (compileFluxExprRec .fast varMap (dst + 1) b (compileFluxExprRec .fast varMap dst a pool).2).2
      simp only [compileFluxExprRec, fluxExprSize, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, fun idx hidx => by
        rw [h3.2.2.1 idx (by omega), h2.2.2.1 idx (by omega), h1.2.2.1 idx hidx], ?_⟩
      intro w hw
      rcases List.mem_append.mp hw with h123 | hlast
      · rcases List.mem_append.mp h123 with h12 | hw3
        · rcases List.mem_append.mp h12 with hw1 | hw2
          · rcases h1.2.2.2 w hw1 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
            exact ⟨inst, hd, hv, fluxInstModeled_mono .fast _ _ inst (Nat.le_trans hp12 hp23) hm, hn1, hn2, hn3, hn4, hn5⟩
          · rcases h2.2.2.2 w hw2 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
            exact ⟨inst, hd, hv, fluxInstModeled_mono .fast _ _ inst hp23 hm, hn1, hn2, hn3, hn4, hn5⟩
        · exact h3.2.2.2 w hw3
      · simp at hlast; subst hlast
        apply mkInstOk .fma (reg6 dst) (reg6 dst) (reg6 (dst + 1)) (reg6 (dst + 2)) false _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), reg6_toNat (dst + 2) (by omega),
            show dst < 32 by omega, show dst + 1 < 32 by omega, show dst + 2 < 32 by omega]
        · rfl
  | select c t f ihc iht ihf =>
    intro varMap dst pool hal hvm hreg
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprRegNeed] at hreg
    have h1 := ihc varMap dst pool hal.1.1 hvm (by omega)
    have h2 := iht varMap (dst + 1) (compileFluxExprRec acc varMap dst c pool).2 hal.1.2 (fun r hr => by have := hvm r hr; omega) (by omega)
    have h3 := ihf varMap (dst + 2) (compileFluxExprRec acc varMap (dst + 1) t (compileFluxExprRec acc varMap dst c pool).2).2 hal.2 (fun r hr => by have := hvm r hr; omega) (by omega)
    have hregF := fluxExprRegNeed_pos f
    have hp01 := compileFluxExprRec_pool_mono acc c varMap dst pool
    have hp12 := compileFluxExprRec_pool_mono acc t varMap (dst + 1) (compileFluxExprRec acc varMap dst c pool).2
    have hp23 := compileFluxExprRec_pool_mono acc f varMap (dst + 2) (compileFluxExprRec acc varMap (dst + 1) t (compileFluxExprRec acc varMap dst c pool).2).2
    simp only [compileFluxExprRec, fluxExprSize, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, fun idx hidx => by
      rw [h3.2.2.1 idx (by omega), h2.2.2.1 idx (by omega), h1.2.2.1 idx hidx], ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with h123 | hlast
    · rcases List.mem_append.mp h123 with h12 | hw3
      · rcases List.mem_append.mp h12 with hw1 | hw2
        · rcases h1.2.2.2 w hw1 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
          exact ⟨inst, hd, hv, fluxInstModeled_mono acc _ _ inst (Nat.le_trans hp12 hp23) hm, hn1, hn2, hn3, hn4, hn5⟩
        · rcases h2.2.2.2 w hw2 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
          exact ⟨inst, hd, hv, fluxInstModeled_mono acc _ _ inst hp23 hm, hn1, hn2, hn3, hn4, hn5⟩
      · exact h3.2.2.2 w hw3
    · simp at hlast; subst hlast
      apply mkInstOk .select (reg6 dst) (reg6 (dst + 1)) (reg6 (dst + 2)) (reg6 dst) (acc == .exact) _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), reg6_toNat (dst + 2) (by omega),
          show dst < 32 by omega, show dst + 1 < 32 by omega, show dst + 2 < 32 by omega]
      · cases acc <;> rfl
  | letShare bound body ihb ihbody =>
    intro varMap dst pool hal hvm hreg
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprRegNeed] at hreg
    have h1 := ihb varMap dst pool hal.1 hvm (by omega)
    have h2 := ihbody (dst :: varMap) (dst + 1) (compileFluxExprRec acc varMap dst bound pool).2 hal.2
      (fun r hr => match List.mem_cons.mp hr with | Or.inl heq => by omega | Or.inr hr' => by have := hvm r hr'; omega) (by omega)
    have hregBody := fluxExprRegNeed_pos body
    have hp01 := compileFluxExprRec_pool_mono acc bound varMap dst pool
    have hp12 := compileFluxExprRec_pool_mono acc body (dst :: varMap) (dst + 1) (compileFluxExprRec acc varMap dst bound pool).2
    simp only [compileFluxExprRec, fluxExprSize, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, fun idx hidx => by rw [h2.2.2.1 idx (by omega), h1.2.2.1 idx hidx], ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with h12 | hlast
    · rcases List.mem_append.mp h12 with hw1 | hw2
      · rcases h1.2.2.2 w hw1 with ⟨inst, hd, hv, hm, hn1, hn2, hn3, hn4, hn5⟩
        exact ⟨inst, hd, hv, fluxInstModeled_mono acc _ _ inst hp12 hm, hn1, hn2, hn3, hn4, hn5⟩
      · exact h2.2.2.2 w hw2
    · simp at hlast; subst hlast
      apply mkInstOk .mov (reg6 dst) (reg6 (dst + 1)) 0#6 0#6 (acc == .exact) _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold fluxInstValidAt; simp [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), show dst < 32 by omega, show dst + 1 < 32 by omega]
      · cases acc <;> rfl

private theorem fluxInstValidAt_of_flat (pc total : Nat) (inst : FluxInst)
    (hv : fluxInstValidAt 0 1 32 inst = true)
    (hn1 : inst.op ≠ .extOp) (hn2 : inst.op ≠ .loopBegin) (hn3 : inst.op ≠ .loopEnd)
    (hn4 : inst.op ≠ .skipIfGt) (hn5 : inst.op ≠ .skipIfLe) :
    fluxInstValidAt pc total 32 inst = true := by
  unfold fluxInstValidAt at hv ⊢
  rcases inst with ⟨op, dst, ra, rb, rc, ex, ms⟩
  dsimp only at hv hn1 hn2 hn3 hn4 hn5 ⊢
  cases op <;> first
    | exact absurd rfl hn1
    | exact absurd rfl hn2
    | exact absurd rfl hn3
    | exact absurd rfl hn4
    | exact absurd rfl hn5
    | exact hv

private theorem validateFluxStream_flat_ok (words : List (BitVec 32)) (cap : Nat)
    (hlen : words.length ≤ cap)
    (hAll : ∀ w ∈ words, ∃ inst, decodeFluxWord w = some inst ∧
      fluxInstValidAt 0 1 32 inst = true ∧
      inst.op ≠ .extOp ∧ inst.op ≠ .loopBegin ∧ inst.op ≠ .loopEnd ∧
      inst.op ≠ .skipIfGt ∧ inst.op ≠ .skipIfLe) :
    validateFluxStream words 32 cap = true := by
  unfold validateFluxStream
  have hScan : ∀ (pc wcet : Nat) (vps : List (Nat × List Nat)) (rem : List (BitVec 32)),
      wcet + rem.length ≤ cap →
      (∀ w ∈ rem, ∃ inst, decodeFluxWord w = some inst ∧
        fluxInstValidAt 0 1 32 inst = true ∧
        inst.op ≠ .extOp ∧ inst.op ≠ .loopBegin ∧ inst.op ≠ .loopEnd ∧
        inst.op ≠ .skipIfGt ∧ inst.op ≠ .skipIfLe) →
      validateFluxStream.scan 32 cap words.length pc none [] wcet vps [] rem = true := by
    intro pc wcet vps rem
    induction rem generalizing pc wcet vps with
    | nil =>
      intro hle _
      have hnil : validateFluxStream.scan 32 cap words.length pc none [] wcet vps [] [] =
          (true && true && decide (wcet ≤ cap) && true) := rfl
      rw [hnil]; simp [show wcet ≤ cap by omega]
    | cons w rest ih =>
      intro hle hwAll
      rcases hwAll w (List.mem_cons_self ..) with ⟨inst, hd, hv, hn1, hn2, hn3, hn4, hn5⟩
      have hvAt := fluxInstValidAt_of_flat pc words.length inst hv hn1 hn2 hn3 hn4 hn5
      have hwc : ¬(wcet + 1 > cap) := by simp at hle; omega
      have hdef : validateFluxStream.scan 32 cap words.length pc none [] wcet vps [] (w :: rest) =
          match decodeFluxWord w with
          | none => false
          | some i =>
            if !fluxInstValidAt pc words.length 32 i then false
            else
              let validPcs' := (pc, []) :: vps
              let skipTargets' :=
                match i.op with
                | .skipIfGt | .skipIfLe => (pc + i.rc.toNat + 1, []) :: []
                | .nop | .add | .sub | .mul | .div | .fma | .min | .max
                | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
                | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
                | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
                | .cmpEq | .mov | .constF12 | .loadEnv | .loadParam | .storeOut
                | .loopBegin | .loopEnd | .macroCall | .extOp => []
              match i.op with
              | .extOp =>
                let nextWcet := wcet + 1
                if nextWcet > cap then false
                else validateFluxStream.scan 32 cap words.length (pc + 1) (some i) [] nextWcet validPcs' skipTargets' rest
              | .loopBegin =>
                if ([] : List (Nat × Nat × Nat)).length >= maxFluxLoopDepth then false
                else validateFluxStream.scan 32 cap words.length (pc + 1) none [(pc, wcet, i.rc.toNat)] 0 validPcs' skipTargets' rest
              | .loopEnd => false
              | .nop | .add | .sub | .mul | .div | .fma | .min | .max
              | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
              | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
              | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
              | .cmpEq | .mov | .constF12 | .loadEnv | .loadParam | .storeOut
              | .skipIfGt | .skipIfLe | .macroCall =>
                let nextWcet := wcet + 1
                if nextWcet > cap then false
                else validateFluxStream.scan 32 cap words.length (pc + 1) none [] nextWcet validPcs' skipTargets' rest := rfl
      rw [hdef, hd]
      simp only [hvAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases inst with ⟨op, dst, ra, rb, rc, ex, ms⟩
      dsimp only at hn1 hn2 hn3 hn4 hn5
      cases op <;> first
        | exact absurd rfl hn1
        | exact absurd rfl hn2
        | exact absurd rfl hn3
        | exact absurd rfl hn4
        | exact absurd rfl hn5
        | (dsimp only; simp only [hwc, ↓reduceIte]; exact ih (pc + 1) (wcet + 1) _ (by simp at hle; omega)
            (fun w' hw' => hwAll w' (List.mem_cons_of_mem w hw')))
  exact hScan 0 0 [] words (by omega) hAll

theorem lowerFluxExprImpl_cert (acc : AccuracyClass) (fe : FluxExpr)
    (words : List (BitVec 32)) (pool : List Int)
    (h : lowerFluxExprImpl acc fe = some (words, pool)) :
    fluxWordsValid acc words pool = true := by
  unfold lowerFluxExprImpl at h
  split at h
  · dsimp only at h
    rcases hcomp : compileFluxExprRec acc [0, 1, 2, 3, 4, 5, 6, 7] 8 fe [] with ⟨wb, pool2⟩
    rw [hcomp] at h
    dsimp only at h
    split at h
    · rename_i hv; injection h with heq; injection heq with h1 h2; subst h1; subst h2; exact hv
    · cases h
  · cases h

theorem lowerFluxExprImpl_rejectsExact (fe : FluxExpr) (h : fluxExprAllowed .exact fe = false) :
    lowerFluxExprImpl .exact fe = none := by
  simp [lowerFluxExprImpl, h]

theorem lowerFluxExprImpl_acceptsAll (acc : AccuracyClass) (fe : FluxExpr)
    (hal : fluxExprAllowed acc fe = true) (hv : fluxExprVarsIn 8 fe = true)
    (hr : fluxExprRegNeed fe ≤ 20) (hs : fluxExprSize fe ≤ 40) :
    (lowerFluxExprImpl acc fe).isSome = true := by
  unfold lowerFluxExprImpl
  have hcond : (fluxExprAllowed acc fe && fluxExprVarsIn 8 fe &&
      decide (fluxExprRegNeed fe ≤ 20) && decide (fluxExprSize fe ≤ 40)) = true := by
    simp [hal, hv, hr, hs]
  simp only [hcond, ↓reduceIte]
  have hP := compileFluxExprRec_props acc fe [0, 1, 2, 3, 4, 5, 6, 7] 8 [] hal (by decide) (by omega)
  dsimp only at hP
  let ws := (compileFluxExprRec acc [0, 1, 2, 3, 4, 5, 6, 7] 8 fe []).1
  let pool := (compileFluxExprRec acc [0, 1, 2, 3, 4, 5, 6, 7] 8 fe []).2
  let wOut := encodeFluxWord { op := .storeOut, dst := 0#6, ra := 8#6, rb := 0#6, rc := 0#6, exact := (acc == .exact) }
  let full := ws ++ [wOut]
  have hOutDec : decodeFluxWord wOut = some { op := .storeOut, dst := 0#6, ra := 8#6, rb := 0#6, rc := 0#6, exact := (acc == .exact), macroSlot := 0 } :=
    decodeFluxWord_encode_nonMacro .storeOut 0#6 8#6 0#6 0#6 (acc == .exact) (by decide)
  have hValid : fluxWordsValid acc full pool = true := by
    unfold fluxWordsValid
    have hne : (!full.isEmpty) = true := by
      cases hf : full with
      | nil => have : full.length ≥ 1 := by simp [full]
               rw [hf] at this; simp at this
      | cons _ _ => rfl
    have hplen : decide (pool.length ≤ 4096) = true := by
      have h1 := hP.2.1; simp only [pool]; simp only [List.length_nil] at h1; exact decide_eq_true (by omega)
    have hvalS : validateFluxStream full 32 256 = true := by
      apply validateFluxStream_flat_ok full 256 (by have h1 := hP.1; simp [full, ws]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      · rcases hP.2.2.2 w hw1 with ⟨inst, hd, hv1, _, hn1, hn2, hn3, hn4, hn5⟩
        exact ⟨inst, hd, hv1, hn1, hn2, hn3, hn4, hn5⟩
      · simp at hw2; subst hw2
        exact ⟨_, hOutDec, (by cases acc <;> decide),
          (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    have hAllM : full.all (fun w => match decodeFluxWord w with | none => false | some inst => fluxInstModeled acc pool.length inst) = true := by
      rw [List.all_eq_true]
      intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      · rcases hP.2.2.2 w hw1 with ⟨inst, hd, _, hm, _⟩; simp [hd, hm, pool]
      · simp at hw2; subst hw2; rw [hOutDec]; cases acc <;> rfl
    rw [hne, hplen, hvalS]; simp only [Bool.true_and]; exact hAllM
  simp only [ws, pool, wOut, full] at hValid
  simp [hValid]

private theorem stepFluxWord_bin (acc : AccuracyClass) (poolFull : List Int)
    (op : FluxOp) (dst src : Nat) (hdst : dst < 32) (hsrc : src < 32) (s : FluxExecState) :
    let w := encodeFluxWord { op := op, dst := reg6 dst, ra := reg6 dst, rb := reg6 src, rc := 0#6, exact := (acc == .exact) }
    let va := intListGet s.regs dst
    let vb := intListGet s.regs src
    (op = .add → stepFluxWord acc poolFull w s = { s with pc := s.pc + 1, regs := intListSet s.regs dst (va + vb) }) ∧
    (op = .sub → stepFluxWord acc poolFull w s = { s with pc := s.pc + 1, regs := intListSet s.regs dst (va - vb) }) ∧
    (op = .mul → stepFluxWord acc poolFull w s = { s with pc := s.pc + 1, regs := intListSet s.regs dst (match acc with | .exact => mulQ4 va vb | .fast => va * vb) }) ∧
    (op = .min → stepFluxWord acc poolFull w s = { s with pc := s.pc + 1, regs := intListSet s.regs dst (if va ≤ vb then va else vb) }) ∧
    (op = .max → stepFluxWord acc poolFull w s = { s with pc := s.pc + 1, regs := intListSet s.regs dst (if va ≥ vb then va else vb) }) := by
  intro w va vb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hdec := decodeFluxWord_encode_nonMacro .add (reg6 dst) (reg6 dst) (reg6 src) 0#6 (acc == .exact) (by decide)
    unfold stepFluxWord; rw [hdec]; dsimp only
    cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, ↓reduceIte, va, vb]
  · rintro rfl
    have hdec := decodeFluxWord_encode_nonMacro .sub (reg6 dst) (reg6 dst) (reg6 src) 0#6 (acc == .exact) (by decide)
    unfold stepFluxWord; rw [hdec]; dsimp only
    cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, ↓reduceIte, va, vb]
  · rintro rfl
    have hdec := decodeFluxWord_encode_nonMacro .mul (reg6 dst) (reg6 dst) (reg6 src) 0#6 (acc == .exact) (by decide)
    unfold stepFluxWord; rw [hdec]; dsimp only
    cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, va, vb]
  · rintro rfl
    have hdec := decodeFluxWord_encode_nonMacro .min (reg6 dst) (reg6 dst) (reg6 src) 0#6 (acc == .exact) (by decide)
    unfold stepFluxWord; rw [hdec]; dsimp only
    cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, ↓reduceIte, va, vb]
  · rintro rfl
    have hdec := decodeFluxWord_encode_nonMacro .max (reg6 dst) (reg6 dst) (reg6 src) 0#6 (acc == .exact) (by decide)
    unfold stepFluxWord; rw [hdec]; dsimp only
    cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, ↓reduceIte, va, vb]

private theorem compileFluxExprRec_sound (acc : AccuracyClass) (fe : FluxExpr) :
    ∀ (varMap : List Nat) (env : List Int) (dst : Nat) (poolInit poolFull : List Int)
      (pre suf : List (BitVec 32)) (s : FluxExecState),
      fluxExprAllowed acc fe = true →
      fluxExprVarsIn varMap.length fe = true →
      (∀ r ∈ varMap, r < dst) →
      dst + fluxExprRegNeed fe ≤ 32 →
      poolInit.length + fluxExprSize fe ≤ 4096 →
      (∀ idx < (compileFluxExprRec acc varMap dst fe poolInit).2.length,
        intListGet poolFull idx = intListGet (compileFluxExprRec acc varMap dst fe poolInit).2 idx) →
      (compileFluxExprRec acc varMap dst fe poolInit).2.length ≤ poolFull.length →
      s.pc = pre.length → s.halted = false → s.trapped = false →
      s.regs.length = 32 →
      (∀ i < varMap.length, intListGet s.regs (varMap.getD i 0) = env.getD i 0) →
      let ws := (compileFluxExprRec acc varMap dst fe poolInit).1
      ∃ steps s',
        evalFluxStream acc poolFull (pre ++ ws ++ suf) steps s = s' ∧
        s'.pc = pre.length + ws.length ∧ s'.halted = false ∧ s'.trapped = false ∧
        s'.regs.length = 32 ∧ s'.outs = s.outs ∧
        intListGet s'.regs dst = evalFlux acc env fe ∧
        (∀ r, r < dst → intListGet s'.regs r = intListGet s.regs r) := by
  induction fe with
  | const v =>
    intro varMap env dst poolInit poolFull pre suf s _ _ _ hreg hpl hpf hplen hpc hnh hnt hrl _
    simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
    simp only [compileFluxExprRec] at hpf hplen ⊢
    let idx := poolInit.length
    let w := encodeFluxWord { op := .constF12, dst := reg6 dst, ra := 0#6, rb := BitVec.ofNat 6 (idx % 64), rc := BitVec.ofNat 6 ((idx / 64) % 64), exact := true }
    let full := pre ++ [w] ++ suf
    have hdec := decodeFluxWord_encode_nonMacro .constF12 (reg6 dst) 0#6
      (BitVec.ofNat 6 (idx % 64)) (BitVec.ofNat 6 ((idx / 64) % 64)) true (by decide)
    have hidxEq : ((BitVec.ofNat 6 ((idx / 64) % 64)).toNat <<< 6 ||| (BitVec.ofNat 6 (idx % 64)).toNat) = idx := by
      have hrb : (BitVec.ofNat 6 (idx % 64)).toNat = idx % 64 := by simp
      have hrc : (BitVec.ofNat 6 ((idx / 64) % 64)).toNat = (idx / 64) % 64 := by simp
      rw [hrb, hrc, Nat.or_comm, nat_lor_shift_eq_add _ _ 6 (by omega)]; omega
    have hidxLt : idx < poolFull.length := by simp [idx] at hplen ⊢; omega
    have hvalV : intListGet poolFull idx = v := by
      have := hpf idx (by simp [idx])
      simpa [idx, intListGet, List.getD_eq_getElem?_getD] using this
    have hw : full.getD s.pc 0#32 = w := by rw [hpc]; simp [full]
    have hstep : stepFluxWord acc poolFull w s = { s with pc := pre.length + 1, regs := intListSet s.regs dst v } := by
      unfold stepFluxWord; rw [hdec]; dsimp only
      simp only [hidxEq, decide_eq_true hidxLt, Bool.and_self, ↓reduceIte, hvalV, reg6_toNat dst (by omega), hpc]
    refine ⟨1, _, (evalFluxStream_step acc poolFull full s hnh hnt (by rw [hpc]; simp [full]) hw).trans hstep,
      by simp, hnh, hnt, by rw [intListSet_length, hrl], rfl,
      intListGet_set_same _ dst _ (by omega),
      fun r hr => intListGet_set_ne _ dst r _ (by omega)⟩
  | var i =>
    intro varMap env dst poolInit poolFull pre suf s _ hvars hvm hreg _ _ _ hpc hnh hnt hrl hEnv
    have hi : i < varMap.length := of_decide_eq_true hvars
    simp only [fluxExprRegNeed] at hreg
    let src := varMap.getD i 0
    have hsrcLt : src < dst := by
      have hmem : src ∈ varMap := by
        simp only [src, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      exact hvm src hmem
    let w := encodeFluxWord { op := .mov, dst := reg6 dst, ra := reg6 src, rb := 0#6, rc := 0#6, exact := (acc == .exact) }
    let full := pre ++ [w] ++ suf
    have hdec := decodeFluxWord_encode_nonMacro .mov (reg6 dst) (reg6 src) 0#6 0#6 (acc == .exact) (by decide)
    have hw : full.getD s.pc 0#32 = w := by rw [hpc]; simp [full]
    have hstep : stepFluxWord acc poolFull w s = { s with pc := pre.length + 1, regs := intListSet s.regs dst (env.getD i 0) } := by
      unfold stepFluxWord; rw [hdec]; dsimp only
      have hsr : intListGet s.regs src = env.getD i 0 := hEnv i hi
      cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat src (by omega), beq_self_eq_true, ↓reduceIte, hpc, hsr]
    refine ⟨1, _, (evalFluxStream_step acc poolFull full s hnh hnt (by rw [hpc]; simp [full]) hw).trans hstep,
      by simp [compileFluxExprRec], hnh, hnt, by rw [intListSet_length, hrl], rfl,
      intListGet_set_same _ dst _ (by omega),
      fun r hr => intListGet_set_ne _ dst r _ (by omega)⟩
  | neg a iha =>
    intro varMap env dst poolInit poolFull pre suf s hal hvars hvm hreg hpl hpf hplen hpc hnh hnt hrl hEnv
    simp only [fluxExprAllowed] at hal; simp only [fluxExprVarsIn] at hvars
    simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
    simp only [compileFluxExprRec] at hpf hplen ⊢
    let wa := (compileFluxExprRec acc varMap dst a poolInit).1
    let wop := encodeFluxWord { op := .neg, dst := reg6 dst, ra := reg6 dst, rb := 0#6, rc := 0#6, exact := (acc == .exact) }
    have hregA := fluxExprRegNeed_pos a
    rcases iha varMap env dst poolInit poolFull pre ([wop] ++ suf) s hal hvars hvm hreg (by omega) hpf hplen hpc hnh hnt hrl hEnv with
      ⟨ka, sa, hEa, hpcA, hnhA, hntA, hrlA, hoA, hvalA, hpresA⟩
    let full := pre ++ (wa ++ [wop]) ++ suf
    have hfullA : full = pre ++ wa ++ ([wop] ++ suf) := by simp [full, List.append_assoc]
    have hfullOp : full = (pre ++ wa) ++ [wop] ++ suf := by simp [full, List.append_assoc]
    have hwOp : full.getD sa.pc 0#32 = wop := by
      rw [hfullOp]; exact list_getD_singleton (pre ++ wa) suf wop sa.pc (by simp [hpcA, wa])
    have hdec := decodeFluxWord_encode_nonMacro .neg (reg6 dst) (reg6 dst) 0#6 0#6 (acc == .exact) (by decide)
    let sOut : FluxExecState := { sa with pc := pre.length + wa.length + 1, regs := intListSet sa.regs dst (-evalFlux acc env a) }
    have hstep : stepFluxWord acc poolFull wop sa = sOut := by
      unfold stepFluxWord; rw [hdec]; dsimp only
      cases acc <;> simp only [reg6_toNat dst (by omega), beq_self_eq_true, ↓reduceIte, hpcA, hvalA, wa, sOut]
    refine ⟨ka + 1, sOut, ?_, by simp [sOut, wa]; omega, hnhA, hntA, by simp only [sOut]; rw [intListSet_length, hrlA], hoA,
      intListGet_set_same _ dst _ (by omega),
      fun r hr => by simp only [sOut]; rw [intListGet_set_ne _ dst r _ (by omega), hpresA r hr]⟩
    change evalFluxStream acc poolFull full (ka + 1) s = sOut
    rw [evalFluxStream_add]
    have hE1 : evalFluxStream acc poolFull full ka s = sa := by rw [hfullA]; exact hEa
    rw [hE1]
    exact (evalFluxStream_step acc poolFull full sa hnhA hntA (by rw [hpcA, hfullOp]; simp [wa]) hwOp).trans hstep
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro varMap env dst poolInit poolFull pre suf s hal hvars hvm hreg hpl hpf hplen hpc hnh hnt hrl hEnv
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprVarsIn, Bool.and_eq_true] at hvars
    simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
    have hPa := compileFluxExprRec_props acc a varMap dst poolInit hal.1 hvm (by omega)
    have hPb := compileFluxExprRec_props acc b varMap (dst + 1) (compileFluxExprRec acc varMap dst a poolInit).2
      hal.2 (fun r hr => by have := hvm r hr; omega) (by omega)
    let wa := (compileFluxExprRec acc varMap dst a poolInit).1
    let p1 := (compileFluxExprRec acc varMap dst a poolInit).2
    let wb := (compileFluxExprRec acc varMap (dst + 1) b p1).1
    let p2 := (compileFluxExprRec acc varMap (dst + 1) b p1).2
    have hp1len : p1.length ≤ poolInit.length + fluxExprSize a := hPa.2.1
    have hp1le2 := compileFluxExprRec_pool_mono acc b varMap (dst + 1) p1
    have hpfA : ∀ idx < p1.length, intListGet poolFull idx = intListGet p1 idx := fun idx hidx => by
      rw [hpf idx (Nat.lt_of_lt_of_le hidx hp1le2)]; exact hPb.2.2.1 idx hidx
    have hregB := fluxExprRegNeed_pos b
    have hBin : ∀ (op : FluxOp),
        let wop := encodeFluxWord { op := op, dst := reg6 dst, ra := reg6 dst, rb := reg6 (dst + 1), rc := 0#6, exact := (acc == .exact) }
        let full := pre ++ (wa ++ wb ++ [wop]) ++ suf
        ∃ ka kb sb,
          evalFluxStream acc poolFull full (ka + kb + 1) s = stepFluxWord acc poolFull wop sb ∧
          sb.pc = pre.length + wa.length + wb.length ∧ sb.halted = false ∧ sb.trapped = false ∧
          sb.regs.length = 32 ∧ sb.outs = s.outs ∧
          intListGet sb.regs dst = evalFlux acc env a ∧
          intListGet sb.regs (dst + 1) = evalFlux acc env b ∧
          (∀ r, r < dst → intListGet sb.regs r = intListGet s.regs r) := by
      intro op
      let wop := encodeFluxWord { op := op, dst := reg6 dst, ra := reg6 dst, rb := reg6 (dst + 1), rc := 0#6, exact := (acc == .exact) }
      let full := pre ++ (wa ++ wb ++ [wop]) ++ suf
      rcases iha varMap env dst poolInit poolFull pre (wb ++ [wop] ++ suf) s hal.1 hvars.1 hvm (by omega) (by omega)
        hpfA (Nat.le_trans hp1le2 hplen) hpc hnh hnt hrl hEnv with
        ⟨ka, sa, hEa, hpcA, hnhA, hntA, hrlA, hoA, hvalA, hpresA⟩
      rcases ihb varMap env (dst + 1) p1 poolFull (pre ++ wa) ([wop] ++ suf) sa hal.2 hvars.2
        (fun r hr => by have := hvm r hr; omega) (by omega) (by omega) hpf hplen
        (by simp [hpcA, wa]) hnhA hntA hrlA (fun i hi => by
          have hrlt := hvm (varMap.getD i 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
          rw [hpresA _ hrlt, hEnv i hi]) with
        ⟨kb, sb, hEb, hpcB, hnhB, hntB, hrlB, hoB, hvalB, hpresB⟩
      have hpcB' : sb.pc = pre.length + wa.length + wb.length := by simp [hpcB, wb]
      have hfullA : full = pre ++ wa ++ (wb ++ [wop] ++ suf) := by simp [full, List.append_assoc]
      have hfullB : full = (pre ++ wa) ++ wb ++ ([wop] ++ suf) := by simp [full, List.append_assoc]
      have hfullOp : full = (pre ++ wa ++ wb) ++ [wop] ++ suf := by simp [full, List.append_assoc]
      have hwOp : full.getD sb.pc 0#32 = wop := by
        rw [hfullOp]; exact list_getD_singleton (pre ++ wa ++ wb) suf wop sb.pc (by simp [hpcB']; omega)
      refine ⟨ka, kb, sb, ?_, hpcB', hnhB, hntB, hrlB, hoB.trans hoA,
        by rw [hpresB dst (by omega), hvalA], hvalB, fun r hr => by rw [hpresB r (by omega), hpresA r hr]⟩
      rw [evalFluxStream_add, evalFluxStream_add]
      have hE1 : evalFluxStream acc poolFull full ka s = sa := by rw [hfullA]; exact hEa
      have hE2 : evalFluxStream acc poolFull full kb sa = sb := by rw [hfullB]; exact hEb
      rw [hE1, hE2]
      exact evalFluxStream_step acc poolFull full sb hnhB hntB (by rw [hpcB', hfullOp]; simp; omega) hwOp
    first
    | (rcases hBin .add with ⟨ka, kb, sb, hRun, hpcB, hnhB, hntB, hrlB, hoB, hvA, hvB, hprB⟩
       have hst := (stepFluxWord_bin acc poolFull .add dst (dst + 1) (by omega) (by omega) sb).1 rfl
       refine ⟨ka + kb + 1, _, hRun.trans hst, by simp [compileFluxExprRec, wa, wb, p1, hpcB]; omega,
         hnhB, hntB, by rw [intListSet_length, hrlB], hoB,
         by rw [intListGet_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [intListGet_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hBin .sub with ⟨ka, kb, sb, hRun, hpcB, hnhB, hntB, hrlB, hoB, hvA, hvB, hprB⟩
       have hst := (stepFluxWord_bin acc poolFull .sub dst (dst + 1) (by omega) (by omega) sb).2.1 rfl
       refine ⟨ka + kb + 1, _, hRun.trans hst, by simp [compileFluxExprRec, wa, wb, p1, hpcB]; omega,
         hnhB, hntB, by rw [intListSet_length, hrlB], hoB,
         by rw [intListGet_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [intListGet_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hBin .mul with ⟨ka, kb, sb, hRun, hpcB, hnhB, hntB, hrlB, hoB, hvA, hvB, hprB⟩
       have hst := (stepFluxWord_bin acc poolFull .mul dst (dst + 1) (by omega) (by omega) sb).2.2.1 rfl
       refine ⟨ka + kb + 1, _, hRun.trans hst, by simp [compileFluxExprRec, wa, wb, p1, hpcB]; omega,
         hnhB, hntB, by rw [intListSet_length, hrlB], hoB,
         by rw [intListGet_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [intListGet_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hBin .min with ⟨ka, kb, sb, hRun, hpcB, hnhB, hntB, hrlB, hoB, hvA, hvB, hprB⟩
       have hst := (stepFluxWord_bin acc poolFull .min dst (dst + 1) (by omega) (by omega) sb).2.2.2.1 rfl
       refine ⟨ka + kb + 1, _, hRun.trans hst, by simp [compileFluxExprRec, wa, wb, p1, hpcB]; omega,
         hnhB, hntB, by rw [intListSet_length, hrlB], hoB,
         by rw [intListGet_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [intListGet_set_ne _ dst r _ (by omega), hprB r hr]⟩)
    | (rcases hBin .max with ⟨ka, kb, sb, hRun, hpcB, hnhB, hntB, hrlB, hoB, hvA, hvB, hprB⟩
       have hst := (stepFluxWord_bin acc poolFull .max dst (dst + 1) (by omega) (by omega) sb).2.2.2.2 rfl
       refine ⟨ka + kb + 1, _, hRun.trans hst, by simp [compileFluxExprRec, wa, wb, p1, hpcB]; omega,
         hnhB, hntB, by rw [intListSet_length, hrlB], hoB,
         by rw [intListGet_set_same _ dst _ (by omega), hvA, hvB]; rfl,
         fun r hr => by rw [intListGet_set_ne _ dst r _ (by omega), hprB r hr]⟩)
  | fma a b c iha ihb ihc =>
    intro varMap env dst poolInit poolFull pre suf s hal hvars hvm hreg hpl hpf hplen hpc hnh hnt hrl hEnv
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    cases acc with
    | exact => simp at hal
    | fast =>
      simp only [beq_self_eq_true, true_and] at hal
      simp only [fluxExprVarsIn, Bool.and_eq_true] at hvars
      simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
      have hPa := compileFluxExprRec_props .fast a varMap dst poolInit hal.1.1 hvm (by omega)
      have hPb := compileFluxExprRec_props .fast b varMap (dst + 1) (compileFluxExprRec .fast varMap dst a poolInit).2 hal.1.2 (fun r hr => by have := hvm r hr; omega) (by omega)
      have hPc := compileFluxExprRec_props .fast c varMap (dst + 2) (compileFluxExprRec .fast varMap (dst + 1) b (compileFluxExprRec .fast varMap dst a poolInit).2).2 hal.2 (fun r hr => by have := hvm r hr; omega) (by omega)
      let wa := (compileFluxExprRec .fast varMap dst a poolInit).1
      let p1 := (compileFluxExprRec .fast varMap dst a poolInit).2
      let wb := (compileFluxExprRec .fast varMap (dst + 1) b p1).1
      let p2 := (compileFluxExprRec .fast varMap (dst + 1) b p1).2
      let wc := (compileFluxExprRec .fast varMap (dst + 2) c p2).1
      have hp1len : p1.length ≤ poolInit.length + fluxExprSize a := hPa.2.1
      have hp2len : p2.length ≤ p1.length + fluxExprSize b := hPb.2.1
      have hp12 := compileFluxExprRec_pool_mono .fast b varMap (dst + 1) p1
      have hp23 := compileFluxExprRec_pool_mono .fast c varMap (dst + 2) p2
      have hpf2 : ∀ idx < p2.length, intListGet poolFull idx = intListGet p2 idx := fun idx hidx => by
        rw [hpf idx (Nat.lt_of_lt_of_le hidx hp23)]; exact hPc.2.2.1 idx hidx
      have hpf1 : ∀ idx < p1.length, intListGet poolFull idx = intListGet p1 idx := fun idx hidx => by
        rw [hpf2 idx (Nat.lt_of_lt_of_le hidx hp12)]; exact hPb.2.2.1 idx hidx
      let wop := encodeFluxWord { op := .fma, dst := reg6 dst, ra := reg6 dst, rb := reg6 (dst + 1), rc := reg6 (dst + 2), exact := false }
      let full := pre ++ (wa ++ wb ++ wc ++ [wop]) ++ suf
      rcases iha varMap env dst poolInit poolFull pre (wb ++ wc ++ [wop] ++ suf) s hal.1.1 hvars.1.1 hvm (by omega) (by omega)
        hpf1 (Nat.le_trans (Nat.le_trans hp12 hp23) hplen) hpc hnh hnt hrl hEnv with
        ⟨ka, sa, hEa, hpcA, hnhA, hntA, hrlA, hoA, hvalA, hpresA⟩
      rcases ihb varMap env (dst + 1) p1 poolFull (pre ++ wa) (wc ++ [wop] ++ suf) sa hal.1.2 hvars.1.2
        (fun r hr => by have := hvm r hr; omega) (by omega) (by omega) hpf2 (Nat.le_trans hp23 hplen)
        (by simp [hpcA, wa]) hnhA hntA hrlA (fun i hi => by
          have hrlt := hvm (varMap.getD i 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
          rw [hpresA _ hrlt, hEnv i hi]) with
        ⟨kb, sb, hEb, hpcB, hnhB, hntB, hrlB, hoB, hvalB, hpresB⟩
      rcases ihc varMap env (dst + 2) p2 poolFull (pre ++ wa ++ wb) ([wop] ++ suf) sb hal.2 hvars.2
        (fun r hr => by have := hvm r hr; omega) (by omega) (by omega) hpf hplen
        (by simp [hpcB, wb]; omega) hnhB hntB hrlB (fun i hi => by
          have hrlt := hvm (varMap.getD i 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
          rw [hpresB _ (by omega), hpresA _ hrlt, hEnv i hi]) with
        ⟨kc, sc, hEc, hpcC, hnhC, hntC, hrlC, hoC, hvalC, hpresC⟩
      have hpcC' : sc.pc = pre.length + wa.length + wb.length + wc.length := by simp [hpcC, wc]; omega
      have hfullA : full = pre ++ wa ++ (wb ++ wc ++ [wop] ++ suf) := by simp [full, List.append_assoc]
      have hfullB : full = (pre ++ wa) ++ wb ++ (wc ++ [wop] ++ suf) := by simp [full, List.append_assoc]
      have hfullC : full = (pre ++ wa ++ wb) ++ wc ++ ([wop] ++ suf) := by simp [full, List.append_assoc]
      have hfullOp : full = (pre ++ wa ++ wb ++ wc) ++ [wop] ++ suf := by simp [full, List.append_assoc]
      have hwOp : full.getD sc.pc 0#32 = wop := by
        rw [hfullOp]; exact list_getD_singleton (pre ++ wa ++ wb ++ wc) suf wop sc.pc (by simp [hpcC']; omega)
      have hdec := decodeFluxWord_encode_nonMacro .fma (reg6 dst) (reg6 dst) (reg6 (dst + 1)) (reg6 (dst + 2)) false (by decide)
      have hregC := fluxExprRegNeed_pos c
      let sOut : FluxExecState := { sc with pc := pre.length + wa.length + wb.length + wc.length + 1, regs := intListSet sc.regs dst (evalFlux .fast env a * evalFlux .fast env b + evalFlux .fast env c) }
      have hst : stepFluxWord .fast poolFull wop sc = sOut := by
        unfold stepFluxWord; rw [hdec]; dsimp only
        simp only [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), reg6_toNat (dst + 2) (by omega),
          Bool.false_eq_true, ↓reduceIte, hpcC', hpresC dst (by omega), hpresB dst (by omega), hvalA,
          hpresC (dst + 1) (by omega), hvalB, hvalC, sOut]
      refine ⟨ka + kb + kc + 1, sOut, ?_, by simp [sOut, compileFluxExprRec, wa, wb, wc, p1, p2]; omega,
        hnhC, hntC, by simp only [sOut]; rw [intListSet_length, hrlC], hoC.trans (hoB.trans hoA),
        by simp only [sOut]; rw [intListGet_set_same _ dst _ (by omega)]; rfl,
        fun r hr => by simp only [sOut]; rw [intListGet_set_ne _ dst r _ (by omega), hpresC r (by omega), hpresB r (by omega), hpresA r hr]⟩
      change evalFluxStream .fast poolFull full (ka + kb + kc + 1) s = sOut
      rw [evalFluxStream_add, evalFluxStream_add, evalFluxStream_add]
      have hE1 : evalFluxStream .fast poolFull full ka s = sa := by rw [hfullA]; exact hEa
      have hE2 : evalFluxStream .fast poolFull full kb sa = sb := by rw [hfullB]; exact hEb
      have hE3 : evalFluxStream .fast poolFull full kc sb = sc := by rw [hfullC]; exact hEc
      rw [hE1, hE2, hE3]
      exact (evalFluxStream_step .fast poolFull full sc hnhC hntC (by rw [hpcC', hfullOp]; simp; omega) hwOp).trans hst
  | select c t f ihc iht ihf =>
    intro varMap env dst poolInit poolFull pre suf s hal hvars hvm hreg hpl hpf hplen hpc hnh hnt hrl hEnv
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprVarsIn, Bool.and_eq_true] at hvars
    simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
    have hPc := compileFluxExprRec_props acc c varMap dst poolInit hal.1.1 hvm (by omega)
    have hPt := compileFluxExprRec_props acc t varMap (dst + 1) (compileFluxExprRec acc varMap dst c poolInit).2 hal.1.2 (fun r hr => by have := hvm r hr; omega) (by omega)
    have hPf := compileFluxExprRec_props acc f varMap (dst + 2) (compileFluxExprRec acc varMap (dst + 1) t (compileFluxExprRec acc varMap dst c poolInit).2).2 hal.2 (fun r hr => by have := hvm r hr; omega) (by omega)
    let wc := (compileFluxExprRec acc varMap dst c poolInit).1
    let p1 := (compileFluxExprRec acc varMap dst c poolInit).2
    let wt := (compileFluxExprRec acc varMap (dst + 1) t p1).1
    let p2 := (compileFluxExprRec acc varMap (dst + 1) t p1).2
    let wf := (compileFluxExprRec acc varMap (dst + 2) f p2).1
    have hp1len : p1.length ≤ poolInit.length + fluxExprSize c := hPc.2.1
    have hp2len : p2.length ≤ p1.length + fluxExprSize t := hPt.2.1
    have hp12 := compileFluxExprRec_pool_mono acc t varMap (dst + 1) p1
    have hp23 := compileFluxExprRec_pool_mono acc f varMap (dst + 2) p2
    have hpf2 : ∀ idx < p2.length, intListGet poolFull idx = intListGet p2 idx := fun idx hidx => by
      rw [hpf idx (Nat.lt_of_lt_of_le hidx hp23)]; exact hPf.2.2.1 idx hidx
    have hpf1 : ∀ idx < p1.length, intListGet poolFull idx = intListGet p1 idx := fun idx hidx => by
      rw [hpf2 idx (Nat.lt_of_lt_of_le hidx hp12)]; exact hPt.2.2.1 idx hidx
    let wop := encodeFluxWord { op := .select, dst := reg6 dst, ra := reg6 (dst + 1), rb := reg6 (dst + 2), rc := reg6 dst, exact := (acc == .exact) }
    let full := pre ++ (wc ++ wt ++ wf ++ [wop]) ++ suf
    rcases ihc varMap env dst poolInit poolFull pre (wt ++ wf ++ [wop] ++ suf) s hal.1.1 hvars.1.1 hvm (by omega) (by omega)
      hpf1 (Nat.le_trans (Nat.le_trans hp12 hp23) hplen) hpc hnh hnt hrl hEnv with
      ⟨kc, sc, hEc, hpcC, hnhC, hntC, hrlC, hoC, hvalC, hpresC⟩
    rcases iht varMap env (dst + 1) p1 poolFull (pre ++ wc) (wf ++ [wop] ++ suf) sc hal.1.2 hvars.1.2
      (fun r hr => by have := hvm r hr; omega) (by omega) (by omega) hpf2 (Nat.le_trans hp23 hplen)
      (by simp [hpcC, wc]) hnhC hntC hrlC (fun i hi => by
        have hrlt := hvm (varMap.getD i 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
        rw [hpresC _ hrlt, hEnv i hi]) with
      ⟨kt, st, hEt, hpcT, hnhT, hntT, hrlT, hoT, hvalT, hpresT⟩
    rcases ihf varMap env (dst + 2) p2 poolFull (pre ++ wc ++ wt) ([wop] ++ suf) st hal.2 hvars.2
      (fun r hr => by have := hvm r hr; omega) (by omega) (by omega) hpf hplen
      (by simp [hpcT, wt]; omega) hnhT hntT hrlT (fun i hi => by
        have hrlt := hvm (varMap.getD i 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
        rw [hpresT _ (by omega), hpresC _ hrlt, hEnv i hi]) with
      ⟨kf, sf, hEf, hpcF, hnhF, hntF, hrlF, hoF, hvalF, hpresF⟩
    have hpcF' : sf.pc = pre.length + wc.length + wt.length + wf.length := by simp [hpcF, wf]; omega
    have hfullC : full = pre ++ wc ++ (wt ++ wf ++ [wop] ++ suf) := by simp [full, List.append_assoc]
    have hfullT : full = (pre ++ wc) ++ wt ++ (wf ++ [wop] ++ suf) := by simp [full, List.append_assoc]
    have hfullF : full = (pre ++ wc ++ wt) ++ wf ++ ([wop] ++ suf) := by simp [full, List.append_assoc]
    have hfullOp : full = (pre ++ wc ++ wt ++ wf) ++ [wop] ++ suf := by simp [full, List.append_assoc]
    have hwOp : full.getD sf.pc 0#32 = wop := by
      rw [hfullOp]; exact list_getD_singleton (pre ++ wc ++ wt ++ wf) suf wop sf.pc (by simp [hpcF']; omega)
    have hdec := decodeFluxWord_encode_nonMacro .select (reg6 dst) (reg6 (dst + 1)) (reg6 (dst + 2)) (reg6 dst) (acc == .exact) (by decide)
    have hregF := fluxExprRegNeed_pos f
    let sOut : FluxExecState := { sf with pc := pre.length + wc.length + wt.length + wf.length + 1, regs := intListSet sf.regs dst (if evalFlux acc env c != 0 then evalFlux acc env t else evalFlux acc env f) }
    have hst : stepFluxWord acc poolFull wop sf = sOut := by
      unfold stepFluxWord; rw [hdec]; dsimp only
      cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), reg6_toNat (dst + 2) (by omega),
        beq_self_eq_true, ↓reduceIte, hpcF', hpresF dst (by omega), hpresT dst (by omega), hvalC, hpresF (dst + 1) (by omega), hvalT, hvalF, sOut]
    refine ⟨kc + kt + kf + 1, sOut, ?_, by simp [sOut, compileFluxExprRec, wc, wt, wf, p1, p2]; omega,
      hnhF, hntF, by simp only [sOut]; rw [intListSet_length, hrlF], hoF.trans (hoT.trans hoC),
      by simp only [sOut]; rw [intListGet_set_same _ dst _ (by omega)]; rfl,
      fun r hr => by simp only [sOut]; rw [intListGet_set_ne _ dst r _ (by omega), hpresF r (by omega), hpresT r (by omega), hpresC r hr]⟩
    change evalFluxStream acc poolFull full (kc + kt + kf + 1) s = sOut
    rw [evalFluxStream_add, evalFluxStream_add, evalFluxStream_add]
    have hE1 : evalFluxStream acc poolFull full kc s = sc := by rw [hfullC]; exact hEc
    have hE2 : evalFluxStream acc poolFull full kt sc = st := by rw [hfullT]; exact hEt
    have hE3 : evalFluxStream acc poolFull full kf st = sf := by rw [hfullF]; exact hEf
    rw [hE1, hE2, hE3]
    exact (evalFluxStream_step acc poolFull full sf hnhF hntF (by rw [hpcF', hfullOp]; simp; omega) hwOp).trans hst
  | letShare bound body ihb ihbody =>
    intro varMap env dst poolInit poolFull pre suf s hal hvars hvm hreg hpl hpf hplen hpc hnh hnt hrl hEnv
    simp only [fluxExprAllowed, Bool.and_eq_true] at hal
    simp only [fluxExprVarsIn, Bool.and_eq_true] at hvars
    simp only [fluxExprRegNeed] at hreg; simp only [fluxExprSize] at hpl
    have hPb := compileFluxExprRec_props acc bound varMap dst poolInit hal.1 hvm (by omega)
    have hPbody := compileFluxExprRec_props acc body (dst :: varMap) (dst + 1) (compileFluxExprRec acc varMap dst bound poolInit).2 hal.2
      (fun r hr => match List.mem_cons.mp hr with | Or.inl heq => by omega | Or.inr hr' => by have := hvm r hr'; omega) (by omega)
    let wb := (compileFluxExprRec acc varMap dst bound poolInit).1
    let p1 := (compileFluxExprRec acc varMap dst bound poolInit).2
    let wbody := (compileFluxExprRec acc (dst :: varMap) (dst + 1) body p1).1
    have hp1len : p1.length ≤ poolInit.length + fluxExprSize bound := hPb.2.1
    have hp12 := compileFluxExprRec_pool_mono acc body (dst :: varMap) (dst + 1) p1
    have hpf1 : ∀ idx < p1.length, intListGet poolFull idx = intListGet p1 idx := fun idx hidx => by
      rw [hpf idx (Nat.lt_of_lt_of_le hidx hp12)]; exact hPbody.2.2.1 idx hidx
    let wmov := encodeFluxWord { op := .mov, dst := reg6 dst, ra := reg6 (dst + 1), rb := 0#6, rc := 0#6, exact := (acc == .exact) }
    let full := pre ++ (wb ++ wbody ++ [wmov]) ++ suf
    rcases ihb varMap env dst poolInit poolFull pre (wbody ++ [wmov] ++ suf) s hal.1 hvars.1 hvm (by omega) (by omega)
      hpf1 (Nat.le_trans hp12 hplen) hpc hnh hnt hrl hEnv with
      ⟨kb, sb, hEb, hpcB, hnhB, hntB, hrlB, hoB, hvalB, hpresB⟩
    rcases ihbody (dst :: varMap) (evalFlux acc env bound :: env) (dst + 1) p1 poolFull (pre ++ wb) ([wmov] ++ suf) sb hal.2
      (by simpa [List.length_cons] using hvars.2)
      (fun r hr => match List.mem_cons.mp hr with | Or.inl heq => by omega | Or.inr hr' => by have := hvm r hr'; omega)
      (by omega) (by omega) hpf hplen (by simp [hpcB, wb]) hnhB hntB hrlB
      (fun i hi => by
        cases i with
        | zero => simpa using hvalB
        | succ j =>
          simp only [List.length_cons] at hi
          have hj : j < varMap.length := by omega
          have hrlt := hvm (varMap.getD j 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj)
          simpa using (hpresB _ hrlt).trans (hEnv j hj)) with
      ⟨kbody, sbody, hEbody, hpcBody, hnhBody, hntBody, hrlBody, hoBody, hvalBody, hpresBody⟩
    have hpcBody' : sbody.pc = pre.length + wb.length + wbody.length := by simp [hpcBody, wbody]
    have hfullB : full = pre ++ wb ++ (wbody ++ [wmov] ++ suf) := by simp [full, List.append_assoc]
    have hfullBody : full = (pre ++ wb) ++ wbody ++ ([wmov] ++ suf) := by simp [full, List.append_assoc]
    have hfullMov : full = (pre ++ wb ++ wbody) ++ [wmov] ++ suf := by simp [full, List.append_assoc]
    have hwMov : full.getD sbody.pc 0#32 = wmov := by
      rw [hfullMov]; exact list_getD_singleton (pre ++ wb ++ wbody) suf wmov sbody.pc (by simp [hpcBody']; omega)
    have hdec := decodeFluxWord_encode_nonMacro .mov (reg6 dst) (reg6 (dst + 1)) 0#6 0#6 (acc == .exact) (by decide)
    have hregBody := fluxExprRegNeed_pos body
    let sOut : FluxExecState := { sbody with pc := pre.length + wb.length + wbody.length + 1, regs := intListSet sbody.regs dst (evalFlux acc (evalFlux acc env bound :: env) body) }
    have hst : stepFluxWord acc poolFull wmov sbody = sOut := by
      unfold stepFluxWord; rw [hdec]; dsimp only
      cases acc <;> simp only [reg6_toNat dst (by omega), reg6_toNat (dst + 1) (by omega), beq_self_eq_true, ↓reduceIte, hpcBody', hvalBody, sOut]
    refine ⟨kb + kbody + 1, sOut, ?_, by simp [sOut, compileFluxExprRec, wb, wbody, p1]; omega,
      hnhBody, hntBody, by simp only [sOut]; rw [intListSet_length, hrlBody], hoBody.trans hoB,
      by simp only [sOut]; exact intListGet_set_same _ dst _ (by omega),
      fun r hr => by simp only [sOut]; rw [intListGet_set_ne _ dst r _ (by omega), hpresBody r (by omega), hpresB r hr]⟩
    change evalFluxStream acc poolFull full (kb + kbody + 1) s = _
    rw [evalFluxStream_add, evalFluxStream_add]
    have hE1 : evalFluxStream acc poolFull full kb s = sb := by rw [hfullB]; exact hEb
    have hE2 : evalFluxStream acc poolFull full kbody sb = sbody := by rw [hfullBody]; exact hEbody
    rw [hE1, hE2]
    exact (evalFluxStream_step acc poolFull full sbody hnhBody hntBody (by rw [hpcBody', hfullMov]; simp; omega) hwMov).trans hst

private theorem loadFluxVars_len (env : List Int) (k : Nat) (s : FluxExecState) :
    (loadFluxVarsIntoStateAux env k s).regs.length = s.regs.length ∧
    (loadFluxVarsIntoStateAux env k s).outs = s.outs ∧
    (loadFluxVarsIntoStateAux env k s).pc = s.pc ∧
    (loadFluxVarsIntoStateAux env k s).halted = s.halted ∧
    (loadFluxVarsIntoStateAux env k s).trapped = s.trapped := by
  induction k with
  | zero => simp [loadFluxVarsIntoStateAux]
  | succ k ih => simp [loadFluxVarsIntoStateAux, intListSet_length, ih]

private theorem loadFluxVars_get (env : List Int) (k : Nat) (s : FluxExecState)
    (hl : s.regs.length = 32) (hk : k ≤ 32) :
    ∀ i < k, intListGet (loadFluxVarsIntoStateAux env k s).regs i = env.getD i 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [loadFluxVarsIntoStateAux]
    by_cases heq : i = k
    · subst heq; exact intListGet_set_same _ i _ (by rw [(loadFluxVars_len env i s).1, hl]; omega)
    · rw [intListGet_set_ne _ k i _ (Ne.symm heq)]; exact ih (by omega) i (by omega)

theorem lowerFluxExprImpl_refines (acc : AccuracyClass) (fe : FluxExpr) (env : List Int)
    (words : List (BitVec 32)) (pool junkRegs junkOuts : List Int)
    (h : lowerFluxExprImpl acc fe = some (words, pool))
    (hv : fluxExprVarsIn 8 fe = true)
    (hjr : junkRegs.length = 32) (hjo : junkOuts.length = 16) :
    ∃ steps,
      let s := evalFluxStream acc pool words steps (initFluxExprStateWith junkRegs junkOuts env)
      s.halted = true ∧ s.trapped = false ∧ intListGet s.outs 0 = evalFlux acc env fe := by
  unfold lowerFluxExprImpl at h
  split at h
  · rename_i hcond
    dsimp only at h
    rcases hcomp : compileFluxExprRec acc [0, 1, 2, 3, 4, 5, 6, 7] 8 fe [] with ⟨wb, pool2⟩
    rw [hcomp] at h
    dsimp only at h
    split at h
    · injection h with heq; injection heq with hwEq hpEq
      subst hwEq; subst hpEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      let s0 := initFluxExprStateWith junkRegs junkOuts env
      have hs0 := loadFluxVars_len env 8 { pc := 0, regs := junkRegs, outs := junkOuts, halted := false, trapped := false }
      have hEnv := loadFluxVars_get env 8 { pc := 0, regs := junkRegs, outs := junkOuts, halted := false, trapped := false } hjr (by omega)
      let vm := [0, 1, 2, 3, 4, 5, 6, 7]
      have hwb : (compileFluxExprRec acc vm 8 fe []).1 = wb := by simp [vm, hcomp]
      have hp2 : (compileFluxExprRec acc vm 8 fe []).2 = pool2 := by simp [vm, hcomp]
      let wOut := encodeFluxWord { op := .storeOut, dst := 0#6, ra := 8#6, rb := 0#6, rc := 0#6, exact := (acc == .exact) }
      rcases compileFluxExprRec_sound acc fe vm env 8 [] pool2 [] [wOut] s0 hcond.1.1.1 hv (by decide) (by omega) (by simp; omega)
        (fun idx _ => by rw [hp2]) (by rw [hp2]; exact Nat.le_refl _)
        (by simpa [s0, initFluxExprStateWith] using hs0.2.2.1)
        (by simpa [s0, initFluxExprStateWith] using hs0.2.2.2.1)
        (by simpa [s0, initFluxExprStateWith] using hs0.2.2.2.2)
        (by simpa [s0, initFluxExprStateWith, hjr] using hs0.1)
        (fun i hi => by
          have hvmI : vm.getD i 0 = i := by
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
            | _ + 8 => simp [vm] at hi; omega
          rw [hvmI]; exact hEnv i hi) with
        ⟨k1, s1, hE1, hpc1, hnh1, hnt1, _, ho1, hval1, _⟩
      have hpc1' : s1.pc = wb.length := by simpa [hwb] using hpc1
      let full := wb ++ [wOut]
      have hwO : full.getD s1.pc 0#32 = wOut := by
        rw [hpc1']; simp [full]
      have hdec := decodeFluxWord_encode_nonMacro .storeOut 0#6 8#6 0#6 0#6 (acc == .exact) (by decide)
      let sO := { s1 with pc := wb.length + 1, outs := intListSet s1.outs 0 (evalFlux acc env fe) }
      have hStepO : stepFluxWord acc pool2 wOut s1 = sO := by
        unfold stepFluxWord; rw [hdec]; dsimp only
        simp [hpc1', hval1, sO]
      refine ⟨k1 + 1 + 1, ?_⟩
      change let sf := evalFluxStream acc pool2 full (k1 + 1 + 1) s0; sf.halted = true ∧ sf.trapped = false ∧ intListGet sf.outs 0 = evalFlux acc env fe
      dsimp only
      rw [evalFluxStream_add, evalFluxStream_add]
      have hE1' : evalFluxStream acc pool2 full k1 s0 = s1 := by simpa [full, hwb] using hE1
      have hE2 : evalFluxStream acc pool2 full 1 s1 = sO :=
        (evalFluxStream_step acc pool2 full s1 hnh1 hnt1 (by rw [hpc1']; simp [full]) hwO).trans hStepO
      rw [hE1', hE2]
      have hge : sO.pc ≥ full.length := by simp [sO, full]
      have hnhO : sO.halted = false := hnh1
      have hntO : sO.trapped = false := hnt1
      simp only [evalFluxStream, hnhO, hntO, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hge]
      have hol1 : s1.outs.length = 16 := by rw [ho1]; simpa [s0, initFluxExprStateWith, hjo] using congrArg List.length hs0.2.1
      exact ⟨trivial, trivial, intListGet_set_same _ 0 _ (by omega)⟩
    · cases h
  · cases h

theorem optLowerFluxImpl_refines (tvImpl : CompilerTvImpl) (budget : PgoBudget) (ctx : TvContext)
    (fe : FluxExpr) (env : List Int) (words : List (BitVec 32)) (pool junkRegs junkOuts : List Int)
    (hTv : VerifiedCompilerTV tvImpl)
    (hFacts : envSatisfiesFacts ctx.valueFacts env)
    (h : optLowerFluxImpl tvImpl budget ctx fe = some (words, pool))
    (hv : fluxExprVarsIn 8 (tvImpl.optimizeFlux budget ctx fe).1 = true)
    (hjr : junkRegs.length = 32) (hjo : junkOuts.length = 16) :
    ∃ steps,
      let s := evalFluxStream ctx.accuracy pool words steps (initFluxExprStateWith junkRegs junkOuts env)
      fluxWordsValid ctx.accuracy words pool = true ∧
      s.halted = true ∧ s.trapped = false ∧ intListGet s.outs 0 = evalFlux ctx.accuracy env fe := by
  unfold optLowerFluxImpl at h
  by_cases htvOk : (tvImpl.verifyFlux [] ctx fe (tvImpl.optimizeFlux budget ctx fe).1 (tvImpl.optimizeFlux budget ctx fe).2).1 = true
  · simp only [htvOk, ↓reduceIte] at h
    have hCert := lowerFluxExprImpl_cert ctx.accuracy _ words pool h
    rcases lowerFluxExprImpl_refines ctx.accuracy _ env words pool junkRegs junkOuts h hv hjr hjo with ⟨steps, hh, hnt, hval⟩
    exact ⟨steps, hCert, hh, hnt, hval.trans (hTv.pgoPreservesSem budget ctx fe env hFacts)⟩
  · simp only [htvOk] at h; cases h

theorem sanitizeF32Impl_sound (bits : BitVec 32) :
    (isF32Finite bits = true →
      FtzRel bits (sanitizeF32Impl bits) ∧
      (isF32SubnormalOrZero bits = true → sanitizeF32Impl bits = 0#32)) ∧
    (isF32Finite bits = false → sanitizeF32Impl bits = 0#32) := by
  unfold sanitizeF32Impl
  refine ⟨?_, ?_⟩
  · intro hFin
    simp only [hFin, ↓reduceIte]
    by_cases hSub : isF32SubnormalOrZero bits = true
    · simp only [hSub, ↓reduceIte]
      exact ⟨⟨hFin, by decide, Or.inr ⟨hSub, by decide⟩⟩, fun _ => trivial⟩
    · have hSubF : isF32SubnormalOrZero bits = false := Bool.eq_false_iff.mpr hSub
      simp only [hSubF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hFin, hFin, Or.inl rfl⟩, fun h => absurd h (by simp)⟩
  · intro hInf; simp [hInf]

end Wrela.Proof.LowerRefinementRvsdg
