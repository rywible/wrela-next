import Wrela.Spec.Genesis
import Wrela.Spec.FrontendSema
import Wrela.Spec.Grammar
import Wrela.Spec.CoreSemantics
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.Certifier
import Wrela.Spec.CompilerTV
import Wrela.Spec.LowerRefinement
import Wrela.Impl.Frontend.Lower
import Wrela.Proof.LowerRefinementIsa

/-!
# Stage C Leg 1 Core-Expression & Environment Proofs (`WrelaCore → PhaseIsa`)

Proves the `BitVec 64` / `inI64Range` arithmetic lemmas, single-step `PhaseIsa` lemmas,
structural `CoreTyRel`/`CoreEnvRel` environment & lexical-scope invariants, and the complete
static/dynamic refinement proofs for production `Wrela.Impl.Frontend.Lower.compileCoreExpr`.
-/

namespace Wrela.Proof.LowerRefinementCoreExpr

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.Certifier
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Impl.Frontend.Lower
open Wrela.Proof.LowerRefinementIsa

-- ============================================================================
-- Section 1: `BitVec 64` / `inI64Range` Arithmetic & Single-Step `PhaseIsa`
-- ============================================================================

theorem inI64Range_bounds (n : Int) (h : inI64Range n = true) :
    -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by
  unfold inI64Range i64Min i64Max at h
  simp only [decide_eq_true_eq] at h
  omega

theorem toInt_ofInt64_of_inI64Range (n : Int) (h : inI64Range n = true) :
    (BitVec.ofInt 64 n).toInt = n := by
  have ⟨hlo, hhi⟩ := inI64Range_bounds n h
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem slt_ofInt64 (a b : Int) (ha : inI64Range a = true) (hb : inI64Range b = true) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, toInt_ofInt64_of_inI64Range a ha, toInt_ofInt64_of_inI64Range b hb]

theorem trapFreeDivS64_ofInt (a b : Int)
    (ha : inI64Range a = true) (hb : inI64Range b = true) (hb0 : b ≠ 0)
    (hres : inI64Range (Int.tdiv a b) = true) :
    trapFreeDivS64 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (Int.tdiv a b) := by
  unfold trapFreeDivS64
  have hta := toInt_ofInt64_of_inI64Range a ha
  have htb := toInt_ofInt64_of_inI64Range b hb
  have hbne : (BitVec.ofInt 64 b == 0#64) = false := by
    cases h : (BitVec.ofInt 64 b == 0#64)
    · rfl
    · exfalso
      have heq : BitVec.ofInt 64 b = 0#64 := eq_of_beq h
      have : (BitVec.ofInt 64 b).toInt = (0#64).toInt := congrArg BitVec.toInt heq
      rw [htb] at this; exact hb0 (by simpa using this)
  have hmin : (BitVec.ofInt 64 a == 0x8000000000000000#64 && BitVec.ofInt 64 b == 0xFFFFFFFFFFFFFFFF#64) = false := by
    cases h : (BitVec.ofInt 64 a == 0x8000000000000000#64 && BitVec.ofInt 64 b == 0xFFFFFFFFFFFFFFFF#64)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ha1 : a = -9223372036854775808 := by
        have := congrArg BitVec.toInt h.1; rw [hta] at this; simpa using this
      have hb1 : b = -1 := by
        have := congrArg BitVec.toInt h.2; rw [htb] at this; simpa using this
      rw [ha1, hb1] at hres
      exact absurd hres (by decide)
  rw [hbne, hmin]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, hta, htb, BitVec.toInt_ofInt]

theorem trapFreeRemS64_ofInt (a b : Int)
    (ha : inI64Range a = true) (hb : inI64Range b = true) (hb0 : b ≠ 0)
    (hres : inI64Range (Int.tmod a b) = true) :
    trapFreeRemS64 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (Int.tmod a b) := by
  unfold trapFreeRemS64
  have hta := toInt_ofInt64_of_inI64Range a ha
  have htb := toInt_ofInt64_of_inI64Range b hb
  have hbne : (BitVec.ofInt 64 b == 0#64) = false := by
    cases h : (BitVec.ofInt 64 b == 0#64)
    · rfl
    · exfalso
      have heq : BitVec.ofInt 64 b = 0#64 := eq_of_beq h
      have : (BitVec.ofInt 64 b).toInt = (0#64).toInt := congrArg BitVec.toInt heq
      rw [htb] at this; exact hb0 (by simpa using this)
  by_cases hmin : (BitVec.ofInt 64 a == 0x8000000000000000#64 && BitVec.ofInt 64 b == 0xFFFFFFFFFFFFFFFF#64) = true
  · rw [hbne, hmin]; simp only [Bool.false_or, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hmin
    have ha1 : a = -9223372036854775808 := by
      have := congrArg BitVec.toInt hmin.1; rw [hta] at this; simpa using this
    have hb1 : b = -1 := by
      have := congrArg BitVec.toInt hmin.2; rw [htb] at this; simpa using this
    rw [ha1, hb1]; decide
  · have hmf : (BitVec.ofInt 64 a == 0x8000000000000000#64 && BitVec.ofInt 64 b == 0xFFFFFFFFFFFFFFFF#64) = false := by
      cases h : (BitVec.ofInt 64 a == 0x8000000000000000#64 && BitVec.ofInt 64 b == 0xFFFFFFFFFFFFFFFF#64)
      · rfl
      · exact absurd h hmin
    rw [hbne, hmf]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, hta, htb, toInt_ofInt64_of_inI64Range _ hres]

theorem list_getD_at (pre suf : List (BitVec 32)) (w : BitVec 32) (n : Nat) (hn : n = pre.length) :
    (pre ++ [w] ++ suf).getD n 0#32 = w := by
  subst hn; simp

theorem stepPhaseWord_constI13 (dst : Nat) (imm : BitVec 13) (hdst : dst < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseI .constI13 (reg6 dst) 0#6 imm) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (BitVec.signExtend 32 imm) } := by
  rcases decodePhaseWord_encPhaseI .constI13 (reg6 dst) 0#6 imm with ⟨i, hd, hop, hrd, _, himm⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, himm, reg6_toNat dst hdst]

theorem stepPhaseWord_i32Xori (dst src : Nat) (imm : BitVec 13)
    (hdst : dst < 64) (hsrc : src < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseI .i32Xori (reg6 dst) (reg6 src) imm) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (reg32Get s.regs32 src ^^^ BitVec.signExtend 32 imm) } := by
  rcases decodePhaseWord_encPhaseI .i32Xori (reg6 dst) (reg6 src) imm with ⟨i, hd, hop, hrd, hra, himm⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra, himm, reg6_toNat dst hdst, reg6_toNat src hsrc]

theorem stepPhaseWord_i32CmpiEq (dst src : Nat) (imm : BitVec 13)
    (hdst : dst < 64) (hsrc : src < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseI .i32CmpiEq (reg6 dst) (reg6 src) imm) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (if reg32Get s.regs32 src == BitVec.signExtend 32 imm then 1#32 else 0#32) } := by
  rcases decodePhaseWord_encPhaseI .i32CmpiEq (reg6 dst) (reg6 src) imm with ⟨i, hd, hop, hrd, hra, himm⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra, himm, reg6_toNat dst hdst, reg6_toNat src hsrc]

theorem stepPhaseWord_mov (dst src : Nat) (hdst : dst < 64) (hsrc : src < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .mov (reg6 dst) (reg6 src) 0#6) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (reg32Get s.regs32 src) } := by
  rcases decodePhaseWord_encPhaseR .mov (reg6 dst) (reg6 src) 0#6 0#6 with ⟨i, hd, hop, hrd, hra, _, _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra, reg6_toNat dst hdst, reg6_toNat src hsrc]

theorem stepPhaseWord_convert (dst src : Nat) (hdst : dst < 64) (hsrc : src < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .convert (reg6 dst) (reg6 src) 0#6) s =
      { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst ((reg32Get s.regs32 src).zeroExtend 64) } := by
  rcases decodePhaseWord_encPhaseR .convert (reg6 dst) (reg6 src) 0#6 0#6 with ⟨i, hd, hop, hrd, hra, _, _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra, reg6_toNat dst hdst, reg6_toNat src hsrc]

theorem stepPhaseWord_i32Or (dst ra rb : Nat) (hdst : dst < 64) (hra : ra < 64) (hrb : rb < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .i32Or (reg6 dst) (reg6 ra) (reg6 rb)) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (reg32Get s.regs32 ra ||| reg32Get s.regs32 rb) } := by
  rcases decodePhaseWord_encPhaseR .i32Or (reg6 dst) (reg6 ra) (reg6 rb) 0#6 with ⟨i, hd, hop, hrd, hra', hrb', _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra', hrb', reg6_toNat dst hdst, reg6_toNat ra hra, reg6_toNat rb hrb]

theorem stepPhaseWord_i32Xor (dst ra rb : Nat) (hdst : dst < 64) (hra : ra < 64) (hrb : rb < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .i32Xor (reg6 dst) (reg6 ra) (reg6 rb)) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (reg32Get s.regs32 ra ^^^ reg32Get s.regs32 rb) } := by
  rcases decodePhaseWord_encPhaseR .i32Xor (reg6 dst) (reg6 ra) (reg6 rb) 0#6 with ⟨i, hd, hop, hrd, hra', hrb', _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra', hrb', reg6_toNat dst hdst, reg6_toNat ra hra, reg6_toNat rb hrb]

theorem stepPhaseWord_i64Cmp (dst ra rb : Nat) (hdst : dst < 64) (hra : ra < 64) (hrb : rb < 64) (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .i64Cmp (reg6 dst) (reg6 ra) (reg6 rb)) s =
      { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 dst (if BitVec.slt (reg64Get s.regs64 ra) (reg64Get s.regs64 rb) then 1#32 else 0#32) } := by
  rcases decodePhaseWord_encPhaseR .i64Cmp (reg6 dst) (reg6 ra) (reg6 rb) 0#6 with ⟨i, hd, hop, hrd, hra', hrb', _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra', hrb', reg6_toNat dst hdst, reg6_toNat ra hra, reg6_toNat rb hrb]

theorem stepPhaseWord_i64Bin (op : PhaseOp) (dst ra rb : Nat)
    (hdst : dst < 64) (hra : ra < 64) (hrb : rb < 64) (s : PhaseExecState) :
    let w := encPhaseR op (reg6 dst) (reg6 ra) (reg6 rb)
    let va := reg64Get s.regs64 ra
    let vb := reg64Get s.regs64 rb
    (op = .i64Add  → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va + vb) }) ∧
    (op = .i64Sub  → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va - vb) }) ∧
    (op = .i64Mul  → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va * vb) }) ∧
    (op = .i64DivS → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (trapFreeDivS64 va vb) }) ∧
    (op = .i64RemS → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (trapFreeRemS64 va vb) }) ∧
    (op = .i64And  → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va &&& vb) }) ∧
    (op = .i64Or   → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va ||| vb) }) ∧
    (op = .i64Xor  → stepPhaseWord w s = { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 dst (va ^^^ vb) }) := by
  intro w va vb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro rfl
    rcases decodePhaseWord_encPhaseR _ (reg6 dst) (reg6 ra) (reg6 rb) 0#6 with ⟨i, hd, hop, hrd, hra', hrb', _⟩
    unfold stepPhaseWord; rw [hd]; dsimp only
    simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, hra', hrb',
      reg6_toNat dst hdst, reg6_toNat ra hra, reg6_toNat rb hrb, va, vb]

theorem stepPhaseWord_loop (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .loop 0#6 0#6 0#6) s = { s with pc := s.pc + 1 } := by
  rcases decodePhaseWord_encPhaseR .loop 0#6 0#6 0#6 0#6 with ⟨i, hd, hop, _, _, _, _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore]

theorem stepPhaseWord_endOp (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .endOp 0#6 0#6 0#6) s = { s with pc := s.pc + 1 } := by
  rcases decodePhaseWord_encPhaseR .endOp 0#6 0#6 0#6 0#6 with ⟨i, hd, hop, _, _, _, _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore]

theorem stepPhaseWord_retOp (s : PhaseExecState) :
    stepPhaseWord (encPhaseR .retOp 0#6 0#6 0#6) s = { s with halted := true } := by
  rcases decodePhaseWord_encPhaseR .retOp 0#6 0#6 0#6 0#6 with ⟨i, hd, hop, _, _, _, _⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore]

theorem stepPhaseWord_elseOp (rel : Nat) (hrel : rel < 2 ^ 25) (s : PhaseExecState) :
    stepPhaseWord (encPhaseElse (BitVec.ofNat 25 rel)) s = { s with pc := s.pc + rel + 1 } := by
  rcases decodePhaseWord_encPhaseElse (BitVec.ofNat 25 rel) with ⟨i, hd, hop, hrelEq⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrelEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrel]

theorem stepPhaseWord_ifOp (rd : Nat) (rel : Nat) (hrd : rd < 64) (hrel : rel < 2 ^ 19) (s : PhaseExecState) :
    stepPhaseWord (encPhaseIf (reg6 rd) (BitVec.ofNat 19 rel)) s =
      { s with pc := if reg32Get s.regs32 rd != 0#32 then s.pc + 1 else s.pc + rel + 1 } := by
  rcases decodePhaseWord_encPhaseIf (reg6 rd) (BitVec.ofNat 19 rel) with ⟨i, hd, hop, hrdEq, hrelEq⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrdEq, hrelEq, reg6_toNat rd hrd,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrel]

theorem stepPhaseWord_brNeg (backOff : Nat) (hpos : 1 ≤ backOff) (hle : backOff ≤ 4096)
    (s : PhaseExecState) (hpc : backOff ≤ s.pc) :
    stepPhaseWord (encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int)))) s =
      { s with pc := s.pc - backOff } := by
  rcases decodePhaseWord_encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int))) with ⟨i, hd, hop, _, himm⟩
  unfold stepPhaseWord; rw [hd]; dsimp only
  simp only [hop, phaseInstStoreAllowed, PhaseOp.isStore, himm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [signExtend32_ofInt13_neg backOff hpos hle]
  have hge : (s.pc : Int) + -(backOff : Int) ≥ 0 := by omega
  have hto : ((s.pc : Int) + -(backOff : Int)).toNat = s.pc - backOff := by omega
  simp [hge, hto]

-- ============================================================================
-- Section 2: Structural Type/Value Environment Relations & Scope Invariants
-- ============================================================================

def CoreTyRel (nextReg : Nat) : CoreRegEnv → CoreTyEnv → Prop
  | [], [] => True
  | (nmR, tyR, r) :: restR, (nmT, tyT) :: restT =>
    nmR = nmT ∧ tyR = tyT ∧ (tyR = .tyI64 ∨ tyR = .tyBool) ∧ r < nextReg ∧
    (∀ entry ∈ restR, entry.2.2 ≠ r) ∧
    CoreTyRel nextReg restR restT
  | [], _ :: _ | _ :: _, [] => False

def CoreValInReg (s : PhaseExecState) (r : Nat) : CoreVal → Prop
  | .vInt k  => reg64Get s.regs64 r = BitVec.ofInt 64 k
  | .vBool b => reg32Get s.regs32 r = (if b then 1#32 else 0#32)
  | .vF32 _  => False

def CoreEnvRel (nextReg : Nat) : CoreEnv → CoreRegEnv → PhaseExecState → Prop
  | [], [], _ => True
  | (nmE, v) :: restE, (nmR, tyR, r) :: restR, s =>
    nmE = nmR ∧ typeOfVal v = tyR ∧ valWellFormed v = true ∧
    (tyR = .tyI64 ∨ tyR = .tyBool) ∧ r < nextReg ∧
    (∀ entry ∈ restR, entry.2.2 ≠ r) ∧
    CoreValInReg s r v ∧
    CoreEnvRel nextReg restE restR s
  | [], _ :: _, _ | _ :: _, [], _ => False

theorem coreTyRel_mono {n1 n2 : Nat} {renv : CoreRegEnv} {tenv : CoreTyEnv}
    (hle : n1 ≤ n2) (h : CoreTyRel n1 renv tenv) : CoreTyRel n2 renv tenv := by
  induction renv generalizing tenv with
  | nil => cases tenv <;> exact h
  | cons hd tl ih =>
    cases tenv with
    | nil => exact h
    | cons hdT tlT =>
      rcases hd with ⟨nmR, tyR, r⟩; rcases hdT with ⟨nmT, tyT⟩
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, by omega, h5, ih h6⟩

theorem coreTyRel_lookup {n : Nat} {renv : CoreRegEnv} {tenv : CoreTyEnv} (nm : String)
    (h : CoreTyRel n renv tenv) :
    match tyEnvLookup tenv nm with
    | none => coreRegLookup renv nm = none
    | some ty => ∃ r, r < n ∧ (ty = .tyI64 ∨ ty = .tyBool) ∧ coreRegLookup renv nm = some (ty, r) := by
  induction renv generalizing tenv with
  | nil =>
    cases tenv with
    | nil => simp [tyEnvLookup, coreRegLookup]
    | cons _ _ => exact False.elim h
  | cons hd tl ih =>
    cases tenv with
    | nil => exact False.elim h
    | cons hdT tlT =>
      rcases hd with ⟨nmR, tyR, r⟩; rcases hdT with ⟨nmT, tyT⟩
      rcases h with ⟨rfl, rfl, hty, hr, _, htl⟩
      simp only [tyEnvLookup, coreRegLookup]
      cases h1 : (nmR == nm) with
      | true => simp only [↓reduceIte]; exact ⟨r, hr, hty, rfl⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih htl

theorem coreTyRel_regs_lt {n : Nat} {renv : CoreRegEnv} {tenv : CoreTyEnv}
    (h : CoreTyRel n renv tenv) : ∀ entry ∈ renv, entry.2.2 < n := by
  induction renv generalizing tenv with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    cases tenv with
    | nil => exact False.elim h
    | cons hdT tlT =>
      rcases hd with ⟨nmR, tyR, r⟩; rcases hdT with ⟨nmT, tyT⟩
      rcases h with ⟨_, _, _, hr, _, htl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hr
      · exact ih htl e he'

theorem coreEnvRel_len {n : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s : PhaseExecState}
    (h : CoreEnvRel n env renv s) : env.length = renv.length := by
  induction env generalizing renv with
  | nil => cases renv with | nil => rfl | cons _ _ => exact False.elim h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨_, _⟩; rcases hdR with ⟨_, _, _⟩
      simp [ih h.2.2.2.2.2.2.2]

theorem coreEnvRel_regs_lt {n : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s : PhaseExecState}
    (h : CoreEnvRel n env renv s) : ∀ entry ∈ renv, entry.2.2 < n := by
  induction env generalizing renv with
  | nil => cases renv with | nil => intro _ he; cases he | cons _ _ => exact False.elim h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨_, _⟩; rcases hdR with ⟨_, _, _⟩
      rcases h with ⟨_, _, _, _, hr, _, _, htl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hr
      · exact ih htl e he'

theorem coreEnvRel_mono_reg {n1 n2 : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s : PhaseExecState}
    (hle : n1 ≤ n2) (h : CoreEnvRel n1 env renv s) : CoreEnvRel n2 env renv s := by
  induction env generalizing renv with
  | nil => cases renv <;> exact h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨_, _⟩; rcases hdR with ⟨_, _, _⟩
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, h4, by omega, h6, h7, ih h8⟩

theorem coreEnvRel_pres {n : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s1 s2 : PhaseExecState}
    (h : CoreEnvRel n env renv s1)
    (h32 : ∀ r, r < n → reg32Get s2.regs32 r = reg32Get s1.regs32 r)
    (h64 : ∀ r, r < n → reg64Get s2.regs64 r = reg64Get s1.regs64 r) :
    CoreEnvRel n env renv s2 := by
  induction env generalizing renv with
  | nil => cases renv <;> exact h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨nmE, v⟩; rcases hdR with ⟨nmR, tyR, r⟩
      rcases h with ⟨h1, h2, h3, h4, hr, h6, hv, htl⟩
      refine ⟨h1, h2, h3, h4, hr, h6, ?_, ih htl⟩
      cases v with
      | vInt k => simp only [CoreValInReg] at hv ⊢; rw [h64 r hr]; exact hv
      | vBool b => simp only [CoreValInReg] at hv ⊢; rw [h32 r hr]; exact hv
      | vF32 _ => exact hv

theorem coreEnvRel_lookup {n : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s : PhaseExecState}
    (nm : String) (h : CoreEnvRel n env renv s) :
    match envLookup env nm, coreRegLookup renv nm with
    | none, none => True
    | some v, some (ty, r) =>
      typeOfVal v = ty ∧ valWellFormed v = true ∧ (ty = .tyI64 ∨ ty = .tyBool) ∧ r < n ∧
      match v with
      | .vInt k  => reg64Get s.regs64 r = BitVec.ofInt 64 k
      | .vBool b => reg32Get s.regs32 r = (if b then 1#32 else 0#32)
      | .vF32 _  => False
    | none, some _ | some _, none => False := by
  induction env generalizing renv with
  | nil =>
    cases renv with
    | nil => simp [envLookup, coreRegLookup]
    | cons _ _ => exact False.elim h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨nmE, v⟩; rcases hdR with ⟨nmR, tyR, r⟩
      rcases h with ⟨rfl, hty, hwf, htyOk, hr, _, hv, htl⟩
      simp only [envLookup, coreRegLookup]
      cases h1 : (nmE == nm) with
      | true => simp only [↓reduceIte]; exact ⟨hty, hwf, htyOk, hr, hv⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih htl

theorem coreEnvRel_bind {n : Nat} {env : CoreEnv} {renv : CoreRegEnv} {s : PhaseExecState}
    (nm : String) (v : CoreVal) (ty : CoreTy)
    (h : CoreEnvRel n env renv s)
    (hty : typeOfVal v = ty) (hwf : valWellFormed v = true) (htyOk : ty = .tyI64 ∨ ty = .tyBool)
    (hv : CoreValInReg s n v) :
    CoreEnvRel (n + 1) (envBind env nm v) ((nm, ty, n) :: renv) s := by
  refine ⟨rfl, hty, hwf, htyOk, by omega, ?_, hv, coreEnvRel_mono_reg (by omega) h⟩
  intro entry hmem
  have hlt := coreEnvRel_regs_lt h entry hmem
  omega

theorem coreEnvRel_update {n : Nat} {env env' : CoreEnv} {renv : CoreRegEnv} {s1 s2 : PhaseExecState}
    (nm : String) (newV : CoreVal) (ty : CoreTy) (targetReg : Nat)
    (h : CoreEnvRel n env renv s1)
    (hlook : coreRegLookup renv nm = some (ty, targetReg))
    (hupd : envUpdate env nm newV = some env')
    (hty : typeOfVal newV = ty) (hwf : valWellFormed newV = true)
    (hnew : CoreValInReg s2 targetReg newV)
    (hother32 : ∀ r, r < n → r ≠ targetReg → reg32Get s2.regs32 r = reg32Get s1.regs32 r)
    (hother64 : ∀ r, r < n → r ≠ targetReg → reg64Get s2.regs64 r = reg64Get s1.regs64 r) :
    CoreEnvRel n env' renv s2 := by
  induction env generalizing renv env' with
  | nil => cases renv with | nil => simp [envUpdate] at hupd | cons _ _ => exact False.elim h
  | cons hd tl ih =>
    cases renv with
    | nil => exact False.elim h
    | cons hdR tlR =>
      rcases hd with ⟨nmE, vE⟩; rcases hdR with ⟨nmR, tyR, r⟩
      rcases h with ⟨rfl, htyE, hwfE, htyOk, hr, huniq, hvE, htl⟩
      simp only [coreRegLookup] at hlook
      simp only [envUpdate] at hupd
      cases h1 : (nmE == nm) with
      | true =>
        simp only [h1, ↓reduceIte] at hlook hupd
        injection hlook with heqPair; injection heqPair with htyEq hrEq
        subst htyEq; subst hrEq
        injection hupd with hEnvEq; subst hEnvEq
        refine ⟨rfl, hty, hwf, htyOk, hr, huniq, hnew, ?_⟩
        have htlPres : ∀ (e : CoreEnv) (re : CoreRegEnv),
            CoreEnvRel n e re s1 → (∀ x ∈ re, x.2.2 ≠ r) → CoreEnvRel n e re s2 := by
          intro e
          induction e with
          | nil => intro re hre _; cases re <;> exact hre
          | cons eh et ihe =>
            intro re hre hneAll
            cases re with
            | nil => exact False.elim hre
            | cons rh rt =>
              rcases eh with ⟨_, vh⟩; rcases rh with ⟨_, _, rr⟩
              rcases hre with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
              have hrrNe : rr ≠ r := hneAll _ (List.mem_cons_self ..)
              refine ⟨a1, a2, a3, a4, a5, a6, ?_, ihe rt a8 (fun x hx => hneAll x (List.mem_cons_of_mem _ hx))⟩
              cases vh with
              | vInt k => simp only [CoreValInReg] at a7 ⊢; rw [hother64 rr a5 hrrNe]; exact a7
              | vBool b => simp only [CoreValInReg] at a7 ⊢; rw [hother32 rr a5 hrrNe]; exact a7
              | vF32 _ => exact a7
        exact htlPres tl tlR htl huniq
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlook hupd
        cases hrest : envUpdate tl nm newV with
        | none => rw [hrest] at hupd; cases hupd
        | some tl' =>
          rw [hrest] at hupd; injection hupd with hEnvEq; subst hEnvEq
          have hmem : ∀ (re : CoreRegEnv), coreRegLookup re nm = some (ty, targetReg) →
              ∃ e ∈ re, e.2.2 = targetReg := by
            intro re
            induction re with
            | nil => intro h0; cases h0
            | cons rh rt ihr =>
              rcases rh with ⟨rk, rty, rr⟩
              simp only [coreRegLookup]
              split
              · intro h0; injection h0 with hp; injection hp with _ hrr; subst hrr
                exact ⟨(rk, rty, rr), List.mem_cons_self .., rfl⟩
              · intro h0; rcases ihr h0 with ⟨e, he, herr⟩
                exact ⟨e, List.mem_cons_of_mem _ he, herr⟩
          rcases hmem tlR hlook with ⟨e, he, herr⟩
          have hrNe : r ≠ targetReg := by have := huniq e he; omega
          refine ⟨rfl, htyE, hwfE, htyOk, hr, huniq, ?_, ih htl hlook hrest⟩
          cases vE with
          | vInt k => simp only [CoreValInReg] at hvE ⊢; rw [hother64 r hr hrNe]; exact hvE
          | vBool b => simp only [CoreValInReg] at hvE ⊢; rw [hother32 r hr hrNe]; exact hvE
          | vF32 _ => exact hvE

theorem coreEnvRel_drop {n n' : Nat} {env' : CoreEnv} {innerR renv : CoreRegEnv} {s : PhaseExecState}
    (h : CoreEnvRel n' env' (innerR ++ renv) s)
    (hrLt : ∀ e ∈ renv, e.2.2 < n) :
    CoreEnvRel n (restoreScope renv.length env') renv s := by
  have hlen := coreEnvRel_len h
  simp only [List.length_append] at hlen
  unfold restoreScope
  have hsub : env'.length - renv.length = innerR.length := by omega
  rw [hsub]
  clear hlen hsub
  induction innerR generalizing env' with
  | nil =>
    simp only [List.length_nil, List.drop_zero, List.nil_append] at h ⊢
    have hTight : ∀ (e : CoreEnv) (re : CoreRegEnv),
        CoreEnvRel n' e re s → (∀ x ∈ re, x.2.2 < n) → CoreEnvRel n e re s := by
      intro e
      induction e with
      | nil => intro re hre _; cases re <;> exact hre
      | cons eh et ihe =>
        intro re hre hltAll
        cases re with
        | nil => exact False.elim hre
        | cons rh rt =>
          rcases eh with ⟨_, _⟩; rcases rh with ⟨_, _, _⟩
          rcases hre with ⟨a1, a2, a3, a4, _, a6, a7, a8⟩
          exact ⟨a1, a2, a3, a4, hltAll _ (List.mem_cons_self ..), a6, a7,
            ihe rt a8 (fun x hx => hltAll x (List.mem_cons_of_mem _ hx))⟩
    exact hTight env' renv h hrLt
  | cons hd tl ih =>
    cases env' with
    | nil => exact False.elim h
    | cons _ tlE =>
      simp only [List.length_cons, List.drop_succ_cons]
      exact ih h.2.2.2.2.2.2.2

theorem loadCoreArgs_len (idx : Nat) (args : List CoreVal) (s : PhaseExecState) :
    (loadCoreArgsIntoState idx args s).pc = s.pc ∧
    (loadCoreArgsIntoState idx args s).halted = s.halted ∧
    (loadCoreArgsIntoState idx args s).trapped = s.trapped ∧
    (loadCoreArgsIntoState idx args s).regs32.length = s.regs32.length ∧
    (loadCoreArgsIntoState idx args s).regs64.length = s.regs64.length := by
  induction args generalizing idx s with
  | nil => simp [loadCoreArgsIntoState]
  | cons v vs ih =>
    unfold loadCoreArgsIntoState
    split
    · cases v with
      | vInt n =>
        have h := ih (idx + 1) { s with regs64 := reg64Set s.regs64 idx (BitVec.ofInt 64 n) }
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (reg64Set_length _ _ _)⟩
      | vBool b =>
        have h := ih (idx + 1) { s with regs32 := reg32Set s.regs32 idx (if b then 1#32 else 0#32) }
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (reg32Set_length _ _ _), h.2.2.2.2⟩
      | vF32 raw =>
        have h := ih (idx + 1) { s with regs32 := reg32Set s.regs32 idx raw.toBitVec }
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (reg32Set_length _ _ _), h.2.2.2.2⟩
    · simp

theorem loadCoreArgs_pres_lt (idx : Nat) (args : List CoreVal) (s : PhaseExecState) :
    ∀ r < idx,
      reg32Get (loadCoreArgsIntoState idx args s).regs32 r = reg32Get s.regs32 r ∧
      reg64Get (loadCoreArgsIntoState idx args s).regs64 r = reg64Get s.regs64 r := by
  induction args generalizing idx s with
  | nil => intro r _; simp [loadCoreArgsIntoState]
  | cons v vs ih =>
    intro r hr
    unfold loadCoreArgsIntoState
    split
    · cases v with
      | vInt n =>
        have h1 := ih (idx + 1) { s with regs64 := reg64Set s.regs64 idx (BitVec.ofInt 64 n) } r (by omega)
        exact ⟨h1.1, h1.2.trans (reg64Get_set_ne _ idx r _ (by omega))⟩
      | vBool b =>
        have h1 := ih (idx + 1) { s with regs32 := reg32Set s.regs32 idx (if b then 1#32 else 0#32) } r (by omega)
        exact ⟨h1.1.trans (reg32Get_set_ne _ idx r _ (by omega)), h1.2⟩
      | vF32 raw =>
        have h1 := ih (idx + 1) { s with regs32 := reg32Set s.regs32 idx raw.toBitVec } r (by omega)
        exact ⟨h1.1.trans (reg32Get_set_ne _ idx r _ (by omega)), h1.2⟩
    · exact ⟨rfl, rfl⟩

theorem initCoreRegEnv_regs_ge (idx : Nat) (ps : List CoreParam) :
    ∀ e ∈ initCoreRegEnv idx ps, idx ≤ e.2.2 ∧ e.2.2 < idx + ps.length := by
  induction ps generalizing idx with
  | nil => intro e he; cases he
  | cons p ps ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · simp
    · have ⟨h1, h2⟩ := ih (idx + 1) e he'
      simp; omega

theorem coreTyRel_init (idx : Nat) (ps : List CoreParam)
    (hpt : ps.all (fun p => p.ty == .tyI64 || p.ty == .tyBool) = true) :
    CoreTyRel (idx + ps.length) (initCoreRegEnv idx ps) (ps.map (fun p => (p.name, p.ty))) := by
  induction ps generalizing idx with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpt
    simp only [initCoreRegEnv, List.map_cons, List.length_cons]
    refine ⟨rfl, rfl, hpt.1, by omega, ?_, ?_⟩
    · intro e he
      have ⟨hge, _⟩ := initCoreRegEnv_regs_ge (idx + 1) ps e he
      omega
    · have hrec := ih (idx + 1) hpt.2
      exact coreTyRel_mono (by omega) hrec

theorem coreEnvRel_init (idx : Nat) (ps : List CoreParam) (args : List CoreVal)
    (env : CoreEnv) (s : PhaseExecState)
    (hbind : bindCoreParams ps args = some env)
    (hpt : ps.all (fun p => p.ty == .tyI64 || p.ty == .tyBool) = true)
    (hcap : idx + ps.length ≤ 64)
    (hl32 : s.regs32.length = 64) (hl64 : s.regs64.length = 64) :
    CoreEnvRel (idx + ps.length) env (initCoreRegEnv idx ps) (loadCoreArgsIntoState idx args s) := by
  induction ps generalizing idx args env s with
  | nil =>
    cases args with
    | nil => simp [bindCoreParams] at hbind; subst hbind; trivial
    | cons _ _ => simp [bindCoreParams] at hbind
  | cons p ps ih =>
    cases args with
    | nil => simp [bindCoreParams] at hbind
    | cons v vs =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpt
      simp only [bindCoreParams] at hbind
      split at hbind
      · rename_i htv
        simp only [Bool.and_eq_true, beq_iff_eq] at htv
        cases hrest : bindCoreParams ps vs with
        | none => rw [hrest] at hbind; cases hbind
        | some restEnv =>
          rw [hrest] at hbind; injection hbind with hEnvEq; subst hEnvEq
          simp only [List.length_cons] at hcap ⊢
          simp only [initCoreRegEnv, loadCoreArgsIntoState, show idx < 64 by omega, ↓reduceIte]
          have huniq : ∀ e ∈ initCoreRegEnv (idx + 1) ps, e.2.2 ≠ idx := fun e he => by
            have ⟨hge, _⟩ := initCoreRegEnv_regs_ge (idx + 1) ps e he; omega
          cases v with
          | vInt n =>
            let s1 := { s with regs64 := reg64Set s.regs64 idx (BitVec.ofInt 64 n) }
            have hrec := ih (idx + 1) vs restEnv s1 hrest hpt.2 (by omega) hl32 (by simp [s1, reg64Set_length, hl64])
            refine ⟨rfl, htv.1, htv.2, hpt.1, by omega, huniq, ?_, coreEnvRel_mono_reg (by omega) hrec⟩
            simp only [CoreValInReg]
            rw [(loadCoreArgs_pres_lt (idx + 1) vs s1 idx (by omega)).2]
            exact reg64Get_set_same _ idx _ (by omega)
          | vBool b =>
            let s1 := { s with regs32 := reg32Set s.regs32 idx (if b then 1#32 else 0#32) }
            have hrec := ih (idx + 1) vs restEnv s1 hrest hpt.2 (by omega) (by simp [s1, reg32Set_length, hl32]) hl64
            refine ⟨rfl, htv.1, htv.2, hpt.1, by omega, huniq, ?_, coreEnvRel_mono_reg (by omega) hrec⟩
            simp only [CoreValInReg]
            rw [(loadCoreArgs_pres_lt (idx + 1) vs s1 idx (by omega)).1]
            exact reg32Get_set_same _ idx _ (by omega)
          | vF32 raw =>
            simp only [typeOfVal] at htv
            rcases hpt.1 with hp1 | hp2
            · rw [hp1] at htv; cases htv.1
            · rw [hp2] at htv; cases htv.1
      · cases hbind

theorem lookupCoreFn_of_mem_noDup (prog : WrelaCore) (fn : CoreFnDecl)
    (hnd : noDupStrings (prog.fns.map (·.name)) = true) (hmem : fn ∈ prog.fns) :
    lookupCoreFn prog fn.name = some fn := by
  unfold lookupCoreFn
  have hgo : ∀ (fns : List CoreFnDecl),
      noDupStrings (fns.map (·.name)) = true → fn ∈ fns → lookupCoreFn.go fn.name fns = some fn := by
    intro fns
    induction fns with
    | nil => intro _ hm; cases hm
    | cons f rest ih =>
      intro hndF hm
      simp only [List.map_cons, noDupStrings, Bool.and_eq_true, Bool.not_eq_true'] at hndF
      have hdef : lookupCoreFn.go fn.name (f :: rest) =
          if f.name == fn.name then some f else lookupCoreFn.go fn.name rest := rfl
      rw [hdef]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · have hne : (f.name == fn.name) = false := by
          cases heq : (f.name == fn.name)
          · rfl
          · exfalso
            have hnm : f.name = fn.name := eq_of_beq heq
            have hIn : fn.name ∈ rest.map (·.name) := List.mem_map.mpr ⟨fn, hm', rfl⟩
            have hCont : (rest.map (·.name)).contains f.name = true := by
              rw [hnm]; exact List.contains_iff_mem.mpr hIn
            rw [hCont] at hndF; cases hndF.1
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hndF.2 hm'
  exact hgo prog.fns hnd hmem

-- ============================================================================
-- Section 3: `compileCoreExpr` Static Properties, Acceptance, & Refinement
-- ============================================================================

theorem coreExprRegNeed_pos : ∀ (e : CoreExpr), 1 ≤ coreExprRegNeed e
  | .litInt _ => by simp [coreExprRegNeed]
  | .litBool _ => by simp [coreExprRegNeed]
  | .var _ => by simp [coreExprRegNeed]
  | .unOp _ _ => by simp [coreExprRegNeed]; omega
  | .binOp op l r => by
    have hl := coreExprRegNeed_pos l
    have hr := coreExprRegNeed_pos r
    cases op <;> simp only [coreExprRegNeed] <;> omega
  | .call _ _ => by simp [coreExprRegNeed]

theorem coreExprSize_pos : ∀ (e : CoreExpr), 1 ≤ coreExprSize e
  | .litInt _ | .litBool _ | .var _ => by simp [coreExprSize]
  | .unOp _ _ => by simp [coreExprSize]
  | .binOp _ _ _ => by simp [coreExprSize]; omega
  | .call _ _ => by simp [coreExprSize]

theorem compileCoreExpr_props (e : CoreExpr) :
    ∀ (renv : CoreRegEnv) (dst : Nat) (ty : CoreTy) (ws : List (BitVec 32)),
      compileCoreExpr renv dst e = some (ty, ws) →
      coreExprSize e ≤ 48 →
      (ty = .tyI64 ∨ ty = .tyBool) ∧ 1 ≤ ws.length ∧ ws.length ≤ 24 * coreExprSize e ∧ PhaseSegCert ws := by
  match e with
  | .litInt n =>
    intro renv dst ty ws h _
    simp only [compileCoreExpr] at h
    split at h
    · injection h with hp; injection hp with h1 h2; subst h1; subst h2
      refine ⟨Or.inl rfl, by simp [emitConst64], by simp [coreExprSize, emitConst64], phaseSegCert_emitConst64 dst (dst + 1) (dst + 2) _⟩
    · cases h
  | .litBool b =>
    intro renv dst ty ws h _
    simp only [compileCoreExpr] at h
    injection h with hp; injection hp with h1 h2; subst h1; subst h2
    refine ⟨Or.inr rfl, by simp, by simp [coreExprSize],
      phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 _ rfl (by decide)⟩
  | .var nm =>
    intro renv dst ty ws h _
    simp only [compileCoreExpr] at h
    cases hl : coreRegLookup renv nm with
    | none => rw [hl] at h; cases h
    | some p =>
      rcases p with ⟨pt, r⟩; rw [hl] at h
      cases pt with
      | tyI64 =>
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        exact ⟨Or.inl rfl, by simp, by simp [coreExprSize],
          phaseSegCert_encPhaseR .i64Or (reg6 dst) (reg6 r) (reg6 r) rfl (by decide)⟩
      | tyBool =>
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        exact ⟨Or.inr rfl, by simp, by simp [coreExprSize],
          phaseSegCert_encPhaseR .mov (reg6 dst) (reg6 r) 0#6 rfl (by decide)⟩
      | tyF32 => cases h
  | .unOp op a =>
    intro renv dst ty ws h hsz
    simp only [coreExprSize] at hsz ⊢
    simp only [compileCoreExpr] at h
    cases op with
    | neg =>
      cases ha : compileCoreExpr renv dst a with
      | none => rw [ha] at h; cases h
      | some p =>
        rcases p with ⟨ta, wa⟩; rw [ha] at h
        cases ta with
        | tyI64 =>
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          have ⟨_, hpos, hlen, hcert⟩ := compileCoreExpr_props a renv dst .tyI64 wa ha (by omega)
          refine ⟨Or.inl rfl, by simp, by simp; omega, ?_⟩
          have hc1 := phaseSegCert_encPhaseI .constI13 (reg6 (dst + 1)) 0#6 0#13 rfl (by decide)
          have hc2 := phaseSegCert_encPhaseR .convert (reg6 (dst + 1)) (reg6 (dst + 1)) 0#6 rfl (by decide)
          have hc3 := phaseSegCert_encPhaseR .i64Sub (reg6 dst) (reg6 (dst + 1)) (reg6 dst) rfl (by decide)
          exact phaseSegCert_append hcert (by simpa [List.append_assoc] using phaseSegCert_append hc1 (phaseSegCert_append hc2 hc3))
        | tyBool | tyF32 => cases h
    | not =>
      cases ha : compileCoreExpr renv dst a with
      | none => rw [ha] at h; cases h
      | some p =>
        rcases p with ⟨ta, wa⟩; rw [ha] at h
        cases ta with
        | tyBool =>
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          have ⟨_, hpos, hlen, hcert⟩ := compileCoreExpr_props a renv dst .tyBool wa ha (by omega)
          refine ⟨Or.inr rfl, by simp, by simp; omega, ?_⟩
          exact phaseSegCert_append hcert (phaseSegCert_encPhaseI .i32Xori (reg6 dst) (reg6 dst) 1#13 rfl (by decide))
        | tyI64 | tyF32 => cases h
  | .binOp op l r =>
    intro renv dst ty ws h hsz
    simp only [coreExprSize] at hsz ⊢
    simp only [compileCoreExpr] at h
    cases op with
    | and =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyBool =>
          cases hr : compileCoreExpr renv dst r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyBool =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyBool wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv dst .tyBool wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega, ?_⟩
              have hIf := phaseSegCert_ifElse (rd := reg6 dst) hcr
                (phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 0#13 rfl (by decide)) (by omega) (by simp)
              simpa [List.append_assoc] using phaseSegCert_append hcl hIf
            | tyI64 | tyF32 => cases h
        | tyI64 | tyF32 => cases h
    | or =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyBool =>
          cases hr : compileCoreExpr renv dst r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyBool =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyBool wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv dst .tyBool wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega, ?_⟩
              have hIf := phaseSegCert_ifElse (rd := reg6 dst)
                (phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 1#13 rfl (by decide)) hcr (by simp) (by omega)
              simpa [List.append_assoc] using phaseSegCert_append hcl hIf
            | tyI64 | tyF32 => cases h
        | tyI64 | tyF32 => cases h
    | implies =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyBool =>
          cases hr : compileCoreExpr renv dst r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyBool =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyBool wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv dst .tyBool wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega, ?_⟩
              have hIf := phaseSegCert_ifElse (rd := reg6 dst) hcr
                (phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 1#13 rfl (by decide)) (by omega) (by simp)
              simpa [List.append_assoc] using phaseSegCert_append hcl hIf
            | tyI64 | tyF32 => cases h
        | tyI64 | tyF32 => cases h
    | add | sub | mul | div | rem | bitAnd | bitOr | bitXor =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyI64 =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyI64 =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyI64 wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyI64 wr hr (by omega)
              refine ⟨Or.inl rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (phaseSegCert_encPhaseR _ (reg6 dst) (reg6 dst) (reg6 (dst + 1)) rfl (by decide))⟩
            | tyBool | tyF32 => cases h
        | tyBool | tyF32 => cases h
    | lt | gt =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyI64 =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyI64 =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyI64 wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyI64 wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide))⟩
            | tyBool | tyF32 => cases h
        | tyBool | tyF32 => cases h
    | le | ge =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyI64 =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyI64 =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyI64 wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyI64 wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (by simpa [List.append_assoc] using (phaseSegCert_append (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide)) (phaseSegCert_encPhaseI .i32Xori _ _ 1#13 rfl (by decide))))⟩
            | tyBool | tyF32 => cases h
        | tyBool | tyF32 => cases h
    | eq =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyI64 =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyI64 =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyI64 wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyI64 wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (by simpa [List.append_assoc] using (phaseSegCert_append (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide)) (phaseSegCert_append (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide)) (phaseSegCert_append (phaseSegCert_encPhaseR .i32Or _ _ _ rfl (by decide)) (phaseSegCert_encPhaseI .i32Xori _ _ 1#13 rfl (by decide))))))⟩
            | tyBool | tyF32 => cases h
        | tyBool =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyBool =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyBool wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyBool wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (by simpa [List.append_assoc] using (phaseSegCert_append (phaseSegCert_encPhaseR .i32Xor _ _ _ rfl (by decide)) (phaseSegCert_encPhaseI .i32CmpiEq _ _ 0#13 rfl (by decide))))⟩
            | tyI64 | tyF32 => cases h
        | tyF32 => cases h
    | ne =>
      cases hl : compileCoreExpr renv dst l with
      | none => rw [hl] at h; cases h
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hl] at h
        cases tl with
        | tyI64 =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyI64 =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyI64 wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyI64 wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (by simpa [List.append_assoc] using (phaseSegCert_append (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide)) (phaseSegCert_append (phaseSegCert_encPhaseR .i64Cmp _ _ _ rfl (by decide)) (phaseSegCert_encPhaseR .i32Or _ _ _ rfl (by decide)))))⟩
            | tyBool | tyF32 => cases h
        | tyBool =>
          cases hr : compileCoreExpr renv (dst + 1) r with
          | none => rw [hr] at h; cases h
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hr] at h
            cases tr with
            | tyBool =>
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have ⟨_, hpl, hll, hcl⟩ := compileCoreExpr_props l renv dst .tyBool wl hl (by omega)
              have ⟨_, hpr, hlr, hcr⟩ := compileCoreExpr_props r renv (dst + 1) .tyBool wr hr (by omega)
              refine ⟨Or.inr rfl, by simp; omega, by simp; omega,
                phaseSegCert_append (phaseSegCert_append hcl hcr)
                  (phaseSegCert_encPhaseR .i32Xor _ _ _ rfl (by decide))⟩
            | tyI64 | tyF32 => cases h
        | tyF32 => cases h
  | .call _ _ => intro _ _ _ _ h _; cases h

theorem compileCoreExpr_accepts (prog : WrelaCore) (kind : FnKind) (e : CoreExpr) :
    ∀ (nextReg : Nat) (renv : CoreRegEnv) (tenv : CoreTyEnv) (dst : Nat) (ty : CoreTy),
      CoreTyRel nextReg renv tenv →
      exprCalls e = [] →
      inferCoreExprTy prog kind tenv e = some ty →
      (ty = .tyI64 ∨ ty = .tyBool) ∧ ∃ ws, compileCoreExpr renv dst e = some (ty, ws) := by
  match e with
  | .litInt n =>
    intro _ renv tenv dst ty _ _ hinf
    simp only [inferCoreExprTy] at hinf
    split at hinf
    · rename_i hrg; injection hinf with ht; subst ht
      exact ⟨Or.inl rfl, _, by simp [compileCoreExpr, hrg]; rfl⟩
    · cases hinf
  | .litBool b =>
    intro _ renv tenv dst ty _ _ hinf
    simp only [inferCoreExprTy] at hinf; injection hinf with ht; subst ht
    exact ⟨Or.inr rfl, _, rfl⟩
  | .var nm =>
    intro nextReg renv tenv dst ty hrel _ hinf
    simp only [inferCoreExprTy] at hinf
    have hlook := coreTyRel_lookup nm hrel
    rw [hinf] at hlook
    rcases hlook with ⟨r, _, htyOk, hrEq⟩
    refine ⟨htyOk, ?_⟩
    rcases htyOk with rfl | rfl
    · exact ⟨_, by simp [compileCoreExpr, hrEq]; rfl⟩
    · exact ⟨_, by simp [compileCoreExpr, hrEq]; rfl⟩
  | .unOp op a =>
    intro nextReg renv tenv dst ty hrel hnc hinf
    simp only [exprCalls] at hnc
    simp only [inferCoreExprTy] at hinf
    cases ha : inferCoreExprTy prog kind tenv a with
    | none => rw [ha] at hinf; cases hinf
    | some ta =>
      rw [ha] at hinf
      have ⟨htaOk, wa, hwa⟩ := compileCoreExpr_accepts prog kind a nextReg renv tenv dst ta hrel hnc ha
      cases op with
      | neg =>
        rcases htaOk with rfl | rfl
        · simp [checkUnOpTy] at hinf; subst hinf
          exact ⟨Or.inl rfl, _, by simp [compileCoreExpr, hwa]; rfl⟩
        · simp [checkUnOpTy] at hinf
      | not =>
        rcases htaOk with rfl | rfl
        · simp [checkUnOpTy] at hinf
        · simp [checkUnOpTy] at hinf; subst hinf
          exact ⟨Or.inr rfl, _, by simp [compileCoreExpr, hwa]; rfl⟩
  | .binOp op l r =>
    intro nextReg renv tenv dst ty hrel hnc hinf
    simp only [exprCalls, List.append_eq_nil_iff] at hnc
    simp only [inferCoreExprTy] at hinf
    cases hl : inferCoreExprTy prog kind tenv l with
    | none => cases hr : inferCoreExprTy prog kind tenv r <;> simp [hl, hr] at hinf
    | some tl =>
      cases hr : inferCoreExprTy prog kind tenv r with
      | none => simp [hl, hr] at hinf
      | some tr =>
        rw [hl, hr] at hinf
        have ⟨htlOk, wl, hwl⟩ := compileCoreExpr_accepts prog kind l nextReg renv tenv dst tl hrel hnc.1 hl
        have ⟨htrOk, wr1, hwr1⟩ := compileCoreExpr_accepts prog kind r nextReg renv tenv (dst + 1) tr hrel hnc.2 hr
        have ⟨_, wr0, hwr0⟩ := compileCoreExpr_accepts prog kind r nextReg renv tenv dst tr hrel hnc.2 hr
        cases op with
        | and | or | implies =>
          rcases htlOk with rfl | rfl <;> rcases htrOk with rfl | rfl <;> simp [checkBinOpTy] at hinf
          subst hinf; exact ⟨Or.inr rfl, _, by simp [compileCoreExpr, hwl, hwr0]; rfl⟩
        | add | sub | mul | div | rem | bitAnd | bitOr | bitXor =>
          rcases htlOk with rfl | rfl <;> rcases htrOk with rfl | rfl <;> simp [checkBinOpTy] at hinf
          subst hinf; exact ⟨Or.inl rfl, _, by simp [compileCoreExpr, hwl, hwr1]; rfl⟩
        | lt | le | gt | ge =>
          rcases htlOk with rfl | rfl <;> rcases htrOk with rfl | rfl <;> simp [checkBinOpTy] at hinf
          subst hinf; exact ⟨Or.inr rfl, _, by simp [compileCoreExpr, hwl, hwr1]; rfl⟩
        | eq | ne =>
          rcases htlOk with rfl | rfl <;> rcases htrOk with rfl | rfl <;> simp [checkBinOpTy] at hinf
          · subst hinf; exact ⟨Or.inr rfl, _, by simp [compileCoreExpr, hwl, hwr1]; rfl⟩
          · subst hinf; exact ⟨Or.inr rfl, _, by simp [compileCoreExpr, hwl, hwr1]; rfl⟩
  | .call _ _ => intro _ _ _ _ _ _ hnc _; simp [exprCalls] at hnc

private def binOpTail (op : CoreBinOp) (dst : Nat) (tl tr : CoreTy) : Option (CoreTy × List (BitVec 32)) :=
  let rd := reg6 dst; let r1 := reg6 (dst + 1); let r2 := reg6 (dst + 2); let r3 := reg6 (dst + 3)
  match op with
  | .add    => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64Add  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .sub    => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64Sub  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .mul    => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64Mul  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .div    => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64DivS rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .rem    => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64RemS rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .bitAnd => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64And  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .bitOr  => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64Or   rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .bitXor => match tl, tr with | .tyI64, .tyI64 => some (.tyI64, [encPhaseR .i64Xor  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .lt     => match tl, tr with | .tyI64, .tyI64 => some (.tyBool, [encPhaseR .i64Cmp  rd rd r1]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .gt     => match tl, tr with | .tyI64, .tyI64 => some (.tyBool, [encPhaseR .i64Cmp  rd r1 rd]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .le     => match tl, tr with | .tyI64, .tyI64 => some (.tyBool, [encPhaseR .i64Cmp  rd r1 rd, encPhaseI .i32Xori rd rd 1#13]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .ge     => match tl, tr with | .tyI64, .tyI64 => some (.tyBool, [encPhaseR .i64Cmp  rd rd r1, encPhaseI .i32Xori rd rd 1#13]) | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyBool | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .eq     => match tl, tr with
      | .tyI64,  .tyI64  => some (.tyBool, [encPhaseR .i64Cmp r2 rd r1, encPhaseR .i64Cmp r3 r1 rd, encPhaseR .i32Or rd r2 r3, encPhaseI .i32Xori rd rd 1#13])
      | .tyBool, .tyBool => some (.tyBool, [encPhaseR .i32Xor rd rd r1, encPhaseI .i32CmpiEq rd rd 0#13])
      | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .ne     => match tl, tr with
      | .tyI64,  .tyI64  => some (.tyBool, [encPhaseR .i64Cmp r2 rd r1, encPhaseR .i64Cmp r3 r1 rd, encPhaseR .i32Or rd r2 r3])
      | .tyBool, .tyBool => some (.tyBool, [encPhaseR .i32Xor rd rd r1])
      | .tyI64, .tyBool | .tyI64, .tyF32 | .tyBool, .tyI64 | .tyBool, .tyF32 | .tyF32, .tyI64 | .tyF32, .tyBool | .tyF32, .tyF32 => none
  | .and | .or | .implies => none

private def binOpTailRegCap (op : CoreBinOp) (dst : Nat) : Prop :=
  match op with
  | .eq | .ne => dst + 4 ≤ 64
  | .lt | .le | .gt | .ge => dst + 3 ≤ 64
  | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor | .and | .or | .implies => dst + 2 ≤ 64

private theorem binOpTail_sound (op : CoreBinOp) (dst : Nat) (tl tr ty : CoreTy)
    (tail pre suf : List (BitVec 32)) (lv rv v : CoreVal) (sr : PhaseExecState)
    (htail : binOpTail op dst tl tr = some (ty, tail))
    (hev : evalBinOp op lv rv = some v)
    (hdst : binOpTailRegCap op dst)
    (htyL : typeOfVal lv = tl) (hwfL : valWellFormed lv = true)
    (htyR : typeOfVal rv = tr) (hwfR : valWellFormed rv = true)
    (hvL : CoreValInReg sr dst lv) (hvR : CoreValInReg sr (dst + 1) rv)
    (hpc : sr.pc = pre.length) (hnh : sr.halted = false) (hnt : sr.trapped = false)
    (hl32 : sr.regs32.length = 64) (hl64 : sr.regs64.length = 64) :
    ∃ k s',
      evalPhaseStream (pre ++ tail ++ suf) k sr = s' ∧
      s'.pc = pre.length + tail.length ∧ s'.halted = false ∧ s'.trapped = false ∧
      s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
      typeOfVal v = ty ∧ valWellFormed v = true ∧
      CoreValInReg s' dst v ∧
      (∀ j, j < dst → reg32Get s'.regs32 j = reg32Get sr.regs32 j ∧ reg64Get s'.regs64 j = reg64Get sr.regs64 j) := by
  -- Helper for 1-word i64 arithmetic ops
  have hOne64 : ∀ (pop : PhaseOp) (res : Int) (resBv : BitVec 64),
      tail = [encPhaseR pop (reg6 dst) (reg6 dst) (reg6 (dst + 1))] →
      ty = .tyI64 → v = .vInt res → inI64Range res = true →
      stepPhaseWord (encPhaseR pop (reg6 dst) (reg6 dst) (reg6 (dst + 1))) sr =
        { sr with pc := sr.pc + 1, regs64 := reg64Set sr.regs64 dst resBv } →
      resBv = BitVec.ofInt 64 res → dst + 2 ≤ 64 →
      ∃ k s',
        evalPhaseStream (pre ++ tail ++ suf) k sr = s' ∧
        s'.pc = pre.length + tail.length ∧ s'.halted = false ∧ s'.trapped = false ∧
        s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
        typeOfVal v = ty ∧ valWellFormed v = true ∧
        CoreValInReg s' dst v ∧
        (∀ j, j < dst → reg32Get s'.regs32 j = reg32Get sr.regs32 j ∧ reg64Get s'.regs64 j = reg64Get sr.regs64 j) := by
    intro pop res resBv htw htyE hvE hrg hst hbv hcap
    subst htw; subst htyE; subst hvE; subst hbv
    let w := encPhaseR pop (reg6 dst) (reg6 dst) (reg6 (dst + 1))
    let sOut := { sr with pc := pre.length + 1, regs64 := reg64Set sr.regs64 dst (BitVec.ofInt 64 res) }
    have hE : evalPhaseStream (pre ++ [w] ++ suf) 1 sr = sOut := by
      have hst' : stepPhaseWord w sr = sOut := by rw [hst, hpc]
      exact (evalPhaseStream_step (pre ++ [w] ++ suf) sr hnh hnt (by rw [hpc]; simp)
        (list_getD_at pre suf w sr.pc hpc)).trans hst'
    exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, hl32, by simp [sOut, reg64Set_length, hl64],
      rfl, hrg, reg64Get_set_same _ dst _ (by omega),
      fun j hj => ⟨rfl, reg64Get_set_ne _ dst j _ (by omega)⟩⟩
  cases op with
  | and | or | implies => simp [binOpTail] at htail
  | add =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (a + b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64Add dst dst (dst + 1) (by omega) (by omega) (by omega) sr).1 rfl
      rw [hvL, hvR] at hst
      exact hOne64 .i64Add (a + b) _ rfl rfl rfl hrg hst (BitVec.ofInt_add a b).symm hdst
  | sub =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (a - b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64Sub dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.1 rfl
      rw [hvL, hvR] at hst
      have hsub : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_sub, toInt_ofInt64_of_inI64Range _ hwfL, toInt_ofInt64_of_inI64Range _ hwfR, BitVec.toInt_ofInt]
      exact hOne64 .i64Sub (a - b) _ rfl rfl rfl hrg hst hsub hdst
  | mul =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (a * b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64Mul dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.1 rfl
      rw [hvL, hvR] at hst
      exact hOne64 .i64Mul (a * b) _ rfl rfl rfl hrg hst (BitVec.ofInt_mul a b).symm hdst
  | div =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp, checkedI64] at hev
    split at hev
    · cases hev
    · rename_i hbne
      have hb0 : b ≠ 0 := fun h0 => hbne (by simp [h0])
      cases hrg : inI64Range (Int.tdiv a b) with
      | false => simp [hrg] at hev
      | true =>
        simp only [hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
        have hst := (stepPhaseWord_i64Bin .i64DivS dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.2.1 rfl
        rw [hvL, hvR] at hst
        exact hOne64 .i64DivS (Int.tdiv a b) _ rfl rfl rfl hrg hst (trapFreeDivS64_ofInt a b hwfL hwfR hb0 hrg) hdst
  | rem =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp, checkedI64] at hev
    split at hev
    · cases hev
    · rename_i hbne
      have hb0 : b ≠ 0 := fun h0 => hbne (by simp [h0])
      cases hrg : inI64Range (Int.tmod a b) with
      | false => simp [hrg] at hev
      | true =>
        simp only [hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
        have hst := (stepPhaseWord_i64Bin .i64RemS dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.2.2.1 rfl
        rw [hvL, hvR] at hst
        exact hOne64 .i64RemS (Int.tmod a b) _ rfl rfl rfl hrg hst (trapFreeRemS64_ofInt a b hwfL hwfR hb0 hrg) hdst
  | bitAnd =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (bitAnd64 a b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64And dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.2.2.2.1 rfl
      rw [hvL, hvR] at hst
      exact hOne64 .i64And (bitAnd64 a b) _ rfl rfl rfl hrg hst BitVec.ofInt_toInt.symm hdst
  | bitOr =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (bitOr64 a b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64Or dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.2.2.2.2.1 rfl
      rw [hvL, hvR] at hst
      exact hOne64 .i64Or (bitOr64 a b) _ rfl rfl rfl hrg hst BitVec.ofInt_toInt.symm hdst
  | bitXor =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    cases hrg : inI64Range (bitXor64 a b) with
    | false => simp [evalBinOp, checkedI64, hrg] at hev
    | true =>
      simp only [evalBinOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvE; subst hvE
      have hst := (stepPhaseWord_i64Bin .i64Xor dst dst (dst + 1) (by omega) (by omega) (by omega) sr).2.2.2.2.2.2.2 rfl
      rw [hvL, hvR] at hst
      exact hOne64 .i64Xor (bitXor64 a b) _ rfl rfl rfl hrg hst BitVec.ofInt_toInt.symm hdst
  | lt =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
    let w := encPhaseR .i64Cmp (reg6 dst) (reg6 dst) (reg6 (dst + 1))
    let sOut := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst (if decide (a < b) = true then 1#32 else 0#32) }
    have hst : stepPhaseWord w sr = sOut := by
      rw [stepPhaseWord_i64Cmp dst dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 a b hwfL hwfR, hpc]
    have hE := (evalPhaseStream_step (pre ++ [w] ++ suf) sr hnh hnt (by rw [hpc]; simp) (list_getD_at pre suf w sr.pc hpc)).trans hst
    exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, by simp [sOut, reg32Set_length, hl32], hl64,
      rfl, rfl, reg32Get_set_same _ dst _ (by omega),
      fun j hj => ⟨reg32Get_set_ne _ dst j _ (by omega), rfl⟩⟩
  | gt =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
    let w := encPhaseR .i64Cmp (reg6 dst) (reg6 (dst + 1)) (reg6 dst)
    let sOut := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst (if decide (a > b) = true then 1#32 else 0#32) }
    have hst : stepPhaseWord w sr = sOut := by
      rw [stepPhaseWord_i64Cmp dst (dst + 1) dst (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 b a hwfR hwfL, hpc]
    have hE := (evalPhaseStream_step (pre ++ [w] ++ suf) sr hnh hnt (by rw [hpc]; simp) (list_getD_at pre suf w sr.pc hpc)).trans hst
    exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, by simp [sOut, reg32Set_length, hl32], hl64,
      rfl, rfl, reg32Get_set_same _ dst _ (by omega),
      fun j hj => ⟨reg32Get_set_ne _ dst j _ (by omega), rfl⟩⟩
  | le =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
    let w0 := encPhaseR .i64Cmp (reg6 dst) (reg6 (dst + 1)) (reg6 dst)
    let w1 := encPhaseI .i32Xori (reg6 dst) (reg6 dst) 1#13
    let full := pre ++ [w0, w1] ++ suf
    have hf0 : full = pre ++ [w0] ++ ([w1] ++ suf) := by simp [full, List.append_assoc]
    have hf1 : full = (pre ++ [w0]) ++ [w1] ++ suf := by simp [full, List.append_assoc]
    let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst (if decide (b < a) = true then 1#32 else 0#32) }
    let s2 := { s1 with pc := pre.length + 2, regs32 := reg32Set s1.regs32 dst (if decide (a ≤ b) = true then 1#32 else 0#32) }
    have hst0 : stepPhaseWord w0 sr = s1 := by
      rw [stepPhaseWord_i64Cmp dst (dst + 1) dst (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 b a hwfR hwfL, hpc]
    have hst1 : stepPhaseWord w1 s1 = s2 := by
      rw [stepPhaseWord_i32Xori dst dst 1#13 (by omega) (by omega) s1]
      simp only [s1, s2, reg32Get_set_same sr.regs32 dst _ (by omega)]
      congr 1; congr 1
      by_cases hle : a ≤ b
      · have hgt : ¬(b < a) := by omega
        simp [hle, hgt]
      · have hgt : b < a := by omega
        simp [hle, hgt]
    have hE : evalPhaseStream full 2 sr = s2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, evalPhaseStream_add]
      have h1 := (evalPhaseStream_step full sr hnh hnt (by rw [hpc, hf0]; simp)
        (by rw [hf0]; exact list_getD_at _ _ _ _ hpc)).trans hst0
      rw [h1]
      exact (evalPhaseStream_step full s1 hnh hnt (by rw [hf1]; simp [s1])
        (by rw [hf1]; exact list_getD_at _ _ _ _ (by simp [s1]))).trans hst1
    exact ⟨2, s2, hE, by simp [s2], hnh, hnt, by simp [s2, s1, reg32Set_length, hl32], hl64, rfl, rfl,
      by simp only [CoreValInReg, s2]; exact reg32Get_set_same _ dst _ (by simp [s1, reg32Set_length, hl32]; omega),
      fun j hj => ⟨by simp only [s2, s1]; rw [reg32Get_set_ne _ dst j _ (by omega), reg32Get_set_ne _ dst j _ (by omega)], rfl⟩⟩
  | ge =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
    cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
    injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
    simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
    let w0 := encPhaseR .i64Cmp (reg6 dst) (reg6 dst) (reg6 (dst + 1))
    let w1 := encPhaseI .i32Xori (reg6 dst) (reg6 dst) 1#13
    let full := pre ++ [w0, w1] ++ suf
    have hf0 : full = pre ++ [w0] ++ ([w1] ++ suf) := by simp [full, List.append_assoc]
    have hf1 : full = (pre ++ [w0]) ++ [w1] ++ suf := by simp [full, List.append_assoc]
    let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst (if decide (a < b) = true then 1#32 else 0#32) }
    let s2 := { s1 with pc := pre.length + 2, regs32 := reg32Set s1.regs32 dst (if decide (a ≥ b) = true then 1#32 else 0#32) }
    have hst0 : stepPhaseWord w0 sr = s1 := by
      rw [stepPhaseWord_i64Cmp dst dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 a b hwfL hwfR, hpc]
    have hst1 : stepPhaseWord w1 s1 = s2 := by
      rw [stepPhaseWord_i32Xori dst dst 1#13 (by omega) (by omega) s1]
      simp only [s1, s2, reg32Get_set_same sr.regs32 dst _ (by omega)]
      congr 1; congr 1
      by_cases hge : a ≥ b
      · have hlt : ¬(a < b) := by omega
        simp [hge, hlt]
      · have hlt : a < b := by omega
        simp [hge, hlt]
    have hE : evalPhaseStream full 2 sr = s2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, evalPhaseStream_add]
      have h1 := (evalPhaseStream_step full sr hnh hnt (by rw [hpc, hf0]; simp)
        (by rw [hf0]; exact list_getD_at _ _ _ _ hpc)).trans hst0
      rw [h1]
      exact (evalPhaseStream_step full s1 hnh hnt (by rw [hf1]; simp [s1])
        (by rw [hf1]; exact list_getD_at _ _ _ _ (by simp [s1]))).trans hst1
    exact ⟨2, s2, hE, by simp [s2], hnh, hnt, by simp [s2, s1, reg32Set_length, hl32], hl64, rfl, rfl,
      by simp only [CoreValInReg, s2]; exact reg32Get_set_same _ dst _ (by simp [s1, reg32Set_length, hl32]; omega),
      fun j hj => ⟨by simp only [s2, s1]; rw [reg32Get_set_ne _ dst j _ (by omega), reg32Get_set_ne _ dst j _ (by omega)], rfl⟩⟩
  | eq =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    · -- eq on tyI64
      cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
      cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
      injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
      simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
      let w0 := encPhaseR .i64Cmp (reg6 (dst + 2)) (reg6 dst) (reg6 (dst + 1))
      let w1 := encPhaseR .i64Cmp (reg6 (dst + 3)) (reg6 (dst + 1)) (reg6 dst)
      let w2 := encPhaseR .i32Or (reg6 dst) (reg6 (dst + 2)) (reg6 (dst + 3))
      let w3 := encPhaseI .i32Xori (reg6 dst) (reg6 dst) 1#13
      let full := pre ++ [w0, w1, w2, w3] ++ suf
      have hf0 : full = pre ++ [w0] ++ ([w1, w2, w3] ++ suf) := by simp [full, List.append_assoc]
      have hf1 : full = (pre ++ [w0]) ++ [w1] ++ ([w2, w3] ++ suf) := by simp [full, List.append_assoc]
      have hf2 : full = (pre ++ [w0, w1]) ++ [w2] ++ ([w3] ++ suf) := by simp [full, List.append_assoc]
      have hf3 : full = (pre ++ [w0, w1, w2]) ++ [w3] ++ suf := by simp [full, List.append_assoc]
      let b1 : BitVec 32 := if decide (a < b) = true then 1#32 else 0#32
      let b2 : BitVec 32 := if decide (b < a) = true then 1#32 else 0#32
      let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 (dst + 2) b1 }
      let s2 := { s1 with pc := pre.length + 2, regs32 := reg32Set s1.regs32 (dst + 3) b2 }
      let s3 := { s2 with pc := pre.length + 3, regs32 := reg32Set s2.regs32 dst (b1 ||| b2) }
      let s4 := { s3 with pc := pre.length + 4, regs32 := reg32Set s3.regs32 dst (if (a == b) = true then 1#32 else 0#32) }
      have hst0 : stepPhaseWord w0 sr = s1 := by
        rw [stepPhaseWord_i64Cmp (dst + 2) dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 a b hwfL hwfR, hpc]
      have hst1 : stepPhaseWord w1 s1 = s2 := by
        rw [stepPhaseWord_i64Cmp (dst + 3) (dst + 1) dst (by omega) (by omega) (by omega) s1]
        have hL' : reg64Get sr.regs64 dst = BitVec.ofInt 64 a := hvL
        have hR' : reg64Get sr.regs64 (dst + 1) = BitVec.ofInt 64 b := hvR
        simp only [s1, s2, hL', hR', slt_ofInt64 b a hwfR hwfL]; rfl
      have hst2 : stepPhaseWord w2 s2 = s3 := by
        rw [stepPhaseWord_i32Or dst (dst + 2) (dst + 3) (by omega) (by omega) (by omega) s2]
        have hr3 : reg32Get s2.regs32 (dst + 3) = b2 :=
          reg32Get_set_same s1.regs32 (dst + 3) b2 (by simp [s1, reg32Set_length, hl32]; omega)
        have hr2 : reg32Get s2.regs32 (dst + 2) = b1 := by
          change reg32Get (reg32Set s1.regs32 (dst + 3) b2) (dst + 2) = b1
          rw [reg32Get_set_ne s1.regs32 (dst + 3) (dst + 2) b2 (by omega)]
          exact reg32Get_set_same sr.regs32 (dst + 2) b1 (by omega)
        rw [hr2, hr3]
      have hst3 : stepPhaseWord w3 s3 = s4 := by
        rw [stepPhaseWord_i32Xori dst dst 1#13 (by omega) (by omega) s3]
        have hr0 : reg32Get s3.regs32 dst = b1 ||| b2 :=
          reg32Get_set_same s2.regs32 dst (b1 ||| b2) (by simp [s2, s1, reg32Set_length, hl32]; omega)
        rw [hr0]; dsimp only [s4]; congr 1; congr 1
        by_cases hab : a = b
        · subst hab; simp [b1, b2]
        · have hne : (a == b) = false := beq_false_of_ne hab
          rcases Int.lt_or_gt_of_ne hab with hlt | hgt
          · have hngt : ¬(b < a) := by omega
            simp [hne, b1, b2, hlt, hngt]
          · have hnlt : ¬(a < b) := by omega
            simp [hne, b1, b2, hgt, hnlt]
      have hE : evalPhaseStream full 4 sr = s4 := by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
        have h1 := (evalPhaseStream_step full sr hnh hnt (by rw [hpc, hf0]; simp) (by rw [hf0]; exact list_getD_at _ _ _ _ hpc)).trans hst0
        rw [h1]
        have h2 := (evalPhaseStream_step full s1 hnh hnt (by rw [hf1]; simp [s1]) (by rw [hf1]; exact list_getD_at _ _ _ _ (by simp [s1]))).trans hst1
        rw [h2]
        have h3 := (evalPhaseStream_step full s2 hnh hnt (by rw [hf2]; simp [s2]) (by rw [hf2]; exact list_getD_at _ _ _ _ (by simp [s2]))).trans hst2
        rw [h3]
        exact (evalPhaseStream_step full s3 hnh hnt (by rw [hf3]; simp [s3]) (by rw [hf3]; exact list_getD_at _ _ _ _ (by simp [s3]))).trans hst3
      exact ⟨4, s4, hE, by simp [s4], hnh, hnt, by simp [s4, s3, s2, s1, reg32Set_length, hl32], hl64, rfl, rfl,
        by simp only [CoreValInReg, s4]; exact reg32Get_set_same _ dst _ (by simp [s3, s2, s1, reg32Set_length, hl32]; omega),
        fun j hj => ⟨by simp only [s4, s3, s2, s1]
                        rw [reg32Get_set_ne _ dst j _ (by omega), reg32Get_set_ne _ dst j _ (by omega),
                            reg32Get_set_ne _ (dst + 3) j _ (by omega), reg32Get_set_ne _ (dst + 2) j _ (by omega)], rfl⟩⟩
    · -- eq on tyBool
      cases lv with | vInt _ | vF32 _ => cases htyL | vBool ba =>
      cases rv with | vInt _ | vF32 _ => cases htyR | vBool bb =>
      injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
      simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
      let w0 := encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1))
      let w1 := encPhaseI .i32CmpiEq (reg6 dst) (reg6 dst) 0#13
      let full := pre ++ [w0, w1] ++ suf
      have hf0 : full = pre ++ [w0] ++ ([w1] ++ suf) := by simp [full, List.append_assoc]
      have hf1 : full = (pre ++ [w0]) ++ [w1] ++ suf := by simp [full, List.append_assoc]
      let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst ((if ba then 1#32 else 0#32) ^^^ (if bb then 1#32 else 0#32)) }
      let s2 := { s1 with pc := pre.length + 2, regs32 := reg32Set s1.regs32 dst (if (ba == bb) = true then 1#32 else 0#32) }
      have hst0 : stepPhaseWord w0 sr = s1 := by
        rw [stepPhaseWord_i32Xor dst dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, hpc]
      have hst1 : stepPhaseWord w1 s1 = s2 := by
        rw [stepPhaseWord_i32CmpiEq dst dst 0#13 (by omega) (by omega) s1]
        simp only [s1, s2, reg32Get_set_same sr.regs32 dst _ (by omega)]
        congr 1; congr 1; cases ba <;> cases bb <;> decide
      have hE : evalPhaseStream full 2 sr = s2 := by
        rw [show (2 : Nat) = 1 + 1 from rfl, evalPhaseStream_add]
        have h1 := (evalPhaseStream_step full sr hnh hnt (by rw [hpc, hf0]; simp) (by rw [hf0]; exact list_getD_at _ _ _ _ hpc)).trans hst0
        rw [h1]
        exact (evalPhaseStream_step full s1 hnh hnt (by rw [hf1]; simp [s1]) (by rw [hf1]; exact list_getD_at _ _ _ _ (by simp [s1]))).trans hst1
      exact ⟨2, s2, hE, by simp [s2], hnh, hnt, by simp [s2, s1, reg32Set_length, hl32], hl64, rfl, rfl,
        by simp only [CoreValInReg, s2]; exact reg32Get_set_same _ dst _ (by simp [s1, reg32Set_length, hl32]; omega),
        fun j hj => ⟨by simp only [s2, s1]; rw [reg32Get_set_ne _ dst j _ (by omega), reg32Get_set_ne _ dst j _ (by omega)], rfl⟩⟩
  | ne =>
    dsimp only [binOpTailRegCap] at hdst
    cases tl <;> cases tr <;> (dsimp only [binOpTail] at htail; try contradiction)
    · -- ne on tyI64
      cases lv with | vBool _ | vF32 _ => cases htyL | vInt a =>
      cases rv with | vBool _ | vF32 _ => cases htyR | vInt b =>
      injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
      simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
      let w0 := encPhaseR .i64Cmp (reg6 (dst + 2)) (reg6 dst) (reg6 (dst + 1))
      let w1 := encPhaseR .i64Cmp (reg6 (dst + 3)) (reg6 (dst + 1)) (reg6 dst)
      let w2 := encPhaseR .i32Or (reg6 dst) (reg6 (dst + 2)) (reg6 (dst + 3))
      let full := pre ++ [w0, w1, w2] ++ suf
      have hf0 : full = pre ++ [w0] ++ ([w1, w2] ++ suf) := by simp [full, List.append_assoc]
      have hf1 : full = (pre ++ [w0]) ++ [w1] ++ ([w2] ++ suf) := by simp [full, List.append_assoc]
      have hf2 : full = (pre ++ [w0, w1]) ++ [w2] ++ suf := by simp [full, List.append_assoc]
      let b1 : BitVec 32 := if decide (a < b) = true then 1#32 else 0#32
      let b2 : BitVec 32 := if decide (b < a) = true then 1#32 else 0#32
      let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 (dst + 2) b1 }
      let s2 := { s1 with pc := pre.length + 2, regs32 := reg32Set s1.regs32 (dst + 3) b2 }
      let s3 := { s2 with pc := pre.length + 3, regs32 := reg32Set s2.regs32 dst (if (a != b) = true then 1#32 else 0#32) }
      have hst0 : stepPhaseWord w0 sr = s1 := by
        rw [stepPhaseWord_i64Cmp (dst + 2) dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, slt_ofInt64 a b hwfL hwfR, hpc]
      have hst1 : stepPhaseWord w1 s1 = s2 := by
        rw [stepPhaseWord_i64Cmp (dst + 3) (dst + 1) dst (by omega) (by omega) (by omega) s1]
        have hL' : reg64Get sr.regs64 dst = BitVec.ofInt 64 a := hvL
        have hR' : reg64Get sr.regs64 (dst + 1) = BitVec.ofInt 64 b := hvR
        simp only [s1, s2, hL', hR', slt_ofInt64 b a hwfR hwfL]; rfl
      have hst2 : stepPhaseWord w2 s2 = s3 := by
        rw [stepPhaseWord_i32Or dst (dst + 2) (dst + 3) (by omega) (by omega) (by omega) s2]
        have hr3 : reg32Get s2.regs32 (dst + 3) = b2 :=
          reg32Get_set_same s1.regs32 (dst + 3) b2 (by simp [s1, reg32Set_length, hl32]; omega)
        have hr2 : reg32Get s2.regs32 (dst + 2) = b1 := by
          change reg32Get (reg32Set s1.regs32 (dst + 3) b2) (dst + 2) = b1
          rw [reg32Get_set_ne s1.regs32 (dst + 3) (dst + 2) b2 (by omega)]
          exact reg32Get_set_same sr.regs32 (dst + 2) b1 (by omega)
        rw [hr2, hr3]; dsimp only [s3]; congr 1; congr 1
        by_cases hab : a = b
        · subst hab; simp [b1, b2]
        · have hne : (a != b) = true := bne_iff_ne.mpr hab
          rcases Int.lt_or_gt_of_ne hab with hlt | hgt
          · have hngt : ¬(b < a) := by omega
            simp [hne, b1, b2, hlt, hngt]
          · have hnlt : ¬(a < b) := by omega
            simp [hne, b1, b2, hgt, hnlt]
      have hE : evalPhaseStream full 3 sr = s3 := by
        rw [show (3 : Nat) = 1 + 1 + 1 from rfl, evalPhaseStream_add, evalPhaseStream_add]
        have h1 := (evalPhaseStream_step full sr hnh hnt (by rw [hpc, hf0]; simp) (by rw [hf0]; exact list_getD_at _ _ _ _ hpc)).trans hst0
        rw [h1]
        have h2 := (evalPhaseStream_step full s1 hnh hnt (by rw [hf1]; simp [s1]) (by rw [hf1]; exact list_getD_at _ _ _ _ (by simp [s1]))).trans hst1
        rw [h2]
        exact (evalPhaseStream_step full s2 hnh hnt (by rw [hf2]; simp [s2]) (by rw [hf2]; exact list_getD_at _ _ _ _ (by simp [s2]))).trans hst2
      exact ⟨3, s3, hE, by simp [s3], hnh, hnt, by simp [s3, s2, s1, reg32Set_length, hl32], hl64, rfl, rfl,
        by simp only [CoreValInReg, s3]; exact reg32Get_set_same _ dst _ (by simp [s2, s1, reg32Set_length, hl32]; omega),
        fun j hj => ⟨by simp only [s3, s2, s1]
                        rw [reg32Get_set_ne _ dst j _ (by omega),
                            reg32Get_set_ne _ (dst + 3) j _ (by omega), reg32Get_set_ne _ (dst + 2) j _ (by omega)], rfl⟩⟩
    · -- ne on tyBool
      cases lv with | vInt _ | vF32 _ => cases htyL | vBool ba =>
      cases rv with | vInt _ | vF32 _ => cases htyR | vBool bb =>
      injection htail with hp; injection hp with htyE htw; subst htyE; subst htw
      simp only [evalBinOp] at hev; injection hev with hvE; subst hvE
      let w0 := encPhaseR .i32Xor (reg6 dst) (reg6 dst) (reg6 (dst + 1))
      let s1 := { sr with pc := pre.length + 1, regs32 := reg32Set sr.regs32 dst (if (ba != bb) = true then 1#32 else 0#32) }
      have hst0 : stepPhaseWord w0 sr = s1 := by
        rw [stepPhaseWord_i32Xor dst dst (dst + 1) (by omega) (by omega) (by omega) sr, hvL, hvR, hpc]
        dsimp only [s1]; congr 1; congr 1; cases ba <;> cases bb <;> decide
      have hE := (evalPhaseStream_step (pre ++ [w0] ++ suf) sr hnh hnt (by rw [hpc]; simp) (list_getD_at pre suf w0 sr.pc hpc)).trans hst0
      exact ⟨1, s1, hE, by simp [s1], hnh, hnt, by simp [s1, reg32Set_length, hl32], hl64, rfl, rfl,
        reg32Get_set_same _ dst _ (by omega),
        fun j hj => ⟨reg32Get_set_ne _ dst j _ (by omega), rfl⟩⟩

private theorem compileCoreExpr_binOp_nonShort (op : CoreBinOp) (renv : CoreRegEnv) (dst : Nat)
    (l r : CoreExpr) (ty : CoreTy) (ws : List (BitVec 32))
    (hn1 : op ≠ .and) (hn2 : op ≠ .or) (hn3 : op ≠ .implies)
    (h : compileCoreExpr renv dst (.binOp op l r) = some (ty, ws)) :
    ∃ tl tr wl wr tail,
      compileCoreExpr renv dst l = some (tl, wl) ∧
      compileCoreExpr renv (dst + 1) r = some (tr, wr) ∧
      binOpTail op dst tl tr = some (ty, tail) ∧
      ws = wl ++ wr ++ tail := by
  unfold compileCoreExpr at h
  dsimp only at h
  cases op with
  | and => exact absurd rfl hn1
  | or => exact absurd rfl hn2
  | implies => exact absurd rfl hn3
  | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | lt | gt | le | ge | eq | ne =>
    cases hl : compileCoreExpr renv dst l with
    | none => rw [hl] at h; cases h
    | some pl =>
      rcases pl with ⟨tl, wl⟩; rw [hl] at h
      cases tl <;> (dsimp only at h; try contradiction)
      all_goals (
        cases hr : compileCoreExpr renv (dst + 1) r with
        | none => rw [hr] at h; cases h
        | some pr =>
          rcases pr with ⟨tr, wr⟩; rw [hr] at h
          cases tr <;> (dsimp only at h; try contradiction)
          all_goals (
            injection h with hp; injection hp with ht hw; subst ht; subst hw
            exact ⟨_, _, wl, wr, _, rfl, rfl, rfl, rfl⟩))

private theorem evalCoreExpr_binOp_nonShort (prog : WrelaCore) (f : Nat) (env : CoreEnv)
    (op : CoreBinOp) (l r : CoreExpr) (v : CoreVal)
    (hn1 : op ≠ .and) (hn2 : op ≠ .or) (hn3 : op ≠ .implies)
    (h : evalCoreExpr prog (f + 1) env (.binOp op l r) = .ok v) :
    ∃ lv rv, evalCoreExpr prog f env l = .ok lv ∧ evalCoreExpr prog f env r = .ok rv ∧ evalBinOp op lv rv = some v := by
  have heq : evalCoreExpr prog (f + 1) env (.binOp op l r) =
      match evalCoreExpr prog f env l with
      | .ok lv =>
        match evalCoreExpr prog f env r with
        | .ok rv => match evalBinOp op lv rv with | some res => .ok res | none => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
    cases op <;> first | exact absurd rfl hn1 | exact absurd rfl hn2 | exact absurd rfl hn3 | rfl
  rw [heq] at h
  cases hl : evalCoreExpr prog f env l with
  | trap => rw [hl] at h; cases h
  | outOfFuel => rw [hl] at h; cases h
  | ok lv =>
    rw [hl] at h
    cases hr : evalCoreExpr prog f env r with
    | trap => rw [hr] at h; cases h
    | outOfFuel => rw [hr] at h; cases h
    | ok rv =>
      rw [hr] at h; dsimp only at h
      cases hbo : evalBinOp op lv rv with
      | none => rw [hbo] at h; cases h
      | some bv => rw [hbo] at h; injection h with hvE; subst hvE; exact ⟨lv, rv, rfl, rfl, hbo⟩

theorem compileCoreExpr_sound (prog : WrelaCore) (e : CoreExpr) :
    ∀ (fuel : Nat) (env : CoreEnv) (renv : CoreRegEnv) (nextReg dst : Nat)
      (ty : CoreTy) (ws : List (BitVec 32)) (v : CoreVal)
      (pre suf : List (BitVec 32)) (s : PhaseExecState),
      CoreEnvRel nextReg env renv s →
      nextReg ≤ dst →
      dst + coreExprRegNeed e ≤ 64 →
      coreExprSize e ≤ 48 →
      compileCoreExpr renv dst e = some (ty, ws) →
      evalCoreExpr prog fuel env e = .ok v →
      s.pc = pre.length → s.halted = false → s.trapped = false →
      s.regs32.length = 64 → s.regs64.length = 64 →
      ∃ steps s',
        evalPhaseStream (pre ++ ws ++ suf) steps s = s' ∧
        s'.pc = pre.length + ws.length ∧ s'.halted = false ∧ s'.trapped = false ∧
        s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
        typeOfVal v = ty ∧ valWellFormed v = true ∧
        CoreValInReg s' dst v ∧
        (∀ r, r < dst → reg32Get s'.regs32 r = reg32Get s.regs32 r ∧ reg64Get s'.regs64 r = reg64Get s.regs64 r) := by
  match e with
  | .litInt n =>
    intro fuel env renv nextReg dst ty ws v pre suf s _ _ hreg _ hcomp hev hpc hnh hnt hl32 hl64
    cases fuel with | zero => cases hev | succ f =>
    simp only [evalCoreExpr, checkedI64] at hev
    cases hrg : inI64Range n with
    | false => simp [hrg] at hev
    | true =>
      simp only [hrg, ↓reduceIte] at hev; injection hev with hvEq; subst hvEq
      simp only [compileCoreExpr, hrg, ↓reduceIte] at hcomp
      injection hcomp with hp; injection hp with hty hw; subst hty; subst hw
      simp only [coreExprRegNeed] at hreg
      rcases emitConst64_sound pre suf dst (BitVec.ofInt 64 n) (by omega) s hpc hnh hnt hl32 hl64 with
        ⟨s', hE, hpc', hnh', hnt', hl32', hl64', hdst, hpres⟩
      exact ⟨24, s', hE, by simp [emitConst64, hpc'], hnh', hnt', hl32', hl64', rfl, hrg, hdst, hpres⟩
  | .litBool b =>
    intro fuel env renv nextReg dst ty ws v pre suf s _ _ hreg _ hcomp hev hpc hnh hnt hl32 hl64
    cases fuel with | zero => cases hev | succ f =>
    simp only [evalCoreExpr] at hev; injection hev with hvEq; subst hvEq
    simp only [compileCoreExpr] at hcomp
    injection hcomp with hp; injection hp with hty hw; subst hty; subst hw
    simp only [coreExprRegNeed] at hreg
    let imm : BitVec 13 := if b then 1#13 else 0#13
    let w := encPhaseI .constI13 (reg6 dst) 0#6 imm
    let sOut := { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 dst (if b then 1#32 else 0#32) }
    have hse : BitVec.signExtend 32 imm = (if b then 1#32 else 0#32) := by cases b <;> decide
    have hst : stepPhaseWord w s = sOut := by
      rw [stepPhaseWord_constI13 dst imm (by omega) s, hse, hpc]
    have hE := (evalPhaseStream_step (pre ++ [w] ++ suf) s hnh hnt (by rw [hpc]; simp)
      (list_getD_at pre suf w s.pc hpc)).trans hst
    exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, by simp [sOut, reg32Set_length, hl32], hl64,
      rfl, rfl, reg32Get_set_same _ dst _ (by omega),
      fun r hr => ⟨reg32Get_set_ne _ dst r _ (by omega), rfl⟩⟩
  | .var nm =>
    intro fuel env renv nextReg dst ty ws v pre suf s hrel hnd hreg _ hcomp hev hpc hnh hnt hl32 hl64
    cases fuel with | zero => cases hev | succ f =>
    simp only [evalCoreExpr] at hev
    simp only [compileCoreExpr] at hcomp
    simp only [coreExprRegNeed] at hreg
    have hlook := coreEnvRel_lookup nm hrel
    cases hel : envLookup env nm with
    | none => rw [hel] at hev; cases hev
    | some ev =>
      rw [hel] at hev hlook; injection hev with hvEq; subst hvEq
      cases hrl : coreRegLookup renv nm with
      | none => rw [hrl] at hlook; exact False.elim hlook
      | some rp =>
        rcases rp with ⟨rty, r⟩; rw [hrl] at hlook hcomp
        rcases hlook with ⟨htyEq, hwf, htyOk, hrlt, hval⟩
        cases rty with
        | tyI64 =>
          injection hcomp with hp; injection hp with htEq hwEq; subst htEq; subst hwEq
          cases ev with
          | vInt k =>
            let w := encPhaseR .i64Or (reg6 dst) (reg6 r) (reg6 r)
            let sOut := { s with pc := pre.length + 1, regs64 := reg64Set s.regs64 dst (BitVec.ofInt 64 k) }
            have hst : stepPhaseWord w s = sOut := by
              rw [(stepPhaseWord_i64Bin .i64Or dst r r (by omega) (by omega) (by omega) s).2.2.2.2.2.2.1 rfl, hval, hpc]
              simp [sOut]
            have hE := (evalPhaseStream_step (pre ++ [w] ++ suf) s hnh hnt (by rw [hpc]; simp)
              (list_getD_at pre suf w s.pc hpc)).trans hst
            exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, hl32, by simp [sOut, reg64Set_length, hl64],
              rfl, hwf, reg64Get_set_same _ dst _ (by omega),
              fun j hj => ⟨rfl, reg64Get_set_ne _ dst j _ (by omega)⟩⟩
          | vBool _ | vF32 _ => simp [typeOfVal] at htyEq
        | tyBool =>
          injection hcomp with hp; injection hp with htEq hwEq; subst htEq; subst hwEq
          cases ev with
          | vBool b =>
            let w := encPhaseR .mov (reg6 dst) (reg6 r) 0#6
            let sOut := { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 dst (if b then 1#32 else 0#32) }
            have hst : stepPhaseWord w s = sOut := by
              rw [stepPhaseWord_mov dst r (by omega) (by omega) s, hval, hpc]
            have hE := (evalPhaseStream_step (pre ++ [w] ++ suf) s hnh hnt (by rw [hpc]; simp)
              (list_getD_at pre suf w s.pc hpc)).trans hst
            exact ⟨1, sOut, hE, by simp [sOut], hnh, hnt, by simp [sOut, reg32Set_length, hl32], hl64,
              rfl, rfl, reg32Get_set_same _ dst _ (by omega),
              fun j hj => ⟨reg32Get_set_ne _ dst j _ (by omega), rfl⟩⟩
          | vInt _ | vF32 _ => simp [typeOfVal] at htyEq
        | tyF32 => cases hcomp
  | .unOp op a =>
    intro fuel env renv nextReg dst ty ws v pre suf s hrel hnd hreg hsz hcomp hev hpc hnh hnt hl32 hl64
    cases fuel with | zero => cases hev | succ f =>
    simp only [coreExprSize] at hsz; simp only [coreExprRegNeed] at hreg
    simp only [evalCoreExpr] at hev
    cases haE : evalCoreExpr prog f env a with
    | trap => rw [haE] at hev; cases hev
    | outOfFuel => rw [haE] at hev; cases hev
    | ok av =>
      rw [haE] at hev
      simp only [compileCoreExpr] at hcomp
      cases op with
      | neg =>
        cases haC : compileCoreExpr renv dst a with
        | none => rw [haC] at hcomp; cases hcomp
        | some pa =>
          rcases pa with ⟨ta, wa⟩; rw [haC] at hcomp
          cases ta with
          | tyI64 =>
            injection hcomp with hp; injection hp with htyEq hwEq; subst htyEq; subst hwEq
            let w0 := encPhaseI .constI13 (reg6 (dst + 1)) 0#6 0#13
            let w1 := encPhaseR .convert (reg6 (dst + 1)) (reg6 (dst + 1)) 0#6
            let w2 := encPhaseR .i64Sub (reg6 dst) (reg6 (dst + 1)) (reg6 dst)
            rcases compileCoreExpr_sound prog a f env renv nextReg dst .tyI64 wa av pre ([w0, w1, w2] ++ suf) s
              hrel hnd (by omega) (by omega) haC haE hpc hnh hnt hl32 hl64 with
              ⟨ka, sa, hEa, hpcA, hnhA, hntA, hl32A, hl64A, htyA, _, hvalA, hpresA⟩
            cases av with
            | vInt k =>
              cases hrg : inI64Range (-k) with
              | false => simp [evalUnOp, checkedI64, hrg] at hev
              | true =>
                simp only [evalUnOp, checkedI64, hrg, ↓reduceIte] at hev; injection hev with hvEq; subst hvEq
                let full := pre ++ (wa ++ [w0, w1, w2]) ++ suf
                have hfullA : full = pre ++ wa ++ ([w0, w1, w2] ++ suf) := by simp [full, List.append_assoc]
                have hfull0 : full = (pre ++ wa) ++ [w0] ++ ([w1, w2] ++ suf) := by simp [full, List.append_assoc]
                have hfull1 : full = (pre ++ wa ++ [w0]) ++ [w1] ++ ([w2] ++ suf) := by simp [full, List.append_assoc]
                have hfull2 : full = (pre ++ wa ++ [w0, w1]) ++ [w2] ++ suf := by simp [full, List.append_assoc]
                let s1 := { sa with pc := pre.length + wa.length + 1, regs32 := reg32Set sa.regs32 (dst + 1) 0#32 }
                let s2 := { s1 with pc := pre.length + wa.length + 2, regs64 := reg64Set s1.regs64 (dst + 1) 0#64 }
                let s3 := { s2 with pc := pre.length + wa.length + 3, regs64 := reg64Set s2.regs64 dst (BitVec.ofInt 64 (-k)) }
                have hst0 : stepPhaseWord w0 sa = s1 := by
                  rw [stepPhaseWord_constI13 (dst + 1) 0#13 (by omega) sa, hpcA]; rfl
                have hst1 : stepPhaseWord w1 s1 = s2 := by
                  rw [stepPhaseWord_convert (dst + 1) (dst + 1) (by omega) (by omega) s1]
                  simp only [s1, s2, reg32Get_set_same _ (dst + 1) _ (by omega : dst + 1 < sa.regs32.length)]
                  rfl
                have hst2 : stepPhaseWord w2 s2 = s3 := by
                  rw [(stepPhaseWord_i64Bin .i64Sub dst (dst + 1) dst (by omega) (by omega) (by omega) s2).2.1 rfl]
                  have hvalA' : reg64Get sa.regs64 dst = BitVec.ofInt 64 k := hvalA
                  simp only [s2, s1, s3, reg64Get_set_same _ (dst + 1) _ (by omega : dst + 1 < sa.regs64.length),
                    reg64Get_set_ne _ (dst + 1) dst _ (by omega), hvalA']
                  have hneg : 0#64 - BitVec.ofInt 64 k = BitVec.ofInt 64 (-k) := by
                    rw [BitVec.ofInt_neg]; simp
                  rw [hneg]
                have hRun : evalPhaseStream full (ka + 1 + 1 + 1) s = s3 := by
                  rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                  have h1 : evalPhaseStream full ka s = sa := by rw [hfullA]; exact hEa
                  rw [h1]
                  have h2 := (evalPhaseStream_step full sa hnhA hntA (by rw [hpcA, hfull0]; simp)
                    (by rw [hfull0]; exact list_getD_at _ _ _ _ (by simp [hpcA]))).trans hst0
                  rw [h2]
                  have h3 := (evalPhaseStream_step full s1 hnhA hntA (by rw [hfull1]; simp [s1]; omega)
                    (by rw [hfull1]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hst1
                  rw [h3]
                  exact (evalPhaseStream_step full s2 hnhA hntA (by rw [hfull2]; simp [s2]; omega)
                    (by rw [hfull2]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hst2
                refine ⟨ka + 1 + 1 + 1, s3, hRun, by simp [s3, List.length_append]; omega,
                  hnhA, hntA, by simp [s3, s2, s1, reg32Set_length, hl32A],
                  by simp [s3, s2, s1, reg64Set_length, hl64A], rfl, hrg,
                  by simp only [CoreValInReg, s3]; exact reg64Get_set_same _ dst _ (by simp [s2, s1, reg64Set_length, hl64A]; omega),
                  fun r hr => ?_⟩
                have ⟨p32, p64⟩ := hpresA r hr
                refine ⟨?_, ?_⟩
                · simp only [s3, s2, s1]; rw [reg32Get_set_ne _ (dst + 1) r _ (by omega), p32]
                · simp only [s3, s2, s1]; rw [reg64Get_set_ne _ dst r _ (by omega), reg64Get_set_ne _ (dst + 1) r _ (by omega), p64]
            | vBool _ | vF32 _ => simp [typeOfVal] at htyA
          | tyBool | tyF32 => cases hcomp
      | not =>
        cases haC : compileCoreExpr renv dst a with
        | none => rw [haC] at hcomp; cases hcomp
        | some pa =>
          rcases pa with ⟨ta, wa⟩; rw [haC] at hcomp
          cases ta with
          | tyBool =>
            injection hcomp with hp; injection hp with htyEq hwEq; subst htyEq; subst hwEq
            let w0 := encPhaseI .i32Xori (reg6 dst) (reg6 dst) 1#13
            rcases compileCoreExpr_sound prog a f env renv nextReg dst .tyBool wa av pre ([w0] ++ suf) s
              hrel hnd (by omega) (by omega) haC haE hpc hnh hnt hl32 hl64 with
              ⟨ka, sa, hEa, hpcA, hnhA, hntA, hl32A, hl64A, htyA, _, hvalA, hpresA⟩
            cases av with
            | vBool b =>
              simp only [evalUnOp] at hev; injection hev with hvEq; subst hvEq
              let full := pre ++ (wa ++ [w0]) ++ suf
              have hfullA : full = pre ++ wa ++ ([w0] ++ suf) := by simp [full, List.append_assoc]
              have hfull0 : full = (pre ++ wa) ++ [w0] ++ suf := by simp [full, List.append_assoc]
              let s1 := { sa with pc := pre.length + wa.length + 1, regs32 := reg32Set sa.regs32 dst (if !b then 1#32 else 0#32) }
              have hxor : (if b then 1#32 else 0#32) ^^^ BitVec.signExtend 32 1#13 = (if !b then 1#32 else 0#32) := by
                cases b <;> decide
              have hst0 : stepPhaseWord w0 sa = s1 := by
                rw [stepPhaseWord_i32Xori dst dst 1#13 (by omega) (by omega) sa, hvalA, hxor, hpcA]
              have hRun : evalPhaseStream full (ka + 1) s = s1 := by
                rw [evalPhaseStream_add]
                have h1 : evalPhaseStream full ka s = sa := by rw [hfullA]; exact hEa
                rw [h1]
                exact (evalPhaseStream_step full sa hnhA hntA (by rw [hpcA, hfull0]; simp)
                  (by rw [hfull0]; exact list_getD_at _ _ _ _ (by simp [hpcA]))).trans hst0
              exact ⟨ka + 1, s1, hRun, by simp [s1]; omega, hnhA, hntA,
                by simp [s1, reg32Set_length, hl32A], hl64A, rfl, rfl,
                reg32Get_set_same _ dst _ (by omega),
                fun r hr => ⟨(reg32Get_set_ne _ dst r _ (by omega)).trans (hpresA r hr).1, (hpresA r hr).2⟩⟩
            | vInt _ | vF32 _ => simp [typeOfVal] at htyA
          | tyI64 | tyF32 => cases hcomp
  | .binOp op l r =>
    intro fuel env renv nextReg dst ty ws v pre suf s hrel hnd hreg hsz hcomp hev hpc hnh hnt hl32 hl64
    cases fuel with | zero => cases hev | succ f =>
    simp only [coreExprSize] at hsz; simp only [coreExprRegNeed] at hreg
    have hRegL := coreExprRegNeed_pos l
    have hRegR := coreExprRegNeed_pos r
    by_cases hNS : op ≠ .and ∧ op ≠ .or ∧ op ≠ .implies
    · rcases hNS with ⟨hA, hO, hI⟩
      rcases evalCoreExpr_binOp_nonShort prog f env op l r v hA hO hI hev with ⟨lv, rv, hlE, hrE, hbo⟩
      rcases compileCoreExpr_binOp_nonShort op renv dst l r ty ws hA hO hI hcomp with
        ⟨tl, tr, wl, wr, tail, hlC, hrC, htail, hws⟩
      subst hws
      have hRB : dst + coreExprRegNeed l ≤ 64 ∧ dst + 1 + coreExprRegNeed r ≤ 64 ∧ binOpTailRegCap op dst := by
        cases op <;> first | exact absurd rfl hA | exact absurd rfl hO | exact absurd rfl hI | (dsimp only [binOpTailRegCap] at hreg ⊢; omega)
      rcases compileCoreExpr_sound prog l f env renv nextReg dst tl wl lv pre (wr ++ tail ++ suf) s
        hrel hnd hRB.1 (by omega) hlC hlE hpc hnh hnt hl32 hl64 with
        ⟨kl, sl, hEl, hpcL, hnhL, hntL, hl32L, hl64L, htyL, hwfL, hvalL, hpresL⟩
      have hrel1 : CoreEnvRel nextReg env renv sl :=
        coreEnvRel_pres hrel (fun j hj => (hpresL j (by omega)).1) (fun j hj => (hpresL j (by omega)).2)
      rcases compileCoreExpr_sound prog r f env renv nextReg (dst + 1) tr wr rv (pre ++ wl) (tail ++ suf) sl
        hrel1 (by omega) hRB.2.1 (by omega) hrC hrE (by simp [hpcL]) hnhL hntL hl32L hl64L with
        ⟨kr, sr, hEr, hpcR, hnhR, hntR, hl32R, hl64R, htyR, hwfR, hvalR, hpresR⟩
      have hvL2 : CoreValInReg sr dst lv := by
        cases lv with
        | vInt k => simp only [CoreValInReg] at hvalL ⊢; rw [(hpresR dst (by omega)).2]; exact hvalL
        | vBool b => simp only [CoreValInReg] at hvalL ⊢; rw [(hpresR dst (by omega)).1]; exact hvalL
        | vF32 _ => exact hvalL
      rcases binOpTail_sound op dst tl tr ty tail (pre ++ wl ++ wr) suf lv rv v sr
        htail hbo hRB.2.2 htyL hwfL htyR hwfR hvL2 hvalR
        (by simp [hpcR]; omega) hnhR hntR hl32R hl64R with
        ⟨kt, st, hEt, hpcT, hnhT, hntT, hl32T, hl64T, htyT, hwfT, hvalT, hpresT⟩
      let full := pre ++ (wl ++ wr ++ tail) ++ suf
      have hfL : full = pre ++ wl ++ (wr ++ tail ++ suf) := by simp [full, List.append_assoc]
      have hfR : full = (pre ++ wl) ++ wr ++ (tail ++ suf) := by simp [full, List.append_assoc]
      have hfT : full = (pre ++ wl ++ wr) ++ tail ++ suf := by simp [full, List.append_assoc]
      refine ⟨kl + kr + kt, st, ?_, by simp [hpcT]; omega, hnhT, hntT, hl32T, hl64T, htyT, hwfT, hvalT,
        fun j hj => ⟨(hpresT j hj).1.trans ((hpresR j (by omega)).1.trans (hpresL j hj).1),
                     (hpresT j hj).2.trans ((hpresR j (by omega)).2.trans (hpresL j hj).2)⟩⟩
      change evalPhaseStream full (kl + kr + kt) s = st
      rw [evalPhaseStream_add, evalPhaseStream_add]
      have h1 : evalPhaseStream full kl s = sl := by rw [hfL]; exact hEl
      have h2 : evalPhaseStream full kr sl = sr := by rw [hfR]; exact hEr
      rw [h1, h2, hfT]; exact hEt
    simp only [evalCoreExpr] at hev
    simp only [compileCoreExpr] at hcomp
    cases op with
    | and =>
      dsimp only at hreg
      cases hlC : compileCoreExpr renv dst l with
      | none => rw [hlC] at hcomp; cases hcomp
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hlC] at hcomp
        cases tl with
        | tyBool =>
          cases hrC : compileCoreExpr renv dst r with
          | none => rw [hrC] at hcomp; cases hcomp
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hrC] at hcomp
            cases tr with
            | tyBool =>
              injection hcomp with hp; injection hp with htyEq hwEq; subst htyEq; subst hwEq
              have ⟨_, _, hwrLen, _⟩ := compileCoreExpr_props r renv dst .tyBool wr hrC (by omega)
              let wIf := encPhaseIf (reg6 dst) (BitVec.ofNat 19 (wr.length + 1))
              let wElse := encPhaseElse 1#25
              let wF := encPhaseI .constI13 (reg6 dst) 0#6 0#13
              let wEnd := encPhaseR .endOp 0#6 0#6 0#6
              let full := pre ++ (wl ++ [wIf] ++ wr ++ [wElse, wF, wEnd]) ++ suf
              cases hlE : evalCoreExpr prog f env l with
              | trap => rw [hlE] at hev; cases hev
              | outOfFuel => rw [hlE] at hev; cases hev
              | ok lv =>
                rw [hlE] at hev
                rcases compileCoreExpr_sound prog l f env renv nextReg dst .tyBool wl lv pre ([wIf] ++ wr ++ [wElse, wF, wEnd] ++ suf) s
                  hrel hnd (by omega) (by omega) hlC hlE hpc hnh hnt hl32 hl64 with
                  ⟨kl, sl, hEl, hpcL, hnhL, hntL, hl32L, hl64L, htyL, _, hvalL, hpresL⟩
                have hfullL : full = pre ++ wl ++ ([wIf] ++ wr ++ [wElse, wF, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullIf : full = (pre ++ wl) ++ [wIf] ++ (wr ++ [wElse, wF, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullR : full = (pre ++ wl ++ [wIf]) ++ wr ++ ([wElse, wF, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullElse : full = (pre ++ wl ++ [wIf] ++ wr) ++ [wElse] ++ ([wF, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullF : full = (pre ++ wl ++ [wIf] ++ wr ++ [wElse]) ++ [wF] ++ ([wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullEnd : full = (pre ++ wl ++ [wIf] ++ wr ++ [wElse, wF]) ++ [wEnd] ++ suf := by simp [full, List.append_assoc]
                cases lv with
                | vBool lb =>
                  cases lb with
                  | false =>
                    injection hev with hvEq; subst hvEq
                    let s1 := { sl with pc := pre.length + wl.length + wr.length + 2 }
                    let s2 := { s1 with pc := pre.length + wl.length + wr.length + 3, regs32 := reg32Set sl.regs32 dst 0#32 }
                    let s3 := { s2 with pc := pre.length + wl.length + wr.length + 4 }
                    have hstIf : stepPhaseWord wIf sl = s1 := by
                      rw [stepPhaseWord_ifOp dst (wr.length + 1) (by omega) (by omega) sl, hvalL, hpcL]
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, s1]; congr 1
                    have hstF : stepPhaseWord wF s1 = s2 := by
                      rw [stepPhaseWord_constI13 dst 0#13 (by omega) s1]
                      have hse : BitVec.signExtend 32 0#13 = 0#32 := rfl
                      rw [hse]
                    have hstEnd : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                    have hRun : evalPhaseStream full (kl + 1 + 1 + 1) s = s3 := by
                      rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                      have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                      rw [h1]
                      have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                        (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                      rw [h2]
                      have h3 := (evalPhaseStream_step full s1 hnhL hntL (by rw [hfullF]; simp [s1]; omega)
                        (by rw [hfullF]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hstF
                      rw [h3]
                      exact (evalPhaseStream_step full s2 hnhL hntL (by rw [hfullEnd]; simp [s2]; omega)
                        (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstEnd
                    exact ⟨kl + 1 + 1 + 1, s3, hRun, by simp [s3, List.length_append]; omega,
                      hnhL, hntL, by simp [s3, s2, reg32Set_length, hl32L], hl64L, rfl, rfl,
                      reg32Get_set_same _ dst _ (by omega),
                      fun j hj => ⟨(reg32Get_set_ne _ dst j _ (by omega)).trans (hpresL j hj).1, (hpresL j hj).2⟩⟩
                  | true =>
                    cases hrE : evalCoreExpr prog f env r with
                    | trap => rw [hrE] at hev; cases hev
                    | outOfFuel => rw [hrE] at hev; cases hev
                    | ok rv =>
                      rw [hrE] at hev
                      let s1 := { sl with pc := pre.length + wl.length + 1 }
                      have hstIf : stepPhaseWord wIf sl = s1 := by
                        rw [stepPhaseWord_ifOp dst (wr.length + 1) (by omega) (by omega) sl, hvalL, hpcL]
                        simp [s1]
                      have hrel1 : CoreEnvRel nextReg env renv s1 :=
                        coreEnvRel_pres hrel (fun r0 hr0 => (hpresL r0 (by omega)).1) (fun r0 hr0 => (hpresL r0 (by omega)).2)
                      rcases compileCoreExpr_sound prog r f env renv nextReg dst .tyBool wr rv (pre ++ wl ++ [wIf]) ([wElse, wF, wEnd] ++ suf) s1
                        hrel1 hnd (by omega) (by omega) hrC hrE (by simp [s1]; omega) hnhL hntL hl32L hl64L with
                        ⟨kr, sr, hEr, hpcR, hnhR, hntR, hl32R, hl64R, htyR, _, hvalR, hpresR⟩
                      cases rv with
                      | vBool rb =>
                        injection hev with hvEq; subst hvEq
                        let s2 := { sr with pc := pre.length + wl.length + wr.length + 3 }
                        let s3 := { s2 with pc := pre.length + wl.length + wr.length + 4 }
                        have hstElse : stepPhaseWord wElse sr = s2 := by
                          rw [stepPhaseWord_elseOp 1 (by decide) sr]; simp [s2, hpcR]; omega
                        have hstEnd : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                        have hRun : evalPhaseStream full (kl + 1 + kr + 1 + 1) s = s3 := by
                          rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                          have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                          rw [h1]
                          have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                            (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                          rw [h2]
                          have h3 : evalPhaseStream full kr s1 = sr := by rw [hfullR]; exact hEr
                          rw [h3]
                          have h4 := (evalPhaseStream_step full sr hnhR hntR (by rw [hpcR, hfullElse]; simp; omega)
                            (by rw [hfullElse]; exact list_getD_at _ _ _ _ (by simp [hpcR]; omega))).trans hstElse
                          rw [h4]
                          exact (evalPhaseStream_step full s2 hnhR hntR (by rw [hfullEnd]; simp [s2]; omega)
                            (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstEnd
                        exact ⟨kl + 1 + kr + 1 + 1, s3, hRun, by simp [s3, List.length_append]; omega,
                          hnhR, hntR, hl32R, hl64R, rfl, rfl, hvalR,
                          fun j hj => ⟨(hpresR j hj).1.trans (hpresL j hj).1, (hpresR j hj).2.trans (hpresL j hj).2⟩⟩
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyR
                | vInt _ | vF32 _ => simp [typeOfVal] at htyL
            | tyI64 | tyF32 => cases hcomp
        | tyI64 | tyF32 => cases hcomp
    | or =>
      dsimp only at hreg
      cases hlC : compileCoreExpr renv dst l with
      | none => rw [hlC] at hcomp; cases hcomp
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hlC] at hcomp
        cases tl with
        | tyBool =>
          cases hrC : compileCoreExpr renv dst r with
          | none => rw [hrC] at hcomp; cases hcomp
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hrC] at hcomp
            cases tr with
            | tyBool =>
              injection hcomp with hp; injection hp with htyEq hwEq; subst htyEq; subst hwEq
              have ⟨_, _, hwrLen, _⟩ := compileCoreExpr_props r renv dst .tyBool wr hrC (by omega)
              let wIf := encPhaseIf (reg6 dst) 2#19
              let wT := encPhaseI .constI13 (reg6 dst) 0#6 1#13
              let wElse := encPhaseElse (BitVec.ofNat 25 wr.length)
              let wEnd := encPhaseR .endOp 0#6 0#6 0#6
              let full := pre ++ (wl ++ [wIf, wT, wElse] ++ wr ++ [wEnd]) ++ suf
              cases hlE : evalCoreExpr prog f env l with
              | trap => rw [hlE] at hev; cases hev
              | outOfFuel => rw [hlE] at hev; cases hev
              | ok lv =>
                rw [hlE] at hev
                rcases compileCoreExpr_sound prog l f env renv nextReg dst .tyBool wl lv pre ([wIf, wT, wElse] ++ wr ++ [wEnd] ++ suf) s
                  hrel hnd (by omega) (by omega) hlC hlE hpc hnh hnt hl32 hl64 with
                  ⟨kl, sl, hEl, hpcL, hnhL, hntL, hl32L, hl64L, htyL, _, hvalL, hpresL⟩
                have hfullL : full = pre ++ wl ++ ([wIf, wT, wElse] ++ wr ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullIf : full = (pre ++ wl) ++ [wIf] ++ ([wT, wElse] ++ wr ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullT : full = (pre ++ wl ++ [wIf]) ++ [wT] ++ ([wElse] ++ wr ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullElse : full = (pre ++ wl ++ [wIf, wT]) ++ [wElse] ++ (wr ++ [wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullR : full = (pre ++ wl ++ [wIf, wT, wElse]) ++ wr ++ ([wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullEnd : full = (pre ++ wl ++ [wIf, wT, wElse] ++ wr) ++ [wEnd] ++ suf := by simp [full, List.append_assoc]
                cases lv with
                | vBool lb =>
                  cases lb with
                  | true =>
                    injection hev with hvEq; subst hvEq
                    let s1 := { sl with pc := pre.length + wl.length + 1 }
                    let s2 := { s1 with pc := pre.length + wl.length + 2, regs32 := reg32Set sl.regs32 dst 1#32 }
                    let s3 := { s2 with pc := pre.length + wl.length + 3 + wr.length }
                    let s4 := { s3 with pc := pre.length + wl.length + 4 + wr.length }
                    have hstIf : stepPhaseWord wIf sl = s1 := by
                      rw [stepPhaseWord_ifOp dst 2 (by omega) (by decide) sl, hvalL, hpcL]; simp [s1]
                    have hstT : stepPhaseWord wT s1 = s2 := by
                      rw [stepPhaseWord_constI13 dst 1#13 (by omega) s1]
                      have hse : BitVec.signExtend 32 1#13 = 1#32 := rfl
                      rw [hse]
                    have hstElse : stepPhaseWord wElse s2 = s3 := by
                      rw [stepPhaseWord_elseOp wr.length (by omega) s2]; simp only [s3, s2, s1]; congr 1; omega
                    have hstEnd : stepPhaseWord wEnd s3 = s4 := by
                      rw [stepPhaseWord_endOp s3]; simp only [s4, s3]; congr 1; omega
                    have hRun : evalPhaseStream full (kl + 1 + 1 + 1 + 1) s = s4 := by
                      rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                      have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                      rw [h1]
                      have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                        (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                      rw [h2]
                      have h3 := (evalPhaseStream_step full s1 hnhL hntL (by rw [hfullT]; simp [s1]; omega)
                        (by rw [hfullT]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hstT
                      rw [h3]
                      have h4 := (evalPhaseStream_step full s2 hnhL hntL (by rw [hfullElse]; simp [s2]; omega)
                        (by rw [hfullElse]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstElse
                      rw [h4]
                      exact (evalPhaseStream_step full s3 hnhL hntL (by rw [hfullEnd]; simp [s3]; omega)
                        (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [s3]; omega))).trans hstEnd
                    exact ⟨kl + 1 + 1 + 1 + 1, s4, hRun, by simp [s4, List.length_append]; omega,
                      hnhL, hntL, by simp [s4, s3, s2, reg32Set_length, hl32L], hl64L, rfl, rfl,
                      reg32Get_set_same _ dst _ (by omega),
                      fun j hj => ⟨(reg32Get_set_ne _ dst j _ (by omega)).trans (hpresL j hj).1, (hpresL j hj).2⟩⟩
                  | false =>
                    cases hrE : evalCoreExpr prog f env r with
                    | trap => rw [hrE] at hev; cases hev
                    | outOfFuel => rw [hrE] at hev; cases hev
                    | ok rv =>
                      rw [hrE] at hev
                      let s1 := { sl with pc := pre.length + wl.length + 3 }
                      have hstIf : stepPhaseWord wIf sl = s1 := by
                        rw [stepPhaseWord_ifOp dst 2 (by omega) (by decide) sl, hvalL, hpcL]
                        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, s1]
                      have hrel1 : CoreEnvRel nextReg env renv s1 :=
                        coreEnvRel_pres hrel (fun r0 hr0 => (hpresL r0 (by omega)).1) (fun r0 hr0 => (hpresL r0 (by omega)).2)
                      rcases compileCoreExpr_sound prog r f env renv nextReg dst .tyBool wr rv (pre ++ wl ++ [wIf, wT, wElse]) ([wEnd] ++ suf) s1
                        hrel1 hnd (by omega) (by omega) hrC hrE (by simp [s1]; omega) hnhL hntL hl32L hl64L with
                        ⟨kr, sr, hEr, hpcR, hnhR, hntR, hl32R, hl64R, htyR, _, hvalR, hpresR⟩
                      cases rv with
                      | vBool rb =>
                        injection hev with hvEq; subst hvEq
                        let s2 := { sr with pc := pre.length + wl.length + 4 + wr.length }
                        have hstEnd : stepPhaseWord wEnd sr = s2 := by
                          rw [stepPhaseWord_endOp sr]; simp only [s2, hpcR]; congr 1; simp; omega
                        have hRun : evalPhaseStream full (kl + 1 + kr + 1) s = s2 := by
                          rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                          have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                          rw [h1]
                          have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                            (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                          rw [h2]
                          have h3 : evalPhaseStream full kr s1 = sr := by rw [hfullR]; exact hEr
                          rw [h3]
                          exact (evalPhaseStream_step full sr hnhR hntR (by rw [hpcR, hfullEnd]; simp; omega)
                            (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [hpcR]; omega))).trans hstEnd
                        exact ⟨kl + 1 + kr + 1, s2, hRun, by simp [s2, List.length_append]; omega,
                          hnhR, hntR, hl32R, hl64R, rfl, rfl, hvalR,
                          fun j hj => ⟨(hpresR j hj).1.trans (hpresL j hj).1, (hpresR j hj).2.trans (hpresL j hj).2⟩⟩
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyR
                | vInt _ | vF32 _ => simp [typeOfVal] at htyL
            | tyI64 | tyF32 => cases hcomp
        | tyI64 | tyF32 => cases hcomp
    | implies =>
      dsimp only at hreg
      cases hlC : compileCoreExpr renv dst l with
      | none => rw [hlC] at hcomp; cases hcomp
      | some pl =>
        rcases pl with ⟨tl, wl⟩; rw [hlC] at hcomp
        cases tl with
        | tyBool =>
          cases hrC : compileCoreExpr renv dst r with
          | none => rw [hrC] at hcomp; cases hcomp
          | some pr =>
            rcases pr with ⟨tr, wr⟩; rw [hrC] at hcomp
            cases tr with
            | tyBool =>
              injection hcomp with hp; injection hp with htyEq hwEq; subst htyEq; subst hwEq
              have ⟨_, _, hwrLen, _⟩ := compileCoreExpr_props r renv dst .tyBool wr hrC (by omega)
              let wIf := encPhaseIf (reg6 dst) (BitVec.ofNat 19 (wr.length + 1))
              let wElse := encPhaseElse 1#25
              let wT := encPhaseI .constI13 (reg6 dst) 0#6 1#13
              let wEnd := encPhaseR .endOp 0#6 0#6 0#6
              let full := pre ++ (wl ++ [wIf] ++ wr ++ [wElse, wT, wEnd]) ++ suf
              cases hlE : evalCoreExpr prog f env l with
              | trap => rw [hlE] at hev; cases hev
              | outOfFuel => rw [hlE] at hev; cases hev
              | ok lv =>
                rw [hlE] at hev
                rcases compileCoreExpr_sound prog l f env renv nextReg dst .tyBool wl lv pre ([wIf] ++ wr ++ [wElse, wT, wEnd] ++ suf) s
                  hrel hnd (by omega) (by omega) hlC hlE hpc hnh hnt hl32 hl64 with
                  ⟨kl, sl, hEl, hpcL, hnhL, hntL, hl32L, hl64L, htyL, _, hvalL, hpresL⟩
                have hfullL : full = pre ++ wl ++ ([wIf] ++ wr ++ [wElse, wT, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullIf : full = (pre ++ wl) ++ [wIf] ++ (wr ++ [wElse, wT, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullR : full = (pre ++ wl ++ [wIf]) ++ wr ++ ([wElse, wT, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullElse : full = (pre ++ wl ++ [wIf] ++ wr) ++ [wElse] ++ ([wT, wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullT : full = (pre ++ wl ++ [wIf] ++ wr ++ [wElse]) ++ [wT] ++ ([wEnd] ++ suf) := by simp [full, List.append_assoc]
                have hfullEnd : full = (pre ++ wl ++ [wIf] ++ wr ++ [wElse, wT]) ++ [wEnd] ++ suf := by simp [full, List.append_assoc]
                cases lv with
                | vBool lb =>
                  cases lb with
                  | false =>
                    injection hev with hvEq; subst hvEq
                    let s1 := { sl with pc := pre.length + wl.length + wr.length + 2 }
                    let s2 := { s1 with pc := pre.length + wl.length + wr.length + 3, regs32 := reg32Set sl.regs32 dst 1#32 }
                    let s3 := { s2 with pc := pre.length + wl.length + wr.length + 4 }
                    have hstIf : stepPhaseWord wIf sl = s1 := by
                      rw [stepPhaseWord_ifOp dst (wr.length + 1) (by omega) (by omega) sl, hvalL, hpcL]
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, s1]; congr 1
                    have hstT : stepPhaseWord wT s1 = s2 := by
                      rw [stepPhaseWord_constI13 dst 1#13 (by omega) s1]
                      have hse : BitVec.signExtend 32 1#13 = 1#32 := rfl
                      rw [hse]
                    have hstEnd : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                    have hRun : evalPhaseStream full (kl + 1 + 1 + 1) s = s3 := by
                      rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                      have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                      rw [h1]
                      have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                        (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                      rw [h2]
                      have h3 := (evalPhaseStream_step full s1 hnhL hntL (by rw [hfullT]; simp [s1]; omega)
                        (by rw [hfullT]; exact list_getD_at _ _ _ _ (by simp [s1]; omega))).trans hstT
                      rw [h3]
                      exact (evalPhaseStream_step full s2 hnhL hntL (by rw [hfullEnd]; simp [s2]; omega)
                        (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstEnd
                    exact ⟨kl + 1 + 1 + 1, s3, hRun, by simp [s3, List.length_append]; omega,
                      hnhL, hntL, by simp [s3, s2, reg32Set_length, hl32L], hl64L, rfl, rfl,
                      reg32Get_set_same _ dst _ (by omega),
                      fun j hj => ⟨(reg32Get_set_ne _ dst j _ (by omega)).trans (hpresL j hj).1, (hpresL j hj).2⟩⟩
                  | true =>
                    cases hrE : evalCoreExpr prog f env r with
                    | trap => rw [hrE] at hev; cases hev
                    | outOfFuel => rw [hrE] at hev; cases hev
                    | ok rv =>
                      rw [hrE] at hev
                      let s1 := { sl with pc := pre.length + wl.length + 1 }
                      have hstIf : stepPhaseWord wIf sl = s1 := by
                        rw [stepPhaseWord_ifOp dst (wr.length + 1) (by omega) (by omega) sl, hvalL, hpcL]; simp [s1]
                      have hrel1 : CoreEnvRel nextReg env renv s1 :=
                        coreEnvRel_pres hrel (fun r0 hr0 => (hpresL r0 (by omega)).1) (fun r0 hr0 => (hpresL r0 (by omega)).2)
                      rcases compileCoreExpr_sound prog r f env renv nextReg dst .tyBool wr rv (pre ++ wl ++ [wIf]) ([wElse, wT, wEnd] ++ suf) s1
                        hrel1 hnd (by omega) (by omega) hrC hrE (by simp [s1]; omega) hnhL hntL hl32L hl64L with
                        ⟨kr, sr, hEr, hpcR, hnhR, hntR, hl32R, hl64R, htyR, _, hvalR, hpresR⟩
                      cases rv with
                      | vBool rb =>
                        injection hev with hvEq; subst hvEq
                        let s2 := { sr with pc := pre.length + wl.length + wr.length + 3 }
                        let s3 := { s2 with pc := pre.length + wl.length + wr.length + 4 }
                        have hstElse : stepPhaseWord wElse sr = s2 := by
                          rw [stepPhaseWord_elseOp 1 (by decide) sr]; simp [s2, hpcR]; omega
                        have hstEnd : stepPhaseWord wEnd s2 = s3 := by rw [stepPhaseWord_endOp s2]
                        have hRun : evalPhaseStream full (kl + 1 + kr + 1 + 1) s = s3 := by
                          rw [evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
                          have h1 : evalPhaseStream full kl s = sl := by rw [hfullL]; exact hEl
                          rw [h1]
                          have h2 := (evalPhaseStream_step full sl hnhL hntL (by rw [hpcL, hfullIf]; simp)
                            (by rw [hfullIf]; exact list_getD_at _ _ _ _ (by simp [hpcL]))).trans hstIf
                          rw [h2]
                          have h3 : evalPhaseStream full kr s1 = sr := by rw [hfullR]; exact hEr
                          rw [h3]
                          have h4 := (evalPhaseStream_step full sr hnhR hntR (by rw [hpcR, hfullElse]; simp; omega)
                            (by rw [hfullElse]; exact list_getD_at _ _ _ _ (by simp [hpcR]; omega))).trans hstElse
                          rw [h4]
                          exact (evalPhaseStream_step full s2 hnhR hntR (by rw [hfullEnd]; simp [s2]; omega)
                            (by rw [hfullEnd]; exact list_getD_at _ _ _ _ (by simp [s2]; omega))).trans hstEnd
                        exact ⟨kl + 1 + kr + 1 + 1, s3, hRun, by simp [s3, List.length_append]; omega,
                          hnhR, hntR, hl32R, hl64R, rfl, rfl, hvalR,
                          fun j hj => ⟨(hpresR j hj).1.trans (hpresL j hj).1, (hpresR j hj).2.trans (hpresL j hj).2⟩⟩
                      | vInt _ | vF32 _ => simp [typeOfVal] at htyR
                | vInt _ | vF32 _ => simp [typeOfVal] at htyL
            | tyI64 | tyF32 => cases hcomp
        | tyI64 | tyF32 => cases hcomp
    | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
    | lt | gt | le | ge | eq | ne =>
      exact absurd ⟨by decide, by decide, by decide⟩ hNS
  | .call _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp _; cases hcomp

end Wrela.Proof.LowerRefinementCoreExpr
