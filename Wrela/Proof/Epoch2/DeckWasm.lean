/-
Epoch 2 Fixed Host Kernel `deck.wasm` (`4 MiB`) & `WTZ3` Evaluator Proofs
(`Wrela.Proof.Epoch2.DeckWasm`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`:
sandbox masking + real decoded `emitDeckWasmV2Bytes` & `emitModal16WasmV2Bytes`
verification + total/exact/`-0.0`-free `WTZ3` proof).
Instantiates `VerifiedDeckWasmV2` directly over production `EmitAotWasm.runtimeDeckWasmV2Impl`.
-/

import Wrela.Spec.Epoch2.DeckWasm
import Wrela.Impl.Deck.EmitAotWasm

namespace Wrela.Proof.Epoch2.DeckWasm

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Impl.Deck.EmitAotWasm

private theorem sandbox_mask_bv (base off mask : BitVec 32)
    (hge : mask ≥ 3#32) (hlt : mask < 0xFFFFFFFF#32)
    (hpow : ((mask + 1#32) &&& mask) = 0#32) :
    (((base + off) &&& mask) &&& 0xFFFFFFFC#32).toNat + 4 ≤ mask.toNat + 1 := by
  have hgeN : 3 ≤ mask.toNat := BitVec.le_def.mp hge
  have hltN : mask.toNat < 0xFFFFFFFF := BitVec.lt_def.mp hlt
  have hm1 : (mask + 1#32).toNat = mask.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hzero : (mask.toNat + 1) &&& mask.toNat = 0 := by
    have h := congrArg BitVec.toNat hpow
    rw [BitVec.toNat_and, hm1, show (0#32).toNat = 0 from rfl] at h
    exact h
  have hmod3 : mask.toNat % 4 = 3 := by
    by_cases h3 : mask.toNat % 4 = 3
    · exact h3
    · exfalso
      have hdivEq : (mask.toNat + 1) >>> 2 = mask.toNat >>> 2 := by
        simp only [Nat.shiftRight_eq_div_pow]
        omega
      have hshr : ((mask.toNat + 1) &&& mask.toNat) >>> 2 = 0 := by rw [hzero]; rfl
      rw [Nat.shiftRight_and_distrib, hdivEq, Nat.and_self, Nat.shiftRight_eq_div_pow] at hshr
      omega
  have hzLe : ((base + off) &&& mask).toNat ≤ mask.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hyLe : (((base + off) &&& mask) &&& 0xFFFFFFFC#32).toNat ≤ ((base + off) &&& mask).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hyMod4 : (((base + off) &&& mask) &&& 0xFFFFFFFC#32).toNat % 4 = 0 := by
    have h1 := Nat.and_two_pow_sub_one_eq_mod (((base + off) &&& mask) &&& 0xFFFFFFFC#32).toNat 2
    have h2 : (((base + off) &&& mask) &&& 0xFFFFFFFC#32) &&& 3#32 = 0#32 := by
      rw [BitVec.and_assoc, show (0xFFFFFFFC#32 &&& 3#32) = 0#32 by decide, BitVec.and_zero]
    have h3 := congrArg BitVec.toNat h2
    rw [BitVec.toNat_and, show (3#32).toNat = 3 from rfl, show (0#32).toNat = 0 from rfl] at h3
    simp only [show 2 ^ 2 - 1 = 3 by decide] at h1
    omega
  omega

theorem deckMemByteOff_sandbox (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    SandboxContained (mask.toNat + 1) (deckMemByteOff base off mask).toNat 4 := by
  unfold isValidRegionMask at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  exact ⟨by decide, sandbox_mask_bv base off mask hm.1.1 hm.1.2 hm.2⟩

private theorem canonicalizeZero32_idem (x : BitVec 32) :
    canonicalizeZero32 (canonicalizeZero32 x) = canonicalizeZero32 x := by
  unfold canonicalizeZero32
  by_cases h : x = 0x80000000#32
  · subst h; decide
  · have hne : (x == 0x80000000#32) = false := beq_false_of_ne h
    simp [hne]

private theorem ite_none_eq_some {α : Type} {c : Bool} {b : Option α} {x : α}
    (h : (if c = true then none else b) = some x) : c = false ∧ b = some x := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

private theorem go_total_of_stream_valid
    (cert : RawCert) (inDiv : Bool) (hMask rDirty rUnf out : BitVec 8)
    (ws : List (BitVec 32)) (regs : Nat → BitVec 32) (lastOut : Option (BitVec 32))
    (hv : validateFluxV2StreamState.go .traceVm cert inDiv hMask rDirty rUnf ws = some out) :
    ∃ r, evalWtz3SpellRuntime.go regs lastOut ws = some r ∧ r = canonicalizeZero32 r := by
  induction ws generalizing hMask rDirty rUnf regs lastOut with
  | nil =>
    refine ⟨canonicalizeZero32 (lastOut.getD (canonicalizeZero32 (regs 0))), rfl, ?_⟩
    exact (canonicalizeZero32_idem _).symm
  | cons w rest ih =>
    unfold validateFluxV2StreamState.go at hv
    unfold evalWtz3SpellRuntime.go
    cases hdec : decodeFluxV2Word w with
    | none => rw [hdec] at hv; cases hv
    | some inst =>
      rw [hdec] at hv
      dsimp only at hv ⊢
      have ⟨_, h1⟩ := ite_none_eq_some hv
      have ⟨_, h2⟩ := ite_none_eq_some h1
      have ⟨_, h3⟩ := ite_none_eq_some h2
      rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
      dsimp only at h3 ⊢
      cases op
      all_goals dsimp only at h3 ⊢
      all_goals
        first
        | exact ih _ _ _ _ _ h3
        | (have ⟨_, h4⟩ := ite_none_eq_some h3
           first
           | exact ih _ _ _ _ _ h4
           | (have ⟨_, h5⟩ := ite_none_eq_some h4
              first
              | exact ih _ _ _ _ _ h5
              | (have ⟨_, h6⟩ := ite_none_eq_some h5
                 first
                 | exact ih _ _ _ _ _ h6
                 | (have ⟨_, h7⟩ := ite_none_eq_some h6
                    exact ih _ _ _ _ _ h7))))

private theorem go_exact_matches
    (ws : List (BitVec 32)) (regs : Nat → BitVec 32) (lastOut : Option (BitVec 32))
    (hlo : ∀ v, lastOut = some v → v = canonicalizeZero32 v)
    (hex : allExactWtz3Words ws = true) :
    evalWtz3SpellRuntime.go regs lastOut ws = evalWtz3TapeSpec.go regs lastOut ws := by
  induction ws generalizing regs lastOut with
  | nil =>
    unfold evalWtz3SpellRuntime.go evalWtz3TapeSpec.go
    cases lastOut with
    | none => simp [canonicalizeZero32_idem]
    | some v => simp [← hlo v rfl]
  | cons w rest ih =>
    unfold allExactWtz3Words at hex
    simp only [List.all_cons, Bool.and_eq_true] at hex
    rcases hex with ⟨hw, hrest⟩
    unfold evalWtz3SpellRuntime.go evalWtz3TapeSpec.go
    cases hdec : decodeFluxV2Word w with
    | none => simp [hdec] at hw
    | some inst =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
      cases op <;> simp only [isExactWtz3Op] at hw
      all_goals
        first
        | exact False.elim (Bool.false_ne_true hw)
        | (simp only [stepWtz3ExactWord, FluxV2Inst.writeReg]
           first
           | exact ih _ _ hlo hrest
           | (apply ih _ _ _ hrest
              intro v hv; injection hv with heq; subst heq
              exact (canonicalizeZero32_idem _).symm))

private def topValidCert : RawCert := {
  inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := true,
  divisorInterval := { lo := 1, hi := 2, finite := true }, hasExitNegZeroCan := true
}

private theorem go_stream_mono_top (cert : RawCert) (inDiv : Bool) (hMask rDirty rUnf out : BitVec 8)
    (ws : List (BitVec 32))
    (h : validateFluxV2StreamState.go .traceVm cert inDiv hMask rDirty rUnf ws = some out) :
    validateFluxV2StreamState.go .traceVm topValidCert inDiv hMask rDirty rUnf ws = some out := by
  induction ws generalizing hMask rDirty rUnf with
  | nil => exact h
  | cons w rest ih =>
    unfold validateFluxV2StreamState.go at h ⊢
    cases hdec : decodeFluxV2Word w with
    | none => rw [hdec] at h; cases h
    | some inst =>
      rw [hdec] at h
      dsimp only at h ⊢
      rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
      dsimp only at h ⊢
      have ⟨h1, hr1⟩ := ite_none_eq_some h
      have ⟨h2, hr2⟩ := ite_none_eq_some hr1
      have ⟨_, hr3⟩ := ite_none_eq_some hr2
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      have hTopSound : topValidCert.sound = true := rfl
      have hTopDom : topValidCert.domainsValid = true := rfl
      have hTopDiv : topValidCert.hasDivOp = true := rfl
      cases op
      all_goals
        cases rawBit <;>
          simp only [hTopSound, hTopDom, hTopDiv, Bool.not_false, Bool.not_true,
                     Bool.false_eq_true, Bool.and_true, Bool.or_true, ↓reduceIte] at hr3 ⊢
      all_goals
        first
        | exact ih _ _ _ hr3
        | (have ⟨hc1, h4⟩ := ite_none_eq_some hr3
           simp only [hc1, Bool.false_eq_true, ↓reduceIte]
           first
           | exact ih _ _ _ h4
           | (have ⟨hc2, h5⟩ := ite_none_eq_some h4
              simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              first
              | exact ih _ _ _ h5
              | (have ⟨hc3, h6⟩ := ite_none_eq_some h5
                 simp only [hc3, Bool.false_eq_true, ↓reduceIte]
                 first
                 | exact ih _ _ _ h6
                 | (have ⟨hc4, h7⟩ := ite_none_eq_some h6
                    simp only [hc4, Bool.false_eq_true, ↓reduceIte]
                    exact ih _ _ _ h7))))

private theorem validWtz3_mono_top (cert : RawCert) (ws : List (BitVec 32))
    (h : validWtz3SpellTape cert ws = true) :
    validWtz3SpellTape topValidCert ws = true := by
  unfold validWtz3SpellTape validateFluxV2Stream validateFluxV2StreamAux validateFluxV2StreamState at h ⊢
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
  rcases h with ⟨⟨hpos, hle⟩, ⟨out, hout⟩⟩
  refine ⟨⟨hpos, hle⟩, out, ?_⟩
  split at hout
  · cases hout
  · rename_i hok; simp only [hok]
    exact go_stream_mono_top cert false 0#8 0#8 0#8 out ws hout

theorem emitDeckWasmV2_under_24kib :
    emitDeckWasmV2Bytes.length ≤ targetDeckWasmRawBytes := by
  have hlen : emitDeckWasmV2Bytes.length = 5098 := by set_option maxRecDepth 65536 in rfl
  rw [hlen]; decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
private theorem decode_emitDeckWasmV2 :
    decodeWasmModuleV2 emitDeckWasmV2Bytes = some deckWasmV2Ast := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
private theorem decode_emitModal16WasmV2 :
    decodeWasmModuleV2 emitModal16WasmV2Bytes = some modal16WasmV2Ast := rfl

private def deckCheckFn (fn : WasmFunc) : Bool :=
  match deckWasmV2Ast.types[fn.typeIdx]? with
  | none => false
  | some ft =>
    match checkInstListV2 (epoch2FixedPages * wasmPageBytes) deckWasmV2Ast.types deckWasmV2Ast.funcs
            (ft.params ++ fn.locals) [ft.results] fn.body { vals := [], unr := false } with
    | some out => checkPolyEnd ft.results out
    | none => false

private theorem checkInstListV2_append (maxMem : Nat) (ts : List WasmFuncType) (fs : List WasmFunc)
    (locs : List WasmValType) (lbls : List (List WasmValType))
    (xs ys : List WasmInst) (ps ps1 : PolyStack)
    (hx : checkInstListV2 maxMem ts fs locs lbls xs ps = some ps1) :
    checkInstListV2 maxMem ts fs locs lbls (xs ++ ys) ps = checkInstListV2 maxMem ts fs locs lbls ys ps1 := by
  induction xs generalizing ps with
  | nil => unfold checkInstListV2 at hx; injection hx with heq; subst heq; rfl
  | cons i rest ih =>
    unfold checkInstListV2 at hx
    rw [List.cons_append]
    have hstep : checkInstListV2 maxMem ts fs locs lbls (i :: (rest ++ ys)) ps =
        match checkInstV2 maxMem ts fs locs lbls i ps with
        | none => none
        | some ps' => checkInstListV2 maxMem ts fs locs lbls (rest ++ ys) ps' := rfl
    rw [hstep]
    cases hi : checkInstV2 maxMem ts fs locs lbls i ps with
    | none => rw [hi] at hx; cases hx
    | some p' => rw [hi] at hx; exact ih p' hx

local macro "prove_deck_fn" fn:ident : tactic =>
  `(tactic| (
    unfold deckCheckFn $fn:ident
    simp [deckWasmV2Ast, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys, checkPolyEnd,
          WasmBlockType.resultTypes, memV2SimBase, memV2SimBytes, memV2UndoRingBase, memV2UndoRingCap,
          memV2GateBmBase, memV2MarkStackCap, memV2Snap0Base, memV2Snap1Base, memV2LruGenBase,
          memV2ScratchBase, memV2GpuRingBase, memV2UiCommitBase, maxWtz3SpellOps, qmcWeylAlpha1,
          canonicalEpoch2Layout, epoch2FixedPages, epoch2SimLines, epoch2CacheLineBytes, RegionLayout.simBytes]
    try decide))

set_option maxHeartbeats 2000000 in
private theorem checkFn0 : deckCheckFn deckV2AbiVersionFunc = true := by prove_deck_fn deckV2AbiVersionFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn1 : deckCheckFn deckV2InitFunc = true := by prove_deck_fn deckV2InitFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn2 : deckCheckFn deckV2SimWrite32Func = true := by prove_deck_fn deckV2SimWrite32Func
set_option maxHeartbeats 2000000 in
private theorem checkFn3 : deckCheckFn deckV2SimRead32Func = true := by prove_deck_fn deckV2SimRead32Func
set_option maxHeartbeats 2000000 in
private theorem checkFn4 : deckCheckFn deckV2SimMarkFunc = true := by prove_deck_fn deckV2SimMarkFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn5 : deckCheckFn deckV2SimRewindFunc = true := by prove_deck_fn deckV2SimRewindFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn6 : deckCheckFn deckV2SimHashLoFunc = true := by prove_deck_fn deckV2SimHashLoFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn7 : deckCheckFn deckV2SimHashHiFunc = true := by prove_deck_fn deckV2SimHashHiFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn8 : deckCheckFn deckV2LruAllocFunc = true := by prove_deck_fn deckV2LruAllocFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn9 : deckCheckFn deckV2LruValidFunc = true := by prove_deck_fn deckV2LruValidFunc
private theorem deck_types_eq :
    deckWasmV2Ast.types = [
      { params := [], results := [.i32] },
      { params := [.i32], results := [.i32] },
      { params := [.i32, .i32], results := [.i32] },
      { params := [.i32, .i32, .i32], results := [.i32] },
      { params := [.i32, .i32], results := [.i64] },
      { params := [], results := [.i64] },
      { params := [.i32, .i32, .i32, .i32], results := [.i32] }
    ] := rfl
private theorem deck_fn15_ty : (deckWasmV2Ast.funcs[15]?.map (·.typeIdx)) = some 1 := rfl
private theorem deck_fn16_ty : (deckWasmV2Ast.funcs[16]?.map (·.typeIdx)) = some 2 := rfl
private theorem deck_fn17_ty : (deckWasmV2Ast.funcs[17]?.map (·.typeIdx)) = some 1 := rfl
private theorem deck_fn15_get : deckWasmV2Ast.funcs[15]? = some deckV2ChkReadUlebFunc := rfl
private theorem deck_fn16_get : deckWasmV2Ast.funcs[16]? = some deckV2ChkExpectByteFunc := rfl
private theorem deck_fn17_get : deckWasmV2Ast.funcs[17]? = some deckV2ChkReadByteFunc := rfl

private theorem deck_chk_off1 : ¬(4194304 ≤ memV2ChkPosOff) := by decide
private theorem deck_chk_off2 : ¬(4194304 ≤ memV2ChkOkOff) := by decide
private theorem deck_chk_off0 : ¬(4194304 ≤ (0 : Nat)) := by decide

private theorem deck_bt_empty : (WasmBlockType.empty != WasmBlockType.empty) = false := rfl

local macro "prove_deck_fn_fast" fn:ident : tactic =>
  `(tactic| (
    have hi : (WasmValType.i32 == WasmValType.i32) = true := rfl
    have hPages : epoch2FixedPages * wasmPageBytes = 64 * 65536 := rfl
    unfold deckCheckFn $fn:ident
    rw [hPages, deck_types_eq]
    simp [emitLoadU8At, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, popPolyAny, pushPolyTys, checkPolyEnd,
          WasmBlockType.resultTypes, deck_chk_off0, deck_chk_off1, deck_chk_off2, deck_bt_empty, hi]))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem checkFn10 : deckCheckFn deckV2CheckAotWasmFunc = true := by
  have hi : (WasmValType.i32 == WasmValType.i32) = true := rfl
  have hImp : ∀ lbls,
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs
        [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        ([] :: [] :: [] :: lbls)
        emitCheckImportSec { vals := [], unr := false } = some { vals := [], unr := false } := by
    intro lbls
    rw [deck_types_eq]
    simp [emitCheckImportSec, chkGetPos, chkGetOk, chkFail, chkReadUleb,
          chkExpectByte, deck_fn15_get, deck_fn16_get,
          deckV2ChkReadUlebFunc, deckV2ChkExpectByteFunc,
          checkInstListV2, checkInstV2, popPolyTys, popPolyTy, popPolyAny,
          pushPolyTys, checkPolyEnd, WasmBlockType.resultTypes,
          deck_chk_off1, deck_chk_off2, deck_bt_empty, hi]
  have hCode : ∀ lbls,
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs
        [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        ([] :: [] :: [] :: lbls)
        emitCheckCodeSec { vals := [], unr := false } = some { vals := [], unr := false } := by
    intro lbls
    rw [deck_types_eq]
    simp [emitCheckCodeSec, chkGetPos, chkSetPos, chkGetOk, chkFail, chkReadUleb,
          chkReadByte, chkSkipSleb, chkPushNonZero, chkResetBase, chkEq7Any, deck_fn15_get, deck_fn17_get,
          deckV2ChkReadUlebFunc, deckV2ChkReadByteFunc,
          checkInstListV2, checkInstV2, popPolyTys, popPolyTy,
          pushPolyTys, checkPolyEnd, WasmBlockType.resultTypes,
          deck_chk_off1, deck_chk_off2, deck_bt_empty, hi]
  unfold deckCheckFn deckV2CheckAotWasmFunc
  have hPages : epoch2FixedPages * wasmPageBytes = 64 * 65536 := rfl
  rw [hPages, deck_types_eq]
  rw [deck_types_eq] at hImp hCode
  simp [chkGetPos, chkSetPos, chkGetOk, chkFail, chkReadUleb, chkExpectByte, chkReadByte,
        deck_fn15_get, deck_fn16_get, deck_fn17_get,
        deckV2ChkReadUlebFunc, deckV2ChkExpectByteFunc, deckV2ChkReadByteFunc,
        checkInstListV2, checkInstV2, popPolyTys, popPolyTy, popPolyAny, pushPolyTys,
        checkPolyEnd, WasmBlockType.resultTypes,
        deck_chk_off1, deck_chk_off2, deck_bt_empty, hImp, hCode, hi]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
private theorem checkFn11 : deckCheckFn deckV2Wtz3EvalFunc = true := by prove_deck_fn deckV2Wtz3EvalFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn12 : deckCheckFn deckV2TickRenderFunc = true := by
  unfold deckCheckFn deckV2TickRenderFunc
  have hTy : deckWasmV2Ast.types[3]? = some { params := [.i32, .i32, .i32], results := [.i32] } := rfl
  have hPages : epoch2FixedPages * wasmPageBytes = 64 * 65536 := rfl
  rw [hTy, hPages]
  simp only [List.append_nil]
  have hChunk : ∀ (addr : Nat) (opCode uboOff upBytes bpr rMask wMask : BitVec 32)
      (a0 a1 : List WasmInst),
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs [.i32, .i32, .i32] [[.i32]] a0 { vals := [some .i32], unr := false } = some { vals := [some .i32, some .i32], unr := false } →
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs [.i32, .i32, .i32] [[.i32]] a1 { vals := [some .i32], unr := false } = some { vals := [some .i32, some .i32], unr := false } →
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs [.i32, .i32, .i32] [[.i32]]
        (emitRingWordAst addr opCode uboOff upBytes bpr rMask wMask a0 a1)
        { vals := [], unr := false } = some { vals := [], unr := false } := by
    intro addr opCode uboOff upBytes bpr rMask wMask a0 a1 ha0 ha1
    unfold emitRingWordAst
    simp only [List.append_assoc]
    rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [some .i32], unr := false }
          (by simp [checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys]; rfl)]
    rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [some .i32, some .i32], unr := false } ha0]
    rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [some .i32], unr := false }
          (by simp [checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys]; rfl)]
    rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [some .i32, some .i32], unr := false } ha1]
    simp [checkInstListV2, checkInstV2, popPolyTys, popPolyTy]; rfl
  have h1 : ∀ (c : BitVec 32),
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs [.i32, .i32, .i32] [[.i32]] [.i32Const c] { vals := [some .i32], unr := false } =
        some { vals := [some .i32, some .i32], unr := false } := fun _ => rfl
  have h2 : ∀ (i : Nat), i < 3 →
      checkInstListV2 (64 * 65536) deckWasmV2Ast.types deckWasmV2Ast.funcs [.i32, .i32, .i32] [[.i32]] [.localGet i] { vals := [some .i32], unr := false } =
        some { vals := [some .i32, some .i32], unr := false } := by
    intro i hi; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  simp only [List.append_assoc]
  rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [], unr := false } (hChunk _ _ _ _ _ _ _ _ _ (h2 0 (by decide)) (h2 1 (by decide)))]
  rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [], unr := false } (hChunk _ _ _ _ _ _ _ _ _ (h2 0 (by decide)) (h2 2 (by decide)))]
  rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [], unr := false } (hChunk _ _ _ _ _ _ _ _ _ (h1 _) (h1 _))]
  rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [], unr := false } (hChunk _ _ _ _ _ _ _ _ _ (h1 _) (h1 _))]
  rw [checkInstListV2_append _ _ _ _ _ _ _ _ { vals := [], unr := false } (hChunk _ _ _ _ _ _ _ _ _ (h1 _) (h1 _))]
  simp [deckWasmV2Ast, deckV2SimWrite32Func, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys,
        popPolyAny, checkPolyEnd]
  decide
set_option maxHeartbeats 2000000 in
private theorem checkFn13 : deckCheckFn phiV2LoFunc = true := by prove_deck_fn phiV2LoFunc
set_option maxHeartbeats 2000000 in
private theorem checkFn14 : deckCheckFn phiV2HiFunc = true := by prove_deck_fn phiV2HiFunc
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem checkFn15 : deckCheckFn deckV2ChkReadUlebFunc = true := by prove_deck_fn_fast deckV2ChkReadUlebFunc
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem checkFn16 : deckCheckFn deckV2ChkExpectByteFunc = true := by prove_deck_fn_fast deckV2ChkExpectByteFunc
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
private theorem checkFn17 : deckCheckFn deckV2ChkReadByteFunc = true := by prove_deck_fn_fast deckV2ChkReadByteFunc

private theorem all_of_check {α : Type} (p q : α → Bool) (xs : List α)
    (heq : ∀ x, p x = q x) (hq : xs.all q = true) : xs.all p = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hq ⊢
    exact ⟨by rw [heq]; exact hq.1, ih hq.2⟩

private theorem checkStatic_deckWasmV2 :
    checkStaticModuleV2 deckWasmV2Ast = true := by
  unfold checkStaticModuleV2 checkStaticModuleWithPagesV2
  dsimp only
  have hList : deckWasmV2Ast.funcs = [
      deckV2AbiVersionFunc, deckV2InitFunc, deckV2SimWrite32Func, deckV2SimRead32Func,
      deckV2SimMarkFunc, deckV2SimRewindFunc, deckV2SimHashLoFunc, deckV2SimHashHiFunc,
      deckV2LruAllocFunc, deckV2LruValidFunc, deckV2CheckAotWasmFunc, deckV2Wtz3EvalFunc,
      deckV2TickRenderFunc, phiV2LoFunc, phiV2HiFunc,
      deckV2ChkReadUlebFunc, deckV2ChkExpectByteFunc, deckV2ChkReadByteFunc] := rfl
  have hDeckAll : deckWasmV2Ast.funcs.all deckCheckFn = true := by
    rw [hList]
    simp only [List.all_cons, List.all_nil, checkFn0, checkFn1, checkFn2, checkFn3, checkFn4,
      checkFn5, checkFn6, checkFn7, checkFn8, checkFn9, checkFn10, checkFn11, checkFn12,
      checkFn13, checkFn14, checkFn15, checkFn16, checkFn17, Bool.and_true]
  have hFuncs :
      (deckWasmV2Ast.funcs.all fun fn =>
        match deckWasmV2Ast.types[fn.typeIdx]? with
        | none => false
        | some ft =>
          match checkInstListV2 (epoch2FixedPages * wasmPageBytes) deckWasmV2Ast.types deckWasmV2Ast.funcs
                  (ft.params ++ fn.locals) [ft.results] fn.body { vals := [], unr := false } with
          | some out => checkPolyEnd ft.results out
          | none => false) = true :=
    all_of_check _ deckCheckFn deckWasmV2Ast.funcs (fun _ => rfl) hDeckAll
  rw [Bool.and_eq_true]
  exact ⟨by decide, hFuncs⟩

set_option maxHeartbeats 2000000 in
theorem verifiedDeckWasmV2Witness : VerifiedDeckWasmV2 runtimeDeckWasmV2Impl := {
  kernelDescWf        := by
    unfold runtimeDeckWasmV2Impl DeckKernelDesc.wf
    have hl1 : emitDeckWasmV2Bytes.length = 5098 := by set_option maxRecDepth 65536 in rfl
    have hl2 : emitModal16WasmV2Bytes.length = 226 := by set_option maxRecDepth 65536 in rfl
    simp only [hl1, hl2]; decide
  deckBinaryVerified  := by
    unfold runtimeDeckWasmV2Impl deckBinaryMatchesDesc
    rw [decode_emitDeckWasmV2]
    dsimp only
    rw [checkStatic_deckWasmV2]
    decide
  modal16Verified     := by
    unfold runtimeDeckWasmV2Impl modal16BinaryValid
    rw [decode_emitModal16WasmV2]
    unfold checkStaticModuleWithPagesV2
    simp [modal16WasmV2Ast, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys, checkPolyEnd,
          WasmBlockType.resultTypes]
    decide
  maskAddrMatches     := fun _ _ _ => rfl
  memSandboxContained := deckMemByteOff_sandbox
  spellHandleMatches  := fun _ _ => rfl
  wtz3RejectsInvalid  := by
    intro cert ws x y hinv
    unfold runtimeDeckWasmV2Impl evalWtz3SpellRuntime
    simp [hinv]
  wtz3TotalOnValid    := by
    intro cert ws x y hval
    unfold runtimeDeckWasmV2Impl evalWtz3SpellRuntime
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold validWtz3SpellTape validateFluxV2Stream validateFluxV2StreamAux validateFluxV2StreamState at hval
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hval
    rcases hval with ⟨_, ⟨out, hout⟩⟩
    split at hout
    · cases hout
    · rcases go_total_of_stream_valid cert false 0#8 0#8 0#8 out ws
        (fun i => if i == 0 then x else if i == 1 then y else 0#32) none hout with ⟨r, hr, _⟩
      rw [hr]; rfl
  wtz3ExactMatches    := by
    intro cert ws x y hval hex
    unfold runtimeDeckWasmV2Impl evalWtz3SpellRuntime evalWtz3TapeSpec
    simp only [hval, hex, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact go_exact_matches ws (fun i => if i == 0 then x else if i == 1 then y else 0#32) none
      (fun _ h => by cases h) hex
  wtz3NoNegZeroEscape := by
    intro cert ws x y out hout
    unfold runtimeDeckWasmV2Impl evalWtz3SpellRuntime at hout
    by_cases hval : validWtz3SpellTape cert ws = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      unfold validWtz3SpellTape validateFluxV2Stream validateFluxV2StreamAux validateFluxV2StreamState at hval
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hval
      rcases hval with ⟨_, ⟨dOut, hdOut⟩⟩
      split at hdOut
      · cases hdOut
      · rcases go_total_of_stream_valid cert false 0#8 0#8 0#8 dOut ws
          (fun i => if i == 0 then x else if i == 1 then y else 0#32) none hdOut with ⟨r, hr, hcan⟩
        rw [hr] at hout; injection hout with heq; subst heq; exact hcan
    · have hvalF : validWtz3SpellTape cert ws = false := Bool.eq_false_iff.mpr hval
      simp [hvalF] at hout
  obsWtz3Det          := by
    intro cert ws x y out hout _
    unfold runtimeDeckWasmV2Impl evalWtz3SpellRuntime at hout ⊢
    by_cases hval : validWtz3SpellTape cert ws = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      have htop : validWtz3SpellTape topValidCert ws = true := validWtz3_mono_top cert ws hval
      change (match (if !validWtz3SpellTape topValidCert ws then none else evalWtz3SpellRuntime.go _ none ws) with
        | some o => [o] | none => []) = [out]
      simp only [htop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hout]
    · have hvalF : validWtz3SpellTape cert ws = false := Bool.eq_false_iff.mpr hval
      simp [hvalF] at hout
}

end Wrela.Proof.Epoch2.DeckWasm
