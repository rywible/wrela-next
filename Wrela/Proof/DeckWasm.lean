/-
`DeckIR` Byte-Level Refinement Proofs (`Wrela.Proof.DeckWasm`).

Verified-SAT Tier (`bv_decide` on 32-bit LE codec + structural proof of
`evalWasmBytes (emitDeckStream ops) st = some (evalDeckIR ops st)` for ALL `ops` and `st`).
-/

import Std.Tactic.BVDecide
import Wrela.Spec.DeckWasm

namespace Wrela.Proof.DeckWasm

open Wrela.Spec.Genesis
open Wrela.Spec.DeckWasm

private theorem bv32_le_roundtrip (v : BitVec 32) :
    let b0 := (v &&& 0xFF#32).truncate 8
    let b1 := ((v >>> 8) &&& 0xFF#32).truncate 8
    let b2 := ((v >>> 16) &&& 0xFF#32).truncate 8
    let b3 := ((v >>> 24) &&& 0xFF#32).truncate 8
    b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
    (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) = v := by
  bv_decide

private theorem ofNat_toNat_u8_eq (v : BitVec 32) :
    BitVec.ofNat 32 (v &&& 0xFF#32).toNat.toUInt8.toNat = ((v &&& 0xFF#32).truncate 8).zeroExtend 32 := by
  have hlt : (v &&& 0xFF#32).toNat < 256 := by
    have : (v &&& 0xFF#32).toNat ≤ (0xFF#32).toNat := Nat.and_le_right
    have h255 : (0xFF#32).toNat = 255 := rfl
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', BitVec.toNat_ofNat, BitVec.zeroExtend,
             BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
             Nat.mod_eq_of_lt (by omega : (v &&& 0xFF#32).toNat < 2 ^ 32)]

theorem decBv32LE_encBv32LE (v : BitVec 32) (rest : List UInt8) :
    decBv32LE (encBv32LE v ++ rest) = some (v, rest) := by
  unfold encBv32LE decBv32LE
  simp only [List.cons_append, List.nil_append]
  congr 2
  rw [ofNat_toNat_u8_eq v, ofNat_toNat_u8_eq (v >>> 8),
      ofNat_toNat_u8_eq (v >>> 16), ofNat_toNat_u8_eq (v >>> 24)]
  exact bv32_le_roundtrip v

theorem decodeDeckOp_encodeDeckOp (op : DeckIR) (rest : List UInt8) :
    decodeDeckOp (encodeDeckOp op ++ rest) = some (op, rest) := by
  cases op with
  | nop => rfl
  | i32Const v =>
    unfold encodeDeckOp decodeDeckOp
    simp only [List.cons_append, decBv32LE_encBv32LE, Option.map_some]
  | localGet i => rfl
  | localSet i => rfl
  | i32Add => rfl
  | i32Sub => rfl
  | i32Mul => rfl
  | i32And => rfl
  | i32Or => rfl
  | i32Xor => rfl
  | i32Shl => rfl
  | i32ShrU => rfl
  | i32Load off =>
    unfold encodeDeckOp decodeDeckOp
    simp only [List.cons_append, decBv32LE_encBv32LE, Option.map_some]
    have hEq : off.toBitVec.toNat.toUInt32 = off := UInt32.ofNat_toNat
    rw [hEq]
  | i32Store off =>
    unfold encodeDeckOp decodeDeckOp
    simp only [List.cons_append, decBv32LE_encBv32LE, Option.map_some]
    have hEq : off.toBitVec.toNat.toUInt32 = off := UInt32.ofNat_toNat
    rw [hEq]
  | selectExact => rfl

private theorem encodeDeckOp_pos (op : DeckIR) : 0 < (encodeDeckOp op).length := by
  cases op <;> simp [encodeDeckOp, encBv32LE]

private theorem parseDeckStreamAux_emit (ops : List DeckIR) (fuel : Nat)
    (hfuel : (emitDeckStream ops).length < fuel) :
    parseDeckStreamAux fuel (emitDeckStream ops) = some ops := by
  induction ops generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons op rest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold emitDeckStream at hfuel ⊢
      simp only [List.foldr_cons] at hfuel ⊢
      have hpos := encodeDeckOp_pos op
      have hne : encodeDeckOp op ++ emitDeckStream rest ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp only [List.length_append, List.length_nil] at hlen
        omega
      change parseDeckStreamAux (f + 1) (encodeDeckOp op ++ emitDeckStream rest) = some (op :: rest)
      cases hbytes : encodeDeckOp op ++ emitDeckStream rest with
      | nil => exact absurd hbytes hne
      | cons b bs =>
        unfold parseDeckStreamAux
        rw [← hbytes, decodeDeckOp_encodeDeckOp op (emitDeckStream rest)]
        dsimp only
        rw [List.length_append] at hfuel
        have hf' : (emitDeckStream rest).length < f := by
          change (List.foldr (fun op acc => encodeDeckOp op ++ acc) [] rest).length < f
          omega
        rw [ih f hf']
        rfl

/-- Main `DeckIR` Byte-Level Refinement Theorem:
    `evalWasmBytes (emitDeckStream ops) st = some (evalDeckIR ops st)` for ALL `ops` and `st`. -/
theorem evalWasmBytes_emitDeckStream (ops : List DeckIR) (st : DeckEvalState) :
    evalWasmBytes (emitDeckStream ops) st = some (evalDeckIR ops st) := by
  unfold evalWasmBytes parseDeckStream
  rw [parseDeckStreamAux_emit ops ((emitDeckStream ops).length + 1) (Nat.lt_succ_self _)]
  rfl

def refDeckWasmImpl : DeckWasmImpl := {
  emit := emitDeckStream
  evalBytes := evalWasmBytes
  observe := fun st => {
    memImage := [], outputWords := st.stack, simHash := 0#128, stepsUsed := st.stack.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
  }
}

theorem verifiedDeckWasmWitness : VerifiedDeckWasm refDeckWasmImpl := {
  emitEvalExact := evalWasmBytes_emitDeckStream
  obsMatchesStack := fun _ => rfl
  selectExactDet := by
    intro a b c st _
    rfl
}

end Wrela.Proof.DeckWasm
