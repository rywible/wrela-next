/-
Epoch 2 Dual-RVSDG / HBL Tile Translation Validation & Ring 2 PGO MDT Bisimulation Proofs
(`Wrela.Proof.Epoch2.CompilerTV`).

Verified-SAT Tier (`bv_decide` for `4 B` `FluxV2` field round-trip + Pure-Kernel induction,
`0` sorry, `0` custom axioms).
Instantiates `VerifiedCompilerTvV2` directly over production `HblTile.runtimeCompilerTvV2Impl`,
proving:
- Symbolic associative tree-height reduction soundness (`treeEqSound`) over arbitrary `env : Nat → Int`.
- Outward-rounded per-brick affine-interval pruning `Genesis.EnclosureSound` (`pruneMinEncloses`, `pruneMaxEncloses`).
- Genuine Ring 2 PGO MDT bisimulation (`mdtBisimExact` without `sourceBody = body`, proving
  `evalMdtStream` invariance under `.nop` stripping & commutative operand canonicalization!).
-/

import Std.Tactic.BVDecide
import Wrela.Spec.Epoch2.CompilerTV
import Wrela.Impl.Ir.HblTile

namespace Wrela.Proof.Epoch2.CompilerTV

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Impl.Ir.HblTile

-- ---- Section 1: Lawful `BEq` Helpers & Symbolic Associative Tree-Height Soundness ----

private theorem assocOp_beq_refl (op : AssocReduceOp) : (op == op) = true := by
  cases op <;> rfl

private theorem assocOp_eq_of_beq {a b : AssocReduceOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem reduceTree_beq_refl (t : ReduceTree) : (t == t) = true := by
  induction t with
  | lit v => exact beq_self_eq_true v
  | var i => exact beq_self_eq_true i
  | node op l r ihl ihr =>
    show (op == op && (l == l && r == r)) = true
    rw [assocOp_beq_refl, ihl, ihr]; rfl

private theorem reduceTree_eq_of_beq : ∀ {t1 t2 : ReduceTree}, (t1 == t2) = true → t1 = t2
  | .lit a, .lit b, h => by
    have : a = b := eq_of_beq (by exact h)
    rw [this]
  | .var a, .var b, h => by
    have : a = b := eq_of_beq (by exact h)
    rw [this]
  | .node op1 l1 r1, .node op2 l2 r2, h => by
    have h' : (op1 == op2 && (l1 == l2 && r1 == r2)) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [assocOp_eq_of_beq h'.1, reduceTree_eq_of_beq h'.2.1, reduceTree_eq_of_beq h'.2.2]
  | .lit _, .var _, h | .lit _, .node _ _ _, h
  | .var _, .lit _, h | .var _, .node _ _ _, h
  | .node _ _ _, .lit _, h | .node _ _ _, .var _, h => by cases h

private theorem listReduceTree_eq_of_beq :
    ∀ {xs ys : List ReduceTree}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | x :: xt, y :: yt, h => by
    have h' : ((x == y) && (xt == yt)) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [reduceTree_eq_of_beq h'.1, listReduceTree_eq_of_beq h'.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem listReduceTree_beq_refl : ∀ (xs : List ReduceTree), (xs == xs) = true
  | [] => rfl
  | x :: xt => by
    show ((x == x) && (xt == xt)) = true
    rw [reduceTree_beq_refl, listReduceTree_beq_refl]; rfl

private theorem evalAssocOp_assoc (op : AssocReduceOp) (a b c : Int) :
    evalAssocOp op (evalAssocOp op a b) c = evalAssocOp op a (evalAssocOp op b c) := by
  cases op with
  | i32Add => simp only [evalAssocOp]; omega
  | minOp =>
    simp only [evalAssocOp]
    by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> simp [h1, h2, h3] <;> omega
  | maxOp =>
    simp only [evalAssocOp]
    by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;> simp [h1, h2, h3] <;> omega

private def foldNonEmpty (op : AssocReduceOp) (env : Nat → Int) : List ReduceTree → Int → Int
  | [], acc => acc
  | t :: ts, acc => foldNonEmpty op env ts (evalAssocOp op acc (evalReduceTree env t))

private theorem foldNonEmpty_append (op : AssocReduceOp) (env : Nat → Int)
    (xs ys : List ReduceTree) (acc : Int) :
    foldNonEmpty op env (xs ++ ys) acc = foldNonEmpty op env ys (foldNonEmpty op env xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => exact ih (evalAssocOp op acc (evalReduceTree env x))

private theorem foldNonEmpty_shift (op : AssocReduceOp) (env : Nat → Int)
    (xs : List ReduceTree) (a b : Int) :
    foldNonEmpty op env xs (evalAssocOp op a b) = evalAssocOp op a (foldNonEmpty op env xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    unfold foldNonEmpty
    rw [evalAssocOp_assoc, ih]

private def evalFlat (op : AssocReduceOp) (env : Nat → Int) : List ReduceTree → Option Int
  | [] => none
  | t :: ts => some (foldNonEmpty op env ts (evalReduceTree env t))

private theorem evalFlat_append (op : AssocReduceOp) (env : Nat → Int)
    (xs ys : List ReduceTree) (vx vy : Int)
    (hx : evalFlat op env xs = some vx) (hy : evalFlat op env ys = some vy) :
    evalFlat op env (xs ++ ys) = some (evalAssocOp op vx vy) := by
  cases xs with
  | nil => cases hx
  | cons x xt =>
    cases ys with
    | nil => cases hy
    | cons y yt =>
      unfold evalFlat at hx hy ⊢
      injection hx with hvx
      injection hy with hvy
      subst hvx; subst hvy
      rw [List.cons_append]
      dsimp only
      rw [foldNonEmpty_append]
      have hStep : foldNonEmpty op env (y :: yt) (foldNonEmpty op env xt (evalReduceTree env x)) =
          foldNonEmpty op env yt (evalAssocOp op (foldNonEmpty op env xt (evalReduceTree env x)) (evalReduceTree env y)) := rfl
      rw [hStep, foldNonEmpty_shift]

private theorem evalFlat_flattenAssoc (op : AssocReduceOp) (env : Nat → Int) (t : ReduceTree) :
    evalFlat op env (flattenAssoc op t) = some (evalReduceTree env t) := by
  induction t with
  | lit v => rfl
  | var i => rfl
  | node op' l r ihl ihr =>
    unfold flattenAssoc
    cases heq : (op' == op) with
    | false => rfl
    | true =>
      have hop : op' = op := assocOp_eq_of_beq heq
      subst hop
      exact evalFlat_append op' env (flattenAssoc op' l) (flattenAssoc op' r)
        (evalReduceTree env l) (evalReduceTree env r) ihl ihr

private theorem checkAssocTreeEq_sound (t1 t2 : ReduceTree) (env : Nat → Int)
    (h : checkAssocTreeEq t1 t2 = true) : evalReduceTree env t1 = evalReduceTree env t2 := by
  unfold checkAssocTreeEq at h
  cases heq : (t1 == t2) with
  | true => rw [reduceTree_eq_of_beq heq]
  | false =>
    rw [heq] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases t1 with
    | lit _ | var _ => cases h
    | node op1 l1 r1 =>
      cases t2 with
      | lit _ | var _ => cases h
      | node op2 l2 r2 =>
        simp only [Bool.and_eq_true] at h
        have hop : op1 = op2 := assocOp_eq_of_beq h.1
        subst hop
        have hflat : flattenAssoc op1 (.node op1 l1 r1) = flattenAssoc op1 (.node op1 l2 r2) :=
          listReduceTree_eq_of_beq h.2
        have h1 := evalFlat_flattenAssoc op1 env (.node op1 l1 r1)
        have h2 := evalFlat_flattenAssoc op1 env (.node op1 l2 r2)
        rw [hflat] at h1
        rw [h1] at h2
        injection h2

private theorem flattenAssoc_node_same (op : AssocReduceOp) (l r : ReduceTree) :
    flattenAssoc op (.node op l r) = flattenAssoc op l ++ flattenAssoc op r := by
  have h : flattenAssoc op (.node op l r) =
      if (op == op) then flattenAssoc op l ++ flattenAssoc op r else [.node op l r] := rfl
  rw [h, assocOp_beq_refl]
  rfl

private theorem checkAssocTreeEq_assoc (op : AssocReduceOp) (a b c : ReduceTree) :
    checkAssocTreeEq (.node op (.node op a b) c) (.node op a (.node op b c)) = true := by
  unfold checkAssocTreeEq
  cases heq : (ReduceTree.node op (.node op a b) c == .node op a (.node op b c)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [assocOp_beq_refl, Bool.true_and, flattenAssoc_node_same, flattenAssoc_node_same,
        flattenAssoc_node_same, flattenAssoc_node_same, List.append_assoc, listReduceTree_beq_refl]

private theorem checkAssocTreeEq_slp4 (op : AssocReduceOp) (a b c d : ReduceTree) :
    checkAssocTreeEq (.node op (.node op (.node op a b) c) d) (.node op (.node op a b) (.node op c d)) = true := by
  unfold checkAssocTreeEq
  cases heq : (ReduceTree.node op (.node op (.node op a b) c) d == .node op (.node op a b) (.node op c d)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [assocOp_beq_refl, Bool.true_and, flattenAssoc_node_same, flattenAssoc_node_same,
        flattenAssoc_node_same, flattenAssoc_node_same, flattenAssoc_node_same,
        flattenAssoc_node_same, List.append_assoc, listReduceTree_beq_refl]

-- ---- Section 2: Ring 2 PGO MDT Bisimulation Soundness ----

private theorem fluxV2Op_roundtrip (op : FluxV2Op) : FluxV2Op.ofCode op.code = some op := by
  cases op <;> rfl

private theorem bcast_roundtrip (b : BcastMode) : BcastMode.ofCode b.code = b := by
  cases b <;> rfl

private def packWordBV (oc : BitVec 6) (rBit tBit : Bool)
    (d a b : BitVec 3) (bc : BitVec 2) (im : BitVec 13) : BitVec 32 :=
  oc.zeroExtend 32 |||
  (if rBit then 1#32 <<< 6 else 0#32) |||
  (if tBit then 1#32 <<< 7 else 0#32) |||
  (d.zeroExtend 32 <<< 8) |||
  (a.zeroExtend 32 <<< 11) |||
  (b.zeroExtend 32 <<< 14) |||
  (bc.zeroExtend 32 <<< 17) |||
  (im.zeroExtend 32 <<< 19)

private theorem packWordBV_fields (oc : BitVec 6) (rBit tBit : Bool)
    (d a b : BitVec 3) (bc : BitVec 2) (im : BitVec 13) :
    let w := packWordBV oc rBit tBit d a b bc im
    w.truncate 6 = oc ∧
    (((w >>> 6) &&& 1#32) != 0#32) = rBit ∧
    (((w >>> 7) &&& 1#32) != 0#32) = tBit ∧
    (w >>> 8).truncate 3 = d ∧
    (w >>> 11).truncate 3 = a ∧
    (w >>> 14).truncate 3 = b ∧
    (w >>> 17).truncate 2 = bc ∧
    (w >>> 19).truncate 13 = im := by
  unfold packWordBV
  cases rBit <;> cases tBit <;> refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem decode_encode_valid (inst : FluxV2Inst)
    (hv : instEncodingValid inst.op inst.rawBit inst.imm13 = true) :
    decodeFluxV2Word (encodeFluxV2Word inst) = some inst := by
  rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
  have hEnc : encodeFluxV2Word { op, rawBit, toAcc, dst, ra, rb, bcastB, imm13 } =
      packWordBV op.code rawBit toAcc dst ra rb bcastB.code imm13 := rfl
  have hf := packWordBV_fields op.code rawBit toAcc dst ra rb bcastB.code imm13
  rcases hf with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold decodeFluxV2Word
  rw [hEnc, h0, fluxV2Op_roundtrip]
  dsimp only
  rw [h1, h7, hv]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, h5, h6, bcast_roundtrip]

private theorem decode_implies_encodingValid (w : BitVec 32) (inst : FluxV2Inst)
    (h : decodeFluxV2Word w = some inst) :
    instEncodingValid inst.op inst.rawBit inst.imm13 = true := by
  unfold decodeFluxV2Word at h
  cases hop : FluxV2Op.ofCode (w.truncate 6) with
  | none => rw [hop] at h; cases h
  | some op =>
    rw [hop] at h
    dsimp only at h
    cases hv : instEncodingValid op (((w >>> 6) &&& 1#32) != 0#32) ((w >>> 19).truncate 13) with
    | false => simp [hv] at h
    | true =>
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hv

private theorem bv32_add_comm (x y : BitVec 32) : x + y = y + x := by bv_decide
private theorem bv32_mul_comm (x y : BitVec 32) : x * y = y * x := BitVec.mul_comm x y
private theorem bv32_and_comm (x y : BitVec 32) : (x &&& y) = (y &&& x) := by bv_decide
private theorem bv32_or_comm  (x y : BitVec 32) : (x ||| y) = (y ||| x) := by bv_decide
private theorem bv32_xor_comm (x y : BitVec 32) : (x ^^^ y) = (y ^^^ x) := by bv_decide

private theorem none_ne_some_opt {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

private theorem evalMdtWord_canonicalize (w w' r0 r1 : BitVec 32)
    (hc : canonicalizeMdtWord w = some w') :
    evalMdtWord w' r0 r1 = evalMdtWord w r0 r1 := by
  unfold canonicalizeMdtWord at hc
  cases hd : decodeFluxV2Word w with
  | none => rw [hd] at hc; injection hc with heq; subst heq; rfl
  | some inst =>
    have hval := decode_implies_encodingValid w inst hd
    rw [hd] at hc
    rcases inst with ⟨op, rawBit, toAcc, dst, ra, rb, bcastB, imm13⟩
    dsimp only at hc hval
    cases op
    all_goals
      dsimp only at hc
      first
      | exact False.elim (none_ne_some_opt hc)
      | (injection hc with heq; subst heq; rfl)
      | (split at hc
         · injection hc with heq
           subst heq
           have hd' := decode_encode_valid
             { op := _, rawBit := rawBit, toAcc := toAcc, dst := dst, ra := rb, rb := ra,
               bcastB := bcastB, imm13 := imm13 } hval
           unfold evalMdtWord
           rw [hd', hd]
           dsimp only
           first
           | exact bv32_add_comm _ _
           | exact bv32_mul_comm _ _
           | (split
              · exact bv32_and_comm _ _
              · split
                · exact bv32_or_comm _ _
                · exact bv32_xor_comm _ _)
         · injection hc with heq; subst heq; rfl)

private theorem evalMdtStream_normalize (ws : List (BitVec 32)) (r0 r1 : BitVec 32) :
    evalMdtStream (normalizeMdtStream ws) r0 r1 = evalMdtStream ws r0 r1 := by
  induction ws generalizing r0 with
  | nil => rfl
  | cons w rest ih =>
    unfold normalizeMdtStream
    cases hc : canonicalizeMdtWord w with
    | none =>
      unfold canonicalizeMdtWord at hc
      cases hd : decodeFluxV2Word w with
      | none => rw [hd] at hc; cases hc
      | some inst =>
        rw [hd] at hc
        cases hop : inst.op
        all_goals
          simp only [hop] at hc
          first
          | exact False.elim (Option.some_ne_none _ hc)
          | (split at hc
             · exact False.elim (Option.some_ne_none _ hc)
             · exact False.elim (Option.some_ne_none _ hc))
          | (have hstep : evalMdtWord w r0 r1 = r0 := by
               unfold evalMdtWord; rw [hd]; dsimp only; rw [hop]
             have hcons : evalMdtStream (w :: rest) r0 r1 = evalMdtStream rest (evalMdtWord w r0 r1) r1 := rfl
             rw [hcons, hstep]
             exact ih r0)
    | some w' =>
      unfold evalMdtStream
      rw [evalMdtWord_canonicalize w w' r0 r1 hc]
      exact ih (evalMdtWord w r0 r1)

private theorem mdtBisim_exact (e : MdtMacroEntry) (hv : e.valid = true) :
    ExactBitDet (fun p : BitVec 32 × BitVec 32 => [evalMdtStream e.sourceBody p.1 p.2])
                (fun p : BitVec 32 × BitVec 32 => [evalMdtStream e.body p.1 p.2]) := by
  unfold MdtMacroEntry.valid checkMdtStreamBisim at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  have hnorm : normalizeMdtStream e.sourceBody = normalizeMdtStream e.body := hv.2
  intro p
  dsimp only
  have h1 := evalMdtStream_normalize e.sourceBody p.1 p.2
  have h2 := evalMdtStream_normalize e.body p.1 p.2
  rw [hnorm] at h1
  rw [← h1, h2]

-- ---- Section 3: VerifiedCompilerTvV2 Witness ----

theorem verifiedCompilerTvV2Witness : VerifiedCompilerTvV2 runtimeCompilerTvV2Impl := {
  treeEqMatches    := fun _ _ => rfl
  treeEqSound      := checkAssocTreeEq_sound
  treeEqRefl       := fun t => by
    unfold runtimeCompilerTvV2Impl checkAssocTreeEq
    dsimp only
    rw [reduceTree_beq_refl]
    rfl
  treeEqAssoc      := checkAssocTreeEq_assoc
  slp4PackValid    := checkAssocTreeEq_slp4
  rewriteMatches   := fun _ => rfl
  pruneMinEncloses := by
    intro c va vb hdrop hkind hv ha hb
    unfold runtimeCompilerTvV2Impl RewriteTvCert.valid at hv
    dsimp only at hv
    rw [hdrop, hkind] at hv
    unfold brickPruneMinSound at hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    unfold EnclosureSound at ha hb
    omega
  pruneMaxEncloses := by
    intro c va vb hdrop hkind hv ha hb
    unfold runtimeCompilerTvV2Impl RewriteTvCert.valid at hv
    dsimp only at hv
    rw [hdrop, hkind] at hv
    unfold brickPruneMaxSound at hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    unfold EnclosureSound at ha hb
    omega
  mdtMatches       := fun _ => rfl
  evalMacroMatches := fun _ _ _ => rfl
  mdtBisimExact    := mdtBisim_exact
  obsMatches       := fun _ => rfl
}

end Wrela.Proof.Epoch2.CompilerTV
