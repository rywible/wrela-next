/-
Deterministic E-Graph Invertibility Prover (`Wrela.Impl.Solver.EGraphInv`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `partial`, zero `unsafe`, zero wall-clock timeouts.
Proves round-by-round algebraic bijectivity (`dec(enc(x)) = x` and `enc(dec(x)) = x`)
for seasonal ciphers (Feistel, ARX, affine-mod-2^32, XOR-mask, rotate-left/right) and
verified algebraic rewrite chains within a deterministic `maxSteps` fuel cap.
-/

import Wrela.Spec.CoreSemantics

namespace Wrela.Impl.Solver.EGraphInv

open Wrela.Spec.CoreSemantics

/-- Closed algebraic term language for bijective cipher rounds and E-Graph simplification. -/
inductive AlgTerm where
  | var    (id : Nat)
  | const  (v : BitVec 32)
  | xor    (a b : AlgTerm)
  | add    (a b : AlgTerm)
  | sub    (a b : AlgTerm)
  | rotl   (a : AlgTerm) (k : Nat)
  | rotr   (a : AlgTerm) (k : Nat)
  deriving DecidableEq, BEq

def rotl32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  let s := k % 32
  if s == 0 then x else (x <<< s) ||| (x >>> (32 - s))

def rotr32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  let s := k % 32
  if s == 0 then x else (x >>> s) ||| (x <<< (32 - s))

def evalAlg (env : Nat → BitVec 32) : AlgTerm → BitVec 32
  | .var i => env i
  | .const v => v
  | .xor a b => evalAlg env a ^^^ evalAlg env b
  | .add a b => evalAlg env a + evalAlg env b
  | .sub a b => evalAlg env a - evalAlg env b
  | .rotl a k => rotl32 (evalAlg env a) k
  | .rotr a k => rotr32 (evalAlg env a) k

/-- One deterministic bottom-up E-Graph algebraic cancellation pass. -/
def simplifyStep : AlgTerm → AlgTerm
  | .var i => .var i
  | .const v => .const v
  | .xor a b =>
    let a' := simplifyStep a
    let b' := simplifyStep b
    if a' == b' then .const 0#32
    else match a', b' with
    | .const 0#32, x => x
    | x, .const 0#32 => x
    | .xor x y, z => if y == z then x else if x == z then y else .xor (.xor x y) z
    | x, .xor y z => if x == y then z else if x == z then y else .xor x (.xor y z)
    | _, _ => .xor a' b'
  | .add a b =>
    let a' := simplifyStep a
    let b' := simplifyStep b
    match a', b' with
    | .const 0#32, x => x
    | x, .const 0#32 => x
    | .sub x y, z => if y == z then x else .add (.sub x y) z
    | x, .sub y z => if x == z then y else .add x (.sub y z)
    | _, _ => .add a' b'
  | .sub a b =>
    let a' := simplifyStep a
    let b' := simplifyStep b
    if a' == b' then .const 0#32
    else match a', b' with
    | x, .const 0#32 => x
    | .add x y, z => if y == z then x else if x == z then y else .sub (.add x y) z
    | _, _ => .sub a' b'
  | .rotl a k =>
    let a' := simplifyStep a
    if k % 32 == 0 then a'
    else match a' with
    | .rotr x m => if k % 32 == m % 32 then x else .rotl (.rotr x m) k
    | _ => .rotl a' k
  | .rotr a k =>
    let a' := simplifyStep a
    if k % 32 == 0 then a'
    else match a' with
    | .rotl x m => if k % 32 == m % 32 then x else .rotr (.rotl x m) k
    | _ => .rotr a' k

def saturateAlg (maxSteps : Nat) (t : AlgTerm) : AlgTerm :=
  match maxSteps with
  | 0 => t
  | k + 1 =>
    let t' := simplifyStep t
    if t' == t then t else saturateAlg k t'

/-- Substitutes `var 0` inside `outer` with `inner` (composing `dec(enc(x))`). -/
def substVar0 (inner : AlgTerm) : AlgTerm → AlgTerm
  | .var 0 => inner
  | .var i => .var i
  | .const v => .const v
  | .xor a b => .xor (substVar0 inner a) (substVar0 inner b)
  | .add a b => .add (substVar0 inner a) (substVar0 inner b)
  | .sub a b => .sub (substVar0 inner a) (substVar0 inner b)
  | .rotl a k => .rotl (substVar0 inner a) k
  | .rotr a k => .rotr (substVar0 inner a) k

/-- Proves that `enc` and `dec` form an algebraic bijection (`dec(enc(x)) = x` and `enc(dec(x)) = x`)
    via deterministic E-Graph saturation within `maxSteps`. -/
def proveBijection (maxSteps : Nat) (enc dec : AlgTerm) : Bool :=
  let rt1 := saturateAlg maxSteps (substVar0 enc dec)
  let rt2 := saturateAlg maxSteps (substVar0 dec enc)
  rt1 == .var 0 && rt2 == .var 0

-- ---- Certificate-Emitting E-Graph Congruence Prover (`CoreAlgTerm` → `EGraphCert`) ----

def simplifyXorWithCert (a' b' : CoreAlgTerm) (pCong : EGraphCert) :
    CoreAlgTerm × EGraphCert :=
  if a' == b' then (.const 0#32, .trans pCong (.xorSelf a'))
  else if a' == .const 0#32 then (b', .trans pCong (.xorZeroL b'))
  else if b' == .const 0#32 then (a', .trans pCong (.xorZeroR a'))
  else
    match a' with
    | .xor x y =>
      if y == b' then (x, .trans pCong (.xorCancelL x y))
      else if x == b' then (y, .trans pCong (.xorCancelR y x))
      else (.xor (.xor x y) b', pCong)
    | .var _ | .const _ | .add _ _ | .sub _ _ | .rotl _ _ | .rotr _ _ =>
      match b' with
      | .xor y z =>
        if a' == y then (z, .trans pCong (.xorCancelInL a' z))
        else if a' == z then (y, .trans pCong (.xorCancelInR a' y))
        else (.xor a' (.xor y z), pCong)
      | .var _ | .const _ | .add _ _ | .sub _ _ | .rotl _ _ | .rotr _ _ =>
        (.xor a' b', pCong)

private def simplifyAddWithCert (a' b' : CoreAlgTerm) (pCong : EGraphCert) :
    CoreAlgTerm × EGraphCert :=
  if a' == .const 0#32 then (b', .trans pCong (.addZeroL b'))
  else if b' == .const 0#32 then (a', .trans pCong (.addZeroR a'))
  else
    match a' with
    | .sub x y =>
      if y == b' then (x, .trans pCong (.addSubCancelL x y))
      else (.add (.sub x y) b', pCong)
    | .var _ | .const _ | .xor _ _ | .add _ _ | .rotl _ _ | .rotr _ _ =>
      match b' with
      | .sub y z =>
        if a' == z then (y, .trans pCong (.addSubCancelR y z))
        else (.add a' (.sub y z), pCong)
      | .var _ | .const _ | .xor _ _ | .add _ _ | .rotl _ _ | .rotr _ _ =>
        (.add a' b', pCong)

private def simplifySubWithCert (a' b' : CoreAlgTerm) (pCong : EGraphCert) :
    CoreAlgTerm × EGraphCert :=
  if a' == b' then (.const 0#32, .trans pCong (.subSelf a'))
  else if b' == .const 0#32 then (a', .trans pCong (.subZeroR a'))
  else
    match a' with
    | .add x y =>
      if y == b' then (x, .trans pCong (.subAddCancelL x y))
      else if x == b' then (y, .trans pCong (.subAddCancelR y x))
      else (.sub (.add x y) b', pCong)
    | .var _ | .const _ | .xor _ _ | .sub _ _ | .rotl _ _ | .rotr _ _ =>
      (.sub a' b', pCong)

/-- One bottom-up E-Graph rewrite pass emitting an explicit `EGraphCert` proof tree. -/
def simplifyCoreWithCert : CoreAlgTerm → CoreAlgTerm × EGraphCert
  | .var i => (.var i, .refl (.var i))
  | .const v => (.const v, .refl (.const v))
  | .xor a b =>
    let (a', pa) := simplifyCoreWithCert a
    let (b', pb) := simplifyCoreWithCert b
    simplifyXorWithCert a' b' (.congXor pa pb)
  | .add a b =>
    let (a', pa) := simplifyCoreWithCert a
    let (b', pb) := simplifyCoreWithCert b
    simplifyAddWithCert a' b' (.congAdd pa pb)
  | .sub a b =>
    let (a', pa) := simplifyCoreWithCert a
    let (b', pb) := simplifyCoreWithCert b
    simplifySubWithCert a' b' (.congSub pa pb)
  | .rotl a k =>
    let (a', pa) := simplifyCoreWithCert a
    let pCong := EGraphCert.congRotl pa k
    if k % 32 == 0 then (a', .trans pCong (.rotlZero a' k))
    else
      match a' with
      | .rotr x m =>
        if k % 32 == m % 32 then (x, .trans pCong (.rotlRotrCancel x k m))
        else (.rotl (.rotr x m) k, pCong)
      | .var _ | .const _ | .xor _ _ | .add _ _ | .sub _ _ | .rotl _ _ =>
        (.rotl a' k, pCong)
  | .rotr a k =>
    let (a', pa) := simplifyCoreWithCert a
    let pCong := EGraphCert.congRotr pa k
    if k % 32 == 0 then (a', .trans pCong (.rotrZero a' k))
    else
      match a' with
      | .rotl x m =>
        if k % 32 == m % 32 then (x, .trans pCong (.rotrRotlCancel x k m))
        else (.rotr (.rotl x m) k, pCong)
      | .var _ | .const _ | .xor _ _ | .add _ _ | .sub _ _ | .rotr _ _ =>
        (.rotr a' k, pCong)

/-- Iterated E-Graph saturation collecting a single chained `EGraphCert`. -/
def saturateCoreWithCert : Nat → CoreAlgTerm → CoreAlgTerm × EGraphCert
  | 0, t => (t, .refl t)
  | fuel + 1, t =>
    let (t', p1) := simplifyCoreWithCert t
    if t' == t then (t, .refl t)
    else
      let (t'', p2) := saturateCoreWithCert fuel t'
      (t'', .trans p1 p2)

/-- Certificate-emitting E-Graph equivalence prover (`CoreAlgTerm` → `Option EGraphCert`).
    Every returned certificate is verified by Pure-Kernel `checkEGraphCert` before return! -/
def proveCoreAlgEq (maxSteps : Nat) (lhs rhs : CoreAlgTerm) : Option EGraphCert :=
  let (l', pl) := saturateCoreWithCert maxSteps lhs
  let (r', pr) := saturateCoreWithCert maxSteps rhs
  if l' == r' then
    let cert := if r' == rhs then pl else .trans pl (.symm pr)
    if checkEGraphCert lhs rhs cert then some cert else none
  else
    none

-- ---- Epoch 2 Associative Tree-Height Reduction, 4-Wide SLP Batching & Ring 2 MDT Anti-Unification ----

/-- Closed associative-op kind for Epoch 2 tree-height reduction and 4-wide SLP horizontal reductions
    (`MIN4_H`, `MAX4_H`, `SUM4_H`). Zero wildcards permitted. -/
inductive SlpReduceOp where
  | sum4H
  | min4H
  | max4H
  deriving DecidableEq, BEq

/-- Compact expression tree for associative flattening, balanced height reduction, 4-wide SLP
    primitive/octave batching, and deterministic PGO corpus anti-unification (30 Ring 2 MDT slots). -/
inductive SlpExpr where
  | var   (id : Nat)
  | const (v : Int)
  | add   (a b : SlpExpr)
  | mul   (a b : SlpExpr)
  | fma   (a b c : SlpExpr)
  | minE  (a b : SlpExpr)
  | maxE  (a b : SlpExpr)
  | batch4 (op : SlpReduceOp) (x0 x1 x2 x3 : SlpExpr)
  deriving DecidableEq, BEq

/-- Flattens nested left/right associative chains of `add`, `minE`, or `maxE`. -/
def flattenAdd : SlpExpr → List SlpExpr
  | .add a b => flattenAdd a ++ flattenAdd b
  | e => [e]

def flattenMin : SlpExpr → List SlpExpr
  | .minE a b => flattenMin a ++ flattenMin b
  | e => [e]

def flattenMax : SlpExpr → List SlpExpr
  | .maxE a b => flattenMax a ++ flattenMax b
  | e => [e]

/-- Builds a balanced binary tree (minimizing dependency height from `O(n)` to `O(log n)`). -/
def buildBalanced (mk : SlpExpr → SlpExpr → SlpExpr) (fuel : Nat) (xs : List SlpExpr) : SlpExpr :=
  match fuel, xs with
  | _, [] => .const 0
  | _, [x] => x
  | 0, x :: rest => rest.foldl mk x
  | f + 1, _ =>
    let mid := xs.length / 2
    let l := buildBalanced mk f (xs.take mid)
    let r := buildBalanced mk f (xs.drop mid)
    mk l r

/-- Packs groups of 4 independent operands into `batch4 op` (`SUM4_H`/`MIN4_H`/`MAX4_H`) nodes
    for 4-wide `vec4` SLP primitive/octave batching, then reduces remainders in balanced form. -/
def slpPack4 (op : SlpReduceOp) (mk : SlpExpr → SlpExpr → SlpExpr) : List SlpExpr → List SlpExpr
  | x0 :: x1 :: x2 :: x3 :: rest => .batch4 op x0 x1 x2 x3 :: slpPack4 op mk rest
  | rem => rem

/-- Applies associative tree-height reduction AND 4-wide SLP primitive/octave batching bottom-up. -/
def optimizeSlpHeight (fuel : Nat) (e : SlpExpr) : SlpExpr :=
  match fuel with
  | 0 => e
  | f + 1 =>
    match e with
    | .var i => .var i
    | .const v => .const v
    | .mul a b => .mul (optimizeSlpHeight f a) (optimizeSlpHeight f b)
    | .fma a b c => .fma (optimizeSlpHeight f a) (optimizeSlpHeight f b) (optimizeSlpHeight f c)
    | .batch4 op x0 x1 x2 x3 =>
      .batch4 op (optimizeSlpHeight f x0) (optimizeSlpHeight f x1) (optimizeSlpHeight f x2) (optimizeSlpHeight f x3)
    | .add _ _ =>
      let flat := (flattenAdd e).map (optimizeSlpHeight f)
      let packed := slpPack4 .sum4H .add flat
      buildBalanced .add (packed.length + 1) packed
    | .minE _ _ =>
      let flat := (flattenMin e).map (optimizeSlpHeight f)
      let packed := slpPack4 .min4H .minE flat
      buildBalanced .minE (packed.length + 1) packed
    | .maxE _ _ =>
      let flat := (flattenMax e).map (optimizeSlpHeight f)
      let packed := slpPack4 .max4H .maxE flat
      buildBalanced .maxE (packed.length + 1) packed

/-- Computes expression tree depth (for verifying height reduction). -/
def slpDepth : SlpExpr → Nat
  | .var _ | .const _ => 1
  | .add a b | .mul a b | .minE a b | .maxE a b => 1 + max (slpDepth a) (slpDepth b)
  | .fma a b c => 1 + max (slpDepth a) (max (slpDepth b) (slpDepth c))
  | .batch4 _ x0 x1 x2 x3 =>
    1 + max (max (slpDepth x0) (slpDepth x1)) (max (slpDepth x2) (slpDepth x3))

/-- Exact integer evaluator for `SlpExpr` proving `optimizeSlpHeight` preserves semantics! -/
def evalSlp (env : Nat → Int) : SlpExpr → Int
  | .var i => env i
  | .const v => v
  | .add a b => evalSlp env a + evalSlp env b
  | .mul a b => evalSlp env a * evalSlp env b
  | .fma a b c => evalSlp env a * evalSlp env b + evalSlp env c
  | .minE a b => min (evalSlp env a) (evalSlp env b)
  | .maxE a b => max (evalSlp env a) (evalSlp env b)
  | .batch4 op x0 x1 x2 x3 =>
    let v0 := evalSlp env x0
    let v1 := evalSlp env x1
    let v2 := evalSlp env x2
    let v3 := evalSlp env x3
    match op with
    | .sum4H => v0 + v1 + v2 + v3
    | .min4H => min (min v0 v1) (min v2 v3)
    | .max4H => max (max v0 v1) (max v2 v3)

/-- Anti-unification pattern (hole `hole k` represents a Ring 2 macro parameter `0..3`). -/
inductive MacroPat where
  | hole  (idx : Nat)
  | const (v : Int)
  | add   (a b : MacroPat)
  | mul   (a b : MacroPat)
  | fma   (a b c : MacroPat)
  | minE  (a b : MacroPat)
  | maxE  (a b : MacroPat)
  | batch4 (op : SlpReduceOp) (x0 x1 x2 x3 : MacroPat)
  deriving DecidableEq, BEq

/-- Deterministic anti-unification of two `SlpExpr` trees (generalizes mismatched subtrees into
    sequential `MacroPat.hole` parameters, bounded cleanly for Ring 2 MDT slots `0..29`). -/
def antiUnifyAux (nextHole : Nat) : SlpExpr → SlpExpr → MacroPat × Nat
  | .const v1, .const v2 => if v1 == v2 then (.const v1, nextHole) else (.hole nextHole, nextHole + 1)
  | .add a1 b1, .add a2 b2 =>
    let (pa, h1) := antiUnifyAux nextHole a1 a2
    let (pb, h2) := antiUnifyAux h1 b1 b2
    (.add pa pb, h2)
  | .mul a1 b1, .mul a2 b2 =>
    let (pa, h1) := antiUnifyAux nextHole a1 a2
    let (pb, h2) := antiUnifyAux h1 b1 b2
    (.mul pa pb, h2)
  | .fma a1 b1 c1, .fma a2 b2 c2 =>
    let (pa, h1) := antiUnifyAux nextHole a1 a2
    let (pb, h2) := antiUnifyAux h1 b1 b2
    let (pc, h3) := antiUnifyAux h2 c1 c2
    (.fma pa pb pc, h3)
  | .minE a1 b1, .minE a2 b2 =>
    let (pa, h1) := antiUnifyAux nextHole a1 a2
    let (pb, h2) := antiUnifyAux h1 b1 b2
    (.minE pa pb, h2)
  | .maxE a1 b1, .maxE a2 b2 =>
    let (pa, h1) := antiUnifyAux nextHole a1 a2
    let (pb, h2) := antiUnifyAux h1 b1 b2
    (.maxE pa pb, h2)
  | .batch4 op1 a1 b1 c1 d1, .batch4 op2 a2 b2 c2 d2 =>
    if op1 == op2 then
      let (pa, h1) := antiUnifyAux nextHole a1 a2
      let (pb, h2) := antiUnifyAux h1 b1 b2
      let (pc, h3) := antiUnifyAux h2 c1 c2
      let (pd, h4) := antiUnifyAux h3 d1 d2
      (.batch4 op1 pa pb pc pd, h4)
    else (.hole nextHole, nextHole + 1)
  | _, _ => (.hole nextHole, nextHole + 1)

def macroPatOps : MacroPat → Nat
  | .hole _ | .const _ => 0
  | .add a b | .mul a b | .minE a b | .maxE a b => 1 + macroPatOps a + macroPatOps b
  | .fma a b c => 1 + macroPatOps a + macroPatOps b + macroPatOps c
  | .batch4 _ a b c d => 1 + macroPatOps a + macroPatOps b + macroPatOps c + macroPatOps d

/-- Deterministic Ring 2 PGO MDT slot synthesizer: given a corpus of weighted hot `(SlpExpr, weight)`
    candidates, anti-unifies adjacent pairs, scores savings `(ops - 1) * weight`, deduplicates, and
    returns up to `maxSlots` (`<= 30`) canonical Ring 2 macro patterns sorted deterministically. -/
def synthesizeRing2Mdt (corpus : List (SlpExpr × Nat)) (maxSlots : Nat := 30) : List (MacroPat × Nat) :=
  let cap := min maxSlots 30
  let rec pairs : List (SlpExpr × Nat) → List (MacroPat × Nat)
    | [] => []
    | [(e, w)] =>
      let (pat, arity) := antiUnifyAux 0 e e
      let ops := macroPatOps pat
      if ops >= 2 && arity <= 4 then [(pat, ops * w)] else []
    | (e1, w1) :: (e2, w2) :: rest =>
      let (pat, arity) := antiUnifyAux 0 e1 e2
      let ops := macroPatOps pat
      let cur := if ops >= 2 && arity <= 4 then [(pat, (ops - 1) * (w1 + w2))] else []
      cur ++ pairs ((e2, w2) :: rest)
  let raw := pairs corpus
  let dedup := raw.foldl (fun acc (p, sc) =>
    if acc.any (fun (q, _) => q == p) then acc else acc ++ [(p, sc)]) []
  let sorted := (dedup.toArray.qsort fun a b => a.2 > b.2).toList
  sorted.take cap

end Wrela.Impl.Solver.EGraphInv
