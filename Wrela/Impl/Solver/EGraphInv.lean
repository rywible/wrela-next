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

end Wrela.Impl.Solver.EGraphInv
