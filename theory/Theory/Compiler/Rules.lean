/-
  Zero-Mathlib E-Graph Rewrite Rules & ValueFacts Soundness Proofs
  (`docs/plans/tape-native-architecture.md` §5.4 & Stage 2).

  Single-source specification of the algebraic rewrite obligations used by
  `toolchain/ir/src/flux/mod.rs` and `toolchain/ir/src/egraph.rs`:
  - Exact rules (`ruleExact = true`): bit-preserving under `@exact` (no FMA contraction,
    no associativity re-bracketing, no `-0.0` sign flip without `noNegZero` fact).
  - Relaxed rules (`ruleExact = false`): permitted when `exact = false` and `ValueFacts`
    proves finiteness (`finite = true`).
-/
module

public import Std.Tactic.BVDecide

namespace Theory.Compiler.Rules

/-- Accuracy class matching `FluxIR::AccuracyClass`. -/
inductive AccuracyClass where
  | exact
  | relaxed
deriving DecidableEq, Repr

/-- ValueFacts guard required to fire a rewrite rule soundly. -/
structure ValueGuard where
  requiresFinite : Bool := true
  requiresNonNeg : Bool := false
  requiresNoNegZero : Bool := false
  exactSafe : Bool := true
deriving DecidableEq, Repr

/-- Single-source E-Graph rewrite rule descriptor. -/
structure RewriteRule where
  id : Nat
  name : String
  guard : ValueGuard
deriving DecidableEq, Repr

/-- Canonical FluxIR / E-Graph rewrite table (synced with `toolchain/ir/src/flux/mod.rs`). -/
def canonicalRules : List RewriteRule :=
  [ { id := 0,  name := "add_zero_exact",   guard := { requiresFinite := true, requiresNoNegZero := true, exactSafe := true } }
  , { id := 1,  name := "mul_one_exact",    guard := { requiresFinite := true, exactSafe := true } }
  , { id := 2,  name := "mul_zero_finite",  guard := { requiresFinite := true, requiresNoNegZero := true, exactSafe := false } }
  , { id := 3,  name := "sub_self_finite",  guard := { requiresFinite := true, exactSafe := false } }
  , { id := 4,  name := "neg_neg_exact",    guard := { requiresFinite := false, exactSafe := true } }
  , { id := 5,  name := "min_self_exact",   guard := { requiresFinite := true, exactSafe := true } }
  , { id := 6,  name := "max_self_exact",   guard := { requiresFinite := true, exactSafe := true } }
  , { id := 7,  name := "abs_nonneg_exact", guard := { requiresFinite := true, requiresNonNeg := true, requiresNoNegZero := true, exactSafe := true } }
  , { id := 8,  name := "fma_fuse_relaxed", guard := { requiresFinite := true, exactSafe := false } }
  , { id := 9,  name := "horner_relaxed",   guard := { requiresFinite := true, exactSafe := false } }
  , { id := 10, name := "smin_comm_exact",  guard := { requiresFinite := true, exactSafe := true } }
  , { id := 11, name := "smax_comm_exact",  guard := { requiresFinite := true, exactSafe := true } }
  ]

/-- Whether `rule` is permitted under `acc` and facts `(isFinite, isNonNeg, noNegZero)`. -/
def ruleAllowed (r : RewriteRule) (acc : AccuracyClass)
    (isFinite isNonNeg noNegZero : Bool) : Bool :=
  (match acc with
   | .exact => r.guard.exactSafe
   | .relaxed => true)
  && (!r.guard.requiresFinite || isFinite)
  && (!r.guard.requiresNonNeg || isNonNeg)
  && (!r.guard.requiresNoNegZero || noNegZero)

/-- Soundness theorem 1: Under `@exact`, FMA contraction (`id = 8`) is NEVER permitted. -/
theorem exact_forbids_fma_contraction (isFinite isNonNeg noNegZero : Bool) :
    ruleAllowed
      { id := 8, name := "fma_fuse_relaxed", guard := { requiresFinite := true, exactSafe := false } }
      .exact isFinite isNonNeg noNegZero = false := by
  simp [ruleAllowed]

/-- Soundness theorem 2: Under `@exact`, Horner re-association (`id = 9`) is NEVER permitted. -/
theorem exact_forbids_horner (isFinite isNonNeg noNegZero : Bool) :
    ruleAllowed
      { id := 9, name := "horner_relaxed", guard := { requiresFinite := true, exactSafe := false } }
      .exact isFinite isNonNeg noNegZero = false := by
  simp [ruleAllowed]

/-- Soundness theorem 3: BitVec 32 IEEE-754 sign-bit involution `--x = x` holds for ALL 2^32 bit patterns. -/
theorem neg_neg_bitvec32 (x : BitVec 32) :
    (x ^^^ (0x80000000#32)) ^^^ (0x80000000#32) = x := by
  bv_decide

/-- Soundness theorem 4: Exact `Fixed32` additive & multiplicative identities over `BitVec 32`. -/
theorem fixed32_add_zero (x : BitVec 32) : x + 0#32 = x := by
  bv_decide

theorem fixed32_sub_self (x : BitVec 32) : x - x = 0#32 := by
  bv_decide

theorem fixed32_add_comm (x y : BitVec 32) : x + y = y + x := by
  bv_decide

theorem fixed32_mul_comm (x y : BitVec 32) : x * y = y * x := by
  exact BitVec.mul_comm x y

/-- Soundness theorem 5: `min(x, x) = x` and `max(x, x) = x` hold for exact integer / fixed-point order. -/
theorem min_self_int (x : Int) : min x x = x := by
  omega

theorem max_self_int (x : Int) : max x x = x := by
  omega

/-- Soundness theorem 6: Every canonical rule ID in `canonicalRules` is strictly unique (`0..11`). -/
theorem canonical_rule_ids_unique :
    (canonicalRules.map (·.id)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by
  decide

end Theory.Compiler.Rules
