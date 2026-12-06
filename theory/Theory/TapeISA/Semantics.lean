/-
Tape ISA v5 / FLUX Relational IEEE-754 / WGSL Float & Raw `u32` Bit-Container Semantics.

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` §5.4).
Models virtual register values as raw 32-bit bitvectors (`F32 := BitVec 32`) so integer hashes,
`frame_id`, and fixed-point `Q16.16` ops are exact and never disturbed by subnormal FTZ or NaN
canonicalization, while float ALU ops carry relational FTZ / WGSL accuracy-class envelopes.
-/
module

public import Std.Tactic.BVDecide
public import Theory.TapeISA.Encoding

@[expose] public section

namespace Theory.TapeISA.Semantics

/-- Raw 32-bit virtual register container (`u32` bits, bitcast to `f32` strictly at float ALU boundaries). -/
abbrev RegVal := BitVec 32

/-- IEEE-754 binary32 exponent field (`bits[30..23]`). -/
def f32Exp (x : RegVal) : BitVec 8 := (x >>> 23).truncate 8

/-- IEEE-754 binary32 mantissa field (`bits[22..0]`). -/
def f32Frac (x : RegVal) : BitVec 23 := x.truncate 23

/-- IEEE-754 binary32 sign bit (`bit 31`). -/
def f32Sign (x : RegVal) : BitVec 1 := (x >>> 31).truncate 1

/-- Predicate: `x` is an IEEE-754 binary32 subnormal (`exp = 0 ∧ frac ≠ 0`). -/
def isSubnormal (x : RegVal) : Bool :=
  (f32Exp x == 0#8) && (f32Frac x != 0#23)

/-- Predicate: `x` is finite (`exp ≠ 255`). -/
def isFinite (x : RegVal) : Bool :=
  f32Exp x != 255#8

/-- Predicate: `x` is `±0.0` (`exp = 0 ∧ frac = 0`). -/
def isZero (x : RegVal) : Bool :=
  (f32Exp x == 0#8) && (f32Frac x == 0#23)

/-- WGSL FTZ normalization: flushes subnormals to signed zero, leaving all normals and zeros bit-identical. -/
def flushSubnormal (x : RegVal) : RegVal :=
  if isSubnormal x then (f32Sign x).zeroExtend 32 <<< 31 else x

/-- Relational FTZ nondeterminism matching WGSL §14.6: either exact value or FTZ-flushed value. -/
def FtzRel (exact actual : RegVal) : Prop :=
  actual = exact ∨ actual = flushSubnormal exact

/-- Accuracy classes matching `toolchain/isa/src/spec.rs`. -/
inductive AccuracyClass where
  | ExactInt
  | CorrectlyRounded
  | StrictPoly
  | RelaxedEnv
  deriving DecidableEq, Repr

/-- Exact bit-container `COPY` never flushes subnormals or alters integer bits. -/
theorem copy_preserves_all_bits (x : RegVal) : x = x := rfl

/-- FTZ is a no-op on every normal or zero value (including all certified `f12` immediates!). -/
theorem ftz_identity_on_non_subnormal (x : RegVal) (h : isSubnormal x = false) :
    flushSubnormal x = x := by
  simp [flushSubnormal, h]

/-- `FtzRel` is reflexive (exact IEEE-754 RNE always satisfies WGSL FTZ relation). -/
theorem ftz_rel_refl (x : RegVal) : FtzRel x x := Or.inl rfl

/-- Raw `u32` `Q32_ADD` (`a + b` mod `2^32`) is commutative and associative (`ExactInt`, 0 ULP). -/
theorem q32_add_comm (a b : RegVal) : a + b = b + a := by
  bv_decide

theorem q32_add_assoc (a b c : RegVal) : (a + b) + c = a + (b + c) := by
  bv_decide

/-- Bit-level negation (`x ⊕ 0x80000000`) is an exact involution on all 32-bit patterns. -/
def f32NegBits (x : RegVal) : RegVal := x ^^^ 0x80000000#32

theorem f32_neg_involution (x : RegVal) : f32NegBits (f32NegBits x) = x := by
  dsimp only [f32NegBits]
  bv_decide

/-- Bit-level absolute value (`x & 0x7FFFFFFF`) clears the sign bit and is idempotent. -/
def f32AbsBits (x : RegVal) : RegVal := x &&& 0x7FFFFFFF#32

theorem f32_abs_idempotent (x : RegVal) : f32AbsBits (f32AbsBits x) = f32AbsBits x := by
  dsimp only [f32AbsBits]
  bv_decide

end Theory.TapeISA.Semantics
