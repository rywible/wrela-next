/-
PHASE Structured Control Equivalence (`Theory.TapeISA.PhaseCtrl`).

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` §5.4).
Proves that for any certified Format B structured control block stack, `phase_vm`'s `O(1)`
relative jump (`pc + rel`) lands on the exact same instruction PC as `phase_jit`'s WASM
structured `br depth` target (`start + 1` for `LOOP`, `end + 1` for `BLOCK`/`IF`).
-/
module

@[expose] public section

namespace Theory.TapeISA.PhaseCtrl

inductive BlockKind where
  | block
  | loop
  | ifBlock
  deriving DecidableEq, Repr

structure BlockFrame where
  kind : BlockKind
  startPc : Nat
  endPc : Nat
  deriving DecidableEq, Repr

/-- Target PC of a WASM structured `br depth` on `stack` (`depth = 0` is innermost frame). -/
def jitBranchTarget (stack : List BlockFrame) (depth : Nat) : Option Nat :=
  match stack[depth]? with
  | none => none
  | some f =>
    match f.kind with
    | BlockKind.loop => some (f.startPc + 1)
    | BlockKind.block | BlockKind.ifBlock => some (f.endPc + 1)

/-- Target PC of `phase_vm`'s `O(1)` relative branch (`pc + rel` in signed integers). -/
def vmBranchTarget (pc : Nat) (rel : Int) : Option Nat :=
  let t : Int := (pc : Int) + rel
  if t >= 0 then some t.toNat else none

/-- Static certification predicate checked by `certify_phase_fn` on every `BR`/`BR_IF`/`BR_IF_Z`. -/
def CertifiedBranch (stack : List BlockFrame) (pc : Nat) (depth : Nat) (rel : Int) : Prop :=
  ∃ tgt, jitBranchTarget stack depth = some tgt ∧ (pc : Int) + rel = (tgt : Int)

/-- **PHASE Structured Control Equivalence Theorem:**
    Every certified Format B branch guarantees `phase_vm(pc + rel) = phase_jit(br depth)`. -/
theorem certified_branch_vm_eq_jit (stack : List BlockFrame) (pc depth : Nat) (rel : Int)
    (hcert : CertifiedBranch stack pc depth rel) :
    vmBranchTarget pc rel = jitBranchTarget stack depth := by
  rcases hcert with ⟨tgt, hjit, hrel⟩
  unfold vmBranchTarget
  rw [hrel, hjit]
  have hge : (0 : Int) ≤ (tgt : Int) := Int.natCast_nonneg tgt
  simp [hge]

end Theory.TapeISA.PhaseCtrl
