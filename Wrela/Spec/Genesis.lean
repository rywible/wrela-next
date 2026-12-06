/-
Immutable Genesis Safety Laws (`Wrela.Spec.Genesis`).

Permanently locked in `tools/spec-lock.json` from Commit #1.
Imports strictly `Init` / `Std` (zero `Wrela.Impl.*`, zero `Lean.*`, zero `Mathlib.*`).
Defines concrete byte-level observable extractors (`GenesisObs`), Observable-Preserving
Monotonic Refinement (`RefinementObs`), and the `7` permanent safety laws with concrete
positive (`witness_accept_*`) and negative (`witness_reject_*`) models.
-/

namespace Wrela.Spec.Genesis

/-- Closed enum naming all `7` permanent Genesis Safety Laws (`0` wildcard arms). -/
inductive GenesisLawId where
  | sandboxContained
  | wcetHalts
  | rewindExact
  | exactBitDet
  | noVramAlias
  | uniformBarrier
  | enclosureSound
  deriving DecidableEq, BEq

def GenesisLawId.name : GenesisLawId → String
  | .sandboxContained => "SandboxContained"
  | .wcetHalts => "WcetHalts"
  | .rewindExact => "RewindExact"
  | .exactBitDet => "ExactBitDet"
  | .noVramAlias => "NoVramAlias"
  | .uniformBarrier => "UniformBarrier"
  | .enclosureSound => "EnclosureSound"

/-- Concrete byte-level observable snapshot used to anchor every spec refinement bridge.
    Forbids trivial constant `project` functions during `V1 → V2` spec upgrades. -/
structure GenesisObs where
  memImage : List UInt8
  outputWords : List (BitVec 32)
  simHash : BitVec 128
  stepsUsed : Nat
  gpuBarrierUniform : Bool
  vramDisjoint : Bool
  enclosureValid : Bool
  deriving DecidableEq, BEq

/-- Observable-Preserving Monotonic Refinement contract (`Rule 1`):
    Upgrading a locked spec `P1` to `P2` requires a projection `project : Impl2 → Impl1`
    that both preserves the specification predicate AND preserves concrete `GenesisObs` bytes. -/
def RefinementObs {Impl1 Impl2 : Type}
    (obs1 : Impl1 → GenesisObs) (obs2 : Impl2 → GenesisObs)
    (P1 : Impl1 → Prop) (P2 : Impl2 → Prop) : Prop :=
  ∃ project : Impl2 → Impl1,
    (∀ impl, P2 impl → P1 (project impl)) ∧
    (∀ impl, obs1 (project impl) = obs2 impl)

/-- Identity refinement is trivially sound and observable-preserving. -/
theorem refinementObs_refl {Impl : Type} (obs : Impl → GenesisObs) (P : Impl → Prop) :
    RefinementObs obs obs P P :=
  ⟨id, fun _ h => h, fun _ => rfl⟩

/-- Transitivity of Observable-Preserving Monotonic Refinement (`V1 ← V2 ← V3`). -/
theorem refinementObs_trans {Impl1 Impl2 Impl3 : Type}
    {obs1 : Impl1 → GenesisObs} {obs2 : Impl2 → GenesisObs} {obs3 : Impl3 → GenesisObs}
    {P1 : Impl1 → Prop} {P2 : Impl2 → Prop} {P3 : Impl3 → Prop}
    (h12 : RefinementObs obs1 obs2 P1 P2)
    (h23 : RefinementObs obs2 obs3 P2 P3) :
    RefinementObs obs1 obs3 P1 P3 := by
  rcases h12 with ⟨p12, hp12, ho12⟩
  rcases h23 with ⟨p23, hp23, ho23⟩
  refine ⟨fun x => p12 (p23 x), ?_, ?_⟩
  · intro impl h3
    exact hp12 (p23 impl) (hp23 impl h3)
  · intro impl
    rw [ho12 (p23 impl), ho23 impl]

-- ============================================================================
-- Law 1: SandboxContained — every memory access stays strictly inside its region
-- ============================================================================

/-- Every memory access `(offset, width)` must be non-empty and stay within `[0, regionSize)`. -/
def SandboxContained (regionSize offset width : Nat) : Prop :=
  0 < width ∧ offset + width ≤ regionSize

/-- Concrete positive witness: 4-byte access at offset 60 in a 64-byte region. -/
theorem witness_accept_sandbox : SandboxContained 64 60 4 := by
  unfold SandboxContained
  decide

/-- Concrete negative witness: 4-byte access at offset 62 overflows a 64-byte region. -/
theorem witness_reject_sandbox : ¬ SandboxContained 64 62 4 := by
  unfold SandboxContained
  decide

-- ============================================================================
-- Law 2: WcetHalts — every certified execution terminates within fuel `budget`
-- ============================================================================

/-- Bounded deterministic stepping function. `step s = none` denotes a halted terminal state. -/
def iterateStep {S : Type} (step : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s =>
    match step s with
    | none => some s
    | some s' => iterateStep step n s'

/-- Execution starting at `s0` reaches a halted state (`step sf = none`) in at most `budget` steps. -/
def WcetHalts {S : Type} (step : S → Option S) (budget : Nat) (s0 : S) : Prop :=
  ∃ n, n ≤ budget ∧ ∃ sf, iterateStep step n s0 = some sf ∧ step sf = none

private def countdownStep : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

private def infiniteLoopStep (n : Nat) : Option Nat :=
  some (n + 1)

theorem witness_accept_wcet : WcetHalts countdownStep 3 2 := by
  refine ⟨2, by decide, 0, ?_, rfl⟩
  rfl

theorem witness_reject_wcet : ¬ WcetHalts infiniteLoopStep 4 0 := by
  intro ⟨n, _, sf, _, hhalt⟩
  cases hhalt

-- ============================================================================
-- Law 3: RewindExact — transactional rollback restores the exact byte image
-- ============================================================================

/-- Applying transactional writes and rewinding restores the exact original memory image
    and produces an identical 128-bit state hash. -/
def RewindExact {Mem : Type}
    (hash : Mem → BitVec 128)
    (applyWrites : Mem → Mem)
    (rewind : Mem → Mem)
    (m0 : Mem) : Prop :=
  rewind (applyWrites m0) = m0 ∧ hash (rewind (applyWrites m0)) = hash m0

private def xorByte0 (mask : UInt8) (bs : List UInt8) : List UInt8 :=
  match bs with
  | [] => []
  | b :: rest => (b ^^^ mask) :: rest

private def simpleHash (bs : List UInt8) : BitVec 128 :=
  bs.foldl (fun acc b => (acc <<< 8) ^^^ BitVec.ofNat 128 b.toNat) 0#128

theorem witness_accept_rewind :
    RewindExact simpleHash (xorByte0 0xA5) (xorByte0 0xA5) [0x12, 0x34, 0x56, 0x78] := by
  unfold RewindExact
  decide

theorem witness_reject_rewind :
    ¬ RewindExact simpleHash (xorByte0 0xA5) (xorByte0 0x0F) [0x12, 0x34, 0x56, 0x78] := by
  unfold RewindExact
  decide

-- ============================================================================
-- Law 4: ExactBitDet — bit-exact determinism across execution targets
-- ============================================================================

/-- Two evaluators produce bit-identical `BitVec 32` word streams on every input. -/
def ExactBitDet {In : Type} (evalA evalB : In → List (BitVec 32)) : Prop :=
  ∀ x, evalA x = evalB x

/-- Canonicalizes IEEE-754 `-0.0` (`0x8000_0000`) to `+0.0` (`0x0000_0000`). -/
def canonicalizeZero32 (bits : BitVec 32) : BitVec 32 :=
  if bits == 0x80000000#32 then 0x00000000#32 else bits

theorem witness_accept_exact_det :
    ExactBitDet (fun x : BitVec 32 => [canonicalizeZero32 x])
                (fun x : BitVec 32 => [canonicalizeZero32 (canonicalizeZero32 x)]) := by
  intro x
  unfold canonicalizeZero32
  by_cases h : x = 0x80000000#32
  · subst h; decide
  · have hne : (x == 0x80000000#32) = false := beq_false_of_ne h
    simp [hne]

theorem witness_reject_exact_det :
    ¬ ExactBitDet (fun x : BitVec 32 => [canonicalizeZero32 x])
                  (fun x : BitVec 32 => [x]) := by
  intro h
  have h0 := h 0x80000000#32
  revert h0
  decide

-- ============================================================================
-- Law 5: NoVramAlias — no pass reads and writes the same VRAM slab
-- ============================================================================

/-- Read slab set and write slab set are strictly disjoint. -/
def NoVramAlias (reads writes : List Nat) : Prop :=
  ∀ r, r ∈ reads → ∀ w, w ∈ writes → r ≠ w

theorem witness_accept_no_vram_alias : NoVramAlias [0, 1] [2, 3] := by
  intro r hr w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hw
  rcases hr with rfl | rfl <;> rcases hw with rfl | rfl <;> decide

theorem witness_reject_no_vram_alias : ¬ NoVramAlias [0, 2] [2, 3] := by
  intro h
  exact h 2 (by simp) 2 (by simp) rfl

-- ============================================================================
-- Law 6: UniformBarrier — workgroup barrier reached uniformly by all lanes
-- ============================================================================

/-- Every lane in a workgroup either reaches a barrier together or skips it together. -/
def UniformBarrier (laneReached : List Bool) : Prop :=
  (∀ b, b ∈ laneReached → b = true) ∨ (∀ b, b ∈ laneReached → b = false)

theorem witness_accept_uniform_barrier : UniformBarrier [true, true, true, true] := by
  left
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> rfl

theorem witness_reject_uniform_barrier : ¬ UniformBarrier [true, false, true, true] := by
  intro h
  rcases h with hallT | hallF
  · have := hallT false (by simp)
    cases this
  · have := hallF true (by simp)
    cases this

-- ============================================================================
-- Law 7: EnclosureSound — conservative outward-rounded interval containment
-- ============================================================================

/-- An interval `[lo, hi]` soundly encloses true value `val`. -/
def EnclosureSound (lo hi val : Int) : Prop :=
  lo ≤ val ∧ val ≤ hi

theorem witness_accept_enclosure : EnclosureSound (-10) 10 3 := by
  unfold EnclosureSound
  decide

theorem witness_reject_enclosure : ¬ EnclosureSound 0 10 (-1) := by
  unfold EnclosureSound
  decide

end Wrela.Spec.Genesis
