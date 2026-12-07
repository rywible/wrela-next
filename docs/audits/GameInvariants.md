# Red-Team Audit Log: `Wrela/Spec/GameInvariants.lean`

- **Stage:** Stage 5 (Parametric §16 Game Invariants: Parry Liveness, Deterministic `#replay`, $O(n^3)$ CYK CCG Unambiguity, $O(1)$ Algebraic Seasonal Cipher Bijectivity, Counter-Spell BFS, Bidirectional UI Focus BFS)
- **Tier:** Pure-Kernel (`leanchecker-paranoid` + `nanoda_bin`, zero `bv_decide`, zero Mathlib, zero wildcards)
- **Round 1 Findings (All Closed):**
  1. Added live `.casting cfg.castTicks` transition in `stepDuel` and proved `iterateStep_replayStepFn_eq_runReplayFrom` linking `replayWcet` directly to `impl.execReplay`.
  2. Replaced naive recursion with $O(n^3)$ bottom-up CYK chart DP (`cykCountParses`) with `dedupList` (duplicate-rule/lexicon immune) and non-empty utterance requirement.
  3. Replaced brute-force range scan with $O(1)$ algebraic `cipherBijective` (`(mult * invMult) % modulus == 1`) plus Pure-Kernel proof `cipherBijective_implies_roundtrip` scaling to arbitrary moduli (tested at `65536`).
  4. Blocked 0-hop self-counter exploits via disjointness + `>= 1`-hop `bfsReachStrict`, blocked one-way UI focus traps via bidirectional `allUiControlsReachable`, included all 6 invariants in pure spec `specObserveGame`, and cross-checked Stage 3 `Cyk`/`Bfs`/`EGraphInv` solvers in `GameVerify.lean`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1 (`843f34bf-f729-4b53-b0b4-3ac093f9d111`)
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2 (`c6bbda68-0b3b-4e3a-a88c-f584399c3f70`)
