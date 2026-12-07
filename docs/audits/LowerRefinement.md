# Red-Team Spec Audit: `Wrela/Spec/LowerRefinement.lean` (Stage C)

## Audit Rounds Summary
- **Round 1** (2 independent fresh-context Red-Team auditors): Identified 9 exploits across Leg 1 template-stub bypass (`mkWhileCountdownFn` constant-0 exploit), unmodeled `PhaseOp`/`FluxOp` NOP-stubbing, missing `Certifier.validatePhaseStream` integration, unchecked `constF12` pool bounds & raw-int inline `f12`, pre-zeroed scratch/outs allowing uninitialized reads or omitted `storeOut`, root-only `@exact` `.fma` check, missing `phaseExprSize`, missing Stage 3 `CompilerTV` composition, vacuous `obsDet`/`fluxFtzSound`, and missing `¬ VerifiedLowerRefinement` witnesses. All 9 fixed.
- **Round 2** (2 independent fresh-context Red-Team re-auditors): Verified all Round 1 fixes and full realizability across all 3 legs; identified 2 remaining gaps (`optLowerFlux` one-way implication permitting `fun _ _ _ _ => none`, and unconstrained non-finite `NaN`/`±Inf` inputs in `fluxFtzSound`). Both fixed with exact definitional `optLowerFluxBindsTv`, full `2^32`-bit `fluxFtzSound`, widened `obsExact`, and 2 additional parametric `¬ VerifiedLowerRefinement` witnesses (`17` total `witness_reject_*` theorems).
- **Round 3** (2 independent fresh-context Sign-off auditors): Verified all Round 1 & Round 2 closures, full realizability across all 3 legs, bit-exact parity with `PhaseIsa`, `FluxIsa`, `Certifier`, `CompilerTV`, and `DeckOracle`, non-vacuity of all `17/17` `witness_reject_*` theorems (including `7` direct `¬ VerifiedLowerRefinement` falsifications), and Pure-Kernel compliance (`0` wildcards on closed enums, `0` sorry/axioms/partial/unsafe/bv_decide/native_decide).

## Independent Auditor 1 Sign-off (Round 3)
`Wrela/Spec/LowerRefinement.lean` (`1,059` lines) verified clean: `0` P0/P1 exploits, `100%` realizable across Legs 1–3, `17/17` non-vacuous `witness_reject_*` theorems, `0` wildcards on closed enums.

REVIEWER_SIGNOFF: PASS (0 exploits)

## Independent Auditor 2 Sign-off (Round 3)
`Wrela/Spec/LowerRefinement.lean` (`1,059` lines) verified clean: `0` P0/P1 exploits, all cheating `LowerImpl` attacks blocked, all 3 legs realizable within Stage 0 certifier bounds, `17/17` non-vacuous `witness_reject_*` theorems, Pure-Kernel clean.

REVIEWER_SIGNOFF: PASS (0 exploits)
