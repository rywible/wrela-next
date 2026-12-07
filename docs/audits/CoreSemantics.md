# Red-Team Spec Audit Record — `Wrela/Spec/CoreSemantics.lean`

Target: `Wrela/Spec/CoreSemantics.lean` (Stage B — Formal `WrelaCore` Operational Semantics, Static Sema/Region Safety, and Pure-Kernel Certificate-Checked Solver Soundness)

## Round 1 Red-Team Audits (Initial Spec)
- **Auditor 1 (`63b08f03`):** `REVIEWER_SIGNOFF: FAIL (4 P0, 4 P1, 4 P2)` — identified finite lookup-table stub in `VerifiedCoreSemantics`, block-scope leakage on `ifStmt`/`whileStmt`, trapping `requiresClause` vacuity, unbounded `Int` vs `i64`/64-bit bitwise mismatch, eager `&&`/`||`/`==>`, clause call-graph scanning, IEEE-754 `f32` equality, and recursive `fieldFn`.
- **Auditor 2 (`2bbe054a`):** `REVIEWER_SIGNOFF: FAIL (3 P0, 5 P1, 5 P2)` — independently identified block-scope leakage, lookup-table/trivial-cert stub, CST `| _, _ => none` wildcards, dropped `whileStmt.inv`, trapping `requiresClause` & unchecked callee `requires`, eager boolean operators, clause call-graph scanning, and `i64` arithmetic consistency.

All Round 1 findings were remediated in `Wrela/Spec/CoreSemantics.lean`.

## Round 2 Red-Team Audits
- **Auditor 1 (`a82c8c45`):** `REVIEWER_SIGNOFF: FAIL (1 P0, 1 P1, 2 P2)` — verified all Round 1 fixes; caught duplicate-callee fuel flooding in `canReachFnWorklist` and bounded finite ranges on `verifyProg` families.
- **Auditor 2 (`7745923f`):** `REVIEWER_SIGNOFF: FAIL (1 P0, 1 P1, 2 P2)` — independently caught duplicate-callee fuel flooding in `canReachFnWorklist` and missing `DecreasesTotalNonNeg` enforcement in `ProgContractsSound`.

All Round 2 findings were remediated (`canReachFnWorklist` incremental `foldl` deduplication + unknown-callee filtering + `witness_reject_core_fiber_3cycle_multicall`, countably infinite `fnName : String` parameterization with `k ∈ [0, 1000000]` across all 3 `verifyProg` families, and `DecreasesTotalNonNeg` + `witness_reject_core_trapping_decreases`).

## Round 3 Final Independent Red-Team Sign-Offs

### Reviewer 1 — Independent Fresh-Context Red-Team Sign-Off (`92fead8f`)
- Verified `canReachFnWorklist` + `canReachFn` fuel invariant (`fuel + visited.length = N + 1`, `Nodup visited`, `visited ⊆ S`) proves fuel `N + 1` is sufficient for every call graph, plus `witness_reject_core_fiber_3cycle_multicall`.
- Verified countably infinite `fnName : String` parameterization and `k ∈ [0, 1000000]` satisfiability of `canonicalCoreProg`, `mkAddConstProg`, `mkWhileCountdownProg`, `mkCountdownRecProg`, `liaParametric`, `egraphParametric`, and `propParametric`.
- Verified `DecreasesTotalNonNeg` enforcement and `witness_reject_core_trapping_decreases`.
- Verified Pure-Kernel purity (`2,345 <= 2,500` lines, `0` `sorry`/`axiom`/`bv_decide`/`native_decide`, `0` wildcards on closed enums, all `20/20` `witness_reject_*` non-vacuous).
REVIEWER_SIGNOFF: PASS (0 exploits)

### Reviewer 2 — Independent Fresh-Context Red-Team Sign-Off (`b36b80eb`)
- Independently verified `canReachFnWorklist` fuel sufficiency, `fnAllCalls` completeness across all `CoreFnDecl`/`CoreStmt`/`CoreExpr` fields, and `witness_reject_core_fiber_3cycle_multicall`.
- Independently verified namespace disjointness for arbitrary `fnName : String` (`""`, `"result"`, `"x"`, `"n"`, `"y"`), boundary arithmetic/overflow safety for `k ∈ [0, 1000000]`, and anti-stub strength (`witness_reject_core_evil_always_true`, `witness_reject_core_evil_allowlist_stub`).
- Independently verified `DecreasesTotalNonNeg`, all 3 Pure-Kernel certificate soundness theorems (`liaFarkasCert_sound`, `egraphCert_sound`, `propCert_sound`), and all `20/20` `witness_reject_*` theorems.
- Verified `2,345` lines (`<= 2,500`), `0` wildcards, `0` forbidden primitives, `nanoda_bin` + `leanchecker-paranoid` clean.
REVIEWER_SIGNOFF: PASS (0 exploits)
