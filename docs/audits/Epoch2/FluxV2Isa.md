# Red-Team Audit Log: `Wrela/Spec/Epoch2/FluxV2Isa.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors #1 & #2):
  - Trimmed Ring 0 strictly to `30 ≤ maxRing0Ops` (`0..29`) with `13` Ring 1 Epoch 2 ops (`32..44`) and Ring 2 `macroMdt` (`63`, slots `0..29`).
  - Added per-register `hintMask`, `dirtyRaw`, `FluxV2Region.seq`, `staticOps ≤ maxProgOps`, `UniformBarrier` via `inDivergent`, `const4` finite `f12` check, zero-VM rejection on `.visbuf`/`.present`, and removed banned comment words.
- Round 2 (Independent Fresh-Context Re-Auditors #1 & #2):
  - Fixed `nop` taint-erasure and ternary `readsAcc`/`macroMdt` hint bypasses (only `certifyWitness` clears `hintMask`), upgraded to per-register `rawMask` + Tier A bitwise `-0.0` isolation, restricted `rawBit` via `allowsRawBit` in `instEncodingValid`, and pinned `VerifiedFluxV2Isa` to `impl.stepWord` (all valid encodings + exact Tier A/QMC/`storeOut` semantics), `impl.stepRegion`, and `impl.laneBarriers`.
- Round 3 (Independent Fresh-Context Final Auditors A & B):
  - Auditor B: `PASS (0 exploits)`.
  - Fixed Auditor A's 2 subtle P1s: split `rawDirty` (only cleared by clean overwrites, never by `storeOut`) vs `rawUnflushed` (cleared by `storeOut` on `raMask`) threaded across `.seq`/`.gamma`/`.theta`, and required in-place certification (`inst.writeReg == inst.ra.toNat`) on `certifyWitness`.
- Round 4 (Independent Fresh-Context Final Auditors #1 & #2):
  - Fixed `.theta` fixed-point truncation using `kleeneFix8` (height-8 Kleene fixed point over `BitVec 8` with fuel `9`, sound for arbitrary `trips ≥ 1`).
  - Moved `.qmcSample` to `.tierAExact` with `allowsRawBit = false` and Tier A raw-taint rejection.
  - Hardened `isValidF12Imm13` to reject `-0.0` (`0x0800`), added `skipIfScaleLt` check inside `streamBarrierUniform`, and added `wcetProgress` + `regionHasBarrier` bindings to `VerifiedFluxV2Isa`.
- Round 5 (Independent Fresh-Context Sign-Off Auditors #1 & #2):
  - Both auditors independently verified 0 P0 / 0 P1 exploits, 0 vacuous stubs, 0 wildcards on closed enums, and all Section 7.2 witnesses (`#6`, `#12`, security bypasses).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor #2
