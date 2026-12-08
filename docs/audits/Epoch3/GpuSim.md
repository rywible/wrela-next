# Red-Team Spec Audit: `Wrela/Spec/Epoch3/GpuSim.lean` (Epoch 3 Commit `E3b`)

- **Target:** `Wrela/Spec/Epoch3/GpuSim.lean`
- **Plan Reference:** `docs/plans/verified-compiler-sim-and-spec-dsl.md` (Track C2 + Section 6.2 #3–#6)
- **Verification:** `wrela-audit --check-spec` (`leanchecker-paranoid` + `nanoda_bin`) & `--audit-mutant` PASS (0 wildcards, 0 `sorry`, 0 `Float`, 0 `Lean.*`).

## Round 1–3 Findings Resolved
1. **IMR & Intel Iris Xe real hardware compatibility:** Gated positive `tileWidth`/`tileHeight`/`tileMemBytesPerPixel` on `.tbdr` (supporting all 7 IMR machine JSON profiles with `0`), and scaled `tex2dPerCuCycleX100`/`tex3dPerCuCycleX100` to fixed-point (`0.5 -> 50`, `0.25 -> 25`).
2. **All 29 profile fields separate:** Split `.tileAreaPixels` into `.tileWidth` and `.tileHeight`, proved `allGpuProfileFields_complete` and `perturbProfileField_refProfile_valid` with exact `2×` (`32 ↔ 64` for `waveWidth`) perturbations.
3. **Covert channels & backdoors closed:** Replaced `reuseHist` equality with monotone `reuseHistLe`, restricted `workgroupThreads ∈ {32, 64, 128, 256}` and `laneSteps.length % 64 == 0`, pinned `isRealisticRegime` to `640×360` / `8×8` workgroups with realistic upper bounds, and anchored concrete baseline checks at `(refProfile, refCalib, refKernel, refTrace)`.
4. **Full Expected + WCET monotonicity & physical decoupling:** Added `expected_indep_of_wcet_steps`, `wcet_matches_expected_at_uniform_max`, `wcet_steps_elastic`, `mono_kernel_wcet`, `mono_calib_wcet`, `simt_wave_divergence` (`32` vs `64` lockstep), `sram_occupancy_decoupled`, `imr_ignores_tile_params`, `tbdr_zero_tile_traffic_ignores_tile_mem`, `barrier_overhead_decoupled`, isolated `cache_reuse_tier_elastic` (varying `distanceLines` alone), isolated `needs_refine_elastic`, `all_calib_fields_elastic` (`4/4` `CalibField`), and `all_kernel_fields_elastic` (`4/4` `KernelDemandField`).

## Final Fresh-Context Independent Red-Team Sign-Offs (Round 4)

- Auditor 1 (`Sign-Off GpuSim Auditor B1-R4`): Verified all 9 `tools/machines/*.json` profiles map cleanly to `FullGpuProfile.valid = true`, all 29 `GpuProfileField`s, 4 `CalibField`s, 4 `KernelDemandField`s, `cache_reuse_tier_elastic`, `needs_refine_elastic`, `barrier_overhead_decoupled`, zero wildcards on closed enums, all 4 mandatory negative witnesses, and full satisfiability.
- Auditor 2 (`Sign-Off GpuSim Auditor B2-R4`): Independently verified formal anti-vacuity and mutual consistency/satisfiability of all 25 laws in `VerifiedGpuSim`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor B1-R4
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor B2-R4
