# Plan: Tape ISA v5 — universal spacetime ISA, formal soundness, custom math suite, and multi-target VMs (Rev 2)

Status: proposed master plan on branch `main` (`HEAD 8716215`), revised from first principles after parallel high-reasoning reviews by Gemini 4 Carbon and Claude Opus 5.5.

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Evolve Tape ISA v4-C into a formally verified, extensible, universal spacetime ISA (`Tape v5`) executed across Core WebGPU 1.0 GPU compute, WASM-SIMD128 / Micro-JIT CPU and `AudioWorklet`, and native authoritative server.

Keep strictly one Core WebGPU 1.0 path with zero required optional features (`shader-f16`, `subgroups`, `texture-formats-tier1/2`, `fragment_depth`, or `TRANSIENT_ATTACHMENT`).

Establish rock-solid soundness across binary encoding, WGSL uniformity, IEEE-754 float semantics, outward-rounded enclosures, memory isolation, static worst-case execution time (WCET), and Lean 4 formal proofs.

Integrate frontier 2026 custom mathematical primitives (PGA motors, 2nd-order Ray-Jets + Weingarten curvature, diagonal Chebyshev-Affine & ULP-aware balls, symplectic modal banks, bit-reversible fixed-point physics, hero-wavelength spectral bundles, Spherical Gaussians, 4-moment OIT, rank-1 spatiotemporal blue-noise QMC, generalized RIS with shift-map Jacobians, and Lipschitz-1 MLPs) directly into the ISA.

Generate every Rust codec, WGSL VM tier, WASM VM / Micro-JIT backend, Lean 4 formal specification, and 4-target differential fuzzer from one canonical ISA specification crate (`toolchain/isa/`).

Rebuild `wrela-sim` into a drift-proof microarchitecture simulator (`wrela-sim v2`) calibrated on pipeline-independent silicon microbenchmarks, real local GPUs (`m4_air`, `pop-os`), and reproducible Google Colab GPU sweeps (`nvidia_t4`, `nvidia_l4`, `nvidia_a100`), with a hard `FAIL sim-drift` gate whenever predictions diverge from live hardware timestamps.

Collapse GPU pipelines strictly where empirical hardware measurements (`wrela-sim v2` calibrated against live GPU timestamps, Radeon GPU Analyzer, and Metal compiler statistics) prove a real win, targeting an experimentally validated minimal pipeline set without breaking hardware raster speed or temporal G-buffer reuse.

## 2. Verified repo baseline and honest targets (`HEAD 8716215`)

Baseline metrics come directly from `HEAD 8716215`, `tools/cost-budget.json`, `lib/engine/march/store/tape_v4c.wrela`, `lib/engine/march/store/finish.wrela`, and `docs/plans/active.md`.

### 2.1 Audited repo facts

1. `tools/cost-budget.json` contains **49** active pipelines (`42` compute, `7` raster: `box`, `plane`, `joined`, `grain`, `cover+med_pass_fs`, `cover+shown`, `tile_quad+refract_transmissive`).
2. Worst-case scalar and spill ceilings in `tools/cost-budget.json` are `tile_quad+refract_transmissive` (`984` scalars, `1,214 B` `kept`, `108` `tex3d`), `moving_surface_cs` (`448` scalars, `1,781 B` `kept`), `reflect_trace_wf_cs` (`283` scalars), `mpm_step_cs` (`217` scalars), `store_brick_meta_cs` (`3,982 B` `kept`), and `light_cells_tape` (`3,848 B` `kept`).
3. `lib/engine/march/store/tape_v4c.wrela:631` executes on `var r = [vec2(0.0); 32]` (`f32` values, `kept = 353 B`, `89` scalars in `finish_binned_cs`), not `Half2` values.
4. `lib/engine/march/store/finish.wrela:79-112` skips finish Tape evaluation on `7/8` (`87.5%`) of static/reprojected pixels via `try_reuse_finish` (`last_gbuf_ac/bn`).
5. Opcode definitions and raw packers are duplicated across **8** files: `toolchain/ir/src/tape/{mod,v3,v4c,isa_mine}.rs`, `toolchain/ir/src/derive/tape.rs`, `toolchain/tape-jit/src/{lib,simd}.rs`, `lib/std/stage.wrela`, and `lib/engine/march/store/{tape_v4c,splice,fit_tape}.wrela`.
6. Four incompatible `DIV` behaviors exist across `v4c.rs`, `simd.rs`, `tape_filtered.wrela`, and `tape_core.wrela`.
7. `toolchain/tape-jit/src/wtape.rs` uses a custom dictionary-seeded LZ77 codec, not RFC 8878 Zstandard.
8. `theory/Theory/Compiler/Rules.lean` currently proves `x * 0 = 0` and `x - x = 0` over real numbers (`ℝ`), which are unsound for IEEE-754 `NaN`, `±∞`, and `-0.0`.
9. `tools/machines/calibration/dataset.json` is stale and references extinct pipelines (`store_seen`, `store_outline`, `store_ranked`, `store_cut`, `store_queue`, `instances_seen`, `kinds_slotted`), forcing `global_cal.json` fudge factors of `2.00x–2.38x` with zero staleness or Tape-VM microarchitecture modeling.

### 2.2 Numeric targets

| Metric | Baseline (`HEAD 8716215`) | Target (`Tape v5`) |
| --- | --- | --- |
| Opcode / packer definition sites | `8` duplicated files | `1` source of truth (`toolchain/isa/src/spec.rs`) |
| Primary hot instruction width | `32` bits (`4` ops / `vec4u`, `7b` opcode) | `32` bits (`4` ops / `vec4u`, collision-free `7b` bands + `127` escape) |
| Register value representation | `f32` (unsafe for integer bits) | Raw `u32` bit-containers (`bitcast<f32>` at float ALU boundaries; `f32` values never narrowed to `f16`) |
| GPU VM tiers (codegen-pruned per tier) | `finish_binned_cs` (`89` sc / `353 B`), `finish_binned_128_cs` (`115` sc / `2,235 B`) | `VM_MICRO_12` (`<= 44` sc / `0 B`), `VM_FAST_32` (`<= 72` sc + `16` Hot-N native Kind arms), `VM_TILE` (`<= 88` sc / `<= 4 KiB` on `8x8` or `<= 16 KiB` on `16x16`), `VM_WIDE` (`<= 128` sc / `<= 256 B`) |
| Active GPU pipelines (`49` baseline) | `49` pipelines | `<= 14` pipelines (calibrated empirical gate: keep hardware raster VisBuffer if faster than compute visibility, unify all content/material/bake/survey/splice/spell/wavefront passes on VM tiers) |
| Heavyweight pipeline splits | `tile_quad+refract_transmissive` (`984` sc), `moving_surface_cs` (`448` sc), `reflect_trace_wf_cs` (`283` sc) | `<= 128` scalars per split pass (`occ >= 0.55` on M4 / RTX 4060 via 4-moment OIT & wavefront split) |
| Legal tile-fused DRAM traffic (`ao + lit` + `upscale + bloom + post`) | `1.0x` separate native passes | `<= 0.65x` while preserving `7/8` (`87.5%`) `finish` temporal G-buffer reuse + dirty-pixel warp compaction |
| `SCENE 21` (`640x360`, `wrela-sim` calibrated) | `amd_rdna2_handheld <= 8.0 ms`, `m4_air <= 2.2 ms` | `amd_rdna2_handheld <= 5.0 ms`, `m4_air <= 1.4 ms` |
| Native WASM microkernel (`engine.wasm`) | `67.7 KiB` raw (`train_tape_dict` included) | `<= 55.0 KiB` raw (`<= 28.0 KiB` Brotli) via Ed25519 signed certified bundles + `#[cfg(not(wasm32))]` stripping |
| WASM field / physics / modal-audio execution | `4`-wide `v128` interpreter | `Tape -> WASM` Micro-JIT (`<= 8 KiB` emitter) primary for long-lived Tapes + `8`/`16`-wide chunked SIMD VM for untrusted/ephemeral Tapes (`>= 1.5x` vs autovectorized Rust WASM) |
| `AudioWorklet` modal synthesis (`64` modes x `128` samples) | Scalar / JS glue | `< 10 us` per 128-sample quantum (`0` heap allocs, `0` transcendentals) |
| Formal verification (`theory/Theory/TapeISA/`) | ℝ-only rules (`Rules.lean`) | `BitVec 32` encoding (`bv_decide`), relational `F32` semantics, uninterpreted-op Ring 2 bisimulation, WCET fuel, compiled Lean `step` differential oracle (`0` sorry) |
| Performance simulator (`wrela-sim v2`) | Fitted to extinct Dec-2 pipelines (`2.0–2.4x` fudge scales, no drift gate) | Orthogonal 10-microbenchmark silicon calibration + local/Colab per-pass timestamps (`<= 12%` trained / `<= 18%` held-out unseen GPU error, `>= 92%` direction match, hard `FAIL sim-drift` above `20%` or `> 10%` extinct pipelines) |
| Warm devloop (`tools/w check` / daemon+host RSS) | `<= 200 ms` / `<= 750 MiB` | `<= 200 ms` / `<= 750 MiB` (run `lake build` serially only when `theory/` is dirty) |

## 3. Terms

| Term | Meaning |
| --- | --- |
| Ring 0 | The frozen core subset (`~32` ops) with Lean 4 `BitVec 32` encoding and relational `F32` semantics. |
| Ring 1 | Versioned capability extensions (`CAP_GEO`, `CAP_STOCH`, `CAP_TEMPORAL`, `CAP_MEM`, `CAP_PHYS`, `CAP_SPECTRAL`, `CAP_NEURAL`, `CAP_CTRL`) declared by a 32-bit `cap_mask`. |
| Ring 2 | Thirty ephemeral PGO superinstruction slots (`96..=125`) whose exact Ring 0+1 AST definitions live in each `.wtape` Macro Definition Table (MDT) so clients lacking a built-in fast path expand them cleanly on load. |
| `OP_EXT` | Primary opcode `127`, a lane-aligned (`lane in {0, 2}`) 2-word escape addressing `4,096` cold, heavy, or experimental instructions (`ext_op in 0..=4095`). |
| Segment Boundary | A workgroup-uniform outer command (`workgroupUniformLoad(seg_hdr)`) separating barrier-free inner Tape segments so `workgroupBarrier()`, `WG_REDUCE`, and `WG_SCAN` pass WGSL §15.2 uniformity statically. |
| Accuracy Class | A per-opcode contract in `spec.rs`: `ExactInt`, `CorrectlyRounded` (RNE `+ - *`), `StrictPoly` (shared RNE-only minimax polynomial, zero `fma`), or `RelaxedEnv` (WGSL hardware ULP envelope). |
| WCET Bound | Static multiplicative upper bound $W(\text{tape})$ on total executed ops across all nested `FOR_BOUNDED` loops and `CALL_SUBTAPE` calls, certified `<= W_tier` before execution. |
| Region Capability | A trusted per-dispatch `(slab_id, slice_base, slice_mask, rw_bit)` descriptor enforced on every `LD_HEAP`/`ST_HEAP` so no Tape can read or corrupt another pass's memory slice. |
| Trust Lattice | Three static privilege levels: `UntrustedNet` (`WTZ3` spells: zero memory writes, `W <= 260`), `SignedWorld` (Ed25519-signed `.wtape` content: read-only world/pool), and `EnginePass` (build-certified render/sim Tapes: scoped slice writes). |
| PGA Motor | An 8-component unit even multivector $M = R + \frac{1}{2}\mathbf{t}R\mathbf{e}_0 \in \mathrm{Cl}^+(3,0,1)$ encoding 3D rigid rotation + translation with unit Lipschitz constant and Lie bivector twist velocity $\dot{p} = \boldsymbol{\omega} \times p + \mathbf{v}$. |
| `ChebAff` | An 8-float (`2 x vec4f`) diagonal Chebyshev-Affine enclosure `c + g·u + q·T_2(u) ± e_up` with 1-ULP outward-rounded remainder. |

## 4. Hard soundness and architectural rules

1. **Stay strictly Core WebGPU 1.0.** Require zero optional features, `<= 16,384 B` `var<workgroup>`, `<= 8` storage buffers (`<= 128 MiB` each), `<= 16` sampled textures, and `<= 4` storage textures.
2. **Enforce WGSL §15.2 uniformity by construction.** Never place `workgroupBarrier()`, `WG_REDUCE`, or `WG_SCAN` inside a per-lane `switch (code)`. Execute collectives strictly as workgroup-uniform segment boundaries outside the inner interpreter loop, verified by `toolchain/ir/src/uniformity.rs`.
3. **Obey WebGPU §19.2 usage scopes.** Never bind the same `GPUBuffer` as both `INDIRECT` and writable `STORAGE` in one dispatch. Put indirect dispatch arguments in a dedicated `indirect_args` buffer written only by direct-dispatched admin passes. Pass per-dispatch `(entry_pc, region_caps)` via a dynamic-offset uniform bind group (`setBindGroup`).
4. **Never serialize independent passes on one monolithic writable buffer.** Partition GPU memory into `3–4` typed storage slabs (`<= 128 MiB` each) so Dawn/Metal hazard tracking allows independent pass overlap and stays under default Core WebGPU binding limits.
5. **Keep all registers raw `u32` (never store ints in `f32`, never narrow values to `f16`).** Store all register slots as `u32` bit-patterns and `bitcast<f32>` strictly at float ALU inputs/outputs so WGSL subnormal FTZ and NaN canonicalization never corrupt hashes, addresses, `frame_id`, or fixed-point integers. Keep field/finish values in `f32`; pack only Algebra 7 filter widths `w >= 0` as `2x f16` per `u32`.
6. **GPU results are never gameplay-authoritative.** Authoritative multiplayer determinism belongs strictly to `ExactInt` / `CorrectlyRounded` / `StrictPoly` execution on server and WASM (`relaxed-simd` and hardware `fma` contraction are forbidden in `@deterministic` Tapes).
7. **Certify multiplicative WCET, canonical encoding, and vector register bounds.** Reject any Tape failing `W(tape) <= W_tier`, `OP_EXT` `{0, 2}` lane alignment, jump-target instruction-boundary bitmap, `reg + width - 1 < reg_cap`, `ACC <= 34`, or non-overlapping Region Capabilities.
8. **Use signed certified bundles on the web client.** Run heavy static certification at build time and on the authoritative server; sign `.wtape` and `WTZ3` payloads with Ed25519 so `engine.wasm` verifies signatures in `< 4 KiB` of code while keeping a lightweight `WTZ3` structural verifier for live player spells.
9. **Separate tile fusion from VM interpretation experimentally.** Measure native WGSL tile fusion, register-file placement (`R=16` VGPR vs LDS vs cached scratch), and calibrated `wrela-sim` against real RGA/Metal compiler outputs before migrating or deleting any native pass.
10. **Preserve `7/8` temporal finish reuse and hardware TBDR raster where faster.** Never delete a raster pass (`box`, `plane`, `joined`, `grain`) or G-buffer reuse cache unless its Tape replacement beats it on both `m4_air` and `amd_rdna2_handheld` with `0` holes and `tools/w film-judge` `PASS`.

## 5. Tape ISA v5 collision-free binary specification

### 5.1 Fixed 32-bit word formats and lane-aligned 2-word `OP_EXT`

Pack `4` 32-bit words per `vec4u` (`x, y, z, w`) and pad trailing lanes with `C_NOP = 0`. Decode fields using Core WebGPU `extractBits(word, offset, count)`.

| Format | Bit layout (`32` bits) | Canonical-word invariants |
| --- | --- | --- |
| Format R (Register) | `7b code \| 6b dst \| 6b a \| 6b b \| 6b t \| 1b 0` | Bit `31 == 0`; unused operand fields `== 0`; `idx + width - 1 < gp_cap` |
| Format M (Memory / Hist / Tex) | `7b code \| 6b dst \| 6b base \| 6b idx \| 7b imm7` | `base` selects a trusted Region Capability slot (`0..=7`); never runs Format R pre-fetch |
| Format I (Imm / Coord / Ctrl) | `7b code \| 6b dst \| 6b a \| 12b imm \| 1b is_pool` | `f12` rejects `e == 31` (NaN/Inf) and `f16` subnormals (`e == 0 && m != 0`); `a == 0` when unused |
| Format S (Binary + 7b Sub-op/Const) | `7b code \| 6b dst \| 6b a \| 6b b \| 7b imm7` | `imm7` encodes scalar pool index (`0..=127`) for `SMIN/SMAX` or sub-op selector for `I32_ALU`/`BIT_ALU`/`CMP_MASK`/`QMC` |
| Format P (Multi-scalar Pool / Pose) | `7b code \| 6b dst \| 6b a \| 12b pool_idx \| 1b is_pose` | Addresses aligned `vec4` / `2x vec4` entries in `const_off` or `ENV(pose)` (`MOTOR_XFORM`, `SG_IRRAD`, `AFFINE_P..SIN_C`) |
| Format C (Subtape) | `7b 126 \| 14b rel_off \| 11b sub_len` | `rel_off` is **tape-base-relative** (`vec4u` delta, avoiding global `256 KiB` slab overflow); `sub_len == 0` encodes `RET_SUBTAPE` |
| Format E (`OP_EXT`, 2 words) | W0: `7b 127 \| 12b ext_op \| 6b dst \| 6b a \| 1b flag`<br>W1: `6b b \| 6b t \| 20b imm20` | **Must start at `vec4u` lane `0` or `2`** (pad lane `1`/`3` with `C_NOP` if needed so W0+W1 never straddle a `vec4u` or SRAM chunk); linear `C_NOP` break skips W1 unconditionally |

### 5.2 Collision-free 7-bit primary opcode bands (`0..=127`)

Every format band is uniquely identified by top bits `code >> 4` (or `code & 0x78`), with zero overlap:

| Band (`code >> 4`) | Range | Format & single-cycle mask | Instructions |
| --- | --- | --- | --- |
| `0` (`000_xxxx`) | `0..=15` | Format R Unary (`(code & 0x70) == 0`) | `NOP=0`, `NEG`, `ABS`, `SQRT`, `RSQRT`, `SIN`, `COS`, `EXP`, `LOG`, `COPY`, `FLOOR`, `FRACT`, `CLAMP01`, `FADE5`, `HERMITE3`, `LEN3` |
| `1` (`001_xxxx`) | `16..=31` | Format R Binary (`(code & 0x70) == 0x10`) | `ADD`, `SUB`, `MUL`, `DIV`, `MIN`, `MAX`, `STEP`, `MOD`, `ATAN2`, `SQ_ADD`, `LEN2`, `DOT3`, `BOXNOISE3`, `FOLD_SYMM`, `ABS_SIN`, `RESERVED_R2` |
| `2` (`010_xxxx`) | `32..=47` | Format R Ternary (`(code & 0x70) == 0x20`) | `FMA`, `FMS`, `SAT_FMA`, `MIX`, `SELECT`, `NOISE3`, `HASH`, `PACK_2X16`, `UNPACK_2X16`, `Q32_ADD`, `Q32_MUL`, plus `5` reserved Format R3 slots |
| `3` (`011_xxxx`) | `48..=63` | Format M (`(code & 0x70) == 0x30`) | `LD_HEAP`, `ST_HEAP`, `WG_LD`, `WG_ST`, `HIST_LOAD`, `HIST_STORE`, `TEX3D_LOAD`, `TEX3D_SAMPLE_LVL`, `TEX2D_GATHER`, `ATOMIC_ADD_U32`, `ATOMIC_MIN_U32`, `DISPATCH_WRITE`, `MASK_WARD`, `TILE_FETCH`, `TILE_EMIT`, `SPILL_LD_ST` |
| `4` (`100_xxxx`) | `64..=79` | Format I (`(code & 0x70) == 0x40`) | `X` (`p.x - c`), `Y` (`p.y - c`), `Z` (`p.z - c`), `ENV(slot)`, `CONST`, `ADD_C`, `MUL_C`, `POW`, `BOX_AX`, `NORM3`, `FOR_BOUNDED`, `END_FOR`, `SKIP_IF_GT`, `SKIP_IF_SCALE_LT`, `SKIP_IF_FALSE`, `SEG_END` |
| `5a` (`101_0xxx`) | `80..=87` | Format S (`(code & 0x78) == 0x50`) | `SMIN`, `SMAX`, `I32_ALU`, `BIT_ALU`, `CMP_MASK`, `QMC_SAMPLE`, `RESERVED_S6`, `RESERVED_S7` |
| `5b` (`101_1xxx`) | `88..=95` | Format P (`(code & 0x78) == 0x58`) | `AFFINE_P`, `SMOOTHSTEP_C`, `MIX_C`, `SIN_C`, `MOTOR_XFORM`, `SG_IRRAD`, `SGGX_EVAL`, `RESERVED_P7` |
| `6..7` | `96..=125` | Ring 2 Ephemeral (`code >= 96 && code < 126`) | `30` PGO superop slots defined by the bundle's Macro Definition Table (MDT) |
| `126` | `126` | Format C | `CALL_SUBTAPE` / `RET_SUBTAPE` (non-recursive, max depth `4`, tape-relative offset) |
| `127` | `127` | Format E (`OP_EXT`) | `4,096` 2-word extension sub-opcodes (`BERNSTEIN_CLIP`, `IMPLICIT_ROOT`, `WEINGARTEN`, `MOTOR_SLERP`, `HERO_SPEC4`, `MBOIT4_ACCUM`, `MBOIT4_RESOLVE`, `RES_UPDATE_RIS`, `MODAL16_STEP`, `LEAPFROG_STEP`, `SE3_EXP`, `TWO_SUM`, `DOT3_COMP`, `DF_ADD`, `DF_MUL`, `MAT4_ACT`, `MOD_CELL`, `MOD_POLAR`, `FBM3_LOD`, `KRAWCZYK_STEP`) |

Note on `X, Y, Z` (`64..=66`) + `ENV` (`67`): keeping `X/Y/Z` preserves the `41.0%` single-op inline `f12` origin shifts (`p.axis - c`) measured in `tape-compact-isa.md` without doubling op count.

Note on giant tapes (`> 64` regs): `SPILL_LD_ST` (Format M) provides explicit compiler-scheduled spills into a bounded per-invocation scratch region so `100%` of Kinds (including `SCENE 21`'s `6` giant tapes) compile cleanly to Tape v5 without widening register fields past 6 bits.

### 5.3 Unified `ENV(slot)` table with MMO-safe precision and multi-algebra seeding

| Slot | Value & type | Rate | Point / AD / Ray-Jet / Interval / Time-Dual seeding |
| --- | --- | --- | --- |
| `0..=2` | `p.x, p.y, p.z` (`f32`, camera-relative) | Per-sample | `(p, e_i, (p, dir, 0), [p_lo, p_hi], (p, 0))` |
| `3..=4` | `t_hi, t_lo` (double-`f32` pair, or host `f64` periodic phase) | Per-frame | `(t, 0, (t, 0, 0), [t0, t1], (t, 1.0))` — eliminates `f32` uptime drift past `2.3 h` |
| `5` | `dt` (`f32`) | Per-frame | Constant within tick/frame |
| `6..=8` | `w.x, w.y, w.z` (`f32` >= 0) | Per-sample | Algebra 7 filter footprint width |
| `9..=11` | `dir.x, dir.y, dir.z` (unit `f32`) | Per-ray | `(dir, 0, (dir, 0, 0), dir_cone, (dir, 0))` |
| `12` | `frame_id` (**raw `u32`**, never `f32`) | Per-frame | Exact monotonic counter for `QMC_SAMPLE` and history; zero `2^24` (77 h) collision |
| `13..=15` | `gid.x, gid.y, gid.z` (`u32`) | Per-invocation | Global pixel, ray, or entity coordinate |
| `16` | `lid` (`u32`) | Per-workgroup | Local invocation index `0..=255` |
| `17..=255` | `pose[k]` / `twist[k]` / `param[k]` | Per-object / per-pass | Includes PGA motor `M` + Lie bivector twist $(\boldsymbol{\omega}, \mathbf{v})$ so Algebra 6 produces exact 3D normal + tangential material velocity |

### 5.4 Float semantics, accuracy classes, and op-by-algebra matrix

Every instruction in `toolchain/isa/src/spec.rs` declares two mandatory metadata columns:

1. **Accuracy class:**
   - `ExactInt`: `I32_ALU`, `BIT_ALU`, `CMP_MASK`, `Q32_ADD`, `Q32_MUL`, `HASH`, `QMC_SAMPLE`, `PACK/UNPACK`, `ATOMIC_*` — **0-ULP bit-identical** across Rust, WGSL, and WASM.
   - `CorrectlyRounded`: `ADD`, `SUB`, `MUL`, `SQRT`, `TWO_SUM`, `DF_ADD`, `DF_MUL` — IEEE-754 RNE (with explicit FTZ normalization on `@strict` GPU harnesses).
   - `StrictPoly`: `@strict` / `@deterministic` lowerings of `SIN`, `COS`, `EXP`, `LOG`, `ATAN2`, `RSQRT`, `DIV` — Cody-Waite reduction + fixed Horner/minimax `[3/2]` rational sequences built **strictly from `CorrectlyRounded` `+ - *`** with zero `fma` contraction, achieving cross-target bit-reproducibility.
   - `RelaxedEnv`: visual/non-`@strict` `FMA`, `DIV`, `SIN..LOG`, `RSQRT`, `NOISE3` — bounded by WGSL's published ULP envelope (`DIV <= 2.5 ULP`, `SIN <= 2^-11 abs`, `FMA in {fused, unfused}`).
2. **Unified `DIV` / `MIN` / `MAX` / `NaN` contract:**
   - Unify all `4` conflicting `DIV` implementations into one rule in `spec.rs`: `abs(b) < 1.0e-30 ? 0.0 : a / b` (finite, zero sign-flip).
   - Canonicalize `MIN`/`MAX` on `@strict`/`@deterministic` as `select(b, a, a < b)` with deterministic derivative tie rule (`a <= b => a'`).
   - Certify every Tape `NaN`-free statically via finite-sentinel (`±FLT_MAX`, never `±∞`) outward-rounded Interval/Ball propagation over declared `ENV` bounds, because WGSL permits backends to assume `NaN`/`Inf` never occur.
3. **Op-by-algebra applicability matrix:**
   - Pure real/geometric ops (`0..=47` minus int/pack, `64..=73`, `80..=81`, `88..=95`, `OP_EXT` geometry) lift across all 7 algebras (`Point`, `Adjoint`, `Ray-Jet2`, `Interval/Ball`, `ChebAff`, `Time-Dual`, `Filtered`, `SIMD`).
   - Stateful, stochastic, integer, and memory ops (`Format M`, `I32_ALU`, `BIT_ALU`, `QMC_SAMPLE`, `RES_UPDATE_RIS`, `ATOMIC_*`) are tagged `ALGEBRA_POINT_SIMD_ONLY`; attempting to lift them into `Interval`, `ChebAff`, `Adjoint`, or `Ray-Jet2` is a hard compile-time and certifier error.
   - Fix `C_ATAN2` and `C_NORM3` Algebra 7 filter-width propagation in `spec.rs` (replacing the hardcoded `0.0` width bug in `tape_v4c.wrela:338, 544`).

## 6. Custom mathematical primitives suite

Each custom math primitive integrates cleanly into `toolchain/isa/src/spec.rs` (via Format P, Format S, or `OP_EXT`) and carries explicit Lean 4 / differential-fuzzer obligations:

| # | Primitive (Opcode) | Mathematical formulation | Why it beats standard graphics/sim | Hardware budget |
| --- | --- | --- | --- | --- |
| 1 | **PGA Motors & Bivector Twists** (`MOTOR_XFORM`, `OP_EXT::MOTOR_SLERP`) | Unit $\mathrm{Cl}^+(3,0,1)$ motor $M = R + \frac{1}{2}\mathbf{t}R\mathbf{e}_0$ (`8` floats) + Lie twist $\mathbf{B} = (\boldsymbol{\omega}, \mathbf{v}) \in \mathfrak{se}(3)$. | Unifies rotation + translation with certified $L \le 1 + k\varepsilon$; screw-linear interpolation removes limb candy-wrapper collapse; $\dot{p} = \boldsymbol{\omega}\times p + \mathbf{v}$ gives **exact 3D normal + tangential velocity** (fixing Algebra 6 ghosting); maps balls to balls exactly (`Air/Ball.lean`). | `1` Format P op (`2 x vec4f` pool/pose load), `~28` FMA, `0` persistent GP regs. |
| 2 | **2nd-Order Ray-Jet & Weingarten Map** (Algebra 3 + `OP_EXT::WEINGARTEN`) | Propagate `(f, f', f'')` (`vec3f`) along rays (`Air/Step.lean`) and compute principal curvatures $(k_1, k_2)$, mean $H$, and Gaussian $K$ from tangent-projected $\nabla^2 f$. | `2.5x–4x` fewer grazing silhouette march steps via parabolic safe stepping; exact derivative-free compute specular AA ($\sigma_n^2 = \|S\,\mathrm{d}p\|^2$); physical edge wear ($H > 0$) and crevice AO ($H < 0$). | `0` primary opcodes for Jet2; `1` `OP_EXT` slot for `WEINGARTEN`. |
| 3 | **Diagonal Chebyshev-Affine (`ChebAff`) & ULP-Aware Ball Arithmetic** (Algebra 4) | `8`-float (`2 x vec4f`) `c + g·u + q·T_2(u) ± e_up` with $T_2(u_i) = 2u_i^2 - 1$ and 1-ULP outward rounding; mid-radius ball `r' = ||df||*r + err_op(m)`. | Captures `100%` of sphere/box/cylinder/capsule/`smin` convexity with `27%` less register state than `Taylor2`, `vec4`-aligned, and directly incorporates WGSL hardware ULP error into safe step `(d - r) / L`. | `0` primary opcodes; `16` regs fit in `128` scalars on `VM_WIDE`. |
| 4 | **Krawczyk Interval Newton & Per-Kind Lipschitz Certificates** (`OP_EXT::KRAWCZYK_STEP`, `OP_EXT::IMPLICIT_ROOT`) | Interval Newton existence/uniqueness step + damped Implicit Function Theorem derivative $\frac{-\partial_x F}{(\partial_x F)^2 + \epsilon^2}\partial_\theta F$; build-time `sup ||grad f||` stored per Kind. | Certifies zero missed hits (`0` holes in `JUDGE=true`); removes `NaN` blowups at silhouette tangencies; flags non-eikonal `smin`/warp kinds (`L > 1`) automatically as a build-time number. | `2` `OP_EXT` slots (`VM_WIDE` / build-time); `1` `f32` per Kind header. |
| 5 | **Exact-Lane Fixed Point & Bit-Reversible Symplectic Integrators** (`Q32_ADD/MUL`, `OP_EXT::LEAPFROG_STEP`, `OP_EXT::SE3_EXP`) | `Q16.16` / `Q32.32` over `u32` pairs + integer leapfrog + $\mathrm{SO}(3)$ Rodrigues/Cayley attitude step. | True `0-ULP` determinism across server, WASM, and GPU; bounded energy drift; **bit-reversible integer leapfrog** rewinds rollback frames by negating velocity instead of storing full physics snapshots. | `2` Format R3 ops + `2` `OP_EXT` ops; `~40` ops for `SE3_EXP`. |
| 6 | **Symplectic Coupled-Form / Phasor Modal Bank** (`OP_EXT::MODAL16_STEP`) | $s_{n+1} = d(s_n + \varepsilon c_n + u_n)$, $c_{n+1} = d(c_n - \varepsilon s_{n+1})$, $\varepsilon = 2\sin(\omega\Delta t / 2)$, vectorized across **16 parallel material modes** per `Reg16`. | Exact $\det J = 1$ in finite precision (zero pitch-bend blowup, zero denormals, zero transcendentals in `AudioWorklet`); renders `64` physical material modes x `128` samples in `< 4–10 us`. | `1` `OP_EXT` op, `2` `Reg16` regs (`128 B` L1d), `0` LUTs. |
| 7 | **Hero-Wavelength 4-Spectral Bundle** (`OP_EXT::HERO_SPEC4`) | Stratify `4` hero wavelengths in `vec4f`, sigmoid-polynomial albedo uplift (`3` coeffs), evaluate `sellmeier_ior` dispersion, `film_nm` interference, and Planckian glow, project via Wyman 3-lobe CMFs. | Physically accurate glass dispersion, thin-film iridescence, and thermal emission that RGB cannot represent; evaluates all 4 wavelengths in lockstep. | `1` `OP_EXT` op (`~8` flops uplift), reuses existing `albedo` / `film_nm` slots. |
| 8 | **YCoCg-L1 + Anisotropic Spherical Gaussian (`SG_IRRAD`)** | Pack L1 luma (`4 x f16`) + L0 chroma (`2 x f16`) + `1` dominant anisotropic SG lobe (`oct axis, sharpness, rgb9e5`) into `5 x u32` (`20 B`). | Replaces `27`-scalar (`108 B`) RGB L2 `SH_DOT` (**5.4x VGPR reduction** in `VM_TILE`), eliminates negative SH ringing, and yields closed-form glossy BRDF convolution in `8` ALU ops. | `1` Format P op (`SG_IRRAD`, replacing `SH_DOT`), `5` scalars per probe. |
| 9 | **4-Moment OIT / Transmittance** (`OP_EXT::MBOIT4_ACCUM`, `OP_EXT::MBOIT4_RESOLVE`) | Accumulate `4` power/trig optical-depth moments (`16 B/px`) and reconstruct transmittance via closed-form Hamburger moment inversion. | Decomposes `tile_quad+refract_transmissive` (`984` scalars, `1,214 B` `kept`) into two thin high-occupancy passes with order-independent glass/media compositing. | `2` `OP_EXT` ops, `16 B/px` transient slice. |
| 10 | **Spatiotemporal Rank-1 Owen Sobol (`QMC_SAMPLE`), Pairwise-MIS RIS (`OP_EXT::RES_UPDATE_RIS`), Compensated Double-`f32`, & Lipschitz-1 MLPs** | 4-round Laine-Karras Owen Sobol + plastic-constant rank-1 lattice Cranley-Patterson shift; generalized RIS with shift-map Jacobian; Knuth `TWO_SUM` / Dekker `TWO_PROD` / `DOT3_COMP`; GroupSort + Björck-orthonormal `MAT4_ACT`; fixed-point `ATOMIC_ADD_U32` splatting. | Genuine screen+time blue-noise error distribution (verified by exact integer `(0,m,2)`-net test); unbiased spatial/temporal ReSTIR reuse in tile SRAM; 48-bit mantissa without `f64`; guaranteed $L \le 1$ neural SDFs; order-independent deterministic grain/caustic splatting. | Fits `QMC_SAMPLE` (`Format S`) + `OP_EXT`; `0` LUTs; `<= 4` temp scalars. |

## 7. Hardware performance mitigations

Apply six targeted hardware mitigations to eliminate GPU register spills, ALU-bound decode tax, SRAM occupancy cliffs, masked temporal-reuse warps, launch bubbles, and WASM size/register pressure:

1. **Zero-spill `R <= 12` pure-VGPR hot tier (`VM_MICRO_12`) + overflow-only spill:**
   - Rematerialize cheap 1-op `X/Y/Z/ENV/CONST` loads and run Sethi-Ullman tree scheduling.
   - Compute exact **backward width liveness** from width-consuming ops (`NOISE3`, `BOXNOISE3`, `STEP`, `FRACT`, `SMOOTHSTEP_C`, `SGGX_EVAL`): preserve full Algebra 7 width propagation on all upstream coordinate-warp ancestors and drop width registers only on provably width-dead downstream ops (mathematically bit-identical to full width tracking).
   - Target `75%–85%` of real Tapes fitting inside `12` live `u32` VGPRs: `r0..r3` (`acc, tos, nos, tmp`) serve `~80%` of operands with zero muxing, and `r4..r11` use a warp-uniform `switch (dst)` or branchless `select` tree verified spill-free by RGA/Metal (`kept = 0 B`, `<= 44` scalars).
   - Spill only overflow registers `>= 12` via explicit `SPILL_LD_ST` so wide tapes never force `r0..r11` out of VGPRs.
2. **Hot-`N` native Kind superinstructions + homogeneous 4-wide packets + C2-smooth TMU noise offload:**
   - Compile the `N <= 16` hottest Kinds/materials (ranked by `wprof`) as direct native WGSL `switch` arms inside `VM_FAST_32`, gated on a strict static budget (`total native arm IR <= 512 ops` AND `peak_live_scalars <= 72` on RGA/Metal so Hot-`N` never overflows L1i or VGPRs).
   - Execute **4-wide `vec4f` per-thread packets strictly over homogeneous same-`tape_id` 4-tuples**: `store_bake` (`4` adjacent voxels in one brick), `survey` (`4` child cells of one Kind), and `4` same-`tape_id` compacted dirty pixels in `finish` (using analytical footprint `w`, never cross-Kind `2x2` screen quads or silhouette-bleeding `dpdx`/`dpdy`).
   - Route non-`@strict` visual `NOISE3`/`BOXNOISE3` through a `32x32x32` `Rgba8Unorm` 3D lattice texture using `FADE5` on `fract(p)` before hardware trilinear `textureSampleLevel` (preserving $C^2$-smooth normals with zero linear creases) and dual prime-offset taps past `32` lattice cells, gated on `tools/w film-judge` and never used for SDFs or `@strict` fields.
   - Maintain `20–50` native FLOPs per hot macro-op (`MOTOR_XFORM`, `SG_IRRAD`, `BERNSTEIN_CLIP`, `MBOIT4_ACCUM`) so decode cost stays `< 8%` on ALU-bound GPUs (`m4_air`).
3. **Occupancy-safe tile SRAM sizing (`<= 4 KiB` on `8x8`, `<= 16 KiB` on `16x16`) + sign-safe `12 B/px` packing:**
   - Cap `var<workgroup>` at `<= 4 KiB` on `8x8` (`64`-thread) tiles so `8` workgroups (`16` waves, `50%` occupancy) stay resident on `32 KiB` M4/RDNA2 CUs.
   - Use `16x16` (`256`-thread, `8`-wave) tiles whenever a fused pass needs `8–16 KiB` SRAM (`2` workgroups = `16` waves = `50%` occupancy, while cutting `1`-pixel halo overhead from `1.56x` on `8x8` to `1.26x` on `16x16`).
   - Pack tile SRAM state to `12 B/px` (`rgb9e5` `4 B` strictly for non-negative linear HDR — never signed YCoCg chroma — plus `Oct32` `4 B` + `f32` depth `4 B`; convert to YCoCg only in registers).
4. **Kind-binned dirty-pixel compaction before `finish` + disocclusion-safe tile fusion:**
   - Bin and compact the `1/8` (`12.5%`) non-reused dirty pixels by `(tape_id, pixel_xy)` via `WG_SCAN` before launching `finish` so `100%` of lanes in every `finish` warp execute active pixels of the **exact same `tape_id`**, while preserving `last_gbuf`.
   - Fuse only dependency-legal stages: `contact_ao + lit` (+ prev-frame reprojected reflections with `SG_IRRAD` glossy fallback on disoccluded pixels) on `16x16` tiles, and `upscaled + bloom + post_tone` in one `18x18` SRAM halo.
5. **Bernstein-checked 1D super-dispatch coalescing, disjoint slabs, and free fixed-function raster:**
   - Coalesce small independent admin/cull/reduce passes into one `VM_ADMIN` 1D super-dispatch indexed by a `task_wg_offsets` range table (`0` wasted workgroups, `WORKGROUP`-uniform task selection preserving WGSL §15.2) strictly after verifying disjoint read/write buffer sets (Bernstein's conditions, zero cross-task dependencies).
   - Assign independent wavefront passes (`sun_through_wf`, `rc_march`, `caustic_trace`) to disjoint transient storage slabs (`<= 128 MiB` each) so Dawn/Metal/Vulkan overlap them concurrently.
   - Retain fixed-function hardware raster for `box`, `plane`, `joined`, `grain`, and `screen_blit` unless compute VisBuffer beats `0.29 ms` on `m4_air` (`0 B` TBDR tile-SRAM depth).
6. **CSP-safe WASM Micro-JIT primary path, x86-64/ARM64 chunk widths, and `<= 55 KiB` microkernel:**
   - Run the `<= 8 KiB` `Tape -> WASM` Micro-JIT (`WebAssembly.compile`, with `'wasm-unsafe-eval'` in `web/_headers`) as the primary execution tier for long-lived Tapes, verified by the 5-oracle differential fuzzer for identical `Accuracy Class` semantics and falling back transparently to the zero-compile chunked interpreter if dynamic WASM compile is unavailable or still warming.
   - Size the zero-compile chunked SIMD interpreter to `Reg8` (`[v128; 2]`) on x86-64 and `Reg16` (`[v128; 4]`) on ARM64, unrolling only the `~15` hottest ops and dispatching rare ops through one shared helper.
   - Strip `train_tape_dict` out of `wasm32`, verify build/server-certified `SignedWorld` / `EnginePass` `.wtape` bundles via Ed25519 (`~3 KiB`), keep the tiny `~2 KiB` structural `UntrustedNet` `WTZ3` verifier for live local spell compilation, and eliminate all transcendentals from `AudioWorklet` (`MODAL16_STEP`) and rigid physics (`MOTOR_XFORM`, `LEAPFROG_STEP`).

## 8. Implementation phases (soundness-first order)

Complete each phase end-to-end with before/after numbers before advancing. Every phase must keep `tools/w check` green.

---

### Phase 0: Single-source ISA crate, exact encoding proofs, and 8-site consolidation

Goal: eliminate all `8` duplicated opcode/packer definitions and prove canonical binary encoding before adding any new instruction.

#### Check first

1. Inventory all `8` sites (`tape/{mod,v3,v4c,isa_mine}.rs`, `derive/tape.rs`, `tape-jit/src/{lib,simd}.rs`, `stage.wrela`, `store/{tape_v4c,splice,fit_tape}.wrela`).
2. Add a strict **byte-identical** regression test (`sha256(before) == sha256(after)`, `0` byte diff, `0` pixel diff) on `SCENE 21` and `SCENE 22` before refactoring.

#### Work

1. Create `toolchain/isa/` with `src/spec.rs` declaring every instruction's encoding format, band, ring, capability bit, accuracy class, algebra applicability matrix, static scalar/cost budget, and exact semantic AST.
2. Build deterministic generators in `toolchain/isa/src/gen/`:
   - `rust.rs`: Rust tables, packers, arity masks, exhaustive `2^7 x format` decode tests, and `wrela-tape-jit` tables.
   - `wrela_vm.rs`: pre-pruned per-tier WGSL VM `switch (code)` cores (pruning unused extensions at codegen time so DXC/Metal never compile dead `OP_EXT` arms).
   - `lean.rs`: emits `theory/Theory/TapeISA/Encoding.lean` (`BitVec 32`, `bv_decide`, zero Mathlib).
3. Unify the `4` conflicting `DIV` definitions into the single `spec.rs` rule (`abs(b) < 1e-30 ? 0.0 : a / b`) and fix `C_ATAN2`/`C_NORM3` Algebra 7 filter-width propagation.
4. Add a `tools/layers` drift check failing `tools/w check` if any generated file differs from `toolchain/isa/src/spec.rs`, and delete the `8` hand-maintained duplicates (Rule 9).

#### Done when

`toolchain/isa/` is the single source of truth across Rust, Wrela, and Lean. `Encoding.lean` proves `decode(encode(inst)) = inst`, arity-band disjointness, and `f12` round-trip injectivity with `0` sorry. `SCENE 21` and `SCENE 22` produce byte-identical Tape outputs and `0`-diff frames.

---

### Phase 1: Float semantics, static certifier, `ENV`/`OP_EXT`/Ring 2, giant-tape spill, and early 4-target differential fuzzer

Goal: establish rock-solid soundness, static certification, and 4-target `ddmin` differential fuzzing **first**, before any new math or GPU VM migration lands.

#### Check first

1. Build the 4-target differential fuzzer (`toolchain/ir/src/verify_opt.rs`) running randomized Tapes across (a) Rust spec ref, (b) Core WebGPU `wgpu` VM, (c) WASM-SIMD128 VM (`wasmtime` + Chromium), and (d) Ring-2-expanded Ring 0+1 fallback, with `ddmin` shrinking and per-accuracy-class tolerance gates (`0 ULP` for `ExactInt`/`CorrectlyRounded`/`StrictPoly`, WGSL envelope for `RelaxedEnv`).
2. Fix or retag the unsound ℝ-only rewrite rules in `theory/Theory/Compiler/Rules.lean` (`x * 0 = 0`, `x - x = 0`, `x + 0 = x`) to require finite/non-negative-zero `ValueFacts` guards (or `x + (-0.0) = x`).

#### Work

1. **Static Tape v5 certifier (`toolchain/isa/src/certify.rs`):**
   - Switch virtual register storage to raw `u32` bit-containers (`bitcast<f32>` at float ALU boundaries).
   - Enforce canonical-word bits, `OP_EXT` `{0, 2}` lane alignment, jump-target instruction-boundary bitmap, `reg + width - 1 < gp_cap`, `ACC <= 34`, well-parenthesized `FOR_BOUNDED..END_FOR`, acyclic `CALL_SUBTAPE` (`depth <= 4`), multiplicative static WCET `W(tape) <= W_tier`, op-by-algebra matrix, and Trust Lattice (`UntrustedNet` / `SignedWorld` / `EnginePass`) Region Capabilities.
   - Add outward 1-ULP rounding (`next_up`/`next_down`) and finite sentinels (`±FLT_MAX`) to `Interval`, `Ball`, and `ChebAff` certification so every Tape is statically proven `NaN`-free over declared `ENV` bounds.
2. **Encode `ENV(slot)` (`67`), `OP_EXT (127)`, tape-relative `CALL_SUBTAPE`, and `SPILL_LD_ST`:**
   - Keep `X/Y/Z` (`p.axis - c`) at `64..=66`; add `ENV(slot)` at `67` with double-`f32` `(t_hi, t_lo)`, `u32` `frame_id`, and `pose[]`/`twist[]`; wire rate hoisting in `toolchain/ir/src/{facts,rates_opt}.rs`.
   - Migrate legacy 64-bit-only ops (`MOD_CELL`, `MOD_POLAR`, `FBM3_LOD`, `MAT4_ACT`) onto `OP_EXT` and add compiler-scheduled `SPILL_LD_ST` for `> 64`-reg giant tapes (`SCENE 21`'s `6` giant tapes), deleting legacy 64-bit Tape v3 streams in the same commit.
3. **Safe Ring 2 Macro Definition Table (MDT) in `.wtape` v2 (`toolchain/tape-jit/src/wtape.rs`, rename LZ77 codec honestly):**
   - Certify every Ring 2 macro is acyclic (zero Ring-2 nesting), writes only `dst` + dead declared scratch registers, fits target `peak_regs` after expansion, and runs full PC + `vec4u` quad relocation on load-time expansion.
   - Bind `WTZ3` Ring 2 slots strictly to the session `boot.wtape` MDT hash (`>= 128`-bit SHA-256 prefix) and enforce `expanded_op_len <= MAX_JIT_OPS`.
   - Add Ed25519 signature verification to `.wtape` bundles so the browser trusts build/server-certified world Tapes in `< 4 KiB` of WASM.
4. **Lean 4 formal suite (`theory/Theory/TapeISA/`):**
   - `Semantics.lean`: relational `F32 := UInt32` semantics matching WGSL accuracy envelopes and FTZ nondeterminism.
   - `Macros.lean`: uninterpreted-op bisimulation proving Ring 2 load-time expansion preserves exact outputs under scratch disjointness and PC relocation.
   - `Termination.lean`: strict `ℕ` WCET fuel decrease on every step (even under `NaN`) + compiled Lean `step` executable linked into the differential fuzzer as oracle #5.

#### Done when

`50,000` randomized 4-target (+ Lean `step` oracle) differential fuzz Tapes pass with `0` violations. `theory/Theory/TapeISA/` builds with `0` sorry. `100%` of `SCENE 21` and `SCENE 22` Kinds (including all `6` giant tapes) run on Tape v5 with zero legacy 64-bit Tape v3 fallback remaining.

---

### Phase 2: Resilient `wrela-sim v2` rebuild — orthogonal silicon microbenchmarks, local + Colab calibration, and hard anti-drift gate

Goal: replace stale scene-fitted simulator fudge factors with a pipeline-independent silicon microbenchmark architecture, Tape-VM & WASM microarchitectural models, fresh local + Google Colab GPU calibration, and an automatic drift failure gate so the project never optimizes against broken numbers again.

#### Check first

1. Audit current `wrela-sim` predictions vs real `--serial` per-pass GPU timestamps on local `m4_air` and `pop-os` across `SCENE 21` and `SCENE 22`, recording exact per-pass error (`%`) and rank-order correlation before changing `toolchain/sim/`.
2. Assert that `wrela-sim` currently has zero staleness detection when `tools/machines/calibration/dataset.json` contains extinct pipelines (`store_seen`, `store_outline`, etc.).

#### Work

1. **Decouple hardware calibration from scene pipelines (`toolchain/sim/src/microbench.rs`):**
   - Build `10` tiny, pipeline-independent Core WebGPU microbenchmarks executed via `wrela-sim bench-micro`:
     1. Pure `f32` FMA, `sfu` (`sin`/`rsqrt`), and `u32` `extractBits` throughput.
     2. Uniform vs divergent `switch (code)` sweep (`32`, `64`, `96`, `128` arms) measuring real L1i cache cliffs and scalar-unit dispatch overhead.
     3. Live-scalar register sweep (`16`, `32`, `48`, `64`, `96`, `128` scalars) measuring exact hardware occupancy steps.
     4. Private scratch spill sweep (`kept = 0, 64, 256, 1024, 4096 B`) separating L1-cached scratch hits from DRAM spills.
     5. `var<workgroup>` SRAM sweep (`0, 2, 4, 8, 16 KiB` on `8x8` vs `16x16` tiles) measuring real LDS occupancy cliffs and bank conflicts.
     6. Streaming L1, L2, and DRAM coalesced vs scattered storage bandwidth.
     7. Hardware 3D `textureSampleLevel` TMU throughput (L1 hit vs miss).
     8. `atomicAdd` / `atomicMin` contention and `workgroupBarrier` latency.
     9. Empty direct and `dispatchWorkgroupsIndirect` launch + Dawn per-buffer barrier floor (`LAUNCH` overhead).
     10. Hardware TBDR raster depth (`0 B` DRAM) vs compute visibility write throughput.
   - Fit physical per-GPU machine parameters directly from these `10` silicon microbenchmarks so rewriting or deleting game pipelines never invalidates hardware calibration.
2. **Add Tape-VM GPU and WASM CPU microarchitectural models (`toolchain/sim/src/{vm_model,cpu_model}.rs`):**
   - Model `switch (code)` L1i footprint (`switch_arms`), `wprof`-measured warp uniformity vs divergence, `min(reg_waves, lds_waves, max_waves)` occupancy, L1-hit scratch probability (`kept_l1_hit_prob`), and real backend VGPR scaling calibrated from Metal `MTLComputePipelineState` and Radeon GPU Analyzer (`RGA`).
   - Add `wrela-sim --cpu` modeling `Tape -> WASM` Micro-JIT vs `Reg8`/`Reg16` chunked SIMD vs scalar WASM on ARM64 (Apple Silicon) and x86-64 (`pop-os`).
3. **Reproducible local + Google Colab multi-GPU calibration harness (`tools/sim-bench/`):**
   - Create a zero-secret, deterministic calibration runner and notebook (`tools/sim-bench/colab_calibrate.ipynb` + `wrela-sim bench-scene --serial`) that runs the `10` microbenchmarks plus current `SCENE 21` and `SCENE 22` per-pass hardware timestamps on local `m4_air` / `pop-os` and on Google Colab GPUs (`nvidia_t4`, `nvidia_l4`, `nvidia_a100`).
   - Replace the extinct Dec-2 `tools/machines/calibration/dataset.json` with versioned per-pass calibration records carrying mandatory `manifest_sha256`, `isa_version`, `captured_at`, `microbench_params`, and `per_pass_ms` fields.
   - Re-run N-GPU leave-one-out cross-validation (`toolchain/sim/src/calibrate.rs`), requiring calibrated physical scales near `1.0` (`0.7 <= scale <= 1.4`, zero `2.4x` fudge factors).
4. **Hard automatic anti-drift gate (`tools/w check` and `tools/w perf`):**
   - Whenever `wrela-sim` runs on a machine with a live GPU (`m4_air` or `pop-os`), compare predicted per-pass timings for that host GPU against live `--serial` hardware timestamps and check dataset pipeline coverage against the active build manifest.
   - Emit a hard **`FAIL sim-drift`** if: (a) median per-pass error on the host GPU exceeds `20%`, (b) pass-ranking / direction match drops below `90%`, or (c) more than `10%` of pipelines in `dataset.json` are extinct from the active manifest.

#### Done when

Extinct Dec-2 calibration rows are deleted and replaced by fresh microbenchmark + per-pass ground truth from local `m4_air` / `pop-os` and Colab (`T4` / `L4` / `A100`). Leave-one-out validation hits `<= 12%` trained median error, `<= 18%` held-out unseen GPU error, and `>= 92%` direction match with all global calibration scales within `[0.7, 1.4]`. `FAIL sim-drift` triggers deterministically on synthetic drift tests and passes on live `SCENE 21` and `SCENE 22`.

---

### Phase 3: Custom mathematical primitives (`EXT_GEO`, `EXT_STOCH`, `EXT_TEMPORAL`, `EXT_PHYS`, `EXT_SPECTRAL`)

Goal: land the 10 frontier custom math primitives from Section 6 inside `toolchain/isa/src/spec.rs` with analytical, statistical, and formal checks.

#### Check first

1. Add rigorous domain verification tests:
   - `MOTOR_XFORM`: verify `L <= 1 + k*eps` and exact normal+tangential 3D velocity on spinning/sliding patterned cylinders (`< 0.15 px` reprojection error, eliminating scalar level-set ghosting).
   - `QMC_SAMPLE`: exact integer `(0,m,2)`-net stratification check over every base-2 elementary interval + radial power-spectrum blue-noise check.
   - `RES_UPDATE_RIS`: unbiasedness z-test (`|mu_hat - mu| <= 4*sigma/sqrt(N)`) on end-to-end generalized RIS with pairwise MIS and shift-map Jacobians across differing spatial domains.
   - `MODAL16_STEP` & `LEAPFROG_STEP`: verify exact $\det J = 1$ energy conservation over `10^6` steps and exact bit-reversibility on integer leapfrog rewind.
   - `HERO_SPEC4`, `SG_IRRAD`, `MBOIT4`, `ChebAff`, `KRAWCZYK_STEP`, `WEINGARTEN`, and `MAT4_ACT` (GroupSort + Björck): verify analytical reference parity and `0` holes in `JUDGE=true`.
2. Add all corresponding entries to `docs/citations.md` in the same commits.

#### Work

1. Implement `MOTOR_XFORM`, `OP_EXT::MOTOR_SLERP`, `Ray-Jet2` `(f, f', f'')`, `OP_EXT::WEINGARTEN`, `ChebAff` + ULP-aware Ball enclosures, `OP_EXT::KRAWCZYK_STEP`, `OP_EXT::IMPLICIT_ROOT` (Tikhonov-damped IFT), and build-time per-Kind Lipschitz certificates.
2. Implement `QMC_SAMPLE` (Laine-Karras Owen Sobol + plastic-constant rank-1 spatiotemporal shift), `OP_EXT::RES_UPDATE_RIS` (with shift-map Jacobian), `SG_IRRAD` (`5 x u32` YCoCg-L1 + anisotropic SG), `SGGX_EVAL`, `OP_EXT::HERO_SPEC4`, and `OP_EXT::MBOIT4_ACCUM/RESOLVE`.
3. Implement `Q32_ADD/MUL`, `OP_EXT::LEAPFROG_STEP`, `OP_EXT::SE3_EXP`, `OP_EXT::MODAL16_STEP`, `OP_EXT::TWO_SUM`, `OP_EXT::DF_ADD/MUL`, `OP_EXT::DOT3_COMP`, `StrictPoly` minimax `@strict` transcendentals, and GroupSort + Björck `OP_EXT::MAT4_ACT`.

#### Done when

All 10 custom math primitives pass analytical, statistical, and 4-target differential fuzz tests with `0` mismatches, and `SCENE 21` / `SCENE 22` grazing silhouette step counts drop by `>= 2x` via `Ray-Jet2`.

---

### Phase 4: Hardware register-file experiment, segment-uniform GPU VM, and native vs Tape tile-fusion calibration

Goal: guide GPU VM design strictly with calibrated `wrela-sim v2` + real RGA/Metal compiler statistics, prove WGSL §15.2 uniformity for collectives, and land the zero-spill `VM_MICRO_12` tier, homogeneous 4-wide packet decode, Hot-`N` native Kind arms, and TMU noise offload.

#### Check first

1. Run a controlled 3-way hardware register-file benchmark on `m4_air` and `amd_rdna2_handheld` (compiled via Tint/Metal and RGA):
   - (a) `VM_MICRO_12`: `12` `u32` pure VGPR locals (`r0..r3` direct + `r4..r11` branchless `select`, `<= 44` scalars, `kept = 0 B`) with `X/Y/Z/ENV/CONST` rematerialization and sparse Algebra 7 width tracking.
   - (b) `VM_FAST_32`: `32` `u32` regs with overflow-only `SPILL_LD_ST` (`<= 72` scalars) + packed `f16` filter widths + `4`-wide `vec4f` quad/voxel packet decode.
   - (c) Tile SRAM budgets: `<= 4 KiB` on `8x8` (`50%` occupancy, `12 B/px` packed tile state) vs `<= 16 KiB` on `16x16` (`50%` occupancy, `1.26x` halo).
2. Measure **native WGSL tile fusion** (`contact_ao + lit` and `upscaled + bloom + post_tone`) *without* interpretation first to isolate DRAM bandwidth savings from VM dispatch cost.
3. Benchmark the `32x32x32` `Rgba8Unorm` L1-resident 3D TMU noise offload for non-`@strict` visual `NOISE3`/`BOXNOISE3` against ALU noise on `m4_air` and `amd_rdna2_handheld`, gated on `tools/w film-judge`.

#### Work

1. Build `lib/engine/vm/gpu_vm.wrela` using codegen-pruned tier entry points (`VM_MICRO_12`, `VM_FAST_32`, `VM_TILE`, `VM_WIDE`, `VM_ADMIN`) enforcing `<= 4 KiB` `var<workgroup>` on `8x8` workgroups and `16x16` workgroups when `8–16 KiB` SRAM is required.
2. Implement **homogeneous 4-wide `vec4f` per-thread packet execution** for `store_bake`, `survey`, and `4` same-`tape_id` compacted dirty pixels in `finish` (using analytical footprint `w`, never cross-Kind `2x2` quads), cutting fetch/decode overhead by `4x`.
3. Implement **workgroup-uniform outer segment dispatch** (`workgroupUniformLoad(seg_hdr) -> barrier-free inner Tape loop until SEG_END -> workgroupBarrier() / WG_REDUCE / WG_SCAN / WG_HIST_SORT`) so `naga`, `tint`, and `toolchain/ir/src/uniformity.rs` verify uniformity statically.
4. Implement the compliant Core WebGPU binding layout (`<= 8` bindings total, `<= 128 MiB` per storage buffer):
   - `tape_slab` (`storage, read`), `slab_world` (`storage, read`), `slab_transient_a` & `slab_transient_b` (`storage, read_write`), `slab_atomics` (`storage, read_write`, `array<atomic<u32>>`), `bricks_3d` (`texture_3d<f32>`), `linear_sampler`, and `dispatch_uniform` (dynamic-offset uniform holding `(entry_pc, region_caps[])`).
   - Keep `indirect_args` in a **separate** `GPUBuffer` bound writable only in `VM_ADMIN` (fixing the WebGPU §19.2 `INDIRECT | STORAGE` validation error).
5. Add **budget-capped Hot-`N` Kind-level superinstruction specialization** (`N <= 16`, total native arm IR `<= 512 ops` AND `peak_live_scalars <= 72`) inside `VM_FAST_32` and optional `FADE5`-prewarped `32^3` TMU visual noise offload.
6. Implement **Bernstein-checked 1D `task_wg_offsets` super-dispatch routing** in `VM_ADMIN` (`0` wasted workgroups, disjoint read/write buffer sets verified statically, `WORKGROUP`-uniform task dispatch).

#### Done when

All GPU VM tiers compile cleanly under `naga`, `tint`, and `--webgpu-core-only`, `>= 75%` of real Tapes fit in zero-spill `VM_MICRO_12`, `VM_FAST_32` + Hot-`N` hits calibrated VGPR/occupancy targets on RGA and Metal stats, and `100%` of uniformity and differential fuzz checks pass.

---

### Phase 5: Empirical GPU pass migration, dirty-pixel compaction, heavyweight splits, and safe VRAM aliasing

Goal: migrate content-driven, wavefront, baking, survey, splicing, and empirically winning screen passes onto the GPU VM tiers while compacting dirty `finish` pixels, coalescing small launches, splitting the 4 heavyweight pipelines, and keeping hardware raster / `7/8` finish reuse intact wherever faster.

#### Check first

1. Record exact calibrated 9-GPU `wrela-sim` baselines for all `49` pipelines in `tools/cost-budget.json`.
2. Enforce a strict non-regression rule: delete a native pipeline *only* when its replacement passes `tools/w check`, `tools/w film-judge`, `PSNR >= 42 dB`, all `light/*` marks, AND matches or beats both `m4_air` and `amd_rdna2_handheld`.

#### Work

1. **Split the 4 worst scalar/spill pipelines in `tools/cost-budget.json`:**
   - Replace `tile_quad+refract_transmissive` (`984` sc) with two thin `MBOIT4` passes (`<= 128` sc each).
   - Split `moving_surface_cs` (`448` sc), `reflect_trace_wf_cs` (`283` sc), and `store_brick_meta_cs` (`3,982 B` `kept`) onto bounded `VM_TILE`/`VM_WIDE` stages (`<= 128` sc, `occ >= 0.55`).
2. **Dirty-pixel compaction + content/spell migration (`VM_MICRO_12` / `VM_FAST_32` / `VM_WIDE`):**
   - Run `WG_SCAN` compaction over the `1/8` (`12.5%`) non-reused pixels before `finish` so `100%` of lanes in every `finish` warp execute active pixels while preserving `7/8` `try_reuse_finish` (`last_gbuf`).
   - Unify `finish_binned_*`, `store_bake_cs` (4-wide voxel packets writing bricks via `slab -> copyBufferToTexture`), `store_far`, `mass_cells_tape`, `light_cells_tape`, `splice`, `fit_tape`, and custom spell rays/forces.
3. **Apply occupancy-safe legal tile fusion (`16x16` tiles, `12 B/px` SRAM packing):**
   - Fuse `contact_ao + lit` (+ prev-frame reprojected reflections, respecting the `finish -> reflect_trace_wf -> reflect_apply` dependency) and fuse `upscaled + bloom + post_tone` in one `18x18` SRAM halo.
   - Migrate wavefront secondary rays (`sun_through_wf`, `rc_march`, `rc_shade`, `restir_di` with `WG_RES_MERGE`, `caustic_trace`, `caustic_splat` with deterministic `ATOMIC_ADD_U32`) onto `VM_TILE` across disjoint transient slabs so independent passes overlap without false barriers.
   - Coalesce small `LAUNCH`-bound admin/cull/reduce passes into one `VM_ADMIN` 1D `task_wg_offsets` super-dispatch (Bernstein-checked disjoint read/write sets) to cut launch bubbles on `intel_arc_b580` and `nvidia_a100`.
4. **Empirical raster decision (`box`, `plane`, `joined`, `grain`, `screen_blit`):**
   - Benchmark a compute tile-list VisBuffer (`screen_tiles_cs` + `tile_prune_cs` + 2-pass `atomicMin` depth/ID) against native TBDR hardware raster (`0.29 ms` on `m4_air`). Keep hardware raster for `box`/`plane`/`joined`/`grain`/`screen_blit` unless compute beats it on both `m4_air` and `amd_rdna2_handheld`.
5. **Translation-validated VRAM aliasing (`toolchain/ir/src/vram_alias.rs`):**
   - Upgrade `vram_alias.rs` to model **loop-carried temporal edges** (`frame t -> t+1` for `HIST_*`, `RadianceCache`, ReSTIR, `splice`) and **zero-workgroup skip hazards** (guarding consumers whenever a producer dispatches `(0, 0, 0)`).
   - Add a standalone **translation validator** verifying every emitted byte layout (`overlapping_lifetimes => disjoint_byte_ranges`) on every `wrela build`.

#### Done when

Active GPU pipelines drop from `49` to `<= 14` (all `O(1)` in world content). Every heavyweight pipeline drops below `128` scalars (`occ >= 0.55`). Dirty-pixel compaction eliminates `7/8` masked idle lanes in `finish`, `VM_ADMIN` super-dispatch cuts `LAUNCH`-bound bubbles on `intel_arc_b580`/`nvidia_a100`, and `SCENE 21` hits `<= 5.0 ms` (`amd_rdna2_handheld`) and `<= 1.4 ms` (`m4_air`) with `0` holes, `PSNR >= 42 dB`, and `tools/w film-judge` `PASS`.

---

### Phase 6: WASM Micro-JIT, 8/16-wide predicated chunked SIMD VM, and zero-alloc `AudioWorklet`

Goal: beat autovectorized compiled WASM on fields, physics, and modal audio inside a `<= 55 KiB` signed-bundle `engine.wasm` microkernel without forcing discrete recursive grammar parsers into float bytecode.

#### Check first

1. Benchmark three WASM execution paths against autovectorized Rust WASM (`-C target-feature=+simd128`) on `4,096` field, physics, collision, and `AudioWorklet` samples on both ARM64 (Apple Silicon) and x86-64 (Pop!_OS, 16 XMM registers):
   - (a) `Tape -> WASM` runtime partial-evaluation Micro-JIT (`<= 8 KiB` emitter via `WebAssembly.compile`).
   - (b) Predicated chunked SIMD VM (`Reg8` `[v128; 2]` on x86-64 to avoid 16-XMM spills; `Reg16` `[v128; 4]` on ARM64).
   - (c) Current 4-wide `eval_packet_4` (`toolchain/tape-jit/src/simd.rs`).

#### Work

1. **Primary path for long-lived Tapes — `Tape -> WASM` Micro-JIT (`toolchain/tape-jit/src/wasm_jit.rs`, `<= 8 KiB`):**
   - Emit compact valid WASM-SIMD128 modules directly from certified Tape v5 streams with live world/spell constants folded as immediates (compiled in `~0.5–1.0 ms` by V8 Liftoff / Wasmtime, letting native register allocation avoid x86-64 XMM spills).
   - Never emit `relaxed-simd` on `@deterministic` Tapes.
2. **Fast zero-compile path for short-lived / untrusted Tapes — Predicated Chunked SIMD VM (`toolchain/tape-jit/src/simd_chunk.rs`):**
   - Add an explicit lane execution mask stack (`exec_mask`) using `v128_bitselect(new, old, mask)` on divergent `SKIP_IF_*` / `FOR_BOUNDED` blocks (with fast scalar skip when all lane masks are zero).
   - Select `Reg8` (`[v128; 2]`) on x86-64 and `Reg16` (`[v128; 4]`) on ARM64, inline unrolled vector loops only for the `~15` hottest Ring 0/2 ops, and dispatch cold ops via one compact helper so raw `engine.wasm` stays `<= 55 KiB`.
   - Strip offline dictionary training (`train_tape_dict` in `wtape.rs`) out of `wasm32` via `#[cfg(not(target_arch = "wasm32"))]` and verify build/server-certified `.wtape` bundles via Ed25519 (`~3 KiB`).
3. **Zero-alloc modal `AudioWorklet` (`web/audio-worklet.js`, `lib/std/audio.wrela`):**
   - Keep the lock-free `SharedArrayBuffer` ring buffer with `0` heap allocations per 128-sample quantum.
   - Execute `OP_EXT::MODAL16_STEP` across `16` parallel material resonators per chunk (`64` modes x `128` samples in `< 10 us`, `0` transcendentals).
4. **Honest CPU/WASM control boundary:**
   - Execute spells, clashes, forces, reactions, fixed-point rollback physics (`LEAPFROG_STEP`, `MOTOR_XFORM`, `0` transcendentals), and modal audio as certified `Tape v5` packets across server and client.
   - Keep discrete recursive grammar/chart parsing (`rules::spell_grammar`), seasonal cipher tables, and DOM/UI bridges in native compiled WASM (`toolchain/wasm/`) unless empirical telemetry justifies bytecode control rules (accepting explicit `<= 3x` native slowdown budget only for server-pushed hot-reloaded rules).

#### Done when

`Tape -> WASM` Micro-JIT and chunked SIMD VM beat autovectorized Rust WASM on bulk field/physics/audio sweeps (`>= 1.5x`). Modal `AudioWorklet` runs `< 10 us` per quantum with `0` allocations. `tools/w web --check` passes with `engine.wasm <= 55 KiB` raw (`<= 28 KiB` Brotli) and `< 500 KiB` total cold boot.

---

### Phase 7: Closed-loop `wprof` Ring 2 mining, 100k fuzz soak, and final ratchets

Goal: automate PGO Ring 2 superop selection under strict hardware admission gates and lock all budgets and visual baselines.

#### Check first

1. Run `100,000` randomized 5-oracle differential fuzz programs (Rust spec, Core WebGPU `wgpu`, WASM Micro-JIT, WASM chunked SIMD, and compiled Lean 4 `step`, plus Ring-2-expanded fallback) across all accuracy classes and algebras.

#### Work

1. Upgrade `toolchain/ir/src/tape/isa_mine.rs` to consume live `wprof 2` GPU and WASM traces (`tools/w pgo --tune`) and emit Ring 2 MDTs into `boot.wtape` plus built-in release fast-paths (generated strictly from each macro's exact Ring 0+1 AST to preserve exactness).
2. Enforce automated admission gates in `isa_mine.rs`:
   - Replaces `>= 3` dynamic ops (or eliminates a memory round-trip) AND saves `>= 1.0%` measured dynamic frame cycles.
   - Adds `0` peak live scalars above the target VM tier cap (verified against calibrated `wrela-sim` / RGA / Metal stats).
3. Lock final `tools/cost-budget.json`, `tools/gate.json` (`--update`), and ratified `tools/goldens/` after visual approval.

#### Done when

`100,000` 5-oracle differential fuzz runs pass with `0` mismatches. `wprof`-mined Ring 2 macros + Hot-`N` Kind-level superinstructions cut dynamic Tape op counts by `>= 25%` with `0` VGPR regression. All verification gates in Section 10 pass.

## 9. Outside methods to cite in `docs/citations.md`

Add each citation to `docs/citations.md` in the same commit that lands the code:

| Source | Where used |
| --- | --- |
| A. Waterman and K. Asanović, *The RISC-V Instruction Set Manual, Volume I: Unprivileged ISA* (RISC-V International) | `toolchain/isa/`: modular Ring 0 core + capability extensions + 32-bit fixed hot alignment + mode-free escape |
| W3C [WebGPU](https://www.w3.org/TR/webgpu/) §19.2 and [WGSL](https://www.w3.org/TR/WGSL/) §15.2 Core 1.0 | `lib/engine/vm/gpu_vm.wrela`: segment-boundary uniformity, separate `indirect_args` buffer, dynamic-offset bind groups, `<= 128 MiB` storage slabs |
| S. Laine, T. Karras, and T. Aila, "Megakernels Considered Harmful: Wavefront Path Tracing on GPUs" (*HPG* 2013) | `lib/engine/vm/gpu_vm.wrela`: register-tier separation, wavefront splits, and warp-coherence sorting |
| A. Celik, P. Nie, C. J. Rossbach, and M. Gligoric, "Design, Implementation, and Application of GPU-Based Java Bytecode Interpreters" (*OOPSLA* / *PACMPL* 2019) | `lib/engine/vm/gpu_vm.wrela`: lockstep GPU bytecode dispatch and parallel warp binning |
| P. Boncz, M. Zukowski, and N. Nes, "MonetDB/X100" (*CIDR* 2005); P. Pedreira et al., "Velox" (*VLDB* 2022) | `toolchain/tape-jit/src/simd_chunk.rs`: L1-aligned predicated chunked vectorized bytecode interpreter |
| Y. Futamura, "Partial Evaluation of Computation Process" (*Systems, Computers, Controls* 1971) | `toolchain/tape-jit/src/wasm_jit.rs`: `Tape -> WASM` runtime partial-evaluation Micro-JIT |
| C. Gunn, "Geometry, Kinematics, and Rigid Body Mechanics in Cayley-Klein Geometries" (PhD thesis, TU Berlin, 2011); E. Lengyel, *Projective Geometric Algebra* | `MOTOR_XFORM`, `OP_EXT::MOTOR_SLERP`: $\mathrm{Cl}^+(3,0,1)$ rigid motors and $\mathfrak{se}(3)$ bivector twists |
| R. Krawczyk, "Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken" (*Computing* 4, 1969) | `OP_EXT::KRAWCZYK_STEP`: certified interval Newton root existence and uniqueness |
| D. E. Knuth, *TAOCP* Vol. 2 §4.2.2 (`TwoSum`); T. J. Dekker (1971) (`TwoProd`); T. Ogita, S. M. Rump, and S. Oishi, "Accurate Sum and Dot Product" (*SIAM J. Sci. Comput.* 2005) | `OP_EXT::{TWO_SUM, DF_ADD, DF_MUL, DOT3_COMP}`: error-free double-`f32` precision without `f64` |
| W. J. Cody and W. Waite, *Software Manual for the Elementary Functions* (Prentice-Hall, 1980) | `StrictPoly`: bit-reproducible RNE-only range reduction and polynomial transcendentals |
| M. Chamberlin, *Musical Applications of Microprocessors* (1985) / V. Zavalishin, *The Art of VA Filter Design* | `OP_EXT::MODAL16_STEP`: unconditionally symplectic coupled-form modal resonator bank |
| A. Wilkie et al., "Hero Wavelength Spectral Sampling" (*EGSR* 2014); W. Jakob and J. Hanika, "A Low-Dimensional Function Space for Efficient Spectral Upsampling" (*EG* 2019) | `OP_EXT::HERO_SPEC4`: 4-wavelength spectral bundle + 3-coeff sigmoid-polynomial albedo uplift |
| J. Wang et al., "All-Frequency Rendering of Dynamic, Spatially-Varying Reflectance" (*SIGGRAPH* 2009); K. Xu et al., "Anisotropic Spherical Gaussians" (*SIGGRAPH Asia* 2013) | `SG_IRRAD`: compact `5 x u32` YCoCg-L1 + anisotropic Spherical Gaussian radiance probe |
| C. Münstermann, S. Krumpen, R. Klein, and C. Peters, "Moment-Based Order-Independent Transparency" (*I3D* 2018) | `OP_EXT::MBOIT4_ACCUM/RESOLVE`: 4-moment transmittance splitting `refract_transmissive` |
| B. Burley, "Practical Hash-based Owen Scrambling" (*JCGT* 2020); M. Roberts, "The Unreasonable Effectiveness of Quasirandom Sequences" (2018) | `QMC_SAMPLE`: zero-table Owen-scrambled Sobol + plastic-constant rank-1 spatiotemporal blue noise |
| B. Bitterli et al., "Spatiotemporal Reservoir Resampling" (*SIGGRAPH* 2020); D. Lin et al., "Generalized Resampled Importance Sampling" (*SIGGRAPH* 2022) | `OP_EXT::RES_UPDATE_RIS`: unbiased generalized RIS with pairwise MIS and shift-map Jacobian |
| C. Anil, J. Lucas, and R. Grosse, "Sorting Out Lipschitz Function Approximation" (*ICML* 2019) | `OP_EXT::MAT4_ACT`: GroupSort + Björck-orthonormal Lipschitz-1 neural SDF residuals |
| T. Nishita, T. W. Sederberg, and M. Kakimoto, "Ray Tracing Trimmed Rational Surface Patches" (*SIGGRAPH* 1990) | `OP_EXT::BERNSTEIN_CLIP`: exact 1D Bézier clipping root isolation |
| S. Williams, A. Waterman, and D. Patterson, "Roofline: An Insightful Visual Performance Model for Multicore Architectures" (*CACM* 52(4), 2009) | `toolchain/sim/`: orthogonal silicon-microbenchmark roofline & occupancy calibration model (`wrela-sim v2`) |

## 10. Verification gates

Every phase commit must pass all gates below:

1. **Single commit gate:** `tools/w check` passes with zero warnings, `0` holes, `0` extras, `PSNR >= 42 dB`, zero `toolchain/isa/` drift, every file `<= 2,500` non-test lines (`tools/layers` Rule 11), and every pipeline inside `tools/cost-budget.json`.
2. **Visual and lighting gates:** `tools/w film-judge` passes on `SCENE 21` and `SCENE 22` across establishing, `0.5 m` close-up, and silhouette views, and all `light/*` marks stay inside `tools/gate-ceilings.json`.
3. **Browser gate:** `tools/w web --check` passes on strict Core WebGPU with `engine.wasm <= 55 KiB` raw and `< 500 KiB` total cold boot.
4. **Formal, oracle, and fuzz gates:** `lake build` in `theory/` passes serially with `0` sorry (when `theory/` is dirty), the 5-oracle `ddmin` differential fuzzer reports `0` violations across all accuracy classes, and the `vram_alias` translation validator reports `0` lifetime overlaps.
5. **Simulator anti-drift gate:** `wrela-sim v2` passes live host GPU `--serial` timestamp comparison (`<= 20%` median per-pass error, `>= 90%` direction match, `<= 10%` extinct pipelines in `dataset.json`, zero `FAIL sim-drift`).
6. **Before/after evidence:** Record exact same-machine before and after numbers (calibrated `wrela-sim v2` 9-GPU ms, live `--serial` GPU ms, RGA/Metal live scalars and `kept` bytes, pipeline count, VRAM MiB, WASM Micro-JIT/chunked ns/item, and `engine.wasm` KiB) in every commit message.
