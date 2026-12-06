# Compact Tape ISA and Pure Core WebGPU VM optimization plan (Tape v4-C)

Status: completed on `2026-12-05` (`f814fce` through `eeb1ad4` on `t3/cutting-edge-compiler-ideas`).

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Maximize Tape VM throughput using strictly **Core WebGPU** (`one draw path`, one shader variant, zero `if features()` engine branches) across Chrome, Safari, Firefox, Metal, Vulkan, and DX12.

Delete the dual `shader-f16` / `ext_f16.wgsl` compilation path (`313` to `746 KiB` of duplicate WGSL with `0` measured `alu_f16` ops and `104` widen-back `f32(f16(...))` round-trips) under Rule 9 (Wire-or-Delete).

Reduce Tape instruction size from 64 bits to 32 bits (`4` ops per `vec4u`) for eligible finish, distance, and spell tapes.

Eliminate per-thread private-memory spilling, per-op bounds clamping, 19-branch arity checks, and DRAM instruction fetches in `finish_binned_cs` and `finish_binned_128_cs`.

Raise single-MTU zero-knowledge spell capacity in `wrela-tape-jit` from `140` ops to `260` ops inside `1,200 B`.

Keep every `@strict` and `@deterministic` evaluation bit-exact with Tape ISA v3 across all seven algebras.

## 2. Measured baseline and WGSL audit (`SCENE 21`, `SCENE 22`, `HEAD 1b09ea2`)

Measured read-only from compiled `SCENE 21` and `SCENE 22` `game.wasm` builds, generated WGSL (`core_compute_0.wgsl` and `ext_f16.wgsl`), and the `HEAD` (`1b09ea2`) `wrela-sim` 9-GPU baseline.

### 2.1 Instruction mix and eligibility

| Metric | `SCENE 21` (`40` std + `6` giant tapes) | `SCENE 22` (`17` tapes) |
| --- | --- | --- |
| Total analyzed ops (standard tapes) | `25,760` (`201.2 KiB` ops + `28.0 KiB` subtapes) | `4,328` (`33.8 KiB` ops + `19.1 KiB` subtapes) |
| Format R (register-only, `0` consts) | `13,759` (`53.4%`) | `2,725` (`63.0%`) |
| Format I (`f12`-exact inline, `0` pool loads) | `10,561` (`41.0%`) | `1,092` (`25.2%`) |
| Format I (`f32` pool lookup) | `771` (`3.0%`) | `411` (`9.5%`) |
| Format I (`pool4`: `AFFINE_P..=SIN_C`) | `26` (`0.1%`) | `24` (`0.6%`) |
| Format S (`SMIN`/`SMAX`) | `39` (`0.2%`) | `6` (`0.1%`) |
| Wide-only + integer ops | `604` (`2.3%`) | `70` (`1.6%`) |
| Finish-tier (`ACC`) eligible (without `CALL_SUBTAPE`) | `13 / 17` (`76.5%`) | `8 / 8` (`100.0%`) |
| Max unique `f32` constants in any finish tape | `43` scalars (`11 vec4u` = `176 B`) | `31` scalars (`8 vec4u` = `128 B`) |
| `boot.wtape` size | `11,025 B` | `12,173 B` |

### 2.2 Verified WGSL microarchitecture faults

1. **Duplicate `2,048 B` private stack in `finish_binned_128_cs`:** `ext_f16.wgsl:2066-2079` allocates two `array<vec2f, 128>` locals (`l0` and `l1`), runs a 128-iteration zero loop, and copies `1,024 B` before op `0` (`kept = 2235 B` in `tools/cost-budget.json`, `3.28 ms` DRAM spill on `amd_rdna2_handheld`).
2. **Spilled `256 B` private array in `finish_binned_cs`:** `eval_finish_filtered_tape_32` declares `var r = [vec2(0.0); 32]` (`core_compute_0.wgsl:2125`), forcing dynamic private-memory loads and stores on every register op instead of pure VGPR locals.
3. **Oversized `FIN_REGS = 128`:** `100%` of non-giant `>32`-reg tapes across both scenes use `34..=64` GP registers.
4. **19 chained `select()` arity checks + nested `if/else` dispatch:** `core_compute_0.wgsl:2257-2269` executes 13 chained `select()` ops for `tape_need_b` and 6 for `tape_need_t` on every instruction before entering a depth-6 nested `if/else` chain (`wgsl.rs` emits no `switch`).
5. **Per-fetch `arrayLength()` and 4x redundant `vec4u` loads:** `core_compute_0.wgsl:2175` recomputes `min(idx, arrayLength(&r27) - 1u)` inside the inner loop, and lines `19450-19453` issue 4 separate bounds-checked storage loads for `.x`, `.y`, `.z`, `.w` of `tapes[hdr + 3]`.
6. **Unused on-chip SRAM (`var<workgroup>`) on uniform single-kind tiles:** `~92%+` of `8x8` tiles are single-kind (`!mixed`), yet all 64 lanes issue redundant storage-buffer instruction loads instead of 1 cooperative coalesced load into `var<workgroup>` SRAM (1-cycle hardware broadcast, core WebGPU 1.0).
7. **Software `Half2` emulation and idle TMU:** `lib/std/gpu/compute.wrela:973-998` emulates `f16` pack/unpack in software instead of core WebGPU 1.0 `pack2x16float` / `unpack2x16float`, and `tape_box_noise_fast` burns `~110` scalar ALU ops per `NOISE3` while the texture unit sits `99.4%` idle (`9 us` vs `1,464 us` ALU on RDNA2).

### 2.3 `HEAD` (`1b09ea2`) `SCENE 21` `640x360` 9-GPU `wrela-sim` baseline

`finish_binned_cs` and `finish_binned_128_cs` consume `37%` to `51%` of predicted frame time on balanced and handheld GPUs.

| Machine (`wrela-sim`) | Total frame | `finish_binned_cs` | `finish_binned_128_cs` |
| --- | --- | --- | --- |
| `amd_rdna2_handheld` | `13.33 ms` (`75.0 fps`, `DRAM`) | `1.70 ms` (`ALU`, `occ=0.88`) | `3.28 ms` (`DRAM`, `occ=0.72`) |
| `intel_iris_xe` | `7.24 ms` (`138.2 fps`, `DRAM`) | `0.76 ms` (`DRAM`, `occ=1.00`) | `1.85 ms` (`DRAM`, `occ=0.71`) |
| `nvidia_t4` | `4.38 ms` (`228.5 fps`, `DRAM`) | `0.50 ms` (`DRAM`, `occ=0.88`) | `0.94 ms` (`DRAM`, `occ=0.72`) |
| `m4_air` | `3.35 ms` (`298.2 fps`, `ALU`) | `0.77 ms` (`ALU`, `occ=0.65`) | `0.94 ms` (`ALU`, `occ=0.50`) |
| `nvidia_rtx4060` | `3.01 ms` (`332.5 fps`, `DRAM`) | `0.30 ms` (`DRAM`, `occ=0.58`) | `0.90 ms` (`DRAM`, `occ=0.48`) |
| `nvidia_l4` | `2.50 ms` (`400.8 fps`, `DRAM`) | `0.29 ms` (`DRAM`, `occ=0.58`) | `0.72 ms` (`DRAM`, `occ=0.48`) |
| `m4_pro` | `1.80 ms` (`554.9 fps`, `ALU`) | `0.38 ms` (`ALU`, `occ=0.65`) | `0.46 ms` (`ALU`, `occ=0.50`) |
| `intel_arc_b580` | `1.84 ms` (`542.3 fps`, `LAUNCH`) | `0.13 ms` (`ALU`, `occ=1.00`) | `0.17 ms` (`DRAM`, `occ=1.00`) |
| `nvidia_a100` | `1.66 ms` (`603.7 fps`, `LAUNCH`) | `0.17 ms` (`ALU`, `occ=0.44`) | `0.20 ms` (`ALU`, `occ=0.36`) |

## 3. Compact 32-bit encoding (`Tape v4-C`)

Pack `4` compact instructions into each `vec4u` (`x`, `y`, `z`, `w`).

Pad the trailing lanes of the final `vec4u` with `NOP` (`code = 0`, no write) so the GPU executes `4` ops per `vec4u` with zero mid-quad bounds checks.

Claim bit `29` of `out_packed` with zero header-size growth (`KIND_TAPE_VECS = 5` stays unchanged):

- Narrow `peak_regs` mask from `0x3FFF` (14 bits) to `0x03FF` (10 bits, max `1,023` regs).
- Widen flags mask from `0xC000_0000` to `0xFC00_0000`.
- Define `FLAG_COMPACT_32 = 0x2000_0000` (bit `29`).

### 3.1 Arity-coded 7-bit compact opcode map

Encode format and arity directly in bits `4..7` of `code` so the VM replaces all 19 arity checks with single-bit tests:

| Opcode range | Top 3 bits | Format & arity | Single-cycle test |
| --- | --- | --- | --- |
| `0..=15` | `000_xxxx` | Format R unary (`NOP=0`, `NEG`, `ABS`, `SQRT`, `SIN`, `COS`, `EXP`, `LOG`, `COPY`, `FLOOR`, `FRACT`, `CLAMP01`, `FADE5`, `HERMITE3`, `ABS_SIN`, `LEN3`) | `(code & 0x70u) == 0u` |
| `16..=31` | `001_xxxx` | Format R binary (`ADD`, `SUB`, `MUL`, `DIV`, `MIN`, `MAX`, `STEP`, `MOD`, `ATAN2`, `SQ_ADD`, `LEN2`, `DOT3`, `BOXNOISE3`, `FOLD_SYMM`) | `(code & 0x30u) != 0u` (`has_b`) |
| `32..=63` | `01x_xxxx` | Format R ternary (`FMA`, `FMS`, `SAT_FMA`, `MIX`, `SELECT`, `NOISE3`, `HASH`) | `(code & 0x60u) == 0x20u` (`has_t`) |
| `64..=95` | `10x_xxxx` | Format I scalar-immediate (`X`, `Y`, `Z`, `WX`, `WY`, `WZ`, `CONST`, `ADD_C`, `MUL_C`, `POW`, `BOX_AX`, `NORM3`) | `(code & 0x60u) == 0x40u` (`is_imm`) |
| `96..=127` | `11x_xxxx` | Format I `pool4` (`AFFINE_P..=SIN_C`), Format S (`SMIN`, `SMAX`), Format C (`CALL_SUBTAPE`, `RET_SUBTAPE`) | `(code & 0x60u) == 0x60u` |

### 3.2 Word layouts and core-WebGPU hardware decode

Unpack fields using core WebGPU 1.0 `extractBits(word, offset, count)` (compiles to 1-cycle hardware `UBFX` / `V_BFE_U32` / `BFE`).

- **Format R:** `7b code | 6b dst | 6b a | 6b b | 6b t | 1b 0` (`dst`, `a`, `b`, `t` address `0..=34` in `ACC` mode or `0..=63` GP regs in non-`ACC` mode).
- **Format I:** `7b code | 6b dst | 6b a | 12b imm | 1b is_pool`.
  - When `is_pool == 0`, decode `f12` (`1s, 5e, 6m` = IEEE `f16` with 4 zero LSBs) in two branchless core-WebGPU instructions: `unpack2x16float((word >> 15u) & 0xFFF0u).x`.
  - Emit `is_pool = 0` only when `decode_f12(encode_f12(c)).to_bits() == c.to_bits()` (`93.2%` of `SCENE 21` and `72.7%` of `SCENE 22` scalar immediates).
  - Emit `is_pool = 1` with a deduplicated scalar index (`0..=4095`) into `const_off` for every non-`f12` static constant.
  - Allocate a dedicated non-deduplicated slot in `const_off` for every runtime capture (`ConstOrCap::Cap`) and patch it via `patch_const_fn` (`patch_w1_fn` is never called on compact tapes).
  - Order `const_off` entries as: (1) `vec4`-aligned `AFFINE_P..=SIN_C` entries, (2) `SMIN`/`SMAX` scalars (`c_idx < 128`), (3) remaining `Format I` scalars and runtime captures (`idx < 4096`).
- **Format S (`SMIN`, `SMAX`):** `7b code | 6b dst | 6b a | 6b b | 7b c_idx` (`c_idx < 128`).
- **Format C (`CALL_SUBTAPE`, `RET_SUBTAPE`):** `7b code | 14b sub_off | 11b sub_len` (`sub_off <= 16,383` vec4u, `sub_len <= 2,047` ops). Use Format C only in call-stack tiers; inline small subtapes at build time into call-stack-free `finish_binned_cs`.

### 3.3 Eligibility rules

Emit `FLAG_COMPACT_32` when all conditions hold:

1. `has_int == false`.
2. `peak_regs <= 32` when `FLAG_ACC_V3` is set, or `peak_regs <= 64` when `FLAG_ACC_V3` is clear.
3. The tape uses no 64-bit-only ops (`SKIP_IF_GT`, `SKIP_IF_SCALE_LT`, `LOAD`, `LERP_LOAD`, `FBM3`, `MOD_CELL`, `MOD_POLAR`, `MAT4_ACT`).
4. Every `CALL_SUBTAPE` target fits in `14b off` and `11b len` and targets a compact subtape.
5. Every `SMIN` or `SMAX` constant lands at `c_idx < 128`, and total `const_off` scalars stay `<= 4096`.

Otherwise emit the existing 64-bit Tape v3 stream (`FLAG_COMPACT_32 == 0`).

## 4. Implementation phases

### Phase 1: Delete dual `ext_f16.wgsl` path, add Core WebGPU codegen intrinsics, and fix `FIN_REGS` spill

1. **Delete the dual `shader-f16` / `ext_f16.wgsl` compilation path (Rule 9 Wire-or-Delete):**
   - Delete `toolchain/ir/src/precision_opt.rs` and `toolchain/ir/src/opt/narrow_f16.rs`, and remove their exports and `validate_precision_opt_hdr` from `toolchain/ir/src/{lib,opt/mod,verify_opt}.rs`.
   - Delete `narrow_f16_module` in `toolchain/shader/src/lib.rs`.
   - Remove `ext_f16.wgsl` bucket emission and `precision_reports` from `toolchain/driver/src/{build,lib,pipeline_cache}.rs`.
   - Remove `f16_variant` from `toolchain/abi/src/manifest.rs`, `toolchain/host/src/{gpu/mod,lib,serve}.rs`, and `web/host.ts`.
   - Confirm zero perf regression on `tools/w perf --diff` (`SCENE 21` and `SCENE 22`).
2. Emit Core WebGPU `pack2x16float`, `unpack2x16float`, `pack4x8unorm`, `unpack4x8unorm`, `pack4x8snorm`, `unpack4x8snorm`, `extractBits`, `insertBits`, `fma`, and `switch` in `toolchain/shader/src/wgsl.rs`.
3. Route `std::gpu::Half2::encode`/`decode` and `Unorm8x4` through hardware `pack2x16float`/`unpack2x16float` and `pack4x8unorm`/`unpack4x8unorm` on GPU targets.
4. Fix the WGSL fixed-array init codegen bug that emits duplicate `l0` + `l1` stack arrays (`2,048 B` -> `1,024 B`), hoist loop-invariant `arrayLength(&buf) - 1u`, and CSE repeated `.x/.y/.z/.w` loads from the same `vec4u` buffer slot.
5. Shrink `FIN_REGS` from `128` to `64` in `lib/engine/march/store/tape_core.wrela` (`1,024 B` -> `512 B` private stack before packing).
6. Use Core WebGPU `override` specialization constants (`toolchain/shader/src/wgsl.rs:330`) for static VM mode flags so dead branches compile out at pipeline creation.

### Phase 2: Build-time compact emitter (`Tape v4-C`)

1. Narrow `peak_regs` mask from `0x3FFF` to `0x03FF` and widen `flags` mask from `0xC000_0000` to `0xFC00_0000` in `compile.rs`, `splice.wrela`, `tape_filtered.wrela`, and `tape_interval.wrela`.
2. Add `FLAG_COMPACT_32`, the arity-coded opcode table, `encode_f12`, `decode_f12`, and `pack_inst32_v4` in `toolchain/ir/src/derive/tape_v3/isa.rs`.
3. Update `compile.rs` and `subtape.rs` to inline small subtapes into `<= 32`-reg finish tapes, order `const_off`, patch `ConstOrCap::Cap` via `patch_const_fn`, and pack `4` `u32` ops per `vec4u` with `NOP`-padded tails.
4. Add compact-32 decode to `toolchain/ir/src/tape/v3.rs` and verify bit-exactness in `toolchain/ir/src/verify_opt.rs`.

### Phase 3: Pure Core WebGPU hardware Tape VM (`finish_binned_*` and seven algebras)

1. **Cooperative `var<workgroup>` SRAM instruction + constant cache (100% Core WebGPU):**
   - On single-kind `8x8` tiles (`!mixed`, `~92%+` of screen), load the `kind` header once on `tid == 0`, cooperatively fetch `64 x vec4u` (`256` compact ops = `1 KiB`) into `var<workgroup> sh_ops` and up to `64 x vec4f` (`256` consts = `1 KiB`) into `var<workgroup> sh_consts` in one coalesced wave, call `workgroupBarrier()`, and execute straight from on-chip SRAM with zero L2/DRAM traffic and zero `arrayLength()` clamping.
   - Stream additional 256-op chunks in `1 KiB` waves for tapes longer than `256` ops.
2. **Zero-spill VGPR register file (Core `pack2x16float` / `unpack2x16float`):**
   - In `eval_finish_filtered_tape_32`, pack `32` Algebra 7 `(val, width)` registers into `8 x vec4<u32>` hardware VGPR locals via `pack2x16float`/`unpack2x16float` (`kept = 0 B`, zero scratch-memory traffic) while keeping `acc`, `tos`, and `nos` in full `vec2<f32>`.
   - In `eval_finish_filtered_tape` (`FIN_REGS = 64`), pack `r` as `[u32; 64]` (`256 B` — `8x` smaller than the current `2,048 B` double array).
   - If any kind loses precision on `val` in `pack2x16float` (detected by `PSNR < 42 dB` or `film-judge`), keep `val` in `f32` and pack two `f16` filter widths per `u32` instead.
3. **4-op quad unroll + `switch (code)` + `fma`:**
   - Iterate by `vec4u` quad (`quad.x`, `.y`, `.z`, `.w`) with zero `step & 3` muxing and zero mid-quad bounds checks.
   - Dispatch via WGSL `switch (code)` using the 2-bit arity masks and explicit hardware `fma()` for `FMA`, `FMS`, `SAT_FMA`, `MIX`, `FADE5`, and `HERMITE3`.
4. **Vectorized `NOISE3` / `BOXNOISE3` and optional TMU noise offload:**
   - Replace the 14 scalar `hash_u32` calls in `tape_box_noise_fast` (`tape_core.wrela:212-226`) with `vec4<u32>` SIMD hashing (100% bit-exact).
   - Benchmark a `32x32x32` `Rgba8Unorm` L1-resident 3D lattice texture (`128 KiB`, `Address::Repeat`, `Filter::Linear`, 1 hardware trilinear `textureSampleLevel` on the `99.4%`-idle TMU) strictly for non-`@strict` visual finish `NOISE3`/`BOXNOISE3`, gated on `tools/w film-judge` and golden ratification.
5. **Seven-algebra parity:** Add compact-32 decode to `eval_dist_tape`, `eval_sub_tape_4`, and `lib/engine/march/store/tape_interval.wrela`.

### Phase 4: Compact single-MTU `ZkTapePacket` and WASM SIMD128 CPU VM

1. Update `toolchain/tape-jit/src/lib.rs` to emit 32-bit compact ops plus a deduplicated `f32` constant tail inside `ZkTapePacket` (`WTZ2` magic or flag bit) and raise `MAX_JIT_OPS` from `140` to `260` inside `MAX_MTU_BYTES = 1200`.
2. Rewrite `eval_packet_4` in `toolchain/tape-jit/src/simd.rs` with explicit `core::arch::wasm32::f32x4_*` SIMD128 intrinsics over the compact 32-bit stream.
3. Retrain `tape.zdict` in `toolchain/tape-jit/src/wtape.rs` on compact bytecode and verify `< 500 KiB` total cold boot in `tools/w web --check`.

## 5. Deferred items (optional extensions and empirical triggers)

- **`FLAG_REGS_16` (`C16`, `4 x vec4` VGPR tier):** only `20.0%` (`5 / 25`) of finish tapes currently fit in `<= 16` GP registers. Revisit only if register-allocator improvements raise `<= 16`-reg finish coverage to `>= 50%`.
- **Signed `i8` weight packing for `MAT4_ACT`:** revisit only if fitted neural tapes (`fit_tape.wrela`) exceed `5%` of `tapes_gpu` VRAM.
- **Optional WebGPU extensions (`shader-f16`, `subgroups`, `immediate_address_space`, `uniform_buffer_standard_layout`):** keep deferred until universal Chrome/Safari/Firefox support exists and empirical Core WebGPU bottlenecks justify a second path.

## 6. Verification gates

Every phase commit must pass all checks below:

1. **Bit-exactness:** `cargo test --release -p wrela-ir -p wrela-tape-jit` verifies zero ULP difference between compact 32-bit and wide 64-bit outputs across scalar, SIMD4, filtered, grad, ray-jet, interval, and affine algebras.
2. **Commit gate:** `tools/w check` passes with zero warnings, `0` holes, `0` extras, ratified golden `PSNR >= 42 dB`, and all `tools/cost-budget.json` and `<= 2,500`-line file ratchets green.
3. **Visual quality gate:** `tools/w film-judge` passes on `SCENE 21` and `SCENE 22` whenever `pack2x16float` register packing or TMU-offloaded finish noise is enabled.
4. **Web client gate:** `tools/w web --check` passes with `< 500 KiB` total cold boot and passing Spell Workbench round-trips.
5. **Before/after numbers:** Include same-machine before/after metrics in each commit message (`tapes_gpu` KiB, `boot.wtape` KiB, `MAX_JIT_OPS`, `finish_binned_cs` and `finish_binned_128_cs` `wrela-sim` ms, `kept`, `peak_live_scalars`, and 9-GPU FPS).
