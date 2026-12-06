# Non-Tape frame bandwidth and occupancy plan (Pure Core WebGPU)

Status: active companion plan to `docs/plans/tape-compact-isa.md` (reconciled with `88207ff` and Tape v4-C on `2026-12-05`).

This document uses ASD-STE100. Each sentence gives one instruction or one fact.

## 1. Goal

Maximize non-Tape frame performance using strictly **Core WebGPU** (`one draw path`, one shader variant, zero `if features()` branches) across Chrome, Safari, Firefox, Metal, Vulkan, and DX12.

Keep zero dependencies on optional WebGPU extensions (`shader-f16`, `texture-formats-tier1/2`, `rg11b10ufloat-renderable`, `subgroups`, `immediate_address_space`, `TRANSIENT_ATTACHMENT`, `fragment_depth`).

Cut screen-space DRAM bandwidth `2x` to `8x` across `place`, `gbuf`, `sun_*`, `raw_ao`, and `hdr`.

Cut 3D brick-atlas traffic in `box_vs+box_fs` and `sun_through_wf_cs` with 64-bit per-brick occupancy bitmasks, `textureGather`, and tighter occlusion culling.

Raise GPU wave occupancy in `rc_trace_rays` and `caustic_splat` from `0.21` to `>= 0.60`.

Eliminate intermediate DRAM round-trips and GPU launch bubbles with cooperative `var<workgroup>` SRAM neighborhoods and pass fusion.

## 2. Measured baseline (`HEAD 1b09ea2`, `SCENE 21` `640x360`, `wrela-sim`)

| Non-Tape bucket | `amd_rdna2_handheld` (`13.33 ms`) | `m4_air` (`3.35 ms`) | `nvidia_rtx4060` (`3.01 ms`) | Dominant bottleneck |
| --- | --- | --- | --- | --- |
| Primary brick march (`box_vs+box_fs`) | `1.97 ms` (`14.8%`) | `0.29 ms` (`8.5%`) | `0.29 ms` (`9.8%`) | `DRAM` (`l2=0.06` RDNA2), brick overdraw |
| Sun shadow march (`sun_through_wf_cs`) | `1.33 ms` (`10.0%`) | `0.19 ms` (`5.7%`) | `0.26 ms` (`8.6%`) | `DRAM` (`l2=0.05` RDNA2), `Rgba32Float` sun buffers |
| G-buffer resolve (`resolve_cs`) | `0.83 ms` (`6.2%`) | `0.08 ms` (`2.5%`) | `0.09 ms` (`2.9%`) | Pure `DRAM` (`0.72 ms` DRAM vs `0.03 ms` ALU on RDNA2) |
| Screen lighting & post (`upscaled_cs`, `cover+lit`, `bloom_fs`, `contact_ao`, `post_tone`) | `1.94 ms` (`14.6%`) | `0.33 ms` (`9.9%`) | `0.25 ms` (`8.4%`) | `DRAM` / `L2` on `Rgba16Float` + `Rgba32Float` targets |
| Radiance cache trace (`rc_trace_rays`) | `0.47 ms` (`3.5%`) | `0.22 ms` (`6.4%`) | `0.07 ms` (`2.5%`) | Register-crushed (`occ=0.21` M4/4060, `293` scalars) |
| Caustic splat (`caustic_splat`) | `0.18 ms` (`1.3%`) | `0.08 ms` (`2.3%`) | `0.04 ms` (`1.3%`) | Register-crushed (`occ=0.21` M4/4060, `282` scalars) |

Current screen-space memory footprint per pixel remains `>= 80 B/px` after `88207ff` (which already deleted `sun_half_a/b/also`, narrowed `sun_half_vis` to `R32Float`, and moved `contact_ao_cs` and `reflect_apply_cs` to `@compute(8, 8)`):

- `place` (`state_a`, `state_b`, `last_place` in `lib/engine/march/march.wrela`): `Rgba32Float` (`16 B/px`).
- `sun_*` (`sun_a`, `sun_b`, `sun_also`, `last_sun` in `march.wrela`): `Rgba32Float` (`16 B/px`).
- `gbuf` (`GBUF_A`, `GBUF_B`, `GBUF_C`, `GBUF_N`, `GBUF_MOTION` in `common.wrela:9-14`): 5 layers of `Rgba16Float` (`40 B/px`).
- `hdr`, `hdr_b`, `raw_rc`, `raw_ao`, `RadianceCache::rad`: `Rgba16Float` (`8 B/px` each); `sun_half_vis`: `R32Float` (`4 B/px`).

## 3. Prerequisite completed (`tape-compact-isa.md` `f814fce..eeb1ad4`)

Core WebGPU `pack2x16float`, `unpack2x16float`, `pack4x8unorm`, `unpack4x8unorm`, `extractBits`, `fma`, `switch`, `override` specialization, hoisted `arrayLength()`, and `vec4u` load CSE are already landed in `toolchain/shader/src/wgsl.rs`.

## 4. Implementation phases

### Phase 1: Single-path Core WebGPU screen-space buffer compression (`2x` to `8x` less DRAM)

Use strictly Core WebGPU storage+render formats already wired in `toolchain/shader/src/wgsl.rs` (`Rg32Uint`, `R32Uint` including Core `read_write` storage, and `Rgba8`) so every browser executes one identical draw path:

1. **Compress `place` from `Rgba32Float` (`16 B/px`) to Core `Rg32Uint` (`8 B/px`, `2x` smaller):**
   - Pack unit normal `n` into `.x` via `Oct32::encode(n).bits` (`16+16`-bit octahedral, higher accuracy than `f16`).
   - Pack full `f32` hit distance `t` into `.y` via `bitcast_u32(t)`.
   - Add one shared helper `load_place` / `pack_place` in `lib/engine/march/common.wrela` and update `box_fs`, `plane_fs`, `resolve_cs`, `finish.wrela`, `shadows.wrela`, `shade.wrela`, `upscale.wrela`, `reflect.wrela`, and `caustics.wrela`.
2. **Pack `raw_ao`, `macro_ao`, and `sun_half_vis` into one Core `Texture<Rgba8>` (`1 B/px` per channel, `4x` to `8x` smaller):**
   - Store contact AO in `.r`, macro AO in `.g`, sun visibility in `.b`, and mask/penumbra in `.a` (`4 B/px` total with free hardware bilinear filtering, replacing `Rgba16Float` `raw_ao` and `R32Float` `sun_half_vis`).
3. **Compress `sun_*` from `Rgba32Float` (`16 B/px`) to Core `R32Uint` (`4 B/px`, `4x` smaller) or `Rg32Uint` (`8 B/px`, `2x` smaller):**
   - Pack `(blocker_t, vis, penumbra, state)` into Core `R32Uint` (also enabling Core `read_write` in-place storage) or `Rg32Uint` (if exact `f32` `blocker_t` is required by `light/*` gate marks and `shadows.wrela:225-239`).
4. **Split and slim `gbuf` from `40 B/px` (`5 x Rgba16Float`) to `20 B/px` (`2x` smaller):**
   - Store `GBUF_A` (`albedo.rgb, roughness`) and `GBUF_C` (`ior_norm, transmission, subsurface, coat`) in a 2-layer Core `TextureArray<Rgba8>` (`4 B/px` each).
   - Store `GBUF_MOTION` (`vel.xy`) in Core `Texture<R32Uint>` via `pack2x16float` (`4 B/px`, Core `read_write` compatible).
   - Keep `GBUF_B` (`emits.rgb, metallic`) and `GBUF_N` (`bump, tilt.xy, film_nm` / thermal) in a 2-layer `TextureArray<Rgba16Float>` (`8 B/px` each).
   - Delete the old 5-layer `Rgba16Float` array in the same commit (Rule 9 Wire-or-Delete).
5. **Compress non-negative HDR targets (`hdr`, `hdr_b`, `bloom`, `raw_rc`, `RadianceCache::rad`) from `Rgba16Float` (`8 B/px`) to Core `R32Uint` (`rgb9e5`, `4 B/px`, `2x` smaller):**
   - Encode linear RGB into `R32Uint` via one shared `pack_rgb9e5` / `unpack_rgb9e5` helper (higher blue precision than `rg11b10ufloat`, 100% Core `read_write` storage compatible, zero format branching).
   - Read `s.transmission` from `GBUF_C` instead of widening `hdr` to 8 bytes.

### Phase 2: 64-bit brick occupancy bitmasks, `textureGather`, and tighter culling

1. **Add a `vec2u` (`8 B`) `4x4x4` empty-subcell occupancy bitmask per brick:**
   - Compute the 64-bit mask inside `store_bake_cs` / `store_brick_meta_cs` (`lib/engine/march/store/cache.wrela:1027`): set bit `(sx + sy * 4 + sz * 16)` to `1` iff the `2x2x2` sub-cell contains a sign change or `min(|d|) < sqrt(3) * voxel`.
   - Store one `vec2u` per brick slot inside `store_index` (`8 B * slots`, `<= 128 KiB` for 16k slots).
2. **Skip empty sub-cells in `box_fs` and `sun_through_wf_cs`:**
   - Test the sub-cell bit in `mask.x` / `mask.y` (using Core `countTrailingZeros` / bit-test) before sampling `Texture3d<R16Float>`, advancing straight to the next `2x2x2` boundary on `0` with zero 3D texture fetches.
3. **Front-to-back brick sorting and tighter Hi-Z rejection:**
   - Sort visible brick instances in `draw_prep_cs` (`lib/engine/march/store/boxes.wrela`) into coarse front-to-back depth buckets so early-Z rejects occluded bricks before `box_fs` runs.
4. **Use Core `textureGather` (`toolchain/shader/src/wgsl.rs:2405`) for 4-texel single-tap reductions:**
   - Replace 4 separate `textureLoad` calls with 1 `textureGather` instruction in `hiz_build_cs` (`min` of 4 depths), `upscaled_cs` depth dilation, `half_depth_macro_ao_cs`, and `bloom` downsampling.
5. **Stage `10x10` `last_sun` edge-check tiles in `var<workgroup>`:**
   - In `sun_through_wf_cs` (`shadows.wrela:225-239`), cooperatively load the padded `10x10` `last_sun` neighborhood into `var<workgroup>` once per `8x8` tile so the 5-tap shadow-edge check reads 1-cycle SRAM instead of 5 DRAM loads per pixel.

### Phase 3: Wavefront split for register-crushed `rc_trace_rays` and `caustic_splat`

1. **Split `rc_trace_rays` (`occ = 0.21`, `293` live scalars) into two thin compute passes:**
   - `rc_march_cs`: trace `RC_RAYS` rays through `Baked` / `Beside` and write a compact `16 B` hit record (`hit_pos.xyz`, packed `hit_t` / `Oct32` normal / `instance_id` / `missed` flag) into a flat `GpuBuffer<vec4u>`.
   - `rc_shade_cs`: evaluate direct sun, local lights, sky, and previous-frame `RadianceCache` bounce at hit points, and push secondary seeds.
   - Target `peak_live_scalars <= 128` and `occupancy >= 0.60` on M4 and RTX 4060, and delete monolithic `rc_trace_rays` in the same commit.
2. **Split `caustic_splat` (`occ = 0.21`, `282` live scalars) into `caustic_trace_cs` + `caustic_splat_cs`:**
   - Separate photon ray-marching from receiver depth-testing and atomic irradiance splatting so occupancy rises from `0.21` to `>= 0.55`.

### Phase 4: Cooperative `var<workgroup>` SRAM neighborhoods, `override` specialization, and pass fusion

1. **Cooperative `var<workgroup>` tile caches (Core WebGPU):**
   - In `upscaled_cs` (`lib/engine/march/upscale.wrela:222`), load the padded `10x10` `low` (`hdr`) and `place` neighborhood into `var<workgroup>` once per `8x8` tile so all 9 YCoCg neighborhood taps and 5 depth-dilation taps run out of on-chip SRAM.
   - Convert `cover+lit` (`lib/engine/march/shade.wrela`) to `@compute(8, 8)` (`lit_cs`) and load the tile's active `Light` structs into `var<workgroup>` once per tile.
2. **Core `override` specialization:**
   - Specialize static mode flags (`SCALE_2X`, feature-free filter modes) with Core `override` constants so dead branches compile out at pipeline creation.
3. **Fuse adjacent full-screen bandwidth passes:**
   - Fuse `contact_ao_cs` + `lit_cs` + `reflect_apply_cs` into one tiled compute pass (`shade_tile_cs`) so `raw_ao` and intermediate `hdr` stay in VGPRs instead of round-tripping through DRAM.
   - Fuse `upscaled_cs` + bloom bright-pass prefilter (and combine `bloom_tail_cs` + `post_tone`) to eliminate 3 full-screen DRAM passes and shrink launch bubbles on `intel_arc_b580`, `nvidia_a100`, and `m4_pro`.
   - Delete every superseded pass in the same commit (Rule 9 Wire-or-Delete).

## 5. Deferred items (revisit only once universally supported across Chrome, Safari, and Firefox)

- **`shader-f16` dual shader variants:** deleted in `tape-compact-isa.md` Phase 1 to preserve one shader path and eliminate `f16` overflow/underflow drift across browsers.
- **Dual-format Tier 1 textures (`rg11b10ufloat-renderable`, `texture-formats-tier1`):** avoided to keep one draw path and zero Core-fallback rot; revisit only if Firefox ships stable support and hardware filtering on `hdr` becomes measurable.
- **`fragment_depth` (`@builtin(frag_depth, less)`):** re-enables hardware Early-Z rejection in `box_fs` despite manual reversed-Z depth writes; revisit once Chrome stabilizes compiler issues and Safari/Firefox ship support.
- **`TRANSIENT_ATTACHMENT`, `texture-formats-tier2`, `subgroups`, and `immediate_address_space`:** revisit once cross-browser support reaches baseline.

## 6. Verification gates

Every phase commit must pass all checks below:

1. **Commit gate:** `tools/w check` passes with zero warnings, `0` holes, `0` extras, ratified golden `PSNR >= 42 dB`, and every pipeline inside `tools/cost-budget.json` and `<= 2,500` non-test lines (`tools/layers` Rule 11).
2. **Visual quality gate:** `tools/w film-judge` passes on `SCENE 21` and `SCENE 22` after every G-buffer, `place`, `sun_*`, `ao`, and `hdr` format change.
3. **Lighting regression check:** All `light/*` gate tests (`light/sun`, `light/candle`, `light/glass_caustic`, `light/thin_wall`, `light/flash_alcove`) remain within `tools/gate-ceilings.json`.
4. **Browser gate:** `tools/w web --check` passes on the single Core WebGPU path with `< 500 KiB` total cold boot.
5. **Before/after numbers:** Include same-machine before/after metrics in each commit message (`box_fs`, `sun_through_wf_cs`, `resolve_cs`, `rc_trace_rays`, `cover+lit`, `upscaled_cs` `wrela-sim` ms, occupancy, total VRAM MiB, and 9-GPU FPS).
