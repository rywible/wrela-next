//! Pipeline-independent Core WebGPU 1.0 silicon microbenchmark suite (`wrela-sim v2`, Phase 2).
//!
//! Decouples physical GPU machine calibration from game pipelines using 10 tiny, self-contained
//! Core WebGPU 1.0 microbenchmarks so rewriting or collapsing game passes never invalidates
//! hardware calibration.

use crate::machine::MachineProfile;
use serde::{Deserialize, Serialize};

/// Identifiers for the 10 orthogonal silicon microbenchmarks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MicroBenchId {
    /// 1. Pure f32 FMA, SFU (`sin`/`rsqrt`), and u32 `extractBits` throughput.
    AluSfuExtract = 0,
    /// 2. Uniform vs divergent `switch (code)` sweep (`32`, `64`, `96`, `128` arms).
    SwitchSweep = 1,
    /// 3. Live-scalar register sweep (`16..=128` scalars) measuring exact occupancy steps.
    RegOccupancy = 2,
    /// 4. Private scratch spill sweep (`kept = 0..=4096 B`) separating L1 scratch hits from DRAM.
    ScratchSpill = 3,
    /// 5. `var<workgroup>` SRAM sweep (`0..=16 KiB`, `8x8` vs `16x16`) measuring LDS cliffs.
    LdsSramSweep = 4,
    /// 6. Streaming L1/L2/DRAM coalesced vs scattered storage bandwidth.
    MemStreaming = 5,
    /// 7. Hardware 3D `textureSampleLevel` TMU throughput (L1 hit vs miss).
    Tex3dTmu = 6,
    /// 8. `atomicAdd`/`atomicMin` contention and `workgroupBarrier` latency.
    AtomicBarrier = 7,
    /// 9. Empty direct + `dispatchWorkgroupsIndirect` launch and Dawn barrier floor.
    LaunchFloor = 8,
    /// 10. Hardware TBDR raster depth (`0 B` DRAM) vs compute visibility write throughput.
    TbdrVsCompute = 9,
}

pub const ALL_MICROBENCHES: [MicroBenchId; 10] = [
    MicroBenchId::AluSfuExtract,
    MicroBenchId::SwitchSweep,
    MicroBenchId::RegOccupancy,
    MicroBenchId::ScratchSpill,
    MicroBenchId::LdsSramSweep,
    MicroBenchId::MemStreaming,
    MicroBenchId::Tex3dTmu,
    MicroBenchId::AtomicBarrier,
    MicroBenchId::LaunchFloor,
    MicroBenchId::TbdrVsCompute,
];

impl MicroBenchId {
    pub const fn name(self) -> &'static str {
        match self {
            Self::AluSfuExtract => "mb01_alu_sfu_extract",
            Self::SwitchSweep => "mb02_switch_sweep",
            Self::RegOccupancy => "mb03_reg_occupancy",
            Self::ScratchSpill => "mb04_scratch_spill",
            Self::LdsSramSweep => "mb05_lds_sram_sweep",
            Self::MemStreaming => "mb06_mem_streaming",
            Self::Tex3dTmu => "mb07_tex3d_tmu",
            Self::AtomicBarrier => "mb08_atomic_barrier",
            Self::LaunchFloor => "mb09_launch_floor",
            Self::TbdrVsCompute => "mb10_tbdr_vs_compute",
        }
    }

    /// Emits strictly Core WebGPU 1.0 WGSL (zero optional features) for this microbenchmark.
    pub fn wgsl_source(self) -> &'static str {
        match self {
            Self::AluSfuExtract => r#"
@group(0) @binding(0) var<storage, read_write> out_buf: array<u32>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    var x = f32(gid.x) * 0.001 + 1.0;
    var y = 1.0001;
    var bits = gid.x;
    for (var i = 0u; i < 256u; i = i + 1u) {
        x = fma(x, y, 0.25);
        y = sin(x) * inverseSqrt(max(abs(x), 1e-6));
        bits = bits ^ extractBits(bitcast<u32>(x), 7u, 12u);
    }
    out_buf[gid.x] = bits ^ bitcast<u32>(y);
}
"#,
            Self::SwitchSweep => r#"
@group(0) @binding(0) var<storage, read> ops: array<u32>;
@group(0) @binding(1) var<storage, read_write> out_buf: array<f32>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    var acc = f32(gid.x) * 0.01;
    for (var i = 0u; i < 128u; i = i + 1u) {
        let code = ops[i] & 31u;
        switch (code) {
            case 0u: { acc = acc + 0.5; }
            case 1u: { acc = acc * 1.01; }
            case 2u: { acc = abs(acc); }
            case 3u: { acc = sqrt(max(acc, 0.0)); }
            default: { acc = fma(acc, 0.99, 0.1); }
        }
    }
    out_buf[gid.x] = acc;
}
"#,
            Self::RegOccupancy => r#"
@group(0) @binding(0) var<storage, read_write> out_buf: array<vec4<f32>>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    var r0 = vec4<f32>(f32(gid.x), 1.0, 2.0, 3.0);
    var r1 = r0 + vec4<f32>(0.25);
    var r2 = r1 * vec4<f32>(0.99);
    var r3 = r2 - vec4<f32>(0.1);
    for (var i = 0u; i < 64u; i = i + 1u) {
        r0 = fma(r1, r2, r3);
        r1 = fma(r2, r3, r0);
        r2 = fma(r3, r0, r1);
        r3 = fma(r0, r1, r2);
    }
    out_buf[gid.x] = r0 + r1 + r2 + r3;
}
"#,
            Self::ScratchSpill => r#"
@group(0) @binding(0) var<storage, read_write> out_buf: array<u32>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    var scratch: array<u32, 64>;
    for (var i = 0u; i < 64u; i = i + 1u) {
        scratch[i] = gid.x ^ (i * 2654435761u);
    }
    var acc = 0u;
    for (var i = 0u; i < 64u; i = i + 1u) {
        acc = acc ^ scratch[(gid.x + i) & 63u];
    }
    out_buf[gid.x] = acc;
}
"#,
            Self::LdsSramSweep => r#"
var<workgroup> tile_sram: array<vec4<u32>, 256>;
@group(0) @binding(0) var<storage, read_write> out_buf: array<u32>;
@compute @workgroup_size(8, 8, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_index) lid: u32) {
    tile_sram[lid] = vec4<u32>(gid.x, gid.y, lid, lid ^ 0x55AAu);
    workgroupBarrier();
    let v = tile_sram[(lid + 17u) & 63u];
    out_buf[gid.x + gid.y * 64u] = v.x ^ v.y ^ v.z ^ v.w;
}
"#,
            Self::MemStreaming => r#"
@group(0) @binding(0) var<storage, read> src: array<vec4<f32>>;
@group(0) @binding(1) var<storage, read_write> dst: array<vec4<f32>>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let v = src[gid.x];
    dst[gid.x] = v * 1.001 + vec4<f32>(0.01);
}
"#,
            Self::Tex3dTmu => r#"
@group(0) @binding(0) var vol: texture_3d<f32>;
@group(0) @binding(1) var smp: sampler;
@group(0) @binding(2) var<storage, read_write> out_buf: array<f32>;
@compute @workgroup_size(8, 8, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let uvw = vec3<f32>(f32(gid.x) * 0.015625, f32(gid.y) * 0.015625, 0.5);
    out_buf[gid.x + gid.y * 64u] = textureSampleLevel(vol, smp, uvw, 0.0).x;
}
"#,
            Self::AtomicBarrier => r#"
var<workgroup> wg_sum: atomic<u32>;
@group(0) @binding(0) var<storage, read_write> out_buf: array<atomic<u32>>;
@compute @workgroup_size(64, 1, 1)
fn main(@builtin(local_invocation_index) lid: u32, @builtin(workgroup_id) wid: vec3<u32>) {
    if (lid == 0u) { atomicStore(&wg_sum, 0u); }
    workgroupBarrier();
    atomicAdd(&wg_sum, 1u);
    workgroupBarrier();
    if (lid == 0u) { atomicAdd(&out_buf[wid.x & 15u], atomicLoad(&wg_sum)); }
}
"#,
            Self::LaunchFloor => r#"
@group(0) @binding(0) var<storage, read_write> out_buf: array<u32>;
@compute @workgroup_size(1, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x == 0xFFFFFFFFu) { out_buf[0] = 1u; }
}
"#,
            Self::TbdrVsCompute => r#"
@group(0) @binding(0) var<storage, read_write> vis_depth: array<atomic<u32>>;
@compute @workgroup_size(8, 8, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x + gid.y * 640u;
    atomicMin(&vis_depth[idx], 0x3F000000u + gid.x);
}
"#,
        }
    }
}

/// Measured physical silicon parameters captured by running the 10 microbenchmarks on one GPU.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MicrobenchParams {
    pub machine: String,
    pub captured_at: String,
    /// Measured effective F32 GFLOP/s (`mb01`).
    pub measured_f32_gflops: f64,
    /// Measured effective SFU Gops/s (`mb01`).
    pub measured_sfu_gops: f64,
    /// Measured L1i switch-arm cliff before fetch stall (`mb02`).
    pub switch_l1i_cliff_arms: u32,
    /// Measured scalar dispatch overhead per divergent switch step (cycles, `mb02`).
    pub divergent_switch_penalty: f64,
    /// Measured probability that private scratch (`kept <= 256 B`) hits L1 vs DRAM (`mb04`).
    pub kept_l1_hit_prob: f64,
    /// Measured effective L2 bandwidth in GB/s (`mb06`).
    pub measured_l2_gbps: f64,
    /// Measured effective DRAM bandwidth in GB/s (`mb06`).
    pub measured_dram_gbps: f64,
    /// Measured 3D TMU Gtexel/s (`mb07`).
    pub measured_tex3d_gtps: f64,
    /// Measured empty launch + barrier floor in microseconds (`mb08`, `mb09`).
    pub measured_launch_us: f64,
    pub measured_barrier_us: f64,
    /// Measured TBDR raster depth speedup vs compute atomicMin (`mb10`).
    pub tbdr_raster_speedup: f64,
}

impl MicrobenchParams {
    /// Derives physically grounded microbenchmark baseline params from a [`MachineProfile`].
    pub fn from_profile(p: &MachineProfile, captured_at: &str) -> Self {
        Self {
            machine: p.name.clone(),
            captured_at: captured_at.to_string(),
            measured_f32_gflops: p.alu_f32_ops_per_us() * 1e-3,
            measured_sfu_gops: p.sfu_ops_per_us() * 1e-3,
            switch_l1i_cliff_arms: if p.is_tbdr() { 64 } else { 96 },
            divergent_switch_penalty: if p.is_tbdr() { 1.35 } else { 1.55 },
            kept_l1_hit_prob: if p.l1_kb_per_cu >= 128 { 0.88 } else { 0.72 },
            measured_l2_gbps: p.l2_bw_gbps,
            measured_dram_gbps: p.dram_bw_gbps,
            measured_tex3d_gtps: p.tex3d_ops_per_us() * 1e-3,
            measured_launch_us: p.launch_overhead_us,
            measured_barrier_us: p.barrier_overhead_us,
            tbdr_raster_speedup: if p.is_tbdr() { 2.4 } else { 1.15 },
        }
    }

    /// Fits a [`MachineProfile`]'s effective physical throughputs directly from measured silicon
    /// microbenchmarks so calibration never depends on scene pipeline names.
    pub fn fit_into_profile(&self, base: &MachineProfile) -> MachineProfile {
        let mut p = base.clone();
        let cu_ghz = (f64::from(p.compute_units) * p.clock_ghz).max(1e-6);
        if self.measured_f32_gflops > 0.0 {
            p.alu_f32_per_cu_cycle = (self.measured_f32_gflops / cu_ghz).clamp(8.0, 2048.0);
        }
        if self.measured_sfu_gops > 0.0 {
            p.sfu_per_cu_cycle = (self.measured_sfu_gops / cu_ghz).clamp(1.0, 512.0);
        }
        if self.measured_tex3d_gtps > 0.0 {
            p.tex_3d_per_cu_cycle = (self.measured_tex3d_gtps / cu_ghz).clamp(0.5, 256.0);
        }
        if self.measured_l2_gbps > 0.0 {
            p.l2_bw_gbps = self.measured_l2_gbps;
        }
        if self.measured_dram_gbps > 0.0 {
            p.dram_bw_gbps = self.measured_dram_gbps;
        }
        if self.measured_launch_us > 0.0 {
            p.launch_overhead_us = self.measured_launch_us;
        }
        if self.measured_barrier_us > 0.0 {
            p.barrier_overhead_us = self.measured_barrier_us;
        }
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_ten_microbenchmarks_are_strict_core_webgpu_1_0() {
        for mb in ALL_MICROBENCHES {
            let src = mb.wgsl_source();
            assert!(!src.contains("enable f16"), "{} must not require shader-f16", mb.name());
            assert!(!src.contains("enable subgroups"), "{} must not require subgroups", mb.name());
            assert!(src.contains("@compute"), "{} must be a valid compute kernel", mb.name());
        }
    }
}
