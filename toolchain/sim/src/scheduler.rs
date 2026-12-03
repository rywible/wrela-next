//! Level 4 warp-scheduler and dependent pointer-chase latency-hiding simulator.
//!
//! Combines Level 2 occupancy (active waves per CU), IR dependency depth (storage loads + 3D
//! brick-atlas hops + non-uniform branches), and Level 4 cache miss latencies via Little's Law
//! to predict exposed latency-stall microseconds when occupancy cannot hide memory latency.

use crate::cache::CacheReport;
use crate::machine::MachineProfile;
use crate::vendor::VendorStats;
use wrela_abi::manifest::StaticCost;

#[derive(Clone, Copy, Debug, Default)]
pub struct LatencyReport {
    /// Average memory/texture round-trip latency in GPU cycles.
    pub avg_miss_cycles: f64,
    /// Latency-hiding efficiency in `(0, 1]`: 1.0 means enough active waves hide all latency.
    pub hiding_efficiency: f64,
    /// Exposed latency stall time in microseconds.
    pub stall_us: f64,
}

pub fn simulate_latency(
    machine: &MachineProfile,
    vendor: &VendorStats,
    cache: &CacheReport,
    sc: StaticCost,
    waves_dispatched: f64,
    total_work_ops: f64,
) -> LatencyReport {
    if waves_dispatched <= 0.0 || cache.total_accesses == 0 {
        return LatencyReport { avg_miss_cycles: 0.0, hiding_efficiency: 1.0, stall_us: 0.0 };
    }

    // Expected memory latency per access given simulated L1/L2 hit rates.
    let l1_miss = (1.0 - cache.l1_hit_rate).clamp(0.0, 1.0);
    let l2_miss = (1.0 - cache.l2_hit_rate).clamp(0.0, 1.0);
    let avg_cycles = cache.l1_hit_rate * machine.l1_latency_cycles
        + l1_miss * cache.l2_hit_rate * machine.l2_latency_cycles
        + l1_miss * l2_miss * machine.dram_latency_cycles;

    // Independent ALU work available per memory/texture operation to hide miss latency.
    let mem_and_tex_static = f64::from(sc.buf_loads + sc.tex2d + sc.tex3d + sc.atomics).max(1.0);
    let alu_static = f64::from(sc.alu_f32 + sc.alu_f16 + sc.alu_int + sc.sfu * 4).max(1.0);
    let alu_per_mem = (alu_static / mem_and_tex_static).clamp(1.0, 128.0);

    // Pointer-chase amplification: shaders with non-uniform branches + many buffer/3D-tex loads
    // serialize dependent hops (dependent tree/graph walks, hash table probes).
    let chase_factor = 1.0
        + 0.15 * (f64::from(sc.non_uniform_branches) / 8.0).min(2.0)
        + 0.25 * cache.brick_thrash_rate;

    // Little's Law: `active_waves_per_cu` waves each issue `alu_per_mem` cycles of useful work
    // while another wave waits `avg_cycles * chase_factor`.
    let hideable_cycles = f64::from(vendor.active_waves_per_cu) * alu_per_mem * 0.5;
    let required_cycles = (avg_cycles * chase_factor).max(1.0);
    let hiding_efficiency = (hideable_cycles / required_cycles).clamp(0.15, 1.0);

    // Exposed stall: each serialized round of waves across all CUs pays the unhidden fraction.
    let waves_per_cu_total = waves_dispatched / f64::from(machine.compute_units.max(1));
    let batches = (waves_per_cu_total / f64::from(vendor.active_waves_per_cu.max(1))).ceil().max(1.0);
    let mem_ops_per_wave = (total_work_ops / waves_dispatched.max(1.0) / 16.0).clamp(1.0, 512.0);
    let unhidden = (1.0 - hiding_efficiency) * avg_cycles * chase_factor;
    let stall_cycles = batches * mem_ops_per_wave.sqrt() * unhidden * 0.25;
    let stall_us = stall_cycles / machine.cycles_per_us().max(1.0);

    LatencyReport { avg_miss_cycles: avg_cycles, hiding_efficiency, stall_us }
}
