//! Level 2 vendor compiler statistics: extracts real register pressure, scratch spills, and
//! occupancy from Vulkan `VK_KHR_pipeline_executable_properties` / offline vendor compilers
//! (`rga`, `metal`), falling back deterministically to static IR liveness + `kept` bytes.

use crate::machine::MachineProfile;
use serde::{Deserialize, Serialize};
use wrela_abi::manifest::StaticCost;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VendorStats {
    /// 32-bit registers allocated per thread/lane.
    pub regs_per_thread: u32,
    /// Per-thread local scratch spill bytes (stack/private arrays + register spill).
    pub scratch_spill_bytes: u32,
    /// Maximum concurrent waves resident on one CU/SM given register file & scratch limits.
    pub active_waves_per_cu: u32,
    /// Occupancy ratio in `(0, 1]`.
    pub occupancy: f64,
    /// Where the stats came from (`"vk_exec_props"`, `"rga"`, `"metal"`, or `"ir_estimate"`).
    pub source: String,
}

/// Optional real hardware stats harvested from `wrela-host --pipelines` or offline vendor tools.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ObservedVendorStats {
    pub regs_per_thread: Option<u32>,
    pub scratch_spill_bytes: Option<u32>,
    pub source: Option<String>,
}

/// Computes register count, local scratch spill bytes, and hardware occupancy for one pipeline
/// on `machine`.
pub fn estimate_vendor_stats(
    machine: &MachineProfile,
    sc: StaticCost,
    kept_bytes: u32,
    observed: Option<&ObservedVendorStats>,
) -> VendorStats {
    // Base register estimate from peak live scalars + ABI overhead, clamped to realistic ISA limits.
    let ir_regs = ((sc.peak_live_scalars as f64 * 0.65).ceil() as u32 + 12).clamp(16, 255);
    let regs = observed
        .and_then(|o| o.regs_per_thread)
        .unwrap_or(ir_regs)
        .clamp(16, 255);

    // Register file capacity in 32-bit registers per CU/SM.
    let reg_file_regs = (machine.reg_file_kb_per_cu * 1024) / 4;
    // Register allocation granularity: round up to multiple of 8 registers per thread.
    let alloc_regs = regs.div_ceil(8) * 8;
    let regs_per_wave = alloc_regs.saturating_mul(machine.wave_width).max(1);
    let max_by_regs = (reg_file_regs / regs_per_wave).clamp(1, machine.max_waves_per_cu);

    // Scratch spill: `kept` bytes plus any excess register pressure beyond architecture's soft limit.
    let reg_cap = if machine.vendor == "nvidia" { 255 } else { 128 };
    let overflow_spill = if sc.peak_live_scalars > reg_cap * 2 {
        (sc.peak_live_scalars - reg_cap * 2) * 4
    } else {
        0
    };
    let scratch_spill_bytes = observed
        .and_then(|o| o.scratch_spill_bytes)
        .unwrap_or_else(|| kept_bytes.saturating_add(overflow_spill));

    // Apple Dynamic Caching shares on-chip SRAM flexibly across registers & threadgroup memory.
    let active_waves_per_cu = if machine.vendor == "apple" {
        // Dynamic Caching softens cliff drops at register thresholds.
        let soft = ((f64::from(reg_file_regs) / f64::from(regs * machine.wave_width)).floor()
            as u32)
            .clamp(1, machine.max_waves_per_cu);
        soft.max(max_by_regs)
    } else {
        max_by_regs
    };

    let occupancy = (f64::from(active_waves_per_cu) / f64::from(machine.max_waves_per_cu.max(1)))
        .clamp(0.05, 1.0);
    let source = observed
        .and_then(|o| o.source.clone())
        .unwrap_or_else(|| "ir_estimate".into());

    VendorStats {
        regs_per_thread: regs,
        scratch_spill_bytes,
        active_waves_per_cu,
        occupancy,
        source,
    }
}
