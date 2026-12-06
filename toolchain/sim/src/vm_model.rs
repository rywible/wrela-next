//! Tape-VM GPU Microarchitectural Performance Model (`wrela-sim v2`, Phase 2).
//!
//! Models `switch (code)` L1i cache footprint, `wprof`-measured warp uniformity vs divergence,
//! `min(reg_waves, lds_waves, max_waves)` occupancy, L1-hit scratch spill probability
//! (`kept_l1_hit_prob`), and RGA/Metal VGPR scaling for `VM_MICRO_12`, `VM_FAST_32`, `VM_TILE`,
//! `VM_WIDE`, and `VM_ADMIN`.

use crate::machine::MachineProfile;
use crate::microbench::MicrobenchParams;
use serde::{Deserialize, Serialize};

/// Static + profile descriptor of one Tape VM compute tier dispatch.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TapeVmWorkload {
    pub tier_name: String,
    pub switch_arms: u32,
    pub live_scalars: u32,
    pub kept_bytes: u32,
    pub workgroup_sram_bytes: u32,
    pub workgroup_threads: u32,
    pub invocations: u64,
    pub mean_tape_ops: f64,
    /// Fraction of warps where all lanes execute the same `tape_id` (`0.0..=1.0`).
    pub warp_uniformity: f64,
    /// Effective FLOPs per interpreted Tape opcode (higher for macro-ops like `MOTOR_XFORM`).
    pub flops_per_op: f64,
    /// Active pixel/lane ratio (`1.0` after dirty-pixel compaction, `0.125` if uncompacted).
    pub active_lane_ratio: f64,
    /// Packet width per thread (`1` scalar, `4` for homogeneous 4-wide `vec4f` packets).
    pub packet_width: u32,
}

/// Predicted GPU VM execution breakdown.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TapeVmEstimate {
    pub occupancy: f64,
    pub reg_waves: u32,
    pub lds_waves: u32,
    pub l1i_penalty: f64,
    pub decode_overhead_frac: f64,
    pub scratch_dram_bytes: f64,
    pub predicted_ms: f64,
}

/// Predicts Tape VM tier occupancy, L1i/decode penalty, scratch DRAM traffic, and runtime in ms.
pub fn estimate_tape_vm(
    machine: &MachineProfile,
    mb: &MicrobenchParams,
    w: &TapeVmWorkload,
) -> TapeVmEstimate {
    let wave = machine.wave_width.max(1);
    let wg_waves = w.workgroup_threads.div_ceil(wave).max(1);

    // 1. Register-limited wave count (`reg_file_kb_per_cu` / (live_scalars * 4 B * wave_width)).
    let reg_file_bytes = (machine.reg_file_kb_per_cu as u64) * 1024;
    let bytes_per_wave = (w.live_scalars.max(16) as u64) * 4 * (wave as u64);
    let reg_waves = ((reg_file_bytes / bytes_per_wave.max(1)) as u32).clamp(1, machine.max_waves_per_cu);

    // 2. LDS / workgroup-SRAM-limited wave count (`32 KiB` default per CU on M4 / RDNA2).
    let cu_sram_bytes = 32_768u32;
    let lds_waves = if w.workgroup_sram_bytes == 0 {
        machine.max_waves_per_cu
    } else {
        let wgs_fit = (cu_sram_bytes / w.workgroup_sram_bytes.max(256)).max(1);
        (wgs_fit * wg_waves).min(machine.max_waves_per_cu)
    };

    let active_waves = reg_waves.min(lds_waves).min(machine.max_waves_per_cu).max(1);
    let occupancy = (active_waves as f64) / (machine.max_waves_per_cu.max(1) as f64);

    // 3. `switch (code)` L1i cache cliff & warp divergence penalty.
    let cliff = mb.switch_l1i_cliff_arms.max(16) as f64;
    let l1i_penalty = if (w.switch_arms as f64) <= cliff {
        1.0
    } else {
        1.0 + 0.35 * ((w.switch_arms as f64 - cliff) / cliff)
    };
    let div_factor = 1.0 + (1.0 - w.warp_uniformity.clamp(0.0, 1.0)) * (mb.divergent_switch_penalty - 1.0);

    // 4. Decode tax amortized by packet width (`4`-wide cuts decode by `4x`) and FLOPs/op.
    let decode_ops_per_op = (3.0 / (w.packet_width.max(1) as f64)) * l1i_penalty * div_factor;
    let total_alu_per_op = w.flops_per_op.max(1.0) + decode_ops_per_op;
    let decode_overhead_frac = decode_ops_per_op / total_alu_per_op;

    // 5. Effective invocations accounting for masked idle lanes before compaction.
    let eff_invocations = (w.invocations as f64) / w.active_lane_ratio.clamp(0.05, 1.0);
    let total_alu_ops = eff_invocations * w.mean_tape_ops * total_alu_per_op;
    let alu_us = (total_alu_ops / machine.alu_f32_ops_per_us().max(1.0)) / occupancy.sqrt().max(0.25);

    // 6. Private scratch spill (`kept_bytes`) split between L1 hit and DRAM miss.
    let miss_prob = if w.kept_bytes == 0 {
        0.0
    } else if w.kept_bytes <= 256 {
        1.0 - mb.kept_l1_hit_prob.clamp(0.0, 0.99)
    } else {
        (1.0 - mb.kept_l1_hit_prob * 0.5).clamp(0.1, 1.0)
    };
    let scratch_dram_bytes = eff_invocations * (w.kept_bytes as f64) * 2.0 * miss_prob;
    let mem_us = scratch_dram_bytes / machine.dram_bytes_per_us().max(1.0);

    let predicted_ms = (alu_us.max(mem_us) + machine.launch_overhead_us) * 1e-3;
    TapeVmEstimate {
        occupancy,
        reg_waves,
        lds_waves,
        l1i_penalty,
        decode_overhead_frac,
        scratch_dram_bytes,
        predicted_ms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::load_machines;
    use std::path::Path;

    #[test]
    fn vm_micro12_and_compaction_dramatically_outperform_uncompacted_spilled_vm() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = load_machines(&dir).unwrap();
        let m4 = machines.iter().find(|m| m.name == "m4_air").unwrap();
        let mb = MicrobenchParams::from_profile(m4, "2026-12-06");

        let old_vm = TapeVmWorkload {
            tier_name: "finish_binned_legacy".into(),
            switch_arms: 96,
            live_scalars: 89,
            kept_bytes: 353,
            workgroup_sram_bytes: 2048,
            workgroup_threads: 64,
            invocations: 230_400 / 8,
            mean_tape_ops: 60.0,
            warp_uniformity: 0.5,
            flops_per_op: 6.0,
            active_lane_ratio: 0.125, // 7/8 masked idle lanes!
            packet_width: 1,
        };
        let new_vm = TapeVmWorkload {
            tier_name: "VM_MICRO_12_compacted_4wide".into(),
            switch_arms: 40,
            live_scalars: 40,
            kept_bytes: 0,
            workgroup_sram_bytes: 2048,
            workgroup_threads: 64,
            invocations: 230_400 / 8,
            mean_tape_ops: 45.0,
            warp_uniformity: 1.0,
            flops_per_op: 12.0,
            active_lane_ratio: 1.0, // Kind-binned dirty-pixel compacted!
            packet_width: 4,
        };
        let e_old = estimate_tape_vm(m4, &mb, &old_vm);
        let e_new = estimate_tape_vm(m4, &mb, &new_vm);
        assert!(e_new.predicted_ms < e_old.predicted_ms * 0.25);
        assert_eq!(e_new.scratch_dram_bytes, 0.0);
        assert!(e_new.decode_overhead_frac < 0.08);
    }
}
