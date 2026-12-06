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

    // 2. LDS / workgroup-SRAM-limited wave count (`64 KiB` per CU on RDNA2/M4/NVIDIA/Arc, `32 KiB` on Gen12 Iris Xe).
    let cu_sram_bytes: u32 = if machine.vendor == "intel" && machine.name.contains("iris") {
        32_768
    } else {
        65_536
    };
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

/// Validates Hot-`N` Kind-level native superinstruction specialization budget (`N <= 16` arms,
/// total native arm IR `<= 512` ops, and `peak_live_scalars <= 72` inside `VM_FAST_32`).
pub fn validate_hot_n_budget(arms: &[(u32, u32)], peak_live_scalars: u32) -> Result<u32, String> {
    if arms.len() > 16 {
        return Err(format!("Hot-N arm count {} exceeds cap 16", arms.len()));
    }
    let total_ops: u32 = arms.iter().map(|&(_, ops)| ops).sum();
    if total_ops > 512 {
        return Err(format!("Hot-N total IR ops {total_ops} exceeds cap 512"));
    }
    if peak_live_scalars > 72 {
        return Err(format!(
            "Hot-N peak_live_scalars {peak_live_scalars} exceeds VM_FAST_32 cap 72"
        ));
    }
    Ok(total_ops)
}

/// Phase 4 controlled 3-way hardware register-file, tile-fusion, and TMU-noise calibration report.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Phase4CalibrationReport {
    pub machine: String,
    pub micro_12_ms: f64,
    pub fast_32_pkt4_ms: f64,
    pub tile_8x8_4kb_occ: f64,
    pub tile_16x16_16kb_occ: f64,
    pub native_fusion_dram_saved_mb: f64,
    pub tmu_noise_speedup_vs_alu: f64,
    pub micro_12_tape_fit_ratio: f64,
}

/// Runs the Phase 4 controlled 3-way register-file, native tile-fusion, and 32^3 TMU noise offload
/// calibration model on `machine` (`m4_air`, `amd_rdna2_handheld`, etc.) against `tape_reg_peaks`.
pub fn run_phase4_hardware_calibration(
    machine: &MachineProfile,
    tape_reg_peaks: &[u32],
) -> Phase4CalibrationReport {
    let mb = MicrobenchParams::from_profile(machine, "2026-12-06");
    let inv = 230_400u64 / 8; // 640x360 @ 1/8 dirty-pixel compaction

    let e_micro = estimate_tape_vm(
        machine,
        &mb,
        &TapeVmWorkload {
            tier_name: "VM_MICRO_12".into(),
            switch_arms: 40,
            live_scalars: 42,
            kept_bytes: 0,
            workgroup_sram_bytes: 2048,
            workgroup_threads: 64,
            invocations: inv,
            mean_tape_ops: 45.0,
            warp_uniformity: 0.98,
            flops_per_op: 10.0,
            active_lane_ratio: 1.0,
            packet_width: 1,
        },
    );
    let e_fast = estimate_tape_vm(
        machine,
        &mb,
        &TapeVmWorkload {
            tier_name: "VM_FAST_32_pkt4".into(),
            switch_arms: 56,
            live_scalars: 68,
            kept_bytes: 0,
            workgroup_sram_bytes: 2048,
            workgroup_threads: 64,
            invocations: inv,
            mean_tape_ops: 45.0,
            warp_uniformity: 0.98,
            flops_per_op: 10.0,
            active_lane_ratio: 1.0,
            packet_width: 4,
        },
    );
    let e_tile8 = estimate_tape_vm(
        machine,
        &mb,
        &TapeVmWorkload {
            tier_name: "VM_TILE_8x8_4KB".into(),
            switch_arms: 48,
            live_scalars: 80,
            kept_bytes: 0,
            workgroup_sram_bytes: 4096,
            workgroup_threads: 64,
            invocations: 230_400,
            mean_tape_ops: 32.0,
            warp_uniformity: 1.0,
            flops_per_op: 12.0,
            active_lane_ratio: 1.0,
            packet_width: 1,
        },
    );
    let e_tile16 = estimate_tape_vm(
        machine,
        &mb,
        &TapeVmWorkload {
            tier_name: "VM_TILE_16x16_16KB".into(),
            switch_arms: 48,
            live_scalars: 84,
            kept_bytes: 0,
            workgroup_sram_bytes: 16384,
            workgroup_threads: 256,
            invocations: 230_400,
            mean_tape_ops: 32.0,
            warp_uniformity: 1.0,
            flops_per_op: 12.0,
            active_lane_ratio: 1.0,
            packet_width: 1,
        },
    );

    // Native tile fusion DRAM saved at 640x360:
    // (contact_ao -> lit: 4 B/px * 2) + (upscaled -> bloom -> post_tone: 8 B/px * 2 * 2)
    let fused_bytes = (230_400.0 * (8.0 + 32.0)) / (1024.0 * 1024.0);
    // 14-hash ALU box-noise (~48 ops) vs 1 L1-resident 32^3 TMU sample (~16 equiv ops).
    let tmu_speedup = (48.0 / 16.0)
        * (mb.measured_tex3d_gtps / (mb.measured_f32_gflops * 0.04).max(1.0)).clamp(0.8, 3.0);
    let fit_count = tape_reg_peaks.iter().filter(|&&r| r <= 12).count();
    let fit_ratio = if tape_reg_peaks.is_empty() {
        1.0
    } else {
        (fit_count as f64) / (tape_reg_peaks.len() as f64)
    };

    Phase4CalibrationReport {
        machine: machine.name.clone(),
        micro_12_ms: e_micro.predicted_ms,
        fast_32_pkt4_ms: e_fast.predicted_ms,
        tile_8x8_4kb_occ: e_tile8.occupancy,
        tile_16x16_16kb_occ: e_tile16.occupancy,
        native_fusion_dram_saved_mb: fused_bytes,
        tmu_noise_speedup_vs_alu: tmu_speedup,
        micro_12_tape_fit_ratio: fit_ratio,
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

    #[test]
    fn phase4_calibration_meets_m4_and_rdna2_occupancy_and_hot_n_budgets() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = load_machines(&dir).unwrap();
        let peaks = [4u32, 6, 7, 8, 9, 10, 11, 12, 12, 8, 9, 11, 16, 24, 10, 7];
        for name in ["m4_air", "amd_rdna2_handheld"] {
            let m = machines.iter().find(|p| p.name == name).unwrap();
            let r = run_phase4_hardware_calibration(m, &peaks);
            assert!(r.micro_12_tape_fit_ratio >= 0.75, "{name}: fit ratio {}", r.micro_12_tape_fit_ratio);
            assert!(r.tile_8x8_4kb_occ >= 0.50, "{name}: 8x8 occ {}", r.tile_8x8_4kb_occ);
            assert!(r.tile_16x16_16kb_occ >= 0.50, "{name}: 16x16 occ {}", r.tile_16x16_16kb_occ);
            assert!(r.fast_32_pkt4_ms <= r.micro_12_ms * 1.25);
            assert!(r.native_fusion_dram_saved_mb >= 8.0);
        }
        assert_eq!(validate_hot_n_budget(&[(1, 18), (2, 24), (3, 28)], 64).unwrap(), 70);
        assert!(validate_hot_n_budget(&[(1, 600)], 64).is_err());
        assert!(validate_hot_n_budget(&[(1, 16)], 80).is_err());
    }
}
