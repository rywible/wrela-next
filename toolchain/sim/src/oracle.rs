//! Fast compile-time `wrela-sim` closed-loop optimization oracle
//! (`docs/plans/compiler-architecture.md` Phase 7).
//!
//! Runs in `< 50 us` (typically `< 1 us`) with zero heap allocations so compiler passes
//! (`reg_pressure`, `fuse_passes`, `schedule_opt`) can evaluate candidate schedules,
//! rematerializations, if-conversions, and compute pass fusions across representative GPU x
//! Browser profiles at compile time.

use wrela_abi::manifest::StaticCost;

/// Stack-allocated microarchitectural summary of one `(GPU x Browser)` target.
#[derive(Clone, Copy, Debug)]
pub struct OracleTarget {
    pub name: &'static str,
    pub compute_units: u32,
    pub clock_ghz: f64,
    pub wave_width: u32,
    pub max_waves_per_cu: u32,
    pub reg_file_kb_per_cu: u32,
    pub alu_f32_per_cu_cycle: f64,
    pub alu_f16_per_cu_cycle: f64,
    pub sfu_per_cu_cycle: f64,
    pub dram_bw_gbps: f64,
    pub launch_plus_ipc_us: f64,
    pub barrier_us: f64,
    pub is_apple: bool,
    pub is_nvidia: bool,
}

/// Representative target fleet covering TBDR (Apple M4 Air/Pro), IMR desktop/cloud (NVIDIA RTX
/// 4060, L4, T4), integrated (Intel Iris Xe, Arc B580), and handheld (AMD RDNA2) with typical
/// WebGPU browser IPC/validation overheads folded in.
pub const CANONICAL_FLEET: &[OracleTarget] = &[
    OracleTarget {
        name: "m4_air+safari",
        compute_units: 10,
        clock_ghz: 1.40,
        wave_width: 32,
        max_waves_per_cu: 32,
        reg_file_kb_per_cu: 256,
        alu_f32_per_cu_cycle: 128.0,
        alu_f16_per_cu_cycle: 256.0,
        sfu_per_cu_cycle: 32.0,
        dram_bw_gbps: 120.0,
        launch_plus_ipc_us: 24.0,
        barrier_us: 12.0,
        is_apple: true,
        is_nvidia: false,
    },
    OracleTarget {
        name: "rtx4060+chrome_d3d12",
        compute_units: 24,
        clock_ghz: 2.46,
        wave_width: 32,
        max_waves_per_cu: 48,
        reg_file_kb_per_cu: 256,
        alu_f32_per_cu_cycle: 128.0,
        alu_f16_per_cu_cycle: 256.0,
        sfu_per_cu_cycle: 16.0,
        dram_bw_gbps: 272.0,
        launch_plus_ipc_us: 28.0,
        barrier_us: 14.0,
        is_apple: false,
        is_nvidia: true,
    },
    OracleTarget {
        name: "rdna2_handheld+chrome",
        compute_units: 8,
        clock_ghz: 1.60,
        wave_width: 32,
        max_waves_per_cu: 32,
        reg_file_kb_per_cu: 256,
        alu_f32_per_cu_cycle: 64.0,
        alu_f16_per_cu_cycle: 128.0,
        sfu_per_cu_cycle: 16.0,
        dram_bw_gbps: 88.0,
        launch_plus_ipc_us: 32.0,
        barrier_us: 16.0,
        is_apple: false,
        is_nvidia: false,
    },
    OracleTarget {
        name: "iris_xe+chrome",
        compute_units: 96,
        clock_ghz: 1.35,
        wave_width: 16,
        max_waves_per_cu: 7,
        reg_file_kb_per_cu: 64,
        alu_f32_per_cu_cycle: 8.0,
        alu_f16_per_cu_cycle: 16.0,
        sfu_per_cu_cycle: 2.0,
        dram_bw_gbps: 68.0,
        launch_plus_ipc_us: 34.0,
        barrier_us: 18.0,
        is_apple: false,
        is_nvidia: false,
    },
    OracleTarget {
        name: "nvidia_l4+chrome",
        compute_units: 58,
        clock_ghz: 2.04,
        wave_width: 32,
        max_waves_per_cu: 48,
        reg_file_kb_per_cu: 256,
        alu_f32_per_cu_cycle: 128.0,
        alu_f16_per_cu_cycle: 256.0,
        sfu_per_cu_cycle: 16.0,
        dram_bw_gbps: 300.0,
        launch_plus_ipc_us: 26.0,
        barrier_us: 12.0,
        is_apple: false,
        is_nvidia: true,
    },
];

/// Hardware occupancy knees (live 32-bit scalars per thread) across the target fleet.
pub const OCCUPANCY_KNEES: [u32; 4] = [32, 48, 64, 96];

/// Predicted microarchitectural cost of a single kernel candidate across the fleet.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct KernelEstimate {
    /// Mean predicted GPU + browser IPC time in microseconds across [`CANONICAL_FLEET`].
    pub mean_us: f64,
    /// Worst-case occupancy ratio in `(0, 1]` across the fleet.
    pub min_occupancy: f64,
    /// Estimated scratch spill bytes on constrained IMR architectures.
    pub max_spill_bytes: u32,
    /// True if `peak_live_scalars` crosses an occupancy cliff (`min_occupancy < 0.35` or spill > 0).
    pub crosses_occupancy_cliff: bool,
}

/// Predicted benefit/risk of fusing two adjacent compute passes `P1 -> P2` into `Fused`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FusionDecision {
    /// True when fusion reduces predicted `(GPU x Browser)` time without crossing an occupancy cliff.
    pub beneficial: bool,
    /// Predicted frame-time change in microseconds (`< 0.0` means faster).
    pub delta_us: f64,
    /// Eliminated launch + barrier + WebGPU browser IPC microseconds.
    pub ipc_saved_us: f64,
    /// Eliminated intermediate DRAM write+read microseconds.
    pub dram_saved_us: f64,
    /// Fused kernel's worst-case occupancy across the fleet.
    pub fused_min_occupancy: f64,
}

#[inline]
fn target_occupancy(t: &OracleTarget, peak_live_scalars: u32, kept_bytes: u32) -> (f64, u32) {
    let regs = ((f64::from(peak_live_scalars) * 0.65).ceil() as u32 + 12).clamp(16, 255);
    let reg_file_regs = (t.reg_file_kb_per_cu * 1024) / 4;
    let alloc_regs = regs.div_ceil(8) * 8;
    let regs_per_wave = alloc_regs.saturating_mul(t.wave_width).max(1);
    let max_by_regs = (reg_file_regs / regs_per_wave).clamp(1, t.max_waves_per_cu);
    let active_waves = if t.is_apple {
        let soft = ((f64::from(reg_file_regs) / f64::from(regs * t.wave_width)).floor() as u32)
            .clamp(1, t.max_waves_per_cu);
        soft.max(max_by_regs)
    } else {
        max_by_regs
    };
    let occ = (f64::from(active_waves) / f64::from(t.max_waves_per_cu.max(1))).clamp(0.05, 1.0);
    let reg_cap = if t.is_nvidia { 255 } else { 128 };
    let overflow_spill = peak_live_scalars.saturating_sub(reg_cap * 2) * 4;
    (occ, kept_bytes.saturating_add(overflow_spill))
}

#[inline]
fn target_kernel_us(t: &OracleTarget, sc: StaticCost, kept_bytes: u32, invocations: u64) -> (f64, f64, u32) {
    let (occ, spill) = target_occupancy(t, sc.peak_live_scalars, kept_bytes);
    let inv = invocations.max(1) as f64;
    let alu32_rate = f64::from(t.compute_units) * t.alu_f32_per_cu_cycle * t.clock_ghz * 1000.0;
    let alu16_rate = f64::from(t.compute_units) * t.alu_f16_per_cu_cycle * t.clock_ghz * 1000.0;
    let sfu_rate = f64::from(t.compute_units) * t.sfu_per_cu_cycle * t.clock_ghz * 1000.0;
    let dram_rate = t.dram_bw_gbps * 1000.0; // bytes per us

    let alu_us = (f64::from(sc.alu_f32 + sc.alu_int) * inv) / alu32_rate.max(1.0)
        + (f64::from(sc.alu_f16) * inv) / alu16_rate.max(1.0)
        + (f64::from(sc.sfu) * inv) / sfu_rate.max(1.0);
    let mem_bytes = (f64::from(sc.buf_loads + sc.buf_stores + sc.tex2d * 2 + sc.tex3d * 4) * 16.0
        + f64::from(spill) * 2.0)
        * inv;
    let mem_us = mem_bytes / dram_rate.max(1.0);
    // Low occupancy degrades latency hiding on memory-heavy kernels.
    let occ_penalty = if occ < 0.5 { 1.0 + (0.5 - occ) * 1.2 } else { 1.0 };
    let branch_penalty = 1.0 + 0.04 * (f64::from(sc.non_uniform_branches)).min(16.0);
    let compute_us = alu_us.max(mem_us) * occ_penalty * branch_penalty;
    (t.launch_plus_ipc_us + compute_us, occ, spill)
}

/// Estimates kernel execution cost, occupancy, and scratch spill across the canonical GPU x Browser
/// fleet in `< 1 us` with zero heap allocations.
pub fn estimate_kernel_cost(sc: StaticCost, kept_bytes: u32, invocations: u64) -> KernelEstimate {
    let mut sum_us = 0.0f64;
    let mut min_occ = 1.0f64;
    let mut max_spill = 0u32;
    for t in CANONICAL_FLEET {
        let (us, occ, spill) = target_kernel_us(t, sc, kept_bytes, invocations);
        sum_us += us;
        min_occ = min_occ.min(occ);
        max_spill = max_spill.max(spill);
    }
    let mean_us = sum_us / (CANONICAL_FLEET.len() as f64);
    KernelEstimate {
        mean_us,
        min_occupancy: min_occ,
        max_spill_bytes: max_spill,
        crosses_occupancy_cliff: min_occ < 0.35 || max_spill > kept_bytes,
    }
}

/// Evaluates whether fusing compute passes `P1` and `P2` into `fused` is profitable across the
/// canonical GPU x Browser fleet, accounting for eliminated launch/barrier IPC overhead, saved
/// intermediate DRAM traffic (`saved_dram_bytes`), and register occupancy cliffs.
#[allow(clippy::too_many_arguments)]
pub fn estimate_fusion_delta(
    p1: StaticCost,
    kept1: u32,
    p2: StaticCost,
    kept2: u32,
    fused: StaticCost,
    fused_kept: u32,
    saved_dram_bytes: u64,
    invocations: u64,
) -> FusionDecision {
    let mut unfused_sum = 0.0f64;
    let mut fused_sum = 0.0f64;
    let mut ipc_saved_sum = 0.0f64;
    let mut dram_saved_sum = 0.0f64;
    let mut fused_min_occ = 1.0f64;
    let mut unfused_min_occ = 1.0f64;

    for t in CANONICAL_FLEET {
        let (u1, o1, _) = target_kernel_us(t, p1, kept1, invocations);
        let (u2, o2, _) = target_kernel_us(t, p2, kept2, invocations);
        let (uf, of, _) = target_kernel_us(t, fused, fused_kept, invocations);
        let ipc_saved = t.launch_plus_ipc_us + t.barrier_us;
        let dram_saved = (saved_dram_bytes as f64) / (t.dram_bw_gbps * 1000.0).max(1.0);
        unfused_sum += u1 + u2 + t.barrier_us + dram_saved;
        fused_sum += uf;
        ipc_saved_sum += ipc_saved;
        dram_saved_sum += dram_saved;
        fused_min_occ = fused_min_occ.min(of);
        unfused_min_occ = unfused_min_occ.min(o1.min(o2));
    }

    let n = CANONICAL_FLEET.len() as f64;
    let delta_us = (fused_sum - unfused_sum) / n;
    let occ_cliff = fused_min_occ < 0.25 && fused_min_occ < unfused_min_occ * 0.6;
    FusionDecision {
        beneficial: delta_us < -1.0 && !occ_cliff,
        delta_us,
        ipc_saved_us: ipc_saved_sum / n,
        dram_saved_us: dram_saved_sum / n,
        fused_min_occupancy: fused_min_occ,
    }
}

/// Phase 11 (§18): Occupancy-cliff-aware DAG extraction decision comparing shared-DAG CSE
/// (lower ALU, higher live registers) vs tree recomputation (slightly more ALU, fewer live
/// registers to stay below the `32/48/64/96` hardware occupancy knees).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagExtractionChoice {
    /// Keep shared DAG node in registers (CSE).
    ShareDag,
    /// Recompute the expression in place (tree duplication / rematerialization) to avoid crossing
    /// a hardware register occupancy cliff.
    RecomputeTree,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DagExtractionDecision {
    pub choice: DagExtractionChoice,
    pub dag_mean_us: f64,
    pub tree_mean_us: f64,
    pub dag_min_occupancy: f64,
    pub tree_min_occupancy: f64,
}

/// Evaluates whether extracting an E-Graph expression as a shared DAG vs recomputed tree is
/// faster across [`CANONICAL_FLEET`] once hardware occupancy cliffs (`32/48/64/96` live scalars)
/// are accounted for.
pub fn score_dag_extraction(
    shared_dag: StaticCost,
    dag_kept: u32,
    recomputed_tree: StaticCost,
    tree_kept: u32,
    invocations: u64,
) -> DagExtractionDecision {
    let dag_est = estimate_kernel_cost(shared_dag, dag_kept, invocations);
    let tree_est = estimate_kernel_cost(recomputed_tree, tree_kept, invocations);
    let choice = if tree_est.mean_us < dag_est.mean_us
        || (dag_est.crosses_occupancy_cliff && !tree_est.crosses_occupancy_cliff)
    {
        DagExtractionChoice::RecomputeTree
    } else {
        DagExtractionChoice::ShareDag
    };
    DagExtractionDecision {
        choice,
        dag_mean_us: dag_est.mean_us,
        tree_mean_us: tree_est.mean_us,
        dag_min_occupancy: dag_est.min_occupancy,
        tree_min_occupancy: tree_est.min_occupancy,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn oracle_runs_well_under_50us_and_guides_fusion_and_occupancy() {
        let light_pass = StaticCost {
            alu_f32: 24,
            alu_f16: 16,
            sfu: 2,
            alu_int: 8,
            buf_loads: 2,
            buf_stores: 1,
            tex2d: 1,
            tex3d: 0,
            atomics: 0,
            peak_live_scalars: 24,
            non_uniform_branches: 0,
        };
        let fused_ok = StaticCost {
            alu_f32: 48,
            alu_f16: 32,
            sfu: 4,
            alu_int: 14,
            buf_loads: 2,
            buf_stores: 1,
            tex2d: 1,
            tex3d: 0,
            atomics: 0,
            peak_live_scalars: 32,
            non_uniform_branches: 0,
        };
        let fused_bloated = StaticCost {
            peak_live_scalars: 240,
            ..fused_ok
        };

        let t0 = Instant::now();
        let mut last = estimate_kernel_cost(light_pass, 0, 230_400);
        for _ in 0..1000 {
            last = estimate_kernel_cost(light_pass, 0, 230_400);
        }
        let per_call_us = t0.elapsed().as_secs_f64() * 1e6 / 1000.0;
        assert!(per_call_us < 50.0, "oracle must run in < 50 us/call, got {per_call_us:.2} us");
        assert!(!last.crosses_occupancy_cliff);

        let dec_ok = estimate_fusion_delta(
            light_pass,
            0,
            light_pass,
            0,
            fused_ok,
            0,
            230_400 * 16 * 2,
            230_400,
        );
        assert!(dec_ok.beneficial, "lightweight element-wise fusion must be beneficial: {dec_ok:?}");
        assert!(dec_ok.delta_us < 0.0);

        let dec_bad = estimate_fusion_delta(
            light_pass,
            0,
            light_pass,
            0,
            fused_bloated,
            1024,
            0,
            230_400,
        );
        assert!(!dec_bad.beneficial, "fusion crossing occupancy cliff must be rejected: {dec_bad:?}");

        // Phase 11: Occupancy-cliff-aware DAG extraction chooses recomputation when sharing a
        // cheap value pushes live registers across a hardware occupancy cliff, and chooses
        // shared DAG when registers stay comfortably below the knee.
        let low_reg_dag = StaticCost { alu_f32: 40, peak_live_scalars: 28, ..light_pass };
        let low_reg_tree = StaticCost { alu_f32: 56, peak_live_scalars: 24, ..light_pass };
        let d_share = score_dag_extraction(low_reg_dag, 0, low_reg_tree, 0, 230_400);
        assert_eq!(d_share.choice, DagExtractionChoice::ShareDag);

        let cliff_dag = StaticCost {
            alu_f32: 40,
            buf_loads: 8,
            peak_live_scalars: 160,
            ..light_pass
        };
        let cliff_tree = StaticCost {
            alu_f32: 46,
            buf_loads: 8,
            peak_live_scalars: 44,
            ..light_pass
        };
        let d_remat = score_dag_extraction(cliff_dag, 0, cliff_tree, 0, 230_400);
        assert_eq!(d_remat.choice, DagExtractionChoice::RecomputeTree);
        assert!(d_remat.tree_min_occupancy > d_remat.dag_min_occupancy);
    }
}
