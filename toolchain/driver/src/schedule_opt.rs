//! Whole-Frame Pass Graph & Compute Fusion Scheduler (`docs/plans/compiler-architecture.md` Phase 7).
//!
//! Upgrades `wrela_ir::schedule` into a dependency-aware Pass Graph that tracks every compute/render
//! pass, its resource read/write hazards, grid domains, and transient intermediates, planning
//! `wrela-sim`-certified compute-to-compute fusions that preserve exact barrier semantics while
//! cutting GPU pass count and WebGPU browser IPC time.

use std::collections::{HashMap, HashSet};
use wrela_abi::manifest::StaticCost;
use wrela_ir::fuse_passes::{AccessMode, FusionKind, FusionPlan, PassNode};
use wrela_ir::vram_alias::{VramAliasPlan, alias_frame_vram_validated};

/// Summary of whole-frame schedule optimization and transient VRAM lifetime aliasing.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ScheduleOptReport {
    pub passes_before: usize,
    pub passes_after: usize,
    pub fusions: Vec<FusionPlan>,
    pub total_saved_us: f64,
    pub total_saved_ipc_us: f64,
    pub total_saved_dram_bytes: u64,
    pub vram_alias: VramAliasPlan,
    pub vram_unaliased_bytes: u64,
    pub vram_aliased_peak_bytes: u64,
    pub vram_saved_bytes: u64,
    pub vram_validation_error: Option<String>,
}

/// Plans legal, `wrela-sim`-certified compute-to-compute pass fusions over a frame's [`PassNode`]
/// list while preserving exact read-after-write, write-after-read, and write-after-write hazards.
pub fn plan_frame_fusions(
    nodes: &[PassNode],
    costs: &HashMap<usize, (StaticCost, u32)>,
    invocations: u64,
) -> ScheduleOptReport {
    let mut report = ScheduleOptReport {
        passes_before: nodes.len(),
        passes_after: nodes.len(),
        ..ScheduleOptReport::default()
    };
    if nodes.len() < 2 {
        return report;
    }

    // Count total readers and writers per resource handle across the frame.
    let mut readers: HashMap<u32, Vec<usize>> = HashMap::new();
    let mut writers: HashMap<u32, Vec<usize>> = HashMap::new();
    for (idx, n) in nodes.iter().enumerate() {
        for &(res, mode, _, _) in &n.resources {
            match mode {
                AccessMode::Read => readers.entry(res).or_default().push(idx),
                AccessMode::Write => writers.entry(res).or_default().push(idx),
                AccessMode::ReadWrite => {
                    readers.entry(res).or_default().push(idx);
                    writers.entry(res).or_default().push(idx);
                }
            }
        }
    }

    let mut fused_nodes: HashSet<usize> = HashSet::new();
    for i in 0..nodes.len().saturating_sub(1) {
        let j = i + 1;
        if fused_nodes.contains(&i) || fused_nodes.contains(&j) {
            continue;
        }
        let p1 = &nodes[i];
        let p2 = &nodes[j];
        if !p1.is_compute || !p2.is_compute || p1.conditional || p2.conditional {
            continue;
        }
        let (Some(g1), Some(g2)) = (p1.grid, p2.grid) else { continue };
        let same_grid = g1.width == g2.width
            && g1.height == g2.height
            && g1.depth == g2.depth
            && g1.workgroup_size == g2.workgroup_size;
        let half_downsample = g1.width == g2.width * 2
            && g1.height == g2.height * 2
            && g1.depth == g2.depth;
        if !same_grid && !half_downsample {
            continue;
        }

        // Find a transient resource written only by `p1` and read only by `p2`.
        let shared = p1.resources.iter().find_map(|&(res, m1, transient, bytes)| {
            if !transient || !matches!(m1, AccessMode::Write | AccessMode::ReadWrite) {
                return None;
            }
            let r_list = readers.get(&res)?;
            let w_list = writers.get(&res)?;
            if w_list.as_slice() == [i] && r_list.as_slice() == [j] {
                Some((res, bytes))
            } else {
                None
            }
        });
        let Some((shared_res, bytes)) = shared else { continue };

        let (sc1, k1) = costs.get(&p1.pipeline).copied().unwrap_or_default();
        let (sc2, k2) = costs.get(&p2.pipeline).copied().unwrap_or_default();
        let fused_sc = StaticCost {
            alu_f32: sc1.alu_f32.saturating_add(sc2.alu_f32),
            alu_f16: sc1.alu_f16.saturating_add(sc2.alu_f16),
            sfu: sc1.sfu.saturating_add(sc2.sfu),
            alu_int: sc1.alu_int.saturating_add(sc2.alu_int),
            buf_loads: sc1.buf_loads.saturating_add(sc2.buf_loads).saturating_sub(1),
            buf_stores: sc1.buf_stores.saturating_add(sc2.buf_stores).saturating_sub(1),
            tex2d: sc1.tex2d.saturating_add(sc2.tex2d),
            tex3d: sc1.tex3d.saturating_add(sc2.tex3d),
            atomics: sc1.atomics.saturating_add(sc2.atomics),
            peak_live_scalars: sc1.peak_live_scalars.max(sc2.peak_live_scalars).saturating_add(4),
            non_uniform_branches: sc1.non_uniform_branches.saturating_add(sc2.non_uniform_branches),
        };
        let saved_dram = bytes.saturating_mul(2); // eliminated write + read
        let decision = wrela_sim::oracle::estimate_fusion_delta(
            sc1,
            k1,
            sc2,
            k2,
            fused_sc,
            k1.max(k2),
            saved_dram,
            invocations,
        );
        if decision.beneficial {
            let kind = if same_grid {
                FusionKind::ElementWise
            } else {
                FusionKind::WorkgroupHalo { radius: 1 }
            };
            report.fusions.push(FusionPlan {
                producer: i,
                consumer: j,
                shared_resource: shared_res,
                kind,
                saved_dram_bytes: saved_dram,
                decision,
            });
            report.passes_after = report.passes_after.saturating_sub(1);
            report.total_saved_us += -decision.delta_us;
            report.total_saved_ipc_us += decision.ipc_saved_us;
            report.total_saved_dram_bytes += saved_dram;
            fused_nodes.insert(i);
            fused_nodes.insert(j);
        }
    }

    let temporal_ids = std::collections::HashSet::new();
    match alias_frame_vram_validated(nodes, &temporal_ids) {
        Ok(vram_alias) => {
            report.vram_unaliased_bytes = vram_alias.unaliased_bytes;
            report.vram_aliased_peak_bytes = vram_alias.aliased_peak_bytes;
            report.vram_saved_bytes = vram_alias.saved_bytes;
            report.vram_alias = vram_alias;
        }
        Err(err) => {
            report.vram_validation_error = Some(err);
        }
    }

    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_ir::fuse_passes::GridDomain;
    use wrela_ir::vram_alias::verify_no_lifetime_overlap;

    #[test]
    fn pass_graph_fuses_adjacent_single_consumer_compute_passes_and_preserves_multi_reader_hazards() {
        let grid = GridDomain { width: 640, height: 360, depth: 1, workgroup_size: [8, 8, 1] };
        let half = GridDomain { width: 320, height: 180, depth: 1, workgroup_size: [8, 8, 1] };
        let nodes = vec![
            // Pair 0 -> 1: transient single-consumer buffer (should fuse element-wise).
            PassNode {
                id: 0,
                name: "bloom_prefilter".into(),
                pipeline: 0,
                is_compute: true,
                conditional: false,
                grid: Some(grid),
                resources: vec![(10, AccessMode::Write, true, 640 * 360 * 8)],
            },
            PassNode {
                id: 1,
                name: "bloom_blur_x".into(),
                pipeline: 1,
                is_compute: true,
                conditional: false,
                grid: Some(grid),
                resources: vec![
                    (10, AccessMode::Read, true, 640 * 360 * 8),
                    (11, AccessMode::Write, true, 640 * 360 * 8),
                ],
            },
            // Pair 2 -> 3: 2x downsample (should fuse with halo workgroup tile).
            PassNode {
                id: 2,
                name: "hiz_src".into(),
                pipeline: 2,
                is_compute: true,
                conditional: false,
                grid: Some(grid),
                resources: vec![(12, AccessMode::Write, true, 640 * 360 * 4)],
            },
            PassNode {
                id: 3,
                name: "hiz_mip1".into(),
                pipeline: 3,
                is_compute: true,
                conditional: false,
                grid: Some(half),
                resources: vec![(12, AccessMode::Read, true, 640 * 360 * 4)],
            },
            // Non-transient / multi-consumer pass must NOT fuse!
            PassNode {
                id: 4,
                name: "persistent_out".into(),
                pipeline: 4,
                is_compute: true,
                conditional: false,
                grid: Some(grid),
                resources: vec![(13, AccessMode::Write, false, 640 * 360 * 8)],
            },
            PassNode {
                id: 5,
                name: "consumer_persistent".into(),
                pipeline: 5,
                is_compute: true,
                conditional: false,
                grid: Some(grid),
                resources: vec![(13, AccessMode::Read, false, 640 * 360 * 8)],
            },
        ];
        let mut costs = HashMap::new();
        for p in 0..6 {
            costs.insert(
                p,
                (
                    StaticCost {
                        alu_f32: 20,
                        alu_f16: 16,
                        buf_loads: 2,
                        buf_stores: 1,
                        peak_live_scalars: 24,
                        ..Default::default()
                    },
                    0,
                ),
            );
        }
        let report = plan_frame_fusions(&nodes, &costs, 640 * 360);
        assert_eq!(report.passes_before, 6);
        assert_eq!(report.passes_after, 4, "expected 2 fusions (6 -> 4 passes): {report:?}");
        assert_eq!(report.fusions[0].kind, FusionKind::ElementWise);
        assert_eq!(report.fusions[1].kind, FusionKind::WorkgroupHalo { radius: 1 });
        assert!(report.total_saved_us > 0.0);
        assert!(report.total_saved_dram_bytes > 0);
        assert!(report.vram_unaliased_bytes > 0);
        assert!(
            report.vram_aliased_peak_bytes < report.vram_unaliased_bytes,
            "expected lifetime VRAM aliasing to cut peak transient bytes: unaliased={} peak={}",
            report.vram_unaliased_bytes,
            report.vram_aliased_peak_bytes
        );
        assert!(report.vram_saved_bytes > 0);
        assert!(verify_no_lifetime_overlap(&report.vram_alias).is_ok());
    }
}
