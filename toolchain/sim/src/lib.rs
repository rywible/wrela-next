//! `wrela-sim`: Four-level machine-independent GPU performance simulator.

pub mod cache;
pub mod calibrate;
pub mod dag;
pub mod machine;
pub mod scheduler;
pub mod tbdr;
pub mod vendor;

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;
    use std::time::Instant;
    use wrela_abi::manifest::{Pipeline, RenderTarget, Stage, StaticCost};
    use wrela_abi::stream::TextureFormat;

    fn colors_arr(list: &[TextureFormat]) -> [Option<TextureFormat>; 8] {
        let mut out = [None; 8];
        for (i, &fmt) in list.iter().take(8).enumerate() {
            out[i] = Some(fmt);
        }
        out
    }

    fn sample_pipelines() -> Vec<Pipeline> {
        let mut p0 = Pipeline::hand_written(
            "walk_direct",
            Stage::Compute { entry: "main".into(), workgroup_size: [8, 8, 1] },
            Vec::new(),
            vec![Some(8000)],
        );
        p0.kept = 256;
        p0.static_cost = Some(StaticCost {
            alu_f32: 180,
            alu_f16: 16,
            sfu: 24,
            alu_int: 40,
            buf_loads: 28,
            buf_stores: 4,
            tex2d: 2,
            tex3d: 18,
            atomics: 0,
            peak_live_scalars: 96,
            non_uniform_branches: 12,
        });
        let mut p1 = Pipeline::hand_written(
            "shade_gbuf",
            Stage::Render {
                vertex_entry: "vs".into(),
                fragment_entry: "fs".into(),
                targets: vec![RenderTarget {
                    colors: colors_arr(&[TextureFormat::Rgba16Float, TextureFormat::Rgba16Float]),
                    depth: true,
                    screen: false,
                }],
                outputs: Vec::new(),
                blends: Vec::new(),
                writes_depth: false,
                cull: wrela_abi::manifest::Cull::None,
                depth: wrela_abi::manifest::DepthState::default(),
                depth_bias: wrela_abi::manifest::DepthBias::default(),
            },
            Vec::new(),
            vec![Some(100), Some(1200)],
        );
        p1.static_cost = Some(StaticCost {
            alu_f32: 120,
            alu_f16: 0,
            sfu: 12,
            alu_int: 10,
            buf_loads: 6,
            buf_stores: 0,
            tex2d: 6,
            tex3d: 2,
            atomics: 0,
            peak_live_scalars: 48,
            non_uniform_branches: 2,
        });
        vec![p0, p1]
    }

    #[test]
    fn replays_all_nine_machine_profiles_well_under_150ms() {
        let machines_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = machine::load_machines(&machines_dir).expect("load 9 machines");
        assert!(machines.len() >= 9, "expected 9 profiles, got {}", machines.len());

        let pipes = sample_pipelines();
        let tallies = vec![
            dag::PassTally {
                pipeline: "walk_direct".into(),
                work: 2_400_000_000,
                invocations: 1_048_576,
                stream: 120_000_000,
                mem_bytes: 180_000_000,
                tex_ops: 12_000_000,
                atomic_ops: 0,
                transient_render: false,
                trace: Vec::new(),
                trace_sample_scale: 64.0,
            },
            dag::PassTally {
                pipeline: "shade_gbuf".into(),
                work: 400_000_000,
                invocations: 1_048_576,
                stream: 16_000_000,
                mem_bytes: 32_000_000,
                tex_ops: 6_000_000,
                atomic_ops: 0,
                transient_render: true,
                trace: Vec::new(),
                trace_sample_scale: 64.0,
            },
        ];

        let t0 = Instant::now();
        let preds: Vec<_> = machines
            .iter()
            .map(|m| dag::simulate_frame(m, &pipes, &tallies, None, dag::GlobalCalibration::default()))
            .collect();
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(elapsed_ms < 150.0, "9-machine replay took {elapsed_ms:.1} ms (limit 150 ms)");
        // Faster GPUs must predict shorter frame times than weaker integrated GPUs.
        let l4 = preds.iter().find(|p| p.machine == "nvidia_l4").unwrap();
        let iris = preds.iter().find(|p| p.machine == "intel_iris_xe").unwrap();
        assert!(l4.predicted_ms < iris.predicted_ms, "L4 ({}) should beat Iris Xe ({})", l4.predicted_ms, iris.predicted_ms);
    }

    #[test]
    fn tbdr_flags_tile_spill_and_saves_transient_dram_bytes() {
        let machines_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = machine::load_machines(&machines_dir).unwrap();
        let m4 = machines.iter().find(|m| m.name == "m4_air").unwrap();
        let rtx = machines.iter().find(|m| m.name == "nvidia_rtx4060").unwrap();

        let fit_target = vec![RenderTarget {
            colors: colors_arr(&[TextureFormat::Rgba16Float, TextureFormat::Rgba8]),
            depth: true,
            screen: false,
        }];
        let t_m4 = tbdr::simulate_render_traffic(m4, &fit_target, 1_000_000, true);
        let t_rtx = tbdr::simulate_render_traffic(rtx, &fit_target, 1_000_000, true);
        assert!(!t_m4.tile_spill);
        assert_eq!(t_m4.dram_bytes, 0.0, "transient TBDR target within 32B/px uses 0 DRAM bytes");
        assert!(t_rtx.dram_bytes > 0.0, "IMR uses DRAM traffic for transient render target");

        let spill_target = vec![RenderTarget {
            colors: colors_arr(&[
                TextureFormat::Rgba32Float,
                TextureFormat::Rgba32Float,
                TextureFormat::Rgba16Float,
            ]),
            depth: true,
            screen: false,
        }];
        let s_m4 = tbdr::simulate_render_traffic(m4, &spill_target, 1_000_000, true);
        assert!(s_m4.tile_spill, "44 B/px > 32 B/px must flag TBDR tile spill");
        assert!(s_m4.dram_bytes > 0.0);
    }

    #[test]
    fn morton3d_cache_locality_and_leave_one_out_calibration_converge() {
        let machines_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = machine::load_machines(&machines_dir).unwrap();
        let l4 = machines.iter().find(|m| m.name == "nvidia_l4").unwrap();
        // Coherent 4x4x4 brick neighborhood has high L1 hit rate under 3D Morton tiling.
        let mut coherent = Vec::new();
        for _rep in 0..8 {
            for z in 0..4 {
                for y in 0..4 {
                    for x in 0..4 {
                        coherent.push(cache::TraceEvent::Tex3d { id: 0, x, y, z, mip: 0 });
                    }
                }
            }
        }
        let rep = cache::simulate_trace(l4, &coherent, 64.0);
        assert!(rep.l1_hit_rate > 0.80, "expected high 3D Morton L1 hit rate, got {}", rep.l1_hit_rate);

        // Synthetic 4-GPU ground truth scaled by a known constant 1.35x -> LOO error should be ~0%.
        let pipes = sample_pipelines();
        let true_cal = dag::GlobalCalibration {
            alu_scale: 1.35,
            sfu_scale: 1.35,
            tex_scale: 1.35,
            mem_scale: 1.35,
            latency_scale: 1.35,
            launch_scale: 1.0,
        };
        let mut dataset = Vec::new();
        for gname in ["m4_air", "nvidia_t4", "nvidia_l4", "nvidia_a100"] {
            let m = machines.iter().find(|x| x.name == gname).unwrap();
            for (sname, mult) in [("s1", 1u64), ("s13", 3u64), ("s19", 6u64)] {
                let tallies = vec![dag::PassTally {
                    pipeline: "walk_direct".into(),
                    work: 500_000_000 * mult,
                    invocations: 262_144 * mult,
                    stream: 25_000_000 * mult,
                    mem_bytes: 40_000_000 * mult,
                    tex_ops: 3_000_000 * mult,
                    atomic_ops: 0,
                    transient_render: false,
                    trace: Vec::new(),
                    trace_sample_scale: 64.0,
                }];
                let measured = dag::simulate_frame(m, &pipes, &tallies, None, true_cal).predicted_ms;
                dataset.push(calibrate::GroundTruthScene {
                    machine: gname.into(),
                    scene: sname.into(),
                    measured_ms: measured,
                    tallies,
                });
            }
        }
        let loo = calibrate::leave_one_out(&machines, &pipes, &dataset);
        assert!(
            loo.overall_held_out_median_err_pct < 2.0,
            "expected LOO error < 2%, got {:.2}%",
            loo.overall_held_out_median_err_pct
        );
        assert_eq!(loo.direction_match_pct, 100.0);
    }
}
