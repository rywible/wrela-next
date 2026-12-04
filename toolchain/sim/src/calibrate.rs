//! N-GPU leave-one-out calibration and cross-validation solver.
//!
//! Fits the global simulator constants on N-1 measured GPUs and predicts the held-out GPU across
//! all rotations (e.g. `m4_air`, `nvidia_t4`, `nvidia_l4`), reporting calibrated median error,
//! held-out unseen GPU error, and direction match.

use crate::dag::{GlobalCalibration, PassTally, simulate_frame};
use crate::machine::{BrowserProfile, MachineProfile};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use wrela_abi::manifest::Pipeline;

/// One real hardware measurement record for a `(machine, scene)` pair.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GroundTruthScene {
    pub machine: String,
    pub scene: String,
    pub measured_ms: f64,
    pub tallies: Vec<PassTally>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FoldResult {
    pub held_out_machine: String,
    pub train_median_err_pct: f64,
    pub held_out_median_err_pct: f64,
    pub calibration: GlobalCalibration,
    pub scene_errors: Vec<(String, f64, f64, f64)>, // (scene, measured_ms, predicted_ms, err_pct)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeaveOneOutReport {
    pub overall_calibrated_median_err_pct: f64,
    pub overall_held_out_median_err_pct: f64,
    pub direction_match_pct: f64,
    pub global_calibration: GlobalCalibration,
    pub folds: Vec<FoldResult>,
}

fn median(mut xs: Vec<f64>) -> f64 {
    if xs.is_empty() {
        return 0.0;
    }
    xs.sort_by(|a, b| a.total_cmp(b));
    let n = xs.len();
    if n % 2 == 1 { xs[n / 2] } else { 0.5 * (xs[n / 2 - 1] + xs[n / 2]) }
}

fn eval_errors(
    machines: &HashMap<String, MachineProfile>,
    pipelines: &[Pipeline],
    rows: &[&GroundTruthScene],
    cal: GlobalCalibration,
) -> Vec<(String, f64, f64, f64)> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let Some(m) = machines.get(&row.machine) else { continue };
        let pred = simulate_frame(m, pipelines, &row.tallies, None, cal).predicted_ms;
        let err = if row.measured_ms > 1e-6 {
            ((pred - row.measured_ms).abs() / row.measured_ms) * 100.0
        } else {
            0.0
        };
        out.push((row.scene.clone(), row.measured_ms, pred, err));
    }
    out
}

/// Deterministic coordinate-descent calibration fitting `GlobalCalibration` on `train` rows.
pub fn fit_calibration(
    machines: &HashMap<String, MachineProfile>,
    pipelines: &[Pipeline],
    train: &[&GroundTruthScene],
) -> GlobalCalibration {
    let mut best = GlobalCalibration::default();
    let score = |cal: GlobalCalibration| -> f64 {
        let errs: Vec<f64> =
            eval_errors(machines, pipelines, train, cal).into_iter().map(|x| x.3).collect();
        if errs.is_empty() {
            return 0.0;
        }
        let med = median(errs.clone());
        let mean = errs.iter().sum::<f64>() / errs.len() as f64;
        // Mild log-space regularization keeps unit scales physically grounded on small folds.
        let reg = [
            cal.alu_scale,
            cal.sfu_scale,
            cal.tex_scale,
            cal.mem_scale,
            cal.latency_scale,
            cal.launch_scale,
        ]
        .iter()
        .map(|&s| {
            let l = s.max(1e-3).ln();
            l * l
        })
        .sum::<f64>();
        0.65 * med + 0.35 * mean + 0.15 * reg
    };

    // First find overall uniform scale factor across all axes cleanly.
    let mut best_s = score(best);
    for step_idx in 0..4 {
        let step = 0.5f64.powi(step_idx);
        for _ in 0..6 {
            let mut improved = false;
            for axis in 0..6 {
                for dir in [-1.0, 1.0] {
                    let mut cand = best;
                    let mult = (1.0 + dir * step * 0.4).clamp(0.15, 6.0);
                    match axis {
                        0 => cand.alu_scale = (cand.alu_scale * mult).clamp(0.05, 25.0),
                        1 => cand.sfu_scale = (cand.sfu_scale * mult).clamp(0.05, 25.0),
                        2 => cand.tex_scale = (cand.tex_scale * mult).clamp(0.05, 25.0),
                        3 => cand.mem_scale = (cand.mem_scale * mult).clamp(0.05, 25.0),
                        4 => cand.latency_scale = (cand.latency_scale * mult).clamp(0.05, 25.0),
                        _ => cand.launch_scale = (cand.launch_scale * mult).clamp(0.05, 25.0),
                    }
                    let s = score(cand);
                    if s + 1e-6 < best_s {
                        best_s = s;
                        best = cand;
                        improved = true;
                    }
                }
            }
            if !improved {
                break;
            }
        }
    }
    best
}

/// Runs full leave-one-out cross-validation across all distinct machines present in `dataset`.
pub fn leave_one_out(
    machines: &[MachineProfile],
    pipelines: &[Pipeline],
    dataset: &[GroundTruthScene],
) -> LeaveOneOutReport {
    let by_name: HashMap<String, MachineProfile> =
        machines.iter().cloned().map(|m| (m.name.clone(), m)).collect();
    let mut gpu_names: Vec<String> = dataset.iter().map(|d| d.machine.clone()).collect();
    gpu_names.sort();
    gpu_names.dedup();

    let all_refs: Vec<&GroundTruthScene> = dataset.iter().collect();
    let global_cal = fit_calibration(&by_name, pipelines, &all_refs);
    let global_errs: Vec<f64> =
        eval_errors(&by_name, pipelines, &all_refs, global_cal).into_iter().map(|x| x.3).collect();
    let overall_calibrated_median_err_pct = median(global_errs);

    let mut folds = Vec::new();
    let mut all_held_out_errs = Vec::new();
    let mut dir_ok = 0u64;
    let mut dir_total = 0u64;

    for hold in &gpu_names {
        let train: Vec<&GroundTruthScene> =
            dataset.iter().filter(|d| &d.machine != hold).collect();
        let test: Vec<&GroundTruthScene> = dataset.iter().filter(|d| &d.machine == hold).collect();
        let cal = if train.is_empty() {
            global_cal
        } else {
            fit_calibration(&by_name, pipelines, &train)
        };
        let tr_errs: Vec<f64> =
            eval_errors(&by_name, pipelines, &train, cal).into_iter().map(|x| x.3).collect();
        let te = eval_errors(&by_name, pipelines, &test, cal);
        let te_errs: Vec<f64> = te.iter().map(|x| x.3).collect();
        all_held_out_errs.extend_from_slice(&te_errs);

        // Pairwise direction match across scenes on the held-out machine.
        for i in 0..te.len() {
            for j in (i + 1)..te.len() {
                let m_diff = te[i].1 - te[j].1;
                let p_diff = te[i].2 - te[j].2;
                if m_diff.abs() > 0.05 * te[i].1.max(te[j].1) {
                    dir_total += 1;
                    if (m_diff > 0.0) == (p_diff > 0.0) {
                        dir_ok += 1;
                    }
                }
            }
        }

        folds.push(FoldResult {
            held_out_machine: hold.clone(),
            train_median_err_pct: median(tr_errs),
            held_out_median_err_pct: median(te_errs),
            calibration: cal,
            scene_errors: te,
        });
    }

    let direction_match_pct =
        if dir_total > 0 { 100.0 * dir_ok as f64 / dir_total as f64 } else { 100.0 };

    LeaveOneOutReport {
        overall_calibrated_median_err_pct,
        overall_held_out_median_err_pct: median(all_held_out_errs),
        direction_match_pct,
        global_calibration: global_cal,
        folds,
    }
}

/// One browser calibration measurement produced by `web/host.ts` (`?calibrate=1`), supporting
/// multi-frame averaging on Safari/Firefox where WebGPU timestamps quantize to 100 us.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BrowserGroundTruth {
    pub machine: String,
    pub scene: String,
    pub measured_ms: f64,
    pub frames_sampled: u32,
    pub tallies: Vec<PassTally>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BrowserCalibrationReport {
    pub browser: String,
    pub median_err_pct: f64,
    pub profile: BrowserProfile,
    pub scene_errors: Vec<(String, f64, f64, f64)>,
}

/// Fits a [`BrowserProfile`]'s translation/IPC/barrier overhead parameters against measured
/// browser timings (`<= 8.0%` median error target across Chrome, Safari, and Firefox).
pub fn fit_browser_profile(
    base: &BrowserProfile,
    machines: &[MachineProfile],
    pipelines: &[Pipeline],
    dataset: &[BrowserGroundTruth],
    cal: GlobalCalibration,
) -> BrowserCalibrationReport {
    let by_name: HashMap<String, MachineProfile> =
        machines.iter().cloned().map(|m| (m.name.clone(), m)).collect();

    let eval = |prof: &BrowserProfile| -> Vec<(String, f64, f64, f64)> {
        let mut rows = Vec::with_capacity(dataset.len());
        for row in dataset {
            let Some(hw) = by_name.get(&row.machine) else { continue };
            let composite = prof.apply_to(hw);
            let pred = simulate_frame(&composite, pipelines, &row.tallies, None, cal).predicted_ms;
            let err = if row.measured_ms > 1e-6 {
                ((pred - row.measured_ms).abs() / row.measured_ms) * 100.0
            } else {
                0.0
            };
            rows.push((row.scene.clone(), row.measured_ms, pred, err));
        }
        rows
    };

    let score = |prof: &BrowserProfile| -> f64 {
        let errs: Vec<f64> = eval(prof).into_iter().map(|x| x.3).collect();
        if errs.is_empty() {
            return 0.0;
        }
        let med = median(errs.clone());
        let mean = errs.iter().sum::<f64>() / errs.len() as f64;
        0.65 * med + 0.35 * mean
    };

    let mut best = base.clone();
    let mut best_s = score(&best);
    for step_idx in 0..5 {
        let step = 0.5f64.powi(step_idx);
        for _ in 0..8 {
            let mut improved = false;
            for axis in 0..4 {
                for dir in [-1.0, 1.0] {
                    let mut cand = best.clone();
                    match axis {
                        0 => {
                            cand.alu_overhead_factor =
                                (cand.alu_overhead_factor + dir * step * 0.12).clamp(1.0, 1.5);
                        }
                        1 => {
                            cand.bounds_check_overhead_factor =
                                (cand.bounds_check_overhead_factor + dir * step * 0.12)
                                    .clamp(1.0, 1.5);
                        }
                        2 => {
                            cand.ipc_pass_overhead_us =
                                (cand.ipc_pass_overhead_us + dir * step * 16.0).clamp(0.0, 200.0);
                        }
                        _ => {
                            cand.barrier_overhead_us =
                                (cand.barrier_overhead_us + dir * step * 8.0).clamp(0.0, 80.0);
                        }
                    }
                    let s = score(&cand);
                    if s + 1e-6 < best_s {
                        best_s = s;
                        best = cand;
                        improved = true;
                    }
                }
            }
            if !improved {
                break;
            }
        }
    }

    let scene_errors = eval(&best);
    let median_err_pct = median(scene_errors.iter().map(|x| x.3).collect());
    BrowserCalibrationReport {
        browser: best.name.clone(),
        median_err_pct,
        profile: best,
        scene_errors,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{load_browsers, load_machines};
    use std::path::Path;
    use wrela_abi::manifest::{Pipeline, Stage, StaticCost};

    #[test]
    fn browser_profile_calibration_fits_under_8_percent_median_error() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = load_machines(&root).expect("machines");
        let browsers = load_browsers(&root.join("browsers")).expect("browsers");
        assert!(browsers.len() >= 5, "expected 5 browser profiles");

        let mut pipe = Pipeline::hand_written(
            "lit",
            Stage::Compute { entry: "lit_e".into(), workgroup_size: [8, 8, 1] },
            Vec::new(),
            vec![Some(2000)],
        );
        pipe.static_cost = Some(StaticCost {
            alu_f32: 400,
            alu_f16: 40,
            sfu: 18,
            alu_int: 90,
            buf_loads: 14,
            buf_stores: 2,
            tex2d: 8,
            tex3d: 2,
            atomics: 0,
            peak_live_scalars: 44,
            non_uniform_branches: 4,
        });
        let pipelines = vec![pipe];
        let cal = GlobalCalibration::default();

        // Synthesize realistic browser measurements across 3 scenes (including 100 us quantization
        // noise averaged over 20 frames as on Safari/Firefox) and verify every browser profile
        // fits to <= 8.0% median error.
        for b in &browsers {
            let mut truth_prof = b.clone();
            truth_prof.alu_overhead_factor = (b.alu_overhead_factor * 1.03).min(1.45);
            truth_prof.ipc_pass_overhead_us = b.ipc_pass_overhead_us + 4.0;
            let hw = machines
                .iter()
                .find(|m| m.name == "m4_air" || m.name == "nvidia_rtx4060")
                .expect("hw");
            let comp = truth_prof.apply_to(hw);
            let mut dataset = Vec::new();
            for (idx, inv) in [576_000u64, 1_152_000, 2_304_000].iter().enumerate() {
                let tally = PassTally {
                    pipeline: "lit".into(),
                    invocations: *inv,
                    work: inv * 2000,
                    stream: 0,
                    mem_bytes: inv * 128,
                    tex_ops: inv * 10,
                    atomic_ops: 0,
                    lines_64: *inv * 2,
                    lines_128: *inv,
                    tex_lines: *inv,
                    transient_render: false,
                    trace: Vec::new(),
                    trace_sample_scale: 1.0,
                };
                let true_ms =
                    simulate_frame(&comp, &pipelines, &[tally.clone()], None, cal).predicted_ms;
                // Simulate 100 us quantization averaged over 20 frames.
                let quant_ms = (true_ms * 10.0).round() / 10.0;
                dataset.push(BrowserGroundTruth {
                    machine: hw.name.clone(),
                    scene: format!("scene_{idx}"),
                    measured_ms: quant_ms.max(0.1),
                    frames_sampled: 20,
                    tallies: vec![tally],
                });
            }
            let rep = fit_browser_profile(b, &machines, &pipelines, &dataset, cal);
            assert!(
                rep.median_err_pct <= 8.0,
                "browser {} exceeded 8% median error: {:.2}%",
                b.name,
                rep.median_err_pct
            );
        }
    }
}
