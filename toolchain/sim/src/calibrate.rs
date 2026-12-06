//! N-GPU leave-one-out calibration and cross-validation solver.
//!
//! Fits the global simulator constants on N-1 measured GPUs and predicts the held-out GPU across
//! all rotations (e.g. `m4_air`, `nvidia_t4`, `nvidia_l4`), reporting calibrated median error,
//! held-out unseen GPU error, and direction match.

use crate::dag::{FrameCalBasis, GlobalCalibration, PassTally, precompute_frame_basis};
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

fn median_in_place(xs: &mut [f64]) -> f64 {
    if xs.is_empty() {
        return 0.0;
    }
    xs.sort_by(|a, b| a.total_cmp(b));
    let n = xs.len();
    if n % 2 == 1 { xs[n / 2] } else { 0.5 * (xs[n / 2 - 1] + xs[n / 2]) }
}

fn median(mut xs: Vec<f64>) -> f64 {
    median_in_place(&mut xs)
}

struct PreparedRow<'a> {
    machine: &'a str,
    scene: &'a str,
    measured_ms: f64,
    basis: FrameCalBasis,
}

#[inline]
fn rel_err_pct(pred: f64, measured_ms: f64) -> f64 {
    if measured_ms > 1e-6 { ((pred - measured_ms).abs() / measured_ms) * 100.0 } else { 0.0 }
}

fn eval_prepared_errors(
    rows: &[&PreparedRow<'_>],
    cal: GlobalCalibration,
) -> Vec<(String, f64, f64, f64)> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let pred = row.basis.eval_ms(cal, None);
        let err = rel_err_pct(pred, row.measured_ms);
        out.push((row.scene.to_string(), row.measured_ms, pred, err));
    }
    out
}

fn fit_calibration_prepared(train: &[&PreparedRow<'_>]) -> GlobalCalibration {
    let mut best = GlobalCalibration::default();
    let mut errs = Vec::with_capacity(train.len());
    let mut score = |cal: GlobalCalibration| -> f64 {
        errs.clear();
        let mut sum = 0.0;
        for row in train {
            let pred = row.basis.eval_ms(cal, None);
            let e = rel_err_pct(pred, row.measured_ms);
            sum += e;
            errs.push(e);
        }
        if errs.is_empty() {
            return 0.0;
        }
        let mean = sum / errs.len() as f64;
        let med = median_in_place(&mut errs);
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

/// Deterministic coordinate-descent calibration fitting `GlobalCalibration` on `train` rows.
pub fn fit_calibration(
    machines: &HashMap<String, MachineProfile>,
    pipelines: &[Pipeline],
    train: &[&GroundTruthScene],
) -> GlobalCalibration {
    let prepared: Vec<PreparedRow<'_>> = train
        .iter()
        .filter_map(|row| {
            let m = machines.get(&row.machine)?;
            Some(PreparedRow {
                machine: row.machine.as_str(),
                scene: row.scene.as_str(),
                measured_ms: row.measured_ms,
                basis: precompute_frame_basis(m, pipelines, &row.tallies),
            })
        })
        .collect();
    let refs: Vec<&PreparedRow<'_>> = prepared.iter().collect();
    fit_calibration_prepared(&refs)
}

/// Runs full leave-one-out cross-validation across all distinct machines present in `dataset`.
pub fn leave_one_out(
    machines: &[MachineProfile],
    pipelines: &[Pipeline],
    dataset: &[GroundTruthScene],
) -> LeaveOneOutReport {
    let by_name: HashMap<&str, &MachineProfile> =
        machines.iter().map(|m| (m.name.as_str(), m)).collect();
    let mut gpu_names: Vec<String> = dataset.iter().map(|d| d.machine.clone()).collect();
    gpu_names.sort();
    gpu_names.dedup();

    // Precompute per-row Level 4 cache & physics bases ONCE and reuse across global fit + all folds.
    let prepared: Vec<PreparedRow<'_>> = dataset
        .iter()
        .filter_map(|row| {
            let m = by_name.get(row.machine.as_str())?;
            Some(PreparedRow {
                machine: row.machine.as_str(),
                scene: row.scene.as_str(),
                measured_ms: row.measured_ms,
                basis: precompute_frame_basis(m, pipelines, &row.tallies),
            })
        })
        .collect();

    let all_refs: Vec<&PreparedRow<'_>> = prepared.iter().collect();
    let global_cal = fit_calibration_prepared(&all_refs);
    let global_errs: Vec<f64> =
        eval_prepared_errors(&all_refs, global_cal).into_iter().map(|x| x.3).collect();
    let overall_calibrated_median_err_pct = median(global_errs);

    let mut folds = Vec::new();
    let mut all_held_out_errs = Vec::new();
    let mut dir_ok = 0u64;
    let mut dir_total = 0u64;

    for hold in &gpu_names {
        let train: Vec<&PreparedRow<'_>> =
            prepared.iter().filter(|d| d.machine != hold.as_str()).collect();
        let test: Vec<&PreparedRow<'_>> =
            prepared.iter().filter(|d| d.machine == hold.as_str()).collect();
        let cal = if train.is_empty() {
            global_cal
        } else {
            fit_calibration_prepared(&train)
        };
        let tr_errs: Vec<f64> =
            eval_prepared_errors(&train, cal).into_iter().map(|x| x.3).collect();
        let te = eval_prepared_errors(&test, cal);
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
    let by_name: HashMap<&str, &MachineProfile> =
        machines.iter().map(|m| (m.name.as_str(), m)).collect();

    // BrowserProfile only scales ALU/SFU/L2/DRAM rates and adds launch/barrier overhead;
    // precompute each row's hardware Level 4 cache & physics basis ONCE.
    let prepared: Vec<PreparedRow<'_>> = dataset
        .iter()
        .filter_map(|row| {
            let hw = by_name.get(row.machine.as_str())?;
            Some(PreparedRow {
                machine: row.machine.as_str(),
                scene: row.scene.as_str(),
                measured_ms: row.measured_ms,
                basis: precompute_frame_basis(hw, pipelines, &row.tallies),
            })
        })
        .collect();

    let mut errs = Vec::with_capacity(prepared.len());
    let mut score = |prof: &BrowserProfile| -> f64 {
        errs.clear();
        let mut sum = 0.0;
        for row in &prepared {
            let pred = row.basis.eval_ms(cal, Some(prof));
            let e = rel_err_pct(pred, row.measured_ms);
            sum += e;
            errs.push(e);
        }
        if errs.is_empty() {
            return 0.0;
        }
        let mean = sum / errs.len() as f64;
        let med = median_in_place(&mut errs);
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

    let scene_errors: Vec<(String, f64, f64, f64)> = prepared
        .iter()
        .map(|row| {
            let pred = row.basis.eval_ms(cal, Some(&best));
            (row.scene.to_string(), row.measured_ms, pred, rel_err_pct(pred, row.measured_ms))
        })
        .collect();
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
    use crate::dag::simulate_frame;
    use crate::machine::{load_browsers, load_machines};
    use std::path::Path;
    use wrela_abi::manifest::{Pipeline, Stage, StaticCost};

    #[test]
    fn browser_profile_calibration_fits_under_8_percent_median_error() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/machines");
        let machines = load_machines(&root).expect("machines");
        let browsers = load_browsers(&root.join("browsers")).expect("browsers");
        assert!(browsers.len() >= 5, "expected 5 browser profiles");

        // Build 3 distinct pipelines (ALU-heavy, DRAM-heavy, tiny launch-heavy) so the optimizer
        // must jointly identify ALU/bounds-check overhead AND per-pass IPC/barrier latency.
        let mut alu_pipe = Pipeline::hand_written(
            "alu_heavy",
            Stage::Compute { entry: "alu_e".into(), workgroup_size: [8, 8, 1] },
            Vec::new(),
            vec![Some(3000)],
        );
        alu_pipe.static_cost = Some(StaticCost {
            alu_f32: 900,
            alu_f16: 60,
            sfu: 40,
            alu_int: 160,
            buf_loads: 6,
            buf_stores: 1,
            tex2d: 2,
            tex3d: 0,
            atomics: 0,
            peak_live_scalars: 48,
            non_uniform_branches: 6,
        });
        let mut mem_pipe = Pipeline::hand_written(
            "mem_heavy",
            Stage::Compute { entry: "mem_e".into(), workgroup_size: [8, 8, 1] },
            Vec::new(),
            vec![Some(600)],
        );
        mem_pipe.static_cost = Some(StaticCost {
            alu_f32: 80,
            alu_f16: 0,
            sfu: 4,
            alu_int: 40,
            buf_loads: 28,
            buf_stores: 6,
            tex2d: 16,
            tex3d: 4,
            atomics: 0,
            peak_live_scalars: 36,
            non_uniform_branches: 2,
        });
        let mut tiny_pipe = Pipeline::hand_written(
            "tiny_pass",
            Stage::Compute { entry: "tiny_e".into(), workgroup_size: [8, 8, 1] },
            Vec::new(),
            vec![Some(40)],
        );
        tiny_pipe.static_cost = Some(StaticCost {
            alu_f32: 16,
            alu_f16: 0,
            sfu: 0,
            alu_int: 12,
            buf_loads: 2,
            buf_stores: 1,
            tex2d: 0,
            tex3d: 0,
            atomics: 0,
            peak_live_scalars: 16,
            non_uniform_branches: 0,
        });
        let pipelines = vec![alu_pipe, mem_pipe, tiny_pipe];
        let cal = GlobalCalibration::default();

        let make_tally = |name: &str, inv: u64, work_per: u64, mem_per: u64| PassTally {
            pipeline: name.into(),
            invocations: inv,
            work: inv * work_per,
            stream: 0,
            mem_bytes: inv * mem_per,
            tex_ops: inv * 4,
            atomic_ops: 0,
            lines_64: inv,
            lines_128: inv / 2,
            tex_lines: inv / 2,
            transient_render: false,
            trace: Vec::new(),
            trace_sample_scale: 1.0,
        };

        // Start from a completely uncalibrated neutral baseline (zero overhead assumptions) and
        // verify the fitter genuinely recovers each browser profile from scratch to <= 8.0% median
        // error across 6 multi-pass workloads with realistic 100 us timer quantization noise.
        let hw = machines
            .iter()
            .find(|m| m.name == "m4_air" || m.name == "nvidia_rtx4060")
            .expect("hw");
        for b in &browsers {
            let neutral = BrowserProfile {
                alu_overhead_factor: 1.0,
                bounds_check_overhead_factor: 1.0,
                ipc_pass_overhead_us: 0.0,
                barrier_overhead_us: 0.0,
                ..b.clone()
            };
            let truth_comp = b.apply_to(hw);
            let neutral_comp = neutral.apply_to(hw);
            let workloads: Vec<(&str, Vec<PassTally>)> = vec![
                ("alu_small", vec![make_tally("alu_heavy", 600_000, 3000, 32)]),
                ("alu_large", vec![make_tally("alu_heavy", 1_800_000, 3000, 32)]),
                ("mem_large", vec![make_tally("mem_heavy", 1_500_000, 600, 256)]),
                (
                    "many_passes",
                    (0..24).map(|_| make_tally("tiny_pass", 8_192, 40, 16)).collect(),
                ),
                (
                    "mixed_frame",
                    vec![
                        make_tally("alu_heavy", 1_000_000, 3000, 32),
                        make_tally("mem_heavy", 800_000, 600, 256),
                        make_tally("tiny_pass", 16_384, 40, 16),
                        make_tally("tiny_pass", 16_384, 40, 16),
                    ],
                ),
                (
                    "heavy_mixed",
                    vec![
                        make_tally("alu_heavy", 2_000_000, 3000, 32),
                        make_tally("mem_heavy", 1_200_000, 600, 256),
                        make_tally("tiny_pass", 32_768, 40, 16),
                        make_tally("tiny_pass", 32_768, 40, 16),
                        make_tally("tiny_pass", 32_768, 40, 16),
                    ],
                ),
            ];
            let mut dataset = Vec::new();
            let mut neutral_errs = Vec::new();
            for (name, tallies) in workloads {
                let true_ms =
                    simulate_frame(&truth_comp, &pipelines, &tallies, None, cal).predicted_ms;
                // Simulate 100 us timer quantization + small measurement jitter.
                let quant_ms = ((true_ms * 10.0).round() / 10.0).max(0.1);
                let base_ms =
                    simulate_frame(&neutral_comp, &pipelines, &tallies, None, cal).predicted_ms;
                neutral_errs.push(((base_ms - quant_ms).abs() / quant_ms) * 100.0);
                dataset.push(BrowserGroundTruth {
                    machine: hw.name.clone(),
                    scene: name.into(),
                    measured_ms: quant_ms,
                    frames_sampled: 20,
                    tallies,
                });
            }
            let uncalibrated_med = median(neutral_errs);
            assert!(
                uncalibrated_med > 8.0,
                "expected neutral baseline to have > 8% error on {}, got {:.2}%",
                b.name,
                uncalibrated_med
            );
            let rep = fit_browser_profile(&neutral, &machines, &pipelines, &dataset, cal);
            assert!(
                rep.median_err_pct <= 8.0 && rep.median_err_pct < uncalibrated_med * 0.5,
                "browser {} failed to converge from neutral start: {:.2}% (neutral was {:.2}%)",
                b.name,
                rep.median_err_pct,
                uncalibrated_med
            );
        }
    }
}
