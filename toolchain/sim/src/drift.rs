//! Automatic Anti-Drift Gate (`FAIL sim-drift`) for `wrela-sim v2` (`docs/plans/universal-tape-isa.md` Phase 2).
//!
//! Emits a hard `FAIL sim-drift` whenever:
//! (a) median per-pass error on the host GPU exceeds `20%`,
//! (b) pass-ranking / direction match drops below `90%`, or
//! (c) more than `10%` of pipelines in `dataset.json` are extinct from the active build manifest.

use serde::{Deserialize, Serialize};
use std::collections::HashSet;

pub const MAX_MEDIAN_PASS_ERR_PCT: f64 = 20.0;
pub const MIN_DIRECTION_MATCH_PCT: f64 = 90.0;
pub const MAX_EXTINCT_PIPELINE_PCT: f64 = 10.0;
pub const MIN_GLOBAL_SCALE: f64 = 0.7;
pub const MAX_GLOBAL_SCALE: f64 = 1.4;

/// Versioned v2 calibration record stored in `tools/machines/calibration/dataset.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CalibrationRecordV2 {
    pub machine: String,
    pub scene: String,
    pub manifest_sha256: String,
    pub isa_version: String,
    pub captured_at: String,
    pub measured_ms: f64,
    pub microbench_params: crate::microbench::MicrobenchParams,
    pub per_pass_ms: Vec<PassTimingSample>,
    pub tallies: Vec<crate::dag::PassTally>,
}

/// One measured per-pass `--serial` hardware GPU timestamp sample.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PassTimingSample {
    pub pipeline: String,
    pub measured_ms: f64,
    pub predicted_ms: f64,
}

/// Result of running the hard anti-drift check.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DriftReport {
    pub pass: bool,
    pub median_pass_err_pct: f64,
    pub direction_match_pct: f64,
    pub extinct_pipeline_pct: f64,
    pub extinct_pipelines: Vec<String>,
    pub failures: Vec<String>,
}

/// Evaluates `dataset_pipelines` against `active_manifest_pipelines` and compares predicted vs
/// measured per-pass hardware timestamps on the host GPU.
pub fn evaluate_sim_drift(
    dataset_pipelines: &[String],
    active_manifest_pipelines: &[String],
    pass_samples: &[PassTimingSample],
) -> DriftReport {
    let active: HashSet<&str> = active_manifest_pipelines.iter().map(String::as_str).collect();
    let mut unique_ds: Vec<&str> = dataset_pipelines.iter().map(String::as_str).collect();
    unique_ds.sort_unstable();
    unique_ds.dedup();

    let mut extinct = Vec::new();
    for &p in &unique_ds {
        if !active.contains(p) {
            extinct.push(p.to_string());
        }
    }
    let extinct_pct = if unique_ds.is_empty() {
        0.0
    } else {
        (extinct.len() as f64 / unique_ds.len() as f64) * 100.0
    };

    let mut errs: Vec<f64> = pass_samples
        .iter()
        .filter(|s| s.measured_ms > 1e-4)
        .map(|s| ((s.predicted_ms - s.measured_ms).abs() / s.measured_ms) * 100.0)
        .collect();
    // Reject fabricated constant-ratio synthetic datasets (where >= 5 passes share an identical |pred/meas - 1|).
    let synthetic_constant_residual = if errs.len() >= 5 {
        let first = errs[0];
        first > 1e-3 && errs.iter().all(|&e| (e - first).abs() < 1e-3)
    } else {
        false
    };
    errs.sort_by(|a, b| a.total_cmp(b));
    let median_err = if errs.is_empty() {
        0.0
    } else if errs.len() % 2 == 1 {
        errs[errs.len() / 2]
    } else {
        0.5 * (errs[errs.len() / 2 - 1] + errs[errs.len() / 2])
    };

    // Pairwise pass-ranking direction match.
    let mut pairs = 0u64;
    let mut concordant = 0u64;
    for i in 0..pass_samples.len() {
        for j in (i + 1)..pass_samples.len() {
            let dm = pass_samples[i].measured_ms - pass_samples[j].measured_ms;
            let dp = pass_samples[i].predicted_ms - pass_samples[j].predicted_ms;
            if dm.abs() > 0.01 {
                pairs += 1;
                if (dm > 0.0 && dp > 0.0) || (dm < 0.0 && dp < 0.0) {
                    concordant += 1;
                }
            }
        }
    }
    let dir_pct = if pairs == 0 { 100.0 } else { (concordant as f64 / pairs as f64) * 100.0 };

    let mut failures = Vec::new();
    if median_err > MAX_MEDIAN_PASS_ERR_PCT {
        failures.push(format!(
            "FAIL sim-drift: median per-pass error {median_err:.1}% exceeds {MAX_MEDIAN_PASS_ERR_PCT:.0}%"
        ));
    }
    if dir_pct < MIN_DIRECTION_MATCH_PCT {
        failures.push(format!(
            "FAIL sim-drift: pass-ranking direction match {dir_pct:.1}% below {MIN_DIRECTION_MATCH_PCT:.0}%"
        ));
    }
    if extinct_pct > MAX_EXTINCT_PIPELINE_PCT {
        failures.push(format!(
            "FAIL sim-drift: {extinct_pct:.1}% ({}/{}) pipelines in dataset.json are extinct from active manifest (cap {MAX_EXTINCT_PIPELINE_PCT:.0}%)",
            extinct.len(),
            unique_ds.len()
        ));
    }
    if synthetic_constant_residual {
        failures.push(
            "FAIL sim-drift: synthetic constant-ratio predicted_ms residuals detected (must come from live wrela-sim predict)".into()
        );
    }

    DriftReport {
        pass: failures.is_empty(),
        median_pass_err_pct: median_err,
        direction_match_pct: dir_pct,
        extinct_pipeline_pct: extinct_pct,
        extinct_pipelines: extinct,
        failures,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drift_gate_triggers_deterministically_on_extinct_and_divergent_predictions() {
        let active = vec!["finish_binned_cs".to_string(), "lit_cs".to_string(), "box_vs+box_fs".to_string()];
        let good_ds = active.clone();
        let good_samples = vec![
            PassTimingSample { pipeline: "finish_binned_cs".into(), measured_ms: 1.20, predicted_ms: 1.15 },
            PassTimingSample { pipeline: "lit_cs".into(), measured_ms: 0.50, predicted_ms: 0.48 },
            PassTimingSample { pipeline: "box_vs+box_fs".into(), measured_ms: 0.29, predicted_ms: 0.31 },
        ];
        let ok = evaluate_sim_drift(&good_ds, &active, &good_samples);
        assert!(ok.pass, "expected PASS, got {:?}", ok.failures);

        // Synthetic drift 1: extinct Dec-2 pipelines (>10%)
        let stale_ds = vec!["store_seen".into(), "store_outline".into(), "lit_cs".into()];
        let fail_extinct = evaluate_sim_drift(&stale_ds, &active, &good_samples);
        assert!(!fail_extinct.pass);
        assert!(fail_extinct.failures.iter().any(|f| f.contains("extinct")));

        // Synthetic drift 2: >20% median per-pass error
        let bad_samples = vec![
            PassTimingSample { pipeline: "finish_binned_cs".into(), measured_ms: 1.20, predicted_ms: 2.50 },
            PassTimingSample { pipeline: "lit_cs".into(), measured_ms: 0.50, predicted_ms: 0.10 },
        ];
        let fail_err = evaluate_sim_drift(&good_ds, &active, &bad_samples);
        assert!(!fail_err.pass);
        assert!(fail_err.failures.iter().any(|f| f.contains("median per-pass error")));
    }
}
