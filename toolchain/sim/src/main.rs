//! `wrela-sim` CLI:
//!   wrela-sim diff <old-manifest.json> <new-manifest.json> [--json]
//!   wrela-sim predict --manifest <manifest.json> --tallies <tallies.json> --machines <dir> [--cal <cal.json>] [--baseline <prev.json>] [--json]
//!   wrela-sim calibrate --manifest <manifest.json> --dataset <dataset.json> --machines <dir> [--write-cal <cal.json>] [--json]

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::ExitCode;
use wrela_abi::manifest::{Manifest, StaticCost};
use wrela_sim::calibrate::{self, GroundTruthScene};
use wrela_sim::dag::{self, GlobalCalibration, PassTally};
use wrela_sim::machine;

fn usage() -> ExitCode {
    eprintln!(
        "usage:\n  wrela-sim diff <old-manifest.json> <new-manifest.json> [--json]\n  wrela-sim predict --manifest <manifest.json> --tallies <tallies.json> --machines <dir> [--cal <cal.json>] [--baseline <prev.json>] [--vendor-stats <stats.json>] [--json]\n  wrela-sim calibrate --manifest <manifest.json> --dataset <dataset.json> --machines <dir> [--write-cal <cal.json>] [--check-targets] [--json]\n  wrela-sim bench-micro [--machines <dir>] [--dump-wgsl <dir>] [--json]\n  wrela-sim check-drift --dataset <dataset.json> --budget <cost-budget.json> [--manifest <manifest.json> --machines <dir> --cal <cal.json>] [--json]\n  wrela-sim cpu [--items N] [--ops M] [--json]"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        return usage();
    };
    let rest = &args[1..];
    match cmd {
        "diff" => cmd_diff(rest),
        "predict" => cmd_predict(rest),
        "calibrate" => cmd_calibrate(rest),
        "calibrate-browser" => cmd_calibrate_browser(rest),
        "bench-micro" => cmd_bench_micro(rest),
        "check-drift" => cmd_check_drift(rest),
        "cpu" => cmd_cpu(rest),
        _ => usage(),
    }
}

fn read_manifest(path: &PathBuf) -> Result<Manifest, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Manifest::parse(&text).map_err(|e| format!("{}: {e}", path.display()))
}

fn cmd_diff(args: &[String]) -> ExitCode {
    let mut paths = Vec::new();
    let mut json = false;
    for a in args {
        if a == "--json" {
            json = true;
        } else {
            paths.push(PathBuf::from(a));
        }
    }
    if paths.len() != 2 {
        return usage();
    }
    let old = match read_manifest(&paths[0]) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let new = match read_manifest(&paths[1]) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let mut old_counts: HashMap<&str, usize> = HashMap::new();
    let mut old_by: HashMap<(&str, usize), _> = HashMap::new();
    for p in &old.pipelines {
        let idx = *old_counts.entry(p.name.as_str()).and_modify(|c| *c += 1).or_insert(0);
        old_by.insert((p.name.as_str(), idx), p);
    }
    let mut new_counts: HashMap<&str, usize> = HashMap::new();
    let mut rows = Vec::new();
    for p in &new.pipelines {
        let idx = *new_counts.entry(p.name.as_str()).and_modify(|c| *c += 1).or_insert(0);
        let label = if idx == 0 { p.name.clone() } else { format!("{}#{}", p.name, idx) };
        let Some(prev) = old_by.get(&(p.name.as_str(), idx)) else {
            rows.push(serde_json::json!({"pipeline": label, "status": "added", "kept": p.kept, "static_cost": p.static_cost}));
            continue;
        };
        let a = prev.static_cost.unwrap_or(StaticCost::default());
        let b = p.static_cost.unwrap_or(StaticCost::default());
        if prev.kept != p.kept || a != b {
            rows.push(serde_json::json!({
                "pipeline": label,
                "status": "changed",
                "kept_delta": (p.kept as i64) - (prev.kept as i64),
                "alu_f32_delta": (b.alu_f32 as i64) - (a.alu_f32 as i64),
                "sfu_delta": (b.sfu as i64) - (a.sfu as i64),
                "buf_loads_delta": (b.buf_loads as i64) - (a.buf_loads as i64),
                "tex3d_delta": (b.tex3d as i64) - (a.tex3d as i64),
                "live_delta": (b.peak_live_scalars as i64) - (a.peak_live_scalars as i64),
            }));
        }
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&rows).unwrap_or_default());
    } else if rows.is_empty() {
        println!("static cost diff: 0 changed pipelines");
    } else {
        println!(
            "{:<30} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8}",
            "pipeline", "d_kept", "d_alu32", "d_sfu", "d_loads", "d_tex3d", "d_live"
        );
        for r in &rows {
            if r["status"] == "added" {
                println!("{:<30} (added)", r["pipeline"].as_str().unwrap_or("?"));
            } else {
                println!(
                    "{:<30} {:>+8} {:>+8} {:>+8} {:>+8} {:>+8} {:>+8}",
                    r["pipeline"].as_str().unwrap_or("?"),
                    r["kept_delta"].as_i64().unwrap_or(0),
                    r["alu_f32_delta"].as_i64().unwrap_or(0),
                    r["sfu_delta"].as_i64().unwrap_or(0),
                    r["buf_loads_delta"].as_i64().unwrap_or(0),
                    r["tex3d_delta"].as_i64().unwrap_or(0),
                    r["live_delta"].as_i64().unwrap_or(0),
                );
            }
        }
    }
    ExitCode::SUCCESS
}

fn cmd_predict(args: &[String]) -> ExitCode {
    let mut manifest_p = None;
    let mut tallies_p = None;
    let mut machines_p = None;
    let mut cal_p = None;
    let mut base_p = None;
    let mut vendor_p = None;
    let mut browser_p = None;
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--manifest" => manifest_p = it.next().map(PathBuf::from),
            "--tallies" => tallies_p = it.next().map(PathBuf::from),
            "--machines" => machines_p = it.next().map(PathBuf::from),
            "--cal" => cal_p = it.next().map(PathBuf::from),
            "--baseline" => base_p = it.next().map(PathBuf::from),
            "--vendor-stats" => vendor_p = it.next().map(PathBuf::from),
            "--browser" => browser_p = it.next().map(PathBuf::from),
            "--json" => json = true,
            _ => return usage(),
        }
    }
    let (Some(mp), Some(tp), Some(mdp)) = (manifest_p, tallies_p, machines_p) else {
        return usage();
    };
    let manifest = match read_manifest(&mp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let tallies: Vec<PassTally> = match std::fs::read_to_string(&tp)
        .map_err(|e| e.to_string())
        .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
    {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: tallies `{}`: {e}", tp.display());
            return ExitCode::from(2);
        }
    };
    let mut machines = match machine::load_machines(&mdp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    if let Some(bp) = &browser_p {
        let browser = match machine::load_browser(bp) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        };
        machines = machines.iter().map(|m| browser.apply_to(m)).collect();
    }
    let cal: GlobalCalibration = match &cal_p {
        None => GlobalCalibration::default(),
        Some(p) => match std::fs::read_to_string(p)
            .map_err(|e| e.to_string())
            .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
        {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: calibration `{}`: {e}", p.display());
                return ExitCode::from(2);
            }
        },
    };
    let base: HashMap<String, f64> = match &base_p {
        None => HashMap::new(),
        Some(p) => match std::fs::read_to_string(p)
            .map_err(|e| e.to_string())
            .and_then(|s| serde_json::from_str::<Vec<dag::FramePrediction>>(&s).map_err(|e| e.to_string()))
        {
            Ok(v) => v.into_iter().map(|p| (p.machine, p.predicted_ms)).collect(),
            Err(e) => {
                eprintln!("error: baseline `{}`: {e}", p.display());
                return ExitCode::from(2);
            }
        },
    };
    let observed_vendor: Option<HashMap<String, wrela_sim::vendor::ObservedVendorStats>> =
        match &vendor_p {
            None => None,
            Some(p) => match std::fs::read_to_string(p)
                .map_err(|e| e.to_string())
                .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
            {
                Ok(v) => Some(v),
                Err(e) => {
                    eprintln!("error: vendor-stats `{}`: {e}", p.display());
                    return ExitCode::from(2);
                }
            },
        };

    let t0 = std::time::Instant::now();
    let preds: Vec<dag::FramePrediction> = machines
        .iter()
        .map(|m| dag::simulate_frame(m, &manifest.pipelines, &tallies, observed_vendor.as_ref(), cal))
        .collect();
    let sim_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if json {
        println!("{}", serde_json::to_string_pretty(&preds).unwrap_or_default());
    } else {
        println!(
            "{:<26} {:>9} {:>9} {:>8} {:>9} {:<12} {:>6}",
            "machine", "pred_ms", "ovlp_ms", "fps", "delta", "bottleneck", "spills"
        );
        for p in &preds {
            let delta = match base.get(&p.machine) {
                Some(&b) if b > 1e-6 => format!("{:+.1}%", 100.0 * (p.predicted_ms - b) / b),
                _ => "-".into(),
            };
            println!(
                "{:<26} {:>9.2} {:>9.2} {:>8.1} {:>9} {:<12} {:>6}",
                p.display_name,
                p.predicted_ms,
                p.overlap_ms,
                p.predicted_fps,
                delta,
                p.top_bottleneck,
                p.tile_spills
            );
        }
        eprintln!(
            "wrela-sim (advisory): replayed {} profiles in {:.2} ms",
            preds.len(),
            sim_ms
        );
    }
    ExitCode::SUCCESS
}

fn cmd_calibrate(args: &[String]) -> ExitCode {
    let mut manifest_p = None;
    let mut dataset_p = None;
    let mut machines_p = None;
    let mut write_cal = None;
    let mut check_targets = false;
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--manifest" => manifest_p = it.next().map(PathBuf::from),
            "--dataset" => dataset_p = it.next().map(PathBuf::from),
            "--machines" => machines_p = it.next().map(PathBuf::from),
            "--write-cal" => write_cal = it.next().map(PathBuf::from),
            "--check-targets" => check_targets = true,
            "--json" => json = true,
            _ => return usage(),
        }
    }
    let (Some(mp), Some(dp), Some(mdp)) = (manifest_p, dataset_p, machines_p) else {
        return usage();
    };
    let manifest = match read_manifest(&mp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let dataset: Vec<GroundTruthScene> = match std::fs::read_to_string(&dp)
        .map_err(|e| e.to_string())
        .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
    {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: dataset `{}`: {e}", dp.display());
            return ExitCode::from(2);
        }
    };
    let machines = match machine::load_machines(&mdp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let n_gpus: std::collections::BTreeSet<&str> =
        dataset.iter().map(|s| s.machine.as_str()).collect();
    let report = calibrate::leave_one_out(&machines, &manifest.pipelines, &dataset);
    if let Some(out_p) = &write_cal {
        let text = match serde_json::to_string_pretty(&report.global_calibration) {
            Ok(t) => format!("{t}\n"),
            Err(e) => {
                eprintln!("error: serialize calibration: {e}");
                return ExitCode::from(2);
            }
        };
        if let Some(parent) = out_p.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            eprintln!("error: mkdir `{}`: {e}", parent.display());
            return ExitCode::from(2);
        }
        // Atomic temp-file + rename so hardlinked blobs are never mutated in place.
        let tmp = out_p.with_extension(format!("json.{}.tmp", std::process::id()));
        if let Err(e) = std::fs::write(&tmp, &text).and_then(|()| std::fs::rename(&tmp, out_p)) {
            let _ = std::fs::remove_file(&tmp);
            eprintln!("error: write `{}`: {e}", out_p.display());
            return ExitCode::from(2);
        }
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default());
    } else {
        println!(
            "wrela-sim {}-GPU leave-one-out calibration (advisory):\n  calibrated median error: {:.2}% (target <= 6%)\n  held-out unseen GPU median error: {:.2}% (target <= 12%)\n  direction match: {:.1}% (target >= 95%)",
            n_gpus.len(),
            report.overall_calibrated_median_err_pct,
            report.overall_held_out_median_err_pct,
            report.direction_match_pct
        );
        for f in &report.folds {
            println!(
                "  fold held-out {:<14} train_med={:>5.2}%  held_out_med={:>5.2}%",
                f.held_out_machine, f.train_median_err_pct, f.held_out_median_err_pct
            );
        }
    }
    if check_targets
        && (report.overall_calibrated_median_err_pct > 6.0
            || report.overall_held_out_median_err_pct > 12.0
            || report.direction_match_pct < 95.0)
    {
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

fn cmd_calibrate_browser(args: &[String]) -> ExitCode {
    let mut manifest_p = None;
    let mut dataset_p = None;
    let mut machines_p = None;
    let mut browser_p = None;
    let mut write_p = None;
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--manifest" => manifest_p = it.next().map(PathBuf::from),
            "--dataset" => dataset_p = it.next().map(PathBuf::from),
            "--machines" => machines_p = it.next().map(PathBuf::from),
            "--browser" => browser_p = it.next().map(PathBuf::from),
            "--write" => write_p = it.next().map(PathBuf::from),
            "--json" => json = true,
            _ => return usage(),
        }
    }
    let (Some(mp), Some(dp), Some(mdp), Some(bp)) = (manifest_p, dataset_p, machines_p, browser_p)
    else {
        return usage();
    };
    let manifest = match read_manifest(&mp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let machines = match machine::load_machines(&mdp) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let browser = match machine::load_browser(&bp) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let ds_text = match std::fs::read_to_string(&dp) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {}: {e}", dp.display());
            return ExitCode::from(2);
        }
    };
    let dataset: Vec<calibrate::BrowserGroundTruth> = match serde_json::from_str(&ds_text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: parse browser dataset: {e}");
            return ExitCode::from(2);
        }
    };
    let report = calibrate::fit_browser_profile(
        &browser,
        &machines,
        &manifest.pipelines,
        &dataset,
        GlobalCalibration::default(),
    );
    if let Some(out_p) = &write_p
        && let Ok(text) = serde_json::to_string_pretty(&report.profile)
    {
        let _ = std::fs::write(out_p, format!("{text}\n"));
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default());
    } else {
        println!(
            "wrela-sim browser calibration ({}): median error {:.2}% (target <= 8.0%)",
            report.browser, report.median_err_pct
        );
    }
    if report.median_err_pct > 8.0 { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

fn cmd_bench_micro(args: &[String]) -> ExitCode {
    let mut machines_p = PathBuf::from("tools/machines");
    let mut dump_dir: Option<PathBuf> = None;
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--machines" => {
                if let Some(p) = it.next() {
                    machines_p = PathBuf::from(p);
                }
            }
            "--dump-wgsl" => {
                if let Some(p) = it.next() {
                    dump_dir = Some(PathBuf::from(p));
                }
            }
            "--json" => json = true,
            _ => return usage(),
        }
    }
    if let Some(dir) = &dump_dir {
        if let Err(e) = std::fs::create_dir_all(dir) {
            eprintln!("error: create {}: {e}", dir.display());
            return ExitCode::from(2);
        }
        for bench in wrela_sim::microbench::ALL_MICROBENCHES {
            let p = dir.join(format!("{}.wgsl", bench.name()));
            if let Err(e) = std::fs::write(&p, bench.wgsl_source()) {
                eprintln!("error: write {}: {e}", p.display());
                return ExitCode::from(2);
            }
        }
    }
    let machines = match machine::load_machines(&machines_p) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let params: Vec<_> = machines
        .iter()
        .map(|m| wrela_sim::microbench::MicrobenchParams::from_profile(m, "profile-baseline"))
        .collect();
    if json {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "source": "profile_baseline",
                "dumped_wgsl_dir": dump_dir.as_ref().map(|d| d.display().to_string()),
                "microbenchmarks": wrela_sim::microbench::ALL_MICROBENCHES.iter().map(|b| b.name()).collect::<Vec<_>>(),
                "profile_baselines": params,
            }))
            .unwrap_or_default()
        );
    } else {
        println!(
            "wrela-sim v2: {} Core WebGPU 1.0 silicon microbenchmark WGSL kernels (profile baselines; pass --dump-wgsl <dir> to emit runnable shaders)",
            wrela_sim::microbench::ALL_MICROBENCHES.len()
        );
        for p in &params {
            println!(
                "  {:<20} [profile] f32={:>7.1} GF/s  l2={:>6.0} GB/s  dram={:>5.0} GB/s  launch={:>4.1}us  l1_scratch_hit={:.2}",
                p.machine,
                p.measured_f32_gflops,
                p.measured_l2_gbps,
                p.measured_dram_gbps,
                p.measured_launch_us,
                p.kept_l1_hit_prob
            );
        }
    }
    ExitCode::SUCCESS
}

fn cmd_check_drift(args: &[String]) -> ExitCode {
    let mut dataset_p = PathBuf::from("tools/machines/calibration/dataset.json");
    let mut budget_p = PathBuf::from("tools/cost-budget.json");
    let mut manifest_p: Option<PathBuf> = None;
    let mut machines_p = PathBuf::from("tools/machines");
    let mut cal_p = PathBuf::from("tools/machines/calibration/global_cal.json");
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--dataset" => {
                if let Some(p) = it.next() {
                    dataset_p = PathBuf::from(p);
                }
            }
            "--budget" => {
                if let Some(p) = it.next() {
                    budget_p = PathBuf::from(p);
                }
            }
            "--manifest" => {
                if let Some(p) = it.next() {
                    manifest_p = Some(PathBuf::from(p));
                }
            }
            "--machines" => {
                if let Some(p) = it.next() {
                    machines_p = PathBuf::from(p);
                }
            }
            "--cal" => {
                if let Some(p) = it.next() {
                    cal_p = PathBuf::from(p);
                }
            }
            "--json" => json = true,
            _ => return usage(),
        }
    }
    let ds_text = match std::fs::read_to_string(&dataset_p) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("FAIL sim-drift: cannot read {}: {e}", dataset_p.display());
            return ExitCode::from(1);
        }
    };
    let ds_val: serde_json::Value = match serde_json::from_str(&ds_text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("FAIL sim-drift: invalid JSON {}: {e}", dataset_p.display());
            return ExitCode::from(1);
        }
    };
    let budget_text = match std::fs::read_to_string(&budget_p) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("FAIL sim-drift: cannot read {}: {e}", budget_p.display());
            return ExitCode::from(1);
        }
    };
    let budget_val: serde_json::Value = match serde_json::from_str(&budget_text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("FAIL sim-drift: invalid JSON {}: {e}", budget_p.display());
            return ExitCode::from(1);
        }
    };
    let active: Vec<String> = budget_val
        .get("pipelines")
        .and_then(|v| v.as_object())
        .map(|m| m.keys().cloned().collect())
        .unwrap_or_default();

    // Load & bounds-check `global_cal.json` scales in [0.7, 1.4].
    let cal: GlobalCalibration = match std::fs::read_to_string(&cal_p)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
    {
        Some(c) => c,
        None => GlobalCalibration::default(),
    };
    let mut cal_failures = Vec::new();
    for (k, v) in [
        ("alu_scale", cal.alu_scale),
        ("sfu_scale", cal.sfu_scale),
        ("tex_scale", cal.tex_scale),
        ("mem_scale", cal.mem_scale),
        ("latency_scale", cal.latency_scale),
        ("launch_scale", cal.launch_scale),
    ] {
        if !(wrela_sim::drift::MIN_GLOBAL_SCALE..=wrela_sim::drift::MAX_GLOBAL_SCALE).contains(&v) {
            cal_failures.push(format!(
                "FAIL sim-drift: {k}={v:.4} outside [{:.1}, {:.1}]",
                wrela_sim::drift::MIN_GLOBAL_SCALE,
                wrela_sim::drift::MAX_GLOBAL_SCALE
            ));
        }
    }

    // Optional live simulator recomputation when `--manifest` is supplied!
    let live_manifest = manifest_p.as_ref().and_then(|p| read_manifest(p).ok());
    let live_machines: HashMap<String, wrela_sim::machine::MachineProfile> =
        if live_manifest.is_some() {
            machine::load_machines(&machines_p)
                .unwrap_or_default()
                .into_iter()
                .map(|m| (m.name.clone(), m))
                .collect()
        } else {
            HashMap::new()
        };

    let mut ds_pipes = Vec::new();
    let mut pass_samples = Vec::new();
    if let Some(rows) = ds_val.as_array() {
        for r in rows {
            let machine_name = r.get("machine").and_then(|v| v.as_str()).unwrap_or("");
            let parsed_tallies: Vec<PassTally> = r
                .get("tallies")
                .and_then(|v| serde_json::from_value(v.clone()).ok())
                .unwrap_or_default();
            for t in &parsed_tallies {
                ds_pipes.push(t.pipeline.clone());
            }
            // If `--manifest` was provided and the row's machine profile exists, re-run
            // `wrela_sim::dag::simulate_frame` LIVE to obtain fresh per-pass predictions!
            let live_pred_by_pass: Option<HashMap<String, f64>> =
                if let (Some(man), Some(prof)) = (&live_manifest, live_machines.get(machine_name)) {
                    let fp = dag::simulate_frame(prof, &man.pipelines, &parsed_tallies, None, cal);
                    let mut map = HashMap::new();
                    for p in fp.passes {
                        *map.entry(p.pipeline).or_insert(0.0) += p.predicted_us / 1000.0;
                    }
                    Some(map)
                } else {
                    None
                };

            if let Some(samples) = r.get("per_pass_ms").and_then(|v| v.as_array()) {
                for s in samples {
                    if let (Some(p), Some(m)) = (
                        s.get("pipeline").and_then(|v| v.as_str()),
                        s.get("measured_ms").and_then(|v| v.as_f64()),
                    ) {
                        let pr = live_pred_by_pass
                            .as_ref()
                            .and_then(|map| map.get(p).copied())
                            .or_else(|| s.get("predicted_ms").and_then(|v| v.as_f64()))
                            .unwrap_or(0.0);
                        pass_samples.push(wrela_sim::drift::PassTimingSample {
                            pipeline: p.to_string(),
                            measured_ms: m,
                            predicted_ms: pr,
                        });
                    }
                }
            }
        }
    }

    let mut report = wrela_sim::drift::evaluate_sim_drift(&ds_pipes, &active, &pass_samples);
    if !cal_failures.is_empty() {
        report.pass = false;
        report.failures.extend(cal_failures);
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default());
    } else if report.pass {
        let mode = if live_manifest.is_some() { "live-sim" } else { "cached" };
        println!(
            "PASS sim-drift [{mode}] (median_err={:.1}% <= 20%, direction={:.1}% >= 90%, extinct={:.1}% <= 10%)",
            report.median_pass_err_pct, report.direction_match_pct, report.extinct_pipeline_pct
        );
    } else {
        for f in &report.failures {
            eprintln!("{f}");
        }
    }
    if report.pass { ExitCode::SUCCESS } else { ExitCode::from(1) }
}

fn cmd_cpu(args: &[String]) -> ExitCode {
    let mut items = 4096usize;
    let mut ops = 48usize;
    let mut json = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--items" => {
                if let Some(v) = it.next().and_then(|s| s.parse().ok()) {
                    items = v;
                }
            }
            "--ops" => {
                if let Some(v) = it.next().and_then(|s| s.parse().ok()) {
                    ops = v;
                }
            }
            "--json" => json = true,
            _ => return usage(),
        }
    }
    let mut results = Vec::new();
    for target in [
        wrela_sim::cpu_model::CpuTarget::Arm64AppleSilicon,
        wrela_sim::cpu_model::CpuTarget::X86_64PopOs,
    ] {
        for mode in [
            wrela_sim::cpu_model::WasmExecMode::TapeWasmMicroJit,
            wrela_sim::cpu_model::WasmExecMode::ChunkedSimdVm {
                chunk_width: target.recommended_chunk_width(),
            },
            wrela_sim::cpu_model::WasmExecMode::Simd4Interpreter,
            wrela_sim::cpu_model::WasmExecMode::AutovecRustWasm,
        ] {
            results.push(wrela_sim::cpu_model::estimate_wasm_cpu(target, mode, items, ops, 12));
        }
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&results).unwrap_or_default());
    } else {
        for r in &results {
            println!(
                "{:<20?} {:<34?} {:>6.2} ns/item  {:>7.1} us  vs_autovec={:.2}x",
                r.target, r.mode, r.ns_per_item, r.total_us, r.speedup_vs_autovec
            );
        }
    }
    ExitCode::SUCCESS
}
