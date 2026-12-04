//! `wrela verify-opt [--fuzz N] [--export-lean <path>] [--json]`
//! (`docs/plans/compiler-architecture.md` Phase 11).
//!
//! Runs automated translation validation across every compiler optimization & derivation pass
//! (`promote_to_ssa`, `egraph` Exact/Relaxed, `ray_lift`, `rates_opt` LICM, `reg_pressure`,
//! `tape_v2`, `derive::simd4`, `derive::taylor2`) plus cross-target differential fuzzing of `N`
//! generated Structured SSA field/math programs (default `1000`, up to `100000+`).

use std::process::ExitCode;

pub fn run(args: &[String]) -> ExitCode {
    let mut fuzz_count: usize = 1_000;
    let mut json = false;
    let mut export_lean: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--fuzz" => {
                let Some(val) = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("error: `--fuzz` requires an integer count");
                    return ExitCode::from(2);
                };
                fuzz_count = val;
                i += 2;
            }
            "--export-lean" => {
                let Some(path) = args.get(i + 1) else {
                    eprintln!("error: `--export-lean` requires a file path");
                    return ExitCode::from(2);
                };
                export_lean = Some(path.clone());
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown argument `{other}` for `wrela verify-opt`");
                return ExitCode::from(2);
            }
        }
    }

    if let Some(path) = export_lean {
        let lean = wrela_ir::lean_export::export_compiler_rules_lean();
        if let Some(parent) = std::path::Path::new(&path).parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(&path, lean) {
            eprintln!("error: could not write Lean proof obligations to `{path}`: {e}");
            return ExitCode::from(2);
        }
    }

    let started = std::time::Instant::now();
    let report = wrela_ir::verify_opt::run_full_suite(fuzz_count);
    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;

    if json {
        let passes_json: Vec<String> = report
            .passes
            .iter()
            .map(|p| {
                format!(
                    "{{\"pass\":\"{}\",\"cases\":{},\"max_abs_err\":{},\"passed\":{}}}",
                    p.pass_name, p.cases_checked, p.max_abs_err, p.passed
                )
            })
            .collect();
        println!(
            "{{\"all_passed\":{},\"elapsed_ms\":{elapsed_ms:.2},\"fuzz_programs\":{},\"fuzz_failures\":{},\"passes\":[{}]}}",
            report.all_passed(),
            report.fuzz_programs,
            report.fuzz_failures,
            passes_json.join(",")
        );
    } else {
        for p in &report.passes {
            let status = if p.passed { "PASS" } else { "FAIL" };
            println!(
                "  {status} {:<24} ({:>4} cases, max_err={:.3e})",
                p.pass_name, p.cases_checked, p.max_abs_err
            );
            if let Some(detail) = &p.failure_detail {
                eprintln!("       detail: {detail}");
            }
        }
        let fuzz_status = if report.fuzz_failures == 0 { "PASS" } else { "FAIL" };
        println!(
            "  {fuzz_status} differential_fuzz        ({} programs, {} failures) [{elapsed_ms:.1} ms]",
            report.fuzz_programs, report.fuzz_failures
        );
        if let Some(ce) = &report.first_counterexample {
            eprintln!("       counterexample: {ce}");
        }
    }

    if report.all_passed() { ExitCode::SUCCESS } else { ExitCode::from(1) }
}
