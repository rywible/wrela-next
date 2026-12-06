//! `wrela test <package-dir> [<filter>] [--bless] [--json]`: runs the package's `@test`
//! functions (language.md §13), or those whose names contain `filter`. `--exact` chooses
//! exactly one name, rejecting missing or ambiguous names before any tests run. `--std`
//! chooses std's tests with an empty program package. Each runs as a debug
//! build's constants are computed, on memory of its own; a test passes unless it panics, and a
//! GPU frame test with a golden unless its screen is too far from it. `--bless` writes each
//! golden from this machine's screen first. Exit status 1 if a test failed or the package has
//! errors.

use std::process::ExitCode;
use wrela_diag::Diagnostic;
use wrela_diag::json::{JSON_VERSION, diagnostic_json};
use wrela_driver::TestOutput;

pub fn run(args: &[String]) -> ExitCode {
    // The package comes first; a second word is the filter.
    let (filter, rest): (Vec<&String>, Vec<&String>) = {
        let mut words = 0;
        args.iter().partition(|a| {
            if a.starts_with('-') {
                return false;
            }
            words += 1;
            words == 2
        })
    };
    let bless = rest.iter().any(|a| *a == "--bless");
    let exact = rest.iter().any(|a| *a == "--exact");
    let standard_library = rest.iter().any(|a| *a == "--std");
    let no_cache = rest.iter().any(|a| *a == "--no-cache");
    let wreel_mode = rest.iter().any(|a| *a == "--wreel");
    if (exact && (filter.is_empty() || bless)) || (standard_library && bless) {
        eprintln!("error: --exact needs a test name and cannot bless; --std cannot bless");
        return ExitCode::from(1);
    }
    let rest: Vec<String> = rest
        .into_iter()
        .filter(|a| !matches!(a.as_str(), "--bless" | "--exact" | "--std" | "--no-cache" | "--wreel"))
        .cloned()
        .collect();
    let args = match crate::package_args(&rest, false) {
        Ok(a) => a,
        Err(status) => return status,
    };
    let filter = filter.first().map(|f| f.as_str());
    let out = match wrela_driver::test_with_options(
        &args.dir,
        filter,
        standard_library,
        bless,
        exact,
        no_cache,
    ) {
        Ok(out) => out,
        Err(count) => {
            let name = filter.unwrap_or("");
            eprintln!("error: exact test `{name}` has {count} matches; expected one");
            return ExitCode::from(1);
        }
    };
    // A filter that chose nothing is an error, so a misspelt name can't look like a pass.
    if let Some(f) = filter
        && out.results.is_empty()
        && !wrela_diag::has_errors(&out.diagnostics)
    {
        eprintln!("error: no test's name contains `{f}`");
        return ExitCode::from(1);
    }
    if args.json {
        print!("{}", json(&out));
    } else {
        eprint!("{}", wrela_diag::render::render_all(&out.sources, &out.diagnostics));
        print!("{}", text(&out));
    }
    if wreel_mode && out.passed() && !standard_library {
        let wout = wrela_driver::build_wreel(&args.dir);
        if wrela_diag::has_errors(&wout.diagnostics) {
            eprint!("{}", wrela_diag::render::render_all(&wout.sources, &wout.diagnostics));
            return ExitCode::from(1);
        }
        let bundle_len = wout
            .files
            .iter()
            .find(|(n, _)| n == "bundle.wreel")
            .map_or(0, |(_, b)| b.len());
        if !args.json {
            println!("wreel verified ({bundle_len} B signed .wreel)");
        }
    }
    if out.passed() { ExitCode::SUCCESS } else { ExitCode::from(1) }
}

/// The report for people: a line for each test (and its phases, if it timed any), why each
/// failed one failed, and a count. What tests printed was shown as they ran.
pub fn text(out: &TestOutput) -> String {
    let mut s = String::new();
    for r in &out.results {
        let verdict = if r.failure.is_some() { "FAILED" } else { "ok" };
        s.push_str(&format!("{verdict} {} ({})\n", r.name, r.at));
        if !r.traced.phases.is_empty() {
            s.push_str(&format!("  phases: {}\n", r.traced.phases_line()));
        }
    }
    let failed: Vec<&Diagnostic> = out.results.iter().filter_map(|r| r.failure.as_ref()).collect();
    for r in &out.results {
        let Some(d) = r.failure.as_ref() else { continue };
        s.push('\n');
        s.push_str(&wrela_diag::render::render(&out.sources, d));
        // A field contract that failed noted its derivation over the failing box: what made it.
        if let Some(why) = crate::precision::blame(&r.traced.lines, &out.sources) {
            s.push_str(&format!("  = cause: {why}\n"));
        }
    }
    if !failed.is_empty() {
        s.push('\n');
    }
    if wrela_diag::has_errors(&out.diagnostics) {
        s.push_str("no tests ran: the package has errors\n");
    } else {
        let passed = out.results.len() - failed.len();
        s.push_str(&format!("{passed} passed, {} failed", failed.len()));
        if out.filtered_out > 0 {
            s.push_str(&format!(", {} left out by the filter", out.filtered_out));
        }
        s.push('\n');
    }
    s
}

/// The report for tools: the diagnostics that kept the tests from running, and each test with
/// its result, the lines it printed and the phases it timed (seconds). A failed test's
/// `failure` is a diagnostic in the format of `wrela check --json`.
pub fn json(out: &TestOutput) -> String {
    let diagnostics: Vec<_> =
        out.diagnostics.iter().map(|d| diagnostic_json(&out.sources, d)).collect();
    let tests: Vec<_> = out
        .results
        .iter()
        .map(|r| {
            serde_json::json!({
                "name": r.name,
                "at": r.at,
                "passed": r.failure.is_none(),
                "failure": r.failure.as_ref().map(|d| diagnostic_json(&out.sources, d)),
                "printed": r.traced.lines,
                "phases": r.traced.phases.iter().map(|p| serde_json::json!({
                    "name": p.name,
                    "seconds": p.seconds,
                    "times": p.times,
                })).collect::<Vec<_>>(),
            })
        })
        .collect();
    let all = serde_json::json!({
        "version": JSON_VERSION,
        "diagnostics": diagnostics,
        "tests": tests,
        "filtered_out": out.filtered_out,
    });
    format!("{all}\n")
}
