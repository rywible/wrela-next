//! CLI generator and drift checker for Tape ISA v5 single-source artifacts (`wrela-isa-gen`).
//!
//! Usage:
//!   wrela-isa-gen --write [REPO_ROOT]
//!   wrela-isa-gen --check [REPO_ROOT]

use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "--check".to_string());
    let root = args
        .next()
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::current_dir().expect("cwd"));

    match mode.as_str() {
        "--write" => match wrela_isa::codegen::write_all(&root) {
            Ok(files) => {
                println!("wrela-isa-gen: wrote {} files", files.len());
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("wrela-isa-gen: error: {e}");
                ExitCode::FAILURE
            }
        },
        "--check" => {
            let drifted = wrela_isa::codegen::check_drift(&root);
            if drifted.is_empty() {
                println!("wrela-isa-gen: ok (0 drifted files)");
                ExitCode::SUCCESS
            } else {
                for f in &drifted {
                    eprintln!("wrela-isa-gen: FAIL drift: {f} differs from toolchain/isa/src/spec.rs");
                }
                ExitCode::FAILURE
            }
        }
        other => {
            eprintln!("usage: wrela-isa-gen [--write | --check] [REPO_ROOT] (got {other})");
            ExitCode::from(2)
        }
    }
}
