//! Deterministic multi-target code generators driven solely by `toolchain/isa/src/spec.rs`.

pub mod lean;
pub mod rust;
pub mod wgsl;
pub mod wrela_vm;

use std::fs;
use std::path::{Path, PathBuf};

/// One generated artifact relative to the repository root.
#[derive(Clone, Debug)]
pub struct GeneratedFile {
    pub rel_path: &'static str,
    pub contents: String,
}

/// Generates all canonical artifacts from `spec.rs` and `phase.rs`.
pub fn generate_all() -> Vec<GeneratedFile> {
    let mut files = vec![
        GeneratedFile {
            rel_path: "toolchain/isa/src/generated_tables.rs",
            contents: rust::generate_rust_tables(),
        },
        GeneratedFile {
            rel_path: "lib/std/tape_isa.wrela",
            contents: wrela_vm::generate_std_tape_isa(),
        },
        GeneratedFile {
            rel_path: "lib/engine/march/store/tape_vm_gen.wrela",
            contents: wrela_vm::generate_engine_vm_tiers(),
        },
        GeneratedFile {
            rel_path: "theory/Theory/TapeISA/Encoding.lean",
            contents: lean::generate_encoding_lean(),
        },
        GeneratedFile {
            rel_path: "theory/Theory/TapeISA/FluxEncoding.lean",
            contents: lean::generate_flux_encoding_lean(),
        },
        GeneratedFile {
            rel_path: "theory/Theory/TapeISA/PhaseEncoding.lean",
            contents: lean::generate_phase_encoding_lean(),
        },
    ];
    for (rel_path, contents) in wgsl::generate_all_deck_wgsl() {
        files.push(GeneratedFile { rel_path, contents });
    }
    files
}

/// Writes all generated files under `repo_root`, creating parent directories as needed.
pub fn write_all(repo_root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut written = Vec::new();
    for g in generate_all() {
        let full = repo_root.join(g.rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
        }
        fs::write(&full, g.contents.as_bytes())
            .map_err(|e| format!("failed to write {}: {e}", full.display()))?;
        written.push(full);
    }
    Ok(written)
}

/// Checks that every generated file under `repo_root` matches `spec.rs` byte-for-byte.
/// Returns a list of drifted relative paths (empty when in sync).
pub fn check_drift(repo_root: &Path) -> Vec<String> {
    let mut drifted = Vec::new();
    for g in generate_all() {
        let full = repo_root.join(g.rel_path);
        match fs::read_to_string(&full) {
            Ok(existing) if existing == g.contents => {}
            _ => drifted.push(g.rel_path.to_string()),
        }
    }
    drifted
}
