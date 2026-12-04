//! Offline WGSL validation via external CLI binaries: `naga` (Firefox/wgpu validator) and `tint`
//! (Chrome/Edge/Dawn validator, when installed). Keeps zero extra validator crates in `wrela`
//! while validating every emitted WGSL module offline in `cargo test` and `tools/w check`.
//!
//! Each shader is checked once per tool: passing modules leave a hash-named marker in
//! `WRELA_SHADER_CHECKS` (or the system temporary directory).

use sha2::{Digest, Sha256};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

/// Which external offline WGSL validator to run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    /// `naga` CLI (`naga-cli`, Firefox/wgpu validator).
    Naga,
    /// `tint` CLI (Chrome/Edge/Dawn validator, when installed).
    Tint,
}

impl Tool {
    pub fn target(self) -> wrela_abi::Target {
        wrela_abi::Target::WebGpu
    }

    /// All validators applicable to `name` if it is a `.wgsl` file.
    pub fn for_file(name: &str) -> Option<Tool> {
        let (_, ext) = name.rsplit_once('.')?;
        if ext == crate::extension(wrela_abi::Target::WebGpu) { Some(Tool::Naga) } else { None }
    }

    pub fn tag(self) -> &'static str {
        match self {
            Tool::Naga => "naga",
            Tool::Tint => "tint",
        }
    }

    /// Whether this machine has the tool on PATH (checked once per process).
    pub fn available(self) -> bool {
        static NAGA: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        static TINT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let (cell, probe): (_, fn() -> std::io::Result<std::process::Output>) = match self {
            Tool::Naga => (&NAGA, || Command::new("naga").arg("--version").output()),
            Tool::Tint => (&TINT, || Command::new("tint").arg("--help").output()),
        };
        *cell.get_or_init(|| probe().is_ok_and(|o| o.status.success()))
    }
}

fn cache_dir() -> PathBuf {
    std::env::var_os("WRELA_SHADER_CHECKS")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("wrela-shader-checks"))
}

/// Validates WGSL `bytes` with `tool`: `Ok(true)` passed, `Ok(false)` tool not installed, `Err`
/// validator diagnostic.
pub fn check(tool: Tool, bytes: &[u8]) -> Result<bool, String> {
    let mut h = Sha256::new();
    h.update(tool.tag().as_bytes());
    h.update(b":");
    h.update(bytes);
    let hex: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
    let dir = cache_dir();
    let mark = dir.join(format!("{hex}.ok"));
    if mark.exists() {
        return Ok(true);
    }
    if !tool.available() {
        return Ok(false);
    }
    let _ = std::fs::create_dir_all(&dir);
    static CALLS: AtomicU64 = AtomicU64::new(0);
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let file = dir.join(format!("{hex}-{}-{call}.wgsl", std::process::id()));
    let write_bytes = match tool {
        Tool::Naga => {
            let text = String::from_utf8_lossy(bytes);
            crate::wgsl::strip_naga30_subgroups_enable(&text).into_owned().into_bytes()
        }
        Tool::Tint => bytes.to_vec(),
    };
    std::fs::write(&file, &write_bytes).map_err(|e| format!("{}: {e}", file.display()))?;
    let out = match tool {
        Tool::Naga => Command::new("naga").arg(&file).output(),
        Tool::Tint => Command::new("tint").args(["--validate"]).arg(&file).output(),
    };
    let _ = std::fs::remove_file(&file);
    let out = out.map_err(|e| format!("running {tool:?}: {e}"))?;
    if !out.status.success() {
        let mut said = String::from_utf8_lossy(&out.stderr).into_owned();
        said.push_str(&String::from_utf8_lossy(&out.stdout));
        return Err(said);
    }
    let _ = std::fs::write(&mark, b"");
    Ok(true)
}

/// Validates every `.wgsl` file among `files` with every installed WGSL validator (`naga`, `tint`).
pub fn check_all<'a>(files: impl IntoIterator<Item = (&'a str, &'a [u8])>) -> Result<(), String> {
    for (name, bytes) in files {
        if Tool::for_file(name).is_some() {
            for tool in [Tool::Naga, Tool::Tint] {
                check(tool, bytes).map_err(|e| format!("{name} fails {tool:?}:\n{e}"))?;
            }
        }
    }
    Ok(())
}
