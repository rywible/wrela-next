//! The GPU back end: a GPU module of the IR ([`wrela_ir`]) written directly as WebGPU Shading
//! Language ([`wgsl`]), with bindings at `@group(0) @binding(b)` matching
//! [`wrela_abi::manifest::Binding`].
//!
//! - Types keep the IR's layout (`wrela_ir::layout`), which matches WGSL's host-shareable layout
//!   rules so a struct member's offset on the GPU equals the offset the CPU writes.
//! - Evaluation order is the IR's: any value that reads memory, calls, has an effect, or is used
//!   more than once is bound to a `let` where the IR defines it.
//! - Every shader the test suite builds goes through external offline WGSL validators
//!   ([`offline`]: `naga` and, when installed, `tint`).

mod analysis;
pub mod build;
pub mod offline;
pub mod wgsl;

use wrela_ir as ir;

type R<T> = Result<T, String>;

/// The run-time checks a shader is written with. [`Checks::CHECKED`] enforces bounds clamping,
/// loop termination bounds, and guarded integer division. [`Checks::UNCHECKED`] is a trusted
/// build's (`wrela build --trusted-shaders`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checks {
    /// Indexes clamped into range, else unchecked.
    pub bounds: bool,
    /// Every loop given a bound the GPU's compiler can see, so it can't assume the loop ends.
    pub loops: bool,
    /// `/` and `%` of integers guarded against 0 and `i32::MIN / -1`.
    pub int_div: bool,
    /// Exact mode (`wrela build --exact`, and every `@strict` pipeline).
    pub exact: bool,
}

impl Checks {
    pub const CHECKED: Checks = Checks { bounds: true, loops: true, int_div: true, exact: false };
    pub const UNCHECKED: Checks =
        Checks { bounds: false, loops: false, int_div: false, exact: false };

    /// No run-time checks written in (exact mode aside).
    pub fn unchecked(self) -> bool {
        !self.bounds && !self.loops && !self.int_div
    }
}

/// A pipeline's emitted WGSL shader bytes and entry point names (in module order).
#[derive(Clone, Debug)]
pub struct Shader {
    pub bytes: Vec<u8>,
    pub entry_points: Vec<String>,
}

/// A shader file's extension on `target`.
pub fn extension(target: wrela_abi::Target) -> &'static str {
    match target {
        wrela_abi::Target::WebGpu => "wgsl",
    }
}

/// Attempts to produce a narrowed `shader-f16` IR variant of `m` for non-exact, non-strict
/// pipelines using [`ir::opt::narrow_f16`]. Returns `Some(narrowed_module)` iff at least one
/// operation was safely narrowed to `f16` (the caller keeps the unnarrowed `f32` module as the
/// WebGPU core fallback).
pub fn narrow_f16_module(m: &ir::Module, checks: Checks) -> Option<ir::Module> {
    if checks.exact || m.strict {
        return None;
    }
    let mut narrowed = m.clone();
    let count = ir::precision_opt::narrow_f16_whole_kernel(
        &mut narrowed,
        ir::precision_opt::OutputContract::DisplayColor,
    );
    if count > 0 { Some(narrowed) } else { None }
}

/// Writes a GPU module for pipeline `p` as WGSL with `checks` written in.
pub fn emit_shader(
    m: &ir::Module,
    p: &mut wrela_abi::manifest::Pipeline,
    target: wrela_abi::Target,
    checks: Checks,
) -> R<Shader> {
    let checks = Checks { exact: checks.exact || m.strict, ..checks };
    let out = match target {
        wrela_abi::Target::WebGpu => {
            p.sizes = None;
            let out = wgsl::write(m, p, checks)?;
            Shader { bytes: out.text.into_bytes(), entry_points: out.entry_points }
        }
    };
    if out.entry_points.len() != m.entry_points.len() {
        return Err("internal: the shader writer lost an entry point".into());
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
