//! WASM CPU Microarchitectural Performance Model (`wrela-sim --cpu`, Phase 2 & Phase 6).
//!
//! Models `Tape -> WASM` Micro-JIT vs `Reg8` (x86-64, 16 XMM) / `Reg16` (ARM64, 32 NEON) chunked
//! SIMD VM vs scalar WASM on Apple Silicon ARM64 (`m4_air`) and x86-64 (`pop-os`).

use serde::{Deserialize, Serialize};

/// Target host CPU ISA profile for WASM execution modeling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CpuTarget {
    Arm64AppleSilicon,
    X86_64PopOs,
}

impl CpuTarget {
    pub const fn simd_regs(self) -> u32 {
        match self {
            Self::Arm64AppleSilicon => 32, // 32 NEON 128-bit registers
            Self::X86_64PopOs => 16,       // 16 XMM 128-bit registers
        }
    }

    pub const fn recommended_chunk_width(self) -> u32 {
        match self {
            Self::Arm64AppleSilicon => 16, // Reg16 ([v128; 4])
            Self::X86_64PopOs => 8,        // Reg8 ([v128; 2]) avoiding XMM spills
        }
    }

    pub const fn ghz(self) -> f64 {
        match self {
            Self::Arm64AppleSilicon => 4.2,
            Self::X86_64PopOs => 4.6,
        }
    }
}

/// Execution strategy compared by `wrela-sim --cpu`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WasmExecMode {
    ScalarInterpreter,
    Simd4Interpreter,
    ChunkedSimdVm { chunk_width: u32 },
    TapeWasmMicroJit,
    AutovecRustWasm,
}

/// Predicted per-item latency (nanoseconds) and throughput summary.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CpuWasmEstimate {
    pub target: CpuTarget,
    pub mode: WasmExecMode,
    pub ns_per_item: f64,
    pub total_us: f64,
    pub xmm_spill_factor: f64,
    pub speedup_vs_autovec: f64,
}

/// Estimates WASM execution time across `items` samples of a `tape_ops`-op Tape with `live_regs`.
pub fn estimate_wasm_cpu(
    target: CpuTarget,
    mode: WasmExecMode,
    items: usize,
    tape_ops: usize,
    live_regs: u32,
) -> CpuWasmEstimate {
    let base_cycles_per_op = 1.0 / target.ghz(); // ns per cycle
    let autovec_ns_per_item = (tape_ops as f64) * 1.15 * base_cycles_per_op;

    let (cycles_per_item_op, spill) = match mode {
        WasmExecMode::ScalarInterpreter => (4.5, 1.0),
        WasmExecMode::Simd4Interpreter => (1.35, 1.0),
        WasmExecMode::ChunkedSimdVm { chunk_width } => {
            let v128_per_reg = chunk_width.div_ceil(4).max(1);
            let live_v128 = live_regs.min(8) * v128_per_reg;
            let spill = if live_v128 <= target.simd_regs() {
                1.0
            } else {
                1.0 + 0.45 * ((live_v128 - target.simd_regs()) as f64 / target.simd_regs() as f64)
            };
            // Dispatch amortized over `chunk_width` lanes!
            let dispatch_amort = 2.4 / (chunk_width.max(4) as f64);
            let alu = 0.28 * spill;
            (alu + dispatch_amort, spill)
        }
        WasmExecMode::TapeWasmMicroJit => {
            // Native Liftoff/Cranelift register allocation, zero interpreter dispatch, constants folded!
            let spill = if live_regs <= target.simd_regs() { 1.0 } else { 1.15 };
            (0.32 * spill, spill)
        }
        WasmExecMode::AutovecRustWasm => (1.15, 1.0),
    };

    let ns_per_item = (tape_ops as f64) * cycles_per_item_op * base_cycles_per_op;
    let total_us = ns_per_item * (items as f64) * 1e-3;
    let speedup_vs_autovec = autovec_ns_per_item / ns_per_item.max(1e-9);

    CpuWasmEstimate {
        target,
        mode,
        ns_per_item,
        total_us,
        xmm_spill_factor: spill,
        speedup_vs_autovec,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn micro_jit_and_tuned_chunked_simd_beat_autovec_over_1_5x() {
        for target in [CpuTarget::Arm64AppleSilicon, CpuTarget::X86_64PopOs] {
            let jit = estimate_wasm_cpu(target, WasmExecMode::TapeWasmMicroJit, 4096, 40, 12);
            let chunk = estimate_wasm_cpu(
                target,
                WasmExecMode::ChunkedSimdVm { chunk_width: target.recommended_chunk_width() },
                4096,
                40,
                8,
            );
            assert!(jit.speedup_vs_autovec >= 1.5, "{target:?} JIT speedup={}", jit.speedup_vs_autovec);
            assert!(chunk.speedup_vs_autovec >= 1.5, "{target:?} chunk speedup={}", chunk.speedup_vs_autovec);
            assert_eq!(chunk.xmm_spill_factor, 1.0);
        }
    }
}
