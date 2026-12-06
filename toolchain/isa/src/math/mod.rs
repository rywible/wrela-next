//! Frontier 2026 Custom Mathematical Primitives Suite (`docs/plans/universal-tape-isa.md` §6 & Phase 3).
//!
//! All 10 primitives are `#![no_std]` and wired directly into Tape ISA v5 (`eval_v5.rs`),
//! WASM execution (`wrela-tape-jit`), and GPU VM tiers.

pub mod geo;
pub mod phys;
pub mod spectral;
pub mod stoch;
