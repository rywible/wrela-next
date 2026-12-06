//! Canonical Single-Source Tape ISA v5 Specification, Binary Codecs, Static Certifier,
//! Unified Float Semantics, and Deterministic Multi-Target Code Generators (`docs/plans/universal-tape-isa.md`).
//!
//! Designed as `#![no_std]` (with optional `std` feature for code generation and file I/O)
//! so `wrela-tape-jit` (compiled to `wasm32`), `wrela-ir`, `wrela-cli`, `lib/std/tape_isa.wrela`,
//! `lib/engine/`, and `theory/Theory/TapeISA/` all derive from one authoritative table in `spec.rs`.

#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

pub mod certify;
pub mod encode;
pub mod eval_v5;
pub mod generated_tables;
pub mod gpu_ring;
pub mod math;
pub mod mdt;
pub mod phase;
#[cfg(feature = "std")]
#[path = "gen/mod.rs"]
pub mod codegen;
pub mod semantics;
pub mod spec;
pub mod wreel;

pub use encode::{
    decode_f12, decode_f12_from_word, decode_f12_v5, decode_v5_word, encode_f12, encode_f12_v5,
    f16_bits_from_f32, f32_from_f16_bits, is_valid_f12_bits, pack_c, pack_e, pack_i, pack_m,
    pack_p, pack_quads, pack_r, pack_s, pack_v3_w0, DecodedV5,
};
pub use semantics::{
    DIV_EPS, tape_atan2_width, tape_div, tape_max_strict, tape_min_strict, tape_norm3_width,
};
pub use spec::{
    AccuracyClass, AlgebraMask, CapBits, ExtSpec, Format, InstSpec, OpArity, Ring, SemAst,
    EXT_SPECS, V5_SPECS, compact_to_v3_op, v3_to_compact_op,
};
