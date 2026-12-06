//! `Tape v5 -> WASM-SIMD128` Runtime Partial-Evaluation Micro-JIT
//! (`docs/plans/universal-tape-isa.md` Phase 6; Futamura 1971).
//!
//! Compact `#![no_std]` (`<= 8 KiB` code) binary emitter compiling certified Tape ISA v5 streams
//! directly into spec-compliant WebAssembly 1.0 + Fixed-Width SIMD (`simd128`) modules:
//! - Partial-evaluates live world/spell constants directly into `v128.const` immediates (zero
//!   runtime opcode switch, zero constant-pool indirection, native V8 Liftoff / Cranelift regalloc).
//! - Emits strictly deterministic IEEE-754 SIMD128 ops on `@deterministic` Tapes (zero
//!   `relaxed-simd` opcodes `0xFD 0x100..`).
//! - Exports `memory` and `eval_batch(px_ptr: i32, py_ptr: i32, pz_ptr: i32, out_ptr: i32, count: i32)`
//!   processing `4` points per iteration over SoA `f32` buffers.

use alloc::vec::Vec;
use wrela_isa::encode::decode_f12_from_word;
use wrela_isa::spec::v5;

/// Errors returned by the `Tape v5 -> WASM-SIMD128` Micro-JIT emitter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmJitError {
    /// Program contains an opcode outside the fast-path SIMD128 JIT subset (caller falls back to
    /// `simd_chunk` predicated VM).
    UnsupportedOpcode(u32),
    /// Output or register index exceeds the 32-register Micro-JIT bound.
    RegOutOfRange(u32),
    /// Tape program is empty or exceeds `MAX_JIT_EMIT_OPS`.
    InvalidLength,
}

/// Hard cap keeping emitted WASM modules compact and Liftoff compile times `<= 1.0 ms`.
pub const MAX_JIT_EMIT_OPS: usize = 512;

// WASM section IDs and value types.
const SEC_TYPE: u8 = 1;
const SEC_FUNCTION: u8 = 3;
const SEC_MEMORY: u8 = 5;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;

const VAL_I32: u8 = 0x7F;
const VAL_V128: u8 = 0x7B;

// Core WASM control / local / i32 / f32 opcodes.
const OP_BLOCK: u8 = 0x02;
const OP_LOOP: u8 = 0x03;
const OP_END: u8 = 0x0B;
const OP_BR: u8 = 0x0C;
const OP_BR_IF: u8 = 0x0D;
const OP_CALL: u8 = 0x10;
const OP_LOCAL_GET: u8 = 0x20;
const OP_LOCAL_SET: u8 = 0x21;
const OP_F32_LOAD: u8 = 0x2A;
const OP_F32_STORE: u8 = 0x38;
const OP_I32_CONST: u8 = 0x41;
const OP_I32_GE_U: u8 = 0x4F;
const OP_I32_ADD: u8 = 0x6A;
const OP_I32_AND: u8 = 0x71;
const OP_I32_SHL: u8 = 0x74;
const OP_SIMD_PREFIX: u8 = 0xFD;

// Fixed-width WASM-SIMD128 sub-opcodes (strictly deterministic IEEE-754, ZERO relaxed-simd).
const SIMD_V128_LOAD: u32 = 0x00;
const SIMD_V128_STORE: u32 = 0x0B;
const SIMD_V128_CONST: u32 = 0x0C;
const SIMD_F32X4_SPLAT: u32 = 0x13;
const SIMD_F32X4_EXTRACT_LANE: u32 = 0x1F;
const SIMD_F32X4_LT: u32 = 0x43;
const SIMD_F32X4_GT: u32 = 0x44;
const SIMD_F32X4_GE: u32 = 0x46;
const SIMD_V128_BITSELECT: u32 = 0x52;
const SIMD_F32X4_FLOOR: u32 = 0x68; // WASM SIMD spec: 0x67=ceil, 0x68=floor, 0x69=trunc, 0x6A=nearest
const SIMD_F32X4_ABS: u32 = 0xE0;
const SIMD_F32X4_NEG: u32 = 0xE1;
const SIMD_F32X4_SQRT: u32 = 0xE3;
const SIMD_F32X4_ADD: u32 = 0xE4;
const SIMD_F32X4_SUB: u32 = 0xE5;
const SIMD_F32X4_MUL: u32 = 0xE6;
const SIMD_F32X4_DIV: u32 = 0xE7;
const SIMD_F32X4_MIN: u32 = 0xE8;
const SIMD_F32X4_MAX: u32 = 0xE9;

fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_sleb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn emit_local_get(body: &mut Vec<u8>, idx: u32) {
    body.push(OP_LOCAL_GET);
    push_uleb(body, idx);
}

fn emit_local_set(body: &mut Vec<u8>, idx: u32) {
    body.push(OP_LOCAL_SET);
    push_uleb(body, idx);
}

fn emit_simd(body: &mut Vec<u8>, op: u32) {
    body.push(OP_SIMD_PREFIX);
    push_uleb(body, op);
}

fn emit_v128_splat_f32(body: &mut Vec<u8>, val: f32) {
    emit_simd(body, SIMD_V128_CONST);
    let b = val.to_bits().to_le_bytes();
    for _ in 0..4 {
        body.extend_from_slice(&b);
    }
}

fn emit_v128_load(body: &mut Vec<u8>, base_param: u32, byte_off_local: u32) {
    emit_local_get(body, base_param);
    emit_local_get(body, byte_off_local);
    body.push(OP_I32_ADD);
    emit_simd(body, SIMD_V128_LOAD);
    push_uleb(body, 2); // align = 4 bytes
    push_uleb(body, 0); // offset = 0
}

fn decode_imm_f32(word: u32, consts: &[f32]) -> f32 {
    if (word >> 31) != 0 {
        let idx = ((word >> 19) & 0xFFF) as usize;
        consts.get(idx).copied().unwrap_or(0.0)
    } else {
        decode_f12_from_word(word)
    }
}

fn read_uleb(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let mut val = 0u32;
    let mut shift = 0u32;
    while *pos < bytes.len() && shift < 35 {
        let b = bytes[*pos];
        *pos += 1;
        val |= ((b & 0x7F) as u32) << shift;
        if (b & 0x80) == 0 {
            return Some(val);
        }
        shift += 7;
    }
    None
}

fn skip_sleb(bytes: &[u8], pos: &mut usize) -> Option<()> {
    let mut n = 0;
    while *pos < bytes.len() && n < 5 {
        let b = bytes[*pos];
        *pos += 1;
        n += 1;
        if (b & 0x80) == 0 {
            return Some(());
        }
    }
    None
}

/// Properly decodes the WebAssembly binary Code section (skipping `v128.const` 16-byte immediates
/// and LEB128 operands so arbitrary float bit-patterns can never false-positive or false-negative)
/// and returns `true` iff any `relaxed-simd` opcode (`0xFD 0x100..=0x114`) appears.
pub fn contains_relaxed_simd(wasm: &[u8]) -> bool {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\0\0\0" {
        return false;
    }
    let mut pos = 8usize;
    while pos < wasm.len() {
        let sec_id = wasm[pos];
        pos += 1;
        let Some(sec_len) = read_uleb(wasm, &mut pos) else {
            return false;
        };
        let sec_end = pos.saturating_add(sec_len as usize).min(wasm.len());
        if sec_id == SEC_CODE {
            let mut p = pos;
            let Some(fn_count) = read_uleb(wasm, &mut p) else {
                return false;
            };
            for _ in 0..fn_count {
                let Some(body_len) = read_uleb(wasm, &mut p) else {
                    return false;
                };
                let body_end = p.saturating_add(body_len as usize).min(sec_end);
                let Some(local_groups) = read_uleb(wasm, &mut p) else {
                    return false;
                };
                for _ in 0..local_groups {
                    if read_uleb(wasm, &mut p).is_none() || p >= body_end {
                        return false;
                    }
                    p += 1; // valtype
                }
                while p < body_end {
                    let op = wasm[p];
                    p += 1;
                    match op {
                        OP_BLOCK | OP_LOOP => {
                            if p < body_end {
                                p += 1; // blocktype
                            }
                        }
                        OP_BR | OP_BR_IF | OP_CALL | OP_LOCAL_GET | OP_LOCAL_SET => {
                            let _ = read_uleb(wasm, &mut p);
                        }
                        OP_F32_LOAD | OP_F32_STORE => {
                            let _ = read_uleb(wasm, &mut p); // align
                            let _ = read_uleb(wasm, &mut p); // offset
                        }
                        OP_I32_CONST => {
                            let _ = skip_sleb(wasm, &mut p);
                        }
                        OP_SIMD_PREFIX => {
                            let Some(sub) = read_uleb(wasm, &mut p) else {
                                return false;
                            };
                            if (0x100..=0x114).contains(&sub) {
                                return true;
                            }
                            match sub {
                                SIMD_V128_LOAD | SIMD_V128_STORE => {
                                    let _ = read_uleb(wasm, &mut p);
                                    let _ = read_uleb(wasm, &mut p);
                                }
                                SIMD_V128_CONST => {
                                    p = p.saturating_add(16).min(body_end);
                                }
                                SIMD_F32X4_EXTRACT_LANE => {
                                    p = p.saturating_add(1).min(body_end);
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
                p = body_end;
            }
        }
        pos = sec_end;
    }
    false
}

/// Emits strict IEEE-754 `if a < b { a } else { b }` matching `eval_v5_u32`'s `V5_MIN`.
fn emit_strict_min(body: &mut Vec<u8>, a: u32, b: u32) {
    emit_local_get(body, a);
    emit_local_get(body, b);
    emit_local_get(body, a);
    emit_local_get(body, b);
    emit_simd(body, SIMD_F32X4_LT);
    emit_simd(body, SIMD_V128_BITSELECT);
}

/// Emits strict IEEE-754 `if a > b { a } else { b }` matching `eval_v5_u32`'s `V5_MAX`.
fn emit_strict_max(body: &mut Vec<u8>, a: u32, b: u32) {
    emit_local_get(body, a);
    emit_local_get(body, b);
    emit_local_get(body, a);
    emit_local_get(body, b);
    emit_simd(body, SIMD_F32X4_GT);
    emit_simd(body, SIMD_V128_BITSELECT);
}

/// Compiles a certified Tape ISA v5 program into a compact, spec-valid WASM-SIMD128 module
/// exporting `memory` and `eval_batch(px_ptr, py_ptr, pz_ptr, out_ptr, count)`.
///
/// Constants are partial-evaluated directly into `v128.const` immediates (zero constant-pool
/// fetches at runtime). Processes 4 points per iteration in the vectorized main loop and safely
/// finishes any `count % 4` remainder via scalar `f32.load`/`f32.store` (zero OOB reads/writes).
pub fn compile_v5_to_wasm_simd128(
    ops: &[u32],
    consts: &[f32],
    out_reg: u8,
    deterministic: bool,
) -> Result<Vec<u8>, WasmJitError> {
    let _ = deterministic; // Always emits strict deterministic IEEE-754 SIMD128.
    if ops.is_empty() || ops.len() > MAX_JIT_EMIT_OPS {
        return Err(WasmJitError::InvalidLength);
    }
    if out_reg >= 32 {
        return Err(WasmJitError::RegOutOfRange(out_reg as u32));
    }

    // Pass 1: validate EVERY operand (`dst`, `a`, `b`, `t`, and multi-reg vec3 spans) and opcode
    // so zero unchecked registers or out-of-range locals can ever be emitted.
    let mut max_reg = out_reg as u32;
    for &w in ops {
        let code = w & 0x7F;
        if code == v5::NOP {
            continue;
        }
        if code == v5::SEG_END {
            break;
        }
        let dst = (w >> 7) & 0x3F;
        let a = (w >> 13) & 0x3F;
        let b = (w >> 19) & 0x3F;
        let t = (w >> 25) & 0x3F;
        if dst >= 32 {
            return Err(WasmJitError::RegOutOfRange(dst));
        }
        max_reg = max_reg.max(dst);

        match code {
            v5::X | v5::Y | v5::Z | v5::CONST => {}
            v5::ADD_C
            | v5::MUL_C
            | v5::BOX_AX
            | v5::COPY
            | v5::NEG
            | v5::ABS
            | v5::SQRT
            | v5::RSQRT
            | v5::FLOOR
            | v5::FRACT
            | v5::CLAMP01
            | v5::HERMITE3
            | v5::FADE5 => {
                if a >= 32 {
                    return Err(WasmJitError::RegOutOfRange(a));
                }
                max_reg = max_reg.max(a);
            }
            v5::LEN3 => {
                if a + 2 >= 32 {
                    return Err(WasmJitError::RegOutOfRange(a + 2));
                }
                max_reg = max_reg.max(a + 2);
            }
            v5::ADD
            | v5::SUB
            | v5::MUL
            | v5::DIV
            | v5::MIN
            | v5::MAX
            | v5::STEP
            | v5::SQ_ADD
            | v5::LEN2
            | v5::SMIN
            | v5::SMAX => {
                if a >= 32 || b >= 32 {
                    return Err(WasmJitError::RegOutOfRange(a.max(b)));
                }
                max_reg = max_reg.max(a).max(b);
            }
            v5::DOT3 => {
                if a + 2 >= 32 || b + 2 >= 32 {
                    return Err(WasmJitError::RegOutOfRange((a + 2).max(b + 2)));
                }
                max_reg = max_reg.max(a + 2).max(b + 2);
            }
            v5::FMA | v5::FMS | v5::SAT_FMA | v5::MIX | v5::SELECT => {
                if a >= 32 || b >= 32 || t >= 32 {
                    return Err(WasmJitError::RegOutOfRange(a.max(b).max(t)));
                }
                max_reg = max_reg.max(a).max(b).max(t);
            }
            _ => return Err(WasmJitError::UnsupportedOpcode(code)),
        }
    }
    let reg_count = max_reg + 1;

    // Function 0: `eval_one(vx: v128, vy: v128, vz: v128) -> v128`
    // Params: 0=vx, 1=vy, 2=vz
    // v128 locals: 3=vtmp0, 4=vtmp1, 5..(5+reg_count)=r[0..reg_count]
    const K_VX: u32 = 0;
    const K_VY: u32 = 1;
    const K_VZ: u32 = 2;
    const K_TMP0: u32 = 3;
    const K_TMP1: u32 = 4;
    const K_REG0: u32 = 5;

    let mut body = Vec::with_capacity(ops.len() * 14 + 32);
    // Local declarations: 1 group: (2 + reg_count) x v128.
    push_uleb(&mut body, 1);
    push_uleb(&mut body, 2 + reg_count);
    body.push(VAL_V128);

    // Unroll certified Tape v5 instructions with partial-evaluated v128.const immediates.
    for &w in ops {
        let code = w & 0x7F;
        if code == v5::NOP {
            continue;
        }
        if code == v5::SEG_END {
            break;
        }
        let dst = K_REG0 + ((w >> 7) & 0x3F);
        let a = K_REG0 + ((w >> 13) & 0x3F);
        let b = K_REG0 + ((w >> 19) & 0x3F);
        let t = K_REG0 + ((w >> 25) & 0x3F);

        match code {
            v5::X => {
                emit_local_get(&mut body, K_VX);
                let c = decode_imm_f32(w, consts);
                if c != 0.0 {
                    emit_v128_splat_f32(&mut body, c);
                    emit_simd(&mut body, SIMD_F32X4_SUB);
                }
                emit_local_set(&mut body, dst);
            }
            v5::Y => {
                emit_local_get(&mut body, K_VY);
                let c = decode_imm_f32(w, consts);
                if c != 0.0 {
                    emit_v128_splat_f32(&mut body, c);
                    emit_simd(&mut body, SIMD_F32X4_SUB);
                }
                emit_local_set(&mut body, dst);
            }
            v5::Z => {
                emit_local_get(&mut body, K_VZ);
                let c = decode_imm_f32(w, consts);
                if c != 0.0 {
                    emit_v128_splat_f32(&mut body, c);
                    emit_simd(&mut body, SIMD_F32X4_SUB);
                }
                emit_local_set(&mut body, dst);
            }
            v5::CONST => {
                emit_v128_splat_f32(&mut body, decode_imm_f32(w, consts));
                emit_local_set(&mut body, dst);
            }
            v5::COPY => {
                emit_local_get(&mut body, a);
                emit_local_set(&mut body, dst);
            }
            v5::NEG => {
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_NEG);
                emit_local_set(&mut body, dst);
            }
            v5::ABS => {
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_ABS);
                emit_local_set(&mut body, dst);
            }
            v5::SQRT => {
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_simd(&mut body, SIMD_F32X4_SQRT);
                emit_local_set(&mut body, dst);
            }
            v5::RSQRT => {
                emit_v128_splat_f32(&mut body, 1.0);
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 1.0e-30);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_simd(&mut body, SIMD_F32X4_SQRT);
                emit_simd(&mut body, SIMD_F32X4_DIV);
                emit_local_set(&mut body, dst);
            }
            v5::FLOOR => {
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_FLOOR);
                emit_local_set(&mut body, dst);
            }
            v5::FRACT => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_FLOOR);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_local_set(&mut body, dst);
            }
            v5::CLAMP01 => {
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_v128_splat_f32(&mut body, 1.0);
                emit_simd(&mut body, SIMD_F32X4_MIN);
                emit_local_set(&mut body, dst);
            }
            v5::HERMITE3 => {
                // u = clamp(a, 0, 1); u * u * (3 - 2*u)
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_v128_splat_f32(&mut body, 1.0);
                emit_simd(&mut body, SIMD_F32X4_MIN);
                emit_local_set(&mut body, K_TMP0);
                emit_local_get(&mut body, K_TMP0);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_v128_splat_f32(&mut body, 3.0);
                emit_v128_splat_f32(&mut body, 2.0);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_set(&mut body, dst);
            }
            v5::FADE5 => {
                // u = clamp(a, 0, 1); u * u * u * (u * (u * 6 - 15) + 10)
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_v128_splat_f32(&mut body, 1.0);
                emit_simd(&mut body, SIMD_F32X4_MIN);
                emit_local_set(&mut body, K_TMP0);
                emit_local_get(&mut body, K_TMP0);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_F32X4_MUL); // u^3
                emit_local_get(&mut body, K_TMP0);
                emit_local_get(&mut body, K_TMP0);
                emit_v128_splat_f32(&mut body, 6.0);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_v128_splat_f32(&mut body, 15.0);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_v128_splat_f32(&mut body, 10.0);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_set(&mut body, dst);
            }
            v5::ADD => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::SUB => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_local_set(&mut body, dst);
            }
            v5::MUL => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_set(&mut body, dst);
            }
            v5::DIV => {
                // Unified safe DIV: |b| < 1e-30 ? 0.0 : a / b
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_ABS);
                emit_v128_splat_f32(&mut body, wrela_isa::DIV_EPS);
                emit_simd(&mut body, SIMD_F32X4_GE);
                emit_local_set(&mut body, K_TMP0); // ok mask

                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_v128_splat_f32(&mut body, 1.0);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_V128_BITSELECT);
                emit_simd(&mut body, SIMD_F32X4_DIV);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_local_get(&mut body, K_TMP0);
                emit_simd(&mut body, SIMD_V128_BITSELECT);
                emit_local_set(&mut body, dst);
            }
            v5::MIN => {
                emit_strict_min(&mut body, a, b);
                emit_local_set(&mut body, dst);
            }
            v5::MAX => {
                emit_strict_max(&mut body, a, b);
                emit_local_set(&mut body, dst);
            }
            v5::STEP => {
                // a < b ? 1.0 : 0.0
                emit_v128_splat_f32(&mut body, 1.0);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_LT);
                emit_simd(&mut body, SIMD_V128_BITSELECT);
                emit_local_set(&mut body, dst);
            }
            v5::ADD_C => {
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, decode_imm_f32(w, consts));
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::MUL_C => {
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, decode_imm_f32(w, consts));
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_set(&mut body, dst);
            }
            v5::BOX_AX => {
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_ABS);
                emit_v128_splat_f32(&mut body, decode_imm_f32(w, consts));
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_local_set(&mut body, dst);
            }
            v5::SQ_ADD => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, b);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::LEN2 => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, b);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_simd(&mut body, SIMD_F32X4_SQRT);
                emit_local_set(&mut body, dst);
            }
            v5::LEN3 => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, a + 1);
                emit_local_get(&mut body, a + 1);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_get(&mut body, a + 2);
                emit_local_get(&mut body, a + 2);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_simd(&mut body, SIMD_F32X4_SQRT);
                emit_local_set(&mut body, dst);
            }
            v5::DOT3 => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, a + 1);
                emit_local_get(&mut body, b + 1);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_get(&mut body, a + 2);
                emit_local_get(&mut body, b + 2);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::FMA => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, t);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::FMS => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, t);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_local_set(&mut body, dst);
            }
            v5::SAT_FMA => {
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_local_get(&mut body, t);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_MAX);
                emit_v128_splat_f32(&mut body, 1.0);
                emit_simd(&mut body, SIMD_F32X4_MIN);
                emit_local_set(&mut body, dst);
            }
            v5::MIX => {
                // a + (b - a) * t
                emit_local_get(&mut body, a);
                emit_local_get(&mut body, b);
                emit_local_get(&mut body, a);
                emit_simd(&mut body, SIMD_F32X4_SUB);
                emit_local_get(&mut body, t);
                emit_simd(&mut body, SIMD_F32X4_MUL);
                emit_simd(&mut body, SIMD_F32X4_ADD);
                emit_local_set(&mut body, dst);
            }
            v5::SELECT => {
                // a > 0.0 ? b : t
                emit_local_get(&mut body, b);
                emit_local_get(&mut body, t);
                emit_local_get(&mut body, a);
                emit_v128_splat_f32(&mut body, 0.0);
                emit_simd(&mut body, SIMD_F32X4_GT);
                emit_simd(&mut body, SIMD_V128_BITSELECT);
                emit_local_set(&mut body, dst);
            }
            v5::SMIN | v5::SMAX => {
                let ci = ((w >> 25) & 0x7F) as usize;
                let k = consts.get(ci).copied().unwrap_or(0.0).abs();
                if k <= 1.0e-8 {
                    if code == v5::SMIN {
                        emit_strict_min(&mut body, a, b);
                    } else {
                        emit_strict_max(&mut body, a, b);
                    }
                    emit_local_set(&mut body, dst);
                } else {
                    // Bit-exact match with `eval_v5::smin_strict`:
                    // `h = max(k - |a - b|, 0.0) * (1.0 / k)`, `corr = (0.25 * k) * (h * h)`
                    emit_v128_splat_f32(&mut body, k);
                    emit_local_get(&mut body, a);
                    emit_local_get(&mut body, b);
                    emit_simd(&mut body, SIMD_F32X4_SUB);
                    emit_simd(&mut body, SIMD_F32X4_ABS);
                    emit_simd(&mut body, SIMD_F32X4_SUB);
                    emit_v128_splat_f32(&mut body, 0.0);
                    emit_simd(&mut body, SIMD_F32X4_MAX);
                    emit_v128_splat_f32(&mut body, 1.0 / k);
                    emit_simd(&mut body, SIMD_F32X4_MUL);
                    emit_local_set(&mut body, K_TMP0);

                    emit_v128_splat_f32(&mut body, 0.25 * k);
                    emit_local_get(&mut body, K_TMP0);
                    emit_local_get(&mut body, K_TMP0);
                    emit_simd(&mut body, SIMD_F32X4_MUL);
                    emit_simd(&mut body, SIMD_F32X4_MUL);
                    emit_local_set(&mut body, K_TMP1);

                    if code == v5::SMIN {
                        emit_strict_min(&mut body, a, b);
                        emit_local_get(&mut body, K_TMP1);
                        emit_simd(&mut body, SIMD_F32X4_SUB);
                    } else {
                        emit_strict_max(&mut body, a, b);
                        emit_local_get(&mut body, K_TMP1);
                        emit_simd(&mut body, SIMD_F32X4_ADD);
                    }
                    emit_local_set(&mut body, dst);
                }
            }
            _ => return Err(WasmJitError::UnsupportedOpcode(code)),
        }
    }
    emit_local_get(&mut body, K_REG0 + out_reg as u32);
    body.push(OP_END); // end func 0 (`eval_one`)

    // Function 1: `eval_batch(px_ptr, py_ptr, pz_ptr, out_ptr, count)`
    // Params: 0=px, 1=py, 2=pz, 3=out, 4=count
    // i32 locals: 5=idx, 6=byte_off, 7=vec_end
    const P_PX: u32 = 0;
    const P_PY: u32 = 1;
    const P_PZ: u32 = 2;
    const P_OUT: u32 = 3;
    const P_COUNT: u32 = 4;
    const L_IDX: u32 = 5;
    const L_OFF: u32 = 6;
    const L_VEC_END: u32 = 7;

    let mut batch = Vec::with_capacity(160);
    push_uleb(&mut batch, 1);
    push_uleb(&mut batch, 3);
    batch.push(VAL_I32);

    // vec_end = count & !3
    emit_local_get(&mut batch, P_COUNT);
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, -4);
    batch.push(OP_I32_AND);
    emit_local_set(&mut batch, L_VEC_END);

    // idx = 0
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, 0);
    emit_local_set(&mut batch, L_IDX);

    // Vectorized 4-wide loop: while idx < vec_end
    batch.push(OP_BLOCK);
    batch.push(0x40);
    batch.push(OP_LOOP);
    batch.push(0x40);

    emit_local_get(&mut batch, L_IDX);
    emit_local_get(&mut batch, L_VEC_END);
    batch.push(OP_I32_GE_U);
    batch.push(OP_BR_IF);
    push_uleb(&mut batch, 1);

    emit_local_get(&mut batch, L_IDX);
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, 2);
    batch.push(OP_I32_SHL);
    emit_local_set(&mut batch, L_OFF);

    // out[idx..idx+4] = eval_one(v128.load(px), v128.load(py), v128.load(pz))
    emit_local_get(&mut batch, P_OUT);
    emit_local_get(&mut batch, L_OFF);
    batch.push(OP_I32_ADD);
    emit_v128_load(&mut batch, P_PX, L_OFF);
    emit_v128_load(&mut batch, P_PY, L_OFF);
    emit_v128_load(&mut batch, P_PZ, L_OFF);
    batch.push(OP_CALL);
    push_uleb(&mut batch, 0);
    emit_simd(&mut batch, SIMD_V128_STORE);
    push_uleb(&mut batch, 2);
    push_uleb(&mut batch, 0);

    emit_local_get(&mut batch, L_IDX);
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, 4);
    batch.push(OP_I32_ADD);
    emit_local_set(&mut batch, L_IDX);
    batch.push(OP_BR);
    push_uleb(&mut batch, 0);
    batch.push(OP_END); // end loop
    batch.push(OP_END); // end block

    // Safe scalar tail loop for remaining `count & 3` points (zero OOB read/write!).
    batch.push(OP_BLOCK);
    batch.push(0x40);
    batch.push(OP_LOOP);
    batch.push(0x40);

    emit_local_get(&mut batch, L_IDX);
    emit_local_get(&mut batch, P_COUNT);
    batch.push(OP_I32_GE_U);
    batch.push(OP_BR_IF);
    push_uleb(&mut batch, 1);

    emit_local_get(&mut batch, L_IDX);
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, 2);
    batch.push(OP_I32_SHL);
    emit_local_set(&mut batch, L_OFF);

    // f32.store(out + byte_off, f32x4.extract_lane 0 (eval_one(splat(px[idx]), splat(py[idx]), splat(pz[idx]))))
    emit_local_get(&mut batch, P_OUT);
    emit_local_get(&mut batch, L_OFF);
    batch.push(OP_I32_ADD);
    for base in [P_PX, P_PY, P_PZ] {
        emit_local_get(&mut batch, base);
        emit_local_get(&mut batch, L_OFF);
        batch.push(OP_I32_ADD);
        batch.push(OP_F32_LOAD);
        push_uleb(&mut batch, 2);
        push_uleb(&mut batch, 0);
        emit_simd(&mut batch, SIMD_F32X4_SPLAT);
    }
    batch.push(OP_CALL);
    push_uleb(&mut batch, 0);
    emit_simd(&mut batch, SIMD_F32X4_EXTRACT_LANE);
    batch.push(0); // lane 0
    batch.push(OP_F32_STORE);
    push_uleb(&mut batch, 2);
    push_uleb(&mut batch, 0);

    emit_local_get(&mut batch, L_IDX);
    batch.push(OP_I32_CONST);
    push_sleb(&mut batch, 1);
    batch.push(OP_I32_ADD);
    emit_local_set(&mut batch, L_IDX);
    batch.push(OP_BR);
    push_uleb(&mut batch, 0);
    batch.push(OP_END); // end tail loop
    batch.push(OP_END); // end tail block
    batch.push(OP_END); // end func 1 (`eval_batch`)

    // Assemble complete WebAssembly binary.
    let mut wasm = Vec::with_capacity(body.len() + batch.len() + 128);
    wasm.extend_from_slice(b"\0asm\x01\0\0\0");

    // Type section:
    // type 0: (v128, v128, v128) -> (v128)
    // type 1: (i32, i32, i32, i32, i32) -> ()
    let type_sec = [
        2,
        0x60, 3, VAL_V128, VAL_V128, VAL_V128, 1, VAL_V128,
        0x60, 5, VAL_I32, VAL_I32, VAL_I32, VAL_I32, VAL_I32, 0,
    ];
    push_section(&mut wasm, SEC_TYPE, &type_sec);

    // Function section: func 0 -> type 0, func 1 -> type 1.
    push_section(&mut wasm, SEC_FUNCTION, &[2, 0, 1]);

    // Memory section: 1 memory, min 4 pages (256 KiB).
    push_section(&mut wasm, SEC_MEMORY, &[1, 0x00, 4]);

    // Export section: "memory" (mem 0), "eval_batch" (func 1).
    let mut exp_sec = Vec::with_capacity(32);
    exp_sec.push(2);
    exp_sec.push(6);
    exp_sec.extend_from_slice(b"memory");
    exp_sec.push(0x02);
    exp_sec.push(0);
    exp_sec.push(10);
    exp_sec.extend_from_slice(b"eval_batch");
    exp_sec.push(0x00);
    exp_sec.push(1);
    push_section(&mut wasm, SEC_EXPORT, &exp_sec);

    // Code section: 2 function bodies.
    let mut code_sec = Vec::with_capacity(body.len() + batch.len() + 16);
    push_uleb(&mut code_sec, 2);
    push_uleb(&mut code_sec, body.len() as u32);
    code_sec.extend_from_slice(&body);
    push_uleb(&mut code_sec, batch.len() as u32);
    code_sec.extend_from_slice(&batch);
    push_section(&mut wasm, SEC_CODE, &code_sec);

    Ok(wasm)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::encode::{pack_i, pack_r, pack_s};
    use wrela_isa::eval_v5::{V5Env, eval_v5_u32};

    #[test]
    fn micro_jit_executes_in_wasmtime_bit_exact_with_eval_v5_and_zero_relaxed_simd() {
        // Rounded box + smooth-union sphere SDF:
        // r0 = X(0), r1 = Y(0), r2 = Z(0)
        // r3 = LEN3(r0..r2), r4 = ADD_C(r3, -0.5)   (sphere r=0.5)
        // r5 = BOX_AX(r0, 0.4), r6 = BOX_AX(r1, 0.4), r7 = MAX(r5, r6)
        // r8 = SMIN(r4, r7, k=0.15)
        let consts = [-0.5f32, 0.4, 0.15];
        let ops = [
            pack_i(v5::X, 0, 0, 0, false),
            pack_i(v5::Y, 1, 0, 0, false),
            pack_i(v5::Z, 2, 0, 0, false),
            pack_r(v5::LEN3, 3, 0, 0, 0),
            pack_i(v5::ADD_C, 4, 3, 0, true),
            pack_i(v5::BOX_AX, 5, 0, 1, true),
            pack_i(v5::BOX_AX, 6, 1, 1, true),
            pack_r(v5::MAX, 7, 5, 6, 0),
            pack_s(v5::SMIN, 8, 4, 7, 2),
        ];

        let wasm = compile_v5_to_wasm_simd128(&ops, &consts, 8, true)
            .expect("Micro-JIT must emit valid WASM-SIMD128");
        assert!(!contains_relaxed_simd(&wasm), "deterministic Tape must emit ZERO relaxed-simd");
        assert!(wasm.len() < 1024, "emitted module should be tiny: {} B", wasm.len());

        // Execute in real Wasmtime Cranelift SIMD128!
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &wasm).expect("valid WASM binary");
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiate");
        let mem = instance.get_memory(&mut store, "memory").expect("memory");
        let eval_batch = instance
            .get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch")
            .expect("eval_batch");

        const N: usize = 4096;
        let px_ptr = 0usize;
        let py_ptr = N * 4;
        let pz_ptr = N * 8;
        let out_ptr = N * 12;

        let mut px = alloc::vec![0.0f32; N];
        let mut py = alloc::vec![0.0f32; N];
        let mut pz = alloc::vec![0.0f32; N];
        for i in 0..N {
            let t = (i as f32) * (1.0 / N as f32);
            px[i] = t * 2.0 - 1.0;
            py[i] = ((i * 7) % 101) as f32 * 0.02 - 1.0;
            pz[i] = ((i * 13) % 89) as f32 * 0.02 - 0.88;
        }
        let data = mem.data_mut(&mut store);
        for i in 0..N {
            data[px_ptr + i * 4..px_ptr + (i + 1) * 4].copy_from_slice(&px[i].to_le_bytes());
            data[py_ptr + i * 4..py_ptr + (i + 1) * 4].copy_from_slice(&py[i].to_le_bytes());
            data[pz_ptr + i * 4..pz_ptr + (i + 1) * 4].copy_from_slice(&pz[i].to_le_bytes());
        }

        eval_batch
            .call(&mut store, (px_ptr as i32, py_ptr as i32, pz_ptr as i32, out_ptr as i32, N as i32))
            .expect("eval_batch execution");

        let data = mem.data(&store);
        for i in 0..N {
            let got = f32::from_le_bytes([
                data[out_ptr + i * 4],
                data[out_ptr + i * 4 + 1],
                data[out_ptr + i * 4 + 2],
                data[out_ptr + i * 4 + 3],
            ]);
            let env = V5Env { p: [px[i], py[i], pz[i]], ..V5Env::default() };
            let expected = f32::from_bits(eval_v5_u32(&ops, &consts, &env, 8));
            assert_eq!(
                got.to_bits(),
                expected.to_bits(),
                "bit mismatch at i={i}: jit={got} ({:#010x}) ref={expected} ({:#010x})",
                got.to_bits(),
                expected.to_bits(),
            );
        }
    }

    #[test]
    fn micro_jit_floor_fract_tail_safety_and_operand_reg_checks() {
        // 1. FLOOR & FRACT bit-exact check (catches 0x6A nearest vs 0x68 floor!).
        let ops = [
            pack_i(v5::X, 0, 0, 0, false),
            pack_r(v5::FLOOR, 1, 0, 0, 0),
            pack_r(v5::FRACT, 2, 0, 0, 0),
            pack_r(v5::ADD, 3, 1, 2, 0),
            pack_i(v5::MUL_C, 4, 1, 0, true), // floor(x) * 10.0 + fract(x)
            pack_r(v5::ADD, 5, 4, 2, 0),
        ];
        let consts = [10.0f32];
        let wasm = compile_v5_to_wasm_simd128(&ops, &consts, 5, true).unwrap();
        assert!(!contains_relaxed_simd(&wasm));

        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &wasm).unwrap();
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
        let mem = instance.get_memory(&mut store, "memory").unwrap();
        let eval_batch = instance
            .get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch")
            .unwrap();

        // Values near .6, .7, -.2, -.8 where `nearest` != `floor`!
        let xs = [0.7f32, -0.2, 1.9, -1.3, 2.5, -2.5, 0.0, 3.8, -0.99, 4.6, -4.1, 7.7, -0.51];
        // Test every non-multiple-of-4 length including 0, 1, 2, 3, 5, 7, 13 with canary guard!
        for count in [0usize, 1, 2, 3, 4, 5, 7, 13] {
            let px_ptr = 64usize;
            let py_ptr = 256usize;
            let pz_ptr = 512usize;
            let out_ptr = 768usize;
            let canary = 0xA5A5_A5A5u32;
            let data = mem.data_mut(&mut store);
            data[out_ptr..out_ptr + 64].fill(0xA5);
            for i in 0..count {
                data[px_ptr + i * 4..px_ptr + (i + 1) * 4].copy_from_slice(&xs[i].to_le_bytes());
                data[py_ptr + i * 4..py_ptr + (i + 1) * 4].copy_from_slice(&0.0f32.to_le_bytes());
                data[pz_ptr + i * 4..pz_ptr + (i + 1) * 4].copy_from_slice(&0.0f32.to_le_bytes());
            }
            eval_batch
                .call(&mut store, (px_ptr as i32, py_ptr as i32, pz_ptr as i32, out_ptr as i32, count as i32))
                .unwrap();
            let data = mem.data(&store);
            for i in 0..count {
                let got = f32::from_le_bytes([
                    data[out_ptr + i * 4],
                    data[out_ptr + i * 4 + 1],
                    data[out_ptr + i * 4 + 2],
                    data[out_ptr + i * 4 + 3],
                ]);
                let env = V5Env { p: [xs[i], 0.0, 0.0], ..V5Env::default() };
                let expected = f32::from_bits(eval_v5_u32(&ops, &consts, &env, 5));
                assert_eq!(got.to_bits(), expected.to_bits(), "count={count} i={i}: got={got} expected={expected}");
            }
            // Canary immediately past `out[count]` MUST remain untouched!
            let guard_off = out_ptr + count * 4;
            let guard = u32::from_le_bytes([
                data[guard_off],
                data[guard_off + 1],
                data[guard_off + 2],
                data[guard_off + 3],
            ]);
            assert_eq!(guard, canary, "OOB tail overwrite at count={count}!");
        }

        // 2. High `b` / `t` register indices (>= 32) MUST be rejected with RegOutOfRange!
        let bad_b = [pack_r(v5::ADD, 0, 1, 35, 0)];
        assert_eq!(compile_v5_to_wasm_simd128(&bad_b, &[], 0, true), Err(WasmJitError::RegOutOfRange(35)));
        let bad_t = [pack_r(v5::FMA, 0, 1, 2, 40)];
        assert_eq!(compile_v5_to_wasm_simd128(&bad_t, &[], 0, true), Err(WasmJitError::RegOutOfRange(40)));

        // 3. `v128.const` containing bytes `0xFD 0x80 0x02` (relaxed-simd byte pattern inside float!)
        // must NOT trigger false positive in `contains_relaxed_simd`.
        let tricky = f32::from_le_bytes([0xFD, 0x80, 0x02, 0x3F]);
        let const_prog = [pack_i(v5::CONST, 0, 0, 0, true)];
        let wasm_tricky = compile_v5_to_wasm_simd128(&const_prog, &[tricky], 0, true).unwrap();
        assert!(!contains_relaxed_simd(&wasm_tricky), "v128.const payload must not false-positive");
    }

    #[test]
    fn micro_jit_and_chunked_simd_beat_scalar_by_over_1_5x_and_modal16_under_10us() {
        extern crate std;
        use crate::simd_chunk::{
            ChunkProfile, eval_batch_chunked, eval_batch_scalar_ref, eval_modal16_quantum_64,
        };
        use std::time::Instant;
        use wrela_isa::math::phys::Modal16Bank;

        let consts = [-0.5f32, 0.4, 0.15, 0.25, 1.25];
        let ops = [
            pack_i(v5::X, 0, 0, 0, false),
            pack_i(v5::Y, 1, 0, 0, false),
            pack_i(v5::Z, 2, 0, 0, false),
            pack_r(v5::LEN3, 3, 0, 0, 0),
            pack_i(v5::ADD_C, 4, 3, 0, true),
            pack_i(v5::BOX_AX, 5, 0, 1, true),
            pack_i(v5::BOX_AX, 6, 1, 1, true),
            pack_i(v5::BOX_AX, 7, 2, 1, true),
            pack_r(v5::MAX, 8, 5, 6, 0),
            pack_r(v5::MAX, 9, 8, 7, 0),
            pack_s(v5::SMIN, 10, 4, 9, 2),
            pack_r(v5::LEN2, 11, 0, 2, 0),
            pack_i(v5::ADD_C, 12, 11, 3, true),
            pack_s(v5::SMIN, 13, 10, 12, 2),
            pack_i(v5::MUL_C, 14, 13, 4, true),
        ];

        const N: usize = 4096;
        const ITERS: usize = 64;
        let px: alloc::vec::Vec<f32> = (0..N).map(|i| (i as f32) * 0.001 - 2.0).collect();
        let py: alloc::vec::Vec<f32> = (0..N).map(|i| ((i * 5) % 97) as f32 * 0.02 - 1.0).collect();
        let pz: alloc::vec::Vec<f32> = (0..N).map(|i| ((i * 11) % 83) as f32 * 0.02 - 0.8).collect();
        let mut out = alloc::vec![0.0f32; N];

        // 1. Scalar Tape v5 reference baseline.
        let t0 = Instant::now();
        for _ in 0..ITERS {
            eval_batch_scalar_ref(&ops, &consts, &px, &py, &pz, &mut out, 14);
        }
        let scalar_ns = t0.elapsed().as_nanos() as f64 / (ITERS * N) as f64;

        // 2. Predicated chunked SIMD VM (`Reg16` on ARM64 / `Reg8` on x86-64).
        let t1 = Instant::now();
        for _ in 0..ITERS {
            eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out, 14, ChunkProfile::native());
        }
        let chunk_ns = t1.elapsed().as_nanos() as f64 / (ITERS * N) as f64;

        // 3. `Tape v5 -> WASM-SIMD128` partial-evaluation Micro-JIT (executed in Wasmtime).
        let wasm = compile_v5_to_wasm_simd128(&ops, &consts, 14, true).unwrap();
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &wasm).unwrap();
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
        let mem = instance.get_memory(&mut store, "memory").unwrap();
        let eval_batch = instance
            .get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch")
            .unwrap();
        let data = mem.data_mut(&mut store);
        for i in 0..N {
            data[i * 4..(i + 1) * 4].copy_from_slice(&px[i].to_le_bytes());
            data[N * 4 + i * 4..N * 4 + (i + 1) * 4].copy_from_slice(&py[i].to_le_bytes());
            data[N * 8 + i * 4..N * 8 + (i + 1) * 4].copy_from_slice(&pz[i].to_le_bytes());
        }
        let t2 = Instant::now();
        for _ in 0..ITERS {
            eval_batch
                .call(&mut store, (0, (N * 4) as i32, (N * 8) as i32, (N * 12) as i32, N as i32))
                .unwrap();
        }
        let jit_ns = t2.elapsed().as_nanos() as f64 / (ITERS * N) as f64;

        // 4. 64-mode symplectic Modal16 audio quantum (128 samples).
        let mut banks = core::array::from_fn(|bi| {
            let freqs = core::array::from_fn(|m| 220.0 + (bi * 16 + m) as f32 * 35.0);
            Modal16Bank::new(freqs, [0.9999; 16], [1.0 / 64.0; 16], 48_000.0)
        });
        let mut exc = [0.0f32; 128];
        exc[0] = 1.0;
        let mut qout = [0.0f32; 128];
        let t3 = Instant::now();
        for _ in 0..2000 {
            eval_modal16_quantum_64(&mut banks, &exc, &mut qout);
        }
        let modal_us = t3.elapsed().as_nanos() as f64 / (2000.0 * 1000.0);

        std::eprintln!(
            "Phase 6 bench (4096 pts): scalar={scalar_ns:.2} ns/pt, chunk_simd={chunk_ns:.2} ns/pt ({:.1}x), wasm_jit={jit_ns:.2} ns/pt ({:.1}x), modal64_quantum={modal_us:.2} us",
            scalar_ns / chunk_ns.max(1e-6),
            scalar_ns / jit_ns.max(1e-6),
        );
        assert!(scalar_ns / chunk_ns >= 1.5, "chunked SIMD speedup too low: {scalar_ns}/{chunk_ns}");
        assert!(scalar_ns / jit_ns >= 1.5, "WASM Micro-JIT speedup too low: {scalar_ns}/{jit_ns}");
        assert!(modal_us < 10.0, "Modal64 128-sample quantum exceeded 10 us: {modal_us:.2} us");
    }
}
