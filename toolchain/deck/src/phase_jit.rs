//! 1-Pass `PHASE -> WASM` JIT Compiler (`<= 8 KiB` compiled WASM, `docs/plans/tape-native-architecture.md` §5.2.1).
//!
//! Emits a spec-compliant, non-shared (`shared: false`, Safari-safe) WebAssembly module importing:
//! - `("deck", "memory")`: `1` shared non-shared `WebAssembly.Memory` (zero per-module memories)
//! - `("deck", "sim_cow_line")`: `(i32) -> ()` cold CoW callback invoked ONLY on first write to a `64 B` `SIM` cacheline
//! - `("deck", "sim_mark")`: `() -> i32`, `("deck", "sim_rewind")`: `(i32) -> i32`, `("deck", "sim_hash_lo")`: `() -> i64`
//!
//! Properties:
//! - Folds exact region base offsets (`sim_base`, `scratch_base`, `persist_base`, `data_base`)
//!   directly into WASM `memarg.offset`.
//! - Enforces natural-alignment bitmask sandboxing `(base + off) & (region_mask & !(W - 1))`.
//! - Emits a **4-op inline L1 dirty-cacheline bitmap check** before every `SIM` store (`~0.6–1.5 ns`
//!   hot path, zero call when cacheline bit is already `1`).
//! - Emits structured WASM `block`/`loop`/`if`/`else`/`end`/`br`/`br_if` in `1` linear pass.
//! - Uses trap-free branchless integer `DIV`/`REM` (`b == 0 -> 0`, `MIN / -1 -> MIN`, `MIN % -1 -> 0`)
//!   and `lt/gt + select` for `@exact` float `MIN`/`MAX` (zero `relaxed-simd`).

use alloc::vec::Vec;
use wrela_isa::phase::{
    DecodedPhase, PhaseCapBits, PhaseFnHeader, PhaseFormat, PhaseRegion, PhaseType,
    certify_phase_fn, decode_phase_word, mem_op_info, op, sign_extend_13, sub,
};

use crate::mem_layout::RegionLayout;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseJitError {
    CertFailed,
    UnsupportedOp(u8),
}

// WASM binary section IDs & types.
const SEC_TYPE: u8 = 1;
const SEC_IMPORT: u8 = 2;
const SEC_FUNCTION: u8 = 3;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;

const VAL_I32: u8 = 0x7F;
const VAL_I64: u8 = 0x7E;
const VAL_F32: u8 = 0x7D;
const VAL_F64: u8 = 0x7C;
const VAL_V128: u8 = 0x7B;

// Core WASM opcodes.
const W_UNREACHABLE: u8 = 0x00;
const W_NOP: u8 = 0x01;
const W_BLOCK: u8 = 0x02;
const W_LOOP: u8 = 0x03;
const W_IF: u8 = 0x04;
const W_ELSE: u8 = 0x05;
const W_END: u8 = 0x0B;
const W_BR: u8 = 0x0C;
const W_BR_IF: u8 = 0x0D;
const W_RETURN: u8 = 0x0F;
const W_CALL: u8 = 0x10;
const W_SELECT: u8 = 0x1B;
const W_LOCAL_GET: u8 = 0x20;
const W_LOCAL_SET: u8 = 0x21;
const W_LOCAL_TEE: u8 = 0x22;

const W_I32_LOAD: u8 = 0x28;
const W_I64_LOAD: u8 = 0x29;
const W_F32_LOAD: u8 = 0x2A;
const W_F64_LOAD: u8 = 0x2B;
const W_I32_LOAD8_S: u8 = 0x2C;
const W_I32_LOAD8_U: u8 = 0x2D;
const W_I32_LOAD16_S: u8 = 0x2E;
const W_I32_LOAD16_U: u8 = 0x2F;
const W_I32_STORE: u8 = 0x36;
const W_I64_STORE: u8 = 0x37;
const W_F32_STORE: u8 = 0x38;
const W_F64_STORE: u8 = 0x39;
const W_I32_STORE8: u8 = 0x3A;
const W_I32_STORE16: u8 = 0x3B;

const W_I32_CONST: u8 = 0x41;
const W_I64_CONST: u8 = 0x42;
const W_F32_CONST: u8 = 0x43;
const W_F64_CONST: u8 = 0x44;
const W_I32_EQZ: u8 = 0x45;
const W_I32_EQ: u8 = 0x46;
const W_I32_NE: u8 = 0x47;
const W_I32_LT_S: u8 = 0x48;
const W_I32_LT_U: u8 = 0x49;
const W_I32_GT_S: u8 = 0x4A;
const W_I32_GT_U: u8 = 0x4B;
const W_I32_LE_S: u8 = 0x4C;
const W_I32_LE_U: u8 = 0x4D;
const W_I32_GE_S: u8 = 0x4E;
const W_I32_GE_U: u8 = 0x4F;

const W_I32_CLZ: u8 = 0x67;
const W_I32_CTZ: u8 = 0x68;
const W_I32_POPCNT: u8 = 0x69;
const W_I32_ADD: u8 = 0x6A;
const W_I32_SUB: u8 = 0x6B;
const W_I32_MUL: u8 = 0x6C;
const W_I32_DIV_S: u8 = 0x6D;
const W_I32_DIV_U: u8 = 0x6E;
const W_I32_REM_S: u8 = 0x6F;
const W_I32_REM_U: u8 = 0x70;
const W_I32_AND: u8 = 0x71;
const W_I32_OR: u8 = 0x72;
const W_I32_XOR: u8 = 0x73;
const W_I32_SHL: u8 = 0x74;
const W_I32_SHR_S: u8 = 0x75;
const W_I32_SHR_U: u8 = 0x76;

const W_I64_ADD: u8 = 0x7C;
const W_I64_SUB: u8 = 0x7D;
const W_I64_MUL: u8 = 0x7E;
const W_I64_AND: u8 = 0x83;
const W_I64_OR: u8 = 0x84;
const W_I64_XOR: u8 = 0x85;

const W_F32_EQ: u8 = 0x5B;
const W_F32_NE: u8 = 0x5C;
const W_F32_LT: u8 = 0x5D;
const W_F32_GT: u8 = 0x5E;
const W_F32_LE: u8 = 0x5F;
const W_F32_GE: u8 = 0x60;
const W_F32_ABS: u8 = 0x8B;
const W_F32_NEG: u8 = 0x8C;
const W_F32_CEIL: u8 = 0x8D;
const W_F32_FLOOR: u8 = 0x8E;
const W_F32_TRUNC: u8 = 0x8F;
const W_F32_NEAREST: u8 = 0x90;
const W_F32_SQRT: u8 = 0x91;
const W_F32_ADD: u8 = 0x92;
const W_F32_SUB: u8 = 0x93;
const W_F32_MUL: u8 = 0x94;
const W_F32_DIV: u8 = 0x95;

const W_I32_WRAP_I64: u8 = 0xA7;
const W_I64_EXTEND_I32_S: u8 = 0xAC;
const W_I64_EXTEND_I32_U: u8 = 0xAD;
const W_F32_CONVERT_I32_S: u8 = 0xB2;
const W_F32_CONVERT_I32_U: u8 = 0xB3;
const W_F32_DEMOTE_F64: u8 = 0xB6;
const W_F64_PROMOTE_F32: u8 = 0xBB;
const W_I32_REINTERPRET_F32: u8 = 0xBC;
const W_I64_REINTERPRET_F64: u8 = 0xBD;
const W_F32_REINTERPRET_I32: u8 = 0xBE;
const W_FC_PREFIX: u8 = 0xFC;
const W_FC_I32_TRUNC_SAT_F32_S: u8 = 0x00;
const W_FC_I32_TRUNC_SAT_F32_U: u8 = 0x01;

// Imported host function indices (`0..5`).
const FN_SIM_COW_LINE: u32 = 0;
const FN_SIM_MARK: u32 = 1;
const FN_SIM_REWIND: u32 = 2;
const FN_SIM_HASH_LO: u32 = 3;
const FN_SIM_COMMIT: u32 = 4;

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

fn push_sleb64(out: &mut Vec<u8>, mut v: i64) {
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

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_uleb(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn emit_local_get(body: &mut Vec<u8>, idx: u32) {
    body.push(W_LOCAL_GET);
    push_uleb(body, idx);
}

fn emit_local_set(body: &mut Vec<u8>, idx: u32) {
    body.push(W_LOCAL_SET);
    push_uleb(body, idx);
}

fn emit_local_tee(body: &mut Vec<u8>, idx: u32) {
    body.push(W_LOCAL_TEE);
    push_uleb(body, idx);
}

fn emit_i32_const(body: &mut Vec<u8>, v: i32) {
    body.push(W_I32_CONST);
    push_sleb(body, v);
}

fn emit_r0_as_i32(body: &mut Vec<u8>, ty: PhaseType) {
    emit_local_get(body, 0);
    match ty {
        PhaseType::Unused | PhaseType::I32 => {}
        PhaseType::F32 => body.push(W_I32_REINTERPRET_F32),
        PhaseType::I64 => body.push(W_I32_WRAP_I64),
        PhaseType::F64 => {
            body.push(W_I64_REINTERPRET_F64);
            body.push(W_I32_WRAP_I64);
        }
        PhaseType::V128 => {
            // i32x4.extract_lane 0 (`0xFD 0x1B 0x00`)
            body.extend_from_slice(&[0xFD, 0x1B, 0x00]);
        }
    }
}

fn wasm_valtype(ty: PhaseType) -> u8 {
    match ty {
        PhaseType::Unused | PhaseType::I32 => VAL_I32,
        PhaseType::I64 => VAL_I64,
        PhaseType::F32 => VAL_F32,
        PhaseType::F64 => VAL_F64,
        PhaseType::V128 => VAL_V128,
    }
}

/// Compiles a certified `PHASE` function in `1` linear pass into a non-shared WASM module
/// exporting `run() -> i32` (returning register `0` as `i32` bits).
pub fn compile_phase_to_wasm(
    header: &PhaseFnHeader,
    words: &[u32],
    pool: &[u128],
    layout: &RegionLayout,
    allowed_caps: PhaseCapBits,
) -> Result<Vec<u8>, PhaseJitError> {
    certify_phase_fn(header, words, allowed_caps).map_err(|_| PhaseJitError::CertFailed)?;

    let n_regs = header.n_regs().max(1);
    // Scratch locals after `0..n_regs`:
    let tmp_addr = n_regs as u32;     // i32
    let tmp_line = n_regs as u32 + 1; // i32
    let tmp_a = n_regs as u32 + 2;    // i32
    let tmp_b = n_regs as u32 + 3;    // i32
    let tmp_fa = n_regs as u32 + 4;   // f32
    let tmp_fb = n_regs as u32 + 5;   // f32

    // Emit function body in 1 linear pass over `words`.
    let mut body = Vec::with_capacity(words.len() * 12 + 64);

    // Declare locals: `0..n_regs` matching `header.reg_types`, then 4 `i32` + 2 `f32` temps.
    let mut local_types: Vec<u8> = Vec::with_capacity(n_regs + 6);
    for i in 0..n_regs {
        let ty = header.reg_types.get(i).copied().unwrap_or(PhaseType::I32);
        local_types.push(wasm_valtype(ty));
    }
    local_types.extend_from_slice(&[VAL_I32, VAL_I32, VAL_I32, VAL_I32, VAL_F32, VAL_F32]);

    // Compress contiguous identical local types into WASM local declaration groups.
    let mut groups: Vec<(u32, u8)> = Vec::new();
    for &t in &local_types {
        if let Some(last) = groups.last_mut()
            && last.1 == t
        {
            last.0 += 1;
        } else {
            groups.push((1, t));
        }
    }
    push_uleb(&mut body, groups.len() as u32);
    for (cnt, ty) in groups {
        push_uleb(&mut body, cnt);
        body.push(ty);
    }

    let mut pc = 0usize;
    while pc < words.len() {
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;
        let is_ext = PhaseFormat::of_code(code) == PhaseFormat::E;
        let dec = if is_ext {
            decode_phase_word(w0, words.get(pc + 1).copied()).ok_or(PhaseJitError::CertFailed)?
        } else {
            decode_phase_word(w0, None).ok_or(PhaseJitError::CertFailed)?
        };
        pc += if is_ext { 2 } else { 1 };

        match dec {
            DecodedPhase::R { code, rd, ra, rb, rc_or_sub } => match code {
                op::NOP => body.push(W_NOP),
                op::TRAP => body.push(W_UNREACHABLE),
                op::MOV => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_set(&mut body, rd as u32);
                }
                op::SELECT => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    emit_local_get(&mut body, rc_or_sub as u32);
                    body.push(W_SELECT);
                    emit_local_set(&mut body, rd as u32);
                }
                op::CONVERT => {
                    emit_local_get(&mut body, ra as u32);
                    match rc_or_sub {
                        sub::CVT_I32_TO_F32_S => body.push(W_F32_CONVERT_I32_S),
                        sub::CVT_I32_TO_F32_U => body.push(W_F32_CONVERT_I32_U),
                        sub::CVT_F32_TO_I32_S => {
                            body.push(W_FC_PREFIX);
                            body.push(W_FC_I32_TRUNC_SAT_F32_S);
                        }
                        sub::CVT_F32_TO_I32_U => {
                            body.push(W_FC_PREFIX);
                            body.push(W_FC_I32_TRUNC_SAT_F32_U);
                        }
                        sub::CVT_I32_TO_I64_S => body.push(W_I64_EXTEND_I32_S),
                        sub::CVT_I32_TO_I64_U => body.push(W_I64_EXTEND_I32_U),
                        sub::CVT_I64_TO_I32 => body.push(W_I32_WRAP_I64),
                        sub::CVT_F32_TO_F64 => body.push(W_F64_PROMOTE_F32),
                        sub::CVT_F64_TO_F32 => body.push(W_F32_DEMOTE_F64),
                        sub::CVT_F32_BITS_TO_I32 => {
                            // Canonicalize `-0.0 -> +0.0` before bitcast!
                            emit_local_tee(&mut body, tmp_fa);
                            body.push(W_F32_CONST);
                            body.extend_from_slice(&0.0f32.to_le_bytes());
                            body.push(W_F32_EQ);
                            body.push(W_IF);
                            body.push(VAL_I32);
                            emit_i32_const(&mut body, 0);
                            body.push(W_ELSE);
                            emit_local_get(&mut body, tmp_fa);
                            body.push(W_I32_REINTERPRET_F32);
                            body.push(W_END);
                        }
                        sub::CVT_I32_BITS_TO_F32 => body.push(W_F32_REINTERPRET_I32),
                        _ => return Err(PhaseJitError::UnsupportedOp(code)),
                    }
                    emit_local_set(&mut body, rd as u32);
                }
                op::I32_ADD
                | op::I32_SUB
                | op::I32_MUL
                | op::I32_AND
                | op::I32_OR
                | op::I32_XOR
                | op::I32_SHL
                | op::I32_SHR_S
                | op::I32_SHR_U => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(match code {
                        op::I32_ADD => W_I32_ADD,
                        op::I32_SUB => W_I32_SUB,
                        op::I32_MUL => W_I32_MUL,
                        op::I32_AND => W_I32_AND,
                        op::I32_OR => W_I32_OR,
                        op::I32_XOR => W_I32_XOR,
                        op::I32_SHL => W_I32_SHL,
                        op::I32_SHR_S => W_I32_SHR_S,
                        _ => W_I32_SHR_U,
                    });
                    emit_local_set(&mut body, rd as u32);
                }
                op::I32_DIV_S | op::I32_REM_S => {
                    // Trap-free signed div/rem: `b == 0 -> 0`, `(MIN, -1) -> (MIN / 0)`.
                    emit_local_get(&mut body, ra as u32);
                    emit_local_set(&mut body, tmp_a);
                    emit_local_get(&mut body, rb as u32);
                    emit_local_tee(&mut body, tmp_b);
                    body.push(W_I32_EQZ);
                    body.push(W_IF);
                    body.push(VAL_I32);
                    emit_i32_const(&mut body, 0);
                    body.push(W_ELSE);
                    emit_local_get(&mut body, tmp_a);
                    emit_i32_const(&mut body, i32::MIN);
                    body.push(W_I32_EQ);
                    emit_local_get(&mut body, tmp_b);
                    emit_i32_const(&mut body, -1);
                    body.push(W_I32_EQ);
                    body.push(W_I32_AND);
                    body.push(W_IF);
                    body.push(VAL_I32);
                    emit_i32_const(&mut body, if code == op::I32_DIV_S { i32::MIN } else { 0 });
                    body.push(W_ELSE);
                    emit_local_get(&mut body, tmp_a);
                    emit_local_get(&mut body, tmp_b);
                    body.push(if code == op::I32_DIV_S { W_I32_DIV_S } else { W_I32_REM_S });
                    body.push(W_END);
                    body.push(W_END);
                    emit_local_set(&mut body, rd as u32);
                }
                op::I32_DIV_U | op::I32_REM_U => {
                    emit_local_get(&mut body, rb as u32);
                    emit_local_tee(&mut body, tmp_b);
                    body.push(W_I32_EQZ);
                    body.push(W_IF);
                    body.push(VAL_I32);
                    emit_i32_const(&mut body, 0);
                    body.push(W_ELSE);
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, tmp_b);
                    body.push(if code == op::I32_DIV_U { W_I32_DIV_U } else { W_I32_REM_U });
                    body.push(W_END);
                    emit_local_set(&mut body, rd as u32);
                }
                op::I32_UNARY => {
                    emit_local_get(&mut body, ra as u32);
                    match rc_or_sub {
                        sub::IUN_CLZ => body.push(W_I32_CLZ),
                        sub::IUN_CTZ => body.push(W_I32_CTZ),
                        sub::IUN_POPCNT => body.push(W_I32_POPCNT),
                        sub::IUN_EQZ => body.push(W_I32_EQZ),
                        sub::IUN_NOT => {
                            emit_i32_const(&mut body, -1);
                            body.push(W_I32_XOR);
                        }
                        _ => {}
                    }
                    emit_local_set(&mut body, rd as u32);
                }
                op::I32_CMP => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(match rc_or_sub {
                        sub::CMP_EQ => W_I32_EQ,
                        sub::CMP_NE => W_I32_NE,
                        sub::CMP_LT_S => W_I32_LT_S,
                        sub::CMP_LE_S => W_I32_LE_S,
                        sub::CMP_GT_S => W_I32_GT_S,
                        sub::CMP_GE_S => W_I32_GE_S,
                        sub::CMP_LT_U => W_I32_LT_U,
                        sub::CMP_LE_U => W_I32_LE_U,
                        sub::CMP_GT_U => W_I32_GT_U,
                        _ => W_I32_GE_U,
                    });
                    emit_local_set(&mut body, rd as u32);
                }
                op::I64_ADD | op::I64_SUB | op::I64_MUL | op::I64_AND | op::I64_OR | op::I64_XOR => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(match code {
                        op::I64_ADD => W_I64_ADD,
                        op::I64_SUB => W_I64_SUB,
                        op::I64_MUL => W_I64_MUL,
                        op::I64_AND => W_I64_AND,
                        op::I64_OR => W_I64_OR,
                        _ => W_I64_XOR,
                    });
                    emit_local_set(&mut body, rd as u32);
                }
                op::F32_ADD | op::F32_SUB | op::F32_MUL => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(match code {
                        op::F32_ADD => W_F32_ADD,
                        op::F32_SUB => W_F32_SUB,
                        _ => W_F32_MUL,
                    });
                    emit_local_set(&mut body, rd as u32);
                }
                op::F32_DIV => {
                    emit_local_get(&mut body, rb as u32);
                    emit_local_tee(&mut body, tmp_fb);
                    body.push(W_F32_ABS);
                    body.push(W_F32_CONST);
                    body.extend_from_slice(&1.0e-30f32.to_le_bytes());
                    body.push(W_F32_LT);
                    body.push(W_IF);
                    body.push(VAL_F32);
                    body.push(W_F32_CONST);
                    body.extend_from_slice(&0.0f32.to_le_bytes());
                    body.push(W_ELSE);
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, tmp_fb);
                    body.push(W_F32_DIV);
                    body.push(W_END);
                    emit_local_set(&mut body, rd as u32);
                }
                op::F32_MIN | op::F32_MAX => {
                    // Exact `lt/gt + select` (never WASM `f32.min`/`max` NaN/signed-zero quirks!).
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(if code == op::F32_MIN { W_F32_LT } else { W_F32_GT });
                    body.push(W_SELECT);
                    emit_local_set(&mut body, rd as u32);
                }
                op::F32_UNARY => {
                    emit_local_get(&mut body, ra as u32);
                    match rc_or_sub {
                        sub::FUN_NEG => body.push(W_F32_NEG),
                        sub::FUN_ABS => body.push(W_F32_ABS),
                        sub::FUN_SQRT => {
                            // Clamp <= 0.0 to +0.0 before f32.sqrt so negative inputs match eval_phase_ref (0.0, never NaN).
                            emit_local_tee(&mut body, tmp_fa);
                            body.push(W_F32_CONST);
                            body.extend_from_slice(&0.0f32.to_le_bytes());
                            body.push(W_F32_LE);
                            body.push(W_IF);
                            body.push(VAL_F32);
                            body.push(W_F32_CONST);
                            body.extend_from_slice(&0.0f32.to_le_bytes());
                            body.push(W_ELSE);
                            emit_local_get(&mut body, tmp_fa);
                            body.push(W_F32_SQRT);
                            body.push(W_END);
                        }
                        sub::FUN_FLOOR => body.push(W_F32_FLOOR),
                        sub::FUN_CEIL => body.push(W_F32_CEIL),
                        sub::FUN_TRUNC => body.push(W_F32_TRUNC),
                        sub::FUN_NEAREST => body.push(W_F32_NEAREST),
                        sub::FUN_CANON_ZERO => {
                            emit_local_tee(&mut body, tmp_fa);
                            body.push(W_F32_CONST);
                            body.extend_from_slice(&0.0f32.to_le_bytes());
                            body.push(W_F32_EQ);
                            body.push(W_IF);
                            body.push(VAL_F32);
                            body.push(W_F32_CONST);
                            body.extend_from_slice(&0.0f32.to_le_bytes());
                            body.push(W_ELSE);
                            emit_local_get(&mut body, tmp_fa);
                            body.push(W_END);
                        }
                        _ => return Err(PhaseJitError::UnsupportedOp(code)),
                    }
                    emit_local_set(&mut body, rd as u32);
                }
                op::F32_CMP => {
                    emit_local_get(&mut body, ra as u32);
                    emit_local_get(&mut body, rb as u32);
                    body.push(match rc_or_sub {
                        sub::CMP_EQ => W_F32_EQ,
                        sub::CMP_NE => W_F32_NE,
                        sub::CMP_LT_S => W_F32_LT,
                        sub::CMP_LE_S => W_F32_LE,
                        sub::CMP_GT_S => W_F32_GT,
                        _ => W_F32_GE,
                    });
                    emit_local_set(&mut body, rd as u32);
                }
                _ => return Err(PhaseJitError::UnsupportedOp(code)),
            },
            DecodedPhase::I { code, rd, ra, imm13 } => {
                let simm = sign_extend_13(imm13);
                match code {
                    op::CONST_I13 => {
                        emit_i32_const(&mut body, simm);
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::CONST_POOL => {
                        let v = pool.get(imm13 as usize).copied().unwrap_or(0);
                        match header.reg_types.get(rd as usize).copied().unwrap_or(PhaseType::I32) {
                            PhaseType::I64 => {
                                body.push(W_I64_CONST);
                                push_sleb64(&mut body, v as u64 as i64);
                            }
                            PhaseType::F32 => {
                                body.push(W_F32_CONST);
                                body.extend_from_slice(&(v as u32).to_le_bytes());
                            }
                            PhaseType::F64 => {
                                body.push(W_F64_CONST);
                                body.extend_from_slice(&(v as u64).to_le_bytes());
                            }
                            _ => emit_i32_const(&mut body, v as u32 as i32),
                        }
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_ADDI => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, simm);
                        body.push(W_I32_ADD);
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_ANDI => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, simm);
                        body.push(W_I32_AND);
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_ORI => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, simm);
                        body.push(W_I32_OR);
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_XORI => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, simm);
                        body.push(W_I32_XOR);
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_SHLI | op::I32_SHRI_S | op::I32_SHRI_U => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, (imm13 & 31) as i32);
                        body.push(match code {
                            op::I32_SHLI => W_I32_SHL,
                            op::I32_SHRI_S => W_I32_SHR_S,
                            _ => W_I32_SHR_U,
                        });
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::I32_CMPI_EQ | op::I32_CMPI_LT_S | op::I32_CMPI_LT_U => {
                        emit_local_get(&mut body, ra as u32);
                        emit_i32_const(&mut body, if code == op::I32_CMPI_LT_U { imm13 as i32 } else { simm });
                        body.push(match code {
                            op::I32_CMPI_EQ => W_I32_EQ,
                            op::I32_CMPI_LT_S => W_I32_LT_S,
                            _ => W_I32_LT_U,
                        });
                        emit_local_set(&mut body, rd as u32);
                    }
                    op::REGION_SIZE => {
                        let (_, mask) = layout.region_base_and_mask(PhaseRegion::from_u8(imm13 as u8));
                        emit_i32_const(&mut body, mask.wrapping_add(1) as i32);
                        emit_local_set(&mut body, rd as u32);
                    }
                    _ => return Err(PhaseJitError::UnsupportedOp(code)),
                }
            }
            DecodedPhase::M { code, rd, base, region, uoff11 } => {
                let (is_store, width, scale) = mem_op_info(code).ok_or(PhaseJitError::CertFailed)?;
                let (reg_base, reg_mask) = layout.region_base_and_mask(region);
                let align_mask = match width {
                    1 => !0u32,
                    2 => !1u32,
                    4 => !3u32,
                    8 => !7u32,
                    _ => return Err(PhaseJitError::UnsupportedOp(code)),
                };
                let eff_mask = reg_mask & align_mask;
                let off = (uoff11 as u32).wrapping_mul(scale);

                // Compute sandboxed relative address `(base + off) & (reg_mask & !(W - 1))`.
                emit_local_get(&mut body, base as u32);
                if off != 0 {
                    emit_i32_const(&mut body, off as i32);
                    body.push(W_I32_ADD);
                }
                emit_i32_const(&mut body, eff_mask as i32);
                body.push(W_I32_AND);
                emit_local_tee(&mut body, tmp_addr);

                if is_store {
                    // Drop top copy from tee? No, keep address in tmp_addr; emit inline SIM CoW check first!
                    // Actually: pop address only after saving `tmp_addr` via `local.set` instead:
                    let _ = body.pop(); // replace tee with set
                    let _ = body.pop(); // pop uleb (single byte for <128 locals)
                    emit_local_set(&mut body, tmp_addr);

                    if region == PhaseRegion::Sim {
                        // 4-op inline L1 dirty-cacheline bitmap check (`~0.6-1.5 ns` hot path):
                        // line = tmp_addr >> 6
                        // byte = mem[dirty_bitmap_base + (line >> 3)]
                        // if ((byte >> (line & 7)) & 1) == 0 { call $deck_sim_cow_line(line) }
                        emit_local_get(&mut body, tmp_addr);
                        emit_i32_const(&mut body, 6);
                        body.push(W_I32_SHR_U);
                        emit_local_tee(&mut body, tmp_line);
                        emit_i32_const(&mut body, 3);
                        body.push(W_I32_SHR_U);
                        body.push(W_I32_LOAD8_U);
                        push_uleb(&mut body, 0); // align=1
                        push_uleb(&mut body, layout.dirty_bitmap_base);
                        emit_local_get(&mut body, tmp_line);
                        emit_i32_const(&mut body, 7);
                        body.push(W_I32_AND);
                        body.push(W_I32_SHR_U);
                        emit_i32_const(&mut body, 1);
                        body.push(W_I32_AND);
                        body.push(W_I32_EQZ);
                        body.push(W_IF);
                        body.push(0x40); // void
                        emit_local_get(&mut body, tmp_line);
                        body.push(W_CALL);
                        push_uleb(&mut body, FN_SIM_COW_LINE);
                        body.push(W_END);
                    }

                    // Perform store with `reg_base` folded into WASM `memarg.offset`!
                    let rd_ty = header.reg_types.get(rd as usize).copied().unwrap_or(PhaseType::I32);
                    emit_local_get(&mut body, tmp_addr);
                    emit_local_get(&mut body, rd as u32);
                    let (wop, align_log2) = match (code, rd_ty) {
                        (op::ST_8, _) => (W_I32_STORE8, 0u32),
                        (op::ST_16, _) => (W_I32_STORE16, 1u32),
                        (op::ST_32, PhaseType::F32) => (W_F32_STORE, 2u32),
                        (op::ST_32, _) => (W_I32_STORE, 2u32),
                        (op::ST_64, PhaseType::F64) => (W_F64_STORE, 3u32),
                        (op::ST_64, _) => (W_I64_STORE, 3u32),
                        _ => return Err(PhaseJitError::UnsupportedOp(code)),
                    };
                    body.push(wop);
                    push_uleb(&mut body, align_log2);
                    push_uleb(&mut body, reg_base);
                } else {
                    // Top of stack already holds sandboxed relative `addr`; fold `reg_base` into `memarg.offset`!
                    let rd_ty = header.reg_types.get(rd as usize).copied().unwrap_or(PhaseType::I32);
                    let (wop, align_log2) = match (code, rd_ty) {
                        (op::LD_U8, _) => (W_I32_LOAD8_U, 0u32),
                        (op::LD_I8, _) => (W_I32_LOAD8_S, 0u32),
                        (op::LD_U16, _) => (W_I32_LOAD16_U, 1u32),
                        (op::LD_I16, _) => (W_I32_LOAD16_S, 1u32),
                        (op::LD_32, PhaseType::F32) => (W_F32_LOAD, 2u32),
                        (op::LD_32, _) => (W_I32_LOAD, 2u32),
                        (op::LD_64, PhaseType::F64) => (W_F64_LOAD, 3u32),
                        (op::LD_64, _) => (W_I64_LOAD, 3u32),
                        _ => return Err(PhaseJitError::UnsupportedOp(code)),
                    };
                    body.push(wop);
                    push_uleb(&mut body, align_log2);
                    push_uleb(&mut body, reg_base);
                    emit_local_set(&mut body, rd as u32);
                }
            }
            DecodedPhase::BBlock { code, .. } => match code {
                op::BLOCK => {
                    body.push(W_BLOCK);
                    body.push(0x40);
                }
                op::LOOP => {
                    body.push(W_LOOP);
                    body.push(0x40);
                }
                op::ELSE => body.push(W_ELSE),
                op::END => body.push(W_END),
                op::RETURN => {
                    emit_r0_as_i32(&mut body, header.reg_types.first().copied().unwrap_or(PhaseType::I32));
                    body.push(W_RETURN);
                }
                _ => return Err(PhaseJitError::UnsupportedOp(code)),
            },
            DecodedPhase::BIf { r_cond, .. } => {
                emit_local_get(&mut body, r_cond as u32);
                body.push(W_IF);
                body.push(0x40);
            }
            DecodedPhase::BBr { code, r_cond, depth, .. } => match code {
                op::BR => {
                    body.push(W_BR);
                    push_uleb(&mut body, depth as u32);
                }
                op::BR_IF => {
                    emit_local_get(&mut body, r_cond as u32);
                    body.push(W_BR_IF);
                    push_uleb(&mut body, depth as u32);
                }
                op::BR_IF_Z => {
                    emit_local_get(&mut body, r_cond as u32);
                    body.push(W_I32_EQZ);
                    body.push(W_BR_IF);
                    push_uleb(&mut body, depth as u32);
                }
                _ => return Err(PhaseJitError::UnsupportedOp(code)),
            },
            DecodedPhase::C { code: op::CAP_SIM_OP, rd, arg_base, sym_or_sub } => {
                match sym_or_sub {
                    sub::SIM_MARK => {
                        body.push(W_CALL);
                        push_uleb(&mut body, FN_SIM_MARK);
                        emit_local_set(&mut body, rd as u32);
                    }
                    sub::SIM_REWIND => {
                        emit_local_get(&mut body, arg_base as u32);
                        body.push(W_CALL);
                        push_uleb(&mut body, FN_SIM_REWIND);
                        emit_local_set(&mut body, rd as u32);
                    }
                    sub::SIM_HASH | sub::SIM_COMMIT => {
                        body.push(W_CALL);
                        push_uleb(
                            &mut body,
                            if sym_or_sub == sub::SIM_COMMIT { FN_SIM_COMMIT } else { FN_SIM_HASH_LO },
                        );
                        let rd_ty = header.reg_types.get(rd as usize).copied().unwrap_or(PhaseType::I64);
                        match rd_ty {
                            PhaseType::I64 => {}
                            PhaseType::I32 | PhaseType::Unused => body.push(W_I32_WRAP_I64),
                            _ => return Err(PhaseJitError::UnsupportedOp(code)),
                        }
                        emit_local_set(&mut body, rd as u32);
                    }
                    _ => return Err(PhaseJitError::UnsupportedOp(code)),
                }
            }
            _ => return Err(PhaseJitError::UnsupportedOp(code)),
        }
    }

    // Default return r0 (coerced to i32 bits).
    emit_r0_as_i32(&mut body, header.reg_types.first().copied().unwrap_or(PhaseType::I32));
    body.push(W_END);

    // Assemble complete WASM module (zero custom sections, non-shared imported memory).
    let mut wasm = Vec::with_capacity(body.len() + 256);
    wasm.extend_from_slice(b"\0asm\x01\0\0\0");

    // Type section:
    // 0: (i32) -> ()        [sim_cow_line]
    // 1: () -> (i32)        [sim_mark, run]
    // 2: (i32) -> (i32)     [sim_rewind]
    // 3: () -> (i64)        [sim_hash_lo, sim_commit]
    let mut sec_type = Vec::new();
    push_uleb(&mut sec_type, 4);
    sec_type.extend_from_slice(&[0x60, 1, VAL_I32, 0]);
    sec_type.extend_from_slice(&[0x60, 0, 1, VAL_I32]);
    sec_type.extend_from_slice(&[0x60, 1, VAL_I32, 1, VAL_I32]);
    sec_type.extend_from_slice(&[0x60, 0, 1, VAL_I64]);
    push_section(&mut wasm, SEC_TYPE, &sec_type);

    // Import section: 6 imports (5 host fns + 1 non-shared Memory).
    let min_pages = layout.total_bytes.div_ceil(65536).max(8);
    let mut sec_imp = Vec::new();
    push_uleb(&mut sec_imp, 6);
    for (name, ty_idx) in [
        ("sim_cow_line", 0u32),
        ("sim_mark", 1u32),
        ("sim_rewind", 2u32),
        ("sim_hash_lo", 3u32),
        ("sim_commit", 3u32),
    ] {
        push_str(&mut sec_imp, "deck");
        push_str(&mut sec_imp, name);
        sec_imp.push(0x00); // func import
        push_uleb(&mut sec_imp, ty_idx);
    }
    push_str(&mut sec_imp, "deck");
    push_str(&mut sec_imp, "memory");
    sec_imp.push(0x02); // memory import
    sec_imp.push(0x00); // flags=0 (non-shared, min only)
    push_uleb(&mut sec_imp, min_pages);
    push_section(&mut wasm, SEC_IMPORT, &sec_imp);

    // Function section: 1 defined function (`run`, type 1: () -> i32).
    let mut sec_fn = Vec::new();
    push_uleb(&mut sec_fn, 1);
    push_uleb(&mut sec_fn, 1);
    push_section(&mut wasm, SEC_FUNCTION, &sec_fn);

    // Export section: export `run` (func index 5, right after 5 imported fns).
    let mut sec_exp = Vec::new();
    push_uleb(&mut sec_exp, 1);
    push_str(&mut sec_exp, "run");
    sec_exp.push(0x00);
    push_uleb(&mut sec_exp, 5);
    push_section(&mut wasm, SEC_EXPORT, &sec_exp);

    // Code section.
    let mut sec_code = Vec::new();
    push_uleb(&mut sec_code, 1);
    push_uleb(&mut sec_code, body.len() as u32);
    sec_code.extend_from_slice(&body);
    push_section(&mut wasm, SEC_CODE, &sec_code);

    Ok(wasm)
}
