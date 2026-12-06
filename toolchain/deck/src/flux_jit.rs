//! `FLUX -> WASM-SIMD128` Micro-JIT & `< 1.5 KiB` Standalone `MODAL16` Audio Emitter
//! (`docs/plans/tape-native-architecture.md` §5.2.1 & Rule 7/8).
//!
//! Improvements over legacy `wrela-tape-jit/src/wasm_jit.rs`:
//! 1. **Imports `"deck" "memory"` (`shared: false`)** — ZERO private per-Tape linear memories!
//! 2. **Bit-exact `@exact` `MIN`/`MAX`:** uses `f32x4.lt`/`f32x4.gt` + `v128.bitselect` (fixes the
//!    `-0.0` `f32x4.min`/`max` mismatch bug).
//! 3. **Strictly unfused `FMA`/`FMS`:** uses `f32x4.mul` + `f32x4.add`/`sub` (zero `relaxed-simd`
//!    and zero hardware FMA contraction drift on `@exact`).
//! 4. **Emits `< 1.5 KiB` standalone WASM-SIMD128 `MODAL16` symplectic audio resonator module**
//!    for `AudioWorklet` (Chamberlin coupled-form 16-mode SIMD step, zero second Rust `.wasm`).

use alloc::vec::Vec;
use wrela_isa::encode::decode_f12_from_word;
use wrela_isa::spec::{Format, v5};

/// Returns `true` if a WASM byte slice contains any `relaxed-simd` opcode (`0xFD` + `0x100..=0x113`).
/// `flux_jit` guarantees `contains_relaxed_simd(&wasm) == false` for `@exact` bit-determinism.
pub fn contains_relaxed_simd(wasm: &[u8]) -> bool {
    let mut i = 0;
    while i + 2 < wasm.len() {
        if wasm[i] == 0xFD && wasm[i + 2] == 0x02 && (0x80..=0x93).contains(&wasm[i + 1]) {
            return true;
        }
        i += 1;
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FluxJitError {
    UnsupportedOpcode(u32),
    RegOutOfRange(u32),
    InvalidLength,
}

pub const MAX_JIT_EMIT_OPS: usize = 512;

const SEC_TYPE: u8 = 1;
const SEC_IMPORT: u8 = 2;
const SEC_FUNCTION: u8 = 3;
const SEC_MEMORY: u8 = 5;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;

const VAL_I32: u8 = 0x7F;
const VAL_V128: u8 = 0x7B;

const OP_BLOCK: u8 = 0x02;
const OP_LOOP: u8 = 0x03;
const OP_END: u8 = 0x0B;
const OP_BR: u8 = 0x0C;
const OP_BR_IF: u8 = 0x0D;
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

const SIMD_V128_LOAD: u32 = 0x00;
const SIMD_V128_STORE: u32 = 0x0B;
const SIMD_V128_CONST: u32 = 0x0C;
const SIMD_F32X4_SPLAT: u32 = 0x13;
const SIMD_F32X4_EXTRACT_LANE: u32 = 0x1F;
const SIMD_F32X4_LT: u32 = 0x43;
const SIMD_F32X4_GT: u32 = 0x44;
const SIMD_F32X4_GE: u32 = 0x46;
const SIMD_V128_BITSELECT: u32 = 0x52;
const SIMD_F32X4_FLOOR: u32 = 0x68;
const SIMD_F32X4_ABS: u32 = 0xE0;
const SIMD_F32X4_NEG: u32 = 0xE1;
const SIMD_F32X4_SQRT: u32 = 0xE3;
const SIMD_F32X4_ADD: u32 = 0xE4;
const SIMD_F32X4_SUB: u32 = 0xE5;
const SIMD_F32X4_MUL: u32 = 0xE6;
const SIMD_F32X4_DIV: u32 = 0xE7;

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
    push_uleb(body, 2);
    push_uleb(body, 0);
}

fn decode_imm_f32(word: u32, consts: &[f32]) -> f32 {
    if (word >> 31) != 0 {
        let idx = ((word >> 19) & 0xFFF) as usize;
        consts.get(idx).copied().unwrap_or(0.0)
    } else {
        decode_f12_from_word(word)
    }
}

/// Compiles a certified `FLUX` word stream into a WASM-SIMD128 module importing `"deck" "memory"`
/// (`shared: false`, zero private per-Tape memories), exporting
/// `eval_batch(px_ptr, py_ptr, pz_ptr, out_ptr, count: i32)`.
pub fn compile_flux_to_wasm_simd128(
    words: &[u32],
    consts: &[f32],
    out_reg: u8,
    min_mem_pages: u32,
) -> Result<Vec<u8>, FluxJitError> {
    if words.is_empty() || words.len() > MAX_JIT_EMIT_OPS {
        return Err(FluxJitError::InvalidLength);
    }
    if out_reg >= 32 {
        return Err(FluxJitError::RegOutOfRange(out_reg as u32));
    }

    // Params: 0=px, 1=py, 2=pz, 3=out, 4=count
    // Locals: 5=i, 6=n4, 7=byte_off (i32), 8..40=vreg[0..32], 40=vx, 41=vy, 42=vz, 43=tmp0, 44=tmp1, 45=tmp2 (v128)
    let loc_i = 5u32;
    let loc_n4 = 6u32;
    let loc_boff = 7u32;
    let vreg_base = 8u32;
    let loc_vx = 40u32;
    let loc_vy = 41u32;
    let loc_vz = 42u32;
    let loc_t0 = 43u32;
    let loc_t1 = 44u32;
    let loc_t2 = 45u32;

    let mut op_body = Vec::with_capacity(words.len() * 20);
    for &w in words {
        let code = w & 0x7F;
        if Format::of_v5_code(code as u8) == Format::E {
            return Err(FluxJitError::UnsupportedOpcode(code));
        }
        let dst = (w >> 7) & 0x3F;
        let a = (w >> 13) & 0x3F;
        let b = (w >> 19) & 0x3F;
        let t = (w >> 25) & 0x3F;
        let check_src = |r: u32| -> Result<(), FluxJitError> {
            if r >= 32 { Err(FluxJitError::RegOutOfRange(r)) } else { Ok(()) }
        };
        if code != v5::NOP && code != v5::SEG_END && dst >= 32 {
            return Err(FluxJitError::RegOutOfRange(dst));
        }
        match code {
            v5::NOP => {}
            v5::SEG_END => break,
            v5::X | v5::Y | v5::Z => {
                let c = decode_imm_f32(w, consts);
                let src = match code {
                    v5::X => loc_vx,
                    v5::Y => loc_vy,
                    _ => loc_vz,
                };
                emit_local_get(&mut op_body, src);
                if c.to_bits() != 0 {
                    emit_v128_splat_f32(&mut op_body, c);
                    emit_simd(&mut op_body, SIMD_F32X4_SUB);
                }
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::CONST => {
                emit_v128_splat_f32(&mut op_body, decode_imm_f32(w, consts));
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::COPY => {
                check_src(a)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::NEG => {
                check_src(a)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_NEG);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::ABS => {
                check_src(a)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_ABS);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::SQRT => {
                check_src(a)?;
                // Clamp >= 0 via `gt + bitselect` (matches `eval_v5` NaN-free sqrt).
                emit_local_get(&mut op_body, vreg_base + a);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_simd(&mut op_body, SIMD_F32X4_GT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_simd(&mut op_body, SIMD_F32X4_SQRT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::FLOOR => {
                check_src(a)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_FLOOR);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::FRACT => {
                check_src(a)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_FLOOR);
                emit_simd(&mut op_body, SIMD_F32X4_SUB);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::CLAMP01 => {
                check_src(a)?;
                // clamp(a, 0, 1) via strict `gt`/`lt` + `bitselect` (0-ULP -0.0 safe).
                emit_local_get(&mut op_body, vreg_base + a);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_simd(&mut op_body, SIMD_F32X4_GT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, loc_t0);
                emit_local_get(&mut op_body, loc_t0);
                emit_v128_splat_f32(&mut op_body, 1.0);
                emit_local_get(&mut op_body, loc_t0);
                emit_v128_splat_f32(&mut op_body, 1.0);
                emit_simd(&mut op_body, SIMD_F32X4_LT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::ADD | v5::SUB | v5::MUL => {
                check_src(a)?;
                check_src(b)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(
                    &mut op_body,
                    match code {
                        v5::ADD => SIMD_F32X4_ADD,
                        v5::SUB => SIMD_F32X4_SUB,
                        _ => SIMD_F32X4_MUL,
                    },
                );
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::DIV => {
                check_src(a)?;
                check_src(b)?;
                // `abs(b) < 1e-30 ? 0.0 : a / b` (finite, zero division trap).
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, SIMD_F32X4_ABS);
                emit_v128_splat_f32(&mut op_body, 1.0e-30);
                emit_simd(&mut op_body, SIMD_F32X4_GE);
                emit_local_set(&mut op_body, loc_t0); // mask: valid denom
                // safe_b = bitselect(b, 1.0, mask)
                emit_local_get(&mut op_body, vreg_base + b);
                emit_v128_splat_f32(&mut op_body, 1.0);
                emit_local_get(&mut op_body, loc_t0);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, loc_t1);
                // res = bitselect(a / safe_b, 0.0, mask)
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, loc_t1);
                emit_simd(&mut op_body, SIMD_F32X4_DIV);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_local_get(&mut op_body, loc_t0);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::MIN | v5::MAX => {
                check_src(a)?;
                check_src(b)?;
                // Bit-exact `lt/gt + v128.bitselect` (eliminates `-0.0` `f32x4.min`/`max` bug!).
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, if code == v5::MIN { SIMD_F32X4_LT } else { SIMD_F32X4_GT });
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::STEP => {
                check_src(a)?;
                check_src(b)?;
                // `a < b ? 1.0 : 0.0`
                emit_v128_splat_f32(&mut op_body, 1.0);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, SIMD_F32X4_LT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::SQ_ADD | v5::LEN2 => {
                check_src(a)?;
                check_src(b)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_simd(&mut op_body, SIMD_F32X4_ADD);
                if code == v5::LEN2 {
                    emit_simd(&mut op_body, SIMD_F32X4_SQRT);
                }
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::LEN3 => {
                if a + 2 >= 32 {
                    return Err(FluxJitError::RegOutOfRange(a + 2));
                }
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_local_get(&mut op_body, vreg_base + a + 1);
                emit_local_get(&mut op_body, vreg_base + a + 1);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_simd(&mut op_body, SIMD_F32X4_ADD);
                emit_local_get(&mut op_body, vreg_base + a + 2);
                emit_local_get(&mut op_body, vreg_base + a + 2);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_simd(&mut op_body, SIMD_F32X4_ADD);
                emit_simd(&mut op_body, SIMD_F32X4_SQRT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::FMA | v5::FMS | v5::SAT_FMA => {
                check_src(a)?;
                check_src(b)?;
                check_src(t)?;
                // Strictly unfused `a * b +/- t` (zero hardware FMA contraction for `@exact` parity!).
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_local_get(&mut op_body, vreg_base + t);
                emit_simd(&mut op_body, if code == v5::FMS { SIMD_F32X4_SUB } else { SIMD_F32X4_ADD });
                if code == v5::SAT_FMA {
                    emit_local_set(&mut op_body, loc_t0);
                    emit_local_get(&mut op_body, loc_t0);
                    emit_v128_splat_f32(&mut op_body, 0.0);
                    emit_local_get(&mut op_body, loc_t0);
                    emit_v128_splat_f32(&mut op_body, 0.0);
                    emit_simd(&mut op_body, SIMD_F32X4_GT);
                    emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                    emit_local_set(&mut op_body, loc_t1);
                    emit_local_get(&mut op_body, loc_t1);
                    emit_v128_splat_f32(&mut op_body, 1.0);
                    emit_local_get(&mut op_body, loc_t1);
                    emit_v128_splat_f32(&mut op_body, 1.0);
                    emit_simd(&mut op_body, SIMD_F32X4_LT);
                    emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                }
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::MIX => {
                check_src(a)?;
                check_src(b)?;
                check_src(t)?;
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_simd(&mut op_body, SIMD_F32X4_SUB);
                emit_local_get(&mut op_body, vreg_base + t);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_simd(&mut op_body, SIMD_F32X4_ADD);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::SELECT => {
                check_src(a)?;
                check_src(b)?;
                check_src(t)?;
                // `a > 0.0 ? b : t`
                emit_local_get(&mut op_body, vreg_base + b);
                emit_local_get(&mut op_body, vreg_base + t);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_simd(&mut op_body, SIMD_F32X4_GT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::ADD_C | v5::MUL_C | v5::BOX_AX => {
                check_src(a)?;
                let c = decode_imm_f32(w, consts);
                emit_local_get(&mut op_body, vreg_base + a);
                if code == v5::BOX_AX {
                    emit_simd(&mut op_body, SIMD_F32X4_ABS);
                    emit_v128_splat_f32(&mut op_body, c);
                    emit_simd(&mut op_body, SIMD_F32X4_SUB);
                } else {
                    emit_v128_splat_f32(&mut op_body, c);
                    emit_simd(&mut op_body, if code == v5::ADD_C { SIMD_F32X4_ADD } else { SIMD_F32X4_MUL });
                }
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            v5::SMIN | v5::SMAX => {
                check_src(a)?;
                check_src(b)?;
                let k = consts.get(((w >> 25) & 0x7F) as usize).copied().unwrap_or(0.0).max(1.0e-6);
                // h = max(k - abs(a - b), 0.0) / k (exact division matching wgsl.rs)
                emit_v128_splat_f32(&mut op_body, k);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, SIMD_F32X4_SUB);
                emit_simd(&mut op_body, SIMD_F32X4_ABS);
                emit_simd(&mut op_body, SIMD_F32X4_SUB);
                emit_local_set(&mut op_body, loc_t0);
                emit_local_get(&mut op_body, loc_t0);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_local_get(&mut op_body, loc_t0);
                emit_v128_splat_f32(&mut op_body, 0.0);
                emit_simd(&mut op_body, SIMD_F32X4_GT);
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_v128_splat_f32(&mut op_body, k);
                emit_simd(&mut op_body, SIMD_F32X4_DIV);
                emit_local_set(&mut op_body, loc_t1);
                // term = h * h * (0.25 * k)
                emit_local_get(&mut op_body, loc_t1);
                emit_local_get(&mut op_body, loc_t1);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_v128_splat_f32(&mut op_body, 0.25 * k);
                emit_simd(&mut op_body, SIMD_F32X4_MUL);
                emit_local_set(&mut op_body, loc_t2);
                // base = exact min/max(a, b) +/- term
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_local_get(&mut op_body, vreg_base + a);
                emit_local_get(&mut op_body, vreg_base + b);
                emit_simd(&mut op_body, if code == v5::SMIN { SIMD_F32X4_LT } else { SIMD_F32X4_GT });
                emit_simd(&mut op_body, SIMD_V128_BITSELECT);
                emit_local_get(&mut op_body, loc_t2);
                emit_simd(&mut op_body, if code == v5::SMIN { SIMD_F32X4_SUB } else { SIMD_F32X4_ADD });
                emit_local_set(&mut op_body, vreg_base + dst);
            }
            _ => return Err(FluxJitError::UnsupportedOpcode(code)),
        }
    }

    // Build `eval_batch(px, py, pz, out, count)`: 4-wide SIMD loop + scalar tail.
    let mut body = Vec::with_capacity(op_body.len() * 2 + 128);
    // 2 local groups: 3 x i32, 38 x v128
    push_uleb(&mut body, 2);
    push_uleb(&mut body, 3);
    body.push(VAL_I32);
    push_uleb(&mut body, 38);
    body.push(VAL_V128);

    // n4 = count & !3
    emit_local_get(&mut body, 4);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, !3);
    body.push(OP_I32_AND);
    emit_local_set(&mut body, loc_n4);

    // Main 4-wide SIMD loop
    body.push(OP_BLOCK);
    body.push(0x40);
    body.push(OP_LOOP);
    body.push(0x40);
    emit_local_get(&mut body, loc_i);
    emit_local_get(&mut body, loc_n4);
    body.push(OP_I32_GE_U);
    body.push(OP_BR_IF);
    push_uleb(&mut body, 1);

    emit_local_get(&mut body, loc_i);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 2);
    body.push(OP_I32_SHL);
    emit_local_set(&mut body, loc_boff);

    emit_v128_load(&mut body, 0, loc_boff);
    emit_local_set(&mut body, loc_vx);
    emit_v128_load(&mut body, 1, loc_boff);
    emit_local_set(&mut body, loc_vy);
    emit_v128_load(&mut body, 2, loc_boff);
    emit_local_set(&mut body, loc_vz);

    body.extend_from_slice(&op_body);

    emit_local_get(&mut body, 3);
    emit_local_get(&mut body, loc_boff);
    body.push(OP_I32_ADD);
    emit_local_get(&mut body, vreg_base + out_reg as u32);
    emit_simd(&mut body, SIMD_V128_STORE);
    push_uleb(&mut body, 2);
    push_uleb(&mut body, 0);

    emit_local_get(&mut body, loc_i);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 4);
    body.push(OP_I32_ADD);
    emit_local_set(&mut body, loc_i);
    body.push(OP_BR);
    push_uleb(&mut body, 0);
    body.push(OP_END);
    body.push(OP_END);

    // Scalar tail loop for remaining `count & 3` points.
    body.push(OP_BLOCK);
    body.push(0x40);
    body.push(OP_LOOP);
    body.push(0x40);
    emit_local_get(&mut body, loc_i);
    emit_local_get(&mut body, 4);
    body.push(OP_I32_GE_U);
    body.push(OP_BR_IF);
    push_uleb(&mut body, 1);

    emit_local_get(&mut body, loc_i);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 2);
    body.push(OP_I32_SHL);
    emit_local_set(&mut body, loc_boff);

    for (param, dst_v) in [(0u32, loc_vx), (1u32, loc_vy), (2u32, loc_vz)] {
        emit_local_get(&mut body, param);
        emit_local_get(&mut body, loc_boff);
        body.push(OP_I32_ADD);
        body.push(OP_F32_LOAD);
        push_uleb(&mut body, 2);
        push_uleb(&mut body, 0);
        emit_simd(&mut body, SIMD_F32X4_SPLAT);
        emit_local_set(&mut body, dst_v);
    }

    body.extend_from_slice(&op_body);

    emit_local_get(&mut body, 3);
    emit_local_get(&mut body, loc_boff);
    body.push(OP_I32_ADD);
    emit_local_get(&mut body, vreg_base + out_reg as u32);
    emit_simd(&mut body, SIMD_F32X4_EXTRACT_LANE);
    body.push(0);
    body.push(OP_F32_STORE);
    push_uleb(&mut body, 2);
    push_uleb(&mut body, 0);

    emit_local_get(&mut body, loc_i);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 1);
    body.push(OP_I32_ADD);
    emit_local_set(&mut body, loc_i);
    body.push(OP_BR);
    push_uleb(&mut body, 0);
    body.push(OP_END);
    body.push(OP_END);

    body.push(OP_END);

    let mut wasm = Vec::with_capacity(body.len() + 128);
    wasm.extend_from_slice(b"\0asm\x01\0\0\0");

    // Type 0: (i32, i32, i32, i32, i32) -> ()
    let mut sec_type = Vec::new();
    push_uleb(&mut sec_type, 1);
    sec_type.extend_from_slice(&[0x60, 5, VAL_I32, VAL_I32, VAL_I32, VAL_I32, VAL_I32, 0]);
    push_section(&mut wasm, SEC_TYPE, &sec_type);

    // Import shared non-shared `("deck", "memory")` (ZERO private per-Tape memory!).
    let mut sec_imp = Vec::new();
    push_uleb(&mut sec_imp, 1);
    push_str(&mut sec_imp, "deck");
    push_str(&mut sec_imp, "memory");
    sec_imp.push(0x02);
    sec_imp.push(0x00);
    push_uleb(&mut sec_imp, min_mem_pages.max(1));
    push_section(&mut wasm, SEC_IMPORT, &sec_imp);

    let mut sec_fn = Vec::new();
    push_uleb(&mut sec_fn, 1);
    push_uleb(&mut sec_fn, 0);
    push_section(&mut wasm, SEC_FUNCTION, &sec_fn);

    let mut sec_exp = Vec::new();
    push_uleb(&mut sec_exp, 1);
    push_str(&mut sec_exp, "eval_batch");
    sec_exp.push(0x00);
    push_uleb(&mut sec_exp, 0);
    push_section(&mut wasm, SEC_EXPORT, &sec_exp);

    let mut sec_code = Vec::new();
    push_uleb(&mut sec_code, 1);
    push_uleb(&mut sec_code, body.len() as u32);
    sec_code.extend_from_slice(&body);
    push_section(&mut wasm, SEC_CODE, &sec_code);

    Ok(wasm)
}

/// Emits a `< 1.5 KiB` standalone WASM-SIMD128 `MODAL16` symplectic audio resonator module for
/// `AudioWorklet` (`docs/plans/tape-native-architecture.md` Rule 7 & §5.2.1).
///
/// Layout in its private `1`-page (`64 KiB`) memory (transferred via `port.postMessage`):
/// - `0..64`: `s[16]` (`f32`), `64..128`: `c[16]` (`f32`), `128..192`: `w[16]` (`f32`),
///   `192..256`: `d[16]` (`f32`), `256..320`: `gain[16]` (`f32`), `512..1024`: `out[128]` (`f32`).
/// Exports `memory` and `step_quantum(n_samples: i32)`.
pub fn compile_modal16_audio_wasm() -> Vec<u8> {
    // Param 0: n_samples (i32)
    // Locals: 1=sample_i (i32), 2=bank_off (i32), 3=acc (v128), 4=vs (v128), 5=vc (v128), 6=vw (v128), 7=vd (v128)
    let mut body = Vec::with_capacity(512);
    push_uleb(&mut body, 2);
    push_uleb(&mut body, 2);
    body.push(VAL_I32);
    push_uleb(&mut body, 5);
    body.push(VAL_V128);

    // Outer sample loop: for sample_i in 0..n_samples
    body.push(OP_BLOCK);
    body.push(0x40);
    body.push(OP_LOOP);
    body.push(0x40);
    emit_local_get(&mut body, 1);
    emit_local_get(&mut body, 0);
    body.push(OP_I32_GE_U);
    body.push(OP_BR_IF);
    push_uleb(&mut body, 1);

    emit_v128_splat_f32(&mut body, 0.0);
    emit_local_set(&mut body, 3); // acc = [0,0,0,0]

    // Unrolled 4 x f32x4 = 16 symplectic modal resonators (`bank_off = 0, 16, 32, 48`).
    for bank in 0u32..4 {
        let off = bank * 16;
        // vs = load(0 + off), vc = load(64 + off), vw = load(128 + off), vd = load(192 + off)
        for (base, loc) in [(0u32, 4u32), (64, 5), (128, 6), (192, 7)] {
            body.push(OP_I32_CONST);
            push_sleb(&mut body, (base + off) as i32);
            emit_simd(&mut body, SIMD_V128_LOAD);
            push_uleb(&mut body, 2);
            push_uleb(&mut body, 0);
            emit_local_set(&mut body, loc);
        }
        // sn = (vs + vw * vc) * vd
        emit_local_get(&mut body, 4);
        emit_local_get(&mut body, 6);
        emit_local_get(&mut body, 5);
        emit_simd(&mut body, SIMD_F32X4_MUL);
        emit_simd(&mut body, SIMD_F32X4_ADD);
        emit_local_get(&mut body, 7);
        emit_simd(&mut body, SIMD_F32X4_MUL);
        emit_local_set(&mut body, 4);

        // cn = (vc - vw * sn) * vd
        emit_local_get(&mut body, 5);
        emit_local_get(&mut body, 6);
        emit_local_get(&mut body, 4);
        emit_simd(&mut body, SIMD_F32X4_MUL);
        emit_simd(&mut body, SIMD_F32X4_SUB);
        emit_local_get(&mut body, 7);
        emit_simd(&mut body, SIMD_F32X4_MUL);
        emit_local_set(&mut body, 5);

        // Store updated sn, cn
        for (base, loc) in [(0u32, 4u32), (64, 5)] {
            body.push(OP_I32_CONST);
            push_sleb(&mut body, (base + off) as i32);
            emit_local_get(&mut body, loc);
            emit_simd(&mut body, SIMD_V128_STORE);
            push_uleb(&mut body, 2);
            push_uleb(&mut body, 0);
        }

        // acc += sn * gain
        emit_local_get(&mut body, 3);
        emit_local_get(&mut body, 4);
        body.push(OP_I32_CONST);
        push_sleb(&mut body, (256 + off) as i32);
        emit_simd(&mut body, SIMD_V128_LOAD);
        push_uleb(&mut body, 2);
        push_uleb(&mut body, 0);
        emit_simd(&mut body, SIMD_F32X4_MUL);
        emit_simd(&mut body, SIMD_F32X4_ADD);
        emit_local_set(&mut body, 3);
    }

    // Horizontal sum of 4 lanes -> store to out[sample_i] at byte offset 512 + sample_i * 4.
    emit_local_get(&mut body, 1);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 2);
    body.push(OP_I32_SHL);
    for lane in 0u8..4 {
        emit_local_get(&mut body, 3);
        emit_simd(&mut body, SIMD_F32X4_EXTRACT_LANE);
        body.push(lane);
        if lane > 0 {
            body.push(0x92); // f32.add
        }
    }
    body.push(OP_F32_STORE);
    push_uleb(&mut body, 2);
    push_uleb(&mut body, 512);

    emit_local_get(&mut body, 1);
    body.push(OP_I32_CONST);
    push_sleb(&mut body, 1);
    body.push(OP_I32_ADD);
    emit_local_set(&mut body, 1);
    body.push(OP_BR);
    push_uleb(&mut body, 0);
    body.push(OP_END);
    body.push(OP_END);
    body.push(OP_END);

    let mut wasm = Vec::with_capacity(body.len() + 96);
    wasm.extend_from_slice(b"\0asm\x01\0\0\0");

    let mut sec_type = Vec::new();
    push_uleb(&mut sec_type, 1);
    sec_type.extend_from_slice(&[0x60, 1, VAL_I32, 0]);
    push_section(&mut wasm, SEC_TYPE, &sec_type);

    let mut sec_fn = Vec::new();
    push_uleb(&mut sec_fn, 1);
    push_uleb(&mut sec_fn, 0);
    push_section(&mut wasm, SEC_FUNCTION, &sec_fn);

    let mut sec_mem = Vec::new();
    push_uleb(&mut sec_mem, 1);
    sec_mem.push(0x00);
    push_uleb(&mut sec_mem, 1); // 64 KiB
    push_section(&mut wasm, SEC_MEMORY, &sec_mem);

    let mut sec_exp = Vec::new();
    push_uleb(&mut sec_exp, 2);
    push_str(&mut sec_exp, "memory");
    sec_exp.push(0x02);
    push_uleb(&mut sec_exp, 0);
    push_str(&mut sec_exp, "step_quantum");
    sec_exp.push(0x00);
    push_uleb(&mut sec_exp, 0);
    push_section(&mut wasm, SEC_EXPORT, &sec_exp);

    let mut sec_code = Vec::new();
    push_uleb(&mut sec_code, 1);
    push_uleb(&mut sec_code, body.len() as u32);
    sec_code.extend_from_slice(&body);
    push_section(&mut wasm, SEC_CODE, &sec_code);

    wasm
}
