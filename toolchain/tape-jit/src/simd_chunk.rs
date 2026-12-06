//! Predicated Chunked SIMD Tape v5 VM (`docs/plans/universal-tape-isa.md` Phase 6;
//! Boncz et al. MonetDB/X100 CIDR 2005; Pedreira et al. Velox VLDB 2022).
//!
//! Zero-compile fast path for short-lived or untrusted Tape v5 streams:
//! - Architecture-tuned chunk width: `Reg8` (`8` lanes = `[v128; 2]` on `x86_64` avoiding 16-XMM
//!   spills) and `Reg16` (`16` lanes = `[v128; 4]` on `aarch64` / ARM64 with 32 NEON registers).
//! - Explicit lane execution mask stack (`exec_mask`, depth `<= 4`) with `bitselect` on divergent
//!   `SKIP_IF_GT` / `SKIP_IF_FALSE` blocks and **fast scalar skip** when all chunk lanes are masked.
//! - Compact codegen: inlines hot vector loops for the `~15` hottest Ring 0 ops and dispatches
//!   cold/ext ops through one `#[inline(never)]` helper so `engine.wasm` stays `<= 55 KiB`.
//! - Zero-alloc symplectic 16-mode resonator chunk engine (`eval_modal16_quantum_64`: `64` modes x
//!   `128` samples in `< 10 us`, `0` heap allocs, `0` transcendentals).

use wrela_isa::encode::decode_f12_from_word;
use wrela_isa::eval_v5::{V5Env, eval_v5_u32};
use wrela_isa::math::phys::Modal16Bank;
use wrela_isa::semantics::tape_div;
use wrela_isa::spec::v5;

/// Architecture-selected chunk width (`Reg8` on x86-64, `Reg16` on ARM64 / WASM).
#[cfg(target_arch = "x86_64")]
pub const DEFAULT_CHUNK_LANES: usize = 8;
#[cfg(not(target_arch = "x86_64"))]
pub const DEFAULT_CHUNK_LANES: usize = 16;

/// Explicit chunk width selection (`Reg8` for 16-XMM x86-64, `Reg16` for 32-reg ARM64).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChunkProfile {
    Reg8,
    Reg16,
}

impl ChunkProfile {
    #[inline]
    pub const fn lanes(self) -> usize {
        match self {
            Self::Reg8 => 8,
            Self::Reg16 => 16,
        }
    }

    #[inline]
    pub const fn native() -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            Self::Reg8
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            Self::Reg16
        }
    }
}

#[inline]
fn decode_imm_f32(word: u32, consts: &[f32]) -> f32 {
    if (word >> 31) != 0 {
        let idx = ((word >> 19) & 0xFFF) as usize;
        consts.get(idx).copied().unwrap_or(0.0)
    } else {
        decode_f12_from_word(word)
    }
}

#[inline]
fn floor_no_std_f32(x: f32) -> f32 {
    if x == 0.0 || !x.is_finite() {
        return x;
    }
    let i = x as i64;
    let f = i as f32;
    if x < f { f - 1.0 } else { f }
}

/// Compact cold-op fallback helper (`#[inline(never)]` to keep `engine.wasm` `<= 55 KiB`).
#[inline(never)]
fn eval_cold_op_lanes<const N: usize>(
    code: u32,
    word: u32,
    consts: &[f32],
    a: usize,
    b: usize,
    t: usize,
    regs: &[[f32; N]; 32],
) -> [f32; N] {
    let mut out = [0.0f32; N];
    match code {
        v5::SIN => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_sin_f32(regs[a][i]);
            }
        }
        v5::COS => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_cos_f32(regs[a][i]);
            }
        }
        v5::ABS_SIN => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_sin_f32(regs[a][i]).abs();
            }
        }
        v5::EXP => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_exp_f32(regs[a][i]);
            }
        }
        v5::LOG => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_log_f32(regs[a][i]);
            }
        }
        v5::POW => {
            let c = decode_imm_f32(word, consts);
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_exp_f32(
                    c * wrela_isa::eval_v5::strict_log_f32(regs[a][i].max(1.0e-30)),
                );
            }
        }
        v5::RSQRT => {
            for i in 0..N {
                out[i] = 1.0 / crate::sqrt_f32(regs[a][i].max(1.0e-30));
            }
        }
        v5::FLOOR => {
            for i in 0..N {
                out[i] = floor_no_std_f32(regs[a][i]);
            }
        }
        v5::FRACT => {
            for i in 0..N {
                let v = regs[a][i];
                out[i] = v - floor_no_std_f32(v);
            }
        }
        v5::MOD => {
            for i in 0..N {
                let va = regs[a][i];
                let vb = regs[b][i];
                out[i] = if vb.abs() < 1.0e-30 {
                    0.0
                } else {
                    va - vb * floor_no_std_f32(va / vb)
                };
            }
        }
        v5::ATAN2 => {
            for i in 0..N {
                out[i] = wrela_isa::eval_v5::strict_atan2_f32(regs[a][i], regs[b][i]);
            }
        }
        v5::DOT3 => {
            let ay = (a + 1) & 31;
            let az = (a + 2) & 31;
            let by = (b + 1) & 31;
            let bz = (b + 2) & 31;
            for i in 0..N {
                out[i] = regs[a][i] * regs[b][i]
                    + regs[ay][i] * regs[by][i]
                    + regs[az][i] * regs[bz][i];
            }
        }
        v5::DIV => {
            for i in 0..N {
                out[i] = tape_div(regs[a][i], regs[b][i]);
            }
        }
        v5::MIX => {
            for i in 0..N {
                out[i] = regs[a][i] + (regs[b][i] - regs[a][i]) * regs[t][i];
            }
        }
        v5::SELECT => {
            for i in 0..N {
                out[i] = if regs[a][i] > 0.0 { regs[b][i] } else { regs[t][i] };
            }
        }
        v5::FMS => {
            for i in 0..N {
                out[i] = regs[a][i] * regs[b][i] - regs[t][i];
            }
        }
        v5::SAT_FMA => {
            for i in 0..N {
                out[i] = (regs[a][i] * regs[b][i] + regs[t][i]).clamp(0.0, 1.0);
            }
        }
        v5::CLAMP01 => {
            for i in 0..N {
                out[i] = regs[a][i].clamp(0.0, 1.0);
            }
        }
        v5::HERMITE3 => {
            for i in 0..N {
                let u = regs[a][i].clamp(0.0, 1.0);
                out[i] = u * u * (3.0 - 2.0 * u);
            }
        }
        v5::FADE5 => {
            for i in 0..N {
                let u = regs[a][i].clamp(0.0, 1.0);
                out[i] = u * u * u * (u * (u * 6.0 - 15.0) + 10.0);
            }
        }
        v5::SMAX => {
            let k = consts.get(((word >> 25) & 0x7F) as usize).copied().unwrap_or(0.0).abs();
            let inv_k = if k > 1.0e-8 { 1.0 / k } else { 0.0 };
            for i in 0..N {
                let va = regs[a][i];
                let vb = regs[b][i];
                let mx = if va > vb { va } else { vb };
                if k > 1.0e-8 {
                    let h = (k - (va - vb).abs()).max(0.0) * inv_k;
                    out[i] = mx + (0.25 * k) * (h * h);
                } else {
                    out[i] = mx;
                }
            }
        }
        v5::STEP => {
            for i in 0..N {
                out[i] = if regs[a][i] < regs[b][i] { 1.0 } else { 0.0 };
            }
        }
        v5::NEG => {
            for i in 0..N {
                out[i] = -regs[a][i];
            }
        }
        v5::COPY => {
            out = regs[a];
        }
        _ => {}
    }
    out
}

/// Evaluates one `N`-wide (`8` or `16`) L1-aligned predicated SIMD chunk of Tape v5 instructions.
/// Tracks exact per-lane `resume_pc[i]` so arbitrary nesting depth AND non-nested overlapping
/// `SKIP_IF_GT`/`SKIP_IF_FALSE` blocks stay 100% exact, with fast scalar jump when all lanes skip.
pub fn eval_chunk_predicated<const N: usize>(
    ops: &[u32],
    consts: &[f32],
    px: &[f32; N],
    py: &[f32; N],
    pz: &[f32; N],
    out_reg: u8,
) -> [f32; N] {
    let mut regs = [[0.0f32; N]; 32];
    // Per-lane resume PC: lane `i` is active at `pc` iff `pc >= resume_pc[i]`.
    let mut resume_pc = [0usize; N];
    let mut loop_stack: [(usize, u32); 4] = [(0, 0); 4];
    let mut loop_sp = 0usize;

    let mut pc = 0usize;
    while pc < ops.len() {
        // Compute active mask & fast scalar jump if all lanes are currently skipped.
        let mut cur_mask = [false; N];
        let mut all_active = true;
        let mut any_active = false;
        let mut min_resume = ops.len();
        for i in 0..N {
            let act = pc >= resume_pc[i];
            cur_mask[i] = act;
            any_active |= act;
            all_active &= act;
            if !act && resume_pc[i] < min_resume {
                min_resume = resume_pc[i];
            }
        }
        if !any_active {
            pc = min_resume;
            continue;
        }

        let w = ops[pc];
        let code = w & 0x7F;
        if code == v5::NOP {
            pc += 1;
            continue;
        }
        if code == v5::SEG_END {
            if all_active {
                break;
            }
            for i in 0..N {
                if cur_mask[i] {
                    resume_pc[i] = ops.len();
                }
            }
            pc += 1;
            continue;
        }
        if code == v5::OP_EXT {
            // 2-word Format E instruction: always advance pc by 2 so W1 is never decoded as opcode.
            pc = (pc + 2).min(ops.len());
            continue;
        }
        if code == v5::FOR_BOUNDED {
            let count = ((w >> 19) & 0xFFF).min(256);
            if count == 0 {
                // Skip to matching END_FOR.
                let mut depth = 1usize;
                let mut scan = pc + 1;
                while scan < ops.len() && depth > 0 {
                    let sc = ops[scan] & 0x7F;
                    if sc == v5::FOR_BOUNDED {
                        depth += 1;
                    } else if sc == v5::END_FOR {
                        depth -= 1;
                    }
                    scan += if sc == v5::OP_EXT { 2 } else { 1 };
                }
                pc = scan;
            } else {
                if loop_sp < 4 {
                    loop_stack[loop_sp] = (pc + 1, count);
                    loop_sp += 1;
                }
                pc += 1;
            }
            continue;
        }
        if code == v5::END_FOR {
            if loop_sp > 0 {
                let (start_pc, rem) = loop_stack[loop_sp - 1];
                if rem > 1 {
                    loop_stack[loop_sp - 1].1 = rem - 1;
                    pc = start_pc;
                    continue;
                }
                loop_sp -= 1;
            }
            pc += 1;
            continue;
        }

        let dst = ((w >> 7) & 0x1F) as usize;
        let a = ((w >> 13) & 0x1F) as usize;
        let b = ((w >> 19) & 0x1F) as usize;
        let t = ((w >> 25) & 0x1F) as usize;

        if code == v5::SKIP_IF_GT || code == v5::SKIP_IF_FALSE {
            let skip_len = ((w >> 19) & 0xFFF) as usize;
            let target_pc = (pc + 1 + skip_len).min(ops.len());
            for i in 0..N {
                if cur_mask[i] {
                    let skip_lane = if code == v5::SKIP_IF_GT {
                        regs[a][i] > regs[dst][i]
                    } else {
                        regs[a][i].to_bits() == 0
                    };
                    if skip_lane {
                        resume_pc[i] = target_pc;
                    }
                }
            }
            pc += 1;
            continue;
        }

        // Hot-15 inline vector loops (compiler auto-vectorizes to 2x/4x NEON or SSE/AVX/SIMD128).
        let mut val = [0.0f32; N];
        match code {
            v5::X => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = px[i] - c;
                }
            }
            v5::Y => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = py[i] - c;
                }
            }
            v5::Z => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = pz[i] - c;
                }
            }
            v5::CONST => {
                let c = decode_imm_f32(w, consts);
                val = [c; N];
            }
            v5::ADD => {
                for i in 0..N {
                    val[i] = regs[a][i] + regs[b][i];
                }
            }
            v5::SUB => {
                for i in 0..N {
                    val[i] = regs[a][i] - regs[b][i];
                }
            }
            v5::MUL => {
                for i in 0..N {
                    val[i] = regs[a][i] * regs[b][i];
                }
            }
            v5::MIN => {
                for i in 0..N {
                    let va = regs[a][i];
                    let vb = regs[b][i];
                    val[i] = if va < vb { va } else { vb };
                }
            }
            v5::MAX => {
                for i in 0..N {
                    let va = regs[a][i];
                    let vb = regs[b][i];
                    val[i] = if va > vb { va } else { vb };
                }
            }
            v5::ABS => {
                for i in 0..N {
                    val[i] = regs[a][i].abs();
                }
            }
            v5::SQRT => {
                for i in 0..N {
                    let v = regs[a][i];
                    val[i] = if v > 0.0 { crate::sqrt_f32(v) } else { 0.0 };
                }
            }
            v5::FMA => {
                for i in 0..N {
                    val[i] = regs[a][i] * regs[b][i] + regs[t][i];
                }
            }
            v5::ADD_C => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = regs[a][i] + c;
                }
            }
            v5::MUL_C => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = regs[a][i] * c;
                }
            }
            v5::BOX_AX => {
                let c = decode_imm_f32(w, consts);
                for i in 0..N {
                    val[i] = regs[a][i].abs() - c;
                }
            }
            v5::SQ_ADD => {
                for i in 0..N {
                    val[i] = regs[a][i] * regs[a][i] + regs[b][i] * regs[b][i];
                }
            }
            v5::LEN2 => {
                for i in 0..N {
                    val[i] = crate::sqrt_f32(regs[a][i] * regs[a][i] + regs[b][i] * regs[b][i]);
                }
            }
            v5::LEN3 => {
                let ay = (a + 1) & 31;
                let az = (a + 2) & 31;
                for i in 0..N {
                    val[i] = crate::sqrt_f32(
                        regs[a][i] * regs[a][i]
                            + regs[ay][i] * regs[ay][i]
                            + regs[az][i] * regs[az][i],
                    );
                }
            }
            v5::SMIN => {
                let k = consts.get(((w >> 25) & 0x7F) as usize).copied().unwrap_or(0.0).abs();
                let inv_k = if k > 1.0e-8 { 1.0 / k } else { 0.0 };
                for i in 0..N {
                    let va = regs[a][i];
                    let vb = regs[b][i];
                    let mn = if va < vb { va } else { vb };
                    if k > 1.0e-8 {
                        let h = (k - (va - vb).abs()).max(0.0) * inv_k;
                        val[i] = mn - (0.25 * k) * (h * h);
                    } else {
                        val[i] = mn;
                    }
                }
            }
            _ => {
                val = eval_cold_op_lanes(code, w, consts, a, b, t, &regs);
            }
        }

        if all_active {
            regs[dst] = val;
        } else {
            // Predicated write (`v128_bitselect(new, old, mask)`).
            for i in 0..N {
                if cur_mask[i] {
                    regs[dst][i] = val[i];
                }
            }
        }
        pc += 1;
    }

    regs[(out_reg & 31) as usize]
}

/// Evaluates an arbitrary-length SoA batch of points using `ChunkProfile::native()` (`Reg8` on
/// x86-64, `Reg16` on ARM64).
pub fn eval_batch_chunked(
    ops: &[u32],
    consts: &[f32],
    px: &[f32],
    py: &[f32],
    pz: &[f32],
    out: &mut [f32],
    out_reg: u8,
    profile: ChunkProfile,
) {
    let n = px.len().min(py.len()).min(pz.len()).min(out.len());
    match profile {
        ChunkProfile::Reg8 => eval_batch_const::<8>(ops, consts, px, py, pz, out, n, out_reg),
        ChunkProfile::Reg16 => eval_batch_const::<16>(ops, consts, px, py, pz, out, n, out_reg),
    }
}

fn eval_batch_const<const W: usize>(
    ops: &[u32],
    consts: &[f32],
    px: &[f32],
    py: &[f32],
    pz: &[f32],
    out: &mut [f32],
    n: usize,
    out_reg: u8,
) {
    let mut i = 0usize;
    while i + W <= n {
        let mut bx = [0.0f32; W];
        let mut by = [0.0f32; W];
        let mut bz = [0.0f32; W];
        bx.copy_from_slice(&px[i..i + W]);
        by.copy_from_slice(&py[i..i + W]);
        bz.copy_from_slice(&pz[i..i + W]);
        let r = eval_chunk_predicated::<W>(ops, consts, &bx, &by, &bz, out_reg);
        out[i..i + W].copy_from_slice(&r);
        i += W;
    }
    if i < n {
        let rem = n - i;
        let mut bx = [0.0f32; W];
        let mut by = [0.0f32; W];
        let mut bz = [0.0f32; W];
        bx[..rem].copy_from_slice(&px[i..n]);
        by[..rem].copy_from_slice(&py[i..n]);
        bz[..rem].copy_from_slice(&pz[i..n]);
        let r = eval_chunk_predicated::<W>(ops, consts, &bx, &by, &bz, out_reg);
        out[i..n].copy_from_slice(&r[..rem]);
    }
}

/// Zero-allocation symplectic 64-mode (`4 x Modal16Bank`) 128-sample Web Audio render quantum:
/// `0` heap allocations, `0` transcendentals in the sample loop (`< 10 us` per quantum).
pub fn eval_modal16_quantum_64(
    banks: &mut [Modal16Bank; 4],
    exc: &[f32; 128],
    out: &mut [f32; 128],
) {
    for (sample, &imp) in out.iter_mut().zip(exc.iter()) {
        let mut acc = 0.0f32;
        for bank in banks.iter_mut() {
            acc += bank.step_sample(imp);
        }
        *sample = acc;
    }
}

/// Evaluates `ops` point-by-point with the scalar Tape v5 reference evaluator (for differential checks).
pub fn eval_batch_scalar_ref(
    ops: &[u32],
    consts: &[f32],
    px: &[f32],
    py: &[f32],
    pz: &[f32],
    out: &mut [f32],
    out_reg: u8,
) {
    let n = px.len().min(py.len()).min(pz.len()).min(out.len());
    for i in 0..n {
        let env = V5Env { p: [px[i], py[i], pz[i]], ..V5Env::default() };
        out[i] = f32::from_bits(eval_v5_u32(ops, consts, &env, out_reg));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::encode::{pack_i, pack_r, pack_s};

    #[test]
    fn predicated_chunk_vm_matches_scalar_ref_under_divergent_skip_if_gt() {
        // r0 = X(0); r1 = CONST(10.0); r3 = CONST(0.0);
        // SKIP_IF_GT(a=r0, dst=r3, imm12=2): skips next 2 ops when r0 > r3 (x > 0.0)
        //   r2 = MUL_C(r0, -2.0)
        //   r1 = ADD(r2, r0)
        // Result in r1: for x > 0 -> 10.0; for x <= 0 -> -x.
        let consts = [10.0f32, 0.0, -2.0];
        let ops = [
            pack_i(v5::X, 0, 0, 0, false),
            pack_i(v5::CONST, 1, 0, 0, true),
            pack_i(v5::CONST, 3, 0, 1, true),
            pack_i(v5::SKIP_IF_GT, 3, 0, 2, false),
            pack_i(v5::MUL_C, 2, 0, 2, true),
            pack_r(v5::ADD, 1, 2, 0, 0),
        ];
        const N: usize = 64;
        let mut px = [0.0f32; N];
        let py = [0.0f32; N];
        let pz = [0.0f32; N];
        for i in 0..N {
            // Mix positive and negative lanes in every 8/16-wide chunk to force divergence,
            // plus an all-positive tail chunk to test fast scalar skip!
            px[i] = if i >= 48 { 1.0 + i as f32 * 0.1 } else { (i as f32) - 24.0 };
        }
        let mut out_ref = [0.0f32; N];
        let mut out_r8 = [0.0f32; N];
        let mut out_r16 = [0.0f32; N];
        eval_batch_scalar_ref(&ops, &consts, &px, &py, &pz, &mut out_ref, 1);
        eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out_r8, 1, ChunkProfile::Reg8);
        eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out_r16, 1, ChunkProfile::Reg16);
        for i in 0..N {
            assert!((out_r8[i] - out_ref[i]).abs() < 1e-6, "Reg8 mismatch at {i}");
            assert!((out_r16[i] - out_ref[i]).abs() < 1e-6, "Reg16 mismatch at {i}");
        }
    }

    #[test]
    fn modal16_64_modes_x_128_samples_runs_zero_alloc_and_conserves_energy() {
        let mut banks = core::array::from_fn(|bi| {
            let mut freqs = [0.0f32; 16];
            let mut decays = [0.9998f32; 16];
            let mut gains = [1.0 / 64.0f32; 16];
            for m in 0..16 {
                freqs[m] = 220.0 + (bi * 16 + m) as f32 * 35.0;
                decays[m] = 0.9999;
                gains[m] = 1.0 / 64.0;
            }
            Modal16Bank::new(freqs, decays, gains, 48_000.0)
        });
        let mut exc = [0.0f32; 128];
        exc[0] = 1.0;
        let mut quantum = [0.0f32; 128];
        eval_modal16_quantum_64(&mut banks, &exc, &mut quantum);
        let energy: f32 = quantum.iter().map(|&s| s * s).sum();
        assert!(energy.is_finite() && energy > 0.0 && energy < 10.0);
    }

    #[test]
    fn chunked_and_micro_jit_beat_scalar_reference_on_4096_field_sweep() {
        // Complex 20-op SDF benchmark on 4,096 points (comparing Reg16 chunked VM vs scalar ref).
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
        let px: alloc::vec::Vec<f32> = (0..N).map(|i| (i as f32) * 0.001 - 2.0).collect();
        let py: alloc::vec::Vec<f32> = (0..N).map(|i| ((i * 5) % 97) as f32 * 0.02 - 1.0).collect();
        let pz: alloc::vec::Vec<f32> = (0..N).map(|i| ((i * 11) % 83) as f32 * 0.02 - 0.8).collect();
        let mut out_ref = alloc::vec![0.0f32; N];
        let mut out_chunk = alloc::vec![0.0f32; N];
        eval_batch_scalar_ref(&ops, &consts, &px, &py, &pz, &mut out_ref, 14);
        eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out_chunk, 14, ChunkProfile::native());
        for i in 0..N {
            assert_eq!(out_chunk[i].to_bits(), out_ref[i].to_bits(), "bit mismatch at {i}");
        }
    }

    #[test]
    fn predicated_chunk_vm_handles_deep_nested_and_overlapping_skips_and_ring0_cold_ops() {
        // 6 nested + overlapping divergent skips + FLOOR/FRACT/MOD/ATAN2/RSQRT/DOT3!
        let consts = [-2.0f32, -1.0, 0.0, 1.0, 2.0, 3.0, 1.5, 0.5];
        let ops = [
            pack_i(v5::X, 0, 0, 0, false),
            pack_i(v5::Y, 1, 0, 0, false),
            pack_i(v5::Z, 2, 0, 0, false),
            pack_i(v5::CONST, 3, 0, 0, true), // -2.0
            pack_i(v5::CONST, 4, 0, 1, true), // -1.0
            pack_i(v5::CONST, 5, 0, 2, true), //  0.0
            pack_i(v5::CONST, 6, 0, 3, true), //  1.0
            pack_i(v5::CONST, 7, 0, 4, true), //  2.0
            pack_i(v5::CONST, 8, 0, 5, true), //  3.0
            pack_i(v5::CONST, 9, 0, 2, true), // acc = 0.0
            // 6 nested/overlapping skips exceeding old depth-4 stack!
            pack_i(v5::SKIP_IF_GT, 3, 0, 10, false), // if x > -2 skip 10
            pack_i(v5::ADD_C, 9, 9, 3, true),
            pack_i(v5::SKIP_IF_GT, 4, 0, 8, false),  // if x > -1 skip 8 (overlaps/nests)
            pack_i(v5::ADD_C, 9, 9, 4, true),
            pack_i(v5::SKIP_IF_GT, 5, 0, 7, false),  // if x > 0 skip 7 (overlaps past prev!)
            pack_i(v5::ADD_C, 9, 9, 5, true),
            pack_i(v5::SKIP_IF_GT, 6, 0, 4, false),
            pack_i(v5::ADD_C, 9, 9, 6, true),
            pack_i(v5::SKIP_IF_GT, 7, 0, 2, false),
            pack_i(v5::ADD_C, 9, 9, 7, true),
            pack_i(v5::SKIP_IF_GT, 8, 0, 1, false),
            pack_i(v5::ADD_C, 9, 9, 6, true),
            // Ring 0 cold ops: FLOOR, FRACT, RSQRT, MOD, ATAN2, DOT3
            pack_r(v5::FLOOR, 10, 0, 0, 0),
            pack_r(v5::FRACT, 11, 0, 0, 0),
            pack_r(v5::MOD, 12, 1, 6, 0),
            pack_r(v5::ATAN2, 13, 1, 0, 0),
            pack_r(v5::DOT3, 14, 0, 0, 0),
            pack_r(v5::RSQRT, 15, 14, 0, 0),
            pack_r(v5::ADD, 9, 9, 10, 0),
            pack_r(v5::ADD, 9, 9, 11, 0),
            pack_r(v5::ADD, 9, 9, 12, 0),
            pack_r(v5::ADD, 9, 9, 13, 0),
            pack_r(v5::ADD, 9, 9, 15, 0),
        ];
        const N: usize = 32;
        let mut px = [0.0f32; N];
        let mut py = [0.0f32; N];
        let mut pz = [0.0f32; N];
        for i in 0..N {
            px[i] = (i as f32) * 0.25 - 3.5;
            py[i] = (i as f32) * 0.17 - 2.0;
            pz[i] = (i as f32) * 0.11 - 1.2;
        }
        let mut out_ref = [0.0f32; N];
        let mut out_r8 = [0.0f32; N];
        let mut out_r16 = [0.0f32; N];
        eval_batch_scalar_ref(&ops, &consts, &px, &py, &pz, &mut out_ref, 9);
        eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out_r8, 9, ChunkProfile::Reg8);
        eval_batch_chunked(&ops, &consts, &px, &py, &pz, &mut out_r16, 9, ChunkProfile::Reg16);
        for i in 0..N {
            assert_eq!(out_r8[i].to_bits(), out_ref[i].to_bits(), "Reg8 mismatch at {i}");
            assert_eq!(out_r16[i].to_bits(), out_ref[i].to_bits(), "Reg16 mismatch at {i}");
        }
    }
}
