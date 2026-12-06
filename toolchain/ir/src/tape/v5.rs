//! Tape ISA v5 Compiler & Giant-Tape `SPILL_LD_ST` Register Spiller
//! (`docs/plans/universal-tape-isa.md` Phase 1).
//!
//! Compiles arbitrary scheduled Tape streams — including legacy 64-bit ops (`MOD_CELL`,
//! `MOD_POLAR`, `FBM3`, `MAT4_ACT` -> lane-aligned `{0, 2}` `OP_EXT`), `WX/WY/WZ` -> `ENV(6..8)`,
//! tape-relative `CALL_SUBTAPE`, and `> 64`-reg giant tapes (`SCENE 21`'s `6` giant tapes) via
//! explicit compiler-scheduled `SPILL_LD_ST` into `<= 64` 6-bit GP registers — into certified
//! Tape ISA v5 `vec4u` streams (`FLAG_TAPE_V5`).

use std::collections::HashMap;
use wrela_isa::certify::{CertConfig, CertError, CertSummary, certify_v5_program};
use wrela_isa::encode::{encode_f12_v5, pack_c, pack_e, pack_i, pack_m, pack_p, pack_quads, pack_r, pack_s};
use wrela_isa::spec::{CapBits, env, ext, v3, v5};

/// Compiled Tape ISA v5 stream ready for certification, `.wtape` v2 bundling, or GPU upload.
#[derive(Clone, Debug)]
pub struct TapeV5Program {
    pub words: Vec<u32>,
    pub quads: Vec<[u32; 4]>,
    pub consts: Vec<f32>,
    pub out_reg: u8,
    pub peak_gp_regs: u8,
    pub spill_slots_used: u8,
    pub required_caps: CapBits,
}

/// Maps a Tape v5 `ENV(slot)` index to its execution [`crate::facts::Rate`] for hoisting.
#[inline]
pub fn env_slot_rate(slot: u32) -> crate::facts::Rate {
    match slot {
        env::T_HI | env::T_LO | env::DT | env::FRAME_ID => crate::facts::Rate::Command,
        env::LID => crate::facts::Rate::Invocation,
        env::GID_X | env::GID_Y | env::GID_Z => crate::facts::Rate::Invocation,
        env::PX | env::PY | env::PZ | env::WX | env::WY | env::WZ
        | env::DIR_X | env::DIR_Y | env::DIR_Z => crate::facts::Rate::Invocation,
        _ => crate::facts::Rate::Kind, // per-object pose[] / twist[] / param[]
    }
}

/// Maps a canonical Tape v3 opcode to its primary Tape ISA v5 opcode (`0..=127`).
#[inline]
pub fn v3_to_v5_primary(code: u32) -> Option<u32> {
    Some(match code {
        v3::NEG => v5::NEG,
        v3::ABS => v5::ABS,
        v3::SQRT => v5::SQRT,
        v3::SIN => v5::SIN,
        v3::COS => v5::COS,
        v3::EXP => v5::EXP,
        v3::LOG => v5::LOG,
        v3::COPY => v5::COPY,
        v3::FLOOR => v5::FLOOR,
        v3::FRACT => v5::FRACT,
        v3::CLAMP01 => v5::CLAMP01,
        v3::FADE5 => v5::FADE5,
        v3::HERMITE3 => v5::HERMITE3,
        v3::LEN3 => v5::LEN3,
        v3::ADD => v5::ADD,
        v3::SUB => v5::SUB,
        v3::MUL => v5::MUL,
        v3::DIV => v5::DIV,
        v3::MIN => v5::MIN,
        v3::MAX => v5::MAX,
        v3::STEP => v5::STEP,
        v3::MOD => v5::MOD,
        v3::ATAN2 => v5::ATAN2,
        v3::SQ_ADD => v5::SQ_ADD,
        v3::LEN2 => v5::LEN2,
        v3::DOT3 => v5::DOT3,
        v3::BOXNOISE3 => v5::BOXNOISE3,
        v3::FOLD_SYMM => v5::FOLD_SYMM,
        v3::ABS_SIN => v5::ABS_SIN,
        v3::FMA => v5::FMA,
        v3::FMS => v5::FMS,
        v3::SAT_FMA => v5::SAT_FMA,
        v3::MIX => v5::MIX,
        v3::SELECT => v5::SELECT,
        v3::NOISE3 => v5::NOISE3,
        v3::HASH => v5::HASH,
        v3::X => v5::X,
        v3::Y => v5::Y,
        v3::Z => v5::Z,
        v3::CONST => v5::CONST,
        v3::ADD_C => v5::ADD_C,
        v3::MUL_C => v5::MUL_C,
        v3::POW => v5::POW,
        v3::BOX_AX => v5::BOX_AX,
        v3::NORM3 => v5::NORM3,
        v3::SKIP_IF_GT => v5::SKIP_IF_GT,
        v3::SKIP_IF_SCALE_LT => v5::SKIP_IF_SCALE_LT,
        v3::SMIN => v5::SMIN,
        v3::SMAX => v5::SMAX,
        v3::AFFINE_P => v5::AFFINE_P,
        v3::SMOOTHSTEP_C => v5::SMOOTHSTEP_C,
        v3::MIX_C => v5::MIX_C,
        v3::SIN_C => v5::SIN_C,
        v3::CALL_SUBTAPE | v3::RET_SUBTAPE => v5::CALL_SUBTAPE,
        _ => return None,
    })
}

/// Emits a 2-word `OP_EXT` instruction ensuring `{0, 2}` even-PC alignment (inserts `NOP` if odd).
#[inline]
pub fn emit_ext_aligned(
    words: &mut Vec<u32>,
    ext_op: u16,
    dst: u32,
    a: u32,
    flag: bool,
    b: u32,
    t: u32,
    imm20: u32,
) {
    if (words.len() & 1) != 0 {
        words.push(v5::NOP);
    }
    let [w0, w1] = pack_e(ext_op, dst, a, flag, b, t, imm20);
    words.push(w0);
    words.push(w1);
}

/// Compiles any Tape v3 instruction stream `(w0, w1)` (even giant tapes with `peak_regs > 64` or
/// legacy 64-bit-only ops `MOD_CELL`, `MOD_POLAR`, `FBM3`, `MAT4_ACT`) into a 32-bit Tape ISA v5
/// stream using compiler-scheduled `SPILL_LD_ST` when virtual registers exceed `gp_cap` (`<= 60`,
/// reserving `gp_cap..gp_cap+3` as transient reload/spill carrier registers).
pub fn compile_v3_to_v5_with_spill(
    v3_insts: &[(u32, u32)],
    existing_consts: &[f32],
    out_vreg: u32,
    gp_cap: u8,
) -> TapeV5Program {
    let cap = gp_cap.clamp(8, 64);
    let direct_limit = (cap.saturating_sub(4)) as u32; // Reserve top 4 regs as spill reload carriers
    let reload_a = direct_limit;
    let reload_b = direct_limit + 1;
    let reload_t = direct_limit + 2;
    let spill_dst = direct_limit + 3;

    let mut consts = existing_consts.to_vec();
    while consts.len() % 4 != 0 {
        consts.push(0.0);
    }
    let mut scalar_dedup: HashMap<u32, u32> = HashMap::new();
    let mut alloc_const = |consts: &mut Vec<f32>, val: f32| -> u32 {
        let bits = val.to_bits();
        if let Some(&idx) = scalar_dedup.get(&bits) {
            idx
        } else {
            let idx = consts.len() as u32;
            consts.push(val);
            scalar_dedup.insert(bits, idx);
            idx
        }
    };

    let mut words = Vec::with_capacity(v3_insts.len() + 16);
    let mut spill_map: HashMap<u32, u8> = HashMap::new();
    let mut next_spill: u8 = 0;
    let mut caps = 0u32;

    let get_or_alloc_spill = |vreg: u32, spill_map: &mut HashMap<u32, u8>, next_spill: &mut u8| -> u8 {
        *spill_map.entry(vreg).or_insert_with(|| {
            let s = *next_spill;
            *next_spill = next_spill.saturating_add(1).min(127);
            s
        })
    };

    for &(w0, w1) in v3_insts {
        let v3c = w0 & 0x7F;
        let dst_v = (w0 >> 7) & 0x1FF;
        let has_imm_w1 = matches!(
            v3c,
            v3::X
                | v3::Y
                | v3::Z
                | v3::CONST
                | v3::WX
                | v3::WY
                | v3::WZ
                | v3::ADD_C
                | v3::MUL_C
                | v3::POW
                | v3::BOX_AX
                | v3::NORM3
                | v3::SMIN
                | v3::SMAX
                | v3::AFFINE_P
                | v3::SMOOTHSTEP_C
                | v3::MIX_C
                | v3::SIN_C
                | v3::MOD_CELL
                | v3::MOD_POLAR
                | v3::FOLD_SYMM
                | v3::SKIP_IF_GT
                | v3::SKIP_IF_SCALE_LT
        );
        let (a_v, b_v, t_v) = if has_imm_w1 {
            ((w0 >> 16) & 0xFF, (w0 >> 24) & 0xFF, 0)
        } else {
            (
                ((w0 >> 16) & 0xFF) | (((w1 >> 24) & 1) << 8),
                ((w0 >> 24) & 0xFF) | (((w1 >> 25) & 1) << 8),
                w1 & 0x1FF,
            )
        };

        // Materialize spilled source operand `vreg` into `carrier` if `vreg >= direct_limit`.
        let resolve_src = |vreg: u32, carrier: u32, words: &mut Vec<u32>, spill_map: &HashMap<u32, u8>| -> u32 {
            if vreg < direct_limit {
                vreg
            } else if let Some(&slot) = spill_map.get(&vreg) {
                words.push(pack_m(v5::SPILL_LD_ST, carrier, 0, 0, slot as u32));
                carrier
            } else {
                0
            }
        };

        let dst_phys = if dst_v < direct_limit { dst_v } else { spill_dst };

        // Lower legacy 64-bit-only ops onto `OP_EXT` (`127`), lane `{0, 2}` aligned.
        match v3c {
            v3::WX | v3::WY | v3::WZ => {
                let slot = match v3c {
                    v3::WX => env::WX,
                    v3::WY => env::WY,
                    _ => env::WZ,
                };
                words.push(pack_i(v5::ENV, dst_phys, 0, slot, false));
                let c = f32::from_bits(w1);
                if c != 0.0 {
                    if let Some(imm) = encode_f12_v5(-c) {
                        words.push(pack_i(v5::ADD_C, dst_phys, dst_phys, imm, false));
                    } else {
                        let idx = alloc_const(&mut consts, -c);
                        words.push(pack_i(v5::ADD_C, dst_phys, dst_phys, idx, true));
                    }
                }
            }
            v3::MOD_CELL => {
                caps |= CapBits::GEO.0;
                let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                let c_idx = alloc_const(&mut consts, f32::from_bits(w1));
                emit_ext_aligned(&mut words, ext::MOD_CELL, dst_phys, a_p, false, b_v & 0x3F, 0, c_idx);
            }
            v3::MOD_POLAR => {
                caps |= CapBits::GEO.0;
                let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                emit_ext_aligned(&mut words, ext::MOD_POLAR, dst_phys, a_p, false, b_v & 0x3F, 0, 0);
            }
            v3::FBM3 => {
                caps |= CapBits::STOCH.0;
                let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                let b_p = resolve_src(b_v, reload_b, &mut words, &spill_map);
                let t_p = resolve_src(t_v, reload_t, &mut words, &spill_map);
                let vidx = (w1 >> 10) & 0x3FFF;
                emit_ext_aligned(&mut words, ext::FBM3_LOD, dst_phys, a_p, false, b_p, t_p, vidx);
            }
            v3::MAT4_ACT => {
                caps |= CapBits::NEURAL.0;
                let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                emit_ext_aligned(&mut words, ext::MAT4_ACT, dst_phys, a_p, false, 0, 0, w1 & 0xFFFFF);
            }
            v3::CALL_SUBTAPE => {
                let sub_off = (w1 >> 16) & 0x3FFF;
                let sub_len = w1 & 0x07FF;
                words.push(pack_c(v5::CALL_SUBTAPE, sub_off, sub_len));
                continue;
            }
            v3::RET_SUBTAPE => {
                words.push(pack_c(v5::CALL_SUBTAPE, 0, 0));
                continue;
            }
            _ => {
                let Some(v5c) = v3_to_v5_primary(v3c) else {
                    continue;
                };
                match v5c {
                    0..=47 => {
                        let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                        let b_p = if v5c >= 16 && v5c != v5::FOLD_SYMM {
                            resolve_src(b_v, reload_b, &mut words, &spill_map)
                        } else if v5c == v5::FOLD_SYMM {
                            b_v & 7
                        } else {
                            0
                        };
                        let t_p = if v5c >= 32 {
                            resolve_src(t_v, reload_t, &mut words, &spill_map)
                        } else {
                            0
                        };
                        words.push(pack_r(v5c, dst_phys, a_p, b_p, t_p));
                    }
                    64..=79 => {
                        let a_p = if v5c >= v5::ADD_C && v5c <= v5::NORM3 {
                            resolve_src(a_v, reload_a, &mut words, &spill_map)
                        } else {
                            0
                        };
                        let c = f32::from_bits(w1);
                        if let Some(imm) = encode_f12_v5(c) {
                            words.push(pack_i(v5c, dst_phys, a_p, imm, false));
                        } else {
                            let idx = alloc_const(&mut consts, c);
                            words.push(pack_i(v5c, dst_phys, a_p, idx, true));
                        }
                    }
                    80..=87 => {
                        let a_p = resolve_src(a_v, reload_a, &mut words, &spill_map);
                        let b_p = resolve_src(b_v, reload_b, &mut words, &spill_map);
                        let idx = alloc_const(&mut consts, f32::from_bits(w1));
                        words.push(pack_s(v5c, dst_phys, a_p, b_p, idx.min(127)));
                    }
                    88..=95 => {
                        let a_p = if v5c == v5::AFFINE_P {
                            0
                        } else {
                            resolve_src(a_v, reload_a, &mut words, &spill_map)
                        };
                        words.push(pack_p(v5c, dst_phys, a_p, w1 & 0xFFF, false));
                    }
                    _ => {}
                }
            }
        }

        if dst_v >= direct_limit {
            let slot = get_or_alloc_spill(dst_v, &mut spill_map, &mut next_spill);
            words.push(pack_m(v5::SPILL_LD_ST, spill_dst, 1, 0, slot as u32));
        }
    }

    let final_out = if out_vreg < direct_limit {
        out_vreg as u8
    } else if let Some(&slot) = spill_map.get(&out_vreg) {
        words.push(pack_m(v5::SPILL_LD_ST, 0, 0, 0, slot as u32));
        0u8
    } else {
        0u8
    };

    let quads = pack_quads(&words);
    TapeV5Program {
        words,
        quads,
        consts,
        out_reg: final_out,
        peak_gp_regs: cap,
        spill_slots_used: next_spill,
        required_caps: CapBits(caps),
    }
}

/// Certifies a compiled [`TapeV5Program`] under `cfg`.
pub fn certify_program(prog: &TapeV5Program, cfg: &CertConfig) -> Result<CertSummary, CertError> {
    certify_v5_program(&prog.words, &prog.consts, prog.out_reg, cfg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::eval_v5::{V5Env, eval_v5_u32};

    #[test]
    fn giant_tape_over_64_regs_spills_cleanly_and_certifies() {
        // Construct a synthetic 80-register Tape v3 chain exceeding 64 physical registers!
        let mut insts: Vec<(u32, u32)> = Vec::new();
        insts.push((v3::X | (0 << 7), 0.0f32.to_bits()));
        for r in 1..80u32 {
            insts.push((v3::ADD_C | (r << 7) | (((r - 1) & 0xFF) << 16), 1.0f32.to_bits()));
        }
        let prog = compile_v3_to_v5_with_spill(&insts, &[], 79, 32);
        assert!(prog.spill_slots_used > 0, "expected compiler-scheduled spills");
        assert!(prog.peak_gp_regs <= 32);

        let mut cfg = CertConfig::default_ring0_point();
        cfg.gp_cap = 32;
        cfg.allow_acc = false;
        cfg.max_spill_slots = 128;
        let sum = certify_program(&prog, &cfg).expect("spilled giant tape must certify");
        assert!(sum.nan_free_proven);

        let mut env = V5Env::default();
        env.p = [2.5, 0.0, 0.0];
        let got = f32::from_bits(eval_v5_u32(&prog.words, &prog.consts, &env, prog.out_reg));
        assert!((got - 81.5).abs() < 1e-5, "expected 81.5, got {got}");
    }
}
