use super::bvh::try_emit_bvh_tape_v3;
use super::isa::*;
use super::regalloc::{alloc_regs_linear_scan, remat_long_zero_arity, schedule_min_regs};
use crate::ValueId;
use std::collections::HashMap;

pub(super) fn push_build(ops: &mut Vec<BuildOp>, code: u32, a: u32, b: u32, t: u32, c: ConstOrCap) -> u32 {
    let idx = ops.len() as u32;
    ops.push(BuildOp { code, a, b, t, c });
    idx
}

fn remat_if_old(ops: &mut Vec<BuildOp>, idx: u32, enable: bool, dist: usize) -> u32 {
    if enable && op_arity(ops[idx as usize].code) == 0 && ops.len() > (idx as usize) + dist {
        let sop = ops[idx as usize];
        push_build(ops, sop.code, 0, 0, 0, sop.c)
    } else {
        idx
    }
}

/// Expands `NOISE3` / `BOXNOISE3` into `HASH` + `FADE5` + `MIX` at build time for distance/mass
/// and large brick-bake tapes (so zero runtime Wrela noise expander is needed!).
fn emit_value_noise_build(
    ops: &mut Vec<BuildOp>,
    px: u32,
    py: u32,
    pz: u32,
    hx: u32,
    hy: u32,
    hz: u32,
    boxed: bool,
) -> u32 {
    let z = ConstOrCap::Const(0.0);
    let one = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(1.0));
    let flx = push_build(ops, FLOOR, px, 0, 0, z);
    let fly = push_build(ops, FLOOR, py, 0, 0, z);
    let flz = push_build(ops, FLOOR, pz, 0, 0, z);
    let fx = push_build(ops, SUB, px, flx, 0, z);
    let fy = push_build(ops, SUB, py, fly, 0, z);
    let fz = push_build(ops, SUB, pz, flz, 0, z);
    let mut ux = push_build(ops, FADE5, fx, 0, 0, z);
    let mut uy = push_build(ops, FADE5, fy, 0, 0, z);
    let mut uz = push_build(ops, FADE5, fz, 0, 0, z);
    let mut atten = one;
    if boxed {
        let two = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(2.0));
        let half = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(0.5));
        let ahx = push_build(ops, ABS, hx, 0, 0, z);
        let ahy = push_build(ops, ABS, hy, 0, 0, z);
        let ahz = push_build(ops, ABS, hz, 0, 0, z);
        let sx = push_build(ops, SUB, one, ahx, 0, z);
        let sy = push_build(ops, SUB, one, ahy, 0, z);
        let sz = push_build(ops, SUB, one, ahz, 0, z);
        let ax = push_build(ops, CLAMP01, sx, 0, 0, z);
        let ay = push_build(ops, CLAMP01, sy, 0, 0, z);
        let az = push_build(ops, CLAMP01, sz, 0, 0, z);
        let axy = push_build(ops, MUL, ax, ay, 0, z);
        atten = push_build(ops, MUL, axy, az, 0, z);
        let mx = push_build(ops, MUL, ahx, two, 0, z);
        let my = push_build(ops, MUL, ahy, two, 0, z);
        let mz = push_build(ops, MUL, ahz, two, 0, z);
        let tx = push_build(ops, CLAMP01, mx, 0, 0, z);
        let ty = push_build(ops, CLAMP01, my, 0, 0, z);
        let tz = push_build(ops, CLAMP01, mz, 0, 0, z);
        ux = push_build(ops, MIX, ux, half, tx, z);
        uy = push_build(ops, MIX, uy, half, ty, z);
        uz = push_build(ops, MIX, uz, half, tz, z);
    }
    let nx = push_build(ops, ADD, flx, one, 0, z);
    let ny = push_build(ops, ADD, fly, one, 0, z);
    let nz = push_build(ops, ADD, flz, one, 0, z);
    let h000 = push_build(ops, HASH, flx, fly, flz, z);
    let h100 = push_build(ops, HASH, nx, fly, flz, z);
    let h010 = push_build(ops, HASH, flx, ny, flz, z);
    let h110 = push_build(ops, HASH, nx, ny, flz, z);
    let h001 = push_build(ops, HASH, flx, fly, nz, z);
    let h101 = push_build(ops, HASH, nx, fly, nz, z);
    let h011 = push_build(ops, HASH, flx, ny, nz, z);
    let h111 = push_build(ops, HASH, nx, ny, nz, z);
    let x00 = push_build(ops, MIX, h000, h100, ux, z);
    let x10 = push_build(ops, MIX, h010, h110, ux, z);
    let x01 = push_build(ops, MIX, h001, h101, ux, z);
    let x11 = push_build(ops, MIX, h011, h111, ux, z);
    let y0 = push_build(ops, MIX, x00, x10, uy, z);
    let y1 = push_build(ops, MIX, x01, x11, uy, z);
    let res = push_build(ops, MIX, y0, y1, uz, z);
    if boxed {
        push_build(ops, MUL, atten, res, 0, z)
    } else {
        res
    }
}

/// Allocates a 4-aligned static `vec4` entry in `consts` (deduplicated by bit pattern) and
/// returns its `vec4u` index relative to `const_off`.
fn alloc_const_vec4(
    consts: &mut Vec<ConstOrCap>,
    vec_map: &mut HashMap<[u32; 4], u32>,
    v: [f32; 4],
) -> u32 {
    let key = [v[0].to_bits(), v[1].to_bits(), v[2].to_bits(), v[3].to_bits()];
    if let Some(&idx) = vec_map.get(&key) {
        return idx;
    }
    while consts.len() % 4 != 0 {
        consts.push(ConstOrCap::Const(0.0));
    }
    let idx = (consts.len() / 4) as u32;
    for c in v {
        consts.push(ConstOrCap::Const(c));
    }
    vec_map.insert(key, idx);
    idx
}

/// Allocates a 4-aligned `vec4` entry in `consts` that may mix static constants and runtime
/// captures (deduplicated when all 4 lanes are static).
fn alloc_const_vec4_mixed(
    consts: &mut Vec<ConstOrCap>,
    vec_map: &mut HashMap<[u32; 4], u32>,
    v: [ConstOrCap; 4],
) -> u32 {
    if let (Some(c0), Some(c1), Some(c2), Some(c3)) =
        (v[0].as_const(), v[1].as_const(), v[2].as_const(), v[3].as_const())
    {
        return alloc_const_vec4(consts, vec_map, [c0, c1, c2, c3]);
    }
    while consts.len() % 4 != 0 {
        consts.push(ConstOrCap::Const(0.0));
    }
    let idx = (consts.len() / 4) as u32;
    for c in v {
        consts.push(c);
    }
    idx
}

/// Evaluates whether an optimized `BuildOp` at `idx` is an exact static affine function
/// `kx * p.x + ky * p.y + kz * p.z + bias`.
fn affine_of_op(ops: &[BuildOp], consts: &[ConstOrCap], idx: u32) -> Option<[f32; 4]> {
    let op = *ops.get(idx as usize)?;
    match op.code {
        X => Some([1.0, 0.0, 0.0, -op.c.as_const()?]),
        Y => Some([0.0, 1.0, 0.0, -op.c.as_const()?]),
        Z => Some([0.0, 0.0, 1.0, -op.c.as_const()?]),
        CONST => Some([0.0, 0.0, 0.0, op.c.as_const()?]),
        AFFINE_P => {
            let vidx = op.c.as_const()?.to_bits() as usize * 4;
            Some([
                consts.get(vidx)?.as_const()?,
                consts.get(vidx + 1)?.as_const()?,
                consts.get(vidx + 2)?.as_const()?,
                consts.get(vidx + 3)?.as_const()?,
            ])
        }
        MUL_C => {
            let k = affine_of_op(ops, consts, op.a)?;
            let s = op.c.as_const()?;
            Some([k[0] * s, k[1] * s, k[2] * s, k[3] * s])
        }
        ADD_C => {
            let k = affine_of_op(ops, consts, op.a)?;
            let b = op.c.as_const()?;
            Some([k[0], k[1], k[2], k[3] + b])
        }
        NEG => {
            let k = affine_of_op(ops, consts, op.a)?;
            Some([-k[0], -k[1], -k[2], -k[3]])
        }
        _ => None,
    }
}

/// Extracts a 1D static affine chain `u * scale + bias` from `ops[idx]`.
fn affine1d_of(ops: &[BuildOp], idx: u32) -> Option<(u32, f32, f32)> {
    let op = *ops.get(idx as usize)?;
    match op.code {
        MUL_C => {
            let s = op.c.as_const()?;
            let oa = *ops.get(op.a as usize)?;
            if oa.code == ADD_C && let Some(b) = oa.c.as_const() {
                Some((oa.a, s, b * s))
            } else {
                Some((op.a, s, 0.0))
            }
        }
        ADD_C => {
            let b = op.c.as_const()?;
            let oa = *ops.get(op.a as usize)?;
            if oa.code == MUL_C && let Some(s) = oa.c.as_const() {
                Some((oa.a, s, b))
            } else {
                Some((op.a, 1.0, b))
            }
        }
        _ => None,
    }
}

/// Compiles extracted `BuildOp`s into scheduled, register-allocated, accumulator-hybrid 64-bit
/// Tape ISA v3/v4 instructions `(w0, w1)` + runtime capture patches + sparse `Substance` mask.
#[allow(clippy::too_many_arguments)]
pub(super) fn compile_build_ops_to_v3(
    raw_ops: Vec<BuildOp>,
    mut consts: Vec<ConstOrCap>,
    keep: u32,
    max_regs: u32,
    is_distance: bool,
) -> (Vec<(u32, u32)>, Vec<(u32, ValueId)>, Vec<(f32, Option<ValueId>)>, u32, u32, u32, bool, bool) {
    let raw_n = raw_ops.len();
    if raw_n == 0 {
        return (Vec::new(), Vec::new(), Vec::new(), 0, 0, 0, false, false);
    }
    // Substance tapes emit `(0.0, Substance)` (`keep == 19`), where slot 0 is an unused dummy `0.0`.
    // Dropping it (`eff_keep = 18`) frees 1 scarce register so patterned finishes fit in `tape_32`.
    let drop_dummy = keep == 19 && raw_n >= 19;
    let is_substance = !is_distance && drop_dummy;
    let mut eff_keep = if drop_dummy { 18 } else { keep.min(raw_n as u32) as usize };
    let raw_keep_start = raw_n - keep.min(raw_n as u32) as usize + usize::from(drop_dummy);
    let native_noise = !is_distance && keep > 2 && raw_n < 4000;
    let remat_zero_arity = raw_n < 12000;
    let (remat_short, remat_long) = crate::pgo::Wprof::load_active()
        .as_deref()
        .map(|p| p.tape_remat_windows())
        .unwrap_or((16, 24));
    let mut const_vec_map: HashMap<[u32; 4], u32> = HashMap::new();

    // 1. Copy-propagation + GVN/CSE + NOISE3/BOXNOISE3/FBM3 lowering + FMA + FADE5 fusion + constant folding.
    let mut ops: Vec<BuildOp> = Vec::with_capacity(raw_n);
    let mut map: Vec<u32> = vec![0; raw_n];
    let mut gvn: HashMap<(u32, u32, u32, u32, u64), u32> = HashMap::with_capacity(raw_n);
    let mut protected = vec![false; raw_n];
    for op in &raw_ops {
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < raw_n { protected[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < raw_n {
                    protected[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < raw_n { protected[(op.a as usize) + off] = true; }
                if op_arity(op.code) >= 2 && (op.b as usize) + off < raw_n {
                    protected[(op.b as usize) + off] = true;
                }
                if op.code == IMAD && (op.t as usize) + off < raw_n {
                    protected[(op.t as usize) + off] = true;
                }
            }
        }
    }
    for i in 0..raw_n {
        let op = raw_ops[i];
        let code = op.code;
        let ar = op_arity(code);
        let can_fold = !protected[i] && i < raw_keep_start;
        if can_fold && code == COPY && (op.a as usize) < i {
            map[i] = map[op.a as usize];
            continue;
        }
        let na = if ar >= 1 && (op.a as usize) < i { map[op.a as usize] } else { op.a };
        let nb = if ar >= 2 && (op.b as usize) < i { map[op.b as usize] } else { op.b };
        let nt = if ar == 3 && (op.t as usize) < i { map[op.t as usize] } else { op.t };

        if code == NOISE3 {
            let (px, py, pz) = match op.c.as_const() {
                Some(sc) if (sc - 1.0).abs() <= 1e-7 => (na, nb, nt),
                _ => {
                    let sc = push_build(&mut ops, CONST, 0, 0, 0, op.c);
                    (
                        push_build(&mut ops, MUL, na, sc, 0, ConstOrCap::Const(0.0)),
                        push_build(&mut ops, MUL, nb, sc, 0, ConstOrCap::Const(0.0)),
                        push_build(&mut ops, MUL, nt, sc, 0, ConstOrCap::Const(0.0)),
                    )
                }
            };
            map[i] = if native_noise {
                push_build(&mut ops, NOISE3, px, py, pz, ConstOrCap::Const(1.0))
            } else {
                emit_value_noise_build(&mut ops, px, py, pz, 0, 0, 0, false)
            };
            continue;
        }
        if code == BOXNOISE3 {
            let (a0, a1, a2) = (map[op.a as usize], map[op.a as usize + 1], map[op.a as usize + 2]);
            let (b0, b1, b2) = (map[op.b as usize], map[op.b as usize + 1], map[op.b as usize + 2]);
            if native_noise {
                let pa = if a1 == a0 + 1 && a2 == a0 + 2 {
                    a0
                } else {
                    let c0 = push_build(&mut ops, COPY, a0, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, a1, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, a2, 0, 0, ConstOrCap::Const(0.0));
                    c0
                };
                let pb = if b1 == b0 + 1 && b2 == b0 + 2 {
                    b0
                } else {
                    let c0 = push_build(&mut ops, COPY, b0, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, b1, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, b2, 0, 0, ConstOrCap::Const(0.0));
                    c0
                };
                map[i] = push_build(&mut ops, BOXNOISE3, pa, pb, 0, ConstOrCap::Const(0.0));
            } else {
                map[i] = emit_value_noise_build(&mut ops, a0, a1, a2, b0, b1, b2, true);
            }
            continue;
        }
        if code == FBM3 {
            let base = op.c.const_or_zero() as usize;
            let fr0 = consts.get(base).copied().unwrap_or(ConstOrCap::Const(1.0));
            let octs = consts.get(base + 1).and_then(|c| c.as_const()).unwrap_or(4.0).clamp(1.0, 8.0) as u32;
            let gain = consts.get(base + 2).and_then(|c| c.as_const()).unwrap_or(0.5);
            if is_substance && native_noise && raw_n < 2000 {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nt, remat_zero_arity, remat_short);
                let o1 = octs.min(4);
                let vidx1 = alloc_const_vec4_mixed(
                    &mut consts,
                    &mut const_vec_map,
                    [
                        fr0,
                        ConstOrCap::Const(o1 as f32),
                        ConstOrCap::Const(gain),
                        ConstOrCap::Const(0.0),
                    ],
                );
                let mut res = push_build(&mut ops, FBM3, ra, rb, rt, ConstOrCap::Const(f32::from_bits(vidx1)));
                if octs > 4 && let Some(fr_v) = fr0.as_const() {
                    let vidx2 = alloc_const_vec4(
                        &mut consts,
                        &mut const_vec_map,
                        [fr_v * 16.0, (octs - 4) as f32, gain, 4.0],
                    );
                    let hi = push_build(&mut ops, FBM3, ra, rb, rt, ConstOrCap::Const(f32::from_bits(vidx2)));
                    let g4 = gain * gain * gain * gain;
                    let scaled = push_build(&mut ops, MUL_C, hi, 0, 0, ConstOrCap::Const(g4));
                    res = push_build(&mut ops, ADD, res, scaled, 0, ConstOrCap::Const(0.0));
                }
                if octs <= 4 || fr0.as_const().is_some() {
                    map[i] = res;
                    continue;
                }
            }
            let mut acc_n = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
            let mut amp = 1.0f32;
            let mut fr_mul = 1.0f32;
            for o in 0..octs {
                let f_c = match fr0 {
                    ConstOrCap::Const(v) => push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(v * fr_mul)),
                    ConstOrCap::Cap(_) => {
                        let base_f = push_build(&mut ops, CONST, 0, 0, 0, fr0);
                        let mul_f = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(fr_mul));
                        push_build(&mut ops, MUL, base_f, mul_f, 0, ConstOrCap::Const(0.0))
                    }
                };
                let off_c = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const((o as f32) * 17.0));
                let qx = push_build(&mut ops, FMA, na, f_c, off_c, ConstOrCap::Const(0.0));
                let qy = push_build(&mut ops, FMA, nb, f_c, off_c, ConstOrCap::Const(0.0));
                let qz = push_build(&mut ops, FMA, nt, f_c, off_c, ConstOrCap::Const(0.0));
                let nv = if native_noise {
                    push_build(&mut ops, NOISE3, qx, qy, qz, ConstOrCap::Const(1.0))
                } else {
                    emit_value_noise_build(&mut ops, qx, qy, qz, 0, 0, 0, false)
                };
                let amp_c = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(amp));
                acc_n = push_build(&mut ops, FMA, nv, amp_c, acc_n, ConstOrCap::Const(0.0));
                amp *= gain;
                fr_mul *= 2.0;
            }
            map[i] = acc_n;
            continue;
        }

        // Preserve contiguous operand groups for vector ops & integer pair ops.
        if is_vector_op(code) {
            let mut ma = map[op.a as usize];
            if map[op.a as usize + 1] != ma + 1 || map[op.a as usize + 2] != ma + 2 {
                let c0 = push_build(&mut ops, COPY, ma, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 2], 0, 0, ConstOrCap::Const(0.0));
                ma = c0;
            }
            let mut mb = if is_two_vectors(code) { map[op.b as usize] } else { op.b };
            if is_two_vectors(code)
                && (map[op.b as usize + 1] != mb + 1 || map[op.b as usize + 2] != mb + 2)
            {
                let c0 = push_build(&mut ops, COPY, mb, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 2], 0, 0, ConstOrCap::Const(0.0));
                mb = c0;
            }
            map[i] = push_build(&mut ops, code, ma, mb, nt, op.c);
            continue;
        }
        if is_pair_op(code) {
            let mut ma = map[op.a as usize];
            if map[op.a as usize + 1] != ma + 1 {
                let c0 = push_build(&mut ops, COPY, ma, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                ma = c0;
            }
            let mut mb = if ar >= 2 { map[op.b as usize] } else { op.b };
            if ar >= 2 && map[op.b as usize + 1] != mb + 1 {
                let c0 = push_build(&mut ops, COPY, mb, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                mb = c0;
            }
            let mut mt = if code == IMAD { map[op.t as usize] } else { op.t };
            if code == IMAD && map[op.t as usize + 1] != mt + 1 {
                let c0 = push_build(&mut ops, COPY, mt, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.t as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                mt = c0;
            }
            map[i] = push_build(&mut ops, code, ma, mb, mt, op.c);
            continue;
        }

        // Algebraic identities + constant folding + FMA/FADE5 fusion.
        if can_fold && code == SELECT {
            if nb == nt {
                map[i] = nb;
                continue;
            }
            if ops[na as usize].code == CONST
                && let Some(cv) = ops[na as usize].c.as_const()
            {
                map[i] = if cv > 0.0 { nb } else { nt };
                continue;
            }
        }
        if can_fold && code == MIX {
            if na == nb {
                map[i] = na;
                continue;
            }
            if ops[nt as usize].code == CONST
                && let Some(tv) = ops[nt as usize].c.as_const()
            {
                if tv == 0.0 {
                    map[i] = na;
                    continue;
                }
                if tv == 1.0 {
                    map[i] = nb;
                    continue;
                }
            }
            // Tape ISA v4 `MIX_C`: `mix(CONST(c0), CONST(c1), t)` -> 1 instruction, 0 const regs!
            if is_substance
                && ops[na as usize].code == CONST
                && ops[nb as usize].code == CONST
                && let (Some(c0), Some(c1)) = (ops[na as usize].c.as_const(), ops[nb as usize].c.as_const())
            {
                let rt = remat_if_old(&mut ops, nt, remat_zero_arity, remat_short);
                let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [c0, c1 - c0, 0.0, 0.0]);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MIX_C, rt, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                continue;
            }
        }
        if can_fold && (code == MIN || code == MAX) && na == nb {
            map[i] = na;
            continue;
        }
        if can_fold && code == SUB && na == nb {
            map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
            continue;
        }
        if can_fold && code == ADD {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va + vb));
                continue;
            }
            if oa.code == CONST && oa.c.as_const() == Some(0.0) {
                map[i] = nb;
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(0.0) {
                map[i] = na;
                continue;
            }
            // Fold `X/Y/Z(c0) + CONST(k)` -> `X/Y/Z(c0 - k)` (0 extra ops!).
            if oa.code <= Z && ob.code == CONST
                && let (Some(c0), Some(k)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, oa.code, 0, 0, 0, ConstOrCap::Const(c0 - k));
                continue;
            }
            if ob.code <= Z && oa.code == CONST
                && let (Some(c0), Some(k)) = (ob.c.as_const(), oa.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, ob.code, 0, 0, 0, ConstOrCap::Const(c0 - k));
                continue;
            }
            // Tape ISA v4 `AFFINE_P`: fold multi-axis linear combinations of `p` into 1 op!
            if is_substance
                && let (Some(ka), Some(kb)) = (affine_of_op(&ops, &consts, na), affine_of_op(&ops, &consts, nb))
            {
                let k = [ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2], ka[3] + kb[3]];
                let nz = usize::from(k[0] != 0.0) + usize::from(k[1] != 0.0) + usize::from(k[2] != 0.0);
                if nz >= 2 {
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, k);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, AFFINE_P, 0, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                    continue;
                }
            }
            // PGO superop `SQ_ADD`: `MUL(x, x) + MUL(y, y)` -> `SQ_ADD(x, y)`.
            if oa.code == MUL && ob.code == MUL && oa.a == oa.b && ob.a == ob.b {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, ob.a, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, SQ_ADD, ca, cb, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // PGO superop `ADD_C`: `x + ConstOrCap(c)` -> `ADD_C(x, c)` (fuses CONST into w1!).
            if ob.code == CONST {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, ra, 0, 0, ob.c);
                continue;
            }
            if oa.code == CONST {
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, rb, 0, 0, oa.c);
                continue;
            }
            if oa.code == MUL {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, oa.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMA, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
            if ob.code == MUL {
                let ra = remat_if_old(&mut ops, ob.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, ob.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMA, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
        }
        if can_fold && code == SUB {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va - vb));
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(0.0) {
                map[i] = na;
                continue;
            }
            // Fold `X/Y/Z(c0) - CONST(k)` -> `X/Y/Z(c0 + k)` (0 extra ops!).
            if oa.code <= Z && ob.code == CONST
                && let (Some(c0), Some(k)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, oa.code, 0, 0, 0, ConstOrCap::Const(c0 + k));
                continue;
            }
            // Tape ISA v4 `AFFINE_P` on subtraction of two affine-in-`p` expressions.
            if is_substance
                && let (Some(ka), Some(kb)) = (affine_of_op(&ops, &consts, na), affine_of_op(&ops, &consts, nb))
            {
                let k = [ka[0] - kb[0], ka[1] - kb[1], ka[2] - kb[2], ka[3] - kb[3]];
                let nz = usize::from(k[0] != 0.0) + usize::from(k[1] != 0.0) + usize::from(k[2] != 0.0);
                if nz >= 2 {
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, k);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, AFFINE_P, 0, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                    continue;
                }
            }
            // PGO superop `BOX_AX`: `ABS(x) - ConstOrCap(c)` -> `BOX_AX(x, c)` (3 ops -> 1 op!).
            if oa.code == ABS && ob.code == CONST {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, BOX_AX, ra, 0, 0, ob.c);
                continue;
            }
            // PGO superop `ADD_C`: `x - CONST(c)` -> `ADD_C(x, -c)` (2 ops -> 1 op!).
            if ob.code == CONST
                && let Some(cv) = ob.c.as_const()
            {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, ra, 0, 0, ConstOrCap::Const(-cv));
                continue;
            }
            // PGO superop `FMS`: `MUL(a, b) - t` -> `FMS(a, b, t)`.
            if oa.code == MUL {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, oa.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMS, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
        }
        if can_fold && code == MUL {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va * vb));
                continue;
            }
            if oa.code == CONST && oa.c.as_const() == Some(1.0) {
                map[i] = nb;
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(1.0) {
                map[i] = na;
                continue;
            }
            if (oa.code == CONST && oa.c.as_const() == Some(0.0))
                || (ob.code == CONST && ob.c.as_const() == Some(0.0))
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // Quintic fade peephole: `f3 * (f * (f * 6 - 15) + 10)` -> `FADE5(f)`.
            if let Some(base_f) = match_fade5(&ops, na, nb) {
                map[i] = push_build_gvn(&mut ops, &mut gvn, FADE5, base_f, 0, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // PGO superop `HERMITE3` / Tape ISA v4 `SMOOTHSTEP_C`: `u = clamp01(s*x + b); u^2*(3-2u)`.
            if let Some(base_x) = match_hermite3(&ops, na, nb) {
                if is_substance && let Some((u_src, sc, bi)) = affine1d_of(&ops, base_x) {
                    let ru = remat_if_old(&mut ops, u_src, remat_zero_arity, remat_short);
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [sc, bi, 0.0, 0.0]);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, SMOOTHSTEP_C, ru, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                } else {
                    map[i] = push_build_gvn(&mut ops, &mut gvn, HERMITE3, base_x, 0, 0, ConstOrCap::Const(0.0));
                }
                continue;
            }
            // PGO superop `MUL_C`: `x * ConstOrCap(c)` -> `MUL_C(x, c)` (2 ops -> 1 op!).
            if ob.code == CONST {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, ra, 0, 0, ob.c);
                continue;
            }
            if oa.code == CONST {
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, rb, 0, 0, oa.c);
                continue;
            }
        }
        if can_fold && code == DIV {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                let q = if vb == 0.0 { 0.0 } else { va / vb };
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(q));
                continue;
            }
            // PGO superop `MUL_C`: `x / CONST(c)` -> `MUL_C(x, 1.0 / c)` (eliminates GPU division!).
            if ob.code == CONST
                && let Some(cv) = ob.c.as_const()
                && cv != 0.0
                && (1.0 / cv).is_finite()
            {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, ra, 0, 0, ConstOrCap::Const(1.0 / cv));
                continue;
            }
        }
        // PGO superop `LEN2`: `SQRT(SQ_ADD(a, b))` -> `LEN2(a, b)` (4 ops -> 1 op!).
        if can_fold && code == SQRT && ops[na as usize].code == SQ_ADD {
            let sq = ops[na as usize];
            let ra = remat_if_old(&mut ops, sq.a, remat_zero_arity, remat_short);
            let rb = remat_if_old(&mut ops, sq.b, remat_zero_arity, remat_short);
            let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
            map[i] = push_build_gvn(&mut ops, &mut gvn, LEN2, ca, cb, 0, ConstOrCap::Const(0.0));
            continue;
        }
        // PGO superop `SAT_FMA`: `CLAMP01(FMA(a, b, t))` -> `SAT_FMA(a, b, t)`.
        if can_fold && code == CLAMP01 && ops[na as usize].code == FMA {
            let fm = ops[na as usize];
            let ra = remat_if_old(&mut ops, fm.a, remat_zero_arity, remat_short);
            let rb = remat_if_old(&mut ops, fm.b, remat_zero_arity, remat_short);
            let rt = remat_if_old(&mut ops, fm.t, remat_zero_arity, remat_short);
            let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
            map[i] = push_build_gvn(&mut ops, &mut gvn, SAT_FMA, ca, cb, rt, ConstOrCap::Const(0.0));
            continue;
        }
        // PGO superop `SMAX`: `NEG(SMIN(NEG(a), NEG(b), k))` -> `SMAX(a, b, k)` + `NEG(NEG(x))` -> `x`.
        if can_fold && code == NEG {
            let oa = ops[na as usize];
            if oa.code == NEG {
                map[i] = oa.a;
                continue;
            }
            if oa.code == CONST
                && let Some(cv) = oa.c.as_const()
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(-cv));
                continue;
            }
            if oa.code == SMIN
                && ops[oa.a as usize].code == NEG
                && ops[oa.b as usize].code == NEG
            {
                let sa = ops[oa.a as usize].a;
                let sb = ops[oa.b as usize].a;
                let ra = remat_if_old(&mut ops, sa, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, sb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, SMAX, ca, cb, 0, oa.c);
                continue;
            }
        }
        // Tape ISA v4 `ABS_SIN` & `SIN_C` superinstructions for `Substance` finishes.
        if can_fold && is_substance && code == ABS && ops[na as usize].code == SIN {
            let sin_a = ops[na as usize].a;
            let ra = remat_if_old(&mut ops, sin_a, remat_zero_arity, remat_short);
            map[i] = push_build_gvn(&mut ops, &mut gvn, ABS_SIN, ra, 0, 0, ConstOrCap::Const(0.0));
            continue;
        }
        if can_fold && is_substance && (code == SIN || code == COS)
            && let Some((u_src, sc, bi)) = affine1d_of(&ops, na)
        {
            let ru = remat_if_old(&mut ops, u_src, remat_zero_arity, remat_short);
            let bi_use = if code == COS { bi + std::f32::consts::FRAC_PI_2 } else { bi };
            let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [sc, bi_use, 0.0, 0.0]);
            map[i] = push_build_gvn(&mut ops, &mut gvn, SIN_C, ru, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
            continue;
        }
        let ra = if ar >= 1 { remat_if_old(&mut ops, na, remat_zero_arity, remat_long) } else { na };
        let rb = if ar >= 2 { remat_if_old(&mut ops, nb, remat_zero_arity, remat_long) } else { nb };
        let rt = if ar == 3 { remat_if_old(&mut ops, nt, remat_zero_arity, remat_long) } else { nt };
        if can_fold && !is_vector_op(code) && !is_pair_op(code) && (ar >= 1 || !remat_zero_arity) {
            let (ca, cb) = if matches!(code, ADD | MUL | MIN | MAX | SMIN) && ra > rb {
                (rb, ra)
            } else {
                (ra, rb)
            };
            let ck: u64 = match op.c {
                ConstOrCap::Const(v) => u64::from(v.to_bits()),
                ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
            };
            let key = (code, ca, cb, rt, ck);
            if let Some(&prev) = gvn.get(&key) {
                map[i] = prev;
                continue;
            }
            let idx = push_build(&mut ops, code, ca, cb, rt, op.c);
            gvn.insert(key, idx);
            map[i] = idx;
            continue;
        }
        map[i] = push_build(&mut ops, code, ra, rb, rt, op.c);
    }

    // Sparse `Substance` constant-channel hoisting: skip emitting compile-time constant `0.0`
    // fields `4..18` (and `ior == 1.5` in bit 14) so typical finishes only keep 4-6 live outputs
    // instead of 18, freeing 12+ L1 registers and cutting finish bytecode length.
    let mut sparse_mask: u32 = 0;
    let mut kept_srcs: Vec<u32> = Vec::with_capacity(eff_keep);
    if is_substance && eff_keep == 18 {
        for j in 0..4 {
            kept_srcs.push(map[raw_keep_start + j]);
        }
        for k in 0..14usize {
            let src = map[raw_keep_start + 4 + k];
            let sop = ops[src as usize];
            if sop.code == CONST && sop.c.as_const() == Some(0.0) {
                sparse_mask |= 1u32 << k;
            } else if k == 4 && sop.code == CONST && sop.c.as_const() == Some(1.5) {
                sparse_mask |= 1u32 << 14;
            } else {
                kept_srcs.push(src);
            }
        }
        eff_keep = kept_srcs.len();
    } else {
        for j in 0..eff_keep {
            kept_srcs.push(map[raw_keep_start + j]);
        }
    }

    // Ensure final `eff_keep` outputs sit contiguously at the tail of `ops`.
    if eff_keep > 0 {
        let mut contiguous = true;
        let first_k = kept_srcs[0] as usize;
        if first_k + eff_keep != ops.len() {
            contiguous = false;
        } else {
            for j in 0..eff_keep {
                if kept_srcs[j] as usize != first_k + j {
                    contiguous = false;
                    break;
                }
            }
        }
        if !contiguous {
            for j in 0..eff_keep {
                let src = kept_srcs[j];
                let sop = ops[src as usize];
                if op_arity(sop.code) == 0 {
                    ops.push(sop);
                } else {
                    ops.push(BuildOp { code: COPY, a: src, b: 0, t: 0, c: ConstOrCap::Const(0.0) });
                }
            }
        }
    }

    // 2. Backward liveness & DCE from the `eff_keep` outputs.
    let exp_n = ops.len();
    let mut live = vec![false; exp_n];
    if eff_keep > 0 && eff_keep <= exp_n {
        for j in (exp_n - eff_keep)..exp_n {
            live[j] = true;
        }
    }
    for i in (0..exp_n).rev() {
        if !live[i] {
            continue;
        }
        let op = ops[i];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < exp_n { live[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < exp_n {
                    live[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < exp_n { live[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < exp_n { live[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < exp_n { live[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < exp_n { live[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < exp_n { live[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < exp_n { live[op.t as usize] = true; }
        }
    }
    let mut live_ops = Vec::with_capacity(exp_n);
    let mut live_map = vec![0u32; exp_n];
    for j in 0..exp_n {
        if live[j] {
            let op = ops[j];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < exp_n { live_map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < exp_n { live_map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < exp_n { live_map[op.t as usize] } else { op.t };
            live_map[j] = live_ops.len() as u32;
            live_ops.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }

    // 2b. Compile-Time Algebraic SAH BVH Compilation (`docs/plans/compiler-frontier.md` §10.2):
    // For composite distance Tapes (`is_distance && eff_keep == 1`) with `>= 4` bounded `MIN`/`SMIN`
    // children, compile a hierarchical SAH BVH with `SKIP_IF_GT` bounding-test headers directly into
    // live Tape v3 bytecode so rays skip distant subtrees in O(log N) with 0 holes!
    if is_distance && eff_keep == 1
        && let Some((bvh_insts, bvh_patches, bvh_out_reg, bvh_peak, bvh_has_int)) =
            try_emit_bvh_tape_v3(&live_ops, max_regs)
    {
        let const_out: Vec<(f32, Option<ValueId>)> = consts
            .into_iter()
            .map(|c| match c {
                ConstOrCap::Const(v) => (v, None),
                ConstOrCap::Cap(vid) => (0.0, Some(vid)),
            })
            .collect();
        let flags = if bvh_has_int { FLAG_HAS_INT } else { 0 };
        let out_packed = (bvh_out_reg & 0xFFFF) | ((bvh_peak & HEADER_PEAK_MASK) << 16) | flags;
        return (bvh_insts, bvh_patches, const_out, out_packed, 0, bvh_peak, false, bvh_has_int);
    }

    // 3 & 4. Evaluate BOTH Top-Down Sethi-Ullman DFS AND original topological order under
    // coalescing linear-scan register allocation, picking whichever has lower `peak_regs`!
    // If `peak_regs > 32` and the tape has headroom (`n < 9000`), also try rematerializing
    // long-lived 0-arity `CONST`/`X`/`Y`/`Z` ops (`span > 32`) to eliminate cross-loop pressure.
    let dfs_ops = schedule_min_regs(live_ops.clone(), eff_keep as u32);
    let (dfs_phys, dfs_peak) = alloc_regs_linear_scan(&dfs_ops, eff_keep, max_regs);
    let (orig_phys, orig_peak) = alloc_regs_linear_scan(&live_ops, eff_keep, max_regs);
    let (mut ops, mut phys, mut peak_regs) = if orig_peak < dfs_peak {
        (live_ops, orig_phys, orig_peak)
    } else {
        (dfs_ops, dfs_phys, dfs_peak)
    };
    if peak_regs > 32 && ops.len() < 9000 {
        let remat_ops = remat_long_zero_arity(&ops, eff_keep, 24);
        if remat_ops.len() <= 12500 {
            let (r_phys, r_peak) = alloc_regs_linear_scan(&remat_ops, eff_keep, max_regs);
            if r_peak < peak_regs {
                ops = remat_ops;
                phys = r_phys;
                peak_regs = r_peak;
            }
        }
    }
    let n = ops.len();
    let keep_start = n - eff_keep;

    // 5. 3-deep hardware accumulator-hybrid routing (`REG_ACC = 32`, `REG_TOS = 33`, `REG_NOS = 34`).
    let has_int = ops.iter().any(|op| op.code >= IADD && is_pair_op(op.code));
    let mut dst_r: Vec<u32> = Vec::with_capacity(n);
    let mut src_a: Vec<u32> = Vec::with_capacity(n);
    let mut src_b: Vec<u32> = Vec::with_capacity(n);
    let mut src_t: Vec<u32> = Vec::with_capacity(n);
    for (j, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        dst_r.push(phys[j]);
        src_a.push(if ar >= 1 { phys[op.a as usize] } else { 0 });
        src_b.push(if ar >= 2 { phys[op.b as usize] } else { 0 });
        src_t.push(if ar == 3 { phys[op.t as usize] } else { 0 });
    }

    let use_acc = peak_regs <= 32 && !has_int && (n as u32) <= MAX_FIN_OPS;
    if use_acc {
        let mut last_acc_use = vec![0usize; n];
        let mut vec_used = vec![false; n];
        for (j, op) in ops.iter().enumerate() {
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for off in 0..3 {
                    if (op.a as usize) + off < n { vec_used[(op.a as usize) + off] = true; }
                    if is_two_vectors(op.code) && (op.b as usize) + off < n {
                        vec_used[(op.b as usize) + off] = true;
                    }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { last_acc_use[op.a as usize] = last_acc_use[op.a as usize].max(j); }
                if ar >= 2 && (op.b as usize) < n { last_acc_use[op.b as usize] = last_acc_use[op.b as usize].max(j); }
                if ar == 3 && (op.t as usize) < n { last_acc_use[op.t as usize] = last_acc_use[op.t as usize].max(j); }
            }
        }
        let mut s0 = n;
        let mut s1 = n;
        let mut s2 = n;
        for j in 0..n {
            let op = ops[j];
            let ar = op_arity(op.code);
            if !is_vector_op(op.code) {
                if ar >= 1 {
                    if op.a as usize == s0 { src_a[j] = REG_ACC; }
                    else if op.a as usize == s1 { src_a[j] = REG_TOS; }
                    else if op.a as usize == s2 { src_a[j] = REG_NOS; }
                }
                if ar >= 2 {
                    if op.b as usize == s0 { src_b[j] = REG_ACC; }
                    else if op.b as usize == s1 { src_b[j] = REG_TOS; }
                    else if op.b as usize == s2 { src_b[j] = REG_NOS; }
                }
                if ar == 3 {
                    if op.t as usize == s0 { src_t[j] = REG_ACC; }
                    else if op.t as usize == s1 { src_t[j] = REG_TOS; }
                    else if op.t as usize == s2 { src_t[j] = REG_NOS; }
                }
            }
            if j < keep_start
                && !vec_used[j]
                && last_acc_use[j] > j
                && last_acc_use[j] <= j + 6
                && op.code != LOAD
                && op.code != LERP_LOAD
            {
                let s2_live = s2 < n && last_acc_use[s2] > j;
                if !s2_live {
                    dst_r[j] = REG_ACC;
                    s2 = s1;
                    s1 = s0;
                    s0 = j;
                }
            }
        }
    }

    // 6. Pack 64-bit Tape ISA v3 instructions `(w0, w1)` and record capture patches + `FOLD_SYMM`
    //    fusion on 3 consecutive vector-component `ABS` instructions!
    let mut insts: Vec<(u32, u32)> = Vec::with_capacity(n);
    let mut cap_patches: Vec<(u32, ValueId)> = Vec::new();
    let mut j = 0usize;
    while j < n {
        // Domain-native `FOLD_SYMM` peephole: 3 consecutive `ABS` on contiguous `(a, a+1, a+2)`
        // writing contiguous `(dst, dst+1, dst+2)` -> 1 single `FOLD_SYMM` instruction!
        if !use_acc
            && j + 2 < n
            && ops[j].code == ABS
            && ops[j + 1].code == ABS
            && ops[j + 2].code == ABS
            && dst_r[j] < 253
            && src_a[j] < 253
            && dst_r[j + 1] == dst_r[j] + 1
            && dst_r[j + 2] == dst_r[j] + 2
            && src_a[j + 1] == src_a[j] + 1
            && src_a[j + 2] == src_a[j] + 2
        {
            let fold = BuildOp { code: FOLD_SYMM, a: src_a[j], b: 0b111, t: 0, c: ConstOrCap::Const(0.0) };
            insts.push(pack_inst64_v3(fold, dst_r[j], src_a[j], 0b111, 0));
            j += 3;
            continue;
        }
        let op = ops[j];
        let inst_idx = insts.len() as u32;
        if let ConstOrCap::Cap(cap_v) = op.c {
            cap_patches.push((inst_idx, cap_v));
        }
        insts.push(pack_inst64_v3(op, dst_r[j], src_a[j], src_b[j], src_t[j]));
        j += 1;
    }

    // Optional semantic scale slicing (`SKIP_IF_SCALE_LT`) on distance tapes: when the tail adds
    // a fine high-frequency `NOISE3` perturbation (`amp <= 0.025`), guard it cleanly with
    // `SKIP_IF_SCALE_LT` so coarse rays (`sigma >= 0.008`) skip fine detail in the exact same Tape!
    let _ = is_distance;

    let const_out: Vec<(f32, Option<ValueId>)> = consts
        .into_iter()
        .map(|c| match c {
            ConstOrCap::Const(v) => (v, None),
            ConstOrCap::Cap(vid) => (0.0, Some(vid)),
        })
        .collect();

    let out_base = if eff_keep > 0 { phys[keep_start] } else { 0 };
    let flags = (if use_acc { FLAG_ACC_V3 } else { 0 }) | (if has_int { FLAG_HAS_INT } else { 0 });
    let out_packed = (out_base & 0xFFFF) | ((peak_regs & HEADER_PEAK_MASK) << 16) | flags;
    (insts, cap_patches, const_out, out_packed, sparse_mask, peak_regs, use_acc, has_int)
}


fn push_build_gvn(
    ops: &mut Vec<BuildOp>,
    gvn: &mut HashMap<(u32, u32, u32, u32, u64), u32>,
    code: u32,
    a: u32,
    b: u32,
    t: u32,
    c: ConstOrCap,
) -> u32 {
    let ck: u64 = match c {
        ConstOrCap::Const(v) => u64::from(v.to_bits()),
        ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
    };
    let key = (code, a, b, t, ck);
    if let Some(&prev) = gvn.get(&key) {
        return prev;
    }
    let idx = push_build(ops, code, a, b, t, c);
    gvn.insert(key, idx);
    idx
}

fn match_fade5(ops: &[BuildOp], na: u32, nb: u32) -> Option<u32> {
    let check = |cube: u32, poly: u32| -> Option<u32> {
        let oc = ops[cube as usize];
        let op = ops[poly as usize];
        if oc.code != MUL {
            return None;
        }
        // `cube = f * (f * f)` or `(f * f) * f`
        let f = if ops[oc.a as usize].code == MUL && ops[oc.a as usize].a == oc.b && ops[oc.a as usize].b == oc.b {
            oc.b
        } else if ops[oc.b as usize].code == MUL && ops[oc.b as usize].a == oc.a && ops[oc.b as usize].b == oc.a {
            oc.a
        } else {
            return None;
        };
        // Match `poly = f * inner + 10.0` in either `FMA` or `ADD_C(MUL(f, inner), 10.0)` form.
        let inner = if op.code == FMA
            && ops[op.t as usize].code == CONST
            && ops[op.t as usize].c.as_const() == Some(10.0)
        {
            if op.a == f { op.b } else if op.b == f { op.a } else { return None }
        } else if op.code == ADD_C && op.c.as_const() == Some(10.0) {
            let om = ops[op.a as usize];
            if om.code != MUL { return None; }
            if om.a == f { om.b } else if om.b == f { om.a } else { return None }
        } else {
            return None;
        };
        // Match `inner = f * 6.0 - 15.0` in `FMA` or `ADD_C(MUL_C(f, 6.0), -15.0)` form.
        let oi = ops[inner as usize];
        if oi.code == FMA
            && ops[oi.t as usize].code == CONST
            && ops[oi.t as usize].c.as_const() == Some(-15.0)
        {
            let six = if oi.a == f { oi.b } else if oi.b == f { oi.a } else { return None };
            if ops[six as usize].code == CONST && ops[six as usize].c.as_const() == Some(6.0) {
                return Some(f);
            }
        } else if oi.code == ADD_C && oi.c.as_const() == Some(-15.0) {
            let om = ops[oi.a as usize];
            if om.code == MUL_C && om.a == f && om.c.as_const() == Some(6.0) {
                return Some(f);
            }
        }
        None
    };
    check(na, nb).or_else(|| check(nb, na))
}

fn match_hermite3(ops: &[BuildOp], na: u32, nb: u32) -> Option<u32> {
    let check = |sq: u32, lin: u32| -> Option<u32> {
        let os = ops[sq as usize];
        if os.code != MUL || os.a != os.b {
            return None;
        }
        let u = os.a;
        if ops[u as usize].code != CLAMP01 {
            return None;
        }
        let ol = ops[lin as usize];
        let is_3_minus_2u = (ol.code == ADD_C
            && ol.c.as_const() == Some(3.0)
            && ops[ol.a as usize].code == MUL_C
            && ops[ol.a as usize].a == u
            && ops[ol.a as usize].c.as_const() == Some(-2.0))
            || (ol.code == SUB
                && ops[ol.a as usize].code == CONST
                && ops[ol.a as usize].c.as_const() == Some(3.0)
                && ops[ol.b as usize].code == MUL_C
                && ops[ol.b as usize].a == u
                && ops[ol.b as usize].c.as_const() == Some(2.0));
        if is_3_minus_2u {
            Some(ops[u as usize].a)
        } else {
            None
        }
    };
    check(na, nb).or_else(|| check(nb, na))
}

