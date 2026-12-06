//! Raw `u32` Bit-Container Tape ISA v5 Reference Evaluator & `StrictPoly` Minimax Math
//! (`docs/plans/universal-tape-isa.md` §4 Rule 5, §5.3–5.4, Phase 1).
//!
//! Stores all virtual register slots as raw `u32` bit patterns (`f32::from_bits` / `f32::to_bits`
//! strictly at float ALU boundaries) so integer hashes, `frame_id`, and fixed-point `Q16.16`
//! values are never corrupted by FTZ or NaN canonicalization.

use alloc::vec::Vec;

use crate::encode::{DecodedV5, decode_f12_v5, decode_v5_word};
use crate::semantics::{tape_div, tape_max_strict, tape_min_strict};
use crate::spec::{Format, env, ext, v5};

/// Execution environment passed to the Tape v5 reference evaluator (`ENV(0..=255)`).
#[derive(Clone, Debug)]
pub struct V5Env {
    pub p: [f32; 3],
    pub t_hi: f32,
    pub t_lo: f32,
    pub dt: f32,
    pub w: [f32; 3],
    pub w_t: f32,
    pub dir: [f32; 3],
    pub frame_id: u32,
    pub gid: [u32; 3],
    pub lid: u32,
    pub pose: Vec<u32>,
    /// When true, uses `StrictPoly` Cody-Waite RNE-only minimax polynomials (zero `fma` contraction)
    /// and canonical `select`-based `MIN`/`MAX` for 0-ULP cross-target determinism.
    pub strict_mode: bool,
}

impl Default for V5Env {
    fn default() -> Self {
        Self {
            p: [0.0; 3],
            t_hi: 0.0,
            t_lo: 0.0,
            dt: 1.0 / 60.0,
            w: [0.0; 3],
            w_t: 0.0,
            dir: [0.0, 0.0, 1.0],
            frame_id: 0,
            gid: [0; 3],
            lid: 0,
            pose: Vec::new(),
            strict_mode: true,
        }
    }
}

impl V5Env {
    /// Reads raw `u32` bits of `ENV(slot)` (§5.3).
    #[inline]
    pub fn read_u32(&self, slot: u16) -> u32 {
        match slot as u32 {
            env::PX => self.p[0].to_bits(),
            env::PY => self.p[1].to_bits(),
            env::PZ => self.p[2].to_bits(),
            env::T_HI => self.t_hi.to_bits(),
            env::T_LO => self.t_lo.to_bits(),
            env::DT => self.dt.to_bits(),
            env::WX => self.w[0].to_bits(),
            env::WY => self.w[1].to_bits(),
            env::WZ => self.w[2].to_bits(),
            env::DIR_X => self.dir[0].to_bits(),
            env::DIR_Y => self.dir[1].to_bits(),
            env::DIR_Z => self.dir[2].to_bits(),
            env::FRAME_ID => self.frame_id,
            env::GID_X => self.gid[0],
            env::GID_Y => self.gid[1],
            env::GID_Z => self.gid[2],
            env::LID => self.lid,
            env::WT => self.w_t.to_bits(),
            other if other >= env::POSE_BASE => {
                let idx = (other - env::POSE_BASE) as usize;
                self.pose.get(idx).copied().unwrap_or(0)
            }
            _ => 0,
        }
    }
}

// ---- StrictPoly RNE-only Cody-Waite / Minimax Elementary Functions (zero `fma` contraction) -----

/// Cody-Waite `pi/2` high + low split for exact `f32` range reduction (Cody & Waite 1980).
const FRAC_2_PI: f32 = 0.6366197723675814;
const PI_2_HI: f32 = 1.570796012878418;
const PI_2_LO: f32 = 3.1391647326017846e-7;

/// Internal quadrant-shifted trig kernel (`quad_offset = 0` for `sin`, `1` for `cos`),
/// eliminating `+ pi/2` precision loss on large arguments and saturating `as i32` overflow.
#[inline]
fn strict_trig_f32(x: f32, quad_offset: i32) -> f32 {
    if !x.is_finite() {
        return 0.0;
    }
    // Reduce large |x| via f64 2/pi before i32 quadrant extraction so |x| > 3.37e9 never saturates.
    let (r, quad) = if x.abs() > 1.0e15 {
        // Above 1e15, `f32` spacing exceeds 2*pi; return well-defined finite quadrant 0.
        (0.0f32, quad_offset & 3)
    } else if x.abs() > 1.0e6 {
        let xd = x as f64;
        let scaled = xd * core::f64::consts::FRAC_2_PI;
        let ki = (scaled + if scaled >= 0.0 { 0.5 } else { -0.5 }) as i64;
        let rd = xd - (ki as f64) * core::f64::consts::FRAC_PI_2;
        let q = ((ki.rem_euclid(4) as i32).wrapping_add(quad_offset)) & 3;
        (rd as f32, q)
    } else {
        let kf = (x * FRAC_2_PI + if x >= 0.0 { 0.5 } else { -0.5 }) as i32;
        let k = kf as f32;
        let r = (x - k * PI_2_HI) - k * PI_2_LO;
        (r, (kf.wrapping_add(quad_offset)) & 3)
    };
    let r2 = r * r;
    let eval_sin = (quad & 1) == 0;
    let mag = if eval_sin {
        // Degree-7 minimax odd polynomial on [-pi/4, pi/4] (Cephes sinf).
        let p = ((-1.950727e-4 * r2 + 8.332161e-3) * r2 - 1.6666655e-1) * r2;
        r + r * p
    } else {
        // Degree-8 minimax even polynomial on [-pi/4, pi/4] (Cephes cosf, < 1 ULP).
        let p = (((2.4433157e-5 * r2 - 1.3887316e-3) * r2 + 4.1666646e-2) * r2 - 0.5) * r2;
        1.0 + p
    };
    if (quad & 2) != 0 { -mag } else { mag }
}

/// Bit-reproducible `@strict` `sin(x)` built strictly from `CorrectlyRounded` `+ - *` (zero FMA).
#[inline]
pub fn strict_sin_f32(x: f32) -> f32 {
    strict_trig_f32(x, 0)
}

/// Bit-reproducible `@strict` `cos(x)` built strictly from `CorrectlyRounded` `+ - *`.
#[inline]
pub fn strict_cos_f32(x: f32) -> f32 {
    strict_trig_f32(x, 1)
}

/// Bit-reproducible `@strict` `exp(x)` via `2^(x / ln 2)` Cody-Waite reduction + degree-5 minimax.
#[inline]
pub fn strict_exp_f32(x: f32) -> f32 {
    if x.is_nan() {
        return 0.0;
    }
    let xc = if x < -80.0 { -80.0 } else if x > 80.0 { 80.0 } else { x };
    const LOG2_E: f32 = 1.4426950408889634;
    const LN2_HI: f32 = 0.693145751953125;
    const LN2_LO: f32 = 1.4286068203094172e-6;
    let kf = (xc * LOG2_E + if xc >= 0.0 { 0.5 } else { -0.5 }) as i32;
    let k = kf as f32;
    let r = (xc - k * LN2_HI) - k * LN2_LO;
    let poly = 1.0 + r * (1.0 + r * (0.5 + r * (0.16666667 + r * (0.041666668 + r * 0.008333334))));
    let exp_bits = ((kf + 127).clamp(1, 254) as u32) << 23;
    poly * f32::from_bits(exp_bits)
}

/// Bit-reproducible `@strict` `ln(x)` (`x` clamped `>= 1e-30`) via IEEE-754 exponent extraction.
#[inline]
pub fn strict_log_f32(x: f32) -> f32 {
    if !x.is_finite() {
        return if x.is_sign_positive() && x.is_infinite() { 88.72284 } else { -69.07755 };
    }
    let xc = if x < 1.0e-30 { 1.0e-30 } else { x };
    let bits = xc.to_bits();
    let e = ((bits >> 23) & 0xFF) as i32 - 127;
    let m = f32::from_bits((bits & 0x007F_FFFF) | 0x3F80_0000);
    // Reduce m in [1, 2) to [sqrt(0.5), sqrt(2)]
    let (mf, ef) = if m > 1.4142135 { (m * 0.5, (e + 1) as f32) } else { (m, e as f32) };
    let y = (mf - 1.0) / (mf + 1.0);
    let y2 = y * y;
    let lnm = 2.0 * y * (1.0 + y2 * (0.33333334 + y2 * (0.2 + y2 * 0.14285715)));
    ef * core::f32::consts::LN_2 + lnm
}

/// Bit-reproducible `@strict` `atan2(y, x)` built strictly from `+ - * /`.
#[inline]
pub fn strict_atan2_f32(y: f32, x: f32) -> f32 {
    let ax = x.abs();
    let ay = y.abs();
    if ax < 1.0e-30 && ay < 1.0e-30 {
        return 0.0;
    }
    let swap = ay > ax;
    let z = if swap { ax / ay } else { ay / ax };
    let z2 = z * z;
    let mut a = z * (0.9998660 + z2 * (-0.3302995 + z2 * (0.1801410 + z2 * (-0.0851330 + z2 * 0.0208351))));
    if swap {
        a = core::f32::consts::FRAC_PI_2 - a;
    }
    if x < 0.0 {
        a = core::f32::consts::PI - a;
    }
    if y < 0.0 { -a } else { a }
}

/// Error-free Knuth `TwoSum(a, b) -> (s, e)` with `a + b = s + e` exactly in IEEE-754 RNE.
#[inline]
pub fn two_sum(a: f32, b: f32) -> (f32, f32) {
    let s = a + b;
    let v = s - a;
    let e = (a - (s - v)) + (b - v);
    (s, e)
}

/// Exact `Q16.16` signed fixed-point multiply over raw `u32` bit-patterns (`(a * b) >> 16`).
/// Uses `#[inline(never)]` to avoid an ARM64 LLVM LoopVectorize miscompile on signed `i64` right shifts.
#[inline(never)]
pub fn q16_16_mul(a: u32, b: u32) -> u32 {
    let prod = i64::from(a as i32).wrapping_mul(i64::from(b as i32));
    ((prod >> 16) as i32) as u32
}

/// Evaluates a certified Tape ISA v5 word stream using raw `u32` virtual registers.
/// Returns the raw `u32` bit-pattern of `regs[out_reg]` (call `f32::from_bits` for float outputs).
pub fn eval_v5_u32(
    words: &[u32],
    consts: &[f32],
    env: &V5Env,
    out_reg: u8,
) -> u32 {
    let mut regs = [0u32; 64];
    let mut spill = [0u32; 128];
    let mut acc = 0u32;
    let mut tos = 0u32;
    let mut nos = 0u32;

    let get_u = |r: u8, regs: &[u32; 64], acc: u32, tos: u32, nos: u32| -> u32 {
        match r {
            32 => acc,
            33 => tos,
            34 => nos,
            other => regs[(other & 63) as usize],
        }
    };
    let set_u = |r: u8, val: u32, regs: &mut [u32; 64], acc: &mut u32, tos: &mut u32, nos: &mut u32| {
        match r {
            32 => {
                *nos = *tos;
                *tos = *acc;
                *acc = val;
            }
            33 => *tos = val,
            34 => *nos = val,
            other => regs[(other & 63) as usize] = val,
        }
    };

    let mut loop_stack: [(usize, u32); 4] = [(0, 0); 4];
    let mut loop_sp = 0usize;
    let mut call_stack: [(usize, usize); 4] = [(0, 0); 4];
    let mut call_sp = 0usize;

    let mut pc = 0usize;
    let mut lim = words.len();
    let mut fuel = 65_536u32;

    while fuel > 0 {
        if pc >= lim {
            if call_sp > 0 {
                call_sp -= 1;
                let (ret_pc, ret_lim) = call_stack[call_sp];
                pc = ret_pc;
                lim = ret_lim;
                continue;
            }
            break;
        }
        fuel -= 1;
        let w0 = words[pc];
        let code = (w0 & 0x7F) as u8;

        if Format::of_v5_code(code) == Format::E {
            let Some(DecodedV5::E { ext_op, dst, a, b, t, imm20, .. }) =
                decode_v5_word(w0, words.get(pc + 1).copied())
            else {
                break;
            };
            let va = f32::from_bits(get_u(a, &regs, acc, tos, nos));
            let vb = f32::from_bits(get_u(b, &regs, acc, tos, nos));
            match ext_op {
                ext::TWO_SUM => {
                    let (s, e) = two_sum(va, vb);
                    set_u(dst, s.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
                    if (dst as usize) + 1 < 64 {
                        regs[(dst + 1) as usize] = e.to_bits();
                    }
                }
                ext::DF_ADD => {
                    let a_lo = f32::from_bits(regs[((a + 1) & 63) as usize]);
                    let b_lo = f32::from_bits(regs[((b + 1) & 63) as usize]);
                    let (s, e1) = two_sum(va, vb);
                    let (hi, lo) = two_sum(s, e1 + a_lo + b_lo);
                    regs[(dst & 63) as usize] = hi.to_bits();
                    regs[((dst + 1) & 63) as usize] = lo.to_bits();
                }
                ext::DF_MUL => {
                    let a_lo = f32::from_bits(regs[((a + 1) & 63) as usize]);
                    let b_lo = f32::from_bits(regs[((b + 1) & 63) as usize]);
                    // True 48-bit Dekker `TwoProd` + cross terms.
                    let (p_hi, p_lo) = crate::math::phys::two_prod_rne(va, vb);
                    let e = p_lo + (va * b_lo) + (a_lo * vb);
                    let (hi, lo) = two_sum(p_hi, e);
                    regs[(dst & 63) as usize] = hi.to_bits();
                    regs[((dst + 1) & 63) as usize] = lo.to_bits();
                }
                ext::MOD_CELL => {
                    let spacing = consts.get(imm20 as usize).copied().unwrap_or(1.0).max(1.0e-6);
                    let limit = b as f32;
                    for k in 0..3usize {
                        let x = f32::from_bits(regs[(a as usize + k) & 63]);
                        let cell = floor_no_std(x / spacing + 0.5).clamp(-limit, limit);
                        regs[(dst as usize + k) & 63] = (x - spacing * cell).to_bits();
                    }
                }
                ext::MOD_POLAR => {
                    let sectors = (b.max(2)) as f32;
                    let an = core::f32::consts::TAU / sectors;
                    let px = f32::from_bits(regs[(a as usize) & 63]);
                    let py = f32::from_bits(regs[(a as usize + 1) & 63]);
                    let pz = f32::from_bits(regs[(a as usize + 2) & 63]);
                    let ang = strict_atan2_f32(pz, px);
                    let r = sqrt_no_std(px * px + pz * pz);
                    let sector = floor_no_std((ang + 0.5 * an) / an);
                    let a_fold = ang - an * sector;
                    regs[(dst as usize) & 63] = (r * strict_cos_f32(a_fold)).to_bits();
                    regs[(dst as usize + 1) & 63] = py.to_bits();
                    regs[(dst as usize + 2) & 63] = (r * strict_sin_f32(a_fold)).to_bits();
                }
                ext::LEAPFROG_STEP => {
                    // Bit-reversible integer leapfrog: v += a_force * dt_q; x += v * dt_q
                    let x = get_u(dst, &regs, acc, tos, nos);
                    let v = get_u(a, &regs, acc, tos, nos);
                    let force = get_u(b, &regs, acc, tos, nos);
                    let dt_q = get_u(t, &regs, acc, tos, nos);
                    let (xn, vn) = crate::math::phys::leapfrog_step_q16(
                        x as i32,
                        v as i32,
                        force as i32,
                        dt_q as i32,
                    );
                    regs[(dst & 63) as usize] = xn as u32;
                    regs[(a & 63) as usize] = vn as u32;
                }
                ext::DOT3_COMP => {
                    let av = [
                        f32::from_bits(regs[(a as usize) & 63]),
                        f32::from_bits(regs[(a as usize + 1) & 63]),
                        f32::from_bits(regs[(a as usize + 2) & 63]),
                    ];
                    let bv = [
                        f32::from_bits(regs[(b as usize) & 63]),
                        f32::from_bits(regs[(b as usize + 1) & 63]),
                        f32::from_bits(regs[(b as usize + 2) & 63]),
                    ];
                    let res = crate::math::phys::dot3_compensated(av, bv);
                    set_u(dst, res.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
                }
                ext::IMPLICIT_ROOT => {
                    let eps = consts.get(imm20 as usize).copied().unwrap_or(1.0e-3);
                    let res = crate::math::geo::implicit_root_damped(va, vb, eps);
                    set_u(dst, res.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
                }
                ext::HERO_SPEC4 => {
                    let c0 = consts.get(imm20 as usize).copied().unwrap_or(0.0);
                    let c1 = consts.get(imm20 as usize + 1).copied().unwrap_or(0.0);
                    let c2 = consts.get(imm20 as usize + 2).copied().unwrap_or(0.0);
                    let film_nm = f32::from_bits(get_u(t, &regs, acc, tos, nos));
                    let rgb = crate::math::spectral::eval_hero_spec4_rgb(va, [c0, c1, c2], film_nm, 1.38, vb);
                    regs[(dst as usize) & 63] = rgb[0].to_bits();
                    regs[(dst as usize + 1) & 63] = rgb[1].to_bits();
                    regs[(dst as usize + 2) & 63] = rgb[2].to_bits();
                }
                ext::MBOIT4_ACCUM => {
                    let mut m = crate::math::spectral::Mboit4Moments {
                        b0: f32::from_bits(regs[(dst as usize) & 63]),
                        b: [
                            f32::from_bits(regs[(dst as usize + 1) & 63]),
                            f32::from_bits(regs[(dst as usize + 2) & 63]),
                            f32::from_bits(regs[(dst as usize + 3) & 63]),
                            f32::from_bits(regs[(dst as usize + 4) & 63]),
                        ],
                    };
                    m.accum(va, vb);
                    regs[(dst as usize) & 63] = m.b0.to_bits();
                    for k in 0..4 {
                        regs[(dst as usize + 1 + k) & 63] = m.b[k].to_bits();
                    }
                }
                ext::MBOIT4_RESOLVE => {
                    let m = crate::math::spectral::Mboit4Moments {
                        b0: f32::from_bits(regs[(a as usize) & 63]),
                        b: [
                            f32::from_bits(regs[(a as usize + 1) & 63]),
                            f32::from_bits(regs[(a as usize + 2) & 63]),
                            f32::from_bits(regs[(a as usize + 3) & 63]),
                            f32::from_bits(regs[(a as usize + 4) & 63]),
                        ],
                    };
                    let tr = m.resolve_transmittance(vb);
                    set_u(dst, tr.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
                }
                ext::SE3_EXP => {
                    let q = [
                        f32::from_bits(regs[(a as usize) & 63]),
                        f32::from_bits(regs[(a as usize + 1) & 63]),
                        f32::from_bits(regs[(a as usize + 2) & 63]),
                        f32::from_bits(regs[(a as usize + 3) & 63]),
                    ];
                    let om = [
                        f32::from_bits(regs[(b as usize) & 63]),
                        f32::from_bits(regs[(b as usize + 1) & 63]),
                        f32::from_bits(regs[(b as usize + 2) & 63]),
                    ];
                    let qn = crate::math::phys::se3_exp_quat(q, om, env.dt);
                    for k in 0..4 {
                        regs[(dst as usize + k) & 63] = qn[k].to_bits();
                    }
                }
                ext::MODAL16_STEP => {
                    // Single-mode symplectic step on (dst=s, a=c, b=eps, t=decay)
                    let s = f32::from_bits(regs[(dst as usize) & 63]);
                    let c = f32::from_bits(regs[(a as usize) & 63]);
                    let e = f32::from_bits(regs[(b as usize) & 63]);
                    let d = f32::from_bits(regs[(t as usize) & 63]);
                    let s1 = d * (s + e * c);
                    let c1 = d * (c - e * s1);
                    regs[(dst as usize) & 63] = s1.to_bits();
                    regs[(a as usize) & 63] = c1.to_bits();
                }
                _ => {
                    set_u(dst, 0, &mut regs, &mut acc, &mut tos, &mut nos);
                }
            }
            pc += 2;
            continue;
        }

        let Some(dec) = decode_v5_word(w0, None) else {
            break;
        };

        match dec {
            DecodedV5::R { code, dst, a, b, t } => {
                if code == v5::NOP as u8 {
                    pc += 1;
                    continue;
                }
                let ua = get_u(a, &regs, acc, tos, nos);
                let ub = get_u(b, &regs, acc, tos, nos);
                let ut = get_u(t, &regs, acc, tos, nos);
                let va = f32::from_bits(ua);
                let vb = f32::from_bits(ub);
                let vt = f32::from_bits(ut);
                let out_bits: u32 = match code as u32 {
                    v5::NEG => (-va).to_bits(),
                    v5::ABS => va.abs().to_bits(),
                    v5::SQRT => sqrt_no_std(va.max(0.0)).to_bits(),
                    v5::RSQRT => (1.0 / sqrt_no_std(va.max(1.0e-30))).to_bits(),
                    v5::SIN => strict_sin_f32(va).to_bits(),
                    v5::COS => strict_cos_f32(va).to_bits(),
                    v5::EXP => strict_exp_f32(va).to_bits(),
                    v5::LOG => strict_log_f32(va).to_bits(),
                    v5::COPY => ua, // raw bit-exact copy!
                    v5::FLOOR => floor_no_std(va).to_bits(),
                    v5::FRACT => (va - floor_no_std(va)).to_bits(),
                    v5::CLAMP01 => va.clamp(0.0, 1.0).to_bits(),
                    v5::FADE5 => {
                        let u = va.clamp(0.0, 1.0);
                        (u * u * u * (u * (u * 6.0 - 15.0) + 10.0)).to_bits()
                    }
                    v5::HERMITE3 => {
                        let u = va.clamp(0.0, 1.0);
                        (u * u * (3.0 - 2.0 * u)).to_bits()
                    }
                    v5::LEN3 => {
                        let x = f32::from_bits(regs[(a as usize) & 63]);
                        let y = f32::from_bits(regs[(a as usize + 1) & 63]);
                        let z = f32::from_bits(regs[(a as usize + 2) & 63]);
                        sqrt_no_std(x * x + y * y + z * z).to_bits()
                    }
                    v5::ADD => (va + vb).to_bits(),
                    v5::SUB => (va - vb).to_bits(),
                    v5::MUL => (va * vb).to_bits(),
                    v5::DIV => tape_div(va, vb).to_bits(),
                    v5::MIN => tape_min_strict(va, vb).to_bits(),
                    v5::MAX => tape_max_strict(va, vb).to_bits(),
                    v5::STEP => (if va < vb { 1.0f32 } else { 0.0f32 }).to_bits(),
                    v5::MOD => {
                        if vb.abs() < crate::DIV_EPS {
                            0.0f32.to_bits()
                        } else {
                            (va - vb * floor_no_std(va / vb)).to_bits()
                        }
                    }
                    v5::ATAN2 => strict_atan2_f32(va, vb).to_bits(),
                    v5::SQ_ADD => (va * va + vb * vb).to_bits(),
                    v5::LEN2 => sqrt_no_std((va * va + vb * vb).max(0.0)).to_bits(),
                    v5::DOT3 => {
                        let ax = f32::from_bits(regs[(a as usize) & 63]);
                        let ay = f32::from_bits(regs[(a as usize + 1) & 63]);
                        let az = f32::from_bits(regs[(a as usize + 2) & 63]);
                        let bx = f32::from_bits(regs[(b as usize) & 63]);
                        let by = f32::from_bits(regs[(b as usize + 1) & 63]);
                        let bz = f32::from_bits(regs[(b as usize + 2) & 63]);
                        (ax * bx + ay * by + az * bz).to_bits()
                    }
                    v5::ABS_SIN => strict_sin_f32(va).abs().to_bits(),
                    v5::FMA => (va * vb + vt).to_bits(),
                    v5::FMS => (va * vb - vt).to_bits(),
                    v5::SAT_FMA => (va * vb + vt).clamp(0.0, 1.0).to_bits(),
                    v5::MIX => (va + (vb - va) * vt).to_bits(),
                    v5::SELECT => if va > 0.0 { ub } else { ut },
                    v5::PACK_2X16 => {
                        let lo = crate::encode::f16_bits_from_f32(va) as u32;
                        let hi = crate::encode::f16_bits_from_f32(vb) as u32;
                        lo | (hi << 16)
                    }
                    v5::UNPACK_2X16 => {
                        let lo = crate::encode::f32_from_f16_bits((ua & 0xFFFF) as u16);
                        lo.to_bits()
                    }
                    v5::Q32_ADD => ua.wrapping_add(ub),
                    v5::Q32_MUL => q16_16_mul(ua, ub),
                    v5::FOLD_SYMM => {
                        for k in 0..3usize {
                            let x = f32::from_bits(regs[(a as usize + k) & 63]);
                            let out_x = if ((b >> k) & 1) != 0 { x.abs() } else { x };
                            regs[(dst as usize + k) & 63] = out_x.to_bits();
                        }
                        pc += 1;
                        continue;
                    }
                    _ => 0,
                };
                set_u(dst, out_bits, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            DecodedV5::M { code, dst, base, imm7, .. } => {
                if code == v5::SPILL_LD_ST as u8 {
                    let slot = (imm7 as usize) & 127;
                    if base == 0 {
                        set_u(dst, spill[slot], &mut regs, &mut acc, &mut tos, &mut nos);
                    } else {
                        spill[slot] = get_u(dst, &regs, acc, tos, nos);
                    }
                }
            }
            DecodedV5::I { code, dst, a, imm12, is_pool } => {
                match code as u32 {
                    v5::FOR_BOUNDED => {
                        let trip = (imm12 as u32).max(1);
                        if loop_sp < 4 {
                            loop_stack[loop_sp] = (pc + 1, trip);
                            loop_sp += 1;
                        }
                    }
                    v5::END_FOR => {
                        if loop_sp > 0 {
                            let (body_pc, rem) = loop_stack[loop_sp - 1];
                            if rem > 1 {
                                loop_stack[loop_sp - 1].1 = rem - 1;
                                pc = body_pc;
                                continue;
                            } else {
                                loop_sp -= 1;
                            }
                        }
                    }
                    v5::SKIP_IF_FALSE => {
                        // Strictly ExactInt (`cond == 0`) so `CMP_MASK` (`1u32`) is immune to FTZ.
                        let cond = get_u(a, &regs, acc, tos, nos);
                        if cond == 0 {
                            pc += 1 + imm12 as usize;
                            continue;
                        }
                    }
                    v5::SKIP_IF_GT => {
                        let va = f32::from_bits(get_u(a, &regs, acc, tos, nos));
                        let vd = f32::from_bits(get_u(dst, &regs, acc, tos, nos));
                        if va > vd {
                            pc += 1 + imm12 as usize;
                            continue;
                        }
                    }
                    v5::SKIP_IF_SCALE_LT => {
                        let scale = env.w[0].max(env.w[1]).max(env.w[2]);
                        let vd = f32::from_bits(get_u(dst, &regs, acc, tos, nos));
                        if scale < vd {
                            pc += 1 + imm12 as usize;
                            continue;
                        }
                    }
                    v5::SEG_END => break,
                    v5::ENV => {
                        set_u(dst, env.read_u32(imm12), &mut regs, &mut acc, &mut tos, &mut nos);
                    }
                    _ => {
                        let c = if is_pool {
                            consts.get(imm12 as usize).copied().unwrap_or(0.0)
                        } else {
                            decode_f12_v5(imm12 as u32).unwrap_or(0.0)
                        };
                        let va = f32::from_bits(get_u(a, &regs, acc, tos, nos));
                        let out = match code as u32 {
                            v5::X => env.p[0] - c,
                            v5::Y => env.p[1] - c,
                            v5::Z => env.p[2] - c,
                            v5::CONST => c,
                            v5::ADD_C => va + c,
                            v5::MUL_C => va * c,
                            v5::BOX_AX => va.abs() - c,
                            v5::POW => strict_exp_f32(strict_log_f32(va.max(1.0e-30)) * c),
                            v5::NORM3 => {
                                let x = f32::from_bits(regs[(a as usize) & 63]);
                                let y = f32::from_bits(regs[(a as usize + 1) & 63]);
                                let z = f32::from_bits(regs[(a as usize + 2) & 63]);
                                let l = sqrt_no_std(x * x + y * y + z * z);
                                if l > 1.0e-20 {
                                    let lane = if c < 0.5 { x } else if c < 1.5 { y } else { z };
                                    lane / l
                                } else {
                                    0.0
                                }
                            }
                            _ => 0.0,
                        };
                        set_u(dst, out.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
                    }
                }
            }
            DecodedV5::S { code, dst, a, b, imm7 } => {
                let ua = get_u(a, &regs, acc, tos, nos);
                let ub = get_u(b, &regs, acc, tos, nos);
                let out_u = match code as u32 {
                    v5::SMIN | v5::SMAX => {
                        let va = f32::from_bits(ua);
                        let vb = f32::from_bits(ub);
                        let k = consts.get(imm7 as usize).copied().unwrap_or(0.0);
                        let res = if code as u32 == v5::SMIN {
                            smin_strict(va, vb, k)
                        } else {
                            -smin_strict(-va, -vb, k)
                        };
                        res.to_bits()
                    }
                    v5::I32_ALU => match imm7 {
                        0 => ua.wrapping_add(ub),
                        1 => ua.wrapping_sub(ub),
                        2 => ua.wrapping_mul(ub),
                        3 => if ub == 0 { 0 } else { ua / ub },
                        4 => if ub == 0 { 0 } else { ua % ub },
                        _ => 0,
                    },
                    v5::BIT_ALU => match imm7 {
                        0 => ua & ub,
                        1 => ua | ub,
                        2 => ua ^ ub,
                        3 => ua.wrapping_shl(ub & 31),
                        4 => ua.wrapping_shr(ub & 31),
                        _ => 0,
                    },
                    v5::CMP_MASK => {
                        let cond = match imm7 {
                            0 => ua == ub,
                            1 => ua < ub,
                            2 => (ua as i32) < (ub as i32),
                            3 => f32::from_bits(ua) < f32::from_bits(ub),
                            _ => false,
                        };
                        if cond { 1u32 } else { 0u32 }
                    }
                    v5::QMC_SAMPLE => {
                        let [sx, _sy] = crate::math::stoch::qmc_sample_2d(ua, ub, env.frame_id, imm7 as u32);
                        sx.to_bits()
                    }
                    _ => 0,
                };
                set_u(dst, out_u, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            DecodedV5::P { code, dst, a, pool_idx, .. } => {
                let base = (pool_idx as usize) * 4;
                let k0 = consts.get(base).copied().unwrap_or(0.0);
                let k1 = consts.get(base + 1).copied().unwrap_or(0.0);
                let k2 = consts.get(base + 2).copied().unwrap_or(0.0);
                let k3 = consts.get(base + 3).copied().unwrap_or(0.0);
                let va = f32::from_bits(get_u(a, &regs, acc, tos, nos));
                if code as u32 == v5::MOTOR_XFORM {
                    let m = crate::math::geo::PgaMotor {
                        r: [k0, k1, k2, k3],
                        d: [
                            consts.get(base + 4).copied().unwrap_or(0.0),
                            consts.get(base + 5).copied().unwrap_or(0.0),
                            consts.get(base + 6).copied().unwrap_or(0.0),
                            consts.get(base + 7).copied().unwrap_or(0.0),
                        ],
                    };
                    let pt = [
                        f32::from_bits(regs[(a as usize) & 63]),
                        f32::from_bits(regs[(a as usize + 1) & 63]),
                        f32::from_bits(regs[(a as usize + 2) & 63]),
                    ];
                    let out_p = m.xform_point(pt);
                    regs[(dst as usize) & 63] = out_p[0].to_bits();
                    regs[(dst as usize + 1) & 63] = out_p[1].to_bits();
                    regs[(dst as usize + 2) & 63] = out_p[2].to_bits();
                    pc += 1;
                    continue;
                }
                let out = match code as u32 {
                    v5::AFFINE_P => env.p[0] * k0 + env.p[1] * k1 + env.p[2] * k2 + k3,
                    v5::SMOOTHSTEP_C => {
                        let u = (va * k0 + k1).clamp(0.0, 1.0);
                        u * u * (3.0 - 2.0 * u)
                    }
                    v5::MIX_C => k0 + k1 * va,
                    v5::SIN_C => strict_sin_f32(va * k0 + k1),
                    _ => 0.0,
                };
                set_u(dst, out.to_bits(), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            DecodedV5::C { rel_off, sub_len } => {
                if sub_len == 0 {
                    if call_sp > 0 {
                        call_sp -= 1;
                        let (ret_pc, ret_lim) = call_stack[call_sp];
                        pc = ret_pc;
                        lim = ret_lim;
                        continue;
                    }
                    break;
                } else if call_sp < 4 {
                    call_stack[call_sp] = (pc + 1, lim);
                    call_sp += 1;
                    pc = (rel_off as usize) * 4;
                    lim = (pc + sub_len as usize).min(words.len());
                    continue;
                }
            }
            DecodedV5::E { .. } => {}
        }
        pc += 1;
    }

    get_u(out_reg, &regs, acc, tos, nos)
}

#[inline]
fn smin_strict(a: f32, b: f32, k: f32) -> f32 {
    let mn = tape_min_strict(a, b);
    if k <= 1.0e-8 {
        mn
    } else {
        let h = (k - (a - b).abs()).max(0.0) * (1.0 / k);
        mn - (0.25 * k) * (h * h)
    }
}

#[inline]
fn floor_no_std(x: f32) -> f32 {
    #[cfg(feature = "std")]
    {
        x.floor()
    }
    #[cfg(not(feature = "std"))]
    {
        if x == 0.0 || !x.is_finite() {
            return x;
        }
        let i = x as i64 as f32;
        if x < i { i - 1.0 } else { i }
    }
}

#[inline]
fn sqrt_no_std(x: f32) -> f32 {
    #[cfg(feature = "std")]
    {
        x.sqrt()
    }
    #[cfg(not(feature = "std"))]
    {
        if x <= 0.0 || !x.is_finite() {
            return if x.is_nan() { x } else if x == f32::INFINITY { x } else { 0.0 };
        }
        // Double-rounding-free IEEE-754 RNE `sqrtf`: 53-bit `f64` Newton refinement converges
        // to full 53-bit accuracy in 5 steps, and `sqrt` of a 24-bit `f32` can never land on an
        // exact `f32` midpoint, so `(y as f32)` is bit-exact IEEE-754 `f32::sqrt` for every float.
        let xd = x as f64;
        let mut y = f32::from_bits(0x1fbd_1df5 + (x.to_bits() >> 1)) as f64;
        for _ in 0..5 {
            y = 0.5 * (y + xd / y);
        }
        y as f32
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{encode_f12_v5, pack_i, pack_m, pack_r, pack_s};

    #[test]
    fn u32_register_preserves_exact_frame_id_and_spill_slots() {
        let mut e = V5Env::default();
        e.frame_id = 0xDEAD_BEEF; // Would lose 8 bits if stored in f32!
        let words = [
            pack_i(v5::ENV, 0, 0, env::FRAME_ID as u16 as u32, false),
            pack_m(v5::SPILL_LD_ST, 0, 1, 0, 7), // store r0 -> spill[7]
            pack_i(v5::CONST, 0, 0, encode_f12_v5(0.0).unwrap(), false), // clobber r0
            pack_m(v5::SPILL_LD_ST, 5, 0, 0, 7), // load spill[7] -> r5
            pack_s(v5::BIT_ALU, 6, 5, 5, 2), // xor r5, r5 -> 0
            pack_r(v5::COPY, 7, 5, 0, 0),
        ];
        assert_eq!(eval_v5_u32(&words, &[], &e, 7), 0xDEAD_BEEF);
        assert_eq!(eval_v5_u32(&words, &[], &e, 6), 0);
    }
}
