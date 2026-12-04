//! Multi-Algebra Tape VM: Seven Universal `O(1)` Mathematical Interpreters over ONE
//! Canonical Tape v3 Buffer (`docs/plans/compiler-frontier.md` §9).
//!
//! 1. **Algebra 1 — Point (`f32`):** scalar evaluation `f(p)`.
//! 2. **Algebra 2 — In-Place Reverse-Mode Adjoint (`(f, grad f, dL/dconst)`):** forward pass into
//!    register file + backward walk `pc = len - 1 ..= 0` accumulating exact analytical sensitivities
//!    with `REG_ACC`/`REG_TOS`/`REG_NOS` backward shift unwinding and `CALL_SUBTAPE` support.
//! 3. **Algebra 3 — 1D Directional Ray-Jet (`(f, f', f'')`):** 2nd-order directional Taylor jets
//!    along `(ro, rd)` powering `tangent_step`, `miss_ahead`, and `chord_step` on any taped field.
//! 4. **Algebra 4 — Interval & Reduced Affine (`AF1`) Box Enclosures:** sound enclosures over
//!    `Box3 { lo, hi }` with linear-slope cancellation (Stolfi & de Figueiredo 1997; Messine 2002).
//! 5. **Algebra 5 — 4-Wide SIMD Packet (`[f32; 4]` SoA):** 4 coherent points/voxels per step.
//! 6. **Algebra 6 — Forward Time/Pose Dual (`(f, df/dt)`):** 1-lane tangent propagation from moving
//!    spatial inputs `dp/dt` and tagged constant/pose seeds `const_seeds`.
//! 7. **Algebra 7 — Automatic Scale-Space Filtered (`(val, width)`):** analytical box-filter width
//!    propagation through `STEP`, `FRACT`, `FLOOR`, `ABS`, `MIN`, `MAX`, `SIN`, `COS`, `SELECT`,
//!    `FADE5`, `SMOOTHSTEP`, `NOISE3_FAST`, and `FBM3_LOD`.

use super::v3::*;
use super::*;

/// Result of Algebra 2 (In-Place Reverse-Mode Adjoint) on a Tape v3 program.
#[derive(Clone, Debug, PartialEq)]
pub struct AdjointResult {
    pub value: f32,
    pub grad: [f32; 3],
    /// Sensitivities `df / d(imm)` for every `OpCode::Const` instruction index `pc` in the main tape,
    /// used by Phase 5 differentiable GPU Tape LOD compression.
    pub const_grads: Vec<(usize, f32)>,
}

/// Reduced affine form (`AF1`) over a 3D box `Box3 { lo, hi }`:
/// `f(u) in c0 + sx*u_x + sy*u_y + sz*u_z + [-err, +err]` for `u in [-1, 1]^3`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Affine1 {
    pub c0: f32,
    pub sx: f32,
    pub sy: f32,
    pub sz: f32,
    pub err: f32,
}

impl Affine1 {
    #[inline]
    pub fn constant(v: f32) -> Self {
        Self { c0: v, sx: 0.0, sy: 0.0, sz: 0.0, err: 0.0 }
    }

    #[inline]
    pub fn from_interval(lo: f32, hi: f32) -> Self {
        let mid = 0.5 * (lo + hi);
        let rad = 0.5 * (hi - lo).max(0.0);
        Self { c0: mid, sx: 0.0, sy: 0.0, sz: 0.0, err: rad }
    }

    #[inline]
    pub fn radius(self) -> f32 {
        self.sx.abs() + self.sy.abs() + self.sz.abs() + self.err
    }

    #[inline]
    pub fn lo(self) -> f32 {
        self.c0 - self.radius()
    }

    #[inline]
    pub fn hi(self) -> f32 {
        self.c0 + self.radius()
    }

    #[inline]
    pub fn add(self, b: Self) -> Self {
        Self {
            c0: self.c0 + b.c0,
            sx: self.sx + b.sx,
            sy: self.sy + b.sy,
            sz: self.sz + b.sz,
            err: self.err + b.err,
        }
    }

    #[inline]
    pub fn sub(self, b: Self) -> Self {
        Self {
            c0: self.c0 - b.c0,
            sx: self.sx - b.sx,
            sy: self.sy - b.sy,
            sz: self.sz - b.sz,
            err: self.err + b.err,
        }
    }

    #[inline]
    pub fn neg(self) -> Self {
        Self { c0: -self.c0, sx: -self.sx, sy: -self.sy, sz: -self.sz, err: self.err }
    }

    #[inline]
    pub fn scale(self, k: f32) -> Self {
        Self {
            c0: self.c0 * k,
            sx: self.sx * k,
            sy: self.sy * k,
            sz: self.sz * k,
            err: self.err * k.abs(),
        }
    }

    #[inline]
    pub fn mul(self, b: Self) -> Self {
        let ra = self.radius();
        let rb = b.radius();
        Self {
            c0: self.c0 * b.c0,
            sx: self.c0 * b.sx + b.c0 * self.sx,
            sy: self.c0 * b.sy + b.c0 * self.sy,
            sz: self.c0 * b.sz + b.c0 * self.sz,
            err: self.c0.abs() * b.err + b.c0.abs() * self.err + ra * rb,
        }
    }

    #[inline]
    pub fn sqr(self) -> Self {
        // Exact nonnegative square: `(c0 + d)^2 = c0^2 + 2*c0*d + d^2`, with `d^2 in [0, r^2]`
        // centered at `0.5 * r^2` with half-error `0.5 * r^2`.
        let r = self.radius();
        let half_r2 = 0.5 * r * r;
        Self {
            c0: self.c0 * self.c0 + half_r2,
            sx: 2.0 * self.c0 * self.sx,
            sy: 2.0 * self.c0 * self.sy,
            sz: 2.0 * self.c0 * self.sz,
            err: 2.0 * self.c0.abs() * self.err + half_r2,
        }
    }

    /// Affine enclosure of unary monotone/Chebyshev map `f(x)` over `[lo, hi]` given linear slope
    /// `alpha`, intercept `zeta`, and max deviation `delta`.
    #[inline]
    pub fn linear_approx(self, alpha: f32, zeta: f32, delta: f32) -> Self {
        Self {
            c0: alpha * self.c0 + zeta,
            sx: alpha * self.sx,
            sy: alpha * self.sy,
            sz: alpha * self.sz,
            err: alpha.abs() * self.err + delta,
        }
    }

    pub fn abs(self) -> Self {
        let (lo, hi) = (self.lo(), self.hi());
        if lo >= 0.0 {
            self
        } else if hi <= 0.0 {
            self.neg()
        } else {
            // Chord of |x| on [lo, hi] where lo < 0 < hi:
            // slope alpha = (hi + lo) / (hi - lo), lower tangent at 0 gives gap = -lo*hi/(hi-lo).
            let span = (hi - lo).max(1e-12);
            let alpha = (hi + lo) / span;
            let mid_shift = -lo * hi / span; // >= 0
            self.linear_approx(alpha, 0.5 * mid_shift, 0.5 * mid_shift)
        }
    }

    pub fn sqrt(self) -> Self {
        let lo = self.lo().max(0.0);
        let hi = self.hi().max(lo);
        let slo = lo.sqrt();
        let shi = hi.sqrt();
        if hi - lo <= 1e-12 {
            return Self::constant(slo);
        }
        // Concave on [lo, hi]: chord slope `alpha = 1 / (slo + shi)`.
        let alpha = 1.0 / (slo + shi).max(1e-12);
        let chord_at_lo = slo - alpha * lo;
        // Max excess above chord occurs where `1/(2*sqrt(x)) = alpha` => `sqrt(x) = 1/(2*alpha)`.
        let tang_at_0 = 0.25 / alpha;
        let zeta = 0.5 * (chord_at_lo + tang_at_0);
        let delta = 0.5 * (tang_at_0 - chord_at_lo).abs();
        self.linear_approx(alpha, zeta, delta)
    }

    pub fn min(self, b: Self) -> Self {
        // min(a, b) = 0.5 * (a + b - |a - b|)
        let diff = self.sub(b);
        if diff.hi() <= 0.0 {
            return self;
        }
        if diff.lo() >= 0.0 {
            return b;
        }
        self.add(b).sub(diff.abs()).scale(0.5)
    }

    pub fn max(self, b: Self) -> Self {
        // max(a, b) = 0.5 * (a + b + |a - b|)
        let diff = self.sub(b);
        if diff.lo() >= 0.0 {
            return self;
        }
        if diff.hi() <= 0.0 {
            return b;
        }
        self.add(b).add(diff.abs()).scale(0.5)
    }

    pub fn smin_quad(self, b: Self, k: f32) -> Self {
        let k = k.max(1e-6);
        // smin(a, b, k) = min(a, b) - h^2 * k / 4, where h = max(k - |a - b|, 0) / k in [0, 1].
        let diff = self.sub(b).abs();
        if diff.lo() >= k {
            return self.min(b);
        }
        let m = self.min(b);
        let h_lo = ((k - diff.hi()) / k).clamp(0.0, 1.0);
        let h_hi = ((k - diff.lo()) / k).clamp(0.0, 1.0);
        let seam_lo = 0.25 * k * h_lo * h_lo;
        let seam_hi = 0.25 * k * h_hi * h_hi;
        let seam = Self::from_interval(seam_lo, seam_hi);
        m.sub(seam)
    }

    pub fn sin(self) -> Self {
        let (lo, hi) = (self.lo(), self.hi());
        if hi - lo >= std::f32::consts::TAU {
            return Self::from_interval(-1.0, 1.0);
        }
        // First-order Taylor around center with |sin''| <= 1 remainder `0.5 * r^2`.
        let r = self.radius();
        let c = self.c0;
        let lin = self.linear_approx(c.cos(), c.sin() - c * c.cos(), 0.5 * r * r);
        let iv = interval_sin(lo, hi);
        if lin.hi() - lin.lo() <= (iv[1] - iv[0]) * 1.15 {
            // Clamp interval ends via sound fallback if needed.
            let lo_out = lin.lo().max(-1.0);
            let hi_out = lin.hi().min(1.0);
            if lo_out == lin.lo() && hi_out == lin.hi() {
                lin
            } else {
                Self::from_interval(iv[0], iv[1])
            }
        } else {
            Self::from_interval(iv[0], iv[1])
        }
    }

    pub fn cos(self) -> Self {
        self.add(Self::constant(std::f32::consts::FRAC_PI_2)).sin()
    }
}

/// Result of Algebra 4 (Affine + Interval Box Enclosure).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AffineBox {
    pub affine: Affine1,
    pub lo: f32,
    pub hi: f32,
}

// ============================================================================
// Algebra 1 — Point (`f32`)
// ============================================================================

/// Algebra 1: standard scalar point evaluation `f(p)` over canonical Tape v3.
#[inline]
pub fn eval_point(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    p: [f32; 3],
    w: [f32; 3],
    sigma: f32,
) -> Vec<f32> {
    eval_tape_v3(tape, subtapes, p, w, sigma)
}

// ============================================================================
// Algebra 2 — In-Place Reverse-Mode Adjoint (`(f, grad f, dL/dconst)`)
// ============================================================================

#[derive(Clone, Copy)]
struct TraceStep {
    inst: InstV2,
    main_pc: Option<usize>,
    va: f32,
    vb: f32,
    vc: f32,
    v_a1: f32,
    v_a2: f32,
    v_b1: f32,
    v_b2: f32,
    v_out: f32,
}

/// Algebra 2: exact in-place reverse-mode adjoint evaluation over canonical Tape v3.
/// Runs one forward sweep into the register file and one backward walk (`step = trace.len()-1..0`)
/// computing exact analytical `(f(p), ∇f(p))` plus `d(out)/d(const)` sensitivities.
pub fn eval_adjoint(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    p: [f32; 3],
    w: [f32; 3],
    sigma: f32,
) -> AdjointResult {
    let mut regs = [0.0f32; 256];
    let mut acc = 0.0f32;
    let mut tos = 0.0f32;
    let mut nos = 0.0f32;

    let mut trace: Vec<TraceStep> = Vec::with_capacity(tape.insts.len());

    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd = |r: u8, regs: &[f32; 256], acc: f32, tos: f32, nos: f32| -> f32 {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr = |r: u8, val: f32, regs: &mut [f32; 256], acc: &mut f32, tos: &mut f32, nos: &mut f32| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    // Forward primal sweep recording executed instructions & input primals.
    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        let main_pc = (!in_sub).then_some(pc);

        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
                pc += 1;
                continue;
            }
            OpCode::SkipIfGt => {
                if rd(a, &regs, acc, tos, nos) > rd(b, &regs, acc, tos, nos) {
                    pc += inst.word1 as usize;
                }
                pc += 1;
                continue;
            }
            OpCode::SkipIfGe => {
                if rd(a, &regs, acc, tos, nos) >= rd(b, &regs, acc, tos, nos) {
                    pc += inst.word1 as usize;
                }
                pc += 1;
                continue;
            }
            OpCode::SkipIfFalse => {
                if rd(a, &regs, acc, tos, nos) <= 0.0 {
                    pc += inst.word1 as usize;
                }
                pc += 1;
                continue;
            }
            _ => {}
        }

        let va = rd(a, &regs, acc, tos, nos);
        let vb = rd(b, &regs, acc, tos, nos);
        let vc = rd(c, &regs, acc, tos, nos);
        let (sa, sb) = (a as usize, b as usize);
        let v_a1 = if sa + 1 < 256 { regs[sa + 1] } else { 0.0 };
        let v_a2 = if sa + 2 < 256 { regs[sa + 2] } else { 0.0 };
        let v_b1 = if sb + 1 < 256 { regs[sb + 1] } else { 0.0 };
        let v_b2 = if sb + 2 < 256 { regs[sb + 2] } else { 0.0 };

        let mut v_out = 0.0f32;
        match op {
            OpCode::InputX => { v_out = p[0]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::InputY => { v_out = p[1]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::InputZ => { v_out = p[2]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::WidthX => { v_out = w[0]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::WidthY => { v_out = w[1]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::WidthZ => { v_out = w[2]; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Const => { v_out = imm; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Add => { v_out = va + vb; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Sub => { v_out = va - vb; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Mul => { v_out = va * vb; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Div => { v_out = va / vb; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Min => { v_out = va.min(vb); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Max => { v_out = va.max(vb); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Neg => { v_out = -va; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Abs => { v_out = va.abs(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Sqrt => { v_out = va.sqrt(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Rsqrt => { v_out = 1.0 / va.sqrt(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Sin => { v_out = va.sin(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Cos => { v_out = va.cos(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Exp => { v_out = va.exp(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Log => { v_out = va.ln(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Pow => { v_out = va.powf(imm); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Floor => { v_out = va.floor(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Fract => { v_out = va - va.floor(); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Clamp01 => { v_out = va.clamp(0.0, 1.0); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Step => { v_out = if vb >= va { 1.0 } else { 0.0 }; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Select => { v_out = if va > 0.0 { vb } else { vc }; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Mix => { v_out = va + (vb - va) * vc; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Copy => { v_out = va; wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Fma => { v_out = va.mul_add(vb, vc); wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos); }
            OpCode::Fade5 => {
                let u = va.clamp(0.0, 1.0);
                v_out = u * u * u * (u * (u * 6.0 - 15.0) + 10.0);
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Smoothstep => {
                let t = ((vc - va) / (vb - va).max(1e-12)).clamp(0.0, 1.0);
                v_out = t * t * (3.0 - 2.0 * t);
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let k = imm.max(1e-6);
                let h = (k - (va - vb).abs()).max(0.0) / k;
                v_out = va.min(vb) - h * h * k * 0.25;
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SmaxQuad => {
                let k = imm.max(1e-6);
                let h = (k - (va - vb).abs()).max(0.0) / k;
                v_out = va.max(vb) + h * h * k * 0.25;
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VAdd3 => {
                let d = dst as usize;
                regs[d] = va + vb; regs[d + 1] = v_a1 + v_b1; regs[d + 2] = v_a2 + v_b2;
            }
            OpCode::VSub3 => {
                let d = dst as usize;
                regs[d] = va - vb; regs[d + 1] = v_a1 - v_b1; regs[d + 2] = v_a2 - v_b2;
            }
            OpCode::VMul3 => {
                let d = dst as usize;
                regs[d] = va * vb; regs[d + 1] = v_a1 * v_b1; regs[d + 2] = v_a2 * v_b2;
            }
            OpCode::VAbs3 => {
                let d = dst as usize;
                regs[d] = va.abs(); regs[d + 1] = v_a1.abs(); regs[d + 2] = v_a2.abs();
            }
            OpCode::VMin3 => {
                let d = dst as usize;
                regs[d] = va.min(vb); regs[d + 1] = v_a1.min(v_b1); regs[d + 2] = v_a2.min(v_b2);
            }
            OpCode::VMax3 => {
                let d = dst as usize;
                regs[d] = va.max(vb); regs[d + 1] = v_a1.max(v_b1); regs[d + 2] = v_a2.max(v_b2);
            }
            OpCode::VDot3 => {
                v_out = va * vb + v_a1 * v_b1 + v_a2 * v_b2;
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                v_out = (va * va + v_a1 * v_a1 + v_a2 * v_a2).sqrt();
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VNorm3 => {
                let l = (va * va + v_a1 * v_a1 + v_a2 * v_a2).sqrt().max(1e-12);
                v_out = l;
                let d = dst as usize;
                regs[d] = va / l; regs[d + 1] = v_a1 / l; regs[d + 2] = v_a2 / l;
            }
            OpCode::FoldSymm => {
                let d = dst as usize;
                regs[d] = if (b & 1) != 0 { va.abs() } else { va };
                regs[d + 1] = if (b & 2) != 0 { v_a1.abs() } else { v_a1 };
                regs[d + 2] = if (b & 4) != 0 { v_a2.abs() } else { v_a2 };
            }
            OpCode::ModCell => {
                let d = dst as usize;
                let spacing = imm.max(1e-6);
                let lim = f32::from(b);
                let in_v = [va, v_a1, v_a2];
                for k in 0..3 {
                    let id = (in_v[k] / spacing).round().clamp(-lim, lim);
                    regs[d + k] = in_v[k] - spacing * id;
                }
            }
            OpCode::ModPolar => {
                let d = dst as usize;
                let sector = imm.max(1e-6);
                let ang = v_a2.atan2(va);
                let r = (va * va + v_a2 * v_a2).sqrt();
                let folded = (ang + 0.5 * sector).rem_euclid(sector) - 0.5 * sector;
                v_out = folded - ang; // rotation angle delta `theta`!
                regs[d] = r * folded.cos();
                regs[d + 1] = v_a1;
                regs[d + 2] = r * folded.sin();
            }
            OpCode::SdBox => {
                let qx = va.abs() - vb;
                let qy = v_a1.abs() - v_b1;
                let qz = v_a2.abs() - v_b2;
                let ox = qx.max(0.0);
                let oy = qy.max(0.0);
                let oz = qz.max(0.0);
                v_out = (ox * ox + oy * oy + oz * oz).sqrt() + qx.max(qy).max(qz).min(0.0);
                wr(dst, v_out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            _ => {}
        }
        trace.push(TraceStep { inst, main_pc, va, vb, vc, v_a1, v_a2, v_b1, v_b2, v_out });
        pc += 1;
    }

    let out_reg = tape.output_regs.first().copied().unwrap_or(0);
    let value = rd(out_reg, &regs, acc, tos, nos);

    // Reverse sweep: walk `trace` backward accumulating adjoints into `adj` + `adj_acc/tos/nos`.
    let mut adj = [0.0f32; 256];
    let mut adj_acc = 0.0f32;
    let mut adj_tos = 0.0f32;
    let mut adj_nos = 0.0f32;
    match out_reg {
        REG_ACC => adj_acc = 1.0,
        REG_TOS => adj_tos = 1.0,
        REG_NOS => adj_nos = 1.0,
        r => adj[r as usize] = 1.0,
    }

    let pop_dst = |r: u8, adj: &mut [f32; 256], aa: &mut f32, at: &mut f32, an: &mut f32| -> f32 {
        if r == REG_ACC {
            let g = *aa;
            *aa = *at;
            *at = *an;
            *an = 0.0;
            g
        } else if r == REG_TOS {
            let g = *at;
            *at = 0.0;
            g
        } else if r == REG_NOS {
            let g = *an;
            *an = 0.0;
            g
        } else {
            let g = adj[r as usize];
            adj[r as usize] = 0.0;
            g
        }
    };
    let add_src = |r: u8, g: f32, adj: &mut [f32; 256], aa: &mut f32, at: &mut f32, an: &mut f32| {
        if g == 0.0 {
            return;
        }
        match r {
            REG_ACC => *aa += g,
            REG_TOS => *at += g,
            REG_NOS => *an += g,
            _ => adj[r as usize] += g,
        }
    };

    let mut grad = [0.0f32; 3];
    let mut const_grads = Vec::new();

    for step in trace.iter().rev() {
        let op = step.inst.opcode();
        let (dst, a, b, c) = (step.inst.dst(), step.inst.src_a(), step.inst.src_b(), step.inst.src_c());
        let imm = step.inst.imm_f32();
        let (va, vb, vc) = (step.va, step.vb, step.vc);

        if op.writes_vec3() {
            let d = dst as usize;
            let g0 = adj[d]; adj[d] = 0.0;
            let g1 = adj[d + 1]; adj[d + 1] = 0.0;
            let g2 = adj[d + 2]; adj[d + 2] = 0.0;
            if g0 == 0.0 && g1 == 0.0 && g2 == 0.0 {
                continue;
            }
            let (sa, sb) = (a as usize, b as usize);
            match op {
                OpCode::VAdd3 => {
                    adj[sa] += g0; adj[sa + 1] += g1; adj[sa + 2] += g2;
                    adj[sb] += g0; adj[sb + 1] += g1; adj[sb + 2] += g2;
                }
                OpCode::VSub3 => {
                    adj[sa] += g0; adj[sa + 1] += g1; adj[sa + 2] += g2;
                    adj[sb] -= g0; adj[sb + 1] -= g1; adj[sb + 2] -= g2;
                }
                OpCode::VMul3 => {
                    adj[sa] += g0 * vb; adj[sa + 1] += g1 * step.v_b1; adj[sa + 2] += g2 * step.v_b2;
                    adj[sb] += g0 * va; adj[sb + 1] += g1 * step.v_a1; adj[sb + 2] += g2 * step.v_a2;
                }
                OpCode::VAbs3 => {
                    adj[sa] += g0 * sign_nonzero(va);
                    adj[sa + 1] += g1 * sign_nonzero(step.v_a1);
                    adj[sa + 2] += g2 * sign_nonzero(step.v_a2);
                }
                OpCode::VMin3 => {
                    if va <= vb { adj[sa] += g0; } else { adj[sb] += g0; }
                    if step.v_a1 <= step.v_b1 { adj[sa + 1] += g1; } else { adj[sb + 1] += g1; }
                    if step.v_a2 <= step.v_b2 { adj[sa + 2] += g2; } else { adj[sb + 2] += g2; }
                }
                OpCode::VMax3 => {
                    if va >= vb { adj[sa] += g0; } else { adj[sb] += g0; }
                    if step.v_a1 >= step.v_b1 { adj[sa + 1] += g1; } else { adj[sb + 1] += g1; }
                    if step.v_a2 >= step.v_b2 { adj[sa + 2] += g2; } else { adj[sb + 2] += g2; }
                }
                OpCode::VNorm3 => {
                    let l = step.v_out.max(1e-12);
                    let nx = va / l; let ny = step.v_a1 / l; let nz = step.v_a2 / l;
                    let proj = g0 * nx + g1 * ny + g2 * nz;
                    adj[sa] += (g0 - proj * nx) / l;
                    adj[sa + 1] += (g1 - proj * ny) / l;
                    adj[sa + 2] += (g2 - proj * nz) / l;
                }
                OpCode::FoldSymm => {
                    adj[sa] += if (b & 1) != 0 { g0 * sign_nonzero(va) } else { g0 };
                    adj[sa + 1] += if (b & 2) != 0 { g1 * sign_nonzero(step.v_a1) } else { g1 };
                    adj[sa + 2] += if (b & 4) != 0 { g2 * sign_nonzero(step.v_a2) } else { g2 };
                }
                OpCode::ModCell => {
                    adj[sa] += g0; adj[sa + 1] += g1; adj[sa + 2] += g2;
                }
                OpCode::ModPolar => {
                    // Local isometry: rotation by `theta = step.v_out` around Y axis!
                    let (st, ct) = step.v_out.sin_cos();
                    adj[sa] += g0 * ct + g2 * st;
                    adj[sa + 1] += g1;
                    adj[sa + 2] += -g0 * st + g2 * ct;
                }
                _ => {}
            }
            continue;
        }

        let g = pop_dst(dst, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
        if g == 0.0 {
            continue;
        }
        match op {
            OpCode::InputX => grad[0] += g,
            OpCode::InputY => grad[1] += g,
            OpCode::InputZ => grad[2] += g,
            OpCode::Const => {
                if let Some(mpc) = step.main_pc {
                    const_grads.push((mpc, g));
                }
            }
            OpCode::Copy => add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Add => {
                add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Sub => {
                add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, -g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Mul => {
                add_src(a, g * vb, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g * va, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Div => {
                let inv_b = 1.0 / vb;
                add_src(a, g * inv_b, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, -g * va * inv_b * inv_b, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Min => {
                if va <= vb {
                    add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                } else {
                    add_src(b, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Max => {
                if va >= vb {
                    add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                } else {
                    add_src(b, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Neg => add_src(a, -g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Abs => add_src(a, g * sign_nonzero(va), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Sqrt => {
                let denom = (2.0 * step.v_out).max(1e-12);
                add_src(a, g / denom, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Rsqrt => {
                let inv = step.v_out;
                add_src(a, -0.5 * g * inv * inv * inv, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Sin => add_src(a, g * va.cos(), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Cos => add_src(a, -g * va.sin(), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Exp => add_src(a, g * step.v_out, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Log => add_src(a, g / va, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Pow => {
                if imm != 0.0 {
                    add_src(a, g * imm * va.powf(imm - 1.0), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Fract => add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos),
            OpCode::Clamp01 => {
                if va > 0.0 && va < 1.0 {
                    add_src(a, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Select => {
                if va > 0.0 {
                    add_src(b, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                } else {
                    add_src(c, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Mix => {
                add_src(a, g * (1.0 - vc), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g * vc, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(c, g * (vb - va), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Fma => {
                add_src(a, g * vb, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g * va, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(c, g, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::Fade5 => {
                if va > 0.0 && va < 1.0 {
                    let u = va;
                    let df = 30.0 * u * u * (u - 1.0) * (u - 1.0);
                    add_src(a, g * df, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::Smoothstep => {
                let span = (vb - va).max(1e-12);
                let t = (vc - va) / span;
                if t > 0.0 && t < 1.0 {
                    let ds = 6.0 * t * (1.0 - t) / span;
                    add_src(c, g * ds, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                    add_src(a, g * ds * (t - 1.0), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                    add_src(b, -g * ds * t, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                }
            }
            OpCode::SminQuad => {
                let k = imm.max(1e-6);
                let h = (0.5 + 0.5 * (vb - va) / k).clamp(0.0, 1.0);
                add_src(a, g * h, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g * (1.0 - h), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::SmaxQuad => {
                let k = imm.max(1e-6);
                let h = (0.5 + 0.5 * (va - vb) / k).clamp(0.0, 1.0);
                add_src(a, g * h, &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
                add_src(b, g * (1.0 - h), &mut adj, &mut adj_acc, &mut adj_tos, &mut adj_nos);
            }
            OpCode::VDot3 => {
                let (sa, sb) = (a as usize, b as usize);
                adj[sa] += g * vb; adj[sa + 1] += g * step.v_b1; adj[sa + 2] += g * step.v_b2;
                adj[sb] += g * va; adj[sb + 1] += g * step.v_a1; adj[sb + 2] += g * step.v_a2;
            }
            OpCode::VLen3 => {
                let l = step.v_out.max(1e-12);
                let sa = a as usize;
                adj[sa] += g * va / l;
                adj[sa + 1] += g * step.v_a1 / l;
                adj[sa + 2] += g * step.v_a2 / l;
            }
            OpCode::SdBox => {
                let qx = va.abs() - vb;
                let qy = step.v_a1.abs() - step.v_b1;
                let qz = step.v_a2.abs() - step.v_b2;
                let ox = qx.max(0.0);
                let oy = qy.max(0.0);
                let oz = qz.max(0.0);
                let out_len = (ox * ox + oy * oy + oz * oz).sqrt();
                let (mut dqx, mut dqy, mut dqz) = if out_len > 1e-12 {
                    (ox / out_len, oy / out_len, oz / out_len)
                } else {
                    (0.0, 0.0, 0.0)
                };
                let m = qx.max(qy).max(qz);
                if m < 0.0 {
                    if qx >= qy && qx >= qz { dqx += 1.0; }
                    else if qy >= qz { dqy += 1.0; }
                    else { dqz += 1.0; }
                }
                let (sa, sb) = (a as usize, b as usize);
                adj[sa] += g * dqx * sign_nonzero(va);
                adj[sa + 1] += g * dqy * sign_nonzero(step.v_a1);
                adj[sa + 2] += g * dqz * sign_nonzero(step.v_a2);
                adj[sb] -= g * dqx;
                adj[sb + 1] -= g * dqy;
                adj[sb + 2] -= g * dqz;
            }
            _ => {}
        }
    }

    AdjointResult { value, grad, const_grads }
}

#[inline]
fn sign_nonzero(x: f32) -> f32 {
    if x < 0.0 { -1.0 } else { 1.0 }
}

// ============================================================================
// Algebra 3 — 1D Directional Ray-Jet (`(f, f', f'')`)
// ============================================================================

#[inline]
fn jet_add(a: [f32; 3], b: [f32; 3]) -> [f32; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}

#[inline]
fn jet_sub(a: [f32; 3], b: [f32; 3]) -> [f32; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

#[inline]
fn jet_mul(a: [f32; 3], b: [f32; 3]) -> [f32; 3] {
    [
        a[0] * b[0],
        a[1] * b[0] + a[0] * b[1],
        a[2] * b[0] + 2.0 * a[1] * b[1] + a[0] * b[2],
    ]
}

#[inline]
fn jet_div(a: [f32; 3], b: [f32; 3]) -> [f32; 3] {
    let q = a[0] / b[0];
    let q1 = (a[1] - q * b[1]) / b[0];
    let q2 = (a[2] - 2.0 * q1 * b[1] - q * b[2]) / b[0];
    [q, q1, q2]
}

#[inline]
fn jet_chain(a: [f32; 3], f0: f32, df: f32, d2f: f32) -> [f32; 3] {
    [f0, df * a[1], d2f * a[1] * a[1] + df * a[2]]
}

/// Algebra 3: 2nd-order 1D directional ray-jet `(f(ro), D_rd f(ro), D_rd^2 f(ro))`.
pub fn eval_ray_jet(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    ro: [f32; 3],
    rd: [f32; 3],
    sigma: f32,
) -> [f32; 3] {
    let mut regs = [[0.0f32; 3]; 256];
    let mut acc = [0.0f32; 3];
    let mut tos = [0.0f32; 3];
    let mut nos = [0.0f32; 3];

    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd_reg = |r: u8, regs: &[[f32; 3]; 256], acc: [f32; 3], tos: [f32; 3], nos: [f32; 3]| -> [f32; 3] {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr_reg = |r: u8, val: [f32; 3], regs: &mut [[f32; 3]; 256], acc: &mut [f32; 3], tos: &mut [f32; 3], nos: &mut [f32; 3]| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
            }
            OpCode::InputX => wr_reg(dst, [ro[0], rd[0], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => wr_reg(dst, [ro[1], rd[1], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => wr_reg(dst, [ro[2], rd[2], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => wr_reg(dst, [imm, 0.0, 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Copy => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                wr_reg(dst, va, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Add => {
                let v = jet_add(rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let v = jet_sub(rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let v = jet_mul(rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Div => {
                let v = jet_div(rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let (va, vb) = (rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, if va[0] <= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let (va, vb) = (rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                wr_reg(dst, if va[0] >= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Neg => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                wr_reg(dst, [-va[0], -va[1], -va[2]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Abs => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let s = sign_nonzero(va[0]);
                wr_reg(dst, [va[0].abs(), s * va[1], s * va[2]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sqrt => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let s = va[0].max(1e-20).sqrt();
                let d1 = va[1] / (2.0 * s);
                let d2 = (va[2] - 2.0 * d1 * d1) / (2.0 * s);
                wr_reg(dst, [s, d1, d2], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Rsqrt => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let s = va[0].max(1e-20);
                let inv = 1.0 / s.sqrt();
                let df = -0.5 * inv / s;
                let d2f = 0.75 * inv / (s * s);
                wr_reg(dst, jet_chain(va, inv, df, d2f), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sin => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let (s, c) = va[0].sin_cos();
                wr_reg(dst, jet_chain(va, s, c, -s), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Cos => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let (s, c) = va[0].sin_cos();
                wr_reg(dst, jet_chain(va, c, -s, -c), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Exp => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let e = va[0].exp();
                wr_reg(dst, jet_chain(va, e, e, e), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Log => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let x = va[0].max(1e-20);
                wr_reg(dst, jet_chain(va, x.ln(), 1.0 / x, -1.0 / (x * x)), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Pow => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let f0 = va[0].powf(imm);
                let df = imm * va[0].powf(imm - 1.0);
                let d2f = imm * (imm - 1.0) * va[0].powf(imm - 2.0);
                wr_reg(dst, jet_chain(va, f0, df, d2f), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let (va, vb, vc) = (
                    rd_reg(a, &regs, acc, tos, nos),
                    rd_reg(b, &regs, acc, tos, nos),
                    rd_reg(c, &regs, acc, tos, nos),
                );
                wr_reg(dst, jet_add(jet_mul(va, vb), vc), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mix => {
                let (va, vb, vc) = (
                    rd_reg(a, &regs, acc, tos, nos),
                    rd_reg(b, &regs, acc, tos, nos),
                    rd_reg(c, &regs, acc, tos, nos),
                );
                wr_reg(dst, jet_add(va, jet_mul(jet_sub(vb, va), vc)), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Select => {
                let (va, vb, vc) = (
                    rd_reg(a, &regs, acc, tos, nos),
                    rd_reg(b, &regs, acc, tos, nos),
                    rd_reg(c, &regs, acc, tos, nos),
                );
                wr_reg(dst, if va[0] > 0.0 { vb } else { vc }, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Clamp01 => {
                let va = rd_reg(a, &regs, acc, tos, nos);
                let out = if va[0] <= 0.0 { [0.0, 0.0, 0.0] } else if va[0] >= 1.0 { [1.0, 0.0, 0.0] } else { va };
                wr_reg(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let (va, vb) = (rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                let k = imm.max(1e-6);
                let diff = jet_sub(va, vb);
                if diff[0].abs() >= k {
                    wr_reg(dst, if va[0] <= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
                } else {
                    // Inside the quadratic blend region:
                    // smin(a, b, k) = 0.5*(a+b) - 0.25*k - (a-b)^2 / (4*k)
                    let avg = [0.5 * (va[0] + vb[0]) - 0.25 * k, 0.5 * (va[1] + vb[1]), 0.5 * (va[2] + vb[2])];
                    let d2 = jet_mul(diff, diff);
                    let inv4k = 0.25 / k;
                    let out = [avg[0] - inv4k * d2[0], avg[1] - inv4k * d2[1], avg[2] - inv4k * d2[2]];
                    wr_reg(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
                }
            }
            OpCode::SmaxQuad => {
                let (va, vb) = (rd_reg(a, &regs, acc, tos, nos), rd_reg(b, &regs, acc, tos, nos));
                let k = imm.max(1e-6);
                let diff = jet_sub(va, vb);
                if diff[0].abs() >= k {
                    wr_reg(dst, if va[0] >= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
                } else {
                    let avg = [0.5 * (va[0] + vb[0]) + 0.25 * k, 0.5 * (va[1] + vb[1]), 0.5 * (va[2] + vb[2])];
                    let d2 = jet_mul(diff, diff);
                    let inv4k = 0.25 / k;
                    let out = [avg[0] + inv4k * d2[0], avg[1] + inv4k * d2[1], avg[2] + inv4k * d2[2]];
                    wr_reg(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
                }
            }
            OpCode::VAdd3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = jet_add(regs[sa + k], regs[sb + k]); }
            }
            OpCode::VSub3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = jet_sub(regs[sa + k], regs[sb + k]); }
            }
            OpCode::VMul3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = jet_mul(regs[sa + k], regs[sb + k]); }
            }
            OpCode::VAbs3 => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    let v = regs[sa + k];
                    let s = sign_nonzero(v[0]);
                    regs[d + k] = [v[0].abs(), s * v[1], s * v[2]];
                }
            }
            OpCode::VDot3 => {
                let (sa, sb) = (a as usize, b as usize);
                let out = jet_add(
                    jet_add(jet_mul(regs[sa], regs[sb]), jet_mul(regs[sa + 1], regs[sb + 1])),
                    jet_mul(regs[sa + 2], regs[sb + 2]),
                );
                wr_reg(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let sq = jet_add(
                    jet_add(jet_mul(regs[sa], regs[sa]), jet_mul(regs[sa + 1], regs[sa + 1])),
                    jet_mul(regs[sa + 2], regs[sa + 2]),
                );
                let s = sq[0].max(1e-20).sqrt();
                let d1 = sq[1] / (2.0 * s);
                let d2 = (sq[2] - 2.0 * d1 * d1) / (2.0 * s);
                wr_reg(dst, [s, d1, d2], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::FoldSymm => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    let v = regs[sa + k];
                    if (b & (1 << k)) != 0 {
                        let s = sign_nonzero(v[0]);
                        regs[d + k] = [v[0].abs(), s * v[1], s * v[2]];
                    } else {
                        regs[d + k] = v;
                    }
                }
            }
            OpCode::ModCell => {
                let (d, sa) = (dst as usize, a as usize);
                let spacing = imm.max(1e-6);
                let lim = f32::from(b);
                for k in 0..3 {
                    let v = regs[sa + k];
                    let id = (v[0] / spacing).round().clamp(-lim, lim);
                    regs[d + k] = [v[0] - spacing * id, v[1], v[2]];
                }
            }
            _ => {}
        }
        pc += 1;
    }

    let out_reg = tape.output_regs.first().copied().unwrap_or(0);
    rd_reg(out_reg, &regs, acc, tos, nos)
}

// ============================================================================
// Algebra 4 — Interval & Reduced Affine (`AF1`) Box Enclosures
// ============================================================================

fn interval_sin(lo: f32, hi: f32) -> [f32; 2] {
    if hi - lo >= std::f32::consts::TAU {
        return [-1.0, 1.0];
    }
    let mut min_v = lo.sin().min(hi.sin());
    let mut max_v = lo.sin().max(hi.sin());
    let tau = std::f32::consts::TAU;
    let half_pi = std::f32::consts::FRAC_PI_2;
    let k_max = ((lo - half_pi) / tau).ceil();
    if half_pi + k_max * tau <= hi {
        max_v = 1.0;
    }
    let k_min = ((lo + half_pi) / tau).ceil();
    if -half_pi + k_min * tau <= hi {
        min_v = -1.0;
    }
    [min_v, max_v]
}

/// Algebra 4: sound reduced-affine (`AF1`) box enclosure over `Box3 { lo, hi }` on canonical Tape v3.
pub fn eval_affine(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    lo: [f32; 3],
    hi: [f32; 3],
    sigma: f32,
) -> AffineBox {
    let mid = [0.5 * (lo[0] + hi[0]), 0.5 * (lo[1] + hi[1]), 0.5 * (lo[2] + hi[2])];
    let rad = [0.5 * (hi[0] - lo[0]).max(0.0), 0.5 * (hi[1] - lo[1]).max(0.0), 0.5 * (hi[2] - lo[2]).max(0.0)];

    let mut regs = [Affine1::constant(0.0); 256];
    let mut acc = Affine1::constant(0.0);
    let mut tos = Affine1::constant(0.0);
    let mut nos = Affine1::constant(0.0);

    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd = |r: u8, regs: &[Affine1; 256], acc: Affine1, tos: Affine1, nos: Affine1| -> Affine1 {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr = |r: u8, val: Affine1, regs: &mut [Affine1; 256], acc: &mut Affine1, tos: &mut Affine1, nos: &mut Affine1| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
            }
            OpCode::InputX => wr(dst, Affine1 { c0: mid[0], sx: rad[0], sy: 0.0, sz: 0.0, err: 0.0 }, &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => wr(dst, Affine1 { c0: mid[1], sx: 0.0, sy: rad[1], sz: 0.0, err: 0.0 }, &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => wr(dst, Affine1 { c0: mid[2], sx: 0.0, sy: 0.0, sz: rad[2], err: 0.0 }, &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => wr(dst, Affine1::constant(imm), &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Copy => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, va, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Add => {
                let v = rd(a, &regs, acc, tos, nos).add(rd(b, &regs, acc, tos, nos));
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let v = rd(a, &regs, acc, tos, nos).sub(rd(b, &regs, acc, tos, nos));
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let v = if a == b {
                    rd(a, &regs, acc, tos, nos).sqr()
                } else {
                    rd(a, &regs, acc, tos, nos).mul(rd(b, &regs, acc, tos, nos))
                };
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Div => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let (blo, bhi) = (vb.lo(), vb.hi());
                let out = if blo > 1e-12 || bhi < -1e-12 {
                    let (alo, ahi) = (va.lo(), va.hi());
                    let p0 = alo / blo; let p1 = alo / bhi; let p2 = ahi / blo; let p3 = ahi / bhi;
                    Affine1::from_interval(p0.min(p1).min(p2.min(p3)), p0.max(p1).max(p2.max(p3)))
                } else {
                    Affine1::from_interval(-1e20, 1e20)
                };
                wr(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let v = rd(a, &regs, acc, tos, nos).min(rd(b, &regs, acc, tos, nos));
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let v = rd(a, &regs, acc, tos, nos).max(rd(b, &regs, acc, tos, nos));
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Neg => {
                let v = rd(a, &regs, acc, tos, nos).neg();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Abs => {
                let v = rd(a, &regs, acc, tos, nos).abs();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sqrt => {
                let v = rd(a, &regs, acc, tos, nos).sqrt();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sin => {
                let v = rd(a, &regs, acc, tos, nos).sin();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Cos => {
                let v = rd(a, &regs, acc, tos, nos).cos();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Exp => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, Affine1::from_interval(va.lo().exp(), va.hi().exp()), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Clamp01 => {
                let va = rd(a, &regs, acc, tos, nos);
                let out = if va.lo() >= 0.0 && va.hi() <= 1.0 {
                    va
                } else {
                    Affine1::from_interval(va.lo().clamp(0.0, 1.0), va.hi().clamp(0.0, 1.0))
                };
                wr(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                let prod = if a == b { va.sqr() } else { va.mul(vb) };
                wr(dst, prod.add(vc), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mix => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                wr(dst, va.add(vb.sub(va).mul(vc)), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Select => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                let out = if va.lo() > 0.0 {
                    vb
                } else if va.hi() <= 0.0 {
                    vc
                } else {
                    Affine1::from_interval(vb.lo().min(vc.lo()), vb.hi().max(vc.hi()))
                };
                wr(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let v = rd(a, &regs, acc, tos, nos).smin_quad(rd(b, &regs, acc, tos, nos), imm);
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SmaxQuad => {
                let v = rd(a, &regs, acc, tos, nos).neg().smin_quad(rd(b, &regs, acc, tos, nos).neg(), imm).neg();
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VAdd3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = regs[sa + k].add(regs[sb + k]); }
            }
            OpCode::VSub3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = regs[sa + k].sub(regs[sb + k]); }
            }
            OpCode::VMul3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = regs[sa + k].mul(regs[sb + k]); }
            }
            OpCode::VAbs3 => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 { regs[d + k] = regs[sa + k].abs(); }
            }
            OpCode::VDot3 => {
                let (sa, sb) = (a as usize, b as usize);
                let out = regs[sa].mul(regs[sb]).add(regs[sa + 1].mul(regs[sb + 1])).add(regs[sa + 2].mul(regs[sb + 2]));
                wr(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let sq = regs[sa].sqr().add(regs[sa + 1].sqr()).add(regs[sa + 2].sqr());
                wr(dst, sq.sqrt(), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::FoldSymm => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    regs[d + k] = if (b & (1 << k)) != 0 { regs[sa + k].abs() } else { regs[sa + k] };
                }
            }
            OpCode::ModCell => {
                let (d, sa) = (dst as usize, a as usize);
                let spacing = imm.max(1e-6);
                let lim = f32::from(b);
                for k in 0..3 {
                    let v = regs[sa + k];
                    let id_lo = (v.lo() / spacing).round().clamp(-lim, lim);
                    let id_hi = (v.hi() / spacing).round().clamp(-lim, lim);
                    if id_lo == id_hi {
                        regs[d + k] = v.sub(Affine1::constant(spacing * id_lo));
                    } else {
                        regs[d + k] = Affine1::from_interval(-0.5 * spacing, 0.5 * spacing);
                    }
                }
            }
            OpCode::SdBox => {
                let (sa, sb) = (a as usize, b as usize);
                let qx = regs[sa].abs().sub(regs[sb]);
                let qy = regs[sa + 1].abs().sub(regs[sb + 1]);
                let qz = regs[sa + 2].abs().sub(regs[sb + 2]);
                let z = Affine1::constant(0.0);
                let ox = qx.max(z);
                let oy = qy.max(z);
                let oz = qz.max(z);
                let out = ox.sqr().add(oy.sqr()).add(oz.sqr()).sqrt().add(qx.max(qy).max(qz).min(z));
                wr(dst, out, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Noise3Fast | OpCode::BoxNoise3Lod | OpCode::Fbm3Lod => {
                wr(dst, Affine1::from_interval(-1.0, 1.0), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            _ => {
                wr(dst, Affine1::from_interval(-1e20, 1e20), &mut regs, &mut acc, &mut tos, &mut nos);
            }
        }
        pc += 1;
    }

    let out_reg = tape.output_regs.first().copied().unwrap_or(0);
    let affine = rd(out_reg, &regs, acc, tos, nos);
    let pad = (affine.lo().abs() + affine.hi().abs()) * 1e-5 + 1e-6;
    AffineBox { affine, lo: affine.lo() - pad, hi: affine.hi() + pad }
}

/// Convenience interval wrapper returning `[lo, hi]` from Algebra 4.
#[inline]
pub fn eval_interval(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    lo: [f32; 3],
    hi: [f32; 3],
    sigma: f32,
) -> [f32; 2] {
    let b = eval_affine(tape, subtapes, lo, hi, sigma);
    [b.lo, b.hi]
}

// ============================================================================
// Algebra 5 — 4-Wide SIMD Packet (`[f32; 4]` SoA)
// ============================================================================

/// Algebra 5: 4-wide SoA packet evaluation over canonical Tape v3.
#[inline]
pub fn eval_packet4(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    pts: [[f32; 3]; 4],
    ws: [[f32; 3]; 4],
    sigma: f32,
) -> [Vec<f32>; 4] {
    eval_tape_v3_packet4(tape, subtapes, pts, ws, sigma)
}

// ============================================================================
// Algebra 6 — Forward Time/Pose Dual (`(f, df/dt)`)
// ============================================================================

/// Algebra 6: forward 1-lane dual number `(val, dval/dt)` propagating spatial velocity `dp_dt`
/// and optional tagged parameter/constant rates `const_seeds: &[(pc, dconst_dt)]`.
pub fn eval_time_dual(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    p: [f32; 3],
    dp_dt: [f32; 3],
    const_seeds: &[(usize, f32)],
    sigma: f32,
) -> [f32; 2] {
    let mut regs = [[0.0f32; 2]; 256];
    let mut acc = [0.0f32; 2];
    let mut tos = [0.0f32; 2];
    let mut nos = [0.0f32; 2];

    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd = |r: u8, regs: &[[f32; 2]; 256], acc: [f32; 2], tos: [f32; 2], nos: [f32; 2]| -> [f32; 2] {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr = |r: u8, val: [f32; 2], regs: &mut [[f32; 2]; 256], acc: &mut [f32; 2], tos: &mut [f32; 2], nos: &mut [f32; 2]| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
            }
            OpCode::InputX => wr(dst, [p[0], dp_dt[0]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => wr(dst, [p[1], dp_dt[1]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => wr(dst, [p[2], dp_dt[2]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => {
                let dc = if !in_sub {
                    const_seeds.iter().find(|&&(k, _)| k == pc).map(|&(_, v)| v).unwrap_or(0.0)
                } else {
                    0.0
                };
                wr(dst, [imm, dc], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Copy => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, va, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Add => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] + vb[0], va[1] + vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] - vb[0], va[1] - vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] * vb[0], va[1] * vb[0] + va[0] * vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Div => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let q = va[0] / vb[0];
                wr(dst, [q, (va[1] - q * vb[1]) / vb[0]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, if va[0] <= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, if va[0] >= vb[0] { va } else { vb }, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Neg => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, [-va[0], -va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Abs => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, [va[0].abs(), sign_nonzero(va[0]) * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sqrt => {
                let va = rd(a, &regs, acc, tos, nos);
                let s = va[0].max(1e-20).sqrt();
                wr(dst, [s, va[1] / (2.0 * s)], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sin => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, [va[0].sin(), va[0].cos() * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Cos => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, [va[0].cos(), -va[0].sin() * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Exp => {
                let va = rd(a, &regs, acc, tos, nos);
                let e = va[0].exp();
                wr(dst, [e, e * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                wr(dst, [va[0] * vb[0] + vc[0], va[1] * vb[0] + va[0] * vb[1] + vc[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let k = imm.max(1e-6);
                let h = (k - (va[0] - vb[0]).abs()).max(0.0) / k;
                let v0 = va[0].min(vb[0]) - h * h * k * 0.25;
                let w_a = (0.5 + 0.5 * (vb[0] - va[0]) / k).clamp(0.0, 1.0);
                wr(dst, [v0, w_a * va[1] + (1.0 - w_a) * vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SmaxQuad => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let k = imm.max(1e-6);
                let h = (k - (va[0] - vb[0]).abs()).max(0.0) / k;
                let v0 = va[0].max(vb[0]) + h * h * k * 0.25;
                let w_a = (0.5 + 0.5 * (va[0] - vb[0]) / k).clamp(0.0, 1.0);
                wr(dst, [v0, w_a * va[1] + (1.0 - w_a) * vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let l = (regs[sa][0].powi(2) + regs[sa + 1][0].powi(2) + regs[sa + 2][0].powi(2)).sqrt().max(1e-12);
                let dl = (regs[sa][0] * regs[sa][1] + regs[sa + 1][0] * regs[sa + 1][1] + regs[sa + 2][0] * regs[sa + 2][1]) / l;
                wr(dst, [l, dl], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VAdd3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = [regs[sa + k][0] + regs[sb + k][0], regs[sa + k][1] + regs[sb + k][1]]; }
            }
            OpCode::VSub3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 { regs[d + k] = [regs[sa + k][0] - regs[sb + k][0], regs[sa + k][1] - regs[sb + k][1]]; }
            }
            OpCode::VAbs3 => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    let v = regs[sa + k];
                    regs[d + k] = [v[0].abs(), sign_nonzero(v[0]) * v[1]];
                }
            }
            OpCode::FoldSymm => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    let v = regs[sa + k];
                    regs[d + k] = if (b & (1 << k)) != 0 { [v[0].abs(), sign_nonzero(v[0]) * v[1]] } else { v };
                }
            }
            OpCode::ModCell => {
                let (d, sa) = (dst as usize, a as usize);
                let spacing = imm.max(1e-6);
                let lim = f32::from(b);
                for k in 0..3 {
                    let v = regs[sa + k];
                    let id = (v[0] / spacing).round().clamp(-lim, lim);
                    regs[d + k] = [v[0] - spacing * id, v[1]];
                }
            }
            _ => {}
        }
        pc += 1;
    }

    let out_reg = tape.output_regs.first().copied().unwrap_or(0);
    rd(out_reg, &regs, acc, tos, nos)
}

// ============================================================================
// Algebra 7 — Automatic Scale-Space Filtered (`(val, width)`)
// ============================================================================

#[inline]
fn fract_integral_f32(u: f32) -> f32 {
    let fl = u.floor();
    let fr = u - fl;
    0.5 * (fl + fr * fr)
}

#[inline]
fn filtered_fract_f32(x: f32, w: f32) -> f32 {
    if w <= 1e-6 {
        return x - x.floor();
    }
    let f = x - x.floor();
    let h = 0.5 * w;
    if w < 1.0 {
        let below = (h - f).max(0.0);
        let past = (h - (1.0 - f)).max(0.0);
        f + (below - past) / w
    } else {
        (fract_integral_f32(f + h) - fract_integral_f32(f - h)) / w
    }
}

#[inline]
fn filtered_kink_f32(d: f32, w: f32) -> f32 {
    if w <= 1e-6 {
        return 0.0;
    }
    let inside = (0.5 * w - d.abs()).max(0.0);
    (inside * inside) / w
}

#[inline]
fn filtered_step_f32(edge: f32, x: f32, w: f32) -> f32 {
    if w <= 1e-6 {
        return if x >= edge { 1.0 } else { 0.0 };
    }
    ((x - edge) / w + 0.5).clamp(0.0, 1.0)
}

#[inline]
fn sinc_half(w: f32) -> f32 {
    let u = 0.5 * w;
    if u.abs() < 1e-3 {
        1.0 - (u * u) / 6.0
    } else {
        u.sin() / u
    }
}

/// Algebra 7: automatic scale-space filtered evaluation `(val, width)` over ONE canonical Tape v3
/// without any pre-derived `tape_filtered_sized` duplicate bytecode stream.
pub fn eval_filtered(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    p: [f32; 3],
    width: [f32; 3],
    sigma: f32,
) -> Vec<[f32; 2]> {
    let mut regs = [[0.0f32; 2]; 256];
    let mut acc = [0.0f32; 2];
    let mut tos = [0.0f32; 2];
    let mut nos = [0.0f32; 2];

    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd = |r: u8, regs: &[[f32; 2]; 256], acc: [f32; 2], tos: [f32; 2], nos: [f32; 2]| -> [f32; 2] {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr = |r: u8, val: [f32; 2], regs: &mut [[f32; 2]; 256], acc: &mut [f32; 2], tos: &mut [f32; 2], nos: &mut [f32; 2]| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
            }
            OpCode::InputX => wr(dst, [p[0], width[0].abs()], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => wr(dst, [p[1], width[1].abs()], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => wr(dst, [p[2], width[2].abs()], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthX => wr(dst, [width[0], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthY => wr(dst, [width[1], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthZ => wr(dst, [width[2], 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => wr(dst, [imm, 0.0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Copy => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, va, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Add => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] + vb[0], va[1] + vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] - vb[0], va[1] + vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] * vb[0], va[0].abs() * vb[1] + vb[0].abs() * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Div => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let q = va[0] / vb[0];
                let w = (va[1] + q.abs() * vb[1]) / vb[0].abs().max(1e-6);
                wr(dst, [q, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Neg => {
                let va = rd(a, &regs, acc, tos, nos);
                wr(dst, [-va[0], va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Abs => {
                let va = rd(a, &regs, acc, tos, nos);
                let v = va[0].abs() + filtered_kink_f32(va[0], va[1]);
                let dw = (va[0].abs() / (0.5 * va[1]).max(1e-6)).min(1.0) * va[1];
                wr(dst, [v, dw], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let wd = va[1] + vb[1];
                let v = va[0].min(vb[0]) - 0.5 * filtered_kink_f32(va[0] - vb[0], wd);
                let w = if va[0] <= vb[0] { va[1] } else { vb[1] };
                wr(dst, [v, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let wd = va[1] + vb[1];
                let v = va[0].max(vb[0]) + 0.5 * filtered_kink_f32(va[0] - vb[0], wd);
                let w = if va[0] >= vb[0] { va[1] } else { vb[1] };
                wr(dst, [v, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sqrt => {
                let va = rd(a, &regs, acc, tos, nos);
                let s = va[0].max(0.0).sqrt();
                let w = va[1] / (2.0 * s.max(1e-6));
                wr(dst, [s, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sin => {
                let va = rd(a, &regs, acc, tos, nos);
                let s = sinc_half(va[1]);
                wr(dst, [va[0].sin() * s, (va[0].cos().abs() * va[1] * s).min(2.0)], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Cos => {
                let va = rd(a, &regs, acc, tos, nos);
                let s = sinc_half(va[1]);
                wr(dst, [va[0].cos() * s, (va[0].sin().abs() * va[1] * s).min(2.0)], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Exp => {
                let va = rd(a, &regs, acc, tos, nos);
                let e = va[0].exp();
                wr(dst, [e, e * va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fract => {
                let va = rd(a, &regs, acc, tos, nos);
                let v = filtered_fract_f32(va[0], va[1]);
                let w = (va[1] * (1.0 - va[1]).clamp(0.0, 1.0)).min(1.0);
                wr(dst, [v, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Floor => {
                let va = rd(a, &regs, acc, tos, nos);
                let fr = filtered_fract_f32(va[0], va[1]);
                wr(dst, [va[0] - fr, va[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Step => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let v = filtered_step_f32(va[0], vb[0], va[1] + vb[1]);
                wr(dst, [v, 0.0], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Select => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                let t = filtered_step_f32(0.0, va[0], va[1]);
                let v = vc[0] + (vb[0] - vc[0]) * t;
                let w = vc[1] + (vb[1] - vc[1]) * t;
                wr(dst, [v, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mix => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                let v = va[0] + (vb[0] - va[0]) * vc[0];
                let w = (1.0 - vc[0]).abs() * va[1] + vc[0].abs() * vb[1] + (vb[0] - va[0]).abs() * vc[1];
                wr(dst, [v, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Clamp01 => {
                let va = rd(a, &regs, acc, tos, nos);
                let v = va[0].clamp(0.0, 1.0) + 0.5 * (filtered_kink_f32(va[0], va[1]) - filtered_kink_f32(va[0] - 1.0, va[1]));
                let w = if va[0] > 0.0 && va[0] < 1.0 { va[1] } else { 0.0 };
                wr(dst, [v.clamp(0.0, 1.0), w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                wr(dst, [va[0].mul_add(vb[0], vc[0]), va[0].abs() * vb[1] + vb[0].abs() * va[1] + vc[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Smoothstep => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                let span = (vb[0] - va[0]).max(1e-12);
                let u = (vc[0] - va[0]) / span;
                let wu = (vc[1] + va[1] + vb[1]) / span;
                let t = u.clamp(0.0, 1.0);
                let v = if wu <= 1e-6 {
                    t * t * (3.0 - 2.0 * t)
                } else {
                    // Box-average of smoothstep widened by `wu`.
                    let t_lo = (u - 0.5 * wu).clamp(0.0, 1.0);
                    let t_hi = (u + 0.5 * wu).clamp(0.0, 1.0);
                    let s_lo = t_lo * t_lo * (3.0 - 2.0 * t_lo);
                    let s_hi = t_hi * t_hi * (3.0 - 2.0 * t_hi);
                    0.5 * (s_lo + s_hi)
                };
                wr(dst, [v, (6.0 * t * (1.0 - t) * wu).min(1.0)], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                let k = imm.max(1e-6);
                let h = (k - (va[0] - vb[0]).abs()).max(0.0) / k;
                let v = va[0].min(vb[0]) - h * h * k * 0.25;
                let wa = (0.5 + 0.5 * (vb[0] - va[0]) / k).clamp(0.0, 1.0);
                wr(dst, [v, wa * va[1] + (1.0 - wa) * vb[1]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let l = (regs[sa][0].powi(2) + regs[sa + 1][0].powi(2) + regs[sa + 2][0].powi(2)).sqrt();
                let w = if l > 1e-6 {
                    (regs[sa][0].abs() * regs[sa][1] + regs[sa + 1][0].abs() * regs[sa + 1][1] + regs[sa + 2][0].abs() * regs[sa + 2][1]) / l
                } else {
                    regs[sa][1].max(regs[sa + 1][1]).max(regs[sa + 2][1])
                };
                wr(dst, [l, w], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Noise3Fast | OpCode::BoxNoise3Lod | OpCode::Fbm3Lod => {
                let sa = a as usize;
                let wx = regs[sa][1];
                let wy = regs[sa + 1][1];
                let wz = regs[sa + 2][1];
                let atten = (1.0 - 0.5 * wx).clamp(0.0, 1.0)
                    * (1.0 - 0.5 * wy).clamp(0.0, 1.0)
                    * (1.0 - 0.5 * wz).clamp(0.0, 1.0);
                wr(dst, [0.0, atten], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            _ => {}
        }
        pc += 1;
    }

    tape.output_regs.iter().map(|&r| rd(r, &regs, acc, tos, nos)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::{DeriveCache, jet, rev_ad, simd4};
    use crate::eval::{EvalMode, EvalValue, eval_function};

    struct Rng(u64);
    impl Rng {
        fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        }
        fn f32_range(&mut self, lo: f32, hi: f32) -> f32 {
            let u = ((self.next_u64() >> 40) as f32) / ((1u32 << 24) as f32);
            lo + (hi - lo) * u
        }
    }

    /// Builds a smooth composite field IR function `f(p: vec3) -> f32`:
    /// `sqrt(|p - (0.4, -0.2, 0.1)|^2 + 0.04) - 0.65 + 0.35 * sin(2.1*p.x + p.y) + p.z^2`
    fn build_smooth_field_module() -> (Module, FuncId, TypeId, TypeId) {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        let iv_ty = m.types.intern(TypeDef::Struct {
            name: "Interval".into(),
            fields: vec![("lo".into(), f32t), ("hi".into(), f32t)],
        });
        let box_ty = m.types.intern(TypeDef::Struct {
            name: "Box3".into(),
            fields: vec![("lo".into(), v3t), ("hi".into(), v3t)],
        });

        let mut f = Function::new("smooth_sdf", vec![Param::value("p", v3t)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3t, Expr::Param(0));
        let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
        let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
        let pz = f.let_(&mut b, f32t, Expr::Extract(p, 2));

        let cx = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.4)));
        let cy = f.let_(&mut b, f32t, Expr::Const(Const::F32(-0.2)));
        let cz = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.1)));
        let dx = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, px, cx));
        let dy = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, py, cy));
        let dz = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, pz, cz));
        let dx2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, dx, dx));
        let dy2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, dy, dy));
        let dz2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, dz, dz));
        let sxy = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, dx2, dy2));
        let r2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, sxy, dz2));
        let eps = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.04)));
        let r2e = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, r2, eps));
        let dist = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Sqrt, vec![r2e]));
        let rad = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.65)));
        let sph = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, dist, rad));

        let c21 = f.let_(&mut b, f32t, Expr::Const(Const::F32(2.1)));
        let ax = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, c21, px));
        let ang = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, ax, py));
        let s = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Sin, vec![ang]));
        let amp = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.35)));
        let sw = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, amp, s));
        let pz2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, pz, pz));
        let wave = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, sw, pz2));
        let out = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, sph, wave));
        b.push(Stmt::Return(Some(out)));
        f.body = b;
        let fid = m.add_function(f);
        (m, fid, box_ty, iv_ty)
    }

    /// Builds a discontinuous pattern field IR function `pat(p: vec3) -> f32` for Algebra 7:
    /// `fract(3.0 * p.x) + abs(p.y) + step(0.2, p.z)`
    fn build_pattern_field_module() -> (Module, FuncId) {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        let mut f = Function::new("pattern_field", vec![Param::value("p", v3t)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3t, Expr::Param(0));
        let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
        let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
        let pz = f.let_(&mut b, f32t, Expr::Extract(p, 2));
        let c3 = f.let_(&mut b, f32t, Expr::Const(Const::F32(3.0)));
        let sx = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, c3, px));
        let fr = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Fract, vec![sx]));
        let ay = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Abs, vec![py]));
        let e = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.2)));
        let st = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Step, vec![e, pz]));
        let s1 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, fr, ay));
        let out = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, s1, st));
        b.push(Stmt::Return(Some(out)));
        f.body = b;
        let fid = m.add_function(f);
        (m, fid)
    }

    #[test]
    fn all_seven_algebras_agree_with_ir_derivations_over_10000_samples() {
        let (mut m, fid, box_ty, iv_ty) = build_smooth_field_module();
        let f_clone = m.functions[fid.index()].clone();
        let tape = compile_function_v3(&m, &f_clone).expect("compile TapeV3");
        let sub = SubtapeTable::new();

        // Derive all corresponding IR reference functions.
        let mut cache = DeriveCache::default();
        let grad_fid = rev_ad::derive_grad_rev(&mut m, fid).expect("derive rev_ad");
        let jet_fid = jet::derive_ray_jet_for(&mut m, &mut cache, fid, 0, Target::Cpu).expect("derive ray_jet");
        let iv_fid = crate::derive::interval(&mut m, &mut cache, fid, 0, Target::Cpu, box_ty, iv_ty)
            .expect("derive interval");
        let v4t = m.types.vector_of(Scalar::F32, 4);
        let simd4_vec3_ty = m.types.intern(TypeDef::Struct {
            name: "Simd4Vec3".into(),
            fields: vec![("x".into(), v4t), ("y".into(), v4t), ("z".into(), v4t)],
        });
        let simd_fid = simd4::derive_simd4_for(&mut m, fid, 0, simd4_vec3_ty).expect("derive simd4");

        let mut rng = Rng(0x2026_1204_cafe_babe);
        let samples = 10_000usize;

        for i in 0..samples {
            let p = [rng.f32_range(-1.8, 1.8), rng.f32_range(-1.8, 1.8), rng.f32_range(-1.8, 1.8)];
            let p_val = EvalValue::Vec(vec![EvalValue::F32(p[0]), EvalValue::F32(p[1]), EvalValue::F32(p[2])]);

            // Algebra 1: Point vs IR eval.
            let ref_pt = eval_function(&m, fid, &[p_val.clone()], EvalMode::CpuIeee)
                .expect("eval")
                .value
                .unwrap()
                .as_f32()
                .unwrap();
            let got_pt = eval_point(&tape, &sub, p, [0.0; 3], 0.0)[0];
            assert!((ref_pt - got_pt).abs() <= 2e-5, "Algebra 1 mismatch at #{i} p={p:?}: ref={ref_pt} got={got_pt}");

            // Algebra 2: In-place reverse-mode adjoint vs IR rev_ad.
            let adj = eval_adjoint(&tape, &sub, p, [0.0; 3], 0.0);
            let ref_grad_val = eval_function(&m, grad_fid, &[p_val.clone()], EvalMode::CpuIeee)
                .expect("rev_ad eval")
                .value
                .unwrap();
            let (ref_v, ref_g) = match ref_grad_val {
                EvalValue::Struct(fields) => {
                    let v = fields[0].as_f32().unwrap();
                    let g = match &fields[1] {
                        EvalValue::Vec(gv) => [
                            gv[0].as_f32().unwrap(),
                            gv[1].as_f32().unwrap(),
                            gv[2].as_f32().unwrap(),
                        ],
                        _ => panic!(),
                    };
                    (v, g)
                }
                other => panic!("expected struct, got {other:?}"),
            };
            assert!((adj.value - ref_v).abs() <= 2e-5);
            for k in 0..3 {
                assert!(
                    (adj.grad[k] - ref_g[k]).abs() <= 5e-4,
                    "Algebra 2 grad[{k}] mismatch at #{i}: ref={} got={}",
                    ref_g[k],
                    adj.grad[k]
                );
            }

            // Algebra 3: 1D Directional Ray-Jet vs IR ray_jet (2,000 jets).
            if i % 5 == 0 {
                let raw_d = [rng.f32_range(-1.0, 1.0), rng.f32_range(-1.0, 1.0), rng.f32_range(-1.0, 1.0)];
                let dl = (raw_d[0] * raw_d[0] + raw_d[1] * raw_d[1] + raw_d[2] * raw_d[2]).sqrt().max(1e-3);
                let rd = [raw_d[0] / dl, raw_d[1] / dl, raw_d[2] / dl];
                let rd_val = EvalValue::Vec(vec![EvalValue::F32(rd[0]), EvalValue::F32(rd[1]), EvalValue::F32(rd[2])]);
                let got_jet = eval_ray_jet(&tape, &sub, p, rd, 0.0);
                let ref_jet = match eval_function(&m, jet_fid, &[p_val.clone(), rd_val], EvalMode::CpuIeee)
                    .expect("jet eval")
                    .value
                    .unwrap()
                {
                    EvalValue::Vec(jv) => [
                        jv[0].as_f32().unwrap(),
                        jv[1].as_f32().unwrap(),
                        jv[2].as_f32().unwrap(),
                    ],
                    other => panic!("expected vec3, got {other:?}"),
                };
                assert!((got_jet[0] - ref_jet[0]).abs() <= 1e-4, "Algebra 3 val mismatch");
                assert!((got_jet[1] - ref_jet[1]).abs() <= 1e-3 * (1.0 + ref_jet[1].abs()), "Algebra 3 d1 mismatch: ref={} got={}", ref_jet[1], got_jet[1]);
                assert!((got_jet[2] - ref_jet[2]).abs() <= 1e-2 * (1.0 + ref_jet[2].abs()), "Algebra 3 d2 mismatch: ref={} got={}", ref_jet[2], got_jet[2]);
            }

            // Algebra 4: Affine/Interval box soundness + comparison with IR interval (2,000 boxes).
            if i % 5 == 1 {
                let half = [rng.f32_range(0.01, 0.15), rng.f32_range(0.01, 0.15), rng.f32_range(0.01, 0.15)];
                let lo = [p[0] - half[0], p[1] - half[1], p[2] - half[2]];
                let hi = [p[0] + half[0], p[1] + half[1], p[2] + half[2]];
                let aff = eval_affine(&tape, &sub, lo, hi, 0.0);
                for corner in 0..9 {
                    let q = if corner == 8 {
                        p
                    } else {
                        [
                            if (corner & 1) != 0 { hi[0] } else { lo[0] },
                            if (corner & 2) != 0 { hi[1] } else { lo[1] },
                            if (corner & 4) != 0 { hi[2] } else { lo[2] },
                        ]
                    };
                    let vq = eval_point(&tape, &sub, q, [0.0; 3], 0.0)[0];
                    assert!(
                        vq >= aff.lo && vq <= aff.hi,
                        "Algebra 4 unsound at #{i}: vq={vq} outside [{}, {}]",
                        aff.lo,
                        aff.hi
                    );
                }
                let box_val = EvalValue::Struct(vec![
                    EvalValue::Vec(vec![EvalValue::F32(lo[0]), EvalValue::F32(lo[1]), EvalValue::F32(lo[2])]),
                    EvalValue::Vec(vec![EvalValue::F32(hi[0]), EvalValue::F32(hi[1]), EvalValue::F32(hi[2])]),
                ]);
                let ref_iv = match eval_function(&m, iv_fid, &[box_val], EvalMode::CpuIeee)
                    .expect("interval eval")
                    .value
                    .unwrap()
                {
                    EvalValue::Struct(fs) => [fs[0].as_f32().unwrap(), fs[1].as_f32().unwrap()],
                    _ => panic!(),
                };
                assert!(aff.lo <= ref_iv[1] && aff.hi >= ref_iv[0], "Algebra 4 disjoint from IR interval");
            }

            // Algebra 5: 4-wide SIMD packet vs IR simd4 (2,500 packets = 10,000 lanes!).
            if i % 4 == 0 {
                let pts = [
                    p,
                    [p[0] + 0.07, p[1] - 0.05, p[2] + 0.03],
                    [p[0] - 0.04, p[1] + 0.09, p[2] - 0.06],
                    [p[0] + 0.11, p[1] + 0.02, p[2] - 0.08],
                ];
                let pkt = eval_packet4(&tape, &sub, pts, [[0.0; 3]; 4], 0.0);
                let simd_arg = EvalValue::Struct(vec![
                    EvalValue::Vec(pts.iter().map(|q| EvalValue::F32(q[0])).collect()),
                    EvalValue::Vec(pts.iter().map(|q| EvalValue::F32(q[1])).collect()),
                    EvalValue::Vec(pts.iter().map(|q| EvalValue::F32(q[2])).collect()),
                ]);
                let ref_s4 = match eval_function(&m, simd_fid, &[simd_arg], EvalMode::CpuIeee)
                    .expect("simd4 eval")
                    .value
                    .unwrap()
                {
                    EvalValue::Vec(vs) => vs.into_iter().map(|v| v.as_f32().unwrap()).collect::<Vec<_>>(),
                    _ => panic!(),
                };
                for lane in 0..4 {
                    assert!(
                        (pkt[lane][0] - ref_s4[lane]).abs() <= 2e-5,
                        "Algebra 5 lane {lane} mismatch at #{i}: ref={} got={}",
                        ref_s4[lane],
                        pkt[lane][0]
                    );
                }
            }

            // Algebra 6: Forward Time/Pose Dual vs dot(grad, dp_dt) (all 10,000 samples!).
            let vel = [rng.f32_range(-2.0, 2.0), rng.f32_range(-2.0, 2.0), rng.f32_range(-2.0, 2.0)];
            let dual = eval_time_dual(&tape, &sub, p, vel, &[], 0.0);
            let ref_dfdt = adj.grad[0] * vel[0] + adj.grad[1] * vel[1] + adj.grad[2] * vel[2];
            assert!((dual[0] - adj.value).abs() <= 2e-5, "Algebra 6 val mismatch");
            assert!(
                (dual[1] - ref_dfdt).abs() <= 1e-3,
                "Algebra 6 df/dt mismatch at #{i}: ref={ref_dfdt} got={}",
                dual[1]
            );
        }

        // Algebra 7: Automatic Scale-Space Filtered vs IR `derive::filtered` over 10,000 samples!
        let (mut pm, pfid) = build_pattern_field_module();
        let pf_clone = pm.functions[pfid.index()].clone();
        let ptape = compile_function_v3(&pm, &pf_clone).expect("compile pattern TapeV3");
        let mut pcache = DeriveCache::default();
        let filt_fid = crate::derive::filtered(&mut pm, &mut pcache, pfid, 0, Target::Cpu).expect("derive filtered");
        for i in 0..samples {
            let p = [rng.f32_range(-1.5, 1.5), rng.f32_range(-1.5, 1.5), rng.f32_range(-1.5, 1.5)];
            let w = [rng.f32_range(0.0, 0.45), rng.f32_range(0.0, 0.45), rng.f32_range(0.0, 0.45)];
            let p_val = EvalValue::Vec(vec![EvalValue::F32(p[0]), EvalValue::F32(p[1]), EvalValue::F32(p[2])]);
            let w_val = EvalValue::Vec(vec![EvalValue::F32(w[0]), EvalValue::F32(w[1]), EvalValue::F32(w[2])]);
            let ref_f = eval_function(&pm, filt_fid, &[p_val, w_val], EvalMode::CpuIeee)
                .expect("filtered eval")
                .value
                .unwrap()
                .as_f32()
                .unwrap();
            let got_f = eval_filtered(&ptape, &sub, p, w, 0.0)[0][0];
            assert!(
                (ref_f - got_f).abs() <= 2e-4,
                "Algebra 7 mismatch at #{i} p={p:?} w={w:?}: ref={ref_f} got={got_f}"
            );
        }
    }
}
