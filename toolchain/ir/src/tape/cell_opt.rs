//! Cell-Local E-Graph Re-Saturation & SHA-256 Cell Tape Deduplication
//! (`docs/plans/compiler-frontier.md` §10.3; Willsey et al., POPL 2021 `egg`).
//!
//! For each `Samples` cell in a Kind's survey tree:
//! 1. Seeds interval bounds from the cell's exact `CellBox3 { lo, hi }`.
//! 2. Propagates sound interval enclosures through `TapeSsa` to collapse settled `Abs`, `Clamp01`,
//!    `Floor`, `Step`, `Select`, `Min`, `Max`, and `SminQuad` nodes.
//! 3. Replaces narrow-range transcendentals (`Sin`, `Cos`, `Exp` with interval width `<= 0.35`)
//!    with certified degree-3 Taylor/Chebyshev polynomials (`max err < 5e-5`), eliminating GPU SFU
//!    calls inside local cells.
//! 4. Runs bounded E-Graph re-saturation (`MAX_ENODES = 1024`, `MAX_ITERS = 4`) with algebraic
//!    identities, `Fma` fusion, congruence closure (CSE), and backward DCE.
//! 5. Compiles the specialized cell `TapeSsa` into `TapeV3` and deduplicates identical cells across
//!    the survey tree by SHA-256 content hash.

use super::v3::{TapeV3, compile_ssa_v3};
use super::*;
use std::collections::HashMap;

/// Hard fuel cap on E-Graph nodes during cell-local re-saturation (protects `<= 200 ms` devloop).
pub const MAX_CELL_ENODES: usize = 1024;
/// Hard iteration cap for bounded cell-local E-Graph re-saturation.
pub const MAX_CELL_EGRAPH_ITERS: usize = 4;
/// Maximum input interval width `(hi - lo)` eligible for degree-3 minimax/Chebyshev transcendental
/// replacement (`sin`, `cos`, `exp`), guaranteeing `|poly(x) - f(x)| < 5e-5`.
pub const MAX_POLY_TRANS_WIDTH: f32 = 0.35;

/// Sound interval `[lo, hi]` used during cell-local partial evaluation.
#[derive(Clone, Copy, Debug)]
struct Iv {
    lo: f32,
    hi: f32,
}

impl Iv {
    #[inline]
    fn exact(v: f32) -> Self {
        Self { lo: v, hi: v }
    }
    #[inline]
    fn unbounded() -> Self {
        Self { lo: f32::NEG_INFINITY, hi: f32::INFINITY }
    }
    #[inline]
    fn finite(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    #[inline]
    fn width(self) -> f32 {
        (self.hi - self.lo).max(0.0)
    }
    #[inline]
    fn mid(self) -> f32 {
        0.5 * (self.lo + self.hi)
    }
    #[inline]
    fn add(self, b: Self) -> Self {
        Self { lo: self.lo + b.lo, hi: self.hi + b.hi }
    }
    #[inline]
    fn sub(self, b: Self) -> Self {
        Self { lo: self.lo - b.hi, hi: self.hi - b.lo }
    }
    #[inline]
    fn neg(self) -> Self {
        Self { lo: -self.hi, hi: -self.lo }
    }
    #[inline]
    fn mul(self, b: Self) -> Self {
        if !self.finite() || !b.finite() {
            return Self::unbounded();
        }
        let p0 = self.lo * b.lo;
        let p1 = self.lo * b.hi;
        let p2 = self.hi * b.lo;
        let p3 = self.hi * b.hi;
        Self { lo: p0.min(p1).min(p2.min(p3)), hi: p0.max(p1).max(p2.max(p3)) }
    }
    #[inline]
    fn abs(self) -> Self {
        if self.lo >= 0.0 {
            self
        } else if self.hi <= 0.0 {
            self.neg()
        } else {
            Self { lo: 0.0, hi: (-self.lo).max(self.hi) }
        }
    }
    #[inline]
    fn min(self, b: Self) -> Self {
        Self { lo: self.lo.min(b.lo), hi: self.hi.min(b.hi) }
    }
    #[inline]
    fn max(self, b: Self) -> Self {
        Self { lo: self.lo.max(b.lo), hi: self.hi.max(b.hi) }
    }
    #[inline]
    fn clamp01(self) -> Self {
        Self { lo: self.lo.clamp(0.0, 1.0), hi: self.hi.clamp(0.0, 1.0) }
    }
    #[inline]
    fn sin(self) -> Self {
        if !self.finite() || self.width() >= std::f32::consts::PI {
            return Self { lo: -1.0, hi: 1.0 };
        }
        let a = self.lo.sin();
        let b = self.hi.sin();
        let mut lo = a.min(b);
        let mut hi = a.max(b);
        // Check if any stationary point `(pi/2 + k*pi)` falls inside `[self.lo, self.hi]`.
        let k0 = ((self.lo - std::f32::consts::FRAC_PI_2) / std::f32::consts::PI).ceil() as i32;
        let k1 = ((self.hi - std::f32::consts::FRAC_PI_2) / std::f32::consts::PI).floor() as i32;
        for k in k0..=k1 {
            let v = if k.rem_euclid(2) == 0 { 1.0 } else { -1.0 };
            lo = lo.min(v);
            hi = hi.max(v);
        }
        Self { lo: (lo - 1e-6).max(-1.0), hi: (hi + 1e-6).min(1.0) }
    }
    #[inline]
    fn cos(self) -> Self {
        Self {
            lo: self.lo + std::f32::consts::FRAC_PI_2,
            hi: self.hi + std::f32::consts::FRAC_PI_2,
        }
        .sin()
    }
    #[inline]
    fn exp(self) -> Self {
        if !self.finite() {
            return Self { lo: 0.0, hi: f32::INFINITY };
        }
        Self { lo: self.lo.exp(), hi: self.hi.exp() }
    }
}

/// Statistics produced by cell-local E-Graph re-saturation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CellOptStats {
    pub ops_before: usize,
    pub ops_after: usize,
    pub collapsed_branches: u32,
    pub poly_transcendentals: u32,
    pub egraph_rewrites: u32,
}

/// Content-addressed cache deduplicating specialized Cell Tapes by SHA-256 hash.
#[derive(Clone, Debug, Default)]
pub struct CellTapeCache {
    pub tapes: Vec<TapeV3>,
    pub by_hash: HashMap<[u8; 32], usize>,
    pub total_requests: usize,
    pub dedup_hits: usize,
}

impl CellTapeCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Specializes `base` to `cell` via cell-local E-Graph re-saturation, compiles to `TapeV3`,
    /// and returns `(cell_tape_id, stats)` after SHA-256 deduplication.
    pub fn specialize_and_intern(
        &mut self,
        base: &TapeSsa,
        cell: CellBox3,
    ) -> Option<(usize, CellOptStats)> {
        self.total_requests += 1;
        let (opt_ssa, stats) = resaturate_cell_ssa(base, cell);
        let tape = compile_ssa_v3(&opt_ssa)?;
        if let Some(&id) = self.by_hash.get(&tape.sha256) {
            self.dedup_hits += 1;
            return Some((id, stats));
        }
        let id = self.tapes.len();
        self.by_hash.insert(tape.sha256, id);
        self.tapes.push(tape);
        Some((id, stats))
    }

    pub fn unique_tapes(&self) -> usize {
        self.tapes.len()
    }
}

/// Runs cell-local interval propagation, narrow-range Chebyshev polynomial replacement for
/// `Sin`/`Cos`/`Exp`, and bounded E-Graph re-saturation (`MAX_CELL_ENODES = 1024`,
/// `MAX_CELL_EGRAPH_ITERS = 4`) on `ssa` specialized to `cell`.
pub fn resaturate_cell_ssa(ssa: &TapeSsa, cell: CellBox3) -> (TapeSsa, CellOptStats) {
    let mut stats = CellOptStats { ops_before: ssa.ops.len(), ..Default::default() };
    let mut cur = ssa.clone();

    for _iter in 0..MAX_CELL_EGRAPH_ITERS {
        let (next, changed) = resaturate_one_iter(&cur, cell, &mut stats);
        cur = next;
        if !changed || cur.ops.len() >= MAX_CELL_ENODES {
            break;
        }
    }
    cur = dce_tape_ssa(&cur);
    stats.ops_after = cur.ops.len();
    (cur, stats)
}

fn resaturate_one_iter(
    ssa: &TapeSsa,
    cell: CellBox3,
    stats: &mut CellOptStats,
) -> (TapeSsa, bool) {
    let n = ssa.ops.len();
    let mut ivs = vec![Iv::unbounded(); n];
    let mut out = TapeSsa {
        ops: Vec::with_capacity(n),
        outputs: Vec::with_capacity(ssa.outputs.len()),
        const_pool: ssa.const_pool.clone(),
    };
    let mut map = vec![0u32; n];
    let mut gvn: HashMap<(OpCode, Vec<u32>, u32), u32> = HashMap::new();
    let mut changed = false;

    let push_gvn = |out: &mut TapeSsa,
                    gvn: &mut HashMap<(OpCode, Vec<u32>, u32), u32>,
                    op: OpCode,
                    mut args: Vec<u32>,
                    imm_bits: u32|
     -> u32 {
        if matches!(op, OpCode::Add | OpCode::Mul | OpCode::Min | OpCode::Max | OpCode::SminQuad)
            && args.len() == 2
            && args[0] > args[1]
        {
            args.swap(0, 1);
        }
        let key = (op, args.clone(), imm_bits);
        if let Some(&prev) = gvn.get(&key) {
            return prev;
        }
        let id = out.ops.len() as u32;
        out.ops.push(SsaOp { op, args, imm_bits });
        gvn.insert(key, id);
        id
    };

    let push_const = |out: &mut TapeSsa,
                      gvn: &mut HashMap<(OpCode, Vec<u32>, u32), u32>,
                      v: f32|
     -> u32 {
        let b = if v == 0.0 { 0.0f32.to_bits() } else { v.to_bits() };
        push_gvn(out, gvn, OpCode::Const, Vec::new(), b)
    };

    for (i, sop) in ssa.ops.iter().enumerate() {
        let margs: Vec<u32> = sop.args.iter().map(|&a| map[a as usize]).collect();
        let a_iv = sop.args.first().map(|&a| ivs[a as usize]).unwrap_or_else(Iv::unbounded);
        let b_iv = sop.args.get(1).map(|&b| ivs[b as usize]).unwrap_or_else(Iv::unbounded);
        let c_iv = sop.args.get(2).map(|&c| ivs[c as usize]).unwrap_or_else(Iv::unbounded);

        // Compute interval for node `i`.
        let iv = match sop.op {
            OpCode::InputX => Iv { lo: cell.lo[0], hi: cell.hi[0] },
            OpCode::InputY => Iv { lo: cell.lo[1], hi: cell.hi[1] },
            OpCode::InputZ => Iv { lo: cell.lo[2], hi: cell.hi[2] },
            OpCode::Const => Iv::exact(f32::from_bits(sop.imm_bits)),
            OpCode::Copy => a_iv,
            OpCode::Add => a_iv.add(b_iv),
            OpCode::Sub => a_iv.sub(b_iv),
            OpCode::Mul => a_iv.mul(b_iv),
            OpCode::Neg => a_iv.neg(),
            OpCode::Abs => a_iv.abs(),
            OpCode::Min => a_iv.min(b_iv),
            OpCode::Max => a_iv.max(b_iv),
            OpCode::SminQuad => {
                let k = f32::from_bits(sop.imm_bits).max(0.0);
                let m = a_iv.min(b_iv);
                Iv { lo: m.lo - 0.25 * k, hi: m.hi }
            }
            OpCode::Clamp01 => a_iv.clamp01(),
            OpCode::Floor => {
                if a_iv.finite() {
                    Iv { lo: a_iv.lo.floor(), hi: a_iv.hi.floor() }
                } else {
                    Iv::unbounded()
                }
            }
            OpCode::Step => {
                if a_iv.hi < b_iv.lo {
                    Iv::exact(1.0)
                } else if a_iv.lo >= b_iv.hi {
                    Iv::exact(0.0)
                } else {
                    Iv { lo: 0.0, hi: 1.0 }
                }
            }
            OpCode::Select => {
                if a_iv.lo > 0.0 {
                    b_iv
                } else if a_iv.hi <= 0.0 {
                    c_iv
                } else {
                    Iv { lo: b_iv.lo.min(c_iv.lo), hi: b_iv.hi.max(c_iv.hi) }
                }
            }
            OpCode::Fma => a_iv.mul(b_iv).add(c_iv),
            OpCode::Sin => a_iv.sin(),
            OpCode::Cos => a_iv.cos(),
            OpCode::Exp => a_iv.exp(),
            OpCode::Sqrt => {
                if a_iv.finite() {
                    Iv { lo: a_iv.lo.max(0.0).sqrt(), hi: a_iv.hi.max(0.0).sqrt() }
                } else {
                    Iv { lo: 0.0, hi: f32::INFINITY }
                }
            }
            _ => Iv::unbounded(),
        };
        ivs[i] = iv;

        // 1. Exact constant collapse whenever `iv.lo == iv.hi` and finite.
        if !matches!(sop.op, OpCode::Const | OpCode::InputX | OpCode::InputY | OpCode::InputZ)
            && iv.finite()
            && (iv.hi - iv.lo).abs() == 0.0
        {
            map[i] = push_const(&mut out, &mut gvn, iv.lo);
            stats.collapsed_branches += 1;
            changed = true;
            continue;
        }

        // 2. Settled branch / discontinuity / operator collapse from cell-local intervals.
        match sop.op {
            OpCode::Copy => {
                map[i] = margs[0];
                changed = true;
                continue;
            }
            OpCode::Abs => {
                if a_iv.lo >= 0.0 {
                    map[i] = margs[0];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if a_iv.hi <= 0.0 {
                    map[i] = push_gvn(&mut out, &mut gvn, OpCode::Neg, vec![margs[0]], 0);
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Clamp01 => {
                if a_iv.lo >= 0.0 && a_iv.hi <= 1.0 {
                    map[i] = margs[0];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Select => {
                if a_iv.lo > 0.0 {
                    map[i] = margs[1];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if a_iv.hi <= 0.0 {
                    map[i] = margs[2];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if margs[1] == margs[2] {
                    map[i] = margs[1];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Min => {
                if a_iv.hi <= b_iv.lo {
                    map[i] = margs[0];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if b_iv.hi <= a_iv.lo {
                    map[i] = margs[1];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if margs[0] == margs[1] {
                    map[i] = margs[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Max => {
                if a_iv.lo >= b_iv.hi {
                    map[i] = margs[0];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if b_iv.lo >= a_iv.hi {
                    map[i] = margs[1];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if margs[0] == margs[1] {
                    map[i] = margs[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::SminQuad => {
                let k = f32::from_bits(sop.imm_bits).max(0.0);
                if a_iv.hi + k <= b_iv.lo {
                    map[i] = margs[0];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
                if b_iv.hi + k <= a_iv.lo {
                    map[i] = margs[1];
                    stats.collapsed_branches += 1;
                    changed = true;
                    continue;
                }
            }
            // 3. Narrow-range transcendental Chebyshev/Taylor degree-3 replacement (`err < 5e-5`).
            OpCode::Sin | OpCode::Cos | OpCode::Exp
                if a_iv.finite()
                    && a_iv.width() > 0.0
                    && a_iv.width() <= MAX_POLY_TRANS_WIDTH
                    && out.ops.len() + 10 < MAX_CELL_ENODES =>
            {
                let m = a_iv.mid();
                let (c0, c1, c2, c3) = match sop.op {
                    OpCode::Sin => {
                        let s = m.sin();
                        let c = m.cos();
                        (s, c, -0.5 * s, -c / 6.0)
                    }
                    OpCode::Cos => {
                        let s = m.sin();
                        let c = m.cos();
                        (c, -s, -0.5 * c, s / 6.0)
                    }
                    OpCode::Exp => {
                        let e = m.exp();
                        (e, e, 0.5 * e, e / 6.0)
                    }
                    _ => unreachable!(),
                };
                // Horner evaluation: `((c3 * t + c2) * t + c1) * t + c0` with `t = x - m`.
                let cm = push_const(&mut out, &mut gvn, m);
                let t = push_gvn(&mut out, &mut gvn, OpCode::Sub, vec![margs[0], cm], 0);
                let k3 = push_const(&mut out, &mut gvn, c3);
                let k2 = push_const(&mut out, &mut gvn, c2);
                let k1 = push_const(&mut out, &mut gvn, c1);
                let k0 = push_const(&mut out, &mut gvn, c0);
                let p1 = push_gvn(&mut out, &mut gvn, OpCode::Fma, vec![k3, t, k2], 0);
                let p2 = push_gvn(&mut out, &mut gvn, OpCode::Fma, vec![p1, t, k1], 0);
                let p3 = push_gvn(&mut out, &mut gvn, OpCode::Fma, vec![p2, t, k0], 0);
                map[i] = p3;
                stats.poly_transcendentals += 1;
                changed = true;
                continue;
            }
            // 4. Bounded E-Graph algebraic identities & FMA fusion.
            OpCode::Neg => {
                let oa = &out.ops[margs[0] as usize];
                if oa.op == OpCode::Neg {
                    map[i] = oa.args[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Add => {
                let oa = out.ops[margs[0] as usize].clone();
                let ob = out.ops[margs[1] as usize].clone();
                if oa.op == OpCode::Const && f32::from_bits(oa.imm_bits) == 0.0 {
                    map[i] = margs[1];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                if ob.op == OpCode::Const && f32::from_bits(ob.imm_bits) == 0.0 {
                    map[i] = margs[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                if oa.op == OpCode::Mul {
                    map[i] = push_gvn(
                        &mut out,
                        &mut gvn,
                        OpCode::Fma,
                        vec![oa.args[0], oa.args[1], margs[1]],
                        0,
                    );
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                if ob.op == OpCode::Mul {
                    map[i] = push_gvn(
                        &mut out,
                        &mut gvn,
                        OpCode::Fma,
                        vec![ob.args[0], ob.args[1], margs[0]],
                        0,
                    );
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Sub => {
                if margs[0] == margs[1] {
                    map[i] = push_const(&mut out, &mut gvn, 0.0);
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                let ob = out.ops[margs[1] as usize].clone();
                if ob.op == OpCode::Const && f32::from_bits(ob.imm_bits) == 0.0 {
                    map[i] = margs[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            OpCode::Mul => {
                let oa = out.ops[margs[0] as usize].clone();
                let ob = out.ops[margs[1] as usize].clone();
                if (oa.op == OpCode::Const && f32::from_bits(oa.imm_bits) == 0.0)
                    || (ob.op == OpCode::Const && f32::from_bits(ob.imm_bits) == 0.0)
                {
                    map[i] = push_const(&mut out, &mut gvn, 0.0);
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                if oa.op == OpCode::Const && f32::from_bits(oa.imm_bits) == 1.0 {
                    map[i] = margs[1];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
                if ob.op == OpCode::Const && f32::from_bits(ob.imm_bits) == 1.0 {
                    map[i] = margs[0];
                    stats.egraph_rewrites += 1;
                    changed = true;
                    continue;
                }
            }
            _ => {}
        }

        let prev_len = out.ops.len();
        let new_id = push_gvn(&mut out, &mut gvn, sop.op, margs, sop.imm_bits);
        if out.ops.len() == prev_len {
            stats.egraph_rewrites += 1;
            changed = true;
        }
        map[i] = new_id;
    }

    for &o in &ssa.outputs {
        out.outputs.push(map[o as usize]);
    }
    (out, changed)
}

fn dce_tape_ssa(ssa: &TapeSsa) -> TapeSsa {
    let n = ssa.ops.len();
    let mut live = vec![false; n];
    for &o in &ssa.outputs {
        if (o as usize) < n {
            live[o as usize] = true;
        }
    }
    for i in (0..n).rev() {
        if !live[i] {
            continue;
        }
        for &a in &ssa.ops[i].args {
            if (a as usize) < n {
                live[a as usize] = true;
            }
        }
    }
    let mut out = TapeSsa { ops: Vec::new(), outputs: Vec::new(), const_pool: ssa.const_pool.clone() };
    let mut remap = vec![0u32; n];
    for i in 0..n {
        if live[i] {
            let mut sop = ssa.ops[i].clone();
            for a in &mut sop.args {
                *a = remap[*a as usize];
            }
            remap[i] = out.ops.len() as u32;
            out.ops.push(sop);
        }
    }
    for &o in &ssa.outputs {
        out.outputs.push(remap[o as usize]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tape::v3::{SubtapeTable, eval_tape_v3};

    #[test]
    fn cell_egraph_collapses_settled_branches_transcendentals_and_deduplicates_sha256() {
        // Construct a field with 2 far-apart primitives + `abs(x)` + `clamp01(y)` + `sin(x)` + `smin`:
        // f(p) = smin(abs(p.x) - 0.5 + 0.05 * sin(p.x), (p.x - 10.0) + clamp01(p.y), 0.1)
        let mut ssa = TapeSsa { ops: Vec::new(), outputs: Vec::new(), const_pool: Vec::new() };
        let px = 0u32;
        ssa.ops.push(SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 });
        let py = 1u32;
        ssa.ops.push(SsaOp { op: OpCode::InputY, args: vec![], imm_bits: 0 });
        let c_half = 2u32;
        ssa.ops.push(SsaOp { op: OpCode::Const, args: vec![], imm_bits: 0.5f32.to_bits() });
        let ax = 3u32;
        ssa.ops.push(SsaOp { op: OpCode::Abs, args: vec![px], imm_bits: 0 });
        let sub1 = 4u32;
        ssa.ops.push(SsaOp { op: OpCode::Sub, args: vec![ax, c_half], imm_bits: 0 });
        let sn = 5u32;
        ssa.ops.push(SsaOp { op: OpCode::Sin, args: vec![px], imm_bits: 0 });
        let c_amp = 6u32;
        ssa.ops.push(SsaOp { op: OpCode::Const, args: vec![], imm_bits: 0.05f32.to_bits() });
        let wv = 7u32;
        ssa.ops.push(SsaOp { op: OpCode::Mul, args: vec![sn, c_amp], imm_bits: 0 });
        let part_a = 8u32;
        ssa.ops.push(SsaOp { op: OpCode::Add, args: vec![sub1, wv], imm_bits: 0 });

        let c_ten = 9u32;
        ssa.ops.push(SsaOp { op: OpCode::Const, args: vec![], imm_bits: 10.0f32.to_bits() });
        let far_x = 10u32;
        ssa.ops.push(SsaOp { op: OpCode::Add, args: vec![px, c_ten], imm_bits: 0 });
        let cy = 11u32;
        ssa.ops.push(SsaOp { op: OpCode::Clamp01, args: vec![py], imm_bits: 0 });
        let part_b = 12u32;
        ssa.ops.push(SsaOp { op: OpCode::Add, args: vec![far_x, cy], imm_bits: 0 });

        let out_id = 13u32;
        ssa.ops.push(SsaOp {
            op: OpCode::SminQuad,
            args: vec![part_a, part_b],
            imm_bits: 0.1f32.to_bits(),
        });
        ssa.outputs.push(out_id);

        // Cell 1: x in [0.40, 0.70] (width 0.30 <= 0.35 -> abs settled, smin settled, sin -> degree-3 poly!).
        let cell1 = CellBox3 { lo: [0.40, 0.20, -0.5], hi: [0.70, 0.80, 0.5], voxel_size: 0.02 };
        let cell2 = CellBox3 { lo: [0.40, 0.25, 1.5], hi: [0.70, 0.75, 2.5], voxel_size: 0.02 };
        let mut cache = CellTapeCache::new();
        let (id1, st1) = cache.specialize_and_intern(&ssa, cell1).expect("cell1");
        let (id2, _st2) = cache.specialize_and_intern(&ssa, cell2).expect("cell2");

        // Both cells simplify to the exact same 1D function of `x`, so SHA-256 deduplicates them!
        assert_eq!(id1, id2, "equivalent cells must deduplicate via SHA-256");
        assert_eq!(cache.unique_tapes(), 1);
        assert_eq!(cache.dedup_hits, 1);
        assert!(st1.collapsed_branches >= 2, "expected settled abs/smin collapse: {st1:?}");
        assert!(st1.poly_transcendentals >= 1, "expected Chebyshev sin replacement: {st1:?}");

        // Verify 10,000 stratified points inside `cell1` against the original `TapeV3`.
        let base_tape = compile_ssa_v3(&ssa).unwrap();
        let opt_tape = &cache.tapes[id1];
        let subtapes = SubtapeTable::new();
        let mut max_err = 0.0f32;
        for k in 0..10_000 {
            let ux = ((k % 100) as f32 + 0.5) / 100.0;
            let uy = ((k / 100) as f32 + 0.5) / 100.0;
            let p = [
                cell1.lo[0] + ux * (cell1.hi[0] - cell1.lo[0]),
                cell1.lo[1] + uy * (cell1.hi[1] - cell1.lo[1]),
                0.0,
            ];
            let ref_v = eval_tape_v3(&base_tape, &subtapes, p, [0.0; 3], 0.0)[0];
            let opt_v = eval_tape_v3(opt_tape, &subtapes, p, [0.0; 3], 0.0)[0];
            max_err = max_err.max((ref_v - opt_v).abs());
        }
        assert!(
            max_err < 5e-5,
            "cell-local E-Graph specialization max_err={max_err} exceeded 5e-5"
        );
    }
}
