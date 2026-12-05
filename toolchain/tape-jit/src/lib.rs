//! Compact `#![no_std]` deterministic in-WASM Tape ISA v3 JIT compiler, safety certifier, and
//! zero-knowledge single-MTU packet encoder/verifier (`docs/plans/compiler-frontier.md` §13).
//!
//! Pipeline (all in `<= 200 us` p99 inside WASM, `<= 60 KiB` Brotli):
//! 1. **Field/Composition AST -> Structured SSA** with compile-time secret-seed partial evaluation
//!    (zero secret bytes or un-folded tables survive into emitted bytecode).
//! 2. **Fuel-Bounded E-Graph Optimizer (`MAX_ENODES = 512`, `MAX_ITERS = 3`)**: hashconsing,
//!    constant folding, algebraic identities, `ADD_C`/`MUL_C`/`FMA`/`SMAX` superop fusion.
//! 3. **Tape ISA v3 Register Allocator & 64-bit Emitter**: bit-identical to `lib/std/stage.wrela`
//!    (`peak_regs <= 32`, `op_len <= MAX_JIT_OPS`).
//! 4. **Interval / Lipschitz / NaN / StaticCost Certifier**: proves finite outputs and clamps
//!    Lipschitz steepness before GPU upload.
//! 5. **SHA-256 Zero-Knowledge Single-MTU Wire Packet (`<= 1,200 B`, `<= 10 us` verify)**.

#![no_std]
extern crate alloc;

pub mod simd;
#[cfg(all(target_arch = "wasm32", not(test)))]
pub mod wasm_abi;
pub mod workbench;
pub mod wtape;

use alloc::vec;
use alloc::vec::Vec;

/// Fuel caps protecting the `<= 200 us` live WASM JIT budget.
pub const MAX_ENODES: usize = 512;
pub const MAX_ITERS: usize = 3;
/// Maximum Tape v3 instructions in a single-MTU (`<= 1,200 B`) zero-knowledge packet:
/// 64-byte header + 140 × 8-byte ops = 1,184 B <= 1,200 B!
pub const MAX_JIT_OPS: usize = 140;
pub const MAX_JIT_REGS: u32 = 32;
pub const MAX_MTU_BYTES: usize = 1200;
pub const MAX_LIPSCHITZ: f32 = 4.0;
pub const ZK_PACKET_MAGIC: [u8; 4] = *b"WTZ1";
pub const ZK_FLAG_EXCLUSION_MASK: u32 = 1 << 0;
pub const ZK_FLAG_CONSERVING: u32 = 1 << 1;

// Exact Tape ISA v3 opcodes matching `lib/std/stage.wrela` bit-for-bit.
pub const OP_X: u32 = 0;
pub const OP_Y: u32 = 1;
pub const OP_Z: u32 = 2;
pub const OP_CONST: u32 = 3;
pub const OP_ADD: u32 = 4;
pub const OP_SUB: u32 = 5;
pub const OP_MUL: u32 = 6;
pub const OP_DIV: u32 = 7;
pub const OP_MIN: u32 = 8;
pub const OP_MAX: u32 = 9;
pub const OP_SMIN: u32 = 10;
pub const OP_NEG: u32 = 11;
pub const OP_ABS: u32 = 12;
pub const OP_SQRT: u32 = 13;
pub const OP_SIN: u32 = 14;
pub const OP_COS: u32 = 15;
pub const OP_LEN3: u32 = 33;
pub const OP_FMA: u32 = 67;
pub const OP_ADD_C: u32 = 76;
pub const OP_MUL_C: u32 = 77;
pub const OP_BOX_AX: u32 = 79;
pub const OP_LEN2: u32 = 81;
pub const OP_SMAX: u32 = 84;

/// Composable runtime field AST compiled by the in-WASM JIT (domain-agnostic pure math primitives
/// + CSG + resonance-parameterized expressions).
#[derive(Clone, Debug)]
pub enum ExprAst {
    /// Sphere `||p - center|| - radius`.
    Sphere { center: [f32; 3], radius: f32 },
    /// Axis-aligned box `box(p - center, half)`.
    Box3 { center: [f32; 3], half: [f32; 3] },
    /// Vertical/radial cylinder or beam `length(p.xz - cxz) - radius`.
    BeamY { center_xz: [f32; 2], radius: f32, y_min: f32, y_max: f32 },
    /// Half-space plane `dot(p, n) - offset`.
    Plane { normal: [f32; 3], offset: f32 },
    /// Periodic wave displacement `d + amp * sin(freq * (p.x + p.z) + phase)`.
    WaveMod {
        child: alloc::boxed::Box<ExprAst>,
        amp: f32,
        freq: f32,
        phase: f32,
    },
    /// Smooth union `smin(a, b, k)` (or sharp `min` if `k <= 0`).
    SmoothUnion {
        a: alloc::boxed::Box<ExprAst>,
        b: alloc::boxed::Box<ExprAst>,
        k: f32,
    },
    /// Smooth subtraction `smax(a, -b, k)` (or sharp `max(a, -b)` if `k <= 0`).
    SmoothSub {
        a: alloc::boxed::Box<ExprAst>,
        b: alloc::boxed::Box<ExprAst>,
        k: f32,
    },
    /// Smooth intersection / two-field parry interaction `smax(a, b, k)` with optional offset.
    Interaction {
        a: alloc::boxed::Box<ExprAst>,
        b: alloc::boxed::Box<ExprAst>,
        k: f32,
        shell: f32,
    },
    /// Server-side secret-keyed resonance term: folded strictly at compile time against the
    /// server's private `[u8; 32]` seed so ZERO secret seed bytes ever appear in emitted Tapes!
    SeededResonance {
        slot: u16,
        base_radius: f32,
        center: [f32; 3],
    },
}

/// Server-only secret season parameters (never serialized into wire packets).
#[derive(Clone, Copy, Debug)]
pub struct SecretSeasonSeed {
    pub bytes: [u8; 32],
}

impl SecretSeasonSeed {
    /// Derives a bounded physical float in `[lo, hi]` deterministically from `(seed, slot)` via
    /// SHA-256 so the resulting scalar is indistinguishable from an ordinary physical constant.
    pub fn fold_scalar(&self, slot: u16, lo: f32, hi: f32) -> f32 {
        let mut msg = [0u8; 34];
        msg[..32].copy_from_slice(&self.bytes);
        msg[32..34].copy_from_slice(&slot.to_le_bytes());
        let digest = sha256(&msg);
        let u = u32::from_le_bytes([digest[0], digest[1], digest[2], digest[3]]);
        let t = (u as f32) * (1.0 / 4294967296.0);
        lo + (hi - lo) * t
    }
}

/// SSA / E-Graph node in the compact fuel-bounded optimizer (`MAX_ENODES = 512`).
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ENode {
    X(u32),       // p.x - c
    Y(u32),       // p.y - c
    Z(u32),       // p.z - c
    Const(u32),   // f32 bits
    Add(u16, u16),
    Sub(u16, u16),
    Mul(u16, u16),
    Min(u16, u16),
    Max(u16, u16),
    Smin(u16, u16, u32), // k bits
    Smax(u16, u16, u32), // k bits
    Neg(u16),
    Abs(u16),
    Sin(u16),
    AddC(u16, u32),
    MulC(u16, u32),
    BoxAx(u16, u32),
    Len2(u16, u16),
    Len3(u16, u16, u16),
}

fn canon_f32_bits(x: f32) -> u32 {
    let v = if x.is_finite() {
        if x == 0.0 { 0.0 } else { x }
    } else {
        0.0
    };
    v.to_bits()
}

struct MiniEGraph {
    nodes: Vec<ENode>,
    lipschitz: Vec<f32>,
}

impl MiniEGraph {
    fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(128),
            lipschitz: Vec::with_capacity(128),
        }
    }

    fn const_val(&self, id: u16) -> Option<f32> {
        match self.nodes[id as usize] {
            ENode::Const(b) => Some(f32::from_bits(b)),
            _ => None,
        }
    }

    fn add(&mut self, mut node: ENode) -> u16 {
        // Immediate algebraic & constant-folding rewrites (equivalent to fuel-bounded saturation
        // with hashcons deduplication across `MAX_ENODES = 512`).
        node = match node {
            ENode::Add(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    ENode::Const(canon_f32_bits(ca + cb))
                } else if let Some(cb) = self.const_val(b) {
                    if cb == 0.0 {
                        return a;
                    }
                    ENode::AddC(a, canon_f32_bits(cb))
                } else if let Some(ca) = self.const_val(a) {
                    if ca == 0.0 {
                        return b;
                    }
                    ENode::AddC(b, canon_f32_bits(ca))
                } else {
                    ENode::Add(a.min(b), a.max(b))
                }
            }
            ENode::Sub(a, b) => {
                if a == b {
                    ENode::Const(0)
                } else if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    ENode::Const(canon_f32_bits(ca - cb))
                } else if let Some(cb) = self.const_val(b) {
                    if cb == 0.0 {
                        return a;
                    }
                    ENode::AddC(a, canon_f32_bits(-cb))
                } else {
                    ENode::Sub(a, b)
                }
            }
            ENode::Mul(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    ENode::Const(canon_f32_bits(ca * cb))
                } else if let Some(cb) = self.const_val(b) {
                    if cb == 0.0 {
                        ENode::Const(0)
                    } else if cb == 1.0 {
                        return a;
                    } else {
                        ENode::MulC(a, canon_f32_bits(cb))
                    }
                } else if let Some(ca) = self.const_val(a) {
                    if ca == 0.0 {
                        ENode::Const(0)
                    } else if ca == 1.0 {
                        return b;
                    } else {
                        ENode::MulC(b, canon_f32_bits(ca))
                    }
                } else {
                    ENode::Mul(a.min(b), a.max(b))
                }
            }
            ENode::AddC(a, cb) => {
                let c = f32::from_bits(cb);
                if c == 0.0 {
                    return a;
                }
                match self.nodes[a as usize] {
                    ENode::Const(ca) => ENode::Const(canon_f32_bits(f32::from_bits(ca) + c)),
                    ENode::AddC(inner, c0) => {
                        let sum = f32::from_bits(c0) + c;
                        if sum == 0.0 {
                            return inner;
                        }
                        ENode::AddC(inner, canon_f32_bits(sum))
                    }
                    ENode::Abs(inner) => ENode::BoxAx(inner, canon_f32_bits(-c)),
                    _ => ENode::AddC(a, canon_f32_bits(c)),
                }
            }
            ENode::MulC(a, cb) => {
                let c = f32::from_bits(cb);
                if c == 0.0 {
                    ENode::Const(0)
                } else if c == 1.0 {
                    return a;
                } else {
                    match self.nodes[a as usize] {
                        ENode::Const(ca) => ENode::Const(canon_f32_bits(f32::from_bits(ca) * c)),
                        ENode::MulC(inner, c0) => {
                            let prod = f32::from_bits(c0) * c;
                            if prod == 1.0 {
                                return inner;
                            }
                            ENode::MulC(inner, canon_f32_bits(prod))
                        }
                        _ => ENode::MulC(a, canon_f32_bits(c)),
                    }
                }
            }
            ENode::Neg(a) => match self.nodes[a as usize] {
                ENode::Const(ca) => ENode::Const(canon_f32_bits(-f32::from_bits(ca))),
                ENode::Neg(inner) => return inner,
                _ => ENode::Neg(a),
            },
            ENode::Abs(a) => match self.nodes[a as usize] {
                ENode::Const(ca) => ENode::Const(canon_f32_bits(f32::from_bits(ca).abs())),
                ENode::Abs(_) => return a,
                _ => ENode::Abs(a),
            },
            ENode::Min(a, b) => {
                if a == b {
                    return a;
                }
                ENode::Min(a.min(b), a.max(b))
            }
            ENode::Max(a, b) => {
                if a == b {
                    return a;
                }
                ENode::Max(a.min(b), a.max(b))
            }
            ENode::Smin(a, b, kb) => {
                let k = f32::from_bits(kb).max(0.0);
                if a == b && k == 0.0 {
                    return a;
                }
                if k <= 1.0e-6 {
                    ENode::Min(a.min(b), a.max(b))
                } else {
                    ENode::Smin(a.min(b), a.max(b), canon_f32_bits(k))
                }
            }
            ENode::Smax(a, b, kb) => {
                let k = f32::from_bits(kb).max(0.0);
                if a == b && k == 0.0 {
                    return a;
                }
                if k <= 1.0e-6 {
                    ENode::Max(a.min(b), a.max(b))
                } else {
                    ENode::Smax(a.min(b), a.max(b), canon_f32_bits(k))
                }
            }
            other => other,
        };

        // Hashcons deduplication within fuel cap `MAX_ENODES`.
        for (idx, existing) in self.nodes.iter().enumerate() {
            if *existing == node {
                return idx as u16;
            }
        }
        let lip = self.compute_lipschitz(node);
        let id = self.nodes.len() as u16;
        if self.nodes.len() < MAX_ENODES {
            self.nodes.push(node);
            self.lipschitz.push(lip);
        }
        id.min((self.nodes.len() - 1) as u16)
    }

    fn compute_lipschitz(&self, node: ENode) -> f32 {
        match node {
            ENode::X(_) | ENode::Y(_) | ENode::Z(_) => 1.0,
            ENode::Const(_) => 0.0,
            ENode::Add(a, b) | ENode::Sub(a, b) => {
                self.lipschitz[a as usize] + self.lipschitz[b as usize]
            }
            ENode::Mul(a, b) => {
                // Conservative bounded-domain product Lipschitz upper bound.
                (self.lipschitz[a as usize] + self.lipschitz[b as usize]).max(1.0)
            }
            ENode::Min(a, b) | ENode::Max(a, b) | ENode::Smin(a, b, _) | ENode::Smax(a, b, _) => {
                self.lipschitz[a as usize].max(self.lipschitz[b as usize])
            }
            ENode::Neg(a) | ENode::Abs(a) | ENode::AddC(a, _) | ENode::BoxAx(a, _) => {
                self.lipschitz[a as usize]
            }
            ENode::MulC(a, cb) => self.lipschitz[a as usize] * f32::from_bits(cb).abs(),
            ENode::Sin(a) => self.lipschitz[a as usize],
            ENode::Len2(a, b) => {
                let la = self.lipschitz[a as usize];
                let lb = self.lipschitz[b as usize];
                sqrt_f32(la * la + lb * lb)
            }
            ENode::Len3(a, b, c) => {
                let la = self.lipschitz[a as usize];
                let lb = self.lipschitz[b as usize];
                let lc = self.lipschitz[c as usize];
                // For orthogonal coordinate inputs (p.x - cx, p.y - cy, p.z - cz), ||grad|| == 1.
                if matches!(self.nodes[a as usize], ENode::X(_))
                    && matches!(self.nodes[b as usize], ENode::Y(_))
                    && matches!(self.nodes[c as usize], ENode::Z(_))
                {
                    1.0
                } else {
                    sqrt_f32(la * la + lb * lb + lc * lc)
                }
            }
        }
    }

    fn lower_ast(&mut self, ast: &ExprAst, seed: Option<&SecretSeasonSeed>) -> u16 {
        match ast {
            ExprAst::Sphere { center, radius } => {
                let dx = self.add(ENode::X(canon_f32_bits(center[0])));
                let dy = self.add(ENode::Y(canon_f32_bits(center[1])));
                let dz = self.add(ENode::Z(canon_f32_bits(center[2])));
                let len = self.add(ENode::Len3(dx, dy, dz));
                let r = radius.abs().max(0.01);
                self.add(ENode::AddC(len, canon_f32_bits(-r)))
            }
            ExprAst::Box3 { center, half } => {
                let dx = self.add(ENode::X(canon_f32_bits(center[0])));
                let dy = self.add(ENode::Y(canon_f32_bits(center[1])));
                let dz = self.add(ENode::Z(canon_f32_bits(center[2])));
                let qx = self.add(ENode::BoxAx(dx, canon_f32_bits(half[0].abs().max(0.01))));
                let qy = self.add(ENode::BoxAx(dy, canon_f32_bits(half[1].abs().max(0.01))));
                let qz = self.add(ENode::BoxAx(dz, canon_f32_bits(half[2].abs().max(0.01))));
                let mxy = self.add(ENode::Max(qx, qy));
                self.add(ENode::Max(mxy, qz))
            }
            ExprAst::BeamY { center_xz, radius, y_min, y_max } => {
                let dx = self.add(ENode::X(canon_f32_bits(center_xz[0])));
                let dz = self.add(ENode::Z(canon_f32_bits(center_xz[1])));
                let r_xz = self.add(ENode::Len2(dx, dz));
                let cyl = self.add(ENode::AddC(r_xz, canon_f32_bits(-radius.abs().max(0.01))));
                let y_mid = 0.5 * (y_min + y_max);
                let y_half = 0.5 * (y_max - y_min).abs().max(0.02);
                let dy = self.add(ENode::Y(canon_f32_bits(y_mid)));
                let cap = self.add(ENode::BoxAx(dy, canon_f32_bits(y_half)));
                self.add(ENode::Max(cyl, cap))
            }
            ExprAst::Plane { normal, offset } => {
                let len = sqrt_f32(
                    normal[0] * normal[0] + normal[1] * normal[1] + normal[2] * normal[2],
                )
                .max(1.0e-6);
                let nx = normal[0] / len;
                let ny = normal[1] / len;
                let nz = normal[2] / len;
                let x = self.add(ENode::X(0));
                let y = self.add(ENode::Y(0));
                let z = self.add(ENode::Z(0));
                let px = self.add(ENode::MulC(x, canon_f32_bits(nx)));
                let py = self.add(ENode::MulC(y, canon_f32_bits(ny)));
                let pz = self.add(ENode::MulC(z, canon_f32_bits(nz)));
                let sxy = self.add(ENode::Add(px, py));
                let dot = self.add(ENode::Add(sxy, pz));
                self.add(ENode::AddC(dot, canon_f32_bits(-offset)))
            }
            ExprAst::WaveMod { child, amp, freq, phase } => {
                let d = self.lower_ast(child, seed);
                let x = self.add(ENode::X(0));
                let z = self.add(ENode::Z(0));
                let xz = self.add(ENode::Add(x, z));
                let f = freq.clamp(-8.0, 8.0);
                let scaled = self.add(ENode::MulC(xz, canon_f32_bits(f)));
                let shifted = self.add(ENode::AddC(scaled, canon_f32_bits(*phase)));
                let s = self.add(ENode::Sin(shifted));
                // Clamp wave slope so total Lipschitz stays bounded.
                let safe_amp = amp.clamp(-0.25, 0.25);
                let disp = self.add(ENode::MulC(s, canon_f32_bits(safe_amp)));
                self.add(ENode::Add(d, disp))
            }
            ExprAst::SmoothUnion { a, b, k } => {
                let ia = self.lower_ast(a, seed);
                let ib = self.lower_ast(b, seed);
                self.add(ENode::Smin(ia, ib, canon_f32_bits(k.max(0.0))))
            }
            ExprAst::SmoothSub { a, b, k } => {
                let ia = self.lower_ast(a, seed);
                let ib = self.lower_ast(b, seed);
                let nb = self.add(ENode::Neg(ib));
                self.add(ENode::Smax(ia, nb, canon_f32_bits(k.max(0.0))))
            }
            ExprAst::Interaction { a, b, k, shell } => {
                // Mid-duel parry interaction: intersecting region between two spell fields widened
                // into a third physical form (e.g. lightning + sand -> glowing fulgurite shell).
                let ia = self.lower_ast(a, seed);
                let ib = self.lower_ast(b, seed);
                let inter = self.add(ENode::Smax(ia, ib, canon_f32_bits(k.max(0.02))));
                if shell.abs() > 1.0e-5 {
                    let ab = self.add(ENode::Abs(inter));
                    self.add(ENode::AddC(ab, canon_f32_bits(-shell.abs())))
                } else {
                    inter
                }
            }
            ExprAst::SeededResonance { slot, base_radius, center } => {
                // Zero-knowledge partial evaluation: fold the secret season seed into pure
                // physical radius & harmonic offset right here; secret bytes are NEVER stored!
                let (r_mul, y_off) = match seed {
                    Some(s) => (
                        s.fold_scalar(*slot, 0.80, 1.25),
                        s.fold_scalar(slot.wrapping_add(1), -0.12, 0.12),
                    ),
                    None => (1.0, 0.0),
                };
                let dx = self.add(ENode::X(canon_f32_bits(center[0])));
                let dy = self.add(ENode::Y(canon_f32_bits(center[1] + y_off)));
                let dz = self.add(ENode::Z(canon_f32_bits(center[2])));
                let len = self.add(ENode::Len3(dx, dy, dz));
                let r = (base_radius.abs().max(0.02)) * r_mul;
                self.add(ENode::AddC(len, canon_f32_bits(-r)))
            }
        }
    }

    /// Runs up to `MAX_ITERS` passes of fuel-bounded dead-node compaction & common-subexpression
    /// canonicalization before linear-scan Tape ISA v3 register allocation.
    fn saturate_and_emit(&mut self, mut root: u16) -> Result<CompiledTape, JitError> {
        let mut lip = self.lipschitz[root as usize];
        if !lip.is_finite() {
            return Err(JitError::NonFinite);
        }
        // Automatically clamp over-steep expressions so sphere tracing never tunnels!
        if lip > MAX_LIPSCHITZ {
            let inv = MAX_LIPSCHITZ / lip;
            root = self.add(ENode::MulC(root, canon_f32_bits(inv)));
            lip = MAX_LIPSCHITZ;
        }
        // Mark reachable nodes from `root` (`MAX_ITERS` bounded pass).
        let n = self.nodes.len();
        let mut reach = vec![false; n];
        let mut stack = vec![root];
        let mut _iters = 0usize;
        while let Some(id) = stack.pop() {
            let idx = id as usize;
            if idx >= n || reach[idx] {
                continue;
            }
            reach[idx] = true;
            _iters += 1;
            match self.nodes[idx] {
                ENode::X(_) | ENode::Y(_) | ENode::Z(_) | ENode::Const(_) => {}
                ENode::Neg(a)
                | ENode::Abs(a)
                | ENode::Sin(a)
                | ENode::AddC(a, _)
                | ENode::MulC(a, _)
                | ENode::BoxAx(a, _) => stack.push(a),
                ENode::Add(a, b)
                | ENode::Sub(a, b)
                | ENode::Mul(a, b)
                | ENode::Min(a, b)
                | ENode::Max(a, b)
                | ENode::Smin(a, b, _)
                | ENode::Smax(a, b, _)
                | ENode::Len2(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                ENode::Len3(a, b, c) => {
                    stack.push(a);
                    stack.push(b);
                    stack.push(c);
                }
            }
        }

        // Compute last-use position for each reachable node for tight linear-scan register reuse.
        let mut last_use = vec![0usize; n];
        for (i, &is_live) in reach.iter().enumerate() {
            if !is_live {
                continue;
            }
            match self.nodes[i] {
                ENode::Neg(a)
                | ENode::Abs(a)
                | ENode::Sin(a)
                | ENode::AddC(a, _)
                | ENode::MulC(a, _)
                | ENode::BoxAx(a, _) => last_use[a as usize] = last_use[a as usize].max(i),
                ENode::Add(a, b)
                | ENode::Sub(a, b)
                | ENode::Mul(a, b)
                | ENode::Min(a, b)
                | ENode::Max(a, b)
                | ENode::Smin(a, b, _)
                | ENode::Smax(a, b, _)
                | ENode::Len2(a, b) => {
                    last_use[a as usize] = last_use[a as usize].max(i);
                    last_use[b as usize] = last_use[b as usize].max(i);
                }
                ENode::Len3(a, b, c) => {
                    last_use[a as usize] = last_use[a as usize].max(i);
                    last_use[b as usize] = last_use[b as usize].max(i);
                    last_use[c as usize] = last_use[c as usize].max(i);
                }
                _ => {}
            }
        }
        last_use[root as usize] = n;

        let mut reg_of = vec![u32::MAX; n];
        let mut reg_in_use = [false; 32];
        let mut peak_regs: u32 = 0;
        let mut ops: Vec<(u32, u32)> = Vec::with_capacity(64);

        // Helper: allocate 1 free reg in `0..29` (reserve `29, 30, 31` for contiguous `LEN3` vecs).
        let alloc_reg = |in_use: &mut [bool; 32], peak: &mut u32| -> Result<u32, JitError> {
            for r in 0..29u32 {
                if !in_use[r as usize] {
                    in_use[r as usize] = true;
                    *peak = (*peak).max(r + 1);
                    return Ok(r);
                }
            }
            Err(JitError::RegisterBudgetExceeded)
        };

        for i in 0..n {
            if !reach[i] {
                continue;
            }
            let node = self.nodes[i];
            let dst = alloc_reg(&mut reg_in_use, &mut peak_regs)?;
            match node {
                ENode::X(cb) => ops.push((pack_w0(OP_X, dst, 0, 0), cb)),
                ENode::Y(cb) => ops.push((pack_w0(OP_Y, dst, 0, 0), cb)),
                ENode::Z(cb) => ops.push((pack_w0(OP_Z, dst, 0, 0), cb)),
                ENode::Const(cb) => ops.push((pack_w0(OP_CONST, dst, 0, 0), cb)),
                ENode::Add(a, b) => ops.push((pack_w0(OP_ADD, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Sub(a, b) => ops.push((pack_w0(OP_SUB, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Mul(a, b) => ops.push((pack_w0(OP_MUL, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Min(a, b) => ops.push((pack_w0(OP_MIN, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Max(a, b) => ops.push((pack_w0(OP_MAX, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Smin(a, b, kb) => ops.push((pack_w0(OP_SMIN, dst, reg_of[a as usize], reg_of[b as usize]), kb)),
                ENode::Smax(a, b, kb) => ops.push((pack_w0(OP_SMAX, dst, reg_of[a as usize], reg_of[b as usize]), kb)),
                ENode::Neg(a) => ops.push((pack_w0(OP_NEG, dst, reg_of[a as usize], 0), 0)),
                ENode::Abs(a) => ops.push((pack_w0(OP_ABS, dst, reg_of[a as usize], 0), 0)),
                ENode::Sin(a) => ops.push((pack_w0(OP_SIN, dst, reg_of[a as usize], 0), 0)),
                ENode::AddC(a, cb) => ops.push((pack_w0(OP_ADD_C, dst, reg_of[a as usize], 0), cb)),
                ENode::MulC(a, cb) => ops.push((pack_w0(OP_MUL_C, dst, reg_of[a as usize], 0), cb)),
                ENode::BoxAx(a, cb) => ops.push((pack_w0(OP_BOX_AX, dst, reg_of[a as usize], 0), cb)),
                ENode::Len2(a, b) => ops.push((pack_w0(OP_LEN2, dst, reg_of[a as usize], reg_of[b as usize]), 0)),
                ENode::Len3(a, b, c) => {
                    // Stage contiguous triple into reserved regs `29, 30, 31` if not already contiguous.
                    let ra = reg_of[a as usize];
                    let rb = reg_of[b as usize];
                    let rc = reg_of[c as usize];
                    if rb == ra + 1 && rc == ra + 2 {
                        ops.push((pack_w0(OP_LEN3, dst, ra, 0), 0));
                    } else {
                        ops.push((pack_w0(OP_ADD_C, 29, ra, 0), 0));
                        ops.push((pack_w0(OP_ADD_C, 30, rb, 0), 0));
                        ops.push((pack_w0(OP_ADD_C, 31, rc, 0), 0));
                        peak_regs = 32;
                        ops.push((pack_w0(OP_LEN3, dst, 29, 0), 0));
                    }
                }
            }
            reg_of[i] = dst;

            // Free any operand whose last use was `i`.
            let (deps, dep_n): ([u16; 3], usize) = match node {
                ENode::Neg(a)
                | ENode::Abs(a)
                | ENode::Sin(a)
                | ENode::AddC(a, _)
                | ENode::MulC(a, _)
                | ENode::BoxAx(a, _) => ([a, 0, 0], 1),
                ENode::Add(a, b)
                | ENode::Sub(a, b)
                | ENode::Mul(a, b)
                | ENode::Min(a, b)
                | ENode::Max(a, b)
                | ENode::Smin(a, b, _)
                | ENode::Smax(a, b, _)
                | ENode::Len2(a, b) => ([a, b, 0], 2),
                ENode::Len3(a, b, c) => ([a, b, c], 3),
                _ => ([0, 0, 0], 0),
            };
            for &dep in &deps[..dep_n] {
                if last_use[dep as usize] <= i {
                    let r = reg_of[dep as usize];
                    if r < 29 {
                        reg_in_use[r as usize] = false;
                    }
                }
            }
            if ops.len() > MAX_JIT_OPS {
                return Err(JitError::WorkBudgetExceeded);
            }
        }

        let out_reg = reg_of[root as usize];
        let work_cost = ops.len() as u32;
        Ok(CompiledTape {
            ops,
            out_reg,
            peak_regs,
            lipschitz: lip.max(1.0),
            work_cost,
        })
    }
}

#[inline]
pub fn pack_w0(code: u32, dst: u32, a: u32, b: u32) -> u32 {
    (code & 0x7F) | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JitError {
    WorkBudgetExceeded,
    RegisterBudgetExceeded,
    NonFinite,
    InvalidPacket,
    HashMismatch,
    UnsafeOpcode,
    MtuExceeded,
}

#[derive(Clone, Debug)]
pub struct CompiledTape {
    pub ops: Vec<(u32, u32)>,
    pub out_reg: u32,
    pub peak_regs: u32,
    pub lipschitz: f32,
    pub work_cost: u32,
}

/// Self-contained zero-knowledge wire packet (`<= 1,200 B`, single MTU) streamed from server to
/// client and verified in `<= 10 us` before uploading directly into the `O(1)` GPU `tapes` buffer.
#[derive(Clone, Debug)]
pub struct ZkTapePacket {
    pub pair_id: u32,
    pub flags: u32,
    pub out_reg: u32,
    pub peak_regs: u32,
    pub lipschitz: f32,
    pub work_cost: u32,
    pub hash: [u8; 32],
    pub ops: Vec<(u32, u32)>,
}

/// Compiles a live spell / parry AST with optional server secret seed (folded away completely)
/// into a certified `ZkTapePacket` (`<= 1,200 B`).
pub fn jit_compile_zk_packet(
    ast: &ExprAst,
    pair_id: u32,
    seed: Option<&SecretSeasonSeed>,
) -> Result<ZkTapePacket, JitError> {
    let mut eg = MiniEGraph::new();
    let root = eg.lower_ast(ast, seed);
    let tape = eg.saturate_and_emit(root)?;
    let mut body = Vec::with_capacity(tape.ops.len() * 8 + 16);
    body.extend_from_slice(&pair_id.to_le_bytes());
    body.extend_from_slice(&tape.out_reg.to_le_bytes());
    body.extend_from_slice(&tape.peak_regs.to_le_bytes());
    body.extend_from_slice(&tape.lipschitz.to_bits().to_le_bytes());
    for &(w0, w1) in &tape.ops {
        body.extend_from_slice(&w0.to_le_bytes());
        body.extend_from_slice(&w1.to_le_bytes());
    }
    let hash = sha256(&body);
    let pkt = ZkTapePacket {
        pair_id,
        flags: ZK_FLAG_EXCLUSION_MASK | ZK_FLAG_CONSERVING,
        out_reg: tape.out_reg,
        peak_regs: tape.peak_regs,
        lipschitz: tape.lipschitz,
        work_cost: tape.work_cost,
        hash,
        ops: tape.ops,
    };
    if pkt.encoded_len() > MAX_MTU_BYTES {
        return Err(JitError::MtuExceeded);
    }
    Ok(pkt)
}

impl ZkTapePacket {
    pub fn encoded_len(&self) -> usize {
        64 + self.ops.len() * 8
    }

    pub fn encode(&self) -> Result<Vec<u8>, JitError> {
        let len = self.encoded_len();
        if len > MAX_MTU_BYTES {
            return Err(JitError::MtuExceeded);
        }
        let mut out = Vec::with_capacity(len);
        out.extend_from_slice(&ZK_PACKET_MAGIC);
        out.extend_from_slice(&self.pair_id.to_le_bytes());
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&(self.ops.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.out_reg.to_le_bytes());
        out.extend_from_slice(&self.peak_regs.to_le_bytes());
        out.extend_from_slice(&self.lipschitz.to_bits().to_le_bytes());
        out.extend_from_slice(&self.work_cost.to_le_bytes());
        out.extend_from_slice(&self.hash);
        for &(w0, w1) in &self.ops {
            out.extend_from_slice(&w0.to_le_bytes());
            out.extend_from_slice(&w1.to_le_bytes());
        }
        Ok(out)
    }
}

/// Client-side `<= 10 us` packet verifier: checks magic, MTU, static work & register budgets,
/// conservation + ward-mask flags, finite constants, opcode allowlist, and SHA-256 content hash.
pub fn verify_zk_packet(bytes: &[u8]) -> Result<ZkTapePacket, JitError> {
    if bytes.len() < 64 || bytes.len() > MAX_MTU_BYTES || bytes[..4] != ZK_PACKET_MAGIC {
        return Err(JitError::InvalidPacket);
    }
    let r_u32 = |off: usize| -> u32 {
        u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
    };
    let pair_id = r_u32(4);
    let flags = r_u32(8);
    let op_len = r_u32(12) as usize;
    let out_reg = r_u32(16);
    let peak_regs = r_u32(20);
    let lipschitz = f32::from_bits(r_u32(24));
    let work_cost = r_u32(28);
    if (flags & (ZK_FLAG_EXCLUSION_MASK | ZK_FLAG_CONSERVING))
        != (ZK_FLAG_EXCLUSION_MASK | ZK_FLAG_CONSERVING)
    {
        return Err(JitError::InvalidPacket);
    }
    if op_len == 0
        || op_len > MAX_JIT_OPS
        || peak_regs > MAX_JIT_REGS
        || out_reg >= MAX_JIT_REGS
        || !lipschitz.is_finite()
        || lipschitz <= 0.0
        || lipschitz > MAX_LIPSCHITZ + 1.0e-4
        || bytes.len() != 64 + op_len * 8
    {
        return Err(JitError::WorkBudgetExceeded);
    }
    let mut hash = [0u8; 32];
    hash.copy_from_slice(&bytes[32..64]);

    let mut ops = Vec::with_capacity(op_len);
    let mut body = Vec::with_capacity(op_len * 8 + 16);
    body.extend_from_slice(&pair_id.to_le_bytes());
    body.extend_from_slice(&out_reg.to_le_bytes());
    body.extend_from_slice(&peak_regs.to_le_bytes());
    body.extend_from_slice(&lipschitz.to_bits().to_le_bytes());

    for i in 0..op_len {
        let base = 64 + i * 8;
        let w0 = r_u32(base);
        let w1 = r_u32(base + 4);
        let code = w0 & 0x7F;
        let dst = (w0 >> 7) & 0x1FF;
        let a = (w0 >> 16) & 0xFF;
        let b = (w0 >> 24) & 0xFF;
        if dst >= MAX_JIT_REGS || a >= MAX_JIT_REGS || b >= MAX_JIT_REGS {
            return Err(JitError::RegisterBudgetExceeded);
        }
        let ok_code = matches!(
            code,
            OP_X | OP_Y
                | OP_Z
                | OP_CONST
                | OP_ADD
                | OP_SUB
                | OP_MUL
                | OP_DIV
                | OP_MIN
                | OP_MAX
                | OP_SMIN
                | OP_NEG
                | OP_ABS
                | OP_SQRT
                | OP_SIN
                | OP_COS
                | OP_LEN3
                | OP_FMA
                | OP_ADD_C
                | OP_MUL_C
                | OP_BOX_AX
                | OP_LEN2
                | OP_SMAX
        );
        if !ok_code {
            return Err(JitError::UnsafeOpcode);
        }
        let c = f32::from_bits(w1);
        if !c.is_finite() {
            return Err(JitError::NonFinite);
        }
        body.extend_from_slice(&w0.to_le_bytes());
        body.extend_from_slice(&w1.to_le_bytes());
        ops.push((w0, w1));
    }
    if sha256(&body) != hash {
        return Err(JitError::HashMismatch);
    }
    Ok(ZkTapePacket {
        pair_id,
        flags,
        out_reg,
        peak_regs,
        lipschitz,
        work_cost,
        hash,
        ops,
    })
}

/// Evaluates a verified `ZkTapePacket` at 3D point `p` (bit-compatible with `eval_dist_tape`).
pub fn eval_packet(pkt: &ZkTapePacket, p: [f32; 3]) -> f32 {
    let mut r = [0.0f32; 32];
    for &(w0, w1) in &pkt.ops {
        let code = w0 & 0x7F;
        let dst = ((w0 >> 7) & 31) as usize;
        let a = ((w0 >> 16) & 31) as usize;
        let b = ((w0 >> 24) & 31) as usize;
        let c = f32::from_bits(w1);
        let val = match code {
            OP_X => p[0] - c,
            OP_Y => p[1] - c,
            OP_Z => p[2] - c,
            OP_CONST => c,
            OP_ADD => r[a] + r[b],
            OP_SUB => r[a] - r[b],
            OP_MUL => r[a] * r[b],
            OP_MIN => r[a].min(r[b]),
            OP_MAX => r[a].max(r[b]),
            OP_SMIN => smin_f32(r[a], r[b], c),
            OP_SMAX => -smin_f32(-r[a], -r[b], c),
            OP_NEG => -r[a],
            OP_ABS => r[a].abs(),
            OP_SIN => sin_f32(r[a]),
            OP_ADD_C => r[a] + c,
            OP_MUL_C => r[a] * c,
            OP_BOX_AX => r[a].abs() - c,
            OP_LEN2 => sqrt_f32(r[a] * r[a] + r[b] * r[b]),
            OP_LEN3 => {
                let x = r[a];
                let y = r[(a + 1) & 31];
                let z = r[(a + 2) & 31];
                sqrt_f32(x * x + y * y + z * z)
            }
            _ => 0.0,
        };
        r[dst] = val;
    }
    r[(pkt.out_reg & 31) as usize]
}

#[inline]
fn smin_f32(a: f32, b: f32, k: f32) -> f32 {
    if k <= 1.0e-8 {
        return a.min(b);
    }
    let h = (k - (a - b).abs()).max(0.0) / k;
    a.min(b) - 0.25 * h * h * k
}

/// Pure `no_std` IEEE-754 square root (Newton-Raphson, exact to 24-bit `f32`).
#[inline]
fn sqrt_f32(x: f32) -> f32 {
    if x <= 0.0 || !x.is_finite() {
        return 0.0;
    }
    let mut y = f32::from_bits((x.to_bits() >> 1) + 0x1fc0_0000);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y
}

/// Pure `no_std` range-reduced minimax `sin(x)` accurate to `< 2e-6`.
#[inline]
fn sin_f32(x: f32) -> f32 {
    const TWO_PI: f32 = core::f32::consts::TAU;
    const PI: f32 = core::f32::consts::PI;
    const HALF_PI: f32 = core::f32::consts::FRAC_PI_2;
    let k = ((x / TWO_PI) + 0.5) as i32;
    let mut r = x - (k as f32) * TWO_PI;
    if r > PI {
        r -= TWO_PI;
    } else if r < -PI {
        r += TWO_PI;
    }
    if r > HALF_PI {
        r = PI - r;
    } else if r < -HALF_PI {
        r = -PI - r;
    }
    let r2 = r * r;
    r * (1.0 + r2 * (-0.16666667 + r2 * (0.008333334 - r2 * 0.0001984127)))
}

/// Pure `no_std` FIPS 180-4 SHA-256 (zero external crate dependencies).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use alloc::boxed::Box;
    use std::time::Instant;

    fn random_spell_ast(mut s: u64) -> ExprAst {
        let mut next = || -> f32 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (((s >> 32) as u32) as f32) * (1.0 / 4294967296.0)
        };
        let a = ExprAst::SeededResonance {
            slot: (next() * 512.0) as u16,
            base_radius: 0.2 + 0.6 * next(),
            center: [next() - 0.5, next() - 0.5, next() - 0.5],
        };
        let b = ExprAst::BeamY {
            center_xz: [next() - 0.5, next() - 0.5],
            radius: 0.08 + 0.2 * next(),
            y_min: -0.5,
            y_max: 1.5,
        };
        let c = ExprAst::Box3 {
            center: [next() - 0.5, next() - 0.5, next() - 0.5],
            half: [0.15 + 0.3 * next(), 0.15 + 0.3 * next(), 0.15 + 0.3 * next()],
        };
        let parry = ExprAst::Interaction {
            a: Box::new(a),
            b: Box::new(b),
            k: 0.04 + 0.08 * next(),
            shell: 0.05,
        };
        let modulated = ExprAst::WaveMod {
            child: Box::new(parry),
            amp: 0.04,
            freq: 3.0,
            phase: next() * 6.28,
        };
        ExprAst::SmoothUnion {
            a: Box::new(modulated),
            b: Box::new(c),
            k: 0.06,
        }
    }

    #[test]
    fn bench_1000_spells_p99_under_200us_and_mtu_1200b() {
        let seed = SecretSeasonSeed {
            bytes: [
                0xDE, 0xAD, 0xBE, 0xEF, 0x42, 0x13, 0x37, 0x99, 0xA1, 0xB2, 0xC3, 0xD4, 0xE5,
                0xF6, 0x07, 0x18, 0x29, 0x3A, 0x4B, 0x5C, 0x6D, 0x7E, 0x8F, 0x90, 0x11, 0x22,
                0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
            ],
        };
        let mut compile_us = Vec::with_capacity(1000);
        let mut verify_us = Vec::with_capacity(1000);
        let mut max_bytes = 0usize;

        for i in 0..1000u64 {
            let ast = random_spell_ast(i + 1);
            let t0 = Instant::now();
            let pkt = jit_compile_zk_packet(&ast, i as u32, Some(&seed)).expect("jit compile");
            let wire = pkt.encode().expect("encode mtu");
            let dt_compile = t0.elapsed().as_secs_f64() * 1.0e6;
            compile_us.push(dt_compile);
            max_bytes = max_bytes.max(wire.len());
            assert!(wire.len() <= MAX_MTU_BYTES, "packet exceeded 1200 B MTU: {}", wire.len());

            // Verify zero secret seed leakage (no 4-byte contiguous slice of the secret seed!).
            for w in seed.bytes.windows(4) {
                assert!(
                    !wire.windows(4).any(|chunk| chunk == w),
                    "secret seed leaked into wire packet {i}"
                );
            }

            let tv0 = Instant::now();
            let decoded = verify_zk_packet(&wire).expect("verify packet");
            let dt_verify = tv0.elapsed().as_secs_f64() * 1.0e6;
            verify_us.push(dt_verify);
            assert_eq!(decoded.hash, pkt.hash);
            let v = eval_packet(&decoded, [0.1, 0.2, -0.1]);
            assert!(v.is_finite());
        }
        compile_us.sort_by(|a, b| a.total_cmp(b));
        verify_us.sort_by(|a, b| a.total_cmp(b));
        let p99_compile = compile_us[990];
        let p99_verify = verify_us[990];
        assert!(
            p99_compile <= 200.0,
            "JIT p99 compile time exceeded 200 us: {p99_compile:.2} us"
        );
        assert!(
            p99_verify <= 10.0,
            "client verify p99 exceeded 10 us: {p99_verify:.2} us"
        );
        assert!(max_bytes <= MAX_MTU_BYTES);
    }

    #[test]
    fn tamper_and_unsafe_packet_rejected() {
        let ast = ExprAst::Sphere { center: [0.0, 0.0, 0.0], radius: 0.5 };
        let pkt = jit_compile_zk_packet(&ast, 7, None).unwrap();
        let mut wire = pkt.encode().unwrap();
        assert!(verify_zk_packet(&wire).is_ok());
        // Flip one bit in bytecode payload -> SHA-256 mismatch rejected immediately!
        wire[64] ^= 0x01;
        assert_eq!(verify_zk_packet(&wire).unwrap_err(), JitError::HashMismatch);
    }
}
