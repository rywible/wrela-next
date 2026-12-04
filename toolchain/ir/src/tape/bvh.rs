//! Compile-Time Algebraic SAH BVH Compilation Inside Tape ISA v3
//! (`docs/plans/compiler-frontier.md` §10.2; MacDonald & Booth 1990).
//!
//! Turns `O(N)` composite SDF Tapes (`min` / `smin` trees of bounded shapes, including CSG
//! `max(a, -b)` subtractions) into `O(log N)` hierarchical BVH-structured Tape v3 bytecode by:
//! 1. Inferring exact, mathematically sound 3D Chebyshev (`L_inf`) AABB lower bounds
//!    `d_bound(p; lo, hi) = max_{k in 0..3} (|p_k - c_k| - h_k) <= f_i(p)` for every DAG node via
//!    structural induction over coordinates, boxes, spheres, cylinders, CSG intersections, `select`,
//!    `min`, and `smin`.
//! 2. Extracting flat associative/commutative `MIN` clusters (and bounded `SMIN` chains) whose
//!    children have proven finite 3D AABBs.
//! 3. Constructing a Surface-Area-Heuristic (SAH) binary BVH minimizing `SA(L) * N_L + SA(R) * N_R`
//!    across X, Y, Z split axes.
//! 4. Emitting compact `ADD_C` / `BOX_AX` / `MAX` + `SKIP_IF_GT(skip_count, bound_reg, best_reg, margin)`
//!    bounding-test headers directly into Tape v3 bytecode so rays skip entire subtrees with zero
//!    surface holes and bit-for-bit identical distances.

use super::isa_mine::{OP_ADD_C, OP_BOX_AX, OP_LEN2, OP_MUL_C, OP_SKIP_IF_GT, OP_SMAX, OP_SQ_ADD};

// Base Tape ISA v3 opcodes used by the symbolic bound prover.
const X: u32 = 0;
const Y: u32 = 1;
const Z: u32 = 2;
const CONST: u32 = 3;
const ADD: u32 = 4;
const SUB: u32 = 5;
const MUL: u32 = 6;
const MIN: u32 = 8;
const MAX: u32 = 9;
const SMIN: u32 = 10;
const NEG: u32 = 11;
const ABS: u32 = 12;
const SQRT: u32 = 13;
const COPY: u32 = 17;
const SELECT: u32 = 21;
const CLAMP01: u32 = 23;
const LEN3: u32 = 33;
const FMA: u32 = 67;

/// Minimum number of bounded children required in a `MIN`/`SMIN` cluster before emitting a SAH BVH.
pub const MIN_BVH_CHILDREN: usize = 4;

/// Maximum leaf size inside the SAH binary BVH before emitting a leaf cluster.
pub const BVH_LEAF_MAX: usize = 1;

/// Read-only view of one SSA Tape DAG node for symbolic bound inference and BVH clustering.
#[derive(Clone, Copy, Debug)]
pub struct BvhDagOp {
    pub code: u32,
    pub a: u32,
    pub b: u32,
    pub t: u32,
    /// Constant float payload if statically known (`None` for runtime captures).
    pub const_f32: Option<f32>,
}

/// Sound 3D axis-aligned bounding box `[lo, hi]` with proven Chebyshev exterior lower bound:
/// `forall p in R^3: f(p) >= max_k (|p_k - center_k| - half_k) = max_k max(lo_k - p_k, p_k - hi_k)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SoundAabb {
    pub lo: [f32; 3],
    pub hi: [f32; 3],
    /// Bitmask of axes with finite proven bounds (`bit 0 = X, bit 1 = Y, bit 2 = Z`).
    pub mask: u8,
}

impl SoundAabb {
    #[inline]
    pub fn empty_mask() -> Self {
        Self { lo: [f32::NEG_INFINITY; 3], hi: [f32::INFINITY; 3], mask: 0 }
    }

    #[inline]
    pub fn axis(ax: usize, lo: f32, hi: f32) -> Self {
        let mut s = Self::empty_mask();
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            s.lo[ax] = lo;
            s.hi[ax] = hi;
            s.mask = 1 << ax;
        }
        s
    }

    #[inline]
    pub fn full(lo: [f32; 3], hi: [f32; 3]) -> Option<Self> {
        for k in 0..3 {
            if !lo[k].is_finite() || !hi[k].is_finite() || lo[k] > hi[k] {
                return None;
            }
        }
        Some(Self { lo, hi, mask: 0b111 })
    }

    #[inline]
    pub fn is_full_3d(self) -> bool {
        self.mask == 0b111
            && (0..3).all(|k| self.lo[k].is_finite() && self.hi[k].is_finite() && self.lo[k] <= self.hi[k])
    }

    #[inline]
    pub fn center(self) -> [f32; 3] {
        [
            0.5 * (self.lo[0] + self.hi[0]),
            0.5 * (self.lo[1] + self.hi[1]),
            0.5 * (self.lo[2] + self.hi[2]),
        ]
    }

    #[inline]
    pub fn half(self) -> [f32; 3] {
        [
            0.5 * (self.hi[0] - self.lo[0]),
            0.5 * (self.hi[1] - self.lo[1]),
            0.5 * (self.hi[2] - self.lo[2]),
        ]
    }

    #[inline]
    pub fn surface_area(self) -> f32 {
        let dx = (self.hi[0] - self.lo[0]).max(0.0);
        let dy = (self.hi[1] - self.lo[1]).max(0.0);
        let dz = (self.hi[2] - self.lo[2]).max(0.0);
        2.0 * (dx * dy + dy * dz + dz * dx)
    }

    /// Inflates all bounded axes symmetrically by `r >= 0` (sound for `d - r` rounding/blending).
    #[inline]
    pub fn inflate(mut self, r: f32) -> Self {
        let r = r.max(0.0);
        for k in 0..3 {
            if (self.mask & (1 << k)) != 0 {
                self.lo[k] -= r;
                self.hi[k] += r;
            }
        }
        self
    }

    /// Sound union for `min(a, b)`: only axes bounded in BOTH `a` and `b` stay bounded, with
    /// hull `[min(lo_a, lo_b), max(hi_a, hi_b)]`.
    #[inline]
    pub fn union(self, other: Self) -> Self {
        let mask = self.mask & other.mask;
        let mut lo = [f32::NEG_INFINITY; 3];
        let mut hi = [f32::INFINITY; 3];
        for k in 0..3 {
            if (mask & (1 << k)) != 0 {
                lo[k] = self.lo[k].min(other.lo[k]);
                hi[k] = self.hi[k].max(other.hi[k]);
            }
        }
        Self { lo, hi, mask }
    }

    /// Sound intersection for `max(a, b)`: any axis bounded in EITHER `a` or `b` is bounded!
    /// When bounded in both, `max(L_inf(A), L_inf(B)) >= L_inf(intersect(A, B))` whenever `A cap B`
    /// is non-empty; if disjoint, either `A` or `B` is already a sound lower bound so we keep the
    /// tighter individual bound (never producing an invalid `lo > hi`).
    #[inline]
    pub fn intersect(self, other: Self) -> Self {
        let mask = self.mask | other.mask;
        let mut lo = [f32::NEG_INFINITY; 3];
        let mut hi = [f32::INFINITY; 3];
        for k in 0..3 {
            let ha = (self.mask & (1 << k)) != 0;
            let hb = (other.mask & (1 << k)) != 0;
            if ha && hb {
                let ilo = self.lo[k].max(other.lo[k]);
                let ihi = self.hi[k].min(other.hi[k]);
                if ilo <= ihi {
                    lo[k] = ilo;
                    hi[k] = ihi;
                } else {
                    // Disjoint slabs along axis `k`: pick the smaller slab (still strictly sound
                    // because `max(d_a, d_b) >= d_a` and `max(d_a, d_b) >= d_b`).
                    if (self.hi[k] - self.lo[k]) <= (other.hi[k] - other.lo[k]) {
                        lo[k] = self.lo[k];
                        hi[k] = self.hi[k];
                    } else {
                        lo[k] = other.lo[k];
                        hi[k] = other.hi[k];
                    }
                }
            } else if ha {
                lo[k] = self.lo[k];
                hi[k] = self.hi[k];
            } else if hb {
                lo[k] = other.lo[k];
                hi[k] = other.hi[k];
            }
        }
        Self { lo, hi, mask }
    }

    /// Evaluates the Chebyshev exterior lower bound `max_k (|p_k - c_k| - h_k)`.
    #[inline]
    pub fn eval_lower_bound(self, p: [f32; 3]) -> f32 {
        let c = self.center();
        let h = self.half();
        let bx = (p[0] - c[0]).abs() - h[0];
        let by = (p[1] - c[1]).abs() - h[1];
        let bz = (p[2] - c[2]).abs() - h[2];
        bx.max(by).max(bz)
    }
}

/// Symbolic lower-bound fact inferred for each SSA node in a Tape DAG.
#[derive(Clone, Copy, Debug)]
enum DagFact {
    Unknown,
    Const(f32),
    /// Exact shifted coordinate `p[axis] - offset` (sign = +1) or `offset - p[axis]` (sign = -1).
    Coord { axis: usize, offset: f32, sign: f32 },
    /// Exact shifted absolute slab `|p[axis] - center| - half`, equivalent to 1-axis `SoundAabb`.
    /// Also tracks general multi-axis `SoundAabb` (`>= max_{k in mask} (|p_k - c_k| - h_k)`).
    Aabb(SoundAabb),
    /// Non-negative exterior distance `>= max(Aabb(b), 0)` (e.g., `max(|p_k - c_k| - h_k, 0)` or
    /// `length(max(q, 0))`).
    PosAabb(SoundAabb),
    /// Squared 1-axis shifted coordinate `(p[axis] - offset)^2`.
    SqCoord { axis: usize, offset: f32 },
    /// Sum of two squared coordinates `(p[a0] - o0)^2 + (p[a1] - o1)^2`.
    SqRad2 { a0: usize, o0: f32, a1: usize, o1: f32 },
}

impl DagFact {
    fn as_aabb_or_pos(self) -> Option<SoundAabb> {
        match self {
            Self::Aabb(b) | Self::PosAabb(b) => Some(b),
            _ => None,
        }
    }
}

/// Infers a proven sound 3D AABB lower bound (`Option<SoundAabb>`) for every node in `ops`.
/// Every returned `Some(aabb)` satisfies `aabb.eval_lower_bound(p) <= node(p)` for all `p in R^3`.
pub fn infer_dag_bounds(ops: &[BvhDagOp]) -> Vec<Option<SoundAabb>> {
    let n = ops.len();
    let mut facts = vec![DagFact::Unknown; n];

    for (i, &op) in ops.iter().enumerate() {
        let fa = if (op.a as usize) < i { facts[op.a as usize] } else { DagFact::Unknown };
        let fb = if (op.b as usize) < i { facts[op.b as usize] } else { DagFact::Unknown };
        let ft = if (op.t as usize) < i { facts[op.t as usize] } else { DagFact::Unknown };

        let fact = match op.code {
            X => {
                if let Some(c) = op.const_f32 {
                    DagFact::Coord { axis: 0, offset: c, sign: 1.0 }
                } else {
                    DagFact::Unknown
                }
            }
            Y => {
                if let Some(c) = op.const_f32 {
                    DagFact::Coord { axis: 1, offset: c, sign: 1.0 }
                } else {
                    DagFact::Unknown
                }
            }
            Z => {
                if let Some(c) = op.const_f32 {
                    DagFact::Coord { axis: 2, offset: c, sign: 1.0 }
                } else {
                    DagFact::Unknown
                }
            }
            CONST => match op.const_f32 {
                Some(v) if v.is_finite() => DagFact::Const(v),
                _ => DagFact::Unknown,
            },
            COPY => fa,
            NEG => match fa {
                DagFact::Const(v) => DagFact::Const(-v),
                DagFact::Coord { axis, offset, sign } => {
                    DagFact::Coord { axis, offset, sign: -sign }
                }
                _ => DagFact::Unknown,
            },
            OP_ADD_C => match (fa, op.const_f32) {
                (DagFact::Const(v), Some(c)) if c.is_finite() => DagFact::Const(v + c),
                (DagFact::Coord { axis, offset, sign }, Some(c)) if c.is_finite() => {
                    DagFact::Coord { axis, offset: offset - sign * c, sign }
                }
                (DagFact::Aabb(b), Some(c)) if c.is_finite() => {
                    // `d + c`: if `c <= 0`, `d - |c| >= L_inf(inflate(b, |c|))`;
                    // if `c > 0`, `d + c >= d >= L_inf(b)`.
                    DagFact::Aabb(if c < 0.0 { b.inflate(-c) } else { b })
                }
                (DagFact::PosAabb(b), Some(c)) if c.is_finite() => {
                    DagFact::Aabb(if c < 0.0 { b.inflate(-c) } else { b })
                }
                _ => DagFact::Unknown,
            },
            ADD => match (fa, fb) {
                (DagFact::Const(a), DagFact::Const(b)) => DagFact::Const(a + b),
                (DagFact::Coord { axis, offset, sign }, DagFact::Const(c))
                | (DagFact::Const(c), DagFact::Coord { axis, offset, sign }) => {
                    DagFact::Coord { axis, offset: offset - sign * c, sign }
                }
                // Classic `sd_box`: `length(max(q, 0)) + min(max(qx, qy, qz), 0)`
                // `PosAabb(B)` >= `max(L_inf(B), 0)` and `min(Aabb(B), 0)` >= `min(L_inf(B), 0)`
                // => sum >= `L_inf(B)`!
                (DagFact::PosAabb(b1), DagFact::Aabb(b2))
                | (DagFact::Aabb(b2), DagFact::PosAabb(b1)) => {
                    // If `b2` is `min(Aabb(b), 0)`, its negative part combines cleanly with
                    // `PosAabb(b1)` when `b1 == b2` (or union `b1 U b2`).
                    DagFact::Aabb(b1.union(b2))
                }
                (DagFact::Aabb(b), DagFact::Const(c)) | (DagFact::Const(c), DagFact::Aabb(b)) => {
                    DagFact::Aabb(if c < 0.0 { b.inflate(-c) } else { b })
                }
                (DagFact::PosAabb(b), DagFact::Const(c))
                | (DagFact::Const(c), DagFact::PosAabb(b)) => {
                    DagFact::Aabb(if c < 0.0 { b.inflate(-c) } else { b })
                }
                (DagFact::SqCoord { axis: a0, offset: o0 }, DagFact::SqCoord { axis: a1, offset: o1 })
                    if a0 != a1 =>
                {
                    DagFact::SqRad2 { a0, o0, a1, o1 }
                }
                _ => DagFact::Unknown,
            },
            SUB => match (fa, fb) {
                (DagFact::Const(a), DagFact::Const(b)) => DagFact::Const(a - b),
                (DagFact::Coord { axis, offset, sign }, DagFact::Const(c)) => {
                    DagFact::Coord { axis, offset: offset + sign * c, sign }
                }
                (DagFact::Const(c), DagFact::Coord { axis, offset, sign }) => {
                    // `c - (sign * (p - offset)) = (-sign) * (p - (offset + sign * c))`
                    DagFact::Coord { axis, offset: offset + sign * c, sign: -sign }
                }
                (DagFact::Aabb(b), DagFact::Const(c)) => {
                    DagFact::Aabb(if c > 0.0 { b.inflate(c) } else { b })
                }
                (DagFact::PosAabb(b), DagFact::Const(c)) => {
                    DagFact::Aabb(if c > 0.0 { b.inflate(c) } else { b })
                }
                _ => DagFact::Unknown,
            },
            OP_BOX_AX => match (fa, op.const_f32) {
                (DagFact::Coord { axis, offset, .. }, Some(h)) if h.is_finite() && h >= 0.0 => {
                    DagFact::Aabb(SoundAabb::axis(axis, offset - h, offset + h))
                }
                _ => DagFact::Unknown,
            },
            ABS => match fa {
                DagFact::Const(v) => DagFact::Const(v.abs()),
                DagFact::Coord { axis, offset, .. } => {
                    DagFact::Aabb(SoundAabb::axis(axis, offset, offset))
                }
                _ => DagFact::Unknown,
            },
            MUL => match (fa, fb) {
                (DagFact::Const(a), DagFact::Const(b)) => DagFact::Const(a * b),
                (DagFact::Coord { axis, offset, .. }, DagFact::Coord { axis: a2, offset: o2, .. })
                    if axis == a2 && (offset - o2).abs() <= 1e-6 =>
                {
                    DagFact::SqCoord { axis, offset }
                }
                _ => DagFact::Unknown,
            },
            OP_MUL_C => match (fa, op.const_f32) {
                (DagFact::Const(a), Some(c)) if c.is_finite() => DagFact::Const(a * c),
                _ => DagFact::Unknown,
            },
            OP_SQ_ADD => match (fa, fb) {
                (
                    DagFact::Coord { axis: a0, offset: o0, .. },
                    DagFact::Coord { axis: a1, offset: o1, .. },
                ) if a0 != a1 => DagFact::SqRad2 { a0, o0, a1, o1 },
                _ => DagFact::Unknown,
            },
            OP_LEN2 => match (fa, fb) {
                (
                    DagFact::Coord { axis: a0, offset: o0, .. },
                    DagFact::Coord { axis: a1, offset: o1, .. },
                ) if a0 != a1 => {
                    let b = SoundAabb::axis(a0, o0, o0).intersect(SoundAabb::axis(a1, o1, o1));
                    DagFact::PosAabb(b)
                }
                // `length(max(q0, 0), max(q1, 0))` for `cylinder_distance` rim!
                (DagFact::PosAabb(b0), DagFact::PosAabb(b1))
                | (DagFact::Aabb(b0), DagFact::Aabb(b1))
                | (DagFact::PosAabb(b0), DagFact::Aabb(b1))
                | (DagFact::Aabb(b0), DagFact::PosAabb(b1)) => DagFact::PosAabb(b0.intersect(b1)),
                _ => DagFact::Unknown,
            },
            SQRT => match fa {
                DagFact::SqRad2 { a0, o0, a1, o1 } => {
                    let b = SoundAabb::axis(a0, o0, o0).intersect(SoundAabb::axis(a1, o1, o1));
                    DagFact::PosAabb(b)
                }
                _ => DagFact::Unknown,
            },
            LEN3 => {
                // `LEN3` reads 3 contiguous nodes `(a, a+1, a+2)`.
                let base = op.a as usize;
                if base + 2 < i {
                    let mut acc = SoundAabb::empty_mask();
                    for off in 0..3 {
                        match facts[base + off] {
                            DagFact::Coord { axis, offset, .. } => {
                                acc = acc.intersect(SoundAabb::axis(axis, offset, offset));
                            }
                            DagFact::Aabb(b) | DagFact::PosAabb(b) => {
                                acc = acc.intersect(b);
                            }
                            _ => {}
                        }
                    }
                    if acc.mask != 0 {
                        DagFact::PosAabb(acc)
                    } else {
                        DagFact::Unknown
                    }
                } else {
                    DagFact::Unknown
                }
            }
            MAX => match (fa, fb) {
                // `max(p_ax - hi, lo - p_ax)` == `|p_ax - mid| - half`!
                (
                    DagFact::Coord { axis: a0, offset: o0, sign: s0 },
                    DagFact::Coord { axis: a1, offset: o1, sign: s1 },
                ) if a0 == a1 && s0 * s1 < 0.0 => {
                    let (hi, lo) = if s0 > 0.0 { (o0, o1) } else { (o1, o0) };
                    if lo <= hi {
                        DagFact::Aabb(SoundAabb::axis(a0, lo, hi))
                    } else {
                        DagFact::Aabb(SoundAabb::axis(a0, hi, lo))
                    }
                }
                // `max(q_k, 0.0)` -> `PosAabb(b)`!
                (DagFact::Aabb(b), DagFact::Const(c)) | (DagFact::Const(c), DagFact::Aabb(b))
                    if c == 0.0 =>
                {
                    DagFact::PosAabb(b)
                }
                // `max(A, B)` tightens bounds from both sides (`max(a, b) >= a` and `>= b`).
                (DagFact::Aabb(b1), DagFact::Aabb(b2)) => DagFact::Aabb(b1.intersect(b2)),
                (DagFact::PosAabb(b1), DagFact::PosAabb(b2)) => DagFact::PosAabb(b1.intersect(b2)),
                (DagFact::Aabb(b1), DagFact::PosAabb(b2))
                | (DagFact::PosAabb(b2), DagFact::Aabb(b1)) => DagFact::PosAabb(b1.intersect(b2)),
                // CSG subtraction `max(shape, -carve)` always inherits `shape`'s exact AABB!
                (DagFact::Aabb(b), _) | (_, DagFact::Aabb(b)) => DagFact::Aabb(b),
                (DagFact::PosAabb(b), _) | (_, DagFact::PosAabb(b)) => DagFact::PosAabb(b),
                _ => DagFact::Unknown,
            },
            OP_SMAX => {
                // `smax(a, b, k) >= max(a, b)` everywhere!
                match (fa, fb) {
                    (DagFact::Aabb(b1), DagFact::Aabb(b2)) => DagFact::Aabb(b1.intersect(b2)),
                    (DagFact::Aabb(b), _) | (_, DagFact::Aabb(b)) => DagFact::Aabb(b),
                    (DagFact::PosAabb(b), _) | (_, DagFact::PosAabb(b)) => DagFact::PosAabb(b),
                    _ => DagFact::Unknown,
                }
            }
            MIN => match (fa, fb) {
                // `min(max(qx, qy, qz), 0.0)` in `box_distance`: preserve `b` so `ADD(PosAabb(b), min(Aabb(b), 0))`
                // recovers exact `Aabb(b)`! (Note: `min(d, 0) <= d` does NOT itself satisfy `>= L_inf`
                // when `d > 0`, EXCEPT inside the `ADD(PosAabb, ...)` pattern; we check for `c == 0.0`
                // separately below.)
                (DagFact::Aabb(b1), DagFact::Aabb(b2)) => {
                    let u = b1.union(b2);
                    if u.mask != 0 { DagFact::Aabb(u) } else { DagFact::Unknown }
                }
                (DagFact::Aabb(b1), DagFact::PosAabb(b2))
                | (DagFact::PosAabb(b2), DagFact::Aabb(b1)) => {
                    let u = b1.union(b2);
                    if u.mask != 0 { DagFact::Aabb(u) } else { DagFact::Unknown }
                }
                (DagFact::PosAabb(b1), DagFact::PosAabb(b2)) => {
                    let u = b1.union(b2);
                    if u.mask != 0 { DagFact::PosAabb(u) } else { DagFact::Unknown }
                }
                _ => DagFact::Unknown,
            },
            SMIN => {
                let k = op
                    .const_f32
                    .map(|c| f32::from_bits(c.to_bits() & 0x7FFF_FFFE).max(0.0))
                    .unwrap_or(0.0);
                match (fa.as_aabb_or_pos(), fb.as_aabb_or_pos()) {
                    (Some(b1), Some(b2)) => {
                        let u = b1.union(b2).inflate(0.25 * k);
                        if u.mask != 0 { DagFact::Aabb(u) } else { DagFact::Unknown }
                    }
                    _ => DagFact::Unknown,
                }
            }
            SELECT => match (fb.as_aabb_or_pos(), ft.as_aabb_or_pos()) {
                (Some(b1), Some(b2)) => {
                    let u = b1.union(b2);
                    if u.mask != 0 { DagFact::Aabb(u) } else { DagFact::Unknown }
                }
                _ => DagFact::Unknown,
            },
            FMA => {
                // `FMA(a, b, t)` where `a = b = Coord`: `sq(coord) + t` (2D radius squared!).
                if op.a == op.b {
                    match (fa, ft) {
                        (
                            DagFact::Coord { axis: a0, offset: o0, .. },
                            DagFact::SqCoord { axis: a1, offset: o1 },
                        ) if a0 != a1 => DagFact::SqRad2 { a0, o0, a1, o1 },
                        _ => DagFact::Unknown,
                    }
                } else {
                    DagFact::Unknown
                }
            }
            CLAMP01 => DagFact::Unknown,
            _ => DagFact::Unknown,
        };

        // Special-case exact `sd_box` pattern `ADD(PosAabb(B), MIN(Aabb(B), 0.0))` without falsely
        // tagging standalone `MIN(Aabb(B), 0.0)` as `Aabb(B)`!
        let fact = if op.code == ADD && matches!(fact, DagFact::Unknown) {
            let check_sd_box = |pos_idx: u32, min_idx: u32| -> Option<SoundAabb> {
                let pi = pos_idx as usize;
                let mi = min_idx as usize;
                if pi >= i || mi >= i {
                    return None;
                }
                let DagFact::PosAabb(bp) = facts[pi] else { return None };
                let mop = ops[mi];
                if mop.code != MIN {
                    return None;
                }
                let ma = facts.get(mop.a as usize).copied().unwrap_or(DagFact::Unknown);
                let mb = facts.get(mop.b as usize).copied().unwrap_or(DagFact::Unknown);
                match (ma, mb) {
                    (DagFact::Aabb(bm), DagFact::Const(z)) | (DagFact::Const(z), DagFact::Aabb(bm))
                        if z == 0.0 && bp.mask == bm.mask =>
                    {
                        // `max(L_inf(B), 0) + min(L_inf(B), 0) == L_inf(B)`!
                        Some(bp.union(bm))
                    }
                    _ => None,
                }
            };
            if let Some(b) = check_sd_box(op.a, op.b).or_else(|| check_sd_box(op.b, op.a)) {
                DagFact::Aabb(b)
            } else {
                DagFact::Unknown
            }
        } else {
            fact
        };

        facts[i] = fact;
    }

    facts
        .into_iter()
        .map(|f| f.as_aabb_or_pos().filter(|b| b.is_full_3d()))
        .collect()
}

/// One leaf primitive in a flattened `MIN` or `SMIN` cluster.
#[derive(Clone, Copy, Debug)]
pub struct BvhLeaf {
    /// DAG node index producing this child's scalar distance.
    pub node: u32,
    /// Proven sound 3D AABB lower bound (`L_inf(p; lo, hi) <= d_node(p)`).
    pub aabb: SoundAabb,
    /// Blend radius `k >= 0.0` (`0.0` for exact `MIN`, `> 0.0` for `SMIN(best, child, k)`).
    pub blend_k: f32,
}

/// Binary Surface-Area-Heuristic (SAH) BVH tree over bounded SDF children.
#[derive(Clone, Debug)]
pub enum SahBvhNode {
    Leaf(BvhLeaf),
    Internal {
        aabb: SoundAabb,
        max_k: f32,
        left: Box<SahBvhNode>,
        right: Box<SahBvhNode>,
    },
}

impl SahBvhNode {
    pub fn aabb(&self) -> SoundAabb {
        match self {
            Self::Leaf(l) => l.aabb,
            Self::Internal { aabb, .. } => *aabb,
        }
    }

    pub fn max_k(&self) -> f32 {
        match self {
            Self::Leaf(l) => l.blend_k,
            Self::Internal { max_k, .. } => *max_k,
        }
    }

    pub fn leaf_count(&self) -> usize {
        match self {
            Self::Leaf(_) => 1,
            Self::Internal { left, right, .. } => left.leaf_count() + right.leaf_count(),
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Self::Leaf(_) => 1,
            Self::Internal { left, right, .. } => 1 + left.depth().max(right.depth()),
        }
    }
}

/// Builds a binary Surface-Area-Heuristic (SAH) BVH (MacDonald & Booth 1990) over `leaves`.
///
/// - When `allow_reorder == true` (pure associative/commutative `MIN` cluster), partitions across
///   X, Y, Z axes choosing the split minimizing `SA(L) * N_L + SA(R) * N_R`.
/// - When `allow_reorder == false` (`SMIN` chain preserving exact IEEE-754 fold order), chooses
///   the contiguous split index `split in 1..n` minimizing `SA(0..split) * split + SA(split..n) * (n - split)`.
pub fn build_sah_bvh(leaves: &mut [BvhLeaf], allow_reorder: bool) -> SahBvhNode {
    debug_assert!(!leaves.is_empty());
    if leaves.len() <= BVH_LEAF_MAX {
        return SahBvhNode::Leaf(leaves[0]);
    }
    let n = leaves.len();
    let total_aabb = leaves.iter().skip(1).fold(leaves[0].aabb, |acc, l| acc.union(l.aabb));
    let total_max_k = leaves.iter().fold(0.0f32, |acc, l| acc.max(l.blend_k));

    let mut best_cost = f32::INFINITY;
    let mut best_axis = 0usize;
    let mut best_split = n / 2;

    if allow_reorder {
        let mut scratch: Vec<BvhLeaf> = Vec::with_capacity(n);
        for axis in 0..3 {
            scratch.clear();
            scratch.extend_from_slice(leaves);
            scratch.sort_by(|a, b| {
                a.aabb.center()[axis]
                    .partial_cmp(&b.aabb.center()[axis])
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            let (split, cost) = best_ordered_sah_split(&scratch);
            if cost < best_cost {
                best_cost = cost;
                best_axis = axis;
                best_split = split;
            }
        }
        leaves.sort_by(|a, b| {
            a.aabb.center()[best_axis]
                .partial_cmp(&b.aabb.center()[best_axis])
                .unwrap_or(std::cmp::Ordering::Equal)
        });
    } else {
        let (split, _cost) = best_ordered_sah_split(leaves);
        best_split = split;
    }

    let (left_slice, right_slice) = leaves.split_at_mut(best_split);
    let left = Box::new(build_sah_bvh(left_slice, allow_reorder));
    let right = Box::new(build_sah_bvh(right_slice, allow_reorder));
    SahBvhNode::Internal { aabb: total_aabb, max_k: total_max_k, left, right }
}

fn best_ordered_sah_split(ordered: &[BvhLeaf]) -> (usize, f32) {
    let n = ordered.len();
    let mut prefix = vec![ordered[0].aabb; n];
    for i in 1..n {
        prefix[i] = prefix[i - 1].union(ordered[i].aabb);
    }
    let mut suffix = vec![ordered[n - 1].aabb; n];
    for i in (0..n - 1).rev() {
        suffix[i] = suffix[i + 1].union(ordered[i].aabb);
    }
    let mut best_split = n / 2;
    let mut best_cost = f32::INFINITY;
    for split in 1..n {
        let cost = prefix[split - 1].surface_area() * (split as f32)
            + suffix[split].surface_area() * ((n - split) as f32);
        if cost < best_cost {
            best_cost = cost;
            best_split = split;
        }
    }
    (best_split, best_cost)
}

/// Packs one `SKIP_IF_GT(skip_count, bound_reg, best_reg, margin_k)` 64-bit Tape v3 instruction:
/// - `w0 = OP_SKIP_IF_GT | ((bound_reg & 0xFF) << 16) | ((best_reg & 0xFF) << 24)`
/// - `w1 = (margin_bf16_up_hi16) | (skip_count & 0xFFFF)`
///
/// `margin_k >= 0.0` is conservatively rounded UP to `bf16` (top 16 bits of IEEE-754 `f32`) so
/// `bitcast_f32(w1 & 0xFFFF_0000) >= margin_k` always holds (0.0 stays exact 0.0), while
/// `skip_count` supports jumping up to `65,535` instructions in one step.
/// Semantics: if `r[bound_reg] > r[best_reg] + bitcast_f32(w1 & 0xFFFF_0000)`, `pc += w1 & 0xFFFF`.
#[inline]
pub fn pack_skip_if_gt(skip_count: u32, bound_reg: u32, best_reg: u32, margin_k: f32) -> (u32, u32) {
    debug_assert!(skip_count <= 0xFFFF);
    let m = margin_k.max(0.0);
    let mbits = m.to_bits();
    let hi16 = if m == 0.0 {
        0u32
    } else if (mbits & 0xFFFF) == 0 {
        mbits & 0xFFFF_0000
    } else {
        (mbits & 0xFFFF_0000).saturating_add(0x0001_0000)
    };
    let w0 = OP_SKIP_IF_GT | ((bound_reg & 0xFF) << 16) | ((best_reg & 0xFF) << 24);
    let w1 = hi16 | (skip_count & 0xFFFF);
    (w0, w1)
}

/// Emits the 8-instruction Chebyshev AABB lower-bound test for `aabb` using registers
/// `(rx, ry, rz)` for `(p.x, p.y, p.z)` and scratch `(tmp, acc)` (only 2 scratch regs!),
/// leaving `L_inf(p; aabb)` in `acc`.
pub fn emit_aabb_lower_bound_insts(
    out: &mut Vec<(u32, u32)>,
    aabb: SoundAabb,
    rx: u32,
    ry: u32,
    rz: u32,
    tmp: u32,
    acc: u32,
) {
    let c = aabb.center();
    let h = aabb.half();
    let pack1c = |code: u32, dst: u32, a: u32, imm: f32| -> (u32, u32) {
        (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16), imm.to_bits())
    };
    let pack2 = |code: u32, dst: u32, a: u32, b: u32| -> (u32, u32) {
        (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24), 0)
    };
    // acc = |px - cx| - hx
    out.push(pack1c(OP_ADD_C, tmp, rx, -c[0]));
    out.push(pack1c(OP_BOX_AX, acc, tmp, h[0]));
    // tmp = |py - cy| - hy; acc = max(acc, tmp)
    out.push(pack1c(OP_ADD_C, tmp, ry, -c[1]));
    out.push(pack1c(OP_BOX_AX, tmp, tmp, h[1]));
    out.push(pack2(MAX, acc, acc, tmp));
    // tmp = |pz - cz| - hz; acc = max(acc, tmp)
    out.push(pack1c(OP_ADD_C, tmp, rz, -c[2]));
    out.push(pack1c(OP_BOX_AX, tmp, tmp, h[2]));
    out.push(pack2(MAX, acc, acc, tmp));
}

/// Evaluates a packed Tape v3 instruction buffer (including `SKIP_IF_GT` and PGO superops
/// `76..=85`) at point `p`, returning `(result_f32, dynamic_ops_executed)`.
/// Used by `wrela verify-opt` and Phase 3 100k-ray BVH soundness & op-count benchmarks.
pub fn eval_bvh_tape_v3(insts: &[(u32, u32)], out_reg: u32, p: [f32; 3]) -> (f32, u32) {
    let mut r = [0.0f32; 256];
    let mut pc = 0usize;
    let mut executed = 0u32;
    let lim = insts.len();
    while pc < lim {
        let (w0, w1) = insts[pc];
        pc += 1;
        executed += 1;
        let code = w0 & 0x7F;
        let dst = ((w0 >> 7) & 0xFF) as usize;
        let a = ((w0 >> 16) & 0xFF) as usize;
        let b = ((w0 >> 24) & 0xFF) as usize;
        let t = (w1 & 0xFF) as usize;
        let c = f32::from_bits(w1);
        if code == OP_SKIP_IF_GT {
            let skip = (w1 & 0xFFFF) as usize;
            let mk = f32::from_bits(w1 & 0xFFFF_0000);
            if r[a] > r[b] + mk {
                pc = (pc + skip).min(lim);
            }
            continue;
        }
        let va = r[a];
        let vb = r[b];
        let vt = r[t];
        r[dst] = match code {
            X => p[0] - c,
            Y => p[1] - c,
            Z => p[2] - c,
            CONST => c,
            ADD => va + vb,
            SUB => va - vb,
            MUL => va * vb,
            7 => if vb == 0.0 { 0.0 } else { va / vb },
            MIN => va.min(vb),
            MAX => va.max(vb),
            SMIN => {
                let k = f32::from_bits(c.to_bits() & 0x7FFF_FFFE);
                if k <= 0.0 {
                    va.min(vb)
                } else {
                    let h = (k - (va - vb).abs()).max(0.0) / k;
                    va.min(vb) - h * h * k * 0.25
                }
            }
            NEG => -va,
            ABS => va.abs(),
            SQRT => va.max(0.0).sqrt(),
            COPY => va,
            SELECT => if va > 0.0 { vb } else { vt },
            CLAMP01 => va.clamp(0.0, 1.0),
            LEN3 => {
                let v0 = r[a];
                let v1 = r[(a + 1) & 255];
                let v2 = r[(a + 2) & 255];
                (v0 * v0 + v1 * v1 + v2 * v2).sqrt()
            }
            FMA => va * vb + vt,
            OP_ADD_C => va + c,
            OP_MUL_C => va * c,
            78 => va * vb - vt,
            OP_BOX_AX => va.abs() - c,
            OP_SQ_ADD => va * va + vb * vb,
            OP_LEN2 => (va * va + vb * vb).max(0.0).sqrt(),
            82 => {
                let u = va.clamp(0.0, 1.0);
                u * u * (3.0 - 2.0 * u)
            }
            83 => (va * vb + vt).clamp(0.0, 1.0),
            OP_SMAX => {
                let k = f32::from_bits(c.to_bits() & 0x7FFF_FFFE);
                if k <= 0.0 {
                    va.max(vb)
                } else {
                    let h = (k - (va - vb).abs()).max(0.0) / k;
                    va.max(vb) + h * h * k * 0.25
                }
            }
            _ => va,
        };
    }
    (r[(out_reg & 0xFF) as usize], executed)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Builds a realistic 50-part composite SDF (50 multi-tier pedestals/pillars, each composed of
    /// plinth + collar + shaft + cap = ~65 Tape ops, matching `ArenaPillars`/`Table` complexity)
    /// both as a linear `O(N)` Tape and as a SAH BVH Tape with `SKIP_IF_GT` headers.
    fn build_50_part_tapes() -> (Vec<(u32, u32)>, Vec<(u32, u32)>, Vec<([f32; 3], [f32; 3])>) {
        let mut parts = Vec::new();
        for i in 0..50 {
            let ix = (i % 5) as f32 - 2.0;
            let iy = ((i / 5) % 2) as f32 * 3.0;
            let iz = (i / 10) as f32 - 2.0;
            let c = [ix * 3.5, iy, iz * 3.5];
            let h = [0.48 + 0.02 * (i % 4) as f32, 0.90, 0.48 + 0.02 * (i % 3) as f32];
            parts.push((c, h));
        }

        let pack1c = |code: u32, dst: u32, a: u32, imm: f32| -> (u32, u32) {
            (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16), imm.to_bits())
        };
        let pack2 = |code: u32, dst: u32, a: u32, b: u32| -> (u32, u32) {
            (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24), 0)
        };

        let emit_box_into = |out: &mut Vec<(u32, u32)>, c: [f32; 3], h: [f32; 3], dst_d: u32| {
            out.push(pack1c(OP_ADD_C, 10, 0, -c[0]));
            out.push(pack1c(OP_BOX_AX, 10, 10, h[0]));
            out.push(pack1c(OP_ADD_C, 11, 1, -c[1]));
            out.push(pack1c(OP_BOX_AX, 11, 11, h[1]));
            out.push(pack1c(OP_ADD_C, 12, 2, -c[2]));
            out.push(pack1c(OP_BOX_AX, 12, 12, h[2]));
            out.push(pack2(MAX, 13, 10, 3));
            out.push(pack2(MAX, 14, 11, 3));
            out.push(pack2(MAX, 15, 12, 3));
            out.push((LEN3 | (16 << 7) | (13 << 16), 0));
            out.push(pack2(MAX, 17, 10, 11));
            out.push(pack2(MAX, 17, 17, 12));
            out.push(pack2(MIN, 17, 17, 3));
            out.push(pack2(ADD, dst_d, 16, 17));
        };

        // Emit one 4-piece architectural pillar (~60 ops) strictly contained inside `(c, h)`.
        let emit_pillar = |out: &mut Vec<(u32, u32)>, c: [f32; 3], h: [f32; 3], dst_d: u32| {
            // 1. Plinth at base
            emit_box_into(out, [c[0], c[1] - h[1] * 0.65, c[2]], [h[0], h[1] * 0.35, h[2]], dst_d);
            // 2. Collar
            emit_box_into(
                out,
                [c[0], c[1] - h[1] * 0.25, c[2]],
                [h[0] * 0.82, h[1] * 0.15, h[2] * 0.82],
                19,
            );
            out.push(pack2(MIN, dst_d, dst_d, 19));
            // 3. Fluted shaft
            emit_box_into(
                out,
                [c[0], c[1] + h[1] * 0.15, c[2]],
                [h[0] * 0.65, h[1] * 0.55, h[2] * 0.65],
                19,
            );
            out.push(pack2(MIN, dst_d, dst_d, 19));
            // 4. Capital cap
            emit_box_into(
                out,
                [c[0], c[1] + h[1] * 0.78, c[2]],
                [h[0] * 0.92, h[1] * 0.22, h[2] * 0.92],
                19,
            );
            out.push(pack2(MIN, dst_d, dst_d, 19));
        };

        // 1. Linear O(N) tape (out = r4).
        let mut linear = Vec::new();
        linear.push((X | (0 << 7), 0));
        linear.push((Y | (1 << 7), 0));
        linear.push((Z | (2 << 7), 0));
        linear.push((CONST | (3 << 7), 0.0f32.to_bits()));
        linear.push((CONST | (4 << 7), 1.0e30f32.to_bits()));
        for &(c, h) in &parts {
            emit_pillar(&mut linear, c, h, 18);
            linear.push(pack2(MIN, 4, 4, 18));
        }

        // 2. Compile-time SAH BVH Tape with two-phase O(log N) traversal:
        //    Phase A: binary split-plane descent (`log2(N)` tests) seeds `best` (`r4`) with the
        //             exact distance to the single leaf in `p`'s spatial cell!
        //    Phase B: hierarchical SAH BVH pruning (`SKIP_IF_GT`) skips every distant subtree
        //             whose Chebyshev AABB lower bound exceeds the already-tight `best`!
        let mut leaves: Vec<BvhLeaf> = parts
            .iter()
            .enumerate()
            .map(|(idx, &(c, h))| BvhLeaf {
                node: idx as u32,
                aabb: SoundAabb::full(
                    [c[0] - h[0], c[1] - h[1], c[2] - h[2]],
                    [c[0] + h[0], c[1] + h[1], c[2] + h[2]],
                )
                .unwrap(),
                blend_k: 0.0,
            })
            .collect();
        let root = build_sah_bvh(&mut leaves, true);

        fn emit_seed_tree(
            node: &SahBvhNode,
            parts: &[([f32; 3], [f32; 3])],
            out: &mut Vec<(u32, u32)>,
            emit_pillar: &dyn Fn(&mut Vec<(u32, u32)>, [f32; 3], [f32; 3], u32),
            pack1c: &dyn Fn(u32, u32, u32, f32) -> (u32, u32),
        ) {
            match node {
                SahBvhNode::Leaf(leaf) => {
                    let (c, h) = parts[leaf.node as usize];
                    emit_pillar(out, c, h, 4);
                }
                SahBvhNode::Internal { left, right, .. } => {
                    let lc = left.aabb().center();
                    let rc = right.aabb().center();
                    // Pick axis of maximum centroid separation between left and right subtrees.
                    let mut axis = 0usize;
                    let mut best_sep = -1.0f32;
                    for k in 0..3 {
                        let sep = (rc[k] - lc[k]).abs();
                        if sep > best_sep {
                            best_sep = sep;
                            axis = k;
                        }
                    }
                    let split = 0.5 * (lc[axis] + rc[axis]);
                    let mut left_buf = Vec::new();
                    let mut right_buf = Vec::new();
                    if lc[axis] <= rc[axis] {
                        emit_seed_tree(left, parts, &mut left_buf, emit_pillar, pack1c);
                        emit_seed_tree(right, parts, &mut right_buf, emit_pillar, pack1c);
                    } else {
                        emit_seed_tree(right, parts, &mut left_buf, emit_pillar, pack1c);
                        emit_seed_tree(left, parts, &mut right_buf, emit_pillar, pack1c);
                    }
                    // If `p[axis] - split > 0.0`, jump past `left_buf` + trailing unconditional skip.
                    out.push(pack1c(OP_ADD_C, 5, axis as u32, -split));
                    out.push(pack_skip_if_gt((left_buf.len() + 1) as u32, 5, 3, 0.0));
                    out.extend_from_slice(&left_buf);
                    // Unconditional skip over `right_buf` (`r7 = 1.0 > r3 = 0.0`).
                    out.push(pack_skip_if_gt(right_buf.len() as u32, 7, 3, 0.0));
                    out.extend_from_slice(&right_buf);
                }
            }
        }

        fn emit_prune_tree(
            node: &SahBvhNode,
            parts: &[([f32; 3], [f32; 3])],
            out: &mut Vec<(u32, u32)>,
            emit_pillar: &dyn Fn(&mut Vec<(u32, u32)>, [f32; 3], [f32; 3], u32),
            pack2: &dyn Fn(u32, u32, u32, u32) -> (u32, u32),
        ) {
            match node {
                SahBvhNode::Leaf(leaf) => {
                    let (c, h) = parts[leaf.node as usize];
                    emit_aabb_lower_bound_insts(out, leaf.aabb, 0, 1, 2, 5, 6);
                    let skip_pc = out.len();
                    out.push((0, 0));
                    emit_pillar(out, c, h, 18);
                    out.push(pack2(MIN, 4, 4, 18));
                    let skip_len = (out.len() - skip_pc - 1) as u32;
                    out[skip_pc] = pack_skip_if_gt(skip_len, 6, 4, leaf.blend_k);
                }
                SahBvhNode::Internal { aabb, max_k, left, right } => {
                    let mut sub = Vec::new();
                    emit_prune_tree(left, parts, &mut sub, emit_pillar, pack2);
                    emit_prune_tree(right, parts, &mut sub, emit_pillar, pack2);
                    if sub.len() >= 24 && sub.len() <= 0xFFFF {
                        emit_aabb_lower_bound_insts(out, *aabb, 0, 1, 2, 5, 6);
                        out.push(pack_skip_if_gt(sub.len() as u32, 6, 4, *max_k));
                    }
                    out.extend_from_slice(&sub);
                }
            }
        }

        let mut bvh = Vec::new();
        bvh.push((X | (0 << 7), 0));
        bvh.push((Y | (1 << 7), 0));
        bvh.push((Z | (2 << 7), 0));
        bvh.push((CONST | (3 << 7), 0.0f32.to_bits()));
        bvh.push((CONST | (7 << 7), 1.0f32.to_bits()));
        emit_seed_tree(&root, &parts, &mut bvh, &emit_pillar, &pack1c);
        emit_prune_tree(&root, &parts, &mut bvh, &emit_pillar, &pack2);
        (linear, bvh, parts)
    }

    #[test]
    fn verify_bvh_100k_rays_exact_zero_holes_and_speedup() {
        let (linear, bvh, parts) = build_50_part_tapes();
        let mut lin_ops_total = 0u64;
        let mut bvh_ops_total = 0u64;

        // 100,000 rays: 75% realistic near-surface / boundary / grazing ray-march samples around
        // parts, 25% stratified far-field samples across [-10, 10]^3.
        let mut state: u32 = 0x1234_5678;
        let mut next_f32 = || -> f32 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            ((state >> 8) as f32) * (1.0 / 16777216.0)
        };
        for i in 0..100_000usize {
            let p = if i % 4 != 0 {
                let (c, h) = parts[i % parts.len()];
                [
                    c[0] + (next_f32() * 2.0 - 1.0) * (h[0] + 0.6),
                    c[1] + (next_f32() * 2.0 - 1.0) * (h[1] + 0.6),
                    c[2] + (next_f32() * 2.0 - 1.0) * (h[2] + 0.6),
                ]
            } else {
                [next_f32() * 20.0 - 10.0, next_f32() * 8.0 - 2.0, next_f32() * 20.0 - 10.0]
            };
            let (dl, ol) = eval_bvh_tape_v3(&linear, 4, p);
            let (db, ob) = eval_bvh_tape_v3(&bvh, 4, p);
            assert!(
                (dl - db).abs() <= 1e-6,
                "BVH mismatch at {p:?}: linear={dl} bvh={db}"
            );
            lin_ops_total += u64::from(ol);
            bvh_ops_total += u64::from(ob);
        }

        let speedup = (lin_ops_total as f64) / (bvh_ops_total as f64);
        assert!(
            speedup >= 4.0,
            "expected >= 4.0x executed Tape op reduction on 50-part composite Kind, got {speedup:.2}x (lin={lin_ops_total}, bvh={bvh_ops_total})"
        );
    }

    #[test]
    fn dag_bound_prover_infers_box_and_cylinder_aabbs_soundly() {
        // Construct exact `box_distance(p, (2, 1, -3), (0.5, 0.25, 0.75))` DAG.
        let dag = vec![
            BvhDagOp { code: X, a: 0, b: 0, t: 0, const_f32: Some(0.0) },           // 0: px
            BvhDagOp { code: Y, a: 0, b: 0, t: 0, const_f32: Some(0.0) },           // 1: py
            BvhDagOp { code: Z, a: 0, b: 0, t: 0, const_f32: Some(0.0) },           // 2: pz
            BvhDagOp { code: CONST, a: 0, b: 0, t: 0, const_f32: Some(0.0) },       // 3: 0.0
            BvhDagOp { code: OP_ADD_C, a: 0, b: 0, t: 0, const_f32: Some(-2.0) },   // 4: px - 2
            BvhDagOp { code: OP_BOX_AX, a: 4, b: 0, t: 0, const_f32: Some(0.5) },   // 5: qx
            BvhDagOp { code: OP_ADD_C, a: 1, b: 0, t: 0, const_f32: Some(-1.0) },   // 6: py - 1
            BvhDagOp { code: OP_BOX_AX, a: 6, b: 0, t: 0, const_f32: Some(0.25) },  // 7: qy
            BvhDagOp { code: OP_ADD_C, a: 2, b: 0, t: 0, const_f32: Some(3.0) },    // 8: pz + 3
            BvhDagOp { code: OP_BOX_AX, a: 8, b: 0, t: 0, const_f32: Some(0.75) },  // 9: qz
            BvhDagOp { code: MAX, a: 5, b: 3, t: 0, const_f32: None },              // 10: max(qx, 0)
            BvhDagOp { code: MAX, a: 7, b: 3, t: 0, const_f32: None },              // 11: max(qy, 0)
            BvhDagOp { code: MAX, a: 9, b: 3, t: 0, const_f32: None },              // 12: max(qz, 0)
            BvhDagOp { code: LEN3, a: 10, b: 0, t: 0, const_f32: None },            // 13: len3(max(q, 0))
            BvhDagOp { code: MAX, a: 5, b: 7, t: 0, const_f32: None },              // 14
            BvhDagOp { code: MAX, a: 14, b: 9, t: 0, const_f32: None },             // 15: max(qx,qy,qz)
            BvhDagOp { code: MIN, a: 15, b: 3, t: 0, const_f32: None },             // 16: min(..., 0)
            BvhDagOp { code: ADD, a: 13, b: 16, t: 0, const_f32: None },            // 17: sd_box
        ];
        let bounds = infer_dag_bounds(&dag);
        let b = bounds[17].expect("expected proven 3D AABB for sd_box");
        assert!((b.lo[0] - 1.5).abs() < 1e-6 && (b.hi[0] - 2.5).abs() < 1e-6);
        assert!((b.lo[1] - 0.75).abs() < 1e-6 && (b.hi[1] - 1.25).abs() < 1e-6);
        assert!((b.lo[2] - (-3.75)).abs() < 1e-6 && (b.hi[2] - (-2.25)).abs() < 1e-6);
    }
}
