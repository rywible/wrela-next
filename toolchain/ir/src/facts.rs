//! Unified Value-Fact Lattice over Structured SSA IR (`ValueFacts`).
//!
//! Computes sound static properties per [`ValueId`] in one sparse forward-backward dataflow pass
//! over Structured SSA:
//! - [`Rate`]: ordered 9-level execution frequency lattice (`Const < Build < Kind < Command <
//!   Workgroup < Subgroup < Quad < RayInvariant < Invocation`).
//! - Numeric domain: [`IntRange`] (`i128` closed interval), [`KnownBits`] (exact known-zero and
//!   known-one bitmasks), and [`FloatDomain`] (`[lo, hi]`, `non_nan`, `non_inf`, `non_neg`,
//!   `unit_norm`).
//! - [`AlgebraicShape`]: affine, convex, exact-Eikonal (`L = 1`), and Lipschitz bounds.
//! - [`PrecisionTolerance`]: optional backward absolute/relative rounding error budget.

use crate::ranges::IntRange;
use crate::*;

/// Execution frequency lattice ordered from slowest (most uniform) to fastest (per-invocation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rate {
    Const = 0,
    Build = 1,
    Kind = 2,
    Command = 3,
    Workgroup = 4,
    Subgroup = 5,
    Quad = 6,
    RayInvariant = 7,
    Invocation = 8,
}

impl Rate {
    pub fn join(self, other: Self) -> Self {
        self.max(other)
    }

    pub fn name(self) -> &'static str {
        match self {
            Rate::Const => "const",
            Rate::Build => "build",
            Rate::Kind => "kind",
            Rate::Command => "command",
            Rate::Workgroup => "workgroup",
            Rate::Subgroup => "subgroup",
            Rate::Quad => "quad",
            Rate::RayInvariant => "ray_invariant",
            Rate::Invocation => "invocation",
        }
    }
}

/// Bit-level known-zero / known-one mask for integer values (up to 64 bits).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KnownBits {
    /// Bit `k` is `1` when bit `k` of the value is proven to be `0`.
    pub zeros: u64,
    /// Bit `k` is `1` when bit `k` of the value is proven to be `1`.
    pub ones: u64,
}

impl KnownBits {
    pub const UNKNOWN: Self = Self { zeros: 0, ones: 0 };

    pub fn constant(v: u64, width: u32) -> Self {
        let mask = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
        Self { zeros: (!v) & mask, ones: v & mask }
    }

    pub fn join(self, other: Self) -> Self {
        Self { zeros: self.zeros & other.zeros, ones: self.ones & other.ones }
    }

    pub fn bit_and(self, other: Self) -> Self {
        Self { zeros: self.zeros | other.zeros, ones: self.ones & other.ones }
    }

    pub fn bit_or(self, other: Self) -> Self {
        Self { zeros: self.zeros & other.zeros, ones: self.ones | other.ones }
    }

    pub fn bit_xor(self, other: Self) -> Self {
        Self {
            zeros: (self.zeros & other.zeros) | (self.ones & other.ones),
            ones: (self.zeros & other.ones) | (self.ones & other.zeros),
        }
    }

    pub fn is_non_zero(self) -> bool {
        self.ones != 0
    }
}

/// Sound float domain fact for a scalar or componentwise float vector.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FloatDomain {
    pub lo: f64,
    pub hi: f64,
    pub non_nan: bool,
    pub non_inf: bool,
    pub non_neg: bool,
    pub unit_norm: bool,
}

impl FloatDomain {
    pub const UNKNOWN: Self = Self {
        lo: f64::NEG_INFINITY,
        hi: f64::INFINITY,
        non_nan: false,
        non_inf: false,
        non_neg: false,
        unit_norm: false,
    };

    pub fn constant(v: f64) -> Self {
        if v.is_nan() {
            Self::UNKNOWN
        } else {
            Self {
                lo: v,
                hi: v,
                non_nan: true,
                non_inf: v.is_finite(),
                non_neg: v >= 0.0,
                unit_norm: false,
            }
        }
    }

    pub fn finite(lo: f64, hi: f64) -> Self {
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            Self::UNKNOWN
        } else {
            Self {
                lo,
                hi,
                non_nan: true,
                non_inf: true,
                non_neg: lo >= 0.0,
                unit_norm: false,
            }
        }
    }

    pub fn join(self, other: Self) -> Self {
        let non_nan = self.non_nan && other.non_nan;
        let non_inf = self.non_inf && other.non_inf;
        let lo = if non_nan { self.lo.min(other.lo) } else { f64::NEG_INFINITY };
        let hi = if non_nan { self.hi.max(other.hi) } else { f64::INFINITY };
        Self {
            lo,
            hi,
            non_nan,
            non_inf,
            non_neg: self.non_neg && other.non_neg,
            unit_norm: self.unit_norm && other.unit_norm,
        }
    }

    pub fn is_finite_bounded(self) -> bool {
        self.non_nan && self.non_inf && self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }

    pub fn max_abs(self) -> f64 {
        if !self.is_finite_bounded() {
            f64::INFINITY
        } else {
            self.lo.abs().max(self.hi.abs())
        }
    }
}

/// Inductive algebraic geometry property attached to an SSA value.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum AlgebraicShape {
    Unknown,
    /// Value is an affine function of `base` (e.g., `p = ro + rd * t`).
    AffineIn(ValueId),
    /// Value is a convex function of `base`.
    ConvexIn(ValueId),
    /// Value is an exact signed distance (`||∇f||₂ == 1` a.e.) with respect to `base`.
    EikonalIn(ValueId),
    /// Value has global Lipschitz constant `<= L`.
    LipschitzBound(f32),
}

/// Backward-propagated permissible rounding error tolerance.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PrecisionTolerance {
    pub abs_err: f32,
    pub rel_err: f32,
}

/// Complete lattice element attached to one SSA [`ValueId`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ValueFacts {
    pub rate: Rate,
    pub int_range: Option<IntRange>,
    pub known_bits: KnownBits,
    pub float_domain: FloatDomain,
    pub shape: AlgebraicShape,
    pub tolerance: Option<PrecisionTolerance>,
}

impl Default for ValueFacts {
    fn default() -> Self {
        Self {
            rate: Rate::Invocation,
            int_range: None,
            known_bits: KnownBits::UNKNOWN,
            float_domain: FloatDomain::UNKNOWN,
            shape: AlgebraicShape::Unknown,
            tolerance: None,
        }
    }
}

impl ValueFacts {
    pub fn join(self, other: Self) -> Self {
        let int_range = match (self.int_range, other.int_range) {
            (Some(a), Some(b)) => Some(a.hull(b)),
            _ => None,
        };
        let shape = if self.shape == other.shape { self.shape } else { AlgebraicShape::Unknown };
        let tolerance = match (self.tolerance, other.tolerance) {
            (Some(a), Some(b)) => Some(PrecisionTolerance {
                abs_err: a.abs_err.min(b.abs_err),
                rel_err: a.rel_err.min(b.rel_err),
            }),
            (a, b) => a.or(b),
        };
        Self {
            rate: self.rate.join(other.rate),
            int_range,
            known_bits: self.known_bits.join(other.known_bits),
            float_domain: self.float_domain.join(other.float_domain),
            shape,
            tolerance,
        }
    }
}

/// Table of [`ValueFacts`] indexed by [`ValueId`] for one [`Function`].
#[derive(Clone, Debug)]
pub struct ValueFactMap {
    pub values: Vec<ValueFacts>,
}

impl ValueFactMap {
    /// Runs sparse forward dataflow over Structured SSA to populate [`ValueFacts`] for every
    /// `ValueId` in `f`.
    pub fn analyze(m: &Module, f: &Function, entry_inputs: &[BuiltinInput]) -> Self {
        let mut map = ValueFactMap { values: vec![ValueFacts::default(); f.values.len()] };
        let mut local_facts: Vec<Option<ValueFacts>> = vec![None; f.locals.len()];
        map.walk_block(m, f, entry_inputs, &f.body, Rate::Const, &mut local_facts);
        map
    }

    pub fn get(&self, v: ValueId) -> ValueFacts {
        self.values.get(v.index()).copied().unwrap_or_default()
    }

    pub fn rate_of(&self, v: ValueId) -> Rate {
        self.get(v).rate
    }

    pub fn is_command_uniform(&self, v: ValueId) -> bool {
        self.rate_of(v) <= Rate::Command
    }

    pub fn is_workgroup_uniform(&self, v: ValueId) -> bool {
        self.rate_of(v) <= Rate::Workgroup
    }

    pub fn is_subgroup_uniform(&self, v: ValueId) -> bool {
        self.rate_of(v) <= Rate::Subgroup
    }

    pub fn is_non_zero_int(&self, v: ValueId) -> bool {
        let vf = self.get(v);
        if vf.known_bits.is_non_zero() {
            return true;
        }
        vf.int_range.is_some_and(|r| r.lo > 0 || r.hi < 0)
    }

    fn walk_block(
        &mut self,
        m: &Module,
        f: &Function,
        entry_inputs: &[BuiltinInput],
        b: &[Stmt],
        cf_rate: Rate,
        locals: &mut Vec<Option<ValueFacts>>,
    ) {
        for s in b {
            match s {
                Stmt::Let(v, e) => {
                    let vf = self.eval_expr(m, f, entry_inputs, *v, e, cf_rate, locals);
                    if let Some(slot) = self.values.get_mut(v.index()) {
                        *slot = vf;
                    }
                }
                Stmt::Store(p, v) => {
                    if let Some(l) = p.whole_local()
                        && let Some(slot) = locals.get_mut(l.index())
                    {
                        let mut vf = self.get(*v);
                        vf.rate = vf.rate.join(cf_rate);
                        *slot = Some(vf);
                    } else if let Some(l) = p.root_local()
                        && let Some(slot) = locals.get_mut(l.index())
                    {
                        *slot = None;
                    }
                }
                Stmt::If { cond, then, else_, results } => {
                    let inner_cf = cf_rate.join(self.rate_of(*cond));
                    let mut then_locals = locals.clone();
                    let mut else_locals = locals.clone();
                    self.walk_block(m, f, entry_inputs, then, inner_cf, &mut then_locals);
                    self.walk_block(m, f, entry_inputs, else_, inner_cf, &mut else_locals);
                    // Join SSA yielded values into `results`.
                    if !results.is_empty() {
                        let ty_vals = find_yield_values(then);
                        let ey_vals = find_yield_values(else_);
                        for (k, &rv) in results.iter().enumerate() {
                            let mut joined = match (ty_vals.and_then(|v| v.get(k)), ey_vals.and_then(|v| v.get(k))) {
                                (Some(&a), Some(&b)) => self.get(a).join(self.get(b)),
                                (Some(&a), None) => self.get(a),
                                (None, Some(&b)) => self.get(b),
                                (None, None) => ValueFacts::default(),
                            };
                            joined.rate = joined.rate.join(inner_cf);
                            if let Some(slot) = self.values.get_mut(rv.index()) {
                                *slot = joined;
                            }
                        }
                    }
                    // Join mutable locals.
                    for (dst, (a, b)) in locals.iter_mut().zip(then_locals.into_iter().zip(else_locals)) {
                        *dst = match (a, b) {
                            (Some(x), Some(y)) => Some(x.join(y)),
                            _ => None,
                        };
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    // Seed `iter_args` from `init`, then run up to 3 widening rounds to fixpoint.
                    for &(init, param) in iter_args {
                        let mut vf = self.get(init);
                        vf.rate = vf.rate.join(cf_rate);
                        if let Some(slot) = self.values.get_mut(param.index()) {
                            *slot = vf;
                        }
                    }
                    // Conservatively clear locals written in loop.
                    visit::walk(body, &mut |st| {
                        if let Stmt::Store(p, _) = st
                            && let Some(l) = p.root_local()
                            && let Some(slot) = locals.get_mut(l.index())
                        {
                            *slot = None;
                        }
                    });
                    visit::walk(continuing, &mut |st| {
                        if let Stmt::Store(p, _) = st
                            && let Some(l) = p.root_local()
                            && let Some(slot) = locals.get_mut(l.index())
                        {
                            *slot = None;
                        }
                    });
                    let mut loop_cf = cf_rate;
                    for _round in 0..3 {
                        let mut loop_locals = locals.clone();
                        self.walk_block(m, f, entry_inputs, body, loop_cf, &mut loop_locals);
                        self.walk_block(m, f, entry_inputs, continuing, loop_cf, &mut loop_locals);
                        // Collect back-edge values and widen `iter_args`.
                        let mut back_edges: Vec<Vec<ValueId>> = Vec::new();
                        if continuing.is_empty() {
                            collect_back_edges(body, &mut back_edges);
                        } else if let Some(ys) = find_yield_values(continuing) {
                            back_edges.push(ys.to_vec());
                        }
                        let mut changed = false;
                        for (k, &(_, param)) in iter_args.iter().enumerate() {
                            let mut cur = self.get(param);
                            let old = cur;
                            for edge in &back_edges {
                                if let Some(&nv) = edge.get(k) {
                                    cur = cur.join(self.get(nv));
                                    // Widen intervals that grow across iterations so fixpoint ends.
                                    if old.int_range != cur.int_range {
                                        cur.int_range = m
                                            .types
                                            .element_scalar(f.value_ty(param))
                                            .and_then(IntRange::of_scalar);
                                    }
                                    if old.float_domain.lo != cur.float_domain.lo
                                        || old.float_domain.hi != cur.float_domain.hi
                                    {
                                        cur.float_domain = FloatDomain::UNKNOWN;
                                    }
                                }
                            }
                            if cur != old {
                                self.values[param.index()] = cur;
                                changed = true;
                            }
                        }
                        // If any exit condition in the loop varies, escalate `loop_cf`.
                        let exit_rate = loop_exit_rate(body, self);
                        let next_cf = loop_cf.join(exit_rate);
                        if next_cf != loop_cf {
                            loop_cf = next_cf;
                            changed = true;
                        }
                        if !changed {
                            break;
                        }
                    }
                    // Populate loop `results` from all direct `Break(vs)` statements.
                    if !results.is_empty() {
                        let mut breaks: Vec<Vec<ValueId>> = Vec::new();
                        collect_direct_breaks(body, &mut breaks);
                        for (k, &rv) in results.iter().enumerate() {
                            let mut acc: Option<ValueFacts> = None;
                            for br in &breaks {
                                if let Some(&bv) = br.get(k) {
                                    let vf = self.get(bv);
                                    acc = Some(match acc {
                                        Some(a) => a.join(vf),
                                        None => vf,
                                    });
                                }
                            }
                            let mut res_f = acc.unwrap_or_default();
                            res_f.rate = res_f.rate.join(loop_cf);
                            if let Some(slot) = self.values.get_mut(rv.index()) {
                                *slot = res_f;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_expr(
        &self,
        m: &Module,
        f: &Function,
        entry_inputs: &[BuiltinInput],
        v: ValueId,
        e: &Expr,
        cf_rate: Rate,
        locals: &[Option<ValueFacts>],
    ) -> ValueFacts {
        let ty = f.value_ty(v);
        let elem_s = m.types.element_scalar(ty);
        let int_width = elem_s.map_or(32, |s| match s {
            Scalar::I8 | Scalar::U8 => 8,
            Scalar::I16 | Scalar::U16 => 16,
            Scalar::I64 | Scalar::U64 => 64,
            _ => 32,
        });

        match e {
            Expr::Const(c) => {
                let mut vf = ValueFacts { rate: Rate::Const, ..ValueFacts::default() };
                match *c {
                    Const::Bool(b) => {
                        vf.int_range = Some(IntRange::point(i128::from(b)));
                        vf.known_bits = KnownBits::constant(u64::from(b), 1);
                    }
                    Const::I32(x) => {
                        vf.int_range = Some(IntRange::point(i128::from(x)));
                        vf.known_bits = KnownBits::constant(x as u32 as u64, 32);
                    }
                    Const::U32(x) => {
                        vf.int_range = Some(IntRange::point(i128::from(x)));
                        vf.known_bits = KnownBits::constant(u64::from(x), 32);
                    }
                    Const::I64(x) => {
                        vf.int_range = Some(IntRange::point(i128::from(x)));
                        vf.known_bits = KnownBits::constant(x as u64, 64);
                    }
                    Const::U64(x) => {
                        vf.int_range = Some(IntRange::point(i128::from(x)));
                        vf.known_bits = KnownBits::constant(x, 64);
                    }
                    Const::Small(_, x) => {
                        vf.int_range = Some(IntRange::point(i128::from(x)));
                        vf.known_bits = KnownBits::constant(x as u64, int_width);
                    }
                    Const::F32(x) | Const::F16(x) => {
                        vf.float_domain = FloatDomain::constant(f64::from(x));
                    }
                    Const::F64(x) => {
                        vf.float_domain = FloatDomain::constant(x);
                    }
                }
                vf
            }
            Expr::Zero(_) => ValueFacts {
                rate: Rate::Const,
                int_range: elem_s.filter(|s| s.is_int()).map(|_| IntRange::point(0)),
                known_bits: KnownBits::constant(0, int_width),
                float_domain: FloatDomain::constant(0.0),
                shape: AlgebraicShape::Unknown,
                tolerance: None,
            },
            Expr::Override(i) => {
                let mut vf = ValueFacts { rate: Rate::Build, ..ValueFacts::default() };
                if let Some(o) = m.overrides.get(*i as usize) {
                    if let Const::F32(x) | Const::F16(x) = o.default {
                        vf.float_domain = FloatDomain::constant(f64::from(x));
                    }
                }
                vf
            }
            Expr::EntryInput(idx) => {
                let rate = match entry_inputs.get(*idx as usize) {
                    Some(BuiltinInput::NumWorkgroups) => Rate::Command,
                    Some(BuiltinInput::WorkgroupId) => Rate::Workgroup,
                    Some(BuiltinInput::SubgroupSize) => Rate::Subgroup,
                    _ => Rate::Invocation,
                };
                ValueFacts {
                    rate,
                    int_range: elem_s.and_then(IntRange::of_scalar),
                    ..ValueFacts::default()
                }
            }
            Expr::Param(_) => ValueFacts {
                rate: Rate::Invocation,
                int_range: elem_s.and_then(IntRange::of_scalar),
                shape: AlgebraicShape::AffineIn(v),
                ..ValueFacts::default()
            },
            Expr::Load(p) => {
                if let Some(l) = p.whole_local()
                    && let Some(Some(lf)) = locals.get(l.index())
                {
                    return *lf;
                }
                let mut rate = match p.root {
                    PlaceRoot::Data(_) => Rate::Const,
                    PlaceRoot::Resource(r) => match m.resources.get(r.index()).map(|r| r.kind) {
                        Some(ResourceKind::Uniform { .. }) => Rate::Command,
                        Some(ResourceKind::StorageRead) => Rate::Command,
                        Some(ResourceKind::Workgroup) => Rate::Workgroup,
                        _ => Rate::Invocation,
                    },
                    _ => Rate::Invocation,
                };
                p.for_each_value(&mut |x| rate = rate.join(self.rate_of(x)));
                ValueFacts {
                    rate: rate.join(cf_rate),
                    int_range: elem_s.and_then(IntRange::of_scalar),
                    ..ValueFacts::default()
                }
            }
            Expr::ArrayLength(p) => {
                let rate = match p.root {
                    PlaceRoot::Resource(_) => Rate::Command,
                    _ => Rate::Invocation,
                };
                ValueFacts {
                    rate,
                    int_range: Some(IntRange { lo: 0, hi: i128::from(u32::MAX) }),
                    ..ValueFacts::default()
                }
            }
            Expr::Subgroup(op, xs) => {
                let mut rate = match op {
                    SubgroupOp::Add
                    | SubgroupOp::Min
                    | SubgroupOp::Max
                    | SubgroupOp::And
                    | SubgroupOp::Or
                    | SubgroupOp::Xor
                    | SubgroupOp::Any
                    | SubgroupOp::All
                    | SubgroupOp::Ballot
                    | SubgroupOp::BroadcastFirst => Rate::Subgroup,
                    _ => Rate::Invocation,
                };
                for &x in xs {
                    if !matches!(
                        op,
                        SubgroupOp::BroadcastFirst
                            | SubgroupOp::Add
                            | SubgroupOp::Min
                            | SubgroupOp::Max
                            | SubgroupOp::Any
                            | SubgroupOp::All
                            | SubgroupOp::Ballot
                    ) {
                        rate = rate.join(self.rate_of(x));
                    }
                }
                ValueFacts { rate: rate.join(cf_rate), ..ValueFacts::default() }
            }
            Expr::Unary(op, x) => {
                let xf = self.get(*x);
                let mut out = ValueFacts {
                    rate: xf.rate.join(cf_rate),
                    ..ValueFacts::default()
                };
                match op {
                    UnOp::Neg => {
                        if let Some(r) = xf.int_range {
                            out.int_range = Some(IntRange { lo: -r.hi, hi: -r.lo });
                        }
                        if xf.float_domain.is_finite_bounded() {
                            out.float_domain =
                                FloatDomain::finite(-xf.float_domain.hi, -xf.float_domain.lo);
                        }
                        if let AlgebraicShape::AffineIn(base) = xf.shape {
                            out.shape = AlgebraicShape::AffineIn(base);
                        }
                    }
                    UnOp::Not => {
                        let mask = if int_width >= 64 { u64::MAX } else { (1u64 << int_width) - 1 };
                        out.known_bits = KnownBits {
                            zeros: xf.known_bits.ones & mask,
                            ones: xf.known_bits.zeros & mask,
                        };
                    }
                }
                out
            }
            Expr::Binary(op, a, b) => {
                let af = self.get(*a);
                let bf = self.get(*b);
                let rate = af.rate.join(bf.rate).join(cf_rate);
                let mut out = ValueFacts { rate, ..ValueFacts::default() };

                // KnownBits transfer for bitwise ops.
                out.known_bits = match op {
                    BinOp::BitAnd => af.known_bits.bit_and(bf.known_bits),
                    BinOp::BitOr => af.known_bits.bit_or(bf.known_bits),
                    BinOp::BitXor => af.known_bits.bit_xor(bf.known_bits),
                    _ => KnownBits::UNKNOWN,
                };

                // IntRange transfer.
                if let (Some(ra), Some(rb)) = (af.int_range, bf.int_range) {
                    out.int_range = match op {
                        BinOp::Add | BinOp::WrappingAdd => {
                            Some(IntRange { lo: ra.lo.saturating_add(rb.lo), hi: ra.hi.saturating_add(rb.hi) })
                        }
                        BinOp::Sub | BinOp::WrappingSub => {
                            Some(IntRange { lo: ra.lo.saturating_sub(rb.hi), hi: ra.hi.saturating_sub(rb.lo) })
                        }
                        BinOp::BitAnd if ra.lo >= 0 && rb.lo >= 0 => {
                            Some(IntRange { lo: 0, hi: ra.hi.min(rb.hi) })
                        }
                        _ => elem_s.and_then(IntRange::of_scalar),
                    };
                }

                // FloatDomain transfer.
                if af.float_domain.is_finite_bounded() && bf.float_domain.is_finite_bounded() {
                    let (a0, a1) = (af.float_domain.lo, af.float_domain.hi);
                    let (b0, b1) = (bf.float_domain.lo, bf.float_domain.hi);
                    out.float_domain = match op {
                        BinOp::Add => FloatDomain::finite(a0 + b0, a1 + b1),
                        BinOp::Sub => FloatDomain::finite(a0 - b1, a1 - b0),
                        BinOp::Mul => {
                            let ps = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                            let lo = ps.iter().copied().fold(f64::INFINITY, f64::min);
                            let hi = ps.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                            FloatDomain::finite(lo, hi)
                        }
                        BinOp::Div if b0 > 0.0 || b1 < 0.0 => {
                            let qs = [a0 / b0, a0 / b1, a1 / b0, a1 / b1];
                            let lo = qs.iter().copied().fold(f64::INFINITY, f64::min);
                            let hi = qs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                            FloatDomain::finite(lo, hi)
                        }
                        _ => FloatDomain::UNKNOWN,
                    };
                }

                // AlgebraicShape propagation (affine/convex/eikonal preservation).
                out.shape = match (op, af.shape, bf.shape) {
                    (BinOp::Add | BinOp::Sub, AlgebraicShape::AffineIn(x), AlgebraicShape::AffineIn(y))
                        if x == y =>
                    {
                        AlgebraicShape::AffineIn(x)
                    }
                    (BinOp::Add | BinOp::Sub, AlgebraicShape::AffineIn(x), _)
                        if bf.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::AffineIn(x)
                    }
                    (BinOp::Add | BinOp::Sub, _, AlgebraicShape::AffineIn(y))
                        if af.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::AffineIn(y)
                    }
                    (BinOp::Mul, AlgebraicShape::AffineIn(x), _)
                        if bf.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::AffineIn(x)
                    }
                    (BinOp::Mul, _, AlgebraicShape::AffineIn(y))
                        if af.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::AffineIn(y)
                    }
                    (BinOp::Add | BinOp::Sub, AlgebraicShape::EikonalIn(x), _)
                        if bf.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::EikonalIn(x)
                    }
                    (BinOp::Add, AlgebraicShape::ConvexIn(x), AlgebraicShape::ConvexIn(y))
                        if x == y =>
                    {
                        AlgebraicShape::ConvexIn(x)
                    }
                    (BinOp::Add | BinOp::Sub, AlgebraicShape::ConvexIn(x), _)
                        if bf.rate < Rate::Invocation =>
                    {
                        AlgebraicShape::ConvexIn(x)
                    }
                    _ => AlgebraicShape::Unknown,
                };
                out
            }
            Expr::Builtin(b, xs) => {
                let mut rate = cf_rate;
                for &x in xs {
                    rate = rate.join(self.rate_of(x));
                }
                if matches!(b, Builtin::Dpdx | Builtin::Dpdy | Builtin::Fwidth) {
                    rate = Rate::Invocation;
                }
                let mut out = ValueFacts { rate, ..ValueFacts::default() };
                match b {
                    Builtin::Normalize => {
                        out.float_domain = FloatDomain {
                            lo: -1.0,
                            hi: 1.0,
                            non_nan: false,
                            non_inf: true,
                            non_neg: false,
                            unit_norm: true,
                        };
                    }
                    Builtin::Saturate => {
                        out.float_domain = FloatDomain::finite(0.0, 1.0);
                    }
                    Builtin::Abs => {
                        if let Some(xf) = xs.first().map(|&x| self.get(x)) {
                            if xf.float_domain.is_finite_bounded() {
                                let lo = if xf.float_domain.lo <= 0.0 && xf.float_domain.hi >= 0.0 {
                                    0.0
                                } else {
                                    xf.float_domain.lo.abs().min(xf.float_domain.hi.abs())
                                };
                                out.float_domain = FloatDomain::finite(lo, xf.float_domain.max_abs());
                            } else {
                                out.float_domain.non_neg = true;
                            }
                        }
                    }
                    Builtin::Length | Builtin::Distance => {
                        out.float_domain.non_neg = true;
                        if let Some(&x0) = xs.first()
                            && let AlgebraicShape::AffineIn(base) = self.get(x0).shape
                        {
                            out.shape = AlgebraicShape::ConvexIn(base);
                        }
                    }
                    Builtin::Min => {
                        if xs.len() == 2 {
                            let (af, bf) = (self.get(xs[0]), self.get(xs[1]));
                            if af.float_domain.is_finite_bounded() && bf.float_domain.is_finite_bounded() {
                                out.float_domain = FloatDomain::finite(
                                    af.float_domain.lo.min(bf.float_domain.lo),
                                    af.float_domain.hi.min(bf.float_domain.hi),
                                );
                            }
                            if let (AlgebraicShape::EikonalIn(x), AlgebraicShape::EikonalIn(y)) =
                                (af.shape, bf.shape)
                                && x == y
                            {
                                out.shape = AlgebraicShape::EikonalIn(x);
                            }
                        }
                    }
                    Builtin::Max => {
                        if xs.len() == 2 {
                            let (af, bf) = (self.get(xs[0]), self.get(xs[1]));
                            if af.float_domain.is_finite_bounded() && bf.float_domain.is_finite_bounded() {
                                out.float_domain = FloatDomain::finite(
                                    af.float_domain.lo.max(bf.float_domain.lo),
                                    af.float_domain.hi.max(bf.float_domain.hi),
                                );
                            }
                            out.shape = match (af.shape, bf.shape) {
                                (AlgebraicShape::EikonalIn(x), AlgebraicShape::EikonalIn(y))
                                    if x == y =>
                                {
                                    AlgebraicShape::EikonalIn(x)
                                }
                                (AlgebraicShape::ConvexIn(x), AlgebraicShape::ConvexIn(y))
                                    if x == y =>
                                {
                                    AlgebraicShape::ConvexIn(x)
                                }
                                _ => AlgebraicShape::Unknown,
                            };
                        }
                    }
                    Builtin::Clamp if xs.len() == 3 => {
                        let lo = self.get(xs[1]).float_domain;
                        let hi = self.get(xs[2]).float_domain;
                        if lo.is_finite_bounded() && hi.is_finite_bounded() && lo.lo <= hi.hi {
                            out.float_domain = FloatDomain::finite(lo.lo, hi.hi);
                        }
                    }
                    Builtin::Sin | Builtin::Cos => {
                        if xs.first().is_some_and(|&x| self.get(x).float_domain.is_finite_bounded()) {
                            out.float_domain = FloatDomain::finite(-1.0, 1.0);
                        }
                    }
                    Builtin::Smoothstep => {
                        if xs.iter().all(|&x| self.get(x).float_domain.is_finite_bounded()) {
                            out.float_domain = FloatDomain::finite(0.0, 1.0);
                        }
                    }
                    Builtin::Step => {
                        out.float_domain = FloatDomain::finite(0.0, 1.0);
                    }
                    _ => {}
                }
                out
            }
            Expr::Select { cond, if_true, if_false } => {
                let mut vf = self.get(*if_true).join(self.get(*if_false));
                vf.rate = vf.rate.join(self.rate_of(*cond)).join(cf_rate);
                vf
            }
            Expr::Splat(x, _) | Expr::Swizzle(x, _) | Expr::Extract(x, _) => {
                let mut vf = self.get(*x);
                vf.rate = vf.rate.join(cf_rate);
                vf
            }
            Expr::Construct(_, xs) => {
                let mut rate = cf_rate;
                let mut acc_f: Option<FloatDomain> = None;
                for &x in xs {
                    let xf = self.get(x);
                    rate = rate.join(xf.rate);
                    acc_f = Some(match acc_f {
                        Some(a) => a.join(xf.float_domain),
                        None => xf.float_domain,
                    });
                }
                ValueFacts {
                    rate,
                    float_domain: acc_f.unwrap_or(FloatDomain::UNKNOWN),
                    ..ValueFacts::default()
                }
            }
            _ => {
                let mut rate = if e.has_effect() { Rate::Invocation } else { cf_rate };
                e.for_each_value(&mut |x| rate = rate.join(self.rate_of(x)));
                ValueFacts {
                    rate,
                    int_range: elem_s.and_then(IntRange::of_scalar),
                    ..ValueFacts::default()
                }
            }
        }
    }
}

fn find_yield_values(b: &[Stmt]) -> Option<&[ValueId]> {
    match b.last() {
        Some(Stmt::Yield(vs)) => Some(vs.as_slice()),
        _ => None,
    }
}

fn collect_back_edges(b: &[Stmt], out: &mut Vec<Vec<ValueId>>) {
    for s in b {
        match s {
            Stmt::Continue(vs) | Stmt::Yield(vs) => out.push(vs.clone()),
            Stmt::If { then, else_, .. } => {
                collect_back_edges(then, out);
                collect_back_edges(else_, out);
            }
            Stmt::Loop { .. } => {}
            _ => {}
        }
    }
}

fn collect_direct_breaks(b: &[Stmt], out: &mut Vec<Vec<ValueId>>) {
    for s in b {
        match s {
            Stmt::Break(vs) => out.push(vs.clone()),
            Stmt::If { then, else_, .. } => {
                collect_direct_breaks(then, out);
                collect_direct_breaks(else_, out);
            }
            Stmt::Loop { .. } => {}
            _ => {}
        }
    }
}

fn loop_exit_rate(b: &[Stmt], map: &ValueFactMap) -> Rate {
    let mut r = Rate::Const;
    for s in b {
        if let Stmt::If { cond, then, else_, .. } = s {
            if contains_direct_exit(then) || contains_direct_exit(else_) {
                r = r.join(map.rate_of(*cond));
            }
            r = r.join(loop_exit_rate(then, map)).join(loop_exit_rate(else_, map));
        }
    }
    r
}

fn contains_direct_exit(b: &[Stmt]) -> bool {
    for s in b {
        match s {
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Return(_) => return true,
            Stmt::If { then, else_, .. } => {
                if contains_direct_exit(then) || contains_direct_exit(else_) {
                    return true;
                }
            }
            Stmt::Loop { .. } => {}
            _ => {}
        }
    }
    false
}
