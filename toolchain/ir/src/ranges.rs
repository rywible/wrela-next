//! Static float and integer range analysis (with flow-sensitive branch narrowing, early-exit
//! guards, relational buffer-length facts, and canonical `for`-loop induction bounds).
//!
//! Consumers:
//! - Shader backends (`metal.rs`, `spirv.rs`): omit float-to-int clamping when [`Ranges::within`]
//!   proves the float already lies inside the target integer type's range (language.md §11.3).
//! - GPU debug bounds checks (`bounds.rs`): erase `if i >= len` checks whenever [`FlowEnv`] proves
//!   `0 <= i < len` for fixed arrays (`Len::Const`) or storage buffers (`Len::Of`).
//! - IR optimizer (`opt.rs`): fold statically settled comparisons, erase dead branches, and
//!   eliminate redundant `abs`/`clamp`/`saturate`/`min`/`max` guards on proven-finite ranges.
//!
//! A NaN: a float range here is a fact about finite values. An operation whose result is bounded
//! whatever its argument (`sin`, `cos`, `atan`, `sign`, `fract`, `smoothstep`) is bounded only
//! when its arguments are, since a NaN or an infinity in gives a NaN out (`sin(inf)`,
//! `fract(inf)`), and erasing a guard on it would let the NaN through. A clamp's bound holds as
//! much as the clamp does (`clamp(NaN, lo, hi)` is whatever the target's `clamp` makes of it, and
//! a guard erased after it is the same clamp again); `step` compares, so it is 0 or 1 whatever
//! comes in.

use crate::egraph::{FxHashMap, FxHashSet};
use crate::*;
use std::sync::Arc;

/// Closed integer interval `[lo, hi]` in arbitrary `i128` precision (covers all `i8..u64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntRange {
    pub lo: i128,
    pub hi: i128,
}

impl IntRange {
    pub fn point(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn of_scalar(s: Scalar) -> Option<Self> {
        Some(match s {
            Scalar::I8 => Self { lo: i128::from(i8::MIN), hi: i128::from(i8::MAX) },
            Scalar::U8 => Self { lo: 0, hi: i128::from(u8::MAX) },
            Scalar::I16 => Self { lo: i128::from(i16::MIN), hi: i128::from(i16::MAX) },
            Scalar::U16 => Self { lo: 0, hi: i128::from(u16::MAX) },
            Scalar::I32 => Self { lo: i128::from(i32::MIN), hi: i128::from(i32::MAX) },
            Scalar::U32 => Self { lo: 0, hi: i128::from(u32::MAX) },
            Scalar::I64 => Self { lo: i128::from(i64::MIN), hi: i128::from(i64::MAX) },
            Scalar::U64 => Self { lo: 0, hi: i128::from(u64::MAX) },
            _ => return None,
        })
    }

    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }

    pub fn hull(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
}

/// A function's float values' bounds, found once and asked of many values (expression-level,
/// backward-memoized; used by shader writers for float-to-int conversion clamp elision).
pub struct Ranges<'f> {
    defs: Vec<Option<&'f Expr>>,
    memo: Vec<Option<Option<(f64, f64)>>>,
}

impl<'f> Ranges<'f> {
    pub fn new(f: &'f Function) -> Ranges<'f> {
        let mut defs: Vec<Option<&'f Expr>> = vec![None; f.values.len()];
        fn collect<'f>(b: &'f [Stmt], defs: &mut Vec<Option<&'f Expr>>) {
            for s in b {
                match s {
                    Stmt::Let(v, e) => {
                        let idx = v.index();
                        if idx >= defs.len() {
                            defs.resize(idx + 1, None);
                        }
                        defs[idx] = Some(e);
                    }
                    Stmt::If { then, else_, .. } => {
                        collect(then, defs);
                        collect(else_, defs);
                    }
                    Stmt::Loop { body, continuing, .. } => {
                        collect(body, defs);
                        collect(continuing, defs);
                    }
                    _ => {}
                }
            }
        }
        collect(&f.body, &mut defs);
        let n = defs.len();
        Ranges { defs, memo: vec![None; n] }
    }

    /// The least and the most every component of `v` can be, if its definition bounds it.
    pub fn of(&mut self, v: ValueId) -> Option<(f64, f64)> {
        self.at(v, 0)
    }

    /// Whether `v` lies in `[lo, hi]`, every component.
    pub fn within(&mut self, v: ValueId, lo: f64, hi: f64) -> bool {
        self.of(v).is_some_and(|(a, b)| a >= lo && b <= hi)
    }

    fn at(&mut self, v: ValueId, depth: u32) -> Option<(f64, f64)> {
        let idx = v.index();
        if let Some(Some(r)) = self.memo.get(idx) {
            return *r;
        }
        if depth > 64 {
            return None;
        }
        let r = self.compute(v, depth);
        if idx < self.memo.len() {
            self.memo[idx] = Some(r);
        }
        r
    }

    fn compute(&mut self, v: ValueId, depth: u32) -> Option<(f64, f64)> {
        let e = *self.defs.get(v.index())?.as_ref()?;
        let mut go = |x: ValueId| self.at(x, depth + 1);
        let r = eval_float_expr(e, &mut go)?;
        (r.0.is_finite() && r.1.is_finite() && r.0 <= r.1).then_some(r)
    }
}

/// Evaluates sound float interval bounds for expression `e` given an operand lookup `go`.
fn eval_float_expr(
    e: &Expr,
    go: &mut impl FnMut(ValueId) -> Option<(f64, f64)>,
) -> Option<(f64, f64)> {
    let r = match e {
        Expr::Const(Const::F32(x)) if x.is_finite() => (f64::from(*x), f64::from(*x)),
        Expr::Const(Const::F64(x)) if x.is_finite() => (*x, *x),
        Expr::Const(Const::F16(x)) if x.is_finite() => (f64::from(*x), f64::from(*x)),
        Expr::Zero(_) => (0.0, 0.0),
        Expr::Splat(x, _) | Expr::Extract(x, _) | Expr::Swizzle(x, _) => go(*x)?,
        Expr::Unary(UnOp::Neg, x) => {
            let (a, b) = go(*x)?;
            (-b, -a)
        }
        Expr::Select { if_true, if_false, .. } => {
            let (a0, a1) = go(*if_true)?;
            let (b0, b1) = go(*if_false)?;
            (a0.min(b0), a1.max(b1))
        }
        Expr::Construct(_, xs) if !xs.is_empty() => {
            let mut r = (f64::INFINITY, f64::NEG_INFINITY);
            for &x in xs {
                let (a, b) = go(x)?;
                r = (r.0.min(a), r.1.max(b));
            }
            r
        }
        Expr::Builtin(b, xs) => match (b, xs.as_slice()) {
            (Builtin::Clamp, [x, lo, hi]) => {
                let (lo, hi) = (go(*lo)?, go(*hi)?);
                if lo.1 > hi.0 {
                    return None;
                }
                if let Some((a, b)) = go(*x) {
                    (a.max(lo.0).min(hi.1), b.min(hi.1).max(lo.0))
                } else {
                    (lo.0, hi.1)
                }
            }
            (Builtin::Saturate, [x]) => {
                if let Some((a, b)) = go(*x) {
                    (a.clamp(0.0, 1.0), b.clamp(0.0, 1.0))
                } else {
                    (0.0, 1.0)
                }
            }
            (Builtin::Min, [a, b]) => {
                let (a, b) = (go(*a)?, go(*b)?);
                (a.0.min(b.0), a.1.min(b.1))
            }
            (Builtin::Max, [a, b]) => {
                let (a, b) = (go(*a)?, go(*b)?);
                (a.0.max(b.0), a.1.max(b.1))
            }
            (Builtin::Abs, [x]) => {
                let (a, b) = go(*x)?;
                if a >= 0.0 {
                    (a, b)
                } else if b <= 0.0 {
                    (-b, -a)
                } else {
                    (0.0, (-a).max(b))
                }
            }
            (Builtin::Sqrt, [x]) => {
                let (a, b) = go(*x)?;
                if a < 0.0 {
                    return None;
                }
                let lo = a.sqrt();
                let hi = b.sqrt();
                ((lo * (1.0 - 1.0e-6)).max(0.0), hi * (1.0 + 1.0e-6) + 1.0e-30)
            }
            (Builtin::Sin | Builtin::Cos, [x]) => {
                go(*x)?;
                (-1.0, 1.0)
            }
            (Builtin::Atan, [x]) => {
                go(*x)?;
                (-std::f64::consts::FRAC_PI_2 - 1.0e-5, std::f64::consts::FRAC_PI_2 + 1.0e-5)
            }
            (Builtin::Smoothstep, [e0, e1, x]) => {
                go(*e0)?;
                go(*e1)?;
                go(*x)?;
                (0.0, 1.0)
            }
            (Builtin::Step, [_, _]) => (0.0, 1.0),
            (Builtin::Sign, [x]) => {
                go(*x)?;
                (-1.0, 1.0)
            }
            (Builtin::Floor, [x]) => {
                let (a, b) = go(*x)?;
                (a.floor(), b.floor())
            }
            (Builtin::Ceil, [x]) => {
                let (a, b) = go(*x)?;
                (a.ceil(), b.ceil())
            }
            (Builtin::Trunc, [x]) => {
                let (a, b) = go(*x)?;
                (a.trunc(), b.trunc())
            }
            (Builtin::Round, [x]) => {
                let (a, b) = go(*x)?;
                (a.round(), b.round())
            }
            (Builtin::Fract, [x]) => {
                go(*x)?;
                (0.0, 1.0)
            }
            (Builtin::Mix, [a, b, t]) => {
                let (a, b, t) = (go(*a)?, go(*b)?, go(*t)?);
                if t.0 >= 0.0 && t.1 <= 1.0 {
                    let lo = a.0.min(b.0);
                    let hi = a.1.max(b.1);
                    let pad = lo.abs().max(hi.abs()) * 1.0e-5 + 1.0e-30;
                    (lo - pad, hi + pad)
                } else {
                    return None;
                }
            }
            (Builtin::Length, [x]) => {
                let (a, b) = go(*x)?;
                let m = a.abs().max(b.abs());
                // At most 4 components: `||v||₂ <= 2 * max|v_i|`.
                (0.0, 2.0 * m * (1.0 + 1.0e-5) + 1.0e-30)
            }
            _ => return None,
        },
        Expr::Binary(op, a, b) => {
            let (a, b) = (go(*a)?, go(*b)?);
            let pad = |x: f64| x.abs() * 1.0e-6 + 1.0e-30;
            let r = match op {
                BinOp::Add => (a.0 + b.0, a.1 + b.1),
                BinOp::Sub => (a.0 - b.1, a.1 - b.0),
                BinOp::Mul => {
                    let ps = [a.0 * b.0, a.0 * b.1, a.1 * b.0, a.1 * b.1];
                    (
                        ps.iter().copied().fold(f64::INFINITY, f64::min),
                        ps.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                    )
                }
                BinOp::Div if b.0 > 0.0 || b.1 < 0.0 => {
                    let ps = [a.0 / b.0, a.0 / b.1, a.1 / b.0, a.1 / b.1];
                    (
                        ps.iter().copied().fold(f64::INFINITY, f64::min),
                        ps.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                    )
                }
                _ => return None,
            };
            (r.0 - pad(r.0), r.1 + pad(r.1))
        }
        _ => return None,
    };
    (r.0.is_finite() && r.1.is_finite() && r.0 <= r.1).then_some(r)
}

/// Monotonic SSA comparison/boolean definitions shared copy-on-write across `FlowEnv` clones.
#[derive(Clone, Debug, Default)]
struct SsaDefs {
    cmp_defs: FxHashMap<ValueId, (BinOp, ValueId, ValueId)>,
    bool_defs: FxHashMap<ValueId, (BinOp, ValueId, ValueId)>,
    not_defs: FxHashMap<ValueId, ValueId>,
}

/// Flow-sensitive static range environment for a single IR function, tracking:
/// - integer ranges (`IntRange`) and float ranges `(f64, f64)` per SSA value,
/// - relational `0 <= i < ArrayLength(root)` facts for storage buffer bounds-check erasure,
/// - loop induction variable bounds for canonical `for` loops,
/// - branch narrowing (`if`, `&&`, `||`, `!`) and early-exit post-dominator narrowing.
#[derive(Clone, Debug, Default)]
pub struct FlowEnv {
    pub ints: FxHashMap<ValueId, IntRange>,
    pub floats: FxHashMap<ValueId, (f64, f64)>,
    /// Values proven strictly non-negative (e.g. `abs`, `sqrt`, `length`, `saturate`) even when
    /// their upper bound is unknown.
    pub nonneg_floats: FxHashSet<ValueId>,
    /// Values defined by `Expr::ArrayLength(Place { root, path: [] })`.
    pub array_len_of: FxHashMap<ValueId, PlaceRoot>,
    /// Relational facts: `(v, root)` means `v` is proven `0 <= v < ArrayLength(root)` here.
    pub lt_len: FxHashSet<(ValueId, PlaceRoot)>,
    /// Upper-bound aliases: `v` is proven `<= ArrayLength(root)` (e.g. `min(count, len(buf))`).
    pub le_len: FxHashSet<(ValueId, PlaceRoot)>,
    /// Local integer bounds valid at the current program point (cleared on unknown stores or loops).
    pub local_ints: FxHashMap<LocalId, IntRange>,
    /// Definitions of comparisons and boolean ops for branch narrowing (COW-shared across clones).
    defs: Option<Arc<SsaDefs>>,
    /// Locals whose value was loaded into SSA value `v`, paired with the local's write epoch at
    /// load time for O(1) invalidation on store/havoc (eliminating linear `retain` scans).
    load_of: FxHashMap<ValueId, (LocalId, u64)>,
    local_epoch: FxHashMap<LocalId, u64>,
}

impl FlowEnv {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    fn defs_mut(&mut self) -> &mut SsaDefs {
        Arc::make_mut(self.defs.get_or_insert_with(|| Arc::new(SsaDefs::default())))
    }

    #[inline]
    fn cur_epoch(&self, l: LocalId) -> u64 {
        self.local_epoch.get(&l).copied().unwrap_or(0)
    }

    #[inline]
    fn bump_local_epoch(&mut self, l: LocalId) {
        if !self.load_of.is_empty() {
            *self.local_epoch.entry(l).or_insert(0) += 1;
        }
    }

    #[inline]
    fn load_of_local(&self, v: ValueId) -> Option<LocalId> {
        let &(l, ep) = self.load_of.get(&v)?;
        (self.cur_epoch(l) == ep).then_some(l)
    }

    pub fn set_local_int(&mut self, l: LocalId, r: IntRange) {
        self.local_ints.insert(l, r);
    }

    /// Integer range of `v` (falling back to the full range of its scalar or vector element type).
    pub fn int_of(&self, types: &Types, f: &Function, v: ValueId) -> Option<IntRange> {
        if let Some(&r) = self.ints.get(&v) {
            return Some(r);
        }
        let s = types.element_scalar(f.value_ty(v))?;
        IntRange::of_scalar(s)
    }

    /// Whether `e` operating on `s` (`I32` or `U32`, scalar or vector) is proven overflow-free and
    /// trap-free in this flow environment.
    pub fn is_overflow_free_int_op(
        &self,
        types: &Types,
        f: &Function,
        s: Scalar,
        e: &Expr,
    ) -> bool {
        let Some(lim) = IntRange::of_scalar(s) else { return false };
        match e {
            Expr::Splat(..) | Expr::Swizzle(..) => true,
            Expr::Unary(UnOp::Not, _) => true,
            Expr::Unary(UnOp::Neg, x) => {
                if s == Scalar::I32 {
                    self.int_of(types, f, *x).is_some_and(|r| r.lo > lim.lo)
                } else {
                    false
                }
            }
            Expr::Binary(op, a, b) => match op {
                BinOp::WrappingAdd
                | BinOp::WrappingSub
                | BinOp::WrappingMul
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor => true,
                BinOp::Add => {
                    let (Some(ra), Some(rb)) =
                        (self.int_of(types, f, *a), self.int_of(types, f, *b))
                    else {
                        return false;
                    };
                    ra.lo.checked_add(rb.lo).is_some_and(|lo| lo >= lim.lo)
                        && ra.hi.checked_add(rb.hi).is_some_and(|hi| hi <= lim.hi)
                }
                BinOp::Sub => {
                    let (Some(ra), Some(rb)) =
                        (self.int_of(types, f, *a), self.int_of(types, f, *b))
                    else {
                        return false;
                    };
                    ra.lo.checked_sub(rb.hi).is_some_and(|lo| lo >= lim.lo)
                        && ra.hi.checked_sub(rb.lo).is_some_and(|hi| hi <= lim.hi)
                }
                BinOp::Mul => {
                    let (Some(ra), Some(rb)) =
                        (self.int_of(types, f, *a), self.int_of(types, f, *b))
                    else {
                        return false;
                    };
                    let ps = [
                        ra.lo.checked_mul(rb.lo),
                        ra.lo.checked_mul(rb.hi),
                        ra.hi.checked_mul(rb.lo),
                        ra.hi.checked_mul(rb.hi),
                    ];
                    ps.into_iter().all(|p| p.is_some_and(|v| v >= lim.lo && v <= lim.hi))
                }
                _ => false,
            },
            Expr::Builtin(b, args) => match b {
                Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::AllEqual => true,
                Builtin::Abs => {
                    if s == Scalar::I32 {
                        args.first()
                            .and_then(|&x| self.int_of(types, f, x))
                            .is_some_and(|r| r.lo > lim.lo)
                    } else {
                        s == Scalar::U32
                    }
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Float range of `v`, if finite and bounded at this point.
    pub fn float_of(&self, v: ValueId) -> Option<(f64, f64)> {
        self.floats.get(&v).copied()
    }

    /// Whether `v` is proven `>= 0.0` (either by finite range or non-negativity fact).
    pub fn is_nonneg_float(&self, v: ValueId) -> bool {
        self.nonneg_floats.contains(&v) || self.floats.get(&v).is_some_and(|&(lo, _)| lo >= 0.0)
    }

    /// Whether index `i` is statically proven within `[0, len)` for a fixed-size array of `len`.
    pub fn in_const_bounds(&self, types: &Types, f: &Function, i: ValueId, len: u32) -> bool {
        if len == 0 {
            return false;
        }
        self.int_of(types, f, i).is_some_and(|r| r.lo >= 0 && r.hi < i128::from(len))
    }

    /// Whether index `i` is statically proven within `[0, ArrayLength(root))`.
    pub fn in_storage_bounds(
        &self,
        types: &Types,
        f: &Function,
        i: ValueId,
        root: &PlaceRoot,
    ) -> bool {
        if self.lt_len.is_empty() || !self.lt_len.contains(&(i, root.clone())) {
            return false;
        }
        self.int_of(types, f, i).is_some_and(|r| r.lo >= 0)
    }

    /// Updates `self` for a single `Stmt::Let(v, e)` statement.
    pub fn record_let(&mut self, types: &Types, f: &Function, v: ValueId, e: &Expr) {
        let ty = f.value_ty(v);
        match e {
            Expr::ArrayLength(p) if p.path.is_empty() => {
                self.array_len_of.insert(v, p.root.clone());
                self.le_len.insert((v, p.root.clone()));
            }
            Expr::Load(p) if p.path.is_empty() => {
                if let PlaceRoot::Local(l) = p.root {
                    let ep = self.cur_epoch(l);
                    self.load_of.insert(v, (l, ep));
                    if let Some(&r) = self.local_ints.get(&l) {
                        self.ints.insert(v, r);
                    }
                }
            }
            Expr::Binary(op, a, b) if op.is_comparison() => {
                self.defs_mut().cmp_defs.insert(v, (*op, *a, *b));
            }
            Expr::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                self.defs_mut().bool_defs.insert(v, (*op, *a, *b));
            }
            Expr::Unary(UnOp::Not, x) => {
                self.defs_mut().not_defs.insert(v, *x);
            }
            _ => {}
        }

        // Propagate relational `<= ArrayLength(root)` through `min(a, b)` on unsigned ints.
        if let Expr::Builtin(Builtin::Min, xs) = e
            && xs.len() == 2
            && matches!(types.as_scalar(ty), Some(Scalar::U32 | Scalar::U64))
        {
            if !self.le_len.is_empty() || !self.array_len_of.is_empty() {
                let mut roots = Vec::new();
                for &x in xs {
                    for &(val, ref root) in &self.le_len {
                        if val == x {
                            roots.push(root.clone());
                        }
                    }
                    if let Some(root) = self.array_len_of.get(&x) {
                        roots.push(root.clone());
                    }
                }
                for root in roots {
                    self.le_len.insert((v, root));
                }
            }
            // Likewise propagate `< ArrayLength(root)` through `min(a, b)` when both >= 0.
            if !self.lt_len.is_empty() {
                let mut lt_roots = Vec::new();
                for &x in xs {
                    for &(val, ref root) in &self.lt_len {
                        if val == x {
                            lt_roots.push(root.clone());
                        }
                    }
                }
                for root in lt_roots {
                    self.lt_len.insert((v, root));
                }
            }
        }

        // Track integer range if `ty` is an integer scalar or integer vector.
        if let Some(s) = types.element_scalar(ty)
            && s.is_int()
            && let Some(r) = self.eval_int(types, f, s, e)
        {
            let clipped = IntRange::of_scalar(s).and_then(|lim| r.intersect(lim)).unwrap_or(r);
            self.ints.insert(v, clipped);
        }

        // Track float range & non-negativity.
        if matches!(
            types.get(ty),
            TypeDef::Scalar(Scalar::F32 | Scalar::F64 | Scalar::F16)
                | TypeDef::Vector(Scalar::F32 | Scalar::F64 | Scalar::F16, _)
        ) {
            if let Some(r) = eval_float_expr(e, &mut |x| self.floats.get(&x).copied()) {
                self.floats.insert(v, r);
                if r.0 >= 0.0 {
                    self.nonneg_floats.insert(v);
                }
            } else if matches!(
                e,
                Expr::Builtin(
                    Builtin::Abs
                        | Builtin::Sqrt
                        | Builtin::Length
                        | Builtin::Distance
                        | Builtin::Saturate
                        | Builtin::Smoothstep
                        | Builtin::Exp
                        | Builtin::Exp2
                        | Builtin::Fract,
                    _
                )
            ) {
                self.nonneg_floats.insert(v);
            } else if let Expr::Builtin(Builtin::Max, xs) = e
                && xs.len() == 2
                && (self.is_nonneg_float(xs[0]) || self.is_nonneg_float(xs[1]))
            {
                self.nonneg_floats.insert(v);
            } else if let Expr::Builtin(Builtin::Clamp, xs) = e
                && xs.len() == 3
                && self.is_nonneg_float(xs[1])
            {
                self.nonneg_floats.insert(v);
            }
        }
    }

    fn eval_int(&self, types: &Types, f: &Function, s: Scalar, e: &Expr) -> Option<IntRange> {
        let lim = IntRange::of_scalar(s)?;
        let signed = matches!(s, Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64);
        let get = |x: ValueId| self.int_of(types, f, x);
        match e {
            Expr::Const(c) => int_const_val(c).map(IntRange::point),
            Expr::Zero(_) => Some(IntRange::point(0)),
            Expr::Splat(x, _) | Expr::Extract(x, _) | Expr::Swizzle(x, _) => get(*x),
            Expr::Construct(_, xs) if !xs.is_empty() => {
                let mut acc = get(xs[0])?;
                for &x in &xs[1..] {
                    acc = acc.hull(get(x)?);
                }
                Some(acc)
            }
            Expr::Unary(UnOp::Neg, x) if signed => {
                let r = get(*x)?;
                let lo = r.hi.checked_neg()?;
                let hi = r.lo.checked_neg()?;
                (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
            }
            Expr::Builtin(Builtin::Abs, xs) if xs.len() == 1 => {
                let r = get(xs[0])?;
                if r.lo >= 0 {
                    Some(r)
                } else if r.hi <= 0 {
                    let lo = r.hi.checked_neg()?;
                    let hi = r.lo.checked_neg()?;
                    (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
                } else {
                    let hi = r.hi.max(r.lo.checked_neg()?);
                    (hi <= lim.hi).then_some(IntRange { lo: 0, hi })
                }
            }
            Expr::Load(p) if p.path.is_empty() => match p.root {
                PlaceRoot::Local(l) => self.local_ints.get(&l).copied(),
                _ => None,
            },
            Expr::Select { if_true, if_false, .. } => {
                let (a, b) = (get(*if_true)?, get(*if_false)?);
                Some(a.hull(b))
            }
            Expr::Convert(x, _) => {
                let xt = f.value_ty(*x);
                if let Some(xs) = types.as_scalar(xt) {
                    if xs.is_int() {
                        let r = get(*x)?;
                        return if r.lo >= lim.lo && r.hi <= lim.hi { Some(r) } else { None };
                    }
                    if xs.is_float() {
                        let (fl, fh) = self.floats.get(x).copied()?;
                        let lo = (fl.trunc() as i128).clamp(lim.lo, lim.hi);
                        let hi = (fh.trunc() as i128).clamp(lim.lo, lim.hi);
                        return Some(IntRange { lo, hi });
                    }
                }
                None
            }
            Expr::Bitcast(x, _) => {
                let r = get(*x)?;
                if r.lo >= lim.lo && r.hi <= lim.hi { Some(r) } else { None }
            }
            Expr::Builtin(Builtin::Min, xs) if xs.len() == 2 => {
                let (a, b) = (get(xs[0])?, get(xs[1])?);
                Some(IntRange { lo: a.lo.min(b.lo), hi: a.hi.min(b.hi) })
            }
            Expr::Builtin(Builtin::Max, xs) if xs.len() == 2 => {
                let (a, b) = (get(xs[0])?, get(xs[1])?);
                Some(IntRange { lo: a.lo.max(b.lo), hi: a.hi.max(b.hi) })
            }
            Expr::Builtin(Builtin::Clamp, xs) if xs.len() == 3 => {
                let (lo, hi) = (get(xs[1])?, get(xs[2])?);
                if lo.hi > hi.lo {
                    return None;
                }
                let x = get(xs[0]).unwrap_or(lim);
                Some(IntRange { lo: x.lo.max(lo.lo).min(hi.hi), hi: x.hi.min(hi.hi).max(lo.lo) })
            }
            Expr::Binary(op, a, b) => {
                let (ra, rb) = (get(*a)?, get(*b)?);
                match op {
                    BinOp::BitAnd => {
                        if ra.lo >= 0 && rb.lo >= 0 {
                            Some(IntRange { lo: 0, hi: ra.hi.min(rb.hi) })
                        } else if rb.lo >= 0 {
                            Some(IntRange { lo: 0, hi: rb.hi })
                        } else if ra.lo >= 0 {
                            Some(IntRange { lo: 0, hi: ra.hi })
                        } else {
                            None
                        }
                    }
                    BinOp::Shr if !signed && rb.lo >= 0 && rb.hi < 64 => {
                        Some(IntRange { lo: ra.lo >> rb.hi, hi: ra.hi >> rb.lo })
                    }
                    BinOp::Shl if !signed && rb.lo >= 0 && rb.hi < 32 => {
                        let lo = ra.lo.checked_shl(rb.lo as u32)?;
                        let hi = ra.hi.checked_shl(rb.hi as u32)?;
                        (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
                    }
                    BinOp::Rem if rb.lo > 0 => {
                        if ra.lo >= 0 {
                            Some(IntRange { lo: 0, hi: ra.hi.min(rb.hi - 1) })
                        } else {
                            Some(IntRange { lo: -(rb.hi - 1), hi: rb.hi - 1 })
                        }
                    }
                    BinOp::Div if rb.lo > 0 && ra.lo >= 0 => {
                        Some(IntRange { lo: ra.lo / rb.hi, hi: ra.hi / rb.lo })
                    }
                    BinOp::Add => {
                        let lo = ra.lo.checked_add(rb.lo)?;
                        let hi = ra.hi.checked_add(rb.hi)?;
                        (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
                    }
                    BinOp::Sub => {
                        let lo = ra.lo.checked_sub(rb.hi)?;
                        let hi = ra.hi.checked_sub(rb.lo)?;
                        (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
                    }
                    BinOp::Mul => {
                        let ps = [
                            ra.lo.checked_mul(rb.lo)?,
                            ra.lo.checked_mul(rb.hi)?,
                            ra.hi.checked_mul(rb.lo)?,
                            ra.hi.checked_mul(rb.hi)?,
                        ];
                        let lo = *ps.iter().min()?;
                        let hi = *ps.iter().max()?;
                        (lo >= lim.lo && hi <= lim.hi).then_some(IntRange { lo, hi })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Updates local state for `Stmt::Store(p, v)`.
    pub fn record_store(&mut self, types: &Types, f: &Function, p: &Place, v: ValueId) {
        if let PlaceRoot::Local(l) = p.root {
            // Any earlier SSA load from `l` no longer holds `l`'s current value (O(1) epoch bump).
            self.bump_local_epoch(l);
            if p.path.is_empty() {
                if let Some(r) = self.int_of(types, f, v) {
                    self.local_ints.insert(l, r);
                } else {
                    self.local_ints.remove(&l);
                }
            } else {
                self.local_ints.remove(&l);
            }
        }
    }

    /// Invalidates locals that may be written by a block (or call with `mut` args).
    pub fn havoc_written(&mut self, m: &Module, b: &[Stmt]) {
        if b.is_empty() || (self.local_ints.is_empty() && self.load_of.is_empty()) {
            return;
        }
        visit::walk(b, &mut |s| match s {
            Stmt::Store(Place { root: PlaceRoot::Local(l), .. }, _) => {
                self.local_ints.remove(l);
                self.bump_local_epoch(*l);
            }
            Stmt::Let(_, Expr::Call(g, args)) | Stmt::Eval(Expr::Call(g, args)) => {
                if let Some(callee) = m.functions.get(g.index()) {
                    for (a, p) in args.iter().zip(&callee.params) {
                        if let (Arg::Place(Place { root: PlaceRoot::Local(l), .. }), true) =
                            (a, p.mutable)
                        {
                            self.local_ints.remove(l);
                            self.bump_local_epoch(*l);
                        }
                    }
                }
            }
            _ => {}
        });
    }

    /// Narrows `self` under the assumption that boolean `cond` evaluates to `truth`.
    pub fn narrow_cond(&mut self, types: &Types, f: &Function, cond: ValueId, truth: bool) {
        let Some(defs) = self.defs.as_deref() else {
            return;
        };
        if let Some(&inner) = defs.not_defs.get(&cond) {
            self.narrow_cond(types, f, inner, !truth);
            return;
        }
        if let Some(&(op, a, b)) = defs.bool_defs.get(&cond) {
            if (op == BinOp::And && truth) || (op == BinOp::Or && !truth) {
                self.narrow_cond(types, f, a, truth);
                self.narrow_cond(types, f, b, truth);
            }
            return;
        }
        let Some(&(op, a, b)) = defs.cmp_defs.get(&cond) else {
            return;
        };
        let eff = if truth { op } else { negate_cmp(op) };
        let Some(s) = types.as_scalar(f.value_ty(a)) else {
            return;
        };
        if s.is_int() {
            self.narrow_int_cmp(types, f, eff, a, b);
        } else if s.is_float() {
            self.narrow_float_cmp(eff, a, b);
        }
    }

    fn narrow_int_cmp(&mut self, types: &Types, f: &Function, op: BinOp, a: ValueId, b: ValueId) {
        // Relational buffer-length facts: `a < b` where `b <= ArrayLength(root)` => `a < ArrayLength(root)`!
        let mark_lt_len = |env: &mut Self, idx: ValueId, bound: ValueId| {
            if env.le_len.is_empty() && env.array_len_of.is_empty() {
                return;
            }
            let mut roots: Vec<PlaceRoot> =
                env.le_len.iter().filter_map(|(v, r)| (*v == bound).then(|| r.clone())).collect();
            if let Some(r) = env.array_len_of.get(&bound) {
                roots.push(r.clone());
            }
            for r in roots {
                env.lt_len.insert((idx, r));
            }
        };
        match op {
            BinOp::Lt => mark_lt_len(self, a, b),
            BinOp::Gt => mark_lt_len(self, b, a),
            _ => {}
        }

        // Numeric range narrowing for `a` and `b`.
        let ra = self.int_of(types, f, a);
        let rb = self.int_of(types, f, b);
        let (Some(ra), Some(rb)) = (ra, rb) else {
            return;
        };
        let (na, nb) = match op {
            BinOp::Lt => (
                ra.intersect(IntRange { lo: i128::MIN, hi: rb.hi.saturating_sub(1) }),
                rb.intersect(IntRange { lo: ra.lo.saturating_add(1), hi: i128::MAX }),
            ),
            BinOp::Le => (
                ra.intersect(IntRange { lo: i128::MIN, hi: rb.hi }),
                rb.intersect(IntRange { lo: ra.lo, hi: i128::MAX }),
            ),
            BinOp::Gt => (
                ra.intersect(IntRange { lo: rb.lo.saturating_add(1), hi: i128::MAX }),
                rb.intersect(IntRange { lo: i128::MIN, hi: ra.hi.saturating_sub(1) }),
            ),
            BinOp::Ge => (
                ra.intersect(IntRange { lo: rb.lo, hi: i128::MAX }),
                rb.intersect(IntRange { lo: i128::MIN, hi: ra.hi }),
            ),
            BinOp::Eq => {
                let both = ra.intersect(rb);
                (both, both)
            }
            BinOp::Ne => {
                let na = if rb.lo == rb.hi {
                    if ra.lo == rb.lo {
                        ra.intersect(IntRange { lo: ra.lo.saturating_add(1), hi: ra.hi })
                    } else if ra.hi == rb.hi {
                        ra.intersect(IntRange { lo: ra.lo, hi: ra.hi.saturating_sub(1) })
                    } else {
                        Some(ra)
                    }
                } else {
                    Some(ra)
                };
                (na, Some(rb))
            }
            _ => return,
        };
        if let Some(r) = na {
            self.ints.insert(a, r);
            if let Some(l) = self.load_of_local(a) {
                self.local_ints.insert(l, r);
            }
        }
        if let Some(r) = nb {
            self.ints.insert(b, r);
            if let Some(l) = self.load_of_local(b) {
                self.local_ints.insert(l, r);
            }
        }
    }

    fn narrow_float_cmp(&mut self, op: BinOp, a: ValueId, b: ValueId) {
        let fa = self.floats.get(&a).copied();
        let fb = self.floats.get(&b).copied();
        if let Some((blo, bhi)) = fb {
            match op {
                BinOp::Gt | BinOp::Ge => {
                    if blo >= 0.0 {
                        self.nonneg_floats.insert(a);
                    }
                    if let Some((alo, ahi)) = fa
                        && blo <= ahi
                    {
                        self.floats.insert(a, (alo.max(blo), ahi));
                    }
                }
                BinOp::Lt | BinOp::Le => {
                    if let Some((alo, ahi)) = fa
                        && alo <= bhi
                    {
                        self.floats.insert(a, (alo, ahi.min(bhi)));
                    }
                }
                _ => {}
            }
        }
        if let Some((alo, ahi)) = fa {
            match op {
                BinOp::Lt | BinOp::Le => {
                    if alo >= 0.0 {
                        self.nonneg_floats.insert(b);
                    }
                    if let Some((blo, bhi)) = fb
                        && alo <= bhi
                    {
                        self.floats.insert(b, (blo.max(alo), bhi));
                    }
                }
                BinOp::Gt | BinOp::Ge => {
                    if let Some((blo, bhi)) = fb
                        && blo <= ahi
                    {
                        self.floats.insert(b, (blo, bhi.min(ahi)));
                    }
                }
                _ => {}
            }
        }
    }

    /// Sets a known integer range on an SSA value (e.g. a loop `iter_arg` induction parameter).
    pub fn set_val_int(&mut self, v: ValueId, r: IntRange) {
        self.ints.insert(v, r);
    }

    /// Detects canonical ascending Structured SSA loop induction variables (`iter_args` of the
    /// form `(init, param)` with `if !(param < bound) { break }` and back-edge `Yield` setting
    /// `param + 1`). Returns `(iter_idx, param, top_range, optional_lt_storage_root)`.
    pub fn detect_ssa_loop_induction(
        &self,
        types: &Types,
        f: &Function,
        iter_args: &[(ValueId, ValueId)],
        body: &[Stmt],
        continuing: &[Stmt],
    ) -> Option<(usize, ValueId, IntRange, Option<PlaceRoot>)> {
        if iter_args.is_empty() {
            return None;
        }
        // Only match when back-edge increment happens unconditionally via `Yield` (no mid-body
        // `Continue` modifying the counter differently).
        fn has_direct_cont(b: &[Stmt]) -> bool {
            for s in b {
                match s {
                    Stmt::Continue(_) => return true,
                    Stmt::If { then, else_, .. } => {
                        if has_direct_cont(then) || has_direct_cont(else_) {
                            return true;
                        }
                    }
                    Stmt::Loop { .. } => {}
                    _ => {}
                }
            }
            false
        }
        let yield_blk = if continuing.is_empty() {
            if has_direct_cont(body) {
                return None;
            }
            body
        } else {
            continuing
        };
        let Some(Stmt::Yield(yvals)) = yield_blk.last() else {
            return None;
        };
        // Collect simple `Let(v, Add(a, b))` and constant `1` definitions in `yield_blk`
        // without cloning `self.ints`.
        let mut local_consts: FxHashMap<ValueId, i128> = FxHashMap::default();
        let mut adds: FxHashMap<ValueId, (ValueId, ValueId)> = FxHashMap::default();
        for s in yield_blk {
            if let Stmt::Let(v, e) = s {
                match e {
                    Expr::Const(c) => {
                        if let Some(n) = int_const_val(c) {
                            local_consts.insert(*v, n);
                        }
                    }
                    Expr::Binary(BinOp::Add, a, b) => {
                        adds.insert(*v, (*a, *b));
                    }
                    _ => {}
                }
            }
        }
        let is_one = |v: ValueId| {
            local_consts
                .get(&v)
                .map_or_else(|| self.ints.get(&v).is_some_and(|r| r.lo == 1 && r.hi == 1), |&n| n == 1)
        };

        for (idx, &(init, param)) in iter_args.iter().enumerate() {
            let Some(&next) = yvals.get(idx) else { continue };
            let Some(&(a, b)) = adds.get(&next) else { continue };
            let is_inc_one = (a == param && is_one(b)) || (b == param && is_one(a));
            if !is_inc_one {
                continue;
            }
            let Some(scalar) = types.as_scalar(f.value_ty(param)) else { continue };
            if !matches!(scalar, Scalar::U32 | Scalar::I32) {
                continue;
            }
            let Some(lim) = IntRange::of_scalar(scalar) else { continue };
            let Some(init_r) = self.int_of(types, f, init) else { continue };
            if init_r.lo < 0 {
                continue;
            }
            let mut env = self.clone();
            env.ints.insert(param, IntRange { lo: init_r.lo, hi: lim.hi });
            for s in body {
                match s {
                    Stmt::At(_) => {}
                    Stmt::Let(v, e) => env.record_let(types, f, *v, e),
                    Stmt::If { cond, then, else_, .. }
                        if matches!(then.last(), Some(Stmt::Break(_))) && else_.is_empty() =>
                    {
                        env.narrow_cond(types, f, *cond, false);
                        if let Some(&r) = env.ints.get(&param)
                            && r.lo >= init_r.lo
                            && r.hi < lim.hi
                        {
                            let lt_root = env
                                .lt_len
                                .iter()
                                .find_map(|(val, root)| (*val == param).then(|| root.clone()));
                            let top = IntRange { lo: init_r.lo, hi: (r.hi + 1).max(init_r.hi) };
                            return Some((idx, param, top, lt_root));
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        None
    }

    /// Detects canonical ascending `for`-loop induction variables (`local = c0; loop { if !(local < bound) { break } ... continuing { local = local + 1 } }`)
    /// and returns `local`'s range at the top of the body, where the exit test reads it:
    /// `IntRange { lo: init.lo, hi: bound_hi }` (or `init.hi`, if more), which holds the value
    /// that ends the loop. Past the test, the test's own narrowing gives `bound_hi - 1`. (A range
    /// of `bound_hi - 1` at the top settled the test itself and erased the loop's exit.)
    pub fn detect_loop_induction(
        &self,
        types: &Types,
        f: &Function,
        body: &[Stmt],
        continuing: &[Stmt],
    ) -> Option<(LocalId, IntRange, Option<PlaceRoot>)> {
        // Continuing block must have a single store `l = l + 1` (plus pure `let`s).
        let (inc_local, step) = find_simple_increment(continuing, &self.ints)?;
        if step != 1 {
            return None;
        }
        // Check `inc_local` is not stored anywhere inside `body`.
        let mut modified_in_body = false;
        visit::walk(body, &mut |s| match s {
            Stmt::Store(Place { root: PlaceRoot::Local(l), .. }, _) if *l == inc_local => {
                modified_in_body = true;
            }
            _ => {}
        });
        if modified_in_body {
            return None;
        }
        let init = *self.local_ints.get(&inc_local)?;
        if init.lo < 0 {
            return None;
        }
        // Look at the top of `body` for the canonical guard `let v = Load(inc_local); let cmp = v < bound; if !cmp { break }`
        // or `let cmp = v >= bound; if cmp { break }`.
        let mut env = self.clone();
        // Before the guard, `inc_local` is at least `init.lo` (upper bound unknown yet).
        let scalar = types.as_scalar(f.locals[inc_local.index()].ty)?;
        let lim = IntRange::of_scalar(scalar)?;
        env.local_ints.insert(inc_local, IntRange { lo: init.lo, hi: lim.hi });
        for s in body {
            match s {
                Stmt::Let(v, e) => env.record_let(types, f, *v, e),
                Stmt::If { cond, then, else_, .. }
                    if matches!(then.last(), Some(Stmt::Break(_))) && else_.is_empty() =>
                {
                    // Guard exits when `cond` is true, so the rest of `body` runs when `!cond`.
                    env.narrow_cond(types, f, *cond, false);
                    let r = *env.local_ints.get(&inc_local)?;
                    // Check if any value loaded from `inc_local` gained a `< ArrayLength(root)` fact.
                    let mut lt_root = None;
                    for &(val, ref root) in &env.lt_len {
                        if env.load_of_local(val) == Some(inc_local) {
                            lt_root = Some(root.clone());
                            break;
                        }
                    }
                    if r.lo >= init.lo && r.hi < lim.hi {
                        let top = IntRange { lo: init.lo, hi: (r.hi + 1).max(init.hi) };
                        return Some((inc_local, top, lt_root));
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }
}

/// Whether every control-flow path through `b` exits the enclosing block (via `Return`, `Break`,
/// `Continue`, or `Trap`). Used for post-dominator narrowing after `if bad { return }`.
pub fn always_exits(b: &[Stmt]) -> bool {
    for s in b {
        match s {
            Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap => return true,
            Stmt::If { then, else_, .. } if always_exits(then) && always_exits(else_) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn find_simple_increment(
    continuing: &[Stmt],
    outer_ints: &FxHashMap<ValueId, IntRange>,
) -> Option<(LocalId, i128)> {
    if continuing.is_empty() {
        return None;
    }
    let mut loads: FxHashMap<ValueId, LocalId> = FxHashMap::default();
    let mut consts: FxHashMap<ValueId, i128> = FxHashMap::default();
    let mut adds: FxHashMap<ValueId, (ValueId, ValueId)> = FxHashMap::default();
    let mut found: Option<(LocalId, i128)> = None;
    let const_of = |v: ValueId, consts: &FxHashMap<ValueId, i128>| -> Option<i128> {
        if let Some(&n) = consts.get(&v) {
            return Some(n);
        }
        outer_ints.get(&v).and_then(|r| (r.lo == r.hi).then_some(r.lo))
    };
    for s in continuing {
        match s {
            Stmt::Let(v, Expr::Load(Place { root: PlaceRoot::Local(l), path }))
                if path.is_empty() =>
            {
                loads.insert(*v, *l);
            }
            Stmt::Let(v, Expr::Const(c)) => {
                if let Some(n) = int_const_val(c) {
                    consts.insert(*v, n);
                }
            }
            Stmt::Let(v, Expr::Binary(BinOp::Add | BinOp::WrappingAdd, a, b)) => {
                adds.insert(*v, (*a, *b));
            }
            Stmt::Store(Place { root: PlaceRoot::Local(l), path }, val) if path.is_empty() => {
                if found.is_some() {
                    return None;
                }
                let &(a, b) = adds.get(val)?;
                if loads.get(&a) == Some(l)
                    && let Some(step) = const_of(b, &consts)
                {
                    found = Some((*l, step));
                } else if loads.get(&b) == Some(l)
                    && let Some(step) = const_of(a, &consts)
                {
                    found = Some((*l, step));
                } else {
                    return None;
                }
            }
            Stmt::Let(..) | Stmt::At(_) => {}
            _ => return None,
        }
    }
    found
}

fn int_const_val(c: &Const) -> Option<i128> {
    Some(match *c {
        Const::I32(x) => i128::from(x),
        Const::U32(x) => i128::from(x),
        Const::I64(x) => i128::from(x),
        Const::U64(x) => i128::from(x),
        Const::Small(_, x) => i128::from(x),
        _ => return None,
    })
}

fn negate_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        other => other,
    }
}

/// A statically proven invalid operation in GPU IR: definite NaN (negative `sqrt`/`inverse_sqrt`,
/// negative `log`/`log2`, out-of-domain `asin`/`acos`, negative `pow` with non-integer exponent,
/// `0.0 / 0.0`, float remainder by `0.0`, literal NaN) or integer division/remainder by zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefiniteNan {
    pub function: String,
    pub at: Option<wrela_diag::Span>,
    pub detail: String,
}

fn has_nan_candidate(body: &[Stmt]) -> bool {
    let mut found = false;
    visit::walk(body, &mut |s| {
        if found {
            return;
        }
        let e = match s {
            Stmt::Let(_, e) | Stmt::Eval(e) => e,
            _ => return,
        };
        found = match e {
            Expr::Const(Const::F32(x)) => x.is_nan(),
            Expr::Const(Const::F16(x)) => x.is_nan(),
            Expr::Const(Const::F64(x)) => x.is_nan(),
            Expr::Builtin(
                Builtin::Sqrt
                | Builtin::InverseSqrt
                | Builtin::Log
                | Builtin::Log2
                | Builtin::Asin
                | Builtin::Acos
                | Builtin::Pow,
                _,
            ) => true,
            Expr::Binary(BinOp::Div | BinOp::Rem, _, _) => true,
            _ => false,
        };
    });
    found
}

/// Walks every function of a flattened GPU module with flow-sensitive interval analysis and
/// reports operations that definitely produce NaN or perform integer division/remainder by zero.
///
/// Finite non-zero float division by zero (`±c / 0.0`) and `log(0.0)` produce IEEE `±inf`, not
/// NaN, so they are not flagged.
pub fn find_definite_nans(m: &Module) -> Vec<DefiniteNan> {
    let mut out = Vec::new();
    for f in &m.functions {
        if !has_nan_candidate(&f.body) {
            continue;
        }
        let mut checker = NanChecker {
            m,
            f,
            env: FlowEnv::new(),
            half: FxHashMap::default(),
            here: None,
            out: &mut out,
        };
        checker.block(&f.body);
    }
    out
}

/// Semi-bounded float interval `[lo, hi]` where `lo` may be `-inf` and `hi` may be `+inf`.
#[derive(Clone, Copy, Debug)]
struct HalfRange {
    lo: f64,
    hi: f64,
}

struct NanChecker<'a> {
    m: &'a Module,
    f: &'a Function,
    env: FlowEnv,
    half: FxHashMap<ValueId, HalfRange>,
    here: Option<wrela_diag::Span>,
    out: &'a mut Vec<DefiniteNan>,
}

impl<'a> NanChecker<'a> {
    fn range_of(&self, v: ValueId) -> Option<HalfRange> {
        if let Some((lo, hi)) = self.env.float_of(v) {
            return Some(HalfRange { lo, hi });
        }
        if let Some(&h) = self.half.get(&v) {
            return Some(h);
        }
        if self.env.is_nonneg_float(v) {
            return Some(HalfRange { lo: 0.0, hi: f64::INFINITY });
        }
        None
    }

    fn record_half(&mut self, v: ValueId, e: &Expr) {
        if let Some((lo, hi)) = self.env.float_of(v) {
            self.half.insert(v, HalfRange { lo, hi });
            return;
        }
        let r = match e {
            Expr::Unary(UnOp::Neg, x) => self.range_of(*x).map(|h| HalfRange { lo: -h.hi, hi: -h.lo }),
            Expr::Binary(BinOp::Add, a, b) => match (self.range_of(*a), self.range_of(*b)) {
                (Some(a), Some(b)) => {
                    let lo = if a.lo.is_finite() && b.lo.is_finite() { a.lo + b.lo } else { f64::NEG_INFINITY };
                    let hi = if a.hi.is_finite() && b.hi.is_finite() { a.hi + b.hi } else { f64::INFINITY };
                    Some(HalfRange { lo, hi })
                }
                _ => None,
            },
            Expr::Binary(BinOp::Sub, a, b) => match (self.range_of(*a), self.range_of(*b)) {
                (Some(a), Some(b)) => {
                    let lo = if a.lo.is_finite() && b.hi.is_finite() { a.lo - b.hi } else { f64::NEG_INFINITY };
                    let hi = if a.hi.is_finite() && b.lo.is_finite() { a.hi - b.lo } else { f64::INFINITY };
                    Some(HalfRange { lo, hi })
                }
                _ => None,
            },
            Expr::Binary(BinOp::Mul, a, b) => match (self.range_of(*a), self.range_of(*b)) {
                (Some(a), Some(b)) if a.lo > 0.0 && b.lo > 0.0 => {
                    let lo = a.lo * b.lo;
                    let hi = if a.hi.is_finite() && b.hi.is_finite() { a.hi * b.hi } else { f64::INFINITY };
                    Some(HalfRange { lo, hi })
                }
                _ => None,
            },
            Expr::Builtin(Builtin::Sqrt, xs) if xs.len() == 1 => {
                self.range_of(xs[0]).filter(|h| h.lo >= 0.0).map(|h| HalfRange {
                    lo: h.lo.sqrt(),
                    hi: if h.hi.is_finite() { h.hi.sqrt() } else { f64::INFINITY },
                })
            }
            Expr::Builtin(Builtin::Min, xs) if xs.len() == 2 => {
                match (self.range_of(xs[0]), self.range_of(xs[1])) {
                    (Some(a), Some(b)) => Some(HalfRange { lo: a.lo.min(b.lo), hi: a.hi.min(b.hi) }),
                    (Some(a), None) => Some(HalfRange { lo: f64::NEG_INFINITY, hi: a.hi }),
                    (None, Some(b)) => Some(HalfRange { lo: f64::NEG_INFINITY, hi: b.hi }),
                    (None, None) => None,
                }
            }
            Expr::Builtin(Builtin::Max, xs) if xs.len() == 2 => {
                match (self.range_of(xs[0]), self.range_of(xs[1])) {
                    (Some(a), Some(b)) => Some(HalfRange { lo: a.lo.max(b.lo), hi: a.hi.max(b.hi) }),
                    (Some(a), None) => Some(HalfRange { lo: a.lo, hi: f64::INFINITY }),
                    (None, Some(b)) => Some(HalfRange { lo: b.lo, hi: f64::INFINITY }),
                    (None, None) => None,
                }
            }
            Expr::Splat(x, _) | Expr::Extract(x, _) | Expr::Swizzle(x, _) => self.range_of(*x),
            _ if self.env.is_nonneg_float(v) => Some(HalfRange { lo: 0.0, hi: f64::INFINITY }),
            _ => None,
        };
        if let Some(h) = r {
            self.half.insert(v, h);
        }
    }

    fn report(&mut self, detail: String) {
        self.out.push(DefiniteNan {
            function: self.f.name.clone(),
            at: self.here,
            detail,
        });
    }

    fn check_expr(&mut self, e: &Expr) {
        match e {
            Expr::Const(Const::F32(x)) if x.is_nan() => {
                self.report("constant f32 NaN".into());
            }
            Expr::Const(Const::F16(x)) if x.is_nan() => {
                self.report("constant f16 NaN".into());
            }
            Expr::Const(Const::F64(x)) if x.is_nan() => {
                self.report("constant f64 NaN".into());
            }
            Expr::Builtin(Builtin::Sqrt | Builtin::InverseSqrt, xs) if xs.len() == 1 => {
                if let Some(r) = self.range_of(xs[0])
                    && r.hi < 0.0
                {
                    self.report(format!(
                        "`sqrt` of a strictly negative operand (upper bound {:.6})",
                        r.hi
                    ));
                }
            }
            Expr::Builtin(Builtin::Log | Builtin::Log2, xs) if xs.len() == 1 => {
                if let Some(r) = self.range_of(xs[0])
                    && r.hi < 0.0
                {
                    self.report(format!(
                        "`log` of a strictly negative operand (upper bound {:.6})",
                        r.hi
                    ));
                }
            }
            Expr::Builtin(Builtin::Asin | Builtin::Acos, xs) if xs.len() == 1 => {
                if let Some(r) = self.range_of(xs[0])
                    && (r.lo > 1.0 || r.hi < -1.0)
                {
                    self.report(format!(
                        "inverse trig operand outside [-1, 1] (proven [{:.6}, {:.6}])",
                        r.lo, r.hi
                    ));
                }
            }
            Expr::Builtin(Builtin::Pow, xs) if xs.len() == 2 => {
                if let (Some(base), Some(exp)) = (self.range_of(xs[0]), self.range_of(xs[1]))
                    && base.hi < 0.0
                    && (exp.lo - exp.hi).abs() < 1e-12
                    && (exp.lo.fract()).abs() > 1e-9
                {
                    self.report(format!(
                        "`pow` of a negative base (<= {:.6}) to non-integer exponent {:.6}",
                        base.hi, exp.lo
                    ));
                }
            }
            Expr::Binary(BinOp::Div, a, b) => {
                let ty = self.f.value_ty(*b);
                let scalar = match self.m.types.get(ty) {
                    TypeDef::Scalar(s) | TypeDef::Vector(s, _) => Some(*s),
                    _ => None,
                };
                if let Some(s) = scalar {
                    if s.is_float() {
                        if let (Some(ra), Some(rb)) = (self.range_of(*a), self.range_of(*b))
                            && ra.lo == 0.0
                            && ra.hi == 0.0
                            && rb.lo == 0.0
                            && rb.hi == 0.0
                        {
                            self.report("float 0.0 / 0.0 produces NaN".into());
                        }
                    } else if s.is_int()
                        && let Some(rb) = self.env.int_of(&self.m.types, self.f, *b)
                        && rb.lo == 0
                        && rb.hi == 0
                    {
                        self.report("integer division by zero".into());
                    }
                }
            }
            Expr::Binary(BinOp::Rem, _, b) => {
                let ty = self.f.value_ty(*b);
                let scalar = match self.m.types.get(ty) {
                    TypeDef::Scalar(s) | TypeDef::Vector(s, _) => Some(*s),
                    _ => None,
                };
                if let Some(s) = scalar {
                    if s.is_float() {
                        if let Some(rb) = self.range_of(*b)
                            && rb.lo == 0.0
                            && rb.hi == 0.0
                        {
                            self.report("float remainder by zero produces NaN".into());
                        }
                    } else if s.is_int()
                        && let Some(rb) = self.env.int_of(&self.m.types, self.f, *b)
                        && rb.lo == 0
                        && rb.hi == 0
                    {
                        self.report("integer remainder by zero".into());
                    }
                }
            }
            _ => {}
        }
    }

    /// Whether narrowing `cond` to `truth` is statically contradictory (making that path unreachable).
    fn cond_impossible(&self, cond: ValueId, truth: bool) -> bool {
        let Some(defs) = self.env.defs.as_deref() else {
            return false;
        };
        if let Some(&inner) = defs.not_defs.get(&cond) {
            return self.cond_impossible(inner, !truth);
        }
        if let Some(&(op, a, b)) = defs.bool_defs.get(&cond) {
            if (op == BinOp::And && truth) || (op == BinOp::Or && !truth) {
                return self.cond_impossible(a, truth) || self.cond_impossible(b, truth);
            }
            return false;
        }
        let Some(&(op, a, b)) = defs.cmp_defs.get(&cond) else {
            return false;
        };
        let eff = if truth { op } else { negate_cmp(op) };
        let (Some(fa), Some(fb)) = (self.range_of(a), self.range_of(b)) else {
            return false;
        };
        match eff {
            BinOp::Lt => fa.lo >= fb.hi,
            BinOp::Le => fa.lo > fb.hi,
            BinOp::Gt => fa.hi <= fb.lo,
            BinOp::Ge => fa.hi < fb.lo,
            BinOp::Eq => fa.hi < fb.lo || fb.hi < fa.lo,
            BinOp::Ne => fa.lo == fa.hi && fb.lo == fb.hi && fa.lo == fb.lo,
            _ => false,
        }
    }

    fn block(&mut self, body: &[Stmt]) {
        for s in body {
            match s {
                Stmt::At(span) => self.here = Some(*span),
                Stmt::Let(v, e) => {
                    self.check_expr(e);
                    self.env.record_let(&self.m.types, self.f, *v, e);
                    self.record_half(*v, e);
                }
                Stmt::Eval(e) => self.check_expr(e),
                Stmt::Store(p, v) => {
                    self.env.record_store(&self.m.types, self.f, p, *v);
                }
                Stmt::If { cond, then, else_, .. } => {
                    let then_impossible = self.cond_impossible(*cond, true);
                    let else_impossible = self.cond_impossible(*cond, false);
                    let saved_here = self.here;

                    if !then_impossible && !then.is_empty() {
                        let saved_env = self.env.clone();
                        let saved_half = self.half.clone();
                        self.env.narrow_cond(&self.m.types, self.f, *cond, true);
                        self.block(then);
                        self.env = saved_env;
                        self.half = saved_half;
                        self.here = saved_here;
                    }
                    let then_exits = then_impossible || always_exits(then);

                    if !else_impossible && !else_.is_empty() {
                        let saved_env = self.env.clone();
                        let saved_half = self.half.clone();
                        self.env.narrow_cond(&self.m.types, self.f, *cond, false);
                        self.block(else_);
                        self.env = saved_env;
                        self.half = saved_half;
                        self.here = saved_here;
                    }
                    let else_exits = else_impossible || always_exits(else_);

                    self.env.havoc_written(self.m, then);
                    if !else_.is_empty() {
                        self.env.havoc_written(self.m, else_);
                    }
                    if then_exits && else_exits {
                        break;
                    } else if then_exits {
                        if self.cond_impossible(*cond, false) {
                            break;
                        }
                        self.env.narrow_cond(&self.m.types, self.f, *cond, false);
                    } else if else_exits {
                        if self.cond_impossible(*cond, true) {
                            break;
                        }
                        self.env.narrow_cond(&self.m.types, self.f, *cond, true);
                    }
                }
                Stmt::Loop { body, continuing, .. } => {
                    self.env.havoc_written(self.m, body);
                    if !continuing.is_empty() {
                        self.env.havoc_written(self.m, continuing);
                    }
                    let saved_env = self.env.clone();
                    let saved_half = self.half.clone();
                    self.block(body);
                    // `continue` inside `body` jumps straight to `continuing`, bypassing any
                    // post-dominator narrowings after `if c { continue }`, so analyze
                    // `continuing` from the havoced loop-head environment.
                    if continuing.is_empty() {
                        self.env = saved_env;
                        self.half = saved_half;
                    } else {
                        self.env = saved_env.clone();
                        self.half = saved_half.clone();
                        self.block(continuing);
                        self.env = saved_env;
                        self.half = saved_half;
                    }
                }
                Stmt::Yield(_) | Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap => break,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_floor_of_a_clamp_is_bounded_and_a_load_is_not() {
        let mut f = Function::new("f", Vec::new(), None);
        let v = ValueId;
        let l = LocalId(0);
        f.body = vec![
            Stmt::Let(v(0), Expr::Load(Place::local(l))),
            Stmt::Let(v(1), Expr::Const(Const::F32(0.0))),
            Stmt::Let(v(2), Expr::Const(Const::F32(7.9999))),
            Stmt::Let(v(3), Expr::Builtin(Builtin::Clamp, vec![v(0), v(1), v(2)])),
            Stmt::Let(v(4), Expr::Builtin(Builtin::Floor, vec![v(3)])),
            Stmt::Let(v(5), Expr::Binary(BinOp::Mul, v(4), v(2))),
        ];
        let mut r = Ranges::new(&f);
        assert!(r.of(v(0)).is_none());
        assert!(r.within(v(4), 0.0, 7.0));
        assert!(!r.within(v(4), 0.0, 6.0));
        assert!(r.within(v(5), -0.001, 56.0));
        assert!(!r.within(v(5), -0.001, 55.0));
    }

    #[test]
    fn a_bounded_function_of_an_unbounded_float_has_no_range() {
        // `sin`, `cos`, `atan`, `sign`, `fract` and `smoothstep` of a load (which may be a NaN or an
        // infinity) have no range, so no guard after them is erased; of a clamp, they do.
        let mut f = Function::new("f", Vec::new(), None);
        let v = ValueId;
        let l = LocalId(0);
        let mut body = vec![
            Stmt::Let(v(0), Expr::Load(Place::local(l))),
            Stmt::Let(v(1), Expr::Const(Const::F32(-4.0))),
            Stmt::Let(v(2), Expr::Const(Const::F32(4.0))),
            Stmt::Let(v(3), Expr::Builtin(Builtin::Clamp, vec![v(0), v(1), v(2)])),
        ];
        let ops = [Builtin::Sin, Builtin::Cos, Builtin::Atan, Builtin::Sign, Builtin::Fract];
        for (k, b) in ops.iter().enumerate() {
            let k = k as u32;
            body.push(Stmt::Let(v(10 + k), Expr::Builtin(*b, vec![v(0)])));
            body.push(Stmt::Let(v(20 + k), Expr::Builtin(*b, vec![v(3)])));
        }
        body.push(Stmt::Let(v(30), Expr::Builtin(Builtin::Smoothstep, vec![v(1), v(2), v(0)])));
        body.push(Stmt::Let(v(31), Expr::Builtin(Builtin::Smoothstep, vec![v(1), v(2), v(3)])));
        body.push(Stmt::Let(v(32), Expr::Builtin(Builtin::Step, vec![v(1), v(0)])));
        f.body = body;
        let mut r = Ranges::new(&f);
        for k in 0..ops.len() as u32 {
            assert!(r.of(v(10 + k)).is_none(), "{:?} of a load has a range", ops[k as usize]);
            assert!(r.within(v(20 + k), -1.58, 1.58), "{:?} of a clamp has none", ops[k as usize]);
        }
        assert!(r.of(v(30)).is_none());
        assert!(r.within(v(31), 0.0, 1.0));
        assert!(r.within(v(32), 0.0, 1.0));
    }

    #[test]
    fn flow_env_proves_bitmask_modulo_and_storage_guard_in_bounds() {
        let mut m = Module::default();
        let u32_ty = m.types.u32();
        let bool_ty = m.types.bool();
        let buf = m.add_resource(Resource {
            name: "buf".into(),
            binding: 0,
            kind: ResourceKind::StorageReadWrite,
            ty: u32_ty,
        });
        let mut f = Function::new("k", vec![Param::value("id", u32_ty)], None);
        let mut body = Vec::new();
        let id = f.let_(&mut body, u32_ty, Expr::Param(0));
        let mask = f.let_(&mut body, u32_ty, Expr::Const(Const::U32(7)));
        let masked = f.let_(&mut body, u32_ty, Expr::Binary(BinOp::BitAnd, id, mask));
        let len =
            f.let_(&mut body, u32_ty, Expr::ArrayLength(Place::root(PlaceRoot::Resource(buf))));
        let oob = f.let_(&mut body, bool_ty, Expr::Binary(BinOp::Ge, id, len));
        let mut env = FlowEnv::new();
        for s in &body {
            if let Stmt::Let(v, e) = s {
                env.record_let(&m.types, &f, *v, e);
            }
        }
        assert!(env.in_const_bounds(&m.types, &f, masked, 8));
        assert!(!env.in_const_bounds(&m.types, &f, masked, 7));
        assert!(!env.in_storage_bounds(&m.types, &f, id, &PlaceRoot::Resource(buf)));
        // After `if id >= len { return }`, `oob` is false => `id < len`!
        env.narrow_cond(&m.types, &f, oob, false);
        assert!(env.in_storage_bounds(&m.types, &f, id, &PlaceRoot::Resource(buf)));
    }

    #[test]
    fn find_definite_nans_catches_negative_sqrt_log_zero_div_zero_and_stale_load() {
        let mut m = Module::default();
        let f32_ty = m.types.f32();
        let u32_ty = m.types.u32();
        let bool_ty = m.types.bool();
        let mut f = Function::new("bad", vec![Param::value("x", f32_ty)], None);
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32_ty, Expr::Param(0));
        let abs_x = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Abs, vec![x]));
        let neg_abs = f.let_(&mut body, f32_ty, Expr::Unary(UnOp::Neg, abs_x));
        let one = f.let_(&mut body, f32_ty, Expr::Const(Const::F32(1.0)));
        let two = f.let_(&mut body, f32_ty, Expr::Const(Const::F32(2.0)));
        let zero = f.let_(&mut body, f32_ty, Expr::Const(Const::F32(0.0)));
        let strictly_neg = f.let_(&mut body, f32_ty, Expr::Binary(BinOp::Sub, neg_abs, one));
        let _bad_sqrt = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Sqrt, vec![strictly_neg]));
        let _bad_log = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Log, vec![strictly_neg]));
        let _bad_div = f.let_(&mut body, f32_ty, Expr::Binary(BinOp::Div, zero, zero));
        let _bad_rem = f.let_(&mut body, f32_ty, Expr::Binary(BinOp::Rem, x, zero));
        // IEEE infinities (`2.0 / 0.0`, `1.0 / 0.0`, `log(0.0)`) are NOT NaN and must not be flagged.
        let _inf1 = f.let_(&mut body, f32_ty, Expr::Binary(BinOp::Div, one, zero));
        let _inf2 = f.let_(&mut body, f32_ty, Expr::Binary(BinOp::Div, two, zero));
        let _neg_inf = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Log, vec![zero]));
        // Guarded `sqrt(max(strictly_neg, 0.0))` must NOT be flagged.
        let safe = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Max, vec![strictly_neg, zero]));
        let _ok_sqrt = f.let_(&mut body, f32_ty, Expr::Builtin(Builtin::Sqrt, vec![safe]));
        f.body = body;
        m.add_function(f);

        let nans = find_definite_nans(&m);
        assert_eq!(nans.len(), 4, "expected 4 definite NaNs, got {nans:?}");
        assert!(nans[0].detail.contains("sqrt"));
        assert!(nans[1].detail.contains("log"));
        assert!(nans[2].detail.contains("0.0 / 0.0"));
        assert!(nans[3].detail.contains("remainder by zero"));

        // Verify stale `load_of` is invalidated by `record_store`: narrowing an old load must NOT
        // overwrite the updated local's range.
        let mut g = Function::new("stale", Vec::new(), None);
        let loc = g.new_local("i", u32_ty);
        let mut gbody = Vec::new();
        let c0 = g.let_(&mut gbody, u32_ty, Expr::Const(Const::U32(0)));
        let c5 = g.let_(&mut gbody, u32_ty, Expr::Const(Const::U32(5)));
        let c10 = g.let_(&mut gbody, u32_ty, Expr::Const(Const::U32(10)));
        gbody.push(Stmt::Store(Place::local(loc), c0));
        let old = g.let_(&mut gbody, u32_ty, Expr::Load(Place::local(loc)));
        gbody.push(Stmt::Store(Place::local(loc), c10));
        let cmp = g.let_(&mut gbody, bool_ty, Expr::Binary(BinOp::Lt, old, c5));
        let mut env = FlowEnv::new();
        for s in &gbody {
            match s {
                Stmt::Let(v, e) => env.record_let(&m.types, &g, *v, e),
                Stmt::Store(p, v) => env.record_store(&m.types, &g, p, *v),
                _ => {}
            }
        }
        env.narrow_cond(&m.types, &g, cmp, true);
        let cur = g.let_(&mut gbody, u32_ty, Expr::Load(Place::local(loc)));
        env.record_let(&m.types, &g, cur, &Expr::Load(Place::local(loc)));
        let cur_r = env.int_of(&m.types, &g, cur);
        assert_eq!(cur_r, Some(IntRange::point(10)));
    }
}
