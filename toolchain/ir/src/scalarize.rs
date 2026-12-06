//! Vectors whose components aren't `f32`s, on the CPU (language.md §4): operations that may trap
//! on integer overflow (or operate on `f64` vectors) are expanded a component at a time as scalar
//! code so integer overflow checks match scalar semantics. Operations on `vec2/3/4<i32>` and
//! `vec2/3/4<u32>` that [`ranges::FlowEnv`] proves overflow-free (or that never trap: bitwise ops,
//! wrapping ops, `min`, `max`, `clamp`, `splat`, `swizzle`, `AllEqual`) stay as native vector ops
//! so the WASM backend emits native `i32x4` SIMD instructions.

use crate::ranges::FlowEnv;
use crate::*;

/// Expands potentially-trapping integer vector ops and `f64` vector arithmetic in every function
/// of a CPU module into scalar arithmetic on their components, keeping proven overflow-free
/// `i32`/`u32` vector operations intact for native WASM `i32x4` SIMD.
pub fn scalarize_vectors(m: &mut Module) {
    for i in 0..m.functions.len() {
        scalarize_function(m, i, true);
    }
}

/// Expands non-`f32` vector arithmetic only in the specified function indices of `m`.
pub fn scalarize_vectors_in(m: &mut Module, indices: &[usize]) {
    for &i in indices {
        if i < m.functions.len() {
            scalarize_function(m, i, true);
        }
    }
}

/// Unconditionally expands all non-`f32` vector arithmetic (used by the non-SIMD WASM fallback).
pub fn scalarize_all_non_f32(m: &mut Module) {
    for i in 0..m.functions.len() {
        scalarize_function(m, i, false);
    }
}

fn scalarize_function(m: &mut Module, i: usize, keep_safe_i32x4: bool) {
    if !m.functions[i].values.iter().any(|&t| other_vector(m, t).is_some()) {
        return;
    }
    let mut f = std::mem::take(&mut m.functions[i]);
    let body = std::mem::take(&mut f.body);
    let mut out = Vec::with_capacity(body.len());
    if keep_safe_i32x4 {
        let mut env = FlowEnv::new();
        scalarize_block(m, &mut f, body, &mut env, &mut out);
    } else {
        scalarize_block_plain(m, &mut f, body, &mut out);
    }
    f.body = out;
    m.functions[i] = f;
}

/// Scalarizes every non-`f32` vector op unconditionally without maintaining a `FlowEnv`.
fn scalarize_block_plain(m: &mut Module, f: &mut Function, stmts: Block, out: &mut Block) {
    for s in stmts {
        match s {
            Stmt::Let(v, e) => {
                if !scalarize_let(m, f, v, &e, out) {
                    out.push(Stmt::Let(v, e));
                }
            }
            Stmt::If { cond, then, else_, results } => {
                let mut then_out = Vec::with_capacity(then.len());
                scalarize_block_plain(m, f, then, &mut then_out);
                let mut else_out = Vec::with_capacity(else_.len());
                if !else_.is_empty() {
                    scalarize_block_plain(m, f, else_, &mut else_out);
                }
                out.push(Stmt::If { cond, then: then_out, else_: else_out, results });
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                let mut body_out = Vec::with_capacity(body.len());
                scalarize_block_plain(m, f, body, &mut body_out);
                let mut cont_out = Vec::with_capacity(continuing.len());
                if !continuing.is_empty() {
                    scalarize_block_plain(m, f, continuing, &mut cont_out);
                }
                out.push(Stmt::Loop { iter_args, body: body_out, continuing: cont_out, results });
            }
            other => out.push(other),
        }
    }
}

fn scalarize_block(
    m: &mut Module,
    f: &mut Function,
    stmts: Block,
    env: &mut FlowEnv,
    out: &mut Block,
) {
    for s in stmts {
        match s {
            Stmt::Let(v, e) => {
                if can_keep_int_simd(m, f, env, v, &e) {
                    env.record_let(&m.types, f, v, &e);
                    out.push(Stmt::Let(v, e));
                } else {
                    let start = out.len();
                    if !scalarize_let(m, f, v, &e, out) {
                        env.record_let(&m.types, f, v, &e);
                        out.push(Stmt::Let(v, e));
                    } else {
                        for emitted in &out[start..] {
                            if let Stmt::Let(ev, ee) = emitted {
                                env.record_let(&m.types, f, *ev, ee);
                            }
                        }
                    }
                }
            }
            Stmt::Store(p, v) => {
                env.record_store(&m.types, f, &p, v);
                out.push(Stmt::Store(p, v));
            }
            Stmt::If { cond, then, else_, results } => {
                let mut then_env = env.clone();
                then_env.narrow_cond(&m.types, f, cond, true);
                let mut then_out = Vec::with_capacity(then.len());
                scalarize_block(m, f, then, &mut then_env, &mut then_out);

                let then_exits = ranges::always_exits(&then_out);
                if else_.is_empty() {
                    if then_exits {
                        env.narrow_cond(&m.types, f, cond, false);
                    } else {
                        env.havoc_written(m, &then_out);
                    }
                    out.push(Stmt::If { cond, then: then_out, else_, results });
                } else {
                    let mut else_env = env.clone();
                    else_env.narrow_cond(&m.types, f, cond, false);
                    let mut else_out = Vec::with_capacity(else_.len());
                    scalarize_block(m, f, else_, &mut else_env, &mut else_out);

                    let else_exits = ranges::always_exits(&else_out);
                    if then_exits && !else_exits {
                        *env = else_env;
                    } else if else_exits && !then_exits {
                        *env = then_env;
                    } else {
                        env.havoc_written(m, &then_out);
                        env.havoc_written(m, &else_out);
                    }
                    out.push(Stmt::If { cond, then: then_out, else_: else_out, results });
                }
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                let ind = if continuing.is_empty() {
                    None
                } else {
                    env.detect_loop_induction(&m.types, f, &body, &continuing)
                };
                env.havoc_written(m, &body);
                if !continuing.is_empty() {
                    env.havoc_written(m, &continuing);
                }
                let mut body_env = env.clone();
                if let Some((loc, range, _)) = ind {
                    body_env.set_local_int(loc, range);
                }
                let mut body_out = Vec::with_capacity(body.len());
                scalarize_block(m, f, body, &mut body_env, &mut body_out);
                let cont_out = if continuing.is_empty() {
                    continuing
                } else {
                    let mut cont_out = Vec::with_capacity(continuing.len());
                    scalarize_block(m, f, continuing, &mut body_env, &mut cont_out);
                    cont_out
                };
                out.push(Stmt::Loop { iter_args, body: body_out, continuing: cont_out, results });
            }
            other => out.push(other),
        }
    }
}

/// Whether `let v = e` is an `i32`/`u32` vector operation proven overflow-free by `env` that the
/// WASM backend can execute directly with native `i32x4` SIMD instructions.
fn can_keep_int_simd(
    m: &Module,
    f: &Function,
    env: &FlowEnv,
    v: ValueId,
    e: &Expr,
) -> bool {
    let vt = f.value_ty(v);
    let result = match *m.types.get(vt) {
        TypeDef::Vector(s @ (Scalar::I32 | Scalar::U32), n) if (2..=4).contains(&n) => Some(s),
        _ => None,
    };
    let s = match e {
        Expr::Builtin(Builtin::AllEqual, args) => {
            match args.first().map(|&a| m.types.get(f.value_ty(a))) {
                Some(&TypeDef::Vector(s @ (Scalar::I32 | Scalar::U32), n))
                    if (2..=4).contains(&n) =>
                {
                    s
                }
                _ => return false,
            }
        }
        _ => match result {
            Some(s) => s,
            None => return false,
        },
    };
    // Ensure operands don't mix scalar types (e.g., conversions stay scalarized).
    match e {
        Expr::Convert(..) => return false,
        Expr::Binary(_, a, b) => {
            let sa = m.types.element_scalar(f.value_ty(*a));
            let sb = m.types.element_scalar(f.value_ty(*b));
            if sa != Some(s) || sb != Some(s) {
                return false;
            }
        }
        Expr::Unary(_, a) | Expr::Splat(a, _) | Expr::Swizzle(a, _) => {
            if m.types.element_scalar(f.value_ty(*a)) != Some(s) {
                return false;
            }
        }
        Expr::Builtin(_, args) => {
            if !args.iter().all(|&a| m.types.element_scalar(f.value_ty(a)) == Some(s)) {
                return false;
            }
        }
        _ => return false,
    }
    env.is_overflow_free_int_op(&m.types, f, s, e)
}

/// A vector type whose components aren't `f32`s: its component and size.
fn other_vector(m: &Module, t: TypeId) -> Option<(Scalar, u8)> {
    match *m.types.get(t) {
        TypeDef::Vector(s, n) if s != Scalar::F32 => Some((s, n)),
        _ => None,
    }
}

struct Emit<'a> {
    m: &'a mut Module,
    f: &'a mut Function,
    out: &'a mut Block,
}

impl Emit<'_> {
    fn let_(&mut self, t: TypeId, e: Expr) -> ValueId {
        self.f.let_(self.out, t, e)
    }

    /// Component `i` of `x`, or `x` itself if it's a scalar.
    fn comp(&mut self, x: ValueId, i: u32) -> ValueId {
        let t = self.f.value_ty(x);
        match *self.m.types.get(t) {
            TypeDef::Vector(s, _) => {
                let ct = self.m.types.scalar(s);
                self.let_(ct, Expr::Extract(x, i))
            }
            _ => x,
        }
    }

    /// `f(i)` for each component of an `n`-vector of `s`.
    fn each(
        &mut self,
        s: Scalar,
        n: u8,
        mut f: impl FnMut(&mut Self, u32) -> Expr,
    ) -> Vec<ValueId> {
        let ct = self.m.types.scalar(s);
        (0..u32::from(n))
            .map(|i| {
                let e = f(self, i);
                self.let_(ct, e)
            })
            .collect()
    }

    /// `op` of each pair of components of `a` and `b`, of type `t`, joined by `join` in order.
    fn fold(
        &mut self,
        a: ValueId,
        b: ValueId,
        n: u8,
        t: TypeId,
        op: BinOp,
        join: BinOp,
    ) -> ValueId {
        let mut acc = None;
        for i in 0..u32::from(n) {
            let (x, y) = (self.comp(a, i), self.comp(b, i));
            let p = self.let_(t, Expr::Binary(op, x, y));
            acc = Some(match acc {
                None => p,
                Some(acc) => self.let_(t, Expr::Binary(join, acc, p)),
            });
        }
        acc.expect("a vector has components")
    }

    /// The sum of the components' products of `a` and `b`, in order: WGSL's `dot`.
    fn dot(&mut self, a: ValueId, b: ValueId, s: Scalar, n: u8) -> ValueId {
        let ct = self.m.types.scalar(s);
        self.fold(a, b, n, ct, BinOp::Mul, BinOp::Add)
    }
}

/// Expands `let v = e` into scalar code if it computes with a vector whose components aren't
/// `f32`s; whether it did.
fn scalarize_let(m: &mut Module, f: &mut Function, v: ValueId, e: &Expr, out: &mut Block) -> bool {
    let vt = f.value_ty(v);
    let result = other_vector(m, vt);
    let operand = |x: ValueId| other_vector(m, f.value_ty(x));
    let found = match e {
        Expr::Binary(_, a, b) => result.or_else(|| operand(*a)).or_else(|| operand(*b)),
        Expr::Unary(_, x) | Expr::Convert(x, _) | Expr::Swizzle(x, _) => {
            result.or_else(|| operand(*x))
        }
        Expr::Splat(..) => result,
        Expr::Builtin(_, args) => args.iter().find_map(|&a| operand(a)).or(result),
        _ => None,
    };
    let Some((s, n)) = found else { return false };
    let mut em = Emit { m, f, out };
    let e = match e {
        // A comparison of vectors is `AllEqual`'s: only arithmetic here.
        Expr::Binary(op, a, b) => {
            let parts = em.each(s, n, |em, i| Expr::Binary(*op, em.comp(*a, i), em.comp(*b, i)));
            Expr::Construct(vt, parts)
        }
        Expr::Unary(op, a) => {
            let parts = em.each(s, n, |em, i| Expr::Unary(*op, em.comp(*a, i)));
            Expr::Construct(vt, parts)
        }
        // To or from another vector: each component converted.
        Expr::Convert(x, to) => {
            let parts = em.each(*to, n, |em, i| Expr::Convert(em.comp(*x, i), *to));
            Expr::Construct(vt, parts)
        }
        Expr::Splat(x, k) => Expr::Construct(vt, vec![*x; usize::from(*k)]),
        Expr::Swizzle(x, cs) => {
            let parts = cs.iter().map(|&c| em.comp(*x, u32::from(c))).collect();
            Expr::Construct(vt, parts)
        }
        Expr::Builtin(b, args) if b.is_elementwise() => {
            let parts = em.each(s, n, |em, i| {
                Expr::Builtin(*b, args.iter().map(|&a| em.comp(a, i)).collect())
            });
            Expr::Construct(vt, parts)
        }
        // A scalar: the sum's last statement defines `v` itself.
        Expr::Builtin(Builtin::Dot, args) => {
            let d = em.dot(args[0], args[1], s, n);
            rename_last(em.out, d, v);
            return true;
        }
        Expr::Builtin(Builtin::AllEqual, args) => {
            let bt = em.m.types.bool();
            let all = em.fold(args[0], args[1], n, bt, BinOp::Eq, BinOp::And);
            rename_last(em.out, all, v);
            return true;
        }
        // f64 vectors' geometry.
        Expr::Builtin(Builtin::Length, args) => {
            let d = em.dot(args[0], args[0], s, n);
            Expr::Builtin(Builtin::Sqrt, vec![d])
        }
        Expr::Builtin(Builtin::Distance, args) => {
            let parts = em.each(s, n, |em, i| {
                Expr::Binary(BinOp::Sub, em.comp(args[0], i), em.comp(args[1], i))
            });
            let diff_t = em.f.value_ty(args[0]);
            let diff = em.let_(diff_t, Expr::Construct(diff_t, parts));
            let d = em.dot(diff, diff, s, n);
            Expr::Builtin(Builtin::Sqrt, vec![d])
        }
        Expr::Builtin(Builtin::Normalize, args) => {
            let d = em.dot(args[0], args[0], s, n);
            let ct = em.m.types.scalar(s);
            let len = em.let_(ct, Expr::Builtin(Builtin::Sqrt, vec![d]));
            let parts = em.each(s, n, |em, i| Expr::Binary(BinOp::Div, em.comp(args[0], i), len));
            Expr::Construct(vt, parts)
        }
        Expr::Builtin(Builtin::Cross, args) => {
            let ct = em.m.types.scalar(s);
            let (a, b) = (args[0], args[1]);
            let c: [ValueId; 3] = std::array::from_fn(|i| em.comp(a, i as u32));
            let d: [ValueId; 3] = std::array::from_fn(|i| em.comp(b, i as u32));
            let part = |em: &mut Emit, i: usize, j: usize| {
                let p = em.let_(ct, Expr::Binary(BinOp::Mul, c[i], d[j]));
                let q = em.let_(ct, Expr::Binary(BinOp::Mul, c[j], d[i]));
                em.let_(ct, Expr::Binary(BinOp::Sub, p, q))
            };
            let parts = vec![part(&mut em, 1, 2), part(&mut em, 2, 0), part(&mut em, 0, 1)];
            Expr::Construct(vt, parts)
        }
        _ => return false,
    };
    em.out.push(Stmt::Let(v, e));
    true
}

/// Makes the last statement, which defines `from`, define `to` instead.
fn rename_last(out: &mut Block, from: ValueId, to: ValueId) {
    if let Some(Stmt::Let(v, _)) = out.last_mut()
        && *v == from
    {
        *v = to;
    }
}
