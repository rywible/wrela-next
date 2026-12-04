//! Affine arithmetic, first order with one error term (Stolfi and de Figueiredo, "Self-validated
//! numerical methods and applications", 1997; the reduced form is Messine's AF1). Over a box,
//! an active float is `c + l₁e₁ + … + lₙeₙ + err·e'`, each `e` in [-1, 1]: `eᵢ` the box's own
//! coordinates (the input is its centre plus its half-width on axis `i` times `eᵢ`), `e'` one
//! symbol for everything else. Sums and scalings are exact; a product keeps its operands' linear
//! parts and puts their cross term in `err`; a nonlinear function becomes its min-range linear
//! approximation over its operand's range (Chebyshev's, for the convex and concave pieces std's
//! fields use), the gap in `err`. Where the field is smooth over a box, `err` shrinks with the
//! box's square while the range shrinks with its width; and `x - x` is 0, which a plain interval
//! can't see.
//!
//! [`affine`] intersects the form's range with the plain interval's, end by end, so it is never
//! looser than the interval: it is what `std::derive::affine` gives.
//!
//! Floats and bools only. An active bool is what a box surely makes it: surely true, surely false,
//! or neither. A branch on one that is neither runs both sides and joins what they assign (the
//! side a box surely takes, else the hull, which keeps the two sides' mean slopes), with `return`s
//! first turned into stores (`single_exit`). `std::field::value_noise` is answered whole (its
//! value and gradient at the centre, a bound on its Hessian), and `std::field::smin` by its
//! closed form. An operation with no rule here takes the plain interval's rule for itself alone
//! (a function of just that operation, derived by [`interval`](super::interval)), and so does a
//! call whose callee can't be derived: the form loses its slopes there and goes on.
//!
//! Soundness as the target rounds: every operation adds to `err` a few ulps of its result's
//! magnitude (`|c| + Σ|lᵢ| + err`), as many as its own arithmetic and the point code's rounding of
//! the same operation take together (more on the GPU, by WGSL's bounds), and a subnormal. The
//! input's centre carries its own rounding in its error. An unbounded error is held at `BIG`, so
//! no `∞ × 0` makes a NaN. A form that reaches past `CAP` stands for no bound: what a product, a
//! quotient or a builtin makes of it is every number (a small factor doesn't bound it), a
//! comparison of it decides nothing, and as the answer it leaves the plain interval's ends, as a
//! NaN that gets through does.

use super::*;
use std::collections::{HashMap, HashSet};

type R<T> = Result<T>;

/// One ulp at 1, an `f32`'s.
const EPS: f64 = 1.0 / 8_388_608.0;
/// The unit roundoff, half of `EPS`: round to nearest is within it of the exact result.
const U: f64 = EPS / 2.0;
/// An error this big means every number: finite, so arithmetic on it makes no NaN.
const BIG: f64 = 1.0e30;
/// The most a radius is taken to be in a product's cross term, so that it stays under `BIG`.
const CAP: f64 = 1.0e15;
/// A bound on the norm of std's value noise's Hessian: its quintic fade's second derivative is
/// at most 5.774 and its first 1.875, between lattice values in [-1, 1], so each second
/// derivative along an axis is at most 11.55 and each mixed one 14.06, and the norm (at most the
/// Frobenius norm) is under 40.
const NOISE_HESSIAN: f64 = 40.0;
/// Value noise's own rounding inside a cell, absolute (its values are within 1), and its
/// derived gradient's, relative to the gradient's reach.
const NOISE_ROUNDING: f64 = 64.0 * EPS;
/// Global upper bound on any partial derivative `|∂value_noise/∂x_k|`: quintic fade derivative
/// `max 30 t²(1-t)² = 1.875` times max lattice difference `2.0` (`[-1, 1]`), equals `3.75`.
const NOISE_GRAD_MAX: f64 = 3.75;
/// Upper bound on diagonal second derivative `|∂²value_noise/∂x_k²|`: `2 × 10/√3 ≈ 11.547`.
const NOISE_HESS_DIAG: f64 = 11.55;
/// Upper bound on mixed second derivative `|∂²value_noise/(∂x_j ∂x_k)|`: `4 × 1.875² = 14.0625`.
const NOISE_HESS_MIX: f64 = 14.07;
/// Maximum shared nonlinear noise symbols tracked per function (AFk): `0` on GPU keeps
/// `min`/`max`/`abs` register-lean in `certify_outline` and `filter_thin_cells`, while CPU/const
/// verification uses `CPU_MAX_SYMS = 8` for exact face cancellation.
const GPU_MAX_SYMS: usize = 0;
const CPU_MAX_SYMS: usize = 8;

/// An affine value in the derived code: its centre, its slope on each input axis, optional shared
/// nonlinear noise symbols (AFk: `(sym_id, coeff)` of the same IR type as `c`), its lumped error,
/// and optional branch-narrowed bounds `(lo, hi)` applied when taking its range.
#[derive(Clone, Debug)]
struct A {
    c: ValueId,
    l: Vec<ValueId>,
    s: Vec<(u32, ValueId)>,
    e: ValueId,
    bounds: Option<(Option<ValueId>, Option<ValueId>)>,
}

impl A {
    fn plain(c: ValueId, l: Vec<ValueId>, e: ValueId) -> A {
        A { c, l, s: Vec::new(), e, bounds: None }
    }
}

/// What a box makes an active bool: surely true, surely false (never both).
type Sure = (ValueId, ValueId);

/// A local's state across a branch: a float's form or a bool's certainty.
enum State {
    Float(A),
    Bool(Sure),
}

/// Builds the input affine form `(c, l_0..l_{n-1}, e)` from `over: box_ty` (`{ lo, hi }`), where
/// `x = c + Σ l_i u_i + δ` with `u ∈ [-1, 1]^n` and `|δ| ≤ e`. Using `2 * EPS` + `2 * tiny` in `e`
/// guarantees that `0.5 * (lo + hi)` (used by `Box::split` / octant tests) also lies within `c ± e`.
fn input_box(
    g: &mut Function,
    body: &mut Block,
    f32: TypeId,
    x_ty: TypeId,
    n: usize,
    over: ValueId,
    target: Target,
) -> (ValueId, Vec<ValueId>, ValueId) {
    let tiny = tiny(target);
    let lo = g.let_(body, x_ty, Expr::Extract(over, 0));
    let hi = g.let_(body, x_ty, Expr::Extract(over, 1));
    let k = |g: &mut Function, body: &mut Block, x: f64| -> ValueId {
        let s = g.let_(body, f32, Expr::Const(Const::F32(x as f32)));
        if n == 1 { s } else { g.let_(body, x_ty, Expr::Splat(s, n as u8)) }
    };
    let half = k(g, body, 0.5);
    let hl = g.let_(body, x_ty, Expr::Binary(BinOp::Mul, lo, half));
    let hh = g.let_(body, x_ty, Expr::Binary(BinOp::Mul, hi, half));
    let c = g.let_(body, x_ty, Expr::Binary(BinOp::Add, hl, hh));
    let h = g.let_(body, x_ty, Expr::Binary(BinOp::Sub, hh, hl));
    let up = k(g, body, 1.0 + 2.0 * EPS);
    let h = g.let_(body, x_ty, Expr::Binary(BinOp::Mul, h, up));
    // The centre is within an ulp of the middle (and 2 ulps of `0.5 * (lo + hi)`): put that in e.
    let ac = g.let_(body, x_ty, Expr::Builtin(Builtin::Abs, vec![c]));
    let eps2 = k(g, body, 2.0 * EPS);
    let tv = k(g, body, 2.0 * tiny);
    let e = g.let_(body, x_ty, Expr::Binary(BinOp::Mul, ac, eps2));
    let e = g.let_(body, x_ty, Expr::Binary(BinOp::Add, e, tv));
    let zero = g.let_(body, f32, Expr::Const(Const::F32(0.0)));
    let mut ls = Vec::with_capacity(n);
    for i in 0..n {
        let l = if n == 1 {
            h
        } else {
            let hi_ = g.let_(body, f32, Expr::Extract(h, i as u32));
            let comps = (0..n).map(|j| if j == i { hi_ } else { zero }).collect();
            g.let_(body, x_ty, Expr::Construct(x_ty, comps))
        };
        ls.push(l);
    }
    (c, ls, e)
}

/// Passes `v` of type `ty` by value or through a fresh local when `by_ref` is true.
fn pass_arg(g: &mut Function, body: &mut Block, v: ValueId, ty: TypeId, by_ref: bool) -> Arg {
    if by_ref {
        let l = g.new_local("x", ty);
        body.push(Stmt::Store(Place::local(l), v));
        Arg::Place(Place::local(l))
    } else {
        Arg::Value(v)
    }
}

/// The affine form of `f` over a box, intersected with its plain interval: a function of `f`'s
/// captures and the box (`box_ty`) returning `interval_ty` (`Interval` for `f32`, `Box2`/`Box3`/
/// `Box4` for float vectors). A function the form can't be derived for gets the plain interval alone.
pub(super) fn affine(
    m: &mut Module,
    cache: &mut DeriveCache,
    f: FuncId,
    ncap: u32,
    target: Target,
    (box_ty, interval_ty): (TypeId, TypeId),
) -> R<FuncId> {
    let plain = super::interval::interval(m, cache, f, ncap, target, (box_ty, interval_ty), None)?;
    let func = m.functions[f.index()].derived_signature();
    let xi = ncap as usize;
    let x_ty = func.params[xi].ty;
    let n = match m.types.get(x_ty) {
        TypeDef::Scalar(Scalar::F32) => 1,
        TypeDef::Vector(Scalar::F32, k) => *k as usize,
        _ => return Ok(plain),
    };
    let f32 = m.types.f32();
    let Some(y_ty) = func.ret else {
        return Ok(plain);
    };
    let yn = match m.types.get(y_ty) {
        TypeDef::Scalar(Scalar::F32) => None,
        TypeDef::Vector(Scalar::F32, k) => Some(*k as u32),
        _ => return Ok(plain),
    };
    if func.ret_ref {
        return Ok(plain);
    }
    let mut mask = vec![0; func.params.len()];
    mask[xi] = all_bits(&m.types, x_ty);
    if returns_active(m, cache, f, mask.clone(), Mode::Interval) == 0 {
        return Ok(plain);
    }
    let d = match derive(m, cache, f, mask, n, target) {
        Ok(d) => d,
        Err(Error::NotDerivable(..) | Error::ActiveLoopExit(..)) => {
            return Ok(plain);
        }
        Err(e) => return Err(e),
    };
    let tiny = tiny(target);
    let mut params = func.params[..xi].to_vec();
    params.push(Param::value("over", box_ty));
    let mut g = Function::new(format!("{}_affine", func.name), params, Some(interval_ty));
    let mut body = Vec::new();
    let caps: Vec<Arg> = (0..xi as u32).map(|i| g.param_arg(i, &mut body)).collect();
    let over = g.let_(&mut body, box_ty, Expr::Param(xi as u32));
    let (c, ls, e) = input_box(&mut g, &mut body, f32, x_ty, n, over, target);
    let by_ref = func.params[xi].by_ref;
    let mut args = caps.clone();
    args.push(pass_arg(&mut g, &mut body, c, x_ty, by_ref));
    for l in ls {
        args.push(pass_arg(&mut g, &mut body, l, x_ty, by_ref));
    }
    args.push(pass_arg(&mut g, &mut body, e, x_ty, by_ref));
    let rty = m.functions[d.index()].ret.ok_or_else(|| Error::internal("no affine result"))?;
    let r = g.let_(&mut body, rty, Expr::Call(d, args));
    let rc = g.let_(&mut body, y_ty, Expr::Extract(r, 0));
    let mut rad = g.let_(&mut body, y_ty, Expr::Extract(r, 1 + n as u32));
    for i in 0..n {
        let li = g.let_(&mut body, y_ty, Expr::Extract(r, 1 + i as u32));
        let a = g.let_(&mut body, y_ty, Expr::Builtin(Builtin::Abs, vec![li]));
        rad = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Add, rad, a));
    }
    let ky = |g: &mut Function, body: &mut Block, x: f64| -> ValueId {
        let s = g.let_(body, f32, Expr::Const(Const::F32(x as f32)));
        match yn {
            Some(k) => g.let_(body, y_ty, Expr::Splat(s, k as u8)),
            None => s,
        }
    };
    // The radius's own sum and the ends' subtraction, rounded: a few ulps more.
    let arc = g.let_(&mut body, y_ty, Expr::Builtin(Builtin::Abs, vec![rc]));
    let mg = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Add, arc, rad));
    let kk = ky(&mut g, &mut body, 2.0 * (n as f64 + 2.0) * EPS);
    let grow = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Mul, mg, kk));
    let rad = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Add, rad, grow));
    let t1 = ky(&mut g, &mut body, tiny);
    let rad = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Add, rad, t1));
    let alo = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Sub, rc, rad));
    let ahi = g.let_(&mut body, y_ty, Expr::Binary(BinOp::Add, rc, rad));
    let mut pargs = caps;
    pargs.push(Arg::Value(over));
    let p = g.let_(&mut body, interval_ty, Expr::Call(plain, pargs));
    let plo = g.let_(&mut body, y_ty, Expr::Extract(p, 0));
    let phi = g.let_(&mut body, y_ty, Expr::Extract(p, 1));
    // The tighter end of the two, per component; a NaN end or one past `CAP` leaves the plain one.
    let b = m.types.bool();
    let cap = g.let_(&mut body, f32, Expr::Const(Const::F32(CAP as f32)));
    let intersect_comp = |g: &mut Function,
                          body: &mut Block,
                          mg_c: ValueId,
                          alo_c: ValueId,
                          ahi_c: ValueId,
                          plo_c: ValueId,
                          phi_c: ValueId|
     -> (ValueId, ValueId) {
        let fine = g.let_(body, b, Expr::Binary(BinOp::Le, mg_c, cap));
        let lo_ok = g.let_(body, b, Expr::Binary(BinOp::Gt, alo_c, plo_c));
        let lo_ok = g.let_(body, b, Expr::Binary(BinOp::And, lo_ok, fine));
        let hi_ok = g.let_(body, b, Expr::Binary(BinOp::Lt, ahi_c, phi_c));
        let hi_ok = g.let_(body, b, Expr::Binary(BinOp::And, hi_ok, fine));
        let rlo = g.let_(body, f32, Expr::Select { cond: lo_ok, if_true: alo_c, if_false: plo_c });
        let rhi = g.let_(body, f32, Expr::Select { cond: hi_ok, if_true: ahi_c, if_false: phi_c });
        (rlo, rhi)
    };
    let (rlo, rhi) = match yn {
        None => intersect_comp(&mut g, &mut body, mg, alo, ahi, plo, phi),
        Some(k) => {
            let mut los = Vec::with_capacity(k as usize);
            let mut his = Vec::with_capacity(k as usize);
            for j in 0..k {
                let mg_c = g.let_(&mut body, f32, Expr::Extract(mg, j));
                let alo_c = g.let_(&mut body, f32, Expr::Extract(alo, j));
                let ahi_c = g.let_(&mut body, f32, Expr::Extract(ahi, j));
                let plo_c = g.let_(&mut body, f32, Expr::Extract(plo, j));
                let phi_c = g.let_(&mut body, f32, Expr::Extract(phi, j));
                let (l, h) = intersect_comp(&mut g, &mut body, mg_c, alo_c, ahi_c, plo_c, phi_c);
                los.push(l);
                his.push(h);
            }
            (
                g.let_(&mut body, y_ty, Expr::Construct(y_ty, los)),
                g.let_(&mut body, y_ty, Expr::Construct(y_ty, his)),
            )
        }
    };
    let out = g.let_(&mut body, interval_ty, Expr::Construct(interval_ty, vec![rlo, rhi]));
    body.push(Stmt::Return(Some(out)));
    g.body = body;
    Ok(m.add_function(g))
}

/// The affine form `{ c, l, e }` of `f` over a box (`box_ty`), returning `affine_ty` directly
/// WITHOUT generating or calling the plain interval derivation. Falls back to wrapping `interval`
/// only if `f` cannot be affine-derived.
pub(super) fn affine_form(
    m: &mut Module,
    cache: &mut DeriveCache,
    f: FuncId,
    ncap: u32,
    target: Target,
    (box_ty, affine_ty): (TypeId, TypeId),
) -> R<FuncId> {
    let func = m.functions[f.index()].derived_signature();
    let xi = ncap as usize;
    let x_ty = func.params.get(xi).ok_or_else(|| Error::internal("no input parameter"))?.ty;
    let n = match m.types.get(x_ty) {
        TypeDef::Scalar(Scalar::F32) => 1,
        TypeDef::Vector(Scalar::F32, k) => *k as usize,
        _ => {
            return Err(Error::not_derivable(format!(
                "an affine form needs an `f32` or a float vector input, not `{}`",
                m.types.display(x_ty)
            )));
        }
    };
    let f32 = m.types.f32();
    if func.ret != Some(f32) || func.ret_ref {
        return Err(Error::not_derivable("an affine form needs a function that returns an `f32`"));
    }
    let mut mask = vec![0; func.params.len()];
    mask[xi] = all_bits(&m.types, x_ty);
    let mut params = func.params[..xi].to_vec();
    params.push(Param::value("over", box_ty));
    let mut g = Function::new(format!("{}_affine_form", func.name), params, Some(affine_ty));
    let mut body = Vec::new();
    let caps: Vec<Arg> = (0..xi as u32).map(|i| g.param_arg(i, &mut body)).collect();
    let over = g.let_(&mut body, box_ty, Expr::Param(xi as u32));
    let by_ref = func.params[xi].by_ref;

    if returns_active(m, cache, f, mask.clone(), Mode::Interval) == 0 {
        // Result does not depend on the input: evaluate once at the centre, slopes and error 0.
        let (c, _, _) = input_box(&mut g, &mut body, f32, x_ty, n, over, target);
        let mut args = caps;
        args.push(pass_arg(&mut g, &mut body, c, x_ty, by_ref));
        let val = g.let_(&mut body, f32, Expr::Call(f, args));
        let zl = g.let_(&mut body, x_ty, Expr::Zero(x_ty));
        let ze = g.let_(&mut body, f32, Expr::Const(Const::F32(0.0)));
        let out = g.let_(&mut body, affine_ty, Expr::Construct(affine_ty, vec![val, zl, ze]));
        body.push(Stmt::Return(Some(out)));
        g.body = body;
        return Ok(m.add_function(g));
    }

    // Where the function passes what isn't floats or a condition through a call or a local (a
    // struct of both), its flattened copy, the calls written in and the structs split, may be
    // derived where it couldn't.
    let derived = match derive(m, cache, f, mask.clone(), n, target) {
        Err(Error::NotDerivable(..)) => match crate::opt::flattened_copy(m, f) {
            Some(ff) => {
                let r = derive(m, cache, ff, mask.clone(), n, target);
                // For the compiler's own debugging: `WRELA_DUMP_IR=affine` says why a field's
                // affine form falls to its interval, as its flattened copy saw it.
                if let Err(e) = &r
                    && std::env::var("WRELA_DUMP_IR").as_deref() == Ok("affine")
                {
                    eprintln!("affine form of `{}`: {e:?}", m.functions[f.index()].name);
                }
                r
            }
            None => derive(m, cache, f, mask.clone(), n, target),
        },
        other => other,
    };
    match derived {
        Ok(d) => {
            let (c, ls, e) = input_box(&mut g, &mut body, f32, x_ty, n, over, target);
            let mut args = caps;
            args.push(pass_arg(&mut g, &mut body, c, x_ty, by_ref));
            for l in ls {
                args.push(pass_arg(&mut g, &mut body, l, x_ty, by_ref));
            }
            args.push(pass_arg(&mut g, &mut body, e, x_ty, by_ref));
            let rty =
                m.functions[d.index()].ret.ok_or_else(|| Error::internal("no affine result"))?;
            let r = g.let_(&mut body, rty, Expr::Call(d, args));
            let rc = g.let_(&mut body, f32, Expr::Extract(r, 0));
            let l_out = if n == 1 {
                g.let_(&mut body, f32, Expr::Extract(r, 1))
            } else {
                let parts: Vec<ValueId> = (0..n)
                    .map(|i| g.let_(&mut body, f32, Expr::Extract(r, 1 + i as u32)))
                    .collect();
                g.let_(&mut body, x_ty, Expr::Construct(x_ty, parts))
            };
            let re = g.let_(&mut body, f32, Expr::Extract(r, 1 + n as u32));
            let out = g.let_(&mut body, affine_ty, Expr::Construct(affine_ty, vec![rc, l_out, re]));
            body.push(Stmt::Return(Some(out)));
            g.body = body;
            Ok(m.add_function(g))
        }
        Err(Error::NotDerivable(..) | Error::ActiveLoopExit(..)) => {
            // Fallback: wrap plain interval `[plo, phi]` into `{ c: mid, l: 0, e: rad }` (or BIG).
            let di = super::interval::derive(m, cache, f, mask, target, false, None)?;
            let lo = g.let_(&mut body, x_ty, Expr::Extract(over, 0));
            let hi = g.let_(&mut body, x_ty, Expr::Extract(over, 1));
            let mut args = caps;
            args.push(pass_arg(&mut g, &mut body, lo, x_ty, by_ref));
            args.push(pass_arg(&mut g, &mut body, hi, x_ty, by_ref));
            let rty =
                m.functions[di.index()].ret.ok_or_else(|| Error::internal("no interval result"))?;
            let p = g.let_(&mut body, rty, Expr::Call(di, args));
            let plo = g.let_(&mut body, f32, Expr::Extract(p, 0));
            let phi = g.let_(&mut body, f32, Expr::Extract(p, 1));
            let b = m.types.bool();
            let cap = g.let_(&mut body, f32, Expr::Const(Const::F32(CAP as f32)));
            let aplo = g.let_(&mut body, f32, Expr::Builtin(Builtin::Abs, vec![plo]));
            let aphi = g.let_(&mut body, f32, Expr::Builtin(Builtin::Abs, vec![phi]));
            let ord = g.let_(&mut body, b, Expr::Binary(BinOp::Le, plo, phi));
            let ok1 = g.let_(&mut body, b, Expr::Binary(BinOp::Le, aplo, cap));
            let ok2 = g.let_(&mut body, b, Expr::Binary(BinOp::Le, aphi, cap));
            let ok = g.let_(&mut body, b, Expr::Binary(BinOp::And, ord, ok1));
            let ok = g.let_(&mut body, b, Expr::Binary(BinOp::And, ok, ok2));
            let half = g.let_(&mut body, f32, Expr::Const(Const::F32(0.5)));
            let hl = g.let_(&mut body, f32, Expr::Binary(BinOp::Mul, plo, half));
            let hh = g.let_(&mut body, f32, Expr::Binary(BinOp::Mul, phi, half));
            let mid = g.let_(&mut body, f32, Expr::Binary(BinOp::Add, hl, hh));
            let rad = g.let_(&mut body, f32, Expr::Binary(BinOp::Sub, hh, hl));
            let amid = g.let_(&mut body, f32, Expr::Builtin(Builtin::Abs, vec![mid]));
            let mag = g.let_(&mut body, f32, Expr::Binary(BinOp::Add, amid, rad));
            let eps4 = g.let_(&mut body, f32, Expr::Const(Const::F32((4.0 * EPS) as f32)));
            let grow = g.let_(&mut body, f32, Expr::Binary(BinOp::Mul, mag, eps4));
            let t1 = g.let_(&mut body, f32, Expr::Const(Const::F32(tiny(target) as f32)));
            let grow = g.let_(&mut body, f32, Expr::Binary(BinOp::Add, grow, t1));
            let err = g.let_(&mut body, f32, Expr::Binary(BinOp::Add, rad, grow));
            let zero = g.let_(&mut body, f32, Expr::Const(Const::F32(0.0)));
            let big = g.let_(&mut body, f32, Expr::Const(Const::F32(BIG as f32)));
            let rc =
                g.let_(&mut body, f32, Expr::Select { cond: ok, if_true: mid, if_false: zero });
            let re = g.let_(&mut body, f32, Expr::Select { cond: ok, if_true: err, if_false: big });
            let zl = g.let_(&mut body, x_ty, Expr::Zero(x_ty));
            let out = g.let_(&mut body, affine_ty, Expr::Construct(affine_ty, vec![rc, zl, re]));
            body.push(Stmt::Return(Some(out)));
            g.body = body;
            Ok(m.add_function(g))
        }
        Err(e) => Err(e),
    }
}

/// The affine version of `f` with active parameters `mask`, over `n` axes. Each active
/// parameter takes its centre in its own slot, followed (after the originals) by its `n` slopes
/// and its error, each passed as the parameter is; an active result is `{ c, l₀ … lₙ₋₁, e }`.
fn derive(
    m: &mut Module,
    cache: &mut DeriveCache,
    f: FuncId,
    mask: Vec<Bits>,
    n: usize,
    target: Target,
) -> R<FuncId> {
    let key = (f, mask.clone(), n as u8);
    if let Some(&d) = cache.affine.get(&key) {
        return Ok(d);
    }
    if cache.affine_open.contains(&key) {
        return Err(Error::not_derivable(
            "a recursive call: an affine form runs both sides of a branch",
        ));
    }
    let orig = m.functions[f.index()].clone();
    no_gpu_or_heap_work(&orig.body)?;
    let returns = returns_active(m, cache, f, mask.clone(), Mode::Interval) != 0;
    let (func, _, act) = one_exit(m, cache, f, orig, &mask);
    if act.active_loop_exit.is_some() {
        return Err(Error::not_derivable("a loop whose exit depends on the input"));
    }
    no_heap_store(&act)?;
    no_write_through_mut(&func, &act, &mask, "an affine form")?;
    let bool_ty = m.types.bool();
    let mut nf = func.derived_signature();
    nf.name = format!("{}_a{n}", func.name);
    let mut pparts: Vec<Vec<u32>> = vec![Vec::new(); func.params.len()];
    for (i, p) in func.params.iter().enumerate() {
        if mask[i] != 0 {
            if !floaty(&m.types, p.ty) {
                return Err(Error::not_derivable("an active parameter that isn't made of floats"));
            }
            for k in 0..=n {
                pparts[i].push(nf.params.len() as u32);
                let name = if k < n { format!("{}_l{k}", p.name) } else { format!("{}_e", p.name) };
                // A `mut` parameter's slopes and error are written with it.
                nf.params.push(Param { name, ty: p.ty, by_ref: p.by_ref, mutable: p.mutable });
            }
        }
    }
    let mut lparts: Vec<Vec<LocalId>> = vec![Vec::new(); func.locals.len()];
    for (l, decl) in func.locals.iter().enumerate() {
        if act.locals[l] == 0 {
            continue;
        }
        if decl.ty == bool_ty {
            for s in ["sure", "never"] {
                lparts[l].push(nf.new_local(format!("{}_{s}", decl.name), bool_ty));
            }
        } else if floaty(&m.types, decl.ty) {
            for k in 0..=n {
                lparts[l].push(nf.new_local(format!("{}_a{k}", decl.name), decl.ty));
            }
        } else {
            return Err(Error::not_derivable("an active local that isn't a float or a bool"));
        }
    }
    if returns && func.ret == Some(bool_ty) && !func.ret_ref {
        // A condition's: whether the box makes it surely true, and surely false (a call of an
        // outline's crossing test, `crosses`: with no form here, the field's whole form fell to
        // its interval).
        nf.ret_ref = false;
        nf.ret = Some(m.types.intern(TypeDef::Struct {
            name: "sure<bool>".to_string(),
            fields: vec![("sure".to_string(), bool_ty), ("never".to_string(), bool_ty)],
        }));
    } else if returns {
        let r = func.ret.ok_or_else(|| Error::internal("a missing result type"))?;
        if !floaty(&m.types, r) || func.ret_ref {
            return Err(Error::not_derivable("an active result that isn't made of floats"));
        }
        let mut fields = vec![("c".to_string(), r)];
        for k in 0..n {
            fields.push((format!("l{k}"), r));
        }
        fields.push(("e".to_string(), r));
        nf.ret_ref = false;
        nf.ret = Some(m.types.intern(TypeDef::Struct {
            name: format!("affine{n}<{}>", m.types.display(r)),
            fields,
        }));
    }
    cache.affine_open.push(key.clone());
    let ptrs = Pointers::of(m, &func);
    let mut b = Af {
        m,
        cache,
        f: &func,
        nf,
        act,
        n,
        target,
        bool_ty,
        pparts,
        lparts,
        forms: HashMap::new(),
        sure: HashMap::new(),
        zeros: HashSet::new(),
        returns,
        speculative: 0,
        ptrs,
        abs_syms: Vec::new(),
        next_sym: 0,
        cmp_defs: HashMap::new(),
        bool_defs: HashMap::new(),
        not_defs: HashMap::new(),
        narrow: HashMap::new(),
    };
    let built = (|| -> R<Block> {
        let mut body = Vec::new();
        // Every active local starts as the join's identity: a float's form empty (so a side
        // that never returns, or never assigns it, adds nothing to the hull: the result, and a
        // temporary only the other side of a branch computes), a bool surely neither. A local
        // that started as whatever its frame held was joined as that: `Carved`'s `l.xy`,
        // computed only past its early return, was joined with the bits a call before had left,
        // an infinity among them, and its hull's centre was `-inf + inf`.
        for (l, decl) in func.locals.iter().enumerate() {
            if b.lparts[l].is_empty() {
                continue;
            }
            let at = Place::local(LocalId(l as u32));
            if decl.ty == bool_ty {
                let no = b.bconst(&mut body, false);
                b.store_sure(&mut body, &at, (no, no))?;
            } else {
                let e = b.empty(&mut body, decl.ty);
                b.store_form(&mut body, &at, &e)?;
            }
        }
        b.block_into(&func.body, &mut body)?;
        Ok(body)
    })();
    if let Some(i) = b.cache.affine_open.iter().rposition(|k| *k == key) {
        b.cache.affine_open.remove(i);
    }
    let mut nf = b.nf;
    nf.body = built?;
    let id = m.add_function(nf);
    cache.affine.insert(key, id);
    Ok(id)
}

/// Made of floats: a float, or a struct or array of what is (a pair a function returns, a stack
/// a loop indexes). A form of one is the aggregate of its leaves' forms: built, taken apart, kept
/// and passed whole; arithmetic and joins are on floats alone.
fn floaty(types: &Types, t: TypeId) -> bool {
    match types.get(t) {
        TypeDef::Struct { fields, .. } => {
            !fields.is_empty() && fields.iter().all(|(_, f)| floaty(types, *f))
        }
        &TypeDef::Array(e, _) => floaty(types, e),
        _ => is_float(types, t),
    }
}

fn is_float(types: &Types, t: TypeId) -> bool {
    matches!(types.get(t), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _))
}

struct Af<'a> {
    m: &'a mut Module,
    cache: &'a mut DeriveCache,
    f: &'a Function,
    nf: Function,
    act: Activity,
    n: usize,
    target: Target,
    bool_ty: TypeId,
    /// An active parameter's slopes' and error's parameters.
    pparts: Vec<Vec<u32>>,
    /// An active local's: a float's slopes and error, a bool's `sure` and `never`.
    lparts: Vec<Vec<LocalId>>,
    forms: HashMap<ValueId, A>,
    sure: HashMap<ValueId, Sure>,
    /// The zeros `exact` makes: a form whose slopes and error are one of them is exactly its
    /// centre, a value that doesn't depend on the input.
    zeros: HashSet<ValueId>,
    returns: bool,
    /// How many branches on the input the code being derived is under.
    speculative: u32,
    /// Where each pointer may point: a write through one into an active place would change its
    /// centre and leave its slopes and error behind.
    ptrs: Pointers,
    /// Shared nonlinear noise symbols (AFk): each entry `(key, sym_id)` records the linear part
    /// `[c, l_0, ..., l_{n-1}]` (scalar `f32` values) of an `abs`/`min`/`max` operand whose `|d_0|`
    /// deviation `ε ∈ [-1, 1]` is tracked under `sym_id`.
    abs_syms: Vec<(Vec<ValueId>, u32)>,
    next_sym: u32,
    /// Original IR float comparison definitions for branch narrowing.
    cmp_defs: HashMap<ValueId, (BinOp, ValueId, ValueId)>,
    /// Original IR `And`/`Or` definitions for branch narrowing.
    bool_defs: HashMap<ValueId, (BinOp, ValueId, ValueId)>,
    /// Original IR `Not` definitions for branch narrowing.
    not_defs: HashMap<ValueId, ValueId>,
    /// Branch-narrowed scalar bounds `(lo, hi)` active for original SSA float values.
    narrow: HashMap<ValueId, (Option<ValueId>, Option<ValueId>)>,
}

impl Builder for Af<'_> {
    fn emit(&mut self, out: &mut Block, ty: TypeId, e: Expr) -> ValueId {
        self.nf.let_(out, ty, e)
    }
    fn types(&self) -> &Types {
        &self.m.types
    }
    fn ty(&self, v: ValueId) -> TypeId {
        self.nf.value_ty(v)
    }
}

/// The least positive float a target keeps: the GPU flushes subnormals to zero.
fn tiny(target: Target) -> f64 {
    if target == Target::Gpu { 1.2e-38 } else { 1.0e-45 }
}

impl Af<'_> {
    fn gpu(&self) -> bool {
        self.target == Target::Gpu
    }

    fn tiny(&self) -> f64 {
        tiny(self.target)
    }

    /// `(cpu, gpu)` ulps as an error factor on this target.
    fn ulps(&self, (cpu, gpu): (f64, f64)) -> f64 {
        (if self.gpu() { gpu } else { cpu }) * EPS
    }

    /// A float constant of type `ty` (splatted for a vector, or recursively built for a
    /// float-only struct/array aggregate such as `dual3<f32>`).
    fn k(&mut self, out: &mut Block, ty: TypeId, x: f64) -> ValueId {
        match self.m.types.get(ty).clone() {
            TypeDef::Struct { fields, .. } => {
                let parts = fields.iter().map(|(_, ft)| self.k(out, *ft, x)).collect();
                self.emit(out, ty, Expr::Construct(ty, parts))
            }
            TypeDef::Array(et, n) => {
                let elem = self.k(out, et, x);
                self.emit(out, ty, Expr::Construct(ty, vec![elem; n as usize]))
            }
            _ => {
                let f = self.m.types.f32();
                let s = self.emit(out, f, Expr::Const(Const::F32(x as f32)));
                self.coerce(out, s, ty)
            }
        }
    }

    fn bconst(&mut self, out: &mut Block, b: bool) -> ValueId {
        let bt = self.bool_ty;
        self.emit(out, bt, Expr::Const(Const::Bool(b)))
    }

    /// The bool type of `ty`'s shape.
    fn bool_of(&mut self, ty: TypeId) -> TypeId {
        match self.m.types.get(ty) {
            &TypeDef::Vector(_, k) => self.m.types.intern(TypeDef::Vector(Scalar::Bool, k)),
            _ => self.bool_ty,
        }
    }

    fn cmp(&mut self, out: &mut Block, op: BinOp, a: ValueId, b: ValueId) -> ValueId {
        let ty = self.ty(a);
        let bt = self.bool_of(ty);
        let b = self.coerce(out, b, ty);
        self.emit(out, bt, Expr::Binary(op, a, b))
    }

    fn sel(&mut self, out: &mut Block, cond: ValueId, t: ValueId, f: ValueId) -> ValueId {
        let ty = self.ty(t);
        self.emit(out, ty, Expr::Select { cond, if_true: t, if_false: f })
    }

    fn zero(&mut self, out: &mut Block, ty: TypeId) -> ValueId {
        self.emit(out, ty, Expr::Zero(ty))
    }

    /// A vector type's length, or `None` for a scalar.
    fn width(&self, ty: TypeId) -> Option<u8> {
        match self.m.types.get(ty) {
            &TypeDef::Vector(_, k) => Some(k),
            _ => None,
        }
    }

    /// Maximum shared nonlinear symbols tracked for this target.
    fn max_syms(&self) -> usize {
        if self.gpu() { GPU_MAX_SYMS } else { CPU_MAX_SYMS }
    }

    /// A vector form's components, each a scalar form (preserving per-component bounds and exactness).
    fn split(&mut self, out: &mut Block, a: &A, k: u8) -> Vec<A> {
        let f = self.m.types.f32();
        if self.is_exact(a) {
            return (0..k as u32)
                .map(|j| {
                    let c = self.emit(out, f, Expr::Extract(a.c, j));
                    self.exact(out, c)
                })
                .collect();
        }
        (0..k as u32)
            .map(|j| {
                let c = self.emit(out, f, Expr::Extract(a.c, j));
                let l = (0..self.n).map(|i| self.emit(out, f, Expr::Extract(a.l[i], j))).collect();
                let s =
                    a.s.iter()
                        .map(|&(id, v)| (id, self.emit(out, f, Expr::Extract(v, j))))
                        .collect();
                let e = self.emit(out, f, Expr::Extract(a.e, j));
                let bounds = a.bounds.map(|(bl, bh)| {
                    (
                        bl.map(|v| self.emit(out, f, Expr::Extract(v, j))),
                        bh.map(|v| self.emit(out, f, Expr::Extract(v, j))),
                    )
                });
                A { c, l, s, e, bounds }
            })
            .collect()
    }

    /// A vector form from its components' (preserving component-wise bounds when all parts carry them).
    fn gather(&mut self, out: &mut Block, parts: &[A], ty: TypeId) -> A {
        let c = self.emit(out, ty, Expr::Construct(ty, parts.iter().map(|a| a.c).collect()));
        let l = (0..self.n)
            .map(|i| {
                self.emit(out, ty, Expr::Construct(ty, parts.iter().map(|a| a.l[i]).collect()))
            })
            .collect();
        let e = self.emit(out, ty, Expr::Construct(ty, parts.iter().map(|a| a.e).collect()));
        let mut sym_ids: Vec<u32> = Vec::new();
        for p in parts {
            for &(id, _) in &p.s {
                if !sym_ids.contains(&id) {
                    sym_ids.push(id);
                }
            }
        }
        sym_ids.sort_unstable();
        let f = self.m.types.f32();
        let zf = if sym_ids.is_empty() { None } else { Some(self.zero(out, f)) };
        let s = sym_ids
            .into_iter()
            .map(|id| {
                let comps = parts
                    .iter()
                    .map(|p| {
                        p.s.iter()
                            .find(|&&(pid, _)| pid == id)
                            .map(|&(_, v)| v)
                            .unwrap_or_else(|| zf.expect("zero"))
                    })
                    .collect();
                (id, self.emit(out, ty, Expr::Construct(ty, comps)))
            })
            .collect();
        let bl = if parts.iter().all(|p| p.bounds.and_then(|b| b.0).is_some()) {
            let cs = parts.iter().map(|p| p.bounds.unwrap().0.unwrap()).collect();
            Some(self.emit(out, ty, Expr::Construct(ty, cs)))
        } else {
            None
        };
        let bh = if parts.iter().all(|p| p.bounds.and_then(|b| b.1).is_some()) {
            let cs = parts.iter().map(|p| p.bounds.unwrap().1.unwrap()).collect();
            Some(self.emit(out, ty, Expr::Construct(ty, cs)))
        } else {
            None
        };
        let bounds = if bl.is_some() || bh.is_some() { Some((bl, bh)) } else { None };
        A { c, l, s, e, bounds }
    }

    /// A rule that chooses (a select takes one `bool`) applied to a vector component by
    /// component; `None` for scalars, which it applies to itself.
    fn per_comp(
        &mut self,
        out: &mut Block,
        args: &[&A],
        ty: TypeId,
        rule: fn(&mut Self, &mut Block, &[A], TypeId) -> A,
    ) -> Option<A> {
        let k = self.width(ty)?;
        let f = self.m.types.f32();
        let split: Vec<Vec<A>> = args.iter().map(|a| self.split(out, a, k)).collect();
        let parts: Vec<A> = (0..k as usize)
            .map(|j| {
                let comps: Vec<A> = split.iter().map(|s| s[j].clone()).collect();
                rule(self, out, &comps, f)
            })
            .collect();
        Some(self.gather(out, &parts, ty))
    }

    /// An inactive value as an exact form.
    fn exact(&mut self, out: &mut Block, v: ValueId) -> A {
        let ty = self.ty(v);
        let z = self.zero(out, ty);
        self.zeros.insert(z);
        A::plain(v, vec![z; self.n], z)
    }

    /// Whether `a` is exactly its centre (`exact`'s): a scaling or a shift by it, not a product
    /// or a sum of forms.
    fn is_exact(&self, a: &A) -> bool {
        a.s.is_empty()
            && a.bounds.is_none()
            && self.zeros.contains(&a.e)
            && a.l.iter().all(|x| *x == a.e)
    }

    /// The empty form (its range runs from `BIG` down to `-BIG`): the hull's identity.
    fn empty(&mut self, out: &mut Block, ty: TypeId) -> A {
        let z = self.zero(out, ty);
        let e = self.k(out, ty, -BIG);
        A::plain(z, vec![z; self.n], e)
    }

    /// Folds any shared nonlinear symbols `s` into the lumped error `e` (and clears branch bounds),
    /// for storage, calls, returns, and nonlinear operations that do not preserve `s`.
    fn compact(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if a.s.is_empty() {
            return A::plain(a.c, a.l.clone(), a.e);
        }
        let mut e = a.e;
        let mut s_sum = self.zero(out, ty);
        for &(_, coeff) in &a.s {
            let ac = self.builtin(out, Builtin::Abs, vec![coeff], ty);
            s_sum = self.bin(out, BinOp::Add, s_sum, ac, ty);
        }
        e = self.bin(out, BinOp::Add, e, s_sum, ty);
        // Rounding of summing `a.s.len()` magnitudes into `e`.
        let k = self.k(out, ty, (a.s.len() as f64 + 1.0) * EPS);
        let pad = self.bin(out, BinOp::Mul, e, k, ty);
        let t = self.k(out, ty, self.tiny());
        let pad = self.bin(out, BinOp::Add, pad, t, ty);
        let e = self.bin(out, BinOp::Add, e, pad, ty);
        let big = self.k(out, ty, BIG);
        let e = self.builtin(out, Builtin::Min, vec![e, big], ty);
        A::plain(a.c, a.l.clone(), e)
    }

    /// Sum of magnitudes of extra noise symbols `s`, plus `a.e`: the total non-box residual bound.
    fn non_box_err(&mut self, out: &mut Block, a: &A, ty: TypeId) -> ValueId {
        let mut r = a.e;
        for &(_, coeff) in &a.s {
            let ac = self.builtin(out, Builtin::Abs, vec![coeff], ty);
            r = self.bin(out, BinOp::Add, r, ac, ty);
        }
        r
    }

    /// `v`'s form: an active value's (with any active branch-narrowed bounds attached), or an
    /// inactive one's, exactly.
    fn of(&mut self, out: &mut Block, v: ValueId) -> A {
        let mut a = match self.forms.get(&v) {
            Some(a) => a.clone(),
            None => self.exact(out, v),
        };
        if let Some(&nb) = self.narrow.get(&v) {
            a.bounds = Some(nb);
        }
        a
    }

    /// `v`'s form as `ty` (a scalar splat to a vector, where an operation mixes them).
    fn of_as(&mut self, out: &mut Block, v: ValueId, ty: TypeId) -> A {
        let a = self.of(out, v);
        self.widen_to(out, a, ty)
    }

    fn widen_to(&mut self, out: &mut Block, a: A, ty: TypeId) -> A {
        if self.ty(a.c) == ty {
            return a;
        }
        if self.is_exact(&a) {
            let c = self.coerce(out, a.c, ty);
            return self.exact(out, c);
        }
        let c = self.coerce(out, a.c, ty);
        let l = (0..self.n).map(|i| self.coerce(out, a.l[i], ty)).collect();
        let s = a.s.iter().map(|&(id, v)| (id, self.coerce(out, v, ty))).collect();
        let e = self.coerce(out, a.e, ty);
        let bounds = a.bounds.map(|(lo, hi)| {
            (lo.map(|x| self.coerce(out, x, ty)), hi.map(|x| self.coerce(out, x, ty)))
        });
        A { c, l, s, e, bounds }
    }

    /// What a box makes `v`, a bool: an active one's certainty, an inactive one's value.
    fn sure_of(&mut self, out: &mut Block, v: ValueId) -> Sure {
        if let Some(&s) = self.sure.get(&v) {
            return s;
        }
        let bt = self.bool_ty;
        let not = self.emit(out, bt, Expr::Unary(UnOp::Not, v));
        (v, not)
    }

    /// Σ|lᵢ| + Σ|sₖ| + err.
    fn rad(&mut self, out: &mut Block, a: &A, ty: TypeId) -> ValueId {
        let mut r = a.e;
        for i in 0..self.n {
            let x = self.builtin(out, Builtin::Abs, vec![a.l[i]], ty);
            r = self.bin(out, BinOp::Add, r, x, ty);
        }
        for &(_, coeff) in &a.s {
            let x = self.builtin(out, Builtin::Abs, vec![coeff], ty);
            r = self.bin(out, BinOp::Add, r, x, ty);
        }
        r
    }

    /// `|c| + rad`: the most a value of the form's can be.
    fn magnitude(&mut self, out: &mut Block, a: &A, ty: TypeId) -> ValueId {
        let r = self.rad(out, a, ty);
        let ac = self.builtin(out, Builtin::Abs, vec![a.c], ty);
        self.bin(out, BinOp::Add, ac, r, ty)
    }

    /// The least and the most its values can be, each rounded outward (intersected with any
    /// active branch-narrowing bounds on `a`).
    fn ends(&mut self, out: &mut Block, a: &A, ty: TypeId) -> (ValueId, ValueId) {
        if self.is_exact(a) {
            return (a.c, a.c);
        }
        let r = self.rad(out, a, ty);
        let ac = self.builtin(out, Builtin::Abs, vec![a.c], ty);
        let m = self.bin(out, BinOp::Add, ac, r, ty);
        let k = self.k(out, ty, (self.n as f64 + a.s.len() as f64 + 3.0) * EPS);
        let g = self.bin(out, BinOp::Mul, m, k, ty);
        let t = self.k(out, ty, self.tiny());
        let g = self.bin(out, BinOp::Add, g, t, ty);
        let r = self.bin(out, BinOp::Add, r, g, ty);
        let mut lo = self.bin(out, BinOp::Sub, a.c, r, ty);
        let mut hi = self.bin(out, BinOp::Add, a.c, r, ty);
        if let Some((nlo, nhi)) = a.bounds {
            if let Some(bl) = nlo {
                lo = self.builtin(out, Builtin::Max, vec![lo, bl], ty);
                hi = self.builtin(out, Builtin::Max, vec![hi, lo], ty);
            }
            if let Some(bh) = nhi {
                hi = self.builtin(out, Builtin::Min, vec![hi, bh], ty);
                lo = self.builtin(out, Builtin::Min, vec![lo, hi], ty);
            }
        }
        (lo, hi)
    }

    /// `a` with `err` grown by `extra` (a magnitude) and by its rounding: `ulps` ulps of its
    /// magnitude (the CPU's or the GPU's count), and a subnormal; held at `BIG`.
    fn grown(
        &mut self,
        out: &mut Block,
        a: A,
        ty: TypeId,
        ulps: (f64, f64),
        extra: Option<ValueId>,
    ) -> A {
        let u = self.ulps(ulps);
        let t = self.k(out, ty, self.tiny());
        let g = if u == 0.0 {
            t
        } else {
            let m = self.magnitude(out, &a, ty);
            let k = self.k(out, ty, u);
            let g = self.bin(out, BinOp::Mul, m, k, ty);
            self.bin(out, BinOp::Add, g, t, ty)
        };
        let mut e = self.bin(out, BinOp::Add, a.e, g, ty);
        if let Some(x) = extra {
            e = self.bin(out, BinOp::Add, e, x, ty);
        }
        let big = self.k(out, ty, BIG);
        let e = self.builtin(out, Builtin::Min, vec![e, big], ty);
        A { c: a.c, l: a.l, s: a.s, e, bounds: None }
    }

    fn rounded(&mut self, out: &mut Block, a: A, ty: TypeId, ulps: (f64, f64)) -> A {
        self.grown(out, a, ty, ulps, None)
    }

    /// The form of the range `[lo, hi]`, no slopes.
    fn of_ends(&mut self, out: &mut Block, lo: ValueId, hi: ValueId, ty: TypeId) -> A {
        let big = self.k(out, ty, BIG);
        let nbig = self.k(out, ty, -BIG);
        let lo = self.builtin(out, Builtin::Max, vec![lo, nbig], ty);
        let hi = self.builtin(out, Builtin::Min, vec![hi, big], ty);
        let half = self.k(out, ty, 0.5);
        let hl = self.bin(out, BinOp::Mul, lo, half, ty);
        let hh = self.bin(out, BinOp::Mul, hi, half, ty);
        let c = self.bin(out, BinOp::Add, hl, hh, ty);
        let e = self.bin(out, BinOp::Sub, hh, hl, ty);
        let z = self.zero(out, ty);
        self.rounded(out, A::plain(c, vec![z; self.n], e), ty, (2.0, 2.0))
    }

    /// Exact-constant-when-equal form for monotone step/integer-valued functions (`floor`, `ceil`,
    /// `round`, `trunc`, `sign`, `step`): when `fl == fh`, returns `{ c: fl, l: 0, e: 0 }` with
    /// zero spurious rounding error; otherwise `of_ends(fl, fh)`.
    fn of_monotone_ends(&mut self, out: &mut Block, fl: ValueId, fh: ValueId, ty: TypeId) -> A {
        let range = self.of_ends(out, fl, fh, ty);
        if self.width(ty).is_some() {
            // Componentwise exact check so vector `floor`/`round` keeps exact components.
            let k = self.width(ty).unwrap();
            let f = self.m.types.f32();
            let mut parts = Vec::with_capacity(k as usize);
            for j in 0..k as u32 {
                let flj = self.emit(out, f, Expr::Extract(fl, j));
                let fhj = self.emit(out, f, Expr::Extract(fh, j));
                parts.push(self.of_monotone_ends(out, flj, fhj, f));
            }
            return self.gather(out, &parts, ty);
        }
        let eq = self.cmp(out, BinOp::Eq, fl, fh);
        let z = self.zero(out, ty);
        let exact = A::plain(fl, vec![z; self.n], z);
        self.pick(out, eq, &exact, &range)
    }

    fn add(&mut self, out: &mut Block, a: &A, b: &A, ty: TypeId, sub: bool) -> A {
        let op = if sub { BinOp::Sub } else { BinOp::Add };
        if self.is_exact(b) || (self.is_exact(a) && !sub) {
            // A shift: only the centre moves (and rounds, as the point code's sum does).
            let (x, k) = if self.is_exact(b) { (a, b.c) } else { (b, a.c) };
            let c = self.bin(out, op, x.c, k, ty);
            let r = A { c, l: x.l.clone(), s: x.s.clone(), e: x.e, bounds: None };
            let mut r = self.rounded(out, r, ty, (1.125, 1.125));
            if let Some((bl, bh)) = x.bounds {
                let ak = self.builtin(out, Builtin::Abs, vec![k], ty);
                let eps2 = self.k(out, ty, 2.0 * EPS);
                let tv = self.k(out, ty, self.tiny());
                let nlo = bl.map(|lo| {
                    let s = self.bin(out, op, lo, k, ty);
                    let alo = self.builtin(out, Builtin::Abs, vec![lo], ty);
                    let mag = self.bin(out, BinOp::Add, alo, ak, ty);
                    let m = self.bin(out, BinOp::Mul, mag, eps2, ty);
                    let m = self.bin(out, BinOp::Add, m, tv, ty);
                    self.bin(out, BinOp::Sub, s, m, ty)
                });
                let nhi = bh.map(|hi| {
                    let s = self.bin(out, op, hi, k, ty);
                    let ahi = self.builtin(out, Builtin::Abs, vec![hi], ty);
                    let mag = self.bin(out, BinOp::Add, ahi, ak, ty);
                    let m = self.bin(out, BinOp::Mul, mag, eps2, ty);
                    let m = self.bin(out, BinOp::Add, m, tv, ty);
                    self.bin(out, BinOp::Add, s, m, ty)
                });
                r.bounds = Some((nlo, nhi));
            }
            return r;
        }
        if self.is_exact(a) {
            // k - b: -b shifted.
            let nb = self.neg(out, b, ty);
            let c = self.bin(out, BinOp::Sub, a.c, b.c, ty);
            let r = A { c, l: nb.l, s: nb.s, e: b.e, bounds: None };
            return self.rounded(out, r, ty, (1.125, 1.125));
        }
        let c = self.bin(out, op, a.c, b.c, ty);
        let l = (0..self.n).map(|i| self.bin(out, op, a.l[i], b.l[i], ty)).collect();
        let mut s = Vec::new();
        let mut cancel_mag: Option<ValueId> = None;
        let (mut ia, mut ib) = (0usize, 0usize);
        while ia < a.s.len() || ib < b.s.len() {
            match (a.s.get(ia), b.s.get(ib)) {
                (Some(&(sa, va)), Some(&(sb, vb))) if sa == sb => {
                    let sum = self.bin(out, op, va, vb, ty);
                    s.push((sa, sum));
                    // Rounding of cancelling terms is bounded by `EPS * (|va| + |vb|)`.
                    let ava = self.builtin(out, Builtin::Abs, vec![va], ty);
                    let avb = self.builtin(out, Builtin::Abs, vec![vb], ty);
                    let cm = self.bin(out, BinOp::Add, ava, avb, ty);
                    cancel_mag = Some(match cancel_mag {
                        Some(prev) => self.bin(out, BinOp::Add, prev, cm, ty),
                        None => cm,
                    });
                    ia += 1;
                    ib += 1;
                }
                (Some(&(sa, va)), Some(&(sb, _))) if sa < sb => {
                    s.push((sa, va));
                    ia += 1;
                }
                (Some(&(sa, va)), None) => {
                    s.push((sa, va));
                    ia += 1;
                }
                (_, Some(&(sb, vb))) => {
                    let v = if sub { self.emit(out, ty, Expr::Unary(UnOp::Neg, vb)) } else { vb };
                    s.push((sb, v));
                    ib += 1;
                }
                (None, None) => break,
            }
        }
        let e = self.bin(out, BinOp::Add, a.e, b.e, ty);
        let extra = cancel_mag.map(|cm| {
            let k = self.k(out, ty, EPS);
            self.bin(out, BinOp::Mul, cm, k, ty)
        });
        // Half an ulp each for the form's parts' sums, and half for the point code's sum, of the
        // result's magnitude (WGSL's sums are correctly rounded too), and an eighth for the
        // magnitude's own rounding.
        let mut r = self.grown(out, A { c, l, s, e, bounds: None }, ty, (1.125, 1.125), extra);
        if !sub {
            if let (Some((la, ha)), Some((lb, hb))) = (a.bounds, b.bounds) {
                let eps2 = self.k(out, ty, 2.0 * EPS);
                let tv = self.k(out, ty, self.tiny());
                let nlo = match (la, lb) {
                    (Some(u), Some(v)) => {
                        let s = self.bin(out, BinOp::Add, u, v, ty);
                        let au = self.builtin(out, Builtin::Abs, vec![u], ty);
                        let av = self.builtin(out, Builtin::Abs, vec![v], ty);
                        let mag = self.bin(out, BinOp::Add, au, av, ty);
                        let m = self.bin(out, BinOp::Mul, mag, eps2, ty);
                        let m = self.bin(out, BinOp::Add, m, tv, ty);
                        Some(self.bin(out, BinOp::Sub, s, m, ty))
                    }
                    _ => None,
                };
                let nhi = match (ha, hb) {
                    (Some(u), Some(v)) => {
                        let s = self.bin(out, BinOp::Add, u, v, ty);
                        let au = self.builtin(out, Builtin::Abs, vec![u], ty);
                        let av = self.builtin(out, Builtin::Abs, vec![v], ty);
                        let mag = self.bin(out, BinOp::Add, au, av, ty);
                        let m = self.bin(out, BinOp::Mul, mag, eps2, ty);
                        let m = self.bin(out, BinOp::Add, m, tv, ty);
                        Some(self.bin(out, BinOp::Add, s, m, ty))
                    }
                    _ => None,
                };
                if nlo.is_some() || nhi.is_some() {
                    r.bounds = Some((nlo, nhi));
                }
            }
        }
        r
    }

    fn neg(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        let c = self.emit(out, ty, Expr::Unary(UnOp::Neg, a.c));
        let l = (0..self.n).map(|i| self.emit(out, ty, Expr::Unary(UnOp::Neg, a.l[i]))).collect();
        let s =
            a.s.iter()
                .map(|&(id, v)| (id, self.emit(out, ty, Expr::Unary(UnOp::Neg, v))))
                .collect();
        A { c, l, s, e: a.e, bounds: None }
    }

    /// `a × k`, `k` inactive (of `ty`).
    fn scale(&mut self, out: &mut Block, a: &A, k: ValueId, ty: TypeId) -> A {
        let c = self.bin(out, BinOp::Mul, a.c, k, ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, a.l[i], k, ty)).collect();
        let s = a.s.iter().map(|&(id, v)| (id, self.bin(out, BinOp::Mul, v, k, ty))).collect();
        let ak = self.builtin(out, Builtin::Abs, vec![k], ty);
        let e = self.bin(out, BinOp::Mul, a.e, ak, ty);
        // As a sum: half an ulp for the parts' products, half for the point code's.
        self.rounded(out, A { c, l, s, e, bounds: None }, ty, (1.125, 1.125))
    }

    /// `a ÷ k`, `k` inactive.
    fn divide(&mut self, out: &mut Block, a: &A, k: ValueId, ty: TypeId) -> A {
        let c = self.bin(out, BinOp::Div, a.c, k, ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Div, a.l[i], k, ty)).collect();
        let s = a.s.iter().map(|&(id, v)| (id, self.bin(out, BinOp::Div, v, k, ty))).collect();
        let ak = self.builtin(out, Builtin::Abs, vec![k], ty);
        let e = self.bin(out, BinOp::Div, a.e, ak, ty);
        // WASM's division is correctly rounded; WGSL's within 2.5 ulp, the parts' and the
        // point code's each.
        self.rounded(out, A { c, l, s, e, bounds: None }, ty, (1.125, 5.25))
    }

    /// `a²`: tighter than `mul(a, a)` because `δ² ∈ [0, rad²]` has midpoint `+0.5 rad²` and
    /// half the nonlinear error (`0.5 rad²`), plus exact nonnegative `[sq_lo, sq_hi]` bounds.
    fn sqr(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        let a = self.compact(out, a, ty);
        let (a, ok) = self.held(out, &a, ty);
        let (alo, ahi) = self.ends(out, &a, ty);
        let ra = self.rad(out, &a, ty);
        let cap = self.k(out, ty, CAP);
        let ra = self.builtin(out, Builtin::Min, vec![ra, cap], ty);
        let ra2 = self.bin(out, BinOp::Mul, ra, ra, ty);
        let half = self.k(out, ty, 0.5);
        let half_ra2 = self.bin(out, BinOp::Mul, half, ra2, ty);
        let c2 = self.bin(out, BinOp::Mul, a.c, a.c, ty);
        let c = self.bin(out, BinOp::Add, c2, half_ra2, ty);
        let two = self.k(out, ty, 2.0);
        let two_c = self.bin(out, BinOp::Mul, two, a.c, ty);
        let l: Vec<ValueId> =
            (0..self.n).map(|i| self.bin(out, BinOp::Mul, two_c, a.l[i], ty)).collect();
        let aca = self.builtin(out, Builtin::Abs, vec![a.c], ty);
        let ae = self.builtin(out, Builtin::Min, vec![a.e, cap], ty);
        let two_aca = self.bin(out, BinOp::Mul, two, aca, ty);
        let e1 = self.bin(out, BinOp::Mul, two_aca, ae, ty);
        let e = self.bin(out, BinOp::Add, e1, half_ra2, ty);
        // Rounding margin matching `mul` plus 1 ulp for `c² + 0.5 rad²`.
        let cc = self.bin(out, BinOp::Mul, aca, aca, ty);
        let xy = self.bin(out, BinOp::Mul, two_aca, ra, ty);
        let k3 = self.k(out, ty, 3.0 * U);
        let k4 = self.k(out, ty, 4.0 * U);
        let kn = self.k(out, ty, (self.n as f64 + 6.0) * U);
        let m1 = self.bin(out, BinOp::Mul, cc, k3, ty);
        let m2 = self.bin(out, BinOp::Mul, xy, k4, ty);
        let m3 = self.bin(out, BinOp::Mul, ra2, kn, ty);
        let m = self.bin(out, BinOp::Add, m1, m2, ty);
        let m = self.bin(out, BinOp::Add, m, m3, ty);
        let k = self.k(out, ty, 1.0 + 2.0 * EPS);
        let m = self.bin(out, BinOp::Mul, m, k, ty);
        let r = self.grown(out, A::plain(c, l, e), ty, (0.0, 0.0), Some(m));
        let every = self.every(out, ty);
        let mut r = self.pick(out, ok, &r, &every);
        // Exact nonnegative interval `[sq_lo, sq_hi]` from `[alo, ahi]`:
        // `min_abs = max(max(alo, -ahi), 0)` is 0 iff `0 ∈ [alo, ahi]`.
        let zero = self.k(out, ty, 0.0);
        let neg_hi = self.emit(out, ty, Expr::Unary(UnOp::Neg, ahi));
        let ma0 = self.builtin(out, Builtin::Max, vec![alo, neg_hi], ty);
        let min_abs = self.builtin(out, Builtin::Max, vec![ma0, zero], ty);
        let a_lo = self.builtin(out, Builtin::Abs, vec![alo], ty);
        let a_hi = self.builtin(out, Builtin::Abs, vec![ahi], ty);
        let max_abs = self.builtin(out, Builtin::Max, vec![a_lo, a_hi], ty);
        let dn = self.k(out, ty, 1.0 - 4.0 * EPS);
        let up = self.k(out, ty, 1.0 + 4.0 * EPS);
        let tv = self.k(out, ty, self.tiny());
        let lo2 = self.bin(out, BinOp::Mul, min_abs, min_abs, ty);
        let lo2 = self.bin(out, BinOp::Mul, lo2, dn, ty);
        let lo2 = self.bin(out, BinOp::Sub, lo2, tv, ty);
        let sq_lo = self.builtin(out, Builtin::Max, vec![lo2, zero], ty);
        let hi2 = self.bin(out, BinOp::Mul, max_abs, max_abs, ty);
        let hi2 = self.bin(out, BinOp::Mul, hi2, up, ty);
        let sq_hi = self.bin(out, BinOp::Add, hi2, tv, ty);
        let neg_big = self.k(out, ty, -BIG);
        let pos_big = self.k(out, ty, BIG);
        let bl = self.sel(out, ok, sq_lo, neg_big);
        let bh = self.sel(out, ok, sq_hi, pos_big);
        r.bounds = Some((Some(bl), Some(bh)));
        r
    }

    /// `a × b`: `a.c b.c + a.c b.l + b.c a.l`, and in `err` each error through the other's
    /// centre and the product of the radii; every number where either reaches past `CAP`.
    fn mul(&mut self, out: &mut Block, a: &A, b: &A, ty: TypeId) -> A {
        if self.is_exact(b) {
            return self.scale(out, a, b.c, ty);
        }
        if self.is_exact(a) {
            return self.scale(out, b, a.c, ty);
        }
        if a.c == b.c && a.l == b.l && a.s == b.s && a.e == b.e {
            return self.sqr(out, a, ty);
        }
        let a = self.compact(out, a, ty);
        let b = self.compact(out, b, ty);
        let (a, oka) = self.held(out, &a, ty);
        let (b, okb) = self.held(out, &b, ty);
        let (a, b) = (&a, &b);
        let c = self.bin(out, BinOp::Mul, a.c, b.c, ty);
        let mut l = Vec::new();
        for i in 0..self.n {
            let x = self.bin(out, BinOp::Mul, a.c, b.l[i], ty);
            let y = self.bin(out, BinOp::Mul, b.c, a.l[i], ty);
            l.push(self.bin(out, BinOp::Add, x, y, ty));
        }
        let ra = self.rad(out, a, ty);
        let rb = self.rad(out, b, ty);
        let cap = self.k(out, ty, CAP);
        let ra = self.builtin(out, Builtin::Min, vec![ra, cap], ty);
        let rb = self.builtin(out, Builtin::Min, vec![rb, cap], ty);
        let cross = self.bin(out, BinOp::Mul, ra, rb, ty);
        let aca = self.builtin(out, Builtin::Abs, vec![a.c], ty);
        let acb = self.builtin(out, Builtin::Abs, vec![b.c], ty);
        let ae = self.builtin(out, Builtin::Min, vec![a.e, cap], ty);
        let be = self.builtin(out, Builtin::Min, vec![b.e, cap], ty);
        let ea = self.bin(out, BinOp::Mul, acb, ae, ty);
        let eb = self.bin(out, BinOp::Mul, aca, be, ty);
        let e = self.bin(out, BinOp::Add, ea, eb, ty);
        let e = self.bin(out, BinOp::Add, e, cross, ty);
        // Rounding, in units of u = 2⁻²⁴, by the operands' own parts rather than the result's
        // (a slope's two products can cancel; their rounding doesn't): the centre's product 1,
        // each slope's two products and sum 2 of `|a.c| |b.l| + |b.c| |a.l|`, the error's three
        // products and two sums 3 of it, the radii's own sums (n + 1) of their product, and the
        // point code's product 1 of `(|a.c| + ra) (|b.c| + rb)`: in all at most
        // `2 |a.c b.c| + 4 (|a.c| rb + |b.c| ra) + (n + 5) ra rb`.
        let cc = self.bin(out, BinOp::Mul, aca, acb, ty);
        let x = self.bin(out, BinOp::Mul, aca, rb, ty);
        let y = self.bin(out, BinOp::Mul, acb, ra, ty);
        let xy = self.bin(out, BinOp::Add, x, y, ty);
        let k2 = self.k(out, ty, 2.0 * U);
        let k4 = self.k(out, ty, 4.0 * U);
        let kn = self.k(out, ty, (self.n as f64 + 5.0) * U);
        let m1 = self.bin(out, BinOp::Mul, cc, k2, ty);
        let m2 = self.bin(out, BinOp::Mul, xy, k4, ty);
        let m3 = self.bin(out, BinOp::Mul, cross, kn, ty);
        let m = self.bin(out, BinOp::Add, m1, m2, ty);
        let m = self.bin(out, BinOp::Add, m, m3, ty);
        // And the margin's own rounding: an ulp of it.
        let k = self.k(out, ty, 1.0 + 2.0 * EPS);
        let m = self.bin(out, BinOp::Mul, m, k, ty);
        let r = self.grown(out, A::plain(c, l, e), ty, (0.0, 0.0), Some(m));
        // An operand past `CAP` (every number) makes every number of the product: its radius
        // was held to `CAP` above only to keep the arithmetic finite, which bounds nothing.
        let bt = self.bool_ty;
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, oka, okb));
        let every = self.every(out, ty);
        self.pick(out, ok, &r, &every)
    }

    /// `a`, or every number where it reaches past `CAP` (so a product of two stays finite and
    /// makes no `∞ × 0`), and whether it reaches no further than `CAP` (`within`).
    fn held(&mut self, out: &mut Block, a: &A, ty: TypeId) -> (A, ValueId) {
        let ok = self.within(out, a);
        let every = self.every(out, ty);
        (self.pick(out, ok, a, &every), ok)
    }

    /// Whether every value of `a` is within `CAP` of 0 (a `bool`; false for a NaN). One that
    /// reaches past it is taken as every number, as an error of `BIG` is: `BIG` stands for no
    /// bound, so what a rule makes of it (a scaling by a small number, a product, a root) is
    /// no bound either, however small the number it comes to.
    fn within(&mut self, out: &mut Block, a: &A) -> ValueId {
        let ty = self.ty(a.c);
        let m = self.magnitude(out, a, ty);
        // A vector's largest component (a select takes one `bool`): the whole vector is every
        // number where any component is.
        let f = self.m.types.f32();
        let m = match self.width(ty) {
            Some(k) => {
                let mut x = self.emit(out, f, Expr::Extract(m, 0));
                for j in 1..k as u32 {
                    let y = self.emit(out, f, Expr::Extract(m, j));
                    x = self.builtin(out, Builtin::Max, vec![x, y], f);
                }
                x
            }
            None => m,
        };
        let cap = self.k(out, f, CAP);
        self.cmp(out, BinOp::Le, m, cap)
    }

    /// `r`, or every number unless each of `forms` is `within` `CAP`.
    fn unless_unbounded(&mut self, out: &mut Block, forms: &[A], r: A, ty: TypeId) -> A {
        let bt = self.bool_ty;
        let mut ok = None;
        for a in forms {
            let w = self.within(out, a);
            ok = Some(match ok {
                Some(o) => self.emit(out, bt, Expr::Binary(BinOp::And, o, w)),
                None => w,
            });
        }
        let Some(ok) = ok else { return r };
        let every = self.every(out, ty);
        let mut res = self.pick(out, ok, &r, &every);
        if let Some((bl, bh)) = r.bounds {
            let nbig = self.k(out, ty, -BIG);
            let big = self.k(out, ty, BIG);
            let nlo = bl.map(|v| self.sel(out, ok, v, nbig));
            let nhi = bh.map(|v| self.sel(out, ok, v, big));
            res.bounds = Some((nlo, nhi));
        }
        res
    }

    /// Every number: centre 0, error `BIG`.
    fn every(&mut self, out: &mut Block, ty: TypeId) -> A {
        let z = self.zero(out, ty);
        let big = self.k(out, ty, BIG);
        A::plain(z, vec![z; self.n], big)
    }

    /// A function of `a` that is convex or concave on `a`'s range `[lo, hi]`, as the line
    /// `alpha x + zeta` and `delta` about it: `f - alpha x`'s extremes on the range are at its
    /// ends and at `xs` (clamped into the range), where `f'(xs) = alpha`; `zeta` and `delta` are
    /// their middle and half their spread, so any `alpha` gives a sound form. `f` gives the
    /// function's values; `fu`: its rounding in ulps, CPU and GPU.
    #[allow(clippy::too_many_arguments)]
    fn chebyshev(
        &mut self,
        out: &mut Block,
        a: &A,
        (lo, hi): (ValueId, ValueId),
        alpha: ValueId,
        xs: ValueId,
        f: &mut dyn FnMut(&mut Self, &mut Block, ValueId) -> ValueId,
        ty: TypeId,
        (cpu, gpu): (f64, f64),
    ) -> A {
        let xs = self.builtin(out, Builtin::Clamp, vec![xs, lo, hi], ty);
        let mut g = Vec::new();
        for x in [lo, hi, xs] {
            let fx = f(self, out, x);
            let ax = self.bin(out, BinOp::Mul, alpha, x, ty);
            g.push(self.bin(out, BinOp::Sub, fx, ax, ty));
        }
        let gmin = self.builtin(out, Builtin::Min, vec![g[0], g[1]], ty);
        let gmin = self.builtin(out, Builtin::Min, vec![gmin, g[2]], ty);
        let gmax = self.builtin(out, Builtin::Max, vec![g[0], g[1]], ty);
        let gmax = self.builtin(out, Builtin::Max, vec![gmax, g[2]], ty);
        let half = self.k(out, ty, 0.5);
        let zl = self.bin(out, BinOp::Mul, gmin, half, ty);
        let zh = self.bin(out, BinOp::Mul, gmax, half, ty);
        let zeta = self.bin(out, BinOp::Add, zl, zh, ty);
        let delta = self.bin(out, BinOp::Sub, zh, zl, ty);
        let ac = self.bin(out, BinOp::Mul, a.c, alpha, ty);
        let c = self.bin(out, BinOp::Add, ac, zeta, ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, a.l[i], alpha, ty)).collect();
        let s = a.s.iter().map(|&(id, v)| (id, self.bin(out, BinOp::Mul, v, alpha, ty))).collect();
        let aa = self.builtin(out, Builtin::Abs, vec![alpha], ty);
        let e = self.bin(out, BinOp::Mul, a.e, aa, ty);
        let e = self.bin(out, BinOp::Add, e, delta, ty);
        // Where `|alpha x|` is far larger than the values (a steep line far from 0), its
        // rounding: ulps of it.
        let ax = self.builtin(out, Builtin::Abs, vec![lo], ty);
        let bx = self.builtin(out, Builtin::Abs, vec![hi], ty);
        let mx = self.builtin(out, Builtin::Max, vec![ax, bx], ty);
        let am = self.bin(out, BinOp::Mul, aa, mx, ty);
        let k = self.k(out, ty, self.ulps((cpu + 3.0, gpu + 3.0)));
        let am = self.bin(out, BinOp::Mul, am, k, ty);
        // Rounding, with `M` the result's magnitude and `kf` the function's own ulps: `f` at the
        // three points (2 kf ulps of `M` in all, the ends being values the form holds) and at the
        // point code's (kf more, counted with them), the line's products `alpha x` and sums
        // (`kf + 3` ulps of `|alpha| max(|lo|, |hi|)`, above), and its centre, slopes and error
        // (2 more ulps of `M`, and half for the margin's own).
        self.grown(
            out,
            A { c, l, s, e, bounds: None },
            ty,
            (2.0 * cpu + 2.5, 2.0 * gpu + 2.5),
            Some(am),
        )
    }

    /// The slope between `(lo, f(lo))` and `(hi, f(hi))` (`hi > lo` always: the ends are
    /// rounded apart).
    fn slope(
        &mut self,
        out: &mut Block,
        (lo, hi): (ValueId, ValueId),
        (fl, fh): (ValueId, ValueId),
        ty: TypeId,
    ) -> ValueId {
        let num = self.bin(out, BinOp::Sub, fh, fl, ty);
        let den = self.bin(out, BinOp::Sub, hi, lo, ty);
        let t = self.k(out, ty, 1.0e-37);
        let den = self.builtin(out, Builtin::Max, vec![den, t], ty);
        self.bin(out, BinOp::Div, num, den, ty)
    }

    fn sqrt(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        let (lo, hi) = self.ends(out, a, ty);
        let z = self.k(out, ty, 0.0);
        let lo = self.builtin(out, Builtin::Max, vec![lo, z], ty);
        let hi = self.builtin(out, Builtin::Max, vec![hi, lo], ty);
        let fl = self.builtin(out, Builtin::Sqrt, vec![lo], ty);
        let fh = self.builtin(out, Builtin::Sqrt, vec![hi], ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        // Concave: f - alpha x is most where 1 / (2 sqrt x) = alpha, x = 1 / (4 alpha²).
        let a2 = self.bin(out, BinOp::Mul, alpha, alpha, ty);
        let four = self.k(out, ty, 4.0);
        let a24 = self.bin(out, BinOp::Mul, a2, four, ty);
        let t = self.k(out, ty, 1.0e-30);
        let a24 = self.builtin(out, Builtin::Max, vec![a24, t], ty);
        let one = self.k(out, ty, 1.0);
        let xs = self.bin(out, BinOp::Div, one, a24, ty);
        let mut f =
            |s: &mut Self, out: &mut Block, x: ValueId| s.builtin(out, Builtin::Sqrt, vec![x], ty);
        // WGSL: inherited from 1 / inverseSqrt (2 + 2.5 ulp); WASM: correctly rounded.
        self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (0.5, 5.0))
    }

    /// `sin(a)` or (`cos`) `cos(a)`: the tangent line at the form's centre, with Taylor's
    /// remainder in `err` (both bend by at most 1, so off the line by at most half the form's
    /// reach squared), never more than the range `[-1, 1]` allows.
    fn sin_cos(&mut self, out: &mut Block, a: &A, ty: TypeId, cos: bool) -> A {
        let r = if cos {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.sin_cos(out, &x[0], t, true))
        } else {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.sin_cos(out, &x[0], t, false))
        };
        if let Some(r) = r {
            return r;
        }
        let a = self.compact(out, a, ty);
        let (f, df) = if cos {
            let c = self.builtin(out, Builtin::Cos, vec![a.c], ty);
            let sn = self.builtin(out, Builtin::Sin, vec![a.c], ty);
            let d = self.emit(out, ty, Expr::Unary(UnOp::Neg, sn));
            (c, d)
        } else {
            let c = self.builtin(out, Builtin::Sin, vec![a.c], ty);
            let d = self.builtin(out, Builtin::Cos, vec![a.c], ty);
            (c, d)
        };
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, df, a.l[i], ty)).collect();
        let adf = self.builtin(out, Builtin::Abs, vec![df], ty);
        let e = self.bin(out, BinOp::Mul, adf, a.e, ty);
        let r = self.rad(out, &a, ty);
        let r2 = self.bin(out, BinOp::Mul, r, r, ty);
        let half = self.k(out, ty, 0.5);
        let rem = self.bin(out, BinOp::Mul, r2, half, ty);
        // WGSL's sin and cos: within 2^-11 absolutely on [-pi, pi]; past it, nothing: the
        // range's.
        let abs_err = self.k(out, ty, if self.gpu() { (2f64).powi(-11) } else { 0.0 });
        let rem = self.bin(out, BinOp::Add, rem, abs_err, ty);
        let form = self.grown(out, A::plain(f, l, e), ty, (4.0, 4.0), Some(rem));
        let one = self.k(out, ty, 1.0);
        let none = self.k(out, ty, -1.0);
        let full = self.of_ends(out, none, one, ty);
        let bt = self.bool_ty;
        let fine = self.within(out, &a);
        let lim = self.k(out, ty, std::f64::consts::PI);
        let ac = self.builtin(out, Builtin::Abs, vec![a.c], ty);
        let reach = self.bin(out, BinOp::Add, ac, r, ty);
        let in_range = self.cmp(out, BinOp::Le, reach, lim);
        let gpu_ok = if self.gpu() { in_range } else { fine };
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, fine, gpu_ok));
        // A tighter of the two where the line's reach passes the range: the range alone.
        let (lo, hi) = self.ends(out, &form, ty);
        let wide = self.bin(out, BinOp::Sub, hi, lo, ty);
        let two = self.k(out, ty, 2.0);
        let narrow = self.cmp(out, BinOp::Lt, wide, two);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok, narrow));
        self.pick(out, ok, &form, &full)
    }

    /// `atan2(y, x)`: its tangent plane at the forms' centres, with Taylor's remainder in `err`:
    /// the Hessian of `atan2` has norm `1 / r²`, so off the plane it is within half of that,
    /// least `r` over the forms' ranges, times their reach squared. Where those ranges hold the
    /// origin or reach the cut along the negative x-axis, all of `[-pi, pi]`.
    fn atan2(&mut self, out: &mut Block, y: &A, x: &A, ty: TypeId) -> A {
        if let Some(r) =
            self.per_comp(out, &[y, x], ty, |s, out, a, t| s.atan2(out, &a[0], &a[1], t))
        {
            return r;
        }
        let y = self.compact(out, y, ty);
        let x = self.compact(out, x, ty);
        let (y, x) = (&y, &x);
        let ry = self.rad(out, y, ty);
        let rx = self.rad(out, x, ty);
        let z = self.k(out, ty, 0.0);
        let ay = self.builtin(out, Builtin::Abs, vec![y.c], ty);
        let ax = self.builtin(out, Builtin::Abs, vec![x.c], ty);
        let dy = self.bin(out, BinOp::Sub, ay, ry, ty);
        let dy = self.builtin(out, Builtin::Max, vec![dy, z], ty);
        let dx = self.bin(out, BinOp::Sub, ax, rx, ty);
        let dx = self.builtin(out, Builtin::Max, vec![dx, z], ty);
        let dy2 = self.bin(out, BinOp::Mul, dy, dy, ty);
        let dx2 = self.bin(out, BinOp::Mul, dx, dx, ty);
        let rmin2 = self.bin(out, BinOp::Add, dy2, dx2, ty);
        // The least r², rounded down a little: the remainder's divisor.
        let shrink = self.k(out, ty, 1.0 - 16.0 * EPS);
        let rmin2 = self.bin(out, BinOp::Mul, rmin2, shrink, ty);
        let cy2 = self.bin(out, BinOp::Mul, y.c, y.c, ty);
        let cx2 = self.bin(out, BinOp::Mul, x.c, x.c, ty);
        let rc2 = self.bin(out, BinOp::Add, cy2, cx2, ty);
        let tiny = self.k(out, ty, 1.0e-30);
        let rc2 = self.builtin(out, Builtin::Max, vec![rc2, tiny], ty);
        let ddy = self.bin(out, BinOp::Div, x.c, rc2, ty);
        let ncy = self.emit(out, ty, Expr::Unary(UnOp::Neg, y.c));
        let ddx = self.bin(out, BinOp::Div, ncy, rc2, ty);
        let c = self.builtin(out, Builtin::Atan2, vec![y.c, x.c], ty);
        let l = (0..self.n)
            .map(|i| {
                let a = self.bin(out, BinOp::Mul, ddy, y.l[i], ty);
                let b = self.bin(out, BinOp::Mul, ddx, x.l[i], ty);
                self.bin(out, BinOp::Add, a, b, ty)
            })
            .collect();
        let ady = self.builtin(out, Builtin::Abs, vec![ddy], ty);
        let adx = self.builtin(out, Builtin::Abs, vec![ddx], ty);
        let ey = self.bin(out, BinOp::Mul, ady, y.e, ty);
        let ex = self.bin(out, BinOp::Mul, adx, x.e, ty);
        let e = self.bin(out, BinOp::Add, ey, ex, ty);
        let ry2 = self.bin(out, BinOp::Mul, ry, ry, ty);
        let rx2 = self.bin(out, BinOp::Mul, rx, rx, ty);
        let reach2 = self.bin(out, BinOp::Add, ry2, rx2, ty);
        let half = self.k(out, ty, 0.5);
        let rem = self.bin(out, BinOp::Mul, reach2, half, ty);
        let safe = self.builtin(out, Builtin::Max, vec![rmin2, tiny], ty);
        let rem = self.bin(out, BinOp::Div, rem, safe, ty);
        // The partials' own rounding, and WGSL's atan2 (within 4096 ulps of pi, and 2^-20).
        let abs_err = self.k(out, ty, if self.gpu() { (2f64).powi(-20) } else { 0.0 });
        let rem = self.bin(out, BinOp::Add, rem, abs_err, ty);
        let form = self.grown(out, A::plain(c, l, e), ty, (8.0, 8192.0), Some(rem));
        // The cut: x reaching zero or below while y spans zero (which the origin also needs).
        let bt = self.bool_ty;
        let xlo = self.bin(out, BinOp::Sub, x.c, rx, ty);
        let x_neg = self.cmp(out, BinOp::Le, xlo, z);
        let y_spans = self.cmp(out, BinOp::Le, ay, ry);
        let cut = self.emit(out, bt, Expr::Binary(BinOp::And, x_neg, y_spans));
        let pi = std::f64::consts::PI;
        let lo = self.k(out, ty, -pi);
        let hi = self.k(out, ty, pi);
        let full = self.of_ends(out, lo, hi, ty);
        let w = self.within(out, y);
        let w2 = self.within(out, x);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, w, w2));
        let not_cut = self.emit(out, bt, Expr::Unary(UnOp::Not, cut));
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok, not_cut));
        self.pick(out, ok, &form, &full)
    }

    /// `log(a)` (`base2 == false`) or `log2(a)` (`base2 == true`): strictly concave on `(0, ∞)`,
    /// Chebyshev linearization with `f'(xs) = alpha`. Unbounded if `lo <= 1e-37`.
    fn log(&mut self, out: &mut Block, a: &A, ty: TypeId, base2: bool) -> A {
        let r = if base2 {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.log(out, &x[0], t, true))
        } else {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.log(out, &x[0], t, false))
        };
        if let Some(r) = r {
            return r;
        }
        let (lo0, hi0) = self.ends(out, a, ty);
        let tiny_pos = self.k(out, ty, 1.0e-37);
        let ok = self.cmp(out, BinOp::Gt, lo0, tiny_pos);
        let one = self.k(out, ty, 1.0);
        let two = self.k(out, ty, 2.0);
        let lo = self.sel(out, ok, lo0, one);
        let hi = self.sel(out, ok, hi0, two);
        let hi = self.builtin(out, Builtin::Max, vec![hi, lo], ty);
        let b_op = if base2 { Builtin::Log2 } else { Builtin::Log };
        let fl = self.builtin(out, b_op, vec![lo], ty);
        let fh = self.builtin(out, b_op, vec![hi], ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        // Concave: `f'(xs) = 1 / (xs * scale) = alpha` => `xs = 1 / (alpha * scale)`.
        let scale = self.k(out, ty, if base2 { std::f64::consts::LN_2 } else { 1.0 });
        let den = self.bin(out, BinOp::Mul, alpha, scale, ty);
        let t = self.k(out, ty, 1.0e-37);
        let den = self.builtin(out, Builtin::Max, vec![den, t], ty);
        let xs = self.bin(out, BinOp::Div, one, den, ty);
        let mut f = |s: &mut Self, out: &mut Block, x: ValueId| s.builtin(out, b_op, vec![x], ty);
        let r = self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (4.0, 6.0));
        // WGSL: 2^-21 absolute on [0.5, 2.0], 3 ulp elsewhere.
        let abs_err = self.k(out, ty, if self.gpu() { (2f64).powi(-20) } else { 0.0 });
        let r = self.grown(out, r, ty, (0.0, 0.0), Some(abs_err));
        let every = self.every(out, ty);
        self.pick(out, ok, &r, &every)
    }

    /// `exp2(a)`: strictly convex, identical to `exp` with `ln(2)` scaling.
    fn exp2(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.exp2(out, &x[0], t)) {
            return r;
        }
        let (lo0, hi0) = self.ends(out, a, ty);
        let floor = self.k(out, ty, -120.0);
        let ceil = self.k(out, ty, 115.0);
        let lo = self.builtin(out, Builtin::Clamp, vec![lo0, floor, ceil], ty);
        let hi = self.builtin(out, Builtin::Clamp, vec![hi0, lo, ceil], ty);
        let fl = self.builtin(out, Builtin::Exp2, vec![lo], ty);
        let fh = self.builtin(out, Builtin::Exp2, vec![hi], ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        let inv_ln2 = self.k(out, ty, 1.0 / std::f64::consts::LN_2);
        let al = self.bin(out, BinOp::Mul, alpha, inv_ln2, ty);
        let t = self.k(out, ty, 1.0e-37);
        let al = self.builtin(out, Builtin::Max, vec![al, t], ty);
        let xs = self.builtin(out, Builtin::Log2, vec![al], ty);
        let mut f =
            |s: &mut Self, out: &mut Block, x: ValueId| s.builtin(out, Builtin::Exp2, vec![x], ty);
        let r = self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (4.0, 3.0));
        let below = self.bin(out, BinOp::Sub, lo, lo0, ty);
        let drop = self.bin(out, BinOp::Mul, below, alpha, ty);
        let drop = self.bin(out, BinOp::Add, drop, fl, ty);
        let held = self.cmp(out, BinOp::Lt, lo0, floor);
        let z = self.zero(out, ty);
        let drop = self.sel(out, held, drop, z);
        let r = self.grown(out, r, ty, (0.0, 0.0), Some(drop));
        let fits = self.cmp(out, BinOp::Le, hi0, ceil);
        let every = self.every(out, ty);
        let r = self.pick(out, fits, &r, &every);
        if !self.gpu() {
            return r;
        }
        let al = self.builtin(out, Builtin::Abs, vec![lo], ty);
        let ah = self.builtin(out, Builtin::Abs, vec![hi], ty);
        let ax = self.builtin(out, Builtin::Max, vec![al, ah], ty);
        let lim = self.k(out, ty, 200.0);
        let ax = self.builtin(out, Builtin::Min, vec![ax, lim], ty);
        let four = self.k(out, ty, 4.0 * EPS);
        let six = self.k(out, ty, 6.0 * EPS);
        let kx = self.bin(out, BinOp::Mul, ax, four, ty);
        let kx = self.bin(out, BinOp::Add, kx, six, ty);
        let m = self.magnitude(out, &r, ty);
        let extra = self.bin(out, BinOp::Mul, m, kx, ty);
        self.grown(out, r, ty, (0.0, 0.0), Some(extra))
    }

    /// `pow(a, b)` for inactive `b`: Chebyshev linearization on `a >= 0` (`b > 0`, convex for
    /// `b >= 1`, concave for `0 < b < 1`) or `a > 0` (`b <= 0`, convex). For active `b` with
    /// `a > 0`, reduces to `exp2(b * log2(a))`.
    fn pow_const_exp(&mut self, out: &mut Block, a: &A, b_val: ValueId, ty: TypeId) -> A {
        if let Some(k) = self.width(ty) {
            let f = self.m.types.f32();
            let comps = self.split(out, a, k);
            let parts: Vec<A> = (0..k as usize)
                .map(|j| {
                    let bj = self.emit(out, f, Expr::Extract(b_val, j as u32));
                    self.pow_const_exp(out, &comps[j], bj, f)
                })
                .collect();
            return self.gather(out, &parts, ty);
        }
        let (lo0, hi0) = self.ends(out, a, ty);
        let zero = self.k(out, ty, 0.0);
        let one = self.k(out, ty, 1.0);
        let two = self.k(out, ty, 2.0);
        let tiny_pos = self.k(out, ty, 1.0e-37);
        let bt = self.bool_ty;
        let b_pos = self.cmp(out, BinOp::Gt, b_val, zero);
        let b_zero = self.cmp(out, BinOp::Eq, b_val, zero);
        let b_one = self.cmp(out, BinOp::Eq, b_val, one);
        let b_neg = self.cmp(out, BinOp::Lt, b_val, zero);
        let lo_ge0 = self.cmp(out, BinOp::Ge, lo0, zero);
        let lo_gt0 = self.cmp(out, BinOp::Gt, lo0, tiny_pos);
        // Valid domain: `lo >= 0` when `b > 0`, `lo > 0` when `b < 0`, any finite when `b == 0`.
        let ok_pos = self.emit(out, bt, Expr::Binary(BinOp::And, b_pos, lo_ge0));
        let ok_neg = self.emit(out, bt, Expr::Binary(BinOp::And, b_neg, lo_gt0));
        let ok_dom = self.emit(out, bt, Expr::Binary(BinOp::Or, ok_pos, ok_neg));
        let cap_b = self.k(out, ty, 64.0);
        let ab = self.builtin(out, Builtin::Abs, vec![b_val], ty);
        let b_sane = self.cmp(out, BinOp::Le, ab, cap_b);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok_dom, b_sane));
        let lo = self.sel(out, ok, lo0, one);
        let hi = self.sel(out, ok, hi0, two);
        let hi = self.builtin(out, Builtin::Max, vec![hi, lo], ty);
        let fl = self.builtin(out, Builtin::Pow, vec![lo, b_val], ty);
        let fh = self.builtin(out, Builtin::Pow, vec![hi, b_val], ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        // `b * xs^(b - 1) = alpha` => `xs = (alpha / b)^(1 / (b - 1))`.
        let bm1 = self.bin(out, BinOp::Sub, b_val, one, ty);
        let abm1 = self.builtin(out, Builtin::Abs, vec![bm1], ty);
        let eps_b = self.k(out, ty, 1.0e-6);
        let safe_bm1 = self.cmp(out, BinOp::Gt, abm1, eps_b);
        let bm1_use = self.sel(out, safe_bm1, bm1, one);
        let inv_bm1 = self.bin(out, BinOp::Div, one, bm1_use, ty);
        let b_use = self.sel(out, ok, b_val, two);
        let ratio = self.bin(out, BinOp::Div, alpha, b_use, ty);
        let ratio = self.builtin(out, Builtin::Max, vec![ratio, tiny_pos], ty);
        let xs_raw = self.builtin(out, Builtin::Pow, vec![ratio, inv_bm1], ty);
        let xs = self.sel(out, safe_bm1, xs_raw, lo);
        let mut f = |s: &mut Self, out: &mut Block, x: ValueId| {
            s.builtin(out, Builtin::Pow, vec![x, b_use], ty)
        };
        let r = self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (8.0, 32.0));
        // Guard against overflow in `fl`/`fh`/`r`.
        let r_ok = self.within(out, &r);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok, r_ok));
        let every = self.every(out, ty);
        let r = self.pick(out, ok, &r, &every);
        let one_form = self.exact(out, one);
        let r = self.pick(out, b_one, a, &r);
        self.pick(out, b_zero, &one_form, &r)
    }

    /// `fract(a)`: exact linear `a - floor(lo)` whenever `floor(lo) == floor(hi)` (single period),
    /// otherwise `[0, 1]`. Preserves full slopes inside every repetition cell!
    fn fract(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.fract(out, &x[0], t)) {
            return r;
        }
        let (lo, hi) = self.ends(out, a, ty);
        let fl = self.builtin(out, Builtin::Floor, vec![lo], ty);
        let fh = self.builtin(out, Builtin::Floor, vec![hi], ty);
        let same = self.cmp(out, BinOp::Eq, fl, fh);
        let fine = self.within(out, a);
        let bt = self.bool_ty;
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, same, fine));
        let fl_exact = self.exact(out, fl);
        let shifted = self.add(out, a, &fl_exact, ty, true);
        let zero = self.k(out, ty, 0.0);
        let one = self.k(out, ty, 1.0);
        let unit = self.of_ends(out, zero, one, ty);
        self.pick(out, ok, &shifted, &unit)
    }

    /// `a % k` (WGSL `a - k * trunc(a / k)`) for inactive `k`: exact linear shift when `trunc(a / k)`
    /// is constant across the box, otherwise `[-|k|, |k|]`.
    fn rem_const(&mut self, out: &mut Block, a: &A, k: ValueId, ty: TypeId) -> A {
        if let Some(w) = self.width(ty) {
            let f = self.m.types.f32();
            let comps = self.split(out, a, w);
            let parts: Vec<A> = (0..w as usize)
                .map(|j| {
                    let kj = self.emit(out, f, Expr::Extract(k, j as u32));
                    self.rem_const(out, &comps[j], kj, f)
                })
                .collect();
            return self.gather(out, &parts, ty);
        }
        let ak = self.builtin(out, Builtin::Abs, vec![k], ty);
        let tiny_pos = self.k(out, ty, 1.0e-37);
        let nz = self.cmp(out, BinOp::Gt, ak, tiny_pos);
        let one = self.k(out, ty, 1.0);
        let k_safe = self.sel(out, nz, k, one);
        let q = self.divide(out, a, k_safe, ty);
        let (qlo, qhi) = self.ends(out, &q, ty);
        let tl = self.builtin(out, Builtin::Trunc, vec![qlo], ty);
        let th = self.builtin(out, Builtin::Trunc, vec![qhi], ty);
        let same = self.cmp(out, BinOp::Eq, tl, th);
        let fine = self.within(out, a);
        let bt = self.bool_ty;
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, same, fine));
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok, nz));
        let shift = self.bin(out, BinOp::Mul, k_safe, tl, ty);
        let shift_f = self.exact(out, shift);
        let linear = self.add(out, a, &shift_f, ty, true);
        let nak = self.emit(out, ty, Expr::Unary(UnOp::Neg, ak));
        let bounded = self.of_ends(out, nak, ak, ty);
        let every = self.every(out, ty);
        let fallback = self.pick(out, nz, &bounded, &every);
        self.pick(out, ok, &linear, &fallback)
    }

    /// `atan(a)`: tangent at `a.c` with global `|f''| <= 3√3 / 8 < 0.65`, intersected against
    /// `[atan(lo), atan(hi)]` (whichever is narrower).
    fn atan(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.atan(out, &x[0], t)) {
            return r;
        }
        let a = self.compact(out, a, ty);
        let c = self.builtin(out, Builtin::Atan, vec![a.c], ty);
        let one = self.k(out, ty, 1.0);
        let c2 = self.bin(out, BinOp::Mul, a.c, a.c, ty);
        let den = self.bin(out, BinOp::Add, one, c2, ty);
        let df = self.bin(out, BinOp::Div, one, den, ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, df, a.l[i], ty)).collect();
        let e = self.bin(out, BinOp::Mul, df, a.e, ty);
        let r = self.rad(out, &a, ty);
        let r2 = self.bin(out, BinOp::Mul, r, r, ty);
        let k = self.k(out, ty, 0.325);
        let rem = self.bin(out, BinOp::Mul, r2, k, ty);
        let form = self.grown(out, A::plain(c, l, e), ty, (8.0, 16.0), Some(rem));
        let (lo, hi) = self.ends(out, &a, ty);
        let flo = self.builtin(out, Builtin::Atan, vec![lo], ty);
        let fhi = self.builtin(out, Builtin::Atan, vec![hi], ty);
        let mono = self.of_ends(out, flo, fhi, ty);
        let (alo, ahi) = self.ends(out, &form, ty);
        let aw = self.bin(out, BinOp::Sub, ahi, alo, ty);
        let mw = self.bin(out, BinOp::Sub, fhi, flo, ty);
        let bt = self.bool_ty;
        let fine = self.within(out, &a);
        let tighter = self.cmp(out, BinOp::Lt, aw, mw);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, fine, tighter));
        self.pick(out, ok, &form, &mono)
    }

    /// `tan(a)`: tangent at `a.c` when `[lo, hi]` stays strictly inside one `(-π/2, π/2)` period
    /// (modulo `π`) away from the asymptotes, with `|f''(x)| <= 2 |tan x| / cos²x` bounded at the
    /// endpoints.
    fn tan(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.tan(out, &x[0], t)) {
            return r;
        }
        let a = self.compact(out, a, ty);
        let (lo, hi) = self.ends(out, &a, ty);
        let pi = self.k(out, ty, std::f64::consts::PI);
        let hpi = self.k(out, ty, std::f64::consts::FRAC_PI_2);
        let slo = self.bin(out, BinOp::Add, lo, hpi, ty);
        let shi = self.bin(out, BinOp::Add, hi, hpi, ty);
        let qlo = self.bin(out, BinOp::Div, slo, pi, ty);
        let qhi = self.bin(out, BinOp::Div, shi, pi, ty);
        let plo = self.builtin(out, Builtin::Floor, vec![qlo], ty);
        let phi = self.builtin(out, Builtin::Floor, vec![qhi], ty);
        let same_period = self.cmp(out, BinOp::Eq, plo, phi);
        let cc = self.builtin(out, Builtin::Cos, vec![a.c], ty);
        let cl = self.builtin(out, Builtin::Cos, vec![lo], ty);
        let ch = self.builtin(out, Builtin::Cos, vec![hi], ty);
        let acl = self.builtin(out, Builtin::Abs, vec![cl], ty);
        let ach = self.builtin(out, Builtin::Abs, vec![ch], ty);
        let acc = self.builtin(out, Builtin::Abs, vec![cc], ty);
        let cmin = self.builtin(out, Builtin::Min, vec![acl, ach], ty);
        let cmin = self.builtin(out, Builtin::Min, vec![cmin, acc], ty);
        let margin = self.k(out, ty, 1.0e-2);
        let away = self.cmp(out, BinOp::Gt, cmin, margin);
        let bt = self.bool_ty;
        let fine = self.within(out, &a);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, same_period, away));
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, ok, fine));
        let cmin_safe = self.builtin(out, Builtin::Max, vec![cmin, margin], ty);
        let cmin2 = self.bin(out, BinOp::Mul, cmin_safe, cmin_safe, ty);
        let cmin3 = self.bin(out, BinOp::Mul, cmin_safe, cmin2, ty);
        let one = self.k(out, ty, 1.0);
        let cc_safe = self.sel(out, ok, cc, one);
        let cc2 = self.bin(out, BinOp::Mul, cc_safe, cc_safe, ty);
        let df = self.bin(out, BinOp::Div, one, cc2, ty);
        let c = self.builtin(out, Builtin::Tan, vec![a.c], ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, df, a.l[i], ty)).collect();
        let e = self.bin(out, BinOp::Mul, df, a.e, ty);
        // `|f''(x)| = 2 |sin x| / |cos x|^3 <= 2 / cmin^3`, so Taylor remainder `<= r^2 / cmin^3`.
        let r = self.rad(out, &a, ty);
        let r2 = self.bin(out, BinOp::Mul, r, r, ty);
        let rem = self.bin(out, BinOp::Div, r2, cmin3, ty);
        let form = self.grown(out, A::plain(c, l, e), ty, (8.0, 32.0), Some(rem));
        let every = self.every(out, ty);
        self.pick(out, ok, &form, &every)
    }

    /// `asin(a)` or `acos(a)`: tangent at `a.c` when `max(|lo|, |hi|) < 1 - 1e-3`, with
    /// `|f''(x)| = |x| / (1 - x²)^(3/2)` bounded at `m = max(|lo|, |hi|)`; monotone endpoint fallback.
    fn asin_acos(&mut self, out: &mut Block, a: &A, ty: TypeId, acos: bool) -> A {
        let r = if acos {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.asin_acos(out, &x[0], t, true))
        } else {
            self.per_comp(out, &[a], ty, |s, out, x, t| s.asin_acos(out, &x[0], t, false))
        };
        if let Some(r) = r {
            return r;
        }
        let a = self.compact(out, a, ty);
        let (lo0, hi0) = self.ends(out, &a, ty);
        let one = self.k(out, ty, 1.0);
        let none = self.k(out, ty, -1.0);
        let lo = self.builtin(out, Builtin::Clamp, vec![lo0, none, one], ty);
        let hi = self.builtin(out, Builtin::Clamp, vec![hi0, lo, one], ty);
        let al = self.builtin(out, Builtin::Abs, vec![lo], ty);
        let ah = self.builtin(out, Builtin::Abs, vec![hi], ty);
        let m = self.builtin(out, Builtin::Max, vec![al, ah], ty);
        let lim = self.k(out, ty, 0.999);
        let safe = self.cmp(out, BinOp::Le, m, lim);
        let ac_clamped = self.builtin(out, Builtin::Clamp, vec![a.c, none, one], ty);
        let b_op = if acos { Builtin::Acos } else { Builtin::Asin };
        let c = self.builtin(out, b_op, vec![ac_clamped], ty);
        let c2 = self.bin(out, BinOp::Mul, ac_clamped, ac_clamped, ty);
        let omc2 = self.bin(out, BinOp::Sub, one, c2, ty);
        let floor = self.k(out, ty, 1.0e-4);
        let omc2 = self.builtin(out, Builtin::Max, vec![omc2, floor], ty);
        let denom = self.builtin(out, Builtin::Sqrt, vec![omc2], ty);
        let df_pos = self.bin(out, BinOp::Div, one, denom, ty);
        let df = if acos { self.emit(out, ty, Expr::Unary(UnOp::Neg, df_pos)) } else { df_pos };
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, df, a.l[i], ty)).collect();
        let e = self.bin(out, BinOp::Mul, df_pos, a.e, ty);
        let m2 = self.bin(out, BinOp::Mul, m, m, ty);
        let omm2_raw = self.bin(out, BinOp::Sub, one, m2, ty);
        let omm2 = self.builtin(out, Builtin::Max, vec![omm2_raw, floor], ty);
        let omm2_sqrt = self.builtin(out, Builtin::Sqrt, vec![omm2], ty);
        let omm2_32 = self.bin(out, BinOp::Mul, omm2, omm2_sqrt, ty);
        let r = self.rad(out, &a, ty);
        let r2 = self.bin(out, BinOp::Mul, r, r, ty);
        let half = self.k(out, ty, 0.5);
        let hm = self.bin(out, BinOp::Mul, half, m, ty);
        let hmr2 = self.bin(out, BinOp::Mul, hm, r2, ty);
        let rem = self.bin(out, BinOp::Div, hmr2, omm2_32, ty);
        let form = self.grown(out, A::plain(c, l, e), ty, (8.0, 64.0), Some(rem));
        let fl = self.builtin(out, b_op, vec![lo], ty);
        let fh = self.builtin(out, b_op, vec![hi], ty);
        let (mlo, mhi) = if acos { (fh, fl) } else { (fl, fh) };
        let mono = self.of_ends(out, mlo, mhi, ty);
        let mono = self.rounded(out, mono, ty, (4.0, 64.0));
        let bt = self.bool_ty;
        let fine = self.within(out, &a);
        let ok = self.emit(out, bt, Expr::Binary(BinOp::And, safe, fine));
        self.pick(out, ok, &form, &mono)
    }

    /// `cross(a, b)` on `vec3`: exact bilinear expansion.
    fn cross(&mut self, out: &mut Block, a: &A, b: &A, ty: TypeId) -> A {
        let f = self.m.types.f32();
        let sa = self.split(out, a, 3);
        let sb = self.split(out, b, 3);
        let mut comp = |i: usize, j: usize| -> A {
            let p1 = self.mul(out, &sa[i], &sb[j], f);
            let p2 = self.mul(out, &sa[j], &sb[i], f);
            self.add(out, &p1, &p2, f, true)
        };
        let x = comp(1, 2);
        let y = comp(2, 0);
        let z = comp(0, 1);
        self.gather(out, &[x, y, z], ty)
    }

    /// `length(a)` for a float vector: standard `sqrt(dot(a, a))`, PLUS an exact single-component
    /// shortcut whenever all other components are provably zero (`lo == 0 && hi == 0`), where
    /// `length(a) == |a_j|` identically! Preserves AFk noise symbols across `length(max(q, 0))`
    /// on every face of `sd_box` and `sd_cyl`.
    fn length_vec(&mut self, out: &mut Block, a: &A, at: TypeId, ty: TypeId) -> A {
        let p = self.mul(out, a, a, at);
        let s = self.sum(out, &p, at, ty);
        let mut r = self.sqrt(out, &s, ty);
        r = self.rounded(out, r, ty, (4.0, 16.0));
        let Some(k) = self.width(at) else {
            return r;
        };
        if k > 3 {
            return r;
        }
        let comps = self.split(out, a, k);
        let z = self.k(out, ty, 0.0);
        let bt = self.bool_ty;
        let mut is_zero = Vec::with_capacity(k as usize);
        for c in &comps {
            let rc = self.rad(out, c, ty);
            let zc = self.cmp(out, BinOp::Eq, c.c, z);
            let zr = self.cmp(out, BinOp::Eq, rc, z);
            is_zero.push(self.emit(out, bt, Expr::Binary(BinOp::And, zc, zr)));
        }
        for j in 0..k as usize {
            let mut others_zero: Option<ValueId> = None;
            for (m, &zm) in is_zero.iter().enumerate() {
                if m == j {
                    continue;
                }
                others_zero = Some(match others_zero {
                    Some(prev) => self.emit(out, bt, Expr::Binary(BinOp::And, prev, zm)),
                    None => zm,
                });
            }
            if let Some(cond) = others_zero {
                let aj = self.abs(out, &comps[j], ty);
                let aj = self.rounded(out, aj, ty, (4.0, 16.0));
                r = self.pick(out, cond, &aj, &r);
            }
        }
        r
    }

    fn exp(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.exp(out, &x[0], t)) {
            return r;
        }
        let (lo0, hi0) = self.ends(out, a, ty);
        // Held to [-100, 80]: past 80 it may overflow (every number); below -100 it is under
        // `exp(-100)`, which the line's drop from -100 to the range's end covers.
        let floor = self.k(out, ty, -100.0);
        let ceil = self.k(out, ty, 80.0);
        let lo = self.builtin(out, Builtin::Clamp, vec![lo0, floor, ceil], ty);
        let hi = self.builtin(out, Builtin::Clamp, vec![hi0, lo, ceil], ty);
        let fl = self.builtin(out, Builtin::Exp, vec![lo], ty);
        let fh = self.builtin(out, Builtin::Exp, vec![hi], ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        // Convex: least where exp x = alpha.
        let t = self.k(out, ty, 1.0e-37);
        let al = self.builtin(out, Builtin::Max, vec![alpha, t], ty);
        let xs = self.builtin(out, Builtin::Log, vec![al], ty);
        let mut f =
            |s: &mut Self, out: &mut Block, x: ValueId| s.builtin(out, Builtin::Exp, vec![x], ty);
        // std's `exp` on the CPU: within 4 ulps (the interval's count); the GPU's 3 + 2|x|,
        // the 3 here and the rest below.
        let r = self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (4.0, 3.0));
        // Below -100 (where the range was held): `exp` there is between 0 and `exp(lo)`, and the
        // line falls by `alpha` times the distance held.
        let below = self.bin(out, BinOp::Sub, lo, lo0, ty);
        let drop = self.bin(out, BinOp::Mul, below, alpha, ty);
        let drop = self.bin(out, BinOp::Add, drop, fl, ty);
        let held = self.cmp(out, BinOp::Lt, lo0, floor);
        let z = self.zero(out, ty);
        let drop = self.sel(out, held, drop, z);
        let r = self.grown(out, r, ty, (0.0, 0.0), Some(drop));
        let fits = self.cmp(out, BinOp::Le, hi0, ceil);
        let every = self.every(out, ty);
        let r = self.pick(out, fits, &r, &every);
        if !self.gpu() {
            return r;
        }
        // WGSL: 3 + 2|x| ulp of the result, x held to ±200 (past which it's 0 or overflows).
        let al = self.builtin(out, Builtin::Abs, vec![lo], ty);
        let ah = self.builtin(out, Builtin::Abs, vec![hi], ty);
        let ax = self.builtin(out, Builtin::Max, vec![al, ah], ty);
        let lim = self.k(out, ty, 200.0);
        let ax = self.builtin(out, Builtin::Min, vec![ax, lim], ty);
        let four = self.k(out, ty, 4.0 * EPS);
        let six = self.k(out, ty, 6.0 * EPS);
        let kx = self.bin(out, BinOp::Mul, ax, four, ty);
        let kx = self.bin(out, BinOp::Add, kx, six, ty);
        let m = self.magnitude(out, &r, ty);
        let extra = self.bin(out, BinOp::Mul, m, kx, ty);
        self.grown(out, r, ty, (0.0, 0.0), Some(extra))
    }

    /// `1 / a`: on a range of one sign, convex (positive) or concave (negative), with
    /// `-1 / x² = alpha` at `xs`; a range that holds 0, every number.
    fn recip(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.recip(out, &x[0], t)) {
            return r;
        }
        let (lo, hi) = self.ends(out, a, ty);
        // Of one sign, and no nearer 0 than 2⁻¹⁰⁰ (so 1 / x stays finite); else every number,
        // and the line is drawn over [1, 2] instead, to make no infinity.
        let near = self.k(out, ty, 7.9e-31);
        let nnear = self.k(out, ty, -7.9e-31);
        let pos = self.cmp(out, BinOp::Gt, lo, near);
        let neg = self.cmp(out, BinOp::Lt, hi, nnear);
        let bt = self.bool_ty;
        let ok = self.emit(out, bt, Expr::Binary(BinOp::Or, pos, neg));
        let one = self.k(out, ty, 1.0);
        let two = self.k(out, ty, 2.0);
        let lo = self.sel(out, ok, lo, one);
        let hi = self.sel(out, ok, hi, two);
        let fl = self.bin(out, BinOp::Div, one, lo, ty);
        let fh = self.bin(out, BinOp::Div, one, hi, ty);
        let alpha = self.slope(out, (lo, hi), (fl, fh), ty);
        let na = self.emit(out, ty, Expr::Unary(UnOp::Neg, alpha));
        let t = self.k(out, ty, 1.0e-30);
        let na = self.builtin(out, Builtin::Max, vec![na, t], ty);
        let inv = self.bin(out, BinOp::Div, one, na, ty);
        let s = self.builtin(out, Builtin::Sqrt, vec![inv], ty);
        let ns = self.emit(out, ty, Expr::Unary(UnOp::Neg, s));
        let xs = self.sel(out, neg, ns, s);
        let mut f = |s: &mut Self, out: &mut Block, x: ValueId| {
            let one = s.k(out, ty, 1.0);
            s.bin(out, BinOp::Div, one, x, ty)
        };
        let r = self.chebyshev(out, a, (lo, hi), alpha, xs, &mut f, ty, (0.5, 2.5));
        let every = self.every(out, ty);
        self.pick(out, ok, &r, &every)
    }

    /// The line under `|x|` over `[lo, hi]`, and how far above it `|x|` goes there:
    /// `|x| ∈ αx + [0, γ]`. Any `α` in [-1, 1] makes `|x| - αx` convex and never below 0, so
    /// its most is at an end: `γ = max(|lo| - α lo, |hi| - α hi)`, and the secant's slope, held
    /// to [-1, 1], makes it least (0 where the range has one sign). `γ` is widened by its own
    /// rounding, within 3u of `max(|lo|, |hi|)`. Componentwise; no choice, so no select.
    fn abs_line(
        &mut self,
        out: &mut Block,
        (lo, hi): (ValueId, ValueId),
        ty: TypeId,
    ) -> (ValueId, ValueId) {
        let s = self.bin(out, BinOp::Add, lo, hi, ty);
        let d = self.bin(out, BinOp::Sub, hi, lo, ty);
        let t = self.k(out, ty, 1.0e-37);
        let d = self.builtin(out, Builtin::Max, vec![d, t], ty);
        let q = self.bin(out, BinOp::Div, s, d, ty);
        let one = self.k(out, ty, 1.0);
        let none = self.k(out, ty, -1.0);
        let alpha = self.builtin(out, Builtin::Clamp, vec![q, none, one], ty);
        let al = self.builtin(out, Builtin::Abs, vec![lo], ty);
        let ah = self.builtin(out, Builtin::Abs, vec![hi], ty);
        let xl = self.bin(out, BinOp::Mul, alpha, lo, ty);
        let xh = self.bin(out, BinOp::Mul, alpha, hi, ty);
        let gl = self.bin(out, BinOp::Sub, al, xl, ty);
        let gh = self.bin(out, BinOp::Sub, ah, xh, ty);
        let g = self.builtin(out, Builtin::Max, vec![gl, gh], ty);
        let mx = self.builtin(out, Builtin::Max, vec![al, ah], ty);
        let k = self.k(out, ty, 3.0 * U);
        let r = self.bin(out, BinOp::Mul, mx, k, ty);
        let g = self.bin(out, BinOp::Add, g, r, ty);
        (alpha, g)
    }

    /// Attaches a signed scalar deviation `dev * ε` of `|d_0(u)|` (where `d_0(u) = key_c + Σ key_l[i] u_i`)
    /// to the shared AFk symbol table (`abs_syms`): if any existing symbol matches `(key_c, key_l)`
    /// (or its negation), places `dev` on that symbol so downstream sums (`max(x,0) + min(x,0)`)
    /// cancel identically; otherwise allocates a fresh symbol up to `max_syms()`, or folds `|dev|`
    /// into `e_base`.
    fn attach_abs_sym(
        &mut self,
        out: &mut Block,
        key_c: ValueId,
        key_l: &[ValueId],
        dev: ValueId,
        mut e_base: ValueId,
        ty: TypeId,
    ) -> (Vec<(u32, ValueId)>, ValueId) {
        let bt = self.bool_ty;
        let z = self.zero(out, ty);
        let mut key = Vec::with_capacity(1 + key_l.len());
        key.push(key_c);
        key.extend_from_slice(key_l);
        let existing = self.abs_syms.clone();
        let mut matched_any = self.bconst(out, false);
        let mut syms = Vec::new();
        for (ekey, sym_id) in existing {
            let mut pos = self.bconst(out, true);
            let mut neg = self.bconst(out, true);
            for (&kv, &ev) in key.iter().zip(&ekey) {
                let eqp = self.cmp(out, BinOp::Eq, kv, ev);
                pos = self.emit(out, bt, Expr::Binary(BinOp::And, pos, eqp));
                let nev = self.emit(out, ty, Expr::Unary(UnOp::Neg, ev));
                let eqn = self.cmp(out, BinOp::Eq, kv, nev);
                neg = self.emit(out, bt, Expr::Binary(BinOp::And, neg, eqn));
            }
            let m = self.emit(out, bt, Expr::Binary(BinOp::Or, pos, neg));
            let not_yet = self.emit(out, bt, Expr::Unary(UnOp::Not, matched_any));
            let take = self.emit(out, bt, Expr::Binary(BinOp::And, m, not_yet));
            matched_any = self.emit(out, bt, Expr::Binary(BinOp::Or, matched_any, m));
            let coeff = self.sel(out, take, dev, z);
            syms.push((sym_id, coeff));
        }
        let fresh_cond = self.emit(out, bt, Expr::Unary(UnOp::Not, matched_any));
        if self.abs_syms.len() < self.max_syms() {
            let sym_id = self.next_sym;
            self.next_sym += 1;
            self.abs_syms.push((key, sym_id));
            let coeff = self.sel(out, fresh_cond, dev, z);
            syms.push((sym_id, coeff));
        } else {
            let adev = self.builtin(out, Builtin::Abs, vec![dev], ty);
            let add_e = self.sel(out, fresh_cond, adev, z);
            e_base = self.bin(out, BinOp::Add, e_base, add_e, ty);
        }
        (syms, e_base)
    }

    /// `|a|`: exact `a` when `lo >= 0`, exact `-a` when `hi <= 0`, otherwise linearizes the box-linear
    /// core `|a_0|` with a shared AFk noise symbol `ε` (`|a(u) - a_0(u)| <= res_a` is 1-Lipschitz).
    fn abs(&mut self, out: &mut Block, a: &A, ty: TypeId) -> A {
        if let Some(r) = self.per_comp(out, &[a], ty, |s, out, x, t| s.abs(out, &x[0], t)) {
            return r;
        }
        let (lo, hi) = self.ends(out, a, ty);
        let z = self.k(out, ty, 0.0);
        let nonneg = self.cmp(out, BinOp::Ge, lo, z);
        let nonpos = self.cmp(out, BinOp::Le, hi, z);
        if self.max_syms() == 0 {
            let (alpha, g) = self.abs_line(out, (lo, hi), ty);
            let half = self.k(out, ty, 0.5);
            let g2 = self.bin(out, BinOp::Mul, g, half, ty);
            let ac = self.bin(out, BinOp::Mul, alpha, a.c, ty);
            let c = self.bin(out, BinOp::Add, ac, g2, ty);
            let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, alpha, a.l[i], ty)).collect();
            let aa = self.builtin(out, Builtin::Abs, vec![alpha], ty);
            let ae = self.bin(out, BinOp::Mul, aa, a.e, ty);
            let e = self.bin(out, BinOp::Add, ae, g2, ty);
            let m = self.magnitude(out, a, ty);
            let m = self.bin(out, BinOp::Add, m, g, ty);
            let k = self.k(out, ty, EPS);
            let m = self.bin(out, BinOp::Mul, m, k, ty);
            let straddle = self.grown(out, A::plain(c, l, e), ty, (0.0, 0.0), Some(m));
            let na = self.neg(out, a, ty);
            let r = self.pick(out, nonpos, &na, &straddle);
            return self.pick(out, nonneg, a, &r);
        }
        // Linearize `|a_0|` where `a_0 = a.c + Σ a.l[i] u_i`, then add `non_box_err(a)`.
        let a0 = A::plain(a.c, a.l.clone(), z);
        let (lo0, hi0) = self.ends(out, &a0, ty);
        let (alpha, g0) = self.abs_line(out, (lo0, hi0), ty);
        let half = self.k(out, ty, 0.5);
        let g2 = self.bin(out, BinOp::Mul, g0, half, ty);
        let ac = self.bin(out, BinOp::Mul, alpha, a.c, ty);
        let c = self.bin(out, BinOp::Add, ac, g2, ty);
        let l = (0..self.n).map(|i| self.bin(out, BinOp::Mul, alpha, a.l[i], ty)).collect();
        let res_a = self.non_box_err(out, a, ty);
        let (s, e) = self.attach_abs_sym(out, a.c, &a.l, g2, res_a, ty);
        let m = self.magnitude(out, a, ty);
        let m = self.bin(out, BinOp::Add, m, g0, ty);
        let k = self.k(out, ty, EPS);
        let m = self.bin(out, BinOp::Mul, m, k, ty);
        let straddle = self.grown(out, A { c, l, s, e, bounds: None }, ty, (0.0, 0.0), Some(m));
        let na = self.neg(out, a, ty);
        let r = self.pick(out, nonpos, &na, &straddle);
        self.pick(out, nonneg, a, &r)
    }

    /// `t` where `cond`, else `f`, part by part (including the sorted union of AFk symbols `s`).
    fn pick(&mut self, out: &mut Block, cond: ValueId, t: &A, f: &A) -> A {
        let ty = self.ty(t.c);
        let c = self.sel(out, cond, t.c, f.c);
        let l = (0..self.n).map(|i| self.sel(out, cond, t.l[i], f.l[i])).collect();
        let e = self.sel(out, cond, t.e, f.e);
        let mut s = Vec::new();
        if !t.s.is_empty() || !f.s.is_empty() {
            let z = self.zero(out, ty);
            let (mut it, mut if_) = (0usize, 0usize);
            while it < t.s.len() || if_ < f.s.len() {
                match (t.s.get(it), f.s.get(if_)) {
                    (Some(&(st, vt)), Some(&(sf, vf))) if st == sf => {
                        s.push((st, self.sel(out, cond, vt, vf)));
                        it += 1;
                        if_ += 1;
                    }
                    (Some(&(st, vt)), Some(&(sf, _))) if st < sf => {
                        s.push((st, self.sel(out, cond, vt, z)));
                        it += 1;
                    }
                    (Some(&(st, vt)), None) => {
                        s.push((st, self.sel(out, cond, vt, z)));
                        it += 1;
                    }
                    (_, Some(&(sf, vf))) => {
                        s.push((sf, self.sel(out, cond, z, vf)));
                        if_ += 1;
                    }
                    (None, None) => break,
                }
            }
        }
        A { c, l, s, e, bounds: None }
    }

    /// A form holding both `a`'s values and `b`'s: their mean slopes (or the other's, where one
    /// is empty), and about them the union of what each strays from those.
    fn hull(&mut self, out: &mut Block, a: &A, b: &A, ty: TypeId) -> A {
        if let Some(r) =
            self.per_comp(out, &[a, b], ty, |s, out, x, t| s.hull(out, &x[0], &x[1], t))
        {
            return r;
        }
        let a = self.compact(out, a, ty);
        let b = self.compact(out, b, ty);
        let (a, b) = (&a, &b);
        let z = self.k(out, ty, 0.0);
        let a_empty = self.cmp(out, BinOp::Lt, a.e, z);
        let b_empty = self.cmp(out, BinOp::Lt, b.e, z);
        let half = self.k(out, ty, 0.5);
        let mut l = Vec::new();
        for i in 0..self.n {
            let s = self.bin(out, BinOp::Add, a.l[i], b.l[i], ty);
            let mean = self.bin(out, BinOp::Mul, s, half, ty);
            let x = self.sel(out, b_empty, a.l[i], mean);
            l.push(self.sel(out, a_empty, b.l[i], x));
        }
        let span = |s: &mut Self, out: &mut Block, x: &A| -> (ValueId, ValueId) {
            let mut r = x.e;
            for (i, li) in l.iter().enumerate() {
                let d = s.bin(out, BinOp::Sub, x.l[i], *li, ty);
                let d = s.builtin(out, Builtin::Abs, vec![d], ty);
                r = s.bin(out, BinOp::Add, r, d, ty);
            }
            (s.bin(out, BinOp::Sub, x.c, r, ty), s.bin(out, BinOp::Add, x.c, r, ty))
        };
        let (al, ah) = span(self, out, a);
        let (bl, bh) = span(self, out, b);
        let lo = self.builtin(out, Builtin::Min, vec![al, bl], ty);
        let hi = self.builtin(out, Builtin::Max, vec![ah, bh], ty);
        let hl = self.bin(out, BinOp::Mul, lo, half, ty);
        let hh = self.bin(out, BinOp::Mul, hi, half, ty);
        let c = self.bin(out, BinOp::Add, hl, hh, ty);
        let e = self.bin(out, BinOp::Sub, hh, hl, ty);
        // Each span's sums (n + 2 roundings, of `M`'s size), the mean slopes', the ends'
        // halves and the centre's and error's: within (n + 6) u of the magnitude.
        let k = 0.5 * self.n as f64 + 3.0;
        let r = self.rounded(out, A::plain(c, l, e), ty, (k, k));
        // Both empty: still empty.
        let bt = self.bool_of(ty);
        let both = self.emit(out, bt, Expr::Binary(BinOp::And, a_empty, b_empty));
        let none = self.empty(out, ty);
        self.pick(out, both, &none, &r)
    }

    /// `t` where the condition is surely true, `f` where surely false, else their hull.
    fn join(&mut self, out: &mut Block, (st, sf): Sure, t: &A, f: &A, ty: TypeId) -> A {
        let h = self.hull(out, t, f, ty);
        let r = self.pick(out, sf, f, &h);
        self.pick(out, st, t, &r)
    }

    fn join_bool(&mut self, out: &mut Block, (st, sf): Sure, t: Sure, f: Sure) -> Sure {
        let bt = self.bool_ty;
        let both_t = self.emit(out, bt, Expr::Binary(BinOp::And, t.0, f.0));
        let both_f = self.emit(out, bt, Expr::Binary(BinOp::And, t.1, f.1));
        let x = self.sel(out, sf, f.0, both_t);
        let y = self.sel(out, sf, f.1, both_f);
        (self.sel(out, st, t.0, x), self.sel(out, st, t.1, y))
    }

    /// `min(a, b)` or `max(a, b)`:
    /// 1. Short-circuits bit-for-bit to `a` or `b` when the box surely orders them (`d.lo >= 0`
    ///    or `d.hi <= 0`), adding zero error and preserving exact linear parts for downstream matching.
    /// 2. When straddling, linearizes the box-linear difference `d_0 = a_0 - b_0` via `abs_line`
    ///    and tracks the signed deviation `±γ₀/4 · ε` in `abs_syms` keyed on `(d_0.c, d_0.l)`.
    ///    By L∞ 1-Lipschitzness of `min`/`max`, `|max(a,b) - max(a_0,b_0)| <= max(res_a, res_b)`.
    ///    Thus `max(x, 0) + min(x, 0)` and `length(max(q, 0)) + min(max(q), 0)` cancel identically!
    fn min_max(&mut self, out: &mut Block, a: &A, b: &A, ty: TypeId, max: bool) -> A {
        let r = if max {
            self.per_comp(out, &[a, b], ty, |s, out, x, t| s.min_max(out, &x[0], &x[1], t, true))
        } else {
            self.per_comp(out, &[a, b], ty, |s, out, x, t| s.min_max(out, &x[0], &x[1], t, false))
        };
        if let Some(r) = r {
            return r;
        }
        let d_full = self.add(out, a, b, ty, true);
        let (lo_full, hi_full) = self.ends(out, &d_full, ty);
        let z = self.k(out, ty, 0.0);
        let a_ge_b = self.cmp(out, BinOp::Ge, lo_full, z);
        let a_le_b = self.cmp(out, BinOp::Le, hi_full, z);

        if self.max_syms() == 0 {
            let (alpha, g) = self.abs_line(out, (lo_full, hi_full), ty);
            let half = self.k(out, ty, 0.5);
            let ha = self.bin(out, BinOp::Mul, alpha, half, ty);
            let lower = self.bin(out, BinOp::Sub, half, ha, ty);
            let upper = self.bin(out, BinOp::Add, half, ha, ty);
            let (wa, wb) = if max { (upper, lower) } else { (lower, upper) };
            let quarter = self.k(out, ty, 0.25);
            let g4 = self.bin(out, BinOp::Mul, g, quarter, ty);
            let mix = |s: &mut Self, out: &mut Block, x: ValueId, y: ValueId| {
                let p = s.bin(out, BinOp::Mul, wa, x, ty);
                let q = s.bin(out, BinOp::Mul, wb, y, ty);
                s.bin(out, BinOp::Add, p, q, ty)
            };
            let c = mix(self, out, a.c, b.c);
            let c = self.bin(out, if max { BinOp::Add } else { BinOp::Sub }, c, g4, ty);
            let l = (0..self.n).map(|i| mix(self, out, a.l[i], b.l[i])).collect();
            let e0 = mix(self, out, a.e, b.e);
            let e = self.bin(out, BinOp::Add, e0, g4, ty);
            let ma = self.magnitude(out, a, ty);
            let mb = self.magnitude(out, b, ty);
            let m = self.bin(out, BinOp::Add, ma, mb, ty);
            let k = self.k(out, ty, 2.0 * EPS);
            let m = self.bin(out, BinOp::Mul, m, k, ty);
            let kg = self.k(out, ty, EPS);
            let mg = self.bin(out, BinOp::Mul, g, kg, ty);
            let m = self.bin(out, BinOp::Add, m, mg, ty);
            let straddle = self.grown(out, A::plain(c, l, e), ty, (0.0, 0.0), Some(m));
            let (win_a, win_b) = if max { (a, b) } else { (b, a) };
            let r = self.pick(out, a_le_b, win_b, &straddle);
            return self.pick(out, a_ge_b, win_a, &r);
        }

        // Box-linear difference `d_0 = a_0 - b_0`.
        let dc = self.bin(out, BinOp::Sub, a.c, b.c, ty);
        let dl: Vec<ValueId> =
            (0..self.n).map(|i| self.bin(out, BinOp::Sub, a.l[i], b.l[i], ty)).collect();
        let d0 = A::plain(dc, dl.clone(), z);
        let (lo0, hi0) = self.ends(out, &d0, ty);
        let (alpha, g0) = self.abs_line(out, (lo0, hi0), ty);
        let half = self.k(out, ty, 0.5);
        let ha = self.bin(out, BinOp::Mul, alpha, half, ty);
        let lower = self.bin(out, BinOp::Sub, half, ha, ty);
        let upper = self.bin(out, BinOp::Add, half, ha, ty);
        let (wa, wb) = if max { (upper, lower) } else { (lower, upper) };
        let quarter = self.k(out, ty, 0.25);
        let g4 = self.bin(out, BinOp::Mul, g0, quarter, ty);
        let mix = |s: &mut Self, out: &mut Block, x: ValueId, y: ValueId| {
            let p = s.bin(out, BinOp::Mul, wa, x, ty);
            let q = s.bin(out, BinOp::Mul, wb, y, ty);
            s.bin(out, BinOp::Add, p, q, ty)
        };
        let c = mix(self, out, a.c, b.c);
        let c = self.bin(out, if max { BinOp::Add } else { BinOp::Sub }, c, g4, ty);
        let l = (0..self.n).map(|i| mix(self, out, a.l[i], b.l[i])).collect();
        // L∞ residual bound `max(res_a, res_b)`.
        let res_a = self.non_box_err(out, a, ty);
        let res_b = self.non_box_err(out, b, ty);
        let e_base = self.builtin(out, Builtin::Max, vec![res_a, res_b], ty);
        let dev = if max { g4 } else { self.emit(out, ty, Expr::Unary(UnOp::Neg, g4)) };
        let (s, e) = self.attach_abs_sym(out, dc, &dl, dev, e_base, ty);
        let ma = self.magnitude(out, a, ty);
        let mb = self.magnitude(out, b, ty);
        let m = self.bin(out, BinOp::Add, ma, mb, ty);
        let k = self.k(out, ty, 2.0 * EPS);
        let m = self.bin(out, BinOp::Mul, m, k, ty);
        let kg = self.k(out, ty, EPS);
        let mg = self.bin(out, BinOp::Mul, g0, kg, ty);
        let m = self.bin(out, BinOp::Add, m, mg, ty);
        let straddle = self.grown(out, A { c, l, s, e, bounds: None }, ty, (0.0, 0.0), Some(m));
        let (win_a, win_b) = if max { (a, b) } else { (b, a) };
        let r = self.pick(out, a_le_b, win_b, &straddle);
        let mut r = self.pick(out, a_ge_b, win_a, &r);
        // Attach exact interval bounds `max(alo, blo)..max(ahi, bhi)` (or `min`) so downstream
        // `abs(max(q, 0))` / `length(max(q, 0))` proves non-negativity and preserves AFk symbols!
        let (alo, ahi) = self.ends(out, a, ty);
        let (blo, bhi) = self.ends(out, b, ty);
        let op = if max { Builtin::Max } else { Builtin::Min };
        let rlo = self.builtin(out, op, vec![alo, blo], ty);
        let rhi = self.builtin(out, op, vec![ahi, bhi], ty);
        r.bounds = Some((Some(rlo), Some(rhi)));
        r
    }

    /// A comparison's certainty, from the range of `a - b` (a value against itself is sure).
    fn compare(&mut self, out: &mut Block, op: BinOp, (x, y): (ValueId, ValueId)) -> R<Sure> {
        if x == y {
            let t = matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge);
            return Ok((self.bconst(out, t), self.bconst(out, !t)));
        }
        let ty = self.meet(x, y);
        if !matches!(self.m.types.get(ty), TypeDef::Scalar(_)) {
            return Err(Error::not_derivable("a vector comparison of what depends on the input"));
        }
        let a = self.of_as(out, x, ty);
        let b = self.of_as(out, y, ty);
        let d = self.add(out, &a, &b, ty, true);
        let (lo, hi) = self.ends(out, &d, ty);
        let z = self.k(out, ty, 0.0);
        let (st, sf) = match op {
            BinOp::Lt => (self.cmp(out, BinOp::Lt, hi, z), self.cmp(out, BinOp::Ge, lo, z)),
            BinOp::Le => (self.cmp(out, BinOp::Le, hi, z), self.cmp(out, BinOp::Gt, lo, z)),
            BinOp::Gt => (self.cmp(out, BinOp::Gt, lo, z), self.cmp(out, BinOp::Le, hi, z)),
            BinOp::Ge => (self.cmp(out, BinOp::Ge, lo, z), self.cmp(out, BinOp::Lt, hi, z)),
            BinOp::Eq | BinOp::Ne => {
                let above = self.cmp(out, BinOp::Gt, lo, z);
                let below = self.cmp(out, BinOp::Lt, hi, z);
                let bt = self.bool_ty;
                let apart = self.emit(out, bt, Expr::Binary(BinOp::Or, above, below));
                let never = self.bconst(out, false);
                if op == BinOp::Eq { (never, apart) } else { (apart, never) }
            }
            _ => return Err(Error::not_derivable("a comparison with no affine rule")),
        };
        // An operand of no bound (`within`) decides nothing.
        let active: Vec<A> = [x, y].iter().filter_map(|v| self.forms.get(v).cloned()).collect();
        let mut sure = (st, sf);
        for a in &active {
            let ok = self.within(out, a);
            let bt = self.bool_ty;
            sure.0 = self.emit(out, bt, Expr::Binary(BinOp::And, sure.0, ok));
            sure.1 = self.emit(out, bt, Expr::Binary(BinOp::And, sure.1, ok));
        }
        Ok(sure)
    }

    /// The type two operands meet at (the vector, where one is a scalar).
    fn meet(&self, a: ValueId, b: ValueId) -> TypeId {
        let (ta, tb) = (self.f.value_ty(a), self.f.value_ty(b));
        match self.m.types.get(ta) {
            TypeDef::Vector(..) => ta,
            _ => tb,
        }
    }

    // ---- statements ------------------------------------------------------------------------

    fn block(&mut self, b: &Block) -> R<Block> {
        let saved_syms = self.abs_syms.len();
        let mut out = Vec::new();
        self.block_into(b, &mut out)?;
        self.abs_syms.truncate(saved_syms);
        Ok(out)
    }

    fn block_into(&mut self, b: &Block, out: &mut Block) -> R<()> {
        for s in b {
            self.stmt(s, out)?;
        }
        Ok(())
    }

    /// Applies branch narrowing from active boolean `cond` taking value `truth`: tightens
    /// `self.narrow` for scalar float values compared against inactive bounds (and recursively
    /// through `&&`, `||`, `!`).
    fn narrow_cond(&mut self, out: &mut Block, cond: ValueId, truth: bool) {
        if let Some(&inner) = self.not_defs.get(&cond) {
            self.narrow_cond(out, inner, !truth);
            return;
        }
        if let Some(&(op, a, b)) = self.bool_defs.get(&cond) {
            if (op == BinOp::And && truth) || (op == BinOp::Or && !truth) {
                self.narrow_cond(out, a, truth);
                self.narrow_cond(out, b, truth);
            }
            return;
        }
        let Some(&(op, a, b)) = self.cmp_defs.get(&cond) else {
            return;
        };
        let eff = if truth {
            op
        } else {
            match op {
                BinOp::Lt => BinOp::Ge,
                BinOp::Le => BinOp::Gt,
                BinOp::Gt => BinOp::Le,
                BinOp::Ge => BinOp::Lt,
                BinOp::Eq => BinOp::Ne,
                BinOp::Ne => BinOp::Eq,
                _ => return,
            }
        };
        let f32_ty = self.m.types.f32();
        if self.f.value_ty(a) != f32_ty || self.f.value_ty(b) != f32_ty {
            return;
        }
        let (target, bound, is_lo) = match (self.act.value(a), self.act.value(b), eff) {
            (true, false, BinOp::Gt | BinOp::Ge) => (a, b, true),
            (true, false, BinOp::Lt | BinOp::Le) => (a, b, false),
            (false, true, BinOp::Lt | BinOp::Le) => (b, a, true),
            (false, true, BinOp::Gt | BinOp::Ge) => (b, a, false),
            _ => return,
        };
        let prev = self.narrow.get(&target).copied().unwrap_or((None, None));
        let updated = if is_lo {
            let next = match prev.0 {
                Some(p) => self.builtin(out, Builtin::Max, vec![p, bound], f32_ty),
                None => bound,
            };
            (Some(next), prev.1)
        } else {
            let next = match prev.1 {
                Some(p) => self.builtin(out, Builtin::Min, vec![p, bound], f32_ty),
                None => bound,
            };
            (prev.0, Some(next))
        };
        self.narrow.insert(target, updated);
    }

    fn active_root(&self, r: &PlaceRoot) -> bool {
        match r {
            PlaceRoot::Local(l) => !self.lparts[l.index()].is_empty(),
            PlaceRoot::Param(i) => !self.pparts[*i as usize].is_empty(),
            _ => false,
        }
    }

    /// The places that hold an active place's parts: its slopes' and error's, or a bool's
    /// `sure` and `never`.
    fn place_parts(&self, p: &Place) -> R<Vec<Place>> {
        let roots: Vec<PlaceRoot> = match &p.root {
            PlaceRoot::Local(l) => {
                self.lparts[l.index()].iter().map(|x| PlaceRoot::Local(*x)).collect()
            }
            PlaceRoot::Param(i) => {
                self.pparts[*i as usize].iter().map(|x| PlaceRoot::Param(*x)).collect()
            }
            _ => return Err(Error::not_derivable("an affine form can't follow this place")),
        };
        if roots.is_empty() {
            return Err(Error::internal("an inactive place read as active"));
        }
        Ok(roots.into_iter().map(|root| Place { root, path: p.path.clone() }).collect())
    }

    fn is_bool_root(&self, r: &PlaceRoot) -> bool {
        match r {
            PlaceRoot::Local(l) => self.f.locals[l.index()].ty == self.bool_ty,
            _ => false,
        }
    }

    fn load_form(&mut self, out: &mut Block, p: &Place, ty: TypeId) -> R<A> {
        let c = self.emit(out, ty, Expr::Load(p.clone()));
        let mut ps = Vec::new();
        for q in self.place_parts(p)? {
            ps.push(self.emit(out, ty, Expr::Load(q)));
        }
        let e = ps.pop().ok_or_else(|| Error::internal("no error part"))?;
        Ok(A::plain(c, ps, e))
    }

    fn store_form(&mut self, out: &mut Block, p: &Place, a: &A) -> R<()> {
        let ty = self.ty(a.c);
        let a = self.compact(out, a, ty);
        out.push(Stmt::Store(p.clone(), a.c));
        for (k, q) in self.place_parts(p)?.into_iter().enumerate() {
            out.push(Stmt::Store(q, if k < self.n { a.l[k] } else { a.e }));
        }
        Ok(())
    }

    fn load_sure(&mut self, out: &mut Block, p: &Place) -> R<Sure> {
        let bt = self.bool_ty;
        let ps = self.place_parts(p)?;
        let t = self.emit(out, bt, Expr::Load(ps[0].clone()));
        let f = self.emit(out, bt, Expr::Load(ps[1].clone()));
        Ok((t, f))
    }

    fn store_sure(&mut self, out: &mut Block, p: &Place, (t, f): Sure) -> R<()> {
        let ps = self.place_parts(p)?;
        out.push(Stmt::Store(ps[0].clone(), t));
        out.push(Stmt::Store(ps[1].clone(), f));
        Ok(())
    }

    /// The locals and parameters a block may write: by a store, or lent to a callee's `mut`
    /// parameter. (A write through a pointer into an active place is refused where it is.)
    fn written(&self, b: &Block, into: &mut Vec<PlaceRoot>) {
        let mut add = |r: &PlaceRoot| {
            if matches!(r, PlaceRoot::Local(_) | PlaceRoot::Param(_)) && !into.contains(r) {
                into.push(r.clone());
            }
        };
        crate::visit::walk(b, &mut |s| match s {
            Stmt::Store(p, _) => add(&p.root),
            Stmt::Let(_, Expr::Call(g, args)) | Stmt::Eval(Expr::Call(g, args)) => {
                for (a, p) in args.iter().zip(&self.m.functions[g.index()].params) {
                    if let (Arg::Place(pl), true) = (a, p.mutable) {
                        add(&pl.root);
                    }
                }
            }
            _ => {}
        });
    }

    /// The type of a local or a parameter.
    fn root_ty(&self, r: &PlaceRoot) -> R<TypeId> {
        match r {
            PlaceRoot::Local(l) => Ok(self.f.locals[l.index()].ty),
            PlaceRoot::Param(i) => Ok(self.f.params[*i as usize].ty),
            _ => Err(Error::internal("a joined place that isn't a local or a parameter")),
        }
    }

    /// Whether a write to a place with root `r` may reach an active local or parameter through
    /// a pointer (any, where it isn't known where it points).
    fn reaches_active(&self, r: &PlaceRoot) -> bool {
        let PlaceRoot::Ptr(v) = r else { return false };
        let mut roots = Vec::new();
        if self.ptrs.roots(*v, &mut roots).is_none() {
            return self.lparts.iter().any(|p| !p.is_empty())
                || self.pparts.iter().any(|p| !p.is_empty());
        }
        roots.iter().any(|r| self.active_root(r))
    }

    /// Whether a call lends a `mut` parameter a place through a pointer that may reach an
    /// active local or parameter.
    fn lends_through_pointer(&self, g: FuncId, args: &[Arg]) -> bool {
        args.iter()
            .zip(&self.m.functions[g.index()].params)
            .any(|(a, p)| matches!(a, Arg::Place(pl) if p.mutable && self.reaches_active(&pl.root)))
    }

    /// A local's or parameter's whole state: its form, or its certainty.
    fn load_state(&mut self, out: &mut Block, r: &PlaceRoot) -> R<State> {
        let p = Place::root(r.clone());
        if self.is_bool_root(r) {
            return Ok(State::Bool(self.load_sure(out, &p)?));
        }
        let ty = self.root_ty(r)?;
        Ok(State::Float(self.load_form(out, &p, ty)?))
    }

    fn store_state(&mut self, out: &mut Block, r: &PlaceRoot, s: &State) -> R<()> {
        let p = Place::root(r.clone());
        match s {
            State::Bool(b) => self.store_sure(out, &p, *b),
            State::Float(a) => self.store_form(out, &p, a),
        }
    }

    fn stmt(&mut self, s: &Stmt, out: &mut Block) -> R<()> {
        match s {
            Stmt::Let(_, Expr::Call(g, args)) | Stmt::Eval(Expr::Call(g, args))
                if self.lends_through_pointer(*g, args) =>
            {
                Err(Error::not_derivable(
                    "a call that may write through a pointer into what depends on the input",
                ))
            }
            Stmt::Let(v, Expr::Call(g, args)) if self.any_active(args) => {
                self.call(Some(*v), *g, args, out)
            }
            Stmt::Eval(Expr::Call(g, args)) if self.any_active(args) => {
                self.call(None, *g, args, out)
            }
            Stmt::Let(v, e) if self.act.value(*v) => self.let_(*v, e, out),
            // An inactive field/component extracted from a partly-active aggregate/vector lives
            // in that value's centre (`forms[x].c`), since `x` itself isn't bound in `nf`.
            Stmt::Let(v, Expr::Extract(x, k)) if self.forms.contains_key(x) => {
                let c = self.forms[x].c;
                out.push(Stmt::Let(*v, Expr::Extract(c, *k)));
                Ok(())
            }
            Stmt::Let(v, Expr::Swizzle(x, sw)) if self.forms.contains_key(x) => {
                let c = self.forms[x].c;
                out.push(Stmt::Let(*v, Expr::Swizzle(c, sw.clone())));
                Ok(())
            }
            Stmt::Store(p, v) if self.active_root(&p.root) => {
                if self.is_bool_root(&p.root) {
                    let s = self.sure_of(out, *v);
                    return self.store_sure(out, p, s);
                }
                let ty = place_type(self.m, self.f, p)?;
                let a = self.of_as(out, *v, ty);
                self.store_form(out, p, &a)
            }
            Stmt::Store(_, v) if self.act.value(*v) => {
                Err(Error::not_derivable("a store of what depends on the input into another place"))
            }
            Stmt::Store(p, _) if self.reaches_active(&p.root) => Err(Error::not_derivable(
                "a store through a pointer that may reach what depends on the input",
            )),
            Stmt::If { cond, then, else_, .. } if self.act.value(*cond) => {
                let sure = self.sure_of(out, *cond);
                let mut roots = Vec::new();
                self.written(then, &mut roots);
                self.written(else_, &mut roots);
                // A join is of floats (or bools): an aggregate written under the branch isn't.
                for r in &roots {
                    let t = self.root_ty(r)?;
                    if !self.active_root(r) || (t != self.bool_ty && !is_float(&self.m.types, t)) {
                        return Err(Error::not_derivable(
                            "a branch on the input that writes a place that isn't a float or a \
                             bool",
                        ));
                    }
                }
                let mut before = Vec::new();
                for r in &roots {
                    before.push(self.load_state(out, r)?);
                }
                self.speculative += 1;
                let saved_narrow = self.narrow.clone();
                self.narrow_cond(out, *cond, true);
                self.block_into(then, out)?;
                self.narrow = saved_narrow.clone();
                let mut after = Vec::new();
                for (r, b) in roots.iter().zip(&before) {
                    after.push(self.load_state(out, r)?);
                    self.store_state(out, r, b)?;
                }
                self.narrow_cond(out, *cond, false);
                self.block_into(else_, out)?;
                self.narrow = saved_narrow;
                self.speculative -= 1;
                for (r, t) in roots.iter().zip(after) {
                    let e = self.load_state(out, r)?;
                    let j = match (t, e) {
                        (State::Float(t), State::Float(e)) => {
                            let ty = self.root_ty(r)?;
                            State::Float(self.join(out, sure, &t, &e, ty))
                        }
                        (State::Bool(t), State::Bool(e)) => {
                            State::Bool(self.join_bool(out, sure, t, e))
                        }
                        _ => return Err(Error::internal("a local's state changed kind")),
                    };
                    self.store_state(out, r, &j)?;
                }
                Ok(())
            }
            Stmt::Return(Some(v)) if self.returns && self.f.ret == Some(self.bool_ty) => {
                let (st, sf) = self.sure_of(out, *v);
                let rt = self.nf.ret.ok_or_else(|| Error::internal("no sureness type"))?;
                let r = self.emit(out, rt, Expr::Construct(rt, vec![st, sf]));
                out.push(Stmt::Return(Some(r)));
                Ok(())
            }
            Stmt::Return(Some(v)) if self.returns => {
                let ty = self.f.ret.ok_or_else(|| Error::internal("no result type"))?;
                let a = self.of_as(out, *v, ty);
                let a = self.compact(out, &a, ty);
                let rt = self.nf.ret.ok_or_else(|| Error::internal("no affine type"))?;
                let mut fields = vec![a.c];
                fields.extend(a.l.iter().copied());
                fields.push(a.e);
                let r = self.emit(out, rt, Expr::Construct(rt, fields));
                out.push(Stmt::Return(Some(r)));
                Ok(())
            }
            Stmt::Trap if self.speculative > 0 => Ok(()),
            other => pass_through(other, out, &mut |b| self.block(b)),
        }
    }

    fn any_active(&self, args: &[Arg]) -> bool {
        args.iter().any(|a| arg_bits(self.m, self.f, &self.act, a) != 0)
    }

    fn let_(&mut self, v: ValueId, e: &Expr, out: &mut Block) -> R<()> {
        let ty = self.f.value_ty(v);
        if ty == self.bool_ty {
            let s = self.let_bool(v, e, out)?;
            self.sure.insert(v, s);
            return Ok(());
        }
        if !floaty(&self.m.types, ty) {
            return Err(Error::not_derivable(
                "an active value that isn't made of floats or a bool",
            ));
        }
        let aggregate = !is_float(&self.m.types, ty);
        if aggregate
            && !matches!(
                e,
                Expr::Param(_) | Expr::Load(_) | Expr::Extract(..) | Expr::Construct(..)
            )
            && !matches!(e, Expr::Select { cond, .. } if !self.act.value(*cond))
            && !matches!(e, Expr::Call(..))
        {
            return Err(Error::not_derivable(
                "arithmetic on an aggregate that depends on the input",
            ));
        }
        let a = match e {
            Expr::Param(i) if !self.pparts[*i as usize].is_empty() => {
                let c = self.emit(out, ty, Expr::Param(*i));
                let ps = self.pparts[*i as usize].clone();
                let mut vs: Vec<ValueId> =
                    ps.iter().map(|k| self.emit(out, ty, Expr::Param(*k))).collect();
                let e = vs.pop().ok_or_else(|| Error::internal("no error part"))?;
                A::plain(c, vs, e)
            }
            Expr::Load(p) if self.active_root(&p.root) => self.load_form(out, p, ty)?,
            Expr::Unary(UnOp::Neg, x) => {
                let a = self.of_as(out, *x, ty);
                self.neg(out, &a, ty)
            }
            Expr::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                let (aa, bb) = (self.of_as(out, *a, ty), self.of_as(out, *b, ty));
                self.add(out, &aa, &bb, ty, *op == BinOp::Sub)
            }
            Expr::Binary(BinOp::Mul, a, b) => self.product(out, *a, *b, ty)?,
            Expr::Binary(BinOp::Div, a, b) => {
                let aa = self.of_as(out, *a, ty);
                if !self.act.value(*b) {
                    let k = self.coerce(out, *b, ty);
                    self.divide(out, &aa, k, ty)
                } else {
                    let bb = self.of_as(out, *b, ty);
                    let r = self.recip(out, &bb, ty);
                    let q = self.mul(out, &aa, &r, ty);
                    // The point code divides once: its rounding, which `a × (1 / b)` isn't.
                    self.rounded(out, q, ty, (1.0, 3.0))
                }
            }
            Expr::Binary(BinOp::Rem, a, b) if !self.act.value(*b) => {
                let aa = self.of_as(out, *a, ty);
                let k = self.coerce(out, *b, ty);
                self.rem_const(out, &aa, k, ty)
            }
            Expr::Select { cond, if_true, if_false } => {
                let (t, f) = (self.of_as(out, *if_true, ty), self.of_as(out, *if_false, ty));
                if self.act.value(*cond) {
                    let sure = self.sure_of(out, *cond);
                    self.join(out, sure, &t, &f, ty)
                } else {
                    self.pick(out, *cond, &t, &f)
                }
            }
            Expr::Extract(x, k) => {
                let a = self.of(out, *x);
                let c = self.emit(out, ty, Expr::Extract(a.c, *k));
                let l =
                    (0..self.n).map(|i| self.emit(out, ty, Expr::Extract(a.l[i], *k))).collect();
                let s =
                    a.s.iter()
                        .map(|&(id, v)| (id, self.emit(out, ty, Expr::Extract(v, *k))))
                        .collect();
                let e = self.emit(out, ty, Expr::Extract(a.e, *k));
                A { c, l, s, e, bounds: None }
            }
            Expr::Swizzle(x, sw) => {
                let a = self.of(out, *x);
                let c = self.emit(out, ty, Expr::Swizzle(a.c, sw.clone()));
                let l = (0..self.n)
                    .map(|i| self.emit(out, ty, Expr::Swizzle(a.l[i], sw.clone())))
                    .collect();
                let s =
                    a.s.iter()
                        .map(|&(id, v)| (id, self.emit(out, ty, Expr::Swizzle(v, sw.clone()))))
                        .collect();
                let e = self.emit(out, ty, Expr::Swizzle(a.e, sw.clone()));
                A { c, l, s, e, bounds: None }
            }
            Expr::Construct(t, comps) if floaty(&self.m.types, *t) => {
                let cs: Vec<A> = comps.iter().map(|x| self.of(out, *x)).collect();
                if matches!(self.m.types.get(*t), TypeDef::Vector(..)) {
                    self.gather(out, &cs, ty)
                } else {
                    let cs: Vec<A> = cs
                        .into_iter()
                        .map(|a| {
                            let at = self.ty(a.c);
                            self.compact(out, &a, at)
                        })
                        .collect();
                    let c =
                        self.emit(out, ty, Expr::Construct(*t, cs.iter().map(|a| a.c).collect()));
                    let l = (0..self.n)
                        .map(|i| {
                            self.emit(
                                out,
                                ty,
                                Expr::Construct(*t, cs.iter().map(|a| a.l[i]).collect()),
                            )
                        })
                        .collect();
                    let e =
                        self.emit(out, ty, Expr::Construct(*t, cs.iter().map(|a| a.e).collect()));
                    A::plain(c, l, e)
                }
            }
            Expr::Splat(x, k) => {
                let a = self.of(out, *x);
                let c = self.emit(out, ty, Expr::Splat(a.c, *k));
                let l = (0..self.n).map(|i| self.emit(out, ty, Expr::Splat(a.l[i], *k))).collect();
                let s =
                    a.s.iter()
                        .map(|&(id, v)| (id, self.emit(out, ty, Expr::Splat(v, *k))))
                        .collect();
                let e = self.emit(out, ty, Expr::Splat(a.e, *k));
                A { c, l, s, e, bounds: None }
            }
            Expr::Builtin(b, args) => match self.builtin_rule(out, *b, args, ty)? {
                Some(a) => a,
                None => self.by_interval(out, e, ty)?,
            },
            Expr::Binary(..) | Expr::Unary(..) => self.by_interval(out, e, ty)?,
            _ => return Err(Error::not_derivable("an expression with no affine rule")),
        };
        // What can make a smaller number of no bound (`within`): a product, a quotient, a
        // builtin, an interval's rule. A sum, a negation and what only moves parts keep an
        // error of `BIG` as it is.
        let operands: Vec<ValueId> = match e {
            Expr::Binary(BinOp::Add | BinOp::Sub, ..) | Expr::Unary(UnOp::Neg, _) => Vec::new(),
            Expr::Binary(_, x, y) => vec![*x, *y],
            Expr::Unary(_, x) => vec![*x],
            Expr::Builtin(_, xs) => xs.clone(),
            _ => Vec::new(),
        };
        let forms: Vec<A> = operands
            .iter()
            .filter(|x| is_float(&self.m.types, self.f.value_ty(**x)))
            .filter_map(|x| self.forms.get(x).cloned())
            .collect();
        let a = self.unless_unbounded(out, &forms, a, ty);
        self.forms.insert(v, a);
        Ok(())
    }

    fn let_bool(&mut self, v: ValueId, e: &Expr, out: &mut Block) -> R<Sure> {
        Ok(match e {
            Expr::Binary(
                op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne),
                a,
                b,
            ) if is_float(&self.m.types, self.f.value_ty(*a)) => {
                self.cmp_defs.insert(v, (*op, *a, *b));
                self.compare(out, *op, (*a, *b))?
            }
            Expr::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                self.bool_defs.insert(v, (*op, *a, *b));
                let (x, y) = (self.sure_of(out, *a), self.sure_of(out, *b));
                let bt = self.bool_ty;
                let (p, q) = if *op == BinOp::And {
                    (BinOp::And, BinOp::Or)
                } else {
                    (BinOp::Or, BinOp::And)
                };
                (
                    self.emit(out, bt, Expr::Binary(p, x.0, y.0)),
                    self.emit(out, bt, Expr::Binary(q, x.1, y.1)),
                )
            }
            // Two conditions alike, or not: sure where each is (an outline's crossing test,
            // `(a.y > p.y) != (b.y > p.y)`, in every kit profile's segment; with no rule here
            // the whole field's form fell to its interval, and no outline cell of a turned or
            // moulded thing was certified).
            Expr::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) => {
                let (x, y) = (self.sure_of(out, *a), self.sure_of(out, *b));
                let bt = self.bool_ty;
                let tt = self.emit(out, bt, Expr::Binary(BinOp::And, x.0, y.0));
                let ff = self.emit(out, bt, Expr::Binary(BinOp::And, x.1, y.1));
                let tf = self.emit(out, bt, Expr::Binary(BinOp::And, x.0, y.1));
                let ft = self.emit(out, bt, Expr::Binary(BinOp::And, x.1, y.0));
                let same = self.emit(out, bt, Expr::Binary(BinOp::Or, tt, ff));
                let apart = self.emit(out, bt, Expr::Binary(BinOp::Or, tf, ft));
                if *op == BinOp::Eq { (same, apart) } else { (apart, same) }
            }
            Expr::Unary(UnOp::Not, x) => {
                self.not_defs.insert(v, *x);
                let (t, f) = self.sure_of(out, *x);
                (f, t)
            }
            Expr::Load(p) if self.active_root(&p.root) && self.is_bool_root(&p.root) => {
                self.load_sure(out, p)?
            }
            Expr::Select { cond, if_true, if_false } => {
                let (t, f) = (self.sure_of(out, *if_true), self.sure_of(out, *if_false));
                let c = self.sure_of(out, *cond);
                self.join_bool(out, c, t, f)
            }
            _ => return Err(Error::not_derivable("a condition with no affine rule")),
        })
    }

    /// `a × b`: a scaling where one is inactive, a matrix's product with a vector, or a product
    /// of forms.
    fn product(&mut self, out: &mut Block, a: ValueId, b: ValueId, ty: TypeId) -> R<A> {
        let (ta, tb) = (self.f.value_ty(a), self.f.value_ty(b));
        let mat = |t: TypeId| matches!(self.m.types.get(t), TypeDef::Matrix(..));
        if mat(ta) || mat(tb) {
            let (m, v, left) = if mat(ta) { (a, b, true) } else { (b, a, false) };
            if self.act.value(m) {
                return Err(Error::not_derivable("a matrix that depends on the input"));
            }
            return Ok(self.mat_product(out, m, v, left, ty));
        }
        Ok(match (self.act.value(a), self.act.value(b)) {
            (true, false) => {
                let aa = self.of_as(out, a, ty);
                let k = self.coerce(out, b, ty);
                self.scale(out, &aa, k, ty)
            }
            (false, true) => {
                let bb = self.of_as(out, b, ty);
                let k = self.coerce(out, a, ty);
                self.scale(out, &bb, k, ty)
            }
            _ => {
                let (aa, bb) = (self.of_as(out, a, ty), self.of_as(out, b, ty));
                self.mul(out, &aa, &bb, ty)
            }
        })
    }

    /// `M v` (`left`) or `v M`, `M` inactive: exact on the slopes, `|M|` on the error, and the
    /// sums' rounding relative to `|M| (|c| + rad)`.
    fn mat_product(
        &mut self,
        out: &mut Block,
        mv: ValueId,
        v: ValueId,
        left: bool,
        ty: TypeId,
    ) -> A {
        let mt = self.f.value_ty(mv);
        let (cols, rows) = match self.m.types.get(mt) {
            &TypeDef::Matrix(c, r) => (c, r),
            _ => unreachable!("a matrix"),
        };
        let col_ty = self.m.types.intern(TypeDef::Vector(Scalar::F32, rows));
        let a = self.of(out, v);
        let vt = self.ty(a.c);
        let a = self.compact(out, &a, vt);
        let mut abs_cols = Vec::new();
        for j in 0..cols {
            let col = self.emit(out, col_ty, Expr::Extract(mv, j as u32));
            abs_cols.push(self.builtin(out, Builtin::Abs, vec![col], col_ty));
        }
        let am = self.emit(out, mt, Expr::Construct(mt, abs_cols));
        let mul = |s: &mut Self, out: &mut Block, m: ValueId, x: ValueId| {
            let e =
                if left { Expr::Binary(BinOp::Mul, m, x) } else { Expr::Binary(BinOp::Mul, x, m) };
            s.emit(out, ty, e)
        };
        let c = mul(self, out, mv, a.c);
        let l = (0..self.n).map(|i| mul(self, out, mv, a.l[i])).collect();
        let e = mul(self, out, am, a.e);
        let mag = self.magnitude(out, &a, vt);
        let mag = mul(self, out, am, mag);
        // Each row's products and sums, the form's parts' and the point code's: within 3 u
        // each of `|M| (|c| + rad)`.
        let k = self.k(out, ty, self.ulps((3.0, 3.0)));
        let extra = self.bin(out, BinOp::Mul, mag, k, ty);
        self.grown(out, A::plain(c, l, e), ty, (0.0, 0.0), Some(extra))
    }

    /// A builtin's form, or `None` where it has no rule here.
    fn builtin_rule(
        &mut self,
        out: &mut Block,
        b: Builtin,
        args: &[ValueId],
        ty: TypeId,
    ) -> R<Option<A>> {
        use Builtin as B;
        let f32 = self.m.types.f32();
        Ok(Some(match b {
            B::Abs => {
                let a = self.of_as(out, args[0], ty);
                self.abs(out, &a, ty)
            }
            B::Min | B::Max => {
                let a = self.of_as(out, args[0], ty);
                let c = self.of_as(out, args[1], ty);
                self.min_max(out, &a, &c, ty, b == B::Max)
            }
            B::Clamp => {
                let a = self.of_as(out, args[0], ty);
                let lo = self.of_as(out, args[1], ty);
                let hi = self.of_as(out, args[2], ty);
                let m = self.min_max(out, &a, &lo, ty, true);
                self.min_max(out, &m, &hi, ty, false)
            }
            B::Saturate => {
                let a = self.of_as(out, args[0], ty);
                let z = self.k(out, ty, 0.0);
                let one = self.k(out, ty, 1.0);
                let (z, one) = (self.exact(out, z), self.exact(out, one));
                let m = self.min_max(out, &a, &z, ty, true);
                self.min_max(out, &m, &one, ty, false)
            }
            B::Sqrt => {
                let a = self.of_as(out, args[0], ty);
                self.sqrt(out, &a, ty)
            }
            B::Sin | B::Cos => {
                let a = self.of_as(out, args[0], ty);
                self.sin_cos(out, &a, ty, b == B::Cos)
            }
            B::Tan => {
                let a = self.of_as(out, args[0], ty);
                self.tan(out, &a, ty)
            }
            B::Atan => {
                let a = self.of_as(out, args[0], ty);
                self.atan(out, &a, ty)
            }
            B::Asin | B::Acos => {
                let a = self.of_as(out, args[0], ty);
                self.asin_acos(out, &a, ty, b == B::Acos)
            }
            B::Atan2 => {
                let y = self.of_as(out, args[0], ty);
                let x = self.of_as(out, args[1], ty);
                self.atan2(out, &y, &x, ty)
            }
            B::InverseSqrt => {
                let a = self.of_as(out, args[0], ty);
                let s = self.sqrt(out, &a, ty);
                let r = self.recip(out, &s, ty);
                self.rounded(out, r, ty, (4.0, 6.0))
            }
            B::Exp => {
                let a = self.of_as(out, args[0], ty);
                self.exp(out, &a, ty)
            }
            B::Exp2 => {
                let a = self.of_as(out, args[0], ty);
                self.exp2(out, &a, ty)
            }
            B::Log | B::Log2 => {
                let a = self.of_as(out, args[0], ty);
                self.log(out, &a, ty, b == B::Log2)
            }
            B::Pow => {
                let a = self.of_as(out, args[0], ty);
                if !self.act.value(args[1]) {
                    let bv = self.coerce(out, args[1], ty);
                    self.pow_const_exp(out, &a, bv, ty)
                } else {
                    let bv = self.of_as(out, args[1], ty);
                    let l2 = self.log(out, &a, ty, true);
                    let prod = self.mul(out, &bv, &l2, ty);
                    self.exp2(out, &prod, ty)
                }
            }
            B::Fract => {
                let a = self.of_as(out, args[0], ty);
                self.fract(out, &a, ty)
            }
            B::Cross => {
                let a = self.of_as(out, args[0], ty);
                let c = self.of_as(out, args[1], ty);
                self.cross(out, &a, &c, ty)
            }
            B::Dot => {
                let at = self.f.value_ty(args[0]);
                let a = self.of_as(out, args[0], at);
                let c = self.of_as(out, args[1], at);
                let p = self.mul(out, &a, &c, at);
                let s = self.sum(out, &p, at, ty);
                self.rounded(out, s, ty, (4.0, 8.0))
            }
            B::Length | B::Distance => {
                let at = self.f.value_ty(args[0]);
                let mut a = self.of_as(out, args[0], at);
                if b == B::Distance {
                    let c = self.of_as(out, args[1], at);
                    a = self.add(out, &a, &c, at, true);
                }
                if !matches!(self.m.types.get(at), TypeDef::Vector(..)) {
                    return Ok(Some(self.abs(out, &a, ty)));
                }
                self.length_vec(out, &a, at, ty)
            }
            B::Normalize => {
                let a = self.of_as(out, args[0], ty);
                let p = self.mul(out, &a, &a, ty);
                let s = self.sum(out, &p, ty, f32);
                let l = self.sqrt(out, &s, f32);
                let r = self.recip(out, &l, f32);
                let r = self.widen_to(out, r, ty);
                let q = self.mul(out, &a, &r, ty);
                self.rounded(out, q, ty, (6.0, 12.0))
            }
            B::Mix => {
                // WGSL's: a (1 - t) + b t; std's within a few ulps of its terms of it.
                let a = self.of_as(out, args[0], ty);
                let c = self.of_as(out, args[1], ty);
                let t = self.of_as(out, args[2], ty);
                let one = self.k(out, ty, 1.0);
                let one = self.exact(out, one);
                let u = self.add(out, &one, &t, ty, true);
                let x = self.mul(out, &a, &u, ty);
                let y = self.mul(out, &c, &t, ty);
                let s = self.add(out, &x, &y, ty, false);
                let mx = self.magnitude(out, &x, ty);
                let my = self.magnitude(out, &y, ty);
                let m = self.bin(out, BinOp::Add, mx, my, ty);
                let k = self.k(out, ty, 4.0 * EPS);
                let extra = self.bin(out, BinOp::Mul, m, k, ty);
                self.grown(out, s, ty, (2.0, 2.0), Some(extra))
            }
            B::Sign | B::Floor | B::Ceil | B::Round | B::Trunc => {
                // Monotone, and exact as each target computes it: its values at the ends
                // (with zero error when `fl == fh`).
                let a = self.of_as(out, args[0], ty);
                let (lo, hi) = self.ends(out, &a, ty);
                let fl = self.builtin(out, b, vec![lo], ty);
                let fh = self.builtin(out, b, vec![hi], ty);
                self.of_monotone_ends(out, fl, fh, ty)
            }
            B::Step if !self.act.value(args[0]) => {
                // 1 where the edge is at most x: rising in x.
                let a = self.of_as(out, args[1], ty);
                let (lo, hi) = self.ends(out, &a, ty);
                let edge = self.coerce(out, args[0], ty);
                let fl = self.builtin(out, b, vec![edge, lo], ty);
                let fh = self.builtin(out, b, vec![edge, hi], ty);
                self.of_monotone_ends(out, fl, fh, ty)
            }
            B::Smoothstep if !self.act.value(args[0]) && !self.act.value(args[1]) => {
                // WGSL's: t² (3 - 2t), t = clamp((x - e0) / (e1 - e0), 0, 1), edges inactive.
                let x = self.of_as(out, args[2], ty);
                let e0 = self.coerce(out, args[0], ty);
                let e1 = self.coerce(out, args[1], ty);
                let e0f = self.exact(out, e0);
                let d = self.add(out, &x, &e0f, ty, true);
                let w = self.bin(out, BinOp::Sub, e1, e0, ty);
                let t = self.divide(out, &d, w, ty);
                let z = self.k(out, ty, 0.0);
                let one = self.k(out, ty, 1.0);
                let (z, one) = (self.exact(out, z), self.exact(out, one));
                let t = self.min_max(out, &t, &z, ty, true);
                let t = self.min_max(out, &t, &one, ty, false);
                let t2 = self.mul(out, &t, &t, ty);
                let two = self.k(out, ty, 2.0);
                let tt = self.scale(out, &t, two, ty);
                let three = self.k(out, ty, 3.0);
                let three = self.exact(out, three);
                let u = self.add(out, &three, &tt, ty, true);
                let r = self.mul(out, &t2, &u, ty);
                // A target's own way to t (a GPU may multiply by a reciprocal): ulps of t,
                // which the slope 6t(1 - t) <= 1.5 carries to the result.
                let mt = self.magnitude(out, &t, ty);
                let k = self.k(out, ty, self.ulps((2.0, 8.0)));
                let extra = self.bin(out, BinOp::Mul, mt, k, ty);
                self.grown(out, r, ty, (4.0, 8.0), Some(extra))
            }
            _ => return Ok(None),
        }))
    }

    /// The sum of a float vector form's components, as a form of `to`.
    fn sum(&mut self, out: &mut Block, a: &A, at: TypeId, to: TypeId) -> A {
        let k = match self.m.types.get(at) {
            &TypeDef::Vector(_, k) => k as u32,
            _ => return a.clone(),
        };
        let comp = |s: &mut Self, out: &mut Block, j: u32| -> A {
            let c = s.emit(out, to, Expr::Extract(a.c, j));
            let l = (0..s.n).map(|i| s.emit(out, to, Expr::Extract(a.l[i], j))).collect();
            let sym =
                a.s.iter().map(|&(id, v)| (id, s.emit(out, to, Expr::Extract(v, j)))).collect();
            let e = s.emit(out, to, Expr::Extract(a.e, j));
            let bounds = a.bounds.map(|(lo, hi)| {
                (
                    lo.map(|v| s.emit(out, to, Expr::Extract(v, j))),
                    hi.map(|v| s.emit(out, to, Expr::Extract(v, j))),
                )
            });
            A { c, l, s: sym, e, bounds }
        };
        let mut acc = comp(self, out, 0);
        for j in 1..k {
            let x = comp(self, out, j);
            acc = self.add(out, &acc, &x, to, false);
        }
        acc
    }

    /// An operation with no rule here, by the plain interval's rule for it alone: a function of
    /// just this operation, derived by [`interval`](super::interval), called with the
    /// operands' ranges. The result keeps no slopes.
    fn by_interval(&mut self, out: &mut Block, e: &Expr, ty: TypeId) -> R<A> {
        let operands: Vec<ValueId> = match e {
            Expr::Builtin(_, a) => a.clone(),
            Expr::Binary(_, a, b) => vec![*a, *b],
            Expr::Unary(_, a) => vec![*a],
            _ => return Err(Error::not_derivable("an expression with no affine rule")),
        };
        let tys: Vec<TypeId> = operands.iter().map(|v| self.f.value_ty(*v)).collect();
        let active: Vec<bool> = operands.iter().map(|v| self.act.value(*v)).collect();
        if tys.iter().zip(&active).any(|(t, a)| *a && !is_float(&self.m.types, *t)) {
            return Err(Error::not_derivable(
                "an operation on what depends on the input with no rule",
            ));
        }
        let shape = match e {
            Expr::Builtin(b, _) => format!("{b:?}"),
            Expr::Binary(op, ..) => format!("{op:?}"),
            Expr::Unary(op, _) => format!("{op:?}"),
            _ => unreachable!("an operation"),
        };
        let key = (shape.clone(), tys.clone(), ty, active.clone());
        let w = match self.cache.affine_ops.get(&key) {
            Some(&w) => w,
            None => {
                let params = tys
                    .iter()
                    .enumerate()
                    .map(|(i, t)| Param::value(format!("x{i}"), *t))
                    .collect();
                let name = format!("affine_op_{}", shape.to_lowercase());
                let mut g = Function::new(name, params, Some(ty));
                let mut body = Vec::new();
                let xs: Vec<ValueId> = tys
                    .iter()
                    .enumerate()
                    .map(|(i, t)| g.let_(&mut body, *t, Expr::Param(i as u32)))
                    .collect();
                let op = match e {
                    Expr::Builtin(b, _) => Expr::Builtin(*b, xs.clone()),
                    Expr::Binary(op, ..) => Expr::Binary(*op, xs[0], xs[1]),
                    Expr::Unary(op, _) => Expr::Unary(*op, xs[0]),
                    _ => unreachable!("an operation"),
                };
                let r = g.let_(&mut body, ty, op);
                body.push(Stmt::Return(Some(r)));
                g.body = body;
                let w = self.m.add_function(g);
                self.cache.affine_ops.insert(key, w);
                w
            }
        };
        let mask: Vec<Bits> = tys
            .iter()
            .zip(&active)
            .map(|(t, a)| if *a { all_bits(&self.m.types, *t) } else { 0 })
            .collect();
        let spec = self.speculative > 0;
        let dg = super::interval::derive(self.m, self.cache, w, mask, self.target, spec, None)?;
        let mut args = Vec::new();
        let mut his = Vec::new();
        for (v, a) in operands.iter().zip(&active) {
            if *a {
                let t = self.f.value_ty(*v);
                let f = self.of(out, *v);
                let (lo, hi) = self.ends(out, &f, t);
                args.push(Arg::Value(lo));
                his.push(Arg::Value(hi));
            } else {
                args.push(Arg::Value(*v));
            }
        }
        args.extend(his);
        self.call_interval(out, dg, args, ty)
    }

    fn call_interval(&mut self, out: &mut Block, dg: FuncId, args: Vec<Arg>, ty: TypeId) -> R<A> {
        let rt = self.m.functions[dg.index()]
            .ret
            .ok_or_else(|| Error::internal("an interval of nothing"))?;
        let r = self.emit(out, rt, Expr::Call(dg, args));
        let lo = self.emit(out, ty, Expr::Extract(r, 0));
        let hi = self.emit(out, ty, Expr::Extract(r, 1));
        Ok(self.of_ends(out, lo, hi, ty))
    }

    /// An argument passed as parameter `by_ref` takes it: a value stored to a local first.
    fn pass(&mut self, out: &mut Block, v: ValueId, by_ref: bool) -> Arg {
        if !by_ref {
            return Arg::Value(v);
        }
        let ty = self.ty(v);
        let l = self.nf.new_local("arg", ty);
        out.push(Stmt::Store(Place::local(l), v));
        Arg::Place(Place::local(l))
    }

    /// An argument's form: a value's, or a place's as loaded (an inactive place is loaded and
    /// wrapped as an exact form).
    fn arg_form(&mut self, out: &mut Block, a: &Arg) -> R<A> {
        match a {
            Arg::Value(x) => Ok(self.of(out, *x)),
            Arg::Place(p) => {
                let ty = place_type(self.m, self.f, p)?;
                if !floaty(&self.m.types, ty) {
                    return Err(Error::not_derivable("an active argument that isn't a float"));
                }
                if !self.active_root(&p.root) {
                    let v = self.emit(out, ty, Expr::Load(p.clone()));
                    return Ok(self.exact(out, v));
                }
                self.load_form(out, p, ty)
            }
        }
    }

    fn call(&mut self, v: Option<ValueId>, g: FuncId, args: &[Arg], out: &mut Block) -> R<()> {
        let ad_info = self.cache.ad_of.get(&g).cloned();
        // A derivative's affine form is its twin's written for bounds (`ad::Variant::Bounded`).
        let g = match ad_info.clone() {
            Some((f, mask, n, ad::Variant::Point)) => {
                ad::derive(self.m, self.cache, f, mask, n, self.target, ad::Variant::Bounded)?
            }
            _ => g,
        };
        let mask: Vec<Bits> = args.iter().map(|a| arg_bits(self.m, self.f, &self.act, a)).collect();
        let known = self.m.functions[g.index()].known;
        let active_v = v.is_some_and(|v| self.act.value(v));
        if let Some(v) = v.filter(|_| active_v) {
            if let Some((orig_f, _ad_mask, ad_n, _)) = ad_info
                && self.m.functions[orig_f.index()].known == Some(Known::ValueNoise)
                && args.len() == 1 + ad_n as usize
            {
                let a = self.noise_ad(out, orig_f, args, ad_n as usize, self.f.value_ty(v))?;
                self.forms.insert(v, a);
                return Ok(());
            }
            // `std::field::meets(at)` is `at > 0`, decided where the box decides it, as the
            // comparison written out would be (its body, derived as a call, returns no sureness).
            if known == Some(Known::Meet)
                && let Arg::Value(at) = &args[0]
            {
                let f32_ty = self.m.types.f32();
                let a = self.of_as(out, *at, f32_ty);
                let (lo, hi) = self.ends(out, &a, f32_ty);
                let z = self.k(out, f32_ty, 0.0);
                let mut sure = (self.cmp(out, BinOp::Gt, lo, z), self.cmp(out, BinOp::Le, hi, z));
                if let Some(form) = self.forms.get(at).cloned() {
                    let ok = self.within(out, &form);
                    let bt = self.bool_ty;
                    sure.0 = self.emit(out, bt, Expr::Binary(BinOp::And, sure.0, ok));
                    sure.1 = self.emit(out, bt, Expr::Binary(BinOp::And, sure.1, ok));
                }
                self.sure.insert(v, sure);
                return Ok(());
            }
            if known == Some(Known::ValueNoise) {
                let x = self.arg_form(out, &args[0])?;
                let a = self.noise(out, g, x)?;
                self.forms.insert(v, a);
                return Ok(());
            }
            if known == Some(Known::Smin)
                && mask[2] == 0
                && let (Arg::Value(a), Arg::Value(b), Arg::Value(k)) =
                    (&args[0], &args[1], &args[2])
            {
                let r = self.smin(out, *a, *b, *k);
                let ab: Vec<A> =
                    [a, b].iter().filter_map(|x| self.forms.get(*x).cloned()).collect();
                let f32 = self.m.types.f32();
                let r = self.unless_unbounded(out, &ab, r, f32);
                self.forms.insert(v, r);
                return Ok(());
            }
        }
        let params = self.m.functions[g.index()].params.clone();
        let dg = match derive(self.m, self.cache, g, mask.clone(), self.n, self.target) {
            Ok(dg) => dg,
            Err(Error::NotDerivable(..) | Error::ActiveLoopExit(..)) if active_v => {
                // Its flattened copy (the calls in it written in, its structs split), before its
                // plain interval: a kit outline's distance passes a struct of floats and
                // conditions through its loop, and as an interval its slopes were lost.
                let flat = crate::opt::flattened_copy(self.m, g).and_then(|gg| {
                    derive(self.m, self.cache, gg, mask.clone(), self.n, self.target).ok()
                });
                match flat {
                    Some(dg) => dg,
                    None => {
                        let v = v.expect("a value");
                        return self.call_by_interval(out, v, g, args, &mask, &params);
                    }
                }
            }
            Err(e) => return Err(e),
        };
        let returns = returns_active(self.m, self.cache, g, mask.clone(), Mode::Interval) != 0;
        let mut new_args = Vec::new();
        let mut extra = Vec::new();
        for ((a, bits), p) in args.iter().zip(&mask).zip(&params) {
            if *bits == 0 {
                new_args.push(a.clone());
                continue;
            }
            match a {
                // A place is lent with its slopes' and error's places, so what the callee writes
                // through a `mut` parameter reaches all of the form.
                Arg::Place(pl) if p.by_ref => {
                    let ty = place_type(self.m, self.f, pl)?;
                    if !self.active_root(&pl.root) || !floaty(&self.m.types, ty) {
                        return Err(Error::not_derivable("an active argument that isn't a float"));
                    }
                    new_args.push(a.clone());
                    extra.extend(self.place_parts(pl)?.into_iter().map(Arg::Place));
                }
                _ => {
                    let f = self.arg_form(out, a)?;
                    let ft = self.ty(f.c);
                    let f = self.compact(out, &f, ft);
                    new_args.push(Arg::Value(f.c));
                    for x in f.l.iter().chain(std::iter::once(&f.e)) {
                        let arg = self.pass(out, *x, p.by_ref);
                        extra.push(arg);
                    }
                }
            }
        }
        new_args.extend(extra);
        match (v, returns) {
            (Some(v), true) if self.f.value_ty(v) == self.bool_ty => {
                let rt = self.m.functions[dg.index()]
                    .ret
                    .ok_or_else(|| Error::internal("no sureness type"))?;
                let r = self.emit(out, rt, Expr::Call(dg, new_args));
                let bt = self.bool_ty;
                let st = self.emit(out, bt, Expr::Extract(r, 0));
                let sf = self.emit(out, bt, Expr::Extract(r, 1));
                self.sure.insert(v, (st, sf));
            }
            (Some(v), true) => {
                let ty = self.f.value_ty(v);
                let rt = self.m.functions[dg.index()]
                    .ret
                    .ok_or_else(|| Error::internal("no affine type"))?;
                let r = self.emit(out, rt, Expr::Call(dg, new_args));
                let c = self.emit(out, ty, Expr::Extract(r, 0));
                let l = (0..self.n)
                    .map(|i| self.emit(out, ty, Expr::Extract(r, 1 + i as u32)))
                    .collect();
                let e = self.emit(out, ty, Expr::Extract(r, 1 + self.n as u32));
                self.forms.insert(v, A::plain(c, l, e));
            }
            (v, _) => out.push(let_or_eval(v, Expr::Call(dg, new_args))),
        }
        Ok(())
    }

    /// A call whose callee has no affine form: its plain interval, from the arguments' ranges.
    /// Each active argument is a float or a vector (a range of an aggregate is the interval's
    /// own shape, which a form isn't turned into here); a place lent to a `mut` parameter gets
    /// back the form of the range the callee leaves in it.
    fn call_by_interval(
        &mut self,
        out: &mut Block,
        v: ValueId,
        g: FuncId,
        args: &[Arg],
        mask: &[Bits],
        params: &[Param],
    ) -> R<()> {
        let ty = self.f.value_ty(v);
        if !is_float(&self.m.types, ty) {
            return Err(Error::not_derivable("a call with no affine form that isn't a float's"));
        }
        for (a, bits) in args.iter().zip(mask) {
            let t = match a {
                Arg::Value(x) => self.f.value_ty(*x),
                Arg::Place(p) => place_type(self.m, self.f, p)?,
            };
            if *bits != 0 && !is_float(&self.m.types, t) {
                return Err(Error::not_derivable(
                    "a call with no affine form given an aggregate that depends on the input",
                ));
            }
        }
        let spec = self.speculative > 0;
        let dg =
            super::interval::derive(self.m, self.cache, g, mask.to_vec(), self.target, spec, None)?;
        let mut new_args = Vec::new();
        let mut his = Vec::new();
        // The places lent to `mut` parameters, with the locals their range is passed in.
        let mut back = Vec::new();
        let mut given = Vec::new();
        for ((a, bits), p) in args.iter().zip(mask).zip(params) {
            if *bits == 0 {
                new_args.push(a.clone());
                continue;
            }
            let f = self.arg_form(out, a)?;
            let t = self.ty(f.c);
            let (lo, hi) = self.ends(out, &f, t);
            given.push(f);
            if !p.by_ref {
                new_args.push(Arg::Value(lo));
                his.push(Arg::Value(hi));
                continue;
            }
            let (ll, hl) = (self.nf.new_local("lo", t), self.nf.new_local("hi", t));
            out.push(Stmt::Store(Place::local(ll), lo));
            out.push(Stmt::Store(Place::local(hl), hi));
            new_args.push(Arg::Place(Place::local(ll)));
            his.push(Arg::Place(Place::local(hl)));
            if let (Arg::Place(pl), true) = (a, p.mutable) {
                back.push((pl.clone(), ll, hl, t));
            }
        }
        new_args.extend(his);
        // An argument of no bound (`within`) was passed as its form's ends, which bound
        // nothing: what comes back is every number.
        let a = self.call_interval(out, dg, new_args, ty)?;
        let a = self.unless_unbounded(out, &given, a, ty);
        self.forms.insert(v, a);
        for (pl, ll, hl, t) in back {
            let lo = self.emit(out, t, Expr::Load(Place::local(ll)));
            let hi = self.emit(out, t, Expr::Load(Place::local(hl)));
            let f = self.of_ends(out, lo, hi, t);
            let f = self.unless_unbounded(out, &given, f, t);
            self.store_form(out, &pl, &f)?;
        }
        Ok(())
    }

    /// `smin(a, b, k)`, `k` inactive: `min(a, b) - max(k - |a - b|, 0)² / (4k)`, and the point
    /// code's own rounding of its steps, ulps of `|a| + |b| + k`.
    fn smin(&mut self, out: &mut Block, a: ValueId, b: ValueId, k: ValueId) -> A {
        let ty = self.m.types.f32();
        let (fa, fb) = (self.of(out, a), self.of(out, b));
        let m = self.min_max(out, &fa, &fb, ty, false);
        let d = self.add(out, &fa, &fb, ty, true);
        let h = self.abs(out, &d, ty);
        let kk = self.exact(out, k);
        let w = self.add(out, &kk, &h, ty, true);
        let z = self.k(out, ty, 0.0);
        let z = self.exact(out, z);
        let w = self.min_max(out, &w, &z, ty, true);
        let w2 = self.mul(out, &w, &w, ty);
        let least = self.k(out, ty, 1.1754944e-38);
        let kk = self.builtin(out, Builtin::Max, vec![k, least], ty);
        let quarter = self.k(out, ty, 0.25);
        let s = self.bin(out, BinOp::Div, quarter, kk, ty);
        let q = self.scale(out, &w2, s, ty);
        let r = self.add(out, &m, &q, ty, true);
        let ma = self.magnitude(out, &fa, ty);
        let mb = self.magnitude(out, &fb, ty);
        let ak = self.builtin(out, Builtin::Abs, vec![k], ty);
        let mm = self.bin(out, BinOp::Add, ma, mb, ty);
        let mm = self.bin(out, BinOp::Add, mm, ak, ty);
        let k8 = self.k(out, ty, 8.0 * EPS);
        let extra = self.bin(out, BinOp::Mul, mm, k8, ty);
        self.grown(out, r, ty, (0.0, 0.0), Some(extra))
    }

    /// `value_noise(x)`, `x` a 3-vector form: its value and gradient at the centre, the
    /// gradient through `x`'s slopes, and as error the gradient through `x`'s error, half the
    /// Hessian's bound times the reach squared (`NOISE_HESSIAN`), and the noise's own rounding.
    /// No wider than the noise's own [-1, 1].
    fn noise(&mut self, out: &mut Block, g: FuncId, x: A) -> R<A> {
        let vt = self.ty(x.c);
        let x = self.compact(out, &x, vt);
        let (val, grad) = self.noise_center(out, g, x.c, vt)?;
        let a = self.noise_val_from_center(out, &x, val, grad, vt);
        let f = self.m.types.f32();
        Ok(self.unless_unbounded(out, &[x], a, f))
    }

    fn noise_center(
        &mut self,
        out: &mut Block,
        g: FuncId,
        xc: ValueId,
        vt: TypeId,
    ) -> R<(ValueId, ValueId)> {
        let f = self.m.types.f32();
        let vg = super::ad::value_and_gradient(self.m, self.cache, g, 0, self.target, false)?;
        let rt =
            self.m.functions[vg.index()].ret.ok_or_else(|| Error::internal("no gradient type"))?;
        let by_ref = self.m.functions[vg.index()].params[0].by_ref;
        let arg = self.pass(out, xc, by_ref);
        let r = self.emit(out, rt, Expr::Call(vg, vec![arg]));
        let val = self.emit(out, f, Expr::Extract(r, 0));
        let grad = self.emit(out, vt, Expr::Extract(r, 1));
        Ok((val, grad))
    }

    fn noise_val_from_center(
        &mut self,
        out: &mut Block,
        x: &A,
        val: ValueId,
        grad: ValueId,
        vt: TypeId,
    ) -> A {
        let f = self.m.types.f32();
        let l = (0..self.n)
            .map(|i| self.emit(out, f, Expr::Builtin(Builtin::Dot, vec![grad, x.l[i]])))
            .collect();
        let ag = self.builtin(out, Builtin::Abs, vec![grad], vt);
        let cap = self.k(out, vt, CAP);
        let xe = self.builtin(out, Builtin::Min, vec![x.e, cap], vt);
        let through = self.emit(out, f, Expr::Builtin(Builtin::Dot, vec![ag, xe]));
        let reach = self.rad(out, x, vt);
        let reach = self.builtin(out, Builtin::Min, vec![reach, cap], vt);
        let r2 = self.emit(out, f, Expr::Builtin(Builtin::Dot, vec![reach, reach]));
        let hk = self.k(out, f, 0.5 * NOISE_HESSIAN);
        let curv = self.bin(out, BinOp::Mul, r2, hk, f);
        let gr = self.emit(out, f, Expr::Builtin(Builtin::Dot, vec![ag, reach]));
        let kr = self.k(out, f, NOISE_ROUNDING);
        let gr = self.bin(out, BinOp::Mul, gr, kr, f);
        let e = self.bin(out, BinOp::Add, through, curv, f);
        let e = self.bin(out, BinOp::Add, e, gr, f);
        let e = self.bin(out, BinOp::Add, e, kr, f);
        let a = self.rounded(out, A::plain(val, l, e), f, (8.0, 16.0));
        let wide = self.rad(out, &a, f);
        let one = self.k(out, f, 1.0 + NOISE_ROUNDING);
        let z = self.zero(out, f);
        let whole = A::plain(z, vec![z; self.n], one);
        let tighter = self.cmp(out, BinOp::Lt, wide, one);
        self.pick(out, tighter, &a, &whole)
    }

    /// Analytical affine bound on the forward-mode AD of `value_noise(p)` (value + `ad_n`
    /// directional derivatives `dot(∇value_noise(p), t_j)`). Because `value_noise` uses the
    /// globally C² quintic fade `6f⁵ - 15f⁴ + 10f³`, each partial derivative stays within
    /// `[-3.75, 3.75]` and its variation from `x.c` is bounded by the analytical Hessian bounds
    /// `NOISE_HESS_DIAG` (11.55) and `NOISE_HESS_MIX` (14.07) — bypassing the integer lattice
    /// hash fallback that otherwise loses all tightness across cell boundaries.
    fn noise_ad(
        &mut self,
        out: &mut Block,
        orig_f: FuncId,
        args: &[Arg],
        ad_n: usize,
        ret_ty: TypeId,
    ) -> R<A> {
        let f = self.m.types.f32();
        let x_raw = self.arg_form(out, &args[0])?;
        let vt = self.ty(x_raw.c);
        let x = self.compact(out, &x_raw, vt);
        let (val, grad) = self.noise_center(out, orig_f, x.c, vt)?;
        let val_a = self.noise_val_from_center(out, &x, val, grad, vt);
        let val_a = self.unless_unbounded(out, &[x.clone()], val_a, f);
        let val_a = self.compact(out, &val_a, f);

        // Component-wise Hessian bound on `∇value_noise(p) - ∇value_noise(x.c)`:
        // `err_k = NOISE_HESS_DIAG * r_k + NOISE_HESS_MIX * (r_{k+1} + r_{k+2}) + NOISE_ROUNDING`.
        let reach = self.rad(out, &x, vt);
        let r_yzx = self.emit(out, vt, Expr::Swizzle(reach, vec![1, 2, 0]));
        let r_zxy = self.emit(out, vt, Expr::Swizzle(reach, vec![2, 0, 1]));
        let other = self.bin(out, BinOp::Add, r_yzx, r_zxy, vt);
        let k_diag = self.k(out, vt, NOISE_HESS_DIAG);
        let k_mix = self.k(out, vt, NOISE_HESS_MIX);
        let k_round = self.k(out, vt, NOISE_ROUNDING);
        let t_diag = self.bin(out, BinOp::Mul, reach, k_diag, vt);
        let t_mix = self.bin(out, BinOp::Mul, other, k_mix, vt);
        let err = self.bin(out, BinOp::Add, t_diag, t_mix, vt);
        let err = self.bin(out, BinOp::Add, err, k_round, vt);
        // Clamp to the global analytical bound `[-3.75 - NOISE_ROUNDING, 3.75 + NOISE_ROUNDING]`.
        let gmax = self.k(out, vt, NOISE_GRAD_MAX + NOISE_ROUNDING);
        let gmin = self.k(out, vt, -(NOISE_GRAD_MAX + NOISE_ROUNDING));
        let lo_raw = self.bin(out, BinOp::Sub, grad, err, vt);
        let hi_raw = self.bin(out, BinOp::Add, grad, err, vt);
        let g_lo = self.builtin(out, Builtin::Max, vec![lo_raw, gmin], vt);
        let g_hi = self.builtin(out, Builtin::Min, vec![hi_raw, gmax], vt);
        let g_lo = self.builtin(out, Builtin::Min, vec![g_lo, g_hi], vt);
        let grad_a = self.of_ends(out, g_lo, g_hi, vt);
        let grad_a = self.unless_unbounded(out, &[x.clone()], grad_a, vt);

        let mut fields = Vec::with_capacity(1 + ad_n);
        fields.push(val_a);
        for j in 0..ad_n {
            let tj = self.arg_form(out, &args[1 + j])?;
            let prod = self.mul(out, &grad_a, &tj, vt);
            let dj = self.sum(out, &prod, vt, f);
            let dj = self.unless_unbounded(out, &[x.clone(), tj], dj, f);
            let dj = self.compact(out, &dj, f);
            fields.push(dj);
        }
        let c =
            self.emit(out, ret_ty, Expr::Construct(ret_ty, fields.iter().map(|a| a.c).collect()));
        let l = (0..self.n)
            .map(|i| {
                self.emit(
                    out,
                    ret_ty,
                    Expr::Construct(ret_ty, fields.iter().map(|a| a.l[i]).collect()),
                )
            })
            .collect();
        let e =
            self.emit(out, ret_ty, Expr::Construct(ret_ty, fields.iter().map(|a| a.e).collect()));
        Ok(A::plain(c, l, e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `fn bump(x: mut f32) { x = x * 2.0 }` (`+ 1.0` with `add`).
    fn bump(m: &mut Module, add: bool) -> FuncId {
        let f32 = m.types.f32();
        let x = Param { name: "x".into(), ty: f32, by_ref: true, mutable: true };
        let mut g = Function::new("bump", vec![x], None);
        let mut body = Vec::new();
        let v = g.let_(&mut body, f32, Expr::Load(Place::root(PlaceRoot::Param(0))));
        let k = g.let_(&mut body, f32, Expr::Const(Const::F32(if add { 1.0 } else { 2.0 })));
        let op = if add { BinOp::Add } else { BinOp::Mul };
        let w = g.let_(&mut body, f32, Expr::Binary(op, v, k));
        body.push(Stmt::Store(Place::root(PlaceRoot::Param(0)), w));
        body.push(Stmt::Return(None));
        g.body = body;
        m.add_function(g)
    }

    /// The derived function's statements, nested blocks included, in order.
    fn flat(b: &Block, into: &mut Vec<Stmt>) {
        for s in b {
            into.push(s.clone());
            for inner in s.blocks() {
                flat(inner, into);
            }
        }
    }

    fn local_named(f: &Function, p: &Place) -> Option<String> {
        match p.root {
            PlaceRoot::Local(l) => Some(f.locals[l.index()].name.clone()),
            _ => None,
        }
    }

    /// A local lent to a `mut` parameter is lent with its slopes and error: the callee's writes
    /// reach the whole form, not copies of its parts.
    #[test]
    fn a_mut_argument_lends_its_slopes_and_error() {
        let mut m = Module::default();
        let f32 = m.types.f32();
        let g = bump(&mut m, false);
        let mut f = Function::new("doubled", vec![Param::value("q", f32)], Some(f32));
        let r = f.new_local("r", f32);
        let mut body = Vec::new();
        let q = f.let_(&mut body, f32, Expr::Param(0));
        body.push(Stmt::Store(Place::local(r), q));
        body.push(Stmt::Eval(Expr::Call(g, vec![Arg::Place(Place::local(r))])));
        let y = f.let_(&mut body, f32, Expr::Load(Place::local(r)));
        body.push(Stmt::Return(Some(y)));
        f.body = body;
        let id = m.add_function(f);
        verify(&m).expect("the source is valid IR");
        let d = derive(&mut m, &mut DeriveCache::default(), id, vec![1], 1, Target::Cpu)
            .expect("a call through a `mut` parameter has an affine form");
        verify(&m).expect("the affine form is valid IR");
        let df = &m.functions[d.index()];
        let mut all = Vec::new();
        flat(&df.body, &mut all);
        let lent: Vec<Vec<Option<String>>> = all
            .iter()
            .filter_map(|s| match s {
                Stmt::Eval(Expr::Call(_, args)) => Some(
                    args.iter()
                        .map(|a| match a {
                            Arg::Place(p) => local_named(df, p),
                            Arg::Value(_) => None,
                        })
                        .collect(),
                ),
                _ => None,
            })
            .collect();
        let want = [Some("r".to_string()), Some("r_a0".to_string()), Some("r_a1".to_string())];
        assert_eq!(lent, vec![want.to_vec()], "the call lends r's own parts");
        let called = all.iter().find_map(|s| match s {
            Stmt::Eval(Expr::Call(c, _)) => Some(*c),
            _ => None,
        });
        let callee = &m.functions[called.expect("the call is there").index()];
        assert!(callee.params.iter().all(|p| p.mutable), "the callee writes every part");
    }

    /// A branch on the input whose side writes a local through a call, or writes a `mut`
    /// parameter, restores it for the other side and joins the two after.
    #[test]
    fn a_branch_joins_what_a_call_or_a_mut_parameter_writes() {
        let mut m = Module::default();
        let f32 = m.types.f32();
        let bool_ty = m.types.bool();
        let g = bump(&mut m, true);
        // fn bumped(q: f32, y: f32) -> f32 { var r = q; if y > 0 { bump(mut r) }; r }
        let mut f = Function::new(
            "bumped",
            vec![Param::value("q", f32), Param::value("y", f32)],
            Some(f32),
        );
        let r = f.new_local("r", f32);
        let mut body = Vec::new();
        let q = f.let_(&mut body, f32, Expr::Param(0));
        let y = f.let_(&mut body, f32, Expr::Param(1));
        body.push(Stmt::Store(Place::local(r), q));
        let z = f.let_(&mut body, f32, Expr::Const(Const::F32(0.0)));
        let c = f.let_(&mut body, bool_ty, Expr::Binary(BinOp::Gt, y, z));
        let then = vec![Stmt::Eval(Expr::Call(g, vec![Arg::Place(Place::local(r))]))];
        body.push(Stmt::If { cond: c, then, else_: Vec::new(), results: Vec::new() });
        let v = f.let_(&mut body, f32, Expr::Load(Place::local(r)));
        body.push(Stmt::Return(Some(v)));
        f.body = body;
        let id = m.add_function(f);
        // fn bump_if(x: mut f32, y: f32) { if y > 0 { x = x + 1 } }
        let x = Param { name: "x".into(), ty: f32, by_ref: true, mutable: true };
        let mut h = Function::new("bump_if", vec![x, Param::value("y", f32)], None);
        let mut body = Vec::new();
        let y = h.let_(&mut body, f32, Expr::Param(1));
        let z = h.let_(&mut body, f32, Expr::Const(Const::F32(0.0)));
        let c = h.let_(&mut body, bool_ty, Expr::Binary(BinOp::Gt, y, z));
        let mut then = Vec::new();
        let v = h.let_(&mut then, f32, Expr::Load(Place::root(PlaceRoot::Param(0))));
        let one = h.let_(&mut then, f32, Expr::Const(Const::F32(1.0)));
        let w = h.let_(&mut then, f32, Expr::Binary(BinOp::Add, v, one));
        then.push(Stmt::Store(Place::root(PlaceRoot::Param(0)), w));
        body.push(Stmt::If { cond: c, then, else_: Vec::new(), results: Vec::new() });
        body.push(Stmt::Return(None));
        h.body = body;
        let hid = m.add_function(h);
        verify(&m).expect("the source is valid IR");
        let mut cache = DeriveCache::default();
        let d = derive(&mut m, &mut cache, id, vec![1, 1], 2, Target::Cpu)
            .expect("a branch around a call has an affine form");
        let dh = derive(&mut m, &mut cache, hid, vec![1, 1], 2, Target::Cpu)
            .expect("a branch writing a `mut` parameter has an affine form");
        verify(&m).expect("the affine forms are valid IR");
        // After the call, r is stored again: restored for the other side, then joined.
        let df = &m.functions[d.index()];
        let mut all = Vec::new();
        flat(&df.body, &mut all);
        let call = all
            .iter()
            .position(|s| matches!(s, Stmt::Eval(Expr::Call(..))))
            .expect("the call is derived");
        let stores_r = all[call..]
            .iter()
            .filter(
                |s| matches!(s, Stmt::Store(p, _) if local_named(df, p).as_deref() == Some("r")),
            )
            .count();
        assert!(stores_r >= 2, "r is restored and joined after the call ({stores_r} stores)");
        // The parameter is stored by the side, restored, and joined: three times, not once.
        let dhf = &m.functions[dh.index()];
        let mut all = Vec::new();
        flat(&dhf.body, &mut all);
        let stores_x = all
            .iter()
            .filter(|s| matches!(s, Stmt::Store(p, _) if p.root == PlaceRoot::Param(0)))
            .count();
        assert!(stores_x >= 3, "x is restored and joined ({stores_x} stores)");
    }

    /// `fn early(q: f32) -> f32 { if q < 0 { return q }; var t = q * q; t }`: `t` is assigned only
    /// past the early return, and the derived function joins every local where the two sides
    /// meet. It starts empty (its error `-BIG`, the hull's identity), before any branch, so the
    /// side that returned adds nothing to its join: it once started as whatever its frame held
    /// (`Carved`'s `l.xy` joined an infinity a call before had left there, and its hull's centre
    /// was `-inf + inf`).
    #[test]
    fn a_local_one_side_never_assigns_starts_empty() {
        let mut m = Module::default();
        let f32 = m.types.f32();
        let bool_ty = m.types.bool();
        let mut f = Function::new("early", vec![Param::value("q", f32)], Some(f32));
        let t = f.new_local("t", f32);
        let mut body = Vec::new();
        let q = f.let_(&mut body, f32, Expr::Param(0));
        let z = f.let_(&mut body, f32, Expr::Const(Const::F32(0.0)));
        let c = f.let_(&mut body, bool_ty, Expr::Binary(BinOp::Lt, q, z));
        body.push(Stmt::If { cond: c, then: vec![Stmt::Return(Some(q))], else_: Vec::new(), results: Vec::new() });
        let sq = f.let_(&mut body, f32, Expr::Binary(BinOp::Mul, q, q));
        body.push(Stmt::Store(Place::local(t), sq));
        let v = f.let_(&mut body, f32, Expr::Load(Place::local(t)));
        body.push(Stmt::Return(Some(v)));
        f.body = body;
        let id = m.add_function(f);
        verify(&m).expect("the source is valid IR");
        let mut cache = DeriveCache::default();
        let d = derive(&mut m, &mut cache, id, vec![1], 1, Target::Cpu)
            .expect("an early return has an affine form");
        verify(&m).expect("the affine form is valid IR");
        let df = &m.functions[d.index()];
        let mut all = Vec::new();
        flat(&df.body, &mut all);
        let consts: HashMap<ValueId, f32> = all
            .iter()
            .filter_map(|s| match s {
                Stmt::Let(v, Expr::Const(Const::F32(x))) => Some((*v, *x)),
                _ => None,
            })
            .collect();
        // The first store of `t`'s error, before anything else writes it, is `-BIG`.
        let first = all
            .iter()
            .find_map(|s| match s {
                Stmt::Store(p, v) if local_named(df, p).as_deref() == Some("t_a1") => Some(*v),
                _ => None,
            })
            .expect("t's error is stored");
        let empty_error = consts.get(&first).is_some_and(|x| *x <= -1.0e29);
        assert!(empty_error, "t's error starts at -BIG");
    }

    /// A call whose callee has no affine form, given an aggregate that depends on the input,
    /// leaves the whole function to the plain interval rather than bounding the aggregate as a
    /// float.
    #[test]
    fn an_aggregate_given_to_a_call_with_no_form_leaves_the_interval() {
        let mut m = Module::default();
        let f32 = m.types.f32();
        let pair = m.types.intern(TypeDef::Struct {
            name: "Pair".into(),
            fields: vec![("a".into(), f32), ("b".into(), f32)],
        });
        let range = m.types.intern(TypeDef::Struct {
            name: "Range".into(),
            fields: vec![("lo".into(), f32), ("hi".into(), f32)],
        });
        // fn g(p: Pair) -> f32 { f32(i32(p.a)) }: a conversion, which has no affine rule.
        let mut g = Function::new("g", vec![Param::value("p", pair)], Some(f32));
        let mut body = Vec::new();
        let p = g.let_(&mut body, pair, Expr::Param(0));
        let a = g.let_(&mut body, f32, Expr::Extract(p, 0));
        let i32t = m.types.scalar(Scalar::I32);
        let i = g.let_(&mut body, i32t, Expr::Convert(a, Scalar::I32));
        let back = g.let_(&mut body, f32, Expr::Convert(i, Scalar::F32));
        body.push(Stmt::Return(Some(back)));
        g.body = body;
        let gid = m.add_function(g);
        let mut f = Function::new("f", vec![Param::value("q", f32)], Some(f32));
        let mut body = Vec::new();
        let q = f.let_(&mut body, f32, Expr::Param(0));
        let p = f.let_(&mut body, pair, Expr::Construct(pair, vec![q, q]));
        let r = f.let_(&mut body, f32, Expr::Call(gid, vec![Arg::Value(p)]));
        body.push(Stmt::Return(Some(r)));
        f.body = body;
        let id = m.add_function(f);
        verify(&m).expect("the source is valid IR");
        affine(&mut m, &mut DeriveCache::default(), id, 0, Target::Cpu, (range, range))
            .expect("the plain interval answers");
        verify(&m).expect("no form of an aggregate is bounded as a float");
    }

    /// `affine_form` derives only the affine form and emits NO plain interval derivation or call.
    #[test]
    fn affine_form_emits_no_plain_interval() {
        let mut m = Module::default();
        let f32 = m.types.f32();
        let box1 = m.types.intern(TypeDef::Struct {
            name: "Interval".into(),
            fields: vec![("lo".into(), f32), ("hi".into(), f32)],
        });
        let aff1 = m.types.intern(TypeDef::Struct {
            name: "Affine1".into(),
            fields: vec![("c".into(), f32), ("l".into(), f32), ("e".into(), f32)],
        });
        // fn f(x: f32) -> f32 { x * x + x }
        let mut f = Function::new("sq_plus", vec![Param::value("x", f32)], Some(f32));
        let mut body = Vec::new();
        let x = f.let_(&mut body, f32, Expr::Param(0));
        let xx = f.let_(&mut body, f32, Expr::Binary(BinOp::Mul, x, x));
        let r = f.let_(&mut body, f32, Expr::Binary(BinOp::Add, xx, x));
        body.push(Stmt::Return(Some(r)));
        f.body = body;
        let id = m.add_function(f);
        verify(&m).expect("valid source");
        let af_id =
            affine_form(&mut m, &mut DeriveCache::default(), id, 0, Target::Cpu, (box1, aff1))
                .expect("affine_form succeeds");
        verify(&m).expect("valid affine_form IR");
        let has_iv = m
            .functions
            .iter()
            .any(|fn_| fn_.name.ends_with("_interval") || fn_.name.ends_with("_iv"));
        assert!(!has_iv, "affine_form must not derive a plain interval function");
        assert_eq!(m.functions[af_id.index()].ret, Some(aff1));
    }
}
