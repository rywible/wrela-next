//! Unified Structured SSA abstract interpretation engine (`AbstractDomain`).
//!
//! Provides a generic, reusable control-flow walker over Structured SSA (`Stmt::If` with
//! `results`/`Yield`, `Stmt::Loop` with `iter_args`/`results`/`Continue`/`Break`) so mathematical
//! derivations (`ad`, `interval`, `affine`, `lipschitz`, `taylor2`, `rev_ad`, `jet`, `simd4`)
//! share one domain-polymorphic region interpreter instead of duplicating control-flow and
//! mutable-local shadowing boilerplate.

use crate::*;
use std::collections::HashMap;

/// An abstract interpretation domain over Structured SSA IR.
pub trait AbstractDomain: Sized {
    /// Abstract value attached to each SSA [`ValueId`] in the source function.
    type Val: Clone;
    /// Optional side-effect / builder context (e.g., emitting derived IR into a target [`Function`]).
    type Cx;

    /// Evaluates a single `Stmt::Let(v, e)` given the current abstract environment.
    fn eval_expr(
        &mut self,
        cx: &mut Self::Cx,
        v: ValueId,
        e: &Expr,
        env: &HashMap<ValueId, Self::Val>,
    ) -> Result<Self::Val>;

    /// Evaluates a side-effecting `Stmt::Eval(e)` statement.
    fn eval_effect(
        &mut self,
        _cx: &mut Self::Cx,
        _e: &Expr,
        _env: &HashMap<ValueId, Self::Val>,
    ) -> Result<()> {
        Ok(())
    }

    /// Evaluates a `Stmt::Store(place, val)` into a remaining addressable local/place.
    fn eval_store(
        &mut self,
        _cx: &mut Self::Cx,
        _place: &Place,
        _val: &Self::Val,
        _env: &HashMap<ValueId, Self::Val>,
    ) -> Result<()> {
        Ok(())
    }

    /// Joins two branch values for one `Stmt::If` result under `cond`.
    fn join_if(
        &mut self,
        cx: &mut Self::Cx,
        cond: &Self::Val,
        then_val: &Self::Val,
        else_val: &Self::Val,
        result_ty: TypeId,
    ) -> Result<Self::Val>;

    /// Joins two abstract values at a loop merge (`Break` exits or `iter_arg` back-edge).
    fn join_loop(
        &mut self,
        cx: &mut Self::Cx,
        a: &Self::Val,
        b: &Self::Val,
        ty: TypeId,
    ) -> Result<Self::Val>;

    /// Tests whether two abstract values have converged for loop fixpoint iteration.
    fn converged(&self, _prev: &Self::Val, _next: &Self::Val) -> bool {
        true
    }

    /// Optional static branch decision (`Some(true)` takes only `then`, `Some(false)` only `else`).
    fn static_branch(&self, _cond: &Self::Val) -> Option<bool> {
        None
    }

    /// Maximum fixpoint iterations for a Structured SSA loop.
    fn max_loop_iters(&self) -> usize {
        8
    }
}

/// Control-flow outcome of interpreting one Structured SSA [`Block`].
#[derive(Clone, Debug)]
pub enum RegionOutcome<V> {
    Fallthrough,
    Yielded(Vec<V>),
    Broken(Vec<V>),
    Continued(Vec<V>),
    Returned(Option<V>),
    Trapped,
}

/// Runs `domain` over Structured SSA `block`, returning its [`RegionOutcome`] and populating
/// `env` with abstract values for every defined SSA [`ValueId`].
pub fn interpret_block<D: AbstractDomain>(
    domain: &mut D,
    cx: &mut D::Cx,
    f: &Function,
    block: &[Stmt],
    env: &mut HashMap<ValueId, D::Val>,
) -> Result<RegionOutcome<D::Val>> {
    for s in block {
        match s {
            Stmt::Let(v, e) => {
                let av = domain.eval_expr(cx, *v, e, env)?;
                env.insert(*v, av);
            }
            Stmt::Eval(e) => {
                domain.eval_effect(cx, e, env)?;
            }
            Stmt::Store(p, v) => {
                if let Some(av) = env.get(v).cloned() {
                    domain.eval_store(cx, p, &av, env)?;
                }
            }
            Stmt::If { cond, then, else_, results } => {
                let cond_v = env
                    .get(cond)
                    .cloned()
                    .ok_or_else(|| Error::internal(format!("missing abstract value v{}", cond.0)))?;
                match domain.static_branch(&cond_v) {
                    Some(true) => {
                        let out = interpret_block(domain, cx, f, then, env)?;
                        match out {
                            RegionOutcome::Yielded(vs) => {
                                for (&r, v) in results.iter().zip(vs) {
                                    env.insert(r, v);
                                }
                            }
                            RegionOutcome::Fallthrough => {}
                            other => return Ok(other),
                        }
                    }
                    Some(false) => {
                        let out = interpret_block(domain, cx, f, else_, env)?;
                        match out {
                            RegionOutcome::Yielded(vs) => {
                                for (&r, v) in results.iter().zip(vs) {
                                    env.insert(r, v);
                                }
                            }
                            RegionOutcome::Fallthrough => {}
                            other => return Ok(other),
                        }
                    }
                    None => {
                        let mut then_env = env.clone();
                        let mut else_env = env.clone();
                        let t_out = interpret_block(domain, cx, f, then, &mut then_env)?;
                        let e_out = interpret_block(domain, cx, f, else_, &mut else_env)?;
                        match (t_out, e_out) {
                            (RegionOutcome::Yielded(tvs), RegionOutcome::Yielded(evs)) => {
                                for ((&r, tv), ev) in results.iter().zip(&tvs).zip(&evs) {
                                    let joined =
                                        domain.join_if(cx, &cond_v, tv, ev, f.value_ty(r))?;
                                    env.insert(r, joined);
                                }
                            }
                            (RegionOutcome::Yielded(tvs), _) => {
                                for (&r, tv) in results.iter().zip(tvs) {
                                    env.insert(r, tv);
                                }
                            }
                            (_, RegionOutcome::Yielded(evs)) => {
                                for (&r, ev) in results.iter().zip(evs) {
                                    env.insert(r, ev);
                                }
                            }
                            (RegionOutcome::Returned(Some(a)), RegionOutcome::Returned(Some(b))) => {
                                let ty = f.ret.unwrap_or(TypeId(0));
                                let joined = domain.join_if(cx, &cond_v, &a, &b, ty)?;
                                return Ok(RegionOutcome::Returned(Some(joined)));
                            }
                            (RegionOutcome::Broken(a), RegionOutcome::Broken(b)) => {
                                let mut out = Vec::with_capacity(a.len());
                                for (av, bv) in a.iter().zip(&b) {
                                    out.push(domain.join_if(cx, &cond_v, av, bv, TypeId(0))?);
                                }
                                return Ok(RegionOutcome::Broken(out));
                            }
                            _ => {}
                        }
                    }
                }
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                let mut cur_args: Vec<D::Val> = Vec::with_capacity(iter_args.len());
                for &(init, _) in iter_args {
                    let av = env.get(&init).cloned().ok_or_else(|| {
                        Error::internal(format!("missing loop init abstract value v{}", init.0))
                    })?;
                    cur_args.push(av);
                }
                let mut exit_acc: Option<Vec<D::Val>> = None;
                let max_iters = domain.max_loop_iters().max(1);
                for _ in 0..max_iters {
                    let mut loop_env = env.clone();
                    for ((_, param), av) in iter_args.iter().zip(&cur_args) {
                        loop_env.insert(*param, av.clone());
                    }
                    let b_out = interpret_block(domain, cx, f, body, &mut loop_env)?;
                    let next_vals = match b_out {
                        RegionOutcome::Broken(bvs) => {
                            exit_acc = Some(match exit_acc {
                                None => bvs,
                                Some(prev) => {
                                    let mut joined = Vec::with_capacity(prev.len());
                                    for ((&r, a), b) in
                                        results.iter().zip(&prev).zip(&bvs)
                                    {
                                        joined.push(domain.join_loop(cx, a, b, f.value_ty(r))?);
                                    }
                                    joined
                                }
                            });
                            break;
                        }
                        RegionOutcome::Returned(rv) => return Ok(RegionOutcome::Returned(rv)),
                        RegionOutcome::Trapped => return Ok(RegionOutcome::Trapped),
                        RegionOutcome::Continued(nvs) | RegionOutcome::Yielded(nvs)
                            if continuing.is_empty() =>
                        {
                            Some(nvs)
                        }
                        _ => {
                            if !continuing.is_empty() {
                                match interpret_block(domain, cx, f, continuing, &mut loop_env)? {
                                    RegionOutcome::Yielded(nvs) => Some(nvs),
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        }
                    };
                    if let Some(nvs) = next_vals {
                        let mut all_conv = true;
                        let mut next_args = Vec::with_capacity(cur_args.len());
                        for ((&(_, param), prev), next) in
                            iter_args.iter().zip(&cur_args).zip(&nvs)
                        {
                            let joined = domain.join_loop(cx, prev, next, f.value_ty(param))?;
                            if !domain.converged(prev, &joined) {
                                all_conv = false;
                            }
                            next_args.push(joined);
                        }
                        cur_args = next_args;
                        if all_conv {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                if let Some(exits) = exit_acc {
                    for (&r, v) in results.iter().zip(exits) {
                        env.insert(r, v);
                    }
                }
            }
            Stmt::Yield(vs) => {
                let mut out = Vec::with_capacity(vs.len());
                for &v in vs {
                    out.push(env.get(&v).cloned().ok_or_else(|| {
                        Error::internal(format!("missing yield abstract value v{}", v.0))
                    })?);
                }
                return Ok(RegionOutcome::Yielded(out));
            }
            Stmt::Break(vs) => {
                let mut out = Vec::with_capacity(vs.len());
                for &v in vs {
                    out.push(env.get(&v).cloned().ok_or_else(|| {
                        Error::internal(format!("missing break abstract value v{}", v.0))
                    })?);
                }
                return Ok(RegionOutcome::Broken(out));
            }
            Stmt::Continue(vs) => {
                let mut out = Vec::with_capacity(vs.len());
                for &v in vs {
                    out.push(env.get(&v).cloned().ok_or_else(|| {
                        Error::internal(format!("missing continue abstract value v{}", v.0))
                    })?);
                }
                return Ok(RegionOutcome::Continued(out));
            }
            Stmt::Return(v) => {
                let rv = match v {
                    Some(x) => Some(env.get(x).cloned().ok_or_else(|| {
                        Error::internal(format!("missing return abstract value v{}", x.0))
                    })?),
                    None => None,
                };
                return Ok(RegionOutcome::Returned(rv));
            }
            Stmt::Trap => return Ok(RegionOutcome::Trapped),
            Stmt::At(_) => {}
        }
    }
    Ok(RegionOutcome::Fallthrough)
}
