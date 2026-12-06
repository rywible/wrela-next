//! Structured SSA construction (`mem2reg` for RVSDG-style `If` and `Loop` regions).
//!
//! Promotes non-escaping, whole-access locals (scalars, vectors, and small aggregates with no
//! dynamic indexing and no address taken) into SSA `ValueId`s:
//! - Straight-line `Store`/`Load` chains become direct SSA value forwarding.
//! - Control-flow merges across `Stmt::If` become `Stmt::If { results, .. }` with `Stmt::Yield`.
//! - Loop-carried mutations become `Stmt::Loop { iter_args, results, .. }` with `Stmt::Continue`,
//!   `Stmt::Break`, and `Stmt::Yield`.
//!
//! Locals that remain addressable (dynamic-indexed arrays, partial-path writes that were not
//! split, or by-reference places passed to `Call`/`Addr`/`Run`/`Atomic`) stay as `LocalId`s.

use crate::*;

/// Promotes eligible locals of `f` into Structured SSA values (`If::results`, `Loop::iter_args`,
/// `Loop::results`). Returns `true` if any local was promoted.
pub fn promote_to_ssa(m: &Module, f: &mut Function) -> bool {
    if f.locals.is_empty() {
        return false;
    }
    let (promotable, any_promotable) = find_promotable_locals(m, f);
    if !any_promotable {
        return false;
    }
    let n_locals = f.locals.len();
    let n_values = f.values.len();
    let body = std::mem::take(&mut f.body);
    let mut cx = SsaCx {
        f,
        promotable,
        rename: vec![None; n_values],
        has_renames: false,
    };
    let mut env = vec![None; n_locals];
    let empty_live = vec![false; n_locals];
    let mut out = cx.rewrite_block(body, &mut env, None, &empty_live);
    // Apply any residual value renames across nested blocks just in case.
    if cx.has_renames {
        apply_renames(&mut out, &cx.rename);
    }
    f.body = out;
    true
}

/// Identifies locals that are only accessed as whole locals (never indexed, never projected by
/// field/component on load or store, never addressed via `Addr`/`Run`/`Atomic`/by-ref `Call`).
fn find_promotable_locals(m: &Module, f: &Function) -> (Vec<bool>, bool) {
    let n = f.locals.len();
    let mut disqualified = vec![false; n];
    let mut used = vec![false; n];

    for (i, decl) in f.locals.iter().enumerate() {
        // Only promote scalars, vectors, matrices, and small structs/tuples (<= 64 B); keep
        // large arrays and enums in locals unless already scalarized.
        let eligible_ty = match m.types.get(decl.ty) {
            TypeDef::Scalar(_) | TypeDef::Vector(..) | TypeDef::Matrix(..) => true,
            TypeDef::Struct { fields, .. } => {
                !fields.is_empty() && layout::layout(&m.types, decl.ty).size <= 64
            }
            _ => false,
        };
        if !eligible_ty {
            disqualified[i] = true;
        }
    }

    visit::walk(&f.body, &mut |s| match s {
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local() {
                let idx = l.index();
                used[idx] = true;
                if !p.path.is_empty() {
                    disqualified[idx] = true;
                }
            }
        }
        Stmt::Let(_, e) | Stmt::Eval(e) => {
            check_expr_locals(e, &mut used, &mut disqualified);
        }
        Stmt::Loop { body, continuing, .. }
            if !continuing.is_empty() && has_direct_continue(body) =>
        {
            // Mid-body `continue` into a non-empty `continuing` block: keep locals written in
            // `body` as locals so `continuing` sees every write regardless of which `continue`
            // path jumped to it.
            visit::walk(body, &mut |inner| {
                if let Stmt::Store(p, _) = inner
                    && let Some(l) = p.root_local()
                {
                    disqualified[l.index()] = true;
                }
            });
        }
        _ => {}
    });

    let mut any = false;
    for i in 0..n {
        let ok = used[i] && !disqualified[i];
        used[i] = ok;
        any |= ok;
    }
    (used, any)
}

fn check_expr_locals(e: &Expr, used: &mut [bool], disqualified: &mut [bool]) {
    match e {
        Expr::Load(p) => {
            if let Some(l) = p.root_local() {
                let idx = l.index();
                used[idx] = true;
                if !p.path.is_empty() {
                    disqualified[idx] = true;
                }
            }
        }
        Expr::Addr(p) | Expr::Run(p) | Expr::ArrayLength(p) | Expr::Atomic(_, p, _) => {
            if let Some(l) = p.root_local() {
                disqualified[l.index()] = true;
            }
        }
        Expr::Call(_, args) => {
            for a in args {
                if let Arg::Place(p) = a
                    && let Some(l) = p.root_local()
                {
                    disqualified[l.index()] = true;
                }
            }
        }
        _ => {}
    }
}

/// Active loop context during SSA construction.
#[derive(Clone)]
struct LoopTarget {
    /// Promotable locals carried as `iter_args` (in deterministic order).
    iter_locals: Vec<LocalId>,
    /// Promotable locals exported on `Break` as `results` (in deterministic order).
    result_locals: Vec<LocalId>,
    /// Whether this loop has a non-empty `continuing` block.
    has_continuing: bool,
}

struct SsaCx<'a> {
    f: &'a mut Function,
    promotable: Vec<bool>,
    rename: Vec<Option<ValueId>>,
    has_renames: bool,
}

impl SsaCx<'_> {
    #[inline]
    fn is_promotable(&self, l: LocalId) -> bool {
        self.promotable.get(l.index()).copied().unwrap_or(false)
    }

    #[inline]
    fn resolve(&self, v: ValueId) -> ValueId {
        if !self.has_renames {
            return v;
        }
        resolve_slice(&self.rename, v)
    }

    fn current_val(
        &mut self,
        l: LocalId,
        env: &mut [Option<ValueId>],
        out: &mut Block,
    ) -> ValueId {
        if let Some(v) = env[l.index()] {
            self.resolve(v)
        } else {
            let ty = self.f.locals[l.index()].ty;
            let z = self.f.let_(out, ty, Expr::Zero(ty));
            env[l.index()] = Some(z);
            z
        }
    }

    fn mark_promotable_reads(&self, stmts: &[Stmt], out: &mut [bool]) {
        visit::walk(stmts, &mut |s| {
            if let Some(Expr::Load(p)) = s.expr()
                && let Some(l) = p.whole_local()
                && self.is_promotable(l)
            {
                out[l.index()] = true;
            }
        });
    }

    fn rewrite_block(
        &mut self,
        b: Block,
        env: &mut [Option<ValueId>],
        loop_target: Option<&LoopTarget>,
        outer_live: &[bool],
    ) -> Block {
        // Precompute `live_after` for every `If`/`Loop` in a single reverse pass over `b`
        // (O(|b|) total instead of O(K^2) rescanning suffixes after every control-flow statement).
        let has_cf = b.iter().any(|s| matches!(s, Stmt::If { .. } | Stmt::Loop { .. }));
        let mut live_after_cf: Vec<Vec<bool>> = Vec::new();
        if has_cf {
            let mut cur = outer_live.to_vec();
            if let Some(lt) = loop_target {
                for &l in &lt.iter_locals {
                    cur[l.index()] = true;
                }
                for &l in &lt.result_locals {
                    cur[l.index()] = true;
                }
            }
            for s in b.iter().rev() {
                if matches!(s, Stmt::If { .. } | Stmt::Loop { .. }) {
                    live_after_cf.push(cur.clone());
                }
                self.mark_promotable_reads(std::slice::from_ref(s), &mut cur);
            }
        }

        let mut out = Vec::with_capacity(b.len());
        for s in b {
            match s {
                Stmt::Store(mut p, v) => {
                    let v = self.resolve(v);
                    if let Some(l) = p.whole_local()
                        && self.is_promotable(l)
                    {
                        env[l.index()] = Some(v);
                    } else {
                        if self.has_renames {
                            p.for_each_value_mut(&mut |x| *x = resolve_slice(&self.rename, *x));
                        }
                        out.push(Stmt::Store(p, v));
                    }
                }
                Stmt::Let(v, Expr::Load(p))
                    if p.whole_local().is_some_and(|l| self.is_promotable(l)) =>
                {
                    let l = p.whole_local().expect("whole local");
                    let cur = self.current_val(l, env, &mut out);
                    let idx = v.index();
                    if idx >= self.rename.len() {
                        self.rename.resize(idx + 1, None);
                    }
                    self.rename[idx] = Some(cur);
                    self.has_renames = true;
                }
                Stmt::Let(v, mut e) => {
                    if self.has_renames {
                        e.for_each_value_mut(&mut |x| *x = resolve_slice(&self.rename, *x));
                    }
                    out.push(Stmt::Let(v, e));
                }
                Stmt::Eval(mut e) => {
                    if self.has_renames {
                        e.for_each_value_mut(&mut |x| *x = resolve_slice(&self.rename, *x));
                    }
                    out.push(Stmt::Eval(e));
                }
                Stmt::If { cond, then, else_, results } => {
                    let cond = self.resolve(cond);
                    let written = self.promotable_written_in(&then, &else_);
                    let live_after = live_after_cf.pop().expect("live_after for If");
                    let merged: Vec<LocalId> =
                        written.into_iter().filter(|l| live_after[l.index()]).collect();

                    // Ensure every merged local has a well-defined pre-branch value if one side
                    // doesn't overwrite it.
                    for &l in &merged {
                        let _ = self.current_val(l, env, &mut out);
                    }

                    let mut then_env = env.to_vec();
                    let mut then_out =
                        self.rewrite_block(then, &mut then_env, loop_target, &live_after);
                    let mut else_env = env.to_vec();
                    let mut else_out =
                        self.rewrite_block(else_, &mut else_env, loop_target, &live_after);

                    let then_exits = block_unconditionally_exits(&then_out);
                    let else_exits = block_unconditionally_exits(&else_out);
                    let mut new_results = results;
                    let mut added_results: Vec<(LocalId, ValueId)> = Vec::new();
                    if !(then_exits && else_exits) {
                        for &l in &merged {
                            let ty = self.f.locals[l.index()].ty;
                            let rv = self.f.new_value(ty);
                            new_results.push(rv);
                            added_results.push((l, rv));
                        }
                    }

                    if !added_results.is_empty() {
                        append_if_yields(
                            self.f,
                            &mut then_out,
                            &added_results,
                            &mut then_env,
                            &self.rename,
                        );
                        append_if_yields(
                            self.f,
                            &mut else_out,
                            &added_results,
                            &mut else_env,
                            &self.rename,
                        );
                    }

                    for (l, rv) in added_results {
                        env[l.index()] = Some(rv);
                    }

                    out.push(Stmt::If {
                        cond,
                        then: then_out,
                        else_: else_out,
                        results: new_results,
                    });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    // Fold `continuing` into the end of `body` when `body` contains no explicit
                    // `Continue` targeting this loop, simplifying SSA loop back-edges.
                    let can_fold_cont = !continuing.is_empty() && !has_direct_continue(&body);
                    let (eff_body, eff_cont): (Block, Block) = if can_fold_cont {
                        let mut merged_b = body;
                        merged_b.extend(continuing);
                        (merged_b, Vec::new())
                    } else {
                        (body, continuing)
                    };
                    let has_continuing = !eff_cont.is_empty();

                    let written = self.promotable_written_in(&eff_body, &eff_cont);
                    let exposed_in = self.upward_exposed_reads(&eff_body, &eff_cont);
                    let live_after = live_after_cf.pop().expect("live_after for Loop");

                    let mut iter_locals = Vec::new();
                    let mut result_locals = Vec::new();

                    for l in written {
                        let li = l.index();
                        if exposed_in[li] || live_after[li] {
                            iter_locals.push(l);
                        }
                        if live_after[li] {
                            result_locals.push(l);
                        }
                    }

                    let mut new_iter_args: Vec<(ValueId, ValueId)> = iter_args
                        .into_iter()
                        .map(|(init, param)| (self.resolve(init), param))
                        .collect();
                    let mut loop_env = env.to_vec();
                    for &l in &iter_locals {
                        let init = self.current_val(l, env, &mut out);
                        let ty = self.f.locals[l.index()].ty;
                        let param = self.f.new_value(ty);
                        new_iter_args.push((init, param));
                        loop_env[l.index()] = Some(param);
                    }

                    let mut new_results = results;
                    let mut added_results = Vec::new();
                    for &l in &result_locals {
                        let ty = self.f.locals[l.index()].ty;
                        let rv = self.f.new_value(ty);
                        new_results.push(rv);
                        added_results.push((l, rv));
                    }

                    let target = LoopTarget {
                        iter_locals: iter_locals.clone(),
                        result_locals: result_locals.clone(),
                        has_continuing,
                    };

                    let n_locals = self.promotable.len();
                    let mut body_outer_live = vec![false; n_locals];
                    for &l in iter_locals.iter().chain(&result_locals) {
                        body_outer_live[l.index()] = true;
                    }
                    if has_continuing {
                        self.mark_promotable_reads(&eff_cont, &mut body_outer_live);
                    }
                    let mut cont_outer_live = vec![false; n_locals];
                    for &l in &iter_locals {
                        cont_outer_live[l.index()] = true;
                    }

                    let mut body_out = self.rewrite_block(
                        eff_body,
                        &mut loop_env,
                        Some(&target),
                        &body_outer_live,
                    );
                    if !has_continuing && !iter_locals.is_empty() {
                        append_loop_yields(
                            self.f,
                            &mut body_out,
                            &iter_locals,
                            &mut loop_env,
                            &self.rename,
                        );
                    }

                    let cont_out = if has_continuing {
                        let mut c_out =
                            self.rewrite_block(eff_cont, &mut loop_env, None, &cont_outer_live);
                        if !iter_locals.is_empty() {
                            append_loop_yields(
                                self.f,
                                &mut c_out,
                                &iter_locals,
                                &mut loop_env,
                                &self.rename,
                            );
                        }
                        c_out
                    } else {
                        Vec::new()
                    };

                    for (l, rv) in added_results {
                        env[l.index()] = Some(rv);
                    }

                    out.push(Stmt::Loop {
                        iter_args: new_iter_args,
                        body: body_out,
                        continuing: cont_out,
                        results: new_results,
                    });
                }
                Stmt::Break(mut vs) => {
                    if self.has_renames {
                        for v in &mut vs {
                            *v = resolve_slice(&self.rename, *v);
                        }
                    }
                    if let Some(lt) = loop_target {
                        for &l in &lt.result_locals {
                            let val = self.current_val(l, env, &mut out);
                            vs.push(val);
                        }
                    }
                    out.push(Stmt::Break(vs));
                }
                Stmt::Continue(mut vs) => {
                    if self.has_renames {
                        for v in &mut vs {
                            *v = resolve_slice(&self.rename, *v);
                        }
                    }
                    if let Some(lt) = loop_target
                        && !lt.has_continuing
                    {
                        for &l in &lt.iter_locals {
                            let val = self.current_val(l, env, &mut out);
                            vs.push(val);
                        }
                    }
                    out.push(Stmt::Continue(vs));
                }
                Stmt::Yield(mut vs) => {
                    if self.has_renames {
                        for v in &mut vs {
                            *v = resolve_slice(&self.rename, *v);
                        }
                    }
                    out.push(Stmt::Yield(vs));
                }
                Stmt::Return(v) => {
                    out.push(Stmt::Return(v.map(|x| self.resolve(x))));
                }
                Stmt::Trap => out.push(Stmt::Trap),
                Stmt::At(sp) => out.push(Stmt::At(sp)),
            }
        }
        out
    }

    fn promotable_written_in(&self, a: &[Stmt], b: &[Stmt]) -> Vec<LocalId> {
        let mut seen = vec![false; self.promotable.len()];
        for blk in [a, b] {
            visit::walk(blk, &mut |s| {
                if let Stmt::Store(p, _) = s
                    && let Some(l) = p.whole_local()
                    && self.is_promotable(l)
                {
                    seen[l.index()] = true;
                }
            });
        }
        seen.iter()
            .enumerate()
            .filter_map(|(i, &w)| w.then_some(LocalId(i as u32)))
            .collect()
    }

    /// Conservatively computes promotable locals that may be read before being definitely written
    /// in one iteration of `body` + `cont` (so loop-private scratch locals don't become `iter_args`).
    fn upward_exposed_reads(&self, body: &[Stmt], cont: &[Stmt]) -> Vec<bool> {
        let n = self.promotable.len();
        let mut exposed = vec![false; n];
        let mut def_written = vec![false; n];
        self.scan_exposed(body, &mut def_written, &mut exposed);
        if !cont.is_empty() {
            if has_direct_continue(body) {
                def_written.fill(false);
            }
            self.scan_exposed(cont, &mut def_written, &mut exposed);
        }
        exposed
    }

    fn scan_exposed(&self, b: &[Stmt], def_written: &mut [bool], exposed: &mut [bool]) {
        for s in b {
            match s {
                Stmt::Let(_, Expr::Load(p)) => {
                    if let Some(l) = p.whole_local()
                        && self.is_promotable(l)
                        && !def_written[l.index()]
                    {
                        exposed[l.index()] = true;
                    }
                }
                Stmt::Store(p, _) => {
                    if let Some(l) = p.whole_local()
                        && self.is_promotable(l)
                    {
                        def_written[l.index()] = true;
                    }
                }
                Stmt::If { then, else_, .. } => {
                    let mut dt = def_written.to_vec();
                    let mut de = def_written.to_vec();
                    self.scan_exposed(then, &mut dt, exposed);
                    self.scan_exposed(else_, &mut de, exposed);
                    let t_exits = block_unconditionally_exits(then);
                    let e_exits = block_unconditionally_exits(else_);
                    if t_exits && !e_exits {
                        def_written.copy_from_slice(&de);
                    } else if e_exits && !t_exits {
                        def_written.copy_from_slice(&dt);
                    } else {
                        for ((dw, &t), &e) in def_written.iter_mut().zip(&dt).zip(&de) {
                            *dw |= t && e;
                        }
                    }
                }
                Stmt::Loop { body, continuing, .. } => {
                    let mut reads = vec![false; self.promotable.len()];
                    self.mark_promotable_reads(body, &mut reads);
                    self.mark_promotable_reads(continuing, &mut reads);
                    for i in 0..reads.len() {
                        if reads[i] && !def_written[i] {
                            exposed[i] = true;
                        }
                    }
                }
                Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap => {
                    break;
                }
                _ => {}
            }
        }
    }
}

#[inline]
fn resolve_slice(rename: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    let mut hops = 0;
    while let Some(next) = rename.get(v.index()).copied().flatten() {
        if next == v || hops > 64 {
            break;
        }
        v = next;
        hops += 1;
    }
    v
}

fn append_if_yields(
    f: &mut Function,
    side: &mut Block,
    added: &[(LocalId, ValueId)],
    env: &mut [Option<ValueId>],
    rename: &[Option<ValueId>],
) {
    if block_unconditionally_exits(side) {
        return;
    }
    let mut extra = Vec::with_capacity(added.len());
    for &(l, _) in added {
        let val = if let Some(v) = env[l.index()] {
            resolve_slice(rename, v)
        } else {
            let ty = f.locals[l.index()].ty;
            f.let_(side, ty, Expr::Zero(ty))
        };
        extra.push(val);
    }
    if let Some(Stmt::Yield(existing)) = side.last_mut() {
        existing.extend(extra);
    } else {
        side.push(Stmt::Yield(extra));
    }
}

fn append_loop_yields(
    f: &mut Function,
    body: &mut Block,
    iter_locals: &[LocalId],
    env: &mut [Option<ValueId>],
    rename: &[Option<ValueId>],
) {
    if block_unconditionally_exits(body) {
        return;
    }
    let mut extra = Vec::with_capacity(iter_locals.len());
    for &l in iter_locals {
        let val = if let Some(v) = env[l.index()] {
            resolve_slice(rename, v)
        } else {
            let ty = f.locals[l.index()].ty;
            f.let_(body, ty, Expr::Zero(ty))
        };
        extra.push(val);
    }
    if let Some(Stmt::Yield(existing)) = body.last_mut() {
        existing.extend(extra);
    } else {
        body.push(Stmt::Yield(extra));
    }
}

fn block_unconditionally_exits(b: &[Stmt]) -> bool {
    for s in b {
        match s {
            Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap => return true,
            Stmt::If { then, else_, results, .. }
                if results.is_empty()
                    && block_unconditionally_exits(then)
                    && block_unconditionally_exits(else_) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn has_direct_continue(b: &[Stmt]) -> bool {
    for s in b {
        match s {
            Stmt::Continue(_) => return true,
            Stmt::If { then, else_, .. } => {
                if has_direct_continue(then) || has_direct_continue(else_) {
                    return true;
                }
            }
            // Inner loops catch their own `continue`.
            Stmt::Loop { .. } => {}
            _ => {}
        }
    }
    false
}

fn apply_renames(b: &mut Block, rename: &[Option<ValueId>]) {
    visit::walk_mut(b, &mut |s| {
        s.for_each_value_mut(&mut |v| *v = resolve_slice(rename, *v));
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::facts::{Rate, ValueFactMap};

    #[test]
    fn promotes_if_and_loop_with_parallel_swap_and_keeps_addressable_local() {
        let mut m = Module::default();
        let u = m.types.u32();
        let b = m.types.bool();
        let arr = m.types.intern(TypeDef::Array(u, 4));
        let mut f = Function::new("fib_swap", vec![Param::value("n", u), Param::value("c", b)], Some(u));
        let la = f.new_local("a", u);
        let lb = f.new_local("b", u);
        let li = f.new_local("i", u);
        let ltbl = f.new_local("tbl", arr); // indexed dynamically -> stays LocalId

        let mut body = Vec::new();
        let pn = f.let_(&mut body, u, Expr::Param(0));
        let pc = f.let_(&mut body, b, Expr::Param(1));
        let c0 = f.let_(&mut body, u, Expr::Const(Const::U32(0)));
        let c1 = f.let_(&mut body, u, Expr::Const(Const::U32(1)));
        let c2 = f.let_(&mut body, u, Expr::Const(Const::U32(2)));
        body.push(Stmt::Store(Place::local(la), c0));
        body.push(Stmt::Store(Place::local(lb), c1));
        body.push(Stmt::Store(Place::local(li), c0));
        // If branch that updates `la`
        let mut then_b = Vec::new();
        then_b.push(Stmt::Store(Place::local(la), c1));
        let mut else_b = Vec::new();
        else_b.push(Stmt::Store(Place::local(la), c2));
        body.push(Stmt::if_void(pc, then_b, else_b));

        // Loop with parallel swap: `(a, b) = (b, a + b)` and counter `i += 1`.
        let mut lbody = Vec::new();
        let iv = f.let_(&mut lbody, u, Expr::Load(Place::local(li)));
        let done = f.let_(&mut lbody, b, Expr::Binary(BinOp::Ge, iv, pn));
        lbody.push(Stmt::if_void(done, vec![Stmt::Break(Vec::new())], Vec::new()));
        let av = f.let_(&mut lbody, u, Expr::Load(Place::local(la)));
        let bv = f.let_(&mut lbody, u, Expr::Load(Place::local(lb)));
        let sum = f.let_(&mut lbody, u, Expr::Binary(BinOp::Add, av, bv));
        lbody.push(Stmt::Store(Place::local(la), bv));
        lbody.push(Stmt::Store(Place::local(lb), sum));
        // Dynamic array write keeps `ltbl` as a local.
        let mask = f.let_(&mut lbody, u, Expr::Const(Const::U32(3)));
        let idx = f.let_(&mut lbody, u, Expr::Binary(BinOp::BitAnd, iv, mask));
        lbody.push(Stmt::Store(Place::local(ltbl).with(Proj::Index(idx)), av));

        let mut cont = Vec::new();
        let ic = f.let_(&mut cont, u, Expr::Load(Place::local(li)));
        let inc = f.let_(&mut cont, u, Expr::Binary(BinOp::Add, ic, c1));
        cont.push(Stmt::Store(Place::local(li), inc));
        body.push(Stmt::loop_void(lbody, cont));

        let final_a = f.let_(&mut body, u, Expr::Load(Place::local(la)));
        let tbl_v = f.let_(&mut body, u, Expr::Load(Place::local(ltbl).with(Proj::Index(c0))));
        let out = f.let_(&mut body, u, Expr::Binary(BinOp::Add, final_a, tbl_v));
        body.push(Stmt::Return(Some(out)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-SSA IR must verify");

        let mut f = std::mem::take(&mut m.functions[0]);
        assert!(promote_to_ssa(&m, &mut f));
        m.functions[0] = f;
        verify(&m).expect("post-SSA IR must verify");

        let f = &m.functions[0];
        let mut mentions = vec![0u32; f.locals.len()];
        crate::visit::count_local_mentions(&f.body, &mut mentions);
        // Zero scalar locals remain referenced after SSA promotion; only `ltbl` stays addressable.
        assert_eq!(mentions[la.index()], 0);
        assert_eq!(mentions[lb.index()], 0);
        assert_eq!(mentions[li.index()], 0);
        assert!(mentions[ltbl.index()] > 0);

        // Verify `If` and `Loop` gained SSA results / iter_args.
        let has_if_res = f.body.iter().any(|s| matches!(s, Stmt::If { results, .. } if !results.is_empty()));
        let has_loop_ssa = f.body.iter().any(|s| {
            matches!(s, Stmt::Loop { iter_args, results, .. } if iter_args.len() == 3 && !results.is_empty())
        });
        assert!(has_if_res, "expected If::results");
        assert!(has_loop_ssa, "expected Loop::iter_args and Loop::results");

        // Run ValueFactMap on the Structured SSA function.
        let facts = ValueFactMap::analyze(&m, f, &[]);
        assert_eq!(facts.get(c0).rate, Rate::Const);
        assert_eq!(facts.get(c0).int_range, Some(crate::ranges::IntRange::point(0)));
        assert_eq!(facts.get(pn).rate, Rate::Invocation);
    }

    #[test]
    fn nested_if_propagates_outer_live_local_through_both_if_results() {
        // `var x = false; if a { if b { x = true; } } return x;`
        let mut m = Module::default();
        let b = m.types.bool();
        let mut f =
            Function::new("nested_if", vec![Param::value("a", b), Param::value("b", b)], Some(b));
        let lx = f.new_local("x", b);
        let mut body = Vec::new();
        let pa = f.let_(&mut body, b, Expr::Param(0));
        let pb = f.let_(&mut body, b, Expr::Param(1));
        let f_val = f.let_(&mut body, b, Expr::Const(Const::Bool(false)));
        let t_val = f.let_(&mut body, b, Expr::Const(Const::Bool(true)));
        body.push(Stmt::Store(Place::local(lx), f_val));
        let inner = Stmt::if_void(pb, vec![Stmt::Store(Place::local(lx), t_val)], Vec::new());
        body.push(Stmt::if_void(pa, vec![inner], Vec::new()));
        let res = f.let_(&mut body, b, Expr::Load(Place::local(lx)));
        body.push(Stmt::Return(Some(res)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-SSA verifies");

        let mut f = std::mem::take(&mut m.functions[0]);
        assert!(promote_to_ssa(&m, &mut f));
        m.functions[0] = f;
        verify(&m).expect("post-SSA verifies");

        // Outer `If`'s `then` branch must yield the inner `If`'s result, NOT `false`.
        let outer = m.functions[0]
            .body
            .iter()
            .find(|s| matches!(s, Stmt::If { .. }))
            .expect("outer if");
        let Stmt::If { then: outer_then, results: outer_res, .. } = outer else { unreachable!() };
        assert_eq!(outer_res.len(), 1);
        let Stmt::If { results: inner_res, .. } = &outer_then[0] else {
            panic!("expected inner if");
        };
        assert_eq!(inner_res.len(), 1, "inner if must export outer-live local x");
        assert_eq!(outer_then.last(), Some(&Stmt::Yield(vec![inner_res[0]])));
    }

    #[test]
    fn sequential_if_chain_promotes_all_locals_and_verifies() {
        let mut m = Module::default();
        let (f32t, boolt) = (m.types.f32(), m.types.bool());
        let mut f = Function::new("if_chain", vec![Param::value("x", f32t)], Some(f32t));
        let acc = f.new_local("acc", f32t);
        let mut body = Vec::new();
        let px = f.let_(&mut body, f32t, Expr::Param(0));
        body.push(Stmt::Store(Place::local(acc), px));
        for k in 0..40u32 {
            let ck = f.let_(&mut body, f32t, Expr::Const(Const::F32(k as f32 + 0.5)));
            let cur = f.let_(&mut body, f32t, Expr::Load(Place::local(acc)));
            let cond = f.let_(&mut body, boolt, Expr::Binary(BinOp::Gt, cur, ck));
            let mut tb = Vec::new();
            let t = f.let_(&mut tb, f32t, Expr::Binary(BinOp::Add, cur, ck));
            tb.push(Stmt::Store(Place::local(acc), t));
            let mut eb = Vec::new();
            let e = f.let_(&mut eb, f32t, Expr::Binary(BinOp::Sub, cur, ck));
            eb.push(Stmt::Store(Place::local(acc), e));
            body.push(Stmt::if_void(cond, tb, eb));
        }
        let out = f.let_(&mut body, f32t, Expr::Load(Place::local(acc)));
        body.push(Stmt::Return(Some(out)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("pre-SSA chain verifies");

        let mut f = std::mem::take(&mut m.functions[0]);
        assert!(promote_to_ssa(&m, &mut f));
        m.functions[0] = f;
        verify(&m).expect("post-SSA chain verifies");

        let mut mentions = vec![0u32; m.functions[0].locals.len()];
        crate::visit::count_local_mentions(&m.functions[0].body, &mut mentions);
        assert_eq!(mentions[acc.index()], 0, "acc must be completely promoted");
    }
}
