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
use std::collections::{BTreeSet, HashMap, HashSet};

/// Promotes eligible locals of `f` into Structured SSA values (`If::results`, `Loop::iter_args`,
/// `Loop::results`). Returns `true` if any local was promoted.
pub fn promote_to_ssa(m: &Module, f: &mut Function) -> bool {
    let promotable = find_promotable_locals(m, f);
    if promotable.is_empty() {
        return false;
    }
    let body = std::mem::take(&mut f.body);
    let mut cx = SsaCx { f, promotable: promotable.clone(), rename: HashMap::new() };
    let mut env = HashMap::new();
    let empty_live = HashSet::new();
    let mut out = cx.rewrite_block(&body, &mut env, None, &empty_live);
    // Apply any residual value renames across nested blocks just in case.
    if !cx.rename.is_empty() {
        apply_renames(&mut out, &cx.rename);
    }
    f.body = out;
    true
}

/// Identifies locals that are only accessed as whole locals (never indexed, never projected by
/// field/component on load or store, never addressed via `Addr`/`Run`/`Atomic`/by-ref `Call`).
fn find_promotable_locals(m: &Module, f: &Function) -> HashSet<LocalId> {
    let mut disqualified: HashSet<LocalId> = HashSet::new();
    let mut used: HashSet<LocalId> = HashSet::new();

    for (i, decl) in f.locals.iter().enumerate() {
        let lid = LocalId(i as u32);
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
            disqualified.insert(lid);
        }
    }

    visit::walk(&f.body, &mut |s| match s {
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local() {
                used.insert(l);
                if !p.path.is_empty() {
                    disqualified.insert(l);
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
                    disqualified.insert(l);
                }
            });
        }
        _ => {}
    });

    used.into_iter().filter(|l| !disqualified.contains(l)).collect()
}

fn check_expr_locals(
    e: &Expr,
    used: &mut HashSet<LocalId>,
    disqualified: &mut HashSet<LocalId>,
) {
    match e {
        Expr::Load(p) => {
            if let Some(l) = p.root_local() {
                used.insert(l);
                if !p.path.is_empty() {
                    disqualified.insert(l);
                }
            }
        }
        Expr::Addr(p) | Expr::Run(p) | Expr::ArrayLength(p) | Expr::Atomic(_, p, _) => {
            if let Some(l) = p.root_local() {
                disqualified.insert(l);
            }
        }
        Expr::Call(_, args) => {
            for a in args {
                if let Arg::Place(p) = a
                    && let Some(l) = p.root_local()
                {
                    disqualified.insert(l);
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
    promotable: HashSet<LocalId>,
    rename: HashMap<ValueId, ValueId>,
}

impl SsaCx<'_> {
    fn resolve(&self, mut v: ValueId) -> ValueId {
        let mut hops = 0;
        while let Some(&next) = self.rename.get(&v) {
            if next == v || hops > 64 {
                break;
            }
            v = next;
            hops += 1;
        }
        v
    }

    fn current_val(
        &mut self,
        l: LocalId,
        env: &mut HashMap<LocalId, ValueId>,
        out: &mut Block,
    ) -> ValueId {
        if let Some(&v) = env.get(&l) {
            self.resolve(v)
        } else {
            let ty = self.f.locals[l.index()].ty;
            let z = self.f.let_(out, ty, Expr::Zero(ty));
            env.insert(l, z);
            z
        }
    }

    fn rewrite_block(
        &mut self,
        b: &[Stmt],
        env: &mut HashMap<LocalId, ValueId>,
        loop_target: Option<&LoopTarget>,
        outer_live: &HashSet<LocalId>,
    ) -> Block {
        let mut out = Vec::with_capacity(b.len());
        for (idx, s) in b.iter().enumerate() {
            match s {
                Stmt::Store(p, v) => {
                    let v = self.resolve(*v);
                    if let Some(l) = p.whole_local()
                        && self.promotable.contains(&l)
                    {
                        env.insert(l, v);
                    } else {
                        let mut p = p.clone();
                        p.for_each_value_mut(&mut |x| *x = self.resolve(*x));
                        out.push(Stmt::Store(p, v));
                    }
                }
                Stmt::Let(v, Expr::Load(p))
                    if p.whole_local().is_some_and(|l| self.promotable.contains(&l)) =>
                {
                    let l = p.whole_local().expect("whole local");
                    let cur = self.current_val(l, env, &mut out);
                    self.rename.insert(*v, cur);
                }
                Stmt::Let(v, e) => {
                    let mut e = e.clone();
                    e.for_each_value_mut(&mut |x| *x = self.resolve(*x));
                    out.push(Stmt::Let(*v, e));
                }
                Stmt::Eval(e) => {
                    let mut e = e.clone();
                    e.for_each_value_mut(&mut |x| *x = self.resolve(*x));
                    out.push(Stmt::Eval(e));
                }
                Stmt::If { cond, then, else_, results } => {
                    let cond = self.resolve(*cond);
                    let written = self.promotable_written_in(then, else_);
                    let live_after =
                        self.locals_needed_after(&b[idx + 1..], loop_target, outer_live);
                    let merged: Vec<LocalId> =
                        written.into_iter().filter(|l| live_after.contains(l)).collect();

                    // Ensure every merged local has a well-defined pre-branch value if one side
                    // doesn't overwrite it.
                    for &l in &merged {
                        let _ = self.current_val(l, env, &mut out);
                    }

                    let mut then_env = env.clone();
                    let mut then_out =
                        self.rewrite_block(then, &mut then_env, loop_target, &live_after);
                    let mut else_env = env.clone();
                    let mut else_out =
                        self.rewrite_block(else_, &mut else_env, loop_target, &live_after);

                    let then_exits = block_unconditionally_exits(&then_out);
                    let else_exits = block_unconditionally_exits(&else_out);
                    let mut new_results = results.clone();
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
                        env.insert(l, rv);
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
                    let can_fold_cont = !continuing.is_empty() && !has_direct_continue(body);
                    let (eff_body, eff_cont): (Block, Block) = if can_fold_cont {
                        let mut merged_b = body.clone();
                        merged_b.extend(continuing.iter().cloned());
                        (merged_b, Vec::new())
                    } else {
                        (body.clone(), continuing.clone())
                    };
                    let has_continuing = !eff_cont.is_empty();

                    let written = self.promotable_written_in(&eff_body, &eff_cont);
                    let exposed_in = self.upward_exposed_reads(&eff_body, &eff_cont);
                    let live_after =
                        self.locals_needed_after(&b[idx + 1..], loop_target, outer_live);

                    let mut iter_locals = Vec::new();
                    let mut result_locals = Vec::new();

                    for l in written {
                        if exposed_in.contains(&l) || live_after.contains(&l) {
                            iter_locals.push(l);
                        }
                        if live_after.contains(&l) {
                            result_locals.push(l);
                        }
                    }

                    let mut new_iter_args: Vec<(ValueId, ValueId)> = iter_args
                        .iter()
                        .map(|&(init, param)| (self.resolve(init), param))
                        .collect();
                    let mut loop_env = env.clone();
                    for &l in &iter_locals {
                        let init = self.current_val(l, env, &mut out);
                        let ty = self.f.locals[l.index()].ty;
                        let param = self.f.new_value(ty);
                        new_iter_args.push((init, param));
                        loop_env.insert(l, param);
                    }

                    let mut new_results = results.clone();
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

                    let mut body_outer_live: HashSet<LocalId> =
                        iter_locals.iter().chain(&result_locals).copied().collect();
                    if has_continuing {
                        body_outer_live.extend(self.promotable_read_in(&eff_cont, &[]));
                    }
                    let cont_outer_live: HashSet<LocalId> = iter_locals.iter().copied().collect();

                    let mut body_out = self.rewrite_block(
                        &eff_body,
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

                    let mut cont_out = if has_continuing {
                        let mut c_out =
                            self.rewrite_block(&eff_cont, &mut loop_env, None, &cont_outer_live);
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

                    // Restore `cont_out` empty if folded.
                    if !has_continuing {
                        cont_out.clear();
                    }

                    for (l, rv) in added_results {
                        env.insert(l, rv);
                    }

                    out.push(Stmt::Loop {
                        iter_args: new_iter_args,
                        body: body_out,
                        continuing: cont_out,
                        results: new_results,
                    });
                }
                Stmt::Break(vs) => {
                    let mut new_vs: Vec<ValueId> = vs.iter().map(|&v| self.resolve(v)).collect();
                    if let Some(lt) = loop_target {
                        for &l in &lt.result_locals {
                            let val = self.current_val(l, env, &mut out);
                            new_vs.push(val);
                        }
                    }
                    out.push(Stmt::Break(new_vs));
                }
                Stmt::Continue(vs) => {
                    let mut new_vs: Vec<ValueId> = vs.iter().map(|&v| self.resolve(v)).collect();
                    if let Some(lt) = loop_target
                        && !lt.has_continuing
                    {
                        for &l in &lt.iter_locals {
                            let val = self.current_val(l, env, &mut out);
                            new_vs.push(val);
                        }
                    }
                    out.push(Stmt::Continue(new_vs));
                }
                Stmt::Yield(vs) => {
                    let new_vs: Vec<ValueId> = vs.iter().map(|&v| self.resolve(v)).collect();
                    out.push(Stmt::Yield(new_vs));
                }
                Stmt::Return(v) => {
                    out.push(Stmt::Return(v.map(|x| self.resolve(x))));
                }
                Stmt::Trap => out.push(Stmt::Trap),
                Stmt::At(sp) => out.push(Stmt::At(*sp)),
            }
        }
        out
    }

    fn promotable_written_in(&self, a: &[Stmt], b: &[Stmt]) -> BTreeSet<LocalId> {
        let mut out = BTreeSet::new();
        for blk in [a, b] {
            visit::walk(blk, &mut |s| {
                if let Stmt::Store(p, _) = s
                    && let Some(l) = p.whole_local()
                    && self.promotable.contains(&l)
                {
                    out.insert(l);
                }
            });
        }
        out
    }

    fn promotable_read_in(&self, a: &[Stmt], b: &[Stmt]) -> BTreeSet<LocalId> {
        let mut out = BTreeSet::new();
        for blk in [a, b] {
            visit::walk(blk, &mut |s| {
                if let Some(Expr::Load(p)) = s.expr()
                    && let Some(l) = p.whole_local()
                    && self.promotable.contains(&l)
                {
                    out.insert(l);
                }
            });
        }
        out
    }

    /// Conservatively computes promotable locals that may be read before being definitely written
    /// in one iteration of `body` + `cont` (so loop-private scratch locals don't become `iter_args`).
    fn upward_exposed_reads(&self, body: &[Stmt], cont: &[Stmt]) -> HashSet<LocalId> {
        let mut exposed = HashSet::new();
        let mut def_written = HashSet::new();
        self.scan_exposed(body, &mut def_written, &mut exposed);
        if !cont.is_empty() {
            if has_direct_continue(body) {
                def_written.clear();
            }
            self.scan_exposed(cont, &mut def_written, &mut exposed);
        }
        exposed
    }

    fn scan_exposed(
        &self,
        b: &[Stmt],
        def_written: &mut HashSet<LocalId>,
        exposed: &mut HashSet<LocalId>,
    ) {
        for s in b {
            match s {
                Stmt::Let(_, Expr::Load(p)) => {
                    if let Some(l) = p.whole_local()
                        && self.promotable.contains(&l)
                        && !def_written.contains(&l)
                    {
                        exposed.insert(l);
                    }
                }
                Stmt::Store(p, _) => {
                    if let Some(l) = p.whole_local()
                        && self.promotable.contains(&l)
                    {
                        def_written.insert(l);
                    }
                }
                Stmt::If { then, else_, .. } => {
                    let mut dt = def_written.clone();
                    let mut de = def_written.clone();
                    self.scan_exposed(then, &mut dt, exposed);
                    self.scan_exposed(else_, &mut de, exposed);
                    let t_exits = block_unconditionally_exits(then);
                    let e_exits = block_unconditionally_exits(else_);
                    if t_exits && !e_exits {
                        *def_written = de;
                    } else if e_exits && !t_exits {
                        *def_written = dt;
                    } else {
                        for l in dt {
                            if de.contains(&l) {
                                def_written.insert(l);
                            }
                        }
                    }
                }
                Stmt::Loop { body, continuing, .. } => {
                    for l in self.promotable_read_in(body, continuing) {
                        if !def_written.contains(&l) {
                            exposed.insert(l);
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

    fn locals_needed_after(
        &self,
        rest: &[Stmt],
        loop_target: Option<&LoopTarget>,
        outer_live: &HashSet<LocalId>,
    ) -> HashSet<LocalId> {
        let mut needed = outer_live.clone();
        visit::walk(rest, &mut |s| {
            if let Some(Expr::Load(p)) = s.expr()
                && let Some(l) = p.whole_local()
                && self.promotable.contains(&l)
            {
                needed.insert(l);
            }
        });
        if let Some(lt) = loop_target {
            for &l in &lt.iter_locals {
                needed.insert(l);
            }
            for &l in &lt.result_locals {
                needed.insert(l);
            }
        }
        needed
    }
}

fn resolve_map(rename: &HashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    let mut hops = 0;
    while let Some(&next) = rename.get(&v) {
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
    env: &mut HashMap<LocalId, ValueId>,
    rename: &HashMap<ValueId, ValueId>,
) {
    if block_unconditionally_exits(side) {
        return;
    }
    let mut extra = Vec::with_capacity(added.len());
    for &(l, _) in added {
        let val = if let Some(&v) = env.get(&l) {
            resolve_map(rename, v)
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
    env: &mut HashMap<LocalId, ValueId>,
    rename: &HashMap<ValueId, ValueId>,
) {
    if block_unconditionally_exits(body) {
        return;
    }
    let mut extra = Vec::with_capacity(iter_locals.len());
    for &l in iter_locals {
        let val = if let Some(&v) = env.get(&l) {
            resolve_map(rename, v)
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

fn apply_renames(b: &mut Block, rename: &HashMap<ValueId, ValueId>) {
    visit::walk_mut(b, &mut |s| {
        s.for_each_value_mut(&mut |v| *v = resolve_map(rename, *v));
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::abstract_interp::{AbstractDomain, interpret_block};
    use crate::facts::{Rate, ValueFactMap};
    use crate::index::IrIndex;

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
        let idx = IrIndex::build(f);
        // Zero scalar locals remain referenced after SSA promotion; only `ltbl` stays addressable.
        assert_eq!(idx.local_reads[la.index()], 0);
        assert_eq!(idx.local_writes[la.index()], 0);
        assert_eq!(idx.local_reads[lb.index()], 0);
        assert_eq!(idx.local_writes[lb.index()], 0);
        assert_eq!(idx.local_reads[li.index()], 0);
        assert_eq!(idx.local_writes[li.index()], 0);
        assert!(idx.local_writes[ltbl.index()] > 0);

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

        // Exercise the generic Structured SSA abstract interpreter.
        #[derive(Clone, PartialEq, Debug)]
        struct ConstU32(Option<u32>);
        struct ToyDomain;
        impl AbstractDomain for ToyDomain {
            type Val = ConstU32;
            type Cx = ();
            fn eval_expr(
                &mut self,
                _cx: &mut (),
                _v: ValueId,
                e: &Expr,
                env: &HashMap<ValueId, Self::Val>,
            ) -> Result<Self::Val> {
                Ok(match e {
                    Expr::Const(Const::U32(x)) => ConstU32(Some(*x)),
                    Expr::Binary(BinOp::Add, a, b) => match (env.get(a), env.get(b)) {
                        (Some(ConstU32(Some(x))), Some(ConstU32(Some(y)))) => {
                            ConstU32(x.checked_add(*y))
                        }
                        _ => ConstU32(None),
                    },
                    _ => ConstU32(None),
                })
            }
            fn join_if(
                &mut self,
                _cx: &mut (),
                _cond: &Self::Val,
                then_val: &Self::Val,
                else_val: &Self::Val,
                _result_ty: TypeId,
            ) -> Result<Self::Val> {
                Ok(if then_val == else_val { then_val.clone() } else { ConstU32(None) })
            }
            fn join_loop(
                &mut self,
                _cx: &mut (),
                a: &Self::Val,
                b: &Self::Val,
                _ty: TypeId,
            ) -> Result<Self::Val> {
                Ok(if a == b { a.clone() } else { ConstU32(None) })
            }
        }
        let mut aenv = HashMap::new();
        let mut dom = ToyDomain;
        let mut cx = ();
        interpret_block(&mut dom, &mut cx, f, &f.body, &mut aenv).expect("abstract interp");
        assert_eq!(aenv.get(&c2), Some(&ConstU32(Some(2))));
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
}
