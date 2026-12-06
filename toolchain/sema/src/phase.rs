//! Pure Wrela `PHASE` & `fiber fn` Semantic Checks (`docs/plans/tape-native-architecture.md` §5.3 & Stage 2).
//!
//! Validates:
//! 1. `fiber fn` rejects cyclic `fiber fn` call graphs so every fiber lowers pre-SROA to a fixed-size
//!    `Sim<FiberFrame>` struct + `BR_TABLE` step function with zero heap frames.
//! 2. `fiber fn` rejects `SCRATCH` borrows (`Mode::Borrow` / `Mode::Mut` non-`Copy` parameters or
//!    local projection bindings) held live across `yield_ticks` / `yield_event` / `yield`, guiding
//!    authors to offset-based `SimRef<T>`.

use crate::defs::{Lang, Mode, PackageKind};
use crate::mir::{self, BlockId, Body, Callee, Rvalue, StatementKind, TerminatorKind};
use crate::program::Program;
use crate::traits;
use crate::ty::FnId;
use std::collections::{BTreeMap, HashMap, HashSet};
use wrela_diag::{Diagnostic, Span, codes};
use wrela_syntax::ast::FnKind;

/// Runs `PHASE` and `fiber fn` checks over `p` and `mir`.
pub fn check(p: &Program, mir: &BTreeMap<FnId, Body>) -> Vec<Diagnostic> {
    let mut diags = Vec::new();

    // 1. Build full call graph across ALL functions (so indirect `fiber -> fn -> fiber` cycles are caught).
    let mut all_calls: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();
    let mut fiber_ids: Vec<FnId> = Vec::new();
    for (&f, body) in mir {
        let def = p.func(f);
        let mut edges = Vec::new();
        let mut has_yield = false;
        for fbody in &body.fns {
            for blk in &fbody.blocks {
                for stmt in &blk.stmts {
                    let call_opt = match &stmt.kind {
                        StatementKind::Assign(_, Rvalue::Call(c))
                        | StatementKind::Eval(Rvalue::Call(c)) => Some(c),
                        _ => None,
                    };
                    if let Some(call) = call_opt {
                        if let Callee::Fn { func: callee, .. } = call.callee {
                            edges.push((callee, call.span));
                            if def.fn_kind == FnKind::Fiber && is_yield_helper(p, callee) {
                                has_yield = true;
                            }
                        }
                    }
                }
                if def.fn_kind == FnKind::Fiber && matches!(blk.term.kind, TerminatorKind::Yield { .. }) {
                    has_yield = true;
                }
            }
        }
        all_calls.insert(f, edges);

        if def.fn_kind != FnKind::Fiber {
            continue;
        }
        fiber_ids.push(f);

        // 2. Reject `SCRATCH` borrows (`mut` or non-`Copy` `borrow` params, or local projections)
        //    live across a `yield_ticks` / `yield_event` / `TerminatorKind::Yield` suspension point.
        if has_yield {
            for param in &def.params {
                let is_borrow_param = param.mode == Mode::Mut
                    || (param.mode == Mode::Borrow
                        && !traits::implements_builtin(p, param.ty, Lang::Copy));
                if is_borrow_param && !is_sim_ref_ty(p, param.ty) {
                    diags.push(
                        Diagnostic::new(
                            codes::E0600,
                            param.span,
                            format!(
                                "`fiber fn {}` cannot hold `SCRATCH` borrow parameter `{}` across `yield`",
                                def.name, param.name
                            ),
                        )
                        .with_note("`SCRATCH` memory is reset between ticks; pass an offset-based `SimRef<T>` or `Copy` value instead")
                        .with_label("borrow crosses fiber suspension point"),
                    );
                }
            }
            check_local_borrows_across_yield(p, f, body, &mut diags);
        }
    }

    // DFS cycle detection across full call graph starting from every `fiber fn`
    // (catches both direct `fiber -> fiber` and indirect `fiber -> fn -> fiber` cycles).
    fiber_ids.sort_by_key(|id| id.0);
    for root in fiber_ids {
        let mut visited: HashSet<FnId> = HashSet::new();
        let mut stack: Vec<(FnId, Span)> = Vec::new();
        detect_fiber_cycle_from_root(p, root, root, &all_calls, &mut visited, &mut stack, &mut diags);
    }

    diags
}

fn is_yield_helper(p: &Program, callee: FnId) -> bool {
    let cdef = p.func(callee);
    if !matches!(cdef.name.as_str(), "yield_ticks" | "yield_event") {
        return false;
    }
    let pkg = p.package_of(cdef.module);
    let mod_path = &p.module(cdef.module).path;
    pkg.kind == PackageKind::Std && mod_path.iter().any(|s| s == "deck")
}

fn is_sim_ref_ty(p: &Program, ty: crate::ty::TyId) -> bool {
    match p.types.kind(ty) {
        crate::ty::TyKind::Adt(adt, _) => {
            let ad = p.adt(*adt);
            ad.name == "SimRef" && p.package_of(ad.module).kind == PackageKind::Std
        }
        _ => false,
    }
}

/// Forward CFG dataflow liveness across all basic blocks (and closures) in `body` to detect any
/// local `SCRATCH` `Bind` held live across `yield_ticks`, `yield_event`, or `TerminatorKind::Yield`.
fn check_local_borrows_across_yield(
    p: &Program,
    f: FnId,
    body: &Body,
    diags: &mut Vec<Diagnostic>,
) {
    let def = p.func(f);
    for fbody in &body.fns {
        let n = fbody.blocks.len();
        if n == 0 {
            continue;
        }
        let mut in_sets: Vec<HashSet<mir::Local>> = vec![HashSet::new(); n];
        let mut out_sets: Vec<HashSet<mir::Local>> = vec![HashSet::new(); n];
        // Fixed-point forward dataflow over CFG edges via `fbody.successors`.
        loop {
            let mut changed = false;
            for bi in 0..n {
                let mut live = in_sets[bi].clone();
                for stmt in &fbody.blocks[bi].stmts {
                    match &stmt.kind {
                        StatementKind::Bind { local, .. } => {
                            live.insert(*local);
                        }
                        StatementKind::Dead(l) => {
                            live.remove(l);
                        }
                        _ => {}
                    }
                }
                if live != out_sets[bi] {
                    out_sets[bi] = live.clone();
                    changed = true;
                }
                for succ in fbody.successors(BlockId(bi as u32)) {
                    let si = succ.0 as usize;
                    if si < n {
                        let before = in_sets[si].len();
                        in_sets[si].extend(out_sets[bi].iter().copied());
                        if in_sets[si].len() != before {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Check every yield statement & `TerminatorKind::Yield` against exact `live` borrow set.
        for bi in 0..n {
            let mut live = in_sets[bi].clone();
            for stmt in &fbody.blocks[bi].stmts {
                match &stmt.kind {
                    StatementKind::Bind { local, .. } => {
                        live.insert(*local);
                    }
                    StatementKind::Dead(l) => {
                        live.remove(l);
                    }
                    StatementKind::Assign(_, Rvalue::Call(c))
                    | StatementKind::Eval(Rvalue::Call(c)) => {
                        if let Callee::Fn { func: callee, .. } = c.callee {
                            if is_yield_helper(p, callee) && !live.is_empty() {
                                diags.push(
                                    Diagnostic::new(
                                        codes::E0600,
                                        c.span,
                                        format!(
                                            "`fiber fn {}` holds a local `SCRATCH` borrow live across `{}`",
                                            def.name,
                                            p.func(callee).name
                                        ),
                                    )
                                    .with_note(
                                        "end local borrows before suspending or store a `SimRef<T>` offset in `SIM`",
                                    ),
                                );
                                return;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if matches!(fbody.blocks[bi].term.kind, TerminatorKind::Yield { .. }) && !live.is_empty() {
                diags.push(
                    Diagnostic::new(
                        codes::E0600,
                        fbody.blocks[bi].term.span,
                        format!("`fiber fn {}` holds a local `SCRATCH` borrow live across `yield`", def.name),
                    )
                    .with_note(
                        "end local borrows before suspending or store a `SimRef<T>` offset in `SIM`",
                    ),
                );
                return;
            }
        }
    }
}

fn detect_fiber_cycle_from_root(
    p: &Program,
    root: FnId,
    u: FnId,
    graph: &HashMap<FnId, Vec<(FnId, Span)>>,
    visited: &mut HashSet<FnId>,
    stack: &mut Vec<(FnId, Span)>,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(edges) = graph.get(&u) {
        for &(v, span) in edges {
            if v == root {
                diags.push(
                    Diagnostic::new(
                        codes::E0600,
                        span,
                        format!(
                            "cyclic `fiber fn` call reaching `{}` from `{}`",
                            p.func(root).name,
                            p.func(u).name
                        ),
                    )
                    .with_note(
                        "fibers lower pre-SROA into fixed-size `Sim<FiberFrame>` structs and must be acyclic (including through helper functions)",
                    ),
                );
                return;
            }
            if visited.insert(v) {
                stack.push((v, span));
                detect_fiber_cycle_from_root(p, root, v, graph, visited, stack, diags);
                stack.pop();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{check_program, test_units};
    use wrela_diag::has_errors;

    #[test]
    fn fiber_fn_accepts_sim_ref_and_rejects_scratch_borrow_across_yield_and_cycles() {
        let mut d_ok = Vec::new();
        let _ = check_program(
            test_units(
                "use std::deck::{SimRef, yield_ticks}\n\
                 pub fiber fn patrol(target: SimRef<u32>) -> u32 {\n\
                     let _ = yield_ticks(4)\n\
                     target.byte_offset\n\
                 }\n",
            ),
            &mut d_ok,
        );
        assert!(!has_errors(&d_ok), "expected valid fiber fn with SimRef, got: {d_ok:#?}");

        let mut d_mut = Vec::new();
        let _ = check_program(
            test_units(
                "use std::deck::yield_ticks\n\
                 pub fiber fn bad_borrow(acc: mut u32) -> u32 {\n\
                     let _ = yield_ticks(2)\n\
                     acc = acc + 1\n\
                     acc\n\
                 }\n",
            ),
            &mut d_mut,
        );
        assert!(has_errors(&d_mut), "expected error for mut SCRATCH borrow across yield_ticks");

        let mut d_cyc = Vec::new();
        let _ = check_program(
            test_units(
                "pub fiber fn a(n: u32) -> u32 { if n == 0 { 0 } else { b(n - 1) } }\n\
                 pub fiber fn b(n: u32) -> u32 { a(n) }\n",
            ),
            &mut d_cyc,
        );
        assert!(has_errors(&d_cyc), "expected error for cyclic fiber fn graph");

        let mut d_ind = Vec::new();
        let _ = check_program(
            test_units(
                "fn helper(n: u32) -> u32 { fa(n) }\n\
                 pub fiber fn fa(n: u32) -> u32 { if n == 0 { 0 } else { helper(n - 1) } }\n",
            ),
            &mut d_ind,
        );
        assert!(has_errors(&d_ind), "expected error for indirect fiber -> fn -> fiber cycle");
    }
}
