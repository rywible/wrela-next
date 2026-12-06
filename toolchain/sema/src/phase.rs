//! Pure Wrela `PHASE` & `fiber fn` Semantic Checks (`docs/plans/tape-native-architecture.md` §5.3 & Stage 2).
//!
//! Validates:
//! 1. `fiber fn` rejects cyclic `fiber fn` call graphs so every fiber lowers pre-SROA to a fixed-size
//!    `Sim<FiberFrame>` struct + `BR_TABLE` step function with zero heap frames.
//! 2. `fiber fn` rejects `SCRATCH` borrows (`Mode::Borrow` / `Mode::Mut` non-`Copy` parameters or
//!    local projection bindings) held live across `yield_ticks` / `yield_event` / `yield`, guiding
//!    authors to offset-based `SimRef<T>`.

use crate::defs::{Lang, Mode};
use crate::mir::{self, Body, Callee, Rvalue, StatementKind, TerminatorKind};
use crate::program::Program;
use crate::traits;
use crate::ty::FnId;
use std::collections::{BTreeMap, HashMap, HashSet};
use wrela_diag::{Diagnostic, Span, codes};
use wrela_syntax::ast::FnKind;

/// Runs `PHASE` and `fiber fn` checks over `p` and `mir`.
pub fn check(p: &Program, mir: &BTreeMap<FnId, Body>) -> Vec<Diagnostic> {
    let mut diags = Vec::new();

    // 1. Build fiber -> fiber call graph and reject cycles.
    let mut fiber_calls: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();
    for (&f, body) in mir {
        let def = p.func(f);
        if def.fn_kind != FnKind::Fiber {
            continue;
        }
        let mut edges = Vec::new();
        let mut has_yield = false;
        let mut yield_spans = Vec::new();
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
                            let cdef = p.func(callee);
                            if cdef.fn_kind == FnKind::Fiber {
                                edges.push((callee, call.span));
                            }
                            if is_yield_helper(&cdef.name) {
                                has_yield = true;
                                yield_spans.push(call.span);
                            }
                        }
                    }
                }
                if let TerminatorKind::Yield { .. } = blk.term.kind {
                    has_yield = true;
                    yield_spans.push(blk.term.span);
                }
            }
        }
        fiber_calls.insert(f, edges);

        // 2. Reject `SCRATCH` borrows (`mut` or non-`Copy` `borrow` params, or local projections)
        //    live across a `yield_ticks` / `yield_event` suspension point.
        if has_yield {
            let _yspan = yield_spans[0];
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

    // DFS cycle detection across `fiber fn` call graph.
    let mut state: HashMap<FnId, u8> = HashMap::new(); // 0=unvisited, 1=visiting, 2=done
    let mut fiber_ids: Vec<FnId> = fiber_calls.keys().copied().collect();
    fiber_ids.sort_by_key(|id| id.0);
    for f in fiber_ids {
        if state.get(&f).copied().unwrap_or(0) == 0 {
            detect_fiber_cycle(p, f, &fiber_calls, &mut state, &mut diags);
        }
    }

    diags
}

fn is_yield_helper(name: &str) -> bool {
    matches!(name, "yield_ticks" | "yield_event")
}

fn is_sim_ref_ty(p: &Program, ty: crate::ty::TyId) -> bool {
    match p.types.kind(ty) {
        crate::ty::TyKind::Adt(adt, _) => p.adt(*adt).name == "SimRef",
        _ => false,
    }
}

fn check_local_borrows_across_yield(
    p: &Program,
    f: FnId,
    body: &Body,
    diags: &mut Vec<Diagnostic>,
) {
    let def = p.func(f);
    let Some(entry_fn) = body.fns.first() else {
        return;
    };
    let mut live_borrows: HashSet<mir::Local> = HashSet::new();
    for blk in &entry_fn.blocks {
        live_borrows.clear();
        for stmt in &blk.stmts {
            match &stmt.kind {
                StatementKind::Bind { local, .. } => {
                    live_borrows.insert(*local);
                }
                StatementKind::Dead(l) => {
                    live_borrows.remove(l);
                }
                StatementKind::Assign(_, Rvalue::Call(c)) | StatementKind::Eval(Rvalue::Call(c)) => {
                    if let Callee::Fn { func: callee, .. } = c.callee {
                        if is_yield_helper(&p.func(callee).name) && !live_borrows.is_empty() {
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
    }
}

fn detect_fiber_cycle(
    p: &Program,
    u: FnId,
    graph: &HashMap<FnId, Vec<(FnId, Span)>>,
    state: &mut HashMap<FnId, u8>,
    diags: &mut Vec<Diagnostic>,
) {
    state.insert(u, 1);
    if let Some(edges) = graph.get(&u) {
        for &(v, span) in edges {
            match state.get(&v).copied().unwrap_or(0) {
                1 => {
                    diags.push(
                        Diagnostic::new(
                            codes::E0600,
                            span,
                            format!(
                                "cyclic `fiber fn` call from `{}` to `{}`",
                                p.func(u).name,
                                p.func(v).name
                            ),
                        )
                        .with_note(
                            "fibers lower pre-SROA into fixed-size `Sim<FiberFrame>` structs and must be acyclic",
                        ),
                    );
                }
                0 => detect_fiber_cycle(p, v, graph, state, diags),
                _ => {}
            }
        }
    }
    state.insert(u, 2);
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
    }
}
