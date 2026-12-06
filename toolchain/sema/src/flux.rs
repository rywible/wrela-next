//! Pure Wrela `FLUX` Semantic Checks (`docs/plans/tape-native-architecture.md` §5.3 & Stage 2).
//!
//! Validates:
//! 1. `field fn`: 100% pure, stateless, allocation-free, IO-free, non-recursive, 7-algebra liftable
//!    (`Flux<In, Out>`). Rejects `mut` parameters and impure effects.
//! 2. `kernel flux fn`: restricted strictly to `lib/engine/` (and `std::`), rejected in `game/`
//!    and `lib/kit/`, allocation/IO/nondet/recursion-free.

use crate::defs::{Mode, PackageKind};
use crate::effects::{BodyId, Direct, Effect};
use crate::mir::{Body, Callee, Rvalue, StatementKind};
use crate::program::Program;
use crate::ty::FnId;
use std::collections::{BTreeMap, HashMap};
use wrela_diag::{Diagnostic, Span, codes};
use wrela_syntax::ast::FnKind;

/// Runs Pure Wrela `FLUX` semantic validation (`field fn` and `kernel flux fn`) over `p`,
/// including transitive call-graph effect propagation across helper functions and closures.
pub fn check(p: &Program, mir: &BTreeMap<FnId, Body>, direct: &Direct) -> Vec<Diagnostic> {
    // Build direct call graph `caller -> [(callee, call_span)]` across all lowered MIR bodies.
    let mut call_graph: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();
    for (&f, body) in mir {
        let mut edges = Vec::new();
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
                        }
                    }
                }
            }
        }
        call_graph.insert(f, edges);
    }

    let mut diags = Vec::new();
    for i in 0..p.fns.len() {
        let f = FnId(i as u32);
        let def = p.func(f);
        match def.fn_kind {
            FnKind::Field => {
                for param in &def.params {
                    if param.mode == Mode::Mut {
                        diags.push(
                            Diagnostic::new(
                                codes::E0600,
                                param.span,
                                format!(
                                    "`field fn {}` cannot take a `mut` parameter `{}`",
                                    def.name, param.name
                                ),
                            )
                            .with_note(
                                "`field fn` must be 100% pure, stateless, and 7-algebra liftable into `FLUX`",
                            ),
                        );
                    }
                }
                check_forbidden_effects(
                    p,
                    def.name.as_str(),
                    "field fn",
                    f,
                    mir,
                    &call_graph,
                    direct,
                    &[
                        Effect::Alloc,
                        Effect::Io,
                        Effect::Nondet,
                        Effect::Host,
                        Effect::Recursion,
                        Effect::Panic,
                    ],
                    &mut diags,
                );
            }
            FnKind::KernelFlux => {
                let pkg = p.package_of(def.module);
                let mod_path = &p.module(def.module).path;
                let allowed_layer = pkg.kind == PackageKind::Std
                    || pkg.name == "engine"
                    || pkg.name.starts_with("lib/engine")
                    || mod_path.first().is_some_and(|s| s == "engine" || s == "std");
                if !allowed_layer {
                    diags.push(
                        Diagnostic::new(
                            codes::E0600,
                            def.sig_span,
                            format!(
                                "`kernel flux fn {}` is restricted to `lib/engine/` and `std` (found in package `{}`)",
                                def.name, pkg.name
                            ),
                        )
                        .with_note(
                            "game and kit assets must author pure `field fn` surfaces and fields; `kernel flux fn` belongs strictly in `lib/engine/`",
                        ),
                    );
                }
                check_forbidden_effects(
                    p,
                    def.name.as_str(),
                    "kernel flux fn",
                    f,
                    mir,
                    &call_graph,
                    direct,
                    &[
                        Effect::Alloc,
                        Effect::Io,
                        Effect::Nondet,
                        Effect::Host,
                        Effect::Recursion,
                    ],
                    &mut diags,
                );
            }
            FnKind::Normal | FnKind::Fiber => {}
        }
    }
    diags
}

#[allow(clippy::too_many_arguments)]
fn check_forbidden_effects(
    p: &Program,
    fn_name: &str,
    kind_label: &str,
    root: FnId,
    mir: &BTreeMap<FnId, Body>,
    call_graph: &HashMap<FnId, Vec<(FnId, Span)>>,
    direct: &Direct,
    forbidden: &[Effect],
    diags: &mut Vec<Diagnostic>,
) {
    // DFS with 3-color cycle detection (`0=unvisited, 1=on-stack, 2=done`) so ANY cycle reachable
    // from a `field fn` or `kernel flux fn` (including `field fn -> helper -> helper`) is caught.
    let mut color: HashMap<FnId, u8> = HashMap::new();
    let mut reported: BTreeMap<Effect, bool> = BTreeMap::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        p: &Program,
        fn_name: &str,
        kind_label: &str,
        root: FnId,
        cur: FnId,
        via_span: Option<Span>,
        mir: &BTreeMap<FnId, Body>,
        call_graph: &HashMap<FnId, Vec<(FnId, Span)>>,
        direct: &Direct,
        forbidden: &[Effect],
        color: &mut HashMap<FnId, u8>,
        reported: &mut BTreeMap<Effect, bool>,
        diags: &mut Vec<Diagnostic>,
    ) {
        color.insert(cur, 1);
        let num_closures = mir.get(&cur).map(|b| b.fns.len().saturating_sub(1)).unwrap_or(0);
        let mut body_ids = Vec::with_capacity(1 + num_closures);
        body_ids.push(BodyId { func: cur, closure: None });
        for ci in 0..num_closures {
            body_ids.push(BodyId { func: cur, closure: Some(crate::ty::ClosureId(ci as u32)) });
        }
        for bid in body_ids {
            if let Some(fx) = direct.get(&bid) {
                for &(eff, span, ref detail) in fx {
                    if forbidden.contains(&eff) && reported.insert(eff, true).is_none() {
                        let diag_span = via_span.unwrap_or(span);
                        let origin = if cur == root {
                            detail.clone()
                        } else {
                            format!("via `{}`: {detail}", p.func(cur).name)
                        };
                        diags.push(
                            Diagnostic::new(
                                codes::E0600,
                                diag_span,
                                format!(
                                    "`{kind_label} {fn_name}` {} ({origin}), which is forbidden in `FLUX`",
                                    eff.verb()
                                ),
                            )
                            .with_note("`FLUX` streams are statically bounded-WCET, NaN-free, and pure"),
                        );
                    }
                }
            }
        }
        if let Some(edges) = call_graph.get(&cur) {
            for &(callee, cspan) in edges {
                let c = color.get(&callee).copied().unwrap_or(0);
                if c == 1
                    && forbidden.contains(&Effect::Recursion)
                    && reported.insert(Effect::Recursion, true).is_none()
                {
                    diags.push(
                        Diagnostic::new(
                            codes::E0600,
                            via_span.unwrap_or(cspan),
                            format!(
                                "`{kind_label} {fn_name}` reaches recursive call to `{}`, which is forbidden in `FLUX`",
                                p.func(callee).name
                            ),
                        )
                        .with_note("`FLUX` streams are statically bounded-WCET, NaN-free, and pure"),
                    );
                } else if c == 0 {
                    dfs(
                        p,
                        fn_name,
                        kind_label,
                        root,
                        callee,
                        via_span.or(Some(cspan)),
                        mir,
                        call_graph,
                        direct,
                        forbidden,
                        color,
                        reported,
                        diags,
                    );
                }
            }
        }
        color.insert(cur, 2);
    }

    dfs(p, fn_name, kind_label, root, root, None, mir, call_graph, direct, forbidden, &mut color, &mut reported, diags);
}

#[cfg(test)]
mod tests {
    use crate::{check_packages, collect::PackageInfo, test_units};
    use wrela_diag::has_errors;

    #[test]
    fn field_fn_allows_pure_math_and_rejects_mut_param() {
        let mut d_ok = Vec::new();
        let _ = crate::check_program(
            test_units(
                "use std::flux::{Fixed32, Motor, ChebAff, FluxHandle}\n\
                 @exact\n\
                 pub field fn dist(p: vec3) -> f32 {\n\
                     let m = Motor::identity()\n\
                     let q = m.inverse_point(p)\n\
                     sqrt(q.x * q.x + q.y * q.y + q.z * q.z) - 1.0\n\
                 }\n",
            ),
            &mut d_ok,
        );
        assert!(!has_errors(&d_ok), "expected clean field fn, got: {d_ok:#?}");

        let mut d_bad = Vec::new();
        let _ = crate::check_program(
            test_units("pub field fn bad(x: mut f32) -> f32 { x = x + 1.0\n x }\n"),
            &mut d_bad,
        );
        assert!(has_errors(&d_bad), "expected error on mut param in field fn");
    }

    #[test]
    fn kernel_flux_fn_rejected_in_game_and_allowed_in_engine() {
        let src = "pub kernel flux fn tile_pass(x: f32) -> f32 { x }\n";
        let pkgs_game = vec![
            PackageInfo {
                name: "std".into(),
                kind: crate::defs::PackageKind::Std,
                deps: Default::default(),
                unsafe_ok: true,
                lifted: false,
            },
            PackageInfo {
                name: "game".into(),
                kind: crate::defs::PackageKind::Program,
                deps: Default::default(),
                unsafe_ok: false,
                lifted: false,
            },
        ];
        let mut d_game = Vec::new();
        let _ = check_packages(test_units(src), &pkgs_game, &mut d_game);
        assert!(has_errors(&d_game), "expected kernel flux fn rejected in game/");

        let pkgs_eng = vec![
            PackageInfo {
                name: "std".into(),
                kind: crate::defs::PackageKind::Std,
                deps: Default::default(),
                unsafe_ok: true,
                lifted: false,
            },
            PackageInfo {
                name: "engine".into(),
                kind: crate::defs::PackageKind::Program,
                deps: Default::default(),
                unsafe_ok: false,
                lifted: false,
            },
        ];
        let mut d_eng = Vec::new();
        let _ = check_packages(test_units(src), &pkgs_eng, &mut d_eng);
        assert!(!has_errors(&d_eng), "expected kernel flux fn allowed in engine/: {d_eng:#?}");
    }

    #[test]
    fn field_fn_rejects_transitive_impure_helper() {
        let mut d = Vec::new();
        let _ = crate::check_program(
            test_units(
                "fn impure_helper(n: i32) -> i32 { if n <= 0 { 0 } else { impure_helper(n - 1) } }\n\
                 pub field fn bad_trans(x: f32) -> f32 {\n\
                     let _ = impure_helper(3)\n\
                     x\n\
                 }\n",
            ),
            &mut d,
        );
        assert!(has_errors(&d), "expected transitive recursion/effect error in field fn");
    }
}
