//! Erased 5-Axis Polymorphic Dimensional Inference (language.md §5;
//! `docs/plans/compiler-architecture.md` Phase 10.3; Kennedy, ESOP 1994).
//!
//! Units are erased before lowering (zero runtime cost, zero IR overhead), so physical quantities
//! remain ordinary `f32`/`f64` values at runtime. During type checking, the checker tracks exact
//! 5-axis SI dimensional exponents `[L, M, T, Theta, I]` (length, mass, time, temperature, electric
//! current) across literals, local bindings (`let`/`var`), struct fields, arithmetic (`*`, `/`,
//! `**`, `+`, `-`), and assignments (`+=`, `-=`). Bare dimensionless literals remain polymorphic
//! (`Some(None)`), while any mismatch between physical quantities (`m` vs `s`, `J` vs `W`, `K` vs
//! `Pa`) fails immediately at compile time with `E0305`.

use super::Checker;
use crate::thir::LocalId;
use wrela_diag::{Diagnostic, codes};
use wrela_syntax::ast::{self, AssignOp, BinOp, ExprKind, LitKind};

/// 5-axis SI dimensional exponents: `[L, M, T, Theta, I]`
/// (length `m`, mass `kg`, time `s`, temperature `K`, electric current `A`).
pub(super) type Dim = [i8; 5];

/// Each unit of `std::units` (plus SI thermal/electrical extensions) and its 5-axis dimension.
pub(super) fn unit_dim(unit: &str) -> Option<Dim> {
    Some(match unit {
        "km" | "m" | "cm" | "mm" | "um" => [1, 0, 0, 0, 0],
        "t" | "kg" | "g" | "mg" => [0, 1, 0, 0, 0],
        "h" | "s" | "ms" | "us" => [0, 0, 1, 0, 0],
        "rad" | "deg" => [0, 0, 0, 0, 0],
        "Hz" | "kHz" => [0, 0, -1, 0, 0],
        "K" => [0, 0, 0, 1, 0],
        "A" => [0, 0, 0, 0, 1],
        "C" => [0, 0, 1, 0, 1],
        "V" => [2, 1, -3, 0, -1],
        "Ohm" => [2, 1, -3, 0, -2],
        "T" => [0, 1, -2, 0, -1],
        "N" => [1, 1, -2, 0, 0],
        "J" => [2, 1, -2, 0, 0],
        "W" => [2, 1, -3, 0, 0],
        "Pa" | "kPa" | "MPa" | "GPa" => [-1, 1, -2, 0, 0],
        _ => return None,
    })
}

/// Human-readable physical quantity name for `E0305` diagnostics.
fn name(d: Dim) -> String {
    match d {
        [1, 0, 0, 0, 0] => "a length".into(),
        [0, 1, 0, 0, 0] => "a mass".into(),
        [0, 0, 1, 0, 0] => "a time".into(),
        [0, 0, 0, 1, 0] => "a temperature".into(),
        [0, 0, 0, 0, 1] => "an electric current".into(),
        [0, 0, 0, 0, 0] => "an angle or a ratio".into(),
        [0, 0, -1, 0, 0] => "a frequency".into(),
        [1, 0, -1, 0, 0] => "a speed".into(),
        [1, 0, -2, 0, 0] => "an acceleration".into(),
        [2, 0, 0, 0, 0] => "an area".into(),
        [3, 0, 0, 0, 0] => "a volume".into(),
        [-3, 1, 0, 0, 0] => "a density".into(),
        [1, 1, -2, 0, 0] => "a force".into(),
        [2, 1, -2, 0, 0] => "an energy".into(),
        [2, 1, -3, 0, 0] => "a power".into(),
        [-1, 1, -2, 0, 0] => "a pressure".into(),
        [0, 0, 1, 0, 1] => "an electric charge".into(),
        [2, 1, -3, 0, -1] => "a voltage".into(),
        [2, 1, -3, 0, -2] => "an electrical resistance".into(),
        [0, 1, -2, 0, -1] => "a magnetic flux density".into(),
        [l, m, t, th, i] => {
            let part = |s: &str, e: i8| match e {
                0 => String::new(),
                1 => s.to_string(),
                e => format!("{s}^{e}"),
            };
            let parts: Vec<String> =
                [part("m", l), part("kg", m), part("s", t), part("K", th), part("A", i)]
                    .into_iter()
                    .filter(|p| !p.is_empty())
                    .collect();
            format!("a quantity in {}", parts.join("·"))
        }
    }
}

/// The constant integer shapes accepted as a written exponent.
fn int_exponent(e: &ast::Expr) -> Option<i8> {
    fn value(e: &ast::Expr) -> Option<i128> {
        match &e.kind {
            ExprKind::Paren(x) => value(x),
            ExprKind::Unary(ast::UnOp::Neg, x) => value(x)?.checked_neg(),
            ExprKind::Lit(ast::Lit { kind: LitKind::Int(ast::IntValue::Ok(n)), .. }) => {
                Some(i128::from(*n))
            }
            _ => None,
        }
    }
    let n = value(e)?;
    i8::try_from(n).ok()
}

/// Applies `f` to every axis exponent, returning `None` on `i8` overflow.
fn each(d: Dim, f: impl Fn(i8) -> Option<i8>) -> Option<Dim> {
    Some([f(d[0])?, f(d[1])?, f(d[2])?, f(d[3])?, f(d[4])?])
}

/// The expression as written, for `E0305` messages (including local and field names).
fn written(e: &ast::Expr) -> String {
    match &e.kind {
        ExprKind::Lit(l) => l.text.clone(),
        ExprKind::Path(p) => {
            p.segments.iter().map(|s| s.ident.name.as_str()).collect::<Vec<_>>().join("::")
        }
        ExprKind::Field { base, name } => format!("{}.{}", written(base), name.text()),
        ExprKind::Paren(x) => format!("({})", written(x)),
        ExprKind::Unary(_, x) => format!("-{}", written(x)),
        ExprKind::Binary(op, a, b) => {
            let o = match op {
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Pow => "**",
                BinOp::Add => "+",
                _ => "-",
            };
            if *op == BinOp::Pow || *op == BinOp::Div {
                format!("{}{o}{}", written(a), written(b))
            } else {
                format!("{} {o} {}", written(a), written(b))
            }
        }
        _ => "…".into(),
    }
}

impl Checker<'_> {
    /// Infers the 5-axis dimension of `e` across unit literals, local bindings, struct fields,
    /// conditionals, and arithmetic:
    /// - `Some(Some(d))`: concrete 5-axis dimension `d`
    /// - `Some(None)`: bare dimensionless literal (polymorphic, compatible with any dimension)
    /// - `None`: unconstrained / external quantity
    pub(super) fn expr_dim(&self, e: &ast::Expr) -> Option<Option<Dim>> {
        match &e.kind {
            ExprKind::Lit(l) => match l.kind {
                LitKind::Int(_) | LitKind::Float(_) => Some(None),
                LitKind::Suffixed => {
                    let (_, suffix) = wrela_syntax::lexer::split_suffix(&l.text);
                    unit_dim(suffix).map(Some)
                }
                _ => None,
            },
            ExprKind::Path(p) if p.segments.len() == 1 => {
                let id = self.env.lookup(&p.segments[0].ident.name)?;
                self.local_dims.get(&id).copied().map(Some)
            }
            ExprKind::Field { base, name } => {
                if let ExprKind::Path(p) = &base.kind
                    && p.segments.len() == 1
                    && let Some(id) = self.env.lookup(&p.segments[0].ident.name)
                {
                    return self.field_dims.get(&(id, name.text())).copied().map(Some);
                }
                None
            }
            ExprKind::Paren(x) | ExprKind::Unary(ast::UnOp::Neg, x) => self.expr_dim(x),
            ExprKind::Binary(op @ (BinOp::Mul | BinOp::Div), a, b) => {
                let (x, y) = (self.expr_dim(a)?, self.expr_dim(b)?);
                Some(match (x, y) {
                    (None, None) => None,
                    (Some(d), None) => Some(d),
                    (None, Some(d)) if *op == BinOp::Mul => Some(d),
                    (None, Some(d)) => Some(each(d, |e| e.checked_neg())?),
                    (Some(p), Some(q)) => {
                        let mut out = [0i8; 5];
                        for k in 0..5 {
                            out[k] = if *op == BinOp::Mul {
                                p[k].checked_add(q[k])?
                            } else {
                                p[k].checked_sub(q[k])?
                            };
                        }
                        Some(out)
                    }
                })
            }
            ExprKind::Binary(BinOp::Pow, a, b) => {
                let n = int_exponent(b)?;
                Some(match self.expr_dim(a)? {
                    Some(d) => Some(each(d, |e| e.checked_mul(n))?),
                    None => None,
                })
            }
            ExprKind::Binary(BinOp::Add | BinOp::Sub, a, b) => {
                match (self.expr_dim(a)?, self.expr_dim(b)?) {
                    (Some(p), Some(q)) if p != q => None,
                    (Some(d), _) | (_, Some(d)) => Some(Some(d)),
                    (None, None) => Some(None),
                }
            }
            ExprKind::If { then, else_: Some(else_branch), .. } => {
                let td = match then.stmts.last() {
                    Some(ast::Stmt { kind: ast::StmtKind::Expr(e), .. }) => self.expr_dim(e)?,
                    _ => return None,
                };
                let ed = self.expr_dim(else_branch)?;
                match (td, ed) {
                    (Some(p), Some(q)) if p == q => Some(Some(p)),
                    (Some(d), None) | (None, Some(d)) => Some(Some(d)),
                    (None, None) => Some(None),
                    _ => None,
                }
            }
            ExprKind::Block(b) if b.stmts.len() == 1 => match &b.stmts[0].kind {
                ast::StmtKind::Expr(e) => self.expr_dim(e),
                _ => None,
            },
            _ => None,
        }
    }

    /// Records inferred 5-axis dimensions for a `let` or `var` binding (and any struct fields
    /// initialized directly from dimensioned expressions).
    pub(super) fn record_binding_dims(&mut self, id: LocalId, init: &ast::Expr) {
        if let Some(Some(d)) = self.expr_dim(init) {
            self.local_dims.insert(id, d);
        }
        if let ExprKind::StructLit { fields, .. } = &init.kind {
            for f in fields {
                if let Some(val) = &f.value
                    && let Some(Some(d)) = self.expr_dim(val)
                {
                    self.field_dims.insert((id, f.name.name.clone()), d);
                }
            }
        }
    }

    /// Checks dimensional consistency of assignments (`+=`, `-=`, `=`) and updates mutable local
    /// dimension tracking when reassigned to an unconstrained expression.
    pub(super) fn check_assign_units(
        &mut self,
        target: &ast::Expr,
        op: AssignOp,
        value: &ast::Expr,
    ) {
        match op.binop() {
            Some(BinOp::Add) => self.check_units(BinOp::Add, target, value),
            Some(BinOp::Sub) => self.check_units(BinOp::Sub, target, value),
            None => {
                if let (Some(Some(x)), Some(Some(y))) = (self.expr_dim(target), self.expr_dim(value))
                    && x != y
                {
                    let (ta, tb) = (written(target), written(value));
                    self.err(
                        Diagnostic::new(
                            codes::E0305,
                            target.span.to(value.span),
                            format!(
                                "`{tb}` is {} and `{ta}` is {}: one can't be assigned to the other",
                                name(y),
                                name(x)
                            ),
                        )
                        .with_note("units are constants in SI (§5): both are numbers, but their units say they measure different things")
                        .with_help("check which unit was meant"),
                    );
                } else if self.expr_dim(value).is_none() {
                    // Reassignment from an unconstrained call clears stale dimension state.
                    if let ExprKind::Path(p) = &target.kind
                        && p.segments.len() == 1
                        && let Some(id) = self.env.lookup(&p.segments[0].ident.name)
                    {
                        self.local_dims.remove(&id);
                    }
                }
            }
            _ => {}
        }
    }

    /// E0305 when `a op b` adds, subtracts or compares quantities whose 5-axis units differ.
    pub(super) fn check_units(&mut self, op: BinOp, a: &ast::Expr, b: &ast::Expr) {
        if !matches!(op, BinOp::Add | BinOp::Sub) && !op.is_comparison() {
            return;
        }
        let (Some(Some(x)), Some(Some(y))) = (self.expr_dim(a), self.expr_dim(b)) else { return };
        if x == y {
            return;
        }
        let (ta, tb) = (written(a), written(b));
        let what = match op {
            BinOp::Add => "added to",
            BinOp::Sub => "subtracted from",
            _ => "compared with",
        };
        let (first, second) = if op == BinOp::Sub { (&tb, &ta) } else { (&ta, &tb) };
        let (d1, d2) = if op == BinOp::Sub { (y, x) } else { (x, y) };
        self.err(
            Diagnostic::new(
                codes::E0305,
                a.span.to(b.span),
                format!(
                    "`{first}` is {} and `{second}` is {}: one can't be {what} the other",
                    name(d1),
                    name(d2)
                ),
            )
            .with_note("units are constants in SI (§5): both are numbers, but their units say they measure different things")
            .with_help("check which unit was meant"),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::unit_dim;
    use wrela_diag::codes;
    use wrela_syntax::ast::{ExprKind, ItemKind, LitKind};

    /// Every unit of `std::units` has a dimension in `unit_dim`, and a literal value: the
    /// checker reads a suffix's value from the literal (§5).
    #[test]
    fn every_std_unit_has_a_dimension_and_a_literal_value() {
        let (_, text) =
            crate::STD_SOURCES.iter().find(|(m, _)| *m == "std::units").expect("std::units");
        let parsed = wrela_syntax::parse(wrela_diag::FileId(0), text);
        assert!(parsed.diagnostics.is_empty());
        let mut units = 0;
        for item in &parsed.file.items {
            let ItemKind::Const(c) = &item.kind else { continue };
            let name = &c.name.name;
            assert!(unit_dim(name).is_some(), "`{name}` has no dimension in `unit_dim`");
            assert!(
                matches!(&c.value.kind, ExprKind::Lit(l) if matches!(l.kind, LitKind::Float(_) | LitKind::Int(_))),
                "`{name}`'s value isn't a literal number"
            );
            units += 1;
        }
        assert!(units > 0);
    }

    fn check_snippet(src: &str) -> Vec<wrela_diag::Diagnostic> {
        let mut diags = Vec::new();
        let mut units = Vec::new();
        let mut next_id = 0u32;
        for &(module, text) in crate::STD_SOURCES.iter() {
            let parsed = wrela_syntax::parse(wrela_diag::FileId(next_id), text);
            next_id += 1;
            units.push(crate::SourceUnit {
                path: module.split("::").map(str::to_string).collect(),
                ast: std::sync::Arc::new(parsed.file),
                package: 0,
                syntax_errors: Vec::new(),
                text: std::sync::Arc::from(text),
            });
        }
        let parsed = wrela_syntax::parse(wrela_diag::FileId(next_id), src);
        diags.extend(parsed.diagnostics);
        units.push(crate::SourceUnit {
            path: vec!["main".to_string()],
            ast: std::sync::Arc::new(parsed.file),
            package: 1,
            syntax_errors: Vec::new(),
            text: std::sync::Arc::from(src),
        });
        let _ = crate::check_program(units, &mut diags);
        diags
    }

    #[test]
    fn catches_5axis_unit_mismatches_across_variables_fields_and_thermal_quantities() {
        // Variable mismatch: `let d = 2.0m; let t = 3.0s; d + t` -> E0305
        let src_var = "pub fn f() -> f32 { let d = 2.0m\n let t = 3.0s\n d + t }";
        let diags = check_snippet(src_var);
        assert!(
            diags.iter().any(|d| d.code == codes::E0305),
            "expected E0305 on `d + t`, got {diags:?}"
        );

        // Derived energy vs power through variables: `let e = 10.0N * 2.0m; let p = 5.0W; e + p` -> E0305
        let src_ep = "pub fn f() -> f32 { let e = 10.0N * 2.0m\n let p = 5.0W\n e + p }";
        let diags_ep = check_snippet(src_ep);
        assert!(
            diags_ep.iter().any(|d| d.code == codes::E0305),
            "expected E0305 on energy + power, got {diags_ep:?}"
        );

        // Thermal vs pressure through struct fields: `g.temp + g.press` -> E0305
        let src_field =
            "struct Gas { temp: f32, press: f32 }\npub fn f() -> f32 { let g = Gas { temp: 300.0K, press: 101.0kPa }\n g.temp + g.press }";
        let diags_f = check_snippet(src_field);
        assert!(
            diags_f.iter().any(|d| d.code == codes::E0305),
            "expected E0305 on Gas.temp + Gas.press, got {diags_f:?}"
        );

        // Valid 5-axis physics (speed * time + length, plus polymorphic bare literal): 0 errors!
        let src_ok =
            "pub fn f() -> f32 { let v = 10.0m / 2.0s\n let dt = 3.0s\n let x0 = 5.0m\n v * dt + x0 + 1.0 }";
        let diags_ok = check_snippet(src_ok);
        assert!(
            !wrela_diag::has_errors(&diags_ok),
            "valid 5-axis physics must have 0 errors, got {diags_ok:?}"
        );
    }
}
