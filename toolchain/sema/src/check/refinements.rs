//! Erased Zero-Cost Refinement Types (`docs/plans/compiler-frontier.md` §18).
//!
//! Lifts mathematical properties proven by `ValueFacts` and `proofs.rs` (`Eikonal`, `Convex`,
//! `UnitNorm`, `Finite`, `InRange<lo, hi>`) into erased compile-time refinement predicates
//! propagated across function & package boundaries, eliminating redundant runtime `normalize`,
//! `clamp`, and `isnan` checks with zero runtime overhead.

/// Erased mathematical refinement predicate carried on scalar/vector types across module
/// boundaries during semantic analysis and lowered away before codegen.
#[derive(Clone, Debug, PartialEq)]
pub enum Refinement {
    /// No refinement known (`Top`).
    Any,
    /// Value is proven finite (never `NaN` or `±Inf`) — erases runtime `isnan` / `isinf` checks.
    Finite,
    /// Unit vector `||v|| == 1` — erases redundant `normalize(v)` calls.
    UnitNorm,
    /// Scalar bounded inside closed interval `[lo, hi]` — erases redundant `clamp(x, a, b)` when
    /// `[lo, hi] ⊆ [a, b]`.
    InRange { lo: f64, hi: f64 },
    /// Signed distance field with exact unit gradient `||grad f|| == 1` (`Eikonal`).
    Eikonal,
    /// Convex distance field (`f((1-t)x + ty) <= (1-t)f(x) + t*f(y)`) — enables tangent-plane skip.
    Convex,
    /// Conjunction of multiple refinements.
    And(Vec<Refinement>),
}

impl Refinement {
    /// Returns `true` when this refinement proves the value is always finite (erasing `isnan`).
    pub fn implies_finite(&self) -> bool {
        match self {
            Refinement::Finite | Refinement::UnitNorm | Refinement::Eikonal | Refinement::Convex => {
                true
            }
            Refinement::InRange { lo, hi } => lo.is_finite() && hi.is_finite() && lo <= hi,
            Refinement::And(xs) => xs.iter().any(|r| r.implies_finite()),
            Refinement::Any => false,
        }
    }

    /// Returns `true` when this refinement proves `||v|| == 1` (erasing redundant `normalize`).
    pub fn implies_unit_norm(&self) -> bool {
        match self {
            Refinement::UnitNorm => true,
            Refinement::And(xs) => xs.iter().any(|r| r.implies_unit_norm()),
            _ => false,
        }
    }

    /// Returns `true` when this refinement proves `x ∈ [a, b]` (erasing redundant `clamp(x, a, b)`).
    pub fn implies_in_range(&self, a: f64, b: f64) -> bool {
        match self {
            Refinement::InRange { lo, hi } => *lo >= a && *hi <= b,
            Refinement::UnitNorm => a <= -1.0 && b >= 1.0,
            Refinement::And(xs) => xs.iter().any(|r| r.implies_in_range(a, b)),
            _ => false,
        }
    }

    /// Subtyping check (`self <: target`): can a value refined by `self` satisfy a parameter
    /// expecting `target` across a function or package boundary?
    pub fn satisfies(&self, target: &Refinement) -> bool {
        match target {
            Refinement::Any => true,
            Refinement::Finite => self.implies_finite(),
            Refinement::UnitNorm => self.implies_unit_norm(),
            Refinement::InRange { lo, hi } => self.implies_in_range(*lo, *hi),
            Refinement::Eikonal => match self {
                Refinement::Eikonal => true,
                Refinement::And(xs) => xs.iter().any(|r| r.satisfies(target)),
                _ => false,
            },
            Refinement::Convex => match self {
                Refinement::Convex => true,
                Refinement::And(xs) => xs.iter().any(|r| r.satisfies(target)),
                _ => false,
            },
            Refinement::And(req) => req.iter().all(|r| self.satisfies(r)),
        }
    }

    /// Least upper bound (join) across control-flow branches.
    pub fn join(&self, other: &Refinement) -> Refinement {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Refinement::InRange { lo: l1, hi: h1 }, Refinement::InRange { lo: l2, hi: h2 }) => {
                Refinement::InRange { lo: l1.min(*l2), hi: h1.max(*h2) }
            }
            _ if self.implies_finite() && other.implies_finite() => Refinement::Finite,
            _ => Refinement::Any,
        }
    }
}

/// Summary of redundant runtime checks proven erasable by cross-function refinement propagation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefinementEliminationStats {
    pub erased_normalizes: u32,
    pub erased_clamps: u32,
    pub erased_isnan_checks: u32,
}

/// Decides which runtime guard operations can be erased cleanly for a value carrying `refinement`.
pub fn check_erasable_guards(
    refinement: &Refinement,
    has_normalize: bool,
    clamp_bounds: Option<(f64, f64)>,
    has_isnan: bool,
) -> RefinementEliminationStats {
    let mut stats = RefinementEliminationStats::default();
    if has_normalize && refinement.implies_unit_norm() {
        stats.erased_normalizes += 1;
    }
    if let Some((a, b)) = clamp_bounds
        && refinement.implies_in_range(a, b)
    {
        stats.erased_clamps += 1;
    }
    if has_isnan && refinement.implies_finite() {
        stats.erased_isnan_checks += 1;
    }
    stats
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refinement_propagation_erases_redundant_normalize_clamp_and_isnan() {
        let unit_normal = Refinement::UnitNorm;
        assert!(unit_normal.satisfies(&Refinement::Finite));
        assert!(unit_normal.satisfies(&Refinement::InRange { lo: -1.0, hi: 1.0 }));
        let s = check_erasable_guards(&unit_normal, true, Some((-1.0, 1.0)), true);
        assert_eq!(s.erased_normalizes, 1);
        assert_eq!(s.erased_clamps, 1);
        assert_eq!(s.erased_isnan_checks, 1);

        let eikonal_convex = Refinement::And(vec![Refinement::Eikonal, Refinement::Convex]);
        assert!(eikonal_convex.satisfies(&Refinement::Eikonal));
        assert!(eikonal_convex.satisfies(&Refinement::Convex));
        assert!(eikonal_convex.satisfies(&Refinement::Finite));

        let joined = Refinement::InRange { lo: 0.1, hi: 0.5 }
            .join(&Refinement::InRange { lo: 0.2, hi: 0.9 });
        assert_eq!(joined, Refinement::InRange { lo: 0.1, hi: 0.9 });
        assert!(joined.implies_in_range(0.0, 1.0));
        assert!(!joined.implies_in_range(0.2, 0.8));
    }
}
