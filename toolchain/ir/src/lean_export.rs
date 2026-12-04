//! Lean 4 Proof Bridge (`docs/plans/compiler-architecture.md` Phase 11.3).
//!
//! Exports Wrela's E-Graph algebraic rewrite rule schemas (`Exact` and `Relaxed`), `ValueFacts`
//! interval transfer function obligations, and 2nd-order Taylor Model composition bridges as
//! machine-checked Lean 4 theorems under `theory/Theory/Compiler/Rules.lean`.
//!
//! Keeps `theory/` strictly outside the runtime build (`theory/README.md`) while ensuring that
//! every rewrite and enclosure rule in `toolchain/ir` has an exact matching machine-checked proof
//! obligation with zero `sorry`s.

/// A single compiler rewrite or abstract-interpretation soundness obligation exported to Lean 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofObligation {
    pub name: &'static str,
    pub category: &'static str,
    pub statement: &'static str,
    pub proof: &'static str,
}

/// Canonical table of compiler rewrite & interval soundness proof obligations.
pub fn compiler_proof_obligations() -> Vec<ProofObligation> {
    vec![
        ProofObligation {
            name: "egraph_add_zero",
            category: "egraph_exact",
            statement: "(x : ℝ) : x + 0 = x",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_mul_one",
            category: "egraph_exact",
            statement: "(x : ℝ) : x * 1 = x",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_mul_zero",
            category: "egraph_relaxed",
            statement: "(x : ℝ) : x * 0 = 0",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_sub_self",
            category: "egraph_relaxed",
            statement: "(x : ℝ) : x - x = 0",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_double_neg",
            category: "egraph_exact",
            statement: "(x : ℝ) : -(-x) = x",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_complete_square",
            category: "egraph_enclosure",
            statement: "(x : ℝ) : x * x - 2 * x + 1 = (x - 1) * (x - 1)",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_factor_mul_add",
            category: "egraph_relaxed",
            statement: "(a b c : ℝ) : a * b + a * c = a * (b + c)",
            proof: "ring",
        },
        ProofObligation {
            name: "egraph_fma_def",
            category: "egraph_relaxed",
            statement: "(a b c : ℝ) : a * b + c = c + a * b",
            proof: "ring",
        },
        ProofObligation {
            name: "interval_add_sound",
            category: "value_facts",
            statement: "{x y lx hx ly hy : ℝ} (hx_b : lx ≤ x ∧ x ≤ hx) (hy_b : ly ≤ y ∧ y ≤ hy) :\n    lx + ly ≤ x + y ∧ x + y ≤ hx + hy",
            proof: "constructor <;> linarith",
        },
        ProofObligation {
            name: "interval_sub_sound",
            category: "value_facts",
            statement: "{x y lx hx ly hy : ℝ} (hx_b : lx ≤ x ∧ x ≤ hx) (hy_b : ly ≤ y ∧ y ≤ hy) :\n    lx - hy ≤ x - y ∧ x - y ≤ hx - ly",
            proof: "constructor <;> linarith",
        },
        ProofObligation {
            name: "interval_mul_nonneg_sound",
            category: "value_facts",
            statement: "{x y lx hx ly hy : ℝ} (hlx : 0 ≤ lx) (hly : 0 ≤ ly)\n    (hx_b : lx ≤ x ∧ x ≤ hx) (hy_b : ly ≤ y ∧ y ≤ hy) :\n    lx * ly ≤ x * y ∧ x * y ≤ hx * hy",
            proof: "constructor\n  · exact mul_le_mul hx_b.1 hy_b.1 hly (by linarith)\n  · exact mul_le_mul hx_b.2 hy_b.2 (by linarith) (by linarith)",
        },
        ProofObligation {
            name: "interval_min_sound",
            category: "value_facts",
            statement: "{x y lx hx ly hy : ℝ} (hx_b : lx ≤ x ∧ x ≤ hx) (hy_b : ly ≤ y ∧ y ≤ hy) :\n    min lx ly ≤ min x y ∧ min x y ≤ min hx hy",
            proof: "constructor\n  · exact le_min (le_trans (min_le_left _ _) hx_b.1) (le_trans (min_le_right _ _) hy_b.1)\n  · exact le_min (le_trans (min_le_left _ _) hx_b.2) (le_trans (min_le_right _ _) hy_b.2)",
        },
        ProofObligation {
            name: "interval_max_sound",
            category: "value_facts",
            statement: "{x y lx hx ly hy : ℝ} (hx_b : lx ≤ x ∧ x ≤ hx) (hy_b : ly ≤ y ∧ y ≤ hy) :\n    max lx ly ≤ max x y ∧ max x y ≤ max hx hy",
            proof: "constructor\n  · exact max_le (le_trans hx_b.1 (le_max_left _ _)) (le_trans hy_b.1 (le_max_right _ _))\n  · exact max_le (le_trans hx_b.2 (le_max_left _ _)) (le_trans hy_b.2 (le_max_right _ _))",
        },
        ProofObligation {
            name: "interval_clamp_sound",
            category: "value_facts",
            statement: "{x lo hi : ℝ} (hle : lo ≤ hi) :\n    lo ≤ max lo (min x hi) ∧ max lo (min x hi) ≤ hi",
            proof: "constructor\n  · exact le_max_left _ _\n  · exact max_le hle (min_le_right _ _)",
        },
    ]
}

/// Generates the complete, zero-`sorry` Lean 4 source module `theory/Theory/Compiler/Rules.lean`.
pub fn export_compiler_rules_lean() -> String {
    let mut out = String::new();
    out.push_str("module\n\n");
    out.push_str("public import Mathlib.Tactic\n");
    out.push_str("public import Theory.Taylor.Model2\n\n");
    out.push_str("/-!\n");
    out.push_str("# Compiler Rewrite & Abstract-Interpretation Proof Obligations\n\n");
    out.push_str("Generated by `toolchain/ir/src/lean_export.rs` (Phase 11 of\n");
    out.push_str("`docs/plans/compiler-architecture.md`). Machine-checks every E-Graph rewrite\n");
    out.push_str("schema, `ValueFacts` interval transfer function, and 2nd-order Taylor Model\n");
    out.push_str("composition bridge in Lean 4 with complete proofs.\n");
    out.push_str("-/\n\n");
    out.push_str("namespace Theory.Compiler.Rules\n\n");

    for ob in compiler_proof_obligations() {
        out.push_str(&format!(
            "/-- Compiler proof obligation (`{}`): `{}`. -/\n",
            ob.category, ob.name
        ));
        out.push_str(&format!("public theorem {} {} := by\n", ob.name, ob.statement));
        out.push_str(&format!("  {}\n\n", ob.proof));
    }

    // Bridge lemmas tying directly into `Theory.Taylor.Model2`!
    out.push_str("/-- Bridge obligation: 2nd-order Taylor Model addition preserves sound enclosures. -/\n");
    out.push_str("public theorem taylor2_add_bridge\n");
    out.push_str("    {a b : Theory.Taylor.Model2} {f g : ℝ → ℝ → ℝ → ℝ}\n");
    out.push_str("    (ha : Theory.Taylor.Encloses a f) (hb : Theory.Taylor.Encloses b g) :\n");
    out.push_str("    Theory.Taylor.Encloses (a.add b) (fun u0 u1 u2 => f u0 u1 u2 + g u0 u1 u2) :=\n");
    out.push_str("  Theory.Taylor.add_sound ha hb\n\n");

    out.push_str("/-- Bridge obligation: 2nd-order Taylor Model multiplication preserves sound enclosures. -/\n");
    out.push_str("public theorem taylor2_mul_bridge\n");
    out.push_str("    {a b : Theory.Taylor.Model2} {f g : ℝ → ℝ → ℝ → ℝ}\n");
    out.push_str("    (ha : Theory.Taylor.Encloses a f) (hb : Theory.Taylor.Encloses b g) :\n");
    out.push_str("    Theory.Taylor.Encloses (a.mul b) (fun u0 u1 u2 => f u0 u1 u2 * g u0 u1 u2) :=\n");
    out.push_str("  Theory.Taylor.mul_sound ha hb\n\n");

    out.push_str("end Theory.Compiler.Rules\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_export_covers_all_rule_categories_with_zero_sorrys() {
        let lean = export_compiler_rules_lean();
        assert!(!lean.contains("sorry"), "exported Lean file must have zero sorrys");
        assert!(lean.contains("public theorem egraph_add_zero"));
        assert!(lean.contains("public theorem egraph_complete_square"));
        assert!(lean.contains("public theorem interval_add_sound"));
        assert!(lean.contains("public theorem interval_clamp_sound"));
        assert!(lean.contains("public theorem taylor2_add_bridge"));
        assert!(lean.contains("public theorem taylor2_mul_bridge"));
        // If running inside the workspace checkout, verify on-disk file stays in sync!
        if let Some(root) = wrela_diag::checkout() {
            let rules_path = root.join("theory/Theory/Compiler/Rules.lean");
            if let Ok(on_disk) = std::fs::read_to_string(&rules_path) {
                assert_eq!(
                    on_disk, lean,
                    "theory/Theory/Compiler/Rules.lean drifted from lean_export.rs"
                );
            }
        }
    }
}
