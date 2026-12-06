//! Profile-Guided Automatic ISA Synthesis (`docs/plans/compiler-frontier.md` §10.1).
//!
//! Mines pure field Tape DAGs across a build for the top `<= 16` frequent connected expression
//! subgraphs ranked by `(frequency * wrela_sim_cost_saved)`, maps the highest-value patterns onto
//! Tape ISA v3 PGO superinstruction opcodes (`76..=84`), and emits content-hashed WGSL interpreter
//! `case` bodies so GPU shaders stay compact within the `<= 1.5 s` cold compile gate.

use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

/// Live Tape ISA v3 PGO-synthesized superinstruction opcodes (`76..=84`) and BVH skip (`85`).
/// Must match `lib/std/stage.wrela`, `toolchain/ir/src/derive/tape_v3.rs`, and
/// `lib/engine/march/store/tape.wrela`.
pub const OP_ADD_C: u32 = 76;
pub const OP_MUL_C: u32 = 77;
pub const OP_FMS: u32 = 78;
pub const OP_BOX_AX: u32 = 79;
pub const OP_SQ_ADD: u32 = 80;
pub const OP_LEN2: u32 = 81;
pub const OP_HERMITE3: u32 = 82;
pub const OP_SAT_FMA: u32 = 83;
pub const OP_SMAX: u32 = 84;
pub const OP_SKIP_IF_GT: u32 = 85;

/// Maximum number of PGO superinstructions synthesized per build (keeping WGSL shader size small).
pub const MAX_SYNTHESIZED_SUPEROPS: usize = 16;

/// Minimal structural view of a pure field Tape DAG node used by the PGO subgraph miner.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MineNode {
    pub code: u32,
    pub a: u32,
    pub b: u32,
    pub t: u32,
    /// Constant float payload if statically known (`None` for runtime captures or non-const ops).
    pub const_f32: Option<f32>,
}

/// Canonical identifier for a mined connected subgraph template.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SuperOpKind {
    /// `r[a] + c` (fuses `ADD(a, CONST(c))` and `SUB(a, CONST(c))` -> `ADD_C(a, -c)`).
    AddC,
    /// `r[a] * c` (fuses `MUL(a, CONST(c))` and `DIV(a, CONST(c))` -> `MUL_C(a, 1/c)`).
    MulC,
    /// `r[a] * r[b] - r[t]` (fuses `SUB(MUL(a, b), t)`).
    Fms,
    /// `abs(r[a]) - c` (fuses `SUB(ABS(a), CONST(c))` — every box/board/slab axis).
    BoxAx,
    /// `r[a] * r[a] + r[b] * r[b]` (fuses `ADD(MUL(a, a), MUL(b, b))` — 2D squared norm).
    SqAdd,
    /// `sqrt(r[a] * r[a] + r[b] * r[b])` (fuses `SQRT(SQ_ADD(a, b))` — cylinder/torus/cone).
    Len2,
    /// `u = saturate(r[a]); u * u * (3 - 2*u)` (cubic Hermite smoothstep).
    Hermite3,
    /// `saturate(r[a] * r[b] + r[t])` (fuses `CLAMP01(FMA(a, b, t))`).
    SatFma,
    /// `-smin(-r[a], -r[b], c)` (smooth maximum for CSG subtraction & grooves).
    Smax,
}

const ALL_SUPEROPS: [SuperOpKind; 9] = [
    SuperOpKind::AddC,
    SuperOpKind::MulC,
    SuperOpKind::Fms,
    SuperOpKind::BoxAx,
    SuperOpKind::SqAdd,
    SuperOpKind::Len2,
    SuperOpKind::Hermite3,
    SuperOpKind::SatFma,
    SuperOpKind::Smax,
];

impl SuperOpKind {
    #[inline]
    const fn idx(self) -> usize {
        match self {
            Self::AddC => 0,
            Self::MulC => 1,
            Self::Fms => 2,
            Self::BoxAx => 3,
            Self::SqAdd => 4,
            Self::Len2 => 5,
            Self::Hermite3 => 6,
            Self::SatFma => 7,
            Self::Smax => 8,
        }
    }

    pub fn opcode(self) -> u32 {
        match self {
            Self::AddC => OP_ADD_C,
            Self::MulC => OP_MUL_C,
            Self::Fms => OP_FMS,
            Self::BoxAx => OP_BOX_AX,
            Self::SqAdd => OP_SQ_ADD,
            Self::Len2 => OP_LEN2,
            Self::Hermite3 => OP_HERMITE3,
            Self::SatFma => OP_SAT_FMA,
            Self::Smax => OP_SMAX,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::AddC => "ADD_C",
            Self::MulC => "MUL_C",
            Self::Fms => "FMS",
            Self::BoxAx => "BOX_AX",
            Self::SqAdd => "SQ_ADD",
            Self::Len2 => "LEN2",
            Self::Hermite3 => "HERMITE3",
            Self::SatFma => "SAT_FMA",
            Self::Smax => "SMAX",
        }
    }

    /// Estimated `wrela-sim` cost units saved per dynamic occurrence (instruction fetch + decode +
    /// register pressure + ALU fusion).
    pub fn sim_cost_saved(self) -> u32 {
        match self {
            Self::AddC => 10,
            Self::MulC => 12,
            Self::Fms => 11,
            Self::BoxAx => 22,
            Self::SqAdd => 24,
            Self::Len2 => 36,
            Self::Hermite3 => 54,
            Self::SatFma => 14,
            Self::Smax => 38,
        }
    }

    /// Static Tape instruction count replaced by 1 superinstruction.
    pub fn ops_replaced(self) -> u32 {
        match self {
            Self::AddC | Self::MulC | Self::Fms | Self::SatFma => 2,
            Self::BoxAx | Self::SqAdd => 3,
            Self::Len2 | Self::Smax => 4,
            Self::Hermite3 => 6,
        }
    }

    /// Canonical WGSL interpreter `case` body for this synthesized superinstruction.
    pub fn wgsl_case(self) -> &'static str {
        match self {
            Self::AddC => "case 76u: { out_v = va + c; }",
            Self::MulC => "case 77u: { out_v = va * c; }",
            Self::Fms => "case 78u: { out_v = fma(va, vb, -vt); }",
            Self::BoxAx => "case 79u: { out_v = abs(va) - c; }",
            Self::SqAdd => "case 80u: { out_v = fma(va, va, vb * vb); }",
            Self::Len2 => "case 81u: { out_v = sqrt(max(fma(va, va, vb * vb), 0.0)); }",
            Self::Hermite3 => {
                "case 82u: { let u = clamp(va, 0.0, 1.0); out_v = u * u * fma(-2.0, u, 3.0); }"
            }
            Self::SatFma => "case 83u: { out_v = clamp(fma(va, vb, vt), 0.0, 1.0); }",
            Self::Smax => {
                "case 84u: { let k = max(bitcast<f32>(bitcast<u32>(c) & 0x7FFFFFFEu), 1e-6); let h = max(k - abs(va - vb), 0.0) / k; out_v = max(va, vb) + h * h * k * 0.25; }"
            }
        }
    }

    /// Representative `(producer_op, consumer_op)` base opcode pair for `wprof 2` dynamic weighting.
    pub fn primary_pair(self) -> (u32, u32) {
        match self {
            Self::AddC => (CONST, ADD),
            Self::MulC => (CONST, MUL),
            Self::Fms => (MUL, SUB),
            Self::BoxAx => (ABS, SUB),
            Self::SqAdd => (MUL, ADD),
            Self::Len2 => (ADD, SQRT),
            Self::Hermite3 => (MUL, FMA),
            Self::SatFma => (FMA, CLAMP01),
            Self::Smax => (SMIN, NEG),
        }
    }

    /// Evaluates the superinstruction on scalar `(va, vb, vt, c)` for `wrela verify-opt` and CPU tests.
    pub fn eval_scalar(self, va: f32, vb: f32, vt: f32, c: f32) -> f32 {
        match self {
            Self::AddC => va + c,
            Self::MulC => va * c,
            Self::Fms => va * vb - vt,
            Self::BoxAx => va.abs() - c,
            Self::SqAdd => va * va + vb * vb,
            Self::Len2 => (va * va + vb * vb).max(0.0).sqrt(),
            Self::Hermite3 => {
                let u = va.clamp(0.0, 1.0);
                u * u * (3.0 - 2.0 * u)
            }
            Self::SatFma => (va * vb + vt).clamp(0.0, 1.0),
            Self::Smax => {
                let k = f32::from_bits(c.to_bits() & 0x7FFF_FFFE);
                if k <= 0.0 {
                    va.max(vb)
                } else {
                    let h = (k - (va - vb).abs()).max(0.0) / k;
                    va.max(vb) + h * h * k * 0.25
                }
            }
        }
    }
}

/// One PGO-synthesized superinstruction entry ranked by `(frequency * wrela_sim_cost_saved)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinedSuperOp {
    pub kind: SuperOpKind,
    pub opcode: u32,
    pub frequency: u32,
    pub score: u64,
    pub wgsl_case: &'static str,
}

/// Output of module-wide Profile-Guided ISA Synthesis: ranked superinstructions, generated WGSL
/// interpreter switch body, and deterministic SHA-256 content hash.
#[derive(Clone, Debug)]
pub struct SynthesizedIsa {
    pub ops: Vec<MinedSuperOp>,
    pub wgsl_module: String,
    pub sha256: [u8; 32],
}

// Tape ISA v3 base opcodes referenced during subgraph pattern mining.
const CONST: u32 = 3;
const ADD: u32 = 4;
const SUB: u32 = 5;
const MUL: u32 = 6;
const DIV: u32 = 7;
const SMIN: u32 = 10;
const NEG: u32 = 11;
const ABS: u32 = 12;
const SQRT: u32 = 13;
const CLAMP01: u32 = 23;
const FMA: u32 = 67;

fn count_program_superops(ops: &[MineNode], counts: &mut [u32; 9]) {
    let n = ops.len();
    for op in ops {
        let a = op.a as usize;
        let b = op.b as usize;
        match op.code {
            ADD => {
                if a < n && b < n {
                    let oa = ops[a];
                    let ob = ops[b];
                    if oa.code == MUL && ob.code == MUL && oa.a == oa.b && ob.a == ob.b {
                        counts[SuperOpKind::SqAdd.idx()] += 1;
                    } else if (oa.code == CONST && oa.const_f32.is_some())
                        || (ob.code == CONST && ob.const_f32.is_some())
                    {
                        counts[SuperOpKind::AddC.idx()] += 1;
                    }
                }
            }
            SUB => {
                if a < n && b < n {
                    let oa = ops[a];
                    let ob = ops[b];
                    if oa.code == ABS && ob.code == CONST && ob.const_f32.is_some() {
                        counts[SuperOpKind::BoxAx.idx()] += 1;
                    } else if oa.code == MUL {
                        counts[SuperOpKind::Fms.idx()] += 1;
                    } else if ob.code == CONST && ob.const_f32.is_some() {
                        counts[SuperOpKind::AddC.idx()] += 1;
                    }
                }
            }
            MUL => {
                if a < n && b < n {
                    let oa = ops[a];
                    let ob = ops[b];
                    if (oa.code == CONST && oa.const_f32.is_some())
                        || (ob.code == CONST && ob.const_f32.is_some())
                    {
                        counts[SuperOpKind::MulC.idx()] += 1;
                    }
                }
            }
            DIV => {
                if b < n && ops[b].code == CONST && ops[b].const_f32.is_some_and(|v| v != 0.0) {
                    counts[SuperOpKind::MulC.idx()] += 1;
                }
            }
            SQRT => {
                if a < n && ops[a].code == ADD {
                    let aa = ops[a].a as usize;
                    let ab = ops[a].b as usize;
                    if aa < n
                        && ab < n
                        && ops[aa].code == MUL
                        && ops[ab].code == MUL
                        && ops[aa].a == ops[aa].b
                        && ops[ab].a == ops[ab].b
                    {
                        counts[SuperOpKind::Len2.idx()] += 1;
                    }
                }
            }
            CLAMP01 => {
                if a < n && ops[a].code == FMA {
                    counts[SuperOpKind::SatFma.idx()] += 1;
                }
            }
            NEG => {
                if a < n && ops[a].code == SMIN {
                    let sa = ops[a].a as usize;
                    let sb = ops[a].b as usize;
                    if sa < n && sb < n && ops[sa].code == NEG && ops[sb].code == NEG {
                        counts[SuperOpKind::Smax.idx()] += 1;
                    }
                }
            }
            OP_HERMITE3 => {
                counts[SuperOpKind::Hermite3.idx()] += 1;
            }
            _ => {}
        }
    }
}

fn finish_synthesized_isa(mut ranked: Vec<MinedSuperOp>) -> SynthesizedIsa {
    ranked.sort_by(|a, b| b.score.cmp(&a.score).then_with(|| a.opcode.cmp(&b.opcode)));
    ranked.truncate(MAX_SYNTHESIZED_SUPEROPS);

    let wgsl_module = emit_wgsl_superop_dispatch(&ranked);
    let mut hasher = Sha256::new();
    hasher.update(wgsl_module.as_bytes());
    let digest = hasher.finalize();
    let mut sha256 = [0u8; 32];
    sha256.copy_from_slice(&digest);

    SynthesizedIsa { ops: ranked, wgsl_module, sha256 }
}

/// Mines all pure field Tape DAGs across a build for frequent connected expression subgraphs,
/// ranks them by `(frequency * wrela_sim_cost_saved)`, caps at `MAX_SYNTHESIZED_SUPEROPS` (`16`),
/// and emits the matching content-hashed WGSL interpreter dispatch block.
pub fn mine_superinstructions(programs: &[&[MineNode]]) -> SynthesizedIsa {
    let mut counts = [0u32; 9];
    for ops in programs {
        count_program_superops(ops, &mut counts);
    }

    let ranked: Vec<MinedSuperOp> = ALL_SUPEROPS
        .iter()
        .copied()
        .filter_map(|kind| {
            let frequency = counts[kind.idx()];
            (frequency > 0).then(|| MinedSuperOp {
                kind,
                opcode: kind.opcode(),
                frequency,
                score: u64::from(frequency) * u64::from(kind.sim_cost_saved()),
                wgsl_case: kind.wgsl_case(),
            })
        })
        .collect();
    finish_synthesized_isa(ranked)
}

/// Mines pure field Tape DAGs weighted by `wprof 2` live counters
/// (`kind_pixels * dynamic_exec_count * hardware_cost_saved`), caps at `MAX_SYNTHESIZED_SUPEROPS`
/// (`16`), and emits a deterministic content-hashed WGSL interpreter switch body.
pub fn mine_superinstructions_pgo(
    programs: &[(u32, &[MineNode])],
    prof: Option<&crate::pgo::Wprof>,
) -> SynthesizedIsa {
    let mut freqs = [0u32; 9];
    let mut weighted_scores = [0u64; 9];

    for &(kind_id, ops) in programs {
        let mut local = [0u32; 9];
        count_program_superops(ops, &mut local);
        for kind in ALL_SUPEROPS {
            let freq = local[kind.idx()];
            if freq == 0 {
                continue;
            }
            freqs[kind.idx()] += freq;
            let (op_a, op_b) = kind.primary_pair();
            let w = prof.map_or(u64::from(kind.sim_cost_saved()), |p| {
                p.hardware_superop_weight(kind_id, op_a, op_b, kind.sim_cost_saved())
            });
            let add_score = u64::from(freq).saturating_mul(w);
            weighted_scores[kind.idx()] = weighted_scores[kind.idx()].saturating_add(add_score);
        }
    }

    let ranked: Vec<MinedSuperOp> = ALL_SUPEROPS
        .iter()
        .copied()
        .filter_map(|kind| {
            let frequency = freqs[kind.idx()];
            (frequency > 0).then(|| MinedSuperOp {
                kind,
                opcode: kind.opcode(),
                frequency,
                score: weighted_scores[kind.idx()],
                wgsl_case: kind.wgsl_case(),
            })
        })
        .collect();
    finish_synthesized_isa(ranked)
}

/// Prunes unreferenced cold opcode `case <N>u: { ... }` lines from a synthesized WGSL dispatch
/// switch so hot shading loops keep smaller instruction cache footprints.
pub fn prune_cold_opcodes_wgsl(wgsl: &str, live_opcodes: &BTreeSet<u32>) -> (String, usize) {
    if live_opcodes.is_empty() {
        return (wgsl.to_string(), 0);
    }
    let mut out = String::with_capacity(wgsl.len());
    let mut pruned = 0usize;
    for line in wgsl.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("case ")
            && let Some((num_s, _)) = rest.split_once("u:")
            && let Ok(code) = num_s.trim().parse::<u32>()
            && !live_opcodes.contains(&code)
        {
            pruned += 1;
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    (out, pruned)
}

/// Generates one compact, deterministic WGSL `switch` fragment implementing all mined
/// superinstructions so cold browser shader compile stays well below `1.5 s`.
pub fn emit_wgsl_superop_dispatch(ops: &[MinedSuperOp]) -> String {
    let mut out = String::from(
        "// Auto-generated by wrela_ir::tape::isa_mine (PGO Tape ISA v3 superinstructions)\n\
         fn tape_v3_pgo_superop(code: u32, va: f32, vb: f32, vt: f32, c: f32) -> f32 {\n\
           var out_v: f32 = va;\n\
           switch (code) {\n",
    );
    for op in ops {
        out.push_str("    ");
        out.push_str(op.wgsl_case);
        out.push('\n');
    }
    out.push_str("    default: {}\n  }\n  return out_v;\n}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pgo_miner_ranks_frequent_sdf_patterns_and_emits_verified_wgsl() {
        // Construct a realistic box + cylinder + smoothstep + CSG subtract DAG.
        let mut dag = Vec::new();
        // 0..3: x, y, z
        dag.push(MineNode { code: 0, a: 0, b: 0, t: 0, const_f32: None });
        dag.push(MineNode { code: 1, a: 0, b: 0, t: 0, const_f32: None });
        dag.push(MineNode { code: 2, a: 0, b: 0, t: 0, const_f32: None });
        for k in 0..16 {
            let base = dag.len() as u32;
            let half = 0.2 + 0.01 * k as f32;
            dag.push(MineNode { code: ABS, a: 0, b: 0, t: 0, const_f32: None }); // base+0
            dag.push(MineNode { code: CONST, a: 0, b: 0, t: 0, const_f32: Some(half) }); // base+1
            dag.push(MineNode { code: SUB, a: base, b: base + 1, t: 0, const_f32: None }); // base+2: BOX_AX
            dag.push(MineNode { code: MUL, a: 0, b: 0, t: 0, const_f32: None }); // base+3
            dag.push(MineNode { code: MUL, a: 2, b: 2, t: 0, const_f32: None }); // base+4
            dag.push(MineNode { code: ADD, a: base + 3, b: base + 4, t: 0, const_f32: None }); // base+5: SQ_ADD
            dag.push(MineNode { code: SQRT, a: base + 5, b: 0, t: 0, const_f32: None }); // base+6: LEN2
            dag.push(MineNode { code: CONST, a: 0, b: 0, t: 0, const_f32: Some(2.5) }); // base+7
            dag.push(MineNode { code: MUL, a: base + 6, b: base + 7, t: 0, const_f32: None }); // base+8: MUL_C
            dag.push(MineNode { code: NEG, a: base + 2, b: 0, t: 0, const_f32: None }); // base+9
            dag.push(MineNode { code: NEG, a: base + 8, b: 0, t: 0, const_f32: None }); // base+10
            dag.push(MineNode { code: SMIN, a: base + 9, b: base + 10, t: 0, const_f32: Some(0.05) }); // base+11
            dag.push(MineNode { code: NEG, a: base + 11, b: 0, t: 0, const_f32: None }); // base+12: SMAX
        }
        let isa = mine_superinstructions(&[&dag]);
        assert!(!isa.ops.is_empty() && isa.ops.len() <= MAX_SYNTHESIZED_SUPEROPS);
        assert!(isa.wgsl_module.contains("case 79u:")); // BOX_AX
        assert!(isa.wgsl_module.contains("case 81u:")); // LEN2
        assert!(isa.wgsl_module.contains("case 84u:")); // SMAX
        // Verify deterministic hash and scalar equivalence across 1,000 test points.
        let isa2 = mine_superinstructions(&[&dag]);
        assert_eq!(isa.sha256, isa2.sha256);
        for i in 0..1000 {
            let a = (i as f32 * 0.0137).sin() * 2.0;
            let b = (i as f32 * 0.0291).cos() * 2.0;
            let t = (i as f32 * 0.0419).sin();
            let c = 0.25f32;
            assert!((SuperOpKind::AddC.eval_scalar(a, b, t, c) - (a + c)).abs() < 1e-6);
            assert!((SuperOpKind::MulC.eval_scalar(a, b, t, c) - (a * c)).abs() < 1e-6);
            assert!((SuperOpKind::Fms.eval_scalar(a, b, t, c) - (a * b - t)).abs() < 1e-6);
            assert!((SuperOpKind::BoxAx.eval_scalar(a, b, t, c) - (a.abs() - c)).abs() < 1e-6);
            assert!((SuperOpKind::SqAdd.eval_scalar(a, b, t, c) - (a * a + b * b)).abs() < 1e-5);
            assert!((SuperOpKind::Len2.eval_scalar(a, b, t, c) - (a * a + b * b).sqrt()).abs() < 1e-5);
            let u = a.clamp(0.0, 1.0);
            assert!((SuperOpKind::Hermite3.eval_scalar(a, b, t, c) - u * u * (3.0 - 2.0 * u)).abs() < 1e-6);
            assert!((SuperOpKind::SatFma.eval_scalar(a, b, t, c) - (a * b + t).clamp(0.0, 1.0)).abs() < 1e-6);
            let h = (c - (a - b).abs()).max(0.0) / c;
            let smax_ref = a.max(b) + h * h * c * 0.25;
            assert!((SuperOpKind::Smax.eval_scalar(a, b, t, c) - smax_ref).abs() < 1e-5);
        }
    }
}
