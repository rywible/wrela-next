//! Wired CCG Spell Grammar + Tier-0 `wrela-tape-jit` Spell Workbench engine.
//!
//! Mirrors `game/rules/spell_grammar.wrela` and `game/rules/spell_bus.wrela` deterministically
//! inside `#![no_std]` so `engine.wasm` and `wrela-host` serve the live word wheel, parry
//! resolution, and real Tape v3 JIT compilation with zero hardcoded JS spell rules.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::{ExprAst, SecretSeasonSeed, jit_compile_zk_packet};

/// Deterministic CCG tongue branch definition (root word, syntactic role, legal 2nd-ring words).
pub struct TongueBranch {
    pub word: &'static str,
    pub role: &'static str,
    pub next: [&'static str; 8],
}

/// Canonical 8×8 constrained CCG tongue tree served directly from `engine.wasm`
/// (replaces legacy JS `DEFAULT_TONGUE_TREE`).
pub const CANONICAL_TONGUE_TREE: [TongueBranch; 8] = [
    TongueBranch {
        word: "through",
        role: "Timing",
        next: ["sand", "glass", "stone", "air", "water", "iron", "ash", "again"],
    },
    TongueBranch {
        word: "burn",
        role: "Force",
        next: ["air", "sand", "oil", "again", "wide", "tight", "high", "low"],
    },
    TongueBranch {
        word: "bind",
        role: "Form",
        next: ["stone", "sand", "glass", "water", "air", "wide", "still", "again"],
    },
    TongueBranch {
        word: "split",
        role: "Form",
        next: ["glass", "stone", "air", "bolt", "wave", "sharp", "still", "again"],
    },
    TongueBranch {
        word: "raise",
        role: "Motion",
        next: ["sand", "stone", "water", "ash", "wall", "veil", "ring", "again"],
    },
    TongueBranch {
        word: "turn",
        role: "Timing",
        next: ["bolt", "flame", "wind", "shard", "back", "side", "sky", "earth"],
    },
    TongueBranch {
        word: "cool",
        role: "Force",
        next: ["glass", "stone", "iron", "air", "fast", "slow", "still", "again"],
    },
    TongueBranch {
        word: "still",
        role: "Ward",
        next: ["air", "sand", "water", "sound", "flame", "close", "wide", "bow"],
    },
];

/// Compiled spell workbench result ready for JSON serialization to the browser UI or host RPC.
#[derive(Clone, Debug)]
pub struct CompiledSpellResult {
    pub valid: bool,
    pub parry_landed: bool,
    pub incoming_label: &'static str,
    pub answer_label: &'static str,
    pub urgent: bool,
    pub op_len: usize,
    pub peak_regs: u32,
    pub wire_bytes: usize,
    pub lipschitz: f32,
    pub packet_hash_hex: String,
    pub reaction: &'static str,
}

/// Serializes the canonical CCG tongue tree as JSON for `web/ui/wheel.js` and `web/ui/grimoire.js`.
pub fn spell_tree_json() -> String {
    let mut s = String::with_capacity(1024);
    s.push_str("{\"root\":[");
    for (i, br) in CANONICAL_TONGUE_TREE.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str("{\"word\":\"");
        s.push_str(br.word);
        s.push_str("\",\"role\":\"");
        s.push_str(br.role);
        s.push_str("\",\"next\":[");
        for (j, nxt) in br.next.iter().enumerate() {
            if j > 0 {
                s.push(',');
            }
            s.push('"');
            s.push_str(nxt);
            s.push('"');
        }
        s.push_str("]}");
    }
    s.push_str("]}");
    s
}

/// Lowers a validated CCG utterance into a composable `ExprAst` and compiles it through Tier-0
/// `wrela-tape-jit` into a certified single-MTU Tape ISA v3 ZK packet.
pub fn compile_utterance(words: &[&str], incoming: &[&str]) -> CompiledSpellResult {
    let w0 = words.first().copied().unwrap_or("");
    let w1 = words.get(1).copied().unwrap_or("");

    let branch = CANONICAL_TONGUE_TREE.iter().find(|b| b.word == w0);
    let valid = branch.is_some_and(|b| b.next.contains(&w1));

    // Deterministic physical reaction matrix (matches `game/rules/spell_bus.wrela`):
    // lightning (`burn`+`air`) answered by `through`+`sand` fuses dielectric silica into fulgurite glass.
    let incoming_is_bolt = incoming.first().copied() == Some("burn")
        && incoming.get(1).copied() == Some("air");
    let parry_landed = valid && incoming_is_bolt && w0 == "through" && w1 == "sand";
    let (reaction, incoming_label, answer_label, urgent) = if parry_landed {
        (
            "fulgurite_sinter_parry",
            "PARRY LANDED: molten glass branch formed",
            "SHATTERING GLASS — COOLING",
            false,
        )
    } else if valid && w0 == "cool" && w1 == "glass" {
        (
            "thermal_shock_shatter",
            "THERMAL SHOCK: vitrified shell fractured",
            "CONCHOIDAL SHARDS DISPERSED",
            false,
        )
    } else if valid && w0 == "bind" {
        (
            "bound_matter_ward",
            "burn · air · strike",
            "WARD HELD — SEEK GROUNDED ANSWER",
            true,
        )
    } else if valid {
        (
            "channel_cast",
            "burn · air · strike",
            "PARRY WINDOW OPEN",
            true,
        )
    } else {
        (
            "fizzle",
            "burn · air · strike",
            "FIZZLE — CHECK GRAMMAR BRANCH",
            true,
        )
    };

    // Map words deterministically to composable geometry AST for real Tier-0 Tape v3 JIT compile.
    let slot = (word_hash(w0) ^ word_hash(w1).rotate_left(7)) as u16 & 511;
    let base = ExprAst::SeededResonance {
        slot,
        base_radius: if parry_landed { 0.34 } else { 0.24 },
        center: [0.0, 0.9, 0.0],
    };
    let form = match w0 {
        "through" | "split" => ExprAst::BeamY {
            center_xz: [0.0, 0.0],
            radius: 0.075,
            y_min: 0.1,
            y_max: 2.2,
        },
        "raise" | "bind" => ExprAst::Box3 {
            center: [0.0, 0.85, 0.0],
            half: [0.65, 0.85, 0.14],
        },
        _ => ExprAst::Sphere { center: [0.0, 1.0, 0.0], radius: 0.42 },
    };
    let ast = ExprAst::Interaction {
        a: Box::new(base),
        b: Box::new(form),
        k: 0.06,
        shell: 0.04,
    };
    let seed = SecretSeasonSeed { bytes: [0x5Au8; 32] };
    let (op_len, peak_regs, wire_bytes, lipschitz, hash_hex) =
        match jit_compile_zk_packet(&ast, u32::from(slot), Some(&seed)) {
            Ok(pkt) => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let wire_len = pkt.encoded_len();
                let mut hex = String::with_capacity(16);
                for &b in &pkt.hash[..8] {
                    hex.push(HEX[(b >> 4) as usize] as char);
                    hex.push(HEX[(b & 0x0F) as usize] as char);
                }
                (pkt.ops.len(), pkt.peak_regs, wire_len, pkt.lipschitz, hex)
            }
            Err(_) => (0, 0, 0, 0.0, String::from("0000000000000000")),
        };

    CompiledSpellResult {
        valid,
        parry_landed,
        incoming_label,
        answer_label,
        urgent,
        op_len,
        peak_regs,
        wire_bytes,
        lipschitz,
        packet_hash_hex: hash_hex,
        reaction,
    }
}

fn split_words(s: &str) -> Vec<&str> {
    s.split(|c: char| c.is_whitespace() || c == '·' || c == ',' || c == ';')
        .filter(|t| !t.is_empty())
        .collect()
}

/// Compiles a whitespace- or dot-delimited utterance and returns compact JSON.
pub fn compile_utterance_json(utterance: &str, incoming: &str) -> String {
    let w = split_words(utterance);
    let inc = split_words(incoming);
    let r = compile_utterance(&w, &inc);
    format!(
        "{{\"valid\":{},\"parryLanded\":{},\"incoming\":\"{}\",\"answer\":\"{}\",\"urgent\":{},\"opLen\":{},\"peakRegs\":{},\"wireBytes\":{},\"lipschitz\":{:.3},\"hash\":\"{}\",\"reaction\":\"{}\"}}",
        r.valid,
        r.parry_landed,
        r.incoming_label,
        r.answer_label,
        r.urgent,
        r.op_len,
        r.peak_regs,
        r.wire_bytes,
        r.lipschitz,
        r.packet_hash_hex,
        r.reaction
    )
}

fn word_hash(s: &str) -> u32 {
    let mut h = 2166136261u32;
    for b in s.as_bytes() {
        h ^= u32::from(*b);
        h = h.wrapping_mul(16777619);
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workbench_compiles_parry_and_rejects_invalid_utterance() {
        let tree = spell_tree_json();
        assert!(tree.contains("\"through\"") && tree.contains("\"sand\""));
        let ok = compile_utterance(&["through", "sand"], &["burn", "air", "strike"]);
        assert!(ok.valid && ok.parry_landed && ok.op_len > 0 && ok.wire_bytes <= 1200);
        assert_eq!(ok.reaction, "fulgurite_sinter_parry");
        let bad = compile_utterance(&["unknown", "word"], &["burn", "air", "strike"]);
        assert!(!bad.valid && !bad.parry_landed);
        let j = compile_utterance_json("through · sand", "burn · air · strike");
        assert!(j.contains("\"parryLanded\":true") && j.contains("\"opLen\":"));
    }
}
