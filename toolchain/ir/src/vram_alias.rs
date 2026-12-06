//! Whole-Frame 2D Lifetime-Graph VRAM Aliasing & Pool Coloring
//! (`docs/plans/compiler-frontier.md` §18).
//!
//! Given the ordered Pass Graph of a frame, computes exact `[first_write, last_read]` pass
//! lifetime intervals for every transient GPU buffer and texture, solves 2D interval-graph memory
//! packing at compile time so non-overlapping transient targets share backing pools automatically
//! (30%–50% transient peak VRAM reduction), and verifies mathematically that no two overlapping
//! lifetimes ever share overlapping byte ranges.

use crate::fuse_passes::{AccessMode, PassNode};
use std::collections::{HashMap, HashSet};

/// Lifetime interval and byte footprint of one transient GPU resource across a frame's Pass Graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceLifetime {
    pub resource_id: u32,
    pub first_pass: usize,
    pub last_pass: usize,
    pub size_bytes: u64,
    pub align_bytes: u64,
    /// True when the resource carries temporal state across `frame t -> t+1` (`HIST_*`,
    /// `RadianceCache`, ReSTIR, `splice`), extending its cyclic lifetime across the full frame.
    pub temporal_carried: bool,
    /// True when a producer pass is conditional/indirect (`(0,0,0)` zero-workgroup skip hazard),
    /// preventing earlier passes from overwriting its cleared backing before consumers execute.
    pub zero_wg_skip_guarded: bool,
}

/// Physical offset assignment inside the shared transient VRAM heap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeapPlacement {
    pub resource_id: u32,
    pub first_pass: usize,
    pub last_pass: usize,
    pub offset_bytes: u64,
    pub size_bytes: u64,
}

/// Complete compile-time transient VRAM aliasing plan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VramAliasPlan {
    pub placements: Vec<HeapPlacement>,
    pub unaliased_bytes: u64,
    pub aliased_peak_bytes: u64,
    pub saved_bytes: u64,
}

#[inline]
fn align_up(v: u64, align: u64) -> u64 {
    let a = align.max(1);
    (v + a - 1) & !(a - 1)
}

#[inline]
fn lifetimes_overlap(a_first: usize, a_last: usize, b_first: usize, b_last: usize) -> bool {
    a_first <= b_last && b_first <= a_last
}

#[inline]
fn byte_ranges_overlap(a_off: u64, a_sz: u64, b_off: u64, b_sz: u64) -> bool {
    a_off < b_off.saturating_add(b_sz) && b_off < a_off.saturating_add(a_sz)
}

/// Extracts exact `[first_pass, last_pass]` lifetime intervals for every transient resource in
/// `passes`, without temporal-carry edges (prefer [`extract_transient_lifetimes_safe`]).
pub fn extract_transient_lifetimes(passes: &[PassNode]) -> Vec<ResourceLifetime> {
    extract_transient_lifetimes_safe(passes, &HashSet::new())
}

/// Extracts sound `[first_pass, last_pass]` lifetime intervals modeling both:
/// 1. **Loop-carried temporal edges** (`frame t -> t+1` for `HIST_*`, `RadianceCache`, ReSTIR,
///    `splice` resources listed in `temporal_ids`): cyclic lifetime `[0, last_pass_of_frame]`.
/// 2. **Zero-workgroup skip hazards**: if a conditional/indirect producer can dispatch `(0,0,0)`
///    and a later pass reads the resource, extend `first_pass = 0` so no earlier pass aliases over
///    its cleared/prior-frame backing before consumers read it.
pub fn extract_transient_lifetimes_safe(
    passes: &[PassNode],
    temporal_ids: &HashSet<u32>,
) -> Vec<ResourceLifetime> {
    let mut map: HashMap<u32, ResourceLifetime> = HashMap::new();
    let mut has_conditional_writer: HashSet<u32> = HashSet::new();
    let mut has_reader: HashSet<u32> = HashSet::new();
    let frame_last = passes.len().saturating_sub(1);

    for (p_idx, pass) in passes.iter().enumerate() {
        for &(res, mode, transient, bytes) in &pass.resources {
            if !transient || bytes == 0 {
                continue;
            }
            if pass.conditional && is_writer(mode) {
                has_conditional_writer.insert(res);
            }
            if matches!(mode, AccessMode::Read | AccessMode::ReadWrite) {
                has_reader.insert(res);
            }
            let is_temporal = temporal_ids.contains(&res);
            map.entry(res)
                .and_modify(|lt| {
                    lt.first_pass = lt.first_pass.min(p_idx);
                    lt.last_pass = lt.last_pass.max(p_idx);
                    lt.size_bytes = lt.size_bytes.max(bytes);
                    lt.temporal_carried |= is_temporal;
                })
                .or_insert(ResourceLifetime {
                    resource_id: res,
                    first_pass: p_idx,
                    last_pass: p_idx,
                    size_bytes: bytes,
                    align_bytes: 256,
                    temporal_carried: is_temporal,
                    zero_wg_skip_guarded: false,
                });
        }
    }

    for lt in map.values_mut() {
        if lt.temporal_carried {
            // Loop-carried edge `frame t -> t+1` wraps around the frame boundary.
            lt.first_pass = 0;
            lt.last_pass = frame_last;
        } else if has_conditional_writer.contains(&lt.resource_id)
            && has_reader.contains(&lt.resource_id)
        {
            // Producer may dispatch `(0, 0, 0)` workgroups on frame `t` OR `t+1`: protect backing
            // across the full cyclic frame `[0, frame_last]` so neither earlier nor later passes
            // alias over the cleared/prior-frame memory before consumers read it.
            lt.first_pass = 0;
            lt.last_pass = frame_last;
            lt.zero_wg_skip_guarded = true;
        }
    }

    let mut out: Vec<ResourceLifetime> = map.into_values().collect();
    // Deterministic largest-first then earliest-start ordering for tight 2D strip packing.
    out.sort_by(|a, b| {
        b.size_bytes
            .cmp(&a.size_bytes)
            .then_with(|| a.first_pass.cmp(&b.first_pass))
            .then_with(|| a.resource_id.cmp(&b.resource_id))
    });
    out
}

/// Solves 2D lifetime-graph memory packing (greedy first-fit over non-overlapping lifetime
/// intervals) and asserts zero aliasing conflicts via [`verify_no_lifetime_overlap`].
pub fn pack_vram_lifetimes(lifetimes: &[ResourceLifetime]) -> VramAliasPlan {
    let mut sorted = lifetimes.to_vec();
    sorted.sort_by(|a, b| {
        b.size_bytes
            .cmp(&a.size_bytes)
            .then_with(|| a.first_pass.cmp(&b.first_pass))
            .then_with(|| a.resource_id.cmp(&b.resource_id))
    });

    let mut placements: Vec<HeapPlacement> = Vec::with_capacity(sorted.len());
    let mut unaliased_bytes = 0u64;
    let mut peak = 0u64;

    for lt in &sorted {
        unaliased_bytes = unaliased_bytes.saturating_add(lt.size_bytes);
        // Gather byte ranges already occupied by overlapping lifetimes.
        let mut blocked: Vec<(u64, u64)> = placements
            .iter()
            .filter(|p| lifetimes_overlap(lt.first_pass, lt.last_pass, p.first_pass, p.last_pass))
            .map(|p| (p.offset_bytes, p.offset_bytes.saturating_add(p.size_bytes)))
            .collect();
        blocked.sort_by_key(|&(s, _)| s);

        let mut cand = 0u64;
        for &(bs, be) in &blocked {
            cand = align_up(cand, lt.align_bytes);
            if cand.saturating_add(lt.size_bytes) <= bs {
                break;
            }
            if cand < be {
                cand = be;
            }
        }
        cand = align_up(cand, lt.align_bytes);
        let end = cand.saturating_add(lt.size_bytes);
        peak = peak.max(end);
        placements.push(HeapPlacement {
            resource_id: lt.resource_id,
            first_pass: lt.first_pass,
            last_pass: lt.last_pass,
            offset_bytes: cand,
            size_bytes: lt.size_bytes,
        });
    }

    let saved_bytes = unaliased_bytes.saturating_sub(peak);
    let plan = VramAliasPlan {
        placements,
        unaliased_bytes,
        aliased_peak_bytes: peak,
        saved_bytes,
    };
    debug_assert!(verify_no_lifetime_overlap(&plan).is_ok());
    plan
}

/// Convenience entry point computing transient VRAM aliasing directly from a frame's Pass Graph.
pub fn alias_frame_vram(passes: &[PassNode]) -> VramAliasPlan {
    let lts = extract_transient_lifetimes(passes);
    pack_vram_lifetimes(&lts)
}

/// Computes a cyclic-temporal and zero-workgroup-skip-safe VRAM alias plan and independently
/// verifies it with the standalone translation validator [`validate_vram_layout`].
pub fn alias_frame_vram_validated(
    passes: &[PassNode],
    temporal_ids: &HashSet<u32>,
) -> std::result::Result<VramAliasPlan, String> {
    let lts = extract_transient_lifetimes_safe(passes, temporal_ids);
    let plan = pack_vram_lifetimes(&lts);
    validate_vram_layout(passes, temporal_ids, &plan)?;
    Ok(plan)
}

/// Standalone translation validator independently scanning `passes` directly (without calling
/// `extract_transient_lifetimes_safe`) to verify every emitted byte placement against loop-carried
/// temporal edges (`frame t -> t+1`), zero-workgroup skip hazards (`[0, frame_last]`), alignment,
/// peak bounds, and pairwise interference (`overlapping_lifetimes => disjoint_byte_ranges`).
pub fn validate_vram_layout(
    passes: &[PassNode],
    temporal_ids: &HashSet<u32>,
    plan: &VramAliasPlan,
) -> std::result::Result<(), String> {
    let frame_last = passes.len().saturating_sub(1);
    let mut raw: HashMap<u32, (usize, usize, u64, bool, bool)> = HashMap::new();
    for (p_idx, pass) in passes.iter().enumerate() {
        for &(res, mode, transient, bytes) in &pass.resources {
            if !transient || bytes == 0 {
                continue;
            }
            let cond_w = pass.conditional && is_writer(mode);
            let is_r = matches!(mode, AccessMode::Read | AccessMode::ReadWrite);
            raw.entry(res)
                .and_modify(|e| {
                    e.0 = e.0.min(p_idx);
                    e.1 = e.1.max(p_idx);
                    e.2 = e.2.max(bytes);
                    e.3 |= cond_w;
                    e.4 |= is_r;
                })
                .or_insert((p_idx, p_idx, bytes, cond_w, is_r));
        }
    }
    let mut required: Vec<(u32, usize, usize, u64)> = raw
        .into_iter()
        .map(|(res, (mut first, mut last, sz, cond_w, is_r))| {
            if temporal_ids.contains(&res) || (cond_w && is_r) {
                first = 0;
                last = frame_last;
            }
            (res, first, last, sz)
        })
        .collect();
    required.sort_by_key(|&(id, _, _, _)| id);

    let by_id: HashMap<u32, &HeapPlacement> =
        plan.placements.iter().map(|p| (p.resource_id, p)).collect();

    if by_id.len() != plan.placements.len() {
        return Err("duplicate resource_id in VramAliasPlan".into());
    }

    for &(res_id, req_first, req_last, req_size) in &required {
        let Some(pl) = by_id.get(&res_id) else {
            return Err(format!("missing placement for transient resource {res_id}"));
        };
        if pl.size_bytes < req_size {
            return Err(format!(
                "resource {res_id} placed size {} < required {req_size}",
                pl.size_bytes
            ));
        }
        if pl.offset_bytes % 256 != 0 {
            return Err(format!(
                "resource {res_id} offset {} violates alignment 256",
                pl.offset_bytes
            ));
        }
        if pl.first_pass > req_first || pl.last_pass < req_last {
            return Err(format!(
                "resource {res_id} placement interval [{}..={}] does not cover required safe interval [{req_first}..={req_last}]",
                pl.first_pass, pl.last_pass
            ));
        }
        if pl.offset_bytes.saturating_add(pl.size_bytes) > plan.aliased_peak_bytes {
            return Err(format!(
                "resource {res_id} end {} exceeds plan aliased_peak_bytes {}",
                pl.offset_bytes.saturating_add(pl.size_bytes),
                plan.aliased_peak_bytes
            ));
        }
    }

    // Independent pairwise interference check over the directly recomputed intervals.
    for i in 0..required.len() {
        let (id_a, fa, la, _) = required[i];
        let pa = by_id[&id_a];
        for &(id_b, fb, lb, _) in &required[(i + 1)..] {
            let pb = by_id[&id_b];
            if lifetimes_overlap(fa, la, fb, lb)
                && byte_ranges_overlap(pa.offset_bytes, pa.size_bytes, pb.offset_bytes, pb.size_bytes)
            {
                return Err(format!(
                    "VRAM alias overlap between resource {id_a} ([{fa}..={la}], {}..{}) and resource {id_b} ([{fb}..={lb}], {}..{})",
                    pa.offset_bytes,
                    pa.offset_bytes + pa.size_bytes,
                    pb.offset_bytes,
                    pb.offset_bytes + pb.size_bytes
                ));
            }
        }
    }
    Ok(())
}

/// Formal verifier asserting that NO two overlapping resource lifetimes ever share overlapping
/// byte/texel ranges inside `plan`.
pub fn verify_no_lifetime_overlap(plan: &VramAliasPlan) -> Result<(), (u32, u32)> {
    let n = plan.placements.len();
    for i in 0..n {
        let a = &plan.placements[i];
        for j in (i + 1)..n {
            let b = &plan.placements[j];
            if lifetimes_overlap(a.first_pass, a.last_pass, b.first_pass, b.last_pass)
                && byte_ranges_overlap(a.offset_bytes, a.size_bytes, b.offset_bytes, b.size_bytes)
            {
                return Err((a.resource_id, b.resource_id));
            }
        }
    }
    Ok(())
}

/// Ensures `AccessMode` stays referenced cleanly when computing pass dependencies.
pub fn is_writer(mode: AccessMode) -> bool {
    matches!(mode, AccessMode::Write | AccessMode::ReadWrite)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lifetime_coloring_cuts_frame_transient_vram_over_40pct_with_zero_conflicts() {
        // Model a realistic 6-stage frame with 6 transient 8 MiB targets across non-overlapping
        // passes (GBuf scratch, Hi-Z temp, Sun half-res, Reflect scratch, Bloom A, Bloom B).
        let mb = 1024 * 1024u64;
        let passes = vec![
            PassNode {
                id: 0,
                name: "box_fs".into(),
                pipeline: 0,
                is_compute: false,
                grid: None,
                conditional: false,
                resources: vec![(1, AccessMode::Write, true, 8 * mb)],
            },
            PassNode {
                id: 1,
                name: "resolve".into(),
                pipeline: 1,
                is_compute: true,
                grid: None,
                conditional: false,
                resources: vec![
                    (1, AccessMode::Read, true, 8 * mb),
                    (2, AccessMode::Write, true, 6 * mb),
                ],
            },
            PassNode {
                id: 2,
                name: "sun_half".into(),
                pipeline: 2,
                is_compute: true,
                grid: None,
                conditional: false,
                resources: vec![
                    (2, AccessMode::Read, true, 6 * mb),
                    (3, AccessMode::Write, true, 8 * mb),
                ],
            },
            PassNode {
                id: 3,
                name: "reflect".into(),
                pipeline: 3,
                is_compute: true,
                grid: None,
                conditional: false,
                resources: vec![
                    (3, AccessMode::Read, true, 8 * mb),
                    (4, AccessMode::Write, true, 8 * mb),
                ],
            },
            PassNode {
                id: 4,
                name: "bloom_a".into(),
                pipeline: 4,
                is_compute: false,
                grid: None,
                conditional: false,
                resources: vec![
                    (4, AccessMode::Read, true, 8 * mb),
                    (5, AccessMode::Write, true, 4 * mb),
                ],
            },
            PassNode {
                id: 5,
                name: "post_tone".into(),
                pipeline: 5,
                is_compute: false,
                grid: None,
                conditional: false,
                resources: vec![(5, AccessMode::Read, true, 4 * mb)],
            },
        ];
        let plan = alias_frame_vram(&passes);
        assert!(verify_no_lifetime_overlap(&plan).is_ok());
        // Unaliased: 8 + 6 + 8 + 8 + 4 = 34 MiB; aliased peak: max simultaneous pair = 16 MiB (> 52% saved!).
        assert_eq!(plan.unaliased_bytes, 34 * mb);
        assert!(
            plan.aliased_peak_bytes <= 16 * mb,
            "expected <= 16 MiB aliased peak, got {} MiB",
            plan.aliased_peak_bytes / mb
        );
        let pct_saved = (plan.saved_bytes as f64) / (plan.unaliased_bytes as f64);
        assert!(pct_saved >= 0.50, "expected >= 50% VRAM savings, got {:.1}%", pct_saved * 100.0);
    }

    #[test]
    fn translation_validator_enforces_temporal_carry_and_zero_wg_skip_hazards() {
        let mb = 1024 * 1024u64;
        let passes = vec![
            PassNode {
                id: 0,
                name: "early_scratch".into(),
                pipeline: 0,
                is_compute: true,
                grid: None,
                conditional: false,
                resources: vec![(10, AccessMode::Write, true, 4 * mb)],
            },
            PassNode {
                id: 1,
                name: "indirect_producer".into(),
                pipeline: 1,
                is_compute: true,
                grid: None,
                conditional: true, // may dispatch (0, 0, 0)!
                resources: vec![
                    (10, AccessMode::Read, true, 4 * mb),
                    (20, AccessMode::Write, true, 4 * mb),
                ],
            },
            PassNode {
                id: 2,
                name: "consumer_and_hist".into(),
                pipeline: 2,
                is_compute: true,
                grid: None,
                conditional: false,
                resources: vec![
                    (20, AccessMode::Read, true, 4 * mb),
                    (30, AccessMode::ReadWrite, true, 4 * mb), // HIST_* temporal carry
                ],
            },
        ];
        let mut temporal = HashSet::new();
        temporal.insert(30);

        let plan = alias_frame_vram_validated(&passes, &temporal)
            .expect("safe alias plan must pass translation validator");
        // Resource 10 ([0..1]), 20 (skip-guarded -> [0..2]), and 30 (temporal -> [0..2]) all overlap at pass 0..1!
        assert_eq!(plan.aliased_peak_bytes, 12 * mb);

        // Corrupt placement to overlap resource 20 with resource 10 -> translation validator MUST reject!
        let mut bad = plan.clone();
        for p in &mut bad.placements {
            if p.resource_id == 20 {
                p.offset_bytes = 0;
            }
            if p.resource_id == 10 {
                p.offset_bytes = 0;
            }
        }
        assert!(validate_vram_layout(&passes, &temporal, &bad).unwrap_err().contains("overlap"));
    }
}
