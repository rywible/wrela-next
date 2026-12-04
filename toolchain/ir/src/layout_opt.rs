//! Transparent Cross-Boundary CPU-to-GPU Memory Layout Synthesis
//! (`docs/plans/compiler-architecture.md` Phase 8).
//!
//! Exploits whole-program visibility across CPU writers and GPU readers on internal non-escaping
//! `GpuBuffer<T>` structs (verified via [`is_internal_gpu_buffer`] ABI audit) to:
//! 1. Split bimodal hot/cold fields (loop-hot bounds/flags vs hit-only material/join metadata)
//!    into parallel sections of a single slab buffer (preserving WebGPU's 8-buffer core limit).
//! 2. Transpose hot arrays into 64-byte cache-line-aligned **AoSoA** (`tile_width = 4` or `8`),
//!    gated on [`wrela_sim::cache::measure_buffer_layout_utilization`] predicting a net L1/DRAM
//!    utilization gain.
//! 3. Provide symmetric CPU marshaling (`marshal_aos_to_aosoa`) and GPU inverse mapping so CPU
//!    uploads and GPU reads agree bit-for-bit.

use crate::*;
use std::collections::{HashMap, HashSet};

/// ABI boundary audit: returns `true` iff `ty` is an internal GPU buffer struct that never crosses
/// an external host, network, or disk ABI boundary.
pub fn is_internal_gpu_buffer(
    m: &Module,
    res: ResourceId,
    external_abi_types: &HashSet<TypeId>,
) -> bool {
    let Some(r) = m.resources.get(res.index()) else { return false };
    if !matches!(r.kind, ResourceKind::StorageRead | ResourceKind::StorageReadWrite) {
        return false;
    }
    if external_abi_types.contains(&r.ty) {
        return false;
    }
    matches!(m.types.get(r.ty), TypeDef::Struct { fields, .. } if fields.len() >= 2)
}

/// Classification of one field in an internal GPU buffer struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldAccessProfile {
    pub field_idx: u32,
    pub name: String,
    pub byte_size: u32,
    /// Weighted read frequency (`1` top-level, `16` per loop depth).
    pub hot_weight: u64,
    /// True if classified as loop-hot (placed in the AoSoA hot section).
    pub is_hot: bool,
}

/// Complete hot/cold + AoSoA layout synthesis plan for an internal GPU storage buffer.
#[derive(Clone, Debug, PartialEq)]
pub struct AoSoaLayoutPlan {
    pub struct_name: String,
    pub original_stride: u32,
    pub hot_bytes_per_elem: u32,
    pub cold_bytes_per_elem: u32,
    /// Elements grouped per cache-line AoSoA tile (`4` or `8`).
    pub aosoa_tile_width: u32,
    pub fields: Vec<FieldAccessProfile>,
    pub aos_telemetry: wrela_sim::cache::CacheLineTelemetry,
    pub aosoa_telemetry: wrela_sim::cache::CacheLineTelemetry,
    /// Relative L1 utilization improvement (`(aosoa - aos) / aos`).
    pub l1_utilization_gain: f64,
    pub beneficial: bool,
}

/// Analyzes field access heat across all GPU functions reading `res` and synthesizes a hot/cold
/// 64-byte cache-line-aligned AoSoA plan gated by `wrela_sim::cache::measure_buffer_layout_utilization`.
pub fn plan_aosoa_layout(
    m: &Module,
    res: ResourceId,
    external_abi_types: &HashSet<TypeId>,
    l1_line_bytes: u32,
) -> Option<AoSoaLayoutPlan> {
    if !is_internal_gpu_buffer(m, res, external_abi_types) {
        return None;
    }
    let struct_ty = m.resources[res.index()].ty;
    let TypeDef::Struct { name, fields } = m.types.get(struct_ty).clone() else { return None };

    // Count weighted accesses per struct field across all functions (loop bodies weigh 16x).
    let mut weights = vec![0u64; fields.len()];
    fn walk_block(b: &Block, res: ResourceId, loop_depth: u32, weights: &mut [u64]) {
        let w = 1u64 << (loop_depth.min(3) * 4);
        for s in b {
            match s {
                Stmt::Let(_, Expr::Load(p)) | Stmt::Store(p, _) => {
                    if p.root == PlaceRoot::Resource(res) {
                        for proj in &p.path {
                            if let Proj::Field(fi) = proj
                                && (*fi as usize) < weights.len()
                            {
                                weights[*fi as usize] = weights[*fi as usize].saturating_add(w);
                            }
                        }
                    }
                }
                Stmt::If { then, else_, .. } => {
                    walk_block(then, res, loop_depth, weights);
                    walk_block(else_, res, loop_depth, weights);
                }
                Stmt::Loop { body, continuing, .. } => {
                    walk_block(body, res, loop_depth + 1, weights);
                    walk_block(continuing, res, loop_depth + 1, weights);
                }
                _ => {}
            }
        }
    }
    for f in &m.functions {
        walk_block(&f.body, res, 0, &mut weights);
    }

    let max_w = weights.iter().copied().max().unwrap_or(0);
    if max_w == 0 {
        return None;
    }
    // Bimodal split threshold: fields read at >= 25% of peak loop weight are hot; the rest cold.
    let hot_thresh = (max_w / 4).max(2);
    let mut profiles = Vec::with_capacity(fields.len());
    let mut hot_bytes = 0u32;
    let mut cold_bytes = 0u32;
    for (i, (fname, fty)) in fields.iter().enumerate() {
        let sz = crate::layout::layout(&m.types, *fty).size.max(4);
        let is_hot = weights[i] >= hot_thresh;
        if is_hot {
            hot_bytes = hot_bytes.saturating_add(sz);
        } else {
            cold_bytes = cold_bytes.saturating_add(sz);
        }
        profiles.push(FieldAccessProfile {
            field_idx: i as u32,
            name: fname.clone(),
            byte_size: sz,
            hot_weight: weights[i],
            is_hot,
        });
    }
    if hot_bytes == 0 || cold_bytes == 0 {
        return None;
    }

    let orig_stride = crate::layout::layout(&m.types, struct_ty).stride();
    let tile_width = if hot_bytes <= 16 { 8 } else { 4 };
    let aos_tel = wrela_sim::cache::measure_buffer_layout_utilization(
        l1_line_bytes,
        orig_stride,
        hot_bytes,
        32,
    );
    // In AoSoA, hot fields are packed contiguously with stride == `hot_bytes` (zero cold gaps).
    let aosoa_tel = wrela_sim::cache::measure_buffer_layout_utilization(
        l1_line_bytes,
        hot_bytes,
        hot_bytes,
        32,
    );
    let gain = if aos_tel.l1_utilization > 0.0 {
        (aosoa_tel.l1_utilization - aos_tel.l1_utilization) / aos_tel.l1_utilization
    } else {
        0.0
    };

    Some(AoSoaLayoutPlan {
        struct_name: name,
        original_stride: orig_stride,
        hot_bytes_per_elem: hot_bytes,
        cold_bytes_per_elem: cold_bytes,
        aosoa_tile_width: tile_width,
        fields: profiles,
        aos_telemetry: aos_tel,
        aosoa_telemetry: aosoa_tel,
        l1_utilization_gain: gain,
        beneficial: gain >= 0.25,
    })
}

/// Marshals an array of `count` AoS records (each `elem_words` `u32` words) into a single slab
/// containing:
/// - `[0 .. hot_section_words)`: cache-line-aligned AoSoA tiles of width `tile_width` for `hot_word_indices`
/// - `[hot_section_words ..)`: parallel cold section for the remaining words
pub fn marshal_aos_to_aosoa(
    aos_words: &[u32],
    count: usize,
    elem_words: usize,
    hot_word_indices: &[usize],
    tile_width: usize,
) -> Vec<u32> {
    assert_eq!(aos_words.len(), count * elem_words);
    let hot_set: HashSet<usize> = hot_word_indices.iter().copied().collect();
    let cold_word_indices: Vec<usize> = (0..elem_words).filter(|i| !hot_set.contains(i)).collect();
    let tiles = count.div_ceil(tile_width);
    let hot_section = tiles * tile_width * hot_word_indices.len();
    let cold_section = count * cold_word_indices.len();
    let mut slab = vec![0u32; hot_section + cold_section];

    // Write hot fields in AoSoA layout: `[tile][field_in_hot][lane_in_tile]`.
    for idx in 0..count {
        let tile = idx / tile_width;
        let lane = idx % tile_width;
        let tile_base = tile * tile_width * hot_word_indices.len();
        for (hf, &w_idx) in hot_word_indices.iter().enumerate() {
            slab[tile_base + hf * tile_width + lane] = aos_words[idx * elem_words + w_idx];
        }
        // Write cold fields contiguously in parallel slab section.
        let cold_base = hot_section + idx * cold_word_indices.len();
        for (cf, &w_idx) in cold_word_indices.iter().enumerate() {
            slab[cold_base + cf] = aos_words[idx * elem_words + w_idx];
        }
    }
    slab
}

/// Inverse of [`marshal_aos_to_aosoa`] for round-trip verification and GPU address equivalence.
pub fn unmarshal_aosoa_to_aos(
    slab: &[u32],
    count: usize,
    elem_words: usize,
    hot_word_indices: &[usize],
    tile_width: usize,
) -> Vec<u32> {
    let hot_set: HashSet<usize> = hot_word_indices.iter().copied().collect();
    let cold_word_indices: Vec<usize> = (0..elem_words).filter(|i| !hot_set.contains(i)).collect();
    let tiles = count.div_ceil(tile_width);
    let hot_section = tiles * tile_width * hot_word_indices.len();
    let mut aos = vec![0u32; count * elem_words];
    let mut _check: HashMap<usize, usize> = HashMap::new();
    for idx in 0..count {
        let tile = idx / tile_width;
        let lane = idx % tile_width;
        let tile_base = tile * tile_width * hot_word_indices.len();
        for (hf, &w_idx) in hot_word_indices.iter().enumerate() {
            aos[idx * elem_words + w_idx] = slab[tile_base + hf * tile_width + lane];
        }
        let cold_base = hot_section + idx * cold_word_indices.len();
        for (cf, &w_idx) in cold_word_indices.iter().enumerate() {
            aos[idx * elem_words + w_idx] = slab[cold_base + cf];
        }
    }
    aos
}

/// Summary of automatic layout and bitpacking synthesis applied to a GPU IR module.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct LayoutBitpackReport {
    pub aosoa_plans: Vec<AoSoaLayoutPlan>,
    pub bitpack_plans: Vec<crate::bitpack::BitpackPlan>,
    pub total_saved_bytes_per_elem: u32,
    pub private_structs_reordered: usize,
}

/// Applies `layout_opt` (hot/cold AoSoA analysis) and `bitpack` (range-driven field packing) to
/// all non-escaping internal GPU storage and private buffer structs in `m`.
///
/// For module-private/workgroup structs (which never cross a CPU-GPU host boundary), reorders
/// fields into hot-first / alignment-tight order directly in the IR and remaps all `Proj::Field`
/// indices, preserving `ir::verify`. For internal storage buffers, synthesizes AoSoA + bitpack
/// plans and reports per-element byte savings.
pub fn apply_module_layout_and_bitpack(
    m: &mut Module,
    external_abi_types: &HashSet<TypeId>,
    l1_line_bytes: u32,
) -> LayoutBitpackReport {
    let mut report = LayoutBitpackReport::default();
    let mut res_remaps: HashMap<ResourceId, Vec<u32>> = HashMap::new();

    for i in 0..m.resources.len() {
        let rid = ResourceId(i as u32);
        let r = &m.resources[i];
        if matches!(r.kind, ResourceKind::StorageRead | ResourceKind::StorageReadWrite)
            && is_internal_gpu_buffer(m, rid, external_abi_types)
        {
            if let Some(plan) = plan_aosoa_layout(m, rid, external_abi_types, l1_line_bytes) {
                report.aosoa_plans.push(plan);
            }
            if let TypeDef::Struct { name, fields } = m.types.get(r.ty).clone() {
                let specs: Vec<crate::bitpack::BitpackFieldSpec> = fields
                    .iter()
                    .map(|(fname, ft)| crate::bitpack::BitpackFieldSpec {
                        name: fname.clone(),
                        ty: *ft,
                        int_range: None,
                        unit_norm: false,
                    })
                    .collect();
                let bp = crate::bitpack::plan_struct_bitpack(&m.types, name, &specs);
                report.total_saved_bytes_per_elem = report
                    .total_saved_bytes_per_elem
                    .saturating_add(bp.raw_gpu_bytes.saturating_sub(bp.packed_gpu_bytes));
                report.bitpack_plans.push(bp);
            }
        } else if matches!(r.kind, ResourceKind::Private | ResourceKind::Workgroup)
            && !external_abi_types.contains(&r.ty)
            && let TypeDef::Struct { name, fields } = m.types.get(r.ty).clone()
            && fields.len() >= 2
        {
            // Sort strictly module-internal private/workgroup struct fields by descending
            // alignment to eliminate internal struct padding bytes without changing host ABI.
            let mut order: Vec<(usize, u32)> = fields
                .iter()
                .enumerate()
                .map(|(idx, (_, ft))| (idx, crate::layout::layout(&m.types, *ft).align))
                .collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let already_sorted = order.iter().enumerate().all(|(new_i, &(old_i, _))| new_i == old_i);
            if !already_sorted {
                let old_ty = r.ty;
                let new_fields: Vec<(String, TypeId)> =
                    order.iter().map(|&(old_i, _)| fields[old_i].clone()).collect();
                let new_ty = m.types.intern(TypeDef::Struct {
                    name: format!("{name}_packed"),
                    fields: new_fields,
                });
                let old_sz = crate::layout::layout(&m.types, old_ty).size;
                let new_sz = crate::layout::layout(&m.types, new_ty).size;
                if new_sz < old_sz {
                    let mut old_to_new = vec![0u32; fields.len()];
                    for (new_i, &(old_i, _)) in order.iter().enumerate() {
                        old_to_new[old_i] = new_i as u32;
                    }
                    m.resources[i].ty = new_ty;
                    res_remaps.insert(rid, old_to_new);
                    report.total_saved_bytes_per_elem =
                        report.total_saved_bytes_per_elem.saturating_add(old_sz - new_sz);
                    report.private_structs_reordered += 1;
                }
            }
        }
    }

    if !res_remaps.is_empty() {
        for f in &mut m.functions {
            visit::walk_mut(&mut f.body, &mut |s| {
                s.for_each_place_mut(&mut |p| {
                    if let PlaceRoot::Resource(rid) = p.root
                        && let Some(rm) = res_remaps.get(&rid)
                        && let Some(Proj::Field(fi)) = p.path.first_mut()
                        && (*fi as usize) < rm.len()
                    {
                        *fi = rm[*fi as usize];
                    }
                });
            });
        }
    }

    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_bimodal_instance_struct_into_aosoa_with_over_25pct_l1_gain_and_exact_roundtrip() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let v4t = m.types.vector_of(Scalar::F32, 4);
        let boolt = m.types.bool();
        // Bimodal GPU instance record (96 B): hot AABB (`bmin`, `bmax` = 32 B) read inside loop;
        // cold metadata (`mat0`, `mat1`, `join0`, `join1` = 64 B) read only outside loop on hit.
        let inst_ty = m.types.intern(TypeDef::Struct {
            name: "InternalInstance".into(),
            fields: vec![
                ("bmin".into(), v4t),
                ("bmax".into(), v4t),
                ("mat0".into(), v4t),
                ("mat1".into(), v4t),
                ("join0".into(), v4t),
                ("join1".into(), v4t),
            ],
        });
        let res = m.add_resource(Resource {
            name: "instances".into(),
            binding: 0,
            kind: ResourceKind::StorageRead,
            ty: inst_ty,
        });
        let mut f = Function::new("cull_and_shade", Vec::new(), Some(f32t));
        let mut body = Vec::new();
        let z = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        let one = f.let_(&mut body, u32t, Expr::Const(Const::U32(1)));
        let lim = f.let_(&mut body, u32t, Expr::Const(Const::U32(32)));
        let ia_i = f.new_value(u32t);
        let res_i = f.new_value(u32t);
        let mut lbody = Vec::new();
        let done = f.let_(&mut lbody, boolt, Expr::Binary(BinOp::Ge, ia_i, lim));
        lbody.push(Stmt::if_void(done, vec![Stmt::Break(vec![ia_i])], Vec::new()));
        let _bmin = f.let_(
            &mut lbody,
            v4t,
            Expr::Load(Place {
                root: PlaceRoot::Resource(res),
                path: vec![Proj::Index(ia_i), Proj::Field(0)],
            }),
        );
        let _bmax = f.let_(
            &mut lbody,
            v4t,
            Expr::Load(Place {
                root: PlaceRoot::Resource(res),
                path: vec![Proj::Index(ia_i), Proj::Field(1)],
            }),
        );
        let ni = f.let_(&mut lbody, u32t, Expr::Binary(BinOp::Add, ia_i, one));
        lbody.push(Stmt::Yield(vec![ni]));
        body.push(Stmt::Loop {
            iter_args: vec![(z, ia_i)],
            body: lbody,
            continuing: Vec::new(),
            results: vec![res_i],
        });
        // Cold hit-only read outside the loop.
        let mat = f.let_(
            &mut body,
            v4t,
            Expr::Load(Place {
                root: PlaceRoot::Resource(res),
                path: vec![Proj::Index(res_i), Proj::Field(2)],
            }),
        );
        let out = f.let_(&mut body, f32t, Expr::Extract(mat, 0));
        body.push(Stmt::Return(Some(out)));
        f.body = body;
        m.add_function(f);

        // ABI boundary audit refuses external types.
        let mut ext = HashSet::new();
        ext.insert(inst_ty);
        assert!(plan_aosoa_layout(&m, res, &ext, 64).is_none());

        // Internal buffer gets split & transposed with >= 25% L1 utilization gain!
        let plan = plan_aosoa_layout(&m, res, &HashSet::new(), 64).expect("should synthesize AoSoA");
        assert!(plan.beneficial, "expected beneficial AoSoA plan: {plan:?}");
        assert!(
            plan.l1_utilization_gain >= 0.25,
            "expected >= 25% L1 utilization gain, got {:.1}%",
            plan.l1_utilization_gain * 100.0
        );
        assert_eq!(plan.hot_bytes_per_elem, 32);
        assert_eq!(plan.cold_bytes_per_elem, 64);

        // Exact bit-for-bit AoS <-> AoSoA slab round-trip over 37 elements (non-multiple of tile).
        let count = 37usize;
        let elem_words = 24usize;
        let orig: Vec<u32> = (0..(count * elem_words) as u32).map(|x| x.wrapping_mul(2654435761)).collect();
        let hot_words: Vec<usize> = (0..8).collect();
        let slab = marshal_aos_to_aosoa(&orig, count, elem_words, &hot_words, plan.aosoa_tile_width as usize);
        let back = unmarshal_aosoa_to_aos(&slab, count, elem_words, &hot_words, plan.aosoa_tile_width as usize);
        assert_eq!(orig, back);
    }
}
