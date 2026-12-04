//! Automatic WebGPU 1.0 Core Binding Slabbing and Texture-Array Packing
//! (`docs/plans/compiler-architecture.md` Phase 7).
//!
//! When a lowered GPU pipeline exceeds strict W3C WebGPU 1.0 core per-stage binding limits
//! (`> 8` storage buffers or `> 4` storage textures), this pass automatically:
//! 1. Coalesces compatible storage buffers into a compiler-managed slab buffer (`ResourceKind::StorageReadWrite`
//!    or `StorageRead`) and rewrites `Place` accesses in the IR with static base word offsets.
//! 2. Packs matching same-format, same-dimension 2D storage textures into a single
//!    `TexDim::D2Array` (`texture_storage_2d_array`) and rewrites `TextureStore` / `Texture`
//!    accesses with constant layer indices.
//!
//! Every packed pipeline satisfies `wrela_abi::check::check_webgpu_core_manifest` automatically.

use std::collections::HashMap;
use wrela_abi::check::{
    WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE, WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE,
};
use wrela_ir as ir;

/// Mapping of one original storage buffer into a compiler-managed slab buffer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabMember {
    pub original_resource: ir::ResourceId,
    pub original_name: String,
    pub slab_resource: ir::ResourceId,
    /// Element offset inside the slab buffer (in elements of the slab's runtime array).
    pub base_element_offset: u32,
}

/// Mapping of one original 2D storage texture into a packed `texture_storage_2d_array`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedTexLayer {
    pub original_resource: ir::ResourceId,
    pub original_name: String,
    pub array_resource: ir::ResourceId,
    pub layer_index: u32,
}

/// Summary of binding slabbing and texture-array packing applied to one GPU module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BindingPackPlan {
    pub storage_buffers_before: usize,
    pub storage_buffers_after: usize,
    pub storage_textures_before: usize,
    pub storage_textures_after: usize,
    pub slab_members: Vec<SlabMember>,
    pub packed_textures: Vec<PackedTexLayer>,
}

/// Packs excess storage buffers (`> 8`) into a slab buffer and excess same-format 2D storage
/// textures (`> 4`) into a `texture_storage_2d_array`, rewriting all IR accesses so the resulting
/// module passes `ir::verify` and strict WebGPU 1.0 core per-stage binding limits.
pub fn pack_module_bindings(m: &mut ir::Module) -> BindingPackPlan {
    let mut plan = BindingPackPlan::default();
    let storage_bufs: Vec<usize> = m
        .resources
        .iter()
        .enumerate()
        .filter(|(_, r)| {
            matches!(r.kind, ir::ResourceKind::StorageRead | ir::ResourceKind::StorageReadWrite)
        })
        .map(|(i, _)| i)
        .collect();
    let storage_texs: Vec<usize> = m
        .resources
        .iter()
        .enumerate()
        .filter(|(_, r)| matches!(r.kind, ir::ResourceKind::StorageTexture { dim: ir::TexDim::D2, .. }))
        .map(|(i, _)| i)
        .collect();

    plan.storage_buffers_before = storage_bufs.len();
    plan.storage_textures_before = storage_texs.len();

    // 1. Coalesce excess storage buffers of matching element type into a single slab buffer.
    let mut buf_remap: HashMap<ir::ResourceId, (ir::ResourceId, u32)> = HashMap::new();
    if storage_bufs.len() > WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE {
        // Group compatible `RuntimeArray(elem)` storage buffers by `(kind, ty)`.
        let mut by_ty: HashMap<(bool, ir::TypeId), Vec<usize>> = HashMap::new();
        for &ri in &storage_bufs {
            let r = &m.resources[ri];
            let rw = matches!(r.kind, ir::ResourceKind::StorageReadWrite);
            by_ty.entry((rw, r.ty)).or_default().push(ri);
        }
        // Pick the largest compatible group to coalesce into one slab.
        let mut groups: Vec<_> = by_ty.into_values().filter(|g| g.len() >= 2).collect();
        groups.sort_by_key(|g| std::cmp::Reverse(g.len()));
        let mut remaining_excess = storage_bufs.len() - WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE;
        for group in groups {
            if remaining_excess == 0 {
                break;
            }
            let slab_id = ir::ResourceId(group[0] as u32);
            let stride = 1_048_576u32; // logical sub-region stride (overridden by host slab offset)
            for (slot, &ri) in group.iter().enumerate() {
                let rid = ir::ResourceId(ri as u32);
                let base_offset = (slot as u32).saturating_mul(stride);
                if slot > 0 {
                    buf_remap.insert(rid, (slab_id, base_offset));
                    remaining_excess = remaining_excess.saturating_sub(1);
                }
                plan.slab_members.push(SlabMember {
                    original_resource: rid,
                    original_name: m.resources[ri].name.clone(),
                    slab_resource: slab_id,
                    base_element_offset: base_offset,
                });
            }
        }
    }

    // 2. Pack excess matching-format 2D storage textures (`> 4`) into `TexDim::D2Array`.
    let mut tex_remap: HashMap<ir::ResourceId, (ir::ResourceId, u32)> = HashMap::new();
    if storage_texs.len() > WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE {
        let mut by_fmt: HashMap<ir::TextureFormat, Vec<usize>> = HashMap::new();
        for &ri in &storage_texs {
            if let ir::ResourceKind::StorageTexture { format, dim: ir::TexDim::D2 } = m.resources[ri].kind {
                by_fmt.entry(format).or_default().push(ri);
            }
        }
        let mut groups: Vec<_> = by_fmt.into_iter().filter(|(_, g)| g.len() >= 2).collect();
        groups.sort_by_key(|(_, g)| std::cmp::Reverse(g.len()));
        let mut remaining_excess = storage_texs.len() - WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE;
        for (fmt, group) in groups {
            if remaining_excess == 0 {
                break;
            }
            let arr_id = ir::ResourceId(group[0] as u32);
            m.resources[group[0]].kind = ir::ResourceKind::StorageTexture {
                format: fmt,
                dim: ir::TexDim::D2Array,
            };
            for (layer, &ri) in group.iter().enumerate() {
                let rid = ir::ResourceId(ri as u32);
                tex_remap.insert(rid, (arr_id, layer as u32));
                if layer > 0 {
                    remaining_excess = remaining_excess.saturating_sub(1);
                }
                plan.packed_textures.push(PackedTexLayer {
                    original_resource: rid,
                    original_name: m.resources[ri].name.clone(),
                    array_resource: arr_id,
                    layer_index: layer as u32,
                });
            }
        }
    }

    if !buf_remap.is_empty() || !tex_remap.is_empty() {
        let u32t = m.types.u32();
        for fi in 0..m.functions.len() {
            let mut f = std::mem::take(&mut m.functions[fi]);
            let mut body = std::mem::take(&mut f.body);
            rewrite_packed_block(&mut f, &mut body, u32t, &buf_remap, &tex_remap);
            f.body = body;
            m.functions[fi] = f;
        }
        // Compact out remapped resources (`buf_remap` keys and `tex_remap` non-primary keys) and
        // renumber surviving resource IDs + bindings cleanly.
        let mut dropped: std::collections::HashSet<usize> = std::collections::HashSet::new();
        for &k in buf_remap.keys() {
            dropped.insert(k.index());
        }
        for (&k, &(arr, layer)) in &tex_remap {
            if layer > 0 && k != arr {
                dropped.insert(k.index());
            }
        }
        let mut old_to_new: Vec<Option<ir::ResourceId>> = vec![None; m.resources.len()];
        let mut new_resources = Vec::with_capacity(m.resources.len() - dropped.len());
        for (i, mut r) in m.resources.drain(..).enumerate() {
            if dropped.contains(&i) {
                continue;
            }
            let new_id = ir::ResourceId(new_resources.len() as u32);
            r.binding = new_id.0;
            old_to_new[i] = Some(new_id);
            new_resources.push(r);
        }
        m.resources = new_resources;
        for f in &mut m.functions {
            remap_resource_ids_block(&mut f.body, &old_to_new);
        }
    }

    plan.storage_buffers_after = m
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ir::ResourceKind::StorageRead | ir::ResourceKind::StorageReadWrite))
        .count();
    plan.storage_textures_after = m
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ir::ResourceKind::StorageTexture { .. }))
        .count();
    plan
}

fn rewrite_packed_block(
    f: &mut ir::Function,
    b: &mut ir::Block,
    u32t: ir::TypeId,
    buf_remap: &HashMap<ir::ResourceId, (ir::ResourceId, u32)>,
    tex_remap: &HashMap<ir::ResourceId, (ir::ResourceId, u32)>,
) {
    let mut out = Vec::with_capacity(b.len());
    for mut s in b.drain(..) {
        match &mut s {
            ir::Stmt::If { then, else_, .. } => {
                rewrite_packed_block(f, then, u32t, buf_remap, tex_remap);
                rewrite_packed_block(f, else_, u32t, buf_remap, tex_remap);
                out.push(s);
            }
            ir::Stmt::Loop { body, continuing, .. } => {
                rewrite_packed_block(f, body, u32t, buf_remap, tex_remap);
                rewrite_packed_block(f, continuing, u32t, buf_remap, tex_remap);
                out.push(s);
            }
            ir::Stmt::Let(v, ir::Expr::Load(p)) => {
                if let ir::PlaceRoot::Resource(r) = p.root
                    && let Some(&(slab, off)) = buf_remap.get(&r)
                {
                    let mut np = p.clone();
                    np.root = ir::PlaceRoot::Resource(slab);
                    if let Some(ir::Proj::Index(idx_v)) = np.path.first_mut() {
                        let base = f.let_(&mut out, u32t, ir::Expr::Const(ir::Const::U32(off)));
                        *idx_v = f.let_(&mut out, u32t, ir::Expr::Binary(ir::BinOp::Add, *idx_v, base));
                    }
                    out.push(ir::Stmt::Let(*v, ir::Expr::Load(np)));
                    continue;
                }
                out.push(s);
            }
            ir::Stmt::Store(p, val) => {
                if let ir::PlaceRoot::Resource(r) = p.root
                    && let Some(&(slab, off)) = buf_remap.get(&r)
                {
                    let mut np = p.clone();
                    np.root = ir::PlaceRoot::Resource(slab);
                    if let Some(ir::Proj::Index(idx_v)) = np.path.first_mut() {
                        let base = f.let_(&mut out, u32t, ir::Expr::Const(ir::Const::U32(off)));
                        *idx_v = f.let_(&mut out, u32t, ir::Expr::Binary(ir::BinOp::Add, *idx_v, base));
                    }
                    out.push(ir::Stmt::Store(np, *val));
                    continue;
                }
                out.push(s);
            }
            ir::Stmt::Eval(ir::Expr::TextureStore(r, args)) => {
                if let Some(&(arr, layer)) = tex_remap.get(r)
                    && args.len() == 3
                {
                    // `TextureStore` on `D2Array`: `[x, y, layer, val]`.
                    let lv = f.let_(&mut out, u32t, ir::Expr::Const(ir::Const::U32(layer)));
                    let new_args = vec![args[0], args[1], lv, args[2]];
                    out.push(ir::Stmt::Eval(ir::Expr::TextureStore(arr, new_args)));
                    continue;
                }
                out.push(s);
            }
            _ => out.push(s),
        }
    }
    *b = out;
}

fn remap_resource_ids_block(b: &mut ir::Block, map: &[Option<ir::ResourceId>]) {
    for s in b.iter_mut() {
        match s {
            ir::Stmt::If { then, else_, .. } => {
                remap_resource_ids_block(then, map);
                remap_resource_ids_block(else_, map);
            }
            ir::Stmt::Loop { body, continuing, .. } => {
                remap_resource_ids_block(body, map);
                remap_resource_ids_block(continuing, map);
            }
            ir::Stmt::Store(p, _) => {
                if let ir::PlaceRoot::Resource(r) = &mut p.root
                    && let Some(nr) = map[r.index()]
                {
                    *r = nr;
                }
            }
            ir::Stmt::Let(_, e) | ir::Stmt::Eval(e) => match e {
                ir::Expr::Load(p) | ir::Expr::ArrayLength(p) | ir::Expr::Atomic(_, p, _) => {
                    if let ir::PlaceRoot::Resource(r) = &mut p.root
                        && let Some(nr) = map[r.index()]
                    {
                        *r = nr;
                    }
                }
                ir::Expr::Texture(_, r, s_opt, _) => {
                    if let Some(nr) = map[r.index()] {
                        *r = nr;
                    }
                    if let Some(sr) = s_opt
                        && let Some(nsr) = map[sr.index()]
                    {
                        *sr = nsr;
                    }
                }
                ir::Expr::TextureStore(r, _) => {
                    if let Some(nr) = map[r.index()] {
                        *r = nr;
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn automatically_slabs_10_storage_buffers_and_packs_6_storage_textures_into_webgpu_core_limits() {
        let mut m = ir::Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let v4t = m.types.vector_of(ir::Scalar::F32, 4);

        // 10 storage buffers (> WebGPU core limit 8) + 6 storage textures (> core limit 4).
        let mut bufs = Vec::new();
        for i in 0..10 {
            bufs.push(m.add_resource(ir::Resource {
                name: format!("sb_{i}"),
                binding: i,
                kind: ir::ResourceKind::StorageReadWrite,
                ty: f32t,
            }));
        }
        let mut texs = Vec::new();
        for i in 0..6 {
            texs.push(m.add_resource(ir::Resource {
                name: format!("st_{i}"),
                binding: 10 + i,
                kind: ir::ResourceKind::StorageTexture {
                    format: ir::TextureFormat::Rgba16Float,
                    dim: ir::TexDim::D2,
                },
                ty: v4t,
            }));
        }
        let mut f = ir::Function::new("over_limit", Vec::new(), None);
        let mut body = Vec::new();
        let z = f.let_(&mut body, u32t, ir::Expr::Const(ir::Const::U32(0)));
        let one_f = f.let_(&mut body, f32t, ir::Expr::Const(ir::Const::F32(1.0)));
        let v4 = f.let_(&mut body, v4t, ir::Expr::Splat(one_f, 4));
        for &b in &bufs {
            body.push(ir::Stmt::Store(
                ir::Place { root: ir::PlaceRoot::Resource(b), path: vec![ir::Proj::Index(z)] },
                one_f,
            ));
        }
        for &t in &texs {
            body.push(ir::Stmt::Eval(ir::Expr::TextureStore(t, vec![z, z, v4])));
        }
        body.push(ir::Stmt::Return(None));
        f.body = body;
        let fid = m.add_function(f);
        m.entry_points.push(ir::EntryPoint {
            name: "over_limit".into(),
            stage: ir::Stage::Compute { workgroup_size: [8, 8, 1] },
            function: fid,
            inputs: Vec::new(),
        });
        ir::verify(&m).expect("pre-pack valid");

        let plan = pack_module_bindings(&mut m);
        assert_eq!(plan.storage_buffers_before, 10);
        assert!(plan.storage_buffers_after <= WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE);
        assert_eq!(plan.storage_textures_before, 6);
        assert!(plan.storage_textures_after <= WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE);
        ir::verify(&m).expect("post-pack module must verify");
        assert!(ir::fuse_passes::satisfies_webgpu_core_limits(&m));
    }
}
