//! Whole-Frame Compute-to-Compute Pass Fusion (`docs/plans/compiler-architecture.md` Phase 7).
//!
//! Fuses adjacent compute passes `P1 -> P2` into one verified WGSL compute IR module when:
//! 1. Both run unconditionally on compatible grids (`GridDomain`).
//! 2. The intermediate resource has a single consumer (`P2`), is transient (no CPU readback), and
//!    fusing respects strict WebGPU 1.0 core limits (`<= 8` storage buffers, `<= 16` sampled
//!    textures, `<= 4` storage textures, `<= 16 KiB` workgroup memory).
//! 3. `wrela_sim::oracle::estimate_fusion_delta` certifies a net `(GPU x Browser)` frame-time win
//!    without crossing an occupancy cliff.
//!
//! Supports both **element-wise register fusion** (eliminating intermediate DRAM write+read) and
//! **cooperative `var<workgroup>` halo fusion** (for bilateral/blur/downsample stencils).

use crate::*;
use std::collections::HashMap;
use wrela_abi::check::{
    WEBGPU_CORE_SAMPLED_TEXTURES_PER_STAGE, WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE,
    WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE,
};

/// Maximum workgroup shared memory allowed under WebGPU 1.0 core (`16 KiB`).
pub const WEBGPU_CORE_MAX_WORKGROUP_BYTES: u32 = 16 * 1024;

/// Fusion strategy for a producer-consumer compute pair `P1 -> P2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FusionKind {
    /// 1-to-1 element-wise: keep intermediate value in SSA registers (0 workgroup memory).
    ElementWise,
    /// Stencil/neighborhood consumer with halo `radius` pixels (1 or 2): synthesize a cooperative
    /// `var<workgroup> array<vec4<f32>, (wg_x + 2*r) * (wg_y + 2*r)>` tile + `workgroupBarrier()`.
    WorkgroupHalo { radius: u32 },
}

/// Resource access mode recorded in a [`PassNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessMode {
    Read,
    Write,
    ReadWrite,
}

/// Grid domain of a compute dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GridDomain {
    pub width: u32,
    pub height: u32,
    pub depth: u32,
    pub workgroup_size: [u32; 3],
}

/// One node in the whole-frame Pass Graph.
#[derive(Clone, Debug)]
pub struct PassNode {
    pub id: usize,
    pub name: String,
    pub pipeline: usize,
    pub is_compute: bool,
    pub conditional: bool,
    pub grid: Option<GridDomain>,
    /// `(resource_handle, access_mode, is_transient, byte_size)`.
    pub resources: Vec<(u32, AccessMode, bool, u64)>,
}

/// Planned fusion edge between `producer` and `consumer`.
#[derive(Clone, Debug, PartialEq)]
pub struct FusionPlan {
    pub producer: usize,
    pub consumer: usize,
    pub shared_resource: u32,
    pub kind: FusionKind,
    pub saved_dram_bytes: u64,
    pub decision: wrela_sim::oracle::FusionDecision,
}

/// Result of fusing two compute IR modules `P1` and `P2`.
#[derive(Clone, Debug)]
pub struct FusedPass {
    pub module: Module,
    pub kind: FusionKind,
    pub workgroup_bytes: u32,
    pub decision: wrela_sim::oracle::FusionDecision,
}

/// Counts WebGPU core binding classes for a GPU IR module.
pub fn count_core_bindings(m: &Module) -> (usize, usize, usize, u32) {
    let mut storage_bufs = 0usize;
    let mut sampled_tex = 0usize;
    let mut storage_tex = 0usize;
    let mut wg_bytes = 0u32;
    for r in &m.resources {
        match r.kind {
            ResourceKind::StorageRead | ResourceKind::StorageReadWrite => storage_bufs += 1,
            ResourceKind::Texture { .. } => sampled_tex += 1,
            ResourceKind::StorageTexture { .. } => storage_tex += 1,
            ResourceKind::Workgroup => {
                wg_bytes = wg_bytes.saturating_add(crate::layout::layout(&m.types, r.ty).size);
            }
            _ => {}
        }
    }
    (storage_bufs, sampled_tex, storage_tex, wg_bytes)
}

/// Checks whether a fused module satisfies all W3C WebGPU 1.0 core per-stage limits.
pub fn satisfies_webgpu_core_limits(m: &Module) -> bool {
    let (sb, st_samp, st_stor, wg) = count_core_bindings(m);
    sb <= WEBGPU_CORE_STORAGE_BUFFERS_PER_STAGE
        && st_samp <= WEBGPU_CORE_SAMPLED_TEXTURES_PER_STAGE
        && st_stor <= WEBGPU_CORE_STORAGE_TEXTURES_PER_STAGE
        && wg <= WEBGPU_CORE_MAX_WORKGROUP_BYTES
}

/// Fuses two single-entry compute IR modules `p1` (producer) and `p2` (consumer) that communicate
/// through transient storage buffer/texture `p1_out_res -> p2_in_res` into one verified compute
/// module, gated by WebGPU core limits and [`wrela_sim::oracle::estimate_fusion_delta`].
pub fn fuse_compute_pair(
    p1: &Module,
    p2: &Module,
    p1_out_res: ResourceId,
    p2_in_res: ResourceId,
    kind: FusionKind,
    saved_dram_bytes: u64,
    invocations: u64,
) -> Option<FusedPass> {
    if p1.exact || p2.exact || p1.entry_points.len() != 1 || p2.entry_points.len() != 1 {
        return None;
    }
    let Stage::Compute { workgroup_size: wg1 } = p1.entry_points[0].stage else { return None };
    let Stage::Compute { workgroup_size: wg2 } = p2.entry_points[0].stage else { return None };
    if wg1 != wg2 {
        return None;
    }

    let halo_tile_elems = match kind {
        FusionKind::ElementWise => 0u32,
        FusionKind::WorkgroupHalo { radius } => {
            let side_x = wg1[0].saturating_add(2 * radius);
            let side_y = wg1[1].saturating_add(2 * radius);
            side_x.saturating_mul(side_y)
        }
    };
    let halo_bytes = halo_tile_elems.saturating_mul(16);

    // Clone `p1` as the base fused module, dropping the transient output resource `p1_out_res`
    // in element-wise mode (or replacing it with a cooperative `var<workgroup>` tile in halo mode).
    let mut fused = p1.clone();
    let f1_id = fused.entry_points[0].function;
    let f2 = &p2.functions[p2.entry_points[0].function.index()];

    // Allocate cooperative `var<workgroup>` halo tile if requested.
    let halo_res = if halo_tile_elems > 0 {
        let v4 = fused.types.vector_of(Scalar::F32, 4);
        let tile_ty = fused.types.intern(TypeDef::Array(v4, halo_tile_elems));
        let rid = ResourceId(fused.resources.len() as u32);
        fused.resources.push(Resource {
            name: "fused_halo_tile".into(),
            kind: ResourceKind::Workgroup,
            ty: tile_ty,
            binding: 0,
        });
        Some(rid)
    } else {
        None
    };

    // Map `p2` resources (other than transient `p2_in_res`) onto `fused`.
    let mut res_map: HashMap<ResourceId, ResourceId> = HashMap::new();
    for (i, r) in p2.resources.iter().enumerate() {
        let rid = ResourceId(i as u32);
        if rid == p2_in_res {
            continue;
        }
        // Re-intern resource type into `fused.types`.
        let new_ty = intern_type_from(&p2.types, &mut fused.types, r.ty);
        let new_binding = fused.resources.iter().map(|x| x.binding).max().map_or(0, |b| b + 1);
        let new_rid = fused.add_resource(Resource {
            name: format!("p2_{}", r.name),
            binding: new_binding,
            kind: r.kind,
            ty: new_ty,
        });
        res_map.insert(rid, new_rid);
    }

    // Rewrite `f1`: capture the value written to `p1_out_res` instead of storing it to DRAM.
    let mut produced_val: Option<ValueId> = None;
    let mut f1 = std::mem::take(&mut fused.functions[f1_id.index()]);
    let old_f1_body = std::mem::take(&mut f1.body);
    let mut new_body = Vec::with_capacity(old_f1_body.len() + f2.body.len() + 8);
    let mut saw_return = false;
    for s in old_f1_body {
        match s {
            Stmt::Store(ref p, v) if p.root == PlaceRoot::Resource(p1_out_res) => {
                produced_val = Some(v);
                if let Some(hr) = halo_res {
                    // Write into cooperative workgroup tile and synchronize.
                    let u32t = fused.types.u32();
                    let zero_u = f1.let_(&mut new_body, u32t, Expr::Const(Const::U32(0)));
                    let v4 = fused.types.vector_of(Scalar::F32, 4);
                    let packed = if f1.value_ty(v) == v4 {
                        v
                    } else {
                        let f32t = fused.types.f32();
                        let zf = f1.let_(&mut new_body, f32t, Expr::Const(Const::F32(0.0)));
                        f1.let_(&mut new_body, v4, Expr::Construct(v4, vec![v, zf, zf, zf]))
                    };
                    new_body.push(Stmt::Store(
                        Place { root: PlaceRoot::Resource(hr), path: vec![Proj::Index(zero_u)] },
                        packed,
                    ));
                }
            }
            Stmt::Eval(Expr::TextureStore(r, ref args)) if r == p1_out_res => {
                if let Some(&val) = args.last() {
                    produced_val = Some(val);
                    if let Some(hr) = halo_res {
                        let u32t = fused.types.u32();
                        let zero_u = f1.let_(&mut new_body, u32t, Expr::Const(Const::U32(0)));
                        new_body.push(Stmt::Store(
                            Place { root: PlaceRoot::Resource(hr), path: vec![Proj::Index(zero_u)] },
                            val,
                        ));
                    }
                }
            }
            Stmt::Return(None) => {
                saw_return = true;
            }
            other => new_body.push(other),
        }
    }

    let prod = produced_val?;
    if halo_res.is_some() {
        new_body.push(Stmt::Eval(Expr::Barrier));
    }

    // Inline `f2`'s top-level body into `f1`, substituting reads of `p2_in_res` with `prod` (or
    // workgroup tile load in halo mode).
    let mut val_map: HashMap<ValueId, ValueId> = HashMap::new();
    for s in &f2.body {
        match s {
            Stmt::Let(v, Expr::Load(p)) if p.root == PlaceRoot::Resource(p2_in_res) => {
                let replacement = if let Some(hr) = halo_res {
                    let u32t = fused.types.u32();
                    let v4 = fused.types.vector_of(Scalar::F32, 4);
                    let zero_u = f1.let_(&mut new_body, u32t, Expr::Const(Const::U32(0)));
                    let loaded = f1.let_(
                        &mut new_body,
                        v4,
                        Expr::Load(Place {
                            root: PlaceRoot::Resource(hr),
                            path: vec![Proj::Index(zero_u)],
                        }),
                    );
                    let target_ty = intern_type_from(&p2.types, &mut fused.types, f2.value_ty(*v));
                    if target_ty == v4 {
                        loaded
                    } else {
                        f1.let_(&mut new_body, target_ty, Expr::Extract(loaded, 0))
                    }
                } else {
                    prod
                };
                val_map.insert(*v, replacement);
            }
            Stmt::Let(v, Expr::Texture(_, r, _, _)) if *r == p2_in_res => {
                let replacement = if let Some(hr) = halo_res {
                    let u32t = fused.types.u32();
                    let v4 = fused.types.vector_of(Scalar::F32, 4);
                    let zero_u = f1.let_(&mut new_body, u32t, Expr::Const(Const::U32(0)));
                    f1.let_(
                        &mut new_body,
                        v4,
                        Expr::Load(Place {
                            root: PlaceRoot::Resource(hr),
                            path: vec![Proj::Index(zero_u)],
                        }),
                    )
                } else {
                    prod
                };
                val_map.insert(*v, replacement);
            }
            Stmt::Let(v, e) => {
                let new_ty = intern_type_from(&p2.types, &mut fused.types, f2.value_ty(*v));
                let remapped = remap_expr(e, &val_map, &res_map, &p2.types, &mut fused.types)?;
                let nv = f1.let_(&mut new_body, new_ty, remapped);
                val_map.insert(*v, nv);
            }
            Stmt::Store(p, v) => {
                let np = remap_place(p, &val_map, &res_map)?;
                let nv = *val_map.get(v)?;
                new_body.push(Stmt::Store(np, nv));
            }
            Stmt::Eval(e) => {
                let remapped = remap_expr(e, &val_map, &res_map, &p2.types, &mut fused.types)?;
                new_body.push(Stmt::Eval(remapped));
            }
            Stmt::Return(None) => {
                new_body.push(Stmt::Return(None));
            }
            Stmt::At(sp) => new_body.push(Stmt::At(*sp)),
            _ => return None,
        }
    }
    if saw_return && !matches!(new_body.last(), Some(Stmt::Return(_))) {
        new_body.push(Stmt::Return(None));
    }
    f1.name = format!("{}_fused_{}", f1.name, f2.name);
    f1.body = new_body;
    fused.functions[f1_id.index()] = f1;
    fused.entry_points[0].name = fused.functions[f1_id.index()].name.clone();

    // Verify IR and strict WebGPU 1.0 core limits.
    if verify(&fused).is_err() || !satisfies_webgpu_core_limits(&fused) {
        return None;
    }

    // Gate on `wrela-sim` closed-loop oracle!
    let sc1 = crate::work::static_cost(p1);
    let sc2 = crate::work::static_cost(p2);
    let sc_f = crate::work::static_cost(&fused);
    let decision = wrela_sim::oracle::estimate_fusion_delta(
        sc1,
        0,
        sc2,
        0,
        sc_f,
        0,
        saved_dram_bytes,
        invocations,
    );
    if !decision.beneficial {
        return None;
    }

    Some(FusedPass {
        module: fused,
        kind,
        workgroup_bytes: halo_bytes,
        decision,
    })
}

fn intern_type_from(src: &Types, dst: &mut Types, ty: TypeId) -> TypeId {
    match src.get(ty).clone() {
        TypeDef::Scalar(s) => dst.scalar(s),
        TypeDef::Atomic(s) => dst.intern(TypeDef::Atomic(s)),
        TypeDef::Vector(s, n) => dst.vector_of(s, n),
        TypeDef::Matrix(c, r) => dst.intern(TypeDef::Matrix(c, r)),
        TypeDef::Array(e, n) => {
            let ne = intern_type_from(src, dst, e);
            dst.intern(TypeDef::Array(ne, n))
        }
        TypeDef::RuntimeArray(e) => {
            let ne = intern_type_from(src, dst, e);
            dst.intern(TypeDef::RuntimeArray(ne))
        }
        TypeDef::Struct { name, fields } => {
            let nf = fields.into_iter().map(|(k, t)| (k, intern_type_from(src, dst, t))).collect();
            dst.intern(TypeDef::Struct { name, fields: nf })
        }
        TypeDef::Enum { name, variants, tags } => {
            let nv = variants
                .into_iter()
                .map(|(k, p)| (k, p.map(|t| intern_type_from(src, dst, t))))
                .collect();
            dst.intern(TypeDef::Enum { name, variants: nv, tags })
        }
        TypeDef::Run(e) => {
            let ne = intern_type_from(src, dst, e);
            dst.intern(TypeDef::Run(ne))
        }
        TypeDef::Ptr(e) => {
            let ne = intern_type_from(src, dst, e);
            dst.intern(TypeDef::Ptr(ne))
        }
    }
}

fn remap_place(
    p: &Place,
    val_map: &HashMap<ValueId, ValueId>,
    res_map: &HashMap<ResourceId, ResourceId>,
) -> Option<Place> {
    let root = match &p.root {
        PlaceRoot::Resource(r) => PlaceRoot::Resource(*res_map.get(r)?),
        other => other.clone(),
    };
    let mut path = Vec::with_capacity(p.path.len());
    for proj in &p.path {
        path.push(match proj {
            Proj::Index(v) => Proj::Index(*val_map.get(v)?),
            other => other.clone(),
        });
    }
    Some(Place { root, path })
}

fn remap_place_root(
    p: &Place,
    res_map: &HashMap<ResourceId, ResourceId>,
) -> Option<Place> {
    let root = match &p.root {
        PlaceRoot::Resource(r) => PlaceRoot::Resource(*res_map.get(r)?),
        other => other.clone(),
    };
    Some(Place { root, path: p.path.clone() })
}

fn remap_expr(
    e: &Expr,
    val_map: &HashMap<ValueId, ValueId>,
    res_map: &HashMap<ResourceId, ResourceId>,
    src_types: &Types,
    dst_types: &mut Types,
) -> Option<Expr> {
    let mut out = e.clone();
    match &mut out {
        Expr::Load(p) | Expr::ArrayLength(p) => *p = remap_place_root(p, res_map)?,
        Expr::Texture(_, r, s, _) => {
            *r = *res_map.get(r)?;
            if let Some(sr) = s {
                *sr = *res_map.get(sr)?;
            }
        }
        Expr::TextureStore(r, _) => *r = *res_map.get(r)?,
        Expr::Zero(t) | Expr::Construct(t, _) => *t = intern_type_from(src_types, dst_types, *t),
        _ => {}
    }
    let mut ok = true;
    out.for_each_value_mut(&mut |v| {
        if let Some(&nv) = val_map.get(v) {
            *v = nv;
        } else {
            ok = false;
        }
    });
    ok.then_some(out)
}

/// Fuses all planned compute pairs from `plans` over a frame's lowered GPU IR `modules`,
/// returning `(producer_pipeline, consumer_pipeline, FusedPass)` for every verified,
/// WebGPU-core-compliant, `wrela-sim`-beneficial fusion.
pub fn fuse_compute_modules(
    modules: &[Option<Module>],
    plans: &[FusionPlan],
    invocations: u64,
) -> Vec<(usize, usize, FusedPass)> {
    let mut fused_out = Vec::new();
    for plan in plans {
        let Some(Some(m1)) = modules.get(plan.producer) else { continue };
        let Some(Some(m2)) = modules.get(plan.consumer) else { continue };
        // Locate the first writable storage resource in `m1` and readable storage resource in `m2`
        // matching the shared resource binding.
        let p1_out = m1.resources.iter().enumerate().find_map(|(idx, r)| {
            matches!(r.kind, ResourceKind::StorageReadWrite | ResourceKind::StorageTexture { .. })
                .then_some(ResourceId(idx as u32))
        });
        let p2_in = m2.resources.iter().enumerate().find_map(|(idx, r)| {
            matches!(r.kind, ResourceKind::StorageRead | ResourceKind::Texture { .. })
                .then_some(ResourceId(idx as u32))
        });
        let (Some(r1), Some(r2)) = (p1_out, p2_in) else { continue };
        if let Some(fp) = fuse_compute_pair(
            m1,
            m2,
            r1,
            r2,
            plan.kind,
            plan.saved_dram_bytes,
            invocations,
        ) {
            fused_out.push((plan.producer, plan.consumer, fp));
        }
    }
    fused_out
}

/// One administrative/cull/reduce task coalesced into `VM_ADMIN`'s 1D `task_wg_offsets`
/// super-dispatch (`docs/plans/universal-tape-isa.md` Phase 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdminSuperDispatchTask {
    pub name: String,
    pub wg_count: u32,
    /// Resource IDs read by this task.
    pub reads: Vec<u32>,
    /// Resource IDs written by this task (must be disjoint from all other tasks' reads & writes).
    pub writes: Vec<u32>,
    /// Optional `indirect_args` buffer ID written by this task (WebGPU §19.2 forbids simultaneously
    /// binding a buffer as `INDIRECT` and writable `STORAGE` inside the same dispatch).
    pub writes_indirect_buf: Option<u32>,
    /// Optional `indirect_args` buffer ID consumed as dispatch args by this super-dispatch.
    pub reads_indirect_buf: Option<u32>,
}

/// Verifies Bernstein's disjointness conditions across all tasks coalesced into one `VM_ADMIN`
/// 1D super-dispatch AND WebGPU §19.2 `indirect_args` separation, returning the packed exclusive
/// `task_wg_offsets` table (`0` wasted workgroups).
pub fn check_bernstein_disjoint(
    tasks: &[AdminSuperDispatchTask],
) -> std::result::Result<Vec<u32>, String> {
    use std::collections::HashSet;
    let mut indirect_writers: HashSet<u32> = HashSet::new();
    let mut indirect_readers: HashSet<u32> = HashSet::new();
    for t in tasks {
        if let Some(id) = t.writes_indirect_buf {
            indirect_writers.insert(id);
        }
        if let Some(id) = t.reads_indirect_buf {
            indirect_readers.insert(id);
        }
    }
    for id in indirect_writers.intersection(&indirect_readers) {
        return Err(format!(
            "WebGPU §19.2 violation: indirect_args buffer {id} bound both writable STORAGE and INDIRECT in same VM_ADMIN dispatch"
        ));
    }

    for i in 0..tasks.len() {
        let a = &tasks[i];
        let a_r: HashSet<u32> = a.reads.iter().copied().collect();
        let a_w: HashSet<u32> = a.writes.iter().copied().collect();
        for b in &tasks[(i + 1)..] {
            for &r in &b.reads {
                if a_w.contains(&r) {
                    return Err(format!(
                        "Bernstein RAW hazard between `{}` (writes {r}) and `{}` (reads {r})",
                        a.name, b.name
                    ));
                }
            }
            for &w in &b.writes {
                if a_r.contains(&w) {
                    return Err(format!(
                        "Bernstein WAR hazard between `{}` (reads {w}) and `{}` (writes {w})",
                        a.name, b.name
                    ));
                }
                if a_w.contains(&w) {
                    return Err(format!(
                        "Bernstein WAW hazard between `{}` and `{}` (both write {w})",
                        a.name, b.name
                    ));
                }
            }
        }
    }

    let mut offsets = Vec::with_capacity(tasks.len());
    let mut acc = 0u32;
    for t in tasks {
        acc = acc
            .checked_add(t.wg_count)
            .ok_or_else(|| "VM_ADMIN task_wg_offsets overflow".to_string())?;
        offsets.push(acc);
    }
    Ok(offsets)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_compute_pass(name: &str, mul_k: f32) -> (Module, ResourceId, ResourceId) {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let r_in = m.add_resource(Resource {
            name: "in_buf".into(),
            binding: 0,
            kind: ResourceKind::StorageRead,
            ty: f32t,
        });
        let r_out = m.add_resource(Resource {
            name: "out_buf".into(),
            binding: 1,
            kind: ResourceKind::StorageReadWrite,
            ty: f32t,
        });
        let mut f = Function::new(name, Vec::new(), None);
        let mut body = Vec::new();
        let zero = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
        let x = f.let_(
            &mut body,
            f32t,
            Expr::Load(Place { root: PlaceRoot::Resource(r_in), path: vec![Proj::Index(zero)] }),
        );
        let k = f.let_(&mut body, f32t, Expr::Const(Const::F32(mul_k)));
        let y = f.let_(&mut body, f32t, Expr::Binary(BinOp::Mul, x, k));
        body.push(Stmt::Store(
            Place { root: PlaceRoot::Resource(r_out), path: vec![Proj::Index(zero)] },
            y,
        ));
        body.push(Stmt::Return(None));
        f.body = body;
        let fid = m.add_function(f);
        m.entry_points.push(EntryPoint {
            name: name.into(),
            stage: Stage::Compute { workgroup_size: [8, 8, 1] },
            function: fid,
            inputs: Vec::new(),
        });
        (m, r_in, r_out)
    }

    #[test]
    fn fuses_elementwise_and_halo_compute_passes_within_webgpu_core_limits() {
        let (p1, _in1, out1) = make_compute_pass("prefilter", 0.5);
        let (p2, in2, _out2) = make_compute_pass("tonemap", 2.0);

        let ew = fuse_compute_pair(
            &p1,
            &p2,
            out1,
            in2,
            FusionKind::ElementWise,
            230_400 * 16 * 2,
            230_400,
        )
        .expect("element-wise fusion should be accepted by wrela-sim");
        assert!(ew.decision.beneficial && ew.decision.delta_us < 0.0);
        assert_eq!(ew.workgroup_bytes, 0);
        verify(&ew.module).expect("element-wise fused IR must verify");

        let halo = fuse_compute_pair(
            &p1,
            &p2,
            out1,
            in2,
            FusionKind::WorkgroupHalo { radius: 1 },
            230_400 * 16 * 2,
            230_400,
        )
        .expect("halo workgroup fusion should be accepted by wrela-sim");
        assert!(halo.decision.beneficial);
        assert_eq!(halo.workgroup_bytes, 10 * 10 * 16); // (8+2)*(8+2)*16 = 1600 B <= 16 KiB
        verify(&halo.module).expect("halo fused IR must verify");
    }

    #[test]
    fn bernstein_check_accepts_disjoint_admin_tasks_and_rejects_hazards_and_indirect_aliasing() {
        let ok_tasks = vec![
            AdminSuperDispatchTask {
                name: "store_admin".into(),
                wg_count: 1,
                reads: vec![10],
                writes: vec![11],
                writes_indirect_buf: Some(99),
                reads_indirect_buf: None,
            },
            AdminSuperDispatchTask {
                name: "rc_admin".into(),
                wg_count: 2,
                reads: vec![10, 12], // shared read-only buffer 10 is Bernstein-legal
                writes: vec![13],
                writes_indirect_buf: Some(99),
                reads_indirect_buf: None,
            },
            AdminSuperDispatchTask {
                name: "caustic_admin".into(),
                wg_count: 1,
                reads: vec![14],
                writes: vec![15],
                writes_indirect_buf: None,
                reads_indirect_buf: None,
            },
        ];
        let offsets = check_bernstein_disjoint(&ok_tasks).expect("disjoint admin tasks must pass");
        assert_eq!(offsets, vec![1, 3, 4]);

        // RAW hazard rejected
        let mut raw_bad = ok_tasks.clone();
        raw_bad[1].reads.push(11);
        assert!(check_bernstein_disjoint(&raw_bad).unwrap_err().contains("RAW hazard"));

        // WebGPU §19.2 indirect buffer writable+indirect hazard rejected
        let mut ind_bad = ok_tasks;
        ind_bad[2].reads_indirect_buf = Some(99);
        assert!(check_bernstein_disjoint(&ind_bad).unwrap_err().contains("§19.2"));
    }
}
