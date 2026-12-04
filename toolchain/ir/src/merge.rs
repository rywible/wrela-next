//! IR-level multi-entry GPU module merging.
//!
//! Combines compatible GPU [`Module`] pipelines into one multi-entry [`Module`] before WGSL
//! emission, structurally deduplicating:
//! - [`TypeDef`] structs, enums, arrays, and vectors via [`Types::intern`]
//! - Constant data tables ([`Module::data`]) by structural hash of `(remapped_ty, value)`
//! - Identical `@group(0) @binding(b)` resource declarations by `(binding, kind, remapped_ty)`
//! - Pure outlined helper functions (callees before callers) by structural IR hash
//! - Pipeline-overridable constants ([`Module::overrides`]), returning per-module override ID maps
//!
//! Replaces text-based WGSL prefix merging so the WGSL writer emits deduplicated, directly
//! minified standard WGSL in a single pass.

use crate::*;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};

/// Result of merging `N` GPU pipeline modules into one multi-entry [`Module`].
#[derive(Clone, Debug)]
pub struct MergedModule {
    pub module: Module,
    /// For each input module `i`, its entry point names in `module` (in that module's order).
    pub entry_points: Vec<Vec<String>>,
    /// For each input module `i`, mapping from its original override `@id` to the merged `@id`.
    pub override_ids: Vec<HashMap<u32, u32>>,
}

/// Merges `modules` into a single multi-entry GPU [`Module`] with structural deduplication of
/// types, constant tables, matching bindings, and helper functions.
pub fn merge_modules(modules: &[&Module]) -> MergedModule {
    let mut out = Module::default();
    let mut entry_points = Vec::with_capacity(modules.len());
    let mut override_ids = Vec::with_capacity(modules.len());

    let mut data_dedup: HashMap<[u8; 32], DataId> = HashMap::new();
    let mut resource_dedup: HashMap<(u32, u8, u64, TypeId), ResourceId> = HashMap::new();
    let mut helper_dedup: HashMap<[u8; 32], FuncId> = HashMap::new();
    let mut next_override_id: u32 = 0;

    for (slot, src) in modules.iter().enumerate() {
        out.strict |= src.strict;
        out.exact |= src.exact;
        out.rounded_sqrt |= src.rounded_sqrt;
        out.subgroups |= src.subgroups;

        // 1. Remap and deduplicate types.
        let type_map = remap_types(&src.types, &mut out.types);

        // 2. Remap and deduplicate constant data tables.
        let mut data_map = vec![DataId(0); src.data.len()];
        for (i, d) in src.data.iter().enumerate() {
            let new_ty = type_map[d.ty.index()];
            let new_val = remap_const_value(&d.value, &data_map);
            let hash = hash_data(new_ty, &new_val);
            let did = *data_dedup.entry(hash).or_insert_with(|| {
                out.add_data(Data { name: d.name.clone(), ty: new_ty, value: new_val })
            });
            data_map[i] = did;
        }

        // 3. Remap resources: share identical `@group(0) @binding(b)` declarations across entry
        //    points; keep `Private` and `Workgroup` declarations private to each source module so
        //    entry points never alias scratch/workgroup memory accidentally.
        let mut res_map = vec![ResourceId(0); src.resources.len()];
        for (i, r) in src.resources.iter().enumerate() {
            let new_ty = type_map[r.ty.index()];
            let rid = match r.kind {
                ResourceKind::Private | ResourceKind::Workgroup => out.add_resource(Resource {
                    name: format!("m{slot}_{}", r.name),
                    binding: r.binding,
                    kind: r.kind,
                    ty: new_ty,
                }),
                _ => {
                    let key = (r.binding, resource_kind_tag(r.kind), resource_kind_extra(r.kind), new_ty);
                    *resource_dedup.entry(key).or_insert_with(|| {
                        out.add_resource(Resource {
                            name: r.name.clone(),
                            binding: r.binding,
                            kind: r.kind,
                            ty: new_ty,
                        })
                    })
                }
            };
            res_map[i] = rid;
        }

        // 4. Remap pipeline overrides, assigning unique `@id`s per source module unless an identical
        //    `(id, ty, default)` was already declared in a single-module merge.
        let mut ov_map = vec![0u32; src.overrides.len()];
        let mut slot_ov_ids = HashMap::new();
        for (i, o) in src.overrides.iter().enumerate() {
            let merged_id = next_override_id;
            next_override_id += 1;
            let new_ty = type_map[o.ty.index()];
            let idx = out.add_override(Override {
                id: merged_id,
                name: format!("m{slot}_{}", o.name),
                ty: new_ty,
                default: o.default.clone(),
            });
            ov_map[i] = idx;
            slot_ov_ids.insert(o.id, merged_id);
        }
        override_ids.push(slot_ov_ids);

        // 5. Remap functions bottom-up (callees before callers) so identical helper functions
        //    deduplicate across pipelines by structural hash.
        let entry_funcs: HashSet<FuncId> = src.entry_points.iter().map(|e| e.function).collect();
        let order = topo_order(src);
        let mut func_map = vec![FuncId(0); src.functions.len()];

        for fid in order {
            let f = &src.functions[fid.index()];
            let remapped = remap_function(f, &type_map, &data_map, &res_map, &func_map, &ov_map);
            let is_entry = entry_funcs.contains(&fid);
            if !is_entry {
                let h = hash_function(&remapped);
                if let Some(&existing) = helper_dedup.get(&h) {
                    func_map[fid.index()] = existing;
                    continue;
                }
                let new_fid = out.add_function(remapped);
                helper_dedup.insert(h, new_fid);
                func_map[fid.index()] = new_fid;
            } else {
                let new_fid = out.add_function(remapped);
                func_map[fid.index()] = new_fid;
            }
        }

        // 6. Remap entry points with unique names `p{slot}_{ep.name}`.
        let mut slot_eps = Vec::with_capacity(src.entry_points.len());
        for ep in &src.entry_points {
            let ep_name = if modules.len() == 1 {
                ep.name.clone()
            } else {
                format!("p{slot}_{}", ident(&ep.name))
            };
            let new_stage = match &ep.stage {
                Stage::Compute { workgroup_size } => {
                    Stage::Compute { workgroup_size: *workgroup_size }
                }
                Stage::Vertex { varyings } => Stage::Vertex { varyings: varyings.clone() },
                Stage::Fragment { varyings, outputs, depth } => Stage::Fragment {
                    varyings: varyings.as_ref().map(|(t, vs)| (type_map[t.index()], vs.clone())),
                    outputs: outputs.clone(),
                    depth: depth.clone(),
                },
            };
            out.entry_points.push(EntryPoint {
                name: ep_name.clone(),
                stage: new_stage,
                function: func_map[ep.function.index()],
                inputs: ep.inputs.clone(),
            });
            slot_eps.push(ep_name);
        }
        entry_points.push(slot_eps);
    }

    MergedModule { module: out, entry_points, override_ids }
}

fn remap_types(src: &Types, dst: &mut Types) -> Vec<TypeId> {
    let mut map = Vec::new();
    for (_, def) in src.iter() {
        let new_def = match def {
            TypeDef::Scalar(s) => TypeDef::Scalar(*s),
            TypeDef::Vector(s, n) => TypeDef::Vector(*s, *n),
            TypeDef::Matrix(c, r) => TypeDef::Matrix(*c, *r),
            TypeDef::Array(e, n) => TypeDef::Array(map[e.index()], *n),
            TypeDef::RuntimeArray(e) => TypeDef::RuntimeArray(map[e.index()]),
            TypeDef::Atomic(s) => TypeDef::Atomic(*s),
            TypeDef::Struct { name, fields } => TypeDef::Struct {
                name: name.clone(),
                fields: fields.iter().map(|(fnm, ft)| (fnm.clone(), map[ft.index()])).collect(),
            },
            TypeDef::Enum { name, variants, tags } => TypeDef::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|(vn, pt)| (vn.clone(), pt.map(|t| map[t.index()])))
                    .collect(),
                tags: tags.clone(),
            },
            TypeDef::Run(e) => TypeDef::Run(map[e.index()]),
            TypeDef::Ptr(e) => TypeDef::Ptr(map[e.index()]),
        };
        map.push(dst.intern(new_def));
    }
    map
}

fn remap_const_value(v: &ConstValue, data_map: &[DataId]) -> ConstValue {
    match v {
        ConstValue::Scalar(c) => ConstValue::Scalar(c.clone()),
        ConstValue::Parts(ps) => {
            ConstValue::Parts(ps.iter().map(|p| remap_const_value(p, data_map)).collect())
        }
        ConstValue::Variant(k, p) => {
            ConstValue::Variant(*k, p.as_ref().map(|x| Box::new(remap_const_value(x, data_map))))
        }
        ConstValue::Bytes(bs) => ConstValue::Bytes(bs.clone()),
        ConstValue::Addr(d) => ConstValue::Addr(data_map[d.index()]),
    }
}

fn topo_order(m: &Module) -> Vec<FuncId> {
    fn dfs(m: &Module, f: FuncId, seen: &mut [bool], order: &mut Vec<FuncId>) {
        if seen[f.index()] {
            return;
        }
        seen[f.index()] = true;
        for g in visit::calls(&m.functions[f.index()].body) {
            dfs(m, g, seen, order);
        }
        order.push(f);
    }
    let mut seen = vec![false; m.functions.len()];
    let mut order = Vec::with_capacity(m.functions.len());
    for e in &m.entry_points {
        dfs(m, e.function, &mut seen, &mut order);
    }
    order
}

fn remap_function(
    f: &Function,
    type_map: &[TypeId],
    data_map: &[DataId],
    res_map: &[ResourceId],
    func_map: &[FuncId],
    ov_map: &[u32],
) -> Function {
    let mut out = Function {
        name: f.name.clone(),
        params: f
            .params
            .iter()
            .map(|p| Param {
                name: p.name.clone(),
                ty: type_map[p.ty.index()],
                by_ref: p.by_ref,
                mutable: p.mutable,
            })
            .collect(),
        ret: f.ret.map(|t| type_map[t.index()]),
        ret_ref: f.ret_ref,
        values: f.values.iter().map(|t| type_map[t.index()]).collect(),
        locals: f
            .locals
            .iter()
            .map(|l| LocalDecl { name: l.name.clone(), ty: type_map[l.ty.index()] })
            .collect(),
        body: Vec::with_capacity(f.body.len()),
        counted: f.counted,
        interval: f.interval,
        known: f.known,
        relaxable: f.relaxable,
        budget: f.budget,
    };
    out.body = remap_block(&f.body, type_map, data_map, res_map, func_map, ov_map);
    out
}

fn remap_block(
    b: &[Stmt],
    tm: &[TypeId],
    dm: &[DataId],
    rm: &[ResourceId],
    fm: &[FuncId],
    om: &[u32],
) -> Block {
    b.iter()
        .map(|s| match s {
            Stmt::Let(v, e) => Stmt::Let(*v, remap_expr(e, tm, dm, rm, fm, om)),
            Stmt::Eval(e) => Stmt::Eval(remap_expr(e, tm, dm, rm, fm, om)),
            Stmt::Store(p, v) => Stmt::Store(remap_place(p, dm, rm), *v),
            Stmt::If { cond, then, else_, results } => Stmt::If {
                cond: *cond,
                then: remap_block(then, tm, dm, rm, fm, om),
                else_: remap_block(else_, tm, dm, rm, fm, om),
                results: results.clone(),
            },
            Stmt::Loop { iter_args, body, continuing, results } => Stmt::Loop {
                iter_args: iter_args.clone(),
                body: remap_block(body, tm, dm, rm, fm, om),
                continuing: remap_block(continuing, tm, dm, rm, fm, om),
                results: results.clone(),
            },
            Stmt::Yield(vs) => Stmt::Yield(vs.clone()),
            Stmt::Break(vs) => Stmt::Break(vs.clone()),
            Stmt::Continue(vs) => Stmt::Continue(vs.clone()),
            Stmt::Return(v) => Stmt::Return(*v),
            Stmt::Trap => Stmt::Trap,
            Stmt::At(sp) => Stmt::At(*sp),
        })
        .collect()
}

fn remap_place(p: &Place, dm: &[DataId], rm: &[ResourceId]) -> Place {
    let root = match p.root {
        PlaceRoot::Local(l) => PlaceRoot::Local(l),
        PlaceRoot::Param(i) => PlaceRoot::Param(i),
        PlaceRoot::Resource(r) => PlaceRoot::Resource(rm[r.index()]),
        PlaceRoot::Data(d) => PlaceRoot::Data(dm[d.index()]),
        PlaceRoot::Ptr(v) => PlaceRoot::Ptr(v),
    };
    Place { root, path: p.path.clone() }
}

fn remap_expr(
    e: &Expr,
    tm: &[TypeId],
    dm: &[DataId],
    rm: &[ResourceId],
    fm: &[FuncId],
    om: &[u32],
) -> Expr {
    match e {
        Expr::Const(c) => Expr::Const(c.clone()),
        Expr::Zero(t) => Expr::Zero(tm[t.index()]),
        Expr::Load(p) => Expr::Load(remap_place(p, dm, rm)),
        Expr::Unary(op, x) => Expr::Unary(*op, *x),
        Expr::Binary(op, a, b) => Expr::Binary(*op, *a, *b),
        Expr::Builtin(b, xs) => Expr::Builtin(*b, xs.clone()),
        Expr::Call(g, args) => Expr::Call(
            fm[g.index()],
            args.iter()
                .map(|a| match a {
                    Arg::Value(v) => Arg::Value(*v),
                    Arg::Place(p) => Arg::Place(remap_place(p, dm, rm)),
                })
                .collect(),
        ),
        Expr::Construct(t, xs) => Expr::Construct(tm[t.index()], xs.clone()),
        Expr::Variant(t, k, p) => Expr::Variant(tm[t.index()], *k, *p),
        Expr::Extract(x, i) => Expr::Extract(*x, *i),
        Expr::ExtractDyn(x, i) => Expr::ExtractDyn(*x, *i),
        Expr::Splat(x, n) => Expr::Splat(*x, *n),
        Expr::Swizzle(x, cs) => Expr::Swizzle(*x, cs.clone()),
        Expr::Convert(x, s) => Expr::Convert(*x, *s),
        Expr::Bitcast(x, s) => Expr::Bitcast(*x, *s),
        Expr::Select { cond, if_true, if_false } => {
            Expr::Select { cond: *cond, if_true: *if_true, if_false: *if_false }
        }
        Expr::Run(p) => Expr::Run(remap_place(p, dm, rm)),
        Expr::Addr(p) => Expr::Addr(remap_place(p, dm, rm)),
        Expr::Host(op, xs) => Expr::Host(op.clone(), xs.clone()),
        Expr::Mem(op, xs) => Expr::Mem(*op, xs.clone()),
        Expr::ArrayLength(p) => Expr::ArrayLength(remap_place(p, dm, rm)),
        Expr::Texture(op, tex, smp, xs) => {
            Expr::Texture(*op, rm[tex.index()], smp.map(|s| rm[s.index()]), xs.clone())
        }
        Expr::TextureStore(tex, xs) => Expr::TextureStore(rm[tex.index()], xs.clone()),
        Expr::Atomic(op, p, xs) => Expr::Atomic(*op, remap_place(p, dm, rm), xs.clone()),
        Expr::Subgroup(op, xs) => Expr::Subgroup(*op, xs.clone()),
        Expr::Barrier => Expr::Barrier,
        Expr::Discard => Expr::Discard,
        Expr::Override(i) => Expr::Override(om[*i as usize]),
        Expr::EntryInput(i) => Expr::EntryInput(*i),
        Expr::Param(i) => Expr::Param(*i),
    }
}

fn resource_kind_tag(k: ResourceKind) -> u8 {
    match k {
        ResourceKind::Uniform { storage: false } => 0,
        ResourceKind::Uniform { storage: true } => 1,
        ResourceKind::StorageRead => 2,
        ResourceKind::StorageReadWrite => 3,
        ResourceKind::Private => 4,
        ResourceKind::Workgroup => 5,
        ResourceKind::Texture { .. } => 6,
        ResourceKind::StorageTexture { .. } => 7,
        ResourceKind::Sampler { comparison: false } => 8,
        ResourceKind::Sampler { comparison: true } => 9,
    }
}

fn resource_kind_extra(k: ResourceKind) -> u64 {
    match k {
        ResourceKind::Texture { depth, dim, format } => {
            (u64::from(depth) << 16) | ((dim as u64) << 8) | (format as u64)
        }
        ResourceKind::StorageTexture { dim, format } => ((dim as u64) << 8) | (format as u64),
        _ => 0,
    }
}

fn hash_data(ty: TypeId, val: &ConstValue) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(ty.0.to_le_bytes());
    feed_const_value(&mut h, val);
    h.finalize().into()
}

fn feed_const_value(h: &mut Sha256, v: &ConstValue) {
    match v {
        ConstValue::Scalar(c) => {
            h.update([0]);
            feed_const(h, c);
        }
        ConstValue::Parts(ps) => {
            h.update([1]);
            h.update((ps.len() as u32).to_le_bytes());
            for p in ps {
                feed_const_value(h, p);
            }
        }
        ConstValue::Variant(k, p) => {
            h.update([2]);
            h.update(k.to_le_bytes());
            match p {
                Some(x) => {
                    h.update([1]);
                    feed_const_value(h, x);
                }
                None => h.update([0]),
            }
        }
        ConstValue::Bytes(bs) => {
            h.update([3]);
            h.update((bs.len() as u32).to_le_bytes());
            h.update(bs);
        }
        ConstValue::Addr(d) => {
            h.update([4]);
            h.update(d.0.to_le_bytes());
        }
    }
}

fn feed_const(h: &mut Sha256, c: &Const) {
    match c {
        Const::Bool(b) => h.update([0, u8::from(*b)]),
        Const::I32(x) => {
            h.update([1]);
            h.update(x.to_le_bytes());
        }
        Const::U32(x) => {
            h.update([2]);
            h.update(x.to_le_bytes());
        }
        Const::I64(x) => {
            h.update([3]);
            h.update(x.to_le_bytes());
        }
        Const::U64(x) => {
            h.update([4]);
            h.update(x.to_le_bytes());
        }
        Const::Small(s, x) => {
            h.update([5, *s as u8]);
            h.update(x.to_le_bytes());
        }
        Const::F16(x) => {
            h.update([6]);
            h.update(x.to_bits().to_le_bytes());
        }
        Const::F32(x) => {
            h.update([7]);
            h.update(x.to_bits().to_le_bytes());
        }
        Const::F64(x) => {
            h.update([8]);
            h.update(x.to_bits().to_le_bytes());
        }
    }
}

/// Structural hash of a remapped helper function (ignoring names and source spans `Stmt::At`).
fn hash_function(f: &Function) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update((f.params.len() as u32).to_le_bytes());
    for p in &f.params {
        h.update(p.ty.0.to_le_bytes());
        h.update([u8::from(p.by_ref), u8::from(p.mutable)]);
    }
    match f.ret {
        Some(t) => {
            h.update([1]);
            h.update(t.0.to_le_bytes());
        }
        None => h.update([0]),
    }
    h.update((f.values.len() as u32).to_le_bytes());
    for t in &f.values {
        h.update(t.0.to_le_bytes());
    }
    h.update((f.locals.len() as u32).to_le_bytes());
    for l in &f.locals {
        h.update(l.ty.0.to_le_bytes());
    }
    feed_block(&mut h, &f.body);
    h.finalize().into()
}

fn feed_block(h: &mut Sha256, b: &[Stmt]) {
    let count = b.iter().filter(|s| !matches!(s, Stmt::At(_))).count() as u32;
    h.update(count.to_le_bytes());
    for s in b {
        match s {
            Stmt::At(_) => {}
            Stmt::Let(v, e) => {
                h.update([1]);
                h.update(v.0.to_le_bytes());
                feed_expr(h, e);
            }
            Stmt::Eval(e) => {
                h.update([2]);
                feed_expr(h, e);
            }
            Stmt::Store(p, v) => {
                h.update([3]);
                feed_place(h, p);
                h.update(v.0.to_le_bytes());
            }
            Stmt::If { cond, then, else_, results } => {
                h.update([4]);
                h.update(cond.0.to_le_bytes());
                h.update((results.len() as u32).to_le_bytes());
                for r in results {
                    h.update(r.0.to_le_bytes());
                }
                feed_block(h, then);
                feed_block(h, else_);
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                h.update([5]);
                h.update((iter_args.len() as u32).to_le_bytes());
                for (init, param) in iter_args {
                    h.update(init.0.to_le_bytes());
                    h.update(param.0.to_le_bytes());
                }
                h.update((results.len() as u32).to_le_bytes());
                for r in results {
                    h.update(r.0.to_le_bytes());
                }
                feed_block(h, body);
                feed_block(h, continuing);
            }
            Stmt::Break(vs) => {
                h.update([6]);
                h.update((vs.len() as u32).to_le_bytes());
                for v in vs {
                    h.update(v.0.to_le_bytes());
                }
            }
            Stmt::Continue(vs) => {
                h.update([7]);
                h.update((vs.len() as u32).to_le_bytes());
                for v in vs {
                    h.update(v.0.to_le_bytes());
                }
            }
            Stmt::Yield(vs) => {
                h.update([10]);
                h.update((vs.len() as u32).to_le_bytes());
                for v in vs {
                    h.update(v.0.to_le_bytes());
                }
            }
            Stmt::Return(v) => {
                h.update([8]);
                match v {
                    Some(v) => {
                        h.update([1]);
                        h.update(v.0.to_le_bytes());
                    }
                    None => h.update([0]),
                }
            }
            Stmt::Trap => h.update([9]),
        }
    }
}

fn feed_place(h: &mut Sha256, p: &Place) {
    match p.root {
        PlaceRoot::Local(l) => {
            h.update([0]);
            h.update(l.0.to_le_bytes());
        }
        PlaceRoot::Param(i) => {
            h.update([1]);
            h.update(i.to_le_bytes());
        }
        PlaceRoot::Resource(r) => {
            h.update([2]);
            h.update(r.0.to_le_bytes());
        }
        PlaceRoot::Data(d) => {
            h.update([3]);
            h.update(d.0.to_le_bytes());
        }
        PlaceRoot::Ptr(v) => {
            h.update([4]);
            h.update(v.0.to_le_bytes());
        }
    }
    h.update((p.path.len() as u32).to_le_bytes());
    for proj in &p.path {
        match proj {
            Proj::Field(k) => {
                h.update([0]);
                h.update(k.to_le_bytes());
            }
            Proj::Comp(c) => h.update([1, *c]),
            Proj::Index(v) => {
                h.update([2]);
                h.update(v.0.to_le_bytes());
            }
        }
    }
}

fn feed_expr(h: &mut Sha256, e: &Expr) {
    let tag: u8 = match e {
        Expr::Const(_) => 0,
        Expr::Zero(_) => 1,
        Expr::Load(_) => 2,
        Expr::Unary(..) => 3,
        Expr::Binary(..) => 4,
        Expr::Builtin(..) => 5,
        Expr::Call(..) => 6,
        Expr::Construct(..) => 7,
        Expr::Variant(..) => 8,
        Expr::Extract(..) => 9,
        Expr::ExtractDyn(..) => 10,
        Expr::Splat(..) => 11,
        Expr::Swizzle(..) => 12,
        Expr::Convert(..) => 13,
        Expr::Bitcast(..) => 14,
        Expr::Select { .. } => 15,
        Expr::Run(_) => 16,
        Expr::Addr(_) => 17,
        Expr::Host(..) => 18,
        Expr::Mem(..) => 19,
        Expr::ArrayLength(_) => 20,
        Expr::Texture(..) => 21,
        Expr::TextureStore(..) => 22,
        Expr::Atomic(..) => 23,
        Expr::Subgroup(..) => 24,
        Expr::Barrier => 25,
        Expr::Discard => 26,
        Expr::Override(_) => 27,
        Expr::EntryInput(_) => 28,
        Expr::Param(_) => 29,
    };
    h.update([tag]);
    match e {
        Expr::Const(c) => feed_const(h, c),
        Expr::Zero(t) => h.update(t.0.to_le_bytes()),
        Expr::Load(p) | Expr::Run(p) | Expr::Addr(p) | Expr::ArrayLength(p) => feed_place(h, p),
        Expr::Unary(op, x) => {
            h.update([*op as u8]);
            h.update(x.0.to_le_bytes());
        }
        Expr::Binary(op, a, b) => {
            h.update([*op as u8]);
            h.update(a.0.to_le_bytes());
            h.update(b.0.to_le_bytes());
        }
        Expr::Builtin(b, xs) => {
            h.update([*b as u8]);
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Call(g, args) => {
            h.update(g.0.to_le_bytes());
            h.update((args.len() as u32).to_le_bytes());
            for a in args {
                match a {
                    Arg::Value(v) => {
                        h.update([0]);
                        h.update(v.0.to_le_bytes());
                    }
                    Arg::Place(p) => {
                        h.update([1]);
                        feed_place(h, p);
                    }
                }
            }
        }
        Expr::Construct(t, xs) => {
            h.update(t.0.to_le_bytes());
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Variant(t, k, p) => {
            h.update(t.0.to_le_bytes());
            h.update(k.to_le_bytes());
            match p {
                Some(v) => {
                    h.update([1]);
                    h.update(v.0.to_le_bytes());
                }
                None => h.update([0]),
            }
        }
        Expr::Extract(x, i) => {
            h.update(x.0.to_le_bytes());
            h.update(i.to_le_bytes());
        }
        Expr::ExtractDyn(x, i) => {
            h.update(x.0.to_le_bytes());
            h.update(i.0.to_le_bytes());
        }
        Expr::Splat(x, n) => {
            h.update(x.0.to_le_bytes());
            h.update([*n]);
        }
        Expr::Swizzle(x, cs) => {
            h.update(x.0.to_le_bytes());
            h.update((cs.len() as u32).to_le_bytes());
            h.update(cs);
        }
        Expr::Convert(x, s) | Expr::Bitcast(x, s) => {
            h.update(x.0.to_le_bytes());
            h.update([*s as u8]);
        }
        Expr::Select { cond, if_true, if_false } => {
            h.update(cond.0.to_le_bytes());
            h.update(if_true.0.to_le_bytes());
            h.update(if_false.0.to_le_bytes());
        }
        Expr::Host(_, xs) | Expr::Mem(_, xs) => {
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Texture(op, t, s, xs) => {
            match op {
                TextureOp::Sample => h.update([0]),
                TextureOp::SampleLevel => h.update([1]),
                TextureOp::SampleGrad => h.update([2]),
                TextureOp::SampleBias => h.update([3]),
                TextureOp::SampleCompare => h.update([4]),
                TextureOp::SampleCompareLevel => h.update([5]),
                TextureOp::Load => h.update([6]),
                TextureOp::Gather(c) => h.update([7, *c]),
                TextureOp::GatherCompare => h.update([8]),
                TextureOp::Width => h.update([9]),
                TextureOp::Height => h.update([10]),
                TextureOp::Depth => h.update([11]),
                TextureOp::Layers => h.update([12]),
                TextureOp::Levels => h.update([13]),
            }
            h.update(t.0.to_le_bytes());
            match s {
                Some(s) => {
                    h.update([1]);
                    h.update(s.0.to_le_bytes());
                }
                None => h.update([0]),
            }
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::TextureStore(t, xs) => {
            h.update(t.0.to_le_bytes());
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Atomic(op, p, xs) => {
            h.update([*op as u8]);
            feed_place(h, p);
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Subgroup(op, xs) => {
            h.update([*op as u8]);
            h.update((xs.len() as u32).to_le_bytes());
            for x in xs {
                h.update(x.0.to_le_bytes());
            }
        }
        Expr::Barrier | Expr::Discard => {}
        Expr::Override(i) | Expr::EntryInput(i) | Expr::Param(i) => h.update(i.to_le_bytes()),
    }
}

/// Converts a WGSL override-eligible scalar IR constant into its WebGPU `f64` override value.
fn const_to_override_f64(c: &Const) -> Option<(Scalar, f64)> {
    match *c {
        Const::Bool(b) => Some((Scalar::Bool, if b { 1.0 } else { 0.0 })),
        Const::I32(v) => Some((Scalar::I32, f64::from(v))),
        Const::U32(v) => Some((Scalar::U32, f64::from(v))),
        Const::F32(v) if v.is_finite() => Some((Scalar::F32, f64::from(v))),
        _ => None,
    }
}

/// Checks if two GPU IR modules `base` and `variant` are structurally identical except for
/// differing scalar/bool `Expr::Const` values (and identical resource bindings, entry point
/// stages, types, and control flow). When they match, returns a shared parameterized `Module`
/// whose differing constants are replaced by `@id(k) override` declarations, plus the override
/// maps `(id, value)` for `base` and `variant`.
pub fn collapse_const_variants(
    base: &Module,
    variant: &Module,
) -> Option<(Module, Vec<(u32, f64)>, Vec<(u32, f64)>)> {
    if base.exact != variant.exact
        || base.strict != variant.strict
        || base.functions.len() != variant.functions.len()
        || base.entry_points.len() != variant.entry_points.len()
        || base.resources.len() != variant.resources.len()
        || base.data.len() != variant.data.len()
        || base.overrides.len() != variant.overrides.len()
    {
        return None;
    }
    for (r0, r1) in base.resources.iter().zip(&variant.resources) {
        if r0.binding != r1.binding
            || r0.kind != r1.kind
            || base.types.display(r0.ty) != variant.types.display(r1.ty)
        {
            return None;
        }
    }
    for (e0, e1) in base.entry_points.iter().zip(&variant.entry_points) {
        if e0.stage != e1.stage || e0.function != e1.function || e0.inputs != e1.inputs {
            return None;
        }
    }

    let mut out = base.clone();
    let mut base_ovs: Vec<(u32, f64)> = Vec::new();
    let mut var_ovs: Vec<(u32, f64)> = Vec::new();
    let mut next_id = out.overrides.iter().map(|o| o.id).max().map_or(0, |m| m + 1);

    #[allow(clippy::too_many_arguments)]
    fn diff_block(
        b0: &mut Block,
        b1: &Block,
        out_overrides: &mut Vec<Override>,
        base_ovs: &mut Vec<(u32, f64)>,
        var_ovs: &mut Vec<(u32, f64)>,
        next_id: &mut u32,
        types: &Types,
        f: &Function,
    ) -> bool {
        if b0.len() != b1.len() {
            return false;
        }
        for (s0, s1) in b0.iter_mut().zip(b1.iter()) {
            match (s0, s1) {
                (Stmt::Let(v0, e0), Stmt::Let(v1, Expr::Const(c1)))
                    if *v0 == *v1 && matches!(e0, Expr::Const(_)) =>
                {
                    let Expr::Const(c0) = e0 else { unreachable!() };
                    if c0 != c1 {
                        let Some((sc0, f0)) = const_to_override_f64(c0) else { return false };
                        let Some((sc1, f1)) = const_to_override_f64(c1) else { return false };
                        if sc0 != sc1 {
                            return false;
                        }
                        let ty = f.value_ty(*v0);
                        if !matches!(types.get(ty), TypeDef::Scalar(s) if *s == sc0) {
                            return false;
                        }
                        let ov_id = *next_id;
                        *next_id += 1;
                        let ov_idx = out_overrides.len() as u32;
                        out_overrides.push(Override {
                            name: format!("ov_c{ov_id}"),
                            id: ov_id,
                            ty,
                            default: c0.clone(),
                        });
                        base_ovs.push((ov_id, f0));
                        var_ovs.push((ov_id, f1));
                        *e0 = Expr::Override(ov_idx);
                    }
                }
                (
                    Stmt::If { cond: c0, then: t0, else_: e0, results: r0 },
                    Stmt::If { cond: c1, then: t1, else_: e1, results: r1 },
                ) if c0 == c1 && r0 == r1 => {
                    if !diff_block(t0, t1, out_overrides, base_ovs, var_ovs, next_id, types, f)
                        || !diff_block(e0, e1, out_overrides, base_ovs, var_ovs, next_id, types, f)
                    {
                        return false;
                    }
                }
                (
                    Stmt::Loop { iter_args: ia0, body: bd0, continuing: ct0, results: r0 },
                    Stmt::Loop { iter_args: ia1, body: bd1, continuing: ct1, results: r1 },
                ) if ia0 == ia1 && r0 == r1 => {
                    if !diff_block(bd0, bd1, out_overrides, base_ovs, var_ovs, next_id, types, f)
                        || !diff_block(ct0, ct1, out_overrides, base_ovs, var_ovs, next_id, types, f)
                    {
                        return false;
                    }
                }
                (a, b) if *a == *b => {}
                _ => return false,
            }
        }
        true
    }

    for (fi, f1) in variant.functions.iter().enumerate() {
        let mut f0 = std::mem::take(&mut out.functions[fi]);
        if f0.params.len() != f1.params.len()
            || f0.values.len() != f1.values.len()
            || f0.locals.len() != f1.locals.len()
        {
            return None;
        }
        let mut body0 = std::mem::take(&mut f0.body);
        let ok = diff_block(
            &mut body0,
            &f1.body,
            &mut out.overrides,
            &mut base_ovs,
            &mut var_ovs,
            &mut next_id,
            &out.types,
            &f0,
        );
        f0.body = body0;
        out.functions[fi] = f0;
        if !ok {
            return None;
        }
    }
    if base_ovs.is_empty() || crate::verify(&out).is_err() {
        return None;
    }
    Some((out, base_ovs, var_ovs))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merges_modules_and_deduplicates_helpers_types_and_data() {
        let make = |ep_name: &str, binding: u32| {
            let mut m = Module::default();
            let f32t = m.types.f32();
            let st = m.types.intern(TypeDef::Struct {
                name: "Pair".into(),
                fields: vec![("a".into(), f32t), ("b".into(), f32t)],
            });
            let arr = m.types.intern(TypeDef::Array(f32t, 2));
            let did = m.add_data(Data {
                name: "lut".into(),
                ty: arr,
                value: ConstValue::Parts(vec![
                    ConstValue::Scalar(Const::F32(1.0)),
                    ConstValue::Scalar(Const::F32(2.0)),
                ]),
            });
            let mut helper = Function::new("sq", vec![Param::value("x", f32t)], Some(f32t));
            let mut hb = Vec::new();
            let px = helper.let_(&mut hb, f32t, Expr::Param(0));
            let r = helper.let_(&mut hb, f32t, Expr::Binary(BinOp::Mul, px, px));
            hb.push(Stmt::Return(Some(r)));
            helper.body = hb;
            let hfid = m.add_function(helper);

            let res = m.add_resource(Resource {
                name: "out".into(),
                binding,
                kind: ResourceKind::StorageReadWrite,
                ty: f32t,
            });
            let mut ep = Function::new(ep_name, Vec::new(), None);
            let mut eb = Vec::new();
            let z = ep.let_(&mut eb, m.types.u32(), Expr::Const(Const::U32(0)));
            let c = ep.let_(&mut eb, f32t, Expr::Load(Place::root(PlaceRoot::Data(did)).with(Proj::Index(z))));
            let _unused = st;
            let sq = ep.let_(&mut eb, f32t, Expr::Call(hfid, vec![Arg::Value(c)]));
            eb.push(Stmt::Store(Place::root(PlaceRoot::Resource(res)).with(Proj::Index(z)), sq));
            ep.body = eb;
            let efid = m.add_function(ep);
            m.entry_points.push(EntryPoint {
                name: ep_name.into(),
                stage: Stage::Compute { workgroup_size: [1, 1, 1] },
                function: efid,
                inputs: Vec::new(),
            });
            m
        };

        let m0 = make("k0", 0);
        let m1 = make("k1", 0);
        let merged = merge_modules(&[&m0, &m1]);
        assert_eq!(merged.module.entry_points.len(), 2);
        // Helper `sq`, constant `lut`, and `@binding(0) out` should each be deduplicated to 1!
        assert_eq!(merged.module.functions.len(), 3, "1 shared helper + 2 entries");
        assert_eq!(merged.module.data.len(), 1, "shared constant table");
        assert_eq!(merged.module.resources.len(), 1, "shared identical binding");
    }
}
