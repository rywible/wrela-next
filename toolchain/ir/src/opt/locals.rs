use super::dce::{dce, resolve};
use super::if_convert::same_const;
use crate::*;
use std::collections::{HashMap, HashSet};

// ---- forwarding stores to the loads after them -------------------------------------------

/// Reads each local written whole as the value last stored, where that store is in the same
/// straight-line run of code or one around it: a local written more than once is a value
/// between its writes (an accumulator, `n += part.items()`, as a walk over a type's fields or an
/// unrolled loop leaves it), so what's computed from it folds as values do, and the stores no
/// load reads go (`dce`). A branch or a loop that writes the local ends what's known of it. A
/// local whose address is taken, or that's written in part, isn't read this way.
pub(super) fn forward_stores(m: &Module, f: &mut Function) {
    let (_, excluded) = local_writes(f);
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    store_block(m, f, &mut body, &excluded, &mut HashMap::new(), &mut rename);
    f.body = body;
}

/// By local: how many stores write it whole, and whether it's written in part or lent (its
/// address or its run taken).
fn local_writes(f: &Function) -> (Vec<u32>, Vec<bool>) {
    let mut whole_stores = vec![0u32; f.locals.len()];
    let mut excluded = vec![false; f.locals.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local() {
                if p.path.is_empty() {
                    whole_stores[l.index()] += 1;
                } else {
                    excluded[l.index()] = true;
                }
            }
        }
        Stmt::Let(_, Expr::Addr(p) | Expr::Run(p)) => {
            if let Some(l) = p.root_local() {
                excluded[l.index()] = true;
            }
        }
        _ => {}
    });
    (whole_stores, excluded)
}

/// `x` as `rename` renames it (once).
fn renamed(rename: &[Option<ValueId>], x: ValueId) -> ValueId {
    rename.get(x.index()).copied().flatten().unwrap_or(x)
}

/// A load of `p`, a path of fields and components into a local that holds `at`, as an extract
/// of `at` for each projection, appended to `b`: the last defines `v`, and `made` is given each
/// value defined.
fn extract_path(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    mut at: ValueId,
    p: &Place,
    v: ValueId,
    made: &mut impl FnMut(ValueId),
) {
    for (k, proj) in p.path.iter().enumerate() {
        let i = match proj {
            Proj::Field(i) => *i,
            Proj::Comp(c) => u32::from(*c),
            Proj::Index(_) => unreachable!("a path without an index"),
        };
        let t = m.proj_ty(f.value_ty(at), proj).unwrap_or(f.value_ty(v));
        let w = if k + 1 == p.path.len() { v } else { f.new_value(t) };
        b.push(Stmt::Let(w, Expr::Extract(at, i)));
        made(w);
        at = w;
    }
}

/// The locals a block writes whole, anywhere in it.
fn stored_locals(b: &Block, out: &mut HashSet<LocalId>) {
    visit::walk(b, &mut |s| {
        if let Stmt::Store(p, _) = s
            && let Some(l) = p.root_local()
        {
            out.insert(l);
        }
    });
}

/// `known`: each local's value as last stored, where every statement from here on in this run
/// sees it.
fn store_block(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    excluded: &[bool],
    known: &mut HashMap<LocalId, ValueId>,
    rename: &mut Vec<Option<ValueId>>,
) {
    let old = std::mem::take(b);
    for mut s in old {
        s.for_each_value_mut(&mut |x| *x = renamed(rename, *x));
        match s {
            Stmt::Store(ref p, v) if p.path.is_empty() => {
                if let Some(l) = p.root_local() {
                    if excluded[l.index()] {
                        known.remove(&l);
                    } else {
                        known.insert(l, v);
                    }
                }
                b.push(s);
            }
            Stmt::Let(v, Expr::Load(ref p))
                if !p.has_index() && p.root_local().is_some_and(|l| known.contains_key(&l)) =>
            {
                let at = known[&p.root_local().expect("a local")];
                if p.path.is_empty() {
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    rename[v.index()] = Some(at);
                    continue;
                }
                extract_path(m, f, b, at, p, v, &mut |_| {});
                if rename.len() < f.values.len() {
                    rename.resize(f.values.len(), None);
                }
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                let mut in_then = known.clone();
                store_block(m, f, &mut then, excluded, &mut in_then, rename);
                let mut in_else = known.clone();
                store_block(m, f, &mut else_, excluded, &mut in_else, rename);
                let mut written = HashSet::new();
                stored_locals(&then, &mut written);
                stored_locals(&else_, &mut written);
                for l in written {
                    known.remove(&l);
                }
                b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                // What the loop writes is what an earlier pass left, not what's known here.
                let mut written = HashSet::new();
                stored_locals(&body, &mut written);
                stored_locals(&continuing, &mut written);
                for l in &written {
                    known.remove(l);
                }
                let mut inside = known.clone();
                store_block(m, f, &mut body, excluded, &mut inside, rename);
                let mut cont = known.clone();
                store_block(m, f, &mut continuing, excluded, &mut cont, rename);
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            s => b.push(s),
        }
    }
}

// ---- promoting `let` bindings to values ----------------------------------------------------

/// Replaces reads of locals written once, whole, before every read (a `let` binding's local)
/// with the value written, or a part of it: so a binding is a value, not a variable that's
/// stored and loaded at every use. (After `forward`, which leaves reads of read-only resources
/// going to the resource.) A read with an index that depends on a value stays a load.
pub(super) fn promote(m: &Module, f: &mut Function) {
    let ok = forwardable_locals(f);
    if ok.is_empty() {
        return;
    }
    let mut stored: HashMap<LocalId, ValueId> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Store(p, v) = s
            && p.path.is_empty()
            && let Some(l) = p.root_local()
            && ok.contains(&l)
        {
            stored.insert(l, *v);
        }
    });
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut body = std::mem::take(&mut f.body);
    promote_block(m, f, &mut body, &stored, &mut rename, &mut HashSet::new());
    f.body = body;
}

/// `visible`: the values defined in `b` and in the blocks around it, which its statements can
/// use. What `b` adds goes again when it ends.
fn promote_block(
    m: &Module,
    f: &mut Function,
    b: &mut Block,
    stored: &HashMap<LocalId, ValueId>,
    rename: &mut Vec<Option<ValueId>>,
    visible: &mut HashSet<ValueId>,
) {
    let mut added = Vec::new();
    let old = std::mem::take(b);
    // A value passed down through inlined calls is a local read from a local read from a
    // local: a value stored is read as it's renamed, so one pass follows the whole chain.
    for mut s in old {
        s.for_each_value_mut(&mut |x| *x = renamed(rename, *x));
        match s {
            Stmt::Let(v, Expr::Load(ref p))
                if p.root_local()
                    .and_then(|l| stored.get(&l))
                    .is_some_and(|&x| visible.contains(&renamed(rename, x)))
                    && !p.has_index() =>
            {
                let at = renamed(rename, stored[&p.root_local().expect("a local")]);
                if p.path.is_empty() {
                    rename[v.index()] = Some(at);
                    continue;
                }
                extract_path(m, f, b, at, p, v, &mut |w| {
                    visible.insert(w);
                    added.push(w);
                });
                if rename.len() < f.values.len() {
                    rename.resize(f.values.len(), None);
                }
            }
            Stmt::If { cond, mut then, mut else_, results } => {
                promote_block(m, f, &mut then, stored, rename, visible);
                promote_block(m, f, &mut else_, stored, rename, visible);
                for &r in &results {
                    visible.insert(r);
                    added.push(r);
                }
                b.push(Stmt::If { cond, then, else_, results });
            }
            Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                for &(_, param) in &iter_args {
                    visible.insert(param);
                }
                promote_block(m, f, &mut body, stored, rename, visible);
                // `continuing` sees what the body defines at its top level (WGSL's rule).
                let body_values: Vec<ValueId> = body
                    .iter()
                    .filter_map(|st| if let Stmt::Let(v, _) = st { Some(*v) } else { None })
                    .collect();
                visible.extend(&body_values);
                promote_block(m, f, &mut continuing, stored, rename, visible);
                for v in &body_values {
                    visible.remove(v);
                }
                for &(_, param) in &iter_args {
                    visible.remove(&param);
                }
                for &r in &results {
                    visible.insert(r);
                    added.push(r);
                }
                b.push(Stmt::Loop { iter_args, body, continuing, results });
            }
            other => {
                if let Stmt::Let(v, _) = &other {
                    visible.insert(*v);
                    added.push(*v);
                }
                b.push(other);
            }
        }
    }
    for v in added {
        visible.remove(&v);
    }
}


// ---- splitting struct locals -----------------------------------------------------------------

/// The most fields a struct local has for it to be split, and the most bytes (CPU).
const SPLIT_FIELDS: usize = 12;
const SPLIT_BYTES: u32 = 256;

/// The fewest bytes a GPU struct local has for it to be split, and the most fields.
const GPU_SPLIT_BYTES: u32 = 64;
const GPU_SPLIT_FIELDS: usize = 64;

/// Which locals [`split_locals`] splits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Split {
    /// Small structs and integer vectors, into WASM locals.
    Cpu,
    /// Large structs (from [`GPU_SPLIT_BYTES`]): a copy of uniform data with a field changed
    /// keeps only that field (GPU flattening).
    Gpu,
}

/// Splits each small local of a struct type (a tuple's too) whose address isn't taken into a
/// local per field, the fields' own structs again, so that a tuple a function builds and takes apart
/// at once, such as an inlined `mirrored`'s `(vec3, bool)` or a fold's `(f32, Tissue)`, lives in
/// WASM locals rather than in its frame. A vector of `i32`s, `u32`s or `f64`s splits into its
/// components the same way, unless a value indexes it. A store of the whole is a store of each
/// field; a load of the whole builds it again from its fields' loads (which `forward_extracts`
/// then reads through).
///
/// On the GPU ([`Split::Gpu`]) it splits large structs alone, of any size: what matters there
/// is that a copy of a uniform's struct with a field changed (`var b = self; b.mask = m`) is no
/// copy of the rest, whose fields [`forward`] then reads where they lie.
pub(super) fn split_locals(m: &Module, f: &mut Function, how: Split) {
    // Nested structs split a level a round.
    for _ in 0..4 {
        // Only locals something mentions (a split one is mentioned no more).
        let mut mentions = vec![0u32; f.locals.len()];
        visit::count_local_mentions(&f.body, &mut mentions);
        let mut split = vec![false; f.locals.len()];
        for (i, l) in f.locals.iter().enumerate() {
            let size = || crate::layout::layout(&m.types, l.ty).size;
            split[i] = mentions[i] > 0
                && match how {
                    Split::Cpu => {
                        split_parts(m, l.ty)
                            .is_some_and(|ps| !ps.is_empty() && ps.len() <= SPLIT_FIELDS)
                            && size() <= SPLIT_BYTES
                    }
                    Split::Gpu => {
                        matches!(m.types.get(l.ty), TypeDef::Struct { fields, .. }
                            if !fields.is_empty() && fields.len() <= GPU_SPLIT_FIELDS)
                            && size() >= GPU_SPLIT_BYTES
                    }
                };
        }
        // On the GPU, a local read whole whose value goes anywhere but to have its fields read
        // stays whole: a split local read whole is built again from its fields at each read, and
        // a struct passed on whole (to a function that stays a call: a ray's march's distance,
        // each step) was built a field at a time inside the loop (the engine's picture, 45% slower
        // on the M4 with 630217c's split). Read whole only to read its fields, it splits, and
        // `forward_extracts` reads each where it lies.
        if how == Split::Gpu {
            let mut whole: HashMap<ValueId, LocalId> = HashMap::new();
            visit::walk(&f.body, &mut |s| {
                if let Stmt::Let(v, Expr::Load(p)) = s
                    && let Some(l) = p.whole_local()
                {
                    whole.insert(*v, l);
                }
            });
            if !whole.is_empty() {
                visit::walk(&f.body, &mut |s| {
                    if let Stmt::Let(_, Expr::Extract(..)) = s {
                        return;
                    }
                    s.for_each_value(&mut |v| {
                        if let Some(l) = whole.get(&v) {
                            split[l.index()] = false;
                        }
                    });
                });
            }
        }
        // A local whose place goes anywhere but a load or a store stays whole, as does a vector
        // indexed by a value.
        visit::walk(&f.body, &mut |s| match s {
            Stmt::Store(..) | Stmt::Let(_, Expr::Load(_)) => s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local()
                    && matches!(p.path.first(), Some(Proj::Index(_)))
                {
                    split[l.index()] = false;
                }
            }),
            s => s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local() {
                    split[l.index()] = false;
                }
            }),
        });
        if !split.iter().any(|&x| x) {
            return;
        }
        // Each split local's fields' locals.
        let mut parts: Vec<Vec<LocalId>> = vec![Vec::new(); f.locals.len()];
        for i in 0..split.len() {
            if !split[i] {
                continue;
            }
            let (name, ty) = (f.locals[i].name.clone(), f.locals[i].ty);
            let ps = split_parts(m, ty).expect("checked");
            parts[i] = ps.into_iter().map(|(n, t)| f.new_local(format!("{name}.{n}"), t)).collect();
        }
        let mut body = std::mem::take(&mut f.body);
        split_block(f, &mut body, &parts);
        f.body = body;
    }
}

/// The parts a local of type `t` splits into, named: a struct's fields (a tuple's too), or the
/// components of a vector that `scalarize` computes a component at a time. None for others.
fn split_parts(m: &Module, t: TypeId) -> Option<Vec<(String, TypeId)>> {
    match m.types.get(t) {
        TypeDef::Struct { fields, .. } => Some(fields.clone()),
        TypeDef::Vector(s, n) if *s != Scalar::F32 => {
            let ct = m.types.lookup(&TypeDef::Scalar(*s))?;
            Some(
                ["x", "y", "z", "w"][..usize::from(*n)]
                    .iter()
                    .map(|c| (c.to_string(), ct))
                    .collect(),
            )
        }
        _ => None,
    }
}

fn split_block(f: &mut Function, b: &mut Block, parts: &[Vec<LocalId>]) {
    // The split local a place is in, and the place in its field's (or component's) local.
    let inner = |p: &Place| -> Option<Place> {
        let l = p.root_local()?;
        let ls = parts.get(l.index()).filter(|ls| !ls.is_empty())?;
        let k = match p.path.first() {
            Some(Proj::Field(k)) => *k as usize,
            Some(Proj::Comp(k)) => usize::from(*k),
            _ => return None,
        };
        Some(Place { root: PlaceRoot::Local(ls[k]), path: p.path[1..].to_vec() })
    };
    let whole = |p: &Place| -> Option<&Vec<LocalId>> {
        let l = p.root_local()?;
        parts.get(l.index()).filter(|ls| !ls.is_empty() && p.path.is_empty())
    };
    visit::expand(b, &mut |s, b| match s {
        Stmt::Store(ref p, v) if whole(p).is_some() => {
            for (k, &l) in whole(p).expect("checked").iter().enumerate() {
                let x = f.let_(b, f.locals[l.index()].ty, Expr::Extract(v, k as u32));
                b.push(Stmt::Store(Place::local(l), x));
            }
        }
        Stmt::Store(ref p, v) if inner(p).is_some() => {
            b.push(Stmt::Store(inner(p).expect("checked"), v));
        }
        Stmt::Let(v, Expr::Load(ref p)) if whole(p).is_some() => {
            let xs = whole(p)
                .expect("checked")
                .iter()
                .map(|&l| f.let_(b, f.locals[l.index()].ty, Expr::Load(Place::local(l))))
                .collect();
            b.push(Stmt::Let(v, Expr::Construct(f.value_ty(v), xs)));
        }
        Stmt::Let(v, Expr::Load(ref p)) if inner(p).is_some() => {
            b.push(Stmt::Let(v, Expr::Load(inner(p).expect("checked"))));
        }
        s => b.push(s),
    });
}

/// Whether `t` is a payload-less enum (`Option<EmptyProof>`, etc.): every variant carries `None`.
fn is_unit_enum(types: &Types, t: TypeId) -> bool {
    matches!(types.get(t), TypeDef::Enum { variants, .. } if variants.iter().all(|(_, p)| p.is_none()))
}

/// Scalarizes locals of payload-less enums (such as `Option<EmptyProof>`) to `u32` tag locals
/// when their address is not taken and every whole load only reads the tag or copies to another
/// scalarized local. Eliminates stack slots on WASM and unlocks `if_convert` + `select` erasure
/// on the GPU.
pub(super) fn scalarize_unit_enums(m: &Module, f: &mut Function) {
    let Some(u32_ty) = m.types.lookup(&TypeDef::Scalar(Scalar::U32)) else {
        return;
    };
    let taken = address_taken(f);
    let mut cand: Vec<bool> = f
        .locals
        .iter()
        .enumerate()
        .map(|(i, l)| !taken[i] && is_unit_enum(&m.types, l.ty))
        .collect();
    if !cand.iter().any(|&c| c) {
        return;
    }
    let mut whole_load: Vec<Option<LocalId>> = vec![None; f.values.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Load(p)) => {
            if let Some(l) = p.root_local()
                && cand[l.index()]
            {
                if p.path.is_empty() {
                    whole_load[v.index()] = Some(l);
                } else if p.path.as_slice() != [Proj::Field(0)] {
                    cand[l.index()] = false;
                }
            }
        }
        Stmt::Store(p, _) => {
            if let Some(l) = p.root_local()
                && cand[l.index()]
                && !p.path.is_empty()
            {
                cand[l.index()] = false;
            }
        }
        _ => {}
    });
    // Check every use of a whole load of a candidate local.
    let mut deps: Vec<(LocalId, LocalId)> = Vec::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(_, Expr::Extract(x, 0)) if whole_load[x.index()].is_some() => {}
        Stmt::Store(p, v) => {
            p.for_each_value(&mut |x| {
                if let Some(l) = whole_load[x.index()] {
                    cand[l.index()] = false;
                }
            });
            if let Some(src) = whole_load[v.index()] {
                if p.path.is_empty()
                    && let Some(dst) = p.root_local()
                    && cand[dst.index()]
                {
                    deps.push((src, dst));
                } else {
                    cand[src.index()] = false;
                }
            }
        }
        _ => s.for_each_value(&mut |x| {
            if let Some(l) = whole_load[x.index()] {
                cand[l.index()] = false;
            }
        }),
    });
    // Propagate disqualifications: if `dst` isn't scalarized, `src` copied into it cannot be.
    let mut changed = true;
    while changed {
        changed = false;
        for &(src, dst) in &deps {
            if cand[src.index()] && !cand[dst.index()] {
                cand[src.index()] = false;
                changed = true;
            }
        }
    }
    if !cand.iter().any(|&c| c) {
        return;
    }
    let mut variant_tag: HashMap<ValueId, u32> = HashMap::new();
    let mut zero_enum: HashSet<ValueId> = HashSet::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Variant(et, k, None)) if is_unit_enum(&m.types, *et) => {
            variant_tag.insert(*v, m.types.tag(*et, *k));
        }
        Stmt::Let(v, Expr::Zero(t)) if is_unit_enum(&m.types, *t) => {
            zero_enum.insert(*v);
        }
        _ => {}
    });
    for (i, l) in f.locals.iter_mut().enumerate() {
        if cand[i] {
            l.ty = u32_ty;
        }
    }
    let mut scalar_load = vec![false; f.values.len()];
    for (vi, wl) in whole_load.iter().enumerate() {
        if let Some(l) = *wl
            && cand[l.index()]
        {
            f.values[vi] = u32_ty;
            scalar_load[vi] = true;
        }
    }
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    #[allow(clippy::too_many_arguments)]
    fn rewrite(
        f: &mut Function,
        b: &mut Block,
        cand: &[bool],
        scalar_load: &[bool],
        variant_tag: &HashMap<ValueId, u32>,
        zero_enum: &HashSet<ValueId>,
        u32_ty: TypeId,
        rename: &mut Vec<Option<ValueId>>,
    ) {
        let old = std::mem::take(b);
        for mut s in old {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            match s {
                Stmt::Let(w, Expr::Extract(x, 0))
                    if scalar_load.get(x.index()).copied().unwrap_or(false) =>
                {
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    rename[w.index()] = Some(x);
                }
                Stmt::Let(v, Expr::Load(p)) if p.root_local().is_some_and(|l| cand[l.index()]) => {
                    let l = p.root_local().expect("local");
                    b.push(Stmt::Let(v, Expr::Load(Place::local(l))));
                }
                Stmt::Store(p, v)
                    if p.path.is_empty() && p.root_local().is_some_and(|l| cand[l.index()]) =>
                {
                    let l = p.root_local().expect("local");
                    let val = if scalar_load.get(v.index()).copied().unwrap_or(false) {
                        v
                    } else if let Some(&tag) = variant_tag.get(&v) {
                        f.let_(b, u32_ty, Expr::Const(Const::U32(tag)))
                    } else if zero_enum.contains(&v) {
                        f.let_(b, u32_ty, Expr::Const(Const::U32(0)))
                    } else {
                        f.let_(b, u32_ty, Expr::Extract(v, 0))
                    };
                    if rename.len() < f.values.len() {
                        rename.resize(f.values.len(), None);
                    }
                    b.push(Stmt::Store(Place::local(l), val));
                }
                Stmt::If { cond, mut then, mut else_, results } => {
                    rewrite(
                        f,
                        &mut then,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    rewrite(
                        f,
                        &mut else_,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    b.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                    rewrite(
                        f,
                        &mut body,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    rewrite(
                        f,
                        &mut continuing,
                        cand,
                        scalar_load,
                        variant_tag,
                        zero_enum,
                        u32_ty,
                        rename,
                    );
                    b.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                other => b.push(other),
            }
        }
    }
    let mut body = std::mem::take(&mut f.body);
    rewrite(f, &mut body, &cand, &scalar_load, &variant_tag, &zero_enum, u32_ty, &mut rename);
    f.body = body;
}

/// Simplifies comparisons against `select(cond, c1, c2)` (such as `Option<EmptyProof>` tags
/// after `scalarize_unit_enums` + `if_convert`: `select(cond, 1u, 0u) == 1u` -> `cond`),
/// double negations `!!x` -> `x`, and redundant `select(c, x, x)` -> `x`.
pub(super) fn simplify_select_cmp(f: &mut Function) -> bool {
    let mut consts: HashMap<ValueId, Const> = HashMap::new();
    let mut selects: HashMap<ValueId, (ValueId, ValueId, ValueId)> = HashMap::new();
    let mut nots: HashMap<ValueId, ValueId> = HashMap::new();
    visit::walk(&f.body, &mut |s| {
        if let Stmt::Let(v, e) = s {
            match e {
                Expr::Const(c) => {
                    consts.insert(*v, c.clone());
                }
                Expr::Select { cond, if_true, if_false } => {
                    selects.insert(*v, (*cond, *if_true, *if_false));
                }
                Expr::Unary(UnOp::Not, x) => {
                    nots.insert(*v, *x);
                }
                _ => {}
            }
        }
    });
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    let mut changed = false;
    fn go(
        b: &mut Block,
        consts: &HashMap<ValueId, Const>,
        selects: &HashMap<ValueId, (ValueId, ValueId, ValueId)>,
        nots: &HashMap<ValueId, ValueId>,
        rename: &mut [Option<ValueId>],
        changed: &mut bool,
    ) {
        b.retain_mut(|s| {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            match s {
                Stmt::Let(v, Expr::Select { if_true, if_false, .. }) if if_true == if_false => {
                    rename[v.index()] = Some(*if_true);
                    *changed = true;
                    return false;
                }
                Stmt::Let(v, Expr::Unary(UnOp::Not, x)) if let Some(&inner) = nots.get(x) => {
                    rename[v.index()] = Some(resolve(rename, inner));
                    *changed = true;
                    return false;
                }
                Stmt::Let(v, e @ Expr::Binary(BinOp::Eq | BinOp::Ne, _, _)) => {
                    let Expr::Binary(op, a, b_val) = *e else { unreachable!() };
                    let eq = op == BinOp::Eq;
                    // `x == true` -> `x`, `x == false` -> `!x`, and dual for `!=`.
                    if let Some((other, Const::Bool(k))) = consts
                        .get(&b_val)
                        .map(|c| (a, c))
                        .or_else(|| consts.get(&a).map(|c| (b_val, c)))
                    {
                        if eq == *k {
                            rename[v.index()] = Some(other);
                            *changed = true;
                            return false;
                        } else {
                            *e = Expr::Unary(UnOp::Not, other);
                            *changed = true;
                            return true;
                        }
                    }
                    // `select(cond, c1, c2) == k` -> `cond` / `!cond` / `const bool`.
                    let pair = selects
                        .get(&a)
                        .zip(consts.get(&b_val))
                        .or_else(|| selects.get(&b_val).zip(consts.get(&a)));
                    if let Some((&(cond, t_v, f_v), k)) = pair
                        && let (Some(ct), Some(cf)) = (consts.get(&t_v), consts.get(&f_v))
                    {
                        let t_eq = same_const(ct, k) == eq;
                        let f_eq = same_const(cf, k) == eq;
                        match (t_eq, f_eq) {
                            (true, true) => {
                                *e = Expr::Const(Const::Bool(true));
                                *changed = true;
                            }
                            (false, false) => {
                                *e = Expr::Const(Const::Bool(false));
                                *changed = true;
                            }
                            (true, false) => {
                                rename[v.index()] = Some(resolve(rename, cond));
                                *changed = true;
                                return false;
                            }
                            (false, true) => {
                                *e = Expr::Unary(UnOp::Not, resolve(rename, cond));
                                *changed = true;
                            }
                        }
                    }
                }
                _ => {}
            }
            for inner in s.blocks_mut() {
                go(inner, consts, selects, nots, rename, changed);
            }
            true
        });
    }
    let mut body = std::mem::take(&mut f.body);
    go(&mut body, &consts, &selects, &nots, &mut rename, &mut changed);
    f.body = body;
    changed
}

/// Reads a part of a value built from its parts as that part: `Extract(Construct(t, xs), i)` is
/// `xs[i]`, `Extract(Variant(et, k, _), 0)` is `Const::U32(tag)`, and `Extract(Variant(et, k,
/// Some(p)), 1 + k)` is `p`.
pub(super) fn forward_extracts(m: &Module, f: &mut Function) {
    let mut built: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
    let mut variants: HashMap<ValueId, (u32, u32, Option<ValueId>)> = HashMap::new();
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Construct(t, xs)) => {
            let whole = match m.types.get(*t) {
                TypeDef::Struct { .. } => true,
                TypeDef::Vector(_, n) | TypeDef::Matrix(n, _) => xs.len() == *n as usize,
                _ => false,
            };
            if whole {
                built.insert(*v, xs.clone());
            }
        }
        Stmt::Let(v, Expr::Variant(et, k, payload)) => {
            variants.insert(*v, (m.types.tag(*et, *k), *k, *payload));
        }
        _ => {}
    });
    if built.is_empty() && variants.is_empty() {
        return;
    }
    let mut rename: Vec<Option<ValueId>> = vec![None; f.values.len()];
    fn go(
        b: &mut Block,
        built: &HashMap<ValueId, Vec<ValueId>>,
        variants: &HashMap<ValueId, (u32, u32, Option<ValueId>)>,
        rename: &mut [Option<ValueId>],
    ) {
        b.retain_mut(|s| {
            s.for_each_value_mut(&mut |x| *x = resolve(rename, *x));
            if let Stmt::Let(w, e) = s
                && let Expr::Extract(x, i) = *e
            {
                if let Some(xs) = built.get(&x) {
                    rename[w.index()] = Some(resolve(rename, xs[i as usize]));
                    return false;
                }
                if let Some(&(tag, k, payload)) = variants.get(&x) {
                    if i == 0 {
                        *e = Expr::Const(Const::U32(tag));
                        return true;
                    }
                    if i == 1 + k
                        && let Some(p) = payload
                    {
                        rename[w.index()] = Some(resolve(rename, p));
                        return false;
                    }
                }
            }
            for inner in s.blocks_mut() {
                go(inner, built, variants, rename);
            }
            true
        });
    }
    // The parts a construct holds are renamed as they're reached: each is defined before it, so
    // its renaming is known by then.
    let mut body = std::mem::take(&mut f.body);
    go(&mut body, &built, &variants, &mut rename);
    f.body = body;
}

/// A read-only struct or array loaded whole (`v = load p`), whose every use takes a part of it
/// (`v.k`, `v[i]`), is read part by part where each is used (`load p.k`, `load p[i]`): no copy of
/// the whole in each invocation's memory (language.md §18.13). The place is read-only for the
/// whole dispatch, so a read moved later reads the same; its index values are defined before
/// the whole load, so wherever its parts are used. Repeated until no such load is left, so a
/// part that is itself only taken apart is read the same way.
pub(super) fn narrow_loads(m: &Module, f: &mut Function) {
    for _ in 0..16 {
        let mut whole: HashMap<ValueId, Place> = HashMap::new();
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Let(v, Expr::Load(p)) = s
                && read_only(m, p)
                && matches!(
                    m.types.get(f.value_ty(*v)),
                    TypeDef::Struct { .. } | TypeDef::Array(..)
                )
            {
                whole.insert(*v, p.clone());
            }
        });
        // Only those whose every use takes a part.
        visit::walk(&f.body, &mut |s| match s {
            Stmt::Let(_, e @ (Expr::Extract(parted, _) | Expr::ExtractDyn(parted, _))) => {
                e.for_each_value(&mut |y| {
                    if y != *parted {
                        whole.remove(&y);
                    }
                });
            }
            _ => s.for_each_value(&mut |y| {
                whole.remove(&y);
            }),
        });
        if whole.is_empty() {
            return;
        }
        let u = m.types.lookup(&TypeDef::Scalar(Scalar::U32));
        let mut body = std::mem::take(&mut f.body);
        visit::expand(&mut body, &mut |s, out| match s {
            Stmt::Let(w, Expr::Extract(x, k)) if whole.contains_key(&x) => {
                let p = &whole[&x];
                let at = match m.types.get(f.value_ty(x)) {
                    TypeDef::Struct { .. } => p.clone().with(Proj::Field(k)),
                    _ => {
                        let Some(u) = u else {
                            out.push(Stmt::Let(w, Expr::Extract(x, k)));
                            return;
                        };
                        let i = f.new_value(u);
                        out.push(Stmt::Let(i, Expr::Const(Const::U32(k))));
                        p.clone().with(Proj::Index(i))
                    }
                };
                out.push(Stmt::Let(w, Expr::Load(at)));
            }
            Stmt::Let(w, Expr::ExtractDyn(x, i)) if whole.contains_key(&x) => {
                out.push(Stmt::Let(w, Expr::Load(whole[&x].clone().with(Proj::Index(i)))));
            }
            s => out.push(s),
        });
        f.body = body;
        dce(f);
    }
}

/// The size from which an aggregate stays where it's made, used or not: a value larger than
/// the stack traps when its function is entered (language.md §2), whether or not it's read.
/// (Every stack is larger than this.)

// ---- loads that read what's read already (CPU) ----------------------------------------------

/// Gives a load of a place that was loaded or stored already, where nothing since could have
/// changed it, the value loaded or stored; then drops the stores to locals nothing reads. An inlined
/// closure's argument is often an element its caller just read (AC12): `f(points[i])` after
/// `points[i] - p`. The load is a bounds check and a copy, and the closure's copy of it a store.
///
/// A store to a local's own storage, where the local's address isn't taken, changes only
/// loads from that local. Any other write (through a pointer, a by-reference parameter or a
/// run; a call; a host or memory operation) may change every other load.
pub(super) fn reuse_loads(m: &Module, f: &mut Function) {
    let taken = address_taken(f);
    let mut cx = Reuse { m, f, taken, rename: Vec::new(), known: Loaded::default() };
    cx.rename = vec![None; cx.f.values.len()];
    let mut body = std::mem::take(&mut cx.f.body);
    cx.block(&mut body);
    cx.f.body = body;
    drop_dead_stores(m, f);
}

/// Which locals' addresses are taken: places in them that a pointer, a run, an atomic or a
/// by-reference argument points to.
pub(crate) fn address_taken(f: &Function) -> Vec<bool> {
    let mut taken = vec![false; f.locals.len()];
    visit::walk(&f.body, &mut |s| {
        if let Some(e @ (Expr::Addr(_) | Expr::Run(_) | Expr::Atomic(..) | Expr::Call(..))) =
            s.expr()
        {
            e.for_each_place(&mut |p| {
                if let Some(l) = p.root_local() {
                    taken[l.index()] = true;
                }
            });
        }
    });
    taken
}

/// Scoped map of known loads with O(1) per-local / non-own invalidation and undo-log rollback
/// across `If` and `Loop` branches (avoids cloning the whole map at every branch).
#[derive(Default)]
struct Loaded {
    map: HashMap<Place, (ValueId, Option<LocalId>)>,
    /// Places currently in `map` rooted at a given local (keyed by `root_local()`).
    by_root: HashMap<LocalId, Vec<Place>>,
    /// Places currently in `map` whose `own` is `None`.
    non_own: Vec<Place>,
    /// Undo log: `(place, previous_entry)` for rolling back to a saved checkpoint.
    undo: Vec<(Place, Option<(ValueId, Option<LocalId>)>)>,
}

impl Loaded {
    fn get(&self, p: &Place) -> Option<(ValueId, Option<LocalId>)> {
        self.map.get(p).copied()
    }

    fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    fn insert(&mut self, p: Place, val: (ValueId, Option<LocalId>)) {
        let prev = self.map.insert(p.clone(), val);
        if prev.is_none() {
            if let Some(l) = p.root_local() {
                self.by_root.entry(l).or_default().push(p.clone());
            }
            if val.1.is_none() {
                self.non_own.push(p.clone());
            }
        } else if prev.unwrap().1 != val.1 && val.1.is_none() {
            self.non_own.push(p.clone());
        }
        self.undo.push((p, prev));
    }

    fn remove(&mut self, p: &Place) {
        if let Some(prev) = self.map.remove(p) {
            self.undo.push((p.clone(), Some(prev)));
        }
    }

    fn remove_root_local(&mut self, l: LocalId) {
        if let Some(places) = self.by_root.remove(&l) {
            for p in places {
                if let Some(prev) = self.map.remove(&p) {
                    self.undo.push((p, Some(prev)));
                }
            }
        }
    }

    fn remove_non_own(&mut self) {
        let places = std::mem::take(&mut self.non_own);
        for p in places {
            if let Some(prev) = self.map.get(&p).copied()
                && prev.1.is_none()
            {
                self.map.remove(&p);
                self.undo.push((p, Some(prev)));
            }
        }
    }

    /// Reverts all mutations back to `mark`, returning the places that were touched since `mark`
    /// along with their final value right before rollback (`None` if removed).
    fn rollback(&mut self, mark: usize) -> HashMap<Place, Option<(ValueId, Option<LocalId>)>> {
        let mut final_vals: HashMap<Place, Option<(ValueId, Option<LocalId>)>> = HashMap::new();
        for (p, _) in &self.undo[mark..] {
            final_vals.entry(p.clone()).or_insert_with(|| self.map.get(p).copied());
        }
        while self.undo.len() > mark {
            let (p, prev) = self.undo.pop().unwrap();
            match prev {
                Some(v) => {
                    let existed = self.map.insert(p.clone(), v).is_some();
                    if !existed {
                        if let Some(l) = p.root_local() {
                            self.by_root.entry(l).or_default().push(p.clone());
                        }
                        if v.1.is_none() {
                            self.non_own.push(p);
                        }
                    }
                }
                None => {
                    self.map.remove(&p);
                }
            }
        }
        final_vals
    }

    fn rollback_discard(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (p, prev) = self.undo.pop().unwrap();
            match prev {
                Some(v) => {
                    let existed = self.map.insert(p.clone(), v).is_some();
                    if !existed {
                        if let Some(l) = p.root_local() {
                            self.by_root.entry(l).or_default().push(p.clone());
                        }
                        if v.1.is_none() {
                            self.non_own.push(p);
                        }
                    }
                }
                None => {
                    self.map.remove(&p);
                }
            }
        }
    }
}

struct Reuse<'a> {
    m: &'a Module,
    f: &'a mut Function,
    /// The locals whose address is taken: their storage is memory that other writes can reach.
    taken: Vec<bool>,
    rename: Vec<Option<ValueId>>,
    known: Loaded,
}

impl Reuse<'_> {
    /// The local whose own storage `p` is in, if it is: the path doesn't go through a run or a
    /// pointer.
    fn own(&self, p: &Place) -> Option<LocalId> {
        self.m.local_storage(self.f, p).filter(|l| !self.taken[l.index()])
    }

    /// What a statement's writes make unknown (not counting the blocks in it).
    fn forget(&mut self, s: &Stmt) {
        match s {
            Stmt::Store(p, _) => match self.own(p) {
                Some(l) => self.known.remove_root_local(l),
                None => self.known.remove_non_own(),
            },
            Stmt::Let(_, e) | Stmt::Eval(e) => {
                // A memory operation that only reads writes nothing.
                let reads = matches!(
                    e,
                    Expr::Mem(
                        MemOp::HeapBase
                            | MemOp::Pages
                            | MemOp::Load(_)
                            | MemOp::Ptr
                            | MemOp::Addr
                            | MemOp::ThreadBlock,
                        _
                    )
                );
                if e.has_effect() && !reads {
                    self.known.remove_non_own();
                }
            }
            _ => {}
        }
    }

    /// What `b` and the blocks in it make unknown, wherever it ends.
    fn forget_all(&mut self, b: &Block) {
        visit::walk(b, &mut |s| self.forget(s));
    }

    fn block(&mut self, b: &mut Block) {
        let old = std::mem::take(b);
        for mut s in old {
            let rename = &self.rename;
            s.for_each_value_mut(&mut |x| *x = rename[x.index()].unwrap_or(*x));
            match s {
                Stmt::Let(v, Expr::Load(p)) => {
                    if let Some((was, _)) = self.known.get(&p) {
                        self.rename[v.index()] = Some(was);
                        continue;
                    }
                    let own = self.own(&p);
                    self.known.insert(p.clone(), (v, own));
                    b.push(Stmt::Let(v, Expr::Load(p)));
                }
                Stmt::If { cond, mut then, mut else_, results } => {
                    let mark = self.known.checkpoint();
                    self.block(&mut then);
                    let a_diff = self.known.rollback(mark);
                    self.block(&mut else_);
                    let c_diff = self.known.rollback(mark);
                    // Only keys touched in at least one arm could possibly differ from `known`
                    // after the `if`; remove any key whose value after `then` or `else_` doesn't
                    // still match its pre-`if` value.
                    let mut to_remove = Vec::new();
                    for (p, after_a) in &a_diff {
                        if let Some(before) = self.known.get(p)
                            && *after_a != Some(before)
                        {
                            to_remove.push(p.clone());
                        }
                    }
                    for (p, after_c) in &c_diff {
                        if let Some(before) = self.known.get(p)
                            && *after_c != Some(before)
                        {
                            to_remove.push(p.clone());
                        }
                    }
                    for p in to_remove {
                        self.known.remove(&p);
                    }
                    b.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, mut body, mut continuing, results } => {
                    // What's known at the top of every iteration: what the loop never changes.
                    self.forget_all(&body);
                    self.forget_all(&continuing);
                    let mark = self.known.checkpoint();
                    self.block(&mut body);
                    self.known.rollback_discard(mark);
                    self.block(&mut continuing);
                    self.known.rollback_discard(mark);
                    b.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                Stmt::Store(p, x) => {
                    // What's stored in a local's own storage is what a load of it reads next.
                    let s = Stmt::Store(p.clone(), x);
                    self.forget(&s);
                    if let Some(l) = self.own(&p) {
                        self.known.insert(p, (x, Some(l)));
                    }
                    b.push(s);
                }
                s => {
                    self.forget(&s);
                    b.push(s);
                }
            }
        }
    }
}

/// Drops the stores to locals that nothing reads (and whose place has no index, which could
/// trap). A store through a run or a pointer a local holds reads the local.
pub(super) fn drop_dead_stores(m: &Module, f: &mut Function) {
    let mut read = vec![false; f.locals.len()];
    let through = |p: &Place| p.root_local().is_some() && m.local_storage(f, p).is_none();
    visit::walk(&f.body, &mut |s| {
        let mut mark = |p: &Place| {
            if let Some(l) = p.root_local() {
                read[l.index()] = true;
            }
        };
        match s {
            Stmt::Store(p, _) if through(p) => mark(p),
            Stmt::Store(..) => {}
            s => {
                if let Some(e) = s.expr() {
                    e.for_each_place(&mut mark);
                }
            }
        }
    });
    fn sweep(b: &mut Block, read: &[bool]) {
        b.retain_mut(|s| {
            for inner in s.blocks_mut() {
                sweep(inner, read);
            }
            !matches!(s, Stmt::Store(p, _)
                if p.root_local().is_some_and(|l| !read[l.index()]) && !p.has_index())
        });
    }
    sweep(&mut f.body, &read);
}


// ---- forwarding reads of uniform data -------------------------------------------------------

/// Whether a place's data can't change while an invocation runs: a uniform or a read-only
/// storage buffer.
pub(super) fn read_only(m: &Module, p: &Place) -> bool {
    matches!(&p.root, PlaceRoot::Resource(r)
        if matches!(m.resources[r.index()].kind, ResourceKind::Uniform { .. } | ResourceKind::StorageRead))
}

/// Rewrites reads of values that are (parts of) read-only resources into loads of the resource
/// itself, through locals that are written once, or written whole each time with what the same
/// read-only place holds ([`forwardable_copies`]).
pub(super) fn forward(m: &Module, f: &mut Function) {
    loop {
        let fwd = forwardable_copies(m, f);
        let mut src: HashMap<ValueId, Place> = HashMap::new();
        let mut local_src: HashMap<LocalId, Place> = HashMap::new();
        let mut changed = false;
        let mut body = std::mem::take(&mut f.body);
        forward_block(m, f, &mut body, &fwd, &mut src, &mut local_src, &mut changed);
        f.body = body;
        if !changed {
            break;
        }
    }
}

/// Locals written exactly once, as a whole, by a store that comes before every read of them in
/// the same block (so it dominates them), and never written through or pointed to.
fn forwardable_locals(f: &Function) -> HashSet<LocalId> {
    let (whole_stores, excluded) = local_writes(f);
    let candidate: Vec<bool> =
        (0..f.locals.len()).map(|l| whole_stores[l] == 1 && !excluded[l]).collect();
    dominated(f, &candidate)
}

/// [`forwardable_locals`], and the locals written whole more than once, each time with a value
/// read from the same read-only place, whose first store comes before every other mention of
/// them in its block: each read reads what that place holds, whichever store it follows. (A
/// call inlined into each copy of a loop [`crate::unroll`] wrote out stores its by-value
/// argument, a uniform's struct, into the same local once a copy.)
fn forwardable_copies(m: &Module, f: &Function) -> HashSet<LocalId> {
    let (whole_stores, excluded) = local_writes(f);
    let mut read: HashMap<ValueId, &Place> = HashMap::new();
    let mut stored: Vec<Vec<ValueId>> = vec![Vec::new(); f.locals.len()];
    visit::walk(&f.body, &mut |s| match s {
        Stmt::Let(v, Expr::Load(p)) if read_only(m, p) => {
            read.insert(*v, p);
        }
        Stmt::Store(p, v) if p.path.is_empty() => {
            if let Some(l) = p.root_local() {
                stored[l.index()].push(*v);
            }
        }
        _ => {}
    });
    let same_place = |vs: &[ValueId]| {
        let first = vs.first().and_then(|v| read.get(v));
        first.is_some() && vs.iter().all(|v| read.get(v) == first)
    };
    let candidate: Vec<bool> = (0..f.locals.len())
        .map(|l| {
            !excluded[l]
                && (whole_stores[l] == 1 || (whole_stores[l] > 1 && same_place(&stored[l])))
        })
        .collect();
    dominated(f, &candidate)
}

/// Of the `candidate` locals, those whose first whole store comes before every other mention of
/// them in the same block (so it dominates them).
fn dominated(f: &Function, candidate: &[bool]) -> HashSet<LocalId> {
    let n = f.locals.len();
    // Every mention of each local, the stores included.
    let mut mentions = vec![0u32; n];
    visit::count_local_mentions(&f.body, &mut mentions);
    // Dominance: in the block holding the store, every other mention comes after it. Each
    // block's statements are counted from the end, so this is one pass over the code.
    let mut ok = HashSet::new();
    /// Adds `b`'s forwardable stores to `ok`, and returns how often `b` mentions each candidate.
    fn scan(
        b: &Block,
        candidate: &[bool],
        mentions: &[u32],
        ok: &mut HashSet<LocalId>,
    ) -> HashMap<LocalId, u32> {
        // The mentions in the statements after the one at hand.
        let mut after: HashMap<LocalId, u32> = HashMap::new();
        for s in b.iter().rev() {
            if let Stmt::Store(p, _) = s
                && let Some(l) = p.whole_local()
                && candidate[l.index()]
                && after.get(&l).copied().unwrap_or(0) + 1 == mentions[l.index()]
            {
                ok.insert(l);
            }
            s.for_each_place(&mut |p| {
                if let Some(l) = p.root_local()
                    && candidate[l.index()]
                {
                    *after.entry(l).or_default() += 1;
                }
            });
            for inner in s.blocks() {
                for (l, k) in scan(inner, candidate, mentions, ok) {
                    *after.entry(l).or_default() += k;
                }
            }
        }
        after
    }
    scan(&f.body, candidate, &mentions, &mut ok);
    ok
}

fn forward_block(
    m: &Module,
    f: &Function,
    b: &mut Block,
    fwd: &HashSet<LocalId>,
    src: &mut HashMap<ValueId, Place>,
    local_src: &mut HashMap<LocalId, Place>,
    changed: &mut bool,
) {
    for s in b.iter_mut() {
        match s {
            Stmt::Let(v, e) => {
                let from: Option<Place> = match e {
                    Expr::Load(p) if read_only(m, p) => {
                        src.insert(*v, p.clone());
                        None
                    }
                    Expr::Load(p) => p.root_local().and_then(|l| local_src.get(&l)).map(|base| {
                        let mut q = base.clone();
                        q.path.extend(p.path.iter().cloned());
                        q
                    }),
                    Expr::Extract(x, k) => src.get(x).and_then(|base| {
                        let proj = match m.types.get(f.value_ty(*x)) {
                            TypeDef::Struct { .. } | TypeDef::Enum { .. } => Proj::Field(*k),
                            TypeDef::Vector(..) => Proj::Comp(*k as u8),
                            _ => return None,
                        };
                        Some(base.with(proj))
                    }),
                    Expr::ExtractDyn(x, i) => src
                        .get(x)
                        .filter(|_| matches!(m.types.get(f.value_ty(*x)), TypeDef::Array(..)))
                        .map(|base| base.with(Proj::Index(*i))),
                    _ => None,
                };
                if let Some(q) = from {
                    *e = Expr::Load(q.clone());
                    src.insert(*v, q);
                    *changed = true;
                }
            }
            Stmt::Store(Place { root: PlaceRoot::Local(l), path }, x)
                if path.is_empty() && fwd.contains(l) && !local_src.contains_key(l) =>
            {
                if let Some(q) = src.get(x) {
                    local_src.insert(*l, q.clone());
                }
            }
            _ => {
                for inner in s.blocks_mut() {
                    forward_block(m, f, inner, fwd, src, local_src, changed);
                }
            }
        }
    }
}


// ---- copies of read-only data left (E0713) ----------------------------------------------------

/// The fewest bytes of a read-only place a flattened GPU function may copy whole into each
/// invocation's own memory before a shipped build says so (E0713): sixteen `vec4`s. (The volume
/// spike's body of 964 bytes, copied, cost a pass 11 to 20 times its time.)
pub const MOST_COPIED_BYTES: u32 = 256;

/// A copy of read-only data into each invocation's own memory that flattening couldn't take
/// off ([`read_only_copies`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Copied {
    /// The function it's in, by name.
    pub function: String,
    /// Where in the source, if the code says.
    pub at: Option<wrela_diag::Span>,
    pub bytes: u32,
    /// The type copied, by name (a struct's or an array's, as the IR prints it).
    pub what: String,
    /// It's of the uniform block (else a read-only buffer).
    pub uniform: bool,
}

/// Each place a flattened GPU module still reads a whole struct or array of `least` bytes or
/// more from its uniform block or a read-only buffer as one value: a copy into each
/// invocation's memory, which GPU compilers keep in slow memory. Flattening reads such data
/// where it lies wherever the code only reads it ([`forward`], [`split_locals`]); what's left is
/// a copy the code needs, as it stands (a part of it changed at a place only the invocation
/// knows, say).
pub fn read_only_copies(m: &Module, least: u32) -> Vec<Copied> {
    let mut out = Vec::new();
    for f in &m.functions {
        let mut here = None;
        fn walk(
            m: &Module,
            f: &Function,
            b: &Block,
            least: u32,
            here: &mut Option<wrela_diag::Span>,
            out: &mut Vec<Copied>,
        ) {
            for s in b {
                match s {
                    Stmt::At(span) => *here = Some(*span),
                    Stmt::Let(v, Expr::Load(p)) if read_only(m, p) => {
                        let t = f.value_ty(*v);
                        let aggregate =
                            matches!(m.types.get(t), TypeDef::Struct { .. } | TypeDef::Array(..));
                        let bytes = crate::layout::layout(&m.types, t).size;
                        if aggregate && bytes >= least {
                            let uniform = matches!(&p.root, PlaceRoot::Resource(r)
                                if matches!(m.resources[r.index()].kind, ResourceKind::Uniform { .. }));
                            let what = match m.types.get(t) {
                                TypeDef::Struct { name, .. } => format!("`{name}`"),
                                _ => "an array".to_string(),
                            };
                            out.push(Copied {
                                function: f.name.clone(),
                                at: *here,
                                bytes,
                                what,
                                uniform,
                            });
                        }
                    }
                    _ => {
                        for inner in s.blocks() {
                            walk(m, f, inner, least, here, out);
                        }
                    }
                }
            }
        }
        walk(m, f, &f.body, least, &mut here, &mut out);
    }
    out
}

