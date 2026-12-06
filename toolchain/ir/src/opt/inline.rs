use super::const_fold::fold_constant_branches;
use super::cse::cse;
use super::dce::{dce, resolve, retain_by_index};
use super::locals::{
    Split, address_taken, forward, forward_extracts, forward_stores, promote, read_only,
    scalarize_unit_enums, split_locals,
};
use super::range_simplify::range_simplify;
use super::tidy;
use crate::single_exit::{single_exit, single_exit_ro};
use crate::*;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock, RwLock};

// ---- inlining -------------------------------------------------------------------------------

/// The smallest body, in statements once its own callees are inlined, that stays a call.
const OUTLINE_SIZE: usize = 48;

/// The size from which a function that takes few arguments stays a call (see `outlined`).
const OUTLINE_SMALL: usize = 24;

/// The most scalars a function's arguments (and its result) hold for it to stay a call by size
/// alone: a few registers.
const SMALL_ARGS: usize = 48;

/// How many scalars a value of type `t` holds, if a call passes it in registers: a scalar, a
/// vector, or a struct or enum of them, nested less than 8 deep. `None` for any other type: an
/// array passed by value is a private copy, which a GPU indexes slowly (why GPU code was all
/// inlined to begin with).
fn scalars(m: &Module, t: TypeId, depth: u32) -> Option<usize> {
    match m.types.get(t) {
        TypeDef::Scalar(_) => Some(1),
        TypeDef::Vector(_, n) => Some(*n as usize),
        TypeDef::Struct { fields, .. } if depth < 8 => fields
            .iter()
            .try_fold(0usize, |n, (_, ft)| Some(n.saturating_add(scalars(m, *ft, depth + 1)?))),
        TypeDef::Enum { variants, .. } if depth < 8 => {
            variants.iter().try_fold(1usize, |n, (_, p)| match p {
                Some(pt) => Some(n.saturating_add(scalars(m, *pt, depth + 1)?)),
                None => Some(n),
            })
        }
        _ => None,
    }
}

/// Callees first: an order in which every function comes after those it calls; and how many
/// calls each function has.
pub(crate) fn callee_order(m: &Module) -> Result<(Vec<usize>, Vec<u32>)> {
    let n = m.functions.len();
    let mut order = Vec::new();
    let mut state = vec![0u8; n]; // 0 new, 1 visiting, 2 done
    let mut calls = vec![0u32; n];
    fn visit(
        m: &Module,
        f: usize,
        state: &mut [u8],
        calls: &mut [u32],
        order: &mut Vec<usize>,
    ) -> Result<()> {
        match state[f] {
            2 => return Ok(()),
            1 => {
                return Err(Error::internal(format!(
                    "`{}` is recursive on the GPU",
                    m.functions[f].name
                )));
            }
            _ => {}
        }
        state[f] = 1;
        for g in visit::calls(&m.functions[f].body) {
            calls[g.index()] += 1;
            visit(m, g.index(), state, calls, order)?;
        }
        state[f] = 2;
        order.push(f);
        Ok(())
    }
    for f in 0..n {
        visit(m, f, &mut state, &mut calls, &mut order)?;
    }
    Ok((order, calls))
}

/// Which functions stay calls: big interval derivations that take and return only values a
/// call passes in registers (scalars, vectors, and structs of them without arrays), and whose
/// code, with what it inlines, only computes: no entry point's inputs, barriers, atomics or
/// textures, and no resources but the uniform data a specialized copy reads
/// (`specialize_uniform_calls`). (Entry points are written whole.)
pub(super) fn outlined(m: &mut Module) -> Vec<bool> {
    // Small arguments' functions stay calls only where the inlined shader would be too big
    // to write (a creature's): elsewhere every call is inlined, as M1 measured
    // fastest (a branch-free kernel the GPU compiler sees whole). There, a function given the
    // same uniform data from several places is specialized to it first, so it can stay a call.
    let Ok((order, calls)) = callee_order(m) else { return vec![false; m.functions.len()] };
    let (keep, biggest) = outlined_with(m, &order, &calls, false, &[]);
    if biggest <= INLINE_LIMIT {
        return keep;
    }
    let (keep, _) = outlined_with(m, &order, &calls, true, &[]);
    if flattened_size(m, &order, &keep) <= SPECIALIZE_LIMIT {
        return keep;
    }
    let copies = specialize_uniform_calls(m);
    let Ok((order, calls)) = callee_order(m) else { return vec![false; m.functions.len()] };
    outlined_with(m, &order, &calls, true, &copies).0
}

/// Where a module calls a function with uniform data (a `load` of a read-only resource at a
/// fixed place), the function is copied once for that data, read where it's used, and each
/// call passes it the rest of its arguments; then the copies' own calls likewise, until none
/// is left. A copy reads the uniform as an inlined call would, and can stay a call
/// (`outlined_with`), so a function given the same data from several places appears once in
/// the WGSL rather than at each call: a creature's fold, called from a block's corners and from
/// each edge's root search, with the creature's numbers in the uniform.
pub(super) fn specialize_uniform_calls(m: &mut Module) -> Vec<bool> {
    type Key = (usize, Vec<(usize, Place)>);
    // Whether the copy for a key reads parameter `i` from uniform data.
    let gone = |k: &Key, i: usize| k.1.iter().any(|(j, _)| *j == i);
    // A call's key: its callee, and its arguments that are uniform data too big to pass in
    // registers, by position. (A function given a few numbers, a part's shape, is one function
    // for every part already.)
    let key = |m: &Module,
               loads: &HashMap<ValueId, Place>,
               g: FuncId,
               args: &[Arg]|
     -> Option<Key> {
        let callee = &m.functions[g.index()];
        let big = |k: usize| {
            callee.params.get(k).is_some_and(|p| scalars(m, p.ty, 0).is_none_or(|n| n > SMALL_ARGS))
        };
        let spec: Vec<(usize, Place)> = args
            .iter()
            .enumerate()
            .filter_map(|(k, a)| match a {
                Arg::Value(v) if big(k) && callee.params.get(k).is_some_and(|p| !p.by_ref) => {
                    loads.get(v).map(|p| (k, p.clone()))
                }
                Arg::Place(p)
                    if !p.has_index()
                        && read_only(m, p)
                        && callee.params.get(k).is_some_and(|par| par.by_ref && !par.mutable) =>
                {
                    Some((k, p.clone()))
                }
                _ => None,
            })
            .collect();
        (!spec.is_empty()).then_some((g.index(), spec))
    };
    // The values that are uniform data at a fixed place: a load, a struct's field of one, or
    // a load from a local that holds one (a parameter kept in a local: stored once, whole, and
    // never written again or lent). A local holds it only after its store: in the rest of the
    // store's block and the blocks in it, which control flow can't reach without the store.
    let loads_of = |m: &Module, f: &Function| {
        let lent = address_taken(f);
        let mut stores = vec![0u32; f.locals.len()];
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Store(p, _) = s
                && let PlaceRoot::Local(l) = p.root
            {
                stores[l.index()] += 1;
            }
        });
        let mut loads: HashMap<ValueId, Place> = HashMap::new();
        uniform_loads(m, f, &f.body, &lent, &stores, &mut loads, &mut HashMap::new());
        loads
    };
    // Each function's, found once: a call changed to call a copy leaves them as they were.
    let mut loads: Vec<HashMap<ValueId, Place>> =
        m.functions.iter().map(|f| loads_of(m, f)).collect();
    let mut made: HashMap<Key, FuncId> = HashMap::new();
    // GPU code doesn't recurse, and each copy has a parameter fewer: this ends.
    loop {
        // Each call given uniform data calls its copy, if one is made; else a copy is made for
        // it, which the next round calls. The keys new this round, in the order first found.
        let mut fresh: HashMap<Key, usize> = HashMap::new();
        for (i, loads) in loads.iter().enumerate() {
            let mut body = std::mem::take(&mut m.functions[i].body);
            visit::walk_mut(&mut body, &mut |s| {
                let (Stmt::Let(_, e) | Stmt::Eval(e)) = s else { return };
                let Expr::Call(g, args) = e else { return };
                let Some(k) = key(m, loads, *g, args) else { return };
                match made.get(&k) {
                    Some(&h) => {
                        retain_by_index(args, |j| !gone(&k, j));
                        *g = h;
                    }
                    None => {
                        let next = fresh.len();
                        fresh.entry(k).or_insert(next);
                    }
                }
            });
            m.functions[i].body = body;
        }
        if fresh.is_empty() {
            break;
        }
        let mut fresh: Vec<(Key, usize)> = fresh.into_iter().collect();
        fresh.sort_unstable_by_key(|(_, at)| *at);
        for (k, _) in fresh {
            let mut g = m.functions[k.0].clone();
            let kept = retain_by_index(&mut g.params, |i| !gone(&k, i));
            let kept = |j: u32| kept[j as usize].expect("a kept parameter");
            visit::walk_mut(&mut g.body, &mut |s| {
                if let Stmt::Let(_, e) = s
                    && let Expr::Param(j) = *e
                {
                    *e = match k.1.iter().find(|(i, _)| *i as u32 == j) {
                        Some((_, p)) => Expr::Load(p.clone()),
                        None => Expr::Param(kept(j)),
                    };
                }
                // By-reference parameters are places, named by number too.
                s.for_each_place_mut(&mut |p| {
                    if let PlaceRoot::Param(j) = p.root {
                        if let Some((_, repl)) = k.1.iter().find(|(i, _)| *i as u32 == j) {
                            let mut new_p = repl.clone();
                            new_p.path.extend(p.path.iter().cloned());
                            *p = new_p;
                        } else {
                            p.root = PlaceRoot::Param(kept(j));
                        }
                    }
                });
            });
            g.name = format!("{}_u", g.name);
            loads.push(loads_of(m, &g));
            m.functions.push(g);
            made.insert(k, FuncId(m.functions.len() as u32 - 1));
        }
    }
    let mut copies = vec![false; m.functions.len()];
    for h in made.values() {
        copies[h.index()] = true;
    }
    copies
}

/// `specialize_uniform_calls`' scan of block `b`: each value that's uniform data at a fixed
/// place into `loads`, with `held` the locals that hold some where `b` starts. What a store in
/// `b` makes a local hold, it holds in the rest of `b` and the blocks in it, not after `b`.
fn uniform_loads(
    m: &Module,
    f: &Function,
    b: &Block,
    lent: &[bool],
    stores: &[u32],
    loads: &mut HashMap<ValueId, Place>,
    held: &mut HashMap<LocalId, Place>,
) {
    for s in b {
        match s {
            Stmt::Let(v, Expr::Load(p)) if !p.has_index() => {
                if read_only(m, p) {
                    loads.insert(*v, p.clone());
                } else if let PlaceRoot::Local(l) = p.root
                    && let Some(at) = held.get(&l)
                {
                    let mut at = at.clone();
                    at.path.extend(p.path.iter().cloned());
                    loads.insert(*v, at);
                }
            }
            Stmt::Let(v, Expr::Extract(base, k))
                if matches!(m.types.get(f.values[base.index()]), TypeDef::Struct { .. }) =>
            {
                if let Some(p) = loads.get(base).map(|p| p.with(Proj::Field(*k))) {
                    loads.insert(*v, p);
                }
            }
            Stmt::Store(p, v) if p.path.is_empty() => {
                if let PlaceRoot::Local(l) = p.root
                    && stores[l.index()] == 1
                    && !lent[l.index()]
                    && let Some(at) = loads.get(v)
                {
                    held.insert(l, at.clone());
                }
            }
            _ => {}
        }
        for inner in s.blocks() {
            let mut inside = held.clone();
            uniform_loads(m, f, inner, lent, stores, loads, &mut inside);
        }
    }
}

/// The size of an entry point inlined whole, in statements, past which functions that take
/// few arguments stay calls. M1's fields are at most half of it; sketch 02's shaders and the
/// wolf's are over (up to twelve times), and would be MBs of WGSL.
const INLINE_LIMIT: usize = 3500;

/// The size of a flattened module (`flattened_size`), in statements, past which functions given
/// uniform data are specialized to it (`specialize_uniform_calls`): a 70-part creature's
/// realization and shading (31,000 to 79,000 statements), whose WGSL was up to nine times the
/// 256 KiB budget. Below it (the herd's, at most 15,300), specialized calls cost the vertex pass
/// a fifth of its time, kept as calls where they were inlined.
const SPECIALIZE_LIMIT: usize = 5000;

/// Which functions stay calls (see `outlined`), with small arguments' functions too if
/// `small_calls`; and the biggest entry point's size with what it inlines. `order` and `calls`
/// are `callee_order`'s. A copy specialized to uniform data (`copies`) stays a call only where
/// two calls or more share it: called once, it's inlined, as the function it copies would have
/// been.
fn outlined_with(
    m: &Module,
    order: &[usize],
    calls: &[u32],
    small_calls: bool,
    copies: &[bool],
) -> (Vec<bool>, usize) {
    let n = m.functions.len();
    let mut keep = vec![false; n];
    let entry: HashSet<usize> = m.entry_points.iter().map(|e| e.function.index()).collect();
    // A body's size with its inlined callees, whether it only computes, and whether it does real
    // arithmetic/loops (pure metadata/facts combinators stay inlined so constant folding can erase
    // dead solver/material branches before shader emission).
    let mut size = vec![0usize; n];
    let mut pure = vec![false; n];
    let mut math = vec![false; n];
    for &f in order {
        let func = &m.functions[f];
        let (mut sz, mut ok, mut has_math) = (0usize, true, false);
        visit::walk(&func.body, &mut |s| {
            sz += 1;
            if matches!(s, Stmt::Loop { .. }) {
                has_math = true;
            }
            if let Stmt::Store(p, _) = s
                && !matches!(p.root, PlaceRoot::Local(_) | PlaceRoot::Param(_))
            {
                ok = false;
            }
            if let Some(e) = s.expr() {
                match e {
                    Expr::Call(g, _) => {
                        if !keep[g.index()] {
                            sz += size[g.index()];
                            ok &= pure[g.index()];
                            has_math |= math[g.index()];
                        } else {
                            has_math = true;
                        }
                    }
                    Expr::Binary(op, a, _)
                        if !matches!(
                            op,
                            BinOp::And
                                | BinOp::Or
                                | BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                        ) && !(matches!(op, BinOp::Add | BinOp::Sub)
                            && !m.types.has_float(func.value_ty(*a))) =>
                    {
                        has_math = true;
                    }
                    Expr::Builtin(b, _) if !matches!(b, Builtin::Min | Builtin::Max) => {
                        has_math = true;
                    }
                    Expr::Texture(op, ..)
                        if small_calls
                            && !matches!(
                                op,
                                TextureOp::Sample
                                    | TextureOp::SampleBias
                                    | TextureOp::SampleCompare
                            ) =>
                    {
                        has_math = true;
                    }
                    Expr::ArrayLength(p)
                        if small_calls
                            && matches!(p.root, PlaceRoot::Resource(_))
                            && read_only(m, p) =>
                    {
                        has_math = true;
                    }
                    Expr::EntryInput(_)
                    | Expr::Barrier
                    | Expr::Subgroup(..)
                    | Expr::Discard
                    | Expr::Atomic(..)
                    | Expr::Texture(..)
                    | Expr::TextureStore(..)
                    | Expr::Host(..)
                    | Expr::Mem(..)
                    | Expr::Addr(_)
                    | Expr::Run(_)
                    | Expr::ArrayLength(_) => ok = false,
                    _ => {}
                }
                e.for_each_place(&mut |p| match p.root {
                    PlaceRoot::Local(_) | PlaceRoot::Data(_) => {}
                    // A by-reference parameter is the caller's place, which the caller's call
                    // checks (a kept function has none: `signature`).
                    PlaceRoot::Param(_) => {}
                    // A copy specialized to uniform/storage-read data reads it directly from
                    // module-scope WGSL bindings (`specialize_uniform_calls`).
                    PlaceRoot::Resource(_)
                        if small_calls
                            && matches!(e, Expr::Load(_) | Expr::ArrayLength(_))
                            && read_only(m, p) =>
                    {
                        has_math = true;
                    }
                    _ => ok = false,
                });
            }
        });
        size[f] = sz;
        pure[f] = ok;
        math[f] = has_math;
        // How many scalars the arguments and the result hold: `None` if one isn't passed in
        // registers (or is passed by reference).
        let args = func.params.iter().try_fold(0usize, |n, p| {
            if p.by_ref { None } else { Some(n.saturating_add(scalars(m, p.ty, 0)?)) }
        });
        let ret = func.ret.map_or(Some(0), |t| scalars(m, t, 0));
        let signature = args.is_some() && ret.is_some() && !func.ret_ref;
        // Interval derivations: they're what nested derivations call from many places. And
        // any other big function whose arguments are a few registers' worth (value noise, a
        // part's shape): its body appears once, where inlined it would appear at every use of
        // the field (its distance, its gradient, its parts). Other code stays inlined, as M1
        // measured it: a field's parts called in a loop (the grazer's legs) ran slower as
        // calls, each copying its share of the uniform.
        let small = args.is_some_and(|n| n <= SMALL_ARGS) && ret.is_some_and(|n| n <= SMALL_ARGS);
        let big = if func.interval {
            sz >= OUTLINE_SIZE
        } else {
            small_calls && small && sz >= OUTLINE_SMALL
        };
        let shared = !copies.get(f).copied().unwrap_or(false) || calls[f] >= 2;
        keep[f] = !entry.contains(&f) && ok && has_math && signature && big && shared;
    }
    let biggest = entry.iter().map(|&e| size[e]).max().unwrap_or(0);
    (keep, biggest)
}

/// Inlines every call but those to `keep`'s functions, callees first.
pub(super) fn inline_all(m: &mut Module, keep: &[bool]) -> Result<()> {
    let (order, calls) = callee_order(m)?;
    let n = m.functions.len();
    let mut exits: Vec<Option<Function>> = vec![None; n];
    for f in order {
        inline_into(m, f, &mut exits, keep, &[], None)?;
        if calls[f] > 0 {
            exits[f] = exit_form(m, f);
        }
    }
    Ok(())
}

/// A copy of function `f` with every call it makes written in, callees first, its counted loops
/// written out (`unroll`), and its small struct locals split into a local a field (`split_locals`, the CPU's sizes), the parts of a struct it
/// builds read where they're built (`forward_extracts`): what a derivation that reads floats and
/// conditions alone can follow where `f` itself passes a struct of both through a call (a kit
/// outline's `Signed2` and `Near2`). The functions `f` reaches are copied, the copies calling
/// copies, so nothing else changes; the copies are left unreached. `None` where `f` reaches a
/// recursive call.
pub fn flattened_copy(m: &mut Module, f: FuncId) -> Option<FuncId> {
    let reach = visit::reachable(m, f, &[]);
    // A copy of each, by the function it copies.
    let mut copy: HashMap<FuncId, FuncId> = HashMap::new();
    for &g in &reach {
        let mut c = m.functions[g.index()].clone();
        c.name = format!("{}_flat", c.name);
        let id = m.add_function(c);
        copy.insert(g, id);
    }
    for &g in &reach {
        let id = copy[&g];
        let mut body = std::mem::take(&mut m.functions[id.index()].body);
        visit::walk_mut(&mut body, &mut |s| {
            if let Stmt::Let(_, Expr::Call(h, _)) | Stmt::Eval(Expr::Call(h, _)) = s
                && let Some(&c) = copy.get(h)
            {
                *h = c;
            }
        });
        m.functions[id.index()].body = body;
    }
    // Callees first; a cycle among them is a recursion, which stays as it is.
    let copies: Vec<usize> = reach.iter().map(|g| copy[g].index()).collect();
    let mut order = Vec::new();
    let mut state: HashMap<usize, u8> = HashMap::new();
    fn visit_copy(
        m: &Module,
        f: usize,
        state: &mut HashMap<usize, u8>,
        order: &mut Vec<usize>,
    ) -> bool {
        match state.get(&f) {
            Some(2) => return true,
            Some(1) => return false,
            _ => {}
        }
        state.insert(f, 1);
        for g in visit::calls(&m.functions[f].body) {
            if !visit_copy(m, g.index(), state, order) {
                return false;
            }
        }
        state.insert(f, 2);
        order.push(f);
        true
    }
    for &c in &copies {
        if !visit_copy(m, c, &mut state, &mut order) {
            return None;
        }
    }
    let n = m.functions.len();
    let keep = vec![false; n];
    let mut exits: Vec<Option<Function>> = vec![None; n];
    for c in order {
        inline_into(m, c, &mut exits, &keep, &[], None).ok()?;
        exits[c] = exit_form(m, c);
    }
    let fc = copy[&f];
    let mut func = std::mem::take(&mut m.functions[fc.index()]);
    // A counted loop written out, as a GPU module's is: a form carried round a loop is the hull
    // of its passes, so a sentinel it starts from (an outline's `none()`, 1e30 apart) was in
    // every pass's.
    crate::unroll::unroll(m, &mut func);
    split_locals(m, &mut func, Split::Cpu);
    scalarize_unit_enums(m, &mut func);
    forward(m, &mut func);
    forward_extracts(m, &mut func);
    forward(m, &mut func);
    promote(m, &mut func);
    forward_stores(m, &mut func);
    dce(&mut func);
    forward_extracts(m, &mut func);
    for _ in 0..4 {
        let mut changed = crate::const_fold::fold_constants(m, &mut func);
        if fold_constant_branches(m, &mut func) {
            forward_stores(m, &mut func);
            forward_extracts(m, &mut func);
            changed = true;
        }
        if !changed {
            break;
        }
        dce(&mut func);
    }
    cse(&mut func);
    dce(&mut func);
    m.functions[fc.index()] = func;
    Some(fc)
}

/// `f`'s single-exit form, for inlining: `None` when its body has one exit already.
fn exit_form(m: &mut Module, f: usize) -> Option<Function> {
    let func = std::mem::take(&mut m.functions[f]);
    let form = single_exit(m, &func).map(|(nf, _)| nf);
    m.functions[f] = func;
    form
}

/// Read-only-module version of [`inline_into`] for parallel wave execution in [`inline_by_size`].
fn inline_into_ro(
    m: &Module,
    orig: &Function,
    exits: &[Option<Function>],
    keep: &[bool],
    in_loops: &[bool],
    budget: Option<(usize, &[usize])>,
) -> Result<Function> {
    let mut func = orig.clone();
    let body = std::mem::take(&mut func.body);
    let rename = vec![None; func.values.len()];
    let size = budget.map_or(0, |_| size_of(&body));
    let mut cx = Inliner {
        m,
        exits,
        f: &mut func,
        rename,
        keep,
        in_loops,
        loops: 0,
        budget,
        size,
        at: None,
    };
    let body = cx.block(body);
    func.body = body?;
    Ok(func)
}

/// Inlines `f`'s calls to the functions `keep` doesn't hold for, whose bodies are flattened
/// already: `exits` has each one's single-exit form (`None`: its body has one exit already).
/// With a `budget`, a call is inlined only while the body stays that many statements or fewer.
fn inline_into(
    m: &mut Module,
    f: usize,
    exits: &mut [Option<Function>],
    keep: &[bool],
    in_loops: &[bool],
    budget: Option<(usize, &[usize])>,
) -> Result<()> {
    let mut func = std::mem::take(&mut m.functions[f]);
    let body = std::mem::take(&mut func.body);
    let rename = vec![None; func.values.len()];
    let size = budget.map_or(0, |_| size_of(&body));
    let mut cx = Inliner {
        m,
        exits,
        f: &mut func,
        rename,
        keep,
        in_loops,
        loops: 0,
        budget,
        size,
        at: None,
    };
    let body = cx.block(body);
    func.body = body?;
    m.functions[f] = func;
    Ok(())
}

/// A body's size: its statements, at every depth, but source locations.
pub(crate) fn size_of(b: &Block) -> usize {
    let mut n = 0;
    visit::walk(b, &mut |s| n += usize::from(!matches!(s, Stmt::At(_))));
    n
}

struct Inliner<'a> {
    m: &'a Module,
    exits: &'a [Option<Function>],
    f: &'a mut Function,
    /// Values of the function being flattened that now go by another name (a call's result),
    /// by `ValueId`.
    rename: Vec<Option<ValueId>>,
    /// The functions that stay calls.
    keep: &'a [bool],
    /// The functions of those that are inlined where they're called in a loop (none, if it's
    /// empty).
    in_loops: &'a [bool],
    /// How many loops the code being copied is in.
    loops: u32,
    /// The most statements the body may grow to, and each function's size (see `inline_into`).
    budget: Option<(usize, &'a [usize])>,
    /// The body's size so far, with what's inlined into it.
    size: usize,
    /// The caller's last source location, which its code after an inlined body is at again.
    at: Option<wrela_diag::Span>,
}

impl Inliner<'_> {
    /// Whether a call to `g` is inlined: it's not kept, it fits the budget (whose size it then
    /// takes), and it's not strict code called from relaxable code.
    fn inlines(&mut self, g: FuncId) -> bool {
        // Strict code stays a call in presentation code (a relaxed build's, lowering's
        // `mark_relaxable`): inlined, relaxed SIMD would reach what it computes.
        if self.f.relaxable && !self.m.functions[g.index()].relaxable {
            return false;
        }
        let in_loop = self.loops > 0 && self.in_loops.get(g.index()).copied().unwrap_or(false);
        if self.keep[g.index()] && !in_loop {
            return false;
        }
        match self.budget {
            None => true,
            Some((most, sizes)) => {
                let grown = self.size + sizes[g.index()];
                let fits = grown <= most;
                if fits {
                    self.size = grown;
                }
                fits
            }
        }
    }

    fn block(&mut self, b: Block) -> Result<Block> {
        let mut out = Vec::new();
        for mut s in b {
            let rename = &self.rename;
            s.for_each_value_mut(&mut |x| *x = rename[x.index()].unwrap_or(*x));
            match s {
                Stmt::Let(_, Expr::Call(g, _)) | Stmt::Eval(Expr::Call(g, _))
                    if !self.inlines(g) =>
                {
                    out.push(s);
                }
                Stmt::Let(v, Expr::Call(g, args)) => {
                    let ty = self.f.value_ty(v);
                    self.rename[v.index()] = self.inline(g, &args, Some(ty), &mut out)?;
                    out.extend(self.at.map(Stmt::At));
                }
                Stmt::Eval(Expr::Call(g, args)) => {
                    self.inline(g, &args, None, &mut out)?;
                    out.extend(self.at.map(Stmt::At));
                }
                Stmt::At(span) => {
                    self.at = Some(span);
                    out.push(s);
                }
                Stmt::If { cond, then, else_, results } => {
                    let then = self.block(then)?;
                    let else_ = self.block(else_)?;
                    out.push(Stmt::If { cond, then, else_, results });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    self.loops += 1;
                    let body = self.block(body);
                    let continuing = self.block(continuing);
                    self.loops -= 1;
                    out.push(Stmt::Loop { iter_args, body: body?, continuing: continuing?, results });
                }
                other => out.push(other),
            }
        }
        Ok(out)
    }

    /// Copies `g`'s body (already flattened) into `out`, returning the value its result now is.
    /// `ty` is the result's type (a pointer, for a projection).
    fn inline(
        &mut self,
        g: FuncId,
        args: &[Arg],
        ty: Option<TypeId>,
        out: &mut Block,
    ) -> Result<Option<ValueId>> {
        let callee = self.exits[g.index()].as_ref().unwrap_or(&self.m.functions[g.index()]);
        let locals = callee.locals.iter().map(|l| self.f.new_local(l.name.clone(), l.ty)).collect();
        let values = vec![None; callee.values.len()];
        let mut cx = Copier { callee, caller: self.f, args, values, locals, result: None };
        let copied = cx.block(&callee.body)?;
        let result = cx.result;
        // In a loop, the calls the body kept are in the loop now: those a loop inlines are.
        let copied = if self.loops > 0
            && !self.in_loops.is_empty()
            && visit::any(&copied, &mut |s| s.expr().and_then(Expr::callee).is_some())
        {
            self.rename.resize(self.f.values.len(), None);
            self.block(copied)?
        } else {
            copied
        };
        out.extend(copied);
        // The result, if a call inlined just now gave it.
        let result = result.map(|r| resolve(&self.rename, r));
        // A body that never ends (it loops forever, or traps) has no `return` to take the
        // result from: what follows the call never runs, but needs a value.
        Ok(match (result, ty) {
            (None, Some(t)) => Some(self.f.let_(out, t, Expr::Zero(t))),
            (r, _) => r,
        })
    }
}

/// A callee's body, copied into its caller with the call's arguments for its parameters.
struct Copier<'a> {
    callee: &'a Function,
    caller: &'a mut Function,
    args: &'a [Arg],
    /// The caller's value for each of the callee's, by `ValueId`, once it's defined.
    values: Vec<Option<ValueId>>,
    /// The caller's local for each of the callee's, by `LocalId`.
    locals: Vec<LocalId>,
    /// The value the callee returns.
    result: Option<ValueId>,
}

impl Copier<'_> {
    fn block(&mut self, b: &Block) -> Result<Block> {
        let mut out = Vec::new();
        for s in b {
            match s {
                Stmt::Let(v, Expr::Param(i)) => match &self.args[*i as usize] {
                    // A by-value parameter is the argument itself.
                    Arg::Value(a) => self.values[v.index()] = Some(*a),
                    Arg::Place(_) => {
                        return Err(Error::internal("a by-value parameter given a place"));
                    }
                },
                Stmt::Let(v, e) => {
                    let e = self.expr(e)?;
                    let nv = self.caller.new_value(self.callee.value_ty(*v));
                    self.values[v.index()] = Some(nv);
                    out.push(Stmt::Let(nv, e));
                }
                Stmt::Eval(e) => out.push(Stmt::Eval(self.expr(e)?)),
                Stmt::Store(p, x) => out.push(Stmt::Store(self.place(p)?, self.val(*x)?)),
                Stmt::If { cond, then, else_, results } => {
                    let cond = self.val(*cond)?;
                    let then = self.block(then)?;
                    let else_ = self.block(else_)?;
                    let mut new_results = Vec::with_capacity(results.len());
                    for &r in results {
                        let nr = self.caller.new_value(self.callee.value_ty(r));
                        self.values[r.index()] = Some(nr);
                        new_results.push(nr);
                    }
                    out.push(Stmt::If { cond, then, else_, results: new_results });
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    let mut new_iter_args = Vec::with_capacity(iter_args.len());
                    for &(init, param) in iter_args {
                        let ni = self.val(init)?;
                        let np = self.caller.new_value(self.callee.value_ty(param));
                        self.values[param.index()] = Some(np);
                        new_iter_args.push((ni, np));
                    }
                    let body = self.block(body)?;
                    let continuing = self.block(continuing)?;
                    let mut new_results = Vec::with_capacity(results.len());
                    for &r in results {
                        let nr = self.caller.new_value(self.callee.value_ty(r));
                        self.values[r.index()] = Some(nr);
                        new_results.push(nr);
                    }
                    out.push(Stmt::Loop {
                        iter_args: new_iter_args,
                        body,
                        continuing,
                        results: new_results,
                    });
                }
                Stmt::Yield(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Yield(nvs));
                }
                Stmt::Break(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Break(nvs));
                }
                Stmt::Continue(vs) => {
                    let nvs = vs.iter().map(|&x| self.val(x)).collect::<Result<Vec<_>>>()?;
                    out.push(Stmt::Continue(nvs));
                }
                // Single exit: the one `return` is the body's last statement.
                Stmt::Return(Some(x)) => self.result = Some(self.val(*x)?),
                Stmt::Return(None) => {}
                Stmt::Trap | Stmt::At(_) => out.push(s.clone()),
            }
        }
        Ok(out)
    }

    fn place(&self, p: &Place) -> Result<Place> {
        let mut path = Vec::new();
        let root = match &p.root {
            PlaceRoot::Local(l) => PlaceRoot::Local(self.locals[l.index()]),
            PlaceRoot::Resource(r) => PlaceRoot::Resource(*r),
            PlaceRoot::Data(d) => PlaceRoot::Data(*d),
            PlaceRoot::Ptr(v) => PlaceRoot::Ptr(self.val(*v)?),
            PlaceRoot::Param(i) => match &self.args[*i as usize] {
                Arg::Place(a) => {
                    path.extend(a.path.iter().cloned());
                    a.root.clone()
                }
                Arg::Value(_) => {
                    return Err(Error::internal("a by-reference parameter given a value"));
                }
            },
        };
        for proj in &p.path {
            path.push(match proj {
                Proj::Index(v) => Proj::Index(self.val(*v)?),
                other => other.clone(),
            });
        }
        Ok(Place { root, path })
    }

    fn expr(&self, e: &Expr) -> Result<Expr> {
        let mut e = e.clone();
        match &mut e {
            Expr::Load(p) | Expr::Run(p) | Expr::Addr(p) | Expr::ArrayLength(p) => {
                *p = self.place(p)?;
            }
            Expr::Atomic(_, p, xs) => {
                *p = self.place(p)?;
                for x in xs.iter_mut() {
                    *x = self.val(*x)?;
                }
            }
            // A call to a function that stays one.
            Expr::Call(_, args) => {
                for a in args.iter_mut() {
                    match a {
                        Arg::Value(x) => *x = self.val(*x)?,
                        Arg::Place(p) => *p = self.place(p)?,
                    }
                }
            }
            _ => {
                let mut err = None;
                e.for_each_value_mut(&mut |x| match self.val(*x) {
                    Ok(v) => *x = v,
                    Err(m) => err = Some(m),
                });
                if let Some(m) = err {
                    return Err(m);
                }
            }
        }
        Ok(e)
    }

    fn val(&self, v: ValueId) -> Result<ValueId> {
        self.values[v.index()]
            .ok_or_else(|| Error::internal(format!("v{} used before it's defined", v.0)))
    }
}

// ---- inlining on the CPU --------------------------------------------------------------------

/// The size of a body, in statements once its own callees are inlined, that the CPU inlines at
/// each of its calls; and at each of its calls in a loop, where a call costs the most (a
/// fold's step over an array of parts, called once per part). 125, not 0.5's 250: the frozen
/// herd's gzipped WASM is 4% smaller and the grazer's 16%, and neither's frame is slower in
/// Chrome or wasmtime (toolchain 0.6, §A15 of the world-class plan; the commit has the numbers).
/// A call in a loop keeps its larger limit.
const CPU_INLINE_SIZE: usize = 125;
const CPU_LOOP_INLINE_SIZE: usize = 600;

/// The most statements a CPU function grows to with what's inlined into it.
const CPU_BUDGET: usize = 4000;

/// The most statements a small function's copies may add up to, at all of its calls, for it to
/// be inlined at each: past it, it's inlined only at its calls in a loop. Functions that many
/// places call (`sin` and `cos` with their range reduction, `Vec::push`, `free`) were copied
/// into each, and the copies were 0.6 MB of the Last Green's 8.8 MB of WASM; outside a loop a
/// call costs little next to such a body, and the floor's CPU frame didn't change (2026-10-11).
/// Bodies under `CPU_SPREAD_LEAST` statements are inlined however many places call them: a call
/// and its arguments are about as big.
pub(super) const CPU_SPREAD: usize = 6000;
pub(super) const CPU_SPREAD_LEAST: usize = 32;

/// Inlines calls on the CPU (AC12): calls to small functions (in a loop only, when the copies at
/// all their calls would be too many statements: `CPU_SPREAD`), and the one call to a function
/// that only one place calls. A closure is a function of its own, called by an instance of the
/// function it's passed to that takes it alone; so a query that takes a closure, such as
/// `each_within`, becomes the loop a hand-written query is. The closure's body is in the loop,
/// and what it captures by reference is the caller's own locals again: an inlined callee's
/// by-reference parameter is its argument's place, so a captured scalar's address isn't taken
/// and it stays in a WASM local. (Neither wasmtime nor a browser's compiler inlines across
/// WASM functions dependably.)
///
/// Recursive functions stay calls, as do counted ones (each call counts depth, language.md
/// §8). Inlined code keeps its source locations, so a trap's location is the same; a stack
/// trace no longer shows the calls that were inlined. The functions nothing reaches any more
/// are removed.
pub fn inline_cpu(m: &mut Module) -> Result<()> {
    par_functions_mut(m, |m_ref, func| {
        fold_constant_branches(m_ref, func);
    });
    inline_by_size(m)?;
    // Inlined, a predicate whose body folded to a constant is that constant in its caller: the
    // branch on it folds now, and with it what only that branch reached (a pipeline among it).
    // A fold can make another branch's condition known through a local it settled, in the same
    // function: each function folds until nothing does. Each fold removes a branch, so it ends.
    par_functions_mut(m, |m_ref, func| {
        while fold_constant_branches(m_ref, func) {
            tidy(m_ref, func);
        }
    });
    remove_unreached(m);
    Ok(())
}

/// Cached post-inline/post-tidy result for one CPU function, keyed by its bottom-up Merkle hash
/// over `(module_env, pre_inline_fn, recursive, counted, sites, root, inlinable_callee_merkles)`.
#[derive(Clone)]
struct CachedInlinedFn {
    func: Function,
    exit: Option<Function>,
    size: usize,
    keep: bool,
    in_loops: bool,
}

fn inline_fn_cache() -> &'static RwLock<HashMap<[u8; 32], Arc<CachedInlinedFn>>> {
    static CACHE: OnceLock<RwLock<HashMap<[u8; 32], Arc<CachedInlinedFn>>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(HashMap::new()))
}

fn default_inline_cache_entries() -> usize {
    static DEFAULT_MAX: OnceLock<usize> = OnceLock::new();
    *DEFAULT_MAX.get_or_init(|| {
        #[cfg(target_os = "linux")]
        {
            if let Ok(text) = std::fs::read_to_string("/proc/meminfo") {
                for line in text.lines() {
                    if let Some(rest) = line.strip_prefix("MemTotal:")
                        && let Some(kb) =
                            rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok())
                    {
                        if kb / 1024 <= 16_384 {
                            return 2_048;
                        }
                        break;
                    }
                }
            }
        }
        6_144
    })
}

fn max_inline_cache_entries() -> usize {
    if let Ok(v) = std::env::var("WRELA_INLINE_CACHE_MAX")
        && let Ok(n) = v.parse::<usize>()
    {
        return n;
    }
    default_inline_cache_entries()
}

/// Skip caching very large post-inline functions (e.g. mega-dispatchers) so a handful of huge
/// functions cannot pin hundreds of MiB in the per-function inline cache.
const MAX_CACHED_INLINE_FN_SIZE: usize = 2_048;

/// Clears the process-local per-function CPU inline cache to reclaim RAM when idle or under
/// memory pressure.
pub fn clear_inline_cache() {
    if let Ok(mut guard) = inline_fn_cache().write() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

/// Number of entries currently held in the process-local CPU inline cache.
pub fn inline_cache_len() -> usize {
    inline_fn_cache().read().map(|g| g.len()).unwrap_or(0)
}

fn build_threads(limit: usize) -> usize {
    std::env::var("WRELA_BUILD_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()))
        .max(1)
        .min(limit.max(1))
}

/// Runs `op(&m, &mut func)` over every function in `m.functions` in parallel while preserving
/// exact function order. `m.functions` is temporarily moved out so `op` can read `m.types` and
/// `m.data` safely across threads without touching sibling functions.
fn par_functions_mut(m: &mut Module, op: impl Fn(&Module, &mut Function) + Sync) {
    let mut funcs = std::mem::take(&mut m.functions);
    let n = funcs.len();
    let threads = build_threads(n);
    if threads <= 1 || n < 16 {
        for f in &mut funcs {
            op(m, f);
        }
    } else {
        let m_ref: &Module = m;
        let chunk = n.div_ceil(threads);
        std::thread::scope(|s| {
            for slice in funcs.chunks_mut(chunk) {
                let op_ref = &op;
                s.spawn(move || {
                    for f in slice {
                        op_ref(m_ref, f);
                    }
                });
            }
        });
    }
    m.functions = funcs;
}

/// [`inline_cpu`]'s inlining, callees first in parallel topological waves with a per-function
/// bottom-up Merkle RAM cache (bit-exact with sequential postorder).
fn inline_by_size(m: &mut Module) -> Result<()> {
    let n = m.functions.len();
    if n == 0 {
        return Ok(());
    }
    let threads = build_threads(n);
    let use_cache =
        std::env::var_os("WRELA_INLINE_CACHE").as_deref() != Some(std::ffi::OsStr::new("off"));

    // 1. Collect direct callees per function (in parallel for large modules).
    let callees: Vec<Vec<FuncId>> = if threads <= 1 || n < 32 {
        m.functions.iter().map(|f| visit::calls(&f.body)).collect()
    } else {
        let funcs = &m.functions;
        let chunk = n.div_ceil(threads);
        let parts: Vec<Vec<Vec<FuncId>>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for slice in funcs.chunks(chunk) {
                hs.push(s.spawn(move || slice.iter().map(|f| visit::calls(&f.body)).collect()));
            }
            hs.into_iter().map(|h| h.join().expect("callees worker panicked")).collect()
        });
        parts.into_iter().flatten().collect()
    };

    let mut sites = vec![0u32; n];
    for g in callees.iter().flatten() {
        sites[g.index()] += 1;
    }
    let mut root = vec![false; n];
    for f in roots(m) {
        root[f] = true;
    }
    let recursive = recursive(&callees);

    // Pre-intern `bool` and any `Ptr(ret)` types needed by `single_exit_ro` so waves run read-only.
    let bool_ty = m.types.bool();
    let mut ret_ptr_tys: Vec<Option<TypeId>> = Vec::with_capacity(n);
    for f in 0..n {
        let ptr_ty = if m.functions[f].ret_ref && !recursive[f] && !m.functions[f].counted {
            m.functions[f].ret.map(|t| m.types.intern(TypeDef::Ptr(t)))
        } else {
            None
        };
        ret_ptr_tys.push(ptr_ty);
    }

    // 2. Build topological waves over non-recursive callee edges (strictly acyclic DAG).
    let mut unique_nonrec_callees: Vec<Vec<usize>> = Vec::with_capacity(n);
    for (f, cs) in callees.iter().enumerate() {
        let mut deps: Vec<usize> =
            cs.iter().map(|g| g.index()).filter(|&g| g != f && !recursive[g]).collect();
        deps.sort_unstable();
        deps.dedup();
        unique_nonrec_callees.push(deps);
    }
    fn wave_depth(f: usize, deps: &[Vec<usize>], memo: &mut [u32]) -> u32 {
        if memo[f] != u32::MAX {
            return memo[f];
        }
        let mut d = 0u32;
        for &g in &deps[f] {
            d = d.max(wave_depth(g, deps, memo) + 1);
        }
        memo[f] = d;
        d
    }
    let mut depth = vec![u32::MAX; n];
    let mut max_depth = 0u32;
    for f in 0..n {
        max_depth = max_depth.max(wave_depth(f, &unique_nonrec_callees, &mut depth));
    }
    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_depth as usize + 1];
    for (f, &d) in depth.iter().enumerate() {
        waves[d as usize].push(f);
    }

    // 3. Precompute module env hash and per-function pre-inlining hashes in parallel.
    let env_hash: [u8; 32] = if use_cache {
        let mut h = Sha256::new();
        h.update(b"wrelainl\x00\x01");
        crate::fingerprint::feed_module_env(m, &mut |b| h.update(b));
        h.finalize().into()
    } else {
        [0u8; 32]
    };
    let pre_hashes: Vec<[u8; 32]> = if !use_cache {
        Vec::new()
    } else if threads <= 1 || n < 32 {
        m.functions
            .iter()
            .map(|f| {
                let mut h = Sha256::new();
                crate::fingerprint::feed_function_standalone(f, &mut |b| h.update(b));
                h.finalize().into()
            })
            .collect()
    } else {
        let funcs = &m.functions;
        let chunk = n.div_ceil(threads);
        let parts: Vec<Vec<[u8; 32]>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for slice in funcs.chunks(chunk) {
                hs.push(s.spawn(move || {
                    slice
                        .iter()
                        .map(|f| {
                            let mut h = Sha256::new();
                            crate::fingerprint::feed_function_standalone(f, &mut |b| h.update(b));
                            h.finalize().into()
                        })
                        .collect()
                }));
            }
            hs.into_iter().map(|h| h.join().expect("pre_hash worker panicked")).collect()
        });
        parts.into_iter().flatten().collect()
    };

    let mut keep = vec![true; n];
    let mut in_loops = vec![false; n];
    let mut sizes = vec![0usize; n];
    let mut exits: Vec<Option<Function>> = vec![None; n];
    let mut merkle: Vec<[u8; 32]> = vec![[0u8; 32]; n];

    let cache = inline_fn_cache();
    let max_entries = if use_cache { max_inline_cache_entries() } else { 0 };
    let can_store_cache = use_cache && max_entries > 0;

    enum WaveEntry {
        Hit(Arc<CachedInlinedFn>),
        Miss(CachedInlinedFn),
    }

    // 4. Process waves bottom-up; functions within a wave are 100% independent.
    for wave in waves {
        if wave.is_empty() {
            continue;
        }
        let process_one = |f: usize| -> Result<(usize, [u8; 32], WaveEntry)> {
            let key = if use_cache {
                let mut h = Sha256::new();
                h.update(env_hash);
                h.update(pre_hashes[f]);
                h.update([
                    u8::from(recursive[f]),
                    u8::from(m.functions[f].counted),
                    u8::from(root[f]),
                ]);
                h.update(sites[f].to_le_bytes());
                h.update((unique_nonrec_callees[f].len() as u32).to_le_bytes());
                for &g in &unique_nonrec_callees[f] {
                    h.update((g as u32).to_le_bytes());
                    h.update([u8::from(keep[g]), u8::from(in_loops[g])]);
                    if !keep[g] || in_loops[g] {
                        h.update((sizes[g] as u64).to_le_bytes());
                        h.update(merkle[g]);
                    }
                }
                h.finalize().into()
            } else {
                [0u8; 32]
            };

            if use_cache
                && let Ok(guard) = cache.read()
                && let Some(hit) = guard.get(&key)
            {
                return Ok((f, key, WaveEntry::Hit(Arc::clone(hit))));
            }

            let mut func = inline_into_ro(
                m,
                &m.functions[f],
                &exits,
                &keep,
                &in_loops,
                Some((CPU_BUDGET, &sizes)),
            )?;
            tidy(m, &mut func);
            let sz = size_of(&func.body);
            let once = sites[f] == 1 && !root[f];
            let mut k = true;
            let mut il = false;
            let mut ex = None;
            if !recursive[f] && !func.counted {
                let spread = sz >= CPU_SPREAD_LEAST && sz * sites[f] as usize > CPU_SPREAD;
                if (sz <= CPU_INLINE_SIZE && !spread) || once {
                    k = false;
                    ex = single_exit_ro(&m.types, bool_ty, ret_ptr_tys[f], &func).map(|(nf, _)| nf);
                } else if sz <= CPU_LOOP_INLINE_SIZE {
                    il = true;
                    ex = single_exit_ro(&m.types, bool_ty, ret_ptr_tys[f], &func).map(|(nf, _)| nf);
                }
            }
            Ok((
                f,
                key,
                WaveEntry::Miss(CachedInlinedFn { func, exit: ex, size: sz, keep: k, in_loops: il }),
            ))
        };

        let wave_results: Vec<Result<(usize, [u8; 32], WaveEntry)>> =
            if threads <= 1 || wave.len() < 8 {
                wave.into_iter().map(process_one).collect()
            } else {
                let w_threads = threads.min(wave.len());
                let chunk = wave.len().div_ceil(w_threads);
                let parts: Vec<Vec<Result<(usize, [u8; 32], WaveEntry)>>> =
                    std::thread::scope(|s| {
                        let mut hs = Vec::new();
                        for slice in wave.chunks(chunk) {
                            let proc_ref = &process_one;
                            hs.push(s.spawn(move || slice.iter().map(|&f| proc_ref(f)).collect()));
                        }
                        hs.into_iter()
                            .map(|h| h.join().expect("inline_by_size worker panicked"))
                            .collect()
                    });
                parts.into_iter().flatten().collect()
            };

        let mut to_store: Vec<([u8; 32], CachedInlinedFn)> = Vec::new();
        for res in wave_results {
            let (f, key, item) = res?;
            merkle[f] = key;
            match item {
                WaveEntry::Hit(hit) => {
                    m.functions[f] = hit.func.clone();
                    exits[f] = hit.exit.clone();
                    sizes[f] = hit.size;
                    keep[f] = hit.keep;
                    in_loops[f] = hit.in_loops;
                }
                WaveEntry::Miss(mut entry) => {
                    sizes[f] = entry.size;
                    keep[f] = entry.keep;
                    in_loops[f] = entry.in_loops;
                    if can_store_cache && entry.size <= MAX_CACHED_INLINE_FN_SIZE {
                        m.functions[f] = entry.func.clone();
                        exits[f] = entry.exit.clone();
                        entry.func.values.shrink_to_fit();
                        entry.func.locals.shrink_to_fit();
                        entry.func.body.shrink_to_fit();
                        if let Some(ref mut ex) = entry.exit {
                            ex.values.shrink_to_fit();
                            ex.locals.shrink_to_fit();
                            ex.body.shrink_to_fit();
                        }
                        to_store.push((key, entry));
                    } else {
                        m.functions[f] = entry.func;
                        exits[f] = entry.exit;
                    }
                }
            }
        }
        if !to_store.is_empty()
            && can_store_cache
            && let Ok(mut guard) = cache.write()
        {
            if guard.len() + to_store.len() >= max_entries {
                guard.clear();
                guard.shrink_to_fit();
            }
            for (k, v) in to_store {
                if guard.len() < max_entries {
                    guard.insert(k, Arc::new(v));
                }
            }
        }
    }
    Ok(())
}


/// The functions a CPU module's code is entered at: its exports, its tasks and its thread
/// entries.
pub(super) fn roots(m: &Module) -> Vec<usize> {
    let exports = m.exports.iter().map(|e| e.1);
    let entries = m.thread_entries.iter().map(|e| e.1);
    exports.chain(m.tasks.iter().copied()).chain(entries).map(|f| f.index()).collect()
}

/// An order of the functions in which each comes after those it calls, but where calls make a
/// cycle (each function in a cycle comes after the callees outside it).
/// Which functions are in a cycle of calls: Tarjan's strongly connected components.
pub(super) fn recursive(callees: &[Vec<FuncId>]) -> Vec<bool> {
    struct Tarjan<'a> {
        callees: &'a [Vec<FuncId>],
        index: Vec<u32>,
        low: Vec<u32>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: u32,
        cyclic: Vec<bool>,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, f: usize) {
            (self.index[f], self.low[f]) = (self.next, self.next);
            self.next += 1;
            self.stack.push(f);
            self.on_stack[f] = true;
            let callees = self.callees;
            for g in callees[f].iter().map(|g| g.index()) {
                if self.index[g] == u32::MAX {
                    self.visit(g);
                    self.low[f] = self.low[f].min(self.low[g]);
                } else if self.on_stack[g] {
                    self.low[f] = self.low[f].min(self.index[g]);
                }
            }
            if self.low[f] == self.index[f] {
                let mut component = Vec::new();
                while let Some(g) = self.stack.pop() {
                    self.on_stack[g] = false;
                    component.push(g);
                    if g == f {
                        break;
                    }
                }
                let cyclic = component.len() > 1 || callees[f].iter().any(|g| g.index() == f);
                for g in component {
                    self.cyclic[g] = cyclic;
                }
            }
        }
    }
    let n = callees.len();
    let mut t = Tarjan {
        callees,
        index: vec![u32::MAX; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        cyclic: vec![false; n],
    };
    for f in 0..n {
        if t.index[f] == u32::MAX {
            t.visit(f);
        }
    }
    t.cyclic
}

/// Removes the CPU functions that nothing reaches from the module's roots, and renumbers the
/// rest.
pub(super) fn remove_unreached(m: &mut Module) {
    let remap = retain_reached(m, roots(m));
    let renumber = |f: &mut FuncId| *f = FuncId(remap[f.index()].expect("a reached function"));
    m.exports.iter_mut().for_each(|e| renumber(&mut e.1));
    m.tasks.iter_mut().for_each(renumber);
    m.thread_entries.iter_mut().for_each(|e| renumber(&mut e.1));
}

/// Removes the functions that nothing reaches from `roots`, and renumbers the calls in the
/// rest: each function's new index, by its old one.
pub(super) fn retain_reached(m: &mut Module, roots: Vec<usize>) -> Vec<Option<u32>> {
    let mut reached = vec![false; m.functions.len()];
    let mut work = roots;
    while let Some(f) = work.pop() {
        if !std::mem::replace(&mut reached[f], true) {
            visit::walk(&m.functions[f].body, &mut |s| {
                if let Some(g) = s.expr().and_then(Expr::callee) {
                    work.push(g.index());
                }
            });
        }
    }
    let remap = retain_by_index(&mut m.functions, |i| reached[i]);
    for f in &mut m.functions {
        visit::walk_mut(&mut f.body, &mut |s| {
            if let Stmt::Let(_, Expr::Call(g, _)) | Stmt::Eval(Expr::Call(g, _)) = s {
                *g = FuncId(remap[g.index()].expect("a callee is reached"));
            }
        });
    }
    remap
}


/// Whether module `m`, every call inlined and what its constants decide folded (constants
/// computed, branches on them kept to the side taken, dead code dropped), has entry points
/// within [`INLINE_LIMIT`] statements each: what `outlined` measures, after the folding that
/// inlining makes possible.
pub(super) fn folded_fits(m: &Module) -> Result<bool> {
    let mut c = m.clone();
    let none = vec![false; c.functions.len()];
    inline_all(&mut c, &none)?;
    let entries: Vec<usize> = c.entry_points.iter().map(|e| e.function.index()).collect();
    let mut biggest = 0;
    for i in entries {
        let mut f = std::mem::take(&mut c.functions[i]);
        for _ in 0..4 {
            scalarize_unit_enums(&c, &mut f);
            forward_extracts(&c, &mut f);
            let mut changed = crate::const_fold::fold_constants(&mut c, &mut f);
            if range_simplify(&c, &mut f) {
                changed = true;
            }
            if fold_constant_branches(&c, &mut f) {
                forward_stores(&c, &mut f);
                changed = true;
            }
            dce(&mut f);
            if !changed {
                break;
            }
        }
        let mut sz = 0usize;
        visit::walk(&f.body, &mut |_| sz += 1);
        biggest = biggest.max(sz);
        c.functions[i] = f;
    }
    Ok(biggest <= INLINE_LIMIT)
}

/// The statements a module flattened with `keep` holds: each entry point with what it inlines,
/// and each kept function once, with what it inlines. `order` is `callee_order`'s.
pub(super) fn flattened_size(m: &Module, order: &[usize], keep: &[bool]) -> usize {
    let mut size = vec![0usize; m.functions.len()];
    for &f in order {
        let mut sz = 0;
        visit::walk(&m.functions[f].body, &mut |s| {
            sz += 1;
            if let Some(Expr::Call(g, _)) = s.expr()
                && !keep[g.index()]
            {
                sz += size[g.index()];
            }
        });
        size[f] = sz;
    }
    let entries: usize = m.entry_points.iter().map(|e| size[e.function.index()]).sum();
    let kept: usize = (0..m.functions.len()).filter(|&f| keep[f]).map(|f| size[f]).sum();
    entries + kept
}

