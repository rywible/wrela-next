//! Build-Time Tape ISA v3 Compiler (`std::derive::tape_v3_pack`, `tape_v3_pack_with`,
//! `tape_v3_subtapes` — `docs/plans/compiler-frontier.md` §8–§9).
//!
//! Compiles any Wrela field `f(captures..., p: vec3) -> f32 | (f32, T)` directly at build time
//! into packed 64-bit Tape ISA v3 `vec4u` bytecode stored in static `Module::data` (`PlaceRoot::Data`):
//! 1. Reuses `derive::tape::derive` to handle all Wrela IR constructs (`Matrix`, `Known::*`,
//!    `one_exit`, 16-bit integer pairs, structs/arrays), then symbolically executes the derived
//!    tape-builder IR in Rust to extract the exact SSA op DAG + runtime capture expressions
//!    (eliminating `Building<20480, 512>` and `Taped<20480, 512>` stack frames completely).
//! 2. Runs build-time copy-prop, algebraic folding, GVN/CSE, superinstruction fusion (`FMA`,
//!    `FADE5`, `FOLD_SYMM`, `MOD_CELL`, `SKIP_IF_SCALE_LT`), backward DCE, Sethi-Ullman
//!    minimum-register DAG scheduling, coalescing linear-scan register allocation, and 3-deep
//!    hardware accumulator routing (`REG_ACC = 32`, `REG_TOS = 33`, `REG_NOS = 34`).
//! 3. Performs module-wide SHA-256 `SubtapeTable` deduplication (`CALL_SUBTAPE`/`RET_SUBTAPE`,
//!    max call depth 2) across all Kinds in the module before finalizing static `Data` blobs.


mod bvh;
mod compile;
mod isa;
mod regalloc;
mod subtape;
mod sym_exec;

pub use subtape::{PendingTapeV3, TapeV3Helpers, TapeV3Pool};

use super::*;
use compile::compile_build_ops_to_v3;
use isa::{CONST, COPY, ConstOrCap, X, Y, Z};
use std::collections::{HashMap, HashSet};
use sym_exec::{SymConst, SymState, SymVal};

/// Entry point called by `toolchain/lower/src/derive.rs` for `std::derive::tape_v3_pack` and
/// `std::derive::tape_v3_pack_with`. Compiles `f` at build time into packed 64-bit Tape ISA v3
/// bytecode and queues it in `pool` for module-wide SHA-256 subtape deduplication.
#[allow(clippy::too_many_arguments)]
pub fn derive_tape_v3(
    m: &mut Module,
    cache: &mut DeriveCache,
    pool: &mut TapeV3Pool,
    wrapper_fn: FuncId,
    f: FuncId,
    ncap: u32,
    with: bool,
    max_regs: u32,
    helpers: TapeV3Helpers,
) -> Result<()> {
    let lay = super::tape::Layout::of(&m.types, helpers.building_fns)?;
    let func = m.functions[f.index()].derived_signature();
    let xi = ncap as usize;
    let x_ty = func.params.get(xi).ok_or_else(|| Error::internal("tape_v3: no input param"))?.ty;
    if m.types.get(x_ty) != &TypeDef::Vector(Scalar::F32, 3) {
        return Err(Error::not_tapeable("`tape_v3_pack` requires a `vec3` input"));
    }
    let ret = func.ret.ok_or_else(|| Error::internal("tape_v3: function returns nothing"))?;
    let mut mask = vec![0; func.params.len()];
    mask[xi] = all_bits(&m.types, x_ty);
    // Reuse battle-tested `derive::tape::derive` to lower `f` into a tape-building IR function `d`.
    let d = super::tape::derive(m, cache, f, mask.clone(), lay, false)?;
    let returns = returns_active(m, cache, f, mask, Mode::Interval) != 0;

    // Build symbolic capture environment corresponding to `wrapper_fn`'s first `ncap` params!
    let wfn_clone = m.functions[wrapper_fn.index()].clone();
    let types_clone = m.types.clone();
    let mut sym = SymState {
        m,
        types: types_clone,
        g: wfn_clone,
        cap_body: Vec::new(),
        fns: helpers.building_fns,
        ops: Vec::new(),
        consts: Vec::new(),
        seen: HashMap::new(),
        seen_pair: HashMap::new(),
        place_cache: HashMap::new(),
        u32_const_cache: HashMap::new(),
        steps: 0,
        speculative_depth: 0,
    };

    // Emit X, Y, Z input ops (indices 0, 1, 2).
    let rx = sym.push_one(X, 0, 0, ConstOrCap::Const(0.0));
    let ry = sym.push_one(Y, 0, 0, ConstOrCap::Const(0.0));
    let rz = sym.push_one(Z, 0, 0, ConstOrCap::Const(0.0));
    let x_regs = SymVal::Agg(
        x_ty,
        vec![
            SymVal::Const(SymConst::F32(rx as f32)),
            SymVal::Const(SymConst::F32(ry as f32)),
            SymVal::Const(SymConst::F32(rz as f32)),
        ],
    );
    let x_val = SymVal::Agg(
        x_ty,
        vec![
            SymVal::Const(SymConst::F32(0.137)),
            SymVal::Const(SymConst::F32(0.271)),
            SymVal::Const(SymConst::F32(0.319)),
        ],
    );

    let mut d_args: Vec<SymVal> = Vec::with_capacity(ncap as usize + 3);
    for i in 0..ncap {
        let p = &sym.g.params[i as usize];
        let pty = p.ty;
        if p.by_ref {
            d_args.push(SymVal::PlaceRef(Place::root(PlaceRoot::Param(i)), pty));
        } else {
            let vid = sym.g.let_(&mut sym.cap_body, pty, Expr::Param(i));
            d_args.push(SymVal::Cap(vid, pty));
        }
    }
    d_args.push(x_val);
    d_args.push(x_regs);
    let bp_idx = d_args.len() as u32;
    d_args.push(SymVal::Const(SymConst::U32(0))); // building placeholder

    let (d_ret, _) = sym.eval_func(d, d_args, Some(bp_idx))?;

    // Extract scalar output leaves in exact field order (`1` for `f32`, `1 + flat(T)` for `(f32, T)`).
    let mut keep_regs: Vec<u32> = Vec::new();
    let out_sym = d_ret.ok_or_else(|| Error::internal("tape_v3: derived builder returned nothing"))?;
    if returns {
        // `d` returns `struct { v: ret, r: reg_ty(ret) }`: extract field 1 (`r`).
        let regs_sym = match out_sym {
            SymVal::Agg(_, parts) if parts.len() >= 2 => parts[1].clone(),
            other => other,
        };
        collect_scalar_reg_leaves(&mut sym, &regs_sym, &mut keep_regs)?;
    } else {
        // Constant/capture-only field: materialize every scalar leaf as a `CONST` op!
        materialize_inactive_leaves(&mut sym, &out_sym, ret, &mut keep_regs)?;
    }
    let keep = keep_regs.len() as u32;
    for r in keep_regs {
        sym.push_new(COPY, r, 0, ConstOrCap::Const(0.0));
    }

    // Write back updated `g` metadata (locals/values created in `cap_body`) and types.
    let SymState { types: updated_types, g: updated_g, cap_body, ops, consts, .. } = sym;
    m.types = updated_types;
    m.functions[wrapper_fn.index()] = updated_g;

    let (insts, cap_patches, const_out, out_packed, sparse_mask, peak_regs, use_acc, has_int) =
        compile_build_ops_to_v3(ops, consts, keep, max_regs, !with);

    // Backward DCE on `cap_body`: strip dead primal evaluations so only runtime capture
    // computations actually feeding live `cap_patches` or `consts` remain in `wrapper_fn`!
    let cap_body = dce_cap_body(cap_body, &cap_patches, &const_out);

    pool.pending.push(PendingTapeV3 {
        wrapper_fn,
        ncap,
        out_param: ncap,
        subtape_base_param: ncap + 1,
        helpers,
        cap_body,
        insts,
        cap_patches,
        consts: const_out,
        out_packed,
        sparse_mask,
        peak_regs,
        use_acc,
        has_int,
        is_distance: !with,
    });
    Ok(())
}

fn collect_scalar_reg_leaves(
    sym: &mut SymState,
    v: &SymVal,
    out: &mut Vec<u32>,
) -> Result<()> {
    match v {
        SymVal::Const(c) => {
            let r = c.as_u32().ok_or_else(|| Error::internal("tape_v3: non-reg leaf"))?;
            out.push(r);
            Ok(())
        }
        SymVal::Agg(_, parts) => {
            for p in parts {
                collect_scalar_reg_leaves(sym, p, out)?;
            }
            Ok(())
        }
        _ => Err(Error::internal(format!("tape_v3: unexpected register leaf {v:?}"))),
    }
}

fn materialize_inactive_leaves(
    sym: &mut SymState,
    v: &SymVal,
    ty: TypeId,
    out: &mut Vec<u32>,
) -> Result<()> {
    match v {
        SymVal::Const(_) | SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) => {
            match sym.types.get(ty).clone() {
                TypeDef::Scalar(_) => {
                    let cc = sym.as_f32_or_cap(v)?;
                    let r = sym.push_one(CONST, 0, 0, cc);
                    out.push(r);
                    Ok(())
                }
                TypeDef::Vector(s, n) => {
                    let et = sym.types.scalar(s);
                    for k in 0..n as u32 {
                        let e = sym.extract_field(v, k, et)?;
                        materialize_inactive_leaves(sym, &e, et, out)?;
                    }
                    Ok(())
                }
                TypeDef::Struct { fields, .. } => {
                    for (k, (_, ft)) in fields.iter().enumerate() {
                        let e = sym.extract_field(v, k as u32, *ft)?;
                        materialize_inactive_leaves(sym, &e, *ft, out)?;
                    }
                    Ok(())
                }
                TypeDef::Array(et, n) => {
                    for k in 0..n {
                        let e = sym.extract_field(v, k, et)?;
                        materialize_inactive_leaves(sym, &e, et, out)?;
                    }
                    Ok(())
                }
                _ => Err(Error::internal("tape_v3: unsupported inactive output leaf")),
            }
        }
        SymVal::Agg(aty, parts) => match sym.types.get(*aty).clone() {
            TypeDef::Vector(s, _) => {
                let et = sym.types.scalar(s);
                for p in parts {
                    materialize_inactive_leaves(sym, p, et, out)?;
                }
                Ok(())
            }
            TypeDef::Struct { fields, .. } => {
                for (p, (_, ft)) in parts.iter().zip(fields.iter()) {
                    materialize_inactive_leaves(sym, p, *ft, out)?;
                }
                Ok(())
            }
            TypeDef::Array(et, _) => {
                for p in parts {
                    materialize_inactive_leaves(sym, p, et, out)?;
                }
                Ok(())
            }
            _ => Err(Error::internal("tape_v3: unsupported aggregate output")),
        },
        _ => Err(Error::internal("tape_v3: unsupported output variant")),
    }
}

fn dce_cap_body(
    cap_body: Block,
    cap_patches: &[(u32, ValueId)],
    consts: &[(f32, Option<ValueId>)],
) -> Block {
    let mut live: HashSet<ValueId> = HashSet::new();
    for &(_, vid) in cap_patches {
        live.insert(vid);
    }
    for &(_, opt_vid) in consts {
        if let Some(vid) = opt_vid {
            live.insert(vid);
        }
    }
    if live.is_empty() {
        return Vec::new();
    }
    let mut keep_rev: Vec<Stmt> = Vec::with_capacity(cap_body.len());
    for stmt in cap_body.into_iter().rev() {
        if let Stmt::Let(vid, ref expr) = stmt {
            if !live.contains(&vid) {
                continue;
            }
            mark_expr_uses(expr, &mut live);
            keep_rev.push(stmt);
        } else {
            keep_rev.push(stmt);
        }
    }
    keep_rev.reverse();
    keep_rev
}

fn mark_expr_uses(expr: &Expr, live: &mut HashSet<ValueId>) {
    match expr {
        Expr::Const(_) | Expr::Zero(_) | Expr::Param(_) | Expr::Override(_) | Expr::EntryInput(_) | Expr::Barrier | Expr::Discard => {}
        Expr::Unary(_, a) | Expr::Extract(a, _) | Expr::Splat(a, _) | Expr::Swizzle(a, _) | Expr::Convert(a, _) | Expr::Bitcast(a, _) => {
            live.insert(*a);
        }
        Expr::Binary(_, a, b) | Expr::ExtractDyn(a, b) => {
            live.insert(*a);
            live.insert(*b);
        }
        Expr::Select { cond, if_true, if_false } => {
            live.insert(*cond);
            live.insert(*if_true);
            live.insert(*if_false);
        }
        Expr::Construct(_, vs) | Expr::Builtin(_, vs) | Expr::Host(_, vs) | Expr::Mem(_, vs) | Expr::Texture(_, _, _, vs) | Expr::TextureStore(_, vs) | Expr::Subgroup(_, vs) => {
            for &v in vs {
                live.insert(v);
            }
        }
        Expr::Variant(_, _, Some(v)) => {
            live.insert(*v);
        }
        Expr::Variant(_, _, None) => {}
        Expr::Load(p) | Expr::Run(p) | Expr::Addr(p) | Expr::ArrayLength(p) => {
            mark_place_uses(p, live);
        }
        Expr::Atomic(_, p, vs) => {
            mark_place_uses(p, live);
            for &v in vs {
                live.insert(v);
            }
        }
        Expr::Call(_, args) => {
            for a in args {
                match a {
                    Arg::Value(v) => {
                        live.insert(*v);
                    }
                    Arg::Place(p) => mark_place_uses(p, live),
                }
            }
        }
    }
}

fn mark_place_uses(p: &Place, live: &mut HashSet<ValueId>) {
    if let PlaceRoot::Ptr(v) = p.root {
        live.insert(v);
    }
    for proj in &p.path {
        if let Proj::Index(v) = proj {
            live.insert(*v);
        }
    }
}
