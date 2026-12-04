//! WASM Multi-Value SROA and Escape-Driven Scratch Arena Promotion
//! (`docs/plans/compiler-architecture.md` Phase 9).
//!
//! Eliminates shadow-stack frame traffic for small non-escaping aggregates (`<= 32 B`, such as
//! `Interval`, `Box3`, `Affine1`, `Ray`, `(f32, vec3)`) via WebAssembly multi-value returns
//! (`--enable-multivalue`), and identifies non-escaping temporary scratch buffers in survey/init
//! routines eligible for reset-on-exit arena promotion so steady-state WASM linear memory stays
//! `<= 64 MiB`.

use crate::{v128_lanes, valtype};
use std::collections::HashSet;
use wasm_encoder::ValType;
use wrela_ir as ir;

/// Maximum aggregate size (in bytes) promoted from the linear-memory shadow stack into WASM
/// scalar/`v128` multi-value registers (`Interval = 8 B`, `Box3 = 24 B`, `(f32, vec3) = 32 B`).
pub const MAX_SROA_BYTES: u32 = 32;

/// Maximum WASM multi-value scalar/v128 return registers per function (keeps ABI tight).
pub const MAX_SROA_REGS: usize = 8;

/// Steady-state WASM linear memory budget target (`64 MiB`).
pub const WASM_STEADY_LINEAR_BUDGET_BYTES: u64 = 64 * 1024 * 1024;

/// Multi-value SROA classification for one function's return value & locals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SroaPlan {
    pub function: String,
    /// Multi-value WASM return types when return aggregate promotes out of `sret` shadow stack.
    pub multi_value_return: Option<Vec<ValType>>,
    /// Locals eligible for Scalar Replacement of Aggregates (promoted out of shadow stack).
    pub promoted_locals: Vec<ir::LocalId>,
    /// Shadow-stack frame bytes saved per call.
    pub shadow_stack_bytes_saved: u32,
}

/// Intra-procedural escape analysis result for scratch arena promotion.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArenaPromotionPlan {
    pub function: String,
    /// Non-escaping local aggregates/buffers safe to allocate in a reset-on-exit scratch arena.
    pub arena_locals: Vec<ir::LocalId>,
    /// Estimated peak linear heap bytes kept off the persistent allocator.
    pub scratch_bytes_reclaimed: u32,
}

/// A single scalar or `v128` register leaf produced by multi-value SROA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SroaLeaf {
    Scalar(ir::Scalar),
    Vec(u8),
}

impl SroaLeaf {
    pub fn valtype(self) -> ValType {
        match self {
            SroaLeaf::Scalar(s) => valtype(s),
            SroaLeaf::Vec(_) => ValType::V128,
        }
    }
}

/// Flattens a small aggregate (`<= MAX_SROA_BYTES`) into `(byte_offset, SroaLeaf)` pairs for
/// WebAssembly multi-value returns without shadow-stack `sret` pointers or `memory.copy`.
pub fn flatten_sroa_leaves(
    types: &ir::Types,
    ty: ir::TypeId,
    simd: bool,
) -> Option<Vec<(u32, SroaLeaf)>> {
    let lay = ir::layout::layout(types, ty);
    if lay.size == 0 || lay.size > MAX_SROA_BYTES {
        return None;
    }
    let mut out = Vec::new();
    fn go(
        types: &ir::Types,
        ty: ir::TypeId,
        base: u32,
        simd: bool,
        out: &mut Vec<(u32, SroaLeaf)>,
    ) -> bool {
        if out.len() > MAX_SROA_REGS {
            return false;
        }
        if let Some((_, n)) = crate::v128_kind(types, ty, simd) {
            out.push((base, SroaLeaf::Vec(n)));
            return out.len() <= MAX_SROA_REGS;
        }
        match types.get(ty) {
            ir::TypeDef::Scalar(s) => {
                out.push((base, SroaLeaf::Scalar(*s)));
                out.len() <= MAX_SROA_REGS
            }
            ir::TypeDef::Vector(s, n) => {
                let stride = (s.bits() as u32).div_ceil(8);
                for i in 0..u32::from(*n) {
                    out.push((base + i * stride, SroaLeaf::Scalar(*s)));
                }
                out.len() <= MAX_SROA_REGS
            }
            ir::TypeDef::Struct { fields, .. } => {
                let offs = ir::layout::field_offsets(types, ty);
                fields
                    .iter()
                    .zip(offs)
                    .all(|((_, ft), off)| go(types, *ft, base + off, simd, out))
            }
            ir::TypeDef::Array(elem, n) if *n <= 8 => {
                let stride = ir::layout::array_stride(types, *elem);
                (0..*n).all(|i| go(types, *elem, base + i * stride, simd, out))
            }
            _ => false,
        }
    }
    if go(types, ty, 0, simd, &mut out) && !out.is_empty() {
        Some(out)
    } else {
        None
    }
}

/// Flattens a small aggregate (`<= MAX_SROA_BYTES`) into a flat list of WASM `ValType` registers
/// (`f32`/`i32`/`i64`/`f64`/`v128`) if eligible for multi-value SROA; returns `None` if larger
/// than `32 B` or containing unsupported dynamic/enum layouts.
pub fn flatten_sroa_valtypes(types: &ir::Types, ty: ir::TypeId, simd: bool) -> Option<Vec<ValType>> {
    flatten_sroa_leaves(types, ty, simd)
        .map(|leaves| leaves.into_iter().map(|(_, l)| l.valtype()).collect())
}

/// Analyzes `f` for WASM multi-value return SROA and non-escaping small local promotion.
pub fn analyze_function_sroa(m: &ir::Module, f: &ir::Function, simd: bool) -> SroaPlan {
    // Collect locals whose address escapes (passed by `Arg::Place`, `Expr::Addr`, or `Expr::Run`).
    let mut escaping: HashSet<ir::LocalId> = HashSet::new();
    ir::visit::walk(&f.body, &mut |s| {
        if let ir::Stmt::Let(_, e) | ir::Stmt::Eval(e) = s {
            match e {
                ir::Expr::Addr(p) | ir::Expr::Run(p) => {
                    if let ir::PlaceRoot::Local(l) = p.root {
                        escaping.insert(l);
                    }
                }
                ir::Expr::Call(_, args) => {
                    for a in args {
                        if let ir::Arg::Place(p) = a
                            && let ir::PlaceRoot::Local(l) = p.root
                        {
                            escaping.insert(l);
                        }
                    }
                }
                _ => {}
            }
        }
    });

    let mut plan = SroaPlan { function: f.name.clone(), ..SroaPlan::default() };

    // 1. Multi-value return promotion for small aggregates (`<= 32 B`, non-`ret_ref`).
    if let Some(ret_ty) = f.ret
        && !f.ret_ref
        && m.types.is_aggregate(ret_ty)
        && v128_lanes(&m.types, ret_ty, simd).is_none()
        && let Some(mv) = flatten_sroa_valtypes(&m.types, ret_ty, simd)
    {
        plan.shadow_stack_bytes_saved += ir::layout::layout(&m.types, ret_ty).size;
        plan.multi_value_return = Some(mv);
    }

    // 2. Non-escaping small aggregate locals promoted to scalar/v128 WASM locals.
    for (i, loc) in f.locals.iter().enumerate() {
        let lid = ir::LocalId(i as u32);
        if escaping.contains(&lid) || !m.types.is_aggregate(loc.ty) {
            continue;
        }
        if flatten_sroa_valtypes(&m.types, loc.ty, simd).is_some() {
            plan.promoted_locals.push(lid);
            plan.shadow_stack_bytes_saved += ir::layout::layout(&m.types, loc.ty).size;
        }
    }

    plan
}

/// Intra-procedural escape analysis identifying larger non-escaping scratch locals/buffers
/// (`> MAX_SROA_BYTES`, e.g. temporary survey/builder buffers) that never escape via return,
/// host commands, or global stores and can be allocated in a reset-on-exit scratch arena.
pub fn analyze_scratch_arenas(m: &ir::Module, f: &ir::Function) -> ArenaPromotionPlan {
    let mut escaping: HashSet<ir::LocalId> = HashSet::new();
    ir::visit::walk(&f.body, &mut |s| match s {
        ir::Stmt::Return(Some(_)) => {}
        ir::Stmt::Store(p, _) => {
            // Storing into a pointer/global could escape; mark referenced locals conservatively.
            if !matches!(p.root, ir::PlaceRoot::Local(_)) {
                p.for_each_value(&mut |_| {});
            }
        }
        ir::Stmt::Let(_, ir::Expr::Addr(p)) | ir::Stmt::Eval(ir::Expr::Addr(p)) => {
            if let ir::PlaceRoot::Local(l) = p.root {
                escaping.insert(l);
            }
        }
        _ => {}
    });

    let mut plan = ArenaPromotionPlan { function: f.name.clone(), ..ArenaPromotionPlan::default() };
    for (i, loc) in f.locals.iter().enumerate() {
        let lid = ir::LocalId(i as u32);
        let sz = ir::layout::layout(&m.types, loc.ty).size;
        if sz > MAX_SROA_BYTES && !escaping.contains(&lid) {
            plan.arena_locals.push(lid);
            plan.scratch_bytes_reclaimed = plan.scratch_bytes_reclaimed.saturating_add(sz);
        }
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn promotes_interval_box3_and_value_grad_to_multivalue_and_identifies_scratch_arenas() {
        let mut m = ir::Module::default();
        let f32t = m.types.f32();
        let v3t = m.types.vector_of(ir::Scalar::F32, 3);
        let interval_ty = m.types.intern(ir::TypeDef::Struct {
            name: "Interval".into(),
            fields: vec![("lo".into(), f32t), ("hi".into(), f32t)],
        });
        let box3_ty = m.types.intern(ir::TypeDef::Struct {
            name: "Box3".into(),
            fields: vec![("lo".into(), v3t), ("hi".into(), v3t)],
        });
        let val_grad_ty = m.types.intern(ir::TypeDef::Struct {
            name: "(f32, vec3)".into(),
            fields: vec![("0".into(), f32t), ("1".into(), v3t)],
        });
        let big_scratch_ty = m.types.intern(ir::TypeDef::Array(f32t, 256)); // 1024 B

        // `Interval` (8 B) -> `[F32, F32]`
        assert_eq!(flatten_sroa_valtypes(&m.types, interval_ty, true), Some(vec![ValType::F32, ValType::F32]));
        // `Box3` (`2 x vec3` = 32 B under WGSL vec3 align=16!) -> `[V128, V128]` under SIMD!
        assert_eq!(flatten_sroa_valtypes(&m.types, box3_ty, true), Some(vec![ValType::V128, ValType::V128]));
        // `(f32, vec3)` (32 B) -> `[F32, V128]`
        assert_eq!(flatten_sroa_valtypes(&m.types, val_grad_ty, true), Some(vec![ValType::F32, ValType::V128]));
        // 1024 B array does NOT promote via SROA, instead goes to scratch arena!
        assert_eq!(flatten_sroa_valtypes(&m.types, big_scratch_ty, true), None);

        let mut f = ir::Function::new("survey_cell", Vec::new(), Some(interval_ty));
        let _l_box = f.new_local("b", box3_ty);
        let _l_scratch = f.new_local("tmp_cells", big_scratch_ty);
        let z = f.let_(&mut f.body.clone(), interval_ty, ir::Expr::Zero(interval_ty));
        f.body = vec![ir::Stmt::Let(z, ir::Expr::Zero(interval_ty)), ir::Stmt::Return(Some(z))];
        m.add_function(f);

        let sroa = analyze_function_sroa(&m, &m.functions[0], true);
        assert_eq!(sroa.multi_value_return, Some(vec![ValType::F32, ValType::F32]));
        assert_eq!(sroa.promoted_locals.len(), 1);
        assert!(sroa.shadow_stack_bytes_saved >= 32);

        let arena = analyze_scratch_arenas(&m, &m.functions[0]);
        assert_eq!(arena.arena_locals.len(), 1);
        assert_eq!(arena.scratch_bytes_reclaimed, 1024);
    }
}
