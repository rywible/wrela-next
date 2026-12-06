//! `.wreel` Bundle Emitter & Per-Function Incremental Daemon Cache
//! (`docs/plans/tape-native-architecture.md` §5.1.1 & Stage 2).
//!
//! Compiles a lowered `wrela_ir::Module` through dual RVSDG IR (`FluxIR` + `PhaseIR`),
//! deduplicates compiled streams by 128-bit SHA-256 content digest in `CONTENT_TABLE`,
//! populates `EXPORTS`, and packs the canonical `.wreel` wire container (`wrela_isa::wreel`).

use crate::flux::{FluxCompiledFn, compile_ir_fn_to_flux};
use crate::phase::{PhaseCompiledFn, compile_ir_fn_to_phase};
use crate::{Function, Module};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use wrela_isa::phase::{PhaseCapBits, pack_type_table};
use wrela_isa::wreel::{
    ContentEntry, ContentKind, ExportEntry, WreelBundle, content_digest128,
};

/// Cached per-function compilation artifact keyed by structural function hash.
#[derive(Clone)]
enum CachedCompiled {
    Flux(FluxCompiledFn),
    Phase(PhaseCompiledFn),
    Skipped,
}

static FN_WREEL_CACHE: OnceLock<Mutex<HashMap<u64, CachedCompiled>>> = OnceLock::new();

fn cache() -> &'static Mutex<HashMap<u64, CachedCompiled>> {
    FN_WREEL_CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Clears the per-function `.wreel` compilation cache (for daemon RAM trimming).
pub fn clear_wreel_cache() {
    if let Ok(mut g) = cache().lock() {
        g.clear();
    }
}

/// Summary statistics for a compiled `.wreel` bundle.
#[derive(Clone, Debug, Default)]
pub struct WreelBuildReport {
    pub flux_fns: usize,
    pub phase_fns: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub dedup_entries: usize,
    pub bundle_bytes: usize,
}

fn fn_fingerprint(exact: bool, f: &Function) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ u64::from(exact);
    for b in f.name.as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x1000_0000_01b3);
    }
    let dbg = format!("{:?}:{:?}:{:?}", f.params, f.ret, f.body);
    for b in dbg.as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x1000_0000_01b3);
    }
    h
}

/// Encodes a [`FluxCompiledFn`] into its canonical `FLUX` section slice:
/// `[out_reg: u8, peak_regs: u8, tier: u8, 0, word_len: u32, const_len: u32, words..., consts...]`.
pub fn encode_flux_record(f: &FluxCompiledFn) -> Vec<u8> {
    let mut out = Vec::with_capacity(12 + f.words.len() * 4 + f.consts.len() * 4);
    out.push(f.out_reg);
    out.push(f.peak_regs);
    out.push(f.tier as u8);
    out.push(0);
    out.extend_from_slice(&(f.words.len() as u32).to_le_bytes());
    out.extend_from_slice(&(f.consts.len() as u32).to_le_bytes());
    for &w in &f.words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    for &c in &f.consts {
        out.extend_from_slice(&c.to_le_bytes());
    }
    out
}

/// Encodes a [`PhaseCompiledFn`] into its canonical `PHASE` section slice:
/// `[n_regs: u8, argc: u8, retc: u8, types_len: u8, cap_mask: u32, word_len: u32, pool_len: u32, types..., words..., pool...]`.
pub fn encode_phase_record(p: &PhaseCompiledFn) -> Vec<u8> {
    let tbytes = pack_type_table(&p.header.reg_types);
    let mut out = Vec::with_capacity(16 + tbytes.len() + p.words.len() * 4 + p.pool.len() * 16);
    out.push(p.header.reg_types.len() as u8);
    out.push(p.header.argc);
    out.push(p.header.retc);
    out.push(tbytes.len() as u8);
    out.extend_from_slice(&p.header.cap_mask.0.to_le_bytes());
    out.extend_from_slice(&(p.words.len() as u32).to_le_bytes());
    out.extend_from_slice(&(p.pool.len() as u32).to_le_bytes());
    out.extend_from_slice(&tbytes);
    for &w in &p.words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    for &v in &p.pool {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Compiles a `wrela_ir::Module` into an unsigned [`WreelBundle`] (ready for Ed25519 signing)
/// using per-function incremental caching and 128-bit content deduplication.
pub fn emit_wreel_bundle(m: &Module) -> (WreelBundle, WreelBuildReport) {
    let mut bundle = WreelBundle::new();
    let mut report = WreelBuildReport::default();
    let mut dedup: HashMap<[u8; 16], u16> = HashMap::new();

    for f in &m.functions {
        let fp = fn_fingerprint(m.exact, f);
        let cached = cache().lock().ok().and_then(|g| g.get(&fp).cloned());
        let item = match cached {
            Some(c) => {
                report.cache_hits += 1;
                c
            }
            None => {
                report.cache_misses += 1;
                let is_float_fn = f
                    .ret
                    .is_some_and(|tid| m.types.has_float(tid));
                let compiled = if is_float_fn {
                    if let Some(fl) = compile_ir_fn_to_flux(m, f) {
                        CachedCompiled::Flux(fl)
                    } else if let Some(ph) = compile_ir_fn_to_phase(m, f) {
                        CachedCompiled::Phase(ph)
                    } else {
                        CachedCompiled::Skipped
                    }
                } else if let Some(ph) = compile_ir_fn_to_phase(m, f) {
                    CachedCompiled::Phase(ph)
                } else if let Some(fl) = compile_ir_fn_to_flux(m, f) {
                    CachedCompiled::Flux(fl)
                } else {
                    CachedCompiled::Skipped
                };
                if let Ok(mut g) = cache().lock() {
                    if g.len() > 8192 {
                        g.clear();
                    }
                    g.insert(fp, compiled.clone());
                }
                compiled
            }
        };

        match item {
            CachedCompiled::Flux(fl) => {
                report.flux_fns += 1;
                let bytes = encode_flux_record(&fl);
                let digest = content_digest128(ContentKind::FluxSubtape, &bytes);
                let idx = if let Some(&existing) = dedup.get(&digest) {
                    existing
                } else {
                    let off = bundle.flux_section.len() as u32;
                    let len = bytes.len() as u32;
                    bundle.flux_section.extend_from_slice(&bytes);
                    let id = bundle.content_table.len() as u16;
                    bundle.content_table.push(ContentEntry {
                        digest128: digest,
                        kind: ContentKind::FluxSubtape,
                        flags: 0,
                        index: id,
                        byte_offset: off,
                        byte_len: len,
                    });
                    dedup.insert(digest, id);
                    id
                };
                bundle.exports.push(ExportEntry {
                    name: fl.name,
                    kind: ContentKind::FluxSubtape,
                    index: idx,
                });
            }
            CachedCompiled::Phase(ph) => {
                report.phase_fns += 1;
                bundle.phase_cap_mask |= ph.header.cap_mask.0;
                let bytes = encode_phase_record(&ph);
                let digest = content_digest128(ContentKind::PhaseFunc, &bytes);
                let idx = if let Some(&existing) = dedup.get(&digest) {
                    existing
                } else {
                    let off = bundle.phase_section.len() as u32;
                    let len = bytes.len() as u32;
                    bundle.phase_section.extend_from_slice(&bytes);
                    let id = bundle.content_table.len() as u16;
                    bundle.content_table.push(ContentEntry {
                        digest128: digest,
                        kind: ContentKind::PhaseFunc,
                        flags: 0,
                        index: id,
                        byte_offset: off,
                        byte_len: len,
                    });
                    dedup.insert(digest, id);
                    id
                };
                bundle.exports.push(ExportEntry {
                    name: ph.name,
                    kind: ContentKind::PhaseFunc,
                    index: idx,
                });
            }
            CachedCompiled::Skipped => {}
        }
    }

    // Ensure phase_cap_mask advertises CAP_SIM whenever any PHASE entry exists.
    if report.phase_fns > 0 {
        bundle.phase_cap_mask |= PhaseCapBits::CAP_SIM.0;
    }
    // Record deterministic metadata for any constant data items in DATA section.
    for d in &m.data {
        let len = d.name.len() as u32;
        bundle.data_section.extend_from_slice(&len.to_le_bytes());
        bundle.data_section.extend_from_slice(d.name.as_bytes());
    }

    report.dedup_entries = bundle.content_table.len();
    report.bundle_bytes = bundle.encode().len();
    (bundle, report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Expr, Place, PlaceRoot, Scalar, Stmt, ValueId};

    #[test]
    fn emits_deduplicated_wreel_bundle_with_incremental_cache_hit() {
        let mut m = Module::default();
        let f32_ty = m.types.f32();
        let i32_ty = m.types.scalar(Scalar::I32);

        // 1. Pure FLUX function: f(x) = x + 1.0
        let f_flux = Function {
            name: "sdf_ball".into(),
            params: vec![crate::Param::value("x", f32_ty)],
            ret: Some(f32_ty),
            values: vec![f32_ty, f32_ty, f32_ty],
            body: vec![
                Stmt::Let(ValueId(0), Expr::Load(Place::root(PlaceRoot::Param(0)))),
                Stmt::Let(ValueId(1), Expr::Const(crate::Const::F32(1.0))),
                Stmt::Let(ValueId(2), Expr::Binary(crate::BinOp::Add, ValueId(0), ValueId(1))),
                Stmt::Return(Some(ValueId(2))),
            ],
            ..Default::default()
        };
        // 2. Pure PHASE integer function: g(a, b) = (a + b) ^ 7
        let f_phase = Function {
            name: "test_rules_add".into(),
            params: vec![crate::Param::value("a", i32_ty), crate::Param::value("b", i32_ty)],
            ret: Some(i32_ty),
            values: vec![i32_ty, i32_ty, i32_ty, i32_ty, i32_ty],
            body: vec![
                Stmt::Let(ValueId(0), Expr::Load(Place::root(PlaceRoot::Param(0)))),
                Stmt::Let(ValueId(1), Expr::Load(Place::root(PlaceRoot::Param(1)))),
                Stmt::Let(ValueId(2), Expr::Binary(crate::BinOp::Add, ValueId(0), ValueId(1))),
                Stmt::Let(ValueId(3), Expr::Const(crate::Const::I32(7))),
                Stmt::Let(ValueId(4), Expr::Binary(crate::BinOp::BitXor, ValueId(2), ValueId(3))),
                Stmt::Return(Some(ValueId(4))),
            ],
            ..Default::default()
        };
        m.functions.push(f_flux);
        m.functions.push(f_phase);

        clear_wreel_cache();
        let (b1, r1) = emit_wreel_bundle(&m);
        assert_eq!(r1.flux_fns, 1);
        assert_eq!(r1.phase_fns, 1);
        assert_eq!(r1.cache_misses, 2);
        let wire = b1.encode();
        let decoded = WreelBundle::decode(&wire).expect("decode wreel");
        assert_eq!(decoded.exports.len(), 2);

        // Second build hits per-function incremental cache!
        let (_b2, r2) = emit_wreel_bundle(&m);
        assert_eq!(r2.cache_hits, 2);
        assert_eq!(r2.cache_misses, 0);
    }
}
