//! `.wreel` Bundle Emitter & Per-Function Incremental Daemon Cache
//! (`docs/plans/tape-native-architecture.md` §5.1.1 & Stage 2).
//!
//! Compiles a lowered `wrela_ir::Module` through dual RVSDG IR (`FluxIR` + `PhaseIR`),
//! deduplicates compiled streams by 128-bit SHA-256 content digest in `CONTENT_TABLE`,
//! populates `EXPORTS`, and packs the canonical `.wreel` wire container (`wrela_isa::wreel`).

use crate::flux::{FluxCompiledFn, compile_ir_fn_to_flux};
use crate::phase::{PhaseCompiledFn, compile_ir_fn_to_phase};
use crate::{Const, ConstValue, DataId, Expr, Function, Module, PlaceRoot, Stmt};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::Hasher;
use std::sync::{Mutex, OnceLock};
use wrela_isa::phase::PhaseCapBits;
use wrela_isa::wreel::{
    ContentEntry, ContentKind, ExportEntry, FluxRecord, PhaseRecord, WreelBundle, content_digest128,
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

/// Streaming FNV-1a 64-bit `fmt::Write` / `Hasher` sink that hashes structured IR fields
/// (including `m.types`, `f.locals`, `f.values`, `f.params`, `f.ret`, `f.body`) with zero heap
/// `String` allocation.
struct Fnv64(u64);
impl Fnv64 {
    fn new(seed: u64) -> Self {
        Self(0xcbf2_9ce4_8422_2325 ^ seed)
    }
    fn write_bytes(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 ^= u64::from(b);
            self.0 = self.0.wrapping_mul(0x1000_0000_01b3);
        }
    }
}
impl Hasher for Fnv64 {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.write_bytes(bytes);
    }
}
impl std::fmt::Write for Fnv64 {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.write_bytes(s.as_bytes());
        Ok(())
    }
}

fn fn_fingerprint(m: &Module, f: &Function) -> u64 {
    let mut h = Fnv64::new(u64::from(m.exact));
    h.write_bytes(f.name.as_bytes());
    h.write_u8(0);
    for p in &f.params {
        let _ = write!(&mut h, "{:?}", m.types.get(p.ty));
    }
    if let Some(rt) = f.ret {
        let _ = write!(&mut h, "{:?}", m.types.get(rt));
    }
    for l in &f.locals {
        let _ = write!(&mut h, "{:?}", m.types.get(l.ty));
    }
    for &vt in &f.values {
        let _ = write!(&mut h, "{:?}", m.types.get(vt));
    }
    let _ = write!(&mut h, "{:?}", f.body);
    h.finish()
}

fn serialize_const_value(v: &ConstValue, out: &mut Vec<u8>) {
    match v {
        ConstValue::Scalar(c) => match c {
            Const::Bool(b) => out.push(u8::from(*b)),
            Const::I32(x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::U32(x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::I64(x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::U64(x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::Small(_, x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::F16(x) | Const::F32(x) => out.extend_from_slice(&x.to_le_bytes()),
            Const::F64(x) => out.extend_from_slice(&x.to_le_bytes()),
        },
        ConstValue::Parts(ps) => {
            for p in ps {
                serialize_const_value(p, out);
            }
        }
        ConstValue::Variant(tag, payload) => {
            out.extend_from_slice(&tag.to_le_bytes());
            if let Some(p) = payload {
                serialize_const_value(p, out);
            }
        }
        ConstValue::Bytes(bs) => out.extend_from_slice(bs),
        ConstValue::Addr(did) => out.extend_from_slice(&(did.0).to_le_bytes()),
    }
}

/// Encodes a [`FluxCompiledFn`] into its canonical `FLUX` section record (`wrela_isa::wreel::FluxRecord`).
pub fn encode_flux_record(f: &FluxCompiledFn) -> Vec<u8> {
    FluxRecord {
        out_reg: f.out_reg,
        peak_regs: f.peak_regs,
        tier: f.tier as u8,
        flags: 0,
        words: f.words.clone(),
        consts: f.consts.clone(),
    }
    .encode()
}

/// Encodes a [`PhaseCompiledFn`] into its canonical `PHASE` section record (`wrela_isa::wreel::PhaseRecord`).
pub fn encode_phase_record(p: &PhaseCompiledFn) -> Vec<u8> {
    PhaseRecord {
        header: p.header.clone(),
        words: p.words.clone(),
        pool: p.pool.clone(),
    }
    .encode()
}

fn collect_stmt_data_refs(stmts: &[Stmt], out: &mut HashSet<DataId>) {
    for s in stmts {
        match s {
            Stmt::Let(_, e) => collect_expr_data_refs(e, out),
            Stmt::Store(p, _) => {
                if let PlaceRoot::Data(did) = p.root {
                    out.insert(did);
                }
            }
            Stmt::If { then, else_, .. } => {
                collect_stmt_data_refs(then, out);
                collect_stmt_data_refs(else_, out);
            }
            Stmt::Loop { body, continuing, .. } => {
                collect_stmt_data_refs(body, out);
                collect_stmt_data_refs(continuing, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_data_refs(e: &Expr, out: &mut HashSet<DataId>) {
    match e {
        Expr::Load(p) | Expr::Addr(p) => {
            if let PlaceRoot::Data(did) = p.root {
                out.insert(did);
            }
        }
        _ => {}
    }
}

fn collect_const_addrs(v: &ConstValue, out: &mut Vec<DataId>) {
    match v {
        ConstValue::Addr(did) => out.push(*did),
        ConstValue::Parts(ps) => {
            for p in ps {
                collect_const_addrs(p, out);
            }
        }
        ConstValue::Variant(_, Some(p)) => collect_const_addrs(p, out),
        _ => {}
    }
}

/// Compiles a `wrela_ir::Module` into an unsigned [`WreelBundle`] (ready for Ed25519 signing)
/// using per-function incremental caching and 128-bit content deduplication.
pub fn emit_wreel_bundle(m: &Module) -> (WreelBundle, WreelBuildReport) {
    let mut bundle = WreelBundle::new();
    let mut report = WreelBuildReport::default();
    let mut dedup: HashMap<[u8; 16], u16> = HashMap::new();
    let mut used_data: HashSet<DataId> = HashSet::new();

    for f in &m.functions {
        let fp = fn_fingerprint(m, f);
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
                collect_stmt_data_refs(&f.body, &mut used_data);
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
                collect_stmt_data_refs(&f.body, &mut used_data);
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
    // Transitive closure of constant data items referenced by compiled FLUX/PHASE functions
    // (dead-data elimination prevents shipping unreferenced legacy host/shader tables in `.wreel`).
    let mut work: Vec<DataId> = used_data.iter().copied().collect();
    while let Some(did) = work.pop() {
        if let Some(d) = m.data.get(did.0 as usize) {
            let mut next = Vec::new();
            collect_const_addrs(&d.value, &mut next);
            for n in next {
                if used_data.insert(n) {
                    work.push(n);
                }
            }
        }
    }
    let mut scratch_data = Vec::new();
    for (idx, d) in m.data.iter().enumerate() {
        if !used_data.contains(&DataId(idx as u32)) {
            continue;
        }
        scratch_data.clear();
        serialize_const_value(&d.value, &mut scratch_data);
        let digest = content_digest128(ContentKind::DataBlob, &scratch_data);
        if dedup.contains_key(&digest) {
            continue;
        }
        let off = bundle.data_section.len() as u32;
        let len = scratch_data.len() as u32;
        bundle.data_section.extend_from_slice(&scratch_data);
        let id = bundle.content_table.len() as u16;
        bundle.content_table.push(ContentEntry {
            digest128: digest,
            kind: ContentKind::DataBlob,
            flags: 0,
            index: id,
            byte_offset: off,
            byte_len: len,
        });
        dedup.insert(digest, id);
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
        // Verify canonical FluxRecord & PhaseRecord decode cleanly from the emitted `.wreel`!
        let flux_exp = decoded.exports.iter().find(|e| e.kind == ContentKind::FluxSubtape).unwrap();
        let phase_exp = decoded.exports.iter().find(|e| e.kind == ContentKind::PhaseFunc).unwrap();
        let fr = decoded.decode_flux_record(flux_exp.index).expect("decode FluxRecord");
        let pr = decoded.decode_phase_record(phase_exp.index).expect("decode PhaseRecord");
        assert!(!fr.words.is_empty());
        assert!(!pr.words.is_empty());
        // Execute the decoded PHASE record `(10 + 5) ^ 7 == 8`!
        let mut mem = wrela_isa::phase::PhaseMemory::new(256, 256, 256, &[]);
        let regs = wrela_isa::phase::eval_phase_ref(&pr.words, &pr.pool, &mut mem, &[0, 10, 5], 128)
            .expect("eval emitted PhaseRecord");
        assert_eq!(regs[0] as u32, (10 + 5) ^ 7);

        // Second build hits per-function incremental cache!
        let (_b2, r2) = emit_wreel_bundle(&m);
        assert_eq!(r2.cache_hits, 2);
        assert_eq!(r2.cache_misses, 0);
    }
}
